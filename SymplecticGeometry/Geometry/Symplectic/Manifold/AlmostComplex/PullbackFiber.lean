/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback

/-!
# The fibres of a pulled-back almost complex structure, read in the model space

For a continuous map `f : X → M` into a manifold with a smooth almost complex structure `J`,
Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.pullbackComplexStructure` is the complex
structure `x ↦ J (f x)` on the pullback `f *ᵖ TM`, whose fibres form the complex bundle
`f^*(TM, J)`. Each fibre is, as a real vector space, the tangent space of `M` at `f x`, and so
the model space `E'` of `M`. This file gives that identification as
`TauCeti.SmoothAlmostComplexStructure.pullbackFiberEquivModel`, with its value
`pullbackFiberEquivModel_apply`.

Translations between `TM` along `f` and `f^*(TM, J)` through `fiberEquiv` follow, in both
directions:

* `TauCeti.SmoothAlmostComplexStructure.contMDiff_pullback_fiberEquiv_symm` and
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_pullback_fiberEquiv`: for `f` smooth, the smooth
  sections of `TM` along `f` are, through `fiberEquiv`, the smooth sections of `f^*(TM, J)`;
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_tangentBundle_pullback_fiberEquiv_comp`:
  for `f` smooth, a smooth one-form on `X` with values in `f^*(TM, J)`, read in `TM` through
  `fiberEquiv`, is smooth as a map from `TX` to `TM`; conversely
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_hom_pullback_fiberEquiv_symm_comp` reads a family
  of linear maps `T_x X → T_{f x} M` that is smooth as a map from `TX` to `TM` as a smooth
  one-form with values in `f^*(TM, J)`;
* `TauCeti.SmoothAlmostComplexStructure.isComplexAntilinear_pullback_fiberEquiv_comp`:
  a `(0,1)`-form for an almost complex structure `j` on `X` with values in `f^*(TM, J)`, read in
  `TM` through `fiberEquiv`, is complex antilinear from `(TX, j)` to `(TM, J)`, and conversely
  (`isZeroOneForm_of_isComplexAntilinear_pullback_fiberEquiv_comp`).

## Implementation notes

`pullbackFiberEquivModel` is Tau Ceti's `Bundle.ContinuousComplexStructure.fiberEquiv` with its
codomain, the fibre of the pullback of `TM`, written as `E'`. The two are the same type only
after unfolding `Bundle.Pullback`, and a composition whose stated codomain differs from the
inferred one in this way cannot be rewritten with `ContinuousLinearMap.comp_apply`. So a map
into `E'` built from a fibre of `f^*(TM, J)` is best composed with this equivalence.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.SmoothAlmostComplexStructure

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {X K : Type*} [TopologicalSpace X] [FunLike K X M] [ContinuousMapClass K X M]

/-- The fibre at `x` of the complex bundle `f^*(TM, J)`, as a real vector space, is the model
space `E'` of `M`: both are the tangent space of `M` at `f x`. -/
def pullbackFiberEquivModel (J : SmoothAlmostComplexStructure I M) (f : K) (x : X) :
    (J.pullbackComplexStructure f).Fiber x ≃L[ℝ] E' :=
  (J.pullbackComplexStructure f).fiberEquiv x

/-- `pullbackFiberEquivModel` is `fiberEquiv`, with its codomain written as `E'`. -/
theorem pullbackFiberEquivModel_apply (J : SmoothAlmostComplexStructure I M) (f : K) (x : X)
    (v : (J.pullbackComplexStructure f).Fiber x) :
    J.pullbackFiberEquivModel f x v = (J.pullbackComplexStructure f).fiberEquiv x v :=
  (rfl)

section Translations

open scoped VectorBundle.ComplexToReal

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- For a smooth map `f : X → M`, a smooth section `s` of `TM` along `f`, read in the fibres of
`f^*(TM, J)` through the inverse of `fiberEquiv`, is a smooth section of `f^*(TM, J)`. -/
theorem contMDiff_pullback_fiberEquiv_symm [FiniteDimensional ℝ E']
    [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)] (J : SmoothAlmostComplexStructure I M)
    {f : K} (hf : ContMDiff IX I ∞ f) {s : ∀ x, TangentSpace I (f x)}
    (hs : ContMDiff IX (I.prod 𝓘(ℝ, E')) ∞ fun x ↦ TotalSpace.mk' E' (f x) (s x)) :
    ContMDiff IX (IX.prod 𝓘(ℝ, G)) ∞ fun x ↦
      TotalSpace.mk' G (E := (J.pullbackComplexStructure f).Fiber) x
        (((J.pullbackComplexStructure f).fiberEquiv x).symm (s x)) :=
  (J.pullbackComplexStructure f).contMDiff_section_fiberEquiv_symm G
    (fun x ↦ J.contMDiffAt_pullbackComplexStructure (hf x))
    ((Bundle.Pullback.contMDiff_mk_iff f hf).2 hs)

/-- For a smooth map `f : X → M`, a smooth section `ξ` of `f^*(TM, J)`, read in `TM` through
`fiberEquiv`, is a smooth section of `TM` along `f`. -/
theorem contMDiff_pullback_fiberEquiv [FiniteDimensional ℝ E']
    [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)] (J : SmoothAlmostComplexStructure I M)
    {f : K} (hf : ContMDiff IX I ∞ f) {ξ : ∀ x, (J.pullbackComplexStructure f).Fiber x}
    (hξ : ContMDiff IX (IX.prod 𝓘(ℝ, G)) ∞ fun x ↦
      TotalSpace.mk' G (E := (J.pullbackComplexStructure f).Fiber) x (ξ x)) :
    ContMDiff IX (I.prod 𝓘(ℝ, E')) ∞ fun x ↦
      TotalSpace.mk' E' (f x) ((J.pullbackComplexStructure f).fiberEquiv x (ξ x)) :=
  (Bundle.Pullback.contMDiff_mk_iff f hf).1
    ((J.pullbackComplexStructure f).contMDiff_section_fiberEquiv G
      (fun x ↦ J.contMDiffAt_pullbackComplexStructure (hf x)) hξ)

/-- For a smooth map `f : X → M`, a smooth one-form `σ` on `X` with values in `f^*(TM, J)`, read
in `TM` through `fiberEquiv`, is smooth as the map of total spaces `v ↦ (f x, σ x v)` from `TX`
to `TM`, where `x` is the base point of `v`. -/
theorem contMDiff_tangentBundle_pullback_fiberEquiv_comp
    [FiniteDimensional ℝ E'] [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮IX, X; I, M⟯)
    (σ : Cₛ^∞⟮IX; EX →L[ℝ] G, fun x : X ↦
      TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x⟯) :
    ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
      (⟨f v.proj, (((J.pullbackComplexStructure f).fiberEquiv v.proj :
          _ →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) v.proj).comp (σ v.proj)) v.snd⟩ :
        TangentBundle I M) :=
  (Bundle.Pullback.contMDiff_hom_section_iff_totalSpace (V := TangentSpace IX)
    (W := TangentSpace I) (F := EX) (G := E') f f.contMDiff
    (fun x ↦ ((J.pullbackComplexStructure f).fiberEquiv x :
      _ →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x).comp (σ x))).1
    fun x ↦ ((J.pullbackComplexStructure f).contMDiffAt_hom_fiberEquiv G
      (J.contMDiffAt_pullbackComplexStructure (f.contMDiff x))).clm_bundle_comp
        (V₁ := TangentSpace IX) (σ.contMDiff x)

/-- For a smooth map `f : X → M`, a family `s` of linear maps from the tangent spaces of `X` to
those of `M` along `f` that is smooth as the map of total spaces `v ↦ (f x, s x v)` from `TX` to
`TM`, read in `f^*(TM, J)` through the inverse of `fiberEquiv`, is a smooth one-form on `X` with
values in `f^*(TM, J)`. -/
theorem contMDiff_hom_pullback_fiberEquiv_symm_comp
    [FiniteDimensional ℝ E'] [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] (J : SmoothAlmostComplexStructure I M)
    (f : C^∞⟮IX, X; I, M⟯) {s : ∀ x, TangentSpace IX x →L[ℝ] TangentSpace I (f x)}
    (hs : ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
      (⟨f v.proj, s v.proj v.snd⟩ : TangentBundle I M)) :
    ContMDiff IX (IX.prod 𝓘(ℝ, EX →L[ℝ] G)) ∞ fun x ↦
      TotalSpace.mk' (EX →L[ℝ] G)
        (E := fun x ↦ TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x) x
        ((((J.pullbackComplexStructure f).fiberEquiv x).symm :
          ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] _).comp (s x)) :=
  ((J.pullbackComplexStructure f).contMDiff_hom_fiberEquiv_symm G
      (fun x ↦ J.contMDiffAt_pullbackComplexStructure (f.contMDiff x))).clm_bundle_comp
    ((Bundle.Pullback.contMDiff_hom_section_iff_totalSpace (V := TangentSpace IX)
      (W := TangentSpace I) (F := EX) (G := E') f f.contMDiff s).2 hs)

/-- For an almost complex structure `j` on `X` and a continuous map `f : X → M`, a `(0,1)`-form
`σ` at `x` with values in `f^*(TM, J)`, read in `TM` through `fiberEquiv`, is complex antilinear
from `T_x X` with `j` to `T_{f x} M` with `J`. -/
theorem isComplexAntilinear_pullback_fiberEquiv_comp
    [IsManifold IX ∞ X] (J : SmoothAlmostComplexStructure I M)
    (j : SmoothAlmostComplexStructure IX X) (f : K) {x : X}
    {σ : TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x}
    (hσ : j.IsZeroOneForm σ) :
    IsComplexAntilinear (j.almostComplexStructureAt x).toLinearMap
      (J.almostComplexStructureAt (f x)).toLinearMap
      ((((J.pullbackComplexStructure f).fiberEquiv x :
          _ →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x).comp σ :
        TangentSpace IX x →L[ℝ] TangentSpace I (f x))).toLinearMap := by
  refine isComplexAntilinear_of_apply fun v ↦ ?_
  have hz := isZeroOneForm_iff.1 hσ v
  beta_reduce at hz
  rw [almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap]
  -- The composite is typed into `TangentSpace I (f x)`, so `ContinuousLinearMap.comp_apply`
  -- does not match it syntactically.
  change (J.pullbackComplexStructure f).fiberEquiv x (σ (j.toEndomorphism x v)) =
    -(J.toEndomorphism (f x)) ((J.pullbackComplexStructure f).fiberEquiv x (σ v))
  rw [hz, map_neg, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul,
    pullbackComplexStructure_apply]
  -- The two sides differ only in the type of the vector: the fibre of the pull-back of `TM` at
  -- `x` on one side, the tangent space at `f x` on the other; both are `E'`.
  rfl

/-- For an almost complex structure `j` on `X` and a continuous map `f : X → M`, a real linear map
`σ` from `T_x X` to the fibre of `f^*(TM, J)` at `x` is a `(0,1)`-form as soon as, read in `TM`
through `fiberEquiv`, it is complex antilinear from `T_x X` with `j` to `T_{f x} M` with `J`. This
is the converse of `isComplexAntilinear_pullback_fiberEquiv_comp`. -/
theorem isZeroOneForm_of_isComplexAntilinear_pullback_fiberEquiv_comp
    [IsManifold IX ∞ X] (J : SmoothAlmostComplexStructure I M)
    (j : SmoothAlmostComplexStructure IX X) (f : K) {x : X}
    {σ : TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x}
    (hσ : IsComplexAntilinear (j.almostComplexStructureAt x).toLinearMap
      (J.almostComplexStructureAt (f x)).toLinearMap
      ((((J.pullbackComplexStructure f).fiberEquiv x :
          _ →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x).comp σ :
        TangentSpace IX x →L[ℝ] TangentSpace I (f x))).toLinearMap) :
    j.IsZeroOneForm σ := by
  refine isZeroOneForm_iff.2 fun v ↦ (J.pullbackComplexStructure f).fiberEquiv x |>.injective ?_
  have hv := hσ.apply v
  rw [almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap] at hv
  rw [map_neg, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul,
    pullbackComplexStructure_apply]
  -- As above, the two sides differ from `hv` only in the type of the vector, the fibre of the
  -- pull-back of `TM` at `x` or the tangent space at `f x`; both are `E'`.
  exact hv

end Translations

end TauCeti.SmoothAlmostComplexStructure

end
