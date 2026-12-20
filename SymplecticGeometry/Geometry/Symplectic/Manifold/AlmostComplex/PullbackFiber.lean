/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Topology.VectorBundle.Complex.Structure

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
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_hom_pullback_fiberEquiv_symm_comp_iff`:
  for `f` smooth, a family of linear maps `T_x X → T_{f x} M`, read in `f^*(TM, J)` through the
  inverse of `fiberEquiv`, is a smooth one-form on `X` exactly when it is smooth as a map from
  `TX` to `TM`;
* `isZeroOneForm_pullback_fiberEquiv_symm_comp_iff`, in the same namespace: for an almost
  complex structure `j` on `X`, a linear map `T_x X → T_{f x} M`, read in `f^*(TM, J)` through
  the inverse of `fiberEquiv`, is a `(0,1)`-form exactly when it is complex antilinear from
  `(T_x X, j)` to `(T_{f x} M, J)`.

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

/-- For a smooth map `f : X → M` and a family `s` of linear maps from the tangent spaces of `X` to
those of `M` along `f`, the one-form `x ↦ (fiberEquiv x)⁻¹ ∘ s x` on `X` with values in
`f^*(TM, J)` is smooth exactly when the map of total spaces `v ↦ (f x, s x v)` from `TX` to `TM`
is smooth, where `x` is the base point of `v`. -/
theorem contMDiff_hom_pullback_fiberEquiv_symm_comp_iff
    [FiniteDimensional ℝ E'] [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] (J : SmoothAlmostComplexStructure I M)
    {f : K} (hf : ContMDiff IX I ∞ f) (s : ∀ x, TangentSpace IX x →L[ℝ] TangentSpace I (f x)) :
    ContMDiff IX (IX.prod 𝓘(ℝ, EX →L[ℝ] G)) ∞ (fun x ↦
      TotalSpace.mk' (EX →L[ℝ] G)
        (E := fun x ↦ TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x) x
        ((((J.pullbackComplexStructure f).fiberEquiv x).symm :
          ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] _).comp (s x))) ↔
      ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
        (⟨f v.proj, s v.proj v.snd⟩ : TangentBundle I M) := by
  have hJ (x : X) := J.contMDiffAt_pullbackComplexStructure (hf x)
  refine Iff.trans ?_ (Bundle.Pullback.contMDiff_hom_section_iff_totalSpace
    (V := TangentSpace IX) (W := TangentSpace I) (F := EX) (G := E') f hf s)
  refine ⟨fun h x ↦ ?_, fun h x ↦
    ((J.pullbackComplexStructure f).contMDiff_hom_fiberEquiv_symm G hJ x).clm_bundle_comp
      (V₁ := TangentSpace IX) (h x)⟩
  refine (((J.pullbackComplexStructure f).contMDiffAt_hom_fiberEquiv G (hJ x)).clm_bundle_comp
    (V₁ := TangentSpace IX) (h x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  -- `fiberEquiv ∘ fiberEquiv⁻¹ ∘ s y = s y`, as maps into the fibre of the pull-back of `TM`.
  refine congrArg (TotalSpace.mk' (EX →L[ℝ] E') y) (ContinuousLinearMap.ext fun v ↦ ?_)
  exact (((J.pullbackComplexStructure f).fiberEquiv y).apply_symm_apply (s y v)).symm

/-- For an almost complex structure `j` on `X`, a continuous map `f : X → M` and a real linear map
`s` from `T_x X` to `T_{f x} M`, the map `(fiberEquiv x)⁻¹ ∘ s` into the fibre of `f^*(TM, J)` at
`x` is a `(0,1)`-form exactly when `s` is complex antilinear from `T_x X` with `j` to `T_{f x} M`
with `J`. -/
theorem isZeroOneForm_pullback_fiberEquiv_symm_comp_iff
    [IsManifold IX ∞ X] (J : SmoothAlmostComplexStructure I M)
    (j : SmoothAlmostComplexStructure IX X) (f : K) {x : X}
    (s : TangentSpace IX x →L[ℝ] TangentSpace I (f x)) :
    j.IsZeroOneForm ((((J.pullbackComplexStructure f).fiberEquiv x).symm :
        ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] (J.pullbackComplexStructure f).Fiber x).comp
          s) ↔
      IsComplexAntilinear (j.almostComplexStructureAt x).toLinearMap
        (J.almostComplexStructureAt (f x)).toLinearMap s.toLinearMap := by
  set σ := (((J.pullbackComplexStructure f).fiberEquiv x).symm :
    ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] (J.pullbackComplexStructure f).Fiber x).comp s
  -- Reading `σ` back through `fiberEquiv` gives `s`.
  have hc : (((J.pullbackComplexStructure f).fiberEquiv x :
      _ →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x).comp σ :
        TangentSpace IX x →L[ℝ] TangentSpace I (f x)) = s :=
    ContinuousLinearMap.ext fun v ↦
      ((J.pullbackComplexStructure f).fiberEquiv x).apply_symm_apply (s v)
  rw [← hc]
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · have h :=
      ((J.pullbackComplexStructure f).isComplexLinear_fiberEquiv x).comp_isComplexAntilinear
        ((isZeroOneForm_iff_isComplexAntilinear σ).1 hσ)
    rw [pullbackComplexStructure_apply] at h
    rw [almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap]
    -- `h` and the goal differ by `ContinuousLinearMap.coe_comp` only, which cannot be rewritten
    -- here: the goal types the composite into `TangentSpace I (f x)`, not the pullback fibre.
    exact h
  · refine isZeroOneForm_iff.2 fun v ↦ (J.pullbackComplexStructure f).fiberEquiv x |>.injective ?_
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
