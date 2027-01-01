/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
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

Tau Ceti defines it as the pull-back along `f` of the continuous complex structure of `J` on
`TM`, as its `TauCeti.SmoothAlmostComplexStructure.pullbackComplexStructure_def` states.

Translations between `TM` along `f` and `f^*(TM, J)` through `fiberEquiv` follow, in both
directions:

* `TauCeti.SmoothAlmostComplexStructure.contMDiff_pullback_fiberEquiv_symm` and
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_pullback_fiberEquiv`: for `f` smooth, the smooth
  sections of `TM` along `f` are, through `fiberEquiv`, the smooth sections of `f^*(TM, J)`;
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_hom_pullback_fiberEquiv_symm_comp_iff`:
  for `f` smooth, a family of linear maps `T_x X → T_{f x} M`, read in `f^*(TM, J)` through the
  inverse of `fiberEquiv`, is a smooth one-form on `X` exactly when it is smooth as a map from
  `TX` to `TM`; in the other direction,
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_hom_pullback_fiberEquiv_comp_iff`: a one-form
  on `X` with values in `f^*(TM, J)` is smooth exactly when its reading in `TM` through
  `fiberEquiv` is smooth as a map from `TX` to `TM`. That reading at a point is
  `TauCeti.SmoothAlmostComplexStructure.fiberEquivComp`, written `J.fiberEquivComp f σ`, with its
  value `fiberEquivComp_apply`;
* `isZeroOneForm_iff_isComplexAntilinear_pullback_fiberEquiv_comp`, in the same namespace: for
  an almost complex structure `j` on `X`, a linear map from `T_x X` to the fibre of `f^*(TM, J)`
  is a `(0,1)`-form exactly when its reading in `TM` through `fiberEquiv` is complex antilinear
  from `(T_x X, j)` to `(T_{f x} M, J)`; and `isZeroOneForm_pullback_fiberEquiv_symm_comp_iff`,
  the same for a linear map `T_x X → T_{f x} M` read in `f^*(TM, J)` through the inverse of
  `fiberEquiv`. So, by
  `TauCeti.SmoothAlmostComplexStructure.complexAntilinearPart_eq_self_of_fiberEquiv`, the reading
  in `TM` through `fiberEquiv` of a `(0,1)`-form with values in `f^*(TM, J)` is its own complex
  antilinear part.

From the criterion for `(0,1)`-forms follows
`TauCeti.SmoothAlmostComplexStructure.isRealCauchyRiemannOperator_pullback_fiberEquiv_symm_comp`:
an operator on the sections of `f^*(TM, J)` of the form
`ξ ↦ (fiberEquiv x)⁻¹ ∘ L (fiberEquiv ∘ ξ) x` is a real Cauchy–Riemann operator
(McDuff–Salamon, Definition C.1.5) once `L` takes complex antilinear values, is additive on
sections differentiable at a point, and satisfies a Leibniz rule with remainder
`½ J (dg (j v) • η x - dg v • J η x)`. Linearized Cauchy–Riemann operators read in charts have
this form. Its proof adapts the proof of Tau Ceti's
`TauCeti.isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator`, which is the case of
Tau Ceti's linearization of a pseudoholomorphic curve on a Riemann surface. Its additivity step,
which needs `f` to be `C¹` only at the point, is the lemma
`TauCeti.SmoothAlmostComplexStructure.pullback_fiberEquiv_symm_comp_add`, adapted from the same
proof.

The last two translations give `TauCeti.SmoothAlmostComplexStructure.pullbackFormSection`,
written `J.pullbackFormSection G f s hs`: for `f` smooth and a family `s` of real linear maps
`T_x X → T_{f x} M` that is smooth as a map from `TX` to `TM`, the smooth one-form
`x ↦ (fiberEquiv x)⁻¹ ∘ s x` with values in `f^*(TM, J)`, whose values `fiberEquivComp` reads
back as `s` (`fiberEquivComp_pullbackFormSection`). It comes with its reading through
`fiberEquiv`, its extensionality, its `(0,1)` criterion, and its additivity, homogeneity and zero.
`pullbackFormSectionₗ` is the same construction for a family of linear maps
`P →ₗ[ℝ] (T_x X →L[ℝ] T_{f x} M)`, as a real linear map from `P` into the smooth one-forms.

Finally, a complex bundle chart of `f^*(TM, J)` can be read in one fixed trivialization of `TM`:
`contMDiffOn_continuousLinearMapAt_comp_pullbackFiberEquivModel_comp_symmL`, in the same namespace,
says that, for `f` smooth, the family `x ↦ e'_{f x} ∘ fiberEquiv x ∘ e_x⁻¹` of real linear maps
`G → E'` is smooth where it is defined, for the trivialization `e` of `f^*(TM, J)` at a point
`c : X` and the trivialization `e'` of `TM` at a point `y₀ : M`. Its reading in a chart of a
finite bundle atlas `A` of `f^*(TM, J)`, at the point `(A.chart i).symm y`, is `C^∞` in `y` on
the chart image
(`contDiffOn_continuousLinearMapAt_comp_pullbackFiberEquivModel_comp_symmL_chart_symm`). The
first proof applies the family to a fixed vector, as Tau Ceti's
`TauCeti.continuousOn_continuousLinearMapAt_comp_symmL` does for continuity; the second composes
with the inverse chart, as Tau Ceti's `TauCeti.FiniteBundleAtlas.contDiffOn_coord` does for
sections.

## Implementation notes

`pullbackFiberEquivModel` is Tau Ceti's `Bundle.ContinuousComplexStructure.fiberEquiv` with its
codomain, the fibre of the pullback of `TM`, written as `E'`. The two are the same type only
after unfolding `Bundle.Pullback`, and a composition whose stated codomain differs from the
inferred one in this way cannot be rewritten with `ContinuousLinearMap.comp_apply`. So a map
into `E'` built from a fibre of `f^*(TM, J)` is best composed with this equivalence.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Definition C.1.5.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C, §C.6.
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

section FiberEquivComp

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- **A linear map into a fibre of `f^*(TM, J)`, read in `TM`.** For a continuous map `f : X → M`
and a real linear map `σ` from `V` to the fibre of `f^*(TM, J)` at `x`, this is the real linear
map `fiberEquiv x ∘ σ` from `V` to `T_{f x} M`. For `V = T_x X` it reads in `TM` the value at `x`
of a one-form with values in `f^*(TM, J)`; `pullbackFormSection` goes the other way. -/
def fiberEquivComp (J : SmoothAlmostComplexStructure I M) (f : K) {x : X}
    (σ : V →L[ℝ] (J.pullbackComplexStructure f).Fiber x) : V →L[ℝ] TangentSpace I (f x) :=
  ((J.pullbackComplexStructure f).fiberEquiv x :
    _ →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x).comp σ

/-- `fiberEquivComp` is the composite of `fiberEquiv x` with `σ`, as a continuous linear map into
the fibre of the pull-back of `TM` at `x`. -/
theorem fiberEquivComp_def (J : SmoothAlmostComplexStructure I M) (f : K) {x : X}
    (σ : V →L[ℝ] (J.pullbackComplexStructure f).Fiber x) :
    J.fiberEquivComp f σ = ((J.pullbackComplexStructure f).fiberEquiv x :
      _ →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x).comp σ :=
  (rfl)

/-- `fiberEquivComp` sends `v` to `fiberEquiv x (σ v)`. -/
@[simp]
theorem fiberEquivComp_apply (J : SmoothAlmostComplexStructure I M) (f : K) {x : X}
    (σ : V →L[ℝ] (J.pullbackComplexStructure f).Fiber x) (v : V) :
    J.fiberEquivComp f σ v = (J.pullbackComplexStructure f).fiberEquiv x (σ v) :=
  (rfl)

/-- `fiberEquivComp` of the zero map is zero. -/
@[simp]
theorem fiberEquivComp_zero (J : SmoothAlmostComplexStructure I M) (f : K) {x : X} :
    J.fiberEquivComp f (0 : V →L[ℝ] (J.pullbackComplexStructure f).Fiber x) = 0 :=
  ContinuousLinearMap.comp_zero _

/-- `fiberEquivComp` undoes the composition with the inverse of `fiberEquiv`. -/
@[simp]
theorem fiberEquivComp_fiberEquiv_symm_comp (J : SmoothAlmostComplexStructure I M) (f : K)
    {x : X} (s : V →L[ℝ] TangentSpace I (f x)) :
    J.fiberEquivComp f ((((J.pullbackComplexStructure f).fiberEquiv x).symm :
      ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] (J.pullbackComplexStructure f).Fiber x).comp s) =
      s :=
  ContinuousLinearMap.ext fun _ ↦ ((J.pullbackComplexStructure f).fiberEquiv x).apply_symm_apply _

/-- Composing `fiberEquivComp f σ` with the inverse of `fiberEquiv` gives back `σ`. -/
@[simp]
theorem fiberEquiv_symm_comp_fiberEquivComp (J : SmoothAlmostComplexStructure I M) (f : K)
    {x : X} (σ : V →L[ℝ] (J.pullbackComplexStructure f).Fiber x) :
    (((J.pullbackComplexStructure f).fiberEquiv x).symm :
      ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] (J.pullbackComplexStructure f).Fiber x).comp
        (J.fiberEquivComp f σ) = σ :=
  ContinuousLinearMap.ext fun v ↦
    ((J.pullbackComplexStructure f).fiberEquiv x).symm_apply_apply (σ v)

end FiberEquivComp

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

/-- For a smooth map `f : X → M` and a one-form `σ` on `X` with values in `f^*(TM, J)`, `σ` is
smooth exactly when its reading `fiberEquivComp` in `TM` is smooth as a map of total spaces
from `TX` to `TM`: `v ↦ (f x, fiberEquiv x (σ x v))`, where `x` is the base point of `v`. -/
theorem contMDiff_hom_pullback_fiberEquiv_comp_iff
    [FiniteDimensional ℝ E'] [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] (J : SmoothAlmostComplexStructure I M)
    {f : K} (hf : ContMDiff IX I ∞ f)
    (σ : ∀ x, TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x) :
    ContMDiff IX (IX.prod 𝓘(ℝ, EX →L[ℝ] G)) ∞ (fun x ↦
      TotalSpace.mk' (EX →L[ℝ] G)
        (E := fun x ↦ TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x) x (σ x)) ↔
      ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
        (⟨f v.proj, J.fiberEquivComp f (σ v.proj) v.snd⟩ : TangentBundle I M) :=
  Iff.trans (Eq.to_iff (congrArg _ (funext fun x ↦ congrArg (TotalSpace.mk' (EX →L[ℝ] G) x)
      (J.fiberEquiv_symm_comp_fiberEquivComp f (σ x)).symm)))
    (J.contMDiff_hom_pullback_fiberEquiv_symm_comp_iff G hf fun x ↦ J.fiberEquivComp f (σ x))

/-- For an almost complex structure `j` on `X` and a continuous map `f : X → M`, a real linear map
`σ` from `T_x X` to the fibre of `f^*(TM, J)` at `x` is a `(0,1)`-form exactly when its reading
`fiberEquivComp` in `TM` is complex antilinear from `T_x X` with `j` to `T_{f x} M` with `J`. -/
theorem isZeroOneForm_iff_isComplexAntilinear_pullback_fiberEquiv_comp
    [IsManifold IX ∞ X] (J : SmoothAlmostComplexStructure I M)
    (j : SmoothAlmostComplexStructure IX X) (f : K) {x : X}
    (σ : TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x) :
    j.IsZeroOneForm σ ↔
      IsComplexAntilinear (j.almostComplexStructureAt x).toLinearMap
        (J.almostComplexStructureAt (f x)).toLinearMap (J.fiberEquivComp f σ).toLinearMap := by
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · have h :=
      ((J.pullbackComplexStructure f).isComplexLinear_fiberEquiv x).comp_isComplexAntilinear
        ((isZeroOneForm_iff_isComplexAntilinear σ).1 hσ)
    rw [pullbackComplexStructure_apply] at h
    rw [almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap]
    refine isComplexAntilinear_of_apply fun v ↦ ?_
    have hv := h.apply v
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hv
    rw [ContinuousLinearMap.coe_coe, fiberEquivComp_apply, fiberEquivComp_apply]
    -- `hv` and the goal differ only in the type of the vector, the fibre of the pull-back of
    -- `TM` at `x` or the tangent space at `f x`; both are `E'`.
    exact hv
  · refine isZeroOneForm_iff.2 fun v ↦ (J.pullbackComplexStructure f).fiberEquiv x |>.injective ?_
    have hv := hσ.apply v
    rw [almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe, fiberEquivComp_apply, fiberEquivComp_apply] at hv
    rw [map_neg, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul,
      pullbackComplexStructure_apply]
    -- The two sides differ from `hv` only in the type of the vector, the fibre of the pull-back
    -- of `TM` at `x` or the tangent space at `f x`; both are `E'`.
    exact hv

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
  rw [J.isZeroOneForm_iff_isComplexAntilinear_pullback_fiberEquiv_comp,
    fiberEquivComp_fiberEquiv_symm_comp]

/-- **A `(0,1)`-form with values in `f^*(TM, J)` is its own antilinear part, read in `TM`.**
Take `σ`, a `(0,1)`-form at `x` for `j` with values in the fibre of `f^*(TM, J)`. Then the complex
antilinear part of its reading `fiberEquivComp` in `TM`, from `T_x X` with `j` to `T_{f x} M`
with `J`, is that reading. -/
theorem complexAntilinearPart_eq_self_of_fiberEquiv [IsManifold IX ∞ X]
    (J : SmoothAlmostComplexStructure I M) (j : SmoothAlmostComplexStructure IX X) (f : K)
    {x : X} {σ : TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x}
    (hσ : j.IsZeroOneForm σ) :
    complexAntilinearPart (j.almostComplexStructureAt x).toLinearMap
      (J.almostComplexStructureAt (f x)).toLinearMap (J.fiberEquivComp f σ).toLinearMap =
        (J.fiberEquivComp f σ).toLinearMap :=
  ((J.isZeroOneForm_iff_isComplexAntilinear_pullback_fiberEquiv_comp j f σ).1 hσ
    ).complexAntilinearPart_eq (AlmostComplexStructure.square_neg _)

variable [FiniteDimensional ℝ E'] [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]

/-- **Additivity of an operator read in `TM` along `f` through `fiberEquiv`.** Let `f` be `C¹`
at `x`, and let `L` send each section `η` of `TM` along `f` to a family of real linear maps
`T_y X → T_{f y} M`, additive at `x` on sections differentiable at `x`. Then the operator
`ξ ↦ (fiberEquiv x)⁻¹ ∘ L (fiberEquiv ∘ ξ) x` is additive at `x` on sections of `f^*(TM, J)` that
are differentiable at `x` in the charts of the complex bundle. -/
theorem pullback_fiberEquiv_symm_comp_add (J : SmoothAlmostComplexStructure I M) {f : K} {x : X}
    (hf : ContMDiffAt IX I 1 f x)
    (L : (Π x, ((f : X → M) *ᵖ (TangentSpace I)) x) →
      Π x, TangentSpace IX x →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x)
    (hadd : ∀ {η η' : Π x, ((f : X → M) *ᵖ (TangentSpace I)) x},
      MDifferentiableAt IX (IX.prod 𝓘(ℝ, E'))
        (fun y ↦ TotalSpace.mk' E' (E := (f : X → M) *ᵖ (TangentSpace I)) y (η y)) x →
      MDifferentiableAt IX (IX.prod 𝓘(ℝ, E'))
        (fun y ↦ TotalSpace.mk' E' (E := (f : X → M) *ᵖ (TangentSpace I)) y (η' y)) x →
      L (η + η') x = L η x + L η' x)
    {ξ ξ' : Π x, (J.pullbackComplexStructure f).Fiber x}
    (hξ : MDifferentiableAt IX (IX.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ξ y)) x)
    (hξ' : MDifferentiableAt IX (IX.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ξ' y)) x) :
    (((J.pullbackComplexStructure f).fiberEquiv x).symm :
        ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] (J.pullbackComplexStructure f).Fiber x).comp
          (L (fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y ((ξ + ξ') y)) x) =
      (((J.pullbackComplexStructure f).fiberEquiv x).symm :
        ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] (J.pullbackComplexStructure f).Fiber x).comp
          (L (fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y (ξ y)) x) +
      (((J.pullbackComplexStructure f).fiberEquiv x).symm :
        ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] (J.pullbackComplexStructure f).Fiber x).comp
          (L (fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y (ξ' y)) x) := by
  have hsum : (fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y ((ξ + ξ') y)) =
      (fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y (ξ y)) +
        fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y (ξ' y) :=
    funext fun y ↦ map_add _ _ _
  rw [hsum, hadd (J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G hf hξ)
    (J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G hf hξ'),
    ContinuousLinearMap.comp_add]

/-- **An operator read in `TM` along `f` through `fiberEquiv` is a real Cauchy–Riemann operator**
under three conditions on its reading. Given `j`, a smooth almost complex structure of `X`, let
`f` be `C¹`, and let `L` send each section `η` of `TM` along `f` to a family of real linear maps
`T_x X → T_{f x} M`. Suppose that

* each `L η x` is complex antilinear from `(T_x X, j x)` to `(T_{f x} M, J (f x))`;
* `L` is additive at `x` on sections differentiable at `x`;
* for `g : X → ℝ` and `η` differentiable at `x`, `L (g • η) x v - g x • L η x v` equals
  `½ J (dg (j v) • η x - dg v • J η x)`.

Then the operator `ξ ↦ (x ↦ (fiberEquiv x)⁻¹ ∘ L (fiberEquiv ∘ ξ) x)` on the sections of the
complex bundle `f^*(TM, J)` is a real Cauchy–Riemann operator for `j`. -/
theorem isRealCauchyRiemannOperator_pullback_fiberEquiv_symm_comp [IsManifold IX ∞ X]
    (J : SmoothAlmostComplexStructure I M) (j : SmoothAlmostComplexStructure IX X) {f : K}
    (hf : ContMDiff IX I 1 f)
    (L : (Π x, ((f : X → M) *ᵖ (TangentSpace I)) x) →
      Π x, TangentSpace IX x →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x)
    (hanti : ∀ η x, IsComplexAntilinear (j.toEndomorphism x).toLinearMap
      (J.toEndomorphism (f x)).toLinearMap (L η x).toLinearMap)
    (hadd : ∀ {η η' : Π x, ((f : X → M) *ᵖ (TangentSpace I)) x} {x : X},
      MDifferentiableAt IX (IX.prod 𝓘(ℝ, E'))
        (fun y ↦ TotalSpace.mk' E' (E := (f : X → M) *ᵖ (TangentSpace I)) y (η y)) x →
      MDifferentiableAt IX (IX.prod 𝓘(ℝ, E'))
        (fun y ↦ TotalSpace.mk' E' (E := (f : X → M) *ᵖ (TangentSpace I)) y (η' y)) x →
      L (η + η') x = L η x + L η' x)
    (hleibniz : ∀ {g : X → ℝ} {η : Π x, ((f : X → M) *ᵖ (TangentSpace I)) x} {x : X},
      MDifferentiableAt IX 𝓘(ℝ, ℝ) g x →
      MDifferentiableAt IX (IX.prod 𝓘(ℝ, E'))
        (fun y ↦ TotalSpace.mk' E' (E := (f : X → M) *ᵖ (TangentSpace I)) y (η y)) x →
      ∀ v, L (fun y ↦ g y • η y) x v - g x • L η x v =
        (2⁻¹ : ℝ) • (J.toEndomorphism (f x) (mvfderiv IX g x (j x v) • η x) -
          J.toEndomorphism (f x) (mvfderiv IX g x v • J.toEndomorphism (f x) (η x)))) :
    IsRealCauchyRiemannOperator G j fun ξ x ↦
      (((J.pullbackComplexStructure f).fiberEquiv x).symm :
        ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] (J.pullbackComplexStructure f).Fiber x).comp
          (L (fun y ↦ (J.pullbackComplexStructure f).fiberEquiv y (ξ y)) x) := by
  set Jf := J.pullbackComplexStructure f
  -- Reading the operator back through `fiberEquiv` gives `L`.
  have happly (η : Π x, ((f : X → M) *ᵖ (TangentSpace I)) x) (x : X) (v : TangentSpace IX x) :
      Jf.fiberEquiv x (((Jf.fiberEquiv x).symm :
        ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] Jf.Fiber x).comp (L η x) v) = L η x v :=
    (Jf.fiberEquiv x).apply_symm_apply _
  -- A section of `f^*(TM, J)` differentiable in its complex charts is differentiable in `f *ᵖ TM`.
  have hdiff {ξ : Π x, Jf.Fiber x} {x : X}
      (hξ : MDifferentiableAt IX (IX.prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ξ y)) x) :=
    J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G (hf x) hξ
  refine ⟨fun ξ x ↦ ?_, fun {ξ ξ' x} hξ hξ' ↦ ?_, fun {ξ g x} hξ hg ↦ ?_⟩
  · refine (isZeroOneForm_pullback_fiberEquiv_symm_comp_iff J j f _).2 ?_
    rw [almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap]
    exact hanti _ x
  · exact pullback_fiberEquiv_symm_comp_add G J (hf x) L hadd hξ hξ'
  · -- Both sides are `g x • L ξ v + ½ (dg v • ξ x + dg (j v) • J ξ x)`, since `J² = -1`.
    have hsmul : (fun y ↦ Jf.fiberEquiv y ((g • ξ) y)) = fun y ↦ g y • Jf.fiberEquiv y (ξ y) :=
      funext fun y ↦ by rw [Pi.smul_apply', map_smul]
    refine ContinuousLinearMap.ext fun v ↦ (Jf.fiberEquiv x).injective ?_
    have hL := hleibniz hg (hdiff hξ) v
    rw [← pullbackComplexStructure_apply J f x] at hL
    simp only [add_apply, smul_apply, map_add, map_smul,
      happly, Bundle.ContinuousComplexStructure.fiberEquiv_dbarSMulRight_apply, hsmul]
    rw [← sub_eq_iff_eq_add', hL]
    -- With `T = J (f x)` acting on the fibre of `f *ᵖ TM`, the two sides are
    -- `½ (T (b • u) - T (a • T u))` and `½ (a • u + b • T u)`, which agree since `T² = -1`.
    have key (T : ((f : X → M) *ᵖ (TangentSpace I)) x →L[ℝ] ((f : X → M) *ᵖ (TangentSpace I)) x)
        (hT : ∀ u, T (T u) = -u) (a b : ℝ) (u : ((f : X → M) *ᵖ (TangentSpace I)) x) :
        (2⁻¹ : ℝ) • (T (b • u) - T (a • T u)) = (2⁻¹ : ℝ) • (a • u + b • T u) := by
      rw [map_smul, map_smul, hT]
      module
    exact key _ (Jf.apply_apply x) _ _ _

section PullbackFormSection

variable [IsManifold IX ∞ X] [FiniteDimensional ℝ EX]

/-- **A one-form along a smooth map, read in `f^*(TM, J)`.** For a smooth map `f : X → M` and a
family `s` of real linear maps `T_x X → T_{f x} M` such that the map of total spaces
`v ↦ (f x, s x v)` from `TX` to `TM` is smooth, where `x` is the base point of `v`, this is the
smooth one-form `x ↦ (fiberEquiv x)⁻¹ ∘ s x` on `X` with values in `f^*(TM, J)`. -/
def pullbackFormSection (J : SmoothAlmostComplexStructure I M) (f : C^∞⟮IX, X; I, M⟯)
    (s : ∀ x, TangentSpace IX x →L[ℝ] TangentSpace I (f x))
    (hs : ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
      (⟨f v.proj, s v.proj v.snd⟩ : TangentBundle I M)) :
    Cₛ^∞⟮IX; EX →L[ℝ] G, fun x ↦
      TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x⟯ :=
  ⟨_, (J.contMDiff_hom_pullback_fiberEquiv_symm_comp_iff G f.contMDiff s).2 hs⟩

variable {G} {J : SmoothAlmostComplexStructure I M} {f : C^∞⟮IX, X; I, M⟯}
  {s s' : ∀ x, TangentSpace IX x →L[ℝ] TangentSpace I (f x)}
  {hs : ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
    (⟨f v.proj, s v.proj v.snd⟩ : TangentBundle I M)}
  {hs' : ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
    (⟨f v.proj, s' v.proj v.snd⟩ : TangentBundle I M)}

/-- `pullbackFormSection`, read in `TM` through `fiberEquiv`, is the family it is built from. -/
@[simp]
theorem fiberEquiv_pullbackFormSection_apply (x : X) (v : TangentSpace IX x) :
    (J.pullbackComplexStructure f).fiberEquiv x (J.pullbackFormSection G f s hs x v) = s x v :=
  ((J.pullbackComplexStructure f).fiberEquiv x).apply_symm_apply _

/-- The values of `pullbackFormSection` of `s`, read in `TM` by `fiberEquivComp`, are those of
`s`. -/
@[simp]
theorem fiberEquivComp_pullbackFormSection (x : X) :
    J.fiberEquivComp f (J.pullbackFormSection G f s hs x) = s x :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [fiberEquivComp_apply, fiberEquiv_pullbackFormSection_apply]

/-- A smooth form `σ` is `pullbackFormSection` of `s` exactly when `σ`, read in `TM` through
`fiberEquiv`, is `s`. -/
theorem pullbackFormSection_eq_iff {σ : Cₛ^∞⟮IX; EX →L[ℝ] G, fun x ↦
      TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x⟯} :
    J.pullbackFormSection G f s hs = σ ↔
      ∀ x v, (J.pullbackComplexStructure f).fiberEquiv x (σ x v) = s x v := by
  refine ⟨fun hσ x v ↦ by rw [← hσ, fiberEquiv_pullbackFormSection_apply], fun hσ ↦ ?_⟩
  refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦
    ((J.pullbackComplexStructure f).fiberEquiv x).injective ?_
  rw [fiberEquiv_pullbackFormSection_apply, hσ]

/-- For an almost complex structure `j` on `X`, a value of `pullbackFormSection` of `s` is a
`(0,1)`-form exactly when the corresponding value of `s` is complex antilinear from `(T_x X, j)`
to `(T_{f x} M, J)`. -/
theorem isZeroOneForm_pullbackFormSection_iff (j : SmoothAlmostComplexStructure IX X) (x : X) :
    j.IsZeroOneForm (J.pullbackFormSection G f s hs x) ↔
      IsComplexAntilinear (j.almostComplexStructureAt x).toLinearMap
        (J.almostComplexStructureAt (f x)).toLinearMap (s x).toLinearMap :=
  J.isZeroOneForm_pullback_fiberEquiv_symm_comp_iff j f (s x)

/-- `pullbackFormSection` is additive in the family it is built from. -/
theorem pullbackFormSection_add
    {hss' : ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
      (⟨f v.proj, (s + s') v.proj v.snd⟩ : TangentBundle I M)} :
    J.pullbackFormSection G f (s + s') hss' =
      J.pullbackFormSection G f s hs + J.pullbackFormSection G f s' hs' :=
  ContMDiffSection.ext fun _ ↦ ContinuousLinearMap.comp_add _ _ _

/-- `pullbackFormSection` commutes with real scalar multiplication of the family it is built
from. -/
theorem pullbackFormSection_smul (c : ℝ)
    {hcs : ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
      (⟨f v.proj, (c • s) v.proj v.snd⟩ : TangentBundle I M)} :
    J.pullbackFormSection G f (c • s) hcs = c • J.pullbackFormSection G f s hs :=
  ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦
    map_smul ((J.pullbackComplexStructure f).fiberEquiv x).symm c (s x v)

/-- `pullbackFormSection` of the zero family is the zero form. -/
@[simp]
theorem pullbackFormSection_zero
    {h0 : ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
      (⟨f v.proj, (0 : ∀ x, TangentSpace IX x →L[ℝ] TangentSpace I (f x)) v.proj v.snd⟩ :
        TangentBundle I M)} :
    J.pullbackFormSection G f 0 h0 = 0 :=
  ContMDiffSection.ext fun _ ↦ ContinuousLinearMap.comp_zero _

/-- `pullbackFormSection` of a family that is zero is the zero form. -/
theorem pullbackFormSection_eq_zero (h : s = 0) : J.pullbackFormSection G f s hs = 0 := by
  subst h
  exact pullbackFormSection_zero

variable (J G f) in
/-- **A linear family of one-forms along a smooth map, read in `f^*(TM, J)`.** For a real vector
space `P` and, at each `x`, a real linear map `T x` from `P` to the real linear maps
`T_x X → T_{f x} M`, such that for each `q` the family `x ↦ T x q` is smooth in the sense of
`pullbackFormSection`, the real linear map `q ↦ pullbackFormSection (x ↦ T x q)` into the smooth
`f^*(TM, J)`-valued one-forms on `X`. -/
def pullbackFormSectionₗ {P : Type*} [AddCommMonoid P] [Module ℝ P]
    (T : ∀ x, P →ₗ[ℝ] TangentSpace IX x →L[ℝ] TangentSpace I (f x))
    (hT : ∀ q, ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
      (⟨f v.proj, T v.proj q v.snd⟩ : TangentBundle I M)) :
    P →ₗ[ℝ] Cₛ^∞⟮IX; EX →L[ℝ] G, fun x ↦
      TangentSpace IX x →L[ℝ] (J.pullbackComplexStructure f).Fiber x⟯ where
  toFun q := J.pullbackFormSection G f (fun x ↦ T x q) (hT q)
  map_add' q q' := by
    have h := hT (q + q')
    simp_rw [map_add] at h
    rw [← pullbackFormSection_add (hss' := h)]
    congr 1
    exact funext fun x ↦ map_add (T x) q q'
  map_smul' c q := by
    have h := hT (c • q)
    simp_rw [map_smul] at h
    rw [RingHom.id_apply, ← pullbackFormSection_smul c (hcs := h)]
    congr 1
    exact funext fun x ↦ map_smul (T x) c q

variable {P : Type*} [AddCommMonoid P] [Module ℝ P]
  {T : ∀ x, P →ₗ[ℝ] TangentSpace IX x →L[ℝ] TangentSpace I (f x)}
  {hT : ∀ q, ContMDiff IX.tangent I.tangent ∞ fun v : TangentBundle IX X ↦
    (⟨f v.proj, T v.proj q v.snd⟩ : TangentBundle I M)}

/-- `pullbackFormSectionₗ` at `q` is `pullbackFormSection` of `x ↦ T x q`. -/
@[simp]
theorem pullbackFormSectionₗ_apply (q : P) :
    J.pullbackFormSectionₗ G f T hT q = J.pullbackFormSection G f (fun x ↦ T x q) (hT q) :=
  (rfl)

/-- `pullbackFormSectionₗ` at `q`, read in `TM` through `fiberEquiv`, is `x ↦ T x q`. Unlike
`pullbackFormSectionₗ_apply`, this applies where the domain `P` is written in another form. -/
theorem fiberEquiv_pullbackFormSectionₗ_apply (q : P) (x : X) (v : TangentSpace IX x) :
    (J.pullbackComplexStructure f).fiberEquiv x (J.pullbackFormSectionₗ G f T hT q x v) =
      T x q v := by
  rw [pullbackFormSectionₗ_apply, fiberEquiv_pullbackFormSection_apply]

/-- For an almost complex structure `j` on `X`, a value of `pullbackFormSectionₗ` at `q` is a
`(0,1)`-form exactly when `T x q` is complex antilinear from
`(T_x X, j)` to `(T_{f x} M, J)`. -/
theorem isZeroOneForm_pullbackFormSectionₗ_apply_iff (j : SmoothAlmostComplexStructure IX X)
    (q : P) (x : X) :
    j.IsZeroOneForm (J.pullbackFormSectionₗ G f T hT q x) ↔
      IsComplexAntilinear (j.almostComplexStructureAt x).toLinearMap
        (J.almostComplexStructureAt (f x)).toLinearMap (T x q).toLinearMap :=
  isZeroOneForm_pullbackFormSection_iff (hs := hT q) j x

end PullbackFormSection

section FixedTrivialization

/-- **A complex bundle chart of `f^*(TM, J)`, read in a fixed trivialization of `TM`, is smooth.**
For a smooth map `f : X → M`, a point `c : X` and a point `y₀ : M`, the family of real linear maps
`G → E'` sending `x` to the inverse at `x` of the trivialization of `f^*(TM, J)` at `c`, followed
by `pullbackFiberEquivModel` and by the trivialization of `TM` at `y₀` at the point `f x`, is
smooth on the set of points `x` of the base set of the first trivialization with `f x` in the base
set of the second. -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullbackFiberEquivModel_comp_symmL
    (J : SmoothAlmostComplexStructure I M) {f : K} (hf : ContMDiff IX I ∞ f) (c : X) (y₀ : M) :
    ContMDiffOn IX 𝓘(ℝ, G →L[ℝ] E') ∞
      (fun x ↦ (trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ (f x) ∘L
        (J.pullbackFiberEquivModel f x : _ →L[ℝ] E') ∘L
          (trivializationAt G (J.pullbackComplexStructure f).Fiber c).symmL ℝ x)
      ((trivializationAt G (J.pullbackComplexStructure f).Fiber c).baseSet ∩
        f ⁻¹' (trivializationAt E' (TangentSpace I) y₀).baseSet) := by
  have hJ (x : X) := J.contMDiffAt_pullbackComplexStructure (hf x)
  have := Bundle.Pullback.contMDiffVectorBundle (F := E') (E := TangentSpace I) hf
  have := (J.pullbackComplexStructure f).contMDiffVectorBundle_fiber G (n := ∞) hJ
  set eG := trivializationAt G (J.pullbackComplexStructure f).Fiber c
  set e' := trivializationAt E' (TangentSpace I) y₀
  intro x hx
  -- Since `G` is finite-dimensional, it suffices to apply the family to a fixed vector `v`: the
  -- section `x ↦ eG⁻¹ x v` of `f^*(TM, J)`, read in `TM` through `fiberEquiv`, then in `e'`.
  refine contMDiffWithinAt_clm_apply.2 fun v ↦ ?_
  have hs : ContMDiffWithinAt IX (IX.prod 𝓘(ℝ, G)) ∞
      (fun x ↦ TotalSpace.mk' G x (eG.symmL ℝ x v)) (eG.baseSet ∩ f ⁻¹' e'.baseSet) x :=
    eG.contMDiffOn_section_symmL Set.inter_subset_left contMDiffOn_const x hx
  have h := ((Bundle.Pullback.contMDiffWithinAt_iff f (hf x)).1
    ((J.pullbackComplexStructure f).contMDiffWithinAt_section_fiberEquiv G
      (hJ x).contMDiffWithinAt hs)).2
  -- `by exact` postpones the membership proof until the map read in `e'` is known.
  refine ((e'.contMDiffWithinAt_iff (IB := I) (by exact e'.mem_source.2 hx.2)).1 h).2.congr_of_mem
    (fun y hy ↦ (e'.continuousLinearMapAt_apply_of_mem ℝ hy.2 _).trans ?_) hx
  -- The two sides differ only by the unfolding of `pullbackFiberEquivModel`, of the composition,
  -- and of the point of `TM` over `f y` that `Pullback.lift` gives; the intermediate space of the
  -- composition is `E'` on one side and `T_{f y} M` on the other, so `rw` does not apply.
  rfl

end FixedTrivialization

end Translations

section FiniteBundleAtlas

open scoped VectorBundle.ComplexToReal

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [ChartedSpace EX X]
  [IsManifold 𝓘(ℝ, EX) ∞ X]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [FiniteDimensional ℝ E'] [Fact (Module.finrank ℝ E' = 2 * Module.finrank ℂ G)]

/-- **A bundle chart of `f^*(TM, J)` from a finite bundle atlas, read in a fixed trivialization of
`TM`, is smooth in the chart coordinates.** For a smooth map `f : X → M`, a finite bundle atlas `A`
of `f^*(TM, J)`, a chart index `i` and a point `y₀ : M`, the family of real linear maps `G → E'`
of `contMDiffOn_continuousLinearMapAt_comp_pullbackFiberEquivModel_comp_symmL` for the
trivialization `A.triv i`, taken at the point `(A.chart i).symm y`, is smooth in `y` on the points
of the chart image `A.image i` whose image under `f` lies in the base set of the trivialization of
`TM` at `y₀`. -/
theorem contDiffOn_continuousLinearMapAt_comp_pullbackFiberEquivModel_comp_symmL_chart_symm
    (J : SmoothAlmostComplexStructure I M) {f : K} (hf : ContMDiff 𝓘(ℝ, EX) I ∞ f)
    (A : FiniteBundleAtlas EX X G (J.pullbackComplexStructure f).Fiber) (i : Fin A.n) (y₀ : M) :
    ContDiffOn ℝ ∞
      (fun y ↦ (trivializationAt E' (TangentSpace I) y₀).continuousLinearMapAt ℝ
          (f ((A.chart i).symm y)) ∘L
        (J.pullbackFiberEquivModel f ((A.chart i).symm y) : _ →L[ℝ] E') ∘L
          (A.triv i).symmL ℝ ((A.chart i).symm y))
      (A.image i ∩
        (A.chart i).symm ⁻¹' (f ⁻¹' (trivializationAt E' (TangentSpace I) y₀).baseSet)) :=
  ((J.contMDiffOn_continuousLinearMapAt_comp_pullbackFiberEquivModel_comp_symmL G hf
    (A.center i) y₀).contDiffOn_comp_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _)).mono fun _ hy ↦
    ⟨(A.image_subset_target_inter_preimage_baseSet i hy.1).1,
      (A.image_subset_target_inter_preimage_baseSet i hy.1).2, hy.2⟩

end FiniteBundleAtlas

end TauCeti.SmoothAlmostComplexStructure

end
