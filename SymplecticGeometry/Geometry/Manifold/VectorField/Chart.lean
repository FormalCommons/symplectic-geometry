/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The coordinate field of a vector field at the centre of its chart

Let `V` be a vector field on a manifold with a boundaryless model `I`, and let `e` be the
extended chart at `x`. The coordinate field of `V` in `e` is the pullback
`VectorField.mpullback 𝓘(𝕜, E) I e.symm V`, a vector field on the model space `E`. This file
gives its first-order data at the chart image `e x`:

* `VectorField.mpullback_extChartAt_symm_self`: its value at `e x` is `V x`;
* `ContMDiffAt.contDiffAt_mpullback_extChartAt_symm`: it is `C^n` at `e x` when `V`, as a section
  of the tangent bundle, is `C^n` at `x`;
* `TauCeti.sectionLinearization_eq_fderiv_mpullback_extChartAt_symm`: its derivative at `e x` is
  Tau Ceti's linearization `TauCeti.sectionLinearization I id V x`;
* `MDifferentiableAt.hasFDerivAt_mpullback_extChartAt_symm`: when `V` is differentiable at `x`,
  it has that derivative at `e x`.

So at a zero `x` of a `C¹` field, the coordinate field is a field on `E` vanishing at `e x` whose
linear part there is the linearization of `V`: the setting of the local theory of a rest point
in a normed space. These statements are Tau Ceti's
`VectorField.mpullbackWithin_extChartAt_symm_self`,
`ContMDiffWithinAt.contDiffWithinAt_mpullbackWithin_extChartAt_symm` and
`MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm` on a boundaryless model,
where the pullback within the model range is the pullback, together with
`TauCeti.sectionLinearization_eq_vectorFieldChartDerivative`. At any point of the chart's
source, Tau Ceti's `VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv` gives the value of
the coordinate field through the derivative of `e`;
`VectorField.mpullback_extChartAt_symm_apply_eq_mvfderiv` is its form at a point of the chart's
target, with `mvfderiv`.

At a zero `x` of `V`, applying a field `A` of endomorphisms of the tangent spaces, continuous at
`x`, composes the linearization with `A x`:
`TauCeti.sectionLinearization_clm_apply_of_eq_zero` says that the linearization of
`y ↦ A y (V y)` at `x` is `A x ∘ L`, with `L` that of `V`, over any model with corners. In the
trivialization of the tangent bundle at `x` this is the product rule at a zero, Tau Ceti's
`TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply`.

Away from the centre, and over any model with corners,
`HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp_mpullbackWithin` says that a curve moving
with the velocity of `V` within a set of times moves, read in the extended chart, with the
coordinate field of `V`. It is Tau Ceti's `HasMFDerivAt.hasDerivAt_extChartAt_comp_mpullbackWithin`
for derivatives within a set, with the same proof, from Tau Ceti's
`HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013), Chapter 8
  (vector fields in coordinates).
-/

public section

open Bundle Set VectorField
open scoped Manifold ContDiff Topology

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {V : (x : M) → TangentSpace I x} {x : M}

/-- On a boundaryless model, the coordinate field of `V` in the extended chart at `x` takes the
value `V x` at the chart image of `x`. -/
theorem VectorField.mpullback_extChartAt_symm_self (V : (x : M) → TangentSpace I x) (x : M) :
    mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V (extChartAt I x x) = V x := by
  simpa [I.range_eq_univ, mpullbackWithin_univ] using mpullbackWithin_extChartAt_symm_self V x

omit [I.Boundaryless] in
/-- Let `A` be a field of endomorphisms of the tangent spaces that is continuous at `x` as a
section of the endomorphism bundle of the tangent bundle, and `V` a vector field, differentiable
at a zero `x`. Then the linearization at `x` of the vector field `y ↦ A y (V y)` is `A x`
composed with the linearization of `V` at `x`. -/
theorem TauCeti.sectionLinearization_clm_apply_of_eq_zero [IsManifold I 1 M]
    {A : (x : M) → TangentSpace I x →L[𝕜] TangentSpace I x}
    (hA : ContinuousAt (fun y ↦ TotalSpace.mk' (E →L[𝕜] E)
      (E := fun y : M ↦ TangentSpace I y →L[𝕜] TangentSpace I y) y (A y)) x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x)
    (hV0 : V x = 0) :
    TauCeti.sectionLinearization (F := E) I id (fun y ↦ A y (V y)) x =
      (A x).comp (TauCeti.sectionLinearization (F := E) I id V x) := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  -- Read in the trivialization at `x`, the field `y ↦ A y (V y)` is `A` in coordinates, which is
  -- continuous at `x`, applied to `V` in coordinates, which vanishes at `x`.
  have hc : ContinuousAt (fun y ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
      (TangentSpace I) x y x y (A y)) x :=
    ((continuousAt_hom_bundle (RingHom.id 𝕜) _).1 hA).2
  have hu0 : (trivializationAt E (TangentSpace I) x ⟨x, V x⟩).2 = 0 := by
    rw [hV0]
    exact congrArg Prod.snd ((trivializationAt E (TangentSpace I) x).zeroSection 𝕜 hx)
  have hf : (fun y ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      x y x y (A y) ((trivializationAt E (TangentSpace I) x ⟨y, V y⟩).2)) =ᶠ[𝓝 x]
      fun y ↦ (trivializationAt E (TangentSpace I) x ⟨y, A y (V y)⟩).2 := by
    filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx] with y hy
    rw [ContinuousLinearMap.inCoordinates_eq hy hy]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Trivialization.continuousLinearEquivAt_apply,
      Trivialization.continuousLinearEquivAt_symm_apply,
      (trivializationAt E (TangentSpace I) x).symm_apply_apply_mk hy]
  simp only [TauCeti.sectionLinearization_def, id_eq]
  rw [TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply hf hc
    ((mdifferentiableAt_section I V).1 hV) hu0]
  ext v
  rw [ContinuousLinearMap.inCoordinates_eq hx hx,
    ← Trivialization.symm_continuousLinearEquivAt_eq' _ hx]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

variable [IsManifold I 1 M]

/-- On a boundaryless model, at a point `u` of the target of the extended chart `e` at `x`, the
coordinate field of `V` in `e` is the image of `V (e.symm u)` under the differential of `e` at
`e.symm u`, written with `mvfderiv`. -/
theorem VectorField.mpullback_extChartAt_symm_apply_eq_mvfderiv (V : (x : M) → TangentSpace I x)
    {u : E} (hu : u ∈ (extChartAt I x).target) :
    mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V u =
      mvfderiv I (extChartAt I x) ((extChartAt I x).symm u) (V ((extChartAt I x).symm u)) := by
  have h := mpullback_extChartAt_symm_apply_eq_mfderiv V ((extChartAt I x).map_target hu)
    (by simp [I.range_eq_univ])
  rw [(extChartAt I x).right_inv hu] at h
  rw [mvfderiv_apply_eq_mfderiv_apply]
  -- The two sides are stated in `E` and in the tangent space at `u`, which is `E`.
  exact h

/-- On a boundaryless model, if the vector field `V` is `C^n` at `x` as a section of the tangent
bundle, its coordinate field in the extended chart at `x` is `C^n` at the chart image of `x`. -/
theorem ContMDiffAt.contDiffAt_mpullback_extChartAt_symm {n : WithTop ℕ∞}
    (hV : ContMDiffAt I I.tangent n (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x) :
    ContDiffAt 𝕜 n (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V) (extChartAt I x x) := by
  have h := hV.contMDiffWithinAt (s := univ).contDiffWithinAt_mpullbackWithin_extChartAt_symm
  rw [I.range_eq_univ, mpullbackWithin_univ, inter_univ, preimage_univ] at h
  exact contDiffWithinAt_univ.1 h

/-- On a boundaryless model, the linearization `TauCeti.sectionLinearization I id V x` of a vector
field `V` at `x` is the derivative, at the chart image of `x`, of the coordinate field of `V` in
the extended chart at `x`. -/
theorem TauCeti.sectionLinearization_eq_fderiv_mpullback_extChartAt_symm
    (V : (x : M) → TangentSpace I x) (x : M) :
    TauCeti.sectionLinearization (F := E) I id V x =
      fderiv 𝕜 (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V) (extChartAt I x x) :=
  ContinuousLinearMap.coe_injective (by
    rw [TauCeti.sectionLinearization_eq_vectorFieldChartDerivative,
      TauCeti.vectorFieldChartDerivative_def])

/-- On a boundaryless model, if the vector field `V` is differentiable at `x` as a section of the
tangent bundle, its coordinate field in the extended chart at `x` has, at the chart image of `x`,
the derivative `TauCeti.sectionLinearization I id V x`, the linearization of `V` at `x`. -/
theorem MDifferentiableAt.hasFDerivAt_mpullback_extChartAt_symm
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x) :
    HasFDerivAt (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V)
      (TauCeti.sectionLinearization (F := E) I id V x) (extChartAt I x x) := by
  have hU := hV.differentiableAt_mpullbackWithin_extChartAt_symm
  rw [I.range_eq_univ, mpullbackWithin_univ] at hU
  rw [TauCeti.sectionLinearization_eq_fderiv_mpullback_extChartAt_symm]
  exact hU.hasFDerivAt

omit [I.Boundaryless] in
/-- Let `e` be the extended chart at `x`. If a curve `γ` has velocity `V (γ t)` within a set `s`
of times at a time `t` with `γ t` in the chart source, then `e ∘ γ` has, within `s` at `t`, the
derivative `mpullbackWithin 𝓘(𝕜, E) I e.symm V (range I) (e (γ t))`, the coordinate field of
`V` at `e (γ t)`. -/
theorem HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp_mpullbackWithin {γ : 𝕜 → M}
    {s : Set 𝕜} {t : 𝕜}
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (V (γ t))))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivWithinAt (extChartAt I x ∘ γ)
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I) (extChartAt I x (γ t)))
      s t := by
  refine (hγ.hasDerivWithinAt_extChartAt_comp hsrc).congr_deriv ?_
  rw [mpullbackWithin_extChartAt_symm_apply V hsrc]
  -- `tangentCoordChange` is by definition this fibre coordinate of the trivialization
  -- (`TangentBundle.trivializationAt_apply`, `tangentCoordChange_def`).
  rfl

end
