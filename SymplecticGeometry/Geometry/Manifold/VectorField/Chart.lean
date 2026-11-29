/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.Regularity
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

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
target, with `mvfderiv`. On a manifold modelled on `E` itself,
`VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas` gives the same value for any
chart of the `C¹` maximal atlas, such as a Darboux chart, which need not be the chart at a point.
For such a chart `e`, `VectorField.mpullback_symm_eventuallyEq_of_eventuallyEq` says that fields
agreeing near a point of its source have coordinate fields agreeing near its image, and
`VectorField.mpullback_symm_eventuallyEq_of_forall_eq_mpullback` that a field which agrees on an
open `U ⊆ e.source` with the pullback of a field `Z` on `E` along `e|U` has coordinate field
equal to `Z` near the image of each point of `U`.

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

section MaximalAtlas

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']

/-- For a chart `e` of the `C¹` maximal atlas of a manifold modelled on `E`, and a point `z` of
its target, the coordinate field of `V` in `e` takes at `z` the value
`de_{e.symm z} (V (e.symm z))`. -/
theorem VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas
    (V : (x : M') → TangentSpace 𝓘(𝕜, E) x) {e : OpenPartialHomeomorph M' E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M') {z : E} (hz : z ∈ e.target) :
    mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V z = mvfderiv 𝓘(𝕜, E) e (e.symm z) (V (e.symm z)) := by
  -- The derivatives of `e.symm` at `z` and of `e` at `e.symm z` are mutually inverse.
  rw [mpullback_apply, ContinuousLinearMap.inverse_eq
    (ContinuousLinearMap.ext (e.mfderiv_symm_apply_mfderiv_apply_of_mem_maximalAtlas he hz))
    (ContinuousLinearMap.ext (e.mfderiv_apply_mfderiv_symm_apply_of_mem_maximalAtlas he hz)),
    mvfderiv_apply_eq_mfderiv_apply]
  -- The two sides differ only in typing `de` with tangent spaces or with `E`, which agree.
  rfl

/-- If two vector fields agree near a point `x` of the source of a partial homeomorphism
`e : M' → E`, their coordinate fields in `e` agree near `e x`. -/
theorem VectorField.mpullback_symm_eventuallyEq_of_eventuallyEq
    {V W : (x : M') → TangentSpace 𝓘(𝕜, E) x} {e : OpenPartialHomeomorph M' E} {x : M'}
    (hx : x ∈ e.source) (h : V =ᶠ[𝓝 x] W) :
    mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V =ᶠ[𝓝 (e x)] mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm W := by
  filter_upwards [e.tendsto_symm hx h.eventually_nhds] with z hz
  rw [mpullback_apply, mpullback_apply, hz.self_of_nhds]

/-- Let `e` be a chart of the `C¹` maximal atlas of a manifold modelled on `E`, `U ⊆ e.source`
open, and `Z` a vector field on `E`. If the vector field `V` agrees on `U` with the pullback of
`Z` along the restriction of `e` to `U`, then the coordinate field of `V` in `e` equals `Z` near
`e x`, for every `x ∈ U`. -/
theorem VectorField.mpullback_symm_eventuallyEq_of_forall_eq_mpullback [IsManifold 𝓘(𝕜, E) 1 M']
    {V : (x : M') → TangentSpace 𝓘(𝕜, E) x} {e : OpenPartialHomeomorph M' E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M') {U : TopologicalSpace.Opens M'}
    (hU : (U : Set M') ⊆ e.source) (Z : (z : E) → TangentSpace 𝓘(𝕜, E) z)
    (hV : ∀ x (hx : x ∈ U), V x = mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) (fun y : U ↦ e y) Z ⟨x, hx⟩)
    {x : M'} (hx : x ∈ U) :
    mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V =ᶠ[𝓝 (e x)] Z := by
  have hΦ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) 1 (fun y : U ↦ e y) :=
    IsLocalDiffeomorphOn.comp_subtypeVal fun y ↦
      e.isLocalDiffeomorphAt_of_mem_maximalAtlas he (hU y.property)
  filter_upwards [e.tendsto_symm (hU hx) (U.isOpen.mem_nhds hx),
    e.open_target.mem_nhds (e.map_source (hU hx))] with z hz hzt
  have h := (hΦ ⟨_, hz⟩).mfderiv_apply_mpullback one_ne_zero Z
  rw [e.right_inv hzt] at h
  rw [mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas V he hzt,
    mvfderiv_apply_eq_mfderiv_apply, hV _ hz]
  exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := U) (f := e) _).symm.trans h

end MaximalAtlas


end
