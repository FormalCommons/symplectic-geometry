/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.Regularity
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv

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

For a chart `e` of the maximal atlas over any boundaryless model,
`VectorField.mpullback_extend_symm_apply_eq_fderiv` relates the coordinate field of `V` in
`e.extend I` to the one in the extended chart at `x`, through the derivative of the transition map
between them. When `e` is `C²` and its source contains `x`, this gives
`MDifferentiableAt.differentiableAt_mpullback_extend_symm` and
`MDifferentiableAt.hasFDerivAt_mpullback_extend_symm`: if `V` is differentiable at `x`, so is its
coordinate field in `e.extend I` at `e.extend I x`. A second derivative of the transition map
enters there, since that derivative is applied to the coordinate field at `x`. For the model `E`
itself, `e.extend 𝓘(𝕜, E)` is `e` (Tau Ceti's `OpenPartialHomeomorph.extend_modelWithCornersSelf`).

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

/-- **Coordinate fields under a change of chart.** On a boundaryless model, let `e` be a chart of
the `C¹` maximal atlas, and `y` a point of its source that lies in the source of the extended chart
`φ` at `x`. Then the coordinate field of `V` in `e.extend I` takes at `e.extend I y` the value at
`φ y` of the coordinate field of `V` in `φ`, mapped by the derivative at `φ y` of the transition
map `e.extend I ∘ φ.symm`. -/
theorem VectorField.mpullback_extend_symm_apply_eq_fderiv (V : (x : M) → TangentSpace I x)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) {y : M}
    (hye : y ∈ e.source) (hyx : y ∈ (extChartAt I x).source) :
    mpullback 𝓘(𝕜, E) I (e.extend I).symm V (e.extend I y) =
      fderiv 𝕜 (e.extend I ∘ (extChartAt I x).symm) (extChartAt I x y)
        (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V (extChartAt I x y)) := by
  set φ := extChartAt I x
  -- The transition map `ψ` from `e` to `φ`, and its inverse `χ`.
  set ψ : E → E := φ ∘ (e.extend I).symm
  set χ : E → E := e.extend I ∘ φ.symm
  set z := e.extend I y
  have hyx' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  have hye' : y ∈ (e.extend I).source := by rwa [e.extend_source]
  have hz : z ∈ (e.extend I).target := (e.extend I).map_source hye'
  have hzy : (e.extend I).symm z = y := (e.extend I).left_inv hye'
  have hψy : ψ z = φ y := by simp only [ψ, Function.comp_apply, hzy]
  rw [← hψy]
  have hφψ : φ.symm (ψ z) = (e.extend I).symm z := by rw [hψy, hzy, φ.left_inv hyx]
  have hχψ : χ (ψ z) = z := by
    simp only [χ, Function.comp_apply, hφψ]
    exact (e.extend I).right_inv hz
  have hψz : ψ z ∈ φ.target := hψy ▸ φ.map_source hyx
  have hez : φ.symm (ψ z) ∈ e.source := by rwa [hφψ, hzy]
  have hψd : HasFDerivAt ψ (fderiv 𝕜 ψ z) z :=
    (((TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm he hye).1
      (contMDiffAt_extChartAt' hyx')).differentiableAt one_ne_zero).hasFDerivAt
  have hχd : HasFDerivAt χ (fderiv 𝕜 χ (ψ z)) (ψ z) := by
    rw [hψy]
    exact (((TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm
      (IsManifold.chart_mem_maximalAtlas x) hyx').1
        (e.contMDiffAt_extend he hye)).differentiableAt one_ne_zero).hasFDerivAt
  -- Near `z`, the inverse of `e.extend I` is the inverse of `φ` after `ψ`.
  have hnear : (e.extend I).target ∩ (e.extend I).symm ⁻¹' φ.source ∈ 𝓝 z :=
    Filter.inter_mem (e.isOpen_extend_target.mem_nhds hz)
      ((e.continuousAt_extend_symm hye).preimage_mem_nhds
        ((isOpen_extChartAt_source x).mem_nhds (by rwa [hzy])))
  have hsymm : HasMFDerivAt 𝓘(𝕜, E) I φ.symm (ψ z) (mfderiv 𝓘(𝕜, E) I φ.symm (ψ z)) :=
    (((contMDiffOn_extChartAt_symm (n := 1) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hψz)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hinv : (mfderiv 𝓘(𝕜, E) I φ.symm (ψ z)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) hψz
    rwa [I.range_eq_univ, mfderivWithin_univ] at h
  have hmf : mfderiv 𝓘(𝕜, E) I (e.extend I).symm z =
      mfderiv 𝓘(𝕜, E) I φ.symm (ψ z) ∘L mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) ψ z := by
    refine ((hsymm.comp z hψd.differentiableAt.mdifferentiableAt.hasMFDerivAt)
      |>.congr_of_eventuallyEq ?_).mfderiv
    filter_upwards [hnear] with z' h
    exact (φ.left_inv h.2).symm
  -- The derivatives of `ψ` and `χ` are mutually inverse.
  have hψχ : fderiv 𝕜 ψ z ∘L fderiv 𝕜 χ (ψ z) = .id 𝕜 E := by
    have hψd' : HasFDerivAt ψ (fderiv 𝕜 ψ z) (χ (ψ z)) := by rwa [hχψ]
    refine (hψd'.comp (ψ z) hχd).unique ((hasFDerivAt_id (ψ z)).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hψz,
      (continuousAt_extChartAt_symm'' hψz).preimage_mem_nhds (e.open_source.mem_nhds hez)]
      with w h1 h2
    simp only [ψ, χ, Function.comp_apply, id]
    rw [(e.extend I).left_inv (by rwa [e.extend_source]), φ.right_inv h1]
  have hχψ' : fderiv 𝕜 χ (ψ z) ∘L fderiv 𝕜 ψ z = .id 𝕜 E := by
    refine (hχd.comp z hψd).unique ((hasFDerivAt_id z).congr_of_eventuallyEq ?_)
    filter_upwards [hnear] with z' h
    simp only [ψ, χ, Function.comp_apply, id]
    rw [φ.left_inv h.2, (e.extend I).right_inv h.1]
  rw [mpullback_apply, hmf, ← hφψ, hinv.inverse_comp_apply_of_left, mfderiv_eq_fderiv,
    ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearMap.inverse_eq hψχ hχψ', mpullback_apply]
  -- The remaining casts `NormedSpace.fromTangentSpace` are the identity of `E`.
  rfl

/-- On a boundaryless model, let `e` be a chart of the `C^n` maximal atlas, with `2 ≤ n`, whose
source contains `x`. If the vector field `V` is differentiable at `x` as a section of the tangent
bundle, its coordinate field `VectorField.mpullback 𝓘(𝕜, E) I (e.extend I).symm V` in the
extended chart `e.extend I` is differentiable at `e.extend I x`. -/
theorem MDifferentiableAt.differentiableAt_mpullback_extend_symm {n : WithTop ℕ∞}
    [IsManifold I n M] (hn : 2 ≤ n) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x) :
    DifferentiableAt 𝕜 (mpullback 𝓘(𝕜, E) I (e.extend I).symm V) (e.extend I x) := by
  set φ := extChartAt I x
  set ψ : E → E := φ ∘ (e.extend I).symm
  set χ : E → E := e.extend I ∘ φ.symm
  have he₁ := IsManifold.maximalAtlas_subset_of_le (one_le_two.trans hn) he
  have hxe : x ∈ (e.extend I).source := by rwa [e.extend_source]
  have hψx : ψ (e.extend I x) = φ x := by
    simp only [ψ, Function.comp_apply, (e.extend I).left_inv hxe]
  -- The coordinate field in the chart at `x`, and the derivative of the transition map from it
  -- to `e`, are differentiable at `φ x`.
  have hY : DifferentiableAt 𝕜 (mpullback 𝓘(𝕜, E) I φ.symm V) (ψ (e.extend I x)) := by
    have h := hV.differentiableAt_mpullbackWithin_extChartAt_symm
    rwa [I.range_eq_univ, mpullbackWithin_univ, ← hψx] at h
  have hχ : DifferentiableAt 𝕜 (fderiv 𝕜 χ) (ψ (e.extend I x)) := by
    rw [hψx]
    refine (((TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source H x)).1
        (e.contMDiffAt_extend he hx)).fderiv_right (m := 1) ?_).differentiableAt one_ne_zero
    simpa [one_add_one_eq_two] using hn
  have hψ : DifferentiableAt 𝕜 ψ (e.extend I x) :=
    ((TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm he hx).1
      contMDiffAt_extChartAt).differentiableAt (zero_lt_one.trans_le (one_le_two.trans hn)).ne'
  -- Near `e.extend I x`, the coordinate field in `e` is `z ↦ dχ_{ψ z} (Y (ψ z))`, where `Y` is the
  -- coordinate field in the chart at `x`.
  refine ((hχ.comp _ hψ).clm_apply (hY.comp _ hψ)).congr_of_eventuallyEq ?_
  filter_upwards [e.isOpen_extend_target.mem_nhds ((e.extend I).map_source hxe),
    (e.continuousAt_extend_symm hx).preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds
      (by rw [(e.extend I).left_inv hxe]; exact mem_extChartAt_source (I := I) x))] with z hz hz'
  have hze : (e.extend I).symm z ∈ e.source := by
    rw [← e.extend_source (I := I)]
    exact (e.extend I).map_target hz
  have h := VectorField.mpullback_extend_symm_apply_eq_fderiv V he₁ hze hz'
  rwa [(e.extend I).right_inv hz] at h

/-- On a boundaryless model, let `e` be a chart of the `C^n` maximal atlas, with `2 ≤ n`, whose
source contains `x`. If the vector field `V` is differentiable at `x` as a section of the tangent
bundle, its coordinate field in the extended chart `e.extend I` has at `e.extend I x` the
derivative `fderiv 𝕜 (VectorField.mpullback 𝓘(𝕜, E) I (e.extend I).symm V) (e.extend I x)`. -/
theorem MDifferentiableAt.hasFDerivAt_mpullback_extend_symm {n : WithTop ℕ∞}
    [IsManifold I n M] (hn : 2 ≤ n) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x) :
    HasFDerivAt (mpullback 𝓘(𝕜, E) I (e.extend I).symm V)
      (fderiv 𝕜 (mpullback 𝓘(𝕜, E) I (e.extend I).symm V) (e.extend I x)) (e.extend I x) :=
  (hV.differentiableAt_mpullback_extend_symm hn he hx).hasFDerivAt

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

end MaximalAtlas

end
