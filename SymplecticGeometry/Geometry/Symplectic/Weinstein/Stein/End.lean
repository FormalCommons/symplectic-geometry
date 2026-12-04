/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Flow.TimeChange
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
import SymplecticGeometry.Analysis.Calculus.ConvexBlowUp
import SymplecticGeometry.Geometry.Symplectic.Liouville.TimeChange
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Attachment

/-!
# The end of a Weinstein manifold without critical points

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, with flow `Φ`, whose
critical points all lie in `{f < l}`, and let `κ : ℝ → ℝ` be smooth on `(-∞, c)` and the identity
on `(-∞, l]`, with `κ'` nondecreasing on `(-∞, c)` (that is, `κ` convex there) and `κ' → ∞` at
`c` from the left, such as the reparametrization of
`SymplecticGeometry.exists_contDiffOn_Iio_tendsto_atTop`. On the open sublevel `O_c = {f < c}`
put `τ = log (κ' ∘ f)`. This file shows that the time change `x ↦ Φ (τ x) x` is a smooth
diffeomorphism from `O_c` onto `M`, the identity on `{f ≤ l}`, which pulls the Liouville form
`λ = ι_X ω` back to `(κ' ∘ f) • λ` on `O_c`, since `e ^ τ = κ' ∘ f`.

The diffeomorphism is `TauCeti.globalFlowTimeChangeOpensDiffeomorph`; this file checks its
hypotheses.
* `κ'` equals `1` on `(-∞, l]`, so `κ' ≥ 1` and `τ ≥ 0` on `O_c`; and `τ` is nondecreasing along
  each orbit inside `O_c`, as `f` is and `κ'` is on `(-∞, c)`.
* `0 < 1 + dτ(X)` on `O_c`, since `dτ(X)` is the derivative of `τ` along the orbit, which is
  nonnegative as `τ` is nondecreasing there.
* Along the orbit of `x`, the times `s` with `Φ s x ∈ O_c` form a lower set, since `f` is
  monotone along orbits. It is not empty: the backward orbit of every point enters `{f < c}`
  (`SymplecticGeometry.IsWeinsteinStructure.exists_flow_apply_neg`, as no critical point lies in
  `f ⁻¹' Icc l (f x)`).
* The reparametrization `s ↦ s + τ (Φ s x)` maps these times onto `ℝ`. Going backwards it is at
  most `s + τ (Φ s₀ x)`, which tends to `-∞`. Going forwards, if it stayed below some `y`, then
  `κ'` would stay bounded along the orbit, so the orbit would stay below a level `c' < c` and in
  `O_c` for all later times, where the reparametrization is at least `s` since `τ ≥ 0`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.sublevelOpens`: the open sublevel `{f < c}`.
* `SymplecticGeometry.IsWeinsteinStructure.one_add_mvfderiv_log_deriv_comp_pos` and
  `SymplecticGeometry.IsWeinsteinStructure.surjOn_add_log_deriv_comp_flow`: the hypotheses of the
  time change on `0 < 1 + dτ(X)` and on the reparametrizations of the orbits.
* `SymplecticGeometry.IsWeinsteinStructure.sublevelTimeChangeDiffeomorph`: the time change, as a
  smooth diffeomorphism from `{f < c}` onto `M`, with its value
  (`SymplecticGeometry.IsWeinsteinStructure.sublevelTimeChangeDiffeomorph_apply`).
* `SymplecticGeometry.IsWeinsteinStructure.sublevelTimeChangeDiffeomorph_apply_of_le`: it is the
  identity on `{f ≤ l}`.
* `SymplecticGeometry.IsWeinsteinStructure.mpullback_flow_log_deriv_comp_apply`: the time change
  pulls `λ = ι_X ω` back to `(κ' ∘ f) • λ` on `{f < c}`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Remark 11.16, for the reparametrization by a convex function blowing up at a level. The use of
  a time change by `log (κ' ∘ f)` at the end of a Weinstein manifold follows the maintainer's
  addendum to the proposal on issue #14209 of this repository,
  <https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>.
-/

public section

open Filter Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f) {κ : ℝ → ℝ} {l c : ℝ}
  (hκ : ContDiffOn ℝ (⊤ : ℕ∞) κ (Iio c)) (hκl : ∀ t ≤ l, κ t = t)
  (hmono : MonotoneOn (deriv κ) (Iio c)) (hκc : Tendsto (deriv κ) (𝓝[<] c) atTop)
  (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l)

/-- The open sublevel `{f < c}` of the function of a Weinstein structure. -/
noncomputable def sublevelOpens (c : ℝ) : TopologicalSpace.Opens M :=
  ⟨f ⁻¹' Iio c, isOpen_Iio.preimage hW.isGeneralizedMorse.contMDiff.continuous⟩

omit [T2Space M] in
@[simp]
theorem coe_sublevelOpens (c : ℝ) : (hW.sublevelOpens c : Set M) = f ⁻¹' Iio c :=
  (rfl)

omit [T2Space M] in
@[simp]
theorem mem_sublevelOpens {c : ℝ} {x : M} : x ∈ hW.sublevelOpens c ↔ f x < c :=
  Iff.rfl

/-! ### The time `τ = log (κ' ∘ f)` -/

section Time

include hW hκ hκl hmono

omit [T2Space M] in
/-- The time `log (κ' ∘ f)` is smooth on `{f < c}`. -/
theorem contMDiffOn_log_deriv_comp :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ Real.log (deriv κ (f x))) (hW.sublevelOpens c) :=
  ((hκ.deriv_of_isOpen isOpen_Iio (by simp)).log fun _ ht ↦
    (zero_lt_one.trans_le (one_le_deriv_of_monotoneOn_deriv
      (hκ.differentiableOn (by simp)) hκl hmono ht)).ne').contMDiffOn.comp
    hW.isGeneralizedMorse.contMDiff.contMDiffOn fun _ hx ↦ hx

omit [T2Space M] in
/-- The time `log (κ' ∘ f)` is differentiable at each point of `{f < c}`. -/
theorem mdifferentiableAt_log_deriv_comp {x : M} (hx : f x < c) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun x ↦ Real.log (deriv κ (f x))) x :=
  ((hW.contMDiffOn_log_deriv_comp hκ hκl hmono).contMDiffAt
    ((hW.sublevelOpens c).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

/-- At each point `y` of `{f < c}`, the time `τ = log (κ' ∘ f)` satisfies `0 < 1 + dτ(X)`:
`dτ(X)` is the derivative of `τ` along the orbit of `y`, where `τ` is nondecreasing, as `f` is
nondecreasing along orbits and `κ'` on `(-∞, c)`. -/
theorem one_add_mvfderiv_log_deriv_comp_pos {y : M} (hy : f y < c) :
    0 < 1 + mvfderiv 𝓘(ℝ, E) (fun x ↦ Real.log (deriv κ (f x))) y (X y) := by
  have h := hW.hasDerivAt_comp_flow (t := 0) (y := y)
    (by rw [Flow.map_zero_apply]; exact hW.mdifferentiableAt_log_deriv_comp hκ hκl hmono hy)
  rw [Flow.map_zero_apply] at h
  have hS : {s | f (hW.flow s y) < c} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (hW.isGeneralizedMorse.contMDiff.continuous.comp
      (hW.isMIntegralCurve_flow y).continuous) continuous_const).mem_nhds
      (show f (hW.flow 0 y) < c by rwa [Flow.map_zero_apply])
  have hm : MonotoneOn (fun s ↦ Real.log (deriv κ (f (hW.flow s y)))) {s | f (hW.flow s y) < c} :=
    fun _ _ _ ht hst ↦ monotoneOn_log_deriv (hκ.differentiableOn (by simp)) hκl hmono
      ((hW.monotone_comp_flow y hst).trans_lt ht) ht (hW.monotone_comp_flow y hst)
  have := h.hasDerivWithinAt.nonneg_of_monotoneOn
    (accPt_iff_frequently_nhdsNE.2 (eventually_nhdsWithin_of_eventually_nhds hS).frequently) hm
  linarith

include hκc in
/-- **The reparametrization of an orbit is onto `ℝ`.** If every critical point of `f` lies in
`{f < l}`, then along the orbit of any `x` the map `s ↦ s + log (κ' (f (Φ s x)))` takes every
real value at some time `s` with `f (Φ s x) < c`. -/
theorem surjOn_add_log_deriv_comp_flow (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l)
    (x : M) :
    SurjOn (fun s ↦ s + Real.log (deriv κ (f (hW.flow s x)))) {s | f (hW.flow s x) < c} univ := by
  have hfc : Continuous fun s ↦ f (hW.flow s x) :=
    hW.isGeneralizedMorse.contMDiff.continuous.comp (hW.isMIntegralCurve_flow x).continuous
  have hmonof := hW.monotone_comp_flow x
  have hone {t : ℝ} (ht : t < c) : 1 ≤ deriv κ t :=
    one_le_deriv_of_monotoneOn_deriv (hκ.differentiableOn (by simp)) hκl hmono ht
  -- The backward orbit of `x` enters `{f < c}`, as no critical point lies in `Icc l (f x)`.
  have hK : {z | f z ≤ l} ∪ ⋃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc l (f x),
      hW.flow.stableSet p ⊆ {z | f z - c < 0} := by
    -- `l < c`, as `κ' = 1` on `(-∞, l]` and `κ' → ∞` at `c`.
    have hlc : l < c := by
      by_contra! hcl
      obtain ⟨t, ht, ht'⟩ := ((hκc.eventually_gt_atTop 1).and self_mem_nhdsWithin).exists
      exact ht.ne' (deriv_eq_one_of_forall_le_eq_self
        ((hκ.differentiableOn (by simp)).differentiableAt (Iio_mem_nhds ht')) hκl
        (ht'.le.trans hcl))
    rintro z (hz | hz)
    · simp only [mem_ofPred_eq] at hz ⊢
      linarith
    · simp only [mem_iUnion] at hz
      obtain ⟨p, ⟨hp, hpl⟩, -⟩ := hz
      exact ((hcrit hp).not_ge hpl.1).elim
  obtain ⟨s₀, -, hs₀⟩ := hW.exists_flow_apply_neg (g := fun z ↦ f z - c)
    (hW.isGeneralizedMorse.contMDiff.continuous.sub continuous_const) hK le_rfl
  replace hs₀ : f (hW.flow s₀ x) < c := by linarith
  intro y _
  -- A time `s₁ ≤ s₀` at which the reparametrization is below `y`.
  set s₁ := min s₀ (y - Real.log (deriv κ (f (hW.flow s₀ x)))) - 1
  have hs₁ : s₁ ≤ s₀ := by linarith [min_le_left s₀ (y - Real.log (deriv κ (f (hW.flow s₀ x))))]
  have h₁c : f (hW.flow s₁ x) < c := (hmonof hs₁).trans_lt hs₀
  have hG₁ : s₁ + Real.log (deriv κ (f (hW.flow s₁ x))) < y := by
    have := monotoneOn_log_deriv (hκ.differentiableOn (by simp)) hκl hmono h₁c hs₀ (hmonof hs₁)
    linarith [min_le_right s₀ (y - Real.log (deriv κ (f (hW.flow s₀ x))))]
  -- A later time `s₂` in `{f < c}` at which it is at least `y`.
  obtain ⟨s₂, hs₂, hs₁₂, hG₂⟩ : ∃ s₂, f (hW.flow s₂ x) < c ∧ s₁ ≤ s₂ ∧
      y ≤ s₂ + Real.log (deriv κ (f (hW.flow s₂ x))) := by
    by_contra! h
    -- Otherwise `κ'` stays below `exp (y - s₁)` after `s₁`, so `f` stays below a level `c' < c`,
    -- and the orbit stays in `{f < c}` for all later times.
    obtain ⟨c', hc'c : c' < c, hc'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (hκc.eventually_ge_atTop (Real.exp (y - s₁)))
    have hle : ∀ s, f (hW.flow s x) < c → s₁ ≤ s → f (hW.flow s x) ≤ c' := by
      intro s hs hs1
      by_contra! hlt
      have hb : Real.exp (y - s₁) ≤ deriv κ (f (hW.flow s x)) := hc' ⟨hlt, hs⟩
      have : y - s₁ ≤ Real.log (deriv κ (f (hW.flow s x))) := by
        simpa using Real.log_le_log (Real.exp_pos _) hb
      linarith [h s hs hs1]
    have hall : ∀ s, s₁ ≤ s → f (hW.flow s x) < c := by
      intro s hs
      by_contra! hcs
      obtain ⟨s', hs', hfs'⟩ := intermediate_value_Icc hs hfc.continuousOn
        (show (c' + c) / 2 ∈ Icc (f (hW.flow s₁ x)) (f (hW.flow s x)) from
          ⟨by linarith [hle s₁ h₁c le_rfl], by linarith⟩)
      simp only at hfs'
      linarith [hle s' (by linarith) hs'.1]
    have h' := h (max s₁ y) (hall _ (le_max_left _ _)) (le_max_left _ _)
    have := Real.log_nonneg (hone (hall _ (le_max_left s₁ y)))
    linarith [le_max_right s₁ y]
  -- The intermediate value theorem between `s₁` and `s₂`.
  have hsub : MapsTo (fun s ↦ hW.flow s x) (Icc s₁ s₂) (hW.sublevelOpens c) :=
    fun s hs ↦ (hmonof hs.2).trans_lt hs₂
  obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc hs₁₂
    (continuousOn_id.add ((hW.contMDiffOn_log_deriv_comp hκ hκl hmono).continuousOn.comp
      (hW.isMIntegralCurve_flow x).continuous.continuousOn hsub)) ⟨hG₁.le, hG₂⟩
  exact ⟨s, hsub hs, hGs⟩

end Time

/-! ### The diffeomorphism -/

section Diffeomorph

include hW hκ hκl hmono hκc hcrit

/-- **The open sublevel `{f < c}` is diffeomorphic to `M` along the Liouville flow.** Let
`(ω, X, f)` be a Weinstein structure with flow `Φ` and all critical points in `{f < l}`, and let
`κ` be smooth on `(-∞, c)` and the identity on `(-∞, l]`, with `κ'` nondecreasing on `(-∞, c)`
and tending to `∞` at `c` from the left. Then the time change `x ↦ Φ (log (κ' (f x))) x` is a
smooth diffeomorphism from `{f < c}` onto `M` (`sublevelTimeChangeDiffeomorph_apply`). -/
noncomputable def sublevelTimeChangeDiffeomorph :
    hW.sublevelOpens c ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
  globalFlowTimeChangeOpensDiffeomorph hW.isCompleteVectorField le_top hW.contMDiff_field
    (hW.contMDiffOn_log_deriv_comp hκ hκl hmono)
    (fun _ hy ↦ hW.one_add_mvfderiv_log_deriv_comp_pos hκ hκl hmono hy)
    (fun x ↦ by
      rw [← hW.flow_def]
      exact ((IsLowerSet.Iio c).preimage (hW.monotone_comp_flow x)).ordConnected)
    (fun x ↦ by
      rw [← hW.flow_def]
      exact hW.surjOn_add_log_deriv_comp_flow hκ hκl hmono hκc hcrit x)

/-- The diffeomorphism `sublevelTimeChangeDiffeomorph` moves `x` along the flow for the time
`log (κ' (f x))`. -/
theorem sublevelTimeChangeDiffeomorph_apply (x : hW.sublevelOpens c) :
    hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit x =
      hW.flow (Real.log (deriv κ (f x))) x := by
  rw [sublevelTimeChangeDiffeomorph, globalFlowTimeChangeOpensDiffeomorph_apply, flow_def]

/-- The diffeomorphism `sublevelTimeChangeDiffeomorph` is the identity on `{f ≤ l}`. -/
theorem sublevelTimeChangeDiffeomorph_apply_of_le (x : hW.sublevelOpens c) (hx : f x ≤ l) :
    hW.sublevelTimeChangeDiffeomorph hκ hκl hmono hκc hcrit x = x := by
  rw [sublevelTimeChangeDiffeomorph_apply, deriv_eq_one_of_forall_le_eq_self
    ((hκ.differentiableOn (by simp)).differentiableAt (Iio_mem_nhds x.property)) hκl hx,
    Real.log_one, Flow.map_zero_apply]

end Diffeomorph

include hW hκ hκl hmono in
/-- **The time change scales the Liouville form by `κ' ∘ f`.** Let `κ` be smooth on `(-∞, c)`
and the identity on `(-∞, l]`, with `κ'` nondecreasing on `(-∞, c)`. Then the time change
`z ↦ Φ (log (κ' (f z))) z` along the flow of a Weinstein structure pulls the Liouville form
`λ = ι_X ω` back to `κ' (f x) • λ` at every point `x` of `{f < c}`. -/
theorem mpullback_flow_log_deriv_comp_apply {x : M} (hx : f x < c) :
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z ↦ hW.flow (Real.log (deriv κ (f z))) z)
        (RoughForm.interior X ω.val) x =
      deriv κ (f x) • RoughForm.interior X ω.val x := by
  have hα : IsSmoothForm 𝓘(ℝ, E) (⊤ : ℕ∞) (RoughForm.interior X ω.val) :=
    (ω.isSmoothForm.of_le (by simp)).interior hW.contMDiff_field
  rw [flow_def, mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq _
    (hα.contMDiff.mdifferentiable (by simp)) hW.mextDeriv_interior rfl _
    (hW.mdifferentiableAt_log_deriv_comp hκ hκl hmono hx),
    Real.exp_log (zero_lt_one.trans_le (one_le_deriv_of_monotoneOn_deriv
      (hκ.differentiableOn (by simp)) hκl hmono hx))]

end IsWeinsteinStructure

end SymplecticGeometry

end
