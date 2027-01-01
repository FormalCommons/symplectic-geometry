/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Existence
import SymplecticGeometry.Geometry.Manifold.Complex.UniformLimit
import SymplecticGeometry.Geometry.Manifold.Complex.WeightedPointwise
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.RiemannianBound
import SymplecticGeometry.Topology.Order.Sublevel
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Runge approximation on a Stein manifold

Let `M` be a Hausdorff complex manifold and `φ` a Stein function on `M`. For
levels `c < c₂`, every function holomorphic on an open neighbourhood of the sublevel
`{φ ≤ c}` is a uniform limit on `{φ ≤ c}` of functions holomorphic on the larger sublevel
`{φ < c₂}` (`SymplecticGeometry.IsSteinFunction.exists_mdifferentiableOn_norm_sub_lt_of_lt`).
Iterating this along the levels `c < c + 1 < c + 2 < ⋯` gives approximants holomorphic on all of
`M` (`SymplecticGeometry.IsSteinFunction.exists_mdifferentiable_norm_sub_lt`): successive
corrections with errors `ε / 2 ^ (n + 2)` on `{φ ≤ c + n}` converge locally uniformly on `M`, and
the limit is holomorphic by `TendstoLocallyUniformlyOn.mdifferentiableOn`.

## The argument

This is Hörmander's `L²` proof of the Runge approximation theorem, read on the manifold. Fix a
smooth Riemannian metric on `M` and its volume `μ`, and let `H` be holomorphic on an open
`U ⊇ {φ ≤ c}`.

* Compactness of the sublevels gives `κ > 0` with `{φ ≤ c + 2κ} ⊆ U` and `c + 2κ ≤ c₂`
  (`exists_pos_sublevel_subset_of_isCompact_preimage_Icc`). Since `{φ ≤ c + κ}` is compact,
  `IsCompact.exists_contMDiff_hasCompactSupport_eventuallyEq` gives a smooth function `F₀` on
  `M` with compact support that equals `H` near `{φ ≤ c + κ}`. So `F₀` is holomorphic on
  `{φ < c + κ}`, where `∂̄ F₀` vanishes
  (`TauCeti.SmoothAlmostComplexStructure.mvfderiv_add_I_smul_mvfderiv_ofComplexManifold_eq_zero`),
  and `|∂̄ F₀|² ≤ b`, where `b` vanishes on `{φ < c + κ}` and is a constant `B` elsewhere
  (`TauCeti.SmoothAlmostComplexStructure.exists_norm_mvfderiv_add_I_smul_mvfderiv_apply_sq_le`).
* On `Ω = {φ < c₂}`, which has compact closure and on whose frontier `φ = c₂`, the weighted
  estimate `exists_mdifferentiableOn_lintegral_sub_le` with the weight `t φ`, for large `t`,
  gives `H'` holomorphic on `Ω` with
  `∫_Ω |F₀ - H'|² e^{-tφ} ≤ C / (t - A) · B e^{-t(c + κ)} μ(Ω)`. On `{φ < c + κ}` the weight is
  at least `e^{-t(c + κ)}` and `F₀ = H`, so `∫_{φ < c + κ} |H - H'|² ≤ C B μ(Ω) / (t - A)`,
  which tends to `0`; no convex reparametrization of `φ` is needed.
* The mean value bound `IsCompact.exists_norm_sq_le_mul_of_setLIntegral_le` turns this into a
  uniform bound on `{φ ≤ c}`, and a large `t` gives the approximation.

The choice of a smooth metric follows `ContMDiffOn.exists_mdifferentiableOn_near`
(`SymplecticGeometry/Geometry/Manifold/Complex/TotallyReal/HolomorphicApproximation.lean`).

## References

* [L. Hörmander, *An introduction to complex analysis in several variables*][Hormander1990],
  3rd ed., North-Holland, 1990, the proof of Theorem 4.3.2 and §5.2.
-/

public section

open Bundle Filter MeasureTheory Set TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff ENNReal Manifold Topology

namespace SymplecticGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

namespace IsSteinFunction

variable {φ : M → ℝ}

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
  [BorelSpace E]

/-- The approximation, for a smooth Riemannian metric on `M` and its volume. -/
private theorem exists_mdifferentiableOn_norm_sub_lt_of_lt_of_riemannian
    (hφ : IsSteinFunction E φ) {c c₂ : ℝ} (hc : c < c₂) {U : Set M} (hU : IsOpen U)
    (hcU : {x | φ x ≤ c} ⊆ U) {H : M → ℂ} (hH : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ F : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) F {x | φ x < c₂} ∧
      ∀ x, φ x ≤ c → ‖F x - H x‖ < ε := by
  have hφc : Continuous φ := hφ.contMDiff.continuous
  have hsub (a : ℝ) : IsCompact {x | φ x ≤ a} := hφ.isProperMap.isCompact_preimage_Iic hφ.bddBelow a
  -- The margin `κ`, and the cutoff `F₀` of `H`.
  obtain ⟨κ', hκ', hκ'c, hκ'U⟩ := exists_pos_sublevel_subset_of_isCompact_preimage_Icc hφc hc
    (hφ.isProperMap.isCompact_preimage isCompact_Icc) (hU.mem_nhdsSet.2 hcU)
  set κ := κ' / 2
  have hκ : 0 < κ := half_pos hκ'
  have hκκ' : κ < κ' := half_lt_self hκ'
  have : c + κ < c₂ := by linarith
  obtain ⟨F₀, hF₀, hF₀c, -, hF₀H⟩ :=
    (hsub (c + κ)).exists_contMDiff_hasCompactSupport_eventuallyEq (n := ⊤)
      𝓘(ℝ, E) hU (fun x (hx : φ x ≤ c + κ) ↦ hκ'U (show φ x ≤ c + κ' by linarith))
      ((hH.contMDiffOn hU).restrictScalars' ℝ)
  -- `∂̄ F₀` vanishes on `{φ < c + κ}` and is bounded by `B` elsewhere.
  set J := ofComplexManifold E M
  obtain ⟨B, hB0, hB⟩ :=
    J.exists_norm_mvfderiv_add_I_smul_mvfderiv_apply_sq_le hF₀c (hF₀.of_le (by simp))
  set Ω' := {x | φ x < c + κ}
  have hΩ'U : Ω' ⊆ U := fun x (hx : φ x < c + κ) ↦ hκ'U (show φ x ≤ c + κ' by linarith)
  have hdbar : ∀ x ∈ Ω', ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) F₀ x v + Complex.I • mvfderiv 𝓘(ℝ, E) F₀ x (J x v) = 0 := fun x hx ↦
    mvfderiv_add_I_smul_mvfderiv_ofComplexManifold_eq_zero
      (((hH x (hΩ'U hx)).mdifferentiableAt (hU.mem_nhds (hΩ'U hx))).congr_of_eventuallyEq
        (hF₀H.filter_mono (nhds_le_nhdsSet (show φ x ≤ c + κ from le_of_lt hx))))
  set b : M → ℝ := fun x ↦ if φ x < c + κ then 0 else B
  have hb : ∀ x ∈ {x | φ x < c₂}, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖mvfderiv 𝓘(ℝ, E) F₀ x v + Complex.I • mvfderiv 𝓘(ℝ, E) F₀ x (J x v)‖ ^ 2 ≤
        b x * ‖v‖ ^ 2 := by
    intro x _ v
    by_cases hx : φ x < c + κ
    · rw [hdbar x hx v]
      simp [b, hx]
    · simpa [b, hx] using hB x v
  -- The domain `Ω = {φ < c₂}` and Hörmander's estimate on it with the weight `t φ`.
  set Ω := {x | φ x < c₂}
  have hΩ : IsOpen Ω := isOpen_lt hφc continuous_const
  have hΩc : IsCompact (closure Ω) :=
    (hsub c₂).of_isClosed_subset isClosed_closure (closure_lt_subset_le hφc continuous_const)
  obtain ⟨A, C, hsol⟩ := exists_mdifferentiableOn_lintegral_sub_le hΩ hΩc isOpen_univ
    (subset_univ _) hφ.contMDiff.contMDiffOn (fun p _ ↦ hφ.isStrictlyPlurisubharmonic p)
    (fun x hx ↦ hx) fun x hx ↦ frontier_lt_subset_eq hφc continuous_const hx
  -- The mean value bound on `{φ ≤ c} ⊆ Ω'`.
  have hΩ' : IsOpen Ω' := isOpen_lt hφc continuous_const
  obtain ⟨A₂, hA₂⟩ := (hsub c).exists_norm_sq_le_mul_of_setLIntegral_le (E := E) hΩ'
    fun x (hx : φ x ≤ c) ↦ (show φ x < c + κ by linarith)
  -- The choice of `t`.
  set μ := riemannianVolume 𝓘(ℝ, E) M
  have hμΩ : μ Ω ≠ ⊤ := (measure_mono subset_closure).trans_lt hΩc.measure_lt_top |>.ne
  set m := (μ Ω).toReal
  set C' := max C 0
  set D := max A₂ 0 * (C' * B * m)
  have hD : 0 ≤ D := by
    have : 0 ≤ C' := le_max_right _ _
    have : 0 ≤ max A₂ 0 := le_max_right _ _
    positivity
  set t := max A 0 + D / ε ^ 2 + 1
  have ht0 : 0 < t := by positivity
  have htA : D / ε ^ 2 + 1 ≤ t - A := by linarith [le_max_left A 0]
  have htA0 : 0 < t - A := by linarith [div_nonneg hD (sq_nonneg ε)]
  set a := C' * B * m / (t - A)
  have ha : 0 ≤ a := by have : 0 ≤ C' := le_max_right _ _; positivity
  have hDa : max A₂ 0 * a < ε ^ 2 := by
    have : max A₂ 0 * a = D / (t - A) := by simp only [a, D]; ring
    rw [this, div_lt_iff₀ htA0]
    have := mul_le_mul_of_nonneg_left htA (sq_nonneg ε)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
  obtain ⟨H', hH', hint⟩ := hsol t (by linarith [le_max_left A 0]) univ isOpen_univ
    (subset_univ _) F₀ hF₀.contMDiffOn b hb
  refine ⟨H', hH', fun x hx ↦ ?_⟩
  -- The unweighted `L²` bound on `Ω'`.
  set e := Real.exp (t * (c + κ))
  have hpt : ∀ y ∈ Ω', ‖H y - H' y‖ₑ ^ 2 ≤
      ENNReal.ofReal e * (‖F₀ y - H' y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * φ y)))) := by
    intro y (hy : φ y < c + κ)
    rw [hF₀H.self_of_nhdsSet (show φ y ≤ c + κ from le_of_lt hy), mul_left_comm,
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    refine le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    nlinarith
  have hbpt : ∀ y ∈ Ω, ENNReal.ofReal (b y * Real.exp (-(t * φ y))) ≤
      ENNReal.ofReal (B * Real.exp (-(t * (c + κ)))) := by
    intro y _
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : φ y < c + κ
    · simp only [b, hy, ite_true, zero_mul]; positivity
    · simp only [b, hy, ite_false]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hB0
  have hint' : ∫⁻ y in Ω', ‖H y - H' y‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal a := by
    calc ∫⁻ y in Ω', ‖H y - H' y‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ y in Ω', ENNReal.ofReal e *
            (‖F₀ y - H' y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * φ y)))) ∂μ :=
          setLIntegral_mono' hΩ'.measurableSet hpt
      _ = ENNReal.ofReal e *
            ∫⁻ y in Ω', ‖F₀ y - H' y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * φ y))) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal e *
            ∫⁻ y in Ω, ‖F₀ y - H' y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * φ y))) ∂μ := by
          gcongr
          exact fun y (hy : φ y < c + κ) ↦ (show φ y < c₂ by linarith)
      _ ≤ ENNReal.ofReal e * (ENNReal.ofReal (C' / (t - A)) *
            (ENNReal.ofReal (B * Real.exp (-(t * (c + κ)))) * μ Ω)) := by
          gcongr
          refine hint.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_)
          · exact div_le_div_of_nonneg_right (le_max_left _ _) htA0.le
          · rw [← setLIntegral_const]
            exact setLIntegral_mono' hΩ.measurableSet hbpt
      _ = ENNReal.ofReal a := by
          have : 0 ≤ C' := le_max_right _ _
          rw [← ENNReal.ofReal_toReal hμΩ, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have he : e * Real.exp (-(t * (c + κ))) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc e * (C' / (t - A) * (B * Real.exp (-(t * (c + κ))) * m))
              = C' * B * m / (t - A) * (e * Real.exp (-(t * (c + κ)))) := by ring
            _ = a := by rw [he, mul_one]
  have hx' := hA₂ (fun y ↦ H y - H' y) ((hH.mono hΩ'U).sub
    (hH'.mono fun y (hy : φ y < c + κ) ↦ (show φ y < c₂ by linarith))) a ha hint' x hx
  rw [norm_sub_rev]
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 ?_
  calc ‖H x - H' x‖ ^ 2 ≤ A₂ * a := hx'
    _ ≤ max A₂ 0 * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha
    _ < ε ^ 2 := hDa

end Riemannian

/-- **Runge approximation on a sublevel of a Stein function.** Let `M` be a Hausdorff complex
manifold, `φ` a Stein function on `M` and `c < c₂`. Every `H : M → ℂ`
holomorphic on an open set containing `{x | φ x ≤ c}` is uniformly approximated on
`{x | φ x ≤ c}` by functions holomorphic on `{x | φ x < c₂}`: for every `ε > 0` some such `F`
has `‖F x - H x‖ < ε` whenever `φ x ≤ c`.

The proof is Hörmander's `L²` method for the Runge theorem [Hormander1990], run on the sublevels
of `φ`. -/
theorem exists_mdifferentiableOn_norm_sub_lt_of_lt
    (hφ : IsSteinFunction E φ) {c c₂ : ℝ} (hc : c < c₂) {U : Set M} (hU : IsOpen U)
    (hcU : {x | φ x ≤ c} ⊆ U) {H : M → ℂ} (hH : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ F : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) F {x | φ x < c₂} ∧
      ∀ x, φ x ≤ c → ‖F x - H x‖ < ε := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have : SigmaCompactSpace M := hφ.isProperMap.sigmaCompactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne
  exact hφ.exists_mdifferentiableOn_norm_sub_lt_of_lt_of_riemannian hc hU hcU hH hε

/-- **Runge approximation by global holomorphic functions.** Let `M` be a Hausdorff complex
manifold and `φ` a Stein function on `M`. Every `H : M → ℂ` holomorphic on an open set containing
`{x | φ x ≤ c}` is uniformly approximated on `{x | φ x ≤ c}` by functions holomorphic on all of
`M`: for every `ε > 0` some holomorphic `f : M → ℂ` has `‖f x - H x‖ < ε` whenever `φ x ≤ c`.

The proof passes to an exhaustion, in the manner of [Hormander1990], §5.2: successive
approximations `u n`, holomorphic on `{x | φ x < c + n + 1}`, are corrected with errors
`ε / 2 ^ (n + 2)` on `{x | φ x ≤ c + n}`, and converge locally uniformly on `M` to a holomorphic
limit. -/
theorem exists_mdifferentiable_norm_sub_lt (hφ : IsSteinFunction E φ) {c : ℝ} {U : Set M}
    (hU : IsOpen U) (hcU : {x | φ x ≤ c} ⊆ U) {H : M → ℂ}
    (hH : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H U) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f ∧ ∀ x, φ x ≤ c → ‖f x - H x‖ < ε := by
  have hφc : Continuous φ := hφ.contMDiff.continuous
  -- One correction step, from a function holomorphic on `{φ < c + n + 1}`.
  have step (n : ℕ) (G : M → ℂ)
      (hG : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) G {x | φ x < c + n + 1}) :
      ∃ G' : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) G' {x | φ x < c + ((n + 1 : ℕ) : ℝ) + 1} ∧
        ∀ x, φ x ≤ c + n → ‖G' x - G x‖ < ε / 2 ^ (n + 2) := by
    obtain ⟨G', hG', hGG'⟩ := hφ.exists_mdifferentiableOn_norm_sub_lt_of_lt
      (show c + n < c + n + 2 by linarith) (isOpen_lt hφc continuous_const)
      (fun x (hx : φ x ≤ c + n) ↦ show φ x < c + n + 1 by linarith) hG
      (show 0 < ε / 2 ^ (n + 2) by positivity)
    refine ⟨G', hG'.mono fun x (hx : φ x < c + ((n + 1 : ℕ) : ℝ) + 1) ↦ ?_, hGG'⟩
    change φ x < c + n + 2
    push_cast at hx
    linarith
  obtain ⟨u₀, hu₀, hu₀H⟩ := hφ.exists_mdifferentiableOn_norm_sub_lt_of_lt
    (show c < c + ((0 : ℕ) : ℝ) + 1 by simp) hU hcU hH (half_pos hε)
  -- The sequence of successive approximations.
  let P (n : ℕ) (G : M → ℂ) : Prop := MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) G {x | φ x < c + n + 1}
  let g : (n : ℕ) → {G : M → ℂ // P n G} := fun n ↦
    Nat.rec (motive := fun n ↦ {G : M → ℂ // P n G}) ⟨u₀, hu₀⟩
      (fun n G ↦ ⟨(step n G.val G.property).choose, (step n G.val G.property).choose_spec.1⟩) n
  set u : ℕ → M → ℂ := fun n ↦ (g n).val
  have hu (n : ℕ) : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) (u n) {x | φ x < c + n + 1} := (g n).property
  have hdist (n : ℕ) (x : M) (hx : φ x ≤ c + n) :
      dist (u n x) (u (n + 1) x) ≤ ε / 2 ^ (n + 2) := by
    rw [dist_comm, dist_eq_norm]
    -- `u (n + 1)` is by construction the function chosen by `step n` from `u n`.
    exact ((step n (g n).val (g n).property).choose_spec.2 x hx).le
  -- The limit, and its distance to `u n` on `{φ ≤ c + n}`.
  set f : M → ℂ := fun x ↦ limUnder atTop fun n ↦ u n x
  have hlim (n : ℕ) (x : M) (hx : φ x ≤ c + n) : dist (u n x) (f x) ≤ ε / 2 ^ (n + 1) := by
    have hb (m : ℕ) : dist (u (m + n) x) (u (m + 1 + n) x) ≤ ε / 2 ^ (n + 1) / 2 / 2 ^ m := by
      rw [add_right_comm]
      refine (hdist (m + n) x (by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).trans
        (le_of_eq ?_)
      rw [div_div, div_div]
      congr 1
      ring
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hb)
    have hfa : f x = a := ((tendsto_add_atTop_iff_nat n).1 ha).limUnder_eq
    simpa [hfa] using dist_le_of_le_geometric_two_of_tendsto₀ hb ha
  refine ⟨f, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · -- On `{φ < c + k}`, the `u n` with `n ≥ k` are holomorphic and converge uniformly to `f`.
    obtain ⟨k, hk⟩ := exists_nat_gt (φ x - c)
    set s := {y | φ y < c + k}
    have hs : IsOpen s := isOpen_lt hφc continuous_const
    have hε' : Tendsto (fun n : ℕ ↦ ε / 2 ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp
        (tendsto_add_atTop_nat 1)
    have hunif : TendstoUniformlyOn u f atTop s := by
      refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ ↦ ?_
      filter_upwards [hε'.eventually (gt_mem_nhds hδ), eventually_ge_atTop k] with n hn hkn y hy
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      rw [dist_comm]
      exact (hlim n y (by have : φ y < c + k := hy; linarith)).trans_lt hn
    have hf : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) f s := by
      refine hunif.tendstoLocallyUniformlyOn.mdifferentiableOn ?_ hs
      filter_upwards [eventually_ge_atTop k] with n hkn
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      exact (hu n).mono fun y (hy : φ y < c + k) ↦ show φ y < c + n + 1 by linarith
    exact (hf x (show φ x < c + k by linarith)).mdifferentiableAt
      (hs.mem_nhds (show φ x < c + k by linarith))
  · have h0 := hlim 0 x (by simpa using hx)
    have h1 := hu₀H x hx
    calc ‖f x - H x‖ ≤ ‖f x - u 0 x‖ + ‖u 0 x - H x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_le_of_lt ?_ h1
          rw [← dist_eq_norm, dist_comm]
          simpa using h0
      _ = ε := add_halves ε

end IsSteinFunction

end SymplecticGeometry

end
