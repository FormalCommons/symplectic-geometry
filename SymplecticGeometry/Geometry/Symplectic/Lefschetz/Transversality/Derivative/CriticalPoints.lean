/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Complex
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart

/-!
# Critical points of the pencil quotient

This file is about the critical points of the pencil quotient
`SymplecticGeometry.pencilQuotient k (s k)` of a pair `s = (s⁰, s¹)` of asymptotically
holomorphic sequences of sections. It bounds `∂̄` of the quotient where the pair
is not small and its first component carries a fixed share of its norm, and shows that `∂`
dominates `∂̄` where the pair is small and uniformly transverse.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_zeroOnePart_pencilQuotient_le`: for a
  pair of asymptotically holomorphic sequences and `η > 0`, there is `C` such that for `k` large,
  at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the rescaled `∂̄` of the pencil
  quotient, `(2π k)^(-1/2) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖`, is at most
  `C * k ^ (-1/2)`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_dbarFun_quotientReading_le`: under
  the same hypotheses, with `q` the reading of the pencil quotient in the chart centred at `y`,
  the derivative at `0` of the `∂̄` of `q` on the chart has norm at most `C * k ^ (-1/2)`, and
  that of `q` norm at most `C`.
* `SymplecticGeometry.IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`:
  if the pair is moreover uniformly transverse with constant `η > 0`, then for every `κ > 0` and
  `k` large, at every point `y` with `‖s k y‖ < η`, `(s k y).1 ≠ 0` and
  `‖s k y‖ ≤ 2 * ‖(s k y).1‖`, `‖∂̄f y‖ < κ * ‖∂f y‖` for the pencil quotient `f`. Taking
  `κ ≤ 1`, `f` has no critical point there.

## Proof of the bound

Write `f⁰`, `f¹` for the readings of the components in the chart centred at `y` and `q` for the
reading of the pencil quotient, so that `q * f⁰ = f¹` near the centre, where `f⁰` does not vanish.
The Leibniz rule `SymplecticGeometry.RescaledUnitaryCharts.dbarReading_fun_smul` for the
`∂̄` readings (the connection terms of the two components cancel in the quotient) gives, at the
centre, `f⁰(0) • ∂̄q(0) = ∂̄f¹(0) - q(0) • ∂̄f⁰(0)`. The `∂̄` readings at the centre are
`O(k^(-1/2))` by asymptotic holomorphy, `|q(0)| = ‖s¹ y‖ / ‖s⁰ y‖ ≤ 2` and
`|f⁰(0)| = ‖s⁰ y‖ ≥ η / 4`, so `∂̄q(0)` is `O(k^(-1/2))`. The norm of `∂̄q(0)` is
`(2π k)^(-1/2)` times the operator norm of `∂̄` of the pencil quotient at `y`
(`SymplecticGeometry.RescaledUnitaryCharts.norm_dbarFun_comp_chart_symm_zero`), which gives
the bound.

## Proof of the bound on the derivative

Near the centre, `∂̄q = (f⁰)⁻¹ • (∂̄f¹ - q • ∂̄f⁰)`
(`SymplecticGeometry.RescaledUnitaryCharts.dbarFun_quotientReading_eventuallyEq`). The
derivative at `0` of a function is at most its `1`-jet norm there
(`SymplecticGeometry.norm_fderiv_le_jetNormAt`). The Leibniz bound
`SymplecticGeometry.jetNormAt_fun_smul_le` for jet norms, and the bound
`SymplecticGeometry.exists_jetNormAt_div_le` for the jets of the quotients `q = f¹ / f⁰` and
`1 / f⁰` where `|f⁰(0)| ≥ η / 4`, reduce both bounds to the `1`-jet bounds of asymptotic
holomorphy: those of `f⁰` and `f¹` are bounded, and those of `∂̄f⁰` and `∂̄f¹` are
`O(k^(-1/2))`.

## Proof of the domination where the pair is small

Write `f` for the pencil quotient, `∂sⁱ` and `∂̄sⁱ` for the `(1,0)`- and `(0,1)`-parts of the
covariant derivatives of the components at `y`. Near `y` the first component does not vanish
(`VectorBundle.eventually_ne_zero`), so `s¹ = f • s⁰` there, and the Leibniz rule
`IsCovariantDerivativeOn.leibniz_complex`, for the complex linear connection, gives
`∂s¹ = f(y) • ∂s⁰ + ∂f ⊗ s⁰(y)` and
`∂̄s¹ = f(y) • ∂̄s⁰ + ∂̄f ⊗ s⁰(y)`. Uniform transversality gives, since `‖s k y‖ < η`, a right
inverse `g` of the pair `(∂s⁰, ∂s¹)` of norm at most `(2π k)^(-1/2) η⁻¹`
(`SymplecticGeometry.le_pairTransversalityQuantity_iff`). The vector `v = g (0, s⁰(y))` has
`∂s⁰ v = 0` and `∂s¹ v = s⁰(y)`, so `∂f v = 1`, and
`η ≤ (2π k)^(-1/2) ‖∂f‖ ‖s⁰(y)‖`. On the other side
`‖∂̄f‖ ‖s⁰(y)‖ ≤ ‖∂̄s¹‖ + 2 ‖∂̄s⁰‖`, since `|f(y)| ≤ 2`, and the rescaled norms of `∂̄sⁱ` are
`O(k^(-1/2))` by asymptotic holomorphy
(`SymplecticGeometry.RescaledUnitaryCharts.exists_rpow_mul_norm_zeroOnePart_powerConnection_le`),
so for `k` large `(2π k)^(-1/2) ‖∂̄f‖ ‖s⁰(y)‖ < κ η`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **The derivative of `∂̄` of the pencil quotient reading at the centre is `O(k^(-1/2))`.**
Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic sequences of sections and `η > 0`.
There is a constant `C` such that, for `k` large, at every point `y` with
`η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the reading `q` of the pencil quotient in the chart centred
at `y` has `‖fderiv ℝ (D.dbarFun k y q) 0‖ ≤ C * k ^ (-1/2)` and `‖fderiv ℝ q 0‖ ≤ C`. -/
theorem exists_norm_fderiv_dbarFun_quotientReading_le {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      ‖fderiv ℝ (D.dbarFun k y (D.quotientReading k y (s k))) 0‖ ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) ∧
        ‖fderiv ℝ (D.quotientReading k y (s k)) 0‖ ≤ C := by
  rw [isAsymptoticallyHolomorphic_def] at hs₀ hs₁
  obtain ⟨A₀, hA₀⟩ := hs₀.2 1
  obtain ⟨A₁, hA₁⟩ := hs₁.2 1
  -- `K` bounds the `1`-jets of the quotient reading and of the reciprocal of `f⁰`.
  obtain ⟨K, hK⟩ := exists_jetNormAt_div_le (E := StdSpace ι) (𝕜' := ℂ) 1
    (by positivity : (0 : ℝ) < η / 4) (max (max A₀ A₁) 1)
  set K' := max K 0
  set B₀ := max A₀ 0
  set B₁ := max A₁ 0
  refine ⟨2 * K' * (B₁ + 2 * K' * B₀) + K', ?_⟩
  filter_upwards [hs₀.1, hs₁.1, hA₀, hA₁, Filter.eventually_ge_atTop k₀] with
    k h₀ h₁ hk₀ hk₁ hk y hy hy₁
  set f₀ := D.reading k y (fun y ↦ (s k y).1)
  set f₁ := D.reading k y (fun y ↦ (s k y).2)
  set R₀ := D.dbarReading k y (fun y ↦ (s k y).1)
  set R₁ := D.dbarReading k y (fun y ↦ (s k y).2)
  set q := D.quotientReading k y (s k)
  have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- The first component is at least `η / 4` at `y`.
  have hf₀ : ‖f₀ 0‖ = ‖(s k y).1‖ := by rw [norm_reading, D.chart_symm_zero hk y]
  have hη₀ : η / 4 ≤ ‖f₀ 0‖ := by rw [hf₀]; linarith
  have hne : f₀ 0 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq : ContDiffAt ℝ ∞ q 0 := D.contDiffAt_quotientReading (h₀ y).1 (h₁ y).1 hne
  -- The `1`-jet bounds.
  have hJ₀ : jetNormAt ℝ 1 f₀ 0 ≤ max (max A₀ A₁) 1 :=
    (D.jetNorm_def k 1 _ y ▸ (hk₀ y).1).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hJ₁ : jetNormAt ℝ 1 f₁ 0 ≤ max (max A₀ A₁) 1 :=
    (D.jetNorm_def k 1 _ y ▸ (hk₁ y).1).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hqK : jetNormAt ℝ 1 q 0 ≤ K' := by
    rw [show q = fun w ↦ f₁ w / f₀ w from funext (D.quotientReading_def k y (s k))]
    exact (hK ((h₁ y).1.of_le h1) ((h₀ y).1.of_le h1) hJ₁ hJ₀ hη₀).trans (le_max_left _ _)
  have hinvK : jetNormAt ℝ 1 (fun w ↦ (f₀ w)⁻¹) 0 ≤ K' := by
    have h := hK contDiffAt_const ((h₀ y).1.of_le h1)
      ((jetNormAt_const 1 (1 : ℂ) 0).trans_le (by rw [norm_one]; exact le_max_right _ _))
      hJ₀ hη₀
    simp only [one_div] at h
    exact h.trans (le_max_left _ _)
  have : 0 ≤ (k : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hR₀ : jetNormAt ℝ 1 R₀ 0 ≤ B₀ * (k : ℝ) ^ (-1 / 2 : ℝ) :=
    (D.dbarJetNorm_def k 1 _ y ▸ (hk₀ y).2).trans (by gcongr; exact le_max_left _ _)
  have hR₁ : jetNormAt ℝ 1 R₁ 0 ≤ B₁ * (k : ℝ) ^ (-1 / 2 : ℝ) :=
    (D.dbarJetNorm_def k 1 _ y ▸ (hk₁ y).2).trans (by gcongr; exact le_max_left _ _)
  refine ⟨?_, (norm_fderiv_le_jetNormAt le_rfl q 0).trans (hqK.trans ?_)⟩
  swap
  · have : 0 ≤ K' := le_max_right _ _
    have : 0 ≤ 2 * K' * (B₁ + 2 * K' * B₀) :=
      mul_nonneg (by positivity) (add_nonneg (le_max_right _ _)
        (mul_nonneg (by positivity) (le_max_right _ _)))
    linarith
  -- Near the centre, `∂̄q = (f⁰)⁻¹ • G` with `G = ∂̄f¹ - q • ∂̄f⁰`.
  have heq := D.dbarFun_quotientReading_eventuallyEq
    (ContDiffAt.eventually_differentiableAt (h₀ y).1 (by simp))
    (ContDiffAt.eventually_differentiableAt (h₁ y).1 (by simp)) hne
  set G := R₁ - fun z ↦ q z • R₀ z
  -- The `1`-jet of `(f⁰)⁻¹ • G` bounds the derivative at the centre.
  have hG : ContDiffAt ℝ 1 G 0 :=
    ((h₁ y).2.of_le h1).sub ((hq.of_le h1).smul ((h₀ y).2.of_le h1))
  have hJG : jetNormAt ℝ 1 G 0 ≤ (B₁ + 2 * K' * B₀) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    refine (jetNormAt_sub_le ((h₁ y).2.of_le h1)
      ((hq.of_le h1).smul ((h₀ y).2.of_le h1))).trans ?_
    have hsm : jetNormAt ℝ 1 (q • R₀) 0 ≤ 2 ^ 1 * jetNormAt ℝ 1 q 0 * jetNormAt ℝ 1 R₀ 0 :=
      jetNormAt_fun_smul_le (hq.of_le h1) ((h₀ y).2.of_le h1)
    refine (add_le_add le_rfl hsm).trans ?_
    have := jetNormAt_nonneg (𝕜 := ℝ) 1 R₀ 0
    calc jetNormAt ℝ 1 R₁ 0 + 2 ^ 1 * jetNormAt ℝ 1 q 0 * jetNormAt ℝ 1 R₀ 0
        ≤ B₁ * (k : ℝ) ^ (-1 / 2 : ℝ) + 2 ^ 1 * K' * (B₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
          gcongr
      _ = (B₁ + 2 * K' * B₀) * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
  rw [heq.fderiv_eq]
  refine (norm_fderiv_le_jetNormAt le_rfl _ _).trans
    ((jetNormAt_fun_smul_le (((h₀ y).1.of_le h1).inv hne) hG).trans ?_)
  have := jetNormAt_nonneg (𝕜 := ℝ) 1 G 0
  calc 2 ^ 1 * jetNormAt ℝ 1 (fun w ↦ (f₀ w)⁻¹) 0 * jetNormAt ℝ 1 G 0
      ≤ 2 ^ 1 * K' * ((B₁ + 2 * K' * B₀) * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
        gcongr
    _ = 2 * K' * (B₁ + 2 * K' * B₀) * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
    _ ≤ (2 * K' * (B₁ + 2 * K' * B₀) + K') * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        have : 0 ≤ K' := le_max_right _ _
        gcongr
        linarith

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The `∂̄` of the pencil quotient is `O(k^(-1/2))` where the first component dominates.**
Let the metric of `M` be `g(u, w) = σ(u, J w)`, and let `s = (s⁰, s¹)` be a pair of
asymptotically holomorphic sequences of sections and `η > 0`. There is a constant `C` such that,
for `k` large, at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the rescaled
operator norm `(2π k)^(-1/2) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖` of `∂̄` of the
pencil quotient is at most `C * k ^ (-1/2)`. -/
theorem exists_norm_zeroOnePart_pencilQuotient_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {η : ℝ} (hη : 0 < η) {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2)) :
    ∃ C, ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, η / 2 ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖ ≤
        C * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [isAsymptoticallyHolomorphic_def] at hs₀ hs₁
  obtain ⟨C₀, hC₀⟩ := hs₀.2 0
  obtain ⟨C₁, hC₁⟩ := hs₁.2 0
  refine ⟨4 * (C₁ + 2 * C₀) / η, ?_⟩
  filter_upwards [hs₀.1, hs₁.1, hC₀, hC₁, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0] with k h₀ h₁ hk₀ hk₁ hk hk0 y hy hy₁
  set f₀ := D.reading k y (fun y ↦ (s k y).1)
  set f₁ := D.reading k y (fun y ↦ (s k y).2)
  set q := D.quotientReading k y (s k)
  have hx := D.chart_symm_zero hk y
  have hd₀ : DifferentiableAt ℝ f₀ 0 := ((h₀ y).1.differentiableAt (by simp))
  have hd₁ : DifferentiableAt ℝ f₁ 0 := ((h₁ y).1.differentiableAt (by simp))
  -- The first component is at least `η / 4` at `y`.
  have hf₀ : ‖f₀ 0‖ = ‖(s k y).1‖ := by rw [norm_reading, hx]
  have hη₀ : η / 4 ≤ ‖f₀ 0‖ := by rw [hf₀]; linarith
  have hne : f₀ 0 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hq : DifferentiableAt ℝ q 0 := D.differentiableAt_quotientReading hd₀ hd₁ hne
  have hgw (w : StdSpace ι) : pencilQuotient k (s k) ((D.chart k y).symm w) = q w :=
    (D.quotientReading_eq_pencilQuotient k y (s k) w).symm
  have hqd : DifferentiableAt ℝ (fun w ↦ pencilQuotient k (s k) ((D.chart k y).symm w)) 0 := by
    simpa only [hgw] using hq
  have hne₀ : (s k y).1 ≠ 0 := norm_pos_iff.1 (by rw [← hf₀]; linarith)
  -- Near the centre, the reading of `q • s⁰` is that of `s¹`.
  have hqw (w : StdSpace ι) : q w = f₁ w / f₀ w := D.quotientReading_def k y (s k) w
  have hev : D.reading k y (fun y' ↦ pencilQuotient k (s k) y' • (s k y').1) =ᶠ[𝓝 0] f₁ := by
    filter_upwards [hd₀.continuousAt.eventually_ne hne] with w hw
    rw [reading_fun_smul]
    dsimp only
    rw [hgw, hqw, smul_eq_mul, div_mul_cancel₀ _ hw]
  -- The Leibniz rule at the centre.
  have hL := D.dbarReading_fun_smul (g := pencilQuotient k (s k)) (s := fun y ↦ (s k y).1)
    (z := 0) hqd hd₀
  rw [D.dbarReading_congr_of_eventuallyEq hev] at hL
  set dq := D.dbarFun k y (fun w ↦ pencilQuotient k (s k) ((D.chart k y).symm w)) 0
  have hL' : f₀ 0 • dq =
      D.dbarReading k y (fun y ↦ (s k y).2) 0 -
        q 0 • D.dbarReading k y (fun y ↦ (s k y).1) 0 := by
    rw [hL, hgw]
    abel
  -- The bounds on the `∂̄` readings and on the quotient at the centre.
  have hb₀ : ‖D.dbarReading k y (fun y ↦ (s k y).1) 0‖ ≤ C₀ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have := (hk₀ y).2
    rwa [dbarJetNorm_zero] at this
  have hb₁ : ‖D.dbarReading k y (fun y ↦ (s k y).2) 0‖ ≤ C₁ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have := (hk₁ y).2
    rwa [dbarJetNorm_zero] at this
  have hq0 : ‖q 0‖ ≤ 2 := by
    rw [← hgw, hx]
    exact norm_pencilQuotient_le ((norm_snd_le (s k y)).trans hy₁) hne₀
  set B := (C₁ + 2 * C₀) * (k : ℝ) ^ (-1 / 2 : ℝ)
  have hB : ‖f₀ 0‖ * ‖dq‖ ≤ B := by
    rw [← norm_smul, hL']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have : ‖q 0‖ * ‖D.dbarReading k y (fun y ↦ (s k y).1) 0‖ ≤
        2 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) :=
      mul_le_mul hq0 hb₀ (norm_nonneg _) zero_le_two
    simp only [B]
    linarith
  rw [← D.norm_dbarFun_comp_chart_symm_zero hg hk hk0]
  calc ‖dq‖ ≤ B / (η / 4) := by
        rw [le_div_iff₀ (by positivity)]
        calc ‖dq‖ * (η / 4) ≤ ‖dq‖ * ‖f₀ 0‖ := by gcongr
          _ ≤ B := by rw [mul_comm]; exact hB
    _ = 4 * (C₁ + 2 * C₀) / η * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        simp only [B]
        field_simp

end RescaledUnitaryCharts

/-! ### No critical points where the pair is small -/

section Small

open RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

/-- Step of the proof of
`SymplecticGeometry.IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`:
where the first component of the pair `s` does not vanish, both components and the pencil
quotient `f` are differentiable at `y`, `D_k s¹ = f(y) • D_k s⁰ + df_y ⊗ s⁰(y)` at `y`. -/
private theorem powerConnection_snd_eq {k : ℕ} {s : Π y, PowerBundle P k y × PowerBundle P k y}
    {y : M}
    (hd₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').1) y)
    (hd₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' (s y').2) y)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) (pencilQuotient k s) y) (hne : (s y).1 ≠ 0) :
    powerConnection α k (fun y' ↦ (s y').2) y =
      pencilQuotient k s y • powerConnection α k (fun y' ↦ (s y').1) y +
        (mvfderiv I (pencilQuotient k s) y).smulRight (s y).1 := by
  -- Near `y`, the second component is the pencil quotient times the first.
  have hev : ∀ᶠ y' in 𝓝 y, (s y').2 = (pencilQuotient k s • fun y' ↦ (s y').1) y' := by
    filter_upwards [VectorBundle.eventually_ne_zero ℝ (b := id) (s := fun y' ↦ (s y').1)
      hd₀.continuousAt hne] with y' hy'
    exact (pencilQuotient_smul_fst hy').symm
  have hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' ((pencilQuotient k s • fun y' ↦ (s y').1) y'))
      y :=
    hd₁.congr_of_eventuallyEq
      (hev.mono fun y' h ↦ congrArg (TotalSpace.mk' (PowerModel k) y') h.symm)
  have hcov := (powerConnection α k).isCovariantDerivativeOnUniv
  rw [← hcov.leibniz_complex (isComplexLinearOperator_powerConnection α k) hd₀ hf]
  exact hcov.congr_of_eventuallyEq hd₁ hd Filter.univ_mem hev

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Step of the proof of
`SymplecticGeometry.IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`:
if `g` is a right inverse of the `(1,0)`-parts of the derivatives of the pair `s` at `y`, and
`∂s¹ = f(y) • ∂s⁰ + ∂f ⊗ s⁰(y)` there for the pencil quotient `f`, with `s⁰(y) ≠ 0`, then
`1 ≤ ‖∂f‖ ‖g‖ ‖s⁰(y)‖`: the vector `g (0, s⁰(y))` is one on which `∂f` takes the value `1`. -/
private theorem one_le_norm_delFunction_mul {k : ℕ}
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M} (hne : (s y).1 ≠ 0)
    (hdel : J.oneZeroPart (powerConnection α k (fun y' ↦ (s y').2) y) =
      pencilQuotient k s y • J.oneZeroPart (powerConnection α k (fun y' ↦ (s y').1) y) +
        (J.delFunction (pencilQuotient k s) y).smulRight (s y).1)
    {g : PowerBundle P k y × PowerBundle P k y →L[ℝ] TangentSpace I y}
    (hg : pairOneZeroPart J α k s y ∘L g = ContinuousLinearMap.id ℝ _) :
    1 ≤ ‖J.delFunction (pencilQuotient k s) y‖ * (‖g‖ * ‖(s y).1‖) := by
  set w : PowerBundle P k y × PowerBundle P k y := (0, (s y).1)
  have hgw := congrArg (· w) hg
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, pairOneZeroPart_apply,
    w, Prod.mk.injEq] at hgw
  obtain ⟨h0, h1⟩ := hgw
  have hone : J.delFunction (pencilQuotient k s) y (g w) = 1 := by
    rw [hdel, add_apply, smul_apply, h0, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply] at h1
    exact smul_left_injective ℂ hne (h1.trans (one_smul ℂ _).symm)
  have hnw : ‖w‖ = ‖(s y).1‖ := by simp [w]
  calc (1 : ℝ) = ‖J.delFunction (pencilQuotient k s) y (g w)‖ := by rw [hone, norm_one]
    _ ≤ ‖J.delFunction (pencilQuotient k s) y‖ * ‖g w‖ := (J.delFunction _ y).le_opNorm _
    _ ≤ ‖J.delFunction (pencilQuotient k s) y‖ * (‖g‖ * ‖(s y).1‖) := by
        gcongr
        rw [← hnw]
        exact g.le_opNorm w

variable [FiniteDimensional ℝ E] [CompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **`∂` of the pencil quotient dominates where the pair is small.** Let `M` be compact, with a
continuous Riemannian metric, `σ` compatible with `J`, `α` a connection form, and `D` rescaled
unitary charts of radius `ρ₀ > 0`. Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic
sequences which is uniformly transverse with constant `η > 0`, and let `κ > 0`. Then for `k`
large, at every point `y` with `‖s k y‖ < η`, `(s k y).1 ≠ 0` and `‖s k y‖ ≤ 2 * ‖(s k y).1‖`,
the operator norm of `∂̄` of the pencil quotient at `y` is less than `κ` times that of `∂`.
Taking `κ ≤ 1`, the pencil quotient has no critical point there. -/
theorem IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
    (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
    (ht : IsUniformlyTransversePair J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M, ‖s k y‖ < η → (s k y).1 ≠ 0 →
      ‖s k y‖ ≤ 2 * ‖(s k y).1‖ →
      ‖J.dbarFunction (pencilQuotient k (s k)) y‖ <
        κ * ‖J.delFunction (pencilQuotient k (s k)) y‖ := by
  obtain ⟨C₀, hC₀⟩ := D.exists_rpow_mul_norm_zeroOnePart_powerConnection_le hJ hα hρ₀ hs₀
  obtain ⟨C₁, hC₁⟩ := D.exists_rpow_mul_norm_zeroOnePart_powerConnection_le hJ hα hρ₀ hs₁
  filter_upwards [isUniformlyTransversePair_def.1 ht, hC₀, hC₁,
    hs₀.eventually_contMDiff D hρ₀, hs₁.eventually_contMDiff D hρ₀,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₀).1,
    ((D.isAsymptoticallyHolomorphic_def _).1 hs₁).1,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_mul_rpow_neg_half_lt (C₁ + 2 * C₀) (mul_pos hκ hη)]
    with k hk hk₀ hk₁ hc₀ hc₁ hr₀ hr₁ hkk hk0 hsmall y hy hne hy₁
  set f := pencilQuotient k (s k)
  set s₀ : Π y, PowerBundle P k y := fun y ↦ (s k y).1
  set s₁ : Π y, PowerBundle P k y := fun y ↦ (s k y).2
  set c := (2 * Real.pi * k) ^ (-1 / 2 : ℝ)
  have hc : 0 < c := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    positivity
  have hs₀y : 0 < ‖s₀ y‖ := norm_pos_iff.2 hne
  -- The Leibniz rule splits the `(1,0)`- and `(0,1)`-parts of `D_k s¹` at `y`.
  have hfs := powerConnection_snd_eq (α := α) ((hc₀ y).mdifferentiableAt (by simp))
    ((hc₁ y).mdifferentiableAt (by simp))
    (D.mdifferentiableAt_pencilQuotient hkk ((hr₀ y).1.differentiableAt (by simp))
      ((hr₁ y).1.differentiableAt (by simp)) hne) hne
  have hdel : J.oneZeroPart (powerConnection α k s₁ y) =
      f y • J.oneZeroPart (powerConnection α k s₀ y) + (J.delFunction f y).smulRight (s₀ y) := by
    rw [hfs, J.oneZeroPart_add, J.oneZeroPart_complex_smul, J.oneZeroPart_mvfderiv_smulRight]
  have hdbar : J.zeroOnePart (powerConnection α k s₁ y) =
      f y • J.zeroOnePart (powerConnection α k s₀ y) + (J.dbarFunction f y).smulRight (s₀ y) := by
    rw [hfs, J.zeroOnePart_add, J.zeroOnePart_complex_smul, J.zeroOnePart_mvfderiv_smulRight]
  -- Uniform transversality bounds `∂f` below: `1 ≤ ‖∂f‖ c η⁻¹ ‖s⁰ y‖`.
  obtain ⟨g, hg, hgn⟩ := (le_pairTransversalityQuantity_iff hk0 hη (s k) y).1 (hk y) hy
  have hlow : 1 ≤ ‖J.delFunction f y‖ * (c * η⁻¹ * ‖s₀ y‖) :=
    (one_le_norm_delFunction_mul hne hdel hg).trans (by gcongr)
  -- Asymptotic holomorphy bounds `∂̄f` above: `c ‖∂̄f‖ ‖s⁰ y‖ < κ η`. First
  -- `∂̄f ⊗ s⁰ y = ∂̄s¹ - f y • ∂̄s⁰` with `‖f y‖ ≤ 2` gives `‖∂̄f‖ ‖s⁰ y‖ ≤ ‖∂̄s¹‖ + 2 ‖∂̄s⁰‖`.
  have hf2 : ‖f y‖ ≤ 2 := norm_pencilQuotient_le ((norm_snd_le (s k y)).trans hy₁) hne
  have hup : ‖J.dbarFunction f y‖ * ‖s₀ y‖ ≤
      ‖J.zeroOnePart (powerConnection α k s₁ y)‖ +
        2 * ‖J.zeroOnePart (powerConnection α k s₀ y)‖ := by
    rw [← le_div_iff₀ hs₀y]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hs₀y, ← norm_smul]
    have hv : J.dbarFunction f y v • s₀ y = J.zeroOnePart (powerConnection α k s₁ y) v -
        f y • J.zeroOnePart (powerConnection α k s₀ y) v := by
      rw [hdbar, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      abel
    rw [hv]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have h₁ := (J.zeroOnePart (powerConnection α k s₁ y)).le_opNorm v
    have h₀ := (J.zeroOnePart (powerConnection α k s₀ y)).le_opNorm v
    have : ‖f y‖ * ‖J.zeroOnePart (powerConnection α k s₀ y) v‖ ≤
        2 * (‖J.zeroOnePart (powerConnection α k s₀ y)‖ * ‖v‖) :=
      mul_le_mul hf2 h₀ (norm_nonneg _) zero_le_two
    linarith
  -- Then the rescaled bounds on `∂̄sⁱ` and the choice of `k`.
  have hupc : c * (‖J.dbarFunction f y‖ * ‖s₀ y‖) < κ * η := by
    refine lt_of_le_of_lt ?_ hsmall
    calc c * (‖J.dbarFunction f y‖ * ‖s₀ y‖)
        ≤ c * (‖J.zeroOnePart (powerConnection α k s₁ y)‖ +
          2 * ‖J.zeroOnePart (powerConnection α k s₀ y)‖) := by gcongr
      _ ≤ C₁ * (k : ℝ) ^ (-1 / 2 : ℝ) + 2 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
        have := hk₀ y
        have := hk₁ y
        linarith
      _ = (C₁ + 2 * C₀) * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
  -- Combining the two bounds.
  have hkey : (c * ‖s₀ y‖) * ‖J.dbarFunction f y‖ <
      (c * ‖s₀ y‖) * (κ * ‖J.delFunction f y‖) := by
    calc (c * ‖s₀ y‖) * ‖J.dbarFunction f y‖ = c * (‖J.dbarFunction f y‖ * ‖s₀ y‖) := by ring
      _ < κ * η := hupc
      _ ≤ κ * η * (‖J.delFunction f y‖ * (c * η⁻¹ * ‖s₀ y‖)) := by
        have : 0 ≤ κ * η := by positivity
        nlinarith
      _ = (c * ‖s₀ y‖) * (κ * ‖J.delFunction f y‖) := by field_simp
  exact lt_of_mul_lt_mul_left hkey (by positivity)

end Small

end SymplecticGeometry

end
