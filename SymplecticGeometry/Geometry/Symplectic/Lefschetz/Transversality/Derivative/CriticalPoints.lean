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
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical points of the pencil quotient

This file is about the critical points of the pencil quotient
`SymplecticGeometry.pencilQuotient k (s k)` of a pair `s = (s⁰, s¹)` of asymptotically
holomorphic sequences of sections. It bounds `∂̄` of the quotient where the pair
is not small and its first component carries a fixed share of its norm, and shows that `∂`
dominates `∂̄` where the pair is small and uniformly transverse.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.mdifferentiableAt_pencilQuotient`: the pencil
  quotient is differentiable where the readings of the components are and the first component
  does not vanish.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_zeroOnePart_pencilQuotient_le`: for a
  pair of asymptotically holomorphic sequences and `η > 0`, there is `C` such that for `k` large,
  at every point `y` with `η / 2 ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖`, the rescaled `∂̄` of the pencil
  quotient, `(2π k)^(-1/2) * ‖J.dbarFunction (pencilQuotient k (s k)) y‖`, is at most
  `C * k ^ (-1/2)`.
* `SymplecticGeometry.IsUniformlyTransversePair.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`:
  if the pair is moreover uniformly transverse with constant `η > 0`, then for every `κ > 0` and
  `k` large, at every point `y` with `‖s k y‖ < η`, `(s k y).1 ≠ 0` and
  `‖s k y‖ ≤ 2 * ‖(s k y).1‖`, `‖∂̄f y‖ < κ * ‖∂f y‖` for the pencil quotient `f`. So `f` has
  no critical point there.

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

## Proof of the domination where the pair is small

Write `f` for the pencil quotient, `∂sⁱ` and `∂̄sⁱ` for the `(1,0)`- and `(0,1)`-parts of the
covariant derivatives of the components at `y`. Near `y` the first component does not vanish
(`VectorBundle.eventually_ne_zero`), so `s¹ = f • s⁰` there, and the Leibniz rule
`SymplecticGeometry.powerConnection_fun_smul` gives `∂s¹ = f(y) • ∂s⁰ + ∂f ⊗ s⁰(y)` and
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

/-- **The pencil quotient is differentiable where the first component does not vanish.** For
`k₀ ≤ k`, if the readings of both components of the pair `s` in the chart centred at `y` are
differentiable at `0` and `(s y).1 ≠ 0`, then the pencil quotient is differentiable at `y`. -/
theorem mdifferentiableAt_pencilQuotient {k : ℕ} (hk : k₀ ≤ k)
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M}
    (h₀ : DifferentiableAt ℝ (D.reading k y (fun y ↦ (s y).1)) 0)
    (h₁ : DifferentiableAt ℝ (D.reading k y (fun y ↦ (s y).2)) 0) (hne : (s y).1 ≠ 0) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (pencilQuotient k s) y := by
  have hx := D.chart_symm_zero hk y
  have hne' : D.reading k y (fun y ↦ (s y).1) 0 ≠ 0 := by
    rw [← norm_pos_iff, norm_reading, hx]
    exact norm_pos_iff.2 hne
  rw [← hx]
  exact D.mdifferentiableAt_pencilQuotient_chart_symm (D.zero_mem_chart_target hk y)
    (D.differentiableAt_quotientReading h₀ h₁ hne')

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
  have hp : MDifferentiableAt I 𝓘(ℝ, ℂ) (pencilQuotient k (s k)) y :=
    D.mdifferentiableAt_pencilQuotient hk hd₀ hd₁ (norm_pos_iff.1 (by rw [← hf₀]; linarith))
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
    rwa [dbarJetNorm_def, jetNormAt_zero] at this
  have hb₁ : ‖D.dbarReading k y (fun y ↦ (s k y).2) 0‖ ≤ C₁ * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have := (hk₁ y).2
    rwa [dbarJetNorm_def, jetNormAt_zero] at this
  have hq0 : ‖q 0‖ ≤ 2 := by
    rw [← hgw, hx, norm_pencilQuotient,
      div_le_iff₀ (by rw [← hf₀]; linarith)]
    exact (norm_snd_le (s k y)).trans hy₁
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
  rw [← D.norm_dbarFun_comp_chart_symm_zero hg hk hk0 hp]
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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

/-- **`∂` of the pencil quotient dominates where the pair is small.** Let `M` be compact, with a
continuous Riemannian metric, `σ` compatible with `J`, `α` a connection form, and `D` rescaled
unitary charts of radius `ρ₀ > 0`. Let `s = (s⁰, s¹)` be a pair of asymptotically holomorphic
sequences which is uniformly transverse with constant `η > 0`, and let `κ > 0`. Then for `k`
large, at every point `y` with `‖s k y‖ < η`, `(s k y).1 ≠ 0` and `‖s k y‖ ≤ 2 * ‖(s k y).1‖`,
the operator norm of `∂̄` of the pencil quotient at `y` is less than `κ` times that of `∂`. In
particular the pencil quotient has no critical point there. -/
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
  have hd₀ := (hc₀ y).mdifferentiableAt (by simp)
  have hd₁ := (hc₁ y).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f y :=
    D.mdifferentiableAt_pencilQuotient hkk ((hr₀ y).1.differentiableAt (by simp))
      ((hr₁ y).1.differentiableAt (by simp)) hne
  -- Near `y`, the second component is the pencil quotient times the first, so the Leibniz rule
  -- splits the covariant derivative of the second component.
  have hev : ∀ᶠ y' in 𝓝 y, s₁ y' = (f • s₀) y' := by
    filter_upwards [VectorBundle.eventually_ne_zero ℝ (b := id) (s := s₀) hd₀.continuousAt hne]
      with y' hy'
    exact (pencilQuotient_smul_fst hy').symm
  have hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y' ↦ TotalSpace.mk' (PowerModel k) y' ((f • s₀) y')) y :=
    hd₁.congr_of_eventuallyEq
      (hev.mono fun y' h ↦ congrArg (TotalSpace.mk' (PowerModel k) y') h.symm)
  have hfs : powerConnection α k s₁ y =
      f y • powerConnection α k s₀ y + (mvfderiv I f y).smulRight (s₀ y) := by
    rw [← powerConnection_fun_smul α k hf hd₀]
    exact (powerConnection α k).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd₁ hd
      Filter.univ_mem hev
  have hdel : J.oneZeroPart (powerConnection α k s₁ y) =
      f y • J.oneZeroPart (powerConnection α k s₀ y) + (J.delFunction f y).smulRight (s₀ y) := by
    rw [hfs, J.oneZeroPart_add, J.oneZeroPart_complex_smul]
    congr 1
    ext v
    rw [J.oneZeroPart_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, J.delFunction_apply,
      Complex.real_smul, smul_eq_mul]
    module
  have hdbar : J.zeroOnePart (powerConnection α k s₁ y) =
      f y • J.zeroOnePart (powerConnection α k s₀ y) + (J.dbarFunction f y).smulRight (s₀ y) := by
    rw [hfs, J.zeroOnePart_add, J.zeroOnePart_complex_smul]
    congr 1
    ext v
    rw [J.zeroOnePart_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      J.dbarFunction_apply, Complex.real_smul, smul_eq_mul]
    module
  -- The right inverse of condition 1 bounds `∂f` below.
  obtain ⟨g, hg, hgn⟩ := (le_pairTransversalityQuantity_iff hk0 hη (s k) y).1 (hk y) hy
  set w : PowerBundle P k y × PowerBundle P k y := (0, s₀ y)
  have hgw := congrArg (· w) hg
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, pairOneZeroPart_apply,
    w, Prod.mk.injEq] at hgw
  obtain ⟨h0, h1⟩ := hgw
  have hone : J.delFunction f y (g w) = 1 := by
    rw [hdel, add_apply, smul_apply, h0, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply] at h1
    exact smul_left_injective ℂ hne (h1.trans (one_smul ℂ _).symm)
  have hnw : ‖w‖ = ‖s₀ y‖ := by simp [w]
  have hlow : 1 ≤ ‖J.delFunction f y‖ * (c * η⁻¹ * ‖s₀ y‖) := by
    calc (1 : ℝ) = ‖J.delFunction f y (g w)‖ := by rw [hone, norm_one]
      _ ≤ ‖J.delFunction f y‖ * ‖g w‖ := (J.delFunction f y).le_opNorm _
      _ ≤ ‖J.delFunction f y‖ * (c * η⁻¹ * ‖s₀ y‖) := by
        gcongr
        calc ‖g w‖ ≤ ‖g‖ * ‖w‖ := g.le_opNorm w
          _ ≤ c * η⁻¹ * ‖s₀ y‖ := by rw [hnw]; gcongr
  -- The asymptotic holomorphy of the components bounds `∂̄f` above.
  have hf2 : ‖f y‖ ≤ 2 := by
    rw [norm_pencilQuotient, div_le_iff₀ (norm_pos_iff.2 hne)]
    exact (norm_snd_le (s k y)).trans hy₁
  have hs₀y : 0 < ‖s₀ y‖ := norm_pos_iff.2 hne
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
