/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Quasiholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.ChartBall
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Sum
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.NoZero
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Nondegenerate
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Zeros
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Giroux's Proposition 13: quasiholomorphic sections with Morse `-log ‖s‖`

Let `s₁` be an asymptotically holomorphic sequence of sections of the powers of a prequantum
line bundle over a closed manifold, uniformly transverse with constant `η₀ > 0` and uniformly
transverse in the sense of `∂` with constant `η > 0`. This file proves Giroux's Proposition 13:
for every `0 < κ < 1` there are sections `s k`, smooth for `k` large, that are
`κ`-quasiholomorphic, agree with `s₁ k` near the zero set of `s₁ k`, have the zero set of
`s₁ k`, and whose function `-log ‖s k‖` on the complement of the zero set has only
nondegenerate critical points.

The section `s k` is `s₁ k` changed near each zero `a` of the `(1,0)`-part `∂ s₁ k` of its
covariant derivative, by the change `s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0
(D.peakPair k a c (s₁ k))` of `Complement/Modification/Local.lean`, summed over all these zeros
as in `Complement/Modification/Sum.lean`, for a fixed radius `r` and a constant `c` with
`‖c • s₁ k‖ ≤ 1`. The proof assembles:

* Giroux's Lemma 15
  (`RescaledUnitaryCharts.IsUniformlyTransverseDel.exists_rescaledEDist_lt_of_le_norm_zeroOnePart`):
  for `k` large the zeros of `∂ s₁ k` are finitely many and uniformly separated for the
  extended rescaled distance, so their chart balls of radius `r` are pairwise disjoint
  (`RescaledUnitaryCharts.eventually_disjoint_image_chart_symm_closedBall_of_rescaledEDist`);
  and every point where `κ ‖∂ s₁ k‖ ≤ ‖∂̄ s₁ k‖` is close to one of them, hence lies in one of
  the chart balls
  (`RescaledUnitaryCharts.eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt`). Outside the
  balls `s k = s₁ k` near each point, so there `‖∂̄ s k‖ < κ ‖∂ s k‖`;
* on each ball, `s k` is the change at its centre alone
  (`RescaledUnitaryCharts.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_mem`),
  which is `κ`-quasiholomorphic there with `∂ ≠ 0` off the centre
  (`RescaledUnitaryCharts.exists_norm_zeroOnePart_le_mul_norm_oneZeroPart_change`) and has no
  zero there
  (`IsUniformlyTransverse.exists_eventually_sub_smul_criticalPointCorrection_peakPair_ne_zero`);
* the balls miss the zero set of `s₁ k`, so `s k = s₁ k` near it and the zero sets agree
  (`IsUniformlyTransverse.exists_eventually_sub_smul_sum_criticalPointCorrection_peakPair`);
* for `κ < 1`, the critical points of `-log ‖s k‖` are the zeros of `∂ s k`
  (`IsQuasiholomorphic.mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero`, Giroux's
  argument in the proof of Proposition 13), so by the above they are the centres of the balls,
  and these are nondegenerate critical points of the change at the centre
  (`RescaledUnitaryCharts.exists_isManifoldNondegenerateCriticalPoint_change`), hence of
  `-log ‖s k‖`, which agrees with it near the centre.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.IsUniformlyTransverseDel.exists_isQuasiholomorphic`:
  Giroux's Proposition 13.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B,
  Proposition 13 and its proof
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

/-- Tau Ceti's line `ℂ` on which the circle acts through the character `z ↦ zᵏ`. -/
local notation "𝕃[" k "]" => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

/-! ### Giroux's Proposition 13 -/

/-- **Giroux's Proposition 13.** Let `M` be a closed, Hausdorff and boundaryless
manifold, with a continuous Riemannian metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form and `D` rescaled unitary charts of radius `ρ₀ > 0`. Let `s₁` be asymptotically
holomorphic, uniformly transverse with constant `η₀ > 0` and uniformly transverse in the sense of
`∂` with constant `η > 0`, and let `0 < κ < 1`. There are sections `s k` such that, for `k`
large, `s k` is smooth, `κ`-quasiholomorphic, equal to `s₁ k` on a neighbourhood of the zero set
of `s₁ k`, with the same zero set, and every critical point of `-log ‖s k‖` on the open set where
`s k` does not vanish is nondegenerate. -/
theorem IsUniformlyTransverseDel.exists_isQuasiholomorphic [FiniteDimensional ℝ E]
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η₀ η κ : ℝ}
    (hη₀ : 0 < η₀) (hη : 0 < η) (hκ : 0 < κ) (hκ₁ : κ < 1)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₁ : D.IsAsymptoticallyHolomorphic s₁)
    (ht₁ : IsUniformlyTransverse J α η₀ s₁) (htd : D.IsUniformlyTransverseDel η s₁) :
    ∃ s : ∀ k : ℕ, Π y, PowerBundle P k y, ∀ᶠ k : ℕ in Filter.atTop,
      ∃ hs : ContMDiff I (I.prod 𝓘(ℝ, 𝕃[k])) ∞
          (fun y ↦ TotalSpace.mk' (𝕃[k]) y (s k y)),
        IsQuasiholomorphic J α k κ (s k) ∧
        (∀ᶠ y in 𝓝ˢ {y | s₁ k y = 0}, s k y = s₁ k y) ∧
        {y | s k y = 0} = {y | s₁ k y = 0} ∧
        ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s k y‖),
          IsManifoldNondegenerateCriticalPoint I
            (fun y : nonzeroOpens hs ↦ -Real.log ‖s k y‖) x := by
  classical
  -- The constant `c`, with `‖c • s₁ k y‖ ≤ 1` for `k` large, from the `0`-jet bound of `s₁`.
  obtain ⟨C, hC⟩ := ((D.isAsymptoticallyHolomorphic_def s₁).1 hs₁).2 0
  set c : ℂ := (((max C 1)⁻¹ : ℝ) : ℂ)
  have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hC1.ne')
  have hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2 := by
    filter_upwards [hC, Filter.eventually_ge_atTop k₀] with k hCk hk y
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hC1.le)]
    calc (max C 1)⁻¹ * ‖s₁ k y‖ ≤ (max C 1)⁻¹ * max C 1 := by
          gcongr
          exact (D.norm_le_jetNorm hk 0 _ y).trans ((hCk y).1.trans (le_max_left _ _))
      _ ≤ 2 := by rw [inv_mul_cancel₀ hC1.ne']; norm_num
  -- The radii.
  obtain ⟨ρ₁, hρ₁, hL15⟩ :=
    htd.exists_rescaledEDist_lt_of_le_norm_zeroOnePart D hg hJ hα hρ₀ hη hκ hs₁
  obtain ⟨r₁, hr₁, hQ⟩ :=
    D.exists_norm_zeroOnePart_le_mul_norm_oneZeroPart_change hg hJ hα hρ₀ hη hs₁ htd hc hcs hκ
  obtain ⟨r₂, hr₂, hNZ⟩ :=
    ht₁.exists_eventually_sub_smul_criticalPointCorrection_peakPair_ne_zero D hg hJ hα hρ₀ hη₀
      hs₁ hcs
  obtain ⟨r₃, hr₃, hND⟩ :=
    D.exists_isManifoldNondegenerateCriticalPoint_change hg hJ hα hρ₀ hη hs₁ htd hc hcs
  obtain ⟨r₄, hr₄, hSum⟩ :=
    ht₁.exists_eventually_sub_smul_sum_criticalPointCorrection_peakPair D hg hJ hα hρ₀ hη₀ hs₁
  set r := min (min (min r₁ r₂) (min r₃ r₄)) (min (ρ₁ / 2) 1)
  have hr : 0 < r := by positivity
  have hrr₁ : r ≤ r₁ := by simp [r]
  have hrr₂ : r ≤ r₂ := by simp [r]
  have hrr₃ : r ≤ r₃ := by simp [r]
  have hrr₄ : r ≤ r₄ := by simp [r]
  have hrρ₁ : r ≤ ρ₁ / 2 := by simp [r]
  have hr1 : r ≤ 1 := by simp [r]
  -- The centres: the zeros of `∂ s₁ k`, as a finite set when they are finitely many.
  set Z : ℕ → Set M := fun k ↦ {a | J.oneZeroPart (powerConnection α k (s₁ k) a) = 0}
  set T : ℕ → Finset M := fun k ↦ if h : (Z k).Finite then h.toFinset else ∅
  refine ⟨fun k ↦ s₁ k - c⁻¹ • ∑ b ∈ T k,
    D.criticalPointCorrection k b r 0 (D.peakPair k b c (s₁ k)), ?_⟩
  filter_upwards [hL15 (r / 2) (half_pos hr), hQ r hr hrr₁, hNZ r hr hrr₂, hND, hSum r hr hrr₄,
    D.eventually_disjoint_image_chart_symm_closedBall_of_rescaledEDist hg hρ₀ r,
    D.eventually_exists_norm_le_symm_eq_of_rescaledEDist_lt hg hρ₀ (r / 2),
    ((D.isAsymptoticallyHolomorphic_def s₁).1 hs₁).1, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, Real.eventually_lt_mul_sqrt r hρ₀]
    with k ⟨hfin, hsep, hnear⟩ hQk hNZk hNDk hSumk hdisj hchart hsk hk hk0 hrk
  have hT : T k = hfin.toFinset := dite_eq_left_of_eq_true (eq_true hfin)
  have hmem : ∀ {a}, a ∈ T k ↔ J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 := by
    intro a
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  set s := s₁ k - c⁻¹ • ∑ b ∈ T k, D.criticalPointCorrection k b r 0 (D.peakPair k b c (s₁ k))
  have hd : (T k : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r := by
    intro a ha b hb hab
    refine hdisj a b ?_
    refine lt_of_lt_of_le ?_ (hsep (hmem.1 ha) (hmem.1 hb) hab)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hs1 : ∀ y, ContDiffAt ℝ 1 (D.reading k y (s₁ k)) 0 := fun y ↦ (hsk y).1.of_le (by simp)
  have hsm : ContMDiff I (I.prod 𝓘(ℝ, 𝕃[k])) ∞
      (fun y ↦ TotalSpace.mk' (𝕃[k]) y (s y)) :=
    D.contMDiff_sub_smul_sum_criticalPointCorrection_peakPair (m := ⊤) hρ₀ hk hk0 hr hr1 hrk
      fun y ↦ (hsk y).1
  -- Outside the balls, `∂̄ s₁ k` is strictly smaller than `κ` times `∂ s₁ k`.
  have hout : ∀ x, (∀ a ∈ T k, x ∉ (D.chart k a).symm '' closedBall 0 r) →
      ‖J.zeroOnePart (powerConnection α k (s₁ k) x)‖ <
        κ * ‖J.oneZeroPart (powerConnection α k (s₁ k) x)‖ := by
    intro x hx
    by_contra h
    obtain ⟨a, ha, hax⟩ := hnear x (not_lt.1 h)
    obtain ⟨z, hz, rfl⟩ := hchart a _ hax
    refine hx a (hmem.2 ha) ⟨z, mem_closedBall_zero_iff.2 ?_, rfl⟩
    have h2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith [rescaledDist_nonneg I k a ((D.chart k a).symm z),
      rescaledDist_lt_of_rescaledEDist_lt_ofReal hax]
  have hq : IsQuasiholomorphic J α k κ s :=
    D.isQuasiholomorphic_sub_smul_sum_criticalPointCorrection_peakPair hρ₀ hk hk0 hr hr1 hrk hs1
      hd (fun a ha z hz ↦ ((hQk a (hmem.1 ha)).2 z hz).1) fun x hx ↦ (hout x hx).le
  obtain ⟨hnZ, hzero⟩ := hSumk c (T k) (fun a ha ↦ hmem.1 ha) hd
  refine ⟨hsm, hq, hnZ, hzero fun a ha y hy ↦ hNZk a (hmem.1 ha) y hy, ?_⟩
  -- A critical point of `-log ‖s‖` is a zero of `∂ s`, hence a centre `x ∈ T k`.
  rintro ⟨x, hx0⟩ hx
  have hdel : J.oneZeroPart (powerConnection α k s x) = 0 :=
    (hq.mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero hκ₁
      ((hsm x).mdifferentiableAt (by simp)) (mem_nonzeroOpens.1 hx0)).1 (mem_criticalPoints.1
        (mem_criticalPoints_comp_subtypeVal (f := fun y ↦ -Real.log ‖s y‖) |>.1 hx))
  have ha :=
    D.mem_of_oneZeroPart_powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_eq_zero
      hρ₀ hk hk0 hr hr1 hrk hs1 hd (fun a ha z hz0 hz ↦ ((hQk a (hmem.1 ha)).2 z hz).2 hz0)
      (fun y hy h0 ↦ by
        have h := hout y hy
        rw [(ContinuousLinearMap.opNorm_zero_iff _).2 h0, mul_zero] at h
        exact (ContinuousLinearMap.opNorm_nonneg _).not_gt h) hdel
  -- The change at `x` makes it a nondegenerate critical point, and agrees with `s` near `x`.
  have hne := hNZk x (hmem.1 ha) x ⟨0, mem_closedBall_self hr.le, D.chart_symm_zero hk x⟩
  refine (isManifoldNondegenerateCriticalPoint_comp_subtypeVal_iff (I := I)
    (f := fun y ↦ -Real.log ‖s y‖)).2 ?_
  exact
    isManifoldNondegenerateCriticalPoint_neg_log_norm_sub_smul_sum_criticalPointCorrection_peakPair
    D hk hr hrk hd ha ((isManifoldNondegenerateCriticalPoint_comp_subtypeVal_iff (I := I) (U := ⊤)
      (f := fun y ↦ -Real.log ‖(s₁ k - c⁻¹ •
        D.criticalPointCorrection k x r 0 (D.peakPair k x c (s₁ k))) y‖)).1
      (hNDk x (hmem.1 ha) r hr hrr₃ hne ⊤ trivial))

end RescaledUnitaryCharts

end SymplecticGeometry

end
