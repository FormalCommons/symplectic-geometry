/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Quasiholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Sum
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.ChartBall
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
  (`RescaledUnitaryCharts.IsUniformlyTransverseDel.exists_rescaledDist_lt_of_le_norm_zeroOnePart`):
  for `k` large the zeros of `∂ s₁ k` are finitely many and uniformly separated for the
  rescaled distance, so their chart balls of radius `r` are pairwise disjoint
  (`RescaledUnitaryCharts.eventually_disjoint_image_chart_symm_closedBall`); and every point where
  `κ ‖∂ s₁ k‖ ≤ ‖∂̄ s₁ k‖` is close to one of them, hence lies in one of the chart balls
  (`RescaledUnitaryCharts.eventually_exists_norm_le_symm_eq_of_rescaledDist_lt`). Outside the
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
  (`mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le`, Giroux's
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

/-! ### The summed change, for one `k` -/

section Sum

variable (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) [T2Space M]
  {k : ℕ} {T : Finset M} {r κ : ℝ} {c : ℂ} {s : Π y, PowerBundle P k y}

/-- **The summed change is quasiholomorphic.** Let `ρ₀ > 0`, `k₀ ≤ k` with `k ≠ 0`, `0 < r ≤ 1`
and `r < ρ₀ * √k`, let `s` have a `C^1` reading at `0` in the chart centred at every point, and
let the images `K a = (D.chart k a).symm '' closedBall 0 r` of the closed balls about the centres
`a ∈ T` be pairwise disjoint. If, for each `a ∈ T`, the section changed at `a` alone satisfies
`‖∂̄‖ ≤ κ ‖∂‖` on `K a`, and `s` satisfies it outside every `K a`, then the section changed at
every centre of `T` is `κ`-quasiholomorphic. -/
theorem isQuasiholomorphic_sub_smul_sum_criticalPointCorrection_peakPair
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (hρ₀ : 0 < ρ₀) (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k)
    (hs : ∀ y, ContDiffAt ℝ 1 (D.reading k y s) 0)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    (hin : ∀ a ∈ T, ∀ z : StdSpace ι, ‖z‖ ≤ r →
      ‖J.zeroOnePart (powerConnection α k
          (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z))‖ ≤
        κ * ‖J.oneZeroPart (powerConnection α k
          (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z))‖)
    (hout : ∀ x, (∀ a ∈ T, x ∉ (D.chart k a).symm '' closedBall 0 r) →
      ‖J.zeroOnePart (powerConnection α k s x)‖ ≤ κ * ‖J.oneZeroPart (powerConnection α k s x)‖) :
    IsQuasiholomorphic J α k κ
      (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) := by
  refine isQuasiholomorphic_def.2 fun x ↦ ?_
  by_cases hx : ∃ a ∈ T, x ∈ (D.chart k a).symm '' closedBall 0 r
  · obtain ⟨a, ha, z, hz, rfl⟩ := hx
    rw [D.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_mem hρ₀ hk hk0 hr hr1
      hrk hs hd ha ⟨z, hz, rfl⟩]
    exact hin a ha z (mem_closedBall_zero_iff.1 hz)
  · push Not at hx
    rw [D.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_forall_notMem hρ₀ hk hk0
      hr hr1 hrk hs hx]
    exact hout x hx

/-- **The zeros of `∂` of the summed change.** In the setting of
`isQuasiholomorphic_sub_smul_sum_criticalPointCorrection_peakPair`, if, for each `a ∈ T`, the
`(1,0)`-part of `D_k` of the section changed at `a` alone vanishes at no
`(D.chart k a).symm z` with `0 < ‖z‖ ≤ r`, and that of `s` vanishes at no point outside every
`K a`, then the `(1,0)`-part of `D_k` of the section changed at every centre of `T` vanishes only
at points of `T`. -/
theorem mem_of_oneZeroPart_powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_eq_zero
    (hρ₀ : 0 < ρ₀) (hk : k₀ ≤ k) (hk0 : k ≠ 0) (hr : 0 < r) (hr1 : r ≤ 1) (hrk : r < ρ₀ * √k)
    (hs : ∀ y, ContDiffAt ℝ 1 (D.reading k y s) 0)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    (hin : ∀ a ∈ T, ∀ z : StdSpace ι, 0 < ‖z‖ → ‖z‖ ≤ r →
      J.oneZeroPart (powerConnection α k
          (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z)) ≠ 0)
    (hout : ∀ x, (∀ a ∈ T, x ∉ (D.chart k a).symm '' closedBall 0 r) →
      J.oneZeroPart (powerConnection α k s x) ≠ 0)
    {x : M} (hx : J.oneZeroPart (powerConnection α k
      (s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) x) = 0) :
    x ∈ T := by
  by_cases hxT : ∃ a ∈ T, x ∈ (D.chart k a).symm '' closedBall 0 r
  · obtain ⟨a, ha, z, hz, rfl⟩ := hxT
    rcases (norm_nonneg z).eq_or_lt with hz0 | hz0
    · rwa [norm_eq_zero.1 hz0.symm, D.chart_symm_zero hk a]
    · rw [D.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_mem hρ₀ hk hk0 hr hr1
        hrk hs hd ha ⟨z, hz, rfl⟩] at hx
      exact absurd hx (hin a ha z hz0 (mem_closedBall_zero_iff.1 hz))
  · push Not at hxT
    rw [D.powerConnection_sub_smul_sum_criticalPointCorrection_peakPair_of_forall_notMem hρ₀ hk hk0
      hr hr1 hrk hs hxT] at hx
    exact absurd hx (hout x hxT)

/-- **Nondegenerate centres of the summed change.** Let `k₀ ≤ k`, `0 < r < ρ₀ * √k`, and let the
images under `(D.chart k a).symm` of the closed balls of radius `r` about the centres `a ∈ T` be
pairwise disjoint. If a centre `a ∈ T` is a nondegenerate critical point of `-log ‖·‖` of the
section changed at `a` alone, it is one of `-log ‖·‖` of the section changed at every centre of
`T`. -/
theorem isManifoldNondegenerateCriticalPoint_neg_log_norm_sub_smul_sum_criticalPointCorrection
    (hk : k₀ ≤ k) (hr : 0 < r) (hrk : r < ρ₀ * √k)
    (hd : (T : Set M).PairwiseDisjoint fun a ↦ (D.chart k a).symm '' closedBall 0 r)
    {a : M} (ha : a ∈ T)
    (h : IsManifoldNondegenerateCriticalPoint I (fun y ↦ -Real.log
      ‖(s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) y‖) a) :
    IsManifoldNondegenerateCriticalPoint I (fun y ↦ -Real.log
      ‖(s - c⁻¹ • ∑ b ∈ T, D.criticalPointCorrection k b r 0 (D.peakPair k b c s)) y‖) a := by
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [D.eventually_sub_smul_sum_criticalPointCorrection_peakPair_eq_of_mem
    (s := s) (c := c) hk hr hrk hd ha ⟨0, mem_closedBall_self hr.le, D.chart_symm_zero hk a⟩]
    with y hy
  rw [hy]

end Sum

/-! ### Giroux's Proposition 13 -/

/-- **Giroux's Proposition 13.** Let `M` be a closed, Hausdorff, preconnected and boundaryless
manifold, with a continuous Riemannian metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a
connection form and `D` rescaled unitary charts of radius `ρ₀ > 0`. Let `s₁` be asymptotically
holomorphic, uniformly transverse with constant `η₀ > 0` and uniformly transverse in the sense of
`∂` with constant `η > 0`, and let `0 < κ < 1`. There are sections `s k` such that, for `k`
large, `s k` is smooth, `κ`-quasiholomorphic, equal to `s₁ k` on a neighbourhood of the zero set
of `s₁ k`, with the same zero set, and every critical point of `-log ‖s k‖` on the open set where
`s k` does not vanish is nondegenerate.

Milestone: *Giroux's Proposition 13*. -/
theorem IsUniformlyTransverseDel.exists_isQuasiholomorphic [FiniteDimensional ℝ E]
    [CompactSpace M] [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η₀ η κ : ℝ}
    (hη₀ : 0 < η₀) (hη : 0 < η) (hκ : 0 < κ) (hκ₁ : κ < 1)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₁ : D.IsAsymptoticallyHolomorphic s₁)
    (ht₁ : IsUniformlyTransverse J α η₀ s₁) (htd : D.IsUniformlyTransverseDel η s₁) :
    ∃ s : ∀ k : ℕ, Π y, PowerBundle P k y, ∀ᶠ k : ℕ in Filter.atTop,
      ∃ hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)),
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
    htd.exists_rescaledDist_lt_of_le_norm_zeroOnePart D hg hJ hα hρ₀ hη hκ hs₁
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
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrr₃ : r ≤ r₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr₄ : r ≤ r₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrρ₁ : r ≤ ρ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  -- The centres: the zeros of `∂ s₁ k`, as a finite set when they are finitely many.
  set Z : ℕ → Set M := fun k ↦ {a | J.oneZeroPart (powerConnection α k (s₁ k) a) = 0}
  set T : ℕ → Finset M := fun k ↦ if h : (Z k).Finite then h.toFinset else ∅
  refine ⟨fun k ↦ s₁ k - c⁻¹ • ∑ b ∈ T k,
    D.criticalPointCorrection k b r 0 (D.peakPair k b c (s₁ k)), ?_⟩
  filter_upwards [hL15 (r / 2) (half_pos hr), hQ r hr hrr₁, hNZ r hr hrr₂, hND, hSum r hr hrr₄,
    D.eventually_disjoint_image_chart_symm_closedBall hg hρ₀ r,
    D.eventually_exists_norm_le_symm_eq_of_rescaledDist_lt hg hρ₀ (r / 2),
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
    have := hsep (hmem.1 ha) (hmem.1 hb) hab
    linarith
  have hs1 : ∀ y, ContDiffAt ℝ 1 (D.reading k y (s₁ k)) 0 := fun y ↦ (hsk y).1.of_le (by simp)
  have hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) :=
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
    nlinarith [rescaledDist_nonneg I k a ((D.chart k a).symm z)]
  have hq : IsQuasiholomorphic J α k κ s :=
    D.isQuasiholomorphic_sub_smul_sum_criticalPointCorrection_peakPair hρ₀ hk hk0 hr hr1 hrk hs1
      hd (fun a ha z hz ↦ ((hQk a (hmem.1 ha)).2 z hz).1) fun x hx ↦ (hout x hx).le
  obtain ⟨hnZ, hzero⟩ := hSumk c (T k) (fun a ha ↦ hmem.1 ha) hd
  refine ⟨hsm, hq, hnZ, hzero fun a ha y hy ↦ hNZk a (hmem.1 ha) y hy, ?_⟩
  -- A critical point of `-log ‖s‖` is a zero of `∂ s`, hence a centre `x ∈ T k`.
  rintro ⟨x, hx0⟩ hx
  have hdel : J.oneZeroPart (powerConnection α k s x) = 0 :=
    (mvfderiv_neg_log_norm_eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le
      (isQuasiholomorphic_def.1 hq x) hκ₁ ((hsm x).mdifferentiableAt (by simp))
      (mem_nonzeroOpens.1 hx0)).1 (mem_criticalPoints.1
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
  exact D.isManifoldNondegenerateCriticalPoint_neg_log_norm_sub_smul_sum_criticalPointCorrection
    hk hr hrk hd ha ((isManifoldNondegenerateCriticalPoint_comp_subtypeVal_iff (I := I) (U := ⊤)
      (f := fun y ↦ -Real.log ‖(s₁ k - c⁻¹ •
        D.criticalPointCorrection k x r 0 (D.peakPair k x c (s₁ k))) y‖)).1
      (hNDk x (hmem.1 ha) r hr hrr₃ hne ⊤ trivial))

end RescaledUnitaryCharts

end SymplecticGeometry

end
