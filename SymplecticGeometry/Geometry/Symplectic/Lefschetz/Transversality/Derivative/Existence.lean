/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.QuadraticPeakSection
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.LocalCorrection

/-!
# Correcting one colour of a separated set for `∂` of the pencil quotient

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`, and let `M` carry the metric `σ(·, J ·)`.
This file corrects the numerator of a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` at
all centres of a finite set `T` at once, by quadratic peak sections at the centres of `T`. When
the distinct points of `T` are at rescaled distance at least `R`, the cut-off quantity
`RescaledUnitaryCharts.quotientDelCutQuantity` of the corrected pair is bounded below near every
centre of `T`, up to a Gaussian error in `R`, and drops by at most a multiple of the size of the
coefficients everywhere.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_quotientDel_of_separated`: the
  counterpart for the pencil quotient of
  `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_pair_of_separated` and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_del_of_separated`, with the lower
  bound `δ / log (1 / δ) ^ p - C₂ * δ * exp (-c₂ * R ^ 2)` on the images of the balls of a radius
  `r₁ ∈ (0, 1]` in the charts at the centres. The radius `r₁` depends only on the cut-off `ε` and
  the bound `B` on the pair, not on the counting constant of `T`.

Like `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_del_of_separated`, the proof is
an instance of `SymplecticGeometry.exists_forall_le_sub_sum_of_forall_le_sub`, for corrections
of the second component only. The global bounds give the hypotheses of the local correction
`SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction_quotientDel` at every centre.
Near a centre `x ∈ T`, the corrections at the other centres form a Gaussian tail in `C²`
(`exists_jetNorm_sum_erase_quadraticPeakSection_le`), and at every point the whole correction
has `2`-jet norm `O(δ)` (`exists_jetNorm_sum_quadraticPeakSection_le`). Both effects on the
cut-off quantity are bounded by
`SymplecticGeometry.RescaledUnitaryCharts.abs_quotientDelCutQuantity_add_sub_le_jetNorm`; where
the perturbation is too large for that lemma, the bound holds since the cut-off quantity lies
between `0` and `ε / 16`.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  proof of Proposition 2, for the argument over one colour followed here
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Metric TauCeti Bundle
open scoped Topology Manifold ContDiff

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

/-- **Correcting one colour of a separated set of centres, for `∂` of the pencil quotient.** Let
`M` be preconnected, Hausdorff and boundaryless, with the metric `σ(·, J ·)`, let `α` be a
connection form, `ρ₀ > 0`, `ι` nonempty and `ε > 0`. For every bound `B` there is a radius
`0 < r₁ ≤ 1` such that for every counting constant `C₀` and exponent `m` there are an exponent
`p > 0`, `δ₀ > 0` and constants `C₁`, `C₂` and `c₂ > 0` such that, for `0 < δ < δ₀`, the following
holds for all large `k`. Let `T` be a finite set of centres with at most `C₀ * (1 + ρ) ^ m` points
at rescaled distance at most `ρ` from any point, for every `ρ ≥ 0`, whose distinct points are at
rescaled distance at least `R ≥ 0`. Let `s` be a pair of sections of `PowerBundle P k` each of
whose components `sⁱ` has readings that are `C³` and `∂̄` readings that are `C²` at the centre of
every chart, with `D.jetNorm k 3 sⁱ ≤ B` and `D.dbarJetNorm k 2 sⁱ ≤ B * k ^ (-1 / 2)`
everywhere. Then there are coefficients `w x` of norm at most `δ` on `T` such that the cut-off
quantity `D.quotientDelCutQuantity ε k t y` of the pair
`t = (s⁰, s¹ - Σ_{x ∈ T} D.quadraticPeakSection k x (w x))` is
* at least `δ / log (1 / δ) ^ p - C₂ * δ * exp (-c₂ * R ^ 2)` at `y = (D.chart k x).symm z`, for
  `x ∈ T` and `‖z‖ ≤ r₁`;
* at least the same quantity for `s` minus `C₁ * δ`, at every point `y`. -/
theorem exists_correction_quotientDel_of_separated [DecidableEq ι] [Nonempty ι] [T2Space M]
    [I.Boundaryless] [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {ε : ℝ} (hε : 0 < ε)
    (B : ℝ) :
    ∃ r₁ > 0, r₁ ≤ 1 ∧ ∀ (C₀ : ℝ) (m : ℕ), ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∃ C₁ C₂ c₂ : ℝ, 0 < c₂ ∧
      ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (T : Finset M) (R : ℝ), 0 ≤ R →
        (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
          ((T.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
        (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
        ∀ s : Π y, PowerBundle P k y × PowerBundle P k y,
        (∀ y, ContDiffAt ℝ 3 (D.reading k y fun y ↦ (s y).1) 0 ∧
          ContDiffAt ℝ 2 (D.dbarReading k y fun y ↦ (s y).1) 0) →
        (∀ y, ContDiffAt ℝ 3 (D.reading k y fun y ↦ (s y).2) 0 ∧
          ContDiffAt ℝ 2 (D.dbarReading k y fun y ↦ (s y).2) 0) →
        (∀ y, D.jetNorm k 3 (fun y ↦ (s y).1) y ≤ B ∧
          D.dbarJetNorm k 2 (fun y ↦ (s y).1) y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        (∀ y, D.jetNorm k 3 (fun y ↦ (s y).2) y ≤ B ∧
          D.dbarJetNorm k 2 (fun y ↦ (s y).2) y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ T, ‖w x‖ ≤ δ) ∧
          (∀ x ∈ T, ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
            δ / Real.log (1 / δ) ^ p - C₂ * δ * Real.exp (-c₂ * R ^ 2) ≤
              D.quotientDelCutQuantity ε k (fun y ↦
                ((s y).1, (s y).2 - ∑ x' ∈ T, D.quadraticPeakSection k x' (w x') y))
                ((D.chart k x).symm z)) ∧
          ∀ y : M, D.quotientDelCutQuantity ε k s y - C₁ * δ ≤
            D.quotientDelCutQuantity ε k (fun y ↦
              ((s y).1, (s y).2 - ∑ x' ∈ T, D.quadraticPeakSection k x' (w x') y)) y := by
  classical
  obtain ⟨B', HB'⟩ := D.exists_forall_jetNormAt_le_of_forall_jetNorm_le hg hJ hα hρ₀ 2 B
  obtain ⟨r₁, hr₁, p, hp, δ₀, hδ₀, H⟩ := D.exists_local_correction_quotientDel hJ hρ₀ hε B'
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, min_le_right _ _, fun C₀ m ↦ ?_⟩
  obtain ⟨C, c, -, Hsum⟩ := D.exists_jetNorm_sum_quadraticPeakSection_le hg hJ hα hρ₀ C₀ m 2
  obtain ⟨C₂, c₂, hc₂, Htail⟩ :=
    D.exists_jetNorm_sum_erase_quadraticPeakSection_le hg hJ hα hρ₀ C₀ m 2 2
  -- The bound on the `2`-jets of the pairs to which the stability lemma is applied.
  set Bs := max B 0 + 1
  obtain ⟨Cs, Hstab⟩ := D.abs_quotientDelCutQuantity_add_sub_le_jetNorm hρ₀ hε Bs
  set C' := max Cs 4
  have hC' : 0 ≤ C' := le_max_of_le_right (by norm_num)
  refine ⟨p, hp, min δ₀ (1 / (max C 0 + 1)), lt_min hδ₀ (by positivity), C' * C, C' * C₂, c₂,
    hc₂, fun δ hδ hδδ₀ ↦ ?_⟩
  have hCδ : C * δ ≤ 1 := by
    have h1 : δ * (max C 0 + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).1 (hδδ₀.trans_le (min_le_right _ _))
    nlinarith [le_max_left C 0, le_max_right C 0]
  filter_upwards [H δ hδ (hδδ₀.trans_le (min_le_left _ _)), Hsum, Htail,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    D.eventually_forall_rescaledDist_symm_le_two hg hρ₀, HB',
    D.eventually_contDiffAt_reading_and_dbarReading_sum_quadraticPeakSection hρ₀]
    with k hloc hsum htail hk hk0 hdist hhyp hsm T R hR hT hsep s hs₁ hs₂ hsB₁ hsB₂
  -- The correction at one centre, of the second component only.
  set f : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι) → Π y, PowerBundle P k y × PowerBundle P k y :=
    fun x w y ↦ (0, D.quadraticPeakSection k x w y) with hf
  have hsum_fst (U : Finset M) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
      (fun y ↦ ((∑ x ∈ U, f x (w x)) y).1) = 0 := by
    funext y; simp [hf, Finset.sum_apply, Prod.fst_sum]
  have hsum_snd (U : Finset M) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
      (fun y ↦ ((∑ x ∈ U, f x (w x)) y).2) = ∑ x ∈ U, D.quadraticPeakSection k x (w x) := by
    funext y; simp [hf, Finset.sum_apply, Prod.snd_sum]
  have hsub (U : Finset M) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
      s - ∑ x ∈ U, f x (w x) = fun y ↦
        ((s y).1, (s y).2 - ∑ x' ∈ U, D.quadraticPeakSection k x' (w x') y) := by
    funext y
    ext
    · simpa using congr_fun (hsum_fst U w) y
    · simpa [Finset.sum_apply] using congr_fun (hsum_snd U w) y
  have hneg {u : Π y, PowerBundle P k y × PowerBundle P k y} :
      (fun y ↦ ((-u) y).1) = -(fun y ↦ (u y).1) ∧ (fun y ↦ ((-u) y).2) = -(fun y ↦ (u y).2) :=
    ⟨by funext y; simp, by funext y; simp⟩
  -- Every sum of corrections over a subset of `T`, with coefficients of norm at most `δ`, has
  -- `2`-jet norm at most `C * δ` everywhere.
  have hsumU (U : Finset M) (hU : U ⊆ T) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι))
      (hw : ∀ x, ‖w x‖ ≤ δ) (y : M) :
      D.jetNorm k 2 (∑ x ∈ U, D.quadraticPeakSection k x (w x)) y ≤ C * δ :=
    (hsum y U (fun ρ hρ ↦ le_trans (by gcongr)
      (hT y ρ hρ)) δ w hδ.le fun x _ ↦ hw x).1
  have hB0 : B ≤ Bs - 1 := by simp only [Bs]; linarith [le_max_left B 0]
  have hBs : 1 ≤ Bs := by simp only [Bs]; linarith [le_max_right B 0]
  have hs2 {u : Π y, PowerBundle P k y} (hu : ∀ y, D.jetNorm k 3 u y ≤ B) (y : M) :
      D.jetNorm k 2 u y ≤ B :=
    (D.jetNorm_mono k u y (by norm_num : 2 ≤ 3)).trans (hu y)
  -- The regularity under which the cut-off quantity is stable.
  set G : M → (Π y, PowerBundle P k y × PowerBundle P k y) → Prop := fun y u ↦
    (ContDiffAt ℝ 2 (D.reading k y fun y ↦ (u y).1) 0 ∧
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (u y).2) 0) ∧
    D.jetNorm k 2 (fun y ↦ (u y).1) y ≤ Bs ∧ D.jetNorm k 2 (fun y ↦ (u y).2) y ≤ Bs
  obtain ⟨w, hw, hnear, hall⟩ := exists_forall_le_sub_sum_of_forall_le_sub f
    (D.quotientDelCutQuantity ε k)
    (fun t y ↦ max (D.jetNorm k 2 (fun y ↦ (t y).1) y) (D.jetNorm k 2 (fun y ↦ (t y).2) y)) G
    (fun x ↦ {y ∈ (D.chart k x).symm '' closedBall 0 (min r₁ 1) | x ∈ T}) hC'
    (fun y a t ha ht ↦ by
      set N := max (D.jetNorm k 2 (fun y ↦ (t y).1) y) (D.jetNorm k 2 (fun y ↦ (t y).2) y)
      have hN : 0 ≤ N := (D.jetNorm_nonneg k 2 _ y).trans (le_max_left _ _)
      have h0 := D.quotientDelCutQuantity_nonneg hε.le k (a - t) y
      rcases le_or_gt N (ε / 64) with hNε | hNε
      · have ht₁ : ContDiffAt ℝ 2 (D.reading k y fun y ↦ ((-t) y).1) 0 := by
          rw [hneg.1, reading_neg]; exact ht.1.1.neg
        have ht₂ : ContDiffAt ℝ 2 (D.reading k y fun y ↦ ((-t) y).2) 0 := by
          rw [hneg.2, reading_neg]; exact ht.1.2.neg
        have h := Hstab hk hk0 y a (-t) ha.1.1 ha.1.2 ht₁ ht₂ ha.2.1 ha.2.2
          (by rw [hneg.1, jetNorm_neg]; exact (le_max_left _ _).trans hNε)
          (by rw [hneg.2, jetNorm_neg]; exact (le_max_right _ _).trans hNε)
        rw [hneg.1, hneg.2, jetNorm_neg, jetNorm_neg, ← sub_eq_add_neg] at h
        have : Cs * N ≤ C' * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN
        linarith [(abs_le.1 h).1]
      · have : 4 * N ≤ C' * N := mul_le_mul_of_nonneg_right (le_max_right _ _) hN
        linarith [D.quotientDelCutQuantity_le ε k a y])
    (fun y ↦ ⟨⟨(hs₁ y).1.of_le (by norm_num), (hs₂ y).1.of_le (by norm_num)⟩,
      (hs2 (fun y ↦ (hsB₁ y).1) y).trans (by linarith),
      (hs2 (fun y ↦ (hsB₂ y).1) y).trans (by linarith)⟩)
    (fun x w hw y hy ↦ by
      have hsm' := (hsm {x} (fun _ ↦ w) y).1
      rw [Finset.sum_singleton] at hsm'
      have hsnd : (fun y ↦ ((s - f x w) y).2) = (fun y ↦ (s y).2) +
          -D.quadraticPeakSection k x w := by funext y; simp [hf, sub_eq_add_neg]
      have hfst : (fun y ↦ ((s - f x w) y).1) = fun y ↦ (s y).1 := by funext y; simp [hf]
      have hjx : D.jetNorm k 2 (D.quadraticPeakSection k x w) y ≤ C * δ := by
        simpa using hsumU {x} (Finset.singleton_subset_iff.2 hy.2) (fun _ ↦ w) (fun _ ↦ hw) y
      have hq : ContDiffAt ℝ 2 (D.reading k y (-D.quadraticPeakSection k x w)) 0 := by
        rw [reading_neg]; exact (hsm'.of_le (by simp)).neg
      have hs₂' : ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).2) 0 :=
        (hs₂ y).1.of_le (by norm_num)
      refine ⟨⟨by rw [hfst]; exact (hs₁ y).1.of_le (by norm_num),
        by rw [hsnd, reading_add]; exact hs₂'.add hq⟩, ?_, ?_⟩
      · rw [hfst]; linarith [hs2 (fun y ↦ (hsB₁ y).1) y]
      · rw [hsnd]
        have := D.jetNorm_add_le hs₂' hq
        rw [jetNorm_neg] at this
        linarith [hs2 (fun y ↦ (hsB₂ y).1) y])
    (fun U hU w hw y ↦ by
      have h := hsumU U hU w hw y
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hsum_fst, reading_zero]; exact contDiffAt_const
      · rw [hsum_snd]; exact (hsm U w y).1.of_le (by simp)
      · rw [hsum_fst, jetNorm_zero_fun]; linarith [le_max_right B 0]
      · rw [hsum_snd]; linarith)
    (fun x ↦
      have ⟨w, hw, hwQ⟩ := hloc x s (hhyp _ hs₁ hsB₁ x) (hhyp _ hs₂ hsB₂ x)
      ⟨w, hw, by
        rintro _ ⟨⟨z, hz, rfl⟩, -⟩
        have hsx := hsub {x} fun _ ↦ w
        simp only [Finset.sum_singleton] at hsx
        rw [hsx]
        exact hwQ z (closedBall_subset_closedBall (min_le_left _ _) hz)⟩)
    (fun w hw x hx y hy ↦ by
      obtain ⟨⟨z, hz, rfl⟩, -⟩ := hy
      have hz1 : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.1 hz).trans (min_le_right _ _)
      rw [hsum_fst, hsum_snd, jetNorm_zero_fun]
      have h := htail T R hR hT hsep x hx _
        (hdist x z (mem_ball_zero_iff.2 (hz1.trans_lt (by norm_num)))) δ w hδ.le
        fun x' _ ↦ hw x'
      exact max_le ((D.jetNorm_nonneg k 2 _ _).trans h) h)
    (fun w hw y ↦ by
      rw [hsum_fst, hsum_snd, jetNorm_zero_fun]
      have h := hsumU T subset_rfl w hw y
      exact max_le ((D.jetNorm_nonneg k 2 _ _).trans h) h)
  rw [hsub] at hnear hall
  refine ⟨w, fun x _ ↦ hw x, fun x hx z hz ↦ ?_, fun y ↦ ?_⟩
  · have := hnear x hx _ ⟨Set.mem_image_of_mem _ hz, hx⟩
    linarith
  · have := hall y
    linarith

end RescaledUnitaryCharts

end SymplecticGeometry

end
