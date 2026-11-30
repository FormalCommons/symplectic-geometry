/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.QuadraticPeakSection
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.LocalCorrection
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Existence

/-!
# Correcting the numerator of a pair for `∂` of the pencil quotient

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`, and let `M` carry the metric `σ(·, J ·)`.
This file corrects the numerator of a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` at
all centres of a finite set `T` at once, by quadratic peak sections at the centres of `T`. When
the distinct points of `T` are at rescaled distance at least `R`, the cut-off quantity
`RescaledUnitaryCharts.quotientDelCutQuantity` of the corrected pair is bounded below near every
centre of `T`, up to a Gaussian error in `R`, and drops by at most a multiple of the size of the
coefficients everywhere. Iterating this over the colours of a net, starting from a pair of
asymptotically holomorphic sequences, bounds the cut-off quantity below everywhere. Running the
iteration twice, once for each component, gives pairs that satisfy the transversality condition
for `∂` of the pencil quotient on top of the conditions for the pair and for its components.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_quotientDel_of_separated`: the
  counterpart for the pencil quotient of
  `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_pair_of_separated` and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_del_of_separated`, with the lower
  bound `δ / log (1 / δ) ^ p - C₂ * δ * exp (-c₂ * R ^ 2)` on the images of the balls of a radius
  `r₁ ∈ (0, 1]` in the charts at the centres. The radius `r₁` depends only on the cut-off `ε` and
  the bound `B` on the pair, not on the counting constant of `T`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_forall_le_quotientDelCutQuantity_sub_snd`:
  one pass of the colouring iteration. For a sequence `s₀` of pairs with asymptotically
  holomorphic components and `lam > 0`, an asymptotically holomorphic correction `t` of the
  second component, with `2`-jet norm at most `lam` for large `k`, bounds the cut-off quantity of
  `((s₀ k)⁰, (s₀ k)¹ - t k)` below by a positive constant everywhere, for large `k`.
* `SymplecticGeometry.IsUniformlyTransversePair.exists_isUniformlyTransverseQuotientDel`: a
  sequence of pairs with asymptotically holomorphic components, uniformly transverse with
  constant `η₀ > 0` as a pair and in each component, can be changed into one with the same
  properties for `η₀ / 2` that is also uniformly transverse in the sense of `∂` of the pencil
  quotient (`SymplecticGeometry.RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel`), with
  threshold `η₀ / 2`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransverseQuotientDel`: such
  sequences exist, by the previous result applied to those of
  `SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransversePair`.

Like `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_del_of_separated`, the proof of
the first is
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

The proof of the second adapts that of
`SymplecticGeometry.IsUniformlyTransverse.exists_isUniformlyTransverseDel`, with the step over the
colours adapted from the private `exists_forall_le_delTransversalityQuantity_of_coloring` of
`Weinstein/Complement/Transversality/Global.lean`. The constants are fixed in this order: the bound
`B` on the jets of `s₀`, plus a margin of `1`; the radius `r₁` for `B`; the counting constant of
the net of `SymplecticGeometry.RescaledUnitaryCharts.exists_eventually_forall_le_of_coloring`
with cover radius `r₁`; the constants of the corrections; and those of
`exists_coloring_iteration_constants`. The coefficients at the centres of colour `j`
have norm at most `δ j`, so every partial sum of the corrections has `3`-jet norm at most
`∑ j, K * δ j ≤ b 0 ≤ min (1 / 2) (lam / 2)`; hence every pair met during the iteration
satisfies the bound `B`, whatever the counting constant of the net.

The third result takes the threshold `ε = η₀ / 2` and applies the second twice: first to the
pairs `s₀`, then, with a smaller bound `lam`, to the swapped pairs after the first pass, so that
the first component is corrected as the numerator of the swap. The second correction has
`2`-jet norm at most `lam`, so by
`SymplecticGeometry.RescaledUnitaryCharts.abs_quotientDelCutQuantity_add_sub_le_jetNorm`, for a
stability constant fixed between the two passes, it lowers the cut-off quantity of the first
pass by at most half its lower bound. Both corrections have `1`-jet norm at most `η₀ / 2`, so
`SymplecticGeometry.IsUniformlyTransversePair.add_of_jetNorm_le` and
`SymplecticGeometry.IsUniformlyTransverse.add_of_jetNorm_le` keep the conditions for the pair and
for its components with constant `η₀ / 2`, as in the proof of
`SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransversePair`. Where
`η₀ / 2 ≤ ‖s y‖ ≤ 2 * ‖(s y)⁰‖`, the lower bound on the cut-off quantity of the final pair is one
on its transversality quantity
(`RescaledUnitaryCharts.le_quotientDelTransversalityQuantity_of_le_quotientDelCutQuantity`),
and the same holds for the swapped pair where `‖s y‖ ≤ 2 * ‖(s y)¹‖`.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  proof of Proposition 2, for the argument over one colour followed here
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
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


/-- The iteration over the colours `c : M → Fin N` of a finite set `S` of centres, for one `k`,
starting from the pair `(s₁, u₀)` and correcting its second component: colour `j` is corrected
with coefficients of size `δ j`, by `hcorr`, which is the conclusion of
`exists_correction_quotientDel_of_separated` for `δ j` applied to the partial sums, and the lower
bound `b j` holds near the centres of the colours below `j`. The coefficients at a centre of
colour `j` have norm at most `δ j`. It is `exists_forall_le_sum_of_coloring` for the corrections
`-D.quadraticPeakSection k x (δ (c x) • w)` and the cut-off quantity of `(s₁, u₀ + ·)`. -/
private theorem exists_forall_le_quotientDelCutQuantity_of_coloring [DecidableEq ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {ε : ℝ} {k : ℕ}
    {S : Finset M} {N : ℕ} (c : M → Fin N) {s₁ u₀ : Π y, PowerBundle P k y} {C₁ C₂ c₂ R r₁ : ℝ}
    {p : ℕ} {b δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (hold : ∀ j, b (j + 1) ≤ b j - C₁ * δ j)
    (hnew : ∀ j < N,
      b (j + 1) ≤ δ j / Real.log (1 / δ j) ^ p - C₂ * δ j * Real.exp (-c₂ * R ^ 2))
    (hsep : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → c x = c x' → R ≤ rescaledDist I k x x')
    (hcorr : ∀ j < N, ∀ T ⊆ S, (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
      ∀ U ⊆ S, ∀ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ U, ‖w x‖ ≤ δ (c x)) →
      ∃ w' : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ T, ‖w' x‖ ≤ δ j) ∧
        (∀ x ∈ T, ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
          δ j / Real.log (1 / δ j) ^ p - C₂ * δ j * Real.exp (-c₂ * R ^ 2) ≤
            D.quotientDelCutQuantity ε k (fun y ↦ (s₁ y,
              (u₀ - ∑ x ∈ U, D.quadraticPeakSection k x (w x)) y -
                ∑ x' ∈ T, D.quadraticPeakSection k x' (w' x') y)) ((D.chart k x).symm z)) ∧
        ∀ y : M, D.quotientDelCutQuantity ε k (fun y ↦ (s₁ y,
            (u₀ - ∑ x ∈ U, D.quadraticPeakSection k x (w x)) y)) y - C₁ * δ j ≤
          D.quotientDelCutQuantity ε k (fun y ↦ (s₁ y,
            (u₀ - ∑ x ∈ U, D.quadraticPeakSection k x (w x)) y -
              ∑ x' ∈ T, D.quadraticPeakSection k x' (w' x') y)) y) :
    ∃ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ S, ‖w x‖ ≤ δ (c x)) ∧
      ∀ x ∈ S, ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
        b N ≤ D.quotientDelCutQuantity ε k (fun y ↦ (s₁ y,
          (u₀ - ∑ x ∈ S, D.quadraticPeakSection k x (w x)) y)) ((D.chart k x).symm z) := by
  classical
  -- The coefficient `w` at a centre `x` stands for `δ (c x) • w`.
  set f : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι) → Π y, PowerBundle P k y :=
    fun x w ↦ -D.quadraticPeakSection k x ((δ (c x) : ℂ) • w)
  have hf (U : Finset M) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
      u₀ + ∑ x ∈ U, f x (w x) =
        u₀ - ∑ x ∈ U, D.quadraticPeakSection k x ((δ (c x) : ℂ) • w x) := by
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hnorm {x : M} {w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)} (hw : ‖w‖ ≤ 1) :
      ‖(δ (c x) : ℂ) • w‖ ≤ δ (c x) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hδ _).le]
    exact mul_le_of_le_one_right (hδ _).le hw
  obtain ⟨w, hw, hlow⟩ := exists_forall_le_sum_of_coloring f
    (fun v y ↦ D.quotientDelCutQuantity ε k (fun y ↦ (s₁ y, (u₀ + v) y)) y)
    (fun x ↦ (D.chart k x).symm '' closedBall 0 r₁) c (fun j _ ↦ hold j) hnew
    (fun j hj U hUS w hw ↦ by
      set T := S.filter fun x ↦ (c x : ℕ) = j
      obtain ⟨w', hw', hT, hall⟩ := hcorr j hj T (Finset.filter_subset _ _)
        (fun x hx x' hx' hne ↦ hsep x (Finset.mem_filter.1 hx).1 x'
          (Finset.mem_filter.1 hx').1 hne
          (Fin.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm)))
        U hUS (fun x ↦ (δ (c x) : ℂ) • w x) fun x hx ↦ hnorm (hw x hx)
      -- On the colour `j`, the coefficient `(δ j)⁻¹ • w' x` stands for `w' x`.
      have hT' : ∑ x ∈ T, f x (((δ j : ℂ))⁻¹ • w' x) =
          -∑ x ∈ T, D.quadraticPeakSection k x (w' x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [f, (Finset.mem_filter.1 hx).2, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hδ j).ne'), one_smul]
      have heq : u₀ + (∑ x ∈ U, f x (w x) + ∑ x ∈ T, f x (((δ j : ℂ))⁻¹ • w' x)) =
          fun y ↦ (u₀ - ∑ x ∈ U, D.quadraticPeakSection k x ((δ (c x) : ℂ) • w x)) y -
            ∑ x ∈ T, D.quadraticPeakSection k x (w' x) y := by
        rw [hT', ← add_assoc, hf]
        funext y
        simp [sub_eq_add_neg, Finset.sum_apply]
      refine ⟨fun x ↦ ((δ j : ℂ))⁻¹ • w' x, fun x hx ↦ ?_, fun x hx y hy ↦ ?_,
        fun x _ y _ ↦ ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hδ j).le,
          inv_mul_le_iff₀ (hδ j), mul_one]
        exact hw' x hx
      · obtain ⟨z, hz, rfl⟩ := hy
        simp only
        rw [heq]
        exact hT x hx z hz
      · simp only
        rw [heq, hf]
        exact hall y)
  refine ⟨fun x ↦ (δ (c x) : ℂ) • w x, fun x hx ↦ hnorm (hw x hx), fun x hx z hz ↦ ?_⟩
  have := hlow x hx _ (Set.mem_image_of_mem _ hz)
  rwa [hf] at this

/-- **One pass of the colouring iteration for `∂` of the pencil quotient.** Let `M` be compact,
Hausdorff, preconnected and boundaryless, with the metric `σ(·, J ·)`, let `α` be a connection
form, `ρ₀ > 0`, `ι` nonempty and `ε > 0`. Let `s₀` be a sequence of pairs of sections of
`PowerBundle P k` whose two components are asymptotically holomorphic, and let `lam > 0`. Then
there is an asymptotically holomorphic sequence `t` of sections, with `D.jetNorm k 2 (t k) ≤ lam`
everywhere for all large `k`, such that for some `η > 0` and all large `k` the cut-off quantity
`D.quotientDelCutQuantity ε k` of the pair `((s₀ k)⁰, (s₀ k)¹ - t k)` is at least `η` at every
point. -/
theorem exists_forall_le_quotientDelCutQuantity_sub_snd [CompactSpace M] [T2Space M]
    [I.Boundaryless] [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [DecidableEq ι] [Nonempty ι]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {ε : ℝ} (hε : 0 < ε)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₀' : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2) {lam : ℝ} (hlam : 0 < lam) :
    ∃ t : ∀ k : ℕ, Π y, PowerBundle P k y, D.IsAsymptoticallyHolomorphic t ∧
      (∀ᶠ k in Filter.atTop, ∀ y, D.jetNorm k 2 (t k) y ≤ lam) ∧
      ∃ η > 0, ∀ᶠ k in Filter.atTop, ∀ y,
        η ≤ D.quotientDelCutQuantity ε k (fun y ↦ ((s₀ k y).1, (s₀ k y).2 - t k y)) y := by
  classical
  set m := Module.finrank ℝ (StdSpace ι)
  -- The constants, in the order of the design: the bound `B` on the pairs, the radius `r₁`, the
  -- net, the constants of the corrections and then those of the iteration.
  obtain ⟨hs₀sm, hs₀B⟩ := (D.isAsymptoticallyHolomorphic_def _).1 hs₀
  obtain ⟨hs₀sm', hs₀B'⟩ := (D.isAsymptoticallyHolomorphic_def _).1 hs₀'
  obtain ⟨B₀, hB₀⟩ := hs₀B 3
  obtain ⟨B₀', hB₀'⟩ := hs₀B' 3
  obtain ⟨r₁, hr₁, -, Hcorr⟩ :=
    D.exists_correction_quotientDel_of_separated hg hJ hα hρ₀ hε (max B₀ B₀' + 1)
  obtain ⟨C₀, hcol⟩ := D.exists_eventually_forall_le_of_coloring hg hρ₀ hr₁
  obtain ⟨p, -, δ₀, hδ₀, C₁, C₂, c₂, hc₂, H⟩ := Hcorr C₀ m
  obtain ⟨K, c, -, Hsum⟩ := D.exists_jetNorm_sum_quadraticPeakSection_le hg hJ hα hρ₀ C₀ m 3
  obtain ⟨R, hR, b, δ, hb, hb0, hbanti, hδ, hold, hnew⟩ := exists_coloring_iteration_constants p m
    (max C₁ K) C₂ (lt_min hδ₀ (lt_min one_pos hlam)) hc₂ C₀
  have hb0' : b 0 ≤ 1 / 2 ∧ b 0 ≤ lam / 2 := by
    have := min_le_right δ₀ (min 1 lam)
    constructor <;> linarith [min_le_left 1 lam, min_le_right 1 lam]
  set N₀ := ⌈C₀ * R ^ m⌉₊
  have hold' (j : ℕ) (C' : ℝ) (hC' : C' ≤ max C₁ K) : C' * δ j ≤ b j - b (j + 1) := by
    have : C' * δ j ≤ max C₁ K * δ j := by gcongr; exact (hδ j).1.le
    linarith [hold j]
  -- The lower bound of `exists_correction_quotientDel_of_separated` is at least that of the
  -- iteration.
  have hnew' (j : ℕ) (hj : (j : ℝ) < C₀ * R ^ m) :
      b (j + 1) ≤ δ j / Real.log (1 / δ j) ^ p - C₂ * δ j * Real.exp (-c₂ * R ^ 2) := by
    have hL : 0 ≤ δ j / Real.log (1 / δ j) ^ p :=
      div_nonneg (hδ j).1.le (pow_nonneg (Real.log_nonneg
        ((one_le_div (hδ j).1).2 (hδ j).2.2)) _)
    linarith [hnew j hj]
  -- For each large `k`: centres, and coefficients of norm at most `1` that bound the cut-off
  -- quantity below and keep the `2`-jet of the correction at most `lam`.
  have hstep := hcol _ (fun k S w ↦ (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
      ∀ y, D.jetNorm k 2 (∑ x ∈ S, D.quadraticPeakSection k x (w x)) y ≤ lam)
    (fun k S w y ↦ D.quotientDelCutQuantity ε k (fun y ↦
      ((s₀ k y).1, (s₀ k y).2 - (∑ x ∈ S, D.quadraticPeakSection k x (w x)) y)) y) hR hbanti
    (fun j _ ↦ (H (δ j) (hδ j).1 ((hδ j).2.1.trans_le (min_le_left _ _))).mono
      fun k h T hT ↦ h T R (by linarith) hT)
    (by
      filter_upwards [hB₀, hB₀', Hsum, hs₀sm, hs₀sm',
        D.eventually_contDiffAt_reading_and_dbarReading_sum_quadraticPeakSection hρ₀]
        with k hB₀k hB₀'k hsumk hs₀k hs₀'k hsmk S hcount N hN col hc hcorr
      -- Split a partial sum by colours; colour `j` has coefficients of norm at most `δ j`.
      have hsplit (U : Finset M) (hU : U ⊆ S) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι))
          (hw : ∀ x ∈ U, ‖w x‖ ≤ δ (col x)) (y : M) :
          D.jetNorm k 3 (∑ x ∈ U, D.quadraticPeakSection k x (w x)) y ≤ b 0 ∧
            D.dbarJetNorm k 3 (∑ x ∈ U, D.quadraticPeakSection k x (w x)) y ≤
              b 0 * (k : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ (col x : ℕ)) (t := Finset.range N)
          fun x _ ↦ Finset.mem_range.2 (col x).isLt]
        have hj (j : ℕ) : D.jetNorm k 3
              (∑ x ∈ U with (col x : ℕ) = j, D.quadraticPeakSection k x (w x)) y ≤
              b j - b (j + 1) ∧
            D.dbarJetNorm k 3
              (∑ x ∈ U with (col x : ℕ) = j, D.quadraticPeakSection k x (w x)) y ≤
              (b j - b (j + 1)) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
          obtain ⟨h1, h2, -⟩ := hsumk y _ (card_filter_rescaledDist_le_of_subset
            ((Finset.filter_subset (fun x ↦ (col x : ℕ) = j) U).trans hU) (hcount y)) (δ j) w
            (hδ j).1.le fun x hx ↦ by
              obtain ⟨hxU, hxj⟩ := Finset.mem_filter.1 hx
              simpa only [hxj] using hw x hxU
          have := hold' j K (le_max_right _ _)
          exact ⟨h1.trans this, h2.trans (by gcongr)⟩
        have htel : ∑ j ∈ Finset.range N, (b j - b (j + 1)) ≤ b 0 := by
          rw [Finset.sum_range_sub']; linarith [hb N]
        constructor
        · calc _ ≤ ∑ j ∈ Finset.range N, D.jetNorm k 3
                (∑ x ∈ U with (col x : ℕ) = j, D.quadraticPeakSection k x (w x)) y :=
                D.jetNorm_sum_le_of_contDiffAt_infty fun j _ ↦ (hsmk _ w y).1
            _ ≤ ∑ j ∈ Finset.range N, (b j - b (j + 1)) :=
                Finset.sum_le_sum fun j _ ↦ (hj j).1
            _ ≤ b 0 := htel
        · calc _ ≤ ∑ j ∈ Finset.range N, D.dbarJetNorm k 3
                (∑ x ∈ U with (col x : ℕ) = j, D.quadraticPeakSection k x (w x)) y :=
                D.dbarJetNorm_sum_le_of_contDiffAt_infty fun j _ ↦ hsmk _ w y
            _ ≤ ∑ j ∈ Finset.range N, (b j - b (j + 1)) * (k : ℝ) ^ (-1 / 2 : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ (hj j).2
            _ ≤ b 0 * (k : ℝ) ^ (-1 / 2 : ℝ) := by
                rw [← Finset.sum_mul]; gcongr
      obtain ⟨w, hw, hlow⟩ := D.exists_forall_le_quotientDelCutQuantity_of_coloring col
        (s₁ := fun y ↦ (s₀ k y).1) (u₀ := fun y ↦ (s₀ k y).2) (C₁ := C₁) (fun j ↦ (hδ j).1)
        (fun j ↦ by linarith [hold' j C₁ (le_max_left _ _)])
        (fun j hj ↦ hnew' j (Nat.lt_ceil.1 (hj.trans_le hN))) hc
        (fun j hj T hT hsepT U hU w hw ↦ by
          have hUb := hsplit U hU w hw
          refine hcorr j hj T hT hsepT
            (fun y ↦ ((s₀ k y).1,
              ((fun y ↦ (s₀ k y).2) - ∑ x ∈ U, D.quadraticPeakSection k x (w x)) y))
            (fun y ↦ ⟨(hs₀k y).1.of_le (by simp), (hs₀k y).2.of_le (by simp)⟩) (fun y ↦ ?_)
            (fun y ↦ ⟨(hB₀k y).1.trans (by linarith [le_max_left B₀ B₀']),
              ((D.dbarJetNorm_mono k _ y (by norm_num : 2 ≤ 3)).trans (hB₀k y).2).trans
                (by gcongr; linarith [le_max_left B₀ B₀'])⟩) (fun y ↦ ?_)
          all_goals
            have hneg := D.contDiffAt_reading_and_dbarReading_neg (hsmk U w y)
            rw [sub_eq_add_neg]
          · have hadd := D.contDiffAt_reading_and_dbarReading_add (hs₀'k y) hneg
            exact ⟨hadd.1.of_le (by simp), hadd.2.of_le (by simp)⟩
          · obtain ⟨h1, h2⟩ := D.jetNorm_and_dbarJetNorm_add_le_add (r' := 2) (hs₀'k y) hneg
              ⟨(hB₀'k y).1, (D.dbarJetNorm_mono k _ y (by norm_num : 2 ≤ 3)).trans (hB₀'k y).2⟩
              (by
                rw [jetNorm_neg, dbarJetNorm_neg]
                exact ⟨(hUb y).1,
                  (D.dbarJetNorm_mono k _ y (by norm_num : 2 ≤ 3)).trans (hUb y).2⟩)
            exact ⟨h1.trans (by linarith [le_max_right B₀ B₀', hb0'.1]),
              h2.trans (by gcongr <;> linarith [le_max_right B₀ B₀', hb0'.1])⟩)
      refine ⟨w, ⟨fun x hx ↦ (hw x hx).trans (hδ _).2.2, fun y ↦ ?_⟩, hlow⟩
      have := (hsplit S subset_rfl w hw y).1
      linarith [D.jetNorm_mono k (∑ x ∈ S, D.quadraticPeakSection k x (w x)) y
        (by norm_num : 2 ≤ 3)])
  -- Choose the centres and the coefficients for each `k`.
  obtain ⟨S, hSw⟩ := hstep.choice
  obtain ⟨w, hw⟩ := (hSw.mono fun _ h ↦ h.2).choice
  refine ⟨fun k ↦ ∑ x ∈ S k, D.quadraticPeakSection k x (w k x),
    D.isAsymptoticallyHolomorphic_sum_quadraticPeakSection hg hJ hα hρ₀ S w
      zero_le_one (hSw.mono fun _ h ↦ h.1) (hw.mono fun _ h ↦ h.1.1),
    hw.mono fun _ h ↦ h.1.2, b N₀, hb _, hw.mono fun _ h ↦ h.2⟩

/-- **Sections satisfying the three transversality conditions, from the first two.** Let `M` be
compact, Hausdorff, preconnected and boundaryless, `E` finite-dimensional, with the metric
`σ(·, J ·)`, let `α` be a connection form, `ρ₀ > 0`, `ι` nonempty and `η₀ > 0`. Let `s₀` be a
sequence of pairs of sections of `PowerBundle P k` whose two component sequences are
asymptotically holomorphic, which is uniformly transverse with constant `η₀` as a pair, and each of
whose component sequences is uniformly transverse with constant `η₀`. Then there is a sequence `s`
of pairs with the same properties for the constant `η₀ / 2`, which moreover, for some `η > 0`, is
uniformly transverse in the sense of `∂` of the pencil quotient with constants `η₀ / 2` and
`η`. -/
theorem _root_.SymplecticGeometry.IsUniformlyTransversePair.exists_isUniformlyTransverseQuotientDel
    [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [∀ y, Nonempty (P y)]
    [DecidableEq ι] [Nonempty ι]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).1))
    (hs₀' : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s₀ k y).2))
    (hp₀ : IsUniformlyTransversePair J α η₀ s₀)
    (h₀ : IsUniformlyTransverse J α η₀ (fun k y ↦ (s₀ k y).1))
    (h₁ : IsUniformlyTransverse J α η₀ (fun k y ↦ (s₀ k y).2)) :
    ∃ s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y,
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1) ∧
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2) ∧
      IsUniformlyTransversePair J α (η₀ / 2) s ∧
      IsUniformlyTransverse J α (η₀ / 2) (fun k y ↦ (s k y).1) ∧
      IsUniformlyTransverse J α (η₀ / 2) (fun k y ↦ (s k y).2) ∧
      ∃ η > 0, D.IsUniformlyTransverseQuotientDel (η₀ / 2) η s := by
  have hε : 0 < η₀ / 2 := by positivity
  set AH := D.isAsymptoticallyHolomorphic_def
  -- The first pass corrects the second component, the numerator.
  obtain ⟨t₁, ht₁, ht₁lam, η₁, hη₁, hcut₁⟩ :=
    D.exists_forall_le_quotientDelCutQuantity_sub_snd hg hJ hα hρ₀ hε hs₀ hs₀' hε
  have hu₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2 - t₁ k y :=
    (hs₀'.add D (ht₁.neg D)).congr
      (.of_forall fun k ↦ funext fun y ↦ (sub_eq_add_neg _ _).symm)
  -- The stability constant of the cut-off quantity for the bound `B` on the pairs after the
  -- first pass, and the size `lam` of the second pass, small for it.
  obtain ⟨B₁, hB₁⟩ := ((AH _).1 hs₀).2 2
  obtain ⟨B₂, hB₂⟩ := ((AH _).1 hu₁).2 2
  obtain ⟨C, hC⟩ := D.abs_quotientDelCutQuantity_add_sub_le_jetNorm hρ₀ hε (max B₁ B₂)
  set lam := min (η₀ / 2 / 64) (η₁ / (2 * (|C| + 1)))
  have : 0 < |C| + 1 := by positivity
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hlamε : lam ≤ η₀ / 2 := (min_le_left _ _).trans (by linarith)
  have hClam : |C| * lam ≤ η₁ / 2 := by
    have h1 : (|C| + 1) * lam ≤ (|C| + 1) * (η₁ / (2 * (|C| + 1))) := by
      gcongr; exact min_le_right _ _
    have h2 : (|C| + 1) * (η₁ / (2 * (|C| + 1))) = η₁ / 2 := by field_simp
    nlinarith
  -- The second pass corrects the first component, the denominator, as the numerator of the swap.
  obtain ⟨t₂, ht₂, ht₂lam, η₂, hη₂, hcut₂⟩ :=
    D.exists_forall_le_quotientDelCutQuantity_sub_snd hg hJ hα hρ₀ hε
      (s₀ := fun k y ↦ ((s₀ k y).2 - t₁ k y, (s₀ k y).1)) hu₁ hs₀ hlam
  have hu₀ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1 - t₂ k y :=
    (hs₀.add D (ht₂.neg D)).congr
      (.of_forall fun k ↦ funext fun y ↦ (sub_eq_add_neg _ _).symm)
  have ht₁1 : ∀ᶠ k in Filter.atTop, ∀ y, D.jetNorm k 1 (-t₁ k) y ≤ η₀ / 2 :=
    ht₁lam.mono fun k h y ↦ by
      rw [jetNorm_neg]; exact (D.jetNorm_mono k _ y (by norm_num : 1 ≤ 2)).trans (h y)
  have ht₂1 : ∀ᶠ k in Filter.atTop, ∀ y, D.jetNorm k 1 (-t₂ k) y ≤ η₀ / 2 :=
    ht₂lam.mono fun k h y ↦ by
      rw [jetNorm_neg]
      exact ((D.jetNorm_mono k _ y (by norm_num : 1 ≤ 2)).trans (h y)).trans hlamε
  -- Readings of an asymptotically holomorphic sequence are differentiable at `0`, for `k` large.
  have hdiff {u : ∀ k : ℕ, Π y, PowerBundle P k y} (hu : D.IsAsymptoticallyHolomorphic u) :
      ∀ᶠ k in Filter.atTop, ∀ x : M, DifferentiableAt ℝ (D.reading k x (u k)) 0 :=
    ((AH u).1 hu).1.mono fun k h x ↦ (h x).1.differentiableAt (by simp)
  have hmd {u v : ∀ k : ℕ, Π y, PowerBundle P k y} (hu : D.IsAsymptoticallyHolomorphic u)
      (hv : D.IsAsymptoticallyHolomorphic v) : ∀ᶠ k : ℕ in Filter.atTop,
      MDifferentiable I (I.prod 𝓘(ℝ, PowerModel k))
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (u k y)) ∧
        MDifferentiable I (I.prod 𝓘(ℝ, PowerModel k))
          (fun y ↦ TotalSpace.mk' (PowerModel k) y (v k y)) :=
    ((hu.eventually_contMDiff D hρ₀).and (hv.eventually_contMDiff D hρ₀)).mono
      fun k h ↦ ⟨h.1.mdifferentiable (by simp), h.2.mdifferentiable (by simp)⟩
  -- Conditions 1 and 2 survive both passes with half their constant.
  have hcomp {u t : ∀ k : ℕ, Π y, PowerBundle P k y}
      (hu : IsUniformlyTransverse J α η₀ u) (hua : D.IsAsymptoticallyHolomorphic u)
      (ht : D.IsAsymptoticallyHolomorphic t)
      (ht1 : ∀ᶠ k in Filter.atTop, ∀ y, D.jetNorm k 1 (-t k) y ≤ η₀ / 2) :
      IsUniformlyTransverse J α (η₀ / 2) fun k y ↦ u k y - t k y :=
    ((hu.add_of_jetNorm_le D hg hα hρ₀ (hdiff hua) (hdiff (ht.neg D)) ht1).mono
      (by linarith)).congr (.of_forall fun k ↦ funext fun y ↦ (sub_eq_add_neg _ _).symm)
  have hpair : IsUniformlyTransversePair J α (η₀ / 2)
      fun k y ↦ ((s₀ k y).1 - t₂ k y, (s₀ k y).2 - t₁ k y) := by
    refine ((hp₀.add_of_jetNorm_le D hg hα hρ₀ (t := fun k y ↦ (-t₂ k y, -t₁ k y))
      (hmd hs₀ hs₀') (hmd (ht₂.neg D) (ht₁.neg D))
      (((hdiff (ht₂.neg D)).and (hdiff (ht₁.neg D))).mono fun k h x ↦ ⟨h.1 x, h.2 x⟩)
      ((ht₂1.and ht₁1).mono fun k h x ↦ ⟨h.1 x, h.2 x⟩)).mono (by linarith)).congr
      (.of_forall fun k ↦ funext fun y ↦ ?_)
    ext <;> simp [sub_eq_add_neg]
  refine ⟨fun k y ↦ ((s₀ k y).1 - t₂ k y, (s₀ k y).2 - t₁ k y), hu₀, hu₁, hpair,
    hcomp h₀ hs₀ ht₂ ht₂1, hcomp h₁ hs₀' ht₁ ht₁1, min (η₁ / 2) η₂,
    lt_min (by positivity) hη₂, ?_⟩
  -- Condition 3: the second pass moves the cut-off quantity of the first by at most `η₁ / 2`.
  rw [isUniformlyTransverseQuotientDel_def]
  filter_upwards [hcut₁, hcut₂, hB₁, hB₂, ((AH _).1 hs₀).1, ((AH _).1 hu₁).1, ((AH _).1 ht₂).1,
    ht₂lam, Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0]
    with k hk₁ hk₂ hB₁k hB₂k hs₀k hu₁k ht₂k ht₂k' hk hk0 y hy
  set s₁ : Π y, PowerBundle P k y × PowerBundle P k y :=
    fun y ↦ ((s₀ k y).1, (s₀ k y).2 - t₁ k y)
  set τ : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦ ((-t₂ k) y, 0)
  have hτ : (fun y ↦ ((s₀ k y).1 - t₂ k y, (s₀ k y).2 - t₁ k y)) = s₁ + τ := by
    funext y
    simp [s₁, τ, sub_eq_add_neg]
  have hτ₁ : (fun y ↦ (τ y).1) = -t₂ k := rfl
  have hτ₂ : (fun y ↦ (τ y).2) = 0 := rfl
  set m := max (D.jetNorm k 2 (fun y ↦ (τ y).1) y) (D.jetNorm k 2 (fun y ↦ (τ y).2) y)
  have hm : m ≤ lam := by
    simp only [m, hτ₁, hτ₂, jetNorm_neg, jetNorm_zero_fun]
    exact max_le (ht₂k' y) hlam.le
  have hstab := hC hk hk0 y s₁ τ ((hs₀k y).1.of_le (by simp)) ((hu₁k y).1.of_le (by simp))
    (by rw [hτ₁, reading_neg]; exact (ht₂k y).1.neg.of_le (by simp))
    (by rw [hτ₂, reading_zero]; exact contDiffAt_const)
    ((hB₁k y).1.trans (le_max_left _ _)) ((hB₂k y).1.trans (le_max_right _ _))
    (((le_max_left _ _).trans hm).trans (min_le_left _ _))
    (((le_max_right _ _).trans hm).trans (min_le_left _ _))
  rw [← hτ] at hstab
  have hCm : C * m ≤ η₁ / 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
      ((D.jetNorm_nonneg k 2 _ y).trans (le_max_left _ _))).trans
      ((mul_le_mul_of_nonneg_left hm (abs_nonneg C)).trans hClam)
  refine ⟨fun h ↦ D.le_quotientDelTransversalityQuantity_of_le_quotientDelCutQuantity hy
    (by linarith [norm_nonneg ((s₀ k y).1 - t₂ k y)]) ?_, fun h ↦
    D.le_quotientDelTransversalityQuantity_of_le_quotientDelCutQuantity
      (by rwa [Prod.norm_swap]) ?_ ((min_le_right _ _).trans (hk₂ y))⟩
  · linarith [(abs_le.1 hstab).1, hk₁ y, min_le_left (η₁ / 2) η₂]
  · rw [Prod.norm_swap, Prod.fst_swap]
    linarith [norm_nonneg ((s₀ k y).2 - t₁ k y)]

/-- **Sections satisfying the three transversality conditions.** Let `M` be compact, Hausdorff,
preconnected and boundaryless, `E` finite-dimensional, with the metric `σ(·, J ·)`, let `α` be a
connection form, `D` rescaled unitary charts of radius `ρ₀ > 0` and `ι` nonempty. There are a
sequence `s` of pairs of sections, `s k` of `PowerBundle P k`, whose two component sequences are
asymptotically holomorphic, and constants `η > 0` and `η' > 0`, such that `s` is uniformly
transverse with constant `η` as a pair, each of its component sequences is uniformly transverse
with constant `η`, and `s` is uniformly transverse in the sense of `∂` of the pencil quotient with
constants `η` and `η'`. -/
theorem exists_isUniformlyTransverseQuotientDel [FiniteDimensional ℝ E] [CompactSpace M]
    [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [∀ y, Nonempty (P y)]
    [DecidableEq ι] [Nonempty ι]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) :
    ∃ s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y,
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1) ∧
      D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2) ∧
      ∃ η > 0, IsUniformlyTransversePair J α η s ∧
        IsUniformlyTransverse J α η (fun k y ↦ (s k y).1) ∧
        IsUniformlyTransverse J α η (fun k y ↦ (s k y).2) ∧
        ∃ η' > 0, D.IsUniformlyTransverseQuotientDel η η' s := by
  obtain ⟨s₀, hs₀, hs₀', η₀, hη₀, hp₀, h₀, h₁⟩ := D.exists_isUniformlyTransversePair hg hJ hα hρ₀
  obtain ⟨s, hs, hs', hp, hu₀, hu₁, η', hη', hq⟩ :=
    hp₀.exists_isUniformlyTransverseQuotientDel D hg hJ hα hρ₀ hη₀ hs₀ hs₀' h₀ h₁
  exact ⟨s, hs, hs', η₀ / 2, by positivity, hp, hu₀, hu₁, η', hη', hq⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
