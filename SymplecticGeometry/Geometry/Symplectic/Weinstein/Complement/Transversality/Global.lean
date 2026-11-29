/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.QuadraticPeakSection
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.LocalCorrection

/-!
# Correcting one colour of a separated set for `∂ s`

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`, and let `M` carry the metric `σ(·, J ·)`.
This file corrects a section `s` of `PowerBundle P k` at all centres of a finite set `T` at once,
by quadratic peak sections at the centres of `T`, so that the transversality quantity of `∂ s`,
`RescaledUnitaryCharts.delTransversalityQuantity`, becomes bounded below near every centre of
`T`, up to a Gaussian error in the separation `R` of the points of `T`, while it drops by at most
a multiple of the size of the coefficients everywhere.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_del_of_separated`: the counterpart
  for `∂ s` of `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_of_separated`, with the
  quadratic peak sections `RescaledUnitaryCharts.quadraticPeakSection` as corrections, global
  bounds on the `3`-jet of `s` and the `2`-jet of `∂̄ s`, and the lower bound
  `δ / log (1 / δ) ^ p / 4 - C₂ * δ * exp (-c₂ * R ^ 2)` on the images of the balls of a radius
  `r₁ ∈ (0, 1]` in the charts at the centres.

The proof has the steps of that of
`SymplecticGeometry.RescaledUnitaryCharts.exists_correction_of_separated`. The global bounds give
the hypotheses of the local correction
`SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction_del` at every centre. Near a
centre `x ∈ T`, the corrections at the other centres form a Gaussian tail in `C²`
(`exists_jetNorm_sum_erase_quadraticPeakSection_le`), and at every point the whole correction
has `2`-jet norm `O(δ)` (`exists_jetNorm_sum_quadraticPeakSection_le`). Both effects on the
transversality quantity of `∂ s` are bounded by
`SymplecticGeometry.RescaledUnitaryCharts.exists_abs_delTransversalityQuantity_add_sub_le_jetNorm`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  proof of Proposition 2, for the argument over one colour followed here
-/

public section

open Metric TauCeti Bundle
open scoped Topology Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

namespace RescaledUnitaryCharts

/-- **Correcting one colour of a separated set of centres, for `∂ s`.** Let `M` be preconnected,
Hausdorff and boundaryless, with the metric `σ(·, J ·)`, let `α` be a connection form, `ρ₀ > 0`
and `ι` nonempty. There is a radius `0 < r₁ ≤ 1` such that for every bound `B`, counting
constant `C₀` and exponent `m` there are an exponent `p > 0`, `δ₀ > 0` and constants `C₁`, `C₂`
and `c₂ > 0` such that, for `0 < δ < δ₀` and `ε = δ / log (1 / δ) ^ p`, the following holds for
all large `k`. Let `T` be a finite set of centres with at most `C₀ * (1 + ρ) ^ m` points at
rescaled distance at most `ρ` from any point, for every `ρ ≥ 0`, whose distinct points are at
rescaled distance at least `R ≥ 0`. Let `s` be a section of `PowerBundle P k` whose readings are
`C³` and whose `∂̄` readings are `C²` at the centre of every chart, with `D.jetNorm k 3 s ≤ B` and
`D.dbarJetNorm k 2 s ≤ B * k ^ (-1 / 2)` everywhere. Then there are coefficients `w x` of norm at
most `δ` on `T` such that `D.delTransversalityQuantity k t y`, for
`t = s - Σ_{x ∈ T} D.quadraticPeakSection k x (w x)`, is
* at least `ε / 4 - C₂ * δ * exp (-c₂ * R ^ 2)` at `y = (D.chart k x).symm z`, for `x ∈ T` and
  `‖z‖ ≤ r₁`;
* at least the same quantity for `s` minus `C₁ * δ`, at every point `y`. -/
theorem exists_correction_del_of_separated [DecidableEq ι] [Nonempty ι] [T2Space M] [I.Boundaryless]
    [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) :
    ∃ r₁ > 0, r₁ ≤ 1 ∧ ∀ (B C₀ : ℝ) (m : ℕ), ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∃ C₁ C₂ c₂ : ℝ,
      0 < c₂ ∧
      ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (T : Finset M) (R : ℝ), 0 ≤ R →
        (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
          ((T.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
        (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
        ∀ s : Π y, PowerBundle P k y,
        (∀ y, ContDiffAt ℝ 3 (D.reading k y s) 0 ∧ ContDiffAt ℝ 2 (D.dbarReading k y s) 0) →
        (∀ y, D.jetNorm k 3 s y ≤ B ∧ D.dbarJetNorm k 2 s y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ T, ‖w x‖ ≤ δ) ∧
          (∀ x ∈ T, ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
            δ / Real.log (1 / δ) ^ p / 4 - C₂ * δ * Real.exp (-c₂ * R ^ 2) ≤
              D.delTransversalityQuantity k
                (s - ∑ x' ∈ T, D.quadraticPeakSection k x' (w x')) ((D.chart k x).symm z)) ∧
          ∀ y : M, D.delTransversalityQuantity k s y - C₁ * δ ≤
            D.delTransversalityQuantity k
              (s - ∑ x' ∈ T, D.quadraticPeakSection k x' (w x')) y := by
  classical
  obtain ⟨r₁, hr₁, H₀⟩ := D.exists_local_correction_del hα hJ hρ₀
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, min_le_right _ _, fun B C₀ m ↦ ?_⟩
  obtain ⟨B', HB'⟩ := D.exists_forall_jetNormAt_le_of_forall_jetNorm_le_succ hg hJ hα hρ₀ 2 B
  obtain ⟨p, hp, δ₀, hδ₀, H⟩ := H₀ B'
  obtain ⟨C, c, -, Hsum⟩ := D.exists_jetNorm_sum_quadraticPeakSection_le hg hJ hα hρ₀ C₀ m 2
  obtain ⟨C₂, c₂, hc₂, Htail⟩ :=
    D.exists_jetNorm_sum_erase_quadraticPeakSection_le hg hJ hα hρ₀ C₀ m 2 2
  obtain ⟨Cs, hCs, Hstab⟩ := D.exists_abs_delTransversalityQuantity_add_sub_le_jetNorm hρ₀
  refine ⟨p, hp, δ₀, hδ₀, Cs * max C 0, Cs * C₂, c₂, hc₂, fun δ hδ hδδ₀ ↦ ?_⟩
  filter_upwards [H δ hδ hδδ₀, Hsum, Htail, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, D.eventually_forall_rescaledDist_symm_le_two hg hρ₀, HB',
    D.eventually_contDiffAt_reading_and_dbarReading_quadraticPeakSection hρ₀,
    D.eventually_contDiffAt_reading_and_dbarReading_sum_quadraticPeakSection hρ₀]
    with k hloc hsum htail hk hk0 hdist hhyp hsm₁ hsm T R hR hT hsep s hs hsB
  choose w hw hwQ using fun x ↦ hloc x s (hhyp s hs hsB x)
  -- The readings of `s` are `C²` at the centre of every chart.
  have hs2 (y : M) : ContDiffAt ℝ 2 (D.reading k y s) 0 := (hs y).1.of_le (by norm_num)
  -- So are those of the negative of a sum of quadratic peak sections.
  have hsum2 (S : Finset M) (y : M) :
      ContDiffAt ℝ 2 (D.reading k y (-∑ x' ∈ S, D.quadraticPeakSection k x' (w x'))) 0 := by
    rw [reading_neg]
    exact ((hsm S w y).1.of_le (by simp)).neg
  refine ⟨w, fun x _ ↦ hw x, fun x hx z hz ↦ ?_, fun y ↦ ?_⟩
  · have hz1 : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.1 hz).trans (min_le_right _ _)
    set y := (D.chart k x).symm z
    have heq : s - ∑ x' ∈ T, D.quadraticPeakSection k x' (w x') =
        (s - D.quadraticPeakSection k x (w x)) +
          -∑ x' ∈ T.erase x, D.quadraticPeakSection k x' (w x') := by
      rw [← Finset.add_sum_erase T _ hx]
      abel
    have hstab := Hstab hk hk0 (x := y) (s := s - D.quadraticPeakSection k x (w x))
      (t := -∑ x' ∈ T.erase x, D.quadraticPeakSection k x' (w x'))
      (by rw [reading_sub]; exact (hs2 y).sub ((hsm₁ x y (w x)).1.of_le (by simp)))
      (hsum2 _ y)
    rw [jetNorm_neg, ← heq] at hstab
    have htail' := htail T R hR hT hsep x hx y
      (hdist x z (mem_ball_zero_iff.2 (hz1.trans_lt (by norm_num)))) δ w hδ.le
      fun x' _ ↦ hw x'
    have hQ := hwQ x z (closedBall_subset_closedBall (min_le_left _ _) hz)
    have := mul_le_mul_of_nonneg_left htail' hCs
    linarith [(abs_le.1 hstab).1]
  · have hstab := Hstab hk hk0 (x := y) (s := s)
      (t := -∑ x' ∈ T, D.quadraticPeakSection k x' (w x')) (hs2 y) (hsum2 T y)
    rw [jetNorm_neg, ← sub_eq_add_neg] at hstab
    have h1 := (hsum y T (hT y) δ w hδ.le fun x _ ↦ hw x).1
    have h2 : C * δ ≤ max C 0 * δ := by gcongr; exact le_max_left _ _
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hCs
    linarith [(abs_le.1 hstab).1]

/-- The iteration over the colours `c : M → Fin N` of a finite set `S` of centres, for one `k`,
starting from a section `s₀`: colour `j` is corrected with coefficients of size `δ j`, by `hcorr`,
which is the conclusion of `exists_correction_del_of_separated` for `δ j`, and the lower bound
`b j` holds near the centres of the colours below `j`. The coefficients at a centre of colour `j`
have norm at most `δ j`. It is `exists_forall_le_sum_of_coloring` for the corrections
`-D.quadraticPeakSection k x (δ (c x) • w)` and the transversality quantity of `∂ (s₀ + ·)`. -/
private theorem exists_forall_le_delTransversalityQuantity_of_coloring [DecidableEq ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}
    {S : Finset M} {N : ℕ} (c : M → Fin N) {s₀ : Π y, PowerBundle P k y} {B C₁ C₂ c₂ R r₁ : ℝ}
    {p : ℕ} {b δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j ∧ δ j ≤ 1) (hold : ∀ j, b (j + 1) ≤ b j - C₁ * δ j)
    (hnew : ∀ j < N,
      b (j + 1) ≤ δ j / Real.log (1 / δ j) ^ p / 4 - C₂ * δ j * Real.exp (-c₂ * R ^ 2))
    (hsep : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → c x = c x' → R ≤ rescaledDist I k x x')
    (hs : ∀ U ⊆ S, ∀ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ U, ‖w x‖ ≤ 1) → ∀ y,
      (ContDiffAt ℝ 3 (D.reading k y (s₀ - ∑ x ∈ U, D.quadraticPeakSection k x (w x))) 0 ∧
        ContDiffAt ℝ 2 (D.dbarReading k y (s₀ - ∑ x ∈ U, D.quadraticPeakSection k x (w x))) 0) ∧
      D.jetNorm k 3 (s₀ - ∑ x ∈ U, D.quadraticPeakSection k x (w x)) y ≤ B ∧
        D.dbarJetNorm k 2 (s₀ - ∑ x ∈ U, D.quadraticPeakSection k x (w x)) y ≤
          B * (k : ℝ) ^ (-1 / 2 : ℝ))
    (hcorr : ∀ j < N, ∀ T ⊆ S, (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
      ∀ s : Π y, PowerBundle P k y,
      (∀ y, ContDiffAt ℝ 3 (D.reading k y s) 0 ∧ ContDiffAt ℝ 2 (D.dbarReading k y s) 0) →
      (∀ y, D.jetNorm k 3 s y ≤ B ∧ D.dbarJetNorm k 2 s y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
      ∃ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ T, ‖w x‖ ≤ δ j) ∧
        (∀ x ∈ T, ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
          δ j / Real.log (1 / δ j) ^ p / 4 - C₂ * δ j * Real.exp (-c₂ * R ^ 2) ≤
            D.delTransversalityQuantity k
              (s - ∑ x' ∈ T, D.quadraticPeakSection k x' (w x')) ((D.chart k x).symm z)) ∧
        ∀ y : M, D.delTransversalityQuantity k s y - C₁ * δ j ≤
          D.delTransversalityQuantity k
            (s - ∑ x' ∈ T, D.quadraticPeakSection k x' (w x')) y) :
    ∃ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ S, ‖w x‖ ≤ δ (c x)) ∧
      ∀ x ∈ S, ∀ z ∈ closedBall (0 : StdSpace ι) r₁,
        b N ≤ D.delTransversalityQuantity k (s₀ - ∑ x ∈ S, D.quadraticPeakSection k x (w x))
          ((D.chart k x).symm z) := by
  classical
  -- The coefficient `w` at a centre `x` stands for `δ (c x) • w`.
  set f : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι) → Π y, PowerBundle P k y :=
    fun x w ↦ -D.quadraticPeakSection k x ((δ (c x) : ℂ) • w)
  have hf (U : Finset M) (w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι)) :
      s₀ + ∑ x ∈ U, f x (w x) =
        s₀ - ∑ x ∈ U, D.quadraticPeakSection k x ((δ (c x) : ℂ) • w x) := by
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hnorm {x : M} {w : EuclideanSpace ℂ (ι ⊕ Sym2 ι)} (hw : ‖w‖ ≤ 1) :
      ‖(δ (c x) : ℂ) • w‖ ≤ δ (c x) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hδ _).1.le]
    exact mul_le_of_le_one_right (hδ _).1.le hw
  obtain ⟨w, hw, hlow⟩ := exists_forall_le_sum_of_coloring f
    (fun v y ↦ D.delTransversalityQuantity k (s₀ + v) y)
    (fun x ↦ (D.chart k x).symm '' closedBall 0 r₁) c (fun j _ ↦ hold j) hnew
    (fun j hj U hUS w hw ↦ by
      set T := S.filter fun x ↦ (c x : ℕ) = j
      obtain ⟨w', hw', hT, hall⟩ := hcorr j hj T (Finset.filter_subset _ _)
        (fun x hx x' hx' hne ↦ hsep x (Finset.mem_filter.1 hx).1 x'
          (Finset.mem_filter.1 hx').1 hne
          (Fin.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm)))
        _ (fun y ↦ (hs U hUS _ (fun x hx ↦ (hnorm (hw x hx)).trans (hδ _).2) y).1)
        (fun y ↦ (hs U hUS _ (fun x hx ↦ (hnorm (hw x hx)).trans (hδ _).2) y).2)
      -- On the colour `j`, the coefficient `(δ j)⁻¹ • w' x` stands for `w' x`.
      have hT' : ∑ x ∈ T, f x (((δ j : ℂ))⁻¹ • w' x) =
          -∑ x ∈ T, D.quadraticPeakSection k x (w' x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [f, (Finset.mem_filter.1 hx).2, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hδ j).1.ne'), one_smul]
      have heq : s₀ + (∑ x ∈ U, f x (w x) + ∑ x ∈ T, f x (((δ j : ℂ))⁻¹ • w' x)) =
          (s₀ - ∑ x ∈ U, D.quadraticPeakSection k x ((δ (c x) : ℂ) • w x)) -
            ∑ x ∈ T, D.quadraticPeakSection k x (w' x) := by
        rw [hT', ← add_assoc, hf, sub_eq_add_neg _ (∑ x ∈ T, _)]
      refine ⟨fun x ↦ ((δ j : ℂ))⁻¹ • w' x, fun x hx ↦ ?_, fun x hx y hy ↦ ?_,
        fun x _ y _ ↦ ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hδ j).1.le,
          inv_mul_le_iff₀ (hδ j).1, mul_one]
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

end RescaledUnitaryCharts

end SymplecticGeometry

end
