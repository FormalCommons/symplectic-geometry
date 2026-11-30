/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.QuadraticPeakSection
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.SeparatedNet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.LocalCorrection

/-!
# Giroux's Lemma 14: uniform transversality of `∂ s`

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`, and let `M` carry the metric `σ(·, J ·)`.
This file first corrects a section `s` of `PowerBundle P k` at all centres of a finite set `T` at
once, by quadratic peak sections at the centres of `T`, so that the transversality quantity of
`∂ s`, `RescaledUnitaryCharts.delTransversalityQuantity`, becomes bounded below near every centre
of `T`, up to a Gaussian error in the separation `R` of the points of `T`, while it drops by at
most a multiple of the size of the coefficients everywhere. Iterating this over the colours of a
net, starting from a uniformly transverse section, gives Giroux's Lemma 14.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_del_of_separated`: the counterpart
  for `∂ s` of `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_of_separated`, with the
  quadratic peak sections `RescaledUnitaryCharts.quadraticPeakSection` as corrections, global
  bounds on the `3`-jet of `s` and the `2`-jet of `∂̄ s`, and the lower bound
  `δ / log (1 / δ) ^ p / 4 - C₂ * δ * exp (-c₂ * R ^ 2)` on the images of the balls of a radius
  `r₁ ∈ (0, 1]` in the charts at the centres. The radius does not depend on the bounds, so that
  the net may be chosen before them.
* `SymplecticGeometry.IsUniformlyTransverse.exists_isUniformlyTransverseDel`: Giroux's Lemma 14.
  An asymptotically holomorphic `s₀` that is uniformly transverse with constant `η₀ > 0` is
  joined by the linear path `s₀ + t • (s₁ - s₀)`, `t ∈ [0, 1]`, along which the transversality
  quantity stays at least `η₀ / 2` for all large `k`, to an asymptotically holomorphic `s₁` that
  is uniformly transverse in the sense of `∂`.

The proof of the first has the steps of that of
`SymplecticGeometry.RescaledUnitaryCharts.exists_correction_of_separated`. The global bounds give
the hypotheses of the local correction
`SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction_del` at every centre. Near a
centre `x ∈ T`, the corrections at the other centres form a Gaussian tail in `C²`
(`exists_jetNorm_sum_erase_quadraticPeakSection_le`), and at every point the whole correction
has `2`-jet norm `O(δ)` (`exists_jetNorm_sum_quadraticPeakSection_le`). Both effects on the
transversality quantity of `∂ s` are bounded by
`SymplecticGeometry.RescaledUnitaryCharts.exists_abs_delTransversalityQuantity_add_sub_le_jetNorm`.

The proof of Lemma 14 adapts that of
`SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransverse`, starting from `s₀`
instead of `0`: the net of `exists_separated_chart_cover_coloring`, now with cover radius `r₁`,
its colouring, the constants of `exists_coloring_iteration_constants` and the iteration
`exists_forall_le_sum_of_coloring`. The coefficients at the centres of colour `j` have norm at
most `δ j`, so the `1`-jet of `s₁ - s₀` is at most `∑ j, C * δ j ≤ b 0 ≤ η₀ / 2`, and the bound
along the path follows from
`SymplecticGeometry.RescaledUnitaryCharts.abs_transversalityQuantity_add_sub_le_jetNorm`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B, Lemma 14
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

open RescaledUnitaryCharts in
/-- **Giroux's Lemma 14.** Let `M` be compact, Hausdorff, preconnected and boundaryless, with the
metric `g(u, w) = σ(u, J w)`, let `α` be a connection form, let `D` be rescaled unitary charts of
radius `ρ₀ > 0`, and let `ι` be nonempty. Let `s₀` be an asymptotically holomorphic sequence of
sections, `s₀ k` of `PowerBundle P k`, which is uniformly transverse with constant `η₀ > 0`. Then
there is an asymptotically holomorphic sequence `s₁` which is uniformly transverse in the sense
of `∂` with some constant `η > 0`, such that, for all large `k`, every section
`s₀ k + t • (s₁ k - s₀ k)` with `t ∈ [0, 1]` has transversality quantity at least `η₀ / 2` at
every point. -/
theorem IsUniformlyTransverse.exists_isUniformlyTransverseDel [CompactSpace M] [T2Space M]
    [I.Boundaryless] [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [∀ y, Nonempty (P y)]
    [DecidableEq ι] [Nonempty ι]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₀ : D.IsAsymptoticallyHolomorphic s₀)
    (ht₀ : IsUniformlyTransverse J α η₀ s₀) :
    ∃ s₁ : ∀ k : ℕ, Π y, PowerBundle P k y, D.IsAsymptoticallyHolomorphic s₁ ∧
      (∃ η > 0, D.IsUniformlyTransverseDel η s₁) ∧
      ∀ᶠ k in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
        η₀ / 2 ≤ transversalityQuantity J α k (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x := by
  classical
  set m := Module.finrank ℝ (StdSpace ι)
  obtain ⟨r₁, hr₁, -, Hcorr⟩ := D.exists_correction_del_of_separated hg hJ hα hρ₀
  obtain ⟨r₀, -, C₀, hnet⟩ := D.exists_separated_chart_cover_coloring hg hρ₀ hr₁
  obtain ⟨hs₀sm, hs₀B⟩ := (D.isAsymptoticallyHolomorphic_def _).1 hs₀
  obtain ⟨B₀, hB₀⟩ := hs₀B 3
  obtain ⟨B₁, hB₁⟩ := D.exists_jetNorm_sum_quadraticPeakSection_le_of_subset hg hJ hα hρ₀ C₀ m 3
  obtain ⟨p, -, δ₀, hδ₀, C₁, C₂, c₂, hc₂, H⟩ := Hcorr (B₀ + B₁) C₀ m
  obtain ⟨C, c, -, Hsum⟩ := D.exists_jetNorm_sum_quadraticPeakSection_le hg hJ hα hρ₀ C₀ m 1
  obtain ⟨R, hR, b, δ, hb, hb0, hbanti, hδ, hold, hnew⟩ :=
    exists_coloring_iteration_constants p m (max C₁ C) C₂ (lt_min hδ₀ hη₀) hc₂ C₀
  set N₀ := ⌈C₀ * R ^ m⌉₊
  have hold' (j : ℕ) (C' : ℝ) (hC' : C' ≤ max C₁ C) : C' * δ j ≤ b j - b (j + 1) := by
    have : C' * δ j ≤ max C₁ C * δ j := by gcongr; exact (hδ j).1.le
    linarith [hold j]
  -- For each large `k`: centres, and coefficients that make `∂ s₁` transverse and keep the
  -- `1`-jet of `s₁ - s₀` at most `η₀ / 2`.
  have hstep : ∀ᶠ k in Filter.atTop, ∃ S : Finset M,
      (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
        ((S.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) ∧
      ∃ w : M → EuclideanSpace ℂ (ι ⊕ Sym2 ι), (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
        (∀ y, b N₀ ≤ D.delTransversalityQuantity k
          (s₀ k - ∑ x ∈ S, D.quadraticPeakSection k x (w x)) y) ∧
        ∀ y, D.jetNorm k 1 (∑ x ∈ S, D.quadraticPeakSection k x (w x)) y ≤ η₀ / 2 := by
    filter_upwards [Filter.eventually_all.2 fun j : Fin N₀ ↦
      H (δ j) (hδ j).1 ((hδ j).2.1.trans_le (min_le_left _ _)), hB₀,
      hB₁, Hsum, hs₀sm, D.eventually_contDiffAt_reading_and_dbarReading_sum_quadraticPeakSection
      hρ₀, Filter.eventually_ge_atTop (max k₀ 1)] with k hHk hB₀k hB₁k hsumk hs₀k hsmk hk
    obtain ⟨S, -, hcover, hcount, hcol⟩ := hnet hk
    obtain ⟨N, hN, col, hc⟩ := hcol hR
    have hNN₀ : N ≤ N₀ := by exact_mod_cast hN.trans (Nat.le_ceil _)
    obtain ⟨w, hw, hlow⟩ := D.exists_forall_le_delTransversalityQuantity_of_coloring col
      (s₀ := s₀ k) (fun j ↦ ⟨(hδ j).1, (hδ j).2.2⟩)
      (fun j ↦ by linarith [hold' j C₁ (le_max_left _ _)])
      (fun j hj ↦ hnew j (Nat.lt_ceil.1 (hj.trans_le hNN₀))) hc
      (fun U hUS w hw y ↦ by
        have hneg := D.contDiffAt_reading_and_dbarReading_neg (hsmk U w y)
        have hadd := D.contDiffAt_reading_and_dbarReading_add (hs₀k y) hneg
        have hU := hB₁k S hcount U hUS w hw y
        rw [sub_eq_add_neg]
        refine ⟨⟨hadd.1.of_le (by simp), hadd.2.of_le (by simp)⟩,
          D.jetNorm_and_dbarJetNorm_add_le_add (hs₀k y) hneg
            ⟨(hB₀k y).1, (D.dbarJetNorm_mono k _ y (by norm_num : 2 ≤ 3)).trans (hB₀k y).2⟩ ?_⟩
        rw [jetNorm_neg, dbarJetNorm_neg]
        exact ⟨hU.1, (D.dbarJetNorm_mono k _ y (by norm_num : 2 ≤ 3)).trans hU.2⟩)
      (fun j hj T hT hsep ↦ hHk ⟨j, hj.trans_le hNN₀⟩ T R (by linarith)
        (fun y ↦ card_filter_rescaledDist_le_of_subset hT (hcount y)) hsep)
    refine ⟨S, hcount, w, fun x hx ↦ (hw x hx).trans (hδ _).2.2, fun y ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, hx, z, hz, rfl⟩ := hcover y
      exact (hbanti hNN₀).trans (hlow x hx z hz)
    · -- Split the sum by colours; colour `j` has coefficients of norm at most `δ j`.
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ (col x : ℕ)) (t := Finset.range N)
        fun x _ ↦ Finset.mem_range.2 (col x).isLt]
      calc _ ≤ ∑ j ∈ Finset.range N, D.jetNorm k 1
            (∑ x ∈ S with (col x : ℕ) = j, D.quadraticPeakSection k x (w x)) y :=
            D.jetNorm_sum_le_of_contDiffAt_infty fun j _ ↦ (hsmk _ w y).1
        _ ≤ ∑ j ∈ Finset.range N, (b j - b (j + 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine ((hsumk y _ (card_filter_rescaledDist_le_of_subset (Finset.filter_subset _ _)
            (hcount y)) (δ j) w (hδ j).1.le fun x hx ↦ ?_).1).trans
              (hold' j C (le_max_right _ _))
          obtain ⟨hxS, hxj⟩ := Finset.mem_filter.1 hx
          simpa only [hxj] using hw x hxS
        _ = b 0 - b N := Finset.sum_range_sub' b N
        _ ≤ η₀ / 2 := by linarith [hb N, min_le_right δ₀ η₀]
  -- Choose the centres and the coefficients for each `k`.
  obtain ⟨S, hSw⟩ := hstep.choice
  obtain ⟨w, hw⟩ := (hSw.mono fun _ h ↦ h.2).choice
  have hsum := D.isAsymptoticallyHolomorphic_sum_quadraticPeakSection hg hJ hα hρ₀ S w
    zero_le_one (hSw.mono fun _ h ↦ h.1) (hw.mono fun _ h ↦ h.1)
  refine ⟨fun k ↦ s₀ k - ∑ x ∈ S k, D.quadraticPeakSection k x (w k x), ?_,
    ⟨b N₀, hb _, (D.isUniformlyTransverseDel_def).2 (hw.mono fun _ h ↦ h.2.1)⟩, ?_⟩
  · simpa only [sub_eq_add_neg] using
      IsAsymptoticallyHolomorphic.add D hs₀ (IsAsymptoticallyHolomorphic.neg D hsum)
  · filter_upwards [isUniformlyTransverse_def.1 ht₀, hw, 
      ((D.isAsymptoticallyHolomorphic_def _).1 hsum).1, hs₀sm,
      Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0]
      with k hk hwk hsmk hs₀k hk₀ hk0 t ht x
    rw [sub_sub_cancel_left]
    have h := D.abs_transversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk₀ hk0 (y := x)
      (s := s₀ k) (t := (t : ℂ) • -∑ x ∈ S k, D.quadraticPeakSection k x (w k x))
      ((hs₀k x).1.differentiableAt (by simp))
      (by rw [reading_smul, reading_neg]
          exact (((hsmk x).1.differentiableAt (by simp)).neg).const_smul _)
    rw [jetNorm_smul, jetNorm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1] at h
    have : t * D.jetNorm k 1 (∑ x ∈ S k, D.quadraticPeakSection k x (w k x)) x ≤ η₀ / 2 :=
      (mul_le_of_le_one_left (D.jetNorm_nonneg _ _ _ _) ht.2).trans (hwk.2.2 x)
    linarith [(abs_le.1 h).1, hk x]

end SymplecticGeometry

end
