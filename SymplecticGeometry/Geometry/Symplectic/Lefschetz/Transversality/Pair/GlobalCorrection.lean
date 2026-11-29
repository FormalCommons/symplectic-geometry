/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakSection
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.GlobalTransversality
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.LocalCorrection

/-!
# Correcting one colour of a separated set for pairs of sections

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`, and let `M` carry the metric `σ(·, J ·)`.
This file corrects a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k` at all centres of a
finite set `T` of centres at once, component by component, by affine combinations of peak
sections at the centres of `T`. When the distinct points of `T` are at rescaled distance at least
`R`, the pair transversality quantity `SymplecticGeometry.pairTransversalityQuantity` of the
corrected pair is bounded below near every centre of `T`, up to a Gaussian error in `R`, and drops
by at most a multiple of the size of the coefficients everywhere.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_pair_of_separated`: the rank-two
  form of `SymplecticGeometry.RescaledUnitaryCharts.exists_correction_of_separated`, with the
  coefficients of both components at a centre `x` in one vector
  `w x : EuclideanSpace ℂ (Fin 2 × Option ι)` of norm at most `δ`, and the lower bound
  `ε / 8 - C₂ * δ * exp (-c₂ * R ^ 2)` near the centres for `ε = δ / log (1 / δ) ^ p`.

The proof is that of the scalar statement, with the same steps, applied to the two components.
The changes of chart (`exists_forall_jetNormAt_le_jetNorm_of_mem_ball`) turn the global bounds on
each component into the hypotheses of the local correction for pairs
`SymplecticGeometry.RescaledUnitaryCharts.exists_local_correction_pair` at every centre. Near a
centre `x ∈ T`, the corrections of each component at the other centres form a Gaussian tail
(`exists_jetNorm_sum_erase_affinePeakSection_le`), and at every point the whole correction of each
component has `1`-jet norm `O(δ)` (`exists_jetNorm_sum_affinePeakSection_le`). Both effects on the
pair transversality quantity are bounded by
`SymplecticGeometry.RescaledUnitaryCharts.abs_pairTransversalityQuantity_add_sub_le_jetNorm`.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  proof of Proposition 2, for the scalar argument followed here
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000]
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

/-- **Correcting one colour of a separated set of centres, for pairs.** Let `E` be
finite-dimensional, `M` preconnected, Hausdorff and boundaryless, with the metric `σ(·, J ·)`, let
`α` be a connection form and `ρ₀ > 0`. For every bound `B`, counting constant `C₀` and exponent
`m` there are an exponent `p > 0`, `δ₀ > 0` and constants `C₁`, `C₂` and `c₂ > 0` such that, for
`0 < δ < δ₀` and `ε = δ / log (1 / δ) ^ p`, the following holds for all large `k`. Let `T` be a
finite set of centres with at most `C₀ * (1 + ρ) ^ m` points at rescaled distance at most `ρ`
from any point, for every `ρ ≥ 0`, whose distinct points are at rescaled distance at least
`R ≥ 0`. Let `s` be a pair of sections of `PowerBundle P k` each of whose components `sⁱ` has
readings that are `C²` and `∂̄` readings that are `C¹` at the centre of every chart, with
`D.jetNorm k 2 sⁱ ≤ B` and `D.dbarJetNorm k 1 sⁱ ≤ B * k ^ (-1 / 2)` everywhere. Then there are
coefficients `w x ∈ ℂ^(2 (n + 1))` of norm at most `δ` on `T` such that, for the pair `t` whose
component `i` is `sⁱ - Σ_{x ∈ T} D.affinePeakSection k x (w x)ᵢ`, with
`(w x)ᵢ = (w x (i, j))_j`, the quantity `pairTransversalityQuantity J α k t y` is
* at least `ε / 8 - C₂ * δ * exp (-c₂ * R ^ 2)` at `y = (D.chart k x).symm z`, for `x ∈ T` and
  `‖z‖ ≤ 1`;
* at least the same quantity for `s` minus `C₁ * δ`, at every point `y`. -/
theorem exists_correction_pair_of_separated [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
    [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [∀ y, Nonempty (P y)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (B C₀ : ℝ) (m : ℕ) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∃ C₁ C₂ c₂ : ℝ, 0 < c₂ ∧ ∀ δ, 0 < δ → δ < δ₀ →
      ∀ᶠ k : ℕ in Filter.atTop, ∀ (T : Finset M) (R : ℝ), 0 ≤ R →
        (∀ (y : M) (ρ : ℝ), 0 ≤ ρ →
          ((T.filter fun x ↦ rescaledDist I k x y ≤ ρ).card : ℝ) ≤ C₀ * (1 + ρ) ^ m) →
        (∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → R ≤ rescaledDist I k x x') →
        ∀ s : Π y, PowerBundle P k y × PowerBundle P k y,
        (∀ y, ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).1) 0 ∧
          ContDiffAt ℝ 1 (D.dbarReading k y fun y ↦ (s y).1) 0) →
        (∀ y, ContDiffAt ℝ 2 (D.reading k y fun y ↦ (s y).2) 0 ∧
          ContDiffAt ℝ 1 (D.dbarReading k y fun y ↦ (s y).2) 0) →
        (∀ y, D.jetNorm k 2 (fun y ↦ (s y).1) y ≤ B ∧
          D.dbarJetNorm k 1 (fun y ↦ (s y).1) y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        (∀ y, D.jetNorm k 2 (fun y ↦ (s y).2) y ≤ B ∧
          D.dbarJetNorm k 1 (fun y ↦ (s y).2) y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ)) →
        ∃ w : M → EuclideanSpace ℂ (Fin 2 × Option ι), (∀ x ∈ T, ‖w x‖ ≤ δ) ∧
          (∀ x ∈ T, ∀ z ∈ closedBall (0 : StdSpace ι) 1,
            δ / Real.log (1 / δ) ^ p / 8 - C₂ * δ * Real.exp (-c₂ * R ^ 2) ≤
              pairTransversalityQuantity J α k (s - fun y ↦
                (∑ x' ∈ T, D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w x' (0, j)) y,
                  ∑ x' ∈ T, D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w x' (1, j)) y))
                ((D.chart k x).symm z)) ∧
          ∀ y : M, pairTransversalityQuantity J α k s y - C₁ * δ ≤
            pairTransversalityQuantity J α k (s - fun y ↦
              (∑ x' ∈ T, D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w x' (0, j)) y,
                ∑ x' ∈ T, D.affinePeakSection k x' (WithLp.toLp 2 fun j ↦ w x' (1, j)) y)) y := by
  classical
  obtain ⟨C₃, hC₃, h₃⟩ :=
    D.exists_forall_jetNormAt_le_jetNorm_of_mem_ball hg hJ hα hρ₀ (11 / 10) 2
  obtain ⟨C₄, hC₄, h₄⟩ :=
    D.exists_forall_jetNormAt_le_jetNorm_of_mem_ball hg hJ hα hρ₀ (11 / 10) 1
  set B' := max (C₃ * B) (C₄ * B)
  obtain ⟨p, hp, δ₀, hδ₀, H⟩ := D.exists_local_correction_pair hg hα hρ₀ B'
  obtain ⟨C, c, -, Hsum⟩ := D.exists_jetNorm_sum_affinePeakSection_le hg hJ hα hρ₀ C₀ m 1
  obtain ⟨C₂, c₂, hc₂, Htail⟩ :=
    D.exists_jetNorm_sum_erase_affinePeakSection_le hg hJ hα hρ₀ C₀ m 1 2
  refine ⟨p, hp, δ₀, hδ₀, max C 0, C₂, c₂, hc₂, fun δ hδ hδδ₀ ↦ ?_⟩
  filter_upwards [H δ hδ hδδ₀, Hsum, Htail, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, D.eventually_forall_rescaledDist_symm_le hg hρ₀ (11 / 10),
    h₃, h₄,
    D.eventually_contDiffAt_reading_and_dbarReading_affinePeakSection hρ₀,
    D.eventually_contDiffAt_reading_and_dbarReading_sum_affinePeakSection hρ₀]
    with k hloc hsum htail hk hk0 hd h₃ h₄ hsm₁ hsm T R hR hT hsep s hs₁ hs₂ hsB₁ hsB₂
  -- Points of the ball of radius `11 / 10` lie at rescaled distance at most `2` from the centre.
  have hdist (x : M) {z : StdSpace ι} (hz : ‖z‖ < 11 / 10) :
      rescaledDist I k x ((D.chart k x).symm z) ≤ 2 := by
    refine (hd x z (mem_ball_zero_iff.2 hz)).trans ?_
    have h32 : √(3 / 2 : ℝ) ≤ 5 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    nlinarith [norm_nonneg z]
  -- The hypotheses of the local correction hold at every centre, for each component.
  have hhyp (u : Π y, PowerBundle P k y)
      (hu : ∀ y, ContDiffAt ℝ 2 (D.reading k y u) 0 ∧ ContDiffAt ℝ 1 (D.dbarReading k y u) 0)
      (huB : ∀ y, D.jetNorm k 2 u y ≤ B ∧ D.dbarJetNorm k 1 u y ≤ B * (k : ℝ) ^ (-1 / 2 : ℝ))
      (x : M) : ∀ z ∈ ball (0 : StdSpace ι) (11 / 10), ContDiffAt ℝ 2 (D.reading k x u) z ∧
        jetNormAt ℝ 2 (D.reading k x u) z ≤ B' ∧
        jetNormAt ℝ 1 (D.dbarReading k x u) z ≤ B' * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    intro z hz
    set y := (D.chart k x).symm z
    have hdiff : ∀ᶠ v in 𝓝 0, DifferentiableAt ℝ (D.reading k y u) v :=
      ((hu y).1.eventually (by simp)).mono fun _ hv ↦ hv.differentiableAt (by simp)
    obtain ⟨hc, -, hb, -⟩ := h₃ x z hz u
    obtain ⟨-, -, -, hdb⟩ := h₄ x z hz u
    refine ⟨hc (hu y).1, ?_, ?_⟩
    · calc _ ≤ C₃ * D.jetNorm k 2 u y := hb (hu y).1
        _ ≤ C₃ * B := by gcongr; exact (huB y).1
        _ ≤ B' := le_max_left _ _
    · calc _ ≤ C₄ * D.dbarJetNorm k 1 u y := hdb hdiff (hu y).2
        _ ≤ C₄ * (B * (k : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr; exact (huB y).2
        _ = C₄ * B * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
        _ ≤ B' * (k : ℝ) ^ (-1 / 2 : ℝ) := by gcongr; exact le_max_right _ _
  choose w hw hwQ using fun x ↦ hloc x s (hhyp _ hs₁ hsB₁ x) (hhyp _ hs₂ hsB₂ x)
  -- The coefficients of the two components.
  set w₀ : M → EuclideanSpace ℂ (Option ι) := fun x ↦ WithLp.toLp 2 fun j ↦ w x (0, j)
  set w₁ : M → EuclideanSpace ℂ (Option ι) := fun x ↦ WithLp.toLp 2 fun j ↦ w x (1, j)
  have hw₀ (x : M) : ‖w₀ x‖ ≤ δ := (EuclideanSpace.norm_toLp_apply_mk_le (w x) 0).trans (hw x)
  have hw₁ (x : M) : ‖w₁ x‖ ≤ δ := (EuclideanSpace.norm_toLp_apply_mk_le (w x) 1).trans (hw x)
  -- Smoothness of sections whose reading at the centre is `C²`, as maps into the total space.
  have hmd {u : Π y, PowerBundle P k y} {y : M} (hu : ContDiffAt ℝ 2 (D.reading k y u) 0) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) y :=
    (D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 hu).mdifferentiableAt (by simp)
  have hsum2 (S : Finset M) (v : M → EuclideanSpace ℂ (Option ι)) (y : M) :
      ContDiffAt ℝ 2 (D.reading k y (-∑ x' ∈ S, D.affinePeakSection k x' (v x'))) 0 := by
    rw [reading_neg]
    exact ((hsm S v y).1.of_le (by simp)).neg
  refine ⟨w, fun x _ ↦ hw x, fun x hx z hz ↦ ?_, fun y ↦ ?_⟩
  · have hz1 : ‖z‖ < 11 / 10 := (mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)
    set y := (D.chart k x).symm z
    -- The pair corrected at `x` alone, and the corrections at the other centres.
    set a : Π y, PowerBundle P k y × PowerBundle P k y := s - fun y ↦
      (D.affinePeakSection k x (w₀ x) y, D.affinePeakSection k x (w₁ x) y) with ha
    set b : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦
      ((-∑ x' ∈ T.erase x, D.affinePeakSection k x' (w₀ x')) y,
        (-∑ x' ∈ T.erase x, D.affinePeakSection k x' (w₁ x')) y) with hb
    have heq : (s - fun y ↦
        (∑ x' ∈ T, D.affinePeakSection k x' (w₀ x') y,
          ∑ x' ∈ T, D.affinePeakSection k x' (w₁ x') y)) = a + b := by
      funext y'
      ext <;> simp only [ha, hb, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        ← Finset.add_sum_erase T _ hx] <;> abel
    have ha₁ : ContDiffAt ℝ 2 (D.reading k y fun y ↦ (a y).1) 0 := by
      have : (fun y ↦ (a y).1) = (fun y ↦ (s y).1) - D.affinePeakSection k x (w₀ x) := by
        funext y'; simp [ha]
      rw [this, reading_sub]
      exact (hs₁ y).1.sub (((hsm₁ x y (w₀ x)).1).of_le (by simp))
    have ha₂ : ContDiffAt ℝ 2 (D.reading k y fun y ↦ (a y).2) 0 := by
      have : (fun y ↦ (a y).2) = (fun y ↦ (s y).2) - D.affinePeakSection k x (w₁ x) := by
        funext y'; simp [ha]
      rw [this, reading_sub]
      exact (hs₂ y).1.sub (((hsm₁ x y (w₁ x)).1).of_le (by simp))
    have hb₁ := hsum2 (T.erase x) w₀ y
    have hb₂ := hsum2 (T.erase x) w₁ y
    have hstab := D.abs_pairTransversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk hk0
      (s := a) (t := b) (y := y) (hmd ha₁) (hmd ha₂) (hmd hb₁) (hmd hb₂)
      (hb₁.differentiableAt (by simp)) (hb₂.differentiableAt (by simp))
    rw [← heq] at hstab
    have htail₀ := htail T R hR hT hsep x hx y (hdist x hz1) δ w₀ hδ.le fun x' _ ↦ hw₀ x'
    have htail₁ := htail T R hR hT hsep x hx y (hdist x hz1) δ w₁ hδ.le fun x' _ ↦ hw₁ x'
    have hmax : max (D.jetNorm k 1 (fun y ↦ (b y).1) y) (D.jetNorm k 1 (fun y ↦ (b y).2) y) ≤
        C₂ * δ * Real.exp (-c₂ * R ^ 2) := by
      refine max_le ?_ ?_
      · exact (D.jetNorm_neg k 1 _ y).trans_le htail₀
      · exact (D.jetNorm_neg k 1 _ y).trans_le htail₁
    have := hwQ x z hz
    linarith [(abs_le.1 hstab).1]
  · set b : Π y, PowerBundle P k y × PowerBundle P k y := fun y ↦
      ((-∑ x' ∈ T, D.affinePeakSection k x' (w₀ x')) y,
        (-∑ x' ∈ T, D.affinePeakSection k x' (w₁ x')) y) with hb
    have heq : (s - fun y ↦
        (∑ x' ∈ T, D.affinePeakSection k x' (w₀ x') y,
          ∑ x' ∈ T, D.affinePeakSection k x' (w₁ x') y)) = s + b := by
      funext y'
      simp only [hb, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply]
      exact sub_eq_add_neg _ _
    have hb₁ := hsum2 T w₀ y
    have hb₂ := hsum2 T w₁ y
    have hstab := D.abs_pairTransversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk hk0
      (s := s) (t := b) (y := y) (hmd (hs₁ y).1) (hmd (hs₂ y).1) (hmd hb₁) (hmd hb₂)
      (hb₁.differentiableAt (by simp)) (hb₂.differentiableAt (by simp))
    rw [← heq] at hstab
    have h₀ := (hsum y T (hT y) δ w₀ hδ.le fun x _ ↦ hw₀ x).1
    have h₁ := (hsum y T (hT y) δ w₁ hδ.le fun x _ ↦ hw₁ x).1
    have hmax : max (D.jetNorm k 1 (fun y ↦ (b y).1) y) (D.jetNorm k 1 (fun y ↦ (b y).2) y) ≤
        max C 0 * δ := by
      have h2 : C * δ ≤ max C 0 * δ := by gcongr; exact le_max_left _ _
      refine max_le ?_ ?_
      · exact (D.jetNorm_neg k 1 _ y).trans_le (h₀.trans h2)
      · exact (D.jetNorm_neg k 1 _ y).trans_le (h₁.trans h2)
    linarith [(abs_le.1 hstab).1]

end RescaledUnitaryCharts

end SymplecticGeometry

end
