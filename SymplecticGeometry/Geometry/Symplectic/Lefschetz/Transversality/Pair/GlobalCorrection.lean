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

The proof is an instance of `SymplecticGeometry.exists_forall_le_sub_sum_of_forall_le_sub`, for
the corrections of both components at once, measured by the larger of their two `1`-jet norms.
Applied to each component, the scalar lemma `exists_forall_jetNormAt_le_of_forall_jetNorm_le`
turns the global bounds into the hypotheses of the local correction for pairs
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
  obtain ⟨B', HB'⟩ := D.exists_forall_jetNormAt_le_of_forall_jetNorm_le hg hJ hα hρ₀ 1 B
  obtain ⟨p, hp, δ₀, hδ₀, H⟩ := D.exists_local_correction_pair hg hα hρ₀ B'
  obtain ⟨C, c, -, Hsum⟩ := D.exists_jetNorm_sum_affinePeakSection_le hg hJ hα hρ₀ C₀ m 1
  obtain ⟨C₂, c₂, hc₂, Htail⟩ :=
    D.exists_jetNorm_sum_erase_affinePeakSection_le hg hJ hα hρ₀ C₀ m 1 2
  refine ⟨p, hp, δ₀, hδ₀, C, C₂, c₂, hc₂, fun δ hδ hδδ₀ ↦ ?_⟩
  filter_upwards [H δ hδ hδδ₀, Hsum, Htail, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, D.eventually_forall_rescaledDist_symm_le_two hg hρ₀, HB',
    D.eventually_contDiffAt_reading_and_dbarReading_affinePeakSection hρ₀,
    D.eventually_contDiffAt_reading_and_dbarReading_sum_affinePeakSection hρ₀]
    with k hloc hsum htail hk hk0 hdist hhyp hsm₁ hsm T R hR hT hsep s hs₁ hs₂ hsB₁ hsB₂
  -- The coefficients of the two components.
  set c₀ : EuclideanSpace ℂ (Fin 2 × Option ι) → EuclideanSpace ℂ (Option ι) :=
    fun w ↦ WithLp.toLp 2 fun j ↦ w (0, j)
  set c₁ : EuclideanSpace ℂ (Fin 2 × Option ι) → EuclideanSpace ℂ (Option ι) :=
    fun w ↦ WithLp.toLp 2 fun j ↦ w (1, j)
  -- The correction of both components at one centre, and the components of a sum of them.
  set f : M → EuclideanSpace ℂ (Fin 2 × Option ι) → Π y, PowerBundle P k y × PowerBundle P k y :=
    fun x w y ↦ (D.affinePeakSection k x (c₀ w) y, D.affinePeakSection k x (c₁ w) y) with hf
  have hsum_fst (U : Finset M) (w : M → EuclideanSpace ℂ (Fin 2 × Option ι)) :
      (fun y ↦ ((∑ x ∈ U, f x (w x)) y).1) = ∑ x ∈ U, D.affinePeakSection k x (c₀ (w x)) := by
    funext y; simp [hf, Finset.sum_apply, Prod.fst_sum]
  have hsum_snd (U : Finset M) (w : M → EuclideanSpace ℂ (Fin 2 × Option ι)) :
      (fun y ↦ ((∑ x ∈ U, f x (w x)) y).2) = ∑ x ∈ U, D.affinePeakSection k x (c₁ (w x)) := by
    funext y; simp [hf, Finset.sum_apply, Prod.snd_sum]
  have hsum_eq (U : Finset M) (w : M → EuclideanSpace ℂ (Fin 2 × Option ι)) :
      ∑ x ∈ U, f x (w x) = fun y ↦
        (∑ x ∈ U, D.affinePeakSection k x (c₀ (w x)) y,
          ∑ x ∈ U, D.affinePeakSection k x (c₁ (w x)) y) := by
    funext y
    ext
    · simpa [Finset.sum_apply] using congr_fun (hsum_fst U w) y
    · simpa [Finset.sum_apply] using congr_fun (hsum_snd U w) y
  -- Smoothness of sections whose reading at the centre is `C²`, as maps into the total space.
  have hmd {u : Π y, PowerBundle P k y} {y : M} (hu : ContDiffAt ℝ 2 (D.reading k y u) 0) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) y :=
    (D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 hu).mdifferentiableAt (by simp)
  have hneg {u : Π y, PowerBundle P k y × PowerBundle P k y} :
      (fun y ↦ ((-u) y).1) = -(fun y ↦ (u y).1) ∧ (fun y ↦ ((-u) y).2) = -(fun y ↦ (u y).2) :=
    ⟨by funext y; simp, by funext y; simp⟩
  obtain ⟨w, hw, hnear, hall⟩ := exists_forall_le_sub_sum_of_forall_le_sub f
    (pairTransversalityQuantity J α k)
    (fun t y ↦ max (D.jetNorm k 1 (fun y ↦ (t y).1) y) (D.jetNorm k 1 (fun y ↦ (t y).2) y))
    (fun y u ↦ ContDiffAt ℝ 2 (D.reading k y fun y ↦ (u y).1) 0 ∧
      ContDiffAt ℝ 2 (D.reading k y fun y ↦ (u y).2) 0)
    (fun x ↦ (D.chart k x).symm '' closedBall 0 1) zero_le_one
    (fun y a t ha ht ↦ by
      have ht₁ : ContDiffAt ℝ 2 (D.reading k y fun y ↦ ((-t) y).1) 0 := by
        rw [hneg.1, reading_neg]; exact ht.1.neg
      have ht₂ : ContDiffAt ℝ 2 (D.reading k y fun y ↦ ((-t) y).2) 0 := by
        rw [hneg.2, reading_neg]; exact ht.2.neg
      have h := D.abs_pairTransversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk hk0
        (hmd ha.1) (hmd ha.2) (hmd ht₁) (hmd ht₂) (ht₁.differentiableAt (by simp))
        (ht₂.differentiableAt (by simp))
      rw [hneg.1, hneg.2, jetNorm_neg, jetNorm_neg, ← sub_eq_add_neg] at h
      linarith [(abs_le.1 h).1])
    (fun y ↦ ⟨(hs₁ y).1, (hs₂ y).1⟩)
    (fun x w _ y _ ↦ ⟨by
      rw [show (fun y ↦ ((s - f x w) y).1) = (fun y ↦ (s y).1) -
        D.affinePeakSection k x (c₀ w) by funext y; simp [hf], reading_sub]
      exact (hs₁ y).1.sub ((hsm₁ x y _).1.of_le (by simp)), by
      rw [show (fun y ↦ ((s - f x w) y).2) = (fun y ↦ (s y).2) -
        D.affinePeakSection k x (c₁ w) by funext y; simp [hf], reading_sub]
      exact (hs₂ y).1.sub ((hsm₁ x y _).1.of_le (by simp))⟩)
    (fun U _ w _ y ↦ ⟨by rw [hsum_fst]; exact (hsm U _ y).1.of_le (by simp),
      by rw [hsum_snd]; exact (hsm U _ y).1.of_le (by simp)⟩)
    (fun x ↦
      have ⟨w, hw, hwQ⟩ := hloc x s (hhyp _ hs₁ hsB₁ x) (hhyp _ hs₂ hsB₂ x)
      ⟨w, hw, by rintro _ ⟨z, hz, rfl⟩; exact hwQ z hz⟩)
    (fun w hw x hx y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := hy
      have hz1 : z ∈ ball (0 : StdSpace ι) (11 / 10) :=
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))
      rw [hsum_fst, hsum_snd]
      exact max_le
        (htail T R hR hT hsep x hx _ (hdist x z hz1) δ (c₀ ∘ w) hδ.le fun x' _ ↦
          (EuclideanSpace.norm_toLp_apply_mk_le (w x') 0).trans (hw x'))
        (htail T R hR hT hsep x hx _ (hdist x z hz1) δ (c₁ ∘ w) hδ.le fun x' _ ↦
          (EuclideanSpace.norm_toLp_apply_mk_le (w x') 1).trans (hw x')))
    (fun w hw y ↦ by
      rw [hsum_fst, hsum_snd]
      exact max_le
        (hsum y T (hT y) δ (c₀ ∘ w) hδ.le fun x _ ↦
          (EuclideanSpace.norm_toLp_apply_mk_le (w x) 0).trans (hw x)).1
        (hsum y T (hT y) δ (c₁ ∘ w) hδ.le fun x _ ↦
          (EuclideanSpace.norm_toLp_apply_mk_le (w x) 1).trans (hw x)).1)
  rw [hsum_eq] at hnear hall
  exact ⟨w, fun x _ ↦ hw x, fun x hx z hz ↦ by
    simpa using hnear x hx _ (Set.mem_image_of_mem _ hz), fun y ↦ by simpa using hall y⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
