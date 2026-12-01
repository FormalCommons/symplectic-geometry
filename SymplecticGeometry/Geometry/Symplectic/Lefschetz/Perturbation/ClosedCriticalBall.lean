/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Correction
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalBall
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalSphere
import SymplecticGeometry.Analysis.Normed.Group.Prod

/-!
# `∂̄ < ∂` on the closed ball of the correction at a critical point

Let `s = (s⁰, s¹)` be a uniformly transverse pair of asymptotically holomorphic sequences, also
uniformly transverse in the sense of `∂` of the pencil quotient. At a centre `y` of the critical
set where the first component dominates, `RescaledUnitaryCharts.criticalPointCorrection` changes
`s¹` on the image of the open ball of radius `r` in the chart at `y`. This file puts together
the estimates on the open ball and on its boundary sphere: at every point of the closed ball
other than its centre, `∂` of the pencil quotient of the corrected pair `s'` dominates `∂̄`, for
the quotient of `s'` where the first component of `s'` dominates and for that of the swap of
`s'` elsewhere. This is the form in which the estimate enters the sum over all centres.

## Main results

* `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall`: the
  statement at a centre where the first component dominates. On the open ball it follows from
  `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall` and
  `RescaledUnitaryCharts.norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall`,
  and on the sphere from
  `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalSphere`; the
  radius is the least of theirs. Where the second component of `s'` dominates, it does not
  vanish (`Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le`), as the swapped estimates require.
* `RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall_swap`:
  the same at a centre where the second component dominates, for the correction of the swapped
  pair.
* `RescaledUnitaryCharts.`
  `norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall_of_two_mul_norm_fst_lt`:
  the same correction, read for the pair in its own order, so that the two regions are those of
  the first statement. Where both components carry at least half of the norm, the uncorrected
  second component does not vanish on the ball
  (`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading`),
  and `norm_dbarFunction_pencilQuotient_swap_lt_norm_delFunction_pencilQuotient_swap_iff`
  passes from one quotient to the other.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle Circle P] [∀ x, Nonempty (P x)]
  [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
  (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
  (hη : 0 < η) (hη' : 0 < η') {s : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
  (hs₀ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).1))
  (hs₁ : D.IsAsymptoticallyHolomorphic (fun k y ↦ (s k y).2))
  (ht₁ : IsUniformlyTransversePair J α η s) (ht : D.IsUniformlyTransverseQuotientDel η η' s)

include hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht₁ ht

/-- **`∂̄ < ∂` on the closed critical ball after the correction.** Let `M` be closed, Hausdorff
and preconnected, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection
form and `ρ₀ > 0`. Let the pair `s = (s⁰, s¹)` of asymptotically holomorphic sequences be
uniformly transverse with constant `η > 0`, and uniformly transverse in the sense of `∂` of the
pencil quotient with constants `η` and `η' > 0`. There are `R > 0` and `c₀ > 0` such that, for
every `0 < r ≤ R` and then for `k` large, at every point `y` with
`η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).1‖` where `∂` of the pencil quotient vanishes, for every `c : ℂ`
with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with `‖z‖ ≤ r`, at `w = (D.chart k y).symm z`, the
corrected pair `s' = (s⁰, s¹ - D.criticalPointCorrection k y r c (s k))` satisfies, for the
structure `J`:
* if `‖s' w‖ ≤ 2 * ‖(s' w).1‖`, the pencil quotient `f` of `s'` has `‖∂̄f w‖ < ‖∂f w‖`;
* if `2 * ‖(s' w).1‖ < ‖s' w‖`, the pencil quotient `f` of `fun x ↦ (s' x).swap` has
  `‖∂̄f w‖ < ‖∂f w‖`. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).1‖ → J.delFunction (pencilQuotient k (s k)) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ closedBall (0 : StdSpace ι) r, z ≠ 0 →
      ∀ s' : Π x, PowerBundle P k x × PowerBundle P k x,
        s' = (fun x ↦ ((s k x).1, (s k x).2 - D.criticalPointCorrection k y r c (s k) x)) →
        (‖s' ((D.chart k y).symm z)‖ ≤ 2 * ‖(s' ((D.chart k y).symm z)).1‖ →
          ‖J.dbarFunction (pencilQuotient k s') ((D.chart k y).symm z)‖ <
            ‖J.delFunction (pencilQuotient k s') ((D.chart k y).symm z)‖) ∧
        (2 * ‖(s' ((D.chart k y).symm z)).1‖ < ‖s' ((D.chart k y).symm z)‖ →
          ‖J.dbarFunction (pencilQuotient k fun x ↦ (s' x).swap) ((D.chart k y).symm z)‖ <
            ‖J.delFunction (pencilQuotient k fun x ↦ (s' x).swap) ((D.chart k y).symm z)‖) := by
  obtain ⟨R₁, hR₁, c₁, hc₁, hball⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall hg hJ hα hρ₀ hη hη' hs₀ hs₁ ht
  obtain ⟨R₂, hR₂, c₂, hc₂, hball'⟩ :=
    D.norm_dbarFunction_swap_lt_norm_delFunction_swap_of_mem_criticalBall hg hJ hα hρ₀ hη hη'
      hs₀ hs₁ ht
  obtain ⟨R₃, hR₃, hsph⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_criticalSphere hg hJ hα hρ₀ hη hη' hs₀ hs₁
      ht₁ ht
  refine ⟨min (min R₁ R₂) R₃, lt_min (lt_min hR₁ hR₂) hR₃, min c₁ c₂, lt_min hc₁ hc₂,
    fun r hr hrR ↦ ?_⟩
  obtain ⟨⟨hrR₁, hrR₂⟩, hrR₃⟩ : (r ≤ R₁ ∧ r ≤ R₂) ∧ r ≤ R₃ := by
    simpa only [le_min_iff] using hrR
  filter_upwards [hball r hr hrR₁, hball' r hr hrR₂, hsph r hr hrR₃]
    with k hk hk' hks y hy hy₁ hdel c hc z hz hz0 s' hs'
  subst hs'
  have hc₁' : ‖c‖ ≤ c₁ * r ^ 2 := hc.trans (by gcongr; exact min_le_left _ _)
  have hc₂' : ‖c‖ ≤ c₂ * r ^ 2 := hc.trans (by gcongr; exact min_le_right _ _)
  -- Where the first component does not dominate, the second one does not vanish.
  have hsnd : ∀ (x : M) (v : PowerBundle P k x × PowerBundle P k x),
      2 * ‖v.1‖ < ‖v‖ → v.2 ≠ 0 := by
    intro x v hv
    rw [← norm_ne_zero_iff, ← Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le hv.le]
    exact (lt_of_le_of_lt (by positivity) hv).ne'
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hzr | hzr
  · exact ⟨fun _ ↦ hk y hy hy₁ hdel c hc₁' z (mem_ball_zero_iff.2 hzr) hz0,
      fun h ↦ hk' y hy hy₁ hdel c hc₂' z (mem_ball_zero_iff.2 hzr) hz0 (hsnd _ _ h)⟩
  · obtain ⟨h₁, h₂⟩ := hks y hy hy₁ hdel c z hzr
    exact ⟨fun _ ↦ h₁, fun h ↦ h₂ (hsnd _ _ h)⟩

/-- **`∂̄ < ∂` on the closed critical ball after the correction, where the second component
dominates.** With the hypotheses of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall`, there
are `R > 0` and `c₀ > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every point
`y` with `η ≤ ‖s k y‖ ≤ 2 * ‖(s k y).2‖` where `∂` of the pencil quotient of the swapped pair
vanishes, for every `c : ℂ` with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with `‖z‖ ≤ r`, at
`w = (D.chart k y).symm z`, the corrected pair
`s' = (s¹, s⁰ - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap))` satisfies, for the
structure `J`:
* if `‖s' w‖ ≤ 2 * ‖(s' w).1‖`, the pencil quotient `f` of `s'` has `‖∂̄f w‖ < ‖∂f w‖`;
* if `2 * ‖(s' w).1‖ < ‖s' w‖`, the pencil quotient `f` of `fun x ↦ (s' x).swap` has
  `‖∂̄f w‖ < ‖∂f w‖`. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall_swap :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → ‖s k y‖ ≤ 2 * ‖(s k y).2‖ →
      J.delFunction (pencilQuotient k fun x ↦ (s k x).swap) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ closedBall (0 : StdSpace ι) r, z ≠ 0 →
      ∀ s' : Π x, PowerBundle P k x × PowerBundle P k x,
        s' = (fun x ↦ ((s k x).2,
          (s k x).1 - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x)) →
        (‖s' ((D.chart k y).symm z)‖ ≤ 2 * ‖(s' ((D.chart k y).symm z)).1‖ →
          ‖J.dbarFunction (pencilQuotient k s') ((D.chart k y).symm z)‖ <
            ‖J.delFunction (pencilQuotient k s') ((D.chart k y).symm z)‖) ∧
        (2 * ‖(s' ((D.chart k y).symm z)).1‖ < ‖s' ((D.chart k y).symm z)‖ →
          ‖J.dbarFunction (pencilQuotient k fun x ↦ (s' x).swap) ((D.chart k y).symm z)‖ <
            ‖J.delFunction (pencilQuotient k fun x ↦ (s' x).swap) ((D.chart k y).symm z)‖) := by
  simpa only [Prod.norm_swap, Prod.fst_swap, Prod.snd_swap] using
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall hg hJ hα hρ₀ hη hη' hs₁ hs₀
      ht₁.swap (D.isUniformlyTransverseQuotientDel_swap.2 ht) (s := fun k y ↦ (s k y).swap)

/-- **`∂̄ < ∂` on the closed critical ball after correcting the first component.** With the
hypotheses of
`RescaledUnitaryCharts.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall`, there
are `R > 0` and `c₀ > 0` such that, for every `0 < r ≤ R` and then for `k` large, at every point
`y` with `η ≤ ‖s k y‖` and `2 * ‖(s k y).1‖ < ‖s k y‖` where `∂` of the pencil quotient of the
swapped pair vanishes, for every `c : ℂ` with `‖c‖ ≤ c₀ * r ^ 2` and every `z ≠ 0` with
`‖z‖ ≤ r`, at `w = (D.chart k y).symm z`, the pair
`s' = (s⁰ - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap), s¹)` satisfies, for the
structure `J`:
* if `‖s' w‖ ≤ 2 * ‖(s' w).1‖`, the pencil quotient `f` of `s'` has `‖∂̄f w‖ < ‖∂f w‖`;
* if `2 * ‖(s' w).1‖ < ‖s' w‖`, the pencil quotient `f` of `fun x ↦ (s' x).swap` has
  `‖∂̄f w‖ < ‖∂f w‖`. -/
theorem norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall_of_two_mul_norm_fst_lt :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop, ∀ y : M,
      η ≤ ‖s k y‖ → 2 * ‖(s k y).1‖ < ‖s k y‖ →
      J.delFunction (pencilQuotient k fun x ↦ (s k x).swap) y = 0 →
      ∀ c : ℂ, ‖c‖ ≤ c₀ * r ^ 2 → ∀ z ∈ closedBall (0 : StdSpace ι) r, z ≠ 0 →
      ∀ s' : Π x, PowerBundle P k x × PowerBundle P k x,
        s' = (fun x ↦
          ((s k x).1 - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x, (s k x).2)) →
        (‖s' ((D.chart k y).symm z)‖ ≤ 2 * ‖(s' ((D.chart k y).symm z)).1‖ →
          ‖J.dbarFunction (pencilQuotient k s') ((D.chart k y).symm z)‖ <
            ‖J.delFunction (pencilQuotient k s') ((D.chart k y).symm z)‖) ∧
        (2 * ‖(s' ((D.chart k y).symm z)).1‖ < ‖s' ((D.chart k y).symm z)‖ →
          ‖J.dbarFunction (pencilQuotient k fun x ↦ (s' x).swap) ((D.chart k y).symm z)‖ <
            ‖J.delFunction (pencilQuotient k fun x ↦ (s' x).swap) ((D.chart k y).symm z)‖) := by
  obtain ⟨R₁, hR₁, c₀, hc₀, hcrit⟩ :=
    D.norm_dbarFunction_lt_norm_delFunction_of_mem_closedCriticalBall_swap hg hJ hα hρ₀ hη hη'
      hs₀ hs₁ ht₁ ht
  obtain ⟨R₂, hR₂, hhalf⟩ :=
    IsAsymptoticallyHolomorphic.exists_eventually_half_le_norm_reading D hg hJ hα hρ₀ hη hs₁
  refine ⟨min R₁ (R₂ / 2), by positivity, c₀, hc₀, fun r hr hrR ↦ ?_⟩
  obtain ⟨hr₁, hr₂⟩ : r ≤ R₁ ∧ r ≤ R₂ / 2 := by simpa only [le_min_iff] using hrR
  filter_upwards [hcrit r hr hr₁, hhalf] with k hcritk hhalfk y hy hy₂ hdel c hc z hz hz0 s' hs'
  have hn₂ := Prod.norm_eq_norm_snd_of_two_mul_norm_fst_le hy₂.le
  have hpair : (fun x ↦ (s' x).swap) = fun x ↦ ((s k x).2,
      (s k x).1 - D.criticalPointCorrection k y r c (fun x ↦ (s k x).swap) x) := by
    funext x
    rw [hs', Prod.swap_prod_mk]
  obtain ⟨hA, hB⟩ := hcritk y hy (Prod.norm_le_two_mul_norm_snd_of_two_mul_norm_fst_le hy₂.le)
    hdel c hc z hz hz0 _ hpair
  simp only [Prod.norm_swap, Prod.fst_swap, Prod.swap_swap] at hA hB
  -- The second component is not corrected, and does not vanish on the ball.
  have h₂ne : (s' ((D.chart k y).symm z)).2 ≠ 0 := by
    have hR := hhalfk y (hn₂ ▸ hy) z (mem_ball_zero_iff.2 (by
      linarith [mem_closedBall_zero_iff.1 hz]))
    have hR0 : D.reading k y (fun x ↦ (s k x).2) z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    rw [Ne, reading_eq_zero_iff] at hR0
    rwa [hs']
  refine ⟨fun h ↦ ?_, fun h ↦ hA (Prod.norm_le_two_mul_norm_snd_of_two_mul_norm_fst_le h.le)⟩
  rcases lt_or_ge (2 * ‖(s' ((D.chart k y).symm z)).2‖) ‖s' ((D.chart k y).symm z)‖ with h' | h'
  · exact hB h'
  · exact (norm_dbarFunction_pencilQuotient_swap_lt_norm_delFunction_pencilQuotient_swap_iff
      (Prod.fst_ne_zero_of_norm_le_two_mul_norm_fst h h₂ne) h₂ne).1 (hA h')

end RescaledUnitaryCharts

end SymplecticGeometry

end
