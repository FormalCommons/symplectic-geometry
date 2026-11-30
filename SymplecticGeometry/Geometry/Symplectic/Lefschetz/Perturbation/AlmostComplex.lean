/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Unitary
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.Rescale
import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic

/-!
# A compatible structure that is standard in the rescaled charts on disjoint balls

In Donaldson's construction of Lefschetz pencils the almost complex structure `J` is replaced, at
the end, by a structure `J'` compatible with `σ` which, read in the rescaled chart at each base
point and each critical point, is the standard structure `J₀ = stdComplexStructure ι` on a small
ball. This file constructs it.

For rescaled unitary charts `D`, a power `k ≥ k₀`, a finite set `S` of centres and radii
`r < r' ≤ ρ₀ * √k` such that the images of the balls of radius `r'` under the inverses of the
charts at the points of `S` are pairwise disjoint, the theorem
`SymplecticGeometry.RescaledUnitaryCharts.exists_compatible_chartPushforward_eq` gives a smooth
`J'` compatible with `σ`, equal to `J` off these images, whose pushforward along the chart at
each `x ∈ S` is `J₀` on the closed ball of radius `r`.

The theorem is a corollary of
`PartialDiffeomorph.exists_compatible_eq_pushforwardAt`
(`Geometry/Symplectic/Manifold/AlmostComplex/Chart.lean`), the relative extension of
pushforwards along finitely many partial diffeomorphisms with disjoint images, applied to the
inverses of the charts, the constant structure `J₀.constSmooth`, the form `2π k σ` (compatible
with `J` by `TauCeti.SmoothTwoForm.Compatible.smul`) and the background `J`. The inverse of each
chart pulls `2π k σ` back to `stdForm ι` (`SymplecticGeometry.RescaledUnitaryCharts.eval₂_eq`),
which is compatible with `J₀` (`SymplecticGeometry.stdForm_compatible`), and
`TauCeti.SmoothAlmostComplexStructure.chartPushforward_eq_of_almostComplexStructureAt_eq` reads
the result in the charts. Dividing the form by `2π k` again gives compatibility with `σ`. For
`k = 0` the radius `r` is negative, so there is nothing to prescribe and `J` itself does.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_compatible_chartPushforward_eq`: a structure
  compatible with `σ`, equal to `J` off disjoint chart balls, that reads as `J₀` in the charts on
  smaller closed balls.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Section 4.1 (relative existence of compatible almost complex structures) and Section 7.4.
-/

public section

open Metric Set TauCeti Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

variable [FiniteDimensional ℝ E] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **A compatible structure that is standard in the charts on disjoint balls.** Let `D` be
rescaled unitary charts for `σ` and a compatible `J`, `k ≥ k₀`, `S` a finite set of points and
`r < r' ≤ ρ₀ * √k` radii such that the images of the balls of radius `r'` under the inverses of
the charts `D.chart k x`, `x ∈ S`, are pairwise disjoint. Then there is a smooth almost complex
structure `J'` compatible with `σ` whose pushforward along `D.chart k x`, for every `x ∈ S`, is
the standard structure `J₀` at every point of the closed ball of radius `r`, and which is `J` at
every point outside the images of the balls of radius `r'`. -/
theorem exists_compatible_chartPushforward_eq [T2Space M] [SigmaCompactSpace M]
    (hJ : σ.Compatible J) {k : ℕ} (hk : k₀ ≤ k) (S : Finset M) {r r' : ℝ} (hrr' : r < r')
    (hr' : r' ≤ ρ₀ * √k)
    (hS : (S : Set M).PairwiseDisjoint fun x ↦ (D.chart k x).symm '' ball 0 r') :
    ∃ J' : SmoothAlmostComplexStructure I M, σ.Compatible J' ∧
      (∀ x ∈ S, ∀ z ∈ closedBall (0 : StdSpace ι) r,
        J'.chartPushforward (D.chart k x).toOpenPartialHomeomorph z = stdComplexStructureCLM ι) ∧
      ∀ y ∉ ⋃ x ∈ S, (D.chart k x).symm '' ball 0 r',
        J'.almostComplexStructureAt y = J.almostComplexStructureAt y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- For `k = 0` the radius `r` is negative, so the closed balls are empty and `J` itself does.
    refine ⟨J, hJ, fun x _ z hz ↦ absurd hz ?_, fun _ _ ↦ rfl⟩
    rw [closedBall_eq_empty.2 (by simpa using hrr'.trans_le hr')]
    exact notMem_empty z
  have hπ : 0 < 2 * Real.pi * k := by positivity
  have h₀ := hJ.smul (2 * Real.pi * k) hπ
  have hb (x : M) : ball (0 : StdSpace ι) r' ⊆ (D.chart k x).target :=
    D.ball_subset_target_of_le hk x hr'
  -- The inverses of the charts pull `2π k σ` back to `stdForm ι`, compatible with `J₀`.
  obtain ⟨J'', hJ'', hJK, hJU⟩ := PartialDiffeomorph.exists_compatible_eq_pushforwardAt h₀ S
    (fun x ↦ (D.chart k x).symm) (fun _ ↦ (stdComplexStructure ι).constSmooth)
    (W := fun _ ↦ ball 0 r') (K := fun _ ↦ closedBall 0 r) (fun _ _ ↦ isOpen_ball)
    (fun x _ ↦ by simpa using hb x) hS (fun _ _ ↦ stdForm ι)
    (fun _ _ _ _ ↦ by
      rw [AlmostComplexStructure.constSmooth_almostComplexStructureAt]
      exact stdForm_compatible)
    (fun x _ z hz v w ↦ by
      have hzt := hb x hz
      rw [SmoothForm.eval₂_smul, smul_eq_mul]
      refine (D.eval₂_eq hk x _ ((D.chart k x).map_target hzt) _ _).trans ?_
      have h (u : StdSpace ι) : mvfderiv I (D.chart k x) ((D.chart k x).symm z)
          (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u) = u := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact (D.chart k x).mfderiv_apply_mfderiv_symm_apply (by simp) hzt u
      exact congrArg₂ (fun a b ↦ stdForm ι a b) (h v) (h w))
    (fun _ _ ↦ isCompact_closedBall 0 r) (fun _ _ ↦ closedBall_subset_ball hrr')
  refine ⟨J'', ?_, fun x hx z hz ↦ ?_, hJU⟩
  · have h := hJ''.smul (2 * Real.pi * k)⁻¹ (by positivity)
    rwa [smul_smul, inv_mul_cancel₀ hπ.ne', one_smul] at h
  · have hzt := hb x (closedBall_subset_ball hrr' hz)
    have hy := (D.chart k x).symm.map_source (by simpa using hzt)
    rw [J''.chartPushforward_eq_of_almostComplexStructureAt_eq (D.chart k x) _ hzt
      (hJK x hx _ hy (mem_image_of_mem _ hz))]
    ext w
    exact (AlmostComplexStructure.constSmooth_apply _ z w).trans
      (stdComplexStructureCLM_apply w).symm

end RescaledUnitaryCharts

end SymplecticGeometry

end
