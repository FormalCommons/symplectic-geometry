/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
import SymplecticGeometry.Geometry.Manifold.RegularValue.ChartBall
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Compact

/-!
# Superlevel discs around the local maxima of a Morse function

Let `f` be a Morse function on a compact Hausdorff manifold `M` with a boundaryless model. Its
critical points of full Morse index, which are strict local maxima, are finitely many. This
file cuts out small open discs `D p` around them (`TauCeti.IsMorse.exists_superlevel_discs`):
each is the image of an open ball `‖v‖ < r p` under the inverse of a normalized Morse chart
`ψ p` centred at `p`, in which `f = f p - ‖ψ p‖²`, so that `D p` is the superlevel piece
`f > f p - r p ²` of the chart and its frontier lies on the level `f p - r p ²`. The closures of the
discs are pairwise disjoint, each lies in a prescribed neighbourhood `U p` of `p`, and `p` is
the only critical point of `f` in the closure of `D p`.

These are the discs that the handle induction for sphere bundles over surfaces removes from the
base: the band step `SymplecticGeometry.exists_trivialization_sublevel_diff` asks for open sets
with `c p < f` on `D p` and `f ≤ c p` on the frontier of `D p`, which hold here with
`c p = f p - r p ²`.

The charts are those of Tau Ceti's `TauCeti.exists_pairwise_disjoint_normalized_morseCharts`,
taken inside neighbourhoods of the maxima that contain no other critical point
(`TauCeti.IsMorse.eventually_eq_of_mem_criticalPoints`). The closure and the frontier of
the image of a ball under the inverse of a chart come from the library's
`OpenPartialHomeomorph.closure_symm_image_of_isCompact` and
`OpenPartialHomeomorph.frontier_symm_image_ball`.

## Main declarations

* `TauCeti.IsMorse.exists_superlevel_discs`: superlevel discs around the local maxima of a Morse
  function.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 2.2 and §3.
-/

public section

open Function Set Metric Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ}

/-- **Superlevel discs around the local maxima of a Morse function.** Let `f` be a Morse function
on a compact Hausdorff manifold `M` with a boundaryless model of dimension `m`, and let `U x` be a
neighbourhood of `x` for each `x`. Index by the critical points `p` of full Morse index `m`. Then
there are partial diffeomorphisms `ψ p` from `M` to `EuclideanSpace ℝ (Fin m)`, radii `r p > 0`
and open sets `D p`, the images under the inverse of `ψ p` of the open balls of radius `r p`
about `0`, such that:

* the closures of the `D p` are pairwise disjoint;
* `ψ p p = 0`, the closed ball of radius `r p` lies in the target of `ψ p`, and
  `f = f p - ‖ψ p‖²` on the source of `ψ p`;
* the closure of `D p` is the image of that closed ball under the inverse of `ψ p`, and lies
  in `U p`;
* `p ∈ D p`, `f p - r p ^ 2 < f` on `D p`, and `f = f p - r p ^ 2` on the frontier of `D p`;
* `p` is the only critical point of `f` in the closure of `D p`. -/
theorem IsMorse.exists_superlevel_discs [T2Space M] [CompactSpace M] (hf : IsMorse I f)
    {U : M → Set M} (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (ψ : ↥(criticalPoints I f ∩ {p | manifoldMorseIndex I f p = Module.finrank ℝ E}) →
        PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞)
      (r : ↥(criticalPoints I f ∩ {p | manifoldMorseIndex I f p = Module.finrank ℝ E}) → ℝ)
      (D : ↥(criticalPoints I f ∩ {p | manifoldMorseIndex I f p = Module.finrank ℝ E}) → Set M),
      (∀ p, D p = (ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p)) ∧
      Pairwise (Disjoint on fun p ↦ closure (D p)) ∧ ∀ p,
        0 < r p ∧ ψ p p = 0 ∧ closedBall 0 (r p) ⊆ (ψ p).target ∧
        (∀ y ∈ (ψ p).source, f y = f p - ‖ψ p y‖ ^ 2) ∧
        closure (D p) = (ψ p).toOpenPartialHomeomorph.symm '' closedBall 0 (r p) ∧
        closure (D p) ⊆ U p ∧ IsOpen (D p) ∧ ↑p ∈ D p ∧
        (∀ y ∈ D p, f p - r p ^ 2 < f y) ∧ (∀ y ∈ frontier (D p), f y = f p - r p ^ 2) ∧
        ∀ y ∈ closure (D p), y ∈ criticalPoints I f → y = p := by
  set P := criticalPoints I f ∩ {p | manifoldMorseIndex I f p = Module.finrank ℝ E}
  -- Charts inside `U p`, away from the other critical points.
  obtain ⟨ψ, hdisj, hψ⟩ := exists_pairwise_disjoint_normalized_morseCharts
    (hf.finite_criticalPoints.subset inter_subset_left) (S := P)
    (fun _ _ ↦ Filter.Eventually.of_forall fun y ↦ hf.contMDiff y)
    (fun _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx.1)
    (U := fun x ↦ U x ∩ {y | y ∈ criticalPoints I f → y = x})
    fun x _ ↦ Filter.inter_mem (hU x) (hf.eventually_eq_of_mem_criticalPoints x)
  have hball (p : P) : ∃ r > 0, closedBall 0 r ⊆ (ψ p).target := by
    have h0 : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈ (ψ p).target := by
      rw [← (hψ p).2.2.1]
      exact (ψ p).map_source (hψ p).1
    exact Metric.nhds_basis_closedBall.mem_iff.1 ((ψ p).open_target.mem_nhds h0)
  choose r hr hrt using hball
  -- With full index every sign of the normalized Morse lemma is `-1`.
  have hform (p : P) (y : M) (hy : y ∈ (ψ p).source) : f y = f p - ‖ψ p y‖ ^ 2 := by
    rw [(hψ p).2.2.2 y hy, EuclideanSpace.norm_sq_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < manifoldMorseIndex I f p := by rw [p.property.2]; exact i.isLt
    simp only [hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    ring
  -- In the coordinates of `ψ p`, `f` is `f p - ‖v‖²` on the closed ball.
  have hformv (p : P) {v} (hv : v ∈ closedBall 0 (r p)) :
      f ((ψ p).toOpenPartialHomeomorph.symm v) = f p - ‖v‖ ^ 2 := by
    have h := (ψ p).toOpenPartialHomeomorph.right_inv (hrt p hv)
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at h
    rw [hform p _ ((ψ p).toOpenPartialHomeomorph.map_target (hrt p hv)), h]
  have hcl (p : P) : closure ((ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p)) =
      (ψ p).toOpenPartialHomeomorph.symm '' closedBall 0 (r p) := by
    rw [(ψ p).toOpenPartialHomeomorph.closure_symm_image_of_isCompact
      (by rw [closure_ball _ (hr p).ne']; exact isCompact_closedBall _ _)
      (by rw [closure_ball _ (hr p).ne']; exact hrt p), closure_ball _ (hr p).ne']
  have hcls (p : P) :
      closure ((ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p)) ⊆ (ψ p).source := by
    rw [hcl p]
    exact (ψ p).toOpenPartialHomeomorph.mapsTo_symm.image_subset.trans' (image_mono (hrt p))
  refine ⟨ψ, r, fun p ↦ (ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p), fun _ ↦ rfl,
    fun p q hpq ↦ (hdisj hpq).mono (hcls p) (hcls q), fun p ↦
    ⟨hr p, (hψ p).2.2.1, hrt p, hform p, hcl p,
      (hcls p).trans ((hψ p).2.1.trans inter_subset_left),
      (ψ p).toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans (hrt p)),
      ⟨0, mem_ball_self (hr p), ?_⟩, ?_, ?_,
      fun y hy hyc ↦ ((hψ p).2.1 (hcls p hy)).2 hyc⟩⟩
  · have h := (ψ p).toOpenPartialHomeomorph.left_inv (hψ p).1
    rwa [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, (hψ p).2.2.1] at h
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : ‖v‖ < r p := mem_ball_zero_iff.1 hv
    rw [hformv p (ball_subset_closedBall hv)]
    nlinarith [norm_nonneg v]
  · rw [(ψ p).toOpenPartialHomeomorph.frontier_symm_image_ball (hr p).ne' (hrt p)]
    rintro _ ⟨v, hv, rfl⟩
    rw [hformv p (sphere_subset_closedBall hv), mem_sphere_zero_iff_norm.1 hv]

end TauCeti

end
