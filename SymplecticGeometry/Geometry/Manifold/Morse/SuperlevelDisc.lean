/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart

/-!
# Superlevel discs around the local maxima of a Morse function

Let `f` be a Morse function on a compact Hausdorff manifold `M` with a boundaryless model. Its
critical points of full Morse index, which are strict local maxima, are finitely many. This
file cuts out small open discs `D p` around them (`TauCeti.IsMorse.exists_superlevel_discs`):
each is the preimage of an open ball `‖v‖ < r p` under a normalized Morse chart `ψ p` centred
at `p`, in which `f = f p - ‖ψ p‖²`, so that `D p` is the superlevel piece `f > f p - r p ²` of
the chart and its frontier lies on the level `f p - r p ²`. The closures of the discs are
pairwise disjoint, each lies in a prescribed neighbourhood `U p` of `p`, and `p` is the only
critical point of `f` in the closure of `D p`.

These are the discs that the handle induction for sphere bundles over surfaces removes from the
base: the band step `SymplecticGeometry.exists_trivialization_sublevel_diff` asks for open sets
with `c p < f` on `D p` and `f ≤ c p` on the frontier of `D p`, which hold here with
`c p = f p - r p ²`.

The charts are those of Tau Ceti's `TauCeti.exists_pairwise_disjoint_normalized_morseCharts`,
taken inside neighbourhoods of the maxima that contain no other critical point
(`TauCeti.IsMorse.eventually_eq_of_mem_criticalPoints`). The closure of a ball of a chart is the
image of the closed ball (`OpenPartialHomeomorph.closure_source_inter_preimage_ball`).

## Main declarations

* `OpenPartialHomeomorph.closure_source_inter_preimage_ball`: the closure of the preimage of a
  ball whose closure lies in the target of a chart.
* `TauCeti.IsMorse.exists_superlevel_discs`: superlevel discs around the local maxima of a Morse
  function.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 2.2 and §3.
-/

public section

open Function Set Metric Topology
open scoped ContDiff Manifold

namespace OpenPartialHomeomorph

variable {M F : Type*} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace F]

/-- Let `e` be an open partial homeomorphism from a Hausdorff space to a proper real normed space,
and `r ≠ 0` such that the closed ball of radius `r` about `c` lies in the target of `e`. Then the
closure of the preimage under `e` of the open ball is the image under `e.symm` of the closed ball.
-/
theorem closure_source_inter_preimage_ball (e : OpenPartialHomeomorph M F) {c : F} {r : ℝ}
    (hr : r ≠ 0) (h : closedBall c r ⊆ e.target) :
    closure (e.source ∩ e ⁻¹' ball c r) = e.symm '' closedBall c r := by
  rw [← e.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans h)]
  refine subset_antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono h)).isClosed) ?_
  rw [← closure_ball c hr] at h ⊢
  exact (e.continuousOn_symm.mono h).image_closure

end OpenPartialHomeomorph

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ}

/-- **Superlevel discs around the local maxima of a Morse function.** Let `f` be a Morse function
on a compact Hausdorff manifold `M` with a boundaryless model of dimension `m`, and let `U x` be a
neighbourhood of `x` for each `x`. Index by the critical points `p` of full Morse index `m`. Then
there are partial diffeomorphisms `ψ p` from `M` to `EuclideanSpace ℝ (Fin m)`, radii `r p > 0`
and open sets `D p`, the preimages under `ψ p` of the open balls of radius `r p` about `0`, such
that:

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
      (∀ p, D p = (ψ p).source ∩ ψ p ⁻¹' ball 0 (r p)) ∧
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
    obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 (ψ p).open_target 0 h0
    exact ⟨ε / 2, by positivity, (closedBall_subset_ball (half_lt_self hε)).trans hεt⟩
  choose r hr hrt using hball
  -- With full index every sign of the normalized Morse lemma is `-1`.
  have hform (p : P) (y : M) (hy : y ∈ (ψ p).source) : f y = f p - ‖ψ p y‖ ^ 2 := by
    rw [(hψ p).2.2.2 y hy, EuclideanSpace.norm_sq_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < manifoldMorseIndex I f p := by rw [p.property.2]; exact i.isLt
    simp only [hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    ring
  have hcl (p : P) : closure ((ψ p).source ∩ ψ p ⁻¹' ball 0 (r p)) =
      (ψ p).toOpenPartialHomeomorph.symm '' closedBall 0 (r p) :=
    (ψ p).toOpenPartialHomeomorph.closure_source_inter_preimage_ball (hr p).ne' (hrt p)
  have hcls (p : P) : closure ((ψ p).source ∩ ψ p ⁻¹' ball 0 (r p)) ⊆ (ψ p).source := by
    rw [hcl p]
    exact (ψ p).toOpenPartialHomeomorph.mapsTo_symm.image_subset.trans' (image_mono (hrt p))
  refine ⟨ψ, r, fun p ↦ (ψ p).source ∩ ψ p ⁻¹' ball 0 (r p), fun _ ↦ rfl,
    fun p q hpq ↦ (hdisj hpq).mono (hcls p) (hcls q), fun p ↦
    ⟨hr p, (hψ p).2.2.1, hrt p, hform p, hcl p,
      (hcls p).trans ((hψ p).2.1.trans inter_subset_left),
      (ψ p).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball,
      ⟨(hψ p).1, by simp [(hψ p).2.2.1, hr p]⟩, fun y hy ↦ ?_, fun y hy ↦ ?_,
      fun y hy hyc ↦ ((hψ p).2.1 (hcls p hy)).2 hyc⟩⟩
  · have hy' : ‖ψ p y‖ < r p := mem_ball_zero_iff.1 hy.2
    rw [hform p y hy.1]
    nlinarith [norm_nonneg (ψ p y)]
  · have hys := hcls p (frontier_subset_closure hy)
    have hyD : y ∉ (ψ p).source ∩ ψ p ⁻¹' ball 0 (r p) :=
      ((ψ p).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball).frontier_eq ▸ hy |>.2
    have hle : ‖ψ p y‖ ≤ r p := by
      have hyc := frontier_subset_closure hy
      rw [hcl p] at hyc
      obtain ⟨v, hv, rfl⟩ := hyc
      have h := (ψ p).toOpenPartialHomeomorph.right_inv (hrt p hv)
      simp only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at h
      rw [h]
      exact mem_closedBall_zero_iff.1 hv
    have hge : r p ≤ ‖ψ p y‖ := not_lt.1 fun h ↦ hyD ⟨hys, mem_ball_zero_iff.2 h⟩
    rw [hform p y hys, le_antisymm hle hge]

end TauCeti

end
