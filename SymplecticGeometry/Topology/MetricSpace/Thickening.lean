/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Thickenings of products and of intervals, and images of small closed thickenings

For the sup edistance on a product of two pseudo-emetric spaces, the open `r`-thickening of a
product set is the product of the open `r`-thickenings of its factors.

Under a continuous map `f`, the image of the closed `δ`-thickening of a compact set `K` lies,
for every small `δ`, in any given open neighbourhood of `f '' K`. Hence finitely many compact
sets whose images under continuous maps into a Hausdorff space are pairwise disjoint still have
pairwise disjoint images after a small closed thickening of each. With every map the identity,
this is a closed-thickening, eventual form of Tau Ceti's
`TauCeti.exists_thickenings_pairwiseDisjoint`, whose pair-by-pair proof the one here follows.

In a pseudometric space, a point of the closed `δ`-thickening of a set, with `δ ≥ 0`, is at
distance at most `δ` from it. Unlike Tau Ceti's `TauCeti.mem_cthickening_iff_infDist_le`, this
direction needs no nonemptiness hypothesis, since `infDist x ∅ = 0`.

In a real normed space, for `0 ≤ r < R`, the open `(R - r)`-thickening of `closedBall x r` is
`ball x R`, a form of Mathlib's `thickening_closedBall` for a ball of given radius.

In a proper pseudometric space, a point close to a subset `K` of a set `Z` has a nearest point
in `closure Z`, and that point is itself close to `K`.

In `ℝ`, for `a ≤ b` and `0 ≤ δ`, the closed `δ`-thickening of `Icc a b` is
`Icc (a - δ) (b + δ)`: write `Icc a b` as a closed ball and use Mathlib's
`cthickening_closedBall`. Tau Ceti's `Real.thickening_Icc` gives the open thickening.

A `1`-Lipschitz map into a seminormed group whose norm is at most `B` on a set has norm less than
`B + r` on the open `r`-thickening of that set.

## Main results

* `Metric.thickening_prod`: `thickening r (s ×ˢ t) = thickening r s ×ˢ thickening r t`.
* `Metric.eventually_image_cthickening_subset`: for `δ` near `0`,
  `f '' cthickening δ K ⊆ O` when `f '' K ⊆ O`, with `K` compact and `O` open.
* `Metric.eventually_pairwise_disjoint_image_cthickening`: for `δ` near `0`, the sets
  `f i '' cthickening δ (K i)` are pairwise disjoint when the sets `f i '' K i` are.
* `Metric.infDist_le_of_mem_cthickening`: `infDist x s ≤ δ` for `x ∈ cthickening δ s` and
  `0 ≤ δ`.
* `Metric.thickening_sub_closedBall`: `thickening (R - r) (closedBall x r) = ball x R` for
  `0 ≤ r < R`.
* `Metric.exists_mem_closure_dist_eq_infDist_of_mem_thickening`: a point within `δ` of `K ⊆ Z`
  has a nearest point `z` of `closure Z` with `dist x z = infDist x Z < δ`, and `z` lies within
  `2 * δ` of `K`.
* `Real.cthickening_Icc`: `cthickening δ (Icc a b) = Icc (a - δ) (b + δ)` for `a ≤ b`, `0 ≤ δ`.
* `LipschitzWith.norm_lt_of_mem_thickening`: `‖f x‖ < B + r` on `thickening r s` for a
  `1`-Lipschitz `f` with `‖f y‖ ≤ B` on `s`.
-/

public section

open Set Topology

namespace Metric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The open `r`-thickening of a product set, for the sup edistance on a product of
pseudo-emetric spaces, is the product of the open `r`-thickenings of its factors. -/
theorem thickening_prod (r : ℝ) (s : Set X) (t : Set Y) :
    thickening r (s ×ˢ t) = thickening r s ×ˢ thickening r t := by
  ext x
  simp [mem_thickening_iff_infEDist_lt, Set.mem_prod, infEDist_prod]

/-- Under a continuous map `f`, the image of the closed `δ`-thickening of a compact set `K` lies,
for every `δ` close enough to `0`, in any open set `O` that contains `f '' K`. -/
theorem eventually_image_cthickening_subset {Z : Type*} [TopologicalSpace Z] {f : X → Z}
    (hf : Continuous f) {K : Set X} (hK : IsCompact K) {O : Set Z} (hO : IsOpen O)
    (hKO : f '' K ⊆ O) : ∀ᶠ δ in 𝓝 (0 : ℝ), f '' cthickening δ K ⊆ O := by
  obtain ⟨ε, hε, hεO⟩ :=
    hK.exists_cthickening_subset_open (hO.preimage hf) (image_subset_iff.1 hKO)
  filter_upwards [eventually_lt_nhds hε] with δ hδ
  exact image_subset_iff.2 ((cthickening_mono hδ.le _).trans hεO)

/-- Let `K i`, for `i` in a finite type, be compact sets in pseudo-emetric spaces `X i`, and
`f i : X i → Z` continuous maps into a Hausdorff space such that the images `f i '' K i` are
pairwise disjoint. Then, for every `δ` close enough to `0`, the images `f i '' cthickening δ (K i)`
of the closed `δ`-thickenings are still pairwise disjoint. -/
theorem eventually_pairwise_disjoint_image_cthickening {ι Z : Type*} {X : ι → Type*} [Finite ι]
    [∀ i, PseudoEMetricSpace (X i)] [TopologicalSpace Z] [T2Space Z] {f : ∀ i, X i → Z}
    (hf : ∀ i, Continuous (f i)) {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise fun i j ↦ Disjoint (f i '' K i) (f j '' K j)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), Pairwise fun i j ↦
      Disjoint (f i '' cthickening δ (K i)) (f j '' cthickening δ (K j)) := by
  simp only [Pairwise, Filter.eventually_all]
  intro i j hij
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    ((hK i).image (hf i)) ((hK j).image (hf j)) (hdisj hij)
  filter_upwards [eventually_image_cthickening_subset (hf i) (hK i) hU hKU,
    eventually_image_cthickening_subset (hf j) (hK j) hV hKV] with δ hδU hδV
  exact hUV.mono hδU hδV

/-- A point of the closed `δ`-thickening of a set `s`, with `δ ≥ 0`, lies at distance at most `δ`
from `s`. The set `s` may be empty. -/
theorem infDist_le_of_mem_cthickening {α : Type*} [PseudoMetricSpace α] {s : Set α} {δ : ℝ}
    (hδ : 0 ≤ δ) {x : α} (hx : x ∈ cthickening δ s) : infDist x s ≤ δ :=
  ENNReal.toReal_le_of_le_ofReal hδ (mem_cthickening_iff.1 hx)

/-- In a real normed space, for `0 ≤ r < R`, the open `(R - r)`-thickening of the closed ball
of radius `r` about `x` is the open ball of radius `R` about `x`. -/
theorem thickening_sub_closedBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (x : E) :
    thickening (R - r) (closedBall x r) = ball x R := by
  rw [thickening_closedBall (sub_pos.2 hrR) hr, sub_add_cancel]

/-- Near a set `K ⊆ Z`, a point `x` has a nearest point `z` of `closure Z` that is close to `K`:
if `x` lies within `δ` of `K`, then `dist x z = infDist x Z < δ` and `z` lies within `2 * δ`
of `K`. -/
theorem exists_mem_closure_dist_eq_infDist_of_mem_thickening {α : Type*}
    [PseudoMetricSpace α] [ProperSpace α] {Z K : Set α} (hKZ : K ⊆ Z) {δ : ℝ} {x : α}
    (hx : x ∈ thickening δ K) :
    ∃ z ∈ closure Z, dist x z = infDist x Z ∧ dist x z < δ ∧ z ∈ thickening (2 * δ) K := by
  obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hx
  obtain ⟨z, hzZ, hxz⟩ := exists_mem_closure_infDist_eq_dist ⟨k, hKZ hk⟩ x
  have hd : dist x z < δ := hxz ▸ (infDist_le_dist_of_mem (hKZ hk)).trans_lt hxk
  refine ⟨z, hzZ, hxz.symm, hd, mem_thickening_iff.2 ⟨k, hk, ?_⟩⟩
  linarith [dist_triangle z x k, dist_comm x z]

end Metric

namespace Real

open Metric

/-- In `ℝ`, the closed `δ`-thickening of the interval `Icc a b`, for `a ≤ b` and `0 ≤ δ`, is the
interval `Icc (a - δ) (b + δ)`. -/
theorem cthickening_Icc {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) :
    cthickening δ (Icc a b) = Icc (a - δ) (b + δ) := by
  rw [Real.Icc_eq_closedBall, cthickening_closedBall hδ (by linarith), Real.closedBall_eq_Icc]
  congr 1 <;> ring

end Real

namespace LipschitzWith

open Metric

/-- If a `1`-Lipschitz map `f` into a seminormed group has norm at most `B` on a set `s`, then it
has norm less than `B + r` on the open `r`-thickening of `s`. -/
theorem norm_lt_of_mem_thickening {E F : Type*} [PseudoMetricSpace E] [SeminormedAddGroup F]
    {f : E → F} (hf : LipschitzWith 1 f) {s : Set E} {B r : ℝ} (hs : ∀ y ∈ s, ‖f y‖ ≤ B) {x : E}
    (hx : x ∈ thickening r s) : ‖f x‖ < B + r := by
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
  have h := hf.dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at h
  linarith [norm_le_norm_add_const_of_dist_le h, hs y hy]

end LipschitzWith

end
