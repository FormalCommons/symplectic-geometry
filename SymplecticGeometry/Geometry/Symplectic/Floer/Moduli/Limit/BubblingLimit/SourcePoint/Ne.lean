/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.SourcePoint.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree

/-!
# Limits and eventual distinctness of the points of constant levels at a source of a tree

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν`, let `z ∈ h.Z i` be a bubbling point of a level `i` of `B`, and let `s` be a source of the
tree `h.T i z`: a level `Sum.inl j`, or the neck `Sum.inr k` above a level `k`. Let `Q` be a tree
of rescaled differences along `id` (`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`)
with centres `cQ`, scales `εQ` and limit point `wQ`. The points of `y ν` of a constant level `x`
of `Q` at `w` are the points `ChainLimit.sourcePoint h i z s (cQ x ν + εQ x ν • w) ν`, that is, the
points of the level `i` of `B` at `(h.T i z).sourceRescale s ν (cQ x ν + εQ x ν • w)`.

This file finds where these rescaled points go, and shows that the points of distinct pairs of a
constant level and a point are eventually distinct. The points `cQ x ν + εQ x ν • w ν` tend to
`wQ` (`BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul`). Their rescalings at a source
other than the neck above the root tend to `z`, as the roots of the levels of the tree converge to
`z`; in the neck above the root the rescaling is the identity, and they tend to `wQ`. Either way
two such sequences share their limit, and the rescaling of the source is eventually injective
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_injective_sourceRescale`), so points that are
eventually distinct (`BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne`) stay
eventually distinct on the level `i`
(`ChainLimit.eventually_levelPoint_ne_levelPoint_of_eventually_ne`).

## Main results

* `ChainLimit.tendsto_sourceRescale_center_add_smul` and
  `ChainLimit.tendsto_sourceRescale_inr_root_center_add_smul`: the rescaled points of a constant
  level tend to `z` at a source other than the neck above the root, and to `wQ` in that neck.
* `ChainLimit.eventually_sourcePoint_ne_sourcePoint_of_eventually_ne`: at one source, the points of
  two sequences of the plane with one limit that are eventually distinct are eventually distinct.
* `ChainLimit.eventually_sourcePoint_center_add_smul_ne` and
  `ChainLimit.eventually_sourcePoint_center_add_smul_ne_of_ne`: on one tree `Q`, the points of
  distinct pairs of a constant level and a point off the places of its children, fixed or moving,
  are eventually distinct.
* `ChainLimit.eventually_sourcePoint_inl_center_add_smul_ne_treePoint`: at a level `j'` of the
  tree, the points of a constant level at `w ν` are eventually not the points of that tree at a
  fixed point off the bubbling points of its level, provided that `wQ` is off the bubbling points
  of `j'` and that the fixed point is not `wQ` when its level is `j'`.
* `ChainLimit.eventually_sourcePoint_inr_ne_treePoint` and
  `ChainLimit.eventually_sourcePoint_inr_center_add_smul_ne_treePoint`: in the neck above a level
  `k`, the points of a sequence that tends to the place of `k`, and in particular those of a
  constant level, are eventually not the points of the tree at a fixed point off the bubbling
  points of its level, provided that their readings at `k` diverge.
* `ChainLimit.tendsto_sourceRescale_of_tendsto`: the rescalings at a source of a sequence
  `q ν → q₀` tend to `z`, provided that `q₀ = z` when the source is the neck above the root.
* `ChainLimit.eventually_sourcePoint_ne_treePoint_of_ne` and
  `ChainLimit.eventually_sourcePoint_ne_sourcePoint_of_ne`: the points of such a sequence at a
  source are eventually not the points of the tree at another bubbling point of the level, nor the
  points of such a sequence at a source of that tree.
* `ChainLimit.eventually_sourcePoint_ne_levelPoint`: they are eventually not the points of the
  level off its points of attachment.
* `ChainLimit.eventually_sourcePoint_ne_levelPoint_of_level_ne`,
  `ChainLimit.eventually_sourcePoint_ne_treePoint_of_level_ne` and
  `ChainLimit.eventually_sourcePoint_ne_sourcePoint_of_level_ne`: when the shifts of the levels
  drift apart, the points of any convergent sequence at a source are eventually not the points of
  another level.

For a constant level `x` of `Q`, these results apply to `q ν = cQ x ν + εQ x ν • w ν`, which tends
to `wQ`; in the neck above the root its rescalings tend to `wQ`, which need not be `z`, so the
results on one level then ask that `wQ = z`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the rescaling at colliding points in the proof of Theorem 5.3.1.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Set Topology TauCeti

namespace SymplecticGeometry.Floer.BubblingLimit.ChainLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {F : Type*}
  [NormedAddCommGroup F] {e : M → F} {E₀ : ℝ} {y : ℕ → Trajectory σ γx γy β} {L : ℕ}
  {hL : ∀ ν, (y ν).domain.length = L} {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ}
  {B : BubblingLimit σ γx γy β}
  {w₁ : ℝ × ℝ} {α : Type*} {Q : BubbleLevelTree w₁} {zQ : α → ℕ → ℝ × ℝ} {wQ : ℝ × ℝ}
  {eQ : α ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}
  {w v : ℕ → ℝ × ℝ} {w' v' : ℝ × ℝ}

variable (h : B.ChainLimit e E₀ y hL c)

/-! ### Where the rescaled points go -/

/-- **The rescaled points of a constant level at a source tend to the bubbling point.** Let `Q`
be a tree of rescaled differences along `id`, with centres `cQ` and scales `εQ`, let `x` be a
constant level of `Q`, and let `w ν → w'`. At a source `s` of the tree `h.T i z` other than the
neck above the root, the rescalings `(h.T i z).sourceRescale s ν (cQ x ν + εQ x ν • w ν)` tend to
the bubbling point `z`. -/
theorem tendsto_sourceRescale_center_add_smul (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {x : Q.ι} (hx : x ∉ range eQ) (hw : Tendsto w atTop (𝓝 w')) {i : Fin (B.k + 1)} {z : h.Z i}
    {s : (h.T i z).ι ⊕ (h.T i z).ι} (hs : s ≠ .inr (h.T i z).root) :
    Tendsto (fun ν ↦ (h.T i z).sourceRescale s ν (cQ x ν + εQ x ν • w ν)) atTop (𝓝 z.val) :=
  (h.T i z).tendsto_sourceRescale_of_isConvergentRoot_of_tendsto hs
    (hQ.tendsto_center_add_smul hx hw)

/-- **The rescaled points of a constant level in the neck above the root tend to the limit point
of the tree.** Let `Q` be a tree of rescaled differences along `id` of points that tend to `wQ`,
with centres `cQ` and scales `εQ`, let `x` be a constant level of `Q`, and let `w ν → w'`. In the
neck above the root of the tree `h.T i z`, the rescalings of the points `cQ x ν + εQ x ν • w ν`
are these points, and tend to `wQ`. -/
theorem tendsto_sourceRescale_inr_root_center_add_smul (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {x : Q.ι} (hx : x ∉ range eQ) (hw : Tendsto w atTop (𝓝 w')) (i : Fin (B.k + 1))
    (z : h.Z i) :
    Tendsto (fun ν ↦ (h.T i z).sourceRescale (.inr (h.T i z).root) ν (cQ x ν + εQ x ν • w ν))
      atTop (𝓝 wQ) := by
  simpa only [SmoothTwoForm.BubbleTreeLevels.sourceRescale_inr_root, id_eq] using
    hQ.tendsto_center_add_smul hx hw

/-- **The rescaled points of a convergent sequence at a source tend to the bubbling point.** Let
`q ν → q₀` in the plane, and let `s` be a source of the tree `h.T i z` that is the neck above the
root only when `q₀ = z`. Then the rescalings `(h.T i z).sourceRescale s ν (q ν)` tend to `z`. -/
theorem tendsto_sourceRescale_of_tendsto {i : Fin (B.k + 1)} {z : h.Z i}
    {s : (h.T i z).ι ⊕ (h.T i z).ι} {q : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀))
    (hq₀ : s = .inr (h.T i z).root → q₀ = z.val) :
    Tendsto (fun ν ↦ (h.T i z).sourceRescale s ν (q ν)) atTop (𝓝 z.val) := by
  by_cases hs : s = .inr (h.T i z).root
  · subst hs
    simpa only [SmoothTwoForm.BubbleTreeLevels.sourceRescale_inr_root, id_eq, hq₀ rfl] using hq
  · exact (h.T i z).tendsto_sourceRescale_of_isConvergentRoot_of_tendsto hs hq

/-! ### The points of constant levels are eventually distinct -/

/-- **Points of one source with one limit.** Let `q ν` and `q' ν` be points of the plane that
tend to the same point and are eventually distinct. Then for every source `s` of the tree
`h.T i z`, the points of `y ν` named by `q ν` and `q' ν` in the coordinates of `s` are eventually
distinct: the rescaling of `s` is eventually injective, and the rescaled points share their limit,
`z` or, in the neck above the root, the limit of `q` and `q'`. -/
theorem eventually_sourcePoint_ne_sourcePoint_of_eventually_ne {i : Fin (B.k + 1)} {z : h.Z i}
    (s : (h.T i z).ι ⊕ (h.T i z).ι) {q q' : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 q₀)) (hq' : Tendsto q' atTop (𝓝 q₀))
    (hne : ∀ᶠ ν in atTop, q ν ≠ q' ν) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (q ν) ν ≠ h.sourcePoint i z s (q' ν) ν := by
  by_cases hs : s = .inr (h.T i z).root
  · subst hs
    simpa only [sourcePoint_inr_root] using
      h.eventually_levelPoint_ne_levelPoint_of_eventually_ne hq hq' hne
  · simp only [sourcePoint_def]
    refine h.eventually_levelPoint_ne_levelPoint_of_eventually_ne
      ((h.T i z).tendsto_sourceRescale_of_isConvergentRoot_of_tendsto hs hq)
      ((h.T i z).tendsto_sourceRescale_of_isConvergentRoot_of_tendsto hs hq') ?_
    filter_upwards [hne, (h.T i z).eventually_injective_sourceRescale
      (h.T i z).eventually_ε_ne_zero_of_isConvergentRoot s] with ν hν hinj
    exact hinj.ne hν

/-- **Points of moving points of constant levels of one tree are eventually distinct.** Let `Q`
be a tree of rescaled differences along `id`, with centres `cQ` and scales `εQ`, let `x` and `x'`
be constant levels of `Q`, and let `w ν → w'` and `v ν → v'`, where `w'` differs from the place
`Q.w b` of each child `b` of `x` that is an ancestor of `x'`, and `v'` from the place of each
child of `x'` that is an ancestor of `x`. Unless `x = x'` and `w' = v'`, for every source `s` of
the tree `h.T i z`, the points of `y ν` named by `cQ x ν + εQ x ν • w ν` and
`cQ x' ν + εQ x' ν • v ν` in the coordinates of `s` are eventually distinct. -/
theorem eventually_sourcePoint_center_add_smul_ne (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {i : Fin (B.k + 1)} {z : h.Z i} (s : (h.T i z).ι ⊕ (h.T i z).ι) {x x' : Q.ι}
    (hx : x ∉ range eQ) (hx' : x' ∉ range eQ) (hw : Tendsto w atTop (𝓝 w'))
    (hv : Tendsto v atTop (𝓝 v'))
    (hw' : ∀ b, Q.parent b = some x → IsAncestor Q.parent b x' → w' ≠ Q.w b)
    (hv' : ∀ b, Q.parent b = some x' → IsAncestor Q.parent b x → v' ≠ Q.w b)
    (hne : x ≠ x' ∨ w' ≠ v') :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν ≠
      h.sourcePoint i z s (cQ x' ν + εQ x' ν • v ν) ν :=
  h.eventually_sourcePoint_ne_sourcePoint_of_eventually_ne s (hQ.tendsto_center_add_smul hx hw)
    (hQ.tendsto_center_add_smul hx' hv) (hQ.eventually_center_add_smul_ne hx hx' hw hv hw' hv' hne)

/-- **Points of constant levels of one tree are eventually distinct.** Let `Q` be a tree of
rescaled differences along `id`, with centres `cQ` and scales `εQ`, let `x` and `x'` be constant
levels of `Q`, and let `w` and `w'` be points of the plane, where `w` is the place of no child of
`x` and `w'` the place of no child of `x'`. If the pairs `(x, w)` and `(x', w')` differ, then for
every source `s` of the tree `h.T i z`, the points of `y ν` named by `cQ x ν + εQ x ν • w` and
`cQ x' ν + εQ x' ν • w'` in the coordinates of `s` are eventually distinct. -/
theorem eventually_sourcePoint_center_add_smul_ne_of_ne (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {i : Fin (B.k + 1)} {z : h.Z i} (s : (h.T i z).ι ⊕ (h.T i z).ι) {x x' : Q.ι}
    (hx : x ∉ range eQ) (hx' : x' ∉ range eQ) {w w' : ℝ × ℝ}
    (hw : ∀ b, Q.parent b = some x → Q.w b ≠ w) (hw' : ∀ b, Q.parent b = some x' → Q.w b ≠ w')
    (hne : (x, w) ≠ (x', w')) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (cQ x ν + εQ x ν • w) ν ≠
      h.sourcePoint i z s (cQ x' ν + εQ x' ν • w') ν :=
  h.eventually_sourcePoint_ne_sourcePoint_of_eventually_ne s
    (hQ.tendsto_center_add_smul hx tendsto_const_nhds)
    (hQ.tendsto_center_add_smul hx' tendsto_const_nhds)
    (hQ.eventually_center_add_smul_ne_of_ne hx hx' hw hw' hne)

/-! ### The points at a level of a tree are eventually not the tree points of that tree -/

/-- **Points of a constant level at a level of the tree are eventually not its tree points.** Let
`Q` be a tree of rescaled differences along `id` of points that tend to `wQ`, with centres `cQ`
and scales `εQ`, let `x` be a constant level of `Q`, and let `w ν → w'`. Let `j` and `j'` be
levels of the tree `h.T i z` such that `wQ` is not a bubbling point of `j'`, and let `w''` be a
point that is not a bubbling point of `j`, with `w'' ≠ wQ` if `j = j'`. Then the point of `y ν`
named by `cQ x ν + εQ x ν • w ν` at the level `j'` is eventually not the point of `w''` on the
level `j`: the first point is read at `j'` at points that tend to `wQ`.

The hypothesis `w'' ≠ wQ` for `j = j'` cannot be dropped. Let `Q` have a root with centres `wQ`
and scales `(ν + 1)⁻¹`, and two leaves at the points `wQ ± (ν + 1)⁻¹ • (1, 0)`, found at the
places `±(1, 0)` of the root. The point `w = 0` is the place of no child of the root, and
`cQ x ν + εQ x ν • 0 = wQ` for every `ν`, so the point of the root at `0` is the point of `wQ` on
the level `j'` for every `ν`. -/
theorem eventually_sourcePoint_inl_center_add_smul_ne_treePoint
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) {i : Fin (B.k + 1)} {z : h.Z i} {j j' : (h.T i z).ι}
    (hwQ : wQ ∉ (h.T i z).Z j') {w'' : ℝ × ℝ} (hw'' : w'' ∉ (h.T i z).Z j)
    (hjj : j = j' → w'' ≠ wQ) :
    ∀ᶠ ν in atTop, h.sourcePoint i z (.inl j') (cQ x ν + εQ x ν • w ν) ν ≠
      h.treePoint i z j w'' ν := by
  simp only [sourcePoint_inl]
  exact h.eventually_treePoint_ne_treePoint_of_tendsto (hQ.tendsto_center_add_smul hx hw)
    tendsto_const_nhds (fun e ↦ (hjj e.symm).symm)
    (fun c hc _ e ↦ hwQ (e ▸ (h.T i z).mapsTo_w j' hc))
    (fun c hc _ e ↦ hw'' (e ▸ (h.T i z).mapsTo_w j hc))

/-! ### The points in a neck of a tree are eventually not the tree points of that tree -/

/-- **Points in a neck of the tree are eventually not its tree points.** Let `k` be a level of
the tree `h.T i z`, and let `q ν → (h.T i z).w k` in the coordinates of the neck above `k`, that
is, at the parent of `k`, or on the level `i` of `B` when `k` is the root. Suppose that the
readings at `k` of the rescaled points `(h.T i z).sourceRescale (.inr k) ν (q ν)` tend to
infinity in norm. Then for every level `j` of the tree and every point `w''` that is not a
bubbling point of `j`, the point of `q ν` in the neck above `k` is eventually not the point of
`w''` on the level `j`.

When `k` is an ancestor of `j`, or `j` itself, the readings at `k` of the second point converge
while those of the first diverge. Otherwise `k` has a parent `j'`, read at which the first point
tends to the place of `k`, which no child of `j'` toward `j` shares.

The divergence cannot be dropped: for `q ν` the centre `(h.T i z).s' k ν` of `k`, the point of
`q ν` in the neck above `k` is the point of `0` on the level `k` for every `ν`, and `0` need not
be a bubbling point of `k` (`ChainLimit.sourcePoint_inr_s'`). -/
theorem eventually_sourcePoint_inr_ne_treePoint {i : Fin (B.k + 1)} {z : h.Z i}
    {k j : (h.T i z).ι} {q : ℕ → ℝ × ℝ} (hq : Tendsto q atTop (𝓝 ((h.T i z).w k)))
    (hk : Tendsto (fun ν ↦
      ‖(h.T i z).levelCoord k ν ((h.T i z).sourceRescale (.inr k) ν (q ν))‖) atTop atTop)
    {w'' : ℝ × ℝ} (hw'' : w'' ∉ (h.T i z).Z j) :
    ∀ᶠ ν in atTop, h.sourcePoint i z (.inr k) (q ν) ν ≠ h.treePoint i z j w'' ν := by
  have hε := (h.T i z).eventually_ε_ne_zero_of_isConvergentRoot
  by_cases hkj : IsAncestor (h.T i z).parent k j
  · simp only [sourcePoint_def, treePoint_def]
    refine h.eventually_levelPoint_ne_levelPoint_of_eventually_ne
      (h.tendsto_sourceRescale_of_tendsto hq fun e ↦ ?_)
      ((h.T i z).tendsto_levelRescale_of_isConvergentRoot j w'')
      ((h.T i z).eventually_ne_of_tendsto_norm_levelCoord hkj (hε k) hk
        ((h.T i z).tendsto_levelCoord_levelRescale (hε j) w''))
    rw [Sum.inr_injective e, SymplecticGeometry.Floer.BubbleLevelTree.w_root]
  · obtain ⟨j', hj'⟩ : ∃ j', (h.T i z).parent k = some j' := by
      refine Option.ne_none_iff_exists'.1 fun hr ↦ hkj ?_
      rw [((h.T i z).parent_eq_none_iff k).1 hr]
      exact (h.T i z).isAncestor_root j
    have hwk : (h.T i z).w k ∈ (h.T i z).Z j' := (h.T i z).mapsTo_w j' hj'
    simp only [sourcePoint_inr_of_parent_eq_some h i z hj']
    exact h.eventually_treePoint_ne_treePoint_of_tendsto hq tendsto_const_nhds
      (by rintro rfl e; exact hw'' (e ▸ hwk))
      (fun c hc hcj e ↦ hkj ((h.T i z).injOn_w j' hc hj' e ▸ hcj))
      (fun c hc _ e ↦ hw'' (e ▸ (h.T i z).mapsTo_w j hc))

/-- **Points of a constant level in a neck of the tree are eventually not its tree points.** Let
`Q` be a tree of rescaled differences along `id` of points that tend to the place
`(h.T i z).w k` of a level `k` of the tree `h.T i z`, with centres `cQ` and scales `εQ`, let `x`
be a constant level of `Q`, and let `w ν → w'`. Suppose that the readings at `k` of the rescaled
points `(h.T i z).sourceRescale (.inr k) ν (cQ x ν + εQ x ν • w ν)` tend to infinity in norm.
Then for every level `j` of the tree and every point `w''` that is not a bubbling point of `j`,
the point of `y ν` named by `cQ x ν + εQ x ν • w ν` in the neck above `k` is eventually not the
point of `w''` on the level `j`. This is `ChainLimit.eventually_sourcePoint_inr_ne_treePoint` for
these points, which tend to the limit point of `Q`
(`BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul`). -/
theorem eventually_sourcePoint_inr_center_add_smul_ne_treePoint {i : Fin (B.k + 1)}
    {z : h.Z i} {k j : (h.T i z).ι} (hQ : Q.IsRescalingTree zQ ((h.T i z).w k) id eQ cQ εQ)
    {x : Q.ι} (hx : x ∉ range eQ) (hw : Tendsto w atTop (𝓝 w'))
    (hk : Tendsto (fun ν ↦ ‖(h.T i z).levelCoord k ν
      ((h.T i z).sourceRescale (.inr k) ν (cQ x ν + εQ x ν • w ν))‖) atTop atTop)
    {w'' : ℝ × ℝ} (hw'' : w'' ∉ (h.T i z).Z j) :
    ∀ᶠ ν in atTop, h.sourcePoint i z (.inr k) (cQ x ν + εQ x ν • w ν) ν ≠
      h.treePoint i z j w'' ν :=
  h.eventually_sourcePoint_inr_ne_treePoint (hQ.tendsto_center_add_smul hx hw) hk hw''

/-! ### The points at a source are eventually not the points of other trees and levels -/

/-- **Points at a source are eventually not the points of the tree at another bubbling point.**
Let `q ν → q₀` in the plane, and let `s` be a source of the tree at the bubbling point `z` of the
level `i` of `B` that is the neck above the root only when `q₀ = z`. For a bubbling point
`z' ≠ z` of the level `i`, a level `j'` of the tree at `z'` and any point `w`, the point of `q ν`
at `s` and that of `w` on the level `j'` are eventually distinct: they tend to `z` and `z'`. -/
theorem eventually_sourcePoint_ne_treePoint_of_ne {i : Fin (B.k + 1)} {z z' : h.Z i}
    (hzz' : z ≠ z') {s : (h.T i z).ι ⊕ (h.T i z).ι} {q : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 q₀)) (hq₀ : s = .inr (h.T i z).root → q₀ = z.val)
    (j' : (h.T i z').ι) (w : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (q ν) ν ≠ h.treePoint i z' j' w ν := by
  simp only [sourcePoint_def, treePoint_def]
  exact h.eventually_levelPoint_ne_levelPoint_of_ne hzz' (h.tendsto_sourceRescale_of_tendsto hq hq₀)
    ((h.T i z').tendsto_levelRescale_of_isConvergentRoot j' w)

/-- **Points at sources of the trees at distinct bubbling points are eventually distinct.** Let
`z ≠ z'` be bubbling points of the level `i` of `B`, with sources `s` and `s'` of their trees, and
let `q ν → q₀` and `q' ν → q₀'` in the plane. If `s` is the neck above the root only when
`q₀ = z`, and `s'` only when `q₀' = z'`, then the point of `q ν` at `s` and that of `q' ν` at `s'`
are eventually distinct: they tend to `z` and `z'`. -/
theorem eventually_sourcePoint_ne_sourcePoint_of_ne {i : Fin (B.k + 1)} {z z' : h.Z i}
    (hzz' : z ≠ z') {s : (h.T i z).ι ⊕ (h.T i z).ι} {s' : (h.T i z').ι ⊕ (h.T i z').ι}
    {q q' : ℕ → ℝ × ℝ} {q₀ q₀' : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀))
    (hq' : Tendsto q' atTop (𝓝 q₀')) (hq₀ : s = .inr (h.T i z).root → q₀ = z.val)
    (hq₀' : s' = .inr (h.T i z').root → q₀' = z'.val) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (q ν) ν ≠ h.sourcePoint i z' s' (q' ν) ν := by
  simp only [sourcePoint_def]
  exact h.eventually_levelPoint_ne_levelPoint_of_ne hzz' (h.tendsto_sourceRescale_of_tendsto hq hq₀)
    (h.tendsto_sourceRescale_of_tendsto hq' hq₀')

/-- **Points at a source are eventually not the points of the level off its points of
attachment.** Let `q ν → q₀` in the plane, and let `s` be a source of the tree at the bubbling
point `z` of the level `i` of `B` that is the neck above the root only when `q₀ = z`. If the image
of `p` in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i`, then the point of `q ν` at `s`
and the point of `p` on the level `i` are eventually distinct: the first tends to `z`, whose image
is a point of attachment. -/
theorem eventually_sourcePoint_ne_levelPoint {i : Fin (B.k + 1)} {p : ℝ × ℝ}
    (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) {z : h.Z i} {s : (h.T i z).ι ⊕ (h.T i z).ι}
    {q : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀))
    (hq₀ : s = .inr (h.T i z).root → q₀ = z.val) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (q ν) ν ≠ h.levelPoint i p ν := by
  simp only [sourcePoint_def]
  exact h.eventually_levelPoint_ne_levelPoint_of_notMem (h.tendsto_sourceRescale_of_tendsto hq hq₀)
    hp

/-- **Points at a source are eventually not the points of another level.** If on each cylinder
the shifts of the levels drift apart, then for distinct levels `i ≠ i'` of `B`, a source `s` of
the tree at a bubbling point `z` of `i`, and convergent sequences `q` and `q'` in the plane, the
point of `q ν` at `s` and the point of `q' ν` on the level `i'` are eventually distinct. -/
theorem eventually_sourcePoint_ne_levelPoint_of_level_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (z : h.Z i) (s : (h.T i z).ι ⊕ (h.T i z).ι)
    {q q' : ℕ → ℝ × ℝ} {q₀ q₀' : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀))
    (hq' : Tendsto q' atTop (𝓝 q₀')) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (q ν) ν ≠ h.levelPoint i' (q' ν) ν := by
  by_cases hs : s = .inr (h.T i z).root
  · subst hs
    simpa only [sourcePoint_inr_root] using h.eventually_levelPoint_ne_of_tendsto hc hii' hq hq'
  · simpa only [sourcePoint_def] using h.eventually_levelPoint_ne_of_tendsto hc hii'
      ((h.T i z).tendsto_sourceRescale_of_isConvergentRoot_of_tendsto hs hq) hq'

/-- **Points at a source are eventually not the points of a tree on another level.** If on each
cylinder the shifts of the levels drift apart, then for distinct levels `i ≠ i'` of `B`, a source
`s` of the tree at a bubbling point `z` of `i`, a convergent sequence `q` in the plane, a level
`j'` of the tree at a bubbling point `z'` of `i'` and any point `w`, the point of `q ν` at `s` and
that of `w` on the level `j'` are eventually distinct. -/
theorem eventually_sourcePoint_ne_treePoint_of_level_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (z : h.Z i) (s : (h.T i z).ι ⊕ (h.T i z).ι)
    {q : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ} (hq : Tendsto q atTop (𝓝 q₀)) (z' : h.Z i') (j' : (h.T i' z').ι)
    (w : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (q ν) ν ≠ h.treePoint i' z' j' w ν := by
  simpa only [treePoint_def] using h.eventually_sourcePoint_ne_levelPoint_of_level_ne hc hii' z s
    hq ((h.T i' z').tendsto_levelRescale_of_isConvergentRoot j' w)

/-- **Points at sources on distinct levels are eventually distinct.** If on each cylinder the
shifts of the levels drift apart, then for distinct levels `i ≠ i'` of `B`, sources `s` and `s'`
of the trees at bubbling points `z` of `i` and `z'` of `i'`, and convergent sequences `q` and `q'`
in the plane, the point of `q ν` at `s` and that of `q' ν` at `s'` are eventually distinct. -/
theorem eventually_sourcePoint_ne_sourcePoint_of_level_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (z : h.Z i) (s : (h.T i z).ι ⊕ (h.T i z).ι)
    (z' : h.Z i') (s' : (h.T i' z').ι ⊕ (h.T i' z').ι) {q q' : ℕ → ℝ × ℝ} {q₀ q₀' : ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 q₀)) (hq' : Tendsto q' atTop (𝓝 q₀')) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (q ν) ν ≠ h.sourcePoint i' z' s' (q' ν) ν := by
  by_cases hs' : s' = .inr (h.T i' z').root
  · subst hs'
    simpa only [sourcePoint_inr_root] using
      h.eventually_sourcePoint_ne_levelPoint_of_level_ne hc hii' z s hq hq'
  · simpa only [sourcePoint_def] using h.eventually_sourcePoint_ne_levelPoint_of_level_ne hc hii'
      z s hq ((h.T i' z').tendsto_sourceRescale_of_isConvergentRoot_of_tendsto hs' hq')

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
