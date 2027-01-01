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
* `ChainLimit.eventually_sourcePoint_center_add_smul_ne_treePoint_of_ne` and
  `ChainLimit.eventually_sourcePoint_center_add_smul_ne_sourcePoint_center_add_smul_of_ne`: these
  points are eventually not the points of the tree at another bubbling point of the level, nor the
  points of the same kind that come from it.
* `ChainLimit.eventually_sourcePoint_center_add_smul_ne_levelPoint`: they are eventually not the
  points of the level off its points of attachment.
* `ChainLimit.eventually_sourcePoint_center_add_smul_ne_treePoint_of_level_ne`,
  `ChainLimit.eventually_sourcePoint_center_add_smul_ne_levelPoint_of_level_ne` and
  `ChainLimit.eventually_sourcePoint_center_add_smul_ne_sourcePoint_center_add_smul_of_level_ne`:
  when the shifts of the levels drift apart, they are eventually not the points of another level.

In the neck above the root, the rescaled points tend to `wQ`, which need not be `z`; the results
that compare them with points of the same level take `wQ = z` as a hypothesis for that source
(`ChainLimit.tendsto_sourceRescale_center_add_smul_of_imp`). Those on distinct levels need only
that the rescaled points converge (`ChainLimit.exists_tendsto_sourceRescale_center_add_smul`).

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

/-- **The limit of the rescaled points of a constant level.** Let `Q` be a tree of rescaled
differences along `id` with limit point `wQ`, let `x` be a constant level of `Q`, and let
`w ν → w'`. If `s` is the neck above the root of the tree `h.T i z` only when `wQ = z`, then the
rescalings of the points `cQ x ν + εQ x ν • w ν` at `s` tend to the bubbling point `z`. -/
theorem tendsto_sourceRescale_center_add_smul_of_imp (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {x : Q.ι} (hx : x ∉ range eQ) (hw : Tendsto w atTop (𝓝 w')) {i : Fin (B.k + 1)} {z : h.Z i}
    {s : (h.T i z).ι ⊕ (h.T i z).ι} (hwQ : s = .inr (h.T i z).root → wQ = z.val) :
    Tendsto (fun ν ↦ (h.T i z).sourceRescale s ν (cQ x ν + εQ x ν • w ν)) atTop (𝓝 z.val) := by
  by_cases hs : s = .inr (h.T i z).root
  · subst hs
    simpa only [hwQ rfl] using h.tendsto_sourceRescale_inr_root_center_add_smul hQ hx hw i z
  · exact h.tendsto_sourceRescale_center_add_smul hQ hx hw hs

/-- **The rescaled points of a constant level converge.** Let `Q` be a tree of rescaled
differences along `id`, let `x` be a constant level of `Q`, and let `w ν → w'`. At every source
`s` of the tree `h.T i z`, the rescalings of the points `cQ x ν + εQ x ν • w ν` converge: to `z`,
or to the limit point of `Q` in the neck above the root. -/
theorem exists_tendsto_sourceRescale_center_add_smul (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    {x : Q.ι} (hx : x ∉ range eQ) (hw : Tendsto w atTop (𝓝 w')) {i : Fin (B.k + 1)} (z : h.Z i)
    (s : (h.T i z).ι ⊕ (h.T i z).ι) :
    ∃ p, Tendsto (fun ν ↦ (h.T i z).sourceRescale s ν (cQ x ν + εQ x ν • w ν)) atTop (𝓝 p) := by
  by_cases hs : s = .inr (h.T i z).root
  · subst hs
    exact ⟨wQ, h.tendsto_sourceRescale_inr_root_center_add_smul hQ hx hw i z⟩
  · exact ⟨z.val, h.tendsto_sourceRescale_center_add_smul hQ hx hw hs⟩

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

/-! ### The points of constant levels are eventually not the points of other trees and levels -/

/-- **Points of a constant level are eventually not the points of the tree at another bubbling
point.** Let `Q` be a tree of rescaled differences along `id` with limit point `wQ`, let `x` be a
constant level of `Q`, let `w ν → w'`, and let `s` be a source of the tree at the bubbling point
`z` of the level `i` of `B` that is the neck above the root only when `wQ = z`. For a bubbling
point `z' ≠ z` of the level `i`, a level `j'` of the tree at `z'` and any point `w''`, the point
of `cQ x ν + εQ x ν • w ν` at `s` and that of `w''` on the level `j'` are eventually distinct:
they tend to `z` and `z'`. -/
theorem eventually_sourcePoint_center_add_smul_ne_treePoint_of_ne
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) {i : Fin (B.k + 1)} {z z' : h.Z i} (hzz' : z ≠ z')
    {s : (h.T i z).ι ⊕ (h.T i z).ι} (hwQ : s = .inr (h.T i z).root → wQ = z.val)
    (j' : (h.T i z').ι) (w'' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν ≠ h.treePoint i z' j' w'' ν := by
  simp only [sourcePoint_def, treePoint_def]
  exact h.eventually_levelPoint_ne_levelPoint_of_tendsto
    (h.tendsto_sourceRescale_center_add_smul_of_imp hQ hx hw hwQ)
    ((h.T i z').tendsto_levelRescale_of_isConvergentRoot j' w'')
    ((h.injOn_Z_union_P i).ne (Finset.mem_union_left _ z.property)
      (Finset.mem_union_left _ z'.property) (Subtype.val_injective.ne hzz'))

/-- **Points of constant levels of the trees at distinct bubbling points are eventually
distinct.** Let `z ≠ z'` be bubbling points of the level `i` of `B`, with sources `s` and `s'` of
their trees. Let `Q` and `Q'` be trees of rescaled differences along `id` with limit points `wQ`
and `wQ'` and constant levels `x` and `x'`, and let `w ν → w'` and `v ν → v'`. If `s` is the
neck above the root only when `wQ = z`, and `s'` only when `wQ' = z'`, then the point of
`cQ x ν + εQ x ν • w ν` at `s` and that of `cQ' x' ν + εQ' x' ν • v ν` at `s'` are eventually
distinct: they tend to `z` and `z'`. -/
theorem eventually_sourcePoint_center_add_smul_ne_sourcePoint_center_add_smul_of_ne
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) {w₂ : ℝ × ℝ} {α' : Type*} {Q' : BubbleLevelTree w₂}
    {zQ' : α' → ℕ → ℝ × ℝ} {wQ' : ℝ × ℝ} {eQ' : α' ↪ Q'.ι} {cQ' : Q'.ι → ℕ → ℝ × ℝ}
    {εQ' : Q'.ι → ℕ → ℝ} (hQ' : Q'.IsRescalingTree zQ' wQ' id eQ' cQ' εQ') {x' : Q'.ι}
    (hx' : x' ∉ range eQ') (hv : Tendsto v atTop (𝓝 v')) {i : Fin (B.k + 1)} {z z' : h.Z i}
    (hzz' : z ≠ z') {s : (h.T i z).ι ⊕ (h.T i z).ι} {s' : (h.T i z').ι ⊕ (h.T i z').ι}
    (hwQ : s = .inr (h.T i z).root → wQ = z.val)
    (hwQ' : s' = .inr (h.T i z').root → wQ' = z'.val) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν ≠
      h.sourcePoint i z' s' (cQ' x' ν + εQ' x' ν • v ν) ν := by
  simp only [sourcePoint_def]
  exact h.eventually_levelPoint_ne_levelPoint_of_tendsto
    (h.tendsto_sourceRescale_center_add_smul_of_imp hQ hx hw hwQ)
    (h.tendsto_sourceRescale_center_add_smul_of_imp hQ' hx' hv hwQ')
    ((h.injOn_Z_union_P i).ne (Finset.mem_union_left _ z.property)
      (Finset.mem_union_left _ z'.property) (Subtype.val_injective.ne hzz'))

/-- **Points of a constant level are eventually not the points of the level off its points of
attachment.** Let `Q` be a tree of rescaled differences along `id` with limit point `wQ`, let `x`
be a constant level of `Q`, let `w ν → w'`, and let `s` be a source of the tree at the bubbling
point `z` of the level `i` of `B` that is the neck above the root only when `wQ = z`. If the
image of `p` in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i`, then the point of
`cQ x ν + εQ x ν • w ν` at `s` and the point of `p` on the level `i` are eventually distinct: the
first tends to `z`, whose image is a point of attachment. -/
theorem eventually_sourcePoint_center_add_smul_ne_levelPoint
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) {i : Fin (B.k + 1)} {p : ℝ × ℝ}
    (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) {z : h.Z i}
    {s : (h.T i z).ι ⊕ (h.T i z).ι} (hwQ : s = .inr (h.T i z).root → wQ = z.val) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν ≠ h.levelPoint i p ν := by
  simp only [sourcePoint_def]
  refine h.eventually_levelPoint_ne_levelPoint_of_tendsto
    (h.tendsto_sourceRescale_center_add_smul_of_imp hQ hx hw hwQ)
    (tendsto_const_nhds (x := p)) fun e ↦ hp ?_
  rw [← e, h.Z_eq i]
  exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ z.property)

/-- **Points of a constant level are eventually not the points of a tree on another level.** If
on each cylinder the shifts of the levels drift apart, then for distinct levels `i ≠ i'` of `B`,
a constant level `x` of a tree `Q` of rescaled differences along `id`, points `w ν → w'`, a
source `s` of the tree at a bubbling point `z` of `i`, a level `j'` of the tree at a bubbling
point `z'` of `i'` and any point `w''`, the point of `cQ x ν + εQ x ν • w ν` at `s` and that of
`w''` on the level `j'` are eventually distinct. -/
theorem eventually_sourcePoint_center_add_smul_ne_treePoint_of_level_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (z : h.Z i)
    (s : (h.T i z).ι ⊕ (h.T i z).ι) (z' : h.Z i') (j' : (h.T i' z').ι) (w'' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν ≠ h.treePoint i' z' j' w'' ν := by
  obtain ⟨q₀, hq⟩ := h.exists_tendsto_sourceRescale_center_add_smul hQ hx hw z s
  simp only [sourcePoint_def, treePoint_def]
  exact h.eventually_levelPoint_ne_of_tendsto hc hii' hq
    ((h.T i' z').tendsto_levelRescale_of_isConvergentRoot j' w'')

/-- **Points of a constant level are eventually not the points of another level.** If on each
cylinder the shifts of the levels drift apart, then for distinct levels `i ≠ i'` of `B`, a
constant level `x` of a tree `Q` of rescaled differences along `id`, points `w ν → w'`, a source
`s` of the tree at a bubbling point `z` of `i` and any point `p`, the point of
`cQ x ν + εQ x ν • w ν` at `s` and the point of `p` on the level `i'` are eventually distinct. -/
theorem eventually_sourcePoint_center_add_smul_ne_levelPoint_of_level_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (z : h.Z i)
    (s : (h.T i z).ι ⊕ (h.T i z).ι) (p : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν ≠ h.levelPoint i' p ν := by
  obtain ⟨q₀, hq⟩ := h.exists_tendsto_sourceRescale_center_add_smul hQ hx hw z s
  simp only [sourcePoint_def]
  exact h.eventually_levelPoint_ne_of_tendsto hc hii' hq tendsto_const_nhds

/-- **Points of constant levels on distinct levels are eventually distinct.** If on each cylinder
the shifts of the levels drift apart, then for distinct levels `i ≠ i'` of `B`, sources `s` and
`s'` of the trees at bubbling points `z` of `i` and `z'` of `i'`, constant levels `x` and `x'` of
trees `Q` and `Q'` of rescaled differences along `id`, and points `w ν → w'` and `v ν → v'`, the
point of `cQ x ν + εQ x ν • w ν` at `s` and that of `cQ' x' ν + εQ' x' ν • v ν` at `s'` are
eventually distinct. -/
theorem eventually_sourcePoint_center_add_smul_ne_sourcePoint_center_add_smul_of_level_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) {w₂ : ℝ × ℝ} {α' : Type*} {Q' : BubbleLevelTree w₂}
    {zQ' : α' → ℕ → ℝ × ℝ} {wQ' : ℝ × ℝ} {eQ' : α' ↪ Q'.ι} {cQ' : Q'.ι → ℕ → ℝ × ℝ}
    {εQ' : Q'.ι → ℕ → ℝ} (hQ' : Q'.IsRescalingTree zQ' wQ' id eQ' cQ' εQ') {x' : Q'.ι}
    (hx' : x' ∉ range eQ') (hv : Tendsto v atTop (𝓝 v')) {i i' : Fin (B.k + 1)} (hii' : i ≠ i')
    (z : h.Z i) (s : (h.T i z).ι ⊕ (h.T i z).ι) (z' : h.Z i')
    (s' : (h.T i' z').ι ⊕ (h.T i' z').ι) :
    ∀ᶠ ν in atTop, h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν ≠
      h.sourcePoint i' z' s' (cQ' x' ν + εQ' x' ν • v ν) ν := by
  obtain ⟨q₀, hq⟩ := h.exists_tendsto_sourceRescale_center_add_smul hQ hx hw z s
  obtain ⟨q₀', hq'⟩ := h.exists_tendsto_sourceRescale_center_add_smul hQ' hx' hv z' s'
  simp only [sourcePoint_def]
  exact h.eventually_levelPoint_ne_of_tendsto hc hii' hq hq'

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
