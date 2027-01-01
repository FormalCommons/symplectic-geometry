/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.TreePoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The maps at the rescaled points of a constant level, on a level of a bubbling limit

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν`, and let `i` be a level of `B`. Let `Q` be a tree of rescaled differences along `id`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`) of points of the plane that tend to
`wQ`, with centres `cQ` and scales `εQ`, and let `x` be a constant level of `Q`. The points of
`x` at `w` are the points `ChainLimit.levelPoint h i p ν` of `y ν` at `p = cQ x ν + εQ x ν • w`.
This is how the constant levels of the trees of rescaled differences at a point of attachment
`z ∈ h.P i` of the level `i` are read (`ChainLimit.isLevelSourceOfNotMem_of_mem_P`): their
points are lifts to the plane of the shifted points of attachment of the roots attached at `z`,
which tend to `z`.

This file treats the case where `wQ` does not lie over a bubbling point of the level `i`, that is
`(wQ.1, Int.fract wQ.2) ∉ h.Z i`; it need not avoid the other points of attachment `h.P i`. The
centres of every constant level of `Q` tend to `wQ`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.tendsto_center_of_notMem_range`) and
its scales tend to `0`. Near `wQ` the shifted cylinders of the level `i` converge to the map
`B.cylinderMap i` of the level, locally uniformly
(`ChainLimit.tendstoLocallyUniformlyOn_u_levelPoint`), so the maps at the points of `x` converge
to the constant value `B.cylinderMap i wQ`, locally uniformly on the whole plane, by Tau Ceti's
`TendstoLocallyUniformlyOn.tendstoLocallyUniformly_comp_add_smul`. So no place of a child of `x`
in `Q` needs to be left out. The proofs follow those of
`ChainLimit.tendsto_u_sourcePoint_inl_center_add_smul` and
`ChainLimit.tendstoLocallyUniformly_u_sourcePoint_inl_center_add_smul`, which treat the points
of a level of a tree of spheres at a bubbling point in place of the points of a level of `B`.

The section `Ghost` reads this limit on the tree of `B` at a point of attachment over
`z ∈ h.P i`. There the points of `Q` are the lifts, so they tend to `z`, and `wQ = z`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.eq_of_tendsto`); `z` is not over a
bubbling point (`ChainLimit.fract_notMem_Z_of_mem_P`, in `ChainLimit.lean`). The field
`ChainLimit.isLevelSourceOfNotMem_of_mem_P` maps the constant levels of `Q` to levels of that tree
with the constant sphere at `B.cylinderMap i wQ`, so the limit above is the value of the sphere of
the image level, at every point. The same section shows that the points of `x`, off the places
of its children, are eventually not nodes of the domains of the `y ν` when every lift is a point
of `Q` (`ChainLimit.eventually_levelPoint_notMem_nodeSet_of_tendsto`): the roots attached at `z`
are attached at their lifts, which these points avoid
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_apply`).

The last section separates these points, off the places of the children of their levels, from
the other points of `y ν` that the limit reads. On one tree `Q` they are told apart by
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne`, since
they all tend to `wQ`, which is how `ChainLimit.eventually_treePoint_ne_treePoint` separates the
points of one tree at a bubbling point. Otherwise they are told apart by their limits: the
points of `h.Z i ∪ h.P i` differ in `ℝ × ℝ/ℤ` (`ChainLimit.injOn_Z_union_P`), so the points over
distinct points of attachment `z ≠ z'` in `h.P i`, the points of the level off its points of
attachment, and the points `ChainLimit.treePoint` of the trees at the bubbling points of the
level, which tend to points of `h.Z i`, stay apart. On distinct levels of `B`,
`ChainLimit.eventually_levelPoint_ne_of_tendsto` applies when the shifts of the levels of each
cylinder drift apart: with `BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul` for both
sides, it separates the points of trees on two distinct levels. With `tendsto_const_nhds` as the
second limit, or with `SmoothTwoForm.BubbleTreeLevels.tendsto_levelRescale_of_isConvergentRoot`
after `ChainLimit.treePoint_def`, it also separates these points from the points of another
level and from those of its trees.

## Main results

* `ChainLimit.tendstoLocallyUniformly_u_levelPoint_center_add_smul`: after `e`, the maps of the
  `y ν` at the points of `x` converge to the constant `B.cylinderMap i wQ`, locally uniformly in
  `w` on the whole plane.
* `ChainLimit.tendsto_u_levelPoint_center_add_smul`: for `w ν → w'`, the maps of the `y ν` at the
  points of `x` at `w ν` tend to `B.cylinderMap i wQ`.
* `ChainLimit.tendstoLocallyUniformly_u_levelPoint_center_add_smul_sphere`,
  `ChainLimit.tendsto_u_levelPoint_center_add_smul_sphere`: over `z ∈ h.P i`, when the points of
  `Q` tend to `z` and its constant levels are mapped with the constant value `B.cylinderMap i wQ`,
  the same maps converge to the sphere of the image of `x`.
* `ChainLimit.eventually_levelPoint_center_add_smul_notMem_nodeSet`: over `z`, when the points of
  `Q` tend to `z` and every lift of a point of attachment of a root at `z` is among them, the
  points of `x` at `w ν → w'`, with `w'` off the places of the children of `x`, are eventually not
  nodes.
* `ChainLimit.eventually_levelPoint_center_add_smul_ne`: on one tree, the points of distinct
  pairs `(x, w')` of constant levels and limits off the places of their children above the other
  level are eventually distinct.
* `ChainLimit.eventually_levelPoint_center_add_smul_ne_of_ne`: so are the points of trees over
  distinct points of `h.P i`.
* `ChainLimit.eventually_levelPoint_center_add_smul_ne_levelPoint`,
  `ChainLimit.eventually_levelPoint_center_add_smul_ne_treePoint`: the points over a point of
  `h.P i` are eventually not the points of their level off its points of attachment, nor those of
  the trees at the bubbling points of that level.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the ghost components in the proof of Theorem 5.3.1.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Set Topology TauCeti NodalGluing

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
  {w₁ : ℝ × ℝ} {s : Type*} {Q : BubbleLevelTree w₁} {zQ : s → ℕ → ℝ × ℝ} {wQ : ℝ × ℝ}
  {eQ : s ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}

variable (h : B.ChainLimit e E₀ y hL c)

/-- **The maps at the rescaled points of a constant level converge locally uniformly.** Let `e`
be continuous, let `Q` be a tree of rescaled differences along `id` of points that tend to `wQ`,
with centres `cQ` and scales `εQ`, and let `x` be a constant level of `Q`. If `wQ` does not lie
over a bubbling point of the level `i` of `B`, then after `e` the maps
`w ↦ (y ν).u (h.levelPoint i (cQ x ν + εQ x ν • w) ν)` converge to the constant value
`B.cylinderMap i wQ`, locally uniformly on the whole plane. -/
theorem tendstoLocallyUniformly_u_levelPoint_center_add_smul (he : Continuous e)
    {i : Fin (B.k + 1)} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hwQ : (wQ.1, Int.fract wQ.2) ∉ h.Z i) :
    TendstoLocallyUniformly (fun ν w ↦ e ((y ν).u (h.levelPoint i (cQ x ν + εQ x ν • w) ν)))
      (fun _ ↦ e (B.cylinderMap i wQ)) atTop := by
  have hU : {p : ℝ × ℝ | (p.1, Int.fract p.2) ∉ h.Z i} ∈ 𝓝 wQ :=
    (isOpen_setOf_fract_snd_notMem (h.Z i)).mem_nhds hwQ
  have hv : ContinuousAt (fun p ↦ e (B.cylinderMap i p)) wQ :=
    (he.comp (B.contMDiff_cylinderMap i).continuous).continuousAt
  exact (h.tendstoLocallyUniformlyOn_u_levelPoint i).tendstoLocallyUniformly_comp_add_smul hU hv
    (hQ.tendsto_center_of_notMem_range hx) (hQ.tendsto_scale hx)

/-- **The maps at moving rescaled points of a constant level.** Let `e` be inducing, let `Q` be a
tree of rescaled differences along `id` of points that tend to `wQ`, with centres `cQ` and scales
`εQ`, and let `x` be a constant level of `Q`. If `wQ` does not lie over a bubbling point of the
level `i` of `B`, then for points `w ν → w'` the maps of the `y ν` at the points
`h.levelPoint i (cQ x ν + εQ x ν • w ν) ν` tend to `B.cylinderMap i wQ`. -/
theorem tendsto_u_levelPoint_center_add_smul (he : IsInducing e) {i : Fin (B.k + 1)}
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) {x : Q.ι} (hx : x ∉ range eQ)
    (hwQ : (wQ.1, Int.fract wQ.2) ∉ h.Z i) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ}
    (hw : Tendsto w atTop (𝓝 w')) :
    Tendsto (fun ν ↦ (y ν).u (h.levelPoint i (cQ x ν + εQ x ν • w ν) ν)) atTop
      (𝓝 (B.cylinderMap i wQ)) := by
  rw [he.tendsto_nhds_iff]
  exact (h.tendstoLocallyUniformly_u_levelPoint_center_add_smul he.continuous hQ hx
    hwQ).tendsto_comp continuousAt_const hw

/-! ### Ghost levels over a point of attachment that does not bubble -/

section Ghost

open Complex (equivRealProdCLM)

variable {w₀ : ℝ × ℝ} {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {A : Option R.ι}
  {m : M} {ιQ : {x // x ∉ range eQ} → R.ι}

/-- **The maps at the points of a ghost level converge to its sphere, locally uniformly.** Let `e`
be continuous, `z ∈ h.P i`, and `Q` a tree of rescaled differences along `id`, with centres `cQ`
and scales `εQ`, of points `zQ a` that tend to `z`. Let `ιQ` map the constant levels of `Q` into
the levels of a tree `R` with spheres `U`, with constant value `m = B.cylinderMap i wQ`
(`BubbleLevelTree.IsConstLevelsMap`), as `ChainLimit.isLevelSourceOfNotMem_of_mem_P` gives them
for the lifts of the points of attachment of the roots at `z`. Then for each constant level `x`
of `Q`, after `e`, the maps `w ↦ (y ν).u (h.levelPoint i (cQ x ν + εQ x ν • w) ν)` converge to the
sphere of `ιQ x`, read on the plane through `Complex.equivRealProdCLM`, locally uniformly on the
whole plane. -/
theorem tendstoLocallyUniformly_u_levelPoint_center_add_smul_sphere (he : Continuous e)
    {i : Fin (B.k + 1)} {z : ℝ × ℝ} (hz : z ∈ h.P i) (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hzQ : ∀ a, Tendsto (zQ a) atTop (𝓝 z)) (hR : R.IsConstLevelsMap U Q eQ A m ιQ)
    (hm : m = B.cylinderMap i wQ) (x : {x // x ∉ range eQ}) :
    TendstoLocallyUniformly (fun ν w ↦ e ((y ν).u (h.levelPoint i (cQ x ν + εQ x ν • w) ν)))
      (fun w ↦ e (U (ιQ x) (equivRealProdCLM.symm w))) atTop := by
  obtain rfl := hQ.eq_of_tendsto hzQ
  rw [hR.sphere_eq x, hm]
  exact h.tendstoLocallyUniformly_u_levelPoint_center_add_smul he hQ x.property
    (h.fract_notMem_Z_of_mem_P hz)

/-- **The maps at moving points of a ghost level converge to its sphere.** Let `e` be inducing,
`z ∈ h.P i`, and `Q` a tree of rescaled differences along `id`, with centres `cQ` and scales `εQ`,
of points `zQ a` that tend to `z`. Let `ιQ` map the constant levels of `Q` into the levels of a
tree `R` with spheres `U`, with constant value `m = B.cylinderMap i wQ`
(`BubbleLevelTree.IsConstLevelsMap`). Then for each constant level `x` of `Q` and points
`w ν → w'`, the maps of the `y ν` at the points `h.levelPoint i (cQ x ν + εQ x ν • w ν) ν` tend to
the value of the sphere of `ιQ x` at `w'`, read in `ℂ` through `Complex.equivRealProdCLM`; this
value is `B.cylinderMap i z`. -/
theorem tendsto_u_levelPoint_center_add_smul_sphere (he : IsInducing e) {i : Fin (B.k + 1)}
    {z : ℝ × ℝ} (hz : z ∈ h.P i) (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hzQ : ∀ a, Tendsto (zQ a) atTop (𝓝 z)) (hR : R.IsConstLevelsMap U Q eQ A m ιQ)
    (hm : m = B.cylinderMap i wQ) (x : {x // x ∉ range eQ}) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ}
    (hw : Tendsto w atTop (𝓝 w')) :
    Tendsto (fun ν ↦ (y ν).u (h.levelPoint i (cQ x ν + εQ x ν • w ν) ν)) atTop
      (𝓝 (U (ιQ x) (equivRealProdCLM.symm w'))) := by
  obtain rfl := hQ.eq_of_tendsto hzQ
  rw [hR.sphere_eq x, hm]
  exact h.tendsto_u_levelPoint_center_add_smul he hQ x.property (h.fract_notMem_Z_of_mem_P hz) hw

/-- **The points of a constant level of a tree of the lifts are eventually not nodes.** Let the
shifts of the levels drift apart on each cylinder, and let `Y a` be lifts to the plane,
tending to `z`, of the shifted points of attachment of the root components `a` attached at `z` on
the level `i` (`TrajectoryDomain.IsAttachmentLift`). Let `Q` be a tree of rescaled differences
along `id`, with centres `cQ` and scales `εQ`, of points `zQ b` that tend to `z`, and with every
lift `Y a` among its points. Then for each constant level `x` of `Q` and points `w ν → w'` with
`w'` not the place `Q.w b` of a child `b` of `x`, the point
`h.levelPoint i (cQ x ν + εQ x ν • w ν) ν` is eventually not a node of the domain of `y ν`.

On stable trajectories with `ω` closed, the trees behind the ghost levels over `z ∈ h.P i` whose
points are the lifts satisfy these hypotheses:
`Trajectory.SphereComponentLimits.IsLevelSourceOfNotMem.exists_forall_mem_of_isStable`, applied
to the field `ChainLimit.isLevelSourceOfNotMem_of_mem_P`, gives such lifts and such trees. -/
theorem eventually_levelPoint_center_add_smul_notMem_nodeSet
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i : Fin (B.k + 1)} {z : ℝ × ℝ}
    {Y : rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ i z → ℕ → ℝ × ℝ}
    (hY : ∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain)
      (fun ν ↦ h.spheres.f ν a.val) (fun ν ↦ c (h.lev i).1 (h.lev i).2 ν) z (Y a))
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) (hzQ : ∀ b, Tendsto (zQ b) atTop (𝓝 z))
    (hYQ : ∀ a, Y a ∈ range zQ) {x : Q.ι} (hx : x ∉ range eQ) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ}
    (hw : Tendsto w atTop (𝓝 w')) (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    ∀ᶠ ν in atTop, (h.levelPoint i (cQ x ν + εQ x ν • w ν) ν : GluedCurve (y ν).domain.data) ∉
      nodeSet (y ν).domain.data := by
  obtain rfl : wQ = z := hQ.eq_of_tendsto hzQ
  refine h.eventually_levelPoint_notMem_nodeSet_of_tendsto hc (hQ.tendsto_center_add_smul hx hw)
    fun a ha hi hst ↦ ?_
  -- A root attached at `wQ` has its lift among the points of `Q`, which these points avoid.
  have ha' : a ∈ rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ i wQ :=
    mem_rootComponentsAt.2 ⟨ha, hi, congrArg Prod.fst hst, congrArg Prod.snd hst⟩
  obtain ⟨b, hb⟩ := hYQ ⟨a, ha'⟩
  exact ⟨Y ⟨a, ha'⟩, hY ⟨a, ha'⟩,
    (hQ.eventually_center_add_smul_ne_apply hx hw hw' b).mono fun ν hν ↦ hb ▸ hν.symm⟩

end Ghost


/-! ### The points of ghost levels over points of attachment are eventually distinct -/

section Distinct

variable {w₂ : ℝ × ℝ} {s' : Type*} {Q' : BubbleLevelTree w₂} {zQ' : s' → ℕ → ℝ × ℝ}
  {wQ' : ℝ × ℝ} {eQ' : s' ↪ Q'.ι} {cQ' : Q'.ι → ℕ → ℝ × ℝ} {εQ' : Q'.ι → ℕ → ℝ}
  {w v : ℕ → ℝ × ℝ} {w' v' : ℝ × ℝ}

/-- **Points of constant levels of one tree are eventually distinct.** Let `Q` be a tree of
rescaled differences along `id`, with centres `cQ` and scales `εQ`, let `x` and `x'` be constant
levels of `Q`, and let `w ν → w'` and `v ν → v'`, where `w'` is not the place `Q.w b` of a child
`b` of `x` that is an ancestor of `x'`, and `v'` not the place of a child of `x'` that is an
ancestor of `x`. Unless `x = x'` and `w' = v'`, on every level `i` of `B` the points
`h.levelPoint i (cQ x ν + εQ x ν • w ν) ν` and `h.levelPoint i (cQ x' ν + εQ x' ν • v ν) ν` are
eventually distinct. This is `BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne`,
carried to the levels of `B`. -/
theorem eventually_levelPoint_center_add_smul_ne (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (i : Fin (B.k + 1)) {x x' : Q.ι} (hx : x ∉ range eQ) (hx' : x' ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) (hv : Tendsto v atTop (𝓝 v'))
    (hw' : ∀ b, Q.parent b = some x → IsAncestor Q.parent b x' → w' ≠ Q.w b)
    (hv' : ∀ b, Q.parent b = some x' → IsAncestor Q.parent b x → v' ≠ Q.w b)
    (hne : x ≠ x' ∨ w' ≠ v') :
    ∀ᶠ ν in atTop,
      h.levelPoint i (cQ x ν + εQ x ν • w ν) ν ≠ h.levelPoint i (cQ x' ν + εQ x' ν • v ν) ν :=
  h.eventually_levelPoint_ne_levelPoint_of_eventually_ne (hQ.tendsto_center_add_smul hx hw)
    (hQ.tendsto_center_add_smul hx' hv) (hQ.eventually_center_add_smul_ne hx hx' hw hv hw' hv' hne)

/-- **Points of ghost levels over distinct points of attachment of one level are eventually
distinct.** Let `z ≠ z'` be points of `h.P i`, and let `Q` and `Q'` be trees of rescaled
differences along `id` of points that tend to `z` and to `z'`. For constant levels `x` of `Q` and
`x'` of `Q'` and convergent points `w ν` and `v ν`, the points
`h.levelPoint i (cQ x ν + εQ x ν • w ν) ν` and `h.levelPoint i (cQ' x' ν + εQ' x' ν • v ν) ν` are
eventually distinct: they tend to `z` and `z'`, which differ in `ℝ × ℝ/ℤ`
(`ChainLimit.injOn_Z_union_P`). -/
theorem eventually_levelPoint_center_add_smul_ne_of_ne {i : Fin (B.k + 1)} {z z' : ℝ × ℝ}
    (hz : z ∈ h.P i) (hz' : z' ∈ h.P i) (hzz' : z ≠ z') (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hzQ : ∀ a, Tendsto (zQ a) atTop (𝓝 z)) (hQ' : Q'.IsRescalingTree zQ' wQ' id eQ' cQ' εQ')
    (hzQ' : ∀ a, Tendsto (zQ' a) atTop (𝓝 z')) {x : Q.ι} (hx : x ∉ range eQ) {x' : Q'.ι}
    (hx' : x' ∉ range eQ') (hw : Tendsto w atTop (𝓝 w')) (hv : Tendsto v atTop (𝓝 v')) :
    ∀ᶠ ν in atTop,
      h.levelPoint i (cQ x ν + εQ x ν • w ν) ν ≠ h.levelPoint i (cQ' x' ν + εQ' x' ν • v ν) ν := by
  obtain rfl := hQ.eq_of_tendsto hzQ
  obtain rfl := hQ'.eq_of_tendsto hzQ'
  exact h.eventually_levelPoint_ne_levelPoint_of_mem_of_ne (Finset.mem_union_right _ hz)
    (Finset.mem_union_right _ hz') hzz' (hQ.tendsto_center_add_smul hx hw)
    (hQ'.tendsto_center_add_smul hx' hv)

/-- **Points of a ghost level are eventually not those of its level off the points of
attachment.** Let `z ∈ h.P i` and let `Q` be a tree of rescaled differences along `id` of points
that tend to `z`. If the image of `p` in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i`
of `B`, then for a constant level `x` of `Q` and convergent points `w ν`, the points
`h.levelPoint i (cQ x ν + εQ x ν • w ν) ν` and `h.levelPoint i p ν` are eventually distinct: the
first tend to `z`, whose image in `ℝ × ℝ/ℤ` is a point of attachment. -/
theorem eventually_levelPoint_center_add_smul_ne_levelPoint {i : Fin (B.k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ h.P i) (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hzQ : ∀ a, Tendsto (zQ a) atTop (𝓝 z)) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) {p : ℝ × ℝ} (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) :
    ∀ᶠ ν in atTop, h.levelPoint i (cQ x ν + εQ x ν • w ν) ν ≠ h.levelPoint i p ν := by
  obtain rfl := hQ.eq_of_tendsto hzQ
  exact h.eventually_levelPoint_ne_levelPoint_of_mem_of_notMem (Finset.mem_union_right _ hz)
    (hQ.tendsto_center_add_smul hx hw) hp

/-- **Points of a ghost level are eventually not those of the trees at the bubbling points of
its level.** Let `z ∈ h.P i` and let `Q` be a tree of rescaled differences along `id` of points
that tend to `z`. For a constant level `x` of `Q`, convergent points `w ν`, a bubbling point `z'`
of the level `i`, a level `j` of the tree `h.T i z'` and a point `u`, the points
`h.levelPoint i (cQ x ν + εQ x ν • w ν) ν` and `h.treePoint i z' j u ν` are eventually distinct:
they tend to `z` and `z'`, which differ in `ℝ × ℝ/ℤ` since `h.Z i` and `h.P i` are disjoint. -/
theorem eventually_levelPoint_center_add_smul_ne_treePoint {i : Fin (B.k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ h.P i) (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hzQ : ∀ a, Tendsto (zQ a) atTop (𝓝 z)) {x : Q.ι} (hx : x ∉ range eQ)
    (hw : Tendsto w atTop (𝓝 w')) (z' : h.Z i) (j : (h.T i z').ι) (u : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.levelPoint i (cQ x ν + εQ x ν • w ν) ν ≠ h.treePoint i z' j u ν := by
  obtain rfl := hQ.eq_of_tendsto hzQ
  simp only [treePoint_def]
  exact h.eventually_levelPoint_ne_levelPoint_of_mem_of_ne (Finset.mem_union_right _ hz)
    (Finset.mem_union_left _ z'.property)
    (fun e ↦ Finset.disjoint_left.1 (h.disjoint_Z_P i) (e ▸ z'.property) hz)
    (hQ.tendsto_center_add_smul hx hw) ((h.T i z').tendsto_levelRescale_of_isConvergentRoot j u)

end Distinct

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
