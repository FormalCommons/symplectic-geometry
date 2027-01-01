/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.SourcePoint.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
import SymplecticGeometry.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The maps at the rescaled points of a constant level in the neck above a level

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν`, let `z ∈ h.Z i` be a bubbling point of a level `i` of `B`, and let `n` be a level of the
tree of spheres `T = h.T i z` with parent `c₀`. Let `Q` be a tree of rescaled differences along
`id` (`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`) of points `zQ a` of the plane
of `c₀`, with centres `cQ` and scales `εQ`, such that

* the points tend to the place `T.w n` of `n` on `c₀`;
* one of them, `zQ a₀`, is the centre `T.s' n` of `n`;
* the readings at `n` of the others tend to infinity in norm.

For a constant level `x` of `Q`, the points of `x` at `w` are the points
`ChainLimit.sourcePoint h i z (.inr n) p ν` of `y ν` at `p = cQ x ν + εQ x ν • w`, in the neck
above `n`. This file shows that the maps of `y ν` at these points tend to the value `T.sphere n ∞`
of the sphere of `n` at `∞`, off the places of the children of `x`.

The points tend to `T.w n` in the plane of `c₀`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul`), and their
readings at `n` tend to infinity in norm (`BubbleLevelTree.IsRescalingTree`'s
`tendsto_norm_smul_center_add_smul_sub_apply`, with the scales `T.ε' n` of `n`). So the
convergence of the shifted cylinders in the neck between `c₀` and `n`, which `ChainLimit`
records (`ChainLimit.tendsto_sphere_of_parent_eq_some_T`), gives the limit
`T.sphere c₀ (T.w n)`, which is `T.sphere n ∞` since the spheres of `T` are attached.
The convergence is locally uniform off the places of the children of `x`, since it holds along
moving points (`tendstoLocallyUniformlyOn_const_of_forall_tendsto_comp`).

The file also treats the neck above the root of `T`. There the points `zQ a` are in the plane of
the level `i` of `B` itself, they tend to the place `T.w T.root` of the root, which is `z`,
`zQ a₀` is the centre `T.s' T.root` of the root, and the readings at the root of the others tend
to infinity in norm. The point named by `p` in the neck above the root is the point of `p` on the
level `i` (`ChainLimit.sourcePoint_inr_root`), and the same argument, with the convergence in the
neck between the level `i` and the root (`ChainLimit.tendsto_u_levelPoint_sphere_root`) in place
of the neck between `c₀` and `n`, gives the limit `T.sphere T.root ∞`.

The last section states the convergence for the ghost levels of `B.tree q` that
`ChainLimit.isLevelSourceOfMem_of_mem_Z` gives through the neck above a level `n`. There the
points satisfy `T.IsLevelOrNeckPoint Y id (.inr n)`, the centre `T.s' n` is one of them
(`T.HasNeckCentre`), and `T.IsLevelOrNeckValue (.inr n) wQ m` gives `wQ = T.w n` and
`m = T.sphere n ∞`. The points of a tree of rescaled differences are eventually distinct
(`BubbleLevelTree.IsRescalingTree.eventually_apply_ne`), so no point but one is the centre, and
the others have readings at `n` that tend to infinity
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.exists_eq_s'_forall_ne_of_isLevelOrNeckPoint_inr`).
These are the hypotheses of the results above, at the root or at a level with a parent, and the
limit is then written as the sphere of the image `ιQ x` of `x` under a map `ιQ` of the constant
levels of `Q` as `BubbleLevelTree.IsConstLevelsMap` says, as `SourcePoint/Rescaled.lean` does
for the ghost levels from a level.

## Main results

* `ChainLimit.tendsto_comp_u_sourcePoint_inr_center_add_smul`: for `w ν → w'`, with `w'` not the
  place of a child of `x`, the maps of `y ν` at the points of `x` at `w ν`, after `e`, tend to `e`
  of `T.sphere n ∞`.
* `ChainLimit.tendsto_u_sourcePoint_inr_center_add_smul`: the same in `M`, for an inducing `e`.
* `ChainLimit.tendstoLocallyUniformlyOn_u_sourcePoint_inr_center_add_smul`: after `e`, the maps
  at the points of `x` converge to that constant locally uniformly in `w` off the places of the
  children of `x`.
* `ChainLimit.tendsto_comp_u_sourcePoint_inr_root_center_add_smul`,
  `ChainLimit.tendsto_u_sourcePoint_inr_root_center_add_smul` and
  `ChainLimit.tendstoLocallyUniformlyOn_u_sourcePoint_inr_root_center_add_smul`: the same in the
  neck above the root, with the limit `T.sphere T.root ∞`.
* `ChainLimit.tendsto_comp_u_sourcePoint_inr_center_add_smul_sphere`,
  `ChainLimit.tendsto_u_sourcePoint_inr_center_add_smul_sphere` and
  `ChainLimit.tendstoLocallyUniformlyOn_u_sourcePoint_inr_center_add_smul_sphere`: the same for
  the ghost levels of `B.tree q` from the neck above any level `n`, with the facts that
  `ChainLimit.isLevelSourceOfMem_of_mem_Z` records as hypotheses, and the limit written as the
  sphere of the image `ιQ x` of `x`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the ghost components in the proof of Theorem 5.3.1.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Set Topology TauCeti
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace TauCeti.SmoothTwoForm.BubbleTreeLevels

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (T : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
  {κ : Type*}

/-- **The points of a tree of rescaled differences in a neck, with its centre among them.** Let
`Q` be a tree of rescaled differences along `φ` of points `zQ a`, each of them a point of the
moving points `Y l` in the neck above a level `n` of `T` (`IsLevelOrNeckPoint`), with the centre
`T.s' n` among them (`HasNeckCentre`). Then `zQ a₀ = T.s' n` for some `a₀`, and every other
`zQ a` is the reading of some `Y l` at the parent of `n` (or `Y l` itself when `n` is the root),
whose readings at `n` tend to infinity in norm along `φ`: the points of `Q` are eventually
distinct (`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.eventually_apply_ne`), so no
other point is the centre. -/
theorem exists_eq_s'_forall_ne_of_isLevelOrNeckPoint_inr {w₁ : ℝ × ℝ}
    {Q : SymplecticGeometry.Floer.BubbleLevelTree w₁} {s : Type*} {zQ : s → ℕ → ℝ × ℝ}
    {wQ : ℝ × ℝ} {φ : ℕ → ℕ} {eQ : s ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ}
    (hQ : Q.IsRescalingTree zQ wQ φ eQ cQ εQ) {Y : κ → ℕ → ℝ × ℝ} {n : T.ι}
    (hY : ∀ a, T.IsLevelOrNeckPoint Y φ (.inr n) (zQ a))
    (hc : T.HasNeckCentre (.inr n) (range zQ)) :
    ∃ a₀, zQ a₀ = T.s' n ∧ ∀ a ≠ a₀, ∃ l,
      (zQ a = fun ν ↦ (T.parent n).elim (Y l ν) fun c ↦ T.levelCoord c ν (Y l ν)) ∧
        Tendsto (fun ν ↦ ‖T.levelCoord n (φ ν) (Y l (φ ν))‖) atTop atTop := by
  obtain ⟨a₀, ha₀⟩ := hasNeckCentre_inr_iff.1 hc
  refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
  rcases isLevelOrNeckPoint_inr_iff.1 (hY a) with hs | hl
  · obtain ⟨ν, hν⟩ := (hQ.eventually_apply_ne ha).exists
    exact (hν (by rw [hs, ha₀])).elim
  · exact hl

end TauCeti.SmoothTwoForm.BubbleTreeLevels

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

/-- **The maps at moving points of a constant level in the neck above a non-root level.** Let
`n` be a level of the tree `T = h.T i z` with parent `c₀`, and let `Q` be a tree of rescaled
differences along `id` of points `zQ a` of the plane of `c₀` that tend to the place `T.w n` of
`n`, with centres `cQ` and scales `εQ`, where `zQ a₀` is the centre `T.s' n` of `n` and the
readings at `n` of the other points tend to infinity in norm. Let `x` be a constant level of `Q`
and `w ν → w'`, where `w'` is not the place of a child of `x`. Then after `e`, the maps of `y ν`
at the points named by `cQ x ν + εQ x ν • w ν` in the neck above `n` tend to `e` of the value
of the sphere of `n` at `∞`. -/
theorem tendsto_comp_u_sourcePoint_inr_center_add_smul {i : Fin (B.k + 1)} {z : h.Z i}
    {n c₀ : (h.T i z).ι} (hn : (h.T i z).parent n = some c₀)
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) (hwQ : wQ = (h.T i z).w n) {a₀ : s}
    (ha₀ : zQ a₀ = (h.T i z).s' n)
    (hzQ : ∀ a ≠ a₀, Tendsto (fun ν ↦
      ‖(h.T i z).levelCoord n ν ((h.T i z).levelRescale c₀ ν (zQ a ν))‖) atTop atTop)
    {x : Q.ι} (hx : x ∉ range eQ) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    Tendsto (fun ν ↦ e ((y ν).u (h.sourcePoint i z (.inr n) (cQ x ν + εQ x ν • w ν) ν))) atTop
      (𝓝 (e ((h.T i z).sphere n ∞))) := by
  have hε₀ : ∀ᶠ ν in atTop, (h.T i z).ε c₀ ν ≠ 0 :=
    ((h.T i z).prop c₀).eventually_pos.mono fun _ hε ↦ hε.ne'
  have hε : ∀ᶠ ν in atTop, (h.T i z).ε c₀ ν * (h.T i z).ε' c₀ ν ≠ 0 :=
    (h.T i z).eventually_ε_mul_ε'_ne_zero hε₀
  -- Read at `n`, the points of `Q` other than the centre of `n`, and then the points of `x`, are
  -- their differences with the centre of `n`, divided by the scales of `n`.
  have hδ (a : s) (ha : a ≠ a₀) :
      Tendsto (fun ν ↦ ‖((h.T i z).ε' n (id ν))⁻¹ • (zQ a (id ν) - zQ a₀ (id ν))‖) atTop atTop :=
    (hzQ a ha).congr' (hε.mono fun ν hν ↦ by
      simp only [(h.T i z).levelCoord_levelRescale_of_parent_eq_some hn hν, ha₀, id_eq])
  have hpb : Tendsto (fun ν ↦
      ‖(h.T i z).levelCoord n ν ((h.T i z).levelRescale c₀ ν (cQ x ν + εQ x ν • w ν))‖)
      atTop atTop :=
    (hQ.tendsto_norm_smul_center_add_smul_sub_apply hδ hx hw hw').congr' (hε.mono fun ν hν ↦ by
      simp only [(h.T i z).levelCoord_levelRescale_of_parent_eq_some hn hν, ha₀, id_eq])
  have hpa : Tendsto (fun ν ↦
      (h.T i z).levelCoord c₀ ν ((h.T i z).levelRescale c₀ ν (cQ x ν + εQ x ν • w ν)))
      atTop (𝓝 ((h.T i z).w n)) :=
    (h.T i z).tendsto_levelCoord_levelRescale_of_tendsto hε₀
      (hwQ ▸ hQ.tendsto_center_add_smul hx hw)
  have hlim := h.tendsto_sphere_of_parent_eq_some_T i z hn hpa hpb
  rw [← BubbleLevelTree.isAttached_iff.1 (h.isBubblingTree_T i z).isAttached hn] at hlim
  simpa only [u_sourcePoint,
    SmoothTwoForm.BubbleTreeLevels.sourceRescale_inr_of_parent_eq_some _ hn] using hlim

/-- **The maps at moving points of a constant level in the neck above a non-root level, in
`M`.** In the setting of `tendsto_comp_u_sourcePoint_inr_center_add_smul`, with `e` inducing, the
maps of `y ν` at the points named by `cQ x ν + εQ x ν • w ν` in the neck above `n` tend to the
value of the sphere of `n` at `∞`. -/
theorem tendsto_u_sourcePoint_inr_center_add_smul (he : IsInducing e) {i : Fin (B.k + 1)}
    {z : h.Z i} {n c₀ : (h.T i z).ι} (hn : (h.T i z).parent n = some c₀)
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) (hwQ : wQ = (h.T i z).w n) {a₀ : s}
    (ha₀ : zQ a₀ = (h.T i z).s' n)
    (hzQ : ∀ a ≠ a₀, Tendsto (fun ν ↦
      ‖(h.T i z).levelCoord n ν ((h.T i z).levelRescale c₀ ν (zQ a ν))‖) atTop atTop)
    {x : Q.ι} (hx : x ∉ range eQ) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    Tendsto (fun ν ↦ (y ν).u (h.sourcePoint i z (.inr n) (cQ x ν + εQ x ν • w ν) ν)) atTop
      (𝓝 ((h.T i z).sphere n ∞)) :=
  he.tendsto_nhds_iff.2
    (h.tendsto_comp_u_sourcePoint_inr_center_add_smul hn hQ hwQ ha₀ hzQ hx hw hw')

/-- **The maps at the points of a constant level in the neck above a non-root level converge
locally uniformly.** In the setting of `tendsto_comp_u_sourcePoint_inr_center_add_smul`, after
`e`, the maps `w ↦ (y ν).u (h.sourcePoint i z (.inr n) (cQ x ν + εQ x ν • w) ν)` converge to `e`
of the value of the sphere of `n` at `∞`, locally uniformly on the points that are not the places
of the children of `x`. -/
theorem tendstoLocallyUniformlyOn_u_sourcePoint_inr_center_add_smul {i : Fin (B.k + 1)}
    {z : h.Z i} {n c₀ : (h.T i z).ι} (hn : (h.T i z).parent n = some c₀)
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) (hwQ : wQ = (h.T i z).w n) {a₀ : s}
    (ha₀ : zQ a₀ = (h.T i z).s' n)
    (hzQ : ∀ a ≠ a₀, Tendsto (fun ν ↦
      ‖(h.T i z).levelCoord n ν ((h.T i z).levelRescale c₀ ν (zQ a ν))‖) atTop atTop)
    {x : Q.ι} (hx : x ∉ range eQ) :
    TendstoLocallyUniformlyOn
      (fun ν w ↦ e ((y ν).u (h.sourcePoint i z (.inr n) (cQ x ν + εQ x ν • w) ν)))
      (fun _ ↦ e ((h.T i z).sphere n ∞)) atTop {w' | ∀ b, Q.parent b = some x → Q.w b ≠ w'} :=
  tendstoLocallyUniformlyOn_const_of_forall_tendsto_comp fun _ hw' _ hw ↦
    h.tendsto_comp_u_sourcePoint_inr_center_add_smul hn hQ hwQ ha₀ hzQ hx
      (tendsto_nhds_of_tendsto_nhdsWithin hw) hw'

/-! ### The neck above the root -/

/-- **The maps at moving points of a constant level in the neck above the root.** Let `Q` be a
tree of rescaled differences along `id` of points `zQ a` of the plane of the level `i` of `B`
that tend to the place `T.w T.root` of the root of the tree `T = h.T i z`, which is the bubbling
point `z`, with centres `cQ` and scales `εQ`, where `zQ a₀` is the centre `T.s' T.root` of the
root and the readings at the root of the other points tend to infinity in norm. Let `x` be a
constant level of `Q` and `w ν → w'`, where `w'` is not the place of a child of `x`. Then after
`e`, the maps of `y ν` at the points named by `cQ x ν + εQ x ν • w ν` in the neck above the root,
which are their points on the level `i`, tend to `e` of the value of the root sphere at `∞`. -/
theorem tendsto_comp_u_sourcePoint_inr_root_center_add_smul {i : Fin (B.k + 1)} {z : h.Z i}
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ) (hwQ : wQ = (h.T i z).w (h.T i z).root) {a₀ : s}
    (ha₀ : zQ a₀ = (h.T i z).s' (h.T i z).root)
    (hzQ : ∀ a ≠ a₀, Tendsto (fun ν ↦ ‖(h.T i z).levelCoord (h.T i z).root ν (zQ a ν)‖) atTop
      atTop)
    {x : Q.ι} (hx : x ∉ range eQ) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    Tendsto (fun ν ↦ e ((y ν).u
      (h.sourcePoint i z (.inr (h.T i z).root) (cQ x ν + εQ x ν • w ν) ν))) atTop
      (𝓝 (e ((h.T i z).sphere (h.T i z).root ∞))) := by
  -- The root has the centres `0` and the scales `1` of the identity rescaling, so the reading at
  -- the root is the difference with the centre of the root, divided by its scale.
  have hcoord (ν : ℕ) (p : ℝ × ℝ) : (h.T i z).levelCoord (h.T i z).root ν p =
      ((h.T i z).ε' (h.T i z).root ν)⁻¹ • (p - (h.T i z).s' (h.T i z).root ν) := by
    simp only [SmoothTwoForm.BubbleTreeLevels.levelCoord_root, one_mul, one_smul, zero_add]
  have hδ (a : s) (ha : a ≠ a₀) : Tendsto (fun ν ↦
      ‖((h.T i z).ε' (h.T i z).root (id ν))⁻¹ • (zQ a (id ν) - zQ a₀ (id ν))‖) atTop atTop := by
    simpa only [hcoord, ha₀, id_eq] using hzQ a ha
  have hp := hQ.tendsto_center_add_smul hx hw
  simp only [hwQ, (h.T i z).w_root, id_eq] at hp
  have hp' := hQ.tendsto_norm_smul_center_add_smul_sub_apply hδ hx hw hw'
  simpa only [sourcePoint_inr_root] using
    h.tendsto_u_levelPoint_sphere_root i z hp (by simpa only [hcoord, ha₀, id_eq] using hp')

/-- **The maps at moving points of a constant level in the neck above the root, in `M`.** In the
setting of `tendsto_comp_u_sourcePoint_inr_root_center_add_smul`, with `e` inducing, the maps of
`y ν` at the points named by `cQ x ν + εQ x ν • w ν` in the neck above the root tend to the value
of the root sphere at `∞`. -/
theorem tendsto_u_sourcePoint_inr_root_center_add_smul (he : IsInducing e) {i : Fin (B.k + 1)}
    {z : h.Z i} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hwQ : wQ = (h.T i z).w (h.T i z).root) {a₀ : s}
    (ha₀ : zQ a₀ = (h.T i z).s' (h.T i z).root)
    (hzQ : ∀ a ≠ a₀, Tendsto (fun ν ↦ ‖(h.T i z).levelCoord (h.T i z).root ν (zQ a ν)‖) atTop
      atTop)
    {x : Q.ι} (hx : x ∉ range eQ) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    Tendsto (fun ν ↦ (y ν).u
      (h.sourcePoint i z (.inr (h.T i z).root) (cQ x ν + εQ x ν • w ν) ν)) atTop
      (𝓝 ((h.T i z).sphere (h.T i z).root ∞)) :=
  he.tendsto_nhds_iff.2
    (h.tendsto_comp_u_sourcePoint_inr_root_center_add_smul hQ hwQ ha₀ hzQ hx hw hw')

/-- **The maps at the points of a constant level in the neck above the root converge locally
uniformly.** In the setting of `tendsto_comp_u_sourcePoint_inr_root_center_add_smul`, after `e`,
the maps `w ↦ (y ν).u (h.sourcePoint i z (.inr T.root) (cQ x ν + εQ x ν • w) ν)` converge to `e`
of the value of the root sphere of `T = h.T i z` at `∞`, locally uniformly on the points that are
not the places of the children of `x`. -/
theorem tendstoLocallyUniformlyOn_u_sourcePoint_inr_root_center_add_smul {i : Fin (B.k + 1)}
    {z : h.Z i} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hwQ : wQ = (h.T i z).w (h.T i z).root) {a₀ : s}
    (ha₀ : zQ a₀ = (h.T i z).s' (h.T i z).root)
    (hzQ : ∀ a ≠ a₀, Tendsto (fun ν ↦ ‖(h.T i z).levelCoord (h.T i z).root ν (zQ a ν)‖) atTop
      atTop)
    {x : Q.ι} (hx : x ∉ range eQ) :
    TendstoLocallyUniformlyOn
      (fun ν w ↦ e ((y ν).u (h.sourcePoint i z (.inr (h.T i z).root) (cQ x ν + εQ x ν • w) ν)))
      (fun _ ↦ e ((h.T i z).sphere (h.T i z).root ∞)) atTop
      {w' | ∀ b, Q.parent b = some x → Q.w b ≠ w'} :=
  tendstoLocallyUniformlyOn_const_of_forall_tendsto_comp fun _ hw' _ hw ↦
    h.tendsto_comp_u_sourcePoint_inr_root_center_add_smul hQ hwQ ha₀ hzQ hx
      (tendsto_nhds_of_tendsto_nhdsWithin hw) hw'


/-! ### Ghost levels of the tree of `B` from a neck -/

section Ghost

variable {w₀ : ℝ × ℝ} {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {A : Option R.ι}
  {m : M} {ιQ : {x // x ∉ range eQ} → R.ι} {κ : Type*} {Y : κ → ℕ → ℝ × ℝ}

/-- **The maps at moving points of a ghost level from a neck converge to its sphere.** Let `Q` be
a tree of rescaled differences along `id` of points `zQ a`, with centres `cQ` and scales `εQ`, and
let `ιQ` map the constant levels of `Q` into the levels of a tree `R` with spheres `U`, with
constant value `m` (`BubbleLevelTree.IsConstLevelsMap`). Let the points, the base point `wQ` and
`m` come from the neck above a level `n` of the tree `T = h.T i z` as
`ChainLimit.isLevelSourceOfMem_of_mem_Z` records it: each point satisfies
`T.IsLevelOrNeckPoint Y id (.inr n)`, the centre `T.s' n` is one of them
(`T.HasNeckCentre (.inr n)`), and `T.IsLevelOrNeckValue (.inr n) wQ m`. Then for each constant
level `x` of `Q` and points `w ν → w'`, where `w'` is not the place of a child of `x`, after `e`,
the maps of `y ν` at the points named by `cQ x ν + εQ x ν • w ν` in the neck above `n` tend to
`e` of the sphere of `ιQ x` at `w'`, read in `ℂ` through `Complex.equivRealProdCLM`; this sphere
is constant, with value `m = T.sphere n ∞`. -/
theorem tendsto_comp_u_sourcePoint_inr_center_add_smul_sphere {i : Fin (B.k + 1)} {z : h.Z i}
    {n : (h.T i z).ι} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hR : R.IsConstLevelsMap U Q eQ A m ιQ)
    (hY : ∀ a, (h.T i z).IsLevelOrNeckPoint Y id (.inr n) (zQ a))
    (hc : (h.T i z).HasNeckCentre (.inr n) (range zQ))
    (hm : (h.T i z).IsLevelOrNeckValue (.inr n) wQ m) (x : {x // x ∉ range eQ})
    {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    Tendsto (fun ν ↦ e ((y ν).u (h.sourcePoint i z (.inr n) (cQ x ν + εQ x ν • w ν) ν))) atTop
      (𝓝 (e (U (ιQ x) (equivRealProdCLM.symm w')))) := by
  obtain ⟨hwQ, rfl⟩ := SmoothTwoForm.BubbleTreeSpheres.isLevelOrNeckValue_inr_iff.1 hm
  obtain ⟨a₀, ha₀, hzQ⟩ := (h.T i z).exists_eq_s'_forall_ne_of_isLevelOrNeckPoint_inr hQ hY hc
  rw [hR.sphere_eq x]
  rcases hn : (h.T i z).parent n with _ | c₀
  · -- The neck above the root: the points other than the centre are the `Y l` themselves.
    obtain rfl := ((h.T i z).parent_eq_none_iff n).1 hn
    refine h.tendsto_comp_u_sourcePoint_inr_root_center_add_smul hQ hwQ ha₀ (fun a ha ↦ ?_)
      x.property hw hw'
    obtain ⟨l, hl, hd⟩ := hzQ a ha
    simpa only [hl, hn, Option.elim_none, id_eq] using hd
  · -- The neck above a level with a parent `c₀`: the points other than the centre are the
    -- readings of the `Y l` at `c₀`, which the rescaling of `c₀` sends back to the `Y l`.
    refine h.tendsto_comp_u_sourcePoint_inr_center_add_smul hn hQ hwQ ha₀ (fun a ha ↦ ?_)
      x.property hw hw'
    obtain ⟨l, hl, hd⟩ := hzQ a ha
    have hε : ∀ᶠ ν in atTop, (h.T i z).ε c₀ ν * (h.T i z).ε' c₀ ν ≠ 0 :=
      (h.T i z).eventually_ε_mul_ε'_ne_zero
        (((h.T i z).prop c₀).eventually_pos.mono fun _ hε ↦ hε.ne')
    refine hd.congr' (hε.mono fun ν hν ↦ ?_)
    simp only [hl, hn, Option.elim_some, id_eq,
      SmoothTwoForm.BubbleTreeLevels.levelRescale_levelCoord _ hν]

/-- **The maps at moving points of a ghost level from a neck converge to its sphere, in `M`.** In
the setting of `tendsto_comp_u_sourcePoint_inr_center_add_smul_sphere`, with `e` inducing, the
maps of `y ν` at the points named by `cQ x ν + εQ x ν • w ν` in the neck above `n` tend to the
sphere of `ιQ x` at `w'`, read in `ℂ` through `Complex.equivRealProdCLM`. -/
theorem tendsto_u_sourcePoint_inr_center_add_smul_sphere (he : IsInducing e)
    {i : Fin (B.k + 1)} {z : h.Z i} {n : (h.T i z).ι} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hR : R.IsConstLevelsMap U Q eQ A m ιQ)
    (hY : ∀ a, (h.T i z).IsLevelOrNeckPoint Y id (.inr n) (zQ a))
    (hc : (h.T i z).HasNeckCentre (.inr n) (range zQ))
    (hm : (h.T i z).IsLevelOrNeckValue (.inr n) wQ m) (x : {x // x ∉ range eQ})
    {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    Tendsto (fun ν ↦ (y ν).u (h.sourcePoint i z (.inr n) (cQ x ν + εQ x ν • w ν) ν)) atTop
      (𝓝 (U (ιQ x) (equivRealProdCLM.symm w'))) :=
  he.tendsto_nhds_iff.2
    (h.tendsto_comp_u_sourcePoint_inr_center_add_smul_sphere hQ hR hY hc hm x hw hw')

/-- **The maps at the points of a ghost level from a neck converge to its sphere, locally
uniformly.** In the setting of `tendsto_comp_u_sourcePoint_inr_center_add_smul_sphere`, after
`e`, the maps `w ↦ (y ν).u (h.sourcePoint i z (.inr n) (cQ x ν + εQ x ν • w) ν)` converge to
`e` of the sphere of `ιQ x`, read on the plane through `Complex.equivRealProdCLM`, locally
uniformly on the points that are not the places of the children of `x`. -/
theorem tendstoLocallyUniformlyOn_u_sourcePoint_inr_center_add_smul_sphere {i : Fin (B.k + 1)}
    {z : h.Z i} {n : (h.T i z).ι} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hR : R.IsConstLevelsMap U Q eQ A m ιQ)
    (hY : ∀ a, (h.T i z).IsLevelOrNeckPoint Y id (.inr n) (zQ a))
    (hc : (h.T i z).HasNeckCentre (.inr n) (range zQ))
    (hm : (h.T i z).IsLevelOrNeckValue (.inr n) wQ m) (x : {x // x ∉ range eQ}) :
    TendstoLocallyUniformlyOn
      (fun ν w ↦ e ((y ν).u (h.sourcePoint i z (.inr n) (cQ x ν + εQ x ν • w) ν)))
      (fun w ↦ e (U (ιQ x) (equivRealProdCLM.symm w))) atTop
      {w' | ∀ b, Q.parent b = some x.val → Q.w b ≠ w'} := by
  simp only [hR.sphere_eq x]
  refine tendstoLocallyUniformlyOn_const_of_forall_tendsto_comp fun w' hw' w hw ↦ ?_
  simpa only [hR.sphere_eq x] using h.tendsto_comp_u_sourcePoint_inr_center_add_smul_sphere hQ hR
    hY hc hm x (w' := w') (tendsto_nhds_of_tendsto_nhdsWithin hw) hw'

end Ghost

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
