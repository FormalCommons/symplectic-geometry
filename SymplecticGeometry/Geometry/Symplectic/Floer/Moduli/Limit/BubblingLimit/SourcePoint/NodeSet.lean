/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.SourcePoint.Ne

/-!
# The points of constant levels at a source of a tree are eventually not nodes

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν`, let `z ∈ h.Z i` be a bubbling point of a level `i` of `B`, and let `s` be a source of the
tree `T = h.T i z`: a level `Sum.inl j`, or the neck `Sum.inr n` above a level `n`. Let `Q` be a
tree of rescaled differences along `id` (`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`)
with centres `cQ`, scales `εQ` and base point `wQ`, whose points come from `s` as
`ChainLimit.isLevelSourceOfMem_of_mem_Z` records it: they are readings at `s` of lifts `Y a` of the
points of attachment of the roots `a` attached at `z`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckPoint`), and they include every such reading
that is placed at `s` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.HasPlacedLifts`). On stable
trajectories with `ω` closed this holds for all the roots attached at `z`
(`Trajectory.SphereComponentLimits.IsLevelSourceOfMem.exists_forall_mem_of_isStable`).

This file shows that for a constant level `x` of `Q` and points `w ν → w'`, where `w'` is not the
place of a child of `x`, the points `ChainLimit.sourcePoint h i z s (cQ x ν + εQ x ν • w ν) ν` of
`y ν` are eventually not nodes of its domain.

A node on the cylinder of the level `i` is the point of attachment of a root
(`ChainLimit.eventually_levelPoint_notMem_nodeSet_of_tendsto`). The rescaled points tend to `z`
(`ChainLimit.tendsto_sourceRescale_of_tendsto`), so only the roots attached at `z` need care, and
each is kept away through its lift `Y a`. Read at `s`, the lift would meet the points of `x` along
a subsequence only if its readings tended there to `wQ`; at a level, the lift is then placed at
`s`, so its reading is a point of `Q`, which the points of `x` avoid
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_apply`).
In the neck above `n`, the readings at `n` of the points of `x` tend to infinity in norm
(`BubbleLevelTree.IsRescalingTree.tendsto_norm_smul_center_add_smul_sub_apply`, with the scales
of `n`, as in `SourcePoint/Neck.lean`), so such a lift is also placed at `s`, and the same
argument applies. This follows the proof of `ChainLimit.eventually_treePoint_notMem_nodeSet`,
which treats the points of the levels of the tree in place of those of its ghost levels.

## Main results

* `ChainLimit.tendsto_norm_levelCoord_sourceRescale_inr_center_add_smul`: in the neck above a level
  `n`, the readings at `n` of the rescaled points of a constant level tend to infinity in norm.
* `ChainLimit.eventually_sourcePoint_center_add_smul_notMem_nodeSet`: the points of a constant
  level, off the places of its children, are eventually not nodes.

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
  {w₁ : ℝ × ℝ} {α : Type*} {Q : BubbleLevelTree w₁} {zQ : α → ℕ → ℝ × ℝ} {wQ : ℝ × ℝ}
  {eQ : α ↪ Q.ι} {cQ : Q.ι → ℕ → ℝ × ℝ} {εQ : Q.ι → ℕ → ℝ} {κ : Type*}

variable (h : B.ChainLimit e E₀ y hL c)

/-- **In a neck, the readings of the points of a constant level diverge.** Let `Q` be a tree of
rescaled differences along `id`, with centres `cQ` and scales `εQ`, whose points satisfy
`T.IsLevelOrNeckPoint Y id (.inr n)` for the tree `T = h.T i z` and a level `n` of it, and have
among them the centre `T.s' n` (`T.HasNeckCentre (.inr n)`). For a constant level `x` of `Q` and
points `w ν → w'`, where `w'` is not the place of a child of `x`, the readings at `n` of the points
named by `cQ x ν + εQ x ν • w ν` in the neck above `n` tend to infinity in norm. -/
theorem tendsto_norm_levelCoord_sourceRescale_inr_center_add_smul {i : Fin (B.k + 1)}
    {z : h.Z i} {n : (h.T i z).ι} {Y : κ → ℕ → ℝ × ℝ} (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hY : ∀ a, (h.T i z).IsLevelOrNeckPoint Y id (.inr n) (zQ a))
    (hc : (h.T i z).HasNeckCentre (.inr n) (range zQ)) {x : Q.ι} (hx : x ∉ range eQ)
    {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    Tendsto (fun ν ↦ ‖(h.T i z).levelCoord n ν
      ((h.T i z).sourceRescale (.inr n) ν (cQ x ν + εQ x ν • w ν))‖) atTop atTop := by
  obtain ⟨a₀, ha₀, hzQ⟩ :=
    (h.T i z).exists_eq_s'_forall_ne_of_isLevelOrNeckPoint_inr hQ.injective hY hc
  rcases hn : (h.T i z).parent n with _ | c₀
  · -- The neck above the root: the reading at the root is the difference with its centre,
    -- divided by its scale.
    obtain rfl := ((h.T i z).parent_eq_none_iff n).1 hn
    have hcoord (ν : ℕ) (p : ℝ × ℝ) : (h.T i z).levelCoord (h.T i z).root ν p =
        ((h.T i z).ε' (h.T i z).root ν)⁻¹ • (p - (h.T i z).s' (h.T i z).root ν) := by
      simp only [SmoothTwoForm.BubbleTreeLevels.levelCoord_root, one_mul, one_smul, zero_add]
    have hδ (a : α) (ha : a ≠ a₀) : Tendsto (fun ν ↦
        ‖((h.T i z).ε' (h.T i z).root (id ν))⁻¹ • (zQ a (id ν) - zQ a₀ (id ν))‖) atTop atTop := by
      obtain ⟨l, hl, hd⟩ := hzQ a ha
      simpa only [hl, SmoothTwoForm.BubbleTreeLevels.sourceCoord_inr_root, hcoord, ha₀,
        id_eq] using hd
    simpa only [SmoothTwoForm.BubbleTreeLevels.sourceRescale_inr_root, hcoord, ha₀, id_eq] using
      hQ.tendsto_norm_smul_center_add_smul_sub_apply hδ hx hw hw'
  · -- The neck above a level with a parent `c₀`: read at `n`, a point rescaled at `c₀` is its
    -- difference with the centre of `n`, divided by the scale of `n`.
    have hε₀ : ∀ᶠ ν in atTop, (h.T i z).ε c₀ ν ≠ 0 :=
      (h.T i z).eventually_ε_ne_zero_of_isConvergentRoot c₀
    have hε : ∀ᶠ ν in atTop, (h.T i z).ε c₀ ν * (h.T i z).ε' c₀ ν ≠ 0 :=
      (h.T i z).eventually_ε_mul_ε'_ne_zero hε₀
    have hδ (a : α) (ha : a ≠ a₀) :
        Tendsto (fun ν ↦ ‖((h.T i z).ε' n (id ν))⁻¹ • (zQ a (id ν) - zQ a₀ (id ν))‖) atTop
          atTop := by
      obtain ⟨l, hl, hd⟩ := hzQ a ha
      refine hd.congr' ((hε.and ((h.T i z).eventually_sourceRescale_sourceCoord
        (h.T i z).eventually_ε_ne_zero_of_isConvergentRoot (.inr n))).mono fun ν hν ↦ ?_)
      simp only [id_eq, ha₀]
      rw [← (h.T i z).levelCoord_levelRescale_of_parent_eq_some hn hν.1]
      simp only [hl, ← SmoothTwoForm.BubbleTreeLevels.sourceRescale_inr_of_parent_eq_some _ hn,
        hν.2]
    refine (hQ.tendsto_norm_smul_center_add_smul_sub_apply hδ hx hw hw').congr'
      (hε.mono fun ν hν ↦ ?_)
    simp only [SmoothTwoForm.BubbleTreeLevels.sourceRescale_inr_of_parent_eq_some _ hn,
      (h.T i z).levelCoord_levelRescale_of_parent_eq_some hn hν, ha₀, id_eq]

/-- **The points of a ghost level from a source of a bubbling point's tree are eventually not
nodes.** Let the shifts of the levels drift apart on each cylinder, let `z` be a bubbling point of
the level `i` of `B`, and let `Y a` be lifts to the plane, tending to `z`, of the shifted points of
attachment of the root components `a` attached at `z` on the level `i`
(`TrajectoryDomain.IsAttachmentLift`). Let `s` be a source of the tree `T = h.T i z`, and `Q` a
tree of rescaled differences along `id`, with centres `cQ` and scales `εQ`, whose points are
readings of the `Y a` at `s` (`T.IsLevelOrNeckPoint Y id s`) and include every reading of a `Y a`
placed at `s` (`T.HasPlacedLifts Y (fun _ ↦ True) id s`), with base point `wQ = T.w n` when `s` is
the neck above `n`. Then for each constant level `x` of `Q` and points `w ν → w'`, where `w'` is not
the place `Q.w b` of a child `b` of `x`, the point `h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν`
is eventually not a node of the domain of `y ν`.

On stable trajectories with `ω` closed, the trees behind the ghost levels of `B.tree q` that come
from `s` satisfy these hypotheses:
`Trajectory.SphereComponentLimits.IsLevelSourceOfMem.exists_forall_mem_of_isStable`, applied to the
field `ChainLimit.isLevelSourceOfMem_of_mem_Z`, gives such lifts and such trees, and
`SmoothTwoForm.BubbleTreeSpheres.IsLevelOrNeckValue` gives `wQ = T.w n` for a neck. -/
theorem eventually_sourcePoint_center_add_smul_notMem_nodeSet
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i : Fin (B.k + 1)} {z : h.Z i} {s : (h.T i z).ι ⊕ (h.T i z).ι}
    {Y : rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ i z.val → ℕ → ℝ × ℝ}
    (hY : ∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain)
      (fun ν ↦ h.spheres.f ν a.val) (fun ν ↦ c (h.lev i).1 (h.lev i).2 ν) z.val (Y a))
    (hQ : Q.IsRescalingTree zQ wQ id eQ cQ εQ)
    (hzQ : ∀ b, (h.T i z).IsLevelOrNeckPoint Y id s (zQ b))
    (hYQ : (h.T i z).HasPlacedLifts Y (fun _ ↦ True) id s (range zQ))
    (hwQ : ∀ n, s = .inr n → wQ = (h.T i z).w n) {x : Q.ι} (hx : x ∉ range eQ)
    {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, Q.parent b = some x → Q.w b ≠ w') :
    ∀ᶠ ν in atTop, (h.sourcePoint i z s (cQ x ν + εQ x ν • w ν) ν :
      GluedCurve (y ν).domain.data) ∉ nodeSet (y ν).domain.data := by
  have hp : Tendsto (fun ν ↦ cQ x ν + εQ x ν • w ν) atTop (𝓝 wQ) :=
    hQ.tendsto_center_add_smul hx hw
  have hq₀ : s = .inr (h.T i z).root → wQ = z.val := fun hs ↦ by
    rw [hwQ _ hs, (h.T i z).w_root]
  simp only [sourcePoint_def]
  refine h.eventually_levelPoint_notMem_nodeSet_of_tendsto hc
    (h.tendsto_sourceRescale_of_tendsto hp hq₀) fun a ha hai hst ↦ ?_
  -- A root attached at `z` has its lift `Y a`; read at `s`, the lift avoids the points of `x`.
  have ha' : a ∈ rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ i z.val :=
    mem_rootComponentsAt.2 ⟨ha, hai, congrArg Prod.fst hst, congrArg Prod.snd hst⟩
  set l : rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ i z.val := ⟨a, ha'⟩
  have hε := (h.T i z).eventually_ε_ne_zero_of_isConvergentRoot
  suffices hr : ∀ᶠ ν in atTop, (h.T i z).sourceCoord s ν (Y l ν) ≠ cQ x ν + εQ x ν • w ν by
    refine ⟨Y l, hY l, ?_⟩
    filter_upwards [hr, (h.T i z).eventually_sourceCoord_sourceRescale hε s] with ν hν hinv heq
    exact hν (heq ▸ hinv _)
  by_contra hfr
  obtain ⟨ψ, hψ, hψeq⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hfr).mono fun _ h ↦ not_not.1 h)
  have hrψ : Tendsto (fun ν ↦ (h.T i z).sourceCoord s (ψ ν) (Y l (ψ ν))) atTop (𝓝 wQ) :=
    (hp.comp hψ.tendsto_atTop).congr fun ν ↦ (hψeq ν).symm
  -- The reading of the lift at `s` is placed there, so it is a point of `Q`.
  have hmem : (fun ν ↦ (h.T i z).sourceCoord s ν (Y l ν)) ∈ range zQ := by
    rcases s with j | n
    · obtain ⟨b₀⟩ := hQ.nonempty
      simpa only [SmoothTwoForm.BubbleTreeLevels.sourceCoord_inl] using
        SmoothTwoForm.BubbleTreeLevels.hasPlacedLifts_inl_iff.1 hYQ l trivial ψ hψ (zQ b₀)
          ⟨b₀, rfl⟩ wQ ((hQ.tendsto_apply b₀).comp hψ.tendsto_atTop)
          (by simpa only [SmoothTwoForm.BubbleTreeLevels.sourceCoord_inl, id_eq] using hrψ)
    · refine (SmoothTwoForm.BubbleTreeLevels.hasPlacedLifts_inr_iff.1 hYQ).2 l trivial ψ hψ
        (by simpa only [hwQ n rfl, id_eq] using hrψ) ?_
      -- Read at `n`, the lift along `ψ` is a point of `x`, whose readings at `n` diverge.
      refine ((h.tendsto_norm_levelCoord_sourceRescale_inr_center_add_smul hQ hzQ
        hYQ.hasNeckCentre hx hw hw').comp hψ.tendsto_atTop).congr'
        ((hψ.tendsto_atTop.eventually ((h.T i z).eventually_sourceRescale_sourceCoord hε
          (.inr n))).mono fun ν hν ↦ ?_)
      simp only [Function.comp_apply, id_eq, ← hψeq ν, hν]
  obtain ⟨b, hb⟩ := hmem
  obtain ⟨ν, hν⟩ := (hψ.tendsto_atTop.eventually
    (hQ.eventually_center_add_smul_ne_apply hx hw hw' b)).exists
  exact hν (by simpa only [id_eq, hb] using (hψeq ν).symm)

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
