/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Punctures
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Segment
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Restrict
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The gluing parameters of the segment of a trajectory domain

Let `D` be a trajectory domain, with real parameters `a` at its breaks and complex parameters `t`
at its nodes, and gluing parameters `D.glueParam a t` (`Glue/Param.lean`). For punctures
`k < k'` of `D`, the segment `D.segment k k' hk` (`Trajectory/Segment.lean`) is the restriction of
`D` to the components attached to the cylinders `i` with `k ≤ i < k'`. This file reads the data
of the gluing of the segment from those of `D`, as the smoothing of a restriction
(`Smooth/Plumbing/Restrict.lean`, `Smooth/Plumbing/Smoothing/Restrict.lean`) takes them.

**The breaks.** A node of `D` whose two components are attached to cylinders of different indices
joins two consecutive cylinders, so it is a break
(`TrajectoryDomain.exists_breakNode_eq_of_attachedIndex_ne`), and a branch from the cylinder `l`
to the cylinder `l + 1` is the branch of the break `l`
(`TrajectoryDomain.eq_breakBranch_of_src_tgt`). Since the cylinder `j` of the segment is the
cylinder `k + j` of `D` (`TrajectoryDomain.cylinders_segment`), the break `j` of the segment is
the break `k + j` of `D` (`TrajectoryDomain.val_breakNode_segment`).

**The parameters.** The segment gets the parameter `a (k + j)` at its break `j`
(`TrajectoryDomain.segmentParam`) and `t f` at its node `f`. Its gluing parameters are then those
of `D` at the same nodes (`TrajectoryDomain.glueParam_segment`).

**A union of classes.** When the punctures `k` and `k'` survive the gluing
(`TrajectoryDomain.PunctureSurvives`), every node with nonzero gluing parameter has both ends in
the segment or both outside it: a node with one end in and one out is a break at an end of the
segment, whose parameter vanishes
(`TrajectoryDomain.fst_mem_segmentSet_iff_of_glueParam_ne_zero`). This is the hypothesis of
`TreeCurve.smoothingRestrictIso` on the set of components.

**The necks.** The marks of the segment sit at special points of `D`: the mark `x⁻` at the point
`0` of the cylinder `k` and the mark `x⁺` at the point `∞` of the cylinder `k' - 1`. So radii that
fit the necks of `D` give radii for the segment (`TrajectoryDomain.exists_neckDiscs_segment`),
through `TreeCurve.exists_neckDiscs_restrict`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentParam`: the parameters of the breaks of the
  segment.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.exists_breakNode_eq_of_attachedIndex_ne`: a node
  between components attached to different cylinders is a break.
* `SymplecticGeometry.Floer.TrajectoryDomain.val_breakNode_segment`: the break `j` of the segment
  is the break `k + j` of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueParam_segment`: the gluing parameters of the
  segment are those of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.fst_mem_segmentSet_iff_of_glueParam_ne_zero`: between
  surviving punctures, the segment is a union of classes of the nodes with nonzero parameter.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_neckDiscs_segment`: radii that fit the necks
  of `D` give radii that fit the necks of the segment.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain}

/-! ### The breaks -/

/-- **The branch from a cylinder to the next is that of the break.** A branch of the dual tree
from the cylinder `l` to the cylinder `l + 1` is the branch of the break `l`. -/
theorem eq_breakBranch_of_src_tgt {l : Fin D.length} {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e = D.cylinders l.castSucc)
    (ht : (serreGraph D.data).tgt e = D.cylinders l.succ) : e = D.breakBranch l := by
  have hne : (serreGraph D.data).src e ≠ (serreGraph D.data).tgt e := by
    rw [hs, ht]
    exact D.cylinders_injective.ne Fin.castSucc_lt_succ.ne
  have hc := SerreGraph.crosses_src_tgt hne
  rw [hs, ht] at hc
  obtain ⟨l', h1, h2, hl'⟩ := (D.crosses_cylinders_iff (Fin.castSucc_le_succ l)).1 hc
  obtain rfl : l' = l := by
    rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc] at h1
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h2
    exact Fin.ext (by lia)
  exact hl'.symm

/-- **A node between components attached to different cylinders is a break.** If the components
of a node `f` are attached to cylinders of different indices, then `f` is the node of a break `l`
and its components are the cylinders `l` and `l + 1`, in some order. -/
theorem exists_breakNode_eq_of_attachedIndex_ne {f : D.Flag}
    (hf : D.attachedIndex (D.data.fst f) ≠ D.attachedIndex (D.data.snd f)) :
    ∃ l, D.breakNode l = f ∧
      (D.data.fst f = D.cylinders l.castSucc ∧ D.data.snd f = D.cylinders l.succ ∨
        D.data.fst f = D.cylinders l.succ ∧ D.data.snd f = D.cylinders l.castSucc) := by
  have hs : (serreGraph D.data).src (f, false) = D.data.fst f := serreGraph_src_false f
  have ht : (serreGraph D.data).tgt (f, false) = D.data.snd f := serreGraph_tgt_false f
  have heq {v w : D.V} (h : D.attachedCylinder v = D.attachedCylinder w) :
      D.attachedIndex v = D.attachedIndex w := by
    rw [attachedIndex_eq_iff, cylinders_attachedIndex, h]
  -- Both components are cylinders: otherwise they are attached to the same cylinder.
  have hfst : D.data.fst f ∈ range D.cylinders := by
    by_contra h
    exact hf (heq (by rw [← hs, ← ht, D.attachedCylinder_tgt (by rwa [hs])])).symm
  have hsnd : D.data.snd f ∈ range D.cylinders := by
    by_contra h
    refine hf (heq ?_).symm
    rw [← hs, ← ht, D.attachedCylinder_tgt_of_src_mem_range (by rwa [hs]) (by rwa [ht]),
      D.attachedCylinder_eq_self_iff.2 (by rwa [hs])]
  obtain ⟨i, hi⟩ := hfst
  obtain ⟨i', hi'⟩ := hsnd
  have hii' : i ≠ i' := by
    rintro rfl
    exact hf (by rw [← hi, ← hi'])
  -- The two cylinders are adjacent in the dual tree, so their indices differ by one.
  have hd := SerreGraph.dist_src_tgt_of_ne (Γ := serreGraph D.data) (e := (f, false))
    (by rw [hs, ht, ← hi, ← hi']; exact D.cylinders_injective.ne hii')
  rw [hs, ht, ← hi, ← hi'] at hd
  rcases lt_or_gt_of_ne hii' with hlt | hlt
  · rw [D.dist_cylinders_of_le hlt.le] at hd
    have hl : (i : ℕ) < D.length := by have := i'.isLt; lia
    refine ⟨⟨i, hl⟩, ?_, .inl ⟨?_, ?_⟩⟩
    · rw [breakNode_def, ← eq_breakBranch_of_src_tgt (e := (f, false))]
      · rw [hs, ← hi]; rfl
      · rw [ht, ← hi']; congr 1; ext; simp only [Fin.val_succ]; lia
    · rw [← hi]; rfl
    · rw [← hi']; congr 1; ext; simp only [Fin.val_succ]; lia
  · rw [(serreGraph D.data).dist_comm, D.dist_cylinders_of_le hlt.le] at hd
    have hl : (i' : ℕ) < D.length := by have := i.isLt; lia
    have hs' : (serreGraph D.data).src (f, true) = D.data.snd f := serreGraph_src_true f
    have ht' : (serreGraph D.data).tgt (f, true) = D.data.fst f := serreGraph_tgt_true f
    refine ⟨⟨i', hl⟩, ?_, .inr ⟨?_, ?_⟩⟩
    · rw [breakNode_def, ← eq_breakBranch_of_src_tgt (e := (f, true))]
      · rw [hs', ← hi']; rfl
      · rw [ht', ← hi]; congr 1; ext; simp only [Fin.val_succ]; lia
    · rw [← hi]; congr 1; ext; simp only [Fin.val_succ]; lia
    · rw [← hi']; rfl

/-! ### The breaks of the segment -/

variable {k k' : Fin (D.length + 2)}

/-- The break `j` of the segment between `k` and `k'` has index `k + j < D.length`. -/
theorem val_add_lt_length_of_lt_length_segment (hk : k < k') {j : ℕ}
    (hj : j < (D.segment k k' hk).length) : (k : ℕ) + j < D.length := by
  have := k'.isLt
  rw [length_segment] at hj
  lia

/-- **The breaks of the segment.** The node of the break `j` of the segment between `k` and `k'`
is, in `D`, the node of the break `k + j`. -/
@[simp]
theorem val_breakNode_segment (hk : k < k') (j : Fin (D.segment k k' hk).length) :
    ((D.segment k k' hk).breakNode j).val =
      D.breakNode ⟨k + j, D.val_add_lt_length_of_lt_length_segment hk j.isLt⟩ := by
  -- The branch of the break `j` of the segment, read in `D` (`serreGraphRestrictHom`); the
  -- Serre graph of the segment is that of the restriction (`toTreeCurve_segment`, by `rfl`).
  set e := (serreGraphRestrictHom D.data (D.segmentSet k k')).mapE
    ((D.segment k k' hk).breakBranch j) with he
  have hs : (serreGraph D.data).src e =
      D.cylinders (⟨k + j, D.val_add_lt_length_of_lt_length_segment hk j.isLt⟩ : Fin _).castSucc :=
    ((serreGraphRestrictHom D.data _).map_src _).trans <|
      (serreGraphRestrictHom_mapV _ _ _).trans <|
      (congrArg Subtype.val ((D.segment k k' hk).src_breakBranch j)).trans
        (cylinders_segment hk _)
  have ht : (serreGraph D.data).tgt e =
      D.cylinders (⟨k + j, D.val_add_lt_length_of_lt_length_segment hk j.isLt⟩ : Fin _).succ := by
    refine ((serreGraphRestrictHom D.data _).map_tgt (e := _)).trans <|
      (serreGraphRestrictHom_mapV _ _ _).trans <|
      (congrArg Subtype.val ((D.segment k k' hk).tgt_breakBranch j)).trans
        ((cylinders_segment hk _).trans (congrArg D.cylinders (Fin.ext ?_)))
    simp only [Fin.val_succ]
    lia
  rw [breakNode_def, breakNode_def, ← eq_breakBranch_of_src_tgt hs ht, he]
  exact congrArg Prod.fst (serreGraphRestrictHom_mapE _ _ _).symm

/-- A node of the segment between `k` and `k'` is the node of a break of the segment exactly when
it is, in `D`, the node of a break of `D`. -/
theorem mem_range_breakNode_segment_iff (hk : k < k') {f : (D.segment k k' hk).Flag} :
    f ∈ range (D.segment k k' hk).breakNode ↔ f.val ∈ range D.breakNode := by
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨_, (val_breakNode_segment hk j).symm.trans (congrArg _ hj)⟩, ?_⟩
  rintro ⟨l, hl⟩
  have hS (c : Bool) : (flagPoint D.data (f.val, c)).1 ∈ D.segmentSet k k' :=
    forall_fst_flagPoint_mem_iff.2 f.property c
  -- The ends of the break `l` are the cylinders `l` and `l + 1`, both in the segment.
  have h1 := hS (D.breakBranch l).2
  have h2 := hS (!(D.breakBranch l).2)
  rw [← hl, breakNode_def, ← serreGraph_src, src_breakBranch, cylinders_mem_segmentSet_iff,
    Fin.val_castSucc] at h1
  rw [← hl, breakNode_def, ← serreGraph_tgt, tgt_breakBranch, cylinders_mem_segmentSet_iff,
    Fin.val_succ] at h2
  have hj : (l : ℕ) - k < (D.segment k k' hk).length := by
    rw [length_segment]
    lia
  refine ⟨⟨l - k, hj⟩, Subtype.ext ?_⟩
  rw [val_breakNode_segment, ← hl]
  congr 1
  ext
  simp only
  lia

/-! ### The parameters of the segment -/

variable (D k k') in
/-- **The parameters of the breaks of the segment.** The segment between `k` and `k'` gets, at its
break `j`, the parameter `a (k + j)` of the break `k + j` of `D`. -/
def segmentParam (hk : k < k') (a : Fin D.length → ℝ) : Fin (D.segment k k' hk).length → ℝ :=
  fun j ↦ a ⟨k + j, D.val_add_lt_length_of_lt_length_segment hk j.isLt⟩

/-- The parameter of the break `j` of the segment is that of the break `k + j` of `D`. -/
@[simp]
theorem segmentParam_apply (hk : k < k') (a : Fin D.length → ℝ)
    (j : Fin (D.segment k k' hk).length) :
    D.segmentParam k k' hk a j = a ⟨k + j, D.val_add_lt_length_of_lt_length_segment hk j.isLt⟩ :=
  (rfl)

/-- The parameters of the breaks of the segment are nonnegative when those of `D` are. -/
theorem segmentParam_nonneg (hk : k < k') {a : Fin D.length → ℝ} (ha : 0 ≤ a) :
    0 ≤ D.segmentParam k k' hk a := fun _ ↦ ha _

/-- **The gluing parameters of the segment.** At the parameters `segmentParam` of its breaks and
the parameters `t` of `D` at its nodes, the gluing parameters of the segment are those of `D` at
the same nodes. -/
theorem glueParam_segment (hk : k < k') (a : Fin D.length → ℝ) (t : D.Flag → ℂ) :
    (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) =
      D.glueParam a t ∘ Subtype.val := by
  funext f
  by_cases hf : f ∈ range (D.segment k k' hk).breakNode
  · obtain ⟨j, rfl⟩ := hf
    rw [glueParam_breakNode, segmentParam_apply]
    exact ((congrArg _ (val_breakNode_segment hk j)).trans (D.glueParam_breakNode a t _)).symm
  · rw [glueParam_of_notMem_range _ _ _ hf]
    exact (D.glueParam_of_notMem_range a t (mt (mem_range_breakNode_segment_iff hk).2 hf)).symm

/-! ### The segment is a union of classes -/

/-- **The segment between surviving punctures is a union of classes.** If the punctures `k` and
`k'` survive the gluing at the break parameters `a`, every node `f` with nonzero gluing parameter
has both ends in the segment between `k` and `k'` or both outside it. A node with one end in the
segment and one outside is a break `l` with `l + 1 = k` or `l + 1 = k'`, at which `a l = 0`. -/
theorem fst_mem_segmentSet_iff_of_glueParam_ne_zero {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
    (hks : PunctureSurvives a k) (hks' : PunctureSurvives a k') {f : D.Flag}
    (hf : D.glueParam a t f ≠ 0) :
    D.data.fst f ∈ D.segmentSet k k' ↔ D.data.snd f ∈ D.segmentSet k k' := by
  by_contra hne
  obtain ⟨l, rfl, hl⟩ := exists_breakNode_eq_of_attachedIndex_ne (f := f) fun h ↦
    hne (by rw [mem_segmentSet_iff, mem_segmentSet_iff, h])
  -- The break `l` crosses an end of the segment.
  have hend : l.castSucc.succ = k ∨ l.castSucc.succ = k' := by
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · rw [h1, h2, cylinders_mem_segmentSet_iff, cylinders_mem_segmentSet_iff] at hne
      simp only [Fin.val_castSucc, Fin.val_succ] at hne
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      lia
  have hl0 : a l = 0 :=
    hend.elim ((punctureSurvives_def _).1 hks l) ((punctureSurvives_def _).1 hks' l)
  rw [glueParam_breakNode, hl0, Real.zero_rpow (by positivity), Complex.ofReal_zero] at hf
  exact hf rfl

/-! ### The necks of the segment -/

/-- **The marks of the segment sit at special points of `D`.** The mark `x⁻` of the segment is the
point `0` of the cylinder `k` and the mark `x⁺` the point `∞` of the cylinder `k' - 1`, both
special points of `D`. -/
theorem exists_segmentIncl_marking_point_eq_specialPoint (hk : k < k') (l : Fin 2) :
    ∃ q, D.segmentIncl k k' hk ((D.segment k k' hk).marking.point l) =
      D.marking.specialPoint q := by
  fin_cases l
  · have h0 := D.zero_mem_specialPoints_cylinders (k.castPred (Fin.ne_last_of_lt hk))
    rw [Marking.specialPoints_eq_preimage_range] at h0
    obtain ⟨q, hq⟩ := h0
    exact ⟨q, (segmentIncl_marking_point_zero hk).trans hq.symm⟩
  · have h1 := D.infty_mem_specialPoints_cylinders (k'.pred (Fin.ne_zero_of_lt hk))
    rw [Marking.specialPoints_eq_preimage_range] at h1
    obtain ⟨q, hq⟩ := h1
    exact ⟨q, (segmentIncl_marking_point_one hk).trans hq.symm⟩

/-- **Radii for the necks of the segment.** If some radii fit the necks of `D` at the gluing
parameters of `a` and `t`, in the coordinates centred at the flag points, then some radii fit the
necks of the segment between `k` and `k'` at its gluing parameters, of the parameters
`segmentParam` of its breaks and `t` at its nodes. -/
theorem exists_neckDiscs_segment (hk : k < k') {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
    (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) :
    ∃ r, (D.segment k k' hk).NeckDiscs (D.segment k k' hk).centeredCoord
      (D.segment k k' hk).specialVector
      ((D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val)) r := by
  have hne : (D.segmentSet k k').Nonempty := ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩
  have hS := D.isConvex_segmentSet hk
  have hr := TreeCurve.exists_neckDiscs_restrict (hS := hS) (hne := hne)
    (m := D.segmentMarking hk) (y' := (D.segment k k' hk).specialVector) h
    (TreeCurve.specialVector_restrict_inl _ hS hne _) fun l ↦ by
      obtain ⟨q, hq⟩ := exists_segmentIncl_marking_point_eq_specialPoint hk l
      rw [segmentIncl_def] at hq
      exact ⟨q, hq, TreeCurve.specialVector_restrict_inr_of_restrictIncl_eq _ hS hne _ hq⟩
  rw [← TreeCurve.centeredCoord_restrict, ← glueParam_segment hk] at hr
  -- The tree of the segment is the restriction of `D` (`toTreeCurve_segment`, which holds by
  -- `rfl`); the parameters are typed by its nodes, so no rewrite along it is type-correct.
  exact hr

end TrajectoryDomain

end SymplecticGeometry.Floer

end
