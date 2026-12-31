/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Punctures
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Segment
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Restrict

/-!
# The gluing parameters of the segment of a trajectory domain

Let `D` be a trajectory domain, with real parameters `a` at its breaks and complex parameters `t`
at its nodes, and gluing parameters `D.glueParam a t` (`Glue/Param.lean`). For punctures
`k < k'` of `D`, the segment `D.segment k k' hk` (`Trajectory/Segment.lean`) is the restriction of
`D` to the components attached to the cylinders `i` with `k ≤ i < k'`. This file reads the data
of the gluing of the segment from those of `D`, as the smoothing of a restriction
(`Smooth/Plumbing/Restrict.lean`, `Smooth/Plumbing/Smoothing/Restrict.lean`) takes them.

**The parameters.** The break `j` of the segment is the break `k + j` of `D`
(`TrajectoryDomain.val_breakNode_segment`, in `Trajectory/Segment.lean`). So the segment gets
the parameter `a (k + j)` at its break `j` (`TrajectoryDomain.segmentParam`) and `t f` at its
node `f`. Its gluing parameters are then those of `D` at the same nodes
(`TrajectoryDomain.glueParam_segment`), and so are its centred coordinates
(`TrajectoryDomain.centeredCoord_segment`). A point of the segment whose image lies off the
square-root cores of the necks of `D` lies off those of the segment
(`TrajectoryDomain.mem_offSqrtCores_segment`).

**A union of classes.** When the punctures `k` and `k'` survive the gluing
(`TrajectoryDomain.PunctureSurvives`), every node with nonzero gluing parameter has both ends in
the segment or both outside it (`TrajectoryDomain.fst_mem_segmentSet_iff_of_glueParam_ne_zero`).
This is the hypothesis of `TreeCurve.smoothingRestrictIso` on the set of components. A node with
one end in and one out joins components attached to cylinders of different indices, so it is a
break (`TrajectoryDomain.exists_breakNode_eq_of_attachedIndex_ne`, in `Trajectory/Basic.lean`),
at an end of the segment, whose parameter vanishes.

**The necks.** The marks of the segment sit at special points of `D`
(`TrajectoryDomain.exists_segmentIncl_marking_point_eq_specialPoint`, in
`Trajectory/Segment.lean`). So radii that fit the necks of `D` give radii for the segment
(`TrajectoryDomain.exists_neckDiscs_segment`), through `TreeCurve.exists_neckDiscs_restrict`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentParam`: the parameters of the breaks of the
  segment.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.glueParam_segment`: the gluing parameters of the
  segment are those of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.centeredCoord_segment`: the centred coordinates of
  the segment are those of `D`.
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

variable {D : TrajectoryDomain} {k k' : Fin (D.length + 2)}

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
  rw [show D.segmentParam k k' hk a = a ∘ fun j : Fin (D.segment k k' hk).length ↦
      ⟨k + j, D.val_add_lt_length_of_lt_length_segment hk j.isLt⟩ from
    funext (segmentParam_apply hk a)]
  exact D.glueParam_comp Subtype.val _ (fun j ↦ (val_breakNode_segment hk j).symm)
    (fun _ hf ↦ mt (mem_range_breakNode_segment_iff hk).2 hf) a t

/-- **The centred coordinates of the segment** are those of `D`, at the same branches. -/
theorem centeredCoord_segment (hk : k < k') (e : (serreGraph (D.segment k k' hk).data).E) :
    (D.segment k k' hk).centeredCoord e =
      D.centeredCoord ((serreGraphRestrictHom D.data (D.segmentSet k k')).mapE e) :=
  -- The tree of the segment is the restriction of `D` by definition (`toTreeCurve_segment`).
  congrFun (D.toTreeCurve.centeredCoord_restrict (D.isConvex_segmentSet hk)
    ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩ _) e

/-- **The points off the square-root cores of the segment.** A point of the segment which, read in
`D`, lies off the square-root cores of the necks of `D`, at the gluing parameters of `a` and `t` in
the coordinates centred at the flag points, lies off the square-root cores of the segment at its
gluing parameters, of the parameters `segmentParam` of its breaks and `t` at its nodes. -/
theorem mem_offSqrtCores_segment (hk : k < k') {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
    {p : Σ _ : (D.segment k k' hk).V, OnePoint ℂ}
    (hp : (⟨p.1.val, p.2⟩ : Σ _ : D.V, OnePoint ℂ) ∈
      D.offSqrtCores D.centeredCoord (D.glueParam a t)) :
    p ∈ (D.segment k k' hk).offSqrtCores (D.segment k k' hk).centeredCoord
      ((D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val)) := by
  rw [TreeCurve.mem_offSqrtCores_iff] at hp ⊢
  intro e he hu
  have hτ := congrFun (glueParam_segment hk a t) e.1
  rw [hτ] at he ⊢
  rw [centeredCoord_segment hk e]
  have hf : ((serreGraphRestrictHom D.data (D.segmentSet k k')).mapE e).1 = e.1.val :=
    congrArg Prod.fst (serreGraphRestrictHom_mapE _ _ e)
  have hp' := hp ((serreGraphRestrictHom _ _).mapE e)
  rw [hf] at hp'
  refine hp' he ?_
  have := congrArg Sigma.fst (D.toTreeCurve.restrictIncl_specialPoint_restrict_inl
    (D.isConvex_segmentSet hk) ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩
    (D.segmentMarking hk) e)
  rw [TreeCurve.fst_restrictIncl] at this
  rw [← this]
  exact congrArg Subtype.val hu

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
  obtain ⟨l, rfl, hl⟩ := D.exists_breakNode_eq_of_attachedIndex_ne (f := f) fun h ↦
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

/-- The homogeneous coordinates of the flag point of a branch of the segment are those of the
flag point of its branch of `D`. -/
theorem specialVector_segment_inl (hk : k < k') (e : (D.segment k k' hk).Flag × Bool) :
    (D.segment k k' hk).specialVector (.inl e) =
      D.specialVector (.inl ((serreGraphRestrictHom D.data (D.segmentSet k k')).mapE e)) :=
  TreeCurve.specialVector_restrict_inl _ (D.isConvex_segmentSet hk)
    ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩ (D.segmentMarking hk) e

/-- Each mark of the segment sits at a special point `q` of `D`, and its homogeneous coordinates
are those of `q`. -/
theorem exists_restrictIncl_segmentMarking_point_eq_specialPoint (hk : k < k') (l : Fin 2) :
    ∃ q, D.restrictIncl (D.segmentSet k k') ((D.segmentMarking hk).point l) =
        D.marking.specialPoint q ∧
      (D.segment k k' hk).specialVector (.inr l) = D.specialVector q := by
  obtain ⟨q, hq⟩ := exists_segmentIncl_marking_point_eq_specialPoint hk l
  rw [segmentIncl_def] at hq
  exact ⟨q, hq, TreeCurve.specialVector_restrict_inr_of_restrictIncl_eq _
    (D.isConvex_segmentSet hk) ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩ _ hq⟩

/-- **Radii for the necks of the segment.** If some radii fit the necks of `D` at the gluing
parameters of `a` and `t`, in the coordinates centred at the flag points, then some radii fit the
necks of the segment between `k` and `k'` at its gluing parameters, of the parameters
`segmentParam` of its breaks and `t` at its nodes. -/
theorem exists_neckDiscs_segment (hk : k < k') {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
    (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) :
    ∃ r, (D.segment k k' hk).NeckDiscs (D.segment k k' hk).centeredCoord
      (D.segment k k' hk).specialVector
      ((D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val)) r := by
  have hr := TreeCurve.exists_neckDiscs_restrict (hS := D.isConvex_segmentSet hk)
    (hne := ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩) h (specialVector_segment_inl hk)
    (exists_restrictIncl_segmentMarking_point_eq_specialPoint hk)
  rw [← TreeCurve.centeredCoord_restrict, ← glueParam_segment hk] at hr
  -- The tree of the segment is the restriction of `D` (`toTreeCurve_segment`, which holds by
  -- `rfl`); the parameters are typed by its nodes, so no rewrite along it is type-correct.
  exact hr

end TrajectoryDomain

end SymplecticGeometry.Floer

end
