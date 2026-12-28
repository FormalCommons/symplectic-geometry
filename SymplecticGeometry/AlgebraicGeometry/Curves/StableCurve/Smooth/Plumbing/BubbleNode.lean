/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Remark
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Coordinates and moved special points on a tree with a new sphere at a node

For a tree of spheres `C : TreeCurve L` and a node `g : C.Flag`, the tree `C.bubbleNode g` has a
new sphere at `g`, with the branch `(some g, true)` at `0`, the branch `(none, false)` at `∞` and
the new mark `none` at `1` (`BubbleNode.lean`). This file gives two facts about it that are used
to compute the plumbing of `C` with an extra point at a node, at vanishing gluing parameters, as in
Pardon's Appendix C and McDuff–Salamon's Appendix D.

* **Coordinates.** From Möbius coordinates `Z e` at the branches of `C` and vectors `y l` of its
  marks, `TreeCurve.bubbleNodeVec C g Z y` gives homogeneous coordinates of the special points of
  `C.bubbleNode g`: the branches keep the second columns of the matrices
  `C.extendBubbleNode g Z 1 !![0, 1; 1, 0]`, so the three special points of the new sphere get
  `![0, 1]`, `![1, 0]` and `![1, 1]`, and the old special points keep their coordinates. If the
  coordinates of any two distinct special points of a component of `C` are independent, so are
  those on `C.bubbleNode g` (`TreeCurve.eq_of_det_bubbleNodeVec_eq_zero`), and if their points
  are the flag points of `C`, those on `C.bubbleNode g` are its flag points
  (`TreeCurve.ofHomogeneous_bubbleNodeVec_inl`).
* **Moved special points.** Moving the special points of `C.bubbleNode g` other than the flag
  points and the new mark gives the cross ratios of the tree `C.moveMarks f …` with a new sphere
  at `g` (`TreeCurve.crossRatios_moveSpecialPoints_bubbleNode_eq_bubbleNode_moveMarks`). The proof
  follows that of `TreeCurve.crossRatios_moveSpecialPoints_markAt_eq_markAt_moveMarks`
  (`Smooth/Reglue.lean`), for a new mark at a point of a component instead of at a node.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.bubbleNodeVec`: homogeneous coordinates of the special
  points of the tree with a new sphere at a node.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_det_bubbleNodeVec_eq_zero`: these coordinates
  separate the special points of each component.
* `SymplecticGeometry.StableCurve.TreeCurve.ofHomogeneous_bubbleNodeVec_inl`: their points at the
  branches are the flag points.
* `TreeCurve.crossRatios_moveSpecialPoints_bubbleNode_eq_bubbleNode_moveMarks`:
  moving the special points commutes with inserting the new sphere.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

/-! ### Homogeneous coordinates on the tree with a new sphere -/

section Coordinates

variable {L : Type*} (C : TreeCurve L) (g : C.Flag)

/-- **Homogeneous coordinates of the special points of `C.bubbleNode g`.** For Möbius coordinates
`Z e` at the branches of `C` and vectors `y l` of its marks: the branch `e` of `C.bubbleNode g`
gets the second column of its matrix in `C.extendBubbleNode g Z 1 !![0, 1; 1, 0]`, so the branches
on the new sphere get `![0, 1]` (at `0`) and `![1, 0]` (at `∞`); the new mark `none` gets
`![1, 1]` (at `1`), and the mark `some l` gets `y l`. -/
def bubbleNodeVec (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (y : L → Fin 2 → ℂ) :
    (C.bubbleNode g).Flag × Bool ⊕ Option L → Fin 2 → ℂ :=
  Sum.elim (fun e ↦ C.extendBubbleNode g Z 1 !![0, 1; 1, 0] e *ᵥ ![0, 1])
    fun o ↦ o.elim ![1, 1] y

variable {C} (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (y : L → Fin 2 → ℂ)

/-- The coordinates of a branch of `C.bubbleNode g` are the second column of its matrix. -/
theorem bubbleNodeVec_inl (e : (C.bubbleNode g).Flag × Bool) :
    C.bubbleNodeVec g Z y (.inl e) = C.extendBubbleNode g Z 1 !![0, 1; 1, 0] e *ᵥ ![0, 1] :=
  (rfl)

/-- The new mark `none` has the coordinates `![1, 1]`. -/
@[simp]
theorem bubbleNodeVec_inr_none : C.bubbleNodeVec g Z y (.inr none) = ![1, 1] :=
  (rfl)

/-- The mark `some l` has the coordinates `y l`. -/
@[simp]
theorem bubbleNodeVec_inr_some (l : L) : C.bubbleNodeVec g Z y (.inr (some l)) = y l :=
  (rfl)

/-- The branch `(some g, true)`, at the point `0` of the new sphere, has the coordinates
`![0, 1]`. -/
@[simp]
theorem bubbleNodeVec_some_self_true : C.bubbleNodeVec g Z y (.inl (some g, true)) = ![0, 1] := by
  rw [bubbleNodeVec_inl, extendBubbleNode_some_self_true, Matrix.one_mulVec]

/-- The branch `(none, false)`, at the point `∞` of the new sphere, has the coordinates
`![1, 0]`. -/
@[simp]
theorem bubbleNodeVec_none_false : C.bubbleNodeVec g Z y (.inl (none, false)) = ![1, 0] := by
  rw [bubbleNodeVec_inl, extendBubbleNode_none_false]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The branch of `C.bubbleNode g` that lies on the branch `p` of `C` and starts where `p` starts
has the coordinates `Z p *ᵥ ![0, 1]` of `p`. -/
@[simp]
theorem bubbleNodeVec_bubbleNodeDartEquiv_symm_inl (p : (serreGraph C.data).E) :
    C.bubbleNodeVec g Z y (.inl ((C.bubbleNodeDartEquiv g).symm (.inl p))) = Z p *ᵥ ![0, 1] := by
  have h : C.extendBubbleNode g Z 1 !![0, 1; 1, 0] ((C.bubbleNodeDartEquiv g).symm (.inl p)) =
      Z p := by
    rw [extendBubbleNode_def, Equiv.apply_symm_apply, Sum.elim_inl]
  exact (bubbleNodeVec_inl g Z y _).trans (congrArg (· *ᵥ ![0, 1]) h)

/-- Every branch of `C.bubbleNode g` lies on a branch of `C` and starts where it starts, or is one
of the two branches `(some g, true)` and `(none, false)` on the new sphere. -/
theorem exists_eq_bubbleNodeDartEquiv_symm_inl_or (e : (C.bubbleNode g).Flag × Bool) :
    (∃ p, e = (C.bubbleNodeDartEquiv g).symm (.inl p)) ∨ e = (some g, true) ∨
      e = (none, false) := by
  rcases h : C.bubbleNodeDartEquiv g e with p | _ | _
  · exact .inl ⟨p, ((Equiv.symm_apply_eq _).2 h.symm).symm⟩
  · exact .inr (.inl ((C.bubbleNodeDartEquiv g).injective
      (h.trans (bubbleNodeDartEquiv_some_self_true C g).symm)))
  · exact .inr (.inr ((C.bubbleNodeDartEquiv g).injective
      (h.trans (bubbleNodeDartEquiv_none_false C g).symm)))

/-- **The coordinates on the tree with a new sphere separate the special points.** If the
coordinates `Y` of the special points of `C`, with `Y (inl e) = Z e *ᵥ ![0, 1]` at the branches,
are linearly independent for any two distinct special points of one component, then so are the
coordinates `C.bubbleNodeVec g Z (Y ∘ inr)` of the special points of `C.bubbleNode g`: this is
the hypothesis of `TreeCurve.projDiv_crossRatioNum_branchMatrix_zero_eq_crossRatios` on
`C.bubbleNode g`. -/
theorem eq_of_det_bubbleNodeVec_eq_zero (Y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![Y p, Y q]).det = 0 → p = q)
    (hZ : ∀ e, Y (.inl e) = Z e *ᵥ ![0, 1]) (p q : (C.bubbleNode g).Flag × Bool ⊕ Option L)
    (hpq : ((C.bubbleNode g).marking.specialPoint p).1 =
      ((C.bubbleNode g).marking.specialPoint q).1)
    (hdet : (Matrix.of ![C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) p,
      C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) q]).det = 0) :
    p = q := by
  -- The special points of `C.bubbleNode g` that come from special points of `C`.
  let ψ : C.Flag × Bool ⊕ L → (C.bubbleNode g).Flag × Bool ⊕ Option L :=
    Sum.elim (fun e ↦ .inl ((C.bubbleNodeDartEquiv g).symm (.inl e))) fun l ↦ .inr (some l)
  have hψ : ∀ p, (∃ p₀, p = ψ p₀) ∨ p = .inl (some g, true) ∨ p = .inl (none, false) ∨
      p = .inr none := by
    rintro (e | _ | l)
    · rcases exists_eq_bubbleNodeDartEquiv_symm_inl_or g e with ⟨e₀, rfl⟩ | rfl | rfl
      · exact .inl ⟨.inl e₀, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inl ⟨.inr l, rfl⟩
  have hsp (p₀ : C.Flag × Bool ⊕ L) :
      ((C.bubbleNode g).marking.specialPoint (ψ p₀)).1 = some (C.marking.specialPoint p₀).1 := by
    rcases p₀ with e | l
    · exact (congrArg Sigma.fst ((Marking.specialPoint_inl _ _).trans
        (flagPoint_bubbleNodeDartEquiv_symm_inl g e))).trans
        (by rw [Marking.specialPoint_inl, toOptionSigma_fst])
    · simp only [ψ, Sum.elim_inr, Marking.specialPoint_inr, bubbleNodeMarking_point_some,
        toOptionSigma_fst]
  have hv (p₀ : C.Flag × Bool ⊕ L) :
      C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (ψ p₀) = Y p₀ := by
    rcases p₀ with e | l
    · exact (bubbleNodeVec_bubbleNodeDartEquiv_symm_inl g Z _ e).trans (hZ e).symm
    · exact bubbleNodeVec_inr_some g Z _ l
  have h0 : ((C.bubbleNode g).marking.specialPoint (.inl (some g, true))).1 = none := by
    rw [Marking.specialPoint_inl, flagPoint_true, bubbleNode_data,
      sndPoint_bubbleNodeData_some_self]
  have hinf : ((C.bubbleNode g).marking.specialPoint (.inl (none, false))).1 = none := by
    rw [Marking.specialPoint_inl, flagPoint_false, bubbleNode_data, fstPoint_bubbleNodeData_none]
  have h1 : ((C.bubbleNode g).marking.specialPoint (.inr none)).1 = none := by
    rw [Marking.specialPoint_inr, bubbleNode_marking, bubbleNodeMarking_point_none]
  have v0 : C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (.inl (some g, true)) = ![0, 1] :=
    bubbleNodeVec_some_self_true g Z _
  have vinf : C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (.inl (none, false)) = ![1, 0] :=
    bubbleNodeVec_none_false g Z _
  have v1 : C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (.inr none) = ![1, 1] :=
    bubbleNodeVec_inr_none g Z _
  rcases hψ p with ⟨p₀, rfl⟩ | rfl | rfl | rfl <;> rcases hψ q with ⟨q₀, rfl⟩ | rfl | rfl | rfl <;>
    simp only [hsp, h0, hinf, h1, reduceCtorEq, Option.some.injEq] at hpq
  · rw [hv, hv] at hdet
    rw [hy p₀ q₀ hpq hdet]
  all_goals
    first
    | rfl
    | simp [Matrix.det_fin_two, v0, vinf, v1] at hdet

/-- **The points of the coordinates on the tree with a new sphere.** If the point of the
coordinates `Z e *ᵥ ![0, 1]` of each branch `e` of `C` is its flag point, then the point of the
coordinates `C.bubbleNodeVec g Z y` of each branch of `C.bubbleNode g` is its flag point. -/
theorem ofHomogeneous_bubbleNodeVec_inl
    (hZ : ∀ e, OnePoint.ofHomogeneous (Z e *ᵥ ![0, 1]) = (flagPoint C.data e).2)
    (e : (C.bubbleNode g).Flag × Bool) :
    OnePoint.ofHomogeneous (C.bubbleNodeVec g Z y (.inl e)) =
      (flagPoint (C.bubbleNode g).data e).2 := by
  rcases exists_eq_bubbleNodeDartEquiv_symm_inl_or g e with ⟨p, rfl⟩ | rfl | rfl
  · rw [bubbleNodeVec_bubbleNodeDartEquiv_symm_inl, hZ, ← C.toOptionSigma_snd]
    exact congrArg Sigma.snd (flagPoint_bubbleNodeDartEquiv_symm_inl g p).symm
  · rw [bubbleNodeVec_some_self_true, flagPoint_true, bubbleNode_data,
      sndPoint_bubbleNodeData_some_self, OnePoint.ofHomogeneous_vecCons_one]
  · rw [bubbleNodeVec_none_false, flagPoint_false, bubbleNode_data, fstPoint_bubbleNodeData_none,
      OnePoint.ofHomogeneous_one_zero]

/-- The point of the coordinates `![1, 1]` of the new mark is its position `1`. -/
theorem ofHomogeneous_bubbleNodeVec_inr_none :
    OnePoint.ofHomogeneous (C.bubbleNodeVec g Z y (.inr none)) =
      ((C.bubbleNode g).marking.point none).2 := by
  rw [bubbleNodeVec_inr_none, bubbleNode_marking, bubbleNodeMarking_point_none,
    OnePoint.ofHomogeneous_vecCons_one]

end Coordinates

section Move

variable {K M : Type*} {C : TreeCurve (K ⊕ M)} {x : C.Flag × Bool ⊕ (K ⊕ M) → OnePoint ℂ}
  (hk : ∀ k, x (.inr (.inl k)) = (C.marking.point (.inl k)).2) {f : M → GluedCurve C.data}
  (hfx : ∀ j, f j = Quotient.mk _ ⟨(C.marking.point (.inr j)).1, x (.inr (.inr j))⟩)
  (hfi : Function.Injective f) (hfn : ∀ j, f j ∉ nodeSet C.data)
  (hfm : ∀ j k, f j ≠ Quotient.mk _ (C.marking.point (.inl k)))

include hk hfx in
/-- **The marks of the tree with moved marks.** If the marks `inl k` stay in place and each point
`f j` is the point `x (inr (inr j))` of the component of the mark `inr j`, then the mark `l` of
`C.moveMarks f hfi hfn hfm` lies on the component of the mark `l` of `C`, at the position
`x (inr l)`. -/
theorem marking_point_moveMarks_eq (l : K ⊕ M) :
    (C.moveMarks f hfi hfn hfm).marking.point l = ⟨(C.marking.point l).1, x (.inr l)⟩ := by
  rcases l with k | j
  · rw [marking_point_moveMarks_inl, hk]
  · have hn := hfn j
    rw [hfx, mk_mem_nodeSet_iff] at hn
    rw [marking_point_moveMarks_inr, hfx, out_mk_of_notMem_flagPointSet hn]

variable (g : C.Flag)

include hk hfx in
/-- **Moving the special points commutes with inserting a new sphere at a node.** Let `x` be
positions of the special points of `C` that keep the marks `inl k` in place, and `f j` the point
`x (inr (inr j))` of the component of the mark `inr j`. Let `x'` be positions of the special points
of `C.bubbleNode g` that keep every flag point and the new mark `none` in place and put the mark
`some l` at `x (inr l)`. Then moving the special points of `C.bubbleNode g` to `x'` gives the
cross ratios of the tree `C.moveMarks f hfi hfn hfm` with a new sphere inserted at `g`. -/
theorem crossRatios_moveSpecialPoints_bubbleNode_eq_bubbleNode_moveMarks
    {x' : (C.bubbleNode g).Flag × Bool ⊕ Option (K ⊕ M) → OnePoint ℂ}
    (hx' : ∀ p q, ((C.bubbleNode g).marking.specialPoint p).1 =
      ((C.bubbleNode g).marking.specialPoint q).1 → x' p = x' q → p = q)
    (hxe : ∀ e, x' (.inl e) = (flagPoint (C.bubbleNode g).data e).2)
    (hxn : x' (.inr none) = ((1 : ℂ) : OnePoint ℂ))
    (hxs : ∀ l, x' (.inr (Option.some l)) = x (.inr l)) :
    ((C.bubbleNode g).moveSpecialPoints x' hx').crossRatios =
      ((C.moveMarks f hfi hfn hfm).bubbleNode g).crossRatios := by
  ext q
  refine crossRatios_eq_of_pointToward_eq (C := (C.moveMarks f hfi hfn hfm).bubbleNode g)
    (C' := (C.bubbleNode g).moveSpecialPoints x' hx') id fun u m ↦ ?_
  rw [pointToward_moveSpecialPoints_of_flagPoint hx' hxe, id_eq]
  have hT := marking_point_moveMarks_eq hk hfx hfi hfn hfm
  have hTf : ∀ a b, (C.moveMarks f hfi hfn hfm).flagPointToward a b = C.flagPointToward a b :=
    flagPointToward_withMarking C _
  generalize q m = l
  rcases u with _ | v <;> rcases l with _ | l
  · -- The new mark on the new sphere.
    simp only [bubbleNodeMarking_point_none, ↓reduceIte, hxn,
      pointToward_bubbleNode_none_none]
  · -- An old mark on the new sphere: both project to `0` or both to `∞`.
    rw [bubbleNode_marking, bubbleNodeMarking_point_some, toOptionSigma_fst,
      ite_eq_right_of_eq_false _ _ (eq_false (Option.some_ne_none _)),
      ← pointToward_bubbleNode_none_some_eq,
      pointToward_bubbleNode_none_some, pointToward_bubbleNode_none_some,
      pointToward_data_snd_eq_sndPoint_iff, pointToward_data_snd_eq_sndPoint_iff, hT]
  · -- The new mark on an old component.
    rw [bubbleNode_marking, bubbleNodeMarking_point_none,
      ite_eq_right_of_eq_false _ _ (eq_false (Option.some_ne_none _).symm),
      ← pointToward_bubbleNode_some_none_eq]
    by_cases hv : v = C.data.fst g
    · subst hv
      rw [pointToward_bubbleNode_some_fst_none, pointToward_bubbleNode_some_fst_none]
    · rw [pointToward_bubbleNode_some_none_of_ne (C := C) hv,
        pointToward_bubbleNode_some_none_of_ne (C := C.moveMarks f hfi hfn hfm) hv, hTf]
  · -- An old mark on an old component.
    rw [bubbleNode_marking, bubbleNodeMarking_point_some, toOptionSigma_fst,
      flagPointToward_bubbleNode_some_some, pointToward_bubbleNode_some_some, pointToward_def, hT,
      hTf, hxs]
    simp only [Option.some.injEq]

end Move

end TreeCurve

end SymplecticGeometry.StableCurve

end
