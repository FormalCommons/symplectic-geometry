/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Remark.Basic
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# Coordinates, moved special points and branch matrices on a tree with a new sphere at a node

For a tree of spheres `C : TreeCurve L` and a node `g : C.Flag`, the tree `C.bubbleNode g` has a
new sphere at `g`, with the branch `(some g, true)` at `0`, the branch `(none, false)` at `∞` and
the new mark `none` at `1` (`StableCurve/BubbleNode.lean`). This file gives facts about it
that are used to compute the plumbing of `C` with an extra point at a node, at vanishing gluing
parameters, as in Pardon's Appendix C and McDuff–Salamon's Appendix D.

* **Continuity.** The extension `C.extendBubbleNode g h a b` of a function `h` on the branches
  of `C` depends continuously on `h`, `a` and `b` (`TreeCurve.continuous_extendBubbleNode`).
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
  (`Smooth/Reglue/Basic.lean`), for a new mark at a point of a component instead of at a node.
* **Branch matrices.** Extend `Z` by `1` and `!![0, 1; 1, 0]` and the node positions by `0` at
  the two branches on the new sphere, keep the gluing parameters of the other nodes, and give the
  two nodes of the new sphere gluing parameters with product `τ g`. Then the moved branch
  matrices of `Smooth/Plumbing/Matrix.lean` on `C.bubbleNode g` agree with those of `C` at the
  other nodes (`TreeCurve.branchMatrix_bubbleNode_some_of_ne`). Those from the two old
  components at `g` to the new sphere are written out
  (`TreeCurve.branchMatrix_bubbleNode_some_self_false`,
  `TreeCurve.branchMatrix_bubbleNode_none_true`), and across the subdivided edge of `g` the
  moved branch matrices multiply to that of `C` at `(g, false)`, and to minus that at
  `(g, true)` (`TreeCurve.branchMatrix_bubbleNode_some_false_mul_none_false`,
  `TreeCurve.branchMatrix_bubbleNode_none_true_mul_some_true`).
* **Transition matrices.** For any branch matrices `M` of `C` and `M'` of `C.bubbleNode g`
  related in this way, by induction along the path in the tree, the transition matrices of
  `C.bubbleNode g` between old components are those of `C`, up to the sign of `(g, true)` when
  the path crosses it (`TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`,
  `TreeCurve.transitionMatrix_bubbleNode_some_some_of_not_crosses`), and those to and from the
  new sphere go through `C.data.fst g` or `C.data.snd g`, whichever lies on the path
  (`TreeCurve.transitionMatrix_bubbleNode_some_none_of_crosses_false` and its three
  companions). The induction and the transitions from the new sphere share their first step out
  of it (`TreeCurve.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true`,
  `TreeCurve.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.bubbleNodeVec`: homogeneous coordinates of the special
  points of the tree with a new sphere at a node.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eq_of_det_bubbleNodeVec_eq_zero`: these coordinates
  separate the special points of each component.
* `SymplecticGeometry.StableCurve.TreeCurve.ofHomogeneous_bubbleNodeVec_inl`: their points at the
  branches are the flag points.
* `crossRatios_moveSpecialPoints_bubbleNode_eq_bubbleNode_moveMarks`, in the namespace
  `SymplecticGeometry.StableCurve.TreeCurve`:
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

/-! ### Continuity of the extension of a function on the branches -/

section Continuity

variable {L : Type*} (C : TreeCurve L) (g : C.Flag)

/-- The extension `C.extendBubbleNode g (h x) (a x) (b x)` of a function on the branches of `C` to
those of `C.bubbleNode g` depends continuously on `x` when `h`, `a` and `b` do. -/
@[fun_prop]
theorem continuous_extendBubbleNode {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {h : X → (serreGraph C.data).E → α} {a b : X → α} (hh : Continuous h) (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x ↦ C.extendBubbleNode g (h x) (a x) (b x) := by
  refine continuous_pi fun e ↦ ?_
  simp only [extendBubbleNode_def]
  rcases C.bubbleNodeDartEquiv g e with e | _ | _
  · simp only [Sum.elim_inl]
    fun_prop
  · simpa only [Sum.elim_inr, Bool.cond_false] using ha
  · simpa only [Sum.elim_inr, Bool.cond_true] using hb

end Continuity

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

/-- If every coordinate matrix `Z e` of `C` has nonzero determinant, so does every coordinate
matrix of `C.bubbleNode g` obtained by extending `Z` by `1` and `!![0, 1; 1, 0]` on the new
sphere. -/
theorem det_extendBubbleNode_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R} (hZ : ∀ e, (Z e).det ≠ 0)
    (e : (serreGraph (C.bubbleNodeData g)).E) :
    (C.extendBubbleNode g Z 1 !![0, 1; 1, 0] e).det ≠ 0 :=
  C.extendBubbleNode_mem g (s := {A : Matrix (Fin 2) (Fin 2) R | A.det ≠ 0}) hZ (by simp)
    (by simp [Matrix.det_fin_two_of]) e

variable {C} (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (y : L → Fin 2 → ℂ)

/-- The coordinates of a branch of `C.bubbleNode g` are the second column of its matrix. -/
theorem bubbleNodeVec_inl (e : (C.bubbleNode g).Flag × Bool) :
    C.bubbleNodeVec g Z y (.inl e) = C.extendBubbleNode g Z 1 !![0, 1; 1, 0] e *ᵥ ![0, 1] :=
  (rfl)

/-- The mark `o` has the coordinates `![1, 1]` for the new mark `none` and `y l` for `some l`. -/
theorem bubbleNodeVec_inr (o : Option L) : C.bubbleNodeVec g Z y (.inr o) = o.elim ![1, 1] y :=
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
    · rcases C.exists_eq_bubbleNodeDartEquiv_symm_inl_or g e with ⟨e₀, rfl⟩ | rfl | rfl
      · exact .inl ⟨.inl e₀, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inl ⟨.inr l, rfl⟩
  have hsp (p₀ : C.Flag × Bool ⊕ L) :
      ((C.bubbleNode g).marking.specialPoint (ψ p₀)).1 = some (C.marking.specialPoint p₀).1 := by
    rcases p₀ with e | l
    · exact fst_specialPoint_bubbleNodeMarking_inl_bubbleNodeDartEquiv_symm_inl g e
    · exact fst_specialPoint_bubbleNodeMarking_inr_some g l
  have hv (p₀ : C.Flag × Bool ⊕ L) :
      C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (ψ p₀) = Y p₀ := by
    rcases p₀ with e | l
    · exact (bubbleNodeVec_bubbleNodeDartEquiv_symm_inl g Z _ e).trans (hZ e).symm
    · exact bubbleNodeVec_inr_some g Z _ l
  have v0 : C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (.inl (some g, true)) = ![0, 1] :=
    bubbleNodeVec_some_self_true g Z _
  have vinf : C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (.inl (none, false)) = ![1, 0] :=
    bubbleNodeVec_none_false g Z _
  have v1 : C.bubbleNodeVec g Z (fun l ↦ Y (.inr l)) (.inr none) = ![1, 1] :=
    bubbleNodeVec_inr_none g Z _
  rcases hψ p with ⟨p₀, rfl⟩ | rfl | rfl | rfl <;> rcases hψ q with ⟨q₀, rfl⟩ | rfl | rfl | rfl <;>
    simp only [hsp, fst_specialPoint_bubbleNodeMarking_inl_some_self_true,
      fst_specialPoint_bubbleNodeMarking_inl_none_false,
      fst_specialPoint_bubbleNodeMarking_inr_none,
      reduceCtorEq, Option.some.injEq] at hpq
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
  rcases C.exists_eq_bubbleNodeDartEquiv_symm_inl_or g e with ⟨p, rfl⟩ | rfl | rfl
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
  have hT := marking_point_moveMarks_eq (y := fun l ↦ x (.inr l)) hfi hfn hfm hk hfx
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

/-! ### Branch and transition matrices -/

section BubbleNodeMatrix

variable {L : Type*} (C : TreeCurve L)

open Matrix SerreGraph

variable {R : Type*} [CommRing R] {f : C.Flag}

variable {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
  {M' : (serreGraph (C.bubbleNodeData f)).E → Matrix (Fin 2) (Fin 2) R}
  (hM : ∀ g, g ≠ f → ∀ b, M' (some g, b) = M (g, b))
  (hfalse : M' (some f, false) * M' (none, false) = M (f, false))
  (htrue : M' (none, true) * M' (some f, true) = -M (f, true))

/-- **The first step from the new sphere toward `C.data.fst f`.** If the path from
`C.data.snd f` to `u` crosses the branch `(f, true)` of `C`, the transition matrix of
`C.bubbleNode f` from the new sphere to `some u` is `M' (some f, true)` times its transition
matrix from `some (C.data.fst f)` to `some u`. -/
theorem transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true {u : C.V}
    (h : (serreGraph C.data).Crosses (C.data.snd f) u (f, true)) :
    (C.bubbleNode f).transitionMatrix M' none (some u) =
      M' (some f, true) * (C.bubbleNode f).transitionMatrix M' (some (C.data.fst f)) (some u) := by
  have hT := (C.bubbleNode f).transitionMatrix_eq_mul_of_crosses M'
    (crosses_bubbleNodeData_none_some_some_self_true_iff.2 h).crosses_src
  rwa [serreGraph_src_bubbleNodeData_some_self_true,
    serreGraph_tgt_bubbleNodeData_some_self_true] at hT

/-- **The first step from the new sphere toward `C.data.snd f`.** If the path from
`C.data.fst f` to `u` crosses the branch `(f, false)` of `C`, the transition matrix of
`C.bubbleNode f` from the new sphere to `some u` is `M' (none, false)` times its transition matrix
from `some (C.data.snd f)` to `some u`. -/
theorem transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false {u : C.V}
    (h : (serreGraph C.data).Crosses (C.data.fst f) u (f, false)) :
    (C.bubbleNode f).transitionMatrix M' none (some u) =
      M' (none, false) * (C.bubbleNode f).transitionMatrix M' (some (C.data.snd f)) (some u) := by
  have hT := (C.bubbleNode f).transitionMatrix_eq_mul_of_crosses M'
    (crosses_bubbleNodeData_none_some_none_false_iff.2 h).crosses_src
  rwa [serreGraph_src_bubbleNodeData_none_false, serreGraph_tgt_bubbleNodeData_none_false] at hT

include hM hfalse htrue in
/-- Both cases of the transition matrices of `C.bubbleNode f` between old components, by
induction along the path from `u` to `w`. -/
private theorem transitionMatrix_bubbleNode_some_some_aux (u w : C.V) :
    ((serreGraph C.data).Crosses u w (f, true) →
      (C.bubbleNode f).transitionMatrix M' (some u) (some w) = -C.transitionMatrix M u w) ∧
    (¬(serreGraph C.data).Crosses u w (f, true) →
      (C.bubbleNode f).transitionMatrix M' (some u) (some w) = C.transitionMatrix M u w) := by
  refine crosses_induction (motive := fun x ↦ ((serreGraph C.data).Crosses x w (f, true) →
      (C.bubbleNode f).transitionMatrix M' (some x) (some w) = -C.transitionMatrix M x w) ∧
    (¬(serreGraph C.data).Crosses x w (f, true) →
      (C.bubbleNode f).transitionMatrix M' (some x) (some w) = C.transitionMatrix M x w))
    (C.isTree.nonempty_path u w)
    ⟨fun h ↦ absurd h (not_crosses_self _ _), fun _ ↦ by simp⟩ ?_
  rintro e he ⟨ih₁, ih₂⟩
  replace he := he.crosses_src
  -- The darts crossed from the source of `e` are `e` and those crossed from its target.
  have hiff : (serreGraph C.data).Crosses ((serreGraph C.data).src e) w (f, true) ↔
      (f, true) = e ∨ (serreGraph C.data).Crosses ((serreGraph C.data).tgt e) w (f, true) :=
    (C.isTree.isAcyclic.crosses_iff_crosses_or_crosses he.isBetween_tgt).trans
      (or_congr_left (C.isTree.isAcyclic.crosses_src_tgt_iff _))
  have hT := C.transitionMatrix_eq_mul_of_crosses M he
  obtain ⟨g, b⟩ := e
  by_cases hg : g = f
  · subst hg
    cases b
    · -- The branch `(g, false)` is subdivided into `(some g, false)` and `(none, false)`.
      simp only [serreGraph_src_false, serreGraph_tgt_false] at he hT hiff ih₂ ⊢
      have hn := serreGraph_not_crosses_tgt_true (d := C.data) g w
      have hn': ¬(serreGraph C.data).Crosses (C.data.snd g) w (g, true) :=
        fun h ↦ hn (hiff.2 (.inr h))
      have h₁ := crosses_bubbleNodeData_some_some_iff (f := g) |>.2 he
      rw [C.bubbleNodeDartEquiv_symm_inl_of_ne g g false (by simp)] at h₁
      have hT₁ := (C.bubbleNode g).transitionMatrix_eq_mul_of_crosses M' h₁.crosses_src
      rw [serreGraph_src_bubbleNodeData_some_self_false,
        serreGraph_tgt_bubbleNodeData_some_self_false] at hT₁
      refine ⟨fun h ↦ absurd h hn, fun _ ↦ ?_⟩
      rw [hT₁, C.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false he,
        ← Matrix.mul_assoc, hfalse, ih₂ hn', hT]
    · -- The branch `(g, true)` is subdivided into `(none, true)` and `(some g, true)`.
      simp only [serreGraph_src_true, serreGraph_tgt_true] at he hT ih₂ ⊢
      have h₁ := crosses_bubbleNodeData_some_some_iff (f := g) |>.2 he
      rw [C.bubbleNodeDartEquiv_symm_inl_self_true g] at h₁
      have hT₁ := (C.bubbleNode g).transitionMatrix_eq_mul_of_crosses M' h₁.crosses_src
      rw [serreGraph_src_bubbleNodeData_none_true, serreGraph_tgt_bubbleNodeData_none_true] at hT₁
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd he h⟩
      rw [hT₁, C.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true he,
        ← Matrix.mul_assoc, htrue, ih₂ (serreGraph_not_crosses_tgt_true _ _), hT, Matrix.neg_mul]
  · -- Every other branch is a branch of `C.bubbleNode f` with the same matrix.
    have hne : (f, true) ≠ (g, b) := fun h ↦ hg (congrArg Prod.fst h).symm
    have h₁ := crosses_bubbleNodeData_some_some_iff (f := f) |>.2 he
    rw [C.bubbleNodeDartEquiv_symm_inl_of_ne f g b hne.symm] at h₁
    have hT₁ := (C.bubbleNode f).transitionMatrix_eq_mul_of_crosses M' h₁.crosses_src
    rw [serreGraph_src_bubbleNodeData_some_of_ne hg, serreGraph_tgt_bubbleNodeData_some_of_ne hg,
      hM g hg] at hT₁
    simp only [hne, false_or] at hiff
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    -- `rw` cannot rewrite under `M (g, b)`, whose argument has the type `C.Flag × Bool` and not
    -- the type of the branches, so the steps are composed as terms.
    · exact hT₁.trans ((congrArg (M (g, b) * ·) (ih₁ (hiff.1 h))).trans
        ((Matrix.mul_neg _ _).trans (congrArg Neg.neg hT.symm)))
    · exact hT₁.trans ((congrArg (M (g, b) * ·) (ih₂ (mt hiff.2 h))).trans hT.symm)

include hM hfalse htrue in
/-- **The transition matrices between old components that cross the node backwards.** Let `M'`
be branch matrices of `C.bubbleNode f` that agree with the branch matrices `M` of `C` at the
branches `(some g, b)` with `g ≠ f`, and whose products across the subdivided edge of `f` are
`M' (some f, false) * M' (none, false) = M (f, false)` and
`M' (none, true) * M' (some f, true) = -M (f, true)`. If the path from `u` to `w` crosses the
branch `(f, true)`, the transition matrix of `C.bubbleNode f` from `some u` to `some w` is minus
that of `C` from `u` to `w`. -/
theorem transitionMatrix_bubbleNode_some_some_of_crosses {u w : C.V}
    (h : (serreGraph C.data).Crosses u w (f, true)) :
    (C.bubbleNode f).transitionMatrix M' (some u) (some w) = -C.transitionMatrix M u w :=
  (C.transitionMatrix_bubbleNode_some_some_aux hM hfalse htrue u w).1 h

include hM hfalse htrue in
/-- **The transition matrices between old components that do not cross the node backwards.**
For `M` and `M'` as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path
from `u` to `w` does not cross the branch `(f, true)`, the transition matrix of `C.bubbleNode f`
from `some u` to `some w` is that of `C` from `u` to `w`. -/
theorem transitionMatrix_bubbleNode_some_some_of_not_crosses {u w : C.V}
    (h : ¬(serreGraph C.data).Crosses u w (f, true)) :
    (C.bubbleNode f).transitionMatrix M' (some u) (some w) = C.transitionMatrix M u w :=
  (C.transitionMatrix_bubbleNode_some_some_aux hM hfalse htrue u w).2 h

include hM hfalse htrue in
/-- **The transition matrix to the new sphere from the side of `C.data.fst f`.** For `M` and `M'`
as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path from `u` to
`C.data.snd f` crosses the branch `(f, false)`, the transition matrix of `C.bubbleNode f` from
`some u` to the new sphere is that of `C` from `u` to `C.data.fst f` times
`M' (some f, false)`. -/
theorem transitionMatrix_bubbleNode_some_none_of_crosses_false {u : C.V}
    (h : (serreGraph C.data).Crosses u (C.data.snd f) (f, false)) :
    (C.bubbleNode f).transitionMatrix M' (some u) none =
      C.transitionMatrix M u (C.data.fst f) * M' (some f, false) := by
  have hd := crosses_bubbleNodeData_some_none_iff (f := f) |>.2 (.inr h)
  rw [C.bubbleNodeDartEquiv_symm_inl_of_ne f f false (by simp)] at hd
  have hst := (C.bubbleNode f).transitionMatrix_tgt_eq_mul_of_crosses M' (e := (some f, false))
    (by simpa using hd)
  rw [serreGraph_src_bubbleNodeData_some_self_false,
    serreGraph_tgt_bubbleNodeData_some_self_false] at hst
  -- The path from `u` to `C.data.fst f` does not cross `(f, true)`, the reverse of `(f, false)`.
  have hn : ¬(serreGraph C.data).Crosses u (C.data.fst f) (f, true) := by
    simpa using h.not_crosses_rev (c := C.data.fst f)
  rw [hst, C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue hn]

include hM hfalse htrue in
/-- **The transition matrix to the new sphere from the side of `C.data.snd f`.** For `M` and `M'`
as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path from `u` to
`C.data.fst f` crosses the branch `(f, true)`, the transition matrix of `C.bubbleNode f` from
`some u` to the new sphere is that of `C` from `u` to `C.data.snd f` times `M' (none, true)`. -/
theorem transitionMatrix_bubbleNode_some_none_of_crosses_true {u : C.V}
    (h : (serreGraph C.data).Crosses u (C.data.fst f) (f, true)) :
    (C.bubbleNode f).transitionMatrix M' (some u) none =
      C.transitionMatrix M u (C.data.snd f) * M' (none, true) := by
  have hd := crosses_bubbleNodeData_some_none_iff (f := f) |>.2 (.inl h)
  rw [C.bubbleNodeDartEquiv_symm_inl_self_true f] at hd
  have hst := (C.bubbleNode f).transitionMatrix_tgt_eq_mul_of_crosses M' (e := (none, true))
    (by simpa using hd)
  rw [serreGraph_src_bubbleNodeData_none_true, serreGraph_tgt_bubbleNodeData_none_true] at hst
  rw [hst, C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue
      (serreGraph_not_crosses_src_true u f)]

include hM hfalse htrue in
/-- **The transition matrix from the new sphere to the side of `C.data.fst f`.** For `M` and `M'`
as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path from
`C.data.snd f` to `u` crosses the branch `(f, true)`, the transition matrix of `C.bubbleNode f`
from the new sphere to `some u` is `M' (some f, true)` times that of `C` from `C.data.fst f` to
`u`. -/
theorem transitionMatrix_bubbleNode_none_some_of_crosses_true {u : C.V}
    (h : (serreGraph C.data).Crosses (C.data.snd f) u (f, true)) :
    (C.bubbleNode f).transitionMatrix M' none (some u) =
      M' (some f, true) * C.transitionMatrix M (C.data.fst f) u := by
  rw [C.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true h,
    C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue
      (serreGraph_not_crosses_tgt_true f u)]

include hM hfalse htrue in
/-- **The transition matrix from the new sphere to the side of `C.data.snd f`.** For `M` and `M'`
as in `TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`, if the path from
`C.data.fst f` to `u` crosses the branch `(f, false)`, the transition matrix of `C.bubbleNode f`
from the new sphere to `some u` is `M' (none, false)` times that of `C` from `C.data.snd f` to
`u`. -/
theorem transitionMatrix_bubbleNode_none_some_of_crosses_false {u : C.V}
    (h : (serreGraph C.data).Crosses (C.data.fst f) u (f, false)) :
    (C.bubbleNode f).transitionMatrix M' none (some u) =
      M' (none, false) * C.transitionMatrix M (C.data.snd f) u := by
  -- The path from `C.data.snd f` to `u` does not cross `(f, true)`, the reverse of `(f, false)`.
  have hn : ¬(serreGraph C.data).Crosses (C.data.snd f) u (f, true) := by
    simpa using h.not_crosses_rev_left (c := C.data.snd f)
  rw [C.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false h,
    C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue hn]

omit hM hfalse htrue

variable (f) (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
  (σ : (serreGraph C.data).E → R) (τ : C.Flag → R) (τ' : Option C.Flag → R)

/-- **The moved branch matrices of `C.bubbleNode f` at the old nodes.** Extend the coordinate
matrices `Z` and the node positions `σ` to `C.bubbleNode f` by the matrices `1` and
`!![0, 1; 1, 0]` and the positions `0` at the two branches on the new sphere. If the gluing
parameter of the node `some g`, for `g ≠ f`, is `τ g`, the moved branch matrix of `C.bubbleNode f`
at the branch `(some g, b)` is that of `C` at `(g, b)`. -/
theorem branchMatrix_bubbleNode_some_of_ne {g : C.Flag} (hg : g ≠ f) (hτ : τ' (some g) = τ g)
    (b : Bool) :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some g, b) =
      C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (g, b) := by
  rw [branchMatrix_def, branchMatrix_def]
  simp only [serreGraph_rev, extendBubbleNode_some_of_ne hg, hτ]

/-- **The moved branch matrix from `C.data.fst f` to the new sphere.** With `Z` and `σ` extended
to `C.bubbleNode f` as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, the moved branch matrix
at `(some f, false)` is the moved coordinate matrix of `(f, false)` times
`!![0, τ' (some f); 1, 0]`. -/
theorem branchMatrix_bubbleNode_some_self_false :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, false) =
      Z (f, false) * !![1, σ (f, false); 0, 1] * !![0, τ' (some f); 1, 0] := by
  rw [branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_false, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, ← one_fin_two, Matrix.mul_one, adjugate_one]

/-- **The moved branch matrix from `C.data.snd f` to the new sphere.** With `Z` and `σ` extended
as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, the moved branch matrix at `(none, true)`
is minus the moved coordinate matrix of `(f, true)` times `!![0, τ' none; 1, 0]` and
`!![0, 1; 1, 0]`: the sign comes from `adjugate !![0, 1; 1, 0] = -!![0, 1; 1, 0]`. -/
theorem branchMatrix_bubbleNode_none_true :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, true) =
      -(Z (f, true) * !![1, σ (f, true); 0, 1] * !![0, τ' none; 1, 0] * !![0, 1; 1, 0]) := by
  rw [branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_true, extendBubbleNode_none_false,
    extendBubbleNode_none_true, ← one_fin_two, Matrix.mul_one]
  rw [adjugate_fin_two_of, ← Matrix.mul_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The moved branch matrices across the subdivided edge, from `C.data.fst f`.** With `Z` and
`σ` extended to `C.bubbleNode f` as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, if the
gluing parameters of the two nodes of the new sphere multiply to `τ f`, the moved branch matrices
of `C.bubbleNode f` at `(some f, false)` and `(none, false)` multiply to that of `C` at
`(f, false)`. -/
theorem branchMatrix_bubbleNode_some_false_mul_none_false (hτ : τ' (some f) * τ' none = τ f) :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, false) *
      (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, false) =
      C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (f, false) := by
  rw [branchMatrix_bubbleNode_some_self_false, branchMatrix_def, branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_false, extendBubbleNode_none_false,
    extendBubbleNode_none_true, ← one_fin_two, Matrix.mul_one]
  rw [← hτ, show !![0, τ' (some f) * τ' none; 1, 0] = !![0, τ' (some f); 1, 0] * !![0, 1; 1, 0] *
    !![0, τ' none; 1, 0] by simp]
  simp only [Matrix.mul_assoc]

/-- **The moved branch matrices across the subdivided edge, from `C.data.snd f`.** With `Z` and
`σ` extended to `C.bubbleNode f` as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, if the
gluing parameters of the two nodes of the new sphere multiply to `τ f`, the moved branch matrices
of `C.bubbleNode f` at `(none, true)` and `(some f, true)` multiply to minus that of `C` at
`(f, true)`: the sign comes from `adjugate !![0, 1; 1, 0] = -!![0, 1; 1, 0]`. -/
theorem branchMatrix_bubbleNode_none_true_mul_some_true (hτ : τ' (some f) * τ' none = τ f) :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, true) *
      (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, true) =
      -C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (f, true) := by
  rw [branchMatrix_bubbleNode_none_true, branchMatrix_def, branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_true, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, ← one_fin_two, Matrix.mul_one, Matrix.one_mul]
  rw [← hτ, show !![0, τ' (some f) * τ' none; 1, 0] = !![0, τ' none; 1, 0] * !![0, 1; 1, 0] *
    !![0, τ' (some f); 1, 0] by simp [mul_comm]]
  simp only [Matrix.mul_assoc, Matrix.neg_mul]

end BubbleNodeMatrix

end TreeCurve

end SymplecticGeometry.StableCurve

end
