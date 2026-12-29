/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The branch matrices of the tree with a new sphere at a node

On a tree of spheres `C : TreeCurve L`, the tree `C.bubbleNode f` has a new sphere at the node
`f` (`StableCurve/BubbleNode.lean`). This file compares the branch and transition matrices of
`Smooth/Plumbing/Matrix.lean` on the two trees.

* **Branch matrices.** Extend `Z` by `1` and `!![0, 1; 1, 0]` and the node positions by `0` at
  the two branches on the new sphere, keep the gluing parameters of the other nodes, and give the
  two nodes of the new sphere gluing parameters with product `τ f`. Then the moved branch
  matrices of `C.bubbleNode f` agree with those of `C` at the other nodes
  (`TreeCurve.branchMatrix_bubbleNode_some_of_ne`), and across the subdivided edge of `f` they
  multiply to the moved branch matrix of `C` at `(f, false)`, and to minus that at `(f, true)`
  (`TreeCurve.branchMatrix_bubbleNode_some_false_mul_none_false`,
  `TreeCurve.branchMatrix_bubbleNode_none_true_mul_some_true`).
* **Transition matrices.** For any branch matrices `M` of `C` and `M'` of `C.bubbleNode f`
  related in this way, by induction along the path in the tree, the transition matrices of
  `C.bubbleNode f` between old components are those of `C`, up to the sign of `(f, true)` when
  the path crosses it (`TreeCurve.transitionMatrix_bubbleNode_some_some_of_crosses`,
  `TreeCurve.transitionMatrix_bubbleNode_some_some_of_not_crosses`), and those to and from the
  new sphere go through `C.data.fst f` or `C.data.snd f`, whichever lies on the path
  (`TreeCurve.transitionMatrix_bubbleNode_some_none_of_crosses_false` and its three
  companions). The induction and the transitions from the new sphere share their first step out
  of it (`TreeCurve.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_true`,
  `TreeCurve.transitionMatrix_bubbleNode_none_some_eq_mul_of_crosses_false`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

section BubbleNodeMatrix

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
  rw [branchMatrix_def, branchMatrix_def, branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_false, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, extendBubbleNode_none_false, extendBubbleNode_none_true,
    ← one_fin_two, Matrix.mul_one, adjugate_one]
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
  rw [branchMatrix_def, branchMatrix_def, branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_true, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, extendBubbleNode_none_false, extendBubbleNode_none_true,
    ← one_fin_two, Matrix.mul_one, Matrix.one_mul]
  have key : !![0, τ f; 1, 0] =
      -(!![0, τ' none; 1, 0] * adjugate !![0, 1; 1, 0] * !![0, τ' (some f); 1, 0]) := by
    rw [← hτ]
    simp [adjugate_fin_two_of, mul_comm]
  rw [key]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_neg]

end BubbleNodeMatrix

end TreeCurve

end SymplecticGeometry.StableCurve

end
