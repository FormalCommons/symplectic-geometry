/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Cross ratios of the regluing with the extra point at a node

Let `C` be a tree of spheres with matrices `Z e` of Möbius coordinates at its branches, node
positions `σ` and gluing parameters `τ`, and let `f` be a node. The cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the regluing with the extra point at `f` are those of the
tree `C.bubbleNode f`, in which a new sphere carrying the mark `none` is inserted at `f`, and both
nodes of the new sphere get the gluing parameter `τ f`.

If three marks project onto a component `u` of `C` at pairwise distinct points, they still do so
onto the component `some u` of `C.bubbleNode f` (`TreeCurve.pointToward_bubbleNode_some_some`), so
the cross ratio of the quadruple of these three marks and the new mark is the quotient of
`TreeCurve.crossRatioNum` by `TreeCurve.crossRatioDen` on `some u`. This is the analogue of
`TreeCurve.reglueMoveCrossRatios_snocNone_eq_projDiv`, for the regluing with an extra point away
from the nodes.

Now let `e` be a branch from `u` to `u'` whose node stays (`τ e.1 = 0`), and take three marks whose
projections onto `u'` are pairwise distinct, the third of them beyond the reverse of `e`. The
third mark and the new mark both lie beyond the branch of `C.bubbleNode e.1` from `some u'` that
lies on the reverse of `e`. Its node has gluing parameter `0`, so its branch matrix has rank one
(`TreeCurve.exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero`), the two marks have dependent
vectors on `some u'` (`TreeCurve.det_markVector_eq_zero_of_crosses`), the denominator of the cross
ratio vanishes, and the cross ratio is `∞` (`OnePoint.coe_projDiv_coe_eq_infty_iff`). The
argument is that of `TreeCurve.reglueMoveCrossRatios_snocNone_eq_infty_iff`, for the regluing with
an extra point away from the nodes that stay.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueBubbleCrossRatios_snocNone_eq_projDiv`: when
  three marks project onto a component `u` at distinct points, the cross ratio of these marks
  followed by the new mark is the quotient of the numerator by the denominator on `some u`.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueBubbleCrossRatios_snocNone_eq_infty`: at a node
  that stays, the cross ratio of three marks seen at distinct points of the target of a branch of
  that node, the third beyond its reverse, followed by the new mark, is `∞`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Matrix TauCeti NodalGluing
open scoped OnePoint

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **The cross ratio of three marks and the new mark at a node, in homogeneous coordinates.**
Let the marks of the labels `t 0`, `t 1`, `t 2` project onto the component `u` at pairwise
distinct points. Then the cross ratio of the regluing with the extra point at the node `f`, at the
quadruple `t.snocNone`, is `projDiv` of `TreeCurve.crossRatioNum` by `TreeCurve.crossRatioDen` at
`t.snocNone` on the component `some u` of `C.bubbleNode f`, for the moved branch matrices of
`C.bubbleNode f` and the coordinates `![1, 1]` of the new mark and `C.reglueMarks y x` of the
others. Nothing is assumed on `τ` or on the determinants. -/
theorem reglueBubbleCrossRatios_snocNone_eq_projDiv (f : C.Flag) {u : C.V}
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) {t : Fin 3 ↪ K ⊕ M}
    (ht : Function.Injective fun l ↦ C.pointToward u (t l)) :
    C.reglueBubbleCrossRatios f y Z σ τ x t.snocNone =
      OnePoint.projDiv
        ↑((C.bubbleNode f).crossRatioNum
          ((C.bubbleNode f).branchMatrix
            (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
              !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) fun o ↦ o.elim (τ f) τ)
          (fun o ↦ o.elim ![1, 1] (C.reglueMarks y x)) (some u) t.snocNone)
        ↑((C.bubbleNode f).crossRatioDen
          ((C.bubbleNode f).branchMatrix
            (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
              !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) fun o ↦ o.elim (τ f) τ)
          (fun o ↦ o.elim ![1, 1] (C.reglueMarks y x)) (some u) t.snocNone) := by
  -- The quadruple is computed on `some u`: the marks of `t` project onto it at distinct points.
  have hu : some u = (C.bubbleNode f).crossRatioComponent t.snocNone := by
    refine (C.bubbleNode f).eq_crossRatioComponent_iff.2 ?_
    simpa only [Function.Embedding.snocNone_zero, Function.Embedding.snocNone_one,
      Function.Embedding.snocNone_two, pointToward_bubbleNode_some_some] using
      Fin.injective_three_iff.1 ht
  rw [reglueBubbleCrossRatios_def, branchCrossRatios_def]
  beta_reduce
  rw [← hu]

/-- **At a staying node, a quadruple across the node has cross ratio `∞`.** Let `e` be a branch
whose node stays (`τ e.1 = 0`), and let three labels `t` have marks that project onto the target
of `e` at pairwise distinct points, the mark of `t 2` lying beyond the reverse of `e`. Then the
cross ratio of the regluing with the extra point at the node `e.1`, at the quadruple
`t.snocNone`, is `∞`. -/
theorem reglueBubbleCrossRatios_snocNone_eq_infty {e : (serreGraph C.data).E}
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    {τ : C.Flag → ℂ} (hτ : τ e.1 = 0) (x : M → Fin 2 → ℂ) {t : Fin 3 ↪ K ⊕ M}
    (ht : Function.Injective fun l ↦ C.pointToward ((serreGraph C.data).tgt e) (t l))
    (hk : (serreGraph C.data).Crosses ((serreGraph C.data).tgt e) (C.marking.point (t 2)).1
      ((serreGraph C.data).rev e)) :
    C.reglueBubbleCrossRatios e.1 y Z σ τ x t.snocNone = ∞ := by
  obtain ⟨f, b⟩ := e
  set u' : C.V := (serreGraph C.data).tgt (f, b)
  set r := (serreGraph C.data).rev (f, b)
  -- The branch `d` of `C.bubbleNode f` from `some u'` that lies on `r`; its node stays.
  set d := (C.bubbleNodeDartEquiv f).symm (.inl r)
  have hτd : (fun o : Option C.Flag ↦ o.elim (τ f) τ) d.1 = 0 := by
    by_cases hr : r = (f, true)
    · rw [show d = (none, true) by simp only [d, hr, C.bubbleNodeDartEquiv_symm_inl_self_true f]]
      exact hτ
    · rw [show d = (some r.1, r.2) from C.bubbleNodeDartEquiv_symm_inl_of_ne f r.1 r.2 hr]
      exact hτ
  -- The mark of `t 2` and the new mark both lie beyond `d`.
  have hkd : (serreGraph (C.bubbleNodeData f)).Crosses (some u')
      ((C.bubbleNode f).marking.point (some (t 2))).1 d := by
    rw [bubbleNode_marking, bubbleNodeMarking_point_some, toOptionSigma_fst]
    exact crosses_bubbleNodeData_some_some_iff.2 hk
  have hnd : (serreGraph (C.bubbleNodeData f)).Crosses (some u')
      ((C.bubbleNode f).marking.point none).1 d := by
    rw [bubbleNode_marking, bubbleNodeMarking_point_none]
    refine crosses_bubbleNodeData_some_none_iff.2 ?_
    have hc := SerreGraph.crosses_src_tgt (C.isTree.isAcyclic.src_ne_tgt r)
    simp only [r, u', SerreGraph.src_rev, SerreGraph.tgt_rev] at hc ⊢
    cases b
    · exact Or.inl (by rwa [serreGraph_src_false] at hc)
    · exact Or.inr (by rwa [serreGraph_src_true] at hc)
  rw [C.reglueBubbleCrossRatios_snocNone_eq_projDiv f y Z σ τ x ht,
    OnePoint.coe_projDiv_coe_eq_infty_iff, crossRatioDen_def,
    Function.Embedding.snocNone_two, Function.Embedding.snocNone_three]
  exact mul_eq_zero_of_right _ ((C.bubbleNode f).det_markVector_eq_zero_of_crosses _
    (fun w ↦ (C.bubbleNode f).exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero _ _ hτd w)
    hkd hnd)

end TreeCurve

end SymplecticGeometry.StableCurve

end
