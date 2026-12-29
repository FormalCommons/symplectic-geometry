/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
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

The same quadruple tells two nodes apart near the base parameters `((0, 0), x₀)`. Let `f ≠ f'`
with `τ f = 0`. In a tree, one branch `r` of `f` has neither end of `f'` beyond it
(`TauCeti.SerreGraph.IsTree.exists_not_crosses_src_and_not_crosses_tgt`); take three marks seen
at distinct points of `u' = src r`, the third beyond `r`. At `f` the cross ratio of these marks
and the new mark is `∞`, by the above for the reverse of `r`. In `C.bubbleNode f'` the new mark
is not beyond the branch on `r`, so the third mark and the new mark project onto `some u'` at
distinct points. At the base parameters of `C.bubbleNode f'`, marks with distinct projections have
independent vectors (`TreeCurve.det_markVector_branchMatrix_zero_ne_zero'`), so near them the
denominator does not vanish and the cross ratio at `f'` is finite.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueBubbleCrossRatios_snocNone_eq_projDiv`: when
  three marks project onto a component `u` at distinct points, the cross ratio of these marks
  followed by the new mark is the quotient of the numerator by the denominator on `some u`.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueBubbleCrossRatios_snocNone_eq_infty`: at a node
  that stays, the cross ratio of three marks seen at distinct points of the target of a branch of
  that node, the third beyond its reverse, followed by the new mark, is `∞`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueBubbleCrossRatios_snocNone_ne_infty`:
  near `((0, 0), x₀)`, the cross ratio of three marks seen at distinct points of a component `u`,
  followed by the new mark, is finite when the third mark and the new mark are seen at distinct
  points of `some u`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueBubbleCrossRatios_ne`: near
  `((0, 0), x₀)`, the cross ratios with the new mark at a staying node `f` and at another node
  `f'` differ.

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

section Ne

open Filter Topology

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `((0, 0), x₀)`, three marks seen at distinct points of `u`, and the new mark seen
apart from the third, have a finite cross ratio.** Let `y` be homogeneous coordinates of the
special points such that two distinct special points of one component have independent
coordinates, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the marks of the labels `t 0`, `t 1`, `t 2`
project onto the component `u` at pairwise distinct points, and let the marks `some (t 2)` and
`none` of `C.bubbleNode f` project onto `some u` at distinct points. Then for `((σ, τ), x)` near
`((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the cross ratio of the regluing with the extra
point at the node `f`, at the quadruple `t.snocNone`, is finite. -/
theorem eventually_reglueBubbleCrossRatios_snocNone_ne_infty (f : C.Flag) {u : C.V}
    {t : Fin 3 ↪ K ⊕ M} (ht : Function.Injective fun l ↦ C.pointToward u (t l))
    (hn : (C.bubbleNode f).pointToward (some u) (some (t 2)) ≠
      (C.bubbleNode f).pointToward (some u) none) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      C.reglueBubbleCrossRatios f y Z p.1.1 p.1.2 p.2 t.snocNone ≠ ∞ := by
  set C' := C.bubbleNode f
  have hy' := eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ
  have hZ' := bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l)
  -- At the base parameters of `C'`, both factors of the denominator on `some u` are nonzero.
  have hM : Continuous fun P : (((serreGraph C'.data).E → ℂ) × (C'.Flag → ℂ)) ×
      (Option (K ⊕ M) → Fin 2 → ℂ) ↦
      C'.branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, P.1.1 e; 0, 1]) P.1.2 :=
    (C'.continuous_branchMatrix_moved _).comp continuous_fst
  have h01 := C'.eventually_det_markVector_ne_zero hM continuous_snd (v := some u)
    (i := some (t 0)) (j := some (t 1))
    (p₀ := ((0, 0), fun o ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr o))) (by
      simpa only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, branchMatrix_mul_one_fin_two] using
        C'.det_markVector_branchMatrix_zero_ne_zero' _ hy' hZ'
          (by rw [pointToward_bubbleNode_some_some, pointToward_bubbleNode_some_some]
              exact ht.ne zero_ne_one))
  have h23 := C'.eventually_det_markVector_ne_zero hM continuous_snd (v := some u)
    (i := some (t 2)) (j := none)
    (p₀ := ((0, 0), fun o ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr o))) (by
      simpa only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, branchMatrix_mul_one_fin_two] using
        C'.det_markVector_branchMatrix_zero_ne_zero' _ hy' hZ' hn)
  filter_upwards [(C.tendsto_reglueBubbleParams Z y f).eventually (h01.and h23)] with p hp
  rw [C.reglueBubbleCrossRatios_snocNone_eq_projDiv f y Z p.1.1 p.1.2 p.2 ht, Ne,
    OnePoint.coe_projDiv_coe_eq_infty_iff, crossRatioDen_def, Function.Embedding.snocNone_zero,
    Function.Embedding.snocNone_one, Function.Embedding.snocNone_two,
    Function.Embedding.snocNone_three]
  exact mul_ne_zero hp.1 hp.2

include hy hZ in
/-- **Near `((0, 0), x₀)`, different nodes give different cross ratios with the new mark at a
staying node.** Let `C` be stable and let `y` be homogeneous coordinates of the special points
such that two distinct special points of one component have independent coordinates, with
`y (inl e) = Z e *ᵥ ![0, 1]`. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, and for nodes `f ≠ f'` such that `f` stays (`τ f = 0`), the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the tree with a new sphere at `f` and at `f'` differ. The
neighbourhood does not depend on `f` or `f'`. -/
theorem eventually_reglueBubbleCrossRatios_ne [Fintype K] [Fintype M] (hC : C.IsStable) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ f f' : C.Flag, f ≠ f' → p.1.2 f = 0 →
        C.reglueBubbleCrossRatios f y Z p.1.1 p.1.2 p.2 ≠
          C.reglueBubbleCrossRatios f' y Z p.1.1 p.1.2 p.2 := by
  refine eventually_all.2 fun f ↦ eventually_all.2 fun f' ↦ ?_
  by_cases hff : f = f'
  · exact Eventually.of_forall fun _ h ↦ absurd hff h
  -- A branch `r` of `f` beyond which neither end of `f'` lies, seen from its source `u'`.
  obtain ⟨r, hr, hs, ht⟩ := C.isTree.exists_not_crosses_src_and_not_crosses_tgt
    (d := (f', false)) (e := (f, false)) (fun h ↦ hff (congrArg Prod.fst h).symm)
    (fun h ↦ hff (by simpa only [serreGraph_rev_fst] using (congrArg Prod.fst h).symm))
  have hr₁ : ((serreGraph C.data).rev r).1 = f := by
    rw [serreGraph_rev_fst]
    rcases hr with rfl | rfl
    exacts [rfl, serreGraph_rev_fst _]
  rw [serreGraph_src_false] at hs
  rw [serreGraph_tgt_false] at ht
  set u' := (serreGraph C.data).src r
  -- Marks `i`, `j` and `k` seen at distinct points of `u'`, the mark of `k` beyond `r`.
  obtain ⟨i, j, hij, hi, hj⟩ := exists_pointToward_ne_ne hC u' (flagPoint C.data r).2
  obtain ⟨k, -, -, hk, -⟩ := exists_crosses_pointToward_ne hC r
  have hkf := (pointToward_eq_flagPoint_iff (rfl : (serreGraph C.data).src r = u')).2 hk
  have hinj : Function.Injective fun l ↦ C.pointToward u' (![i, j, k] l) :=
    Fin.injective_three_iff.2 ⟨hij, hkf ▸ hi, hkf ▸ hj⟩
  set t : Fin 3 ↪ K ⊕ M := ⟨![i, j, k], hinj.of_comp⟩
  have ht' : Function.Injective fun l ↦ C.pointToward u' (t l) := by
    simpa only [t, Function.Embedding.coeFn_mk] using hinj
  have ht₂ : t 2 = k := by
    simp only [t, Function.Embedding.coeFn_mk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  -- On `C.bubbleNode f'`, the new mark is not beyond the branch `d` on `r`, unlike the mark of `k`.
  set C' := C.bubbleNode f'
  set d := (C.bubbleNodeDartEquiv f').symm (.inl r)
  have hsd : (serreGraph C'.data).src d = some u' := by
    rw [bubbleNode_data, src_bubbleNodeDartEquiv_symm_inl, ← serreGraph_src]
  have hkd : (serreGraph C'.data).Crosses (some u') (C'.marking.point (some (t 2))).1 d := by
    rw [bubbleNode_marking, bubbleNodeMarking_point_some, toOptionSigma_fst, ht₂]
    exact crosses_bubbleNodeData_some_some_iff.2 hk
  have hnd : ¬(serreGraph C'.data).Crosses (some u') (C'.marking.point none).1 d := by
    rw [bubbleNode_marking, bubbleNodeMarking_point_none]
    exact fun h ↦ (crosses_bubbleNodeData_some_none_iff.1 h).elim hs ht
  filter_upwards [C.eventually_reglueBubbleCrossRatios_snocNone_ne_infty y hy hZ f' ht'
    (Ne.symm ((C'.pointToward_eq_pointToward_iff_crosses hsd hkd).not.2 hnd))] with p hp _ hτ
  -- With the new mark at `f`, the cross ratio at `t.snocNone` is `∞`; at `f'` it is finite.
  have hinf := C.reglueBubbleCrossRatios_snocNone_eq_infty (e := (serreGraph C.data).rev r) y Z
    p.1.1 (hr₁ ▸ hτ) p.2 (t := t) (by rwa [SerreGraph.tgt_rev])
    (by rwa [SerreGraph.tgt_rev, SerreGraph.rev_rev, ht₂])
  rw [hr₁] at hinf
  exact fun h ↦ hp (h ▸ hinf)

end Ne

end TreeCurve

end SymplecticGeometry.StableCurve

end
