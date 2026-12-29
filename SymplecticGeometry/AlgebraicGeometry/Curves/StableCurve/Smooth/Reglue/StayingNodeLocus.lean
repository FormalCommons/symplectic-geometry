/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree

/-!
# Regluing with an extra point at a node that stays lands in the node locus

Let `C` be a stable tree of spheres with node positions `σ` and gluing parameters `τ`. When the
extra point `w` on a component `v` sits at the moved flag point of a branch `e` whose node stays
(`τ e.1 = 0`, `TreeCurve.IsAtStayingNode`), the regluing with an extra point
`TreeCurve.reglueMove` is computed from the tree `C.bubbleNode e.1` with a new sphere at the node,
both of whose nodes get the gluing parameter `τ e.1 = 0`
(`TreeCurve.eventually_reglueMove_eq_mkD_of_branch`). This file shows that its value then lies in
the node locus of the universal curve.

On the new sphere of `C.bubbleNode f`, the new mark sits at `1`, and each old mark projects to
`0` or to `∞`, according to the side of `f` on which it lies. When both nodes of the new sphere
have gluing parameter `0`, their branch matrices have rank one
(`TreeCurve.exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero`), so two old marks on the same
side have dependent vectors on the new sphere (`TreeCurve.det_markVector_eq_zero_of_crosses`). At
a quadruple `(none, b, a, a')` with `a`, `a'` on one side and `b` on the other, the cross ratio of
the plumbing is read on the new sphere, its denominator vanishes, and so it is `∞`. With the sides
of `f` as the two sets of labels, each holding at least two labels as `C` is stable, the cross
ratios of the plumbing lie in the node locus whenever they lie in `moduliSet`
(`TreeCurve.branchCrossRatios_bubbleNode_mem_nodeLocus`). This needs no closeness to the base
parameters.

Near `((0, 0), x₀)` the cross ratios of `C.bubbleNode f` lie in `moduliSet` for every node `f`
(`TreeCurve.eventually_reglueBubbleCrossRatios_mem_moduliSet`), which gives the statement for
every component and every point at a node that stays at once
(`TreeCurve.eventually_forall_reglueMove_mem_nodeLocus`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.branchCrossRatios_bubbleNode_mem_nodeLocus`: when both
  nodes of the new sphere of `C.bubbleNode f` have gluing parameter `0`, the cross ratios of the
  plumbing lie in the node locus.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_forall_reglueMove_mem_nodeLocus`: near
  `((0, 0), x₀)`, the regluing with an extra point at a node that stays lies in the node locus,
  for every component and every nonzero point at a node that stays.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Filter Topology TauCeti NodalGluing OnePoint
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

/-- **Gluing neither node of the new sphere keeps the new mark in the node locus.** Let `C` be a
stable tree of spheres and `f` a node of `C`. For any coordinate matrices `Z'`, node positions
`σ'` and coordinates `m` of the marks of `C.bubbleNode f`, and gluing parameters `τ'` that vanish
at both nodes `none` and `some f` of the new sphere, the cross ratios of the plumbing lie in the
node locus `nodeLocus L` whenever they lie in `moduliSet (Option L)`: the labels split by the side
of `f` on which their marks lie. -/
theorem branchCrossRatios_bubbleNode_mem_nodeLocus {L : Type*} [Fintype L] {C : TreeCurve L}
    (hC : C.IsStable) (f : C.Flag)
    (Z' : (serreGraph (C.bubbleNode f).data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ' : (serreGraph (C.bubbleNode f).data).E → ℂ) {τ' : (C.bubbleNode f).Flag → ℂ}
    (m : Option L → Fin 2 → ℂ) (hτ₀ : τ' none = 0) (hτ₁ : τ' (Option.some f) = 0)
    (h : (C.bubbleNode f).branchCrossRatios Z' σ' τ' m ∈ moduliSet (Option L)) :
    (⟨_, h⟩ : Moduli (Option L)) ∈ nodeLocus L := by
  set M := (C.bubbleNode f).branchMatrix (fun e ↦ Z' e * !![1, σ' e; 0, 1]) τ'
  -- The labels whose marks project to `0` on the new sphere; the others project to `∞`.
  obtain ⟨A, hA⟩ : ∃ A : Set L, ∀ j, j ∈ A ↔
      (C.bubbleNode f).pointToward none (Option.some j) = ((0 : ℂ) : OnePoint ℂ) :=
    ⟨_, fun _ ↦ Set.mem_ofPred⟩
  have h0 : ((0 : ℂ) : OnePoint ℂ) ≠ ∞ := coe_ne_infty 0
  have hside (j : L) : j ∉ A ↔ (C.bubbleNode f).pointToward none (Option.some j) = ∞ := by
    rcases pointToward_bubbleNode_none_some_eq_zero_or_eq_infty f j with hj | hj <;>
      simp [hA, hj, h0, h0.symm]
  -- The marks of `A` lie beyond the branch `(some f, true)` out of the new sphere, the others
  -- beyond `(none, false)`.
  have hs₁ := serreGraph_src_bubbleNodeData_some_self_true C f
  have hs₂ := serreGraph_src_bubbleNodeData_none_false C f
  have hcross₁ {j : L} (hj : j ∈ A) : (serreGraph (C.bubbleNode f).data).Crosses none
      ((C.bubbleNode f).marking.point (Option.some j)).1 (Option.some f, true) := by
    refine (pointToward_eq_flagPoint_iff hs₁).1 ?_
    rw [flagPoint_true]
    exact ((hA j).1 hj).trans (congrArg Sigma.snd (sndPoint_bubbleNodeData_some_self C f)).symm
  have hcross₂ {j : L} (hj : j ∉ A) : (serreGraph (C.bubbleNode f).data).Crosses none
      ((C.bubbleNode f).marking.point (Option.some j)).1 (none, false) := by
    refine (pointToward_eq_flagPoint_iff hs₂).1 ?_
    rw [flagPoint_false]
    exact ((hside j).1 hj).trans (congrArg Sigma.snd (fstPoint_bubbleNodeData_none C f)).symm
  -- Two marks on the same side have dependent vectors on the new sphere, since the branch
  -- matrices toward both sides have rank one.
  have hdep {a a' : L} (ha : a' ∈ A ↔ a ∈ A) :
      (Matrix.of ![(C.bubbleNode f).markVector M m none (Option.some a),
        (C.bubbleNode f).markVector M m none (Option.some a')]).det = 0 := by
    by_cases haA : a ∈ A
    · exact (C.bubbleNode f).det_markVector_eq_zero_of_crosses m
        ((C.bubbleNode f).exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero Z' σ' hτ₁)
        (hcross₁ haA) (hcross₁ (ha.2 haA))
    · exact (C.bubbleNode f).det_markVector_eq_zero_of_crosses m
        ((C.bubbleNode f).exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero Z' σ' hτ₀)
        (hcross₂ haA) (hcross₂ (mt ha.1 haA))
  refine mem_nodeLocus_iff.2 ⟨A, ?_, ?_, fun b a a' hba hba' haa' ha hb ↦ ?_⟩
  · -- Two marks lie beyond the branch `(f, true)` of `C`.
    obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC (f, true)
    rw [serreGraph_src_true] at hi hj
    exact ⟨i, (hA i).2 (pointToward_bubbleNode_none_some_of_crosses_true hi), j,
      (hA j).2 (pointToward_bubbleNode_none_some_of_crosses_true hj), hij⟩
  · -- Two marks lie beyond the branch `(f, false)` of `C`.
    obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_crosses hC (f, false)
    rw [serreGraph_src_false] at hi hj
    exact ⟨i, (hside i).2 (pointToward_bubbleNode_none_some_of_crosses_false hi), j,
      (hside j).2 (pointToward_bubbleNode_none_some_of_crosses_false hj), hij⟩
  -- The cross ratio is read on the new sphere, where the marks of `none`, `b` and `a` project
  -- to distinct points, and its denominator vanishes.
  have hab : (C.bubbleNode f).pointToward none (Option.some b) ≠
      (C.bubbleNode f).pointToward none (Option.some a) := by
    by_cases haA : a ∈ A
    · rw [(hside b).1 (fun hbA ↦ hb.1 hbA haA), (hA a).1 haA]
      exact h0.symm
    · rw [(hA b).1 (hb.2 haA), (hside a).1 haA]
      exact h0
  rw [Subtype.coe_mk, (C.bubbleNode f).branchCrossRatios_eq_projDiv Z' σ' τ' m (v := none)
    (by simpa only [coe_optionQuad, Matrix.cons_val] using
      ⟨pointToward_bubbleNode_none_none_ne_none_some f b,
        pointToward_bubbleNode_none_none_ne_none_some f a, hab⟩),
    coe_projDiv_coe_eq_infty_iff, crossRatioDen_def]
  simp only [coe_optionQuad, Matrix.cons_val]
  exact mul_eq_zero_of_right _ (hdep ha)

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (C : TreeCurve (K ⊕ M)) {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The regluing with an extra point at a node that stays lies in the node locus, uniformly in
the point.** Let `C` be stable, let the matrices `Z e` be invertible, and let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, with
`y (inl e) = Z e *ᵥ ![0, 1]`. Then for `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0` at a node that stays
(`TreeCurve.IsAtStayingNode`), `C.reglueMove hC y Z σ τ x v w` lies in the node locus of the
universal curve. -/
theorem eventually_forall_reglueMove_mem_nodeLocus (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w ∈ nodeLocus (K ⊕ M) := by
  filter_upwards [C.eventually_reglueMove_eq_mkD_of_branch y hy hZ hC,
    C.eventually_reglueBubbleCrossRatios_mem_moduliSet y hy hZ hC hdet] with p he hm v w hw hst
  obtain ⟨e, hev, hτ, hd⟩ := (C.isAtStayingNode_def Z p.1.1 p.1.2 v w).1 hst
  rw [he v e hev hτ w hw hd, Subtype.mkD_of_pos (hm e.1)]
  -- The regluing is given by the plumbing of `C.bubbleNode e.1` with gluing parameter
  -- `τ e.1 = 0` at both nodes of the new sphere.
  have h := hm e.1
  rw [reglueBubbleCrossRatios_def] at h
  have hn := branchCrossRatios_bubbleNode_mem_nodeLocus hC e.1 _ _ _ hτ hτ h
  simpa only [reglueBubbleCrossRatios_def] using hn

end TreeCurve

end SymplecticGeometry.StableCurve

end
