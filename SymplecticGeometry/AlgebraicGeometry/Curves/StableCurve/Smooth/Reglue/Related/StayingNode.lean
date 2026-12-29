/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.BubbleCrossRatios
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.BubbleMove
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.Data.Subtype
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Points with the same regluing, one of them at a node that stays

Let `C` be a stable tree of spheres with invertible matrices `Z e` of Möbius coordinates at the
branches of its nodes, and `y` homogeneous coordinates of its special points such that two
special points of one component with dependent coordinates are equal, with
`y (inl e) = Z e *ᵥ ![0, 1]`. Assume that the closed discs of radius `2` in the coordinates `Z e`
are pairwise disjoint on each component and miss its marks (`TreeCurve.RadiusTwoDiscs`), and write
`x₀ j = y (inr (inr j))`.

This file proves the case of a node that stays in the converse of
`TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel`: for `((σ, τ), x)` near
`((0, 0), x₀)`, if a nonzero `w` on `v` is at a node that stays, `w' ≠ 0` lies in the plumbed
domain of `v'`, the two points are different, and the regluings with the extra point at them
agree, then `w` and `w'` are the moved flag points of the two branches of one node that stays,
and so are related by the plumbing there
(`TreeCurve.eventually_exists_regluePlumbingRel_of_isAtStayingNode`).

Take the branch `e` on `v` at whose moved flag point `w` lies. If `w'` is at no node that stays,
the two regluings differ (`TreeCurve.eventually_reglueMove_ne_of_isAtStayingNode`). Otherwise
`w'` lies at the moved flag point of a branch `e'` on `v'` whose node stays, and both regluings
are `Subtype.mkD` of the cross ratios `TreeCurve.reglueBubbleCrossRatios` of the trees with a new
sphere at `e.1` and at `e'.1` (`TreeCurve.eventually_reglueMove_eq_mkD_of_branch`), which lie in
`moduliSet` (`TreeCurve.eventually_reglueBubbleCrossRatios_mem_moduliSet`). These differ for
different nodes (`TreeCurve.eventually_reglueBubbleCrossRatios_ne`), so `e'` is `e` or its
reverse. If `e' = e`, then `v' = v` and `w`, `w'` are both proportional to the moved flag point of
`e`, which the hypothesis that the points differ excludes. If `e'` is the reverse of `e`, the two
points are related at the node of `e` (`TreeCurve.regluePlumbingRel_iff_of_eq_zero`).

## Main result

* `TreeCurve.eventually_exists_regluePlumbingRel_of_isAtStayingNode`: near `((0, 0), x₀)`, a
  point at a node that stays and a different point of a plumbed domain with the same regluing are
  related by the plumbing at a branch over a node that stays.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `((0, 0), x₀)`, a point at a node that stays and another point with the same regluing
are related.** Let `C` be stable, let every `Z e` be invertible, and let `y` be homogeneous
coordinates of the special points of `C` such that two special points of one component with
dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed discs of
radius `2` in the coordinates `Z e` be pairwise disjoint on each component and miss its marks
(`TreeCurve.RadiusTwoDiscs`).
For `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`: let `w ≠ 0` on `v` be at a
node that stays, let `w' ≠ 0` be a point of the plumbed domain of `v'`, and let the points be
different: `v ≠ v'`, or `w` and `w'` not proportional. If the regluing with the extra point at `w`
on `v` is the one at `w'` on `v'`, then there is a branch `e` from `v` to `v'` whose node stays
at which `w` and `w'` are related by the plumbing. The neighbourhood does not depend on `v`, `v'`,
`w` or `w'`. -/
theorem eventually_exists_regluePlumbingRel_of_isAtStayingNode [DecidableEq K] [DecidableEq M]
    [Fintype K] [Fintype M] (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v v' : C.V) (w w' : Fin 2 → ℂ), w ≠ 0 → w' ≠ 0 →
        w' ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v' → (v ≠ v' ∨ (of ![w, w']).det ≠ 0) →
        C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w = C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' →
        ∃ e : (serreGraph C.data).E, (serreGraph C.data).src e = v ∧
          (serreGraph C.data).tgt e = v' ∧ p.1.2 e.1 = 0 ∧
          C.RegluePlumbingRel Z p.1.1 p.1.2 e w w' := by
  filter_upwards [C.eventually_reglueMove_ne_of_isAtStayingNode y hy hZ hC hdet hyC hD,
    C.eventually_reglueMove_eq_mkD_of_branch y hy hZ hC,
    C.eventually_reglueBubbleCrossRatios_mem_moduliSet y hy hZ hC hdet,
    C.eventually_reglueBubbleCrossRatios_ne y hy hZ hC]
    with p hne hb hbm hbne v v' w w' hw hw' hwP' hvw hs h
  obtain ⟨e, he, hτ, hd⟩ := (C.isAtStayingNode_def Z p.1.1 p.1.2 v w).1 hs
  by_cases hs' : C.IsAtStayingNode Z p.1.1 p.1.2 v' w'
  swap
  · exact (hne v e he hτ w hw hd v' w' hw' hwP' hs' h).elim
  obtain ⟨e', he', hτ', hd'⟩ := (C.isAtStayingNode_def Z p.1.1 p.1.2 v' w').1 hs'
  -- Both regluings are given by the cross ratios with a new sphere at a node, so the nodes agree.
  have hcr : C.reglueBubbleCrossRatios e.1 y Z p.1.1 p.1.2 p.2 =
      C.reglueBubbleCrossRatios e'.1 y Z p.1.1 p.1.2 p.2 := by
    have h' := congrArg Subtype.val h
    rwa [hb v e he hτ w hw hd, hb v' e' he' hτ' w' hw' hd', Subtype.coe_mkD_of_pos (hbm _),
      Subtype.coe_mkD_of_pos (hbm _)] at h'
  have hee : e.1 = e'.1 := by
    by_contra hee
    exact hbne e.1 e'.1 hee hτ hcr
  rcases serreGraph_eq_or_eq_rev_of_fst_eq hee with rfl | hrev
  · -- The same branch: then `v = v'`, and `w`, `w'` are proportional.
    refine (hvw.resolve_left (not_not.2 (he.symm.trans he'))
      (det_of_eq_zero_of_det_eq_zero hd hd' fun h0 ↦ ?_)).elim
    exact hdet e (exists_mulVec_eq_zero_iff.1 ⟨_, fun h ↦ by simpa using congrFun h 1, h0⟩)
  · -- The reverse branch: the two moved flag points of one node that stays.
    have he'' : e' = (serreGraph C.data).rev e := by rw [hrev, SerreGraph.rev_rev]
    subst he''
    refine ⟨e, (serreGraph_src e).trans he,
      (SerreGraph.src_rev _ e).symm.trans ((serreGraph_src _).trans he'), hτ, ?_⟩
    exact (C.regluePlumbingRel_iff_of_eq_zero hτ (hdet e) (hdet _)).2 ⟨⟨hw, hd⟩, hw', hd'⟩

end TreeCurve

end SymplecticGeometry.StableCurve

end
