/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Separated
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffThick
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Proportional
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Injective
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.StayingNode

/-!
# Points of the plumbed domain with the same regluing are related

Let `C` be a stable tree of spheres with invertible matrices `Z e` of Möbius coordinates at the
branches of its nodes, and `y` homogeneous coordinates of its special points such that two
special points of one component with dependent coordinates are equal, with
`y (inl e) = Z e *ᵥ ![0, 1]`. Assume that the closed discs of radius `2` in the coordinates `Z e`
are pairwise disjoint on each component and miss its marks (`TreeCurve.RadiusTwoDiscs`), and write
`x₀ j = y (inr (inr j))`.

This file proves the converse of `TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel`: for
`((σ, τ), x)` near `((0, 0), x₀)`, two different nonzero points of the plumbed domains of their
components with the same regluing `TreeCurve.reglueMove` are related by the plumbing at a branch
between their components (`TreeCurve.eventually_exists_regluePlumbingRel_of_reglueMove_eq`). With
the forward direction this gives one equivalence
(`TreeCurve.eventually_reglueMove_eq_iff_exists_regluePlumbingRel`), in the form that the field
`glue_eq_glue_iff` of `CurveChart.Regluing` (`StableMap/GluingChart.lean`) asks for. In both, one
neighbourhood serves for all points.

For two points at no node that stays, the regluing at each has the cross ratios
`TreeCurve.reglueMoveCrossRatios` of the regluing at that point
(`TreeCurve.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain`), so equal regluings have
equal cross ratios. Then the transported vectors are proportional
(`TreeCurve.eventually_det_transitionMatrix_mulVec_eq_zero_of_reglueMoveCrossRatios_eq`), and the
points are related at a glued node (`TreeCurve.eventually_exists_regluePlumbingRel_of_det_eq_zero`).
If one of the points is at a node that stays,
`TreeCurve.eventually_exists_regluePlumbingRel_of_isAtStayingNode` applies, to the pair or to the
pair in the other order.

The forward direction `TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel` asks for separated
branch coordinates (`TreeCurve.BranchCoordsSeparated`), which follow from
`TreeCurve.RadiusTwoDiscs` (`TreeCurve.RadiusTwoDiscs.branchCoordsSeparated`), and asks nothing of
the nodes that stay. So the equivalence needs no condition on `Z` beyond `TreeCurve.RadiusTwoDiscs`
and no neighbourhood smaller than those of its two directions.

## Main results

* `TreeCurve.eventually_exists_regluePlumbingRel_of_reglueMove_eq_of_not_isAtStayingNode`: near
  `((0, 0), x₀)`, two different nonzero points of the plumbed domains at no node that stays with
  the same regluing are related by the plumbing at a branch over a glued node.
* `TreeCurve.eventually_exists_regluePlumbingRel_of_reglueMove_eq`: near `((0, 0), x₀)`, two
  different nonzero points of the plumbed domains with the same regluing are related by the
  plumbing at a branch between their components.
* `TreeCurve.eventually_reglueMove_eq_iff_exists_regluePlumbingRel`: near `((0, 0), x₀)`, two
  different nonzero points of the plumbed domains have the same regluing exactly when they are
  related by the plumbing at a branch between their components.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (C : TreeCurve (K ⊕ M))
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `((0, 0), x₀)`, points of the plumbed domains at no node that stays with the same
regluing are related at a glued node.** Let `C` be stable, let every `Z e` be invertible, and let
`y` be homogeneous coordinates of the actual special points of `C` (`hyC`) such that two special
points of one component with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`.
Let the closed discs of radius `2` in the coordinates `Z e` be pairwise disjoint on each
component and miss its marks (`TreeCurve.RadiusTwoDiscs`). For `((σ, τ), x)` near `((0, 0), x₀)`,
where `x₀ j = y (inr (inr j))`: let `w ≠ 0` be in the plumbed domain of `v` and `w' ≠ 0` in that
of `v'`, neither at a node that stays, and let the points be different: `v ≠ v'`, or `w` and `w'`
not proportional. If the regluing with the extra point at `w` on `v` is the one at `w'` on `v'`,
then there is a branch `e` from `v` to `v'` over a glued node at which `w` and `w'` are related by
the plumbing. The neighbourhood does not depend on `v`, `v'`, `w` or `w'`. -/
theorem eventually_exists_regluePlumbingRel_of_reglueMove_eq_of_not_isAtStayingNode
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v v' : C.V) (w w' : Fin 2 → ℂ), w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        w' ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v' → w ≠ 0 → w' ≠ 0 →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w → ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v' w' →
        (v ≠ v' ∨ (of ![w, w']).det ≠ 0) →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w = C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' →
        ∃ e : (serreGraph C.data).E, (serreGraph C.data).src e = v ∧
          (serreGraph C.data).tgt e = v' ∧ p.1.2 e.1 ≠ 0 ∧
          C.RegluePlumbingRel Z p.1.1 p.1.2 e w w' := by
  filter_upwards [C.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain y hy hZ hC hdet
      hyC hD.branchCoordsSeparated,
    C.eventually_det_transitionMatrix_mulVec_eq_zero_of_reglueMoveCrossRatios_eq y hy hZ hC hdet,
    C.eventually_exists_regluePlumbingRel_of_det_eq_zero hdet y hD]
    with p hm hprop hinj v v' w w' hwP hwP' hw hw' hn hn' hne h
  obtain ⟨z, hz⟩ := C.marking.nonempty_compl_specialPoints v
  obtain ⟨z', hz'⟩ := C.marking.nonempty_compl_specialPoints v'
  -- Both regluings have the cross ratios of the regluing at their points, so these agree.
  have hc : C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w =
      C.reglueMoveCrossRatios hz' y Z p.1.1 p.1.2 p.2 w' := by
    rw [← hm v w hw hwP hn z hz, ← hm v' w' hw' hwP' hn' z' hz', h]
  exact hinj v v' w w' hwP hwP' hw hw' hn hn' hne (hprop hz hz' hc)

include hy hZ in
/-- **Near `((0, 0), x₀)`, points of the plumbed domains with the same regluing are related.**
Let `C` be stable, let every `Z e` be invertible, and let `y` be homogeneous coordinates of the
actual special points of `C` (`hyC`) such that two special points of one component with
dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed discs of
radius `2` in the coordinates `Z e` be pairwise disjoint on each component and miss its marks
(`TreeCurve.RadiusTwoDiscs`). For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`: let `w ≠ 0` be in the plumbed domain of `v` and `w' ≠ 0` in that of
`v'`, and let the points be different: `v ≠ v'`, or `w` and `w'` not proportional. If the
regluing with the extra point at `w` on `v` is the one at `w'` on `v'`, then there is a branch
`e` from `v` to `v'` at which `w` and `w'` are related by the plumbing. The neighbourhood does not
depend on `v`, `v'`, `w` or `w'`. -/
theorem eventually_exists_regluePlumbingRel_of_reglueMove_eq (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v v' : C.V) (w w' : Fin 2 → ℂ), w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        w' ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v' → w ≠ 0 → w' ≠ 0 →
        (v ≠ v' ∨ (of ![w, w']).det ≠ 0) →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w = C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' →
        ∃ e : (serreGraph C.data).E, (serreGraph C.data).src e = v ∧
          (serreGraph C.data).tgt e = v' ∧ C.RegluePlumbingRel Z p.1.1 p.1.2 e w w' := by
  filter_upwards [C.eventually_exists_regluePlumbingRel_of_reglueMove_eq_of_not_isAtStayingNode
      y hy hZ hC hdet hyC hD,
    C.eventually_exists_regluePlumbingRel_of_isAtStayingNode y hy hZ hC hdet hyC hD]
    with p hg hs v v' w w' hwP hwP' hw hw' hne h
  by_cases hn : C.IsAtStayingNode Z p.1.1 p.1.2 v w
  · obtain ⟨e, hv, hv', -, hr⟩ := hs v v' w w' hw hw' hwP' hne hn h
    exact ⟨e, hv, hv', hr⟩
  by_cases hn' : C.IsAtStayingNode Z p.1.1 p.1.2 v' w'
  · -- Apply the case of a node that stays to the pair in the other order.
    have hne' : v' ≠ v ∨ (of ![w', w]).det ≠ 0 := by
      refine hne.imp Ne.symm fun hd hd' ↦ hd ?_
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one] at hd' ⊢
      linear_combination -hd'
    obtain ⟨e, hv, hv', -, hr⟩ := hs v' v w' w hw' hw hwP hne' hn' h.symm
    exact ⟨(serreGraph C.data).rev e, (SerreGraph.src_rev _ e).trans hv',
      (SerreGraph.tgt_rev _ e).trans hv, C.regluePlumbingRel_rev_iff.2 hr⟩
  obtain ⟨e, hv, hv', -, hr⟩ := hg v v' w w' hwP hwP' hw hw' hn hn' hne h
  exact ⟨e, hv, hv', hr⟩

include hy hZ in
/-- **Near `((0, 0), x₀)`, two points of the plumbed domains have the same regluing exactly when
they are related.** Let `C` be stable, let every `Z e` be invertible, and let `y` be homogeneous
coordinates of the actual special points of `C` (`hyC`) such that two special points of one
component with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed
discs of radius `2` in the coordinates `Z e` be pairwise disjoint on each component and miss its
marks (`TreeCurve.RadiusTwoDiscs`). For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`: let `w ≠ 0` be in the plumbed domain of `v` and `w' ≠ 0` in that of
`v'`, and let the points be different: `v ≠ v'`, or `w` and `w'` not proportional. Then the
regluing with the extra point at `w` on `v` is the one at `w'` on `v'` if and only if there is a
branch `e` from `v` to `v'` at which `w` and `w'` are related by the plumbing. The neighbourhood
does not depend on `v`, `v'`, `w` or `w'`. -/
theorem eventually_reglueMove_eq_iff_exists_regluePlumbingRel (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v v' : C.V) (w w' : Fin 2 → ℂ), w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        w' ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v' → w ≠ 0 → w' ≠ 0 →
        (v ≠ v' ∨ (of ![w, w']).det ≠ 0) →
        (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w = C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' ↔
          ∃ e : (serreGraph C.data).E, (serreGraph C.data).src e = v ∧
            (serreGraph C.data).tgt e = v' ∧ C.RegluePlumbingRel Z p.1.1 p.1.2 e w w') := by
  filter_upwards [C.eventually_exists_regluePlumbingRel_of_reglueMove_eq y hy hZ hC hdet hyC hD,
    C.eventually_reglueMove_eq_of_regluePlumbingRel y hy hZ hC hdet hyC hD.branchCoordsSeparated]
    with p hc hf v v' w w' hwP hwP' hw hw' hne
  exact ⟨hc v v' w w' hwP hwP' hw hw' hne, fun ⟨e, hv, hv', hr⟩ ↦ hf v v' e hv hv' w w' hr⟩

end TreeCurve

end SymplecticGeometry.StableCurve

end
