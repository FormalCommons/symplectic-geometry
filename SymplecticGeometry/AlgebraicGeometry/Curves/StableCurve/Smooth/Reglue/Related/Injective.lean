/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Independent
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Class

/-!
# The plumbed coordinates are injective off the cores

Let `C` be a tree of spheres with invertible matrices `Z e` of Möbius coordinates at the branches
`e` of its nodes and homogeneous coordinates `y` of its special points. For node positions `σ`
and gluing parameters `τ`, write `Ẑ e = Z e * !![1, σ e; 0, 1]` and `T v v'` for the transition
matrix of the branch matrices of the `Ẑ e`, which carries homogeneous coordinates on the
component `v'` to those on `v`.

Suppose that, in the coordinates `Z e`, the closed discs of radius `2` about the flag points are
pairwise disjoint on each component and miss its marks, as the coordinates of a gluing chart do
(`CurveChart.BranchCoordinates` in `design/stable-curves.md`). Then for `((σ, τ), x)` near
`((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, two different points `w` and `w'` of the plumbed
domains of `v` and of `v'`, at no node that stays, with `T v v' *ᵥ w'` a multiple of `w`, lie on
the two ends of a branch over a glued node and are related by the plumbing there
(`TreeCurve.eventually_exists_regluePlumbingRel_of_det_eq_zero`). The neighbourhood does not
depend on the points.

Near `((0, 0), x₀)` the discs of radius `1` fit the necks of the moved coordinates
(`TreeCurve.eventually_neckDiscs_reglue`). If every node that the path from `v` to `v'` crosses is
glued, `TreeCurve.NeckDiscs.exists_regluePlumbingRel_of_det_eq_zero` gives the branch. Otherwise
the path crosses a node that stays, and `TreeCurve.det_transitionMatrix_mulVec_ne_zero_of_crosses`
says that `T v v' *ᵥ w'` and `w` are independent, which is excluded.

Without the condition on the discs of radius `2` the statement fails: a disc of the coordinate at
one branch can then contain the flag point of another branch of its component, and points near
that flag point on two components that are not neighbours have proportional images.

## Main result

* `TreeCurve.eventually_exists_regluePlumbingRel_of_det_eq_zero`: near `((0, 0), x₀)`, two
  different points of the plumbed domains at no node that stays with the same image are related
  by the plumbing at a branch over a glued node.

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

/-- **The plumbed coordinates are injective off the cores.** Let the matrices `Z e` be
invertible, and let the closed discs of radius `2` in the coordinates `Z e` be pairwise disjoint
on each component: `Z e *ᵥ ![u, 1]` and `Z e' *ᵥ ![u', 1]` are independent for branches `e ≠ e'`
on one component and `‖u‖, ‖u'‖ ≤ 2`; and let them miss the marks of their components:
`Z e *ᵥ ![u, 1]` and `y (inr k)` are independent for a mark `k` on the component of `e` and
`‖u‖ ≤ 2`. Then for `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the
following holds. Let `w` in the plumbed domain of `v` and `w'` in that of `v'` be nonzero, at no
node that stays, and different points: `v ≠ v'`, or `w` and `w'` not proportional. If the
transition matrix of the branch matrices of the coordinates `Z e * !![1, σ e; 0, 1]` sends `w'`
to a multiple of `w`, then there is a branch `e` from `v` to `v'` over a glued node at which `w`
and `w'` are related by the plumbing. The neighbourhood does not depend on `v`, `v'`, `w` or
`w'`. -/
theorem eventually_exists_regluePlumbingRel_of_det_eq_zero [Finite M]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (hdet : ∀ e, (Z e).det ≠ 0)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (hdisc : ∀ e e' : (serreGraph C.data).E, e ≠ e' →
      (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1 →
        ∀ u u' : ℂ, ‖u‖ ≤ 2 → ‖u'‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], Z e' *ᵥ ![u', 1]]).det ≠ 0)
    (hmark : ∀ (e : (serreGraph C.data).E) (k : K ⊕ M),
      (C.marking.specialPoint (.inr k)).1 = (C.marking.specialPoint (.inl e)).1 →
        ∀ u : ℂ, ‖u‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], y (.inr k)]).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v v' : C.V) (w w' : Fin 2 → ℂ), w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        w' ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v' → w ≠ 0 → w' ≠ 0 →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w → ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v' w' →
        (v ≠ v' ∨ (of ![w, w']).det ≠ 0) →
        (of ![C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2)
          v v' *ᵥ w', w]).det = 0 →
        ∃ e : (serreGraph C.data).E, (serreGraph C.data).src e = v ∧
          (serreGraph C.data).tgt e = v' ∧ p.1.2 e.1 ≠ 0 ∧
          C.RegluePlumbingRel Z p.1.1 p.1.2 e w w' := by
  filter_upwards [C.eventually_neckDiscs_reglue hdet y hdisc hmark]
    with p hN v v' w w' hw hw' hw₀ hw₀' hn hn' hne hT
  by_cases hcl : ∀ f, (serreGraph C.data).Crosses v v' f → p.1.2 f.1 ≠ 0
  · exact hN.exists_regluePlumbingRel_of_det_eq_zero hcl hw hw' hw₀ hw₀' hne hT
  · obtain ⟨f, hf, hτ⟩ : ∃ f, (serreGraph C.data).Crosses v v' f ∧ p.1.2 f.1 = 0 := by
      simpa using hcl
    exact (det_transitionMatrix_mulVec_ne_zero_of_crosses hN hf hτ hw hw' hn hn' hT).elim

end TreeCurve

end SymplecticGeometry.StableCurve

end
