/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CodimensionOnePair
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence

/-!
# The incidence map as the connecting morphism of a triple of subcomplexes

Let `t < s` be strata of a cell `X` (`SymplecticGeometry.PLCell`) with `X.dim s = X.dim t + 1`,
and write `K` for the triangulating complex of `X`. The subcomplexes
`N = X.lowerStrataSubcomplex t s` (the union of the subcomplexes of the strata `r < s` with
`r ≠ t`), `L` the boundary subcomplex of the subcomplex of `s`, and `M` the subcomplex of `s` form
a triple `N ≤ L ≤ M`. This file shows that the incidence map
`SymplecticGeometry.PLCell.incidence` is the connecting morphism
`H_{X.dim s}(C(M, L)) ⟶ H_{X.dim t}(C(L, N))` of this triple on relative ordered simplicial
homology, read through the identifications of the orientation modules of `s` and of `t` with
top-degree relative homology (`PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology`) and
followed, for `t`, by the map `C(X.subcomplex t, ∂(X.subcomplex t)) ⟶ C(L, N)` of the inclusions.
The coefficients are moved from `ℤ` to any ring isomorphic to it, such as `ULift ℤ`, by
`PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv`, as in
`SymplecticGeometry.PLCell.orientationEquivSingularHomology`.

On chains, the boundary `∂z` of a relative top cycle `z` of `s` and its part on the faces of `t`,
which is the incidence map applied to `z`, differ by the part of `∂z` on the faces off `t`. These
lie in the boundary subcomplex of `s`, so in the subcomplex of a stratum `r < s`
(`SymplecticGeometry.PLCell.mem_pseudomanifoldBoundary_iff`), with `r ≠ t`; so they lie in `N`.
The general statement, for any such triple in an abstract simplicial complex, is
`PreAbstractSimplicialComplex.triple_δ_relativeTopCyclesEquivHomology`.

## Main results

* `SymplecticGeometry.PLCell.triple_δ_eq_homologyMap_incidence`: the connecting morphism of the
  triple sends the class of `z` to the image of the class of `X.incidence hts hdim z`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (the long exact sequence of a
  triple).
-/

public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex

universe u v

namespace SymplecticGeometry

namespace PLCell

variable {X : PLCell.{u}} {s t : X.Idx}

open Classical in
/-- **The incidence map is the connecting morphism of a triple.** Let `t < s` be strata of a cell
`X` with `X.dim s = X.dim t + 1`, and let `e : ℤ ≃+* R` move the coefficients to a ring `R`. For
the triple `X.lowerStrataSubcomplex t s ≤ ∂(X.subcomplex s) ≤ X.subcomplex s` of subcomplexes of
the triangulating complex, the connecting morphism
`H_{X.dim s}(C(X.subcomplex s, ∂(X.subcomplex s))) ⟶
  H_{X.dim t}(C(∂(X.subcomplex s), X.lowerStrataSubcomplex t s))` sends the top-degree class of
`z : X.orientation s` to the image of the top-degree class of `X.incidence hts hdim z` under the
map of the inclusions `C(X.subcomplex t, ∂(X.subcomplex t)) ⟶
  C(∂(X.subcomplex s), X.lowerStrataSubcomplex t s)`. -/
theorem triple_δ_eq_homologyMap_incidence {R : Type v} [Ring R] (e : ℤ ≃+* R) (hts : t < s)
    (hdim : X.dim s = X.dim t + 1) (z : X.orientation s) :
    ((relativeOrderedSimplicialChainComplexTripleShortComplex_shortExact
        (K := X.triangulation.K) R (X.lowerStrataSubcomplex_le_pseudomanifoldBoundary t s)
        ((X.subcomplex s).pseudomanifoldBoundary_le (X.dim s))).δ (X.dim s) (X.dim t)
        hdim.symm).hom
        (relativeTopCyclesEquivHomology (X.subcomplex_le s)
          (fun _ hσ ↦ (X.isPseudomanifold s).isPure.card_le hσ)
          ((X.subcomplex s).relativeTopCyclesAddEquiv e (X.dim s)
            (LinearEquiv.ofEq _ _ (orientation_def s) z))) =
      (HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexMap R
          (X.subcomplex_le_pseudomanifoldBoundary hts)
          (pseudomanifoldBoundary_le_lowerStrataSubcomplex hts)) (X.dim t)).hom
        (relativeTopCyclesEquivHomology (X.subcomplex_le t)
          (fun _ hσ ↦ (X.isPseudomanifold t).isPure.card_le hσ)
          ((X.subcomplex t).relativeTopCyclesAddEquiv e (X.dim t)
            (LinearEquiv.ofEq _ _ (orientation_def t) (X.incidence hts hdim z)))) :=
  triple_δ_relativeTopCyclesEquivHomology e _ _ hdim.symm _ _ _ _ _
    (fun σ hσ hσt ↦ by
      obtain ⟨r, hrs, hr⟩ := (X.mem_pseudomanifoldBoundary_iff s σ).mp hσ
      exact mem_lowerStrataSubcomplex.mpr ⟨r, hrs, fun hrt ↦ hσt (hrt ▸ hr), hr⟩)
    _ _ (toFinsetFinsupp_incidence hts hdim z)

end PLCell

end SymplecticGeometry

end
