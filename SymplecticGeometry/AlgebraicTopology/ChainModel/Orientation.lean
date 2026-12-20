/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell

/-!
# The orientation module of a stratum of a cell

The **orientation module** `SymplecticGeometry.PLCell.orientation X s` of a stratum `s` of a cell
`X` (`SymplecticGeometry.PLCell`) is the `ℤ`-module of integral relative top cycles of the
subcomplex of `s`, as a pseudomanifold of dimension `X.dim s`
(`PreAbstractSimplicialComplex.relativeTopCycles`): the ordered simplicial chains of degree
`X.dim s`, in Tau Ceti's `TauCeti.orderedSimplicialChainComplex`, whose boundary is supported on
the union of the subcomplexes of the strata below `s`. In dimension `0` these are the `0`-chains
supported on the single vertex of the stratum.

The pseudomanifold conditions in the definition of a cell make it free of rank one. A relative
top cycle spans it exactly when one of its coefficients on a top simplex of the stratum is `±1`;
in positive dimension these generators are the coherent orientations of the subcomplex
(`PreAbstractSimplicialComplex.IsCoherentOrientation`). This is the orientation module from
which the chains of a cell and the incidence signs between its strata are built; it is general
chain-model infrastructure, not tied to circle actions.

For the standard simplex, the orientation module of the face `V` is spanned by the cell of `V`
itself; for the model circle, it is the module of `1`-cycles of the boundary of the standard
`2`-simplex.

## Main definitions

* `SymplecticGeometry.PLCell.orientation`: the orientation module of a stratum of a cell.

## Main results

* `SymplecticGeometry.PLCell.span_singleton_eq_orientation_iff`: the generators of the
  orientation module.
* `SymplecticGeometry.PLCell.finrank_orientation`: the orientation module is free of rank one.
* `SymplecticGeometry.PLCell.simplex_orientation`, `SymplecticGeometry.PLCell.circle_orientation`:
  the orientation modules of the standard simplex and of the model circle.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open PreAbstractSimplicialComplex TauCeti AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-- The **orientation module** of the stratum `s` of a cell `X`: the integral relative top cycles
of the subcomplex of `s`, as a pseudomanifold of dimension `X.dim s`. These are the ordered
simplicial chains of degree `X.dim s` on the subcomplex of `s` whose boundary is supported on the
union of the subcomplexes of the strata below `s`; in dimension `0`, the `0`-chains supported on
the vertex of the stratum. -/
def orientation (s : X.Idx) :
    Submodule ℤ
      (OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)) :=
  (X.subcomplex s).relativeTopCycles ℤ (X.dim s)

variable {X}

theorem orientation_def (s : X.Idx) :
    X.orientation s = (X.subcomplex s).relativeTopCycles ℤ (X.dim s) :=
  (rfl)

/-- A chain of the orientation module of a stratum `s` spans it exactly when its coefficient on
some top simplex of the subcomplex of `s` is a unit, that is `±1`. -/
theorem span_singleton_eq_orientation_iff {s : X.Idx}
    {z : OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)}
    (hz : z ∈ X.orientation s) :
    Submodule.span ℤ {z} = X.orientation s ↔
      ∃ σ : RealizationCell (addSingletons X.triangulation.ι (X.subcomplex s)) (X.dim s),
        σ.val.val ∈ X.subcomplex s ∧ IsUnit (z σ) := by
  rw [orientation_def] at hz ⊢
  exact (X.isPseudomanifold s).span_singleton_eq_relativeTopCycles_iff hz

/-- The orientation module of a stratum is spanned by one nonzero chain. -/
theorem exists_span_singleton_eq_orientation (s : X.Idx) :
    ∃ e ≠ 0, Submodule.span ℤ {e} = X.orientation s := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).exists_span_singleton_eq_relativeTopCycles

/-- The orientation module of a stratum is a free `ℤ`-module. -/
instance free_orientation (s : X.Idx) : Module.Free ℤ (X.orientation s) := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).free_relativeTopCycles

/-- The orientation module of a stratum has rank one. -/
@[simp]
theorem finrank_orientation (s : X.Idx) : Module.finrank ℤ (X.orientation s) = 1 := by
  rw [orientation_def]
  exact (X.isPseudomanifold s).finrank_relativeTopCycles

/-- The orientation module of a stratum is a finitely generated `ℤ`-module. -/
instance finite_orientation (s : X.Idx) : Module.Finite ℤ (X.orientation s) :=
  Module.finite_of_finrank_eq_succ (finrank_orientation s)

/-! ### Examples -/

/-- The orientation module of the face `V` of the standard simplex is spanned by the cell of `V`
itself, with coefficient `1`. -/
theorem simplex_orientation {n : ℕ} (V : (simplex n).Idx) :
    (simplex n).orientation V =
      Submodule.span ℤ {Finsupp.single (simplexTopCell (k := (simplex n).dim V)
        (Nat.sub_add_cancel V.property.card_pos).symm) 1} :=
  -- `(simplex n).subcomplex V` is `simplex V.val` by definition (`simplex_subcomplex`); it is
  -- matched by unification, since a rewrite would change the type of the chains.
  (orientation_def V).trans (span_single_simplexTopCell_eq_relativeTopCycles _).symm

/-- The orientation module of the model circle is the module of integral `1`-cycles of the
boundary of the standard `2`-simplex: its boundary subcomplex is void. -/
theorem circle_orientation (s : circle.Idx) :
    circle.orientation s = LinearMap.ker (OrderedSimplicialChain.boundary ℤ 0) := by
  -- `circle.dim s` is `0 + 1` by definition (`circle_dim`); it is matched by unification, since a
  -- rewrite would change the type of the chains. Likewise `circle.subcomplex s` is the complex
  -- of `standardSuccSimplexBoundary 1` by definition (`circle_subcomplex`).
  refine (orientation_def s).trans ((relativeTopCycles_succ _ _ 0).trans ?_)
  have h : (circle.subcomplex s).pseudomanifoldBoundary (0 + 1) = ⊥ :=
    pseudomanifoldBoundary_standardSuccSimplexBoundary_one
  have he : {τ : RealizationCell (addSingletons _ (circle.subcomplex s)) 0 |
      τ.val.val ∈ (⊥ : PreAbstractSimplicialComplex circle.triangulation.ι)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun τ => notMem_bot (σ := τ.val.val)
  rw [h, he, Finsupp.supported_empty, Submodule.comap_bot]

end PLCell

end SymplecticGeometry

end
