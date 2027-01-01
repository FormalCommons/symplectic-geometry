/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.SSetChainComplex
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The pair of a space and its empty subset

For a space `X`, the relative singular homology `Hₙ(X, ∅)` of the pair `TopPair.ofSubset ∅` is
the singular homology `Hₙ(X)`, through Tau Ceti's quotient map `TopPair.singularHomologyπ`, which
is an isomorphism when the subspace of the pair is empty. This file moves vanishing statements
across that isomorphism. For such a pair the quotient map of chains is an isomorphism of
complexes too (Mathlib's `SSetPair.isIso_chainComplexπ`); this file names it, and moves
boundaries across it.

## Main definitions

* `TopPair.singularChainsIsoOfIsEmpty`: for a pair `P` whose subspace is empty, the isomorphism
  from the singular chains of `P.fst`, with coefficients in any object `M`, to the relative
  singular chains of `P` given by the quotient map; the analogue for chains of Tau Ceti's
  `TopPair.singularHomologyIsoOfIsEmpty`.

## Main results

* `TopPair.singularChainsIsoOfIsEmpty_inv_comp_map_comp_singularChainComplexπ`: the inverse of
  `TopPair.singularChainsIsoOfIsEmpty` is natural under maps of pairs `P ⟶ Q`, where the subspace
  of `Q` need not be empty; its form on chains is
  `TopPair.singularChainComplexπ_f_singularChains_map_f_singularChainsIsoOfIsEmpty_inv_f_apply`.
* `TopPair.isZero_singularHomology_ofSubset_empty`: if `Hₙ(X)` vanishes, so does `Hₙ(X, ∅)`.
* `TopPair.exists_d_eq_of_singularChainComplexπ_f_eq_d`: for a pair `P` whose subspace is empty,
  a singular chain of `P.fst` whose relative chain is a relative boundary is a boundary.

The instances `TopPair.isEmpty_ofSubset_empty_snd` and `TopPair.isEmpty_ofSubset_empty_snd_of`
say that the subspace of `TopPair.ofSubset ∅` is empty; the second is for a space written as
`TopCat.of α`, which instance search does not match with the first.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (relative
  homology groups).
-/

public section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TopPair

/-- The subspace of the pair `(X, ∅)` given by the empty subset of `X` is empty. -/
instance isEmpty_ofSubset_empty_snd (X : TopCat.{w}) : IsEmpty (ofSubset (∅ : Set X)).snd :=
  inferInstanceAs (IsEmpty (∅ : Set X))

/-- The subspace of the pair `(X, ∅)` given by the empty subset of `X` is empty, for the bundled
space `TopCat.of X` of a topological space `X`. -/
instance isEmpty_ofSubset_empty_snd_of (X : Type w) [TopologicalSpace X] :
    IsEmpty (ofSubset (∅ : Set (TopCat.of X))).snd :=
  isEmpty_ofSubset_empty_snd _

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- If the singular homology `Hₙ(X; R)` of a space vanishes, so does the relative singular
homology `Hₙ(X, ∅; R)` of the pair of `X` and its empty subset. -/
theorem isZero_singularHomology_ofSubset_empty {X : TopCat.{w}} {n : ℕ}
    (h : IsZero (((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj X)) :
    IsZero ((ofSubset (∅ : Set X)).singularHomology R n) :=
  h.of_iso (asIso ((ofSubset (∅ : Set X)).singularHomologyπ R n)).symm

section Iso

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (M : C)
  (P : TopPair.{w}) [IsEmpty P.snd]

/-- **Chains relative to an empty subspace.** For a pair `P` whose subspace is empty, the
singular chains of `P.fst` with coefficients in `M` are isomorphic to the relative singular
chains of `P`, by the quotient map `TopPair.singularChainComplexπ`
(`TopPair.singularChainsIsoOfIsEmpty_hom`). -/
noncomputable def singularChainsIsoOfIsEmpty :
    ((AlgebraicTopology.singularChainComplexFunctor C).obj M).obj P.fst ≅
      P.singularChainComplex M :=
  -- `asIso` is elaborated without the expected type, so that instance search sees the quotient
  -- map, whose source is `singularChainComplexFunctor` only up to unfolding.
  (asIso (P.singularChainComplexπ M) :)

/-- The forward map of `TopPair.singularChainsIsoOfIsEmpty` is the quotient map
`TopPair.singularChainComplexπ`. -/
theorem singularChainsIsoOfIsEmpty_hom :
    (P.singularChainsIsoOfIsEmpty M).hom = P.singularChainComplexπ M :=
  (rfl)

variable {M P}

/-- The quotient map `TopPair.singularChainComplexπ` of a pair `P` whose subspace is empty,
followed by the inverse of `TopPair.singularChainsIsoOfIsEmpty`, is the identity. -/
theorem singularChainComplexπ_comp_singularChainsIsoOfIsEmpty_inv :
    P.singularChainComplexπ M ≫ (P.singularChainsIsoOfIsEmpty M).inv = 𝟙 _ :=
  -- `Iso.hom_inv_id`, with the forward map unfolded by `singularChainsIsoOfIsEmpty_hom`; the
  -- identities of the two sources agree only up to unfolding, so `rw` cannot state this step.
  (P.singularChainsIsoOfIsEmpty M).hom_inv_id

/-- The inverse of `TopPair.singularChainsIsoOfIsEmpty`, followed by the quotient map
`TopPair.singularChainComplexπ`, is the identity. -/
theorem singularChainsIsoOfIsEmpty_inv_comp_singularChainComplexπ :
    (P.singularChainsIsoOfIsEmpty M).inv ≫ P.singularChainComplexπ M = 𝟙 _ := by
  rw [← singularChainsIsoOfIsEmpty_hom, Iso.inv_hom_id]

/-- **Naturality of `TopPair.singularChainsIsoOfIsEmpty`.** For a map of pairs `f : P ⟶ Q`,
where the subspace of `P` is empty, the inverse of `TopPair.singularChainsIsoOfIsEmpty`,
followed by the map of singular chains of `f.fst` and the quotient map of `Q`, is the map of
relative chains of `f`. The subspace of `Q` need not be empty. -/
theorem singularChainsIsoOfIsEmpty_inv_comp_map_comp_singularChainComplexπ {Q : TopPair.{w}}
    (f : P ⟶ Q) :
    (P.singularChainsIsoOfIsEmpty M).inv ≫
        ((AlgebraicTopology.singularChainComplexFunctor C).obj M).map (Hom.fst f) ≫
        Q.singularChainComplexπ M = singularChainComplexMap f M := by
  rw [Iso.inv_comp_eq, singularChainsIsoOfIsEmpty_hom, TauCeti.singularChainComplexFunctor_obj_map]
  -- The source of the quotient map of `P` is the chain complex of `TopCat.toSSet.obj P.fst` only
  -- up to unfolding `toSSetPair`, as in Tau Ceti's statement of this square.
  exact singularChainComplexπ_pair_naturality f M

variable {k : Type w} [Ring k]

/-- For a pair `P` whose subspace is empty, the quotient map sends the singular chain of `P.fst`
that `TopPair.singularChainsIsoOfIsEmpty` gives for a relative chain `y` of `P` back to `y`.

Not `@[simp]`: `simp` rewrites the source of the quotient map by
`TopPair.toSSetPair_obj_right`, inside the left side. -/
theorem singularChainComplexπ_f_singularChainsIsoOfIsEmpty_inv_f_apply {n : ℕ}
    (y : (P.singularChainComplex (ModuleCat.of k k)).X n) :
    ((P.singularChainComplexπ (ModuleCat.of k k)).f n).hom
        (((P.singularChainsIsoOfIsEmpty (ModuleCat.of k k)).inv.f n).hom y) = y :=
  -- The target of the inverse is `singularChains k`, while the source of the quotient map is
  -- the chain complex of the singular simplicial set, which agrees with it only up to
  -- unfolding; so the identity is applied to `y` as a term, and not by rewriting the goal.
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    singularChainsIsoOfIsEmpty_inv_comp_singularChainComplexπ n) y

/-- For a pair `P` whose subspace is empty, the inverse of `TopPair.singularChainsIsoOfIsEmpty`
sends the relative chain of a singular chain `x` of `P.fst` back to `x`.

Not `@[simp]`, for the reason given at
`TopPair.singularChainComplexπ_f_singularChainsIsoOfIsEmpty_inv_f_apply`. -/
theorem singularChainsIsoOfIsEmpty_inv_f_singularChainComplexπ_f_apply {n : ℕ}
    (x : ((TauCeti.singularChains k).obj P.fst).X n) :
    ((P.singularChainsIsoOfIsEmpty (ModuleCat.of k k)).inv.f n).hom
        (((P.singularChainComplexπ (ModuleCat.of k k)).f n).hom x) = x :=
  -- Stated for `x` in `singularChains k`, while the source of the quotient map is the chain
  -- complex of the singular simplicial set, which agrees with it only up to unfolding; so the
  -- identity is applied to `x` as a term, and not by rewriting the goal.
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    singularChainComplexπ_comp_singularChainsIsoOfIsEmpty_inv n) x

/-- **Naturality of `TopPair.singularChainsIsoOfIsEmpty`, on chains.** Let `f : P ⟶ Q` be a map
of pairs, where the subspace of `P` is empty, and `y` a relative `n`-chain of `P`. Push forward
along `f.fst` the singular chain of `P.fst` that `TopPair.singularChainsIsoOfIsEmpty` gives for
`y`: its relative chain in `Q` is the image of `y` under the map of relative chains of `f`. The
subspace of `Q` need not be empty. This is
`TopPair.singularChainsIsoOfIsEmpty_inv_comp_map_comp_singularChainComplexπ` in degree `n`,
applied to `y`. -/
theorem singularChainComplexπ_f_singularChains_map_f_singularChainsIsoOfIsEmpty_inv_f_apply
    {Q : TopPair.{w}} (f : P ⟶ Q) {n : ℕ}
    (y : (P.singularChainComplex (ModuleCat.of k k)).X n) :
    ((Q.singularChainComplexπ (ModuleCat.of k k)).f n).hom
        ((((TauCeti.singularChains k).map (Hom.fst f)).f n).hom
          (((P.singularChainsIsoOfIsEmpty (ModuleCat.of k k)).inv.f n).hom y)) =
      ((singularChainComplexMap f (ModuleCat.of k k)).f n).hom y :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (singularChainsIsoOfIsEmpty_inv_comp_map_comp_singularChainComplexπ f) n) y

end Iso

section Boundary

variable {k : Type w} [Ring k] (P : TopPair.{w}) [IsEmpty P.snd]

/-- For a pair `P` whose subspace is empty, a singular chain `a` of `P.fst` whose image in the
relative singular chains of `P` is the boundary of a relative chain is itself the boundary of a
singular chain of `P.fst`. -/
theorem exists_d_eq_of_singularChainComplexπ_f_eq_d {n : ℕ}
    (a : ((TauCeti.singularChains k).obj P.fst).X n)
    (y : (P.singularChainComplex (ModuleCat.of k k)).X (n + 1))
    (hy : ((P.singularChainComplex (ModuleCat.of k k)).d (n + 1) n).hom y =
      ((P.singularChainComplexπ (ModuleCat.of k k)).f n).hom a) :
    ∃ b : ((TauCeti.singularChains k).obj P.fst).X (n + 1),
      (((TauCeti.singularChains k).obj P.fst).d (n + 1) n).hom b = a :=
  ⟨((P.singularChainsIsoOfIsEmpty (ModuleCat.of k k)).inv.f (n + 1)).hom y, by
    rw [HomologicalComplex.Hom.comm_apply, hy,
      singularChainsIsoOfIsEmpty_inv_f_singularChainComplexπ_f_apply]⟩

end Boundary

end TopPair

end
