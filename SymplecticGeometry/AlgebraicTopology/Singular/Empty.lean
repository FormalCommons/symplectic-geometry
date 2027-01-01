/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The pair of a space and its empty subset

For a space `X`, the relative singular homology `Hₙ(X, ∅)` of the pair `TopPair.ofSubset ∅` is
the singular homology `Hₙ(X)`, through Tau Ceti's quotient map `TopPair.singularHomologyπ`, which
is an isomorphism when the subspace of the pair is empty. This file moves vanishing statements
across that isomorphism, and boundaries across the quotient map of chains, which is then an
isomorphism of complexes (Mathlib's `SSetPair.isIso_chainComplexπ`).

## Main results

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
      (((TauCeti.singularChains k).obj P.fst).d (n + 1) n).hom b = a := by
  have : IsIso (P.singularChainComplexπ (ModuleCat.of k k)) := SSetPair.isIso_chainComplexπ _ _
  set K := (toSSetPair.obj P).right.chainComplex (ModuleCat.of k k)
  -- `K`, the source of `P.singularChainComplexπ`, is the complex of singular chains of `P.fst`
  -- by definition (`TopPair.toSSetPair_obj_right`); the claim is proved in `K` and applied to `a`.
  suffices h : ∀ a' : K.X n, ((P.singularChainComplex (ModuleCat.of k k)).d (n + 1) n).hom y =
      ((P.singularChainComplexπ (ModuleCat.of k k)).f n).hom a' →
      ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = a' from h a hy
  intro a' hy'
  refine ⟨((inv (P.singularChainComplexπ (ModuleCat.of k k))).f (n + 1)).hom y, ?_⟩
  rw [HomologicalComplex.Hom.comm_apply, hy', ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.id_apply]

end Boundary

end TopPair

end
