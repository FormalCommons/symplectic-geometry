/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System

/-!
# The restriction isomorphism of local homology between equal sets

For sets `S` and `T` of a space `M` with `S = T`, Tau Ceti's restriction maps
`TauCeti.localHomologyRestriction` in the two directions, `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` and
back, are inverse to each other. This file packages them as an isomorphism,
`SymplecticGeometry.localHomologyRestrictionIso`, the image of the equality `S = T`, seen as an
isomorphism in the poset of subsets of `M`, under Tau Ceti's presheaf
`TauCeti.localHomologyFunctor`, whose maps are these restrictions. It identifies the local
homology along two descriptions of one set, such as `{x} × {y}` and `{(x, y)}`, or the image of
`{y}` under a map and `{f y}`, without transporting along the equality of the sets.

## Main definitions

* `SymplecticGeometry.localHomologyRestrictionIso`: for `S = T`, the isomorphism
  `Hₖ(M, M ∖ T) ≅ Hₖ(M, M ∖ S)` given by restriction, with inverse the restriction back
  (`SymplecticGeometry.localHomologyRestrictionIso_hom`,
  `SymplecticGeometry.localHomologyRestrictionIso_inv`). It is the identification of local
  homology along the equality of the sets
  (`SymplecticGeometry.localHomologyRestrictionIso_eq_eqToIso`,
  `SymplecticGeometry.localHomologyRestriction_eq_eqToHom`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local homology).
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace SymplecticGeometry

open TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) {M : Type w}
  [TopologicalSpace M]

/-- **The restriction isomorphism of local homology between equal sets**: for `S = T`, the
restriction `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` along `S ⊆ T` is an isomorphism, with inverse the
restriction along `T ⊆ S`. -/
def localHomologyRestrictionIso {S T : Set M} (h : S = T) (k : ℕ) :
    localHomology R T k ≅ localHomology R S k :=
  (localHomologyFunctor R M k).mapIso (eqToIso h).op

/-- The restriction isomorphism between equal sets is the restriction along `S ⊆ T`. -/
@[simp]
theorem localHomologyRestrictionIso_hom {S T : Set M} (h : S = T) (k : ℕ) :
    (localHomologyRestrictionIso R h k).hom = localHomologyRestriction R h.subset k :=
  (rfl)

/-- The inverse of the restriction isomorphism between equal sets is the restriction along
`T ⊆ S`. -/
@[simp]
theorem localHomologyRestrictionIso_inv {S T : Set M} (h : S = T) (k : ℕ) :
    (localHomologyRestrictionIso R h k).inv = localHomologyRestriction R h.superset k :=
  (rfl)

/-- The restriction isomorphism between equal sets is the identification of local homology along
the equality of the sets. -/
theorem localHomologyRestrictionIso_eq_eqToIso {S T : Set M} (h : S = T) (k : ℕ) :
    localHomologyRestrictionIso R h k =
      eqToIso (congrArg (fun s ↦ localHomology R s k) h.symm) := by
  subst h
  ext
  simp

/-- The restriction along an inclusion `S ⊆ T` of equal sets is the identification of local
homology along the equality of the sets. -/
theorem localHomologyRestriction_eq_eqToHom {S T : Set M} (h : S = T) (k : ℕ) :
    localHomologyRestriction R h.subset k =
      eqToHom (congrArg (fun s ↦ localHomology R s k) h.symm) := by
  rw [← localHomologyRestrictionIso_hom R h, localHomologyRestrictionIso_eq_eqToIso, eqToIso.hom]

end SymplecticGeometry

end
