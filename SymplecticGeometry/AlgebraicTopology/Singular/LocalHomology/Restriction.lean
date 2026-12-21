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
`SymplecticGeometry.localHomologyRestrictionIso`. It identifies the local homology along two
descriptions of one set, such as `{x} × {y}` and `{(x, y)}`, or the image of `{y}` under a map
and `{f y}`, without transporting along the equality of the sets.

## Main definitions

* `SymplecticGeometry.localHomologyRestrictionIso`: for `S = T`, the isomorphism
  `Hₖ(M, M ∖ T) ≅ Hₖ(M, M ∖ S)` given by restriction, with inverse the restriction back
  (`SymplecticGeometry.localHomologyRestrictionIso_hom`,
  `SymplecticGeometry.localHomologyRestrictionIso_inv`).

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
    localHomology R T k ≅ localHomology R S k where
  hom := localHomologyRestriction R h.subset k
  inv := localHomologyRestriction R h.superset k
  hom_inv_id := (localHomologyRestriction_comp R _ _ k).trans (localHomologyRestriction_refl R T k)
  inv_hom_id := (localHomologyRestriction_comp R _ _ k).trans (localHomologyRestriction_refl R S k)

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

end SymplecticGeometry

end
