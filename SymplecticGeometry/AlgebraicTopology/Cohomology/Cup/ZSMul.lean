/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

/-!
# Integer multiples and negation in the left factor of the cup product

Tau Ceti's cup product `TopCat.singularCup` is a `k`-bilinear map
`Hᵖ(X; R, M) →ₗ[k] H^q(X; S, N) →ₗ[k] Hⁿ(X; T, P)`. Integer multiples and negation come out of its
right factor by `map_zsmul` and `map_neg`. In its left factor they have to come out of a linear
map into a space of linear maps; with integral coefficients, rewriting with
`LinearMap.smul_apply`, `LinearMap.map_smul₂` or `LinearMap.map_neg₂` there fails, since instance
search does not find the `SMulCommClass ℤ ℤ` instance that they ask for. This file takes them out
through the flipped cup product `a ↦ a ⌣ b`, which is additive in `a`.

## Main results

* `TopCat.singularCup_zsmul_left`: `(m • a) ⌣ b = m • (a ⌣ b)` for an integer `m`.
* `TopCat.singularCup_neg_left`: `(-a) ⌣ b = -(a ⌣ b)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cup product).
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TopCat

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N P : C}

/-- **The cup product commutes with integer multiples in its left factor**:
`(m • a) ⌣ b = m • (a ⌣ b)` for every integer `m`, whatever the ring `k` of scalars. -/
theorem singularCup_zsmul_left (X : TopCat.{w}) (k : Type*) [CommRing k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) (m : ℤ)
    (a : X.singularCohomology R k M p) (b : X.singularCohomology S k N q) :
    X.singularCup k u μ p q n h (m • a) b = m • X.singularCup k u μ p q n h a b :=
  map_zsmul ((X.singularCup k u μ p q n h).flip b) m a

/-- **The cup product commutes with negation in its left factor**: `(-a) ⌣ b = -(a ⌣ b)`. -/
theorem singularCup_neg_left (X : TopCat.{w}) (k : Type*) [CommRing k] [Linear k C]
    [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R k M p) (b : X.singularCohomology S k N q) :
    X.singularCup k u μ p q n h (-a) b = -X.singularCup k u μ p q n h a b :=
  map_neg ((X.singularCup k u μ p q n h).flip b) a

end TopCat

end
