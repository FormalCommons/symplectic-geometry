/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Finset
import TauCeti.Data.Finset.Pi

/-!
# Restricting products of monoids to a smaller finset

For a family of monoids `π i` and finsets `s ⊆ t`, Tau Ceti's restriction homomorphism
`Finset.restrict₂MonoidHom π h : (∀ i : t, π i) →* ∀ i : s, π i` is onto. For the groups
`Γ_I = ∏_(α ∈ I) Γ_α` of an implicit atlas, in the sense of Pardon, this is the surjectivity of
the projection `Γ_J → Γ_I` for `I ⊆ J`.

## Main results

* `Finset.surjective_restrict₂MonoidHom`: the restriction homomorphism is onto, from
  `Finset.restrict₂_surjective`, since every monoid is nonempty.
* `MulEquiv.restrict₂_piFinsetMap_eq_one_iff`: for an embedding `f : ι' ↪ ι` and `s ⊆ t`, the
  relabelling `MulEquiv.piFinsetMap π f t g` of a family `g` on `t` is trivial on `s.map f` if and
  only if `g` is trivial on `s`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1.
-/

public section

namespace Finset

variable {ι : Type*} (π : ι → Type*) [∀ i, MulOneClass (π i)] {s t : Finset ι}

/-- For `s ⊆ t`, the restriction homomorphism from the product of the monoids `π i` over `t` to
that over `s` is onto. -/
@[to_additive /-- For `s ⊆ t`, the restriction homomorphism from the product of the additive
monoids `π i` over `t` to that over `s` is onto. -/]
theorem surjective_restrict₂MonoidHom (h : s ⊆ t) :
    Function.Surjective (restrict₂MonoidHom π h) := by
  rw [coe_restrict₂MonoidHom]
  exact restrict₂_surjective h

end Finset

namespace MulEquiv

/-- For an embedding `f : ι' ↪ ι` and finite sets `s ⊆ t` of `ι'`, the relabelling
`MulEquiv.piFinsetMap π f t g` of a family `g` on `t` is trivial on `s.map f` if and only if `g`
is trivial on `s`. -/
@[to_additive /-- For an embedding `f : ι' ↪ ι` and finite sets `s ⊆ t` of `ι'`, the relabelling
`AddEquiv.piFinsetMap π f t g` of a family `g` on `t` vanishes on `s.map f` if and only if `g`
vanishes on `s`. -/]
theorem restrict₂_piFinsetMap_eq_one_iff {ι ι' : Type*} (π : ι → Type*) [∀ i, MulOneClass (π i)]
    (f : ι' ↪ ι) {s t : Finset ι'} (h : s ⊆ t) (g : ∀ i : t, π (f i)) :
    Finset.restrict₂ (Finset.map_subset_map.2 h) (piFinsetMap π f t g) = 1 ↔
      Finset.restrict₂ (π := fun i ↦ π (f i)) h g = 1 := by
  rw [restrict₂_piFinsetMap, EmbeddingLike.map_eq_one_iff]

end MulEquiv

end
