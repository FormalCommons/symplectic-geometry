/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Preimages of sets of orbits

For an action of a group `G` on `α`, the preimage under the quotient map `α → α ⧸ G` of any set
of orbits is invariant under `G` (`MulAction.smul_preimage_orbitRel_mk`).

For an action on a sum `α ⊕ β`, whose orbits are those of `α` and those of `β` (Tau Ceti's
`TauCeti.MulAction.orbitRelQuotientSumEquiv`), the points over the orbits that come from a set of
orbits of one summand are the points of that summand over that set
(`MulAction.preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inl` and `_inr`).

For an action on a product `α × β`, pairing points of one orbit of `α` with a point of `β` fixed
by `G` gives points of one orbit (`MulAction.orbitRel.Quotient.mk_prodMk_eq_of_mk_eq`).
-/

public section

open Pointwise

namespace MulAction

/-- The preimage under the quotient map `α → α ⧸ G` of a set of orbits is invariant under `G`. -/
@[to_additive /-- The preimage under the quotient map `α → α ⧸ G` of a set of orbits is invariant
under `G`. -/]
theorem smul_preimage_orbitRel_mk {G α : Type*} [Group G] [MulAction G α]
    (K : Set (orbitRel.Quotient G α)) (g : G) :
    g • (Quotient.mk (orbitRel G α) ⁻¹' K) = Quotient.mk (orbitRel G α) ⁻¹' K := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage,
    orbitRel.Quotient.quotient_smul_eq]

section Sum

variable {G α β : Type*} [Group G] [MulAction G α] [MulAction G β]

/-- The points of `α ⊕ β` whose orbits come from a set `s` of orbits of `α` are the points
`Sum.inl x` with the orbit of `x` in `s`. -/
theorem preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inl
    (s : Set (Quotient (orbitRel G α))) :
    Quotient.mk (orbitRel G (α ⊕ β)) ⁻¹'
        (TauCeti.MulAction.orbitRelQuotientSumEquiv ⁻¹' (Sum.inl '' s)) =
      Sum.inl '' (Quotient.mk (orbitRel G α) ⁻¹' s) := by
  ext (x | y) <;> simp [← Quotient.mk''_eq_mk]

/-- The points of `α ⊕ β` whose orbits come from a set `s` of orbits of `β` are the points
`Sum.inr y` with the orbit of `y` in `s`. -/
theorem preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inr
    (s : Set (Quotient (orbitRel G β))) :
    Quotient.mk (orbitRel G (α ⊕ β)) ⁻¹'
        (TauCeti.MulAction.orbitRelQuotientSumEquiv ⁻¹' (Sum.inr '' s)) =
      Sum.inr '' (Quotient.mk (orbitRel G β) ⁻¹' s) := by
  ext (x | y) <;> simp [← Quotient.mk''_eq_mk]

end Sum

section Prod

variable {G α β : Type*} [Group G] [MulAction G α] [MulAction G β]

/-- If `y` and `y'` lie in the same orbit of `α` and `t` is fixed by `G`, then `(y, t)` and
`(y', t)` lie in the same orbit of `α × β`. -/
theorem orbitRel.Quotient.mk_prodMk_eq_of_mk_eq {y y' : α} {t : β} (ht : ∀ g : G, g • t = t)
    (h : (Quotient.mk _ y : orbitRel.Quotient G α) = Quotient.mk _ y') :
    (Quotient.mk _ (y, t) : orbitRel.Quotient G (α × β)) = Quotient.mk _ (y', t) := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact Quotient.sound ⟨g, Prod.ext hg (ht g)⟩

end Prod

end MulAction

end
