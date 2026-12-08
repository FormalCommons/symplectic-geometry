/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.Sort
import TauCeti.Order.Northcott.Enumeration

/-!
# Enumerating a set with finite sublevels

In a linear order, a set `S` whose part `S ∩ Iic c` below each level `c` is finite can be listed
in increasing order.

* `Set.Infinite.nonempty_orderIso_nat_of_finite_inter_Iic`: if moreover `S` is infinite, it is
  order isomorphic to `ℕ`. Tau Ceti's `TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le`
  (`TauCeti/Order/Northcott/Enumeration.lean`) lists `S` along a bijection `ℕ ≃ S` that is
  monotone, hence strictly monotone since it is injective.
* `Set.InjOn.exists_equiv_strictMono_of_finite_inter_preimage_Iic`: for `g : α → β` into a linear
  order, injective on `S` and with each `S ∩ g ⁻¹' Iic c` finite, there are `n : ℕ∞` and a
  bijection `e : {k : ℕ // (k : ℕ∞) < n} ≃ S` along which `g` is strictly increasing. The set `S`
  may be finite, and may be empty, in which case `n = 0`. The set `g '' S` has finite sublevels;
  if it is finite, Mathlib's `Fintype.orderIsoFinOfCardEq` lists it, and otherwise the first
  result does, with `n = ⊤`.
-/

public section

open Set

variable {α β : Type*} [LinearOrder β]

namespace Set

/-- In a linear order, an infinite set `S` such that each `S ∩ Iic c` is finite is order
isomorphic to `ℕ`. -/
theorem Infinite.nonempty_orderIso_nat_of_finite_inter_Iic {S : Set β} (hS : S.Infinite)
    (hfin : ∀ c, (S ∩ Iic c).Finite) : Nonempty (S ≃o ℕ) := by
  have := hS.to_subtype
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le (Subtype.val : S → β)
    fun c ↦ ((hfin c).preimage Subtype.val_injective.injOn).subset fun x hx ↦ ⟨x.property, hx⟩
  have hmono : StrictMono e := fun k l hkl ↦ Subtype.coe_lt_coe.1 <|
    he.strictMono_of_injective (Subtype.val_injective.comp e.injective) hkl
  exact ⟨(hmono.orderIsoOfSurjective e e.surjective).symm⟩

/-- If `g : α → β` into a linear order is injective on `S` and each `S ∩ g ⁻¹' Iic c` is finite,
then `S` can be listed in increasing order of the values of `g`: there are `n : ℕ∞` and a
bijection `e : {k : ℕ // (k : ℕ∞) < n} ≃ S` such that `k ↦ g (e k)` is strictly increasing. -/
theorem InjOn.exists_equiv_strictMono_of_finite_inter_preimage_Iic {g : α → β} {S : Set α}
    (hg : InjOn g S) (hS : ∀ c, (S ∩ g ⁻¹' Iic c).Finite) :
    ∃ (n : ℕ∞) (e : {k : ℕ // (k : ℕ∞) < n} ≃ S), StrictMono fun k ↦ g (e k) := by
  set T := g '' S
  have hT (c : β) : (T ∩ Iic c).Finite := by
    rw [← image_inter_preimage]
    exact (hS c).image g
  -- A listing of `T` in increasing order, read through the bijection `S ≃ T` given by `g`.
  suffices ∃ (n : ℕ∞) (e : {k : ℕ // (k : ℕ∞) < n} ≃ T), StrictMono fun k ↦ (e k : β) by
    obtain ⟨n, e, he⟩ := this
    have hφ := hg.bijOn_image.bijective
    refine ⟨n, e.trans (Equiv.ofBijective _ hφ).symm, fun k l hkl ↦ ?_⟩
    have hgφ (x : T) : g ((Equiv.ofBijective _ hφ).symm x) = x := by
      simpa using congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply _ hφ x)
    simpa only [Equiv.trans_apply, hgφ] using he hkl
  by_cases hfin : T.Finite
  · have := hfin.fintype
    let e := Fintype.orderIsoFinOfCardEq T rfl
    refine ⟨Fintype.card T, ((Equiv.subtypeEquivRight fun k ↦ ENat.natCast_lt_natCast).trans
      Fin.equivSubtype.symm).trans e.toEquiv, fun k l hkl ↦ ?_⟩
    simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, Subtype.coe_lt_coe, e.lt_iff_lt]
    simpa [Fin.lt_def] using hkl
  · obtain ⟨e⟩ := Infinite.nonempty_orderIso_nat_of_finite_inter_Iic hfin hT
    refine ⟨⊤, (Equiv.subtypeUnivEquiv ENat.natCast_lt_top).trans e.symm.toEquiv, fun k l hkl ↦ ?_⟩
    simpa only [Equiv.trans_apply, OrderIso.coe_toEquiv, Subtype.coe_lt_coe, e.symm.lt_iff_lt,
      Equiv.subtypeUnivEquiv_apply] using hkl

end Set

end
