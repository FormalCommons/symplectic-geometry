/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Interval.Basic

/-!
# Nonempty intervals

A nonempty interval `[(a, b), (a', b')]` of a product `α × β` is the same as a pair of nonempty
intervals `[a, a']` of `α` and `[b, b']` of `β`, and inclusion of intervals of the product is
inclusion in both factors. This file records this as an order isomorphism, and that the
pushforward `NonemptyInterval.map` of a monotone map is monotone, and reflects inclusion when the
map reflects the order.

For a family `U : S → α` in a meet-semilattice, indexed by a partial order, with
`U s ⊓ U u ≤ U t` whenever `s ≤ t ≤ u`, it also shows that the meet `U I.fst ⊓ U I.snd` over the
endpoints of a nonempty interval `I` is antitone in `I`.

## Main definitions

* `NonemptyInterval.prodEquiv`: the order isomorphism
  `NonemptyInterval (α × β) ≃o NonemptyInterval α × NonemptyInterval β`.

## Main results

* `NonemptyInterval.monotone_map`: the pushforward of intervals along a monotone map is monotone
  for inclusion; `NonemptyInterval.map_le_map_iff`: if the map reflects the order, so does the
  pushforward.
* `NonemptyInterval.prodEquiv_map_prodAssoc`: `NonemptyInterval.prodEquiv` is compatible with
  `OrderIso.prodAssoc`; `prodEquiv_map_prodAssoc_fst`, `prodEquiv_map_prodAssoc_snd_fst` and
  `prodEquiv_map_prodAssoc_snd_snd` state this factor by factor, and
  `NonemptyInterval.map_prodAssoc_prodEquiv_symm` on the interval with three given factors.
* `NonemptyInterval.inf_le_inf_of_le`: the antitonicity of `U I.fst ⊓ U I.snd` above.
-/

public section

variable {α β γ : Type*}

namespace NonemptyInterval

section LE

variable [LE α] [LE β]

/-- A nonempty interval of a product `α × β` is a pair of nonempty intervals of `α` and `β`: the
interval `[(a, b), (a', b')]` corresponds to `([a, a'], [b, b'])`. Inclusion of intervals of the
product is inclusion in each factor, so this is an order isomorphism. -/
@[expose] def prodEquiv : NonemptyInterval (α × β) ≃o NonemptyInterval α × NonemptyInterval β where
  toFun I := (⟨(I.fst.1, I.snd.1), I.fst_le_snd.1⟩, ⟨(I.fst.2, I.snd.2), I.fst_le_snd.2⟩)
  invFun p := ⟨((p.1.fst, p.2.fst), (p.1.snd, p.2.snd)), ⟨p.1.fst_le_snd, p.2.fst_le_snd⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {I J} := by
    simp only [le_def, Prod.le_def]
    tauto

@[simp]
theorem fst_prodEquiv_apply_fst (I : NonemptyInterval (α × β)) :
    (prodEquiv I).1.fst = I.fst.1 :=
  (rfl)

@[simp]
theorem snd_prodEquiv_apply_fst (I : NonemptyInterval (α × β)) :
    (prodEquiv I).1.snd = I.snd.1 :=
  (rfl)

@[simp]
theorem fst_prodEquiv_apply_snd (I : NonemptyInterval (α × β)) :
    (prodEquiv I).2.fst = I.fst.2 :=
  (rfl)

@[simp]
theorem snd_prodEquiv_apply_snd (I : NonemptyInterval (α × β)) :
    (prodEquiv I).2.snd = I.snd.2 :=
  (rfl)

@[simp]
theorem fst_prodEquiv_symm_apply (p : NonemptyInterval α × NonemptyInterval β) :
    (prodEquiv.symm p).fst = (p.1.fst, p.2.fst) :=
  (rfl)

@[simp]
theorem snd_prodEquiv_symm_apply (p : NonemptyInterval α × NonemptyInterval β) :
    (prodEquiv.symm p).snd = (p.1.snd, p.2.snd) :=
  (rfl)

end LE

section Preorder

variable [Preorder α] [Preorder β] [Preorder γ]

/-- The pushforward of nonempty intervals along a monotone map preserves inclusion. -/
theorem monotone_map (f : α →o β) : Monotone (map f) := fun _ _ h ↦
  le_def.2 ⟨f.mono (le_def.1 h).1, f.mono (le_def.1 h).2⟩

/-- The pushforward of nonempty intervals along a monotone map that reflects the order preserves
and reflects inclusion. -/
theorem map_le_map_iff (f : α →o β) (hf : ∀ ⦃a b⦄, f a ≤ f b → a ≤ b)
    {I J : NonemptyInterval α} : I.map f ≤ J.map f ↔ I ≤ J :=
  ⟨fun h ↦ le_def.2 ⟨hf (le_def.1 h).1, hf (le_def.1 h).2⟩, fun h ↦ monotone_map f h⟩

/-- The first component of `NonemptyInterval.prodEquiv` is the pushforward along the first
projection. -/
theorem prodEquiv_apply_fst (I : NonemptyInterval (α × β)) :
    (prodEquiv I).1 = I.map OrderHom.fst :=
  (rfl)

/-- The second component of `NonemptyInterval.prodEquiv` is the pushforward along the second
projection. -/
theorem prodEquiv_apply_snd (I : NonemptyInterval (α × β)) :
    (prodEquiv I).2 = I.map OrderHom.snd :=
  (rfl)

@[simp]
theorem prodEquiv_pure (x : α × β) : prodEquiv (pure x) = (pure x.1, pure x.2) :=
  (rfl)

@[simp]
theorem prodEquiv_symm_pure (a : α) (b : β) : prodEquiv.symm (pure a, pure b) = pure (a, b) :=
  (rfl)

/-- `NonemptyInterval.prodEquiv` is compatible with the associativity of products: splitting an
interval of `(α × β) × γ` reindexed along `OrderIso.prodAssoc` gives the same three intervals as
splitting it twice. -/
theorem prodEquiv_map_prodAssoc (I : NonemptyInterval ((α × β) × γ)) :
    prodEquiv (I.map (OrderIso.prodAssoc α β γ).toOrderHom) =
      ((prodEquiv (prodEquiv I).1).1,
        prodEquiv.symm ((prodEquiv (prodEquiv I).1).2, (prodEquiv I).2)) :=
  (rfl)

/-- The factor in `α` of an interval of `(α × β) × γ` reindexed along `OrderIso.prodAssoc` is the
first factor of its first factor. -/
@[simp]
theorem prodEquiv_map_prodAssoc_fst (I : NonemptyInterval ((α × β) × γ)) :
    (prodEquiv (I.map (OrderIso.prodAssoc α β γ).toOrderHom)).1 =
      (prodEquiv (prodEquiv I).1).1 :=
  rfl

/-- The factor in `β` of an interval of `(α × β) × γ` reindexed along `OrderIso.prodAssoc` is the
second factor of its first factor. -/
@[simp]
theorem prodEquiv_map_prodAssoc_snd_fst (I : NonemptyInterval ((α × β) × γ)) :
    (prodEquiv (prodEquiv (I.map (OrderIso.prodAssoc α β γ).toOrderHom)).2).1 =
      (prodEquiv (prodEquiv I).1).2 :=
  rfl

/-- The factor in `γ` of an interval of `(α × β) × γ` reindexed along `OrderIso.prodAssoc` is its
second factor. -/
@[simp]
theorem prodEquiv_map_prodAssoc_snd_snd (I : NonemptyInterval ((α × β) × γ)) :
    (prodEquiv (prodEquiv (I.map (OrderIso.prodAssoc α β γ).toOrderHom)).2).2 =
      (prodEquiv I).2 :=
  rfl

/-- The interval of `(α × β) × γ` with factors `I₁`, `I₂` and `I₃`, reindexed along
`OrderIso.prodAssoc`, is the interval of `α × (β × γ)` with the same factors. -/
theorem map_prodAssoc_prodEquiv_symm (I₁ : NonemptyInterval α) (I₂ : NonemptyInterval β)
    (I₃ : NonemptyInterval γ) :
    (prodEquiv.symm (prodEquiv.symm (I₁, I₂), I₃)).map (OrderIso.prodAssoc α β γ).toOrderHom =
      prodEquiv.symm (I₁, prodEquiv.symm (I₂, I₃)) :=
  prodEquiv.injective (by simp [prodEquiv_map_prodAssoc])

end Preorder

end NonemptyInterval

/-- For a family `U` in a meet-semilattice with `U s ⊓ U u ≤ U t` whenever `s ≤ t ≤ u`, an
inclusion of intervals `I ≤ J` gives `U J.fst ⊓ U J.snd ≤ U I.fst ⊓ U I.snd`. -/
theorem NonemptyInterval.inf_le_inf_of_le {S α : Type*} [PartialOrder S] [SemilatticeInf α]
    {U : S → α} (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ⊓ U u ≤ U t)
    {I J : NonemptyInterval S} (h : I ≤ J) : U J.fst ⊓ U J.snd ≤ U I.fst ⊓ U I.snd := by
  obtain ⟨h₁, h₂⟩ := NonemptyInterval.le_def.1 h
  exact le_inf (hU h₁ (I.fst_le_snd.trans h₂)) (hU (h₁.trans I.fst_le_snd) h₂)
