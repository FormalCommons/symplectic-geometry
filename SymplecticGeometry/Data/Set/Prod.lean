/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Prod

/-!
# Products of sets

Supplements to `Mathlib/Data/Set/Prod.lean`.

## Main results

* `Set.injOn_fst_prod_iff`: the graph `(q, x) ↦ (q, g (q, x))` of a map `g` on a product is
  injective on `T ×ˢ A` exactly when every slice `g (q, ·)` with `q ∈ T` is injective on `A`.
* `Set.preimage_fst_compl_singleton_subset_compl_singleton`: the points whose first coordinate
  differs from `x` lie in the complement of `(x, y)`.
* `Set.preimage_prodMap_prod_subset`: if `f ⁻¹' s' ⊆ s` and `g ⁻¹' t' ⊆ t`, then
  `Prod.map f g ⁻¹' (s' ×ˢ t') ⊆ s ×ˢ t`.
* `Set.preimage_prodMap_singleton_subset`: if `f ⁻¹' {x'} ⊆ {x}` and `g ⁻¹' {y'} ⊆ {y}`, then
  `Prod.map f g ⁻¹' {(x', y')} ⊆ {(x, y)}`.
-/

public section

namespace Set

/-- The graph `(q, x) ↦ (q, g (q, x))` of a map `g` on a product is injective on `T ×ˢ A`
exactly when every slice `g (q, ·)` with `q ∈ T` is injective on `A`. -/
theorem injOn_fst_prod_iff {α β γ : Type*} {g : α × β → γ} {T : Set α} {A : Set β} :
    InjOn (fun p ↦ (p.1, g p)) (T ×ˢ A) ↔ ∀ q ∈ T, InjOn (fun x ↦ g (q, x)) A := by
  refine ⟨fun h q hq x hx y hy hxy ↦
    (Prod.mk.inj (h (mk_mem_prod hq hx) (mk_mem_prod hq hy) (Prod.ext rfl hxy))).2, ?_⟩
  rintro h ⟨q, x⟩ ⟨hq, hx⟩ ⟨q', y⟩ ⟨-, hy⟩ hxy
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
  exact congrArg (Prod.mk q) (h q hq hx hy hxy)

/-- The points whose first coordinate differs from `x` differ from `(x, y)`. -/
theorem preimage_fst_compl_singleton_subset_compl_singleton {α β : Type*} (x : α) (y : β) :
    Prod.fst ⁻¹' ({x}ᶜ : Set α) ⊆ ({(x, y)}ᶜ : Set (α × β)) :=
  fun _ hp h ↦ hp (congrArg Prod.fst h)

/-- If the preimages of `s'` under `f` and of `t'` under `g` lie in `s` and `t`, then the
preimage of `s' ×ˢ t'` under `Prod.map f g` lies in `s ×ˢ t`. -/
theorem preimage_prodMap_prod_subset {α β γ δ : Type*} {f : α → γ} {g : β → δ} {s : Set α}
    {s' : Set γ} {t : Set β} {t' : Set δ} (hf : f ⁻¹' s' ⊆ s) (hg : g ⁻¹' t' ⊆ t) :
    Prod.map f g ⁻¹' (s' ×ˢ t') ⊆ s ×ˢ t := by
  rw [preimage_prod_map_prod]
  exact prod_mono hf hg

/-- If the preimages of `x'` under `f` and of `y'` under `g` lie in `{x}` and `{y}`, then the
preimage of `(x', y')` under `Prod.map f g` lies in `{(x, y)}`. -/
theorem preimage_prodMap_singleton_subset {α β γ δ : Type*} {f : α → γ} {g : β → δ} {x : α}
    {x' : γ} {y : β} {y' : δ} (hf : f ⁻¹' {x'} ⊆ {x}) (hg : g ⁻¹' {y'} ⊆ {y}) :
    Prod.map f g ⁻¹' {(x', y')} ⊆ {(x, y)} := by
  simpa only [singleton_prod_singleton] using preimage_prodMap_prod_subset hf hg

end Set

end
