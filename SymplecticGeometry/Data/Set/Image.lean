/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Prod

/-!
# Ranges and images of composites

Supplements to `Mathlib/Data/Set/Image.lean`.

## Main results

* `Set.range_comp_eq_range_inter_of_range_eq_preimage`: if `range c = f ⁻¹' t`, then
  `range (f ∘ c) = range f ∩ t`.
* `Set.image_inter_image_eq_prod_singleton`: if `e (f s) = (g s, b)` whenever `f s ∈ S`, then
  `e` maps `S ∩ f '' J` onto `(g '' (J ∩ f ⁻¹' S)) ×ˢ {b}`.
* `Set.image_inter_inter_eq_image_inter_inter`: if `f x ∈ v ↔ x ∈ t` for `x ∈ u`, then
  `f '' (s ∩ t ∩ u) = f '' (s ∩ u) ∩ v`.
-/

public section

namespace Set

/-- If the range of `c` is the preimage of `t` under `f`, then the range of `f ∘ c` is the part of
`t` in the range of `f`. -/
theorem range_comp_eq_range_inter_of_range_eq_preimage {α β γ : Type*} {f : β → γ}
    {c : α → β} {t : Set γ} (h : range c = f ⁻¹' t) : range (f ∘ c) = range f ∩ t := by
  rw [range_comp, h, image_preimage_eq_range_inter]

/-- If a map `e : X → A × B` sends `f s` to `(g s, b)` whenever `f s` lies in `S`, then for every
`J` it maps the part of `f '' J` in `S` onto `(g '' (J ∩ f ⁻¹' S)) ×ˢ {b}`. -/
theorem image_inter_image_eq_prod_singleton {X N A B : Type*} {e : X → A × B} {S : Set X}
    {f : N → X} {g : N → A} {b : B} (hg : ∀ s ∈ f ⁻¹' S, e (f s) = (g s, b)) (J : Set N) :
    e '' (S ∩ f '' J) = (g '' (J ∩ f ⁻¹' S)) ×ˢ {b} := by
  rw [inter_comm, ← image_inter_preimage, image_image, prod_singleton, image_image]
  exact image_congr fun s hs => hg s hs.2

/-- If, on `u`, the map `f` sends a point into `v` exactly when the point lies in `t`, then the
image of the points of `s ∩ u` in `t` is the part in `v` of the image of `s ∩ u`. -/
theorem image_inter_inter_eq_image_inter_inter {α β : Type*} {f : α → β} {s t u : Set α}
    {v : Set β} (h : ∀ x ∈ u, f x ∈ v ↔ x ∈ t) : f '' (s ∩ t ∩ u) = f '' (s ∩ u) ∩ v := by
  ext y
  constructor
  · rintro ⟨x, ⟨⟨hs, ht⟩, hu⟩, rfl⟩
    exact ⟨⟨x, ⟨hs, hu⟩, rfl⟩, (h x hu).2 ht⟩
  · rintro ⟨⟨x, ⟨hs, hu⟩, rfl⟩, hv⟩
    exact ⟨x, ⟨⟨hs, (h x hu).1 hv⟩, hu⟩, rfl⟩

end Set

end
