/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Homeomorph.Cast

/-!
# Families of maps along `Homeomorph.cast`

For a family of topological spaces `X : ι → Type*` and an equality of indices `h : i = j`, Tau
Ceti's `Homeomorph.cast X h : X i ≃ₜ X j` is the identity once `h` is `rfl`. So every family of
maps out of the spaces `X i` takes the same value at `x : X i` and at its cast in `X j`. This file
states that once, for families such as the strata maps and the Kuranishi maps of the thickenings
`X_I` of an implicit atlas, at equal finite sets of indices `I = I'`. It also states that the
cast and its inverse send each point to one heterogeneously equal to it.

## Main statements

* `Homeomorph.apply_cast`: `F j (Homeomorph.cast X h x) = F i x` for a family of maps
  `F : ∀ i, X i → β`.
* `Homeomorph.apply_mk_cast`: the same for a family `F i k` indexed in addition by the elements `k`
  of a set that depends on `i`, such as the Kuranishi maps `X_I → E_α` at the indices `α ∈ I`,
  whose codomain depends on `k`.
* `Homeomorph.cast_mem_iff`: the cast along `h` carries a family of sets `S i ⊆ X i` at `i` to
  the family at `j`.
* `Homeomorph.cast_apply_heq`, `Homeomorph.cast_symm_apply_heq`: the cast along `h` and its inverse
  send each point to one heterogeneously equal to it.
-/

public section

namespace Homeomorph

variable {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]

/-- A family of maps `F i : X i → β` takes the same value at `x : X i` and at its cast along
`h : i = j`. -/
theorem apply_cast {β : Sort*} (F : ∀ i, X i → β) {i j : ι} (h : i = j) (x : X i) :
    F j (cast X h x) = F i x := by
  subst h
  rw [cast_refl X, refl_apply, id_eq]

/-- A family of maps `F i k : X i → β k`, indexed by `i` and by the elements `k` of a set that
depends on `i`, takes the same value at `x : X i` and at its cast along `h : i = j`, for each `k`
in both sets. -/
theorem apply_mk_cast {κ : Type*} {P : ι → κ → Prop} {β : κ → Sort*}
    (F : ∀ i, (k : {k // P i k}) → X i → β k) {i j : ι} (h : i = j) (k : κ) (hk : P i k)
    (hk' : P j k) (x : X i) : F j ⟨k, hk'⟩ (cast X h x) = F i ⟨k, hk⟩ x := by
  subst h
  rw [cast_refl X, refl_apply, id_eq]

/-- The cast along `h : i = j` sends a point into the member at `j` of a family of sets
`S i ⊆ X i` exactly when the point lies in its member at `i`. -/
theorem cast_mem_iff (S : ∀ i, Set (X i)) {i j : ι} (h : i = j) (x : X i) :
    cast X h x ∈ S j ↔ x ∈ S i :=
  iff_of_eq (apply_cast X (fun i x ↦ x ∈ S i) h x)

/-- `Homeomorph.cast X h` sends `x` to a point heterogeneously equal to `x`. -/
theorem cast_apply_heq {i j : ι} (h : i = j) (x : X i) : cast X h x ≍ x :=
  heq_of_eq_of_heq (cast_apply X h x) (cast_heq _ _)

/-- The inverse of `Homeomorph.cast X h` sends `x` to a point heterogeneously equal to `x`. -/
theorem cast_symm_apply_heq {i j : ι} (h : i = j) (x : X j) : (cast X h).symm x ≍ x := by
  rw [cast_symm]
  exact cast_apply_heq X h.symm x

end Homeomorph
