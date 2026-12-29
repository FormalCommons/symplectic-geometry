/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Filter.AtTopBot.Defs
import SymplecticGeometry.Order.Filter.AtTopBot.Cluster

/-!
# Distances of drifting heights given in families

Heights `σ r i n` come in families indexed by `r`, those of each family drifting apart:
`σ r j n - σ r i n → ∞` along a filter whenever `i < j`. Then the distance of two distinct heights
of one family, indexed by `a ≠ b : Σ r, κ r` with `a.1 = b.1`, tends to infinity
(`SymplecticGeometry.tendsto_abs_sub_atTop_of_ne_of_fst_eq`). This is Tau Ceti's
`TauCeti.tendsto_abs_sub_atTop_of_ne`, applied in the family of `a` and `b`.
-/

public section

open Filter

namespace SymplecticGeometry

variable {ι α G : Type*} {κ : ι → Type*} [AddCommGroup G] [LinearOrder G] {l : Filter α}

/-- **The distances of drifting heights of one family tend to infinity.** Let heights `σ r i n`
be given in families indexed by `r`, with `σ r j n - σ r i n → ∞` for all `r` and `i < j`. Then
`|σ a.1 a.2 n - σ b.1 b.2 n| → ∞` for any two distinct indices `a ≠ b` of the same family,
`a.1 = b.1`. -/
theorem tendsto_abs_sub_atTop_of_ne_of_fst_eq [∀ r, LinearOrder (κ r)] {σ : ∀ r, κ r → α → G}
    (hσ : ∀ r i j, i < j → Tendsto (fun n ↦ σ r j n - σ r i n) l atTop) {a b : Σ r, κ r}
    (hab : a ≠ b) (hr : a.1 = b.1) :
    Tendsto (fun n ↦ |σ a.1 a.2 n - σ b.1 b.2 n|) l atTop := by
  obtain ⟨r, i⟩ := a
  obtain ⟨r', j⟩ := b
  obtain rfl : r = r' := hr
  exact TauCeti.tendsto_abs_sub_atTop_of_ne (hσ r) fun h : i = j ↦ hab (h ▸ rfl)

end SymplecticGeometry
