/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Disjoint
public import SymplecticGeometry.Basic.PEquiv
import all SymplecticGeometry.Basic.PEquiv

/-!
# The partial function of a relation, and the index of a member of a family of sets

Tau Ceti's partial function `PEquiv.ofRelFun r` (copied in `SymplecticGeometry.Basic.PEquiv`) sends
`a` to some `b` with `r a b`, chosen when there are several, and to `none` when there is none.
Its value is `none` exactly when `a` is related to nothing (`PEquiv.ofRelFun_eq_none_iff`), and a
value `some b` is related to `a` (`PEquiv.rel_of_ofRelFun_eq_some`), for any relation; Tau Ceti's
`PEquiv.ofRelFun_eq_some_iff` gives the converse when each `a` is related to at most one `b`.

For a family of sets `K : ι → Set α`, the relation `x ∈ K i` makes
`PEquiv.ofRelFun (fun x i ↦ x ∈ K i) x` the index of a member of the family that contains `x`.
When the family is pairwise disjoint, it is `some i` exactly when `x ∈ K i`
(`PEquiv.ofRelFun_mem_eq_some_iff`). This is the function that glues a family of maps, each used
on one member of the family, with a default map used off their union, as in
`Option.elim (PEquiv.ofRelFun (fun x i ↦ x ∈ K i) x) f₀ f`.
-/

public section

open Function

namespace PEquiv

variable {α β ι : Type*} {r : α → β → Prop} {a : α} {b : β}

/-- `PEquiv.ofRelFun r` leaves `a` unmatched exactly when `a` is related to nothing. -/
theorem ofRelFun_eq_none_iff : ofRelFun r a = none ↔ ∀ b, ¬r a b := by
  unfold ofRelFun
  split_ifs with h <;> simp_all

/-- A value `some b` of `PEquiv.ofRelFun r` at `a` is related to `a`. -/
theorem rel_of_ofRelFun_eq_some (h : ofRelFun r a = some b) : r a b := by
  unfold ofRelFun at h
  split_ifs at h with h'
  exact Option.some.inj h ▸ h'.choose_spec

/-- For a pairwise disjoint family of sets `K`, the index `PEquiv.ofRelFun (fun x i ↦ x ∈ K i) x`
of a member containing `x` is `some i` exactly when `x ∈ K i`. -/
theorem ofRelFun_mem_eq_some_iff {K : ι → Set α} {x : α} (hK : Pairwise (Disjoint on K))
    {i : ι} : ofRelFun (fun x i ↦ x ∈ K i) x = some i ↔ x ∈ K i :=
  ofRelFun_eq_some_iff fun y _ _ hi hj ↦ hK.eq (Set.not_disjoint_iff.2 ⟨y, hi, hj⟩)

end PEquiv

end
