/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Basic

/-!
# Zero sets of Kuranishi maps

Facts about Tau Ceti's zero sets `TauCeti.kuranishiZeroSet` of a family of Kuranishi maps,
the domains of the footprint maps of an implicit atlas.

## Main results

* `TauCeti.isClosed_kuranishiZeroSet`: the zero set of continuous Kuranishi maps with values in
  T1 spaces is closed.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 3.1.1.
-/

public section

namespace TauCeti

/-- **The zero set of continuous Kuranishi maps is closed**: when each Kuranishi map
`s J α : T J → E α` is continuous and each `E α` is T1, the set of points of `T J` where the maps
of the indices of `J \ I` vanish is closed. -/
theorem isClosed_kuranishiZeroSet {A : Type*} {T : Finset A → Type*} {E : A → Type*}
    [∀ J, TopologicalSpace (T J)] [∀ α, TopologicalSpace (E α)] [∀ α, Zero (E α)]
    [∀ α, T1Space (E α)] {s : ∀ (J : Finset A) (α : J), T J → E α} {I J : Finset A}
    (hs : ∀ α, Continuous (s J α)) : IsClosed (kuranishiZeroSet s I J) := by
  have : kuranishiZeroSet s I J = ⋂ (α : J) (_ : α.val ∉ I), s J α ⁻¹' {0} := by
    ext; simp
  rw [this]
  exact isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage (hs α)

end TauCeti

end
