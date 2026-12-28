/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.Lifting.Basic

/-!
# Lifts of maps from a contractible space

A map `p : E → B` with the homotopy lifting property with respect to a contractible space `A`
lifts every continuous map `f : A → B` that has a lift at one point
(`TauCeti.HasHomotopyLiftingProperty.exists_lift_of_contractibleSpace`). The proof contracts `A`
onto a point `a₀`, finds a point over `f a₀` by Tau Ceti's
`TauCeti.HasHomotopyLiftingProperty.exists_joined_of_joined`, and lifts the homotopy from the
constant map at `f a₀` to `f`, as in Tau Ceti's `TauCeti.HasHomotopyLiftingProperty.exists_section`,
which does this for `f` the identity of a contractible base.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, the homotopy lifting property.
-/

public section

namespace TauCeti

/-- A map `p` with the homotopy lifting property with respect to a contractible space `A` lifts
every continuous map `f : A → B` that has a lift at one point (`p e = f a`). -/
theorem HasHomotopyLiftingProperty.exists_lift_of_contractibleSpace {E B A : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A] [ContractibleSpace A]
    {p : E → B} (hp : HasHomotopyLiftingProperty p A) (f : C(A, B)) {a : A} {e : E}
    (he : p e = f a) : ∃ g : C(A, E), p ∘ g = f := by
  obtain ⟨a₀, ⟨H⟩⟩ := id_nullhomotopic A
  obtain ⟨⟨e₀, he₀⟩, -⟩ :=
    hp.exists_joined_of_joined (he ▸ (PathConnectedSpace.joined a a₀).map f.continuous)
  obtain ⟨G, hG, -⟩ := hp (.const A e₀) (f.comp H.symm.toContinuousMap)
    fun _ ↦ by simpa using he₀.symm
  exact ⟨⟨fun x ↦ G (1, x), by fun_prop⟩, funext fun x ↦ by simpa using congrFun hG (1, x)⟩

end TauCeti

end
