/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.Basic
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Restrict.Nested

/-!
# Restricting an invariant pushforward to an open subset in two steps

Let a group `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, let `F` be a `G`-equivariant
sheaf of `k`-modules on `Y`, and let `q : Y ⟶ X` be continuous with `q ∘ ρ g = q`. For opens
`U' ≤ U` of `X`, the restriction to `U'` of the sheaf of invariant sections of `q_* F` can be
identified with an invariant pushforward on `U'` directly, by
`EquivariantStructure.sheafRestrictInvariantPushforwardIso` for `U'`, or in two steps: restrict
to `U` first, then to the open `relativeOpen h` of `U`, using
`sheafRestrictInvariantPushforwardIso` at each step, and come back to `U'` through Tau Ceti's
`TopologicalSpace.Opens.nestedRestrictionIso` on the base and
`EquivariantStructure.invariantPushforwardNestedRestrictIso` upstairs. This file shows that the
two identifications agree.

## Main results

* `EquivariantStructure.sheafRestrictInvariantPushforwardIso_trans`: the two identifications
  agree.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) {q : Y ⟶ X}
  (hq : ∀ g y, q (ρ g y) = q y) {U U' : Opens X} (h : U' ≤ U)

/-- For opens `U' ≤ U` of `X`, the identification `sheafRestrictInvariantPushforwardIso` of the
restriction to `U'` of the invariant pushforward along `q` is the composite of the inverse of
Tau Ceti's `nestedRestrictionIso h`, of the image under the functor of
`relativeSheafEquivalence h` of `sheafRestrictInvariantPushforwardIso` for `U`, restricted to
`relativeOpen h`, followed by `sheafRestrictInvariantPushforwardIso` for the open
`relativeOpen h` of `U`, and of `invariantPushforwardNestedRestrictIso`. -/
theorem sheafRestrictInvariantPushforwardIso_trans :
    (Opens.nestedRestrictionIso h).inv.app (e.invariantPushforward q hq) ≫
        (Opens.relativeSheafEquivalence h).functor.map
          ((Opens.relativeOpen h).sheafRestrict.map
              (e.sheafRestrictInvariantPushforwardIso q hq U).hom ≫
            ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).sheafRestrictInvariantPushforwardIso
              (U.ofHomRestrictPreimage q) (restrictPreimage_restrictAction_apply q hq U)
              (Opens.relativeOpen h)).hom) ≫
        (invariantPushforwardNestedRestrictIso e hq h).hom =
      (e.sheafRestrictInvariantPushforwardIso q hq U').hom := by
  sorry

end EquivariantStructure

end SymplecticGeometry

end
