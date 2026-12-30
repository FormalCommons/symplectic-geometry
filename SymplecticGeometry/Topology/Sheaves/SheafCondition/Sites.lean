/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Continuity of functors on opens for spaces of the form `TopCat.of T`

For a continuous map `f : X ⟶ Y` of topological spaces, taking preimages of opens,
`TopologicalSpace.Opens.map f`, is a continuous functor for the Grothendieck topologies of open
covers: Mathlib's instance `instIsContinuousOpensCarrierMapGrothendieckTopology` in
`Mathlib.Topology.Sheaves.SheafCondition.Sites`. Instance search does not find that instance when
the source or the target of `f` is written `TopCat.of T`: the carrier of `TopCat.of T` reduces to
`T`, and the instance is keyed on `TopCat.carrier _`.

This file restates the instance once, for `f : TopCat.of S ⟶ TopCat.of T` over bare types `S` and
`T`. Since `TopCat.of S` unifies with every `X : TopCat`, instance search finds this one statement
for maps between any two spaces, whether each is written `TopCat.of T` or not, such as the
inclusion of an open subset. It is Mathlib's instance itself.

In the other direction, for an open subset `U` of `X`, Mathlib's `Opens.sheafRestrict` writes the
inclusion of `U` as `TopCat.ofHom` of `Subtype.val`, and instance search does not identify it with
`U.inclusion'`. The file names this map `Opens.ofHomVal`, and states that it is an open
embedding, by Mathlib's `TopologicalSpace.Opens.isOpenEmbedding`, and that its image functor is
continuous, by Mathlib's `Topology.IsOpenEmbedding.functor_isContinuous`, as an instance in that
form. As for `Opens.map`, the instance is stated for an open of `TopCat.of T` over a bare type
`T`, and instance search then finds it for an open of any space.

Last, on an empty space every sieve covers, so the Grothendieck topology of open covers is the
top topology, and Mathlib's `CategoryTheory.Sheaf.isTerminalOfEqTop` then makes every sheaf on
the space terminal. Mathlib's API for terminal objects (`Limits.IsTerminal.from`,
`Limits.IsTerminal.uniqueUpToIso`, `Limits.IsTerminal.hom_ext`) gives from this a morphism, an
isomorphism, and the equality of any two morphisms between two sheaves on an empty space.

## Main declarations

* `TopologicalSpace.Opens.isContinuous_map_of_source_target`: for `f : TopCat.of S ⟶ TopCat.of T`,
  and so for every continuous map of spaces.
* `TopologicalSpace.Opens.ofHomVal`: the inclusion `TopCat.of U ⟶ X` of an open `U`, in the form
  that `Opens.sheafRestrict` uses.
* `TopologicalSpace.Opens.coe_map_ofHomVal_obj`: the preimage of an open along it, as a set, is
  the preimage under `Subtype.val`.
* `TopologicalSpace.Opens.mem_map_ofHomVal_obj`: a point of `U` lies in the preimage of an open
  `V` along it exactly when it lies in `V`.
* `TopologicalSpace.Opens.isOpenEmbedding_ofHomVal`: the inclusion of an open `U`, in the form
  that `Opens.sheafRestrict` uses, is an open embedding.
* `TopologicalSpace.Opens.isContinuous_functor_isOpenEmbedding_ofHomVal`: its image functor is
  continuous for the Grothendieck topologies of open covers.
* `Opens.grothendieckTopology_eq_top_of_isEmpty`: on an empty space, the Grothendieck topology of
  open covers is `⊤`.
* `TopCat.Sheaf.isTerminalOfIsEmpty`: every sheaf on an empty space is terminal.
* `TopCat.Sheaf.hom_ext_of_isEmpty`: two morphisms of sheaves on an empty space are equal.
-/

public section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {X : TopCat.{u}}

/-- Taking preimages of opens along a continuous map from `TopCat.of S` to `TopCat.of T` is
continuous for the Grothendieck topologies of open covers.

The spaces are written `TopCat.of S` and `TopCat.of T` so that instance search finds this for
maps between any two spaces, written `TopCat.of _` or not. -/
instance isContinuous_map_of_source_target (f : TopCat.of S ⟶ TopCat.of T) :
    (Opens.map f).IsContinuous (Opens.grothendieckTopology (TopCat.of T))
      (Opens.grothendieckTopology (TopCat.of S)) :=
  instIsContinuousOpensCarrierMapGrothendieckTopology f

section Inclusion

variable (U : Opens X)

/-- The inclusion `TopCat.of U ⟶ X` of an open subset `U`, written as `TopCat.ofHom` of
`Subtype.val` as in the definition of `Opens.sheafRestrict`. Unlike Mathlib's `U.inclusion'`, its
source is `TopCat.of U`. It is reducible, so that it unifies with the map inside
`Opens.sheafRestrict`. -/
abbrev ofHomVal : TopCat.of U ⟶ X :=
  -- Written as in Mathlib's `Opens.sheafRestrict`, and not as
  -- `TopCat.ofHom (ContinuousMap.subtypeVal _)`: that form is not the map of `Opens.sheafRestrict`
  -- up to reducible unfolding, and the proof of `coe_map_ofHomVal_obj` below fails with it.
  TopCat.ofHom ⟨_, continuous_subtypeVal⟩

/-- The preimage of an open `V` of `X` along the inclusion `U.ofHomVal` is the preimage of `V`
under `Subtype.val`.

The opens on the left are written `Opens U` rather than `Opens (TopCat.of U)`, the form that
`simp` puts them in, so that `simp` uses this lemma. -/
@[simp]
theorem coe_map_ofHomVal_obj (V : Opens X) :
    SetLike.coe (A := Opens U) ((Opens.map U.ofHomVal).obj V) = Subtype.val ⁻¹' V := by
  rw [Opens.map_coe]
  simp

/-- A point `x` of `U` lies in the preimage of an open `V` of `X` along the inclusion
`U.ofHomVal` exactly when `x` lies in `V`.

As for `coe_map_ofHomVal_obj`, the opens on the left are written `Opens U`, so that `simp` uses
this lemma. -/
@[simp]
theorem mem_map_ofHomVal_obj {V : Opens X} {x : U} :
    Membership.mem (γ := Opens U) ((Opens.map U.ofHomVal).obj V) x ↔ x.val ∈ V :=
  Opens.mem_map

/-- The inclusion of an open subset `U` is an open embedding, with the inclusion written as
`TopCat.ofHom` of `Subtype.val`, as in the definition of `Opens.sheafRestrict`. -/
theorem isOpenEmbedding_ofHomVal : Topology.IsOpenEmbedding U.ofHomVal :=
  U.isOpenEmbedding

/-- The image in `X` of an open `D` of `U`, under the image functor of the inclusion
`U.ofHomVal`, lies in `U`. This is Tau Ceti's `TopologicalSpace.Opens.isOpenEmbedding_obj_le`, as an
inclusion of sets and with the image functor in the form that `Opens.sheafRestrict` uses. -/
theorem coe_isOpenEmbedding_ofHomVal_functor_obj_subset (D : Opens U) :
    ((isOpenEmbedding_ofHomVal U).isOpenMap.functor.obj D : Set X) ⊆ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

end Inclusion

/-- The image functor of the inclusion of an open subset `U`, in the form that
`Opens.sheafRestrict` uses, is continuous for the Grothendieck topologies of opens. Instance search
does not see through `U.inclusion'`, so `U.isOpenEmbedding.functor_isContinuous` does not apply
there.

The ambient space is written `TopCat.of T` so that instance search finds this both for an open of
`TopCat.of T` and for an open of any `X : TopCat`. -/
instance isContinuous_functor_isOpenEmbedding_ofHomVal (U : Opens T) :
    (isOpenEmbedding_ofHomVal (X := TopCat.of T) U).functor.IsContinuous
      (Opens.grothendieckTopology (TopCat.of U)) (Opens.grothendieckTopology (TopCat.of T)) :=
  (isOpenEmbedding_ofHomVal (X := TopCat.of T) U).functor_isContinuous

end TopologicalSpace.Opens

/-- On an empty space, the Grothendieck topology of open covers is the top topology: every sieve,
the empty one included, covers every open set, since an open set has no points to cover. -/
theorem Opens.grothendieckTopology_eq_top_of_isEmpty (T : Type u) [TopologicalSpace T]
    [IsEmpty T] : Opens.grothendieckTopology T = ⊤ :=
  (GrothendieckTopology.eq_top_iff _).2 fun _ x _ => isEmptyElim x

namespace TopCat.Sheaf

/-- Every sheaf on an empty space is a terminal object of the category of sheaves. So between
any two sheaves `F` and `G` on an empty space there is a morphism `(isTerminalOfIsEmpty G).from F`
and an isomorphism `(isTerminalOfIsEmpty F).uniqueUpToIso (isTerminalOfIsEmpty G)`. -/
noncomputable def isTerminalOfIsEmpty {C : Type*} [Category C] {X : TopCat} [IsEmpty X]
    (F : X.Sheaf C) : Limits.IsTerminal F :=
  Sheaf.isTerminalOfEqTop (Opens.grothendieckTopology_eq_top_of_isEmpty X) F

/-- Two morphisms of sheaves on an empty space are equal, since the target is terminal
(`TopCat.Sheaf.isTerminalOfIsEmpty`). -/
theorem hom_ext_of_isEmpty {C : Type*} [Category C] {X : TopCat} [IsEmpty X] {F G : X.Sheaf C}
    (f g : F ⟶ G) : f = g :=
  (isTerminalOfIsEmpty G).hom_ext f g

end TopCat.Sheaf

end
