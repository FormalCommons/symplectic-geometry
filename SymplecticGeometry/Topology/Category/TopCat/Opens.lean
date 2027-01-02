/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Category.TopCat.Opens

/-!
# Open embeddings in `TopCat`: the range; the inclusion of an open; restriction to a preimage

An open embedding `f : X ⟶ Y` is also a homeomorphism of `X` onto its range, the open subset
`hf.isOpenMap.functor.obj ⊤` of `Y`; it is built from Mathlib's
`Topology.IsEmbedding.homeomorphImage`.

For an open map `f`, the image of the preimage of an open `W` lies in `W`
(`IsOpenMap.functor_obj_map_obj_le`), stated in `Opens Y` so that it can feed `homOfLE`.

For an open subset `U` of `X`, Mathlib's `Opens.sheafRestrict` writes the inclusion of `U` as
`TopCat.ofHom` of `Subtype.val`, with source `TopCat.of U`, rather than as `U.inclusion'`. The
file names this map `TopologicalSpace.Opens.ofHomVal`, describes preimages of opens along it
(`TopologicalSpace.Opens.coe_map_ofHomVal_obj`, `TopologicalSpace.Opens.mem_map_ofHomVal_obj`),
and states that it is an open embedding (`TopologicalSpace.Opens.isOpenEmbedding_ofHomVal`, by
Mathlib's `TopologicalSpace.Opens.isOpenEmbedding`) whose image functor lands in `U`
(`TopologicalSpace.Opens.coe_isOpenEmbedding_ofHomVal_functor_obj_subset`, by Tau
Ceti's `TopologicalSpace.Opens.isOpenEmbedding_obj_le`).

A continuous map `f : X ⟶ Y` restricts to a map `f⁻¹(U) → U` over an open `U` of `Y`; the file
names it as a morphism of `TopCat`, `TopologicalSpace.Opens.ofHomRestrictPreimage`, and
`TopologicalSpace.Opens.ofHomRestrictPreimage_comp_inclusion'` says that it commutes with `f` and
the inclusions of `f⁻¹(U)` and `U`.

## Main definitions

* `Topology.IsOpenEmbedding.isoFunctorObjTop`: for an open embedding `f : X ⟶ Y`, the isomorphism
  in `TopCat` of `X` with the open subset `f(X)` of `Y`.
* `TopologicalSpace.Opens.ofHomVal`: the inclusion `TopCat.of U ⟶ X` of an open `U`, in the form
  that `Opens.sheafRestrict` uses.
* `TopologicalSpace.Opens.ofHomRestrictPreimage`: the restriction `f⁻¹(U) → U` of a morphism
  `f : X ⟶ Y` of `TopCat` to the preimage of an open `U` of `Y`.
-/

public section

open CategoryTheory TopologicalSpace

universe u

/-- For an open map `f : X ⟶ Y` and an open `W ⊆ Y`, the image of the preimage of `W` lies in `W`,
as an inequality of opens of `Y`. This is the counit of `IsOpenMap.adjunction` at `W`. -/
theorem IsOpenMap.functor_obj_map_obj_le {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenMap f)
    (W : Opens Y) : hf.functor.obj ((Opens.map f).obj W) ≤ W :=
  Set.image_preimage_subset _ _

namespace Topology.IsOpenEmbedding

section Range

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsOpenEmbedding f)

/-- An open embedding `f : X ⟶ Y` is a homeomorphism of `X` onto its image `f(X)`, the open subset
`hf.isOpenMap.functor.obj ⊤` of `Y`. -/
noncomputable def isoFunctorObjTop : X ≅ TopCat.of (hf.isOpenMap.functor.obj ⊤) :=
  TopCat.isoOfHomeo ((Homeomorph.Set.univ X).symm.trans (hf.isEmbedding.homeomorphImage _))

/-- The isomorphism `hf.isoFunctorObjTop` sends `x` to `f x`. -/
-- The map is read in `C(X, hf.isOpenMap.functor.obj ⊤)`, without `TopCat.of` around the
-- image: `simp` reduces `(TopCat.of _).carrier` in goals but not in the keys of a lemma, so it
-- finds the lemma only in this form.
@[simp]
theorem coe_isoFunctorObjTop_hom_apply (x : X) :
    (DFunLike.coe (F := C(X, hf.isOpenMap.functor.obj ⊤))
      (ConcreteCategory.hom hf.isoFunctorObjTop.hom) x : Y) = f x :=
  (rfl)

/-- The open embedding `f` is the homeomorphism onto its image followed by the inclusion of the
image. -/
theorem isoFunctorObjTop_hom_comp_inclusion' :
    hf.isoFunctorObjTop.hom ≫ (hf.isOpenMap.functor.obj ⊤).inclusion' = f :=
  (rfl)

/-- For an open subset `V` of the image `f(X)`, the image under `f` of the preimage of `V` under
the homeomorphism `X ≅ f(X)` is `V`, seen as an open subset of `Y`. -/
theorem functor_obj_map_isoFunctorObjTop_hom (V : Opens (hf.isOpenMap.functor.obj ⊤)) :
    hf.isOpenMap.functor.obj ((Opens.map hf.isoFunctorObjTop.hom).obj V) =
      (hf.isOpenMap.functor.obj ⊤).isOpenEmbedding.isOpenMap.functor.obj V := by
  ext y
  simp only [IsOpenMap.coe_functor_obj, Opens.map_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, -, hx⟩ := z.property
    obtain rfl : hf.isoFunctorObjTop.hom x = z := Subtype.ext hx
    exact ⟨x, hz, rfl⟩

end Range

end Topology.IsOpenEmbedding

namespace TopologicalSpace.Opens

section Inclusion

variable {X : TopCat.{u}} (U : Opens X)

/-- The inclusion `TopCat.of U ⟶ X` of an open subset `U`, written as `TopCat.ofHom` of
`Subtype.val` as in the definition of `Opens.sheafRestrict`. Unlike Mathlib's `U.inclusion'`, its
source is `TopCat.of U`. It is reducible, so that it unifies with the map inside
`Opens.sheafRestrict`. -/
abbrev ofHomVal : TopCat.of U ⟶ X :=
  -- Written as in Mathlib's `Opens.sheafRestrict`, and not as
  -- `TopCat.ofHom (ContinuousMap.subtypeVal _)`: that form is not the map of `Opens.sheafRestrict`
  -- up to reducible unfolding, and the proof of `coe_map_ofHomVal_obj` below fails with it.
  TopCat.ofHom ⟨_, continuous_subtypeVal⟩

lemma ofHomVal_def : U.ofHomVal = TopCat.ofHom ⟨_, continuous_subtypeVal⟩ :=
  (rfl)

/-- The inclusion `U.ofHomVal` sends a point `x` of `U` to `x` itself, as a point of `X`. -/
lemma ofHomVal_apply (x : U) : U.ofHomVal x = x.val :=
  (rfl)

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
`U.ofHomVal`, lies in `U`. This is Tau Ceti's `TopologicalSpace.Opens.isOpenEmbedding_obj_le`, which
is stated for the image functor of `U.inclusion'`; the two functors agree only up to unfolding, and
the callers need the form of `Opens.sheafRestrict`, as an inclusion of sets. -/
theorem coe_isOpenEmbedding_ofHomVal_functor_obj_subset (D : Opens U) :
    ((isOpenEmbedding_ofHomVal U).isOpenMap.functor.obj D : Set X) ⊆ U :=
  Opens.isOpenEmbedding_obj_le U D

end Inclusion

section RestrictPreimage

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y)

/-- The restriction `f⁻¹(U) → U` of a continuous map `f : X ⟶ Y` to the preimage of an open
`U` of `Y`, as a morphism of `TopCat`: `TopCat.ofHom` of Mathlib's
`ContinuousMap.restrictPreimage`. It is reducible, as `Opens.ofHomVal` is, so that it unifies with
that term where it is written out. -/
abbrev ofHomRestrictPreimage : TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of U :=
  TopCat.ofHom (f.hom.restrictPreimage U)

lemma ofHomRestrictPreimage_def :
    U.ofHomRestrictPreimage f = TopCat.ofHom (f.hom.restrictPreimage U) :=
  (rfl)

/-- The restriction `f⁻¹(U) → U` of `f` sends a point `x` of `f⁻¹(U)` to `f x`. -/
lemma coe_ofHomRestrictPreimage_apply (x : (Opens.map f).obj U) :
    (U.ofHomRestrictPreimage f x : Y) = f x :=
  (rfl)

/-- The restriction `f⁻¹(U) → U` of `f` followed by the inclusion of `U` is the inclusion of
`f⁻¹(U)` followed by `f`. -/
theorem ofHomRestrictPreimage_comp_inclusion' :
    U.ofHomRestrictPreimage f ≫ U.inclusion' = ((Opens.map f).obj U).inclusion' ≫ f :=
  (rfl)

end RestrictPreimage

end TopologicalSpace.Opens
