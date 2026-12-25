/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Sets.Compacts
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Open embeddings in `TopCat`: compact subsets and the range; restriction to a preimage

Let `f : Y ⟶ X` be an open embedding and `V` an open subset of `Y`. The compact subsets of `V`
correspond to the compact subsets of `X` inside the image `f(V)`: the image of a compact subset of
`V` is one (`TopologicalSpace.Compacts.map`), and the preimage of one is a compact subset of `V`,
since an inducing map takes compact sets inside its range back to compact sets
(`Topology.IsInducing.preimageCompacts`). These maps are inverse, and preserve inclusion both ways.

An open embedding `f : X ⟶ Y` is also a homeomorphism of `X` onto its range, the open subset
`hf.isOpenMap.functor.obj ⊤` of `Y`; it is built from Mathlib's
`Topology.IsEmbedding.homeomorphImage`.

For an open map `f`, the image of the preimage of an open `W` lies in `W`
(`IsOpenMap.functor_obj_map_obj_le`), stated in `Opens Y` so that it can feed `homOfLE`.

A continuous map `f : X ⟶ Y` restricts to a map `f⁻¹(U) → U` over an open `U` of `Y`; the file
names it as a morphism of `TopCat`, `TopologicalSpace.Opens.ofHomRestrictPreimage`, and
`TopologicalSpace.Opens.ofHomRestrictPreimage_comp_inclusion'` says that it commutes with `f` and
the inclusions of `f⁻¹(U)` and `U`.

## Main definitions

* `Topology.IsOpenEmbedding.compactsInsideOrderIso`: for an open embedding `f` and an open `V` of
  its domain, the order isomorphism between the compact subsets of `V` and those of `f(V)`.
* `Topology.IsOpenEmbedding.isoFunctorObjTop`: for an open embedding `f : X ⟶ Y`, the isomorphism
  in `TopCat` of `X` with the open subset `f(X)` of `Y`.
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

section Compacts

variable {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsOpenEmbedding f) (V : Opens Y)

/-- For an open embedding `f : Y ⟶ X` and an open `V ⊆ Y`, taking images along `f` is an order
isomorphism from the compact subsets of `V` to the compact subsets of `X` inside `f(V)`; its
inverse takes preimages along `f`. -/
@[expose] noncomputable def compactsInsideOrderIso :
    V.compactsInside ≃o (hf.isOpenMap.functor.obj V).compactsInside where
  toFun L := ⟨L.val.map f f.hom.continuous, Set.image_mono L.property⟩
  invFun K := ⟨hf.isInducing.preimageCompacts K.val.isCompact
      (K.property.trans (Set.image_subset_range _ _)),
    fun _ hy ↦ hf.injective.mem_set_image.1 (K.property hy)⟩
  left_inv _ := Subtype.ext <| Compacts.ext <| Set.preimage_image_eq _ hf.injective
  right_inv K := Subtype.ext <| Compacts.ext <|
    Set.image_preimage_eq_of_subset (K.property.trans (Set.image_subset_range _ _))
  map_rel_iff' := Set.image_subset_image_iff hf.injective

@[simp]
theorem coe_compactsInsideOrderIso_apply (L : V.compactsInside) :
    ((hf.compactsInsideOrderIso V L : Compacts X) : Set X) = f '' L.val :=
  (rfl)

@[simp]
theorem coe_compactsInsideOrderIso_symm_apply (K : (hf.isOpenMap.functor.obj V).compactsInside) :
    (((hf.compactsInsideOrderIso V).symm K : Compacts Y) : Set Y) = f ⁻¹' K.val :=
  (rfl)

end Compacts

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

end TopologicalSpace.Opens
