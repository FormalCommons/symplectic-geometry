/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.OpenCover
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# Gluing morphisms of sheaves along an open cover

Let `U : ι → Opens X` be an open cover of a topological space `X`, and let `F` and `G` be sheaves
on `X` with values in any category `C`. A family of morphisms
`φ i : (U i).sheafRestrict.obj F ⟶ (U i).sheafRestrict.obj G` agrees on the overlaps if, for opens
`V` of `U i` and `W` of `U j` whose images in `X` are equal, the components of `φ i` at `V` and
of `φ j` at `W` are equal once the sections over `V` and over `W` are identified with those over
their common image. Such a family is the family of restrictions of a unique morphism `F ⟶ G`
(`TopCat.Sheaf.glueHom`, `TopCat.Sheaf.sheafRestrict_map_glueHom` and
`TopCat.Sheaf.hom_ext_of_isOpenCover`), and that morphism is an isomorphism when every `φ i` is
one (`TopCat.Sheaf.isIso_glueHom`).

The images in `X` of the opens of the members `U i` are the opens of `X` that lie in some `U i`,
and they form a basis of the topology of `X`
(`TopologicalSpace.Opens.isBasis_range_isOpenEmbedding_ofHom_val_functor_obj`). On that basis, the
components of the `φ i` form a natural transformation, which Mathlib's
`TopCat.Sheaf.restrictHomEquivHom` extends to a morphism of sheaves; Mathlib's
`TopCat.Sheaf.hom_ext` and `TopCat.Sheaf.isIso_iff_isIso_basis` give its uniqueness and the
isomorphism statement.

## Main definitions

* `TopCat.Sheaf.glueHom`: the morphism `F ⟶ G` glued from morphisms of the restrictions to the
  members of an open cover that agree on the overlaps.

## Main results

* `TopCat.Sheaf.sheafRestrict_map_glueHom`: the restriction of the glued morphism to `U i` is
  `φ i`.
* `TopCat.Sheaf.hom_ext_of_isOpenCover`: two morphisms of sheaves with the same restrictions to
  every member of an open cover are equal.
* `TopCat.Sheaf.isIso_glueHom`: the glued morphism is an isomorphism when every `φ i` is one.
-/

public section

universe w v u

open CategoryTheory Opposite TopologicalSpace Topology

namespace TopologicalSpace.Opens

variable {X : TopCat.{w}} {ι : Type*} {U : ι → Opens X}

/-- The images in `X` of the opens of the members of an open cover form a basis of the topology
of `X`. -/
theorem isBasis_range_isOpenEmbedding_ofHom_val_functor_obj (hU : IsOpenCover U) :
    IsBasis (Set.range fun p : Σ i, Opens (U i) ↦
      (U p.1).isOpenEmbedding_ofHom_val.functor.obj p.2) := by
  refine isBasis_iff_nbhd.mpr fun {W x} hx ↦ ?_
  obtain ⟨i, hi⟩ := hU.exists_mem x
  refine ⟨_, ⟨⟨i, (Opens.map (U i).inclusion').obj W⟩, rfl⟩, ⟨⟨x, hi⟩, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy

end TopologicalSpace.Opens

namespace TopCat.Sheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} {F G : X.Sheaf C} {ι : Type*}
  {U : ι → Opens X} {φ : ∀ i, (U i).sheafRestrict.obj F ⟶ (U i).sheafRestrict.obj G}

/-- Morphisms of the restrictions to the members of an open cover that agree on the overlaps
are compatible with restriction from the image of an open of `U j` to the image of an open of
`U i` lying in it. -/
private theorem glueHom_compat
    (hφ : ∀ i j (V : Opens (U i)) (W : Opens (U j))
      (h : (U i).isOpenEmbedding_ofHom_val.functor.obj V =
        (U j).isOpenEmbedding_ofHom_val.functor.obj W),
      F.obj.map (eqToHom h).op ≫ (φ i).hom.app (op V) =
        (φ j).hom.app (op W) ≫ G.obj.map (eqToHom h).op)
    (i j : ι) (V : Opens (U i)) (W : Opens (U j))
    (h : (U i).isOpenEmbedding_ofHom_val.functor.obj V ≤
      (U j).isOpenEmbedding_ofHom_val.functor.obj W) :
    F.obj.map (homOfLE h).op ≫ (φ i).hom.app (op V) =
      (φ j).hom.app (op W) ≫ G.obj.map (homOfLE h).op := by
  set V' : Opens (U j) :=
    (Opens.map (U j).inclusion').obj ((U i).isOpenEmbedding_ofHom_val.functor.obj V)
  have e : (U i).isOpenEmbedding_ofHom_val.functor.obj V =
      (U j).isOpenEmbedding_ofHom_val.functor.obj V' := by
    refine le_antisymm (fun x hx ↦ ?_) (Set.image_preimage_subset _ _)
    obtain ⟨y, -, rfl⟩ := h hx
    exact ⟨y, hx, rfl⟩
  have hV'W : V' ≤ W := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := h hy
    rwa [← Subtype.ext hzy]
  have hsplit : homOfLE h =
      eqToHom e ≫ (U j).isOpenEmbedding_ofHom_val.functor.map (homOfLE hV'W) :=
    Subsingleton.elim _ _
  have hnat : F.obj.map ((U j).isOpenEmbedding_ofHom_val.functor.map (homOfLE hV'W)).op ≫
      (φ j).hom.app (op V') = (φ j).hom.app (op W) ≫
        G.obj.map ((U j).isOpenEmbedding_ofHom_val.functor.map (homOfLE hV'W)).op :=
    (φ j).hom.naturality (homOfLE hV'W).op
  rw [hsplit, op_comp, F.obj.map_comp, G.obj.map_comp]
  -- the composites pass through sections of the restricted sheaves, which are those of `F` and
  -- `G` only up to unfolding `sheafRestrict`, so `rw` cannot reassociate them
  exact (Category.assoc _ _ _).trans <| (congr_arg (_ ≫ ·) (hφ i j V V' e)).trans <|
    (Category.assoc _ _ _).symm.trans <| (congr_arg (· ≫ _) hnat).trans (Category.assoc _ _ _)

/-- The morphism of the induced presheaves on the basis of images of opens of the members of the
cover, given by the components of the `φ i`. -/
private noncomputable def glueHomAux
    (hφ : ∀ i j (V : Opens (U i)) (W : Opens (U j))
      (h : (U i).isOpenEmbedding_ofHom_val.functor.obj V =
        (U j).isOpenEmbedding_ofHom_val.functor.obj W),
      F.obj.map (eqToHom h).op ≫ (φ i).hom.app (op V) =
        (φ j).hom.app (op W) ≫ G.obj.map (eqToHom h).op) :
    (inducedFunctor fun p : Σ i, Opens (U i) ↦
        (U p.1).isOpenEmbedding_ofHom_val.functor.obj p.2).op ⋙ F.obj ⟶
      (inducedFunctor fun p : Σ i, Opens (U i) ↦
        (U p.1).isOpenEmbedding_ofHom_val.functor.obj p.2).op ⋙ G.obj where
  app p := (φ p.unop.1).hom.app (op p.unop.2)
  naturality _ _ f := glueHom_compat hφ _ _ _ _ f.unop.hom.le

/-- The morphism `F ⟶ G` glued from morphisms `φ i` of the restrictions of `F` and `G` to the
members of an open cover `U` that agree on the overlaps: for opens `V` of `U i` and `W` of `U j`
with the same image in `X`, the components of `φ i` at `V` and of `φ j` at `W` agree up to the
identification of the sections over `V` and over `W` with those over that image. -/
noncomputable def glueHom (hU : IsOpenCover U)
    (φ : ∀ i, (U i).sheafRestrict.obj F ⟶ (U i).sheafRestrict.obj G)
    (hφ : ∀ i j (V : Opens (U i)) (W : Opens (U j))
      (h : (U i).isOpenEmbedding_ofHom_val.functor.obj V =
        (U j).isOpenEmbedding_ofHom_val.functor.obj W),
      F.obj.map (eqToHom h).op ≫ (φ i).hom.app (op V) =
        (φ j).hom.app (op W) ≫ G.obj.map (eqToHom h).op) :
    F ⟶ G where
  hom := restrictHomEquivHom F.obj G
    (Opens.isBasis_range_isOpenEmbedding_ofHom_val_functor_obj hU) (glueHomAux hφ)

variable (hU : IsOpenCover U)
  (hφ : ∀ i j (V : Opens (U i)) (W : Opens (U j))
    (h : (U i).isOpenEmbedding_ofHom_val.functor.obj V =
      (U j).isOpenEmbedding_ofHom_val.functor.obj W),
    F.obj.map (eqToHom h).op ≫ (φ i).hom.app (op V) =
      (φ j).hom.app (op W) ≫ G.obj.map (eqToHom h).op)

/-- The component of the glued morphism at the image of an open `V` of `U i` is the component of
`φ i` at `V`. -/
@[simp]
theorem glueHom_hom_app (i : ι) (V : Opens (U i)) :
    (glueHom hU φ hφ).hom.app (op ((U i).isOpenEmbedding_ofHom_val.functor.obj V)) =
      (φ i).hom.app (op V) :=
  extend_hom_app F.obj G (Opens.isBasis_range_isOpenEmbedding_ofHom_val_functor_obj hU)
    (glueHomAux hφ) ⟨i, V⟩

/-- The restriction of the glued morphism to each member `U i` of the cover is `φ i`. -/
@[simp]
theorem sheafRestrict_map_glueHom (i : ι) :
    (U i).sheafRestrict.map (glueHom hU φ hφ) = φ i := by
  ext V
  exact glueHom_hom_app hU hφ i V.unop

include hU in
/-- Two morphisms of sheaves whose restrictions to every member of an open cover agree are
equal. -/
theorem hom_ext_of_isOpenCover {f g : F ⟶ G}
    (h : ∀ i, (U i).sheafRestrict.map f = (U i).sheafRestrict.map g) : f = g := by
  ext1
  refine hom_ext F.obj G (Opens.isBasis_range_isOpenEmbedding_ofHom_val_functor_obj hU)
    fun p ↦ ?_
  exact congr_arg (fun k ↦ k.hom.app (op p.2)) (h p.1)

/-- The glued morphism is an isomorphism when every `φ i` is one. -/
instance isIso_glueHom [∀ i, IsIso (φ i)] : IsIso (glueHom hU φ hφ) := by
  refine isIso_iff_isIso_basis (Opens.isBasis_range_isOpenEmbedding_ofHom_val_functor_obj hU)
    fun p ↦ ?_
  rw [glueHom_hom_app]
  have : IsIso (φ p.1).hom := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (φ p.1)))
  exact NatIso.isIso_app_of_isIso _ _

end TopCat.Sheaf

end
