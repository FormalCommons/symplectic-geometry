/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sets.OpenCover
public import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks
public import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# Gluing morphisms of sheaves along an open cover

Let `U : ι → Opens X` be an open cover of a topological space `X`, and let `F` and `G` be sheaves
on `X` with values in any category `C`. A family of morphisms
`φ i : (U i).sheafRestrict.obj F ⟶ (U i).sheafRestrict.obj G` agrees on the overlaps if, for opens
`V` of `U i` and `W` of `U j` whose images in `X` are equal, the components of `φ i` at `V` and
of `φ j` at `W` are equal once the sections over `V` and over `W` are identified with those over
their common image (`TopCat.Sheaf.AgreeOnOverlaps`). Such a family is the family of restrictions
of a unique morphism `F ⟶ G` (`TopCat.Sheaf.glueHom`, `TopCat.Sheaf.sheafRestrict_map_glueHom` and
`TopCat.Sheaf.hom_ext_of_isOpenCover`), and that morphism is an isomorphism when every `φ i` is
one (`TopCat.Sheaf.isIso_glueHom`); so isomorphisms of the restrictions that agree on the
overlaps glue to an isomorphism `F ≅ G` (`TopCat.Sheaf.glueIso`).

The images in `X` of the opens of the members `U i` are the opens of `X` that lie in some `U i`,
and they form a basis of the topology of `X`
(`TopologicalSpace.Opens.isBasis_range_isOpenEmbedding_ofHomVal_functor_obj`). On that basis, the
components of the `φ i` form a natural transformation, which Mathlib's
`TopCat.Sheaf.restrictHomEquivHom` extends to a morphism of sheaves; Mathlib's
`TopCat.Sheaf.hom_ext` and `TopCat.Sheaf.isIso_iff_isIso_basis` give its uniqueness and the
isomorphism statement.

For sheaves with values in a concrete category whose forgetful functor preserves limits and
filtered colimits and reflects isomorphisms, sections are determined by their germs, so the
hypothesis of the gluing can be checked on stalks: if, for each point `x` of `U i ⊓ U j`, the stalk
maps of `φ i` and `φ j` at `x`, read through the isomorphisms between the stalks of a
restriction and those of the sheaf (`TopologicalSpace.Opens.sheafRestrictStalkMap`), are equal,
then the `φ i` agree on the overlaps (`TopCat.Sheaf.agreeOnOverlaps_of_sheafRestrictStalkMap_eq`).
In any category with colimits, the stalk map of the glued morphism at a point of `U i`, read
through the same isomorphisms, is that of `φ i` (`TopCat.Sheaf.stalkFunctor_map_glueHom`).

For sheaves with values in such a concrete category, both combine when the stalk maps of the
`φ i` at each point `x` are all one given map `ψ x`:
`TopCat.Sheaf.glueHomOfStalkMap` and `TopCat.Sheaf.glueIsoOfStalkMap` glue the `φ i` from that
hypothesis alone, and the stalk map of the glued morphism at `x` is `ψ x`
(`TopCat.Sheaf.stalkFunctor_map_glueHomOfStalkMap`).

## Main definitions

* `TopCat.Sheaf.AgreeOnOverlaps`: a family of morphisms of the restrictions to the members of an
  open cover agrees on the overlaps.
* `TopCat.Sheaf.glueHom`: the morphism `F ⟶ G` glued from morphisms of the restrictions to the
  members of an open cover that agree on the overlaps.
* `TopCat.Sheaf.glueIso`: the isomorphism `F ≅ G` glued from isomorphisms of the restrictions to
  the members of an open cover whose morphisms agree on the overlaps.
* `TopCat.Sheaf.glueHomOfStalkMap`, `TopCat.Sheaf.glueIsoOfStalkMap`: the morphism and the
  isomorphism glued from morphisms or isomorphisms of the restrictions whose stalk maps at each
  point `x` are a given map `ψ x`.

## Main results

* `TopCat.Sheaf.sheafRestrict_map_glueHom`: the restriction of the glued morphism to `U i` is
  `φ i`.
* `TopCat.Sheaf.hom_ext_of_isOpenCover`: two morphisms of sheaves with the same restrictions to
  every member of an open cover are equal.
* `TopCat.Sheaf.isIso_glueHom`: the glued morphism is an isomorphism when every `φ i` is one.
* `TopCat.Sheaf.stalkFunctor_map_glueHom`: the stalk map of the glued morphism at a point of
  `U i` is that of `φ i`.
* `TopCat.Sheaf.agreeOnOverlaps_of_sheafRestrictStalkMap_eq`: morphisms of the restrictions
  whose stalk maps agree at the points of the overlaps agree on the overlaps, for sheaves with
  values in a suitable concrete category.
* `TopCat.Sheaf.stalkFunctor_map_glueHomOfStalkMap`: the stalk map of `glueHomOfStalkMap` at `x`
  is `ψ x`.
-/

public section

universe w v u

open CategoryTheory Opposite TopologicalSpace Topology

namespace TopologicalSpace.Opens

variable {X : TopCat.{w}} {ι : Type*} {U : ι → Opens X}

/-- The images in `X` of the opens of the members of an open cover form a basis of the topology
of `X`. -/
theorem isBasis_range_isOpenEmbedding_ofHomVal_functor_obj (hU : IsOpenCover U) :
    IsBasis (Set.range fun p : Σ i, Opens (U i) ↦
      (U p.1).isOpenEmbedding_ofHomVal.functor.obj p.2) := by
  refine isBasis_iff_nbhd.mpr fun {W x} hx ↦ ?_
  obtain ⟨i, hi⟩ := hU.exists_mem x
  refine ⟨_, ⟨⟨i, (Opens.map (U i).inclusion').obj W⟩, rfl⟩, ⟨⟨x, hi⟩, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy

end TopologicalSpace.Opens

namespace TopCat.Sheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} {F G : X.Sheaf C} {ι : Type*}
  {U : ι → Opens X} {φ : ∀ i, (U i).sheafRestrict.obj F ⟶ (U i).sheafRestrict.obj G}

variable (φ) in
/-- A family of morphisms `φ i` of the restrictions of `F` and `G` to the opens `U i` agrees on
the overlaps if, for opens `V` of `U i` and `W` of `U j` with the same image in `X`, the
components of `φ i` at `V` and of `φ j` at `W` agree once the sections over `V` and over `W` are
identified with those over that image. -/
def AgreeOnOverlaps : Prop :=
  ∀ i j (V : Opens (U i)) (W : Opens (U j))
    (h : (U i).isOpenEmbedding_ofHomVal.functor.obj V =
      (U j).isOpenEmbedding_ofHomVal.functor.obj W),
    F.obj.map (eqToHom h).op ≫ (φ i).hom.app (op V) =
      (φ j).hom.app (op W) ≫ G.obj.map (eqToHom h).op

theorem agreeOnOverlaps_def :
    AgreeOnOverlaps φ ↔ ∀ i j (V : Opens (U i)) (W : Opens (U j))
      (h : (U i).isOpenEmbedding_ofHomVal.functor.obj V =
        (U j).isOpenEmbedding_ofHomVal.functor.obj W),
      F.obj.map (eqToHom h).op ≫ (φ i).hom.app (op V) =
        (φ j).hom.app (op W) ≫ G.obj.map (eqToHom h).op :=
  (Iff.rfl)

/-- Morphisms of the restrictions to the members of an open cover that agree on the overlaps
are compatible with restriction from the image of an open of `U j` to the image of an open of
`U i` lying in it. -/
private theorem glueHom_compat (hφ : AgreeOnOverlaps φ)
    (i j : ι) (V : Opens (U i)) (W : Opens (U j))
    (h : (U i).isOpenEmbedding_ofHomVal.functor.obj V ≤
      (U j).isOpenEmbedding_ofHomVal.functor.obj W) :
    F.obj.map (homOfLE h).op ≫ (φ i).hom.app (op V) =
      (φ j).hom.app (op W) ≫ G.obj.map (homOfLE h).op := by
  set V' : Opens (U j) :=
    (Opens.map (U j).inclusion').obj ((U i).isOpenEmbedding_ofHomVal.functor.obj V)
  have e : (U i).isOpenEmbedding_ofHomVal.functor.obj V =
      (U j).isOpenEmbedding_ofHomVal.functor.obj V' := by
    refine le_antisymm (fun x hx ↦ ?_) (Set.image_preimage_subset _ _)
    obtain ⟨y, -, rfl⟩ := h hx
    exact ⟨y, hx, rfl⟩
  have hV'W : V' ≤ W := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := h hy
    rwa [← Subtype.ext hzy]
  have hsplit : homOfLE h =
      eqToHom e ≫ (U j).isOpenEmbedding_ofHomVal.functor.map (homOfLE hV'W) :=
    Subsingleton.elim _ _
  have hnat : F.obj.map ((U j).isOpenEmbedding_ofHomVal.functor.map (homOfLE hV'W)).op ≫
      (φ j).hom.app (op V') = (φ j).hom.app (op W) ≫
        G.obj.map ((U j).isOpenEmbedding_ofHomVal.functor.map (homOfLE hV'W)).op :=
    (φ j).hom.naturality (homOfLE hV'W).op
  rw [hsplit, op_comp, F.obj.map_comp, G.obj.map_comp]
  -- the composites pass through sections of the restricted sheaves, which are those of `F` and
  -- `G` only up to unfolding `sheafRestrict`, so `rw` cannot reassociate them
  exact (Category.assoc _ _ _).trans <|
    (congr_arg (_ ≫ ·) (agreeOnOverlaps_def.1 hφ i j V V' e)).trans <|
    (Category.assoc _ _ _).symm.trans <| (congr_arg (· ≫ _) hnat).trans (Category.assoc _ _ _)

/-- The morphism of the induced presheaves on the basis of images of opens of the members of the
cover, given by the components of the `φ i`. -/
private noncomputable def glueHomAux (hφ : AgreeOnOverlaps φ) :
    (inducedFunctor fun p : Σ i, Opens (U i) ↦
        (U p.1).isOpenEmbedding_ofHomVal.functor.obj p.2).op ⋙ F.obj ⟶
      (inducedFunctor fun p : Σ i, Opens (U i) ↦
        (U p.1).isOpenEmbedding_ofHomVal.functor.obj p.2).op ⋙ G.obj where
  app p := (φ p.unop.1).hom.app (op p.unop.2)
  naturality _ _ f := glueHom_compat hφ _ _ _ _ f.unop.hom.le

/-- The morphism `F ⟶ G` glued from morphisms `φ i` of the restrictions of `F` and `G` to the
members of an open cover `U` that agree on the overlaps: for opens `V` of `U i` and `W` of `U j`
with the same image in `X`, the components of `φ i` at `V` and of `φ j` at `W` agree up to the
identification of the sections over `V` and over `W` with those over that image. -/
noncomputable def glueHom (hU : IsOpenCover U)
    (φ : ∀ i, (U i).sheafRestrict.obj F ⟶ (U i).sheafRestrict.obj G)
    (hφ : AgreeOnOverlaps φ) : F ⟶ G where
  hom := restrictHomEquivHom F.obj G
    (Opens.isBasis_range_isOpenEmbedding_ofHomVal_functor_obj hU) (glueHomAux hφ)

variable (hU : IsOpenCover U) (hφ : AgreeOnOverlaps φ)

/-- The component of the glued morphism at the image of an open `V` of `U i` is the component of
`φ i` at `V`. -/
-- Not `@[simp]`: the right side has the type of the left only by unfolding `Opens.sheafRestrict`.
-- `simp` rewrites with this lemma but then cannot close the goal it leaves.
theorem glueHom_hom_app (i : ι) (V : Opens (U i)) :
    (glueHom hU φ hφ).hom.app (op ((U i).isOpenEmbedding_ofHomVal.functor.obj V)) =
      (φ i).hom.app (op V) :=
  extend_hom_app F.obj G (Opens.isBasis_range_isOpenEmbedding_ofHomVal_functor_obj hU)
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
  refine hom_ext F.obj G (Opens.isBasis_range_isOpenEmbedding_ofHomVal_functor_obj hU)
    fun p ↦ ?_
  exact congr_arg (fun k ↦ k.hom.app (op p.2)) (h p.1)

/-- The glued morphism is an isomorphism when every `φ i` is one. -/
instance isIso_glueHom [∀ i, IsIso (φ i)] : IsIso (glueHom hU φ hφ) := by
  refine isIso_iff_isIso_basis (Opens.isBasis_range_isOpenEmbedding_ofHomVal_functor_obj hU)
    fun p ↦ ?_
  rw [glueHom_hom_app]
  exact NatIso.isIso_app_of_isIso _ _

/-- The isomorphism `F ≅ G` glued from isomorphisms `φ i` of the restrictions of `F` and `G` to
the members of an open cover `U` whose morphisms agree on the overlaps. -/
noncomputable def glueIso (hU : IsOpenCover U)
    (φ : ∀ i, (U i).sheafRestrict.obj F ≅ (U i).sheafRestrict.obj G)
    (hφ : AgreeOnOverlaps fun i ↦ (φ i).hom) : F ≅ G :=
  asIso (glueHom hU (fun i ↦ (φ i).hom) hφ)

@[simp]
theorem glueIso_hom (hU : IsOpenCover U)
    (φ : ∀ i, (U i).sheafRestrict.obj F ≅ (U i).sheafRestrict.obj G)
    (hφ : AgreeOnOverlaps fun i ↦ (φ i).hom) :
    (glueIso hU φ hφ).hom = glueHom hU (fun i ↦ (φ i).hom) hφ :=
  (rfl)

end TopCat.Sheaf

namespace TopCat.Sheaf

section Stalks

variable {C : Type u} [Category.{v} C] [Limits.HasColimits C] {X : TopCat.{v}} {F G : X.Sheaf C}
  {ι : Type*} {U : ι → Opens X} {φ : ∀ i, (U i).sheafRestrict.obj F ⟶ (U i).sheafRestrict.obj G}

/-- The map on the stalks at a point `x` of `U i` induced by the glued morphism is the one induced
by `φ i` at `x`, read through the isomorphisms between the stalks of the restrictions of `F` and
`G` to `U i` and those of `F` and `G` (`TopologicalSpace.Opens.sheafRestrictStalkMap`). -/
@[reassoc]
theorem stalkFunctor_map_glueHom (hU : IsOpenCover U) (hφ : AgreeOnOverlaps φ)
    {x : X} (i : ι) (hx : x ∈ U i) :
    (Presheaf.stalkFunctor C x).map (glueHom hU φ hφ).hom =
      (U i).sheafRestrictStalkMap (φ i) ⟨x, hx⟩ := by
  rw [← sheafRestrict_map_glueHom hU hφ i]
  exact (Opens.sheafRestrictStalkMap_sheafRestrict_map (U i) _ ⟨x, hx⟩).symm

variable {FC : C → C → Type*} {CC : C → Type v} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory.{v} C FC] [Limits.HasLimits C]
  [Limits.PreservesLimits (CategoryTheory.forget C)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]

include FC CC in
/-- Morphisms `φ i` of the restrictions of `F` and `G` to the members of an open cover, whose
stalk maps at each point `x` of `U i ⊓ U j`, read through
`TopologicalSpace.Opens.sheafRestrictStalkMap`, are the same for `φ i` and for `φ j`, agree on
the overlaps (`TopCat.Sheaf.AgreeOnOverlaps`), so that they glue to a morphism `F ⟶ G`.
This holds for sheaves with values in a concrete category whose forgetful functor preserves
limits and filtered colimits and reflects isomorphisms, where sections are determined by their
germs. -/
theorem agreeOnOverlaps_of_sheafRestrictStalkMap_eq
    (h : ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      (U i).sheafRestrictStalkMap (φ i) ⟨x, hi⟩ = (U j).sheafRestrictStalkMap (φ j) ⟨x, hj⟩) :
    AgreeOnOverlaps φ := by
  rw [agreeOnOverlaps_def]
  intro i j V W e
  refine ConcreteCategory.hom_ext _ _ fun s ↦ Presheaf.section_ext G _ _ _ fun y hy ↦ ?_
  have hyW : y ∈ (U j).isOpenEmbedding_ofHomVal.functor.obj W := e ▸ hy
  have mem {k : ι} {V' : Opens (U k)} (hy' : y ∈ (U k).isOpenEmbedding_ofHomVal.functor.obj V') :
      y ∈ U k := by
    obtain ⟨a, -, rfl⟩ := hy'
    exact a.property
  have key : (F.obj.map (eqToHom e).op ≫ (φ i).hom.app (op V)) ≫
        G.presheaf.germ ((U i).isOpenEmbedding_ofHomVal.functor.obj V) y hy =
      ((φ j).hom.app (op W) ≫ G.obj.map (eqToHom e).op) ≫
        G.presheaf.germ ((U i).isOpenEmbedding_ofHomVal.functor.obj V) y hy := by
    -- `erw`: the sections of the restriction of `F` to `U i` over `V` are those of `F` over the
    -- image of `V` only up to unfolding `sheafRestrict`, so the composites here are not
    -- well-typed after a syntactic rewrite; `rw [Category.assoc]` fails on the motive
    erw [Category.assoc, Category.assoc,
      ← Opens.germ_sheafRestrictStalkMap _ (φ i) V ⟨y, mem hy⟩ hy,
      Presheaf.germ_res_assoc, h i j y (mem hy) (mem hyW), Presheaf.germ_res,
      ← Opens.germ_sheafRestrictStalkMap _ (φ j) W ⟨y, mem hyW⟩ hyW]
  -- `exact` rather than `simp only [ConcreteCategory.comp_apply]`, for the same reason
  exact (ConcreteCategory.comp_apply _ _ s).symm.trans
    ((ConcreteCategory.congr_hom key s).trans (ConcreteCategory.comp_apply _ _ s))

include FC CC in
/-- The morphism `F ⟶ G` glued from morphisms `φ i` of the restrictions of `F` and `G` to the
members of an open cover `U`, given a map `ψ x` on the stalks at each point `x` of `X` such that
the stalk map of every `φ i` at every point `x` of `U i`, read through
`TopologicalSpace.Opens.sheafRestrictStalkMap`, is `ψ x`. Its stalk map at `x` is `ψ x`
(`TopCat.Sheaf.stalkFunctor_map_glueHomOfStalkMap`). -/
noncomputable def glueHomOfStalkMap (hU : IsOpenCover U)
    (φ : ∀ i, (U i).sheafRestrict.obj F ⟶ (U i).sheafRestrict.obj G)
    (ψ : ∀ x : X, F.presheaf.stalk x ⟶ G.presheaf.stalk x)
    (hψ : ∀ i (x : X) (hx : x ∈ U i), (U i).sheafRestrictStalkMap (φ i) ⟨x, hx⟩ = ψ x) :
    F ⟶ G :=
  glueHom hU φ (agreeOnOverlaps_of_sheafRestrictStalkMap_eq fun i j x hi hj ↦
    (hψ i x hi).trans (hψ j x hj).symm)

section glueHomOfStalkMap

variable (hU : IsOpenCover U) (ψ : ∀ x : X, F.presheaf.stalk x ⟶ G.presheaf.stalk x)
  (hψ : ∀ i (x : X) (hx : x ∈ U i), (U i).sheafRestrictStalkMap (φ i) ⟨x, hx⟩ = ψ x)

include FC CC in
/-- `glueHomOfStalkMap` is `glueHom`, with the agreement of the `φ i` on overlaps given by
`agreeOnOverlaps_of_sheafRestrictStalkMap_eq`, since their stalk maps are all `ψ x`. -/
theorem glueHomOfStalkMap_def :
    glueHomOfStalkMap hU φ ψ hψ = glueHom hU φ (agreeOnOverlaps_of_sheafRestrictStalkMap_eq
      fun i j x hi hj ↦ (hψ i x hi).trans (hψ j x hj).symm) :=
  (rfl)

/-- The restriction of `glueHomOfStalkMap` to each member `U i` of the cover is `φ i`. -/
@[simp]
theorem sheafRestrict_map_glueHomOfStalkMap (i : ι) :
    (U i).sheafRestrict.map (glueHomOfStalkMap hU φ ψ hψ) = φ i :=
  sheafRestrict_map_glueHom hU _ i

/-- The stalk map of `glueHomOfStalkMap` at every point `x` is `ψ x`. -/
@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
theorem stalkFunctor_map_glueHomOfStalkMap (x : X) :
    (Presheaf.stalkFunctor C x).map (glueHomOfStalkMap hU φ ψ hψ).hom = ψ x := by
  obtain ⟨i, hx⟩ := hU.exists_mem x
  exact (stalkFunctor_map_glueHom hU _ i hx).trans (hψ i x hx)

/-- `glueHomOfStalkMap` is an isomorphism when every `φ i` is one. -/
instance isIso_glueHomOfStalkMap [∀ i, IsIso (φ i)] : IsIso (glueHomOfStalkMap hU φ ψ hψ) :=
  isIso_glueHom hU _

end glueHomOfStalkMap

include FC CC in
/-- The isomorphism `F ≅ G` glued from isomorphisms `φ i` of the restrictions of `F` and `G` to
the members of an open cover `U`, given a map `ψ x` on the stalks at each point `x` of `X` such
that the stalk map of every `φ i` at every point `x` of `U i`, read through
`TopologicalSpace.Opens.sheafRestrictStalkMap`, is `ψ x`. Its morphism is `glueHomOfStalkMap`
(`TopCat.Sheaf.glueIsoOfStalkMap_hom`), whose stalk map at `x` is `ψ x`. -/
noncomputable def glueIsoOfStalkMap (hU : IsOpenCover U)
    (φ : ∀ i, (U i).sheafRestrict.obj F ≅ (U i).sheafRestrict.obj G)
    (ψ : ∀ x : X, F.presheaf.stalk x ⟶ G.presheaf.stalk x)
    (hψ : ∀ i (x : X) (hx : x ∈ U i), (U i).sheafRestrictStalkMap (φ i).hom ⟨x, hx⟩ = ψ x) :
    F ≅ G :=
  asIso (glueHomOfStalkMap hU (fun i ↦ (φ i).hom) ψ hψ)

@[simp]
theorem glueIsoOfStalkMap_hom (hU : IsOpenCover U)
    (φ : ∀ i, (U i).sheafRestrict.obj F ≅ (U i).sheafRestrict.obj G)
    (ψ : ∀ x : X, F.presheaf.stalk x ⟶ G.presheaf.stalk x)
    (hψ : ∀ i (x : X) (hx : x ∈ U i), (U i).sheafRestrictStalkMap (φ i).hom ⟨x, hx⟩ = ψ x) :
    (glueIsoOfStalkMap hU φ ψ hψ).hom = glueHomOfStalkMap hU (fun i ↦ (φ i).hom) ψ hψ :=
  (rfl)

end Stalks

end TopCat.Sheaf

end
