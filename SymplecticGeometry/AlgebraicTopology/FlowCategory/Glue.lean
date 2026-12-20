/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.PartialModule
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Gluing partial flow modules

A family of partial flow modules `M i` on sets of triples `S i` that agree on overlaps (their
restrictions to `S i ∩ S j` are equal) glues to a partial flow module on `⋃ i, S i`, provided
every product map and face map of the union, together with the identities of a flow module, lies
in one of the `S i`. That holds when each `S i` is closed downward within the union: the sources
in the union of a product or face map whose target lies in `S i` lie in `S i`. Maps from the
`M i` to a flow module `W` that agree on overlaps glue in the same way. The recursion that builds
the cofibrant replacement of a flow module [Pardon2016, §7.4] glues the values at the
predecessors of a triple in this way before it extends them across the triple.

## Main definitions and results

* `Triple.IsDownClosedIn S U`: the sources in `U` of the product and face maps into the triples
  of `S` lie in `S`.
* `PartialFlowModule.glue hM hS`: the partial flow module on `⋃ i, S i` glued from the `M i`.
  `PartialFlowModule.glueObjIso` identifies its objects with those of each `M i`, and
  `PartialFlowModule.glueProd_eq` and `PartialFlowModule.glueFace_eq` give its product and face
  maps through these identifications. `PartialFlowModule.restrict_glue`: it restricts to `M i`
  on `S i`; `PartialFlowModule.eq_glue`: it is the only module on `⋃ i, S i` that does.
* `PartialFlowModule.glueHom hM hS f hf`: the map from the glued module to `W` on `⋃ i, S i`
  glued from maps `f i` from `M i` to `W` that agree on overlaps;
  `PartialFlowModule.glueHom_app` gives its components, and
  `PartialFlowModule.restrict_glueHom` says that it restricts to `f i`;
  `PartialFlowModule.eq_glueHom`: it is the only map whose components are those of the `f i`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

/-- A set `S` of triples is closed downward within a set `U` when the sources that lie in `U` of a
product map or a face map whose target lies in `S` lie in `S`. -/
structure Triple.IsDownClosedIn (S U : Set (Triple P)) : Prop where
  /-- The factors in `U` of a product map into a triple of `S` lie in `S`. -/
  prod {t t₁ t₂ : Triple P} : t.IsProd t₁ t₂ → t ∈ S → t₁ ∈ U → t₂ ∈ U → t₁ ∈ S ∧ t₂ ∈ S
  /-- The source in `U` of a face map into a triple of `S` lies in `S`. -/
  face {t t' : Triple P} {k : ℕ} : t.IsFace k t' → t ∈ S → t' ∈ U → t' ∈ S

namespace PartialFlowModule

variable {C : Type*} [Category C] [MonoidalCategory C]

/-! ### Gluing partial flow modules -/

section Glue

variable {ι : Type*} {S : ι → Set (Triple P)} (M : ∀ i, PartialFlowModule P C (S i))

/-- An index `i` with `t ∈ S i`, for `t` in the union of the `S i`. -/
noncomputable def glueIndex (S : ι → Set (Triple P)) {t : Triple P} (ht : t ∈ ⋃ i, S i) : ι :=
  (Set.mem_iUnion.1 ht).choose

theorem mem_glueIndex {t : Triple P} (ht : t ∈ ⋃ i, S i) : t ∈ S (glueIndex S ht) :=
  (Set.mem_iUnion.1 ht).choose_spec

/-- The objects of the glued partial flow module: that of `M i` at `t`, for the index
`glueIndex S ht`. -/
@[expose]
noncomputable def glueObj (t : Triple P) (ht : t ∈ ⋃ i, S i) : C :=
  (M (glueIndex S ht)).obj t (mem_glueIndex ht)

variable {M}
variable (hM : ∀ i j, (M i).restrict Set.inter_subset_left = (M j).restrict Set.inter_subset_right)
include hM

/-- The identification of the object of the glued module at `t` with that of `M i`, for any `i`
with `t ∈ S i`. -/
noncomputable def glueObjIso {t : Triple P} (ht : t ∈ ⋃ i, S i) (i : ι) (hi : t ∈ S i) :
    glueObj M t ht ≅ (M i).obj t hi :=
  eqToIso (obj_eq_of_restrict_eq (hM (glueIndex S ht) i) (mem_glueIndex ht) hi)

theorem glueObjIso_hom {t : Triple P} (ht : t ∈ ⋃ i, S i) (i : ι) (hi : t ∈ S i) :
    (glueObjIso hM ht i hi).hom =
      eqToHom (obj_eq_of_restrict_eq (hM (glueIndex S ht) i) (mem_glueIndex ht) hi) :=
  (rfl)

theorem glueObjIso_inv {t : Triple P} (ht : t ∈ ⋃ i, S i) (i : ι) (hi : t ∈ S i) :
    (glueObjIso hM ht i hi).inv =
      eqToHom
        (obj_eq_of_restrict_eq (hM (glueIndex S ht) i) (mem_glueIndex ht) hi).symm :=
  (rfl)

variable (hS : ∀ i, Triple.IsDownClosedIn (S i) (⋃ j, S j))

/-- The product maps of the glued module: those of `M i`, for the index `i` chosen at the
target. -/
noncomputable def glueProd {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (ht : t ∈ ⋃ i, S i)
    (h₁ : t₁ ∈ ⋃ i, S i) (h₂ : t₂ ∈ ⋃ i, S i) :
    glueObj M t₁ h₁ ⊗ glueObj M t₂ h₂ ⟶ glueObj M t ht :=
  ((glueObjIso hM h₁ _ ((hS _).prod h (mem_glueIndex ht) h₁ h₂).1).hom ⊗ₘ
      (glueObjIso hM h₂ _ ((hS _).prod h (mem_glueIndex ht) h₁ h₂).2).hom) ≫
    (M (glueIndex S ht)).prod h (mem_glueIndex ht) _ _ ≫ (glueObjIso hM ht _ _).inv

/-- The face maps of the glued module: those of `M i`, for the index `i` chosen at the target. -/
noncomputable def glueFace {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (ht : t ∈ ⋃ i, S i)
    (h' : t' ∈ ⋃ i, S i) : glueObj M t' h' ⟶ glueObj M t ht :=
  (glueObjIso hM h' _ ((hS _).face h (mem_glueIndex ht) h')).hom ≫
    (M (glueIndex S ht)).face h (mem_glueIndex ht) _ ≫ (glueObjIso hM ht _ _).inv

/-- A product map of the glued module is that of `M i`, for any `i` whose `S i` contains its
triples, through the identifications `glueObjIso`. -/
theorem glueProd_eq {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (ht : t ∈ ⋃ i, S i)
    (h₁ : t₁ ∈ ⋃ i, S i) (h₂ : t₂ ∈ ⋃ i, S i) (i : ι) (hi : t ∈ S i) (h₁i : t₁ ∈ S i)
    (h₂i : t₂ ∈ S i) :
    glueProd hM hS h ht h₁ h₂ = ((glueObjIso hM h₁ i h₁i).hom ⊗ₘ (glueObjIso hM h₂ i h₂i).hom) ≫
      (M i).prod h hi h₁i h₂i ≫ (glueObjIso hM ht i hi).inv := by
  simp only [glueProd, glueObjIso_hom, glueObjIso_inv]
  -- `erw`: the sources of the transports are `glueObj M t ht`, which unfolds to an object of
  -- some `M j` only at default transparency.
  erw [TauCeti.eqToHom_tensorHom_eqToHom, TauCeti.eqToHom_tensorHom_eqToHom]
  exact eq_of_heq (((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans
    ((prod_heq_of_restrict_eq (hM (glueIndex S ht) i) h ..).trans
      ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm))

/-- A face map of the glued module is that of `M i`, for any `i` whose `S i` contains its
triples, through the identifications `glueObjIso`. -/
theorem glueFace_eq {t t' : Triple P} {k : ℕ} (h : t.IsFace k t') (ht : t ∈ ⋃ i, S i)
    (h' : t' ∈ ⋃ i, S i) (i : ι) (hi : t ∈ S i) (h'i : t' ∈ S i) :
    glueFace hM hS h ht h' =
      (glueObjIso hM h' i h'i).hom ≫ (M i).face h hi h'i ≫ (glueObjIso hM ht i hi).inv := by
  simp only [glueFace, glueObjIso_hom, glueObjIso_inv]
  refine eq_of_heq (((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans
    ((face_heq_of_restrict_eq (hM (glueIndex S ht) i) h ..).trans ((eqToHom_comp_heq ..).trans
      (comp_eqToHom_heq ..)).symm))

/-- The partial flow module on `⋃ i, S i` glued from partial flow modules `M i` on `S i` that
agree on overlaps (`hM`), when each `S i` is closed downward within the union (`hS`). Its
objects and maps are those of the `M i` (`glueObjIso`, `glueProd_eq`, `glueFace_eq`), and it
restricts to `M i` on `S i` (`restrict_glue`). -/
-- Reducible, so that its objects are `glueObj M t ht` at reducible transparency, and its maps
-- compose with the identifications `glueObjIso` in rewriting.
@[expose, reducible, simps]
noncomputable def glue : PartialFlowModule P C (⋃ i, S i) where
  obj := glueObj M
  prod := glueProd hM hS
  face := glueFace hM hS
  prod_assoc h₁₂ h h₂₃ h' ht ht₁ ht₂ ht₃ ht₁₂ ht₂₃ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    obtain ⟨hi₁₂, hi₃⟩ := (hS i).prod h hi ht₁₂ ht₃
    obtain ⟨hi₁, hi₂₃⟩ := (hS i).prod h' hi ht₁ ht₂₃
    obtain ⟨-, hi₂⟩ := (hS i).prod h₁₂ hi₁₂ ht₁ ht₂
    rw [glueProd_eq hM hS h₁₂ _ _ _ i hi₁₂ hi₁ hi₂, glueProd_eq hM hS h _ _ _ i hi hi₁₂ hi₃,
      glueProd_eq hM hS h₂₃ _ _ _ i hi₂₃ hi₂ hi₃, glueProd_eq hM hS h' _ _ _ i hi hi₁ hi₂₃,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← tensorHom_comp_whiskerRight_assoc,
      reassoc_of% (M i).prod_assoc h₁₂ h h₂₃ h' hi hi₁ hi₂ hi₃ hi₁₂ hi₂₃,
      associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]
  face_face hjk h₁ h₂ h₃ h₄ ht ht₁ ht₂ ht₃ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    have hi₁ := (hS i).face h₁ hi ht₁
    have hi₃ := (hS i).face h₃ hi ht₃
    have hi₂ := (hS i).face h₂ hi₁ ht₂
    rw [glueFace_eq hM hS h₂ _ _ i hi₁ hi₂, glueFace_eq hM hS h₁ _ _ i hi hi₁,
      glueFace_eq hM hS h₄ _ _ i hi₃ hi₂, glueFace_eq hM hS h₃ _ _ i hi hi₃]
    simp [reassoc_of% (M i).face_face hjk h₁ h₂ h₃ h₄ hi hi₁ hi₂ hi₃]
  prod_face_left h₁ h h' hf ht ht₁ ht₂ ht' ht₁' := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    obtain ⟨hi₁, hi₂⟩ := (hS i).prod h hi ht₁ ht₂
    have hi' := (hS i).face hf hi ht'
    have hi₁' := (hS i).face h₁ hi₁ ht₁'
    rw [glueFace_eq hM hS h₁ _ _ i hi₁ hi₁', glueProd_eq hM hS h _ _ _ i hi hi₁ hi₂,
      glueProd_eq hM hS h' _ _ _ i hi' hi₁' hi₂, glueFace_eq hM hS hf _ _ i hi hi',
      whiskerRight_comp_tensorHom_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc,
      reassoc_of% (M i).prod_face_left h₁ h h' hf hi hi₁ hi₂ hi' hi₁']
  prod_face_right h₂ h h' hf ht ht₁ ht₂ ht' ht₂' := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    obtain ⟨hi₁, hi₂⟩ := (hS i).prod h hi ht₁ ht₂
    have hi' := (hS i).face hf hi ht'
    have hi₂' := (hS i).face h₂ hi₂ ht₂'
    rw [glueFace_eq hM hS h₂ _ _ i hi₂ hi₂', glueProd_eq hM hS h _ _ _ i hi hi₁ hi₂,
      glueProd_eq hM hS h' _ _ _ i hi' hi₁ hi₂', glueFace_eq hM hS hf _ _ i hi hi',
      whiskerLeft_comp_tensorHom_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← tensorHom_comp_whiskerLeft_assoc,
      reassoc_of% (M i).prod_face_right h₂ h h' hf hi hi₁ hi₂ hi' hi₂']

/-- The glued module restricts to `M i` on `S i`. -/
@[simp]
theorem restrict_glue (i : ι) : (glue hM hS).restrict (Set.subset_iUnion S i) = M i := by
  refine ext (funext fun t ↦ funext fun hi ↦ obj_eq_of_restrict_eq (hM _ i) (mem_glueIndex _) hi)
    (fun h ht h₁ h₂ ↦ ?_) (fun h ht h' ↦ ?_)
  · rw [restrict_prod, glue_prod, glueProd_eq hM hS h _ _ _ i ht h₁ h₂, glueObjIso_hom,
      glueObjIso_hom, glueObjIso_inv]
    erw [TauCeti.eqToHom_tensorHom_eqToHom]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  · rw [restrict_face, glue_face, glueFace_eq hM hS h _ _ i ht h', glueObjIso_hom,
      glueObjIso_inv]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

/-- A partial flow module on `⋃ i, S i` that restricts to `M i` on each `S i` is the glued
module. -/
theorem eq_glue (N : PartialFlowModule P C (⋃ i, S i))
    (hN : ∀ i, N.restrict (Set.subset_iUnion S i) = M i) : N = glue hM hS := by
  have hobj {t : Triple P} (ht : t ∈ ⋃ i, S i) (i : ι) (hi : t ∈ S i) :
      N.obj t ht = (M i).obj t hi :=
    congrFun (congrFun (congrArg PartialFlowModule.obj (hN i)) t) hi
  refine ext (funext fun t ↦ funext fun ht ↦ hobj ht _ (mem_glueIndex ht))
    (fun h ht h₁ h₂ ↦ ?_) (fun h ht h' ↦ ?_)
  · rw [glue_prod]
    simp only [glueProd, glueObjIso_hom, glueObjIso_inv]
    erw [TauCeti.eqToHom_tensorHom_eqToHom]
    exact (congr_arg_heq (fun N' : PartialFlowModule P C (S (glueIndex S ht)) ↦
      N'.prod h (mem_glueIndex ht) _ _) (hN _)).trans
      ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm
  · rw [glue_face]
    simp only [glueFace, glueObjIso_hom, glueObjIso_inv]
    exact (congr_arg_heq (fun N' : PartialFlowModule P C (S (glueIndex S ht)) ↦
      N'.face h (mem_glueIndex ht) _) (hN _)).trans
      ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm

/-! ### Gluing maps to a flow module -/

variable {W : FlowModule P C} (f : ∀ i, (M i).Hom (W.toPartial (S i)))
  (hf : ∀ i j, (f i).restrict (Set.inter_subset_left : S i ∩ S j ⊆ S i) ≍
    (f j).restrict (Set.inter_subset_right : S i ∩ S j ⊆ S j))

omit hM hS in
/-- The components of the glued map: those of `f i`, for the index `i` chosen at the triple. -/
@[expose]
noncomputable def glueHomApp (t : Triple P) (ht : t ∈ ⋃ i, S i) : glueObj M t ht ⟶ W.obj t :=
  (f (glueIndex S ht)).app t (mem_glueIndex ht)

include hf

omit hS in
private theorem glueHomApp_eq {t : Triple P} (ht : t ∈ ⋃ i, S i) (i : ι) (hi : t ∈ S i) :
    glueHomApp f t ht = (glueObjIso hM ht i hi).hom ≫ (f i).app t hi := by
  rw [glueObjIso_hom]
  exact eq_of_heq
    ((Hom.app_heq_of_restrict_heq (hM (glueIndex S ht) i) rfl (hf (glueIndex S ht) i) _ hi).trans
    (eqToHom_comp_heq ..).symm)

/-- The map from the glued module to `W` on `⋃ i, S i` glued from maps `f i` from `M i` to `W`
on `S i` that agree on overlaps (`hf`). Its components are those of the `f i`
(`glueHom_app`), and it restricts to `f i` on `S i` (`restrict_glueHom`). -/
noncomputable def glueHom : (glue hM hS).Hom (W.toPartial (⋃ i, S i)) where
  app := glueHomApp f
  prod {t _ _} h ht h₁ h₂ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    obtain ⟨hi₁, hi₂⟩ := (hS i).prod h hi h₁ h₂
    rw [glue_prod, glueProd_eq hM hS h _ _ _ i hi hi₁ hi₂, glueHomApp_eq hM f hf _ i hi,
      glueHomApp_eq hM f hf _ i hi₁, glueHomApp_eq hM f hf _ i hi₂]
    rw [← tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) ((f i).prod h hi hi₁ hi₂)
  face {t _ _} h ht h' := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    have hi' := (hS i).face h hi h'
    rw [glue_face, glueFace_eq hM hS h _ _ i hi hi', glueHomApp_eq hM f hf _ i hi,
      glueHomApp_eq hM f hf _ i hi']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) ((f i).face h hi hi')

/-- A component of the glued map is that of `f i`, for any `i` with `t ∈ S i`, through the
identification `glueObjIso`. -/
theorem glueHom_app {t : Triple P} (ht : t ∈ ⋃ i, S i) (i : ι) (hi : t ∈ S i) :
    (glueHom hM hS f hf).app t ht = (glueObjIso hM ht i hi).hom ≫ (f i).app t hi :=
  glueHomApp_eq hM f hf ht i hi

/-- The glued map restricts to `f i` on `S i`, up to the identification `restrict_glue` of its
source with `M i`. -/
theorem restrict_glueHom (i : ι) :
    (glueHom hM hS f hf).restrict (Set.subset_iUnion S i) ≍ f i := by
  refine (Hom.heq_iff_app_heq (restrict_glue hM hS i) rfl).2 fun t hi ↦ ?_
  rw [Hom.restrict_app, glueHom_app hM hS f hf _ i hi, glueObjIso_hom]
  exact eqToHom_comp_heq ..

/-- A map from the glued module to `W` on `⋃ i, S i` whose components are those of the `f i`,
through the identifications `glueObjIso`, is the glued map. -/
theorem eq_glueHom (g : (glue hM hS).Hom (W.toPartial (⋃ i, S i)))
    (hg : ∀ t ht i hi, g.app t ht = (glueObjIso hM ht i hi).hom ≫ (f i).app t hi) :
    g = glueHom hM hS f hf := by
  ext t ht
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
  rw [hg t ht i hi, glueHom_app hM hS f hf ht i hi]

end Glue

end PartialFlowModule

end SymplecticGeometry

end
