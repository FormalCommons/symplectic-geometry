/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCylinder
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Cofibrant.Basic

/-!
# One step of the cofibrant replacement of a flow module

A step of the cofibrant replacement of a flow module `W` [Pardon2016, §7.4] starts from a
partial flow module `M` on a set `S` of triples with a map `f : M ⟶ W` on `S`, and adds a triple
`t` under the conditions `FlowModule.IsNextTriple W S t`. The object of `t` is the mapping
cylinder `CochainComplex.mappingCylinder` of the map `PartialFlowModule.Hom.boundaryMap` from the
boundary colimit of the extension by zero of `M` at `t` to `W.obj t`, both defined in
`FlowCategory/Cofibrant/Basic.lean`, with its projection `CochainComplex.mappingCylinder.π` to
`W.obj t`.

## Main definitions and results

* `PartialFlowModule.Hom.cylinderProd` and `PartialFlowModule.Hom.cylinderFace`: the product
  and face maps into the new triple, the maps `FlowModule.boundaryProd` and
  `FlowModule.boundaryFace` of the extension by zero of `M` followed by
  `CochainComplex.mappingCylinder.ι₀`, so zero where a source lies off the support.
  `PartialFlowModule.Hom.face_whiskerRight_cylinderProd` and
  `PartialFlowModule.Hom.whiskerLeft_face_cylinderProd`: they satisfy the identities
  `FlowModule.prod_face_left` and `FlowModule.prod_face_right` with the maps of the extension by
  zero of `M`, at all triples.
  `PartialFlowModule.Hom.cylinderProd_assoc`: these product maps are associative, as those of a
  flow module are.
  `PartialFlowModule.Hom.face_comp_cylinderFace_eq`: the face–face identity of
  `PartialFlowModule.Hom.cylinderFace`.
* `PartialFlowModule.Hom.cylinderInsertData f hT`: the mapping cylinder with the maps
  `PartialFlowModule.Hom.cylinderProd` and `PartialFlowModule.Hom.cylinderFace`, as the data
  `PartialFlowModule.InsertData` that adds `t` to `M`; and
  `PartialFlowModule.Hom.extendCylinder f hT`, the partial flow module on `insert t S` that it
  gives, which restricts to `M` on `S` (`PartialFlowModule.Hom.restrict_extendCylinder`) and
  has the mapping cylinder at `t` (`PartialFlowModule.Hom.extendCylinder_obj_self`), with
  the maps `PartialFlowModule.Hom.cylinderProd` and `PartialFlowModule.Hom.cylinderFace` into it
  (`PartialFlowModule.Hom.extendCylinder_prod_self`,
  `PartialFlowModule.Hom.extendCylinder_face_self`), read through the identifications
  `PartialFlowModule.Hom.extendCylinderObjIso` and
  `PartialFlowModule.Hom.extendCylinderObjSelfIso` of its objects.
* `PartialFlowModule.Hom.cylinderInsertData_prod_π` and
  `PartialFlowModule.Hom.cylinderInsertData_face_π`: the product and face maps into the cylinder,
  followed by its projection `CochainComplex.mappingCylinder.π` to `W.obj t`, are those of `W`
  after `f`. Hence `PartialFlowModule.Hom.extendCylinderHom f hT`, the map from
  `PartialFlowModule.Hom.extendCylinder f hT` to `W` on `insert t S`, built by
  `PartialFlowModule.InsertData.toPartialFlowModuleHom`: it is `f` on `S`
  (`PartialFlowModule.Hom.extendCylinderHom_app_of_mem`), so that it restricts to `f` on `S`
  (`PartialFlowModule.Hom.restrict_extendCylinderHom`), and the projection of the cylinder at
  `t` (`PartialFlowModule.Hom.extendCylinderHom_app_self`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

/-! ### The cylinder at the new triple, and the product and face maps into it -/

namespace PartialFlowModule.Hom

open CochainComplex

variable {R : Type w} [CommRing R] {W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ)}
  {S : Set (Triple P)} {M : PartialFlowModule P (CochainComplex (ModuleCat.{w} R) ℤ) S}
  (f : M.Hom (W.toPartial S)) (hS : Triple.IsFactorConvex S) (t : Triple P)
  (hT : ∀ s ∈ (M.extend hS).boundaryStrata IsZero t, ∀ x ∈ s.factors, x ∈ S)
  [HasColimit ((M.extend hS).boundaryDiagram IsZero t)]

/-- The product map into the new triple `t` in one step of the cofibrant replacement, whose
object at `t` is the mapping cylinder of `Hom.boundaryMap`: the map `FlowModule.boundaryProd` of
the extension by zero of `M` into its boundary colimit at `t`, followed by the inclusion
`CochainComplex.mappingCylinder.ι₀`. -/
noncomputable def cylinderProd {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    (M.extend hS).obj t₁ ⊗ (M.extend hS).obj t₂ ⟶
      mappingCylinder (f.boundaryMap hS IsZero t hT) :=
  (M.extend hS).boundaryProd IsZero h ≫ mappingCylinder.ι₀ _

/-- The face map into the new triple `t` in one step of the cofibrant replacement, whose object
at `t` is the mapping cylinder of `Hom.boundaryMap`: the map `FlowModule.boundaryFace` of the
extension by zero of `M` into its boundary colimit at `t`, followed by the inclusion
`CochainComplex.mappingCylinder.ι₀`. -/
noncomputable def cylinderFace {t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    (M.extend hS).obj t' ⟶ mappingCylinder (f.boundaryMap hS IsZero t hT) :=
  (M.extend hS).boundaryFace IsZero h ≫ mappingCylinder.ι₀ _

theorem cylinderProd_def {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) :
    f.cylinderProd hS t hT h = (M.extend hS).boundaryProd IsZero h ≫ mappingCylinder.ι₀ _ :=
  (rfl)

theorem cylinderFace_def {t' : Triple P} {k : ℕ} (h : t.IsFace k t') :
    f.cylinderFace hS t hT h = (M.extend hS).boundaryFace IsZero h ≫ mappingCylinder.ι₀ _ :=
  (rfl)

variable {f hS t hT}

theorem cylinderProd_of_notMem {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂)
    (hm : ¬(t₁ ∈ (M.extend hS).support IsZero ∧ t₂ ∈ (M.extend hS).support IsZero)) :
    f.cylinderProd hS t hT h = 0 := by
  rw [cylinderProd_def, FlowModule.boundaryProd_of_notMem h hm, zero_comp]

theorem cylinderFace_of_notMem {t' : Triple P} {k : ℕ} (h : t.IsFace k t')
    (h' : t' ∉ (M.extend hS).support IsZero) : f.cylinderFace hS t hT h = 0 := by
  rw [cylinderFace_def, FlowModule.boundaryFace_of_notMem h h', zero_comp]

/-- The identity `FlowModule.prod_face_left` for the product and face maps into the new triple
`t`: for a face map `h₁ : t₁.IsFace j t₁'` of the first source of `h : t.IsProd t₁ t₂`, the face
map of the extension by zero of `M` followed by `Hom.cylinderProd` at `h` is its product map at
`h' : t'.IsProd t₁' t₂` followed by `Hom.cylinderFace` at `hf : t.IsFace j t'`. Where `t₁'` and
`t₂` lie in the support, this is `FlowModule.face_whiskerRight_boundaryProd`; elsewhere both sides
start at a zero object. -/
@[reassoc]
theorem face_whiskerRight_cylinderProd {t₁ t₂ t' t₁' : Triple P} {j : ℕ}
    (h₁ : t₁.IsFace j t₁') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁' t₂) (hf : t.IsFace j t') :
    ((M.extend hS).face h₁ ▷ (M.extend hS).obj t₂) ≫ f.cylinderProd hS t hT h =
      (M.extend hS).prod h' ≫ f.cylinderFace hS t hT hf := by
  by_cases hm : t₁' ∈ (M.extend hS).support IsZero ∧ t₂ ∈ (M.extend hS).support IsZero
  · rw [cylinderProd_def, cylinderFace_def,
      FlowModule.face_whiskerRight_boundaryProd_assoc h₁ h h' hf hm.1 hm.2]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hm with hm | hm
    · exact (tensorRight _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero hm)
    · exact (tensorLeft _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero hm)

/-- The identity `FlowModule.prod_face_right` for the product and face maps into the new triple
`t`: for a face map `h₂ : t₂.IsFace j t₂'` of the second source of `h : t.IsProd t₁ t₂`, the face
map of the extension by zero of `M` followed by `Hom.cylinderProd` at `h` is its product map at
`h' : t'.IsProd t₁ t₂'` followed by `Hom.cylinderFace` at `hf : t.IsFace (t₁.n + j) t'`. Where `t₁`
and `t₂'` lie in the support, this is `FlowModule.whiskerLeft_face_boundaryProd`; elsewhere both
sides start at a zero object. -/
@[reassoc]
theorem whiskerLeft_face_cylinderProd {t₁ t₂ t' t₂' : Triple P} {j : ℕ}
    (h₂ : t₂.IsFace j t₂') (h : t.IsProd t₁ t₂) (h' : t'.IsProd t₁ t₂')
    (hf : t.IsFace (t₁.n + j) t') :
    ((M.extend hS).obj t₁ ◁ (M.extend hS).face h₂) ≫ f.cylinderProd hS t hT h =
      (M.extend hS).prod h' ≫ f.cylinderFace hS t hT hf := by
  by_cases hm : t₁ ∈ (M.extend hS).support IsZero ∧ t₂' ∈ (M.extend hS).support IsZero
  · rw [cylinderProd_def, cylinderFace_def,
      FlowModule.whiskerLeft_face_boundaryProd_assoc h₂ h h' hf hm.1 hm.2]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hm with hm | hm
    · exact (tensorRight _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero hm)
    · exact (tensorLeft _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero hm)

/-- Associativity of the product maps into the new triple `t` in one step of the cofibrant
replacement: for the two ways of writing `t` as a product of `t₁`, `t₂` and `t₃`, the product
map of the extension by zero of `M` on `t₁, t₂` followed by `Hom.cylinderProd` agrees, up to the
associator, with its product map on `t₂, t₃` followed by `Hom.cylinderProd`. Where one of
`t₁`, `t₂`, `t₃` lies off the support of the extension, its object is zero, and so are both
sides. -/
theorem cylinderProd_assoc {t₁ t₂ t₃ t₁₂ t₂₃ : Triple P} (h₁₂ : t₁₂.IsProd t₁ t₂)
    (h : t.IsProd t₁₂ t₃) (h₂₃ : t₂₃.IsProd t₂ t₃) (h' : t.IsProd t₁ t₂₃) :
    ((M.extend hS).prod h₁₂ ▷ (M.extend hS).obj t₃) ≫ f.cylinderProd hS t hT h =
      (α_ _ _ _).hom ≫ ((M.extend hS).obj t₁ ◁ (M.extend hS).prod h₂₃) ≫
        f.cylinderProd hS t hT h' := by
  by_cases hm : t₁ ∈ (M.extend hS).support IsZero ∧ t₂ ∈ (M.extend hS).support IsZero ∧
      t₃ ∈ (M.extend hS).support IsZero
  · rw [cylinderProd_def, cylinderProd_def,
      FlowModule.boundaryProd_assoc_assoc h₁₂ h h₂₃ h' hm.1 hm.2.1 hm.2.2]
  · have : IsZero (((M.extend hS).obj t₁ ⊗ (M.extend hS).obj t₂) ⊗ (M.extend hS).obj t₃) := by
      rcases not_and_or.1 hm with h₁ | hm
      · exact (tensorRight _).map_isZero
          ((tensorRight _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero h₁))
      rcases not_and_or.1 hm with h₂ | h₃
      · exact (tensorRight _).map_isZero
          ((tensorLeft _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero h₂))
      · exact (tensorLeft _).map_isZero ((M.extend hS).empty_obj_of_notMem_support IsZero h₃)
    exact this.eq_of_src _ _

/-- The face–face identity of `PartialFlowModule.Hom.cylinderFace`: for interior vertices `j < k`
of `t.σ` and face maps omitting first `k` and then `j`, or first `j` and then `k - 1`, the face
map of `M.extend hS` into `t₁` followed by `cylinderFace` along `h₁` is the face map into `t₃`
followed by `cylinderFace` along `h₃`. Where `t₂` lies off the support of `M.extend hS`, its
object is zero and both sides vanish. -/
theorem face_comp_cylinderFace_eq {t₁ t₂ t₃ : Triple P} {j k : ℕ} (hjk : j < k)
    (h₁ : t.IsFace k t₁) (h₂ : t₁.IsFace j t₂) (h₃ : t.IsFace j t₃)
    (h₄ : t₃.IsFace (k - 1) t₂) :
    (M.extend hS).face h₂ ≫ f.cylinderFace hS t hT h₁ =
      (M.extend hS).face h₄ ≫ f.cylinderFace hS t hT h₃ := by
  by_cases h' : t₂ ∈ (M.extend hS).support IsZero
  · rw [cylinderFace_def, cylinderFace_def, ← Category.assoc, ← Category.assoc,
      FlowModule.face_comp_boundaryFace_eq hjk h₁ h₂ h₃ h₄ h']
  · exact ((M.extend hS).empty_obj_of_notMem_support IsZero h').eq_of_src _ _

end PartialFlowModule.Hom

/-! ### The partial flow module extended across the new triple -/

namespace PartialFlowModule.Hom

open CochainComplex

variable {R : Type w} [CommRing R] {W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ)}
  {S : Set (Triple P)} {M : PartialFlowModule P (CochainComplex (ModuleCat.{w} R) ℤ) S}
  (f : M.Hom (W.toPartial S)) {t : Triple P} (hT : W.IsNextTriple S t)
  [HasColimit ((M.extend hT.isFactorConvex).boundaryDiagram IsZero t)]

/-- The data at the new triple `t` in one step of the cofibrant replacement: the mapping cylinder
of `Hom.boundaryMap`, with the maps `Hom.cylinderProd` and `Hom.cylinderFace` into it, read on
the objects of `M` through the identifications `PartialFlowModule.extendObjIso`. -/
noncomputable def cylinderInsertData : M.InsertData t where
  X := mappingCylinder (f.boundaryMap hT.isFactorConvex IsZero t
    (hT.mem_of_mem_boundaryStrata hT.isFactorConvex))
  prod h h₁ h₂ :=
    ((M.extendObjIso hT.isFactorConvex h₁).inv ⊗ₘ (M.extendObjIso hT.isFactorConvex h₂).inv) ≫
      f.cylinderProd hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h
  face h h' := (M.extendObjIso hT.isFactorConvex h').inv ≫
    f.cylinderFace hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h
  prod_assoc h₁₂ h h₂₃ h' ht₁ ht₂ ht₃ ht₁₂ ht₂₃ := by
    have := f.cylinderProd_assoc h₁₂ h h₂₃ h' (hS := hT.isFactorConvex)
      (hT := hT.mem_of_mem_boundaryStrata hT.isFactorConvex)
    rw [extend_prod_of_mem _ h₁₂ ht₁₂ ht₁ ht₂, extend_prod_of_mem _ h₂₃ ht₂₃ ht₂ ht₃] at this
    have := (((M.extendObjIso hT.isFactorConvex ht₁).inv ⊗ₘ
      (M.extendObjIso hT.isFactorConvex ht₂).inv) ⊗ₘ (M.extendObjIso hT.isFactorConvex ht₃).inv) ≫=
      this
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp, id_tensorHom_id, associator_naturality_assoc] at this ⊢
    exact this
  face_face hjk h₁ h₂ h₃ h₄ ht₁ ht₂ ht₃ := by
    have := f.face_comp_cylinderFace_eq hjk h₁ h₂ h₃ h₄ (hS := hT.isFactorConvex)
      (hT := hT.mem_of_mem_boundaryStrata hT.isFactorConvex)
    rw [extend_face_of_mem _ h₂ ht₁ ht₂, extend_face_of_mem _ h₄ ht₃ ht₂] at this
    have := (M.extendObjIso hT.isFactorConvex ht₂).inv ≫= this
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at this ⊢
    exact this
  prod_face_left h₁ h h' hf ht₁ ht₂ ht' ht₁' := by
    have := f.face_whiskerRight_cylinderProd h₁ h h' hf (hS := hT.isFactorConvex)
      (hT := hT.mem_of_mem_boundaryStrata hT.isFactorConvex)
    rw [extend_face_of_mem _ h₁ ht₁ ht₁', extend_prod_of_mem _ h' ht' ht₁' ht₂] at this
    have := ((M.extendObjIso hT.isFactorConvex ht₁').inv ⊗ₘ
      (M.extendObjIso hT.isFactorConvex ht₂).inv) ≫= this
    simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
      id_tensorHom_id] at this ⊢
    exact this
  prod_face_right h₂ h h' hf ht₁ ht₂ ht' ht₂' := by
    have := f.whiskerLeft_face_cylinderProd h₂ h h' hf (hS := hT.isFactorConvex)
      (hT := hT.mem_of_mem_boundaryStrata hT.isFactorConvex)
    rw [extend_face_of_mem _ h₂ ht₂ ht₂', extend_prod_of_mem _ h' ht' ht₁ ht₂'] at this
    have := ((M.extendObjIso hT.isFactorConvex ht₁).inv ⊗ₘ
      (M.extendObjIso hT.isFactorConvex ht₂').inv) ≫= this
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
      id_tensorHom_id] at this ⊢
    exact this

theorem cylinderInsertData_X :
    (f.cylinderInsertData hT).X =
      mappingCylinder (f.boundaryMap hT.isFactorConvex IsZero t
        (hT.mem_of_mem_boundaryStrata hT.isFactorConvex)) :=
  (rfl)

theorem cylinderInsertData_prod {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ S)
    (h₂ : t₂ ∈ S) :
    (f.cylinderInsertData hT).prod h h₁ h₂ =
      ((M.extendObjIso hT.isFactorConvex h₁).inv ⊗ₘ (M.extendObjIso hT.isFactorConvex h₂).inv) ≫
        f.cylinderProd hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h ≫
        eqToHom (f.cylinderInsertData_X hT).symm := by
  unfold cylinderInsertData
  simp only [eqToHom_refl, Category.comp_id]

theorem cylinderInsertData_face {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : t' ∈ S) :
    (f.cylinderInsertData hT).face h h' =
      (M.extendObjIso hT.isFactorConvex h').inv ≫
        f.cylinderFace hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h ≫
        eqToHom (f.cylinderInsertData_X hT).symm := by
  unfold cylinderInsertData
  simp only [eqToHom_refl, Category.comp_id]

/-- One step of the cofibrant replacement [Pardon2016, §7.4]: the partial flow module on
`insert t S` that extends `M` across the new triple `t`, with the mapping cylinder of
`Hom.boundaryMap` at `t` and the maps `Hom.cylinderProd` and `Hom.cylinderFace` into it. Its
product and face maps into `t` are well defined because `t` is a source of none of them
(`FlowModule.IsNextTriple.ne_of_isProd`, `FlowModule.IsNextTriple.ne_of_isFace`). -/
noncomputable def extendCylinder :
    PartialFlowModule P (CochainComplex (ModuleCat.{w} R) ℤ) (insert t S) :=
  (f.cylinderInsertData hT).toPartialFlowModule hT.ne_of_isProd hT.ne_of_isFace

theorem extendCylinder_def :
    f.extendCylinder hT =
      (f.cylinderInsertData hT).toPartialFlowModule hT.ne_of_isProd hT.ne_of_isFace :=
  (rfl)

/-- The partial flow module extended across the new triple restricts to `M` on `S`. -/
@[simp]
theorem restrict_extendCylinder : (f.extendCylinder hT).restrict (Set.subset_insert t S) = M := by
  rw [extendCylinder_def, InsertData.restrict_toPartialFlowModule]

/-- The object of the partial flow module extended across the new triple `t` at `t` is the
mapping cylinder of `Hom.boundaryMap`. -/
theorem extendCylinder_obj_self :
    (f.extendCylinder hT).obj t (Set.mem_insert t S) =
      mappingCylinder (f.boundaryMap hT.isFactorConvex IsZero t
        (hT.mem_of_mem_boundaryStrata hT.isFactorConvex)) := by
  rw [extendCylinder_def, InsertData.toPartialFlowModule_obj_self _ _ _ hT.notMem,
    cylinderInsertData_X]

/-- On `S`, the object of the partial flow module extended across the new triple `t` is that
of `M`. -/
noncomputable def extendCylinderObjIso {u : Triple P} (hu : u ∈ S) :
    (f.extendCylinder hT).obj u (Set.mem_insert_of_mem t hu) ≅ M.obj u hu :=
  eqToIso (by rw [extendCylinder_def, InsertData.toPartialFlowModule_obj, objOr_of_mem])

theorem extendCylinderObjIso_def {u : Triple P} (hu : u ∈ S) :
    f.extendCylinderObjIso hT hu =
      eqToIso (by rw [extendCylinder_def, InsertData.toPartialFlowModule_obj, objOr_of_mem]) :=
  (rfl)

/-- At the new triple `t`, the object of the partial flow module extended across `t` is the
mapping cylinder of `Hom.boundaryMap`. -/
noncomputable def extendCylinderObjSelfIso :
    (f.extendCylinder hT).obj t (Set.mem_insert t S) ≅
      mappingCylinder (f.boundaryMap hT.isFactorConvex IsZero t
        (hT.mem_of_mem_boundaryStrata hT.isFactorConvex)) :=
  eqToIso (f.extendCylinder_obj_self hT)

theorem extendCylinderObjSelfIso_def :
    f.extendCylinderObjSelfIso hT = eqToIso (f.extendCylinder_obj_self hT) :=
  (rfl)

/-- The product maps into the new triple `t` of the partial flow module extended across `t` are
the maps `Hom.cylinderProd`, up to the identifications of the objects. -/
theorem extendCylinder_prod_self {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ S)
    (h₂ : t₂ ∈ S) :
    (f.extendCylinder hT).prod h (Set.mem_insert t S) (Set.mem_insert_of_mem t h₁)
        (Set.mem_insert_of_mem t h₂) =
      ((f.extendCylinderObjIso hT h₁).hom ⊗ₘ (f.extendCylinderObjIso hT h₂).hom) ≫
        ((M.extendObjIso hT.isFactorConvex h₁).inv ⊗ₘ
          (M.extendObjIso hT.isFactorConvex h₂).inv) ≫
        f.cylinderProd hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h ≫
        (f.extendCylinderObjSelfIso hT).inv := by
  -- The objects in the types of both sides mention `extendCylinder`, so `extendCylinder_def`
  -- cannot be rewritten in the left side alone: `change` reads it through that lemma.
  change (InsertData.toPartialFlowModule _ hT.ne_of_isProd hT.ne_of_isFace).prod h _ _ _ = _
  rw [InsertData.toPartialFlowModule_prod_self _ hT.ne_of_isProd hT.ne_of_isFace hT.notMem h h₁ h₂,
    cylinderInsertData_prod]
  simp only [extendCylinderObjIso_def, extendCylinderObjSelfIso_def, eqToIso.hom, eqToIso.inv,
    objOrIso_hom, objOrIsoOfNotMem_inv]
  -- The two sides differ only in the objects that `change` rewrote on the left, `M.objOr` of
  -- `cylinderInsertData` in place of the objects of `extendCylinder`.
  rfl

/-- The face maps into the new triple `t` of the partial flow module extended across `t` are the
maps `Hom.cylinderFace`, up to the identifications of the objects. -/
theorem extendCylinder_face_self {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : t' ∈ S) :
    (f.extendCylinder hT).face h (Set.mem_insert t S) (Set.mem_insert_of_mem t h') =
      (f.extendCylinderObjIso hT h').hom ≫ (M.extendObjIso hT.isFactorConvex h').inv ≫
        f.cylinderFace hT.isFactorConvex t (hT.mem_of_mem_boundaryStrata hT.isFactorConvex) h ≫
        (f.extendCylinderObjSelfIso hT).inv := by
  -- As above, `change` reads `extendCylinder` through `extendCylinder_def`.
  change (InsertData.toPartialFlowModule _ hT.ne_of_isProd hT.ne_of_isFace).face h _ _ = _
  rw [InsertData.toPartialFlowModule_face_self _ hT.ne_of_isProd hT.ne_of_isFace hT.notMem h h',
    cylinderInsertData_face]
  simp only [extendCylinderObjIso_def, extendCylinderObjSelfIso_def, eqToIso.hom, eqToIso.inv,
    objOrIso_hom, objOrIsoOfNotMem_inv]
  -- The two sides differ only in the objects that `change` rewrote on the left, `M.objOr` of
  -- `cylinderInsertData` in place of the objects of `extendCylinder`.
  rfl

/-- The product maps into the new triple `t` of `Hom.cylinderInsertData`, followed by the
projection `CochainComplex.mappingCylinder.π` of the cylinder onto `W.obj t`, are the product
maps of `W` after `f` on their sources. Where the sources lie in the support of the extension by
zero of `M`, this is `CochainComplex.mappingCylinder.ι₀_π` followed by `Hom.ι_boundaryMap` at
the colimit injection of `FlowModule.boundaryProd`; elsewhere both sides start at a zero
object. -/
theorem cylinderInsertData_prod_π {t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂) (h₁ : t₁ ∈ S)
    (h₂ : t₂ ∈ S) :
    (f.cylinderInsertData hT).prod h h₁ h₂ ≫ eqToHom (f.cylinderInsertData_X hT) ≫
        mappingCylinder.π _ =
      (f.app t₁ h₁ ⊗ₘ f.app t₂ h₂) ≫ W.prod h := by
  rw [cylinderInsertData_prod, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, cylinderProd_def, Category.assoc, mappingCylinder.ι₀_π]
  by_cases hm : t₁ ∈ (M.extend hT.isFactorConvex).support IsZero ∧
      t₂ ∈ (M.extend hT.isFactorConvex).support IsZero
  · rw [FlowModule.boundaryProd_of_mem h hm.1 hm.2, Category.assoc, Category.assoc, ι_boundaryMap,
      W.totalMap_prod_top h, FlowModule.totalObjFamilyMap_prod_top_assoc,
      ← f.extendObjIso_inv_comp_extendApp hT.isFactorConvex h₁,
      ← f.extendObjIso_inv_comp_extendApp hT.isFactorConvex h₂]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [tensorHom_id, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hm with hm | hm
    · exact (tensorRight _).map_isZero
        (((M.extend _).empty_obj_of_notMem_support IsZero hm).of_iso (M.extendObjIso _ h₁).symm)
    · exact (tensorLeft _).map_isZero
        (((M.extend _).empty_obj_of_notMem_support IsZero hm).of_iso (M.extendObjIso _ h₂).symm)

/-- The face maps into the new triple `t` of `Hom.cylinderInsertData`, followed by the
projection `CochainComplex.mappingCylinder.π` of the cylinder onto `W.obj t`, are the face maps
of `W` after `f` on their sources. Where the source lies in the support of the extension by zero
of `M`, this is `CochainComplex.mappingCylinder.ι₀_π` followed by `Hom.ι_boundaryMap` at the
colimit injection of `FlowModule.boundaryFace`; elsewhere both sides start at a zero object. -/
theorem cylinderInsertData_face_π {t' : Triple P} {k : ℕ} (h : t.IsFace k t') (h' : t' ∈ S) :
    (f.cylinderInsertData hT).face h h' ≫ eqToHom (f.cylinderInsertData_X hT) ≫
        mappingCylinder.π _ = f.app t' h' ≫ W.face h := by
  rw [cylinderInsertData_face, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, cylinderFace_def, Category.assoc, mappingCylinder.ι₀_π]
  by_cases hm : t' ∈ (M.extend hT.isFactorConvex).support IsZero
  · rw [FlowModule.boundaryFace_of_mem h hm, Category.assoc, Category.assoc, ι_boundaryMap,
      W.totalMap_face_top h, FlowModule.totalObjFamilyMap_face,
      ← f.extendObjIso_inv_comp_extendApp hT.isFactorConvex h']
    simp [FlowModule.totalObjFamilyMap_totalObjTopIso_hom_assoc]
  · exact (((M.extend _).empty_obj_of_notMem_support IsZero hm).of_iso
      (M.extendObjIso _ h').symm).eq_of_src _ _

/-- One step of the cofibrant replacement extends the map `f : M ⟶ W` on `S` [Pardon2016, §7.4]:
the map from the partial flow module extended across the new triple `t` to `W` on `insert t S`
that is `f` on `S` (`Hom.extendCylinderHom_app_of_mem`) and the projection
`CochainComplex.mappingCylinder.π` of the cylinder onto `W.obj t` at `t`
(`Hom.extendCylinderHom_app_self`). -/
noncomputable def extendCylinderHom : (f.extendCylinder hT).Hom (W.toPartial (insert t S)) :=
  (f.cylinderInsertData hT).toPartialFlowModuleHom hT.ne_of_isProd hT.ne_of_isFace f
    (eqToHom (f.cylinderInsertData_X hT) ≫ mappingCylinder.π _)
    (fun h h₁ h₂ ↦ (f.cylinderInsertData_prod_π hT h h₁ h₂).symm)
    (fun h h' ↦ (f.cylinderInsertData_face_π hT h h').symm)

/-- On `S`, the map `Hom.extendCylinderHom` is `f`, up to the identifications of the objects. -/
theorem extendCylinderHom_app_of_mem {u : Triple P} (hu : u ∈ S) :
    (f.extendCylinderHom hT).app u (Set.mem_insert_of_mem t hu) =
      (f.extendCylinderObjIso hT hu).hom ≫ f.app u hu := by
  unfold extendCylinderHom
  rw [InsertData.toPartialFlowModuleHom_app _ hT.ne_of_isProd hT.ne_of_isFace,
    InsertData.homApp_of_mem, extendCylinderObjIso_def, eqToIso.hom, objOrIso_hom]
  -- The two identifications are `eqToHom`s between the same objects, the objects of
  -- `extendCylinder` on the right being those of `cylinderInsertData` on the left by definition.
  rfl

/-- At the new triple `t`, the map `Hom.extendCylinderHom` is the projection
`CochainComplex.mappingCylinder.π` of the cylinder onto `W.obj t`, up to the identification of
the object. -/
theorem extendCylinderHom_app_self :
    (f.extendCylinderHom hT).app t (Set.mem_insert t S) =
      (f.extendCylinderObjSelfIso hT).hom ≫ mappingCylinder.π _ := by
  unfold extendCylinderHom
  rw [InsertData.toPartialFlowModuleHom_app _ hT.ne_of_isProd hT.ne_of_isFace,
    InsertData.homApp_self _ hT.notMem,
    extendCylinderObjSelfIso_def, eqToIso.hom, objOrIsoOfNotMem_hom, eqToHom_trans_assoc]
  -- As above, the two `eqToHom`s are between the same objects by definition.
  rfl

/-- On `S`, the map `Hom.extendCylinderHom` restricts to `f`, over the restriction
`Hom.restrict_extendCylinder` of its source to `M`. -/
theorem restrict_extendCylinderHom :
    (f.extendCylinderHom hT).restrict (Set.subset_insert t S) ≍ f := by
  refine (heq_iff_app_heq (f.restrict_extendCylinder hT) rfl).2 fun u hu ↦ ?_
  rw [restrict_app, extendCylinderHom_app_of_mem, extendCylinderObjIso_def, eqToIso.hom]
  exact eqToHom_comp_heq ..

end PartialFlowModule.Hom

end SymplecticGeometry

end
