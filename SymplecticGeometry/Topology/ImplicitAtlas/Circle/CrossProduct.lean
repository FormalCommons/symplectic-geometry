/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.Algebra.Homology.Monoidal.MappingCone
public import SymplecticGeometry.Algebra.Homology.Monoidal.Extend
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Pair
import TauCeti.Algebra.Homology.Monoidal.Basic

/-!
# The cross product of equivariant chains with chains of a trivial space

TODO
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex

namespace TopCat

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (X Y : TopCat.{u}) (A : Set X) (B : Set Y) (R S : C)

/-- Tau Ceti's shuffle map of a product of pairs `TopCat.shufflePair`, read in the values of the
relative singular chain functor `TopPair.singularChainComplexFunctor`. -/
def singularChainComplexFunctorShufflePair :
    ((TopPair.singularChainComplexFunctor C).obj R).obj (TopPair.ofSubset A) ⊗
        ((TopPair.singularChainComplexFunctor C).obj S).obj (TopPair.ofSubset B) ⟶
      ((TopPair.singularChainComplexFunctor C).obj (R ⊗ S)).obj
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)) :=
  (eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ R) ⊗ₘ
      eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ S)) ≫
    shufflePair X Y A B R S ≫ eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ (R ⊗ S)).symm

/-- Naturality of `TopCat.singularChainComplexFunctorShufflePair` in maps of both pairs, from
`TopCat.shufflePair_naturality`. -/
@[reassoc]
theorem singularChainComplexFunctorShufflePair_naturality {X' Y' : TopCat.{u}} {A' : Set X'}
    {B' : Set Y'} (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B') :
    (((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.ofSubsetMap f hf) ⊗ₘ
        ((TopPair.singularChainComplexFunctor C).obj S).map (TopPair.ofSubsetMap g hg)) ≫
        singularChainComplexFunctorShufflePair X' Y' A' B' R S =
      singularChainComplexFunctorShufflePair X Y A B R S ≫
        ((TopPair.singularChainComplexFunctor C).obj (R ⊗ S)).map
          (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_union f g hf hg)) := by
  have h := shufflePair_naturality X Y A B R S f hf g hg
  simp only [tensorHom_eq_mapBifunctorMap] at h ⊢
  simp only [singularChainComplexFunctorShufflePair, TopPair.singularChainComplexFunctor_obj_map,
    tensorHom_eq_mapBifunctorMap, ← mapBifunctorMap_comp_assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  rw [mapBifunctorMap_comp_assoc, reassoc_of% h]

end TopCat

namespace SymplecticGeometry

namespace circleChains

open CirclePair circleBorel

section

variable (C : Type*) [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]

/-- The relative singular chains, as a functor of the coefficient object and the pair, with chain
degree $n$ read in cochain degree $-n$. -/
abbrev chainsFunctorZero : C × TopPair.{u} ⥤ CochainComplex C ℤ :=
  Functor.uncurry.obj (TopPair.singularChainComplexFunctor C) ⋙
    (ComplexShape.embeddingUpIntLE 0).extendFunctor C

variable {C}

lemma chainsFunctor_map_id_prod (M : C) {P P' : TopPair.{u}} (g : P ⟶ P') :
    (chainsFunctor C).map ((𝟙 M, g) : (M, P) ⟶ (M, P')) =
      extendMap (((TopPair.singularChainComplexFunctor C).obj M).map g) _ := by
  rw [Functor.comp_map, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  rfl

lemma chainsFunctorZero_map_id_prod (M : C) {P P' : TopPair.{u}} (g : P ⟶ P') :
    (chainsFunctorZero C).map ((𝟙 M, g) : (M, P) ⟶ (M, P')) =
      extendMap (((TopPair.singularChainComplexFunctor C).obj M).map g) _ := by
  rw [Functor.comp_map, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  rfl

end

variable (R : Type u) [CommRing R] (P : CirclePair.{u}) (Q : TopPair.{u})

/-- The shuffle map $C(E(Y), E(Y')) \otimes C(Z, Z') \to C(E(Y \times Z), E(Y' \times Z \cup
Y \times Z'))$ of relative singular chains with coefficients in `R`. -/
def totalShuffle :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (forget.obj (total.obj P)) ⊗
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q ⟶
      ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (forget.obj (total.obj (prodObj P Q))) :=
  (𝟙 _ ⊗ₘ ((TopPair.singularChainComplexFunctor _).obj _).map (TopPair.isoOfSubsetRange Q).hom) ≫
    TopCat.singularChainComplexFunctorShufflePair (totalSpace P) Q.fst (totalSubset P)
      (Set.range Q.map) (ModuleCat.of R R) (ModuleCat.of R R) ≫
    ((TopPair.singularChainComplexFunctor _).map (λ_ (ModuleCat.of R R)).hom).app _ ≫
    ((TopPair.singularChainComplexFunctor _).obj _).map (totalProdIso P Q).inv

/-- The shuffle map $C(B(Y), B(Y')) \otimes C(Z, Z') \to C(B(Y \times Z), B(Y' \times Z \cup
Y \times Z'))$ of relative singular chains with coefficients in `R`. -/
def baseShuffle :
    ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj P) ⊗
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q ⟶
      ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (base.obj (prodObj P Q)) :=
  (𝟙 _ ⊗ₘ ((TopPair.singularChainComplexFunctor _).obj _).map (TopPair.isoOfSubsetRange Q).hom) ≫
    TopCat.singularChainComplexFunctorShufflePair (baseSpace P) Q.fst (baseSubset P)
      (Set.range Q.map) (ModuleCat.of R R) (ModuleCat.of R R) ≫
    ((TopPair.singularChainComplexFunctor _).map (λ_ (ModuleCat.of R R)).hom).app _ ≫
    ((TopPair.singularChainComplexFunctor _).obj _).map (baseProdIso P Q).inv

lemma app_eq_ofSubsetMap :
    circleBorel.app P = TopPair.ofSubsetMap (quotientMap P)
      (fun _ hx ↦ (quotientMap_mem_baseSubset_iff P).2 hx) :=
  TopPair.hom_ext_of_fst _ ((app_fst P).trans (TopPair.ofSubsetMap_fst _ _).symm)

/-- The shuffle maps commute with the Borel projections. -/
@[reassoc]
lemma whiskerRight_comp_baseShuffle :
    (((TopPair.singularChainComplexFunctor _).obj _).map (circleBorel.app P) ⊗ₘ 𝟙 _) ≫
        baseShuffle R P Q =
      totalShuffle R P Q ≫
        ((TopPair.singularChainComplexFunctor _).obj _).map (circleBorel.app (prodObj P Q)) := by
  have key : TopPair.ofSubsetMap (quotientMap P ⊗ₘ 𝟙 Q.fst)
      (TopCat.mapsTo_tensorHom_preimage_union _ _
        (fun _ hx ↦ (quotientMap_mem_baseSubset_iff P).2 hx) (Set.mapsTo_id _)) ≫
        (baseProdIso P Q).inv = (totalProdIso P Q).inv ≫ circleBorel.app (prodObj P Q) := by
    rw [Iso.comp_inv_eq, Category.assoc, app_prodObj_comp_baseProdIso_hom, Iso.inv_hom_id_assoc]
  have hid : 𝟙 (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)).obj (TopPair.ofSubset (Set.range Q.map))) =
      ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (TopPair.ofSubsetMap (𝟙 Q.fst) (Set.mapsTo_id _)) := by
    exact (CategoryTheory.Functor.map_id _ _).symm.trans (congrArg _ (TopPair.ofSubsetMap_id _).symm)
  have hn := TopCat.singularChainComplexFunctorShufflePair_naturality (totalSpace P) Q.fst
    (totalSubset P) (Set.range Q.map) (ModuleCat.of R R) (ModuleCat.of R R) (quotientMap P)
    (fun _ hx ↦ (quotientMap_mem_baseSubset_iff P).2 hx) (𝟙 Q.fst) (Set.mapsTo_id _)
  have hsplit : mapBifunctorMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
      (circleBorel.app P)) (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (TopPair.isoOfSubsetRange Q).hom) (curriedTensor (ModuleCat.{u} R)) (.down ℕ) =
      mapBifunctorMap (𝟙 _) (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (TopPair.isoOfSubsetRange Q).hom) (curriedTensor (ModuleCat.{u} R)) (.down ℕ) ≫
      mapBifunctorMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (TopPair.ofSubsetMap (quotientMap P) (fun _ hx ↦ (quotientMap_mem_baseSubset_iff P).2 hx)))
        (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
          (TopPair.ofSubsetMap (𝟙 Q.fst) (Set.mapsTo_id _))) (curriedTensor (ModuleCat.{u} R)) (.down ℕ) := by
    rw [← mapBifunctorMap_comp, Category.id_comp, ← hid, Category.comp_id, app_eq_ofSubsetMap]
    rfl
  simp only [tensorHom_eq_mapBifunctorMap] at hn
  simp only [baseShuffle, totalShuffle, tensorHom_eq_mapBifunctorMap]
  rw [← mapBifunctorMap_comp_assoc, Category.id_comp, Category.comp_id, hsplit]
  erw [Category.assoc]
  erw [
    reassoc_of% hn]
  rw [NatTrans.naturality_assoc, ← CategoryTheory.Functor.map_comp, key,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rfl

/-- The product $C(E(Y), E(Y')) \otimes C(Z, Z') \to C(E(Y \times Z), E(Y' \times Z \cup
Y \times Z'))$ of the chains of `circleChains.chainsFunctor` and `circleChains.chainsFunctorZero`:
`circleChains.totalShuffle` through `ChainComplex.extendTensorObjExtendZeroIso`. -/
def totalCross :
    (chainsFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, forget.obj (total.obj P)) ⊗
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ⟶
      (chainsFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R, forget.obj (total.obj (prodObj P Q))) :=
  (ChainComplex.extendTensorObjExtendZeroIso 1 _ _).hom ≫ extendMap (totalShuffle R P Q) _

/-- The product $C(B(Y), B(Y')) \otimes C(Z, Z') \to C(B(Y \times Z), B(Y' \times Z \cup
Y \times Z'))$ of the chains of `circleChains.chainsFunctor` and `circleChains.chainsFunctorZero`:
`circleChains.baseShuffle` through `ChainComplex.extendTensorObjExtendZeroIso`. -/
def baseCross :
    (chainsFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, base.obj P) ⊗
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ⟶
      (chainsFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R, base.obj (prodObj P Q)) :=
  (ChainComplex.extendTensorObjExtendZeroIso 1 _ _).hom ≫ extendMap (baseShuffle R P Q) _

/-- The products `totalCross` and `baseCross` commute with the maps `borelChainMap`. -/
@[reassoc]
lemma borelChainMap_whiskerRight_comp_baseCross :
    (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P) ▷
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ≫ baseCross R P Q =
      totalCross R P Q ≫ (borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, prodObj P Q) := by
  have h := ChainComplex.extendTensorObjExtendZeroIso_hom_naturality 1
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map (circleBorel.app P))
    (𝟙 (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj Q))
  rw [extendMap_id] at h
  rw [borelChainMap_app, borelChainMap_app, chainsFunctor_map_id_prod, chainsFunctor_map_id_prod,
    baseCross, totalCross, whiskerRight_eq_mapBifunctorMap]
  erw [reassoc_of% h]
  rw [Category.assoc, ← extendMap_comp, ← extendMap_comp]
  congr 2
  exact whiskerRight_comp_baseShuffle R P Q

/-- **The cross product** of the cone of the Borel projection with the chains of a pair with the
trivial action: for a circle pair `P` with pair $(Y, Y')$ and a pair `Q` with pair $(Z, Z')$, the
map from the tensor product of `(circleChains R).obj P` with the relative singular chains of `Q`,
read with chain degree $q$ in cochain degree $-q$, to the cone of the product circle pair
$(Y \times Z, Y' \times Z \cup Y \times Z')$. In cochain degree $-j - q$ it sends
$C^{S^1}_{j-1}(Y, Y') \otimes C_q(Z, Z')$ to $C^{S^1}_{j+q-1}$ of the product. It is the map of
mapping cones that the shuffle maps of `TopCat.shufflePair` induce on the two summands
(`circleChains.totalCross`, `circleChains.baseCross`), after
`CochainComplex.mapBifunctorMappingCone₁Iso` moves the second factor into the cone. -/
def crossProduct :
    (circleChains R).obj P ⊗ (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ⟶
      (circleChains R).obj (prodObj P Q) :=
  (CochainComplex.mapBifunctorMappingCone₁Iso (curriedTensor (ModuleCat.{u} R)) _ _).hom ≫
    CochainComplex.mappingCone.map _ _ (totalCross R P Q) (baseCross R P Q)
      (borelChainMap_whiskerRight_comp_baseCross R P Q)

/-- On the summand $C_\bullet(B(Y), B(Y'))$ of the cone, the cross product is the product
`baseCross` followed by the inclusion of the summand of the cone of the product. -/
@[reassoc]
lemma inr_whiskerRight_crossProduct :
    CochainComplex.mappingCone.inr ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P)) ▷
        (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ≫ crossProduct R P Q =
      baseCross R P Q ≫ CochainComplex.mappingCone.inr
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, prodObj P Q)) := by
  rw [crossProduct, whiskerRight_eq_mapBifunctorMap]
  erw [CochainComplex.mapBifunctorMappingCone₁Iso_inr_assoc]
  exact CochainComplex.mappingCone.inr_desc _ _ _ _

/-- Followed by the third map of the mapping cone triangle, the map to the shifted chains of
$E(Y \times Z)$, the cross product is the third map of the triangle of `P` tensored with the
chains of `Q`, followed by the product `totalCross`, shifted. -/
@[reassoc]
lemma crossProduct_triangle_mor₃ :
    crossProduct R P Q ≫ (CochainComplex.mappingCone.triangle
        ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, prodObj P Q))).mor₃ =
      (CochainComplex.mappingCone.triangle
          ((borelChainMap (ModuleCat.{u} R)).app (ModuleCat.of R R, P))).mor₃ ▷
          (chainsFunctorZero (ModuleCat.{u} R)).obj (ModuleCat.of R R, Q) ≫
        (CochainComplex.mapBifunctorShift₁Iso _ _ (curriedTensor (ModuleCat.{u} R)) 1).hom ≫
          (totalCross R P Q)⟦(1 : ℤ)⟧' := by
  have h := (CochainComplex.mappingCone.triangleMap _ _ _ _
    (borelChainMap_whiskerRight_comp_baseCross R P Q)).comm₃
  rw [crossProduct]
  erw [Category.assoc, ← h]
  erw [CochainComplex.mapBifunctorMappingCone₁Iso_hom_triangle_mor₃_assoc]
  rfl

section Naturality

variable {P Q} {P' : CirclePair.{u}} {Q' : TopPair.{u}}

/-- The shuffle map of `TopCat.singularChainComplexFunctorShufflePair` for the pairs `(X, A)` and
`(Z, Z')`, read through `TopPair.isoOfSubsetRange` and with the coefficients `R ⊗ R ≅ R`, is
natural in maps `(X, A) ⟶ (X', A')` and `(Z, Z') ⟶ (Z'', Z''')`. -/
@[reassoc]
lemma isoOfSubsetRange_shufflePair_naturality {X X' : TopCat.{u}} {A : Set X} {A' : Set X'}
    (h : X ⟶ X') (hh : Set.MapsTo h A A') (f' : Q ⟶ Q') :
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map
        (TopPair.ofSubsetMap h hh) ⊗ₘ
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f') ≫
      (𝟙 _ ⊗ₘ ((TopPair.singularChainComplexFunctor _).obj _).map
        (TopPair.isoOfSubsetRange Q').hom) ≫
      TopCat.singularChainComplexFunctorShufflePair X' Q'.fst A' (Set.range Q'.map)
        (ModuleCat.of R R) (ModuleCat.of R R) ≫
      ((TopPair.singularChainComplexFunctor _).map (λ_ (ModuleCat.of R R)).hom).app _ =
    (𝟙 _ ⊗ₘ ((TopPair.singularChainComplexFunctor _).obj _).map
        (TopPair.isoOfSubsetRange Q).hom) ≫
      TopCat.singularChainComplexFunctorShufflePair X Q.fst A (Set.range Q.map)
        (ModuleCat.of R R) (ModuleCat.of R R) ≫
      ((TopPair.singularChainComplexFunctor _).map (λ_ (ModuleCat.of R R)).hom).app _ ≫
      ((TopPair.singularChainComplexFunctor _).obj _).map
        (TopPair.ofSubsetMap (h ⊗ₘ TopPair.Hom.fst f')
          (TopCat.mapsTo_tensorHom_preimage_union _ _ hh (TopPair.mapsTo_range_map f'))) := by
  have hQ : f' ≫ (TopPair.isoOfSubsetRange Q').hom =
      (TopPair.isoOfSubsetRange Q).hom ≫
        TopPair.ofSubsetMap (TopPair.Hom.fst f') (TopPair.mapsTo_range_map f') :=
    TopPair.hom_ext_of_fst _ <| by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.isoOfSubsetRange_hom_fst,
        TopPair.isoOfSubsetRange_hom_fst, TopPair.ofSubsetMap_fst, Category.comp_id,
        Category.id_comp]
  have hn := TopCat.singularChainComplexFunctorShufflePair_naturality X Q.fst A (Set.range Q.map)
    (ModuleCat.of R R) (ModuleCat.of R R) h hh (TopPair.Hom.fst f') (TopPair.mapsTo_range_map f')
  have hsplit : mapBifunctorMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)).map (TopPair.ofSubsetMap h hh))
      (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (f' ≫ (TopPair.isoOfSubsetRange Q').hom)) (curriedTensor (ModuleCat.{u} R)) (.down ℕ) =
      mapBifunctorMap (𝟙 _) (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map (TopPair.isoOfSubsetRange Q).hom)
        (curriedTensor (ModuleCat.{u} R)) (.down ℕ) ≫
      mapBifunctorMap (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R R)).map (TopPair.ofSubsetMap h hh))
        (((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
          (TopPair.ofSubsetMap (TopPair.Hom.fst f') (TopPair.mapsTo_range_map f')))
        (curriedTensor (ModuleCat.{u} R)) (.down ℕ) := by
    rw [← mapBifunctorMap_comp, Category.id_comp, hQ, CategoryTheory.Functor.map_comp]
  simp only [tensorHom_eq_mapBifunctorMap] at hn ⊢
  rw [← mapBifunctorMap_comp_assoc, Category.comp_id, ← CategoryTheory.Functor.map_comp, hsplit]
  erw [Category.assoc]
  erw [reassoc_of% hn]
  rw [NatTrans.naturality]

/-- `circleChains.totalShuffle` is natural in the circle pair and the pair. -/
@[reassoc]
lemma totalShuffle_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map
        (forget.map (total.map f)) ⊗ₘ
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f') ≫
      totalShuffle R P' Q' =
    totalShuffle R P Q ≫ ((TopPair.singularChainComplexFunctor _).obj _).map
      (forget.map (total.map (prodMap f f'))) := by
  have key : TopPair.ofSubsetMap (totalSpaceMap f ⊗ₘ TopPair.Hom.fst f')
      (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_totalSpaceMap f)
        (TopPair.mapsTo_range_map f')) ≫ (totalProdIso P' Q').inv = (totalProdIso P Q).inv ≫ forget.map (total.map (prodMap f f')) := by
    rw [Iso.comp_inv_eq, Category.assoc, total_map_prodMap_comp_totalProdIso_hom, Iso.inv_hom_id_assoc]
  rw [totalShuffle, totalShuffle, forget_map_total]
  erw [isoOfSubsetRange_shufflePair_naturality_assoc R (totalSpaceMap f) (mapsTo_totalSpaceMap f) f']
  rw [← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rfl

/-- `circleChains.baseShuffle` is natural in the circle pair and the pair. -/
@[reassoc]
lemma baseShuffle_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    (((TopPair.singularChainComplexFunctor _).obj (ModuleCat.of R R)).map (base.map f) ⊗ₘ
        ((TopPair.singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map f') ≫
      baseShuffle R P' Q' =
    baseShuffle R P Q ≫ ((TopPair.singularChainComplexFunctor _).obj _).map
      (base.map (prodMap f f')) := by
  have key : TopPair.ofSubsetMap (baseSpaceMap f ⊗ₘ TopPair.Hom.fst f')
      (TopCat.mapsTo_tensorHom_preimage_union _ _ (mapsTo_baseSpaceMap f)
        (TopPair.mapsTo_range_map f')) ≫ (baseProdIso P' Q').inv = (baseProdIso P Q).inv ≫ base.map (prodMap f f') := by
    rw [Iso.comp_inv_eq, Category.assoc, base_map_prodMap_comp_baseProdIso_hom, Iso.inv_hom_id_assoc]
  have hb : base.map f = TopPair.ofSubsetMap (baseSpaceMap f) (mapsTo_baseSpaceMap f) := rfl
  rw [baseShuffle, baseShuffle, hb]
  erw [isoOfSubsetRange_shufflePair_naturality_assoc R (baseSpaceMap f) (mapsTo_baseSpaceMap f) f']
  rw [← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rfl

/-- `circleChains.totalCross` is natural in the circle pair and the pair. -/
@[reassoc]
lemma totalCross_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    ((chainsFunctor (ModuleCat.{u} R)).map
        ((𝟙 _, forget.map (total.map f)) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) ⊗ₘ
        (chainsFunctorZero (ModuleCat.{u} R)).map
          ((𝟙 _, f') : (ModuleCat.of R R, Q) ⟶ (ModuleCat.of R R, Q'))) ≫
      totalCross R P' Q' =
    totalCross R P Q ≫ (chainsFunctor (ModuleCat.{u} R)).map
      ((𝟙 _, forget.map (total.map (prodMap f f'))) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) := by
  rw [chainsFunctor_map_id_prod, chainsFunctor_map_id_prod, chainsFunctorZero_map_id_prod,
    totalCross, totalCross]
  erw [ChainComplex.extendTensorObjExtendZeroIso_hom_naturality_assoc]
  rw [← extendMap_comp, Category.assoc, ← extendMap_comp]
  congr 2
  exact totalShuffle_naturality R f f'

/-- `circleChains.baseCross` is natural in the circle pair and the pair. -/
@[reassoc]
lemma baseCross_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    ((chainsFunctor (ModuleCat.{u} R)).map
        ((𝟙 _, base.map f) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) ⊗ₘ
        (chainsFunctorZero (ModuleCat.{u} R)).map
          ((𝟙 _, f') : (ModuleCat.of R R, Q) ⟶ (ModuleCat.of R R, Q'))) ≫
      baseCross R P' Q' =
    baseCross R P Q ≫ (chainsFunctor (ModuleCat.{u} R)).map
      ((𝟙 _, base.map (prodMap f f')) : (ModuleCat.of R R, _) ⟶ (ModuleCat.of R R, _)) := by
  rw [chainsFunctor_map_id_prod, chainsFunctor_map_id_prod, chainsFunctorZero_map_id_prod,
    baseCross, baseCross]
  erw [ChainComplex.extendTensorObjExtendZeroIso_hom_naturality_assoc]
  rw [← extendMap_comp, Category.assoc, ← extendMap_comp]
  congr 2
  exact baseShuffle_naturality R f f'

/-- **Naturality of the cross product** in the circle pair and in the pair with the trivial
action: for an equivariant map of pairs `f : P ⟶ P'` and a map of pairs `f' : Q ⟶ Q'`, the cross
product intertwines the maps they induce with the map that `CirclePair.prodMap f f'` induces. -/
@[reassoc]
theorem crossProduct_naturality (f : P ⟶ P') (f' : Q ⟶ Q') :
    ((circleChains R).map f ⊗ₘ (chainsFunctorZero (ModuleCat.{u} R)).map
        ((𝟙 _, f') : (ModuleCat.of R R, Q) ⟶ (ModuleCat.of R R, Q'))) ≫ crossProduct R P' Q' =
      crossProduct R P Q ≫ (circleChains R).map (prodMap f f') := by
  rw [circleChains_map, circleChains_map, bifunctor_map, bifunctor_map, crossProduct, crossProduct]
  erw [CochainComplex.mapBifunctorMappingCone₁Iso_hom_naturality_assoc]
  refine (congrArg (_ ≫ ·) (CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _).symm).trans
    (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _)
  congr 1
  · exact totalCross_naturality R f f'
  · exact baseCross_naturality R f f'

end Naturality

end circleChains

end SymplecticGeometry
