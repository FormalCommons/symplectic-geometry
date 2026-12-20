/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Bifunctor
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import SymplecticGeometry.CategoryTheory.Limits.Latching
import SymplecticGeometry.Order.Prod.Basic

/-!
# Latching maps of external products over products of posets

Given diagrams `F : I ⥤ C` and `G : J ⥤ C` over partial orders with greatest elements, in a
monoidal category `C`, their external product `(i, j) ↦ F.obj i ⊗ G.obj j` is a diagram over the
partial order `I × J`, whose greatest element is `(⊤, ⊤)`. On objects it agrees with Mathlib's
`F ⊠ G` (`CategoryTheory.MonoidalCategory.externalProduct`), which is a functor on the product
category `I × J` rather than on the partial order `I × J`; here only its restriction to the pairs
strictly below `(⊤, ⊤)` is needed. The main result of this file is that, when tensoring on either
side preserves the colimits defining the latching objects of `F` and `G`, the latching map of the
external product exists and is the pushout-product of the latching maps of `F` and `G`
(`SymplecticGeometry.externalProductLatchingMapIso`). Latching objects and maps are those of
`SymplecticGeometry.CategoryTheory.Limits.Latching`.

The elements strictly below `(⊤, ⊤)` are those `(i, j)` with `i < ⊤` or `j < ⊤`. The colimit
over those with `i < ⊤` is `latchingObj F ⊤ ⊗ G.obj ⊤`, over those with `j < ⊤` it is
`F.obj ⊤ ⊗ latchingObj G ⊤`, and over those with both it is `latchingObj F ⊤ ⊗ latchingObj G ⊤`; the
colimit over all of them is the pushout of the first two over the third. Rather than proving a
general statement about colimits over a union of two lower sets, we build the cocone on this
pushout and show directly that it is a colimit cocone
(`SymplecticGeometry.isColimitExternalProductLatchingPushoutCocone`). To compare maps out of
`latchingObj F ⊤ ⊗ latchingObj G ⊤` we use Mathlib's `CategoryTheory.Limits.isColimitOfPreserves₂`
for the bifunctor `curriedTensor C`. The pushout-product is Mathlib's
`CategoryTheory.MonoidalCategory.Arrow.pushoutProduct`, an instance of the Leibniz construction
discussed in [RiehlVerity2014].

## Main definitions

* `SymplecticGeometry.externalProductLatchingDiagram`,
  `SymplecticGeometry.externalProductLatchingMap`: the latching diagram and map of the external
  product at `(⊤, ⊤)`.

## Main results

* `SymplecticGeometry.externalProductLatchingMapIso`: the latching map of the external product
  is isomorphic, as an arrow and by the identity on the target, to the pushout-product
  `latchingMap F ⊤ □ latchingMap G ⊤`, whenever tensoring on either side preserves the colimits that
  define `latchingObj F ⊤` and `latchingObj G ⊤`.

## References

* [E. Riehl, D. Verity, *The theory and practice of Reedy categories*, Theory Appl. Categ. 29
  (2014), 256–301][RiehlVerity2014]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace SymplecticGeometry

variable {C : Type u} [Category.{v} C]

section ExternalProduct

variable [MonoidalCategory C] {I J : Type*} [PartialOrder I] [OrderTop I] [PartialOrder J]
  [OrderTop J]

/-- The external product `(i, j) ↦ F.obj i ⊗ G.obj j`, restricted to the pairs strictly
below `⊤ = (⊤, ⊤)`. -/
@[simps]
abbrev externalProductLatchingDiagram (F : I ⥤ C) (G : J ⥤ C) :
    {x : I × J // x < ⊤} ⥤ C where
  obj x := F.obj x.val.fst ⊗ G.obj x.val.snd
  map f := F.map (homOfLE (Prod.le_def.mp (leOfHom f)).left) ⊗ₘ
    G.map (homOfLE (Prod.le_def.mp (leOfHom f)).right)
  map_comp _ _ := by simp [← Functor.map_comp]

/-- The cocone over `externalProductLatchingDiagram F G` with vertex `F.obj ⊤ ⊗ G.obj ⊤`. -/
@[expose, simps]
def externalProductLatchingCocone (F : I ⥤ C) (G : J ⥤ C) :
    Cocone (externalProductLatchingDiagram F G) where
  pt := F.obj ⊤ ⊗ G.obj ⊤
  ι :=
    { app _ := F.map (homOfLE le_top) ⊗ₘ G.map (homOfLE le_top)
      naturality _ _ _ := (tensorHom_comp_tensorHom _ _ _ _).trans <|
        ((congrArg₂ (· ⊗ₘ ·) (F.map_comp _ _) (G.map_comp _ _)).symm.trans
          (Category.comp_id _).symm) }

/-- The compatibility of a cocone over `externalProductLatchingDiagram F G` with the maps of the
diagram. -/
theorem map_tensorHom_map_comp_ι_externalProductLatchingDiagram {F : I ⥤ C} {G : J ⥤ C}
    (c : Cocone (externalProductLatchingDiagram F G)) {i i' : I} {j j' : J} (hi : i ≤ i')
    (hj : j ≤ j') (h' : (i', j') < ⊤) :
    (F.map (homOfLE hi) ⊗ₘ G.map (homOfLE hj)) ≫ c.ι.app ⟨(i', j'), h'⟩ =
      c.ι.app ⟨(i, j), (Prod.mk_le_mk.mpr ⟨hi, hj⟩).trans_lt h'⟩ :=
  c.w (homOfLE (show (⟨(i, j), (Prod.mk_le_mk.mpr ⟨hi, hj⟩).trans_lt h'⟩ :
    {x : I × J // x < ⊤}) ≤ ⟨(i', j'), h'⟩ from Prod.mk_le_mk.mpr ⟨hi, hj⟩))

variable (F : I ⥤ C) (G : J ⥤ C) [HasColimit (latchingDiagram F ⊤)]
  [HasColimit (latchingDiagram G ⊤)] [HasPushouts C]

/-- The maps from the objects of `externalProductLatchingDiagram F G` to the pushout of
`F.obj ⊤ ⊗ latchingObj G ⊤` and `latchingObj F ⊤ ⊗ G.obj ⊤` over
`latchingObj F ⊤ ⊗ latchingObj G ⊤`: through the second when `i < ⊤`, and through the first
otherwise. -/
noncomputable def externalProductLatchingPushoutι (x : {x : I × J // x < ⊤}) :
    F.obj x.val.fst ⊗ G.obj x.val.snd ⟶
      pushout (latchingMap F ⊤ ▷ latchingObj G ⊤) (latchingObj F ⊤ ◁ latchingMap G ⊤) :=
  open Classical in
  if h : x.val.fst < ⊤ then
    (colimit.ι (latchingDiagram F ⊤) ⟨x.val.fst, h⟩ ⊗ₘ G.map (homOfLE le_top)) ≫ pushout.inr _ _
  else
    (F.map (homOfLE le_top) ⊗ₘ colimit.ι (latchingDiagram G ⊤)
      ⟨x.val.snd, Prod.snd_lt_snd_of_lt_of_not_fst_lt x.property h⟩) ≫ pushout.inl _ _

theorem externalProductLatchingPushoutι_of_fst {x : {x : I × J // x < ⊤}} (h : x.val.fst < ⊤) :
    externalProductLatchingPushoutι F G x =
      (colimit.ι (latchingDiagram F ⊤) ⟨x.val.fst, h⟩ ⊗ₘ G.map (homOfLE le_top)) ≫
        pushout.inr _ _ := by
  simp [externalProductLatchingPushoutι, h]

theorem externalProductLatchingPushoutι_of_snd {x : {x : I × J // x < ⊤}} (h : x.val.snd < ⊤) :
    externalProductLatchingPushoutι F G x =
      (F.map (homOfLE le_top) ⊗ₘ colimit.ι (latchingDiagram G ⊤) ⟨x.val.snd, h⟩) ≫
        pushout.inl _ _ := by
  by_cases h₁ : x.val.fst < ⊤
  · rw [externalProductLatchingPushoutι_of_fst F G h₁]
    calc _ = ((colimit.ι (latchingDiagram F ⊤) ⟨x.val.fst, h₁⟩ ⊗ₘ
          colimit.ι (latchingDiagram G ⊤) ⟨x.val.snd, h⟩) ≫ (𝟙 _ ⊗ₘ latchingMap G ⊤)) ≫
          pushout.inr _ _ := by
          rw [tensorHom_comp_tensorHom, Category.comp_id, ι_latchingMap]
      _ = ((colimit.ι (latchingDiagram F ⊤) ⟨x.val.fst, h₁⟩ ⊗ₘ
          colimit.ι (latchingDiagram G ⊤) ⟨x.val.snd, h⟩) ≫ (latchingMap F ⊤ ⊗ₘ 𝟙 _)) ≫
          pushout.inl _ _ := by
          rw [id_tensorHom, tensorHom_id, Category.assoc, Category.assoc, pushout.condition]
      _ = _ := by rw [tensorHom_comp_tensorHom, Category.comp_id, ι_latchingMap]
  · simp [externalProductLatchingPushoutι, h₁]

/-- The cocone over `externalProductLatchingDiagram F G` whose vertex is the pushout of
`F.obj ⊤ ⊗ latchingObj G ⊤` and `latchingObj F ⊤ ⊗ G.obj ⊤` over
`latchingObj F ⊤ ⊗ latchingObj G ⊤`. -/
@[expose, simps]
noncomputable def externalProductLatchingPushoutCocone :
    Cocone (externalProductLatchingDiagram F G) where
  pt := pushout (latchingMap F ⊤ ▷ latchingObj G ⊤) (latchingObj F ⊤ ◁ latchingMap G ⊤)
  ι :=
    { app := externalProductLatchingPushoutι F G
      naturality x y f := by
        have h := Prod.le_def.mp (leOfHom f)
        by_cases hy : y.val.fst < ⊤
        · dsimp
          rw [externalProductLatchingPushoutι_of_fst F G hy,
            externalProductLatchingPushoutι_of_fst F G (h.left.trans_lt hy), Category.comp_id,
            tensorHom_comp_tensorHom_assoc, map_comp_ι_latchingDiagram, ← G.map_comp,
            homOfLE_comp]
        · have hy' := Prod.snd_lt_snd_of_lt_of_not_fst_lt y.property hy
          dsimp
          rw [externalProductLatchingPushoutι_of_snd F G hy',
            externalProductLatchingPushoutι_of_snd F G (h.right.trans_lt hy'), Category.comp_id,
            tensorHom_comp_tensorHom_assoc, map_comp_ι_latchingDiagram, ← F.map_comp,
            homOfLE_comp] }

variable [∀ X, PreservesColimit (latchingDiagram F ⊤) (tensorRight X)]
  [∀ X, PreservesColimit (latchingDiagram G ⊤) (tensorLeft X)]

variable {F G}

/-- The map `latchingObj F ⊤ ⊗ G.obj ⊤ ⟶ s.pt` induced by the components of `s` at the
`(i, ⊤)` with `i < ⊤`. -/
private noncomputable def descInr (s : Cocone (externalProductLatchingDiagram F G)) :
    latchingObj F ⊤ ⊗ G.obj ⊤ ⟶ s.pt :=
  (isColimitOfPreserves (tensorRight (G.obj ⊤)) (colimit.isColimit (latchingDiagram F ⊤))).desc
    { pt := s.pt
      ι :=
        { app i := s.ι.app ⟨(i.val, ⊤), Prod.mk_lt_mk_of_lt_of_le i.property le_top⟩
          naturality i i' f := by
            simp only [Functor.comp_map]
            rw [Subsingleton.elim ((Set.principalSegIio ⊤).monotone.functor.map f)
              (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f)))]
            simpa using map_tensorHom_map_comp_ι_externalProductLatchingDiagram s (leOfHom f)
              (le_refl (⊤ : J)) (Prod.mk_lt_mk_of_lt_of_le i'.property le_top) } }

omit [HasColimit (latchingDiagram G ⊤)] [HasPushouts C]
  [∀ X, PreservesColimit (latchingDiagram G ⊤) (tensorLeft X)] in
private theorem whiskerRight_comp_descInr (s : Cocone (externalProductLatchingDiagram F G))
    (i : Set.Iio (⊤ : I)) :
    colimit.ι (latchingDiagram F ⊤) i ▷ G.obj ⊤ ≫ descInr s =
      s.ι.app ⟨(i.val, ⊤), Prod.mk_lt_mk_of_lt_of_le i.property le_top⟩ :=
  (isColimitOfPreserves (tensorRight (G.obj ⊤)) (colimit.isColimit (latchingDiagram F ⊤))).fac _ i

/-- The map `F.obj ⊤ ⊗ latchingObj G ⊤ ⟶ s.pt` induced by the components of `s` at the
`(⊤, j)` with `j < ⊤`. -/
private noncomputable def descInl (s : Cocone (externalProductLatchingDiagram F G)) :
    F.obj ⊤ ⊗ latchingObj G ⊤ ⟶ s.pt :=
  (isColimitOfPreserves (tensorLeft (F.obj ⊤)) (colimit.isColimit (latchingDiagram G ⊤))).desc
    { pt := s.pt
      ι :=
        { app j := s.ι.app ⟨(⊤, j.val), Prod.mk_lt_mk_of_le_of_lt le_top j.property⟩
          naturality j j' f := by
            simp only [Functor.comp_map]
            rw [Subsingleton.elim ((Set.principalSegIio ⊤).monotone.functor.map f)
              (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f)))]
            simpa using map_tensorHom_map_comp_ι_externalProductLatchingDiagram s
              (le_refl (⊤ : I)) (leOfHom f) (Prod.mk_lt_mk_of_le_of_lt le_top j'.property) } }

omit [HasColimit (latchingDiagram F ⊤)] [HasPushouts C]
  [∀ X, PreservesColimit (latchingDiagram F ⊤) (tensorRight X)] in
private theorem whiskerLeft_comp_descInl (s : Cocone (externalProductLatchingDiagram F G))
    (j : Set.Iio (⊤ : J)) :
    F.obj ⊤ ◁ colimit.ι (latchingDiagram G ⊤) j ≫ descInl s =
      s.ι.app ⟨(⊤, j.val), Prod.mk_lt_mk_of_le_of_lt le_top j.property⟩ :=
  (isColimitOfPreserves (tensorLeft (F.obj ⊤)) (colimit.isColimit (latchingDiagram G ⊤))).fac _ j

omit [HasPushouts C] in
private theorem descInl_condition (s : Cocone (externalProductLatchingDiagram F G)) :
    latchingMap F ⊤ ▷ latchingObj G ⊤ ≫ descInl s =
      latchingObj F ⊤ ◁ latchingMap G ⊤ ≫ descInr s := by
  refine (isColimitOfPreserves₂ (curriedTensor C) (colimit.isColimit _)
    (colimit.isColimit _)).hom_ext fun ⟨i, j⟩ => ?_
  have key : (colimit.ι (latchingDiagram F ⊤) i ⊗ₘ colimit.ι (latchingDiagram G ⊤) j) ≫
      latchingMap F ⊤ ▷ latchingObj G ⊤ ≫ descInl s =
      (colimit.ι (latchingDiagram F ⊤) i ⊗ₘ colimit.ι (latchingDiagram G ⊤) j) ≫
      latchingObj F ⊤ ◁ latchingMap G ⊤ ≫ descInr s := calc
    _ = (F.map (homOfLE le_top) ▷ G.obj j.val) ≫
        F.obj ⊤ ◁ colimit.ι (latchingDiagram G ⊤) j ≫ descInl s := by
        simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.id_comp, ι_latchingMap]
    _ = (F.obj i.val ◁ G.map (homOfLE le_top)) ≫
        colimit.ι (latchingDiagram F ⊤) i ▷ G.obj ⊤ ≫ descInr s := by
        rw [whiskerLeft_comp_descInl, whiskerRight_comp_descInr]
        simpa using (map_tensorHom_map_comp_ι_externalProductLatchingDiagram s
            (le_top : i.val ≤ ⊤) (le_refl j.val)
            (Prod.mk_lt_mk_of_le_of_lt le_top j.property)).trans
          (map_tensorHom_map_comp_ι_externalProductLatchingDiagram s (le_refl i.val)
            (le_top : j.val ≤ ⊤) (Prod.mk_lt_mk_of_lt_of_le i.property le_top)).symm
    _ = _ := by
        simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.id_comp, ι_latchingMap]
  simpa [tensorHom_def] using key

private theorem externalProductLatchingPushoutι_comp_desc
    (s : Cocone (externalProductLatchingDiagram F G)) (x : {x : I × J // x < ⊤}) :
    externalProductLatchingPushoutι F G x ≫
        pushout.desc (descInl s) (descInr s) (descInl_condition s) = s.ι.app x := by
  by_cases h : x.val.fst < ⊤
  · rw [externalProductLatchingPushoutι_of_fst F G h, Category.assoc, pushout.inr_desc,
      tensorHom_def', Category.assoc, whiskerRight_comp_descInr]
    simpa using map_tensorHom_map_comp_ι_externalProductLatchingDiagram s (le_refl x.val.fst)
      (le_top : x.val.snd ≤ ⊤) (Prod.mk_lt_mk_of_lt_of_le h le_top)
  · have h' := Prod.snd_lt_snd_of_lt_of_not_fst_lt x.property h
    rw [externalProductLatchingPushoutι_of_snd F G h', Category.assoc, pushout.inl_desc,
      tensorHom_def, Category.assoc, whiskerLeft_comp_descInl]
    simpa using map_tensorHom_map_comp_ι_externalProductLatchingDiagram s (le_top : x.val.fst ≤ ⊤)
      (le_refl x.val.snd) (Prod.mk_lt_mk_of_le_of_lt le_top h')

variable (F G)

/-- The pushout of `F.obj ⊤ ⊗ latchingObj G ⊤` and `latchingObj F ⊤ ⊗ G.obj ⊤` over
`latchingObj F ⊤ ⊗ latchingObj G ⊤` is the colimit of `(i, j) ↦ F.obj i ⊗ G.obj j` over the pairs
strictly below `⊤`. -/
noncomputable def isColimitExternalProductLatchingPushoutCocone :
    IsColimit (externalProductLatchingPushoutCocone F G) where
  desc s := pushout.desc (descInl s) (descInr s) (descInl_condition s)
  fac s x := externalProductLatchingPushoutι_comp_desc s x
  uniq s m hm := by
    refine pushout.hom_ext ?_ ?_
    · refine (isColimitOfPreserves (tensorLeft (F.obj ⊤))
        (colimit.isColimit (latchingDiagram G ⊤))).hom_ext fun ⟨j, hj⟩ => ?_
      have := hm ⟨(⊤, j), Prod.mk_lt_mk_of_le_of_lt le_top hj⟩
      rw [externalProductLatchingPushoutCocone_ι_app,
        externalProductLatchingPushoutι_of_snd F G
          (x := ⟨(⊤, j), _⟩) (Set.mem_Iio.mp hj)] at this
      rw [show ∀ h : (⊤ : I) ≤ ⊤, homOfLE h = 𝟙 _ from homOfLE_refl, F.map_id,
        id_tensorHom] at this
      exact ((Category.assoc _ _ _).symm.trans this).trans
        ((whiskerLeft_comp_descInl s ⟨j, hj⟩).symm.trans (congrArg (_ ≫ ·)
          (pushout.inl_desc (descInl s) (descInr s) (descInl_condition s)).symm))
    · refine (isColimitOfPreserves (tensorRight (G.obj ⊤))
        (colimit.isColimit (latchingDiagram F ⊤))).hom_ext fun ⟨i, hi⟩ => ?_
      have := hm ⟨(i, ⊤), Prod.mk_lt_mk_of_lt_of_le hi le_top⟩
      rw [externalProductLatchingPushoutCocone_ι_app,
        externalProductLatchingPushoutι_of_fst F G
          (x := ⟨(i, ⊤), _⟩) (Set.mem_Iio.mp hi)] at this
      rw [show ∀ h : (⊤ : J) ≤ ⊤, homOfLE h = 𝟙 _ from homOfLE_refl, G.map_id,
        tensorHom_id] at this
      exact ((Category.assoc _ _ _).symm.trans this).trans
        ((whiskerRight_comp_descInr s ⟨i, hi⟩).symm.trans (congrArg (_ ≫ ·)
          (pushout.inr_desc (descInl s) (descInr s) (descInl_condition s)).symm))

instance hasColimit_externalProductLatchingDiagram :
    HasColimit (externalProductLatchingDiagram F G) :=
  ⟨⟨⟨_, isColimitExternalProductLatchingPushoutCocone F G⟩⟩⟩

/-- The latching map of the external product of `F` and `G` at `⊤ = (⊤, ⊤)`: the map
from the colimit of `(i, j) ↦ F.obj i ⊗ G.obj j` over the pairs strictly below `⊤` to
`F.obj ⊤ ⊗ G.obj ⊤`. -/
noncomputable def externalProductLatchingMap :
    colimit (externalProductLatchingDiagram F G) ⟶ F.obj ⊤ ⊗ G.obj ⊤ :=
  colimit.desc _ (externalProductLatchingCocone F G)

@[reassoc (attr := simp)]
theorem ι_externalProductLatchingMap (x : {x : I × J // x < ⊤}) :
    colimit.ι (externalProductLatchingDiagram F G) x ≫ externalProductLatchingMap F G =
      F.map (homOfLE le_top) ⊗ₘ G.map (homOfLE le_top) :=
  colimit.ι_desc _ _

omit [∀ X, PreservesColimit (latchingDiagram F ⊤) (tensorRight X)]
  [∀ X, PreservesColimit (latchingDiagram G ⊤) (tensorLeft X)] in
private theorem externalProductLatchingPushoutι_comp_ι (x : {x : I × J // x < ⊤}) :
    externalProductLatchingPushoutι F G x ≫
        (Arrow.mk (latchingMap F ⊤) □ Arrow.mk (latchingMap G ⊤)).hom =
      F.map (homOfLE le_top) ⊗ₘ G.map (homOfLE le_top) := by
  by_cases h : x.val.fst < ⊤
  · rw [externalProductLatchingPushoutι_of_fst F G h]
    have e : (colimit.ι (latchingDiagram F ⊤) ⟨x.val.fst, h⟩ ⊗ₘ
        G.map (homOfLE (le_top (a := x.val.snd)))) ≫ latchingMap F ⊤ ▷ G.obj ⊤ =
          F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ
            G.map (homOfLE (le_top (a := x.val.snd))) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, ι_latchingMap, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (latchingMap F ⊤)
        (latchingMap G ⊤)).inr_ι).trans e)
  · rw [externalProductLatchingPushoutι_of_snd F G
      (Prod.snd_lt_snd_of_lt_of_not_fst_lt x.property h)]
    have e : (F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ colimit.ι (latchingDiagram G ⊤)
        ⟨x.val.snd, Prod.snd_lt_snd_of_lt_of_not_fst_lt x.property h⟩) ≫ F.obj ⊤ ◁ latchingMap G ⊤ =
          F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ
            G.map (homOfLE (le_top (a := x.val.snd))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, ι_latchingMap, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (latchingMap F ⊤)
        (latchingMap G ⊤)).inl_ι).trans e)

/-- The latching map of the external product of `F` and `G` at `(⊤, ⊤)` is isomorphic,
as an arrow, to the pushout-product of the latching maps of `F` and `G`, by an isomorphism that
is the identity of `F.obj ⊤ ⊗ G.obj ⊤` on the targets
(`externalProductLatchingMapIso_hom_right`). -/
noncomputable def externalProductLatchingMapIso :
    Arrow.mk (externalProductLatchingMap F G) ≅
      (Arrow.mk (latchingMap F ⊤) □ Arrow.mk (latchingMap G ⊤)) :=
  Arrow.isoMk ((colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitExternalProductLatchingPushoutCocone F G)) (Iso.refl _) <| by
    refine colimit.hom_ext fun x => (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
        (isColimitExternalProductLatchingPushoutCocone F G) x)).trans <|
      (externalProductLatchingPushoutι_comp_ι F G x).trans <|
      ((ι_externalProductLatchingMap F G x).symm.trans (Category.comp_id _).symm).trans
        (Category.assoc _ _ _)

@[simp]
theorem externalProductLatchingMapIso_hom_right :
    (externalProductLatchingMapIso F G).hom.right = 𝟙 _ :=
  (rfl)

@[simp]
theorem externalProductLatchingMapIso_inv_right :
    (externalProductLatchingMapIso F G).inv.right = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
theorem ι_externalProductLatchingMapIso_hom_left (x : {x : I × J // x < ⊤}) :
    colimit.ι (externalProductLatchingDiagram F G) x ≫
        (externalProductLatchingMapIso F G).hom.left = externalProductLatchingPushoutι F G x :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    (isColimitExternalProductLatchingPushoutCocone F G) x

end ExternalProduct

end SymplecticGeometry

end
