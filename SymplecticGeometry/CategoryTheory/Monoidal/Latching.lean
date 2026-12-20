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
monoidal category `C`, their external product `(i, j) ↦ F.obj i ⊗ G.obj j` is the diagram
`F.externalProductDiagram G` over the partial order `I × J`, whose greatest element is `(⊤, ⊤)`.
On objects it agrees with Mathlib's `F ⊠ G` (`CategoryTheory.MonoidalCategory.externalProduct`),
which is a functor on the product category `I × J` rather than on the partial order `I × J`; since
`I × J ⥤ C` elaborates with the product category, the type of `externalProductDiagram` names the
category of the preorder `I × J` explicitly. Its latching diagram, object and map at `(⊤, ⊤)` are
those of `SymplecticGeometry.CategoryTheory.Limits.Latching`. The main result of this file is
that, when tensoring on either side preserves the colimits defining the latching objects of `F`
and `G`, the latching object of `F.externalProductDiagram G` at `(⊤, ⊤)` exists and its latching
map is the pushout-product of the latching maps of `F` and `G`
(`CategoryTheory.Functor.externalProductLatchingMapIso`).

The elements strictly below `(⊤, ⊤)` are those `(i, j)` with `i < ⊤` or `j < ⊤`. The colimit
over those with `i < ⊤` is `F.latchingObj ⊤ ⊗ G.obj ⊤`, over those with `j < ⊤` it is
`F.obj ⊤ ⊗ G.latchingObj ⊤`, and over those with both it is `F.latchingObj ⊤ ⊗ G.latchingObj ⊤`;
the colimit over all of them is the pushout of the first two over the third. Rather than proving
a general statement about colimits over a union of two lower sets, we build the cocone on this
pushout and show directly that it is a colimit cocone
(`CategoryTheory.Functor.isColimitExternalProductLatchingPushoutCocone`). To compare maps out of
`F.latchingObj ⊤ ⊗ G.latchingObj ⊤` we use Mathlib's
`CategoryTheory.Limits.isColimitOfPreserves₂` for the bifunctor `curriedTensor C`. The
pushout-product is Mathlib's `CategoryTheory.MonoidalCategory.Arrow.pushoutProduct`, an instance
of the Leibniz construction discussed in [RiehlVerity2014].

## Main definitions

* `CategoryTheory.Functor.externalProductDiagram`: the external product of `F` and `G`, as a
  diagram over the partial order `I × J`.

## Main results

* `CategoryTheory.Functor.externalProductLatchingMapIso`: the latching map of
  `F.externalProductDiagram G` at `(⊤, ⊤)` is isomorphic, as an arrow and by the identity on the
  target, to the pushout-product `F.latchingMap ⊤ □ G.latchingMap ⊤`, whenever tensoring on
  either side preserves the colimits that define `F.latchingObj ⊤` and `G.latchingObj ⊤`.

## References

* [E. Riehl, D. Verity, *The theory and practice of Reedy categories*, Theory Appl. Categ. 29
  (2014), 256–301][RiehlVerity2014]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Diagram

variable {I J : Type*} [Preorder I] [Preorder J]

/-- The external product `(i, j) ↦ F.obj i ⊗ G.obj j` of `F` and `G`, as a diagram over the
preorder `I × J` with the coordinatewise order. On objects it agrees with Mathlib's `F ⊠ G`,
which is a functor on the product category `I × J` instead. -/
@[simps]
abbrev externalProductDiagram (F : I ⥤ C) (G : J ⥤ C) :
    @Functor (I × J) (Preorder.smallCategory (I × J)) C _ :=
  letI := Preorder.smallCategory (I × J)
  { obj x := F.obj x.1 ⊗ G.obj x.2
    map f := F.map (homOfLE (Prod.le_def.mp (leOfHom f)).1) ⊗ₘ
      G.map (homOfLE (Prod.le_def.mp (leOfHom f)).2)
    map_id _ := by simp
    map_comp _ _ := by simp [← Functor.map_comp] }

end Diagram

section ExternalProduct

variable {I J : Type*} [PartialOrder I] [OrderTop I] [PartialOrder J] [OrderTop J]

/-- The components of a cocone over the latching diagram of `F.externalProductDiagram G` at
`⊤ = (⊤, ⊤)` are compatible with the maps `F.map _ ⊗ₘ G.map _`. -/
theorem map_tensorHom_map_comp_ι_app_externalProductDiagram {F : I ⥤ C}
    {G : J ⥤ C} (c : Cocone ((F.externalProductDiagram G).latchingDiagram ⊤)) {i i' : I}
    {j j' : J} (hi : i ≤ i') (hj : j ≤ j') (h' : (i', j') < ⊤) :
    (F.map (homOfLE hi) ⊗ₘ G.map (homOfLE hj)) ≫ c.ι.app ⟨(i', j'), h'⟩ =
      c.ι.app ⟨(i, j), (Prod.mk_le_mk.mpr ⟨hi, hj⟩).trans_lt h'⟩ :=
  c.w (homOfLE (show (⟨(i, j), (Prod.mk_le_mk.mpr ⟨hi, hj⟩).trans_lt h'⟩ :
    Set.Iio (⊤ : I × J)) ≤ ⟨(i', j'), h'⟩ from Prod.mk_le_mk.mpr ⟨hi, hj⟩))

variable (F : I ⥤ C) (G : J ⥤ C) [HasColimit (F.latchingDiagram ⊤)]
  [HasColimit (G.latchingDiagram ⊤)] [HasPushouts C]

/-- The maps from the objects of `(F.externalProductDiagram G).latchingDiagram ⊤` to the pushout of
`F.obj ⊤ ⊗ G.latchingObj ⊤` and `F.latchingObj ⊤ ⊗ G.obj ⊤` over
`F.latchingObj ⊤ ⊗ G.latchingObj ⊤`: through the second when `i < ⊤`, and through the first
otherwise. -/
noncomputable def externalProductLatchingPushoutι (x : Set.Iio (⊤ : I × J)) :
    F.obj x.val.fst ⊗ G.obj x.val.snd ⟶
      pushout (F.latchingMap ⊤ ▷ G.latchingObj ⊤) (F.latchingObj ⊤ ◁ G.latchingMap ⊤) :=
  open Classical in
  if h : x.val.fst < ⊤ then
    (colimit.ι (F.latchingDiagram ⊤) ⟨x.val.fst, h⟩ ⊗ₘ G.map (homOfLE le_top)) ≫ pushout.inr _ _
  else
    (F.map (homOfLE le_top) ⊗ₘ colimit.ι (G.latchingDiagram ⊤)
      ⟨x.val.snd, Prod.snd_lt_snd_of_lt_of_not_fst_lt x.property h⟩) ≫ pushout.inl _ _

theorem externalProductLatchingPushoutι_of_fst {x : Set.Iio (⊤ : I × J)} (h : x.val.fst < ⊤) :
    externalProductLatchingPushoutι F G x =
      (colimit.ι (F.latchingDiagram ⊤) ⟨x.val.fst, h⟩ ⊗ₘ G.map (homOfLE le_top)) ≫
        pushout.inr _ _ := by
  simp [externalProductLatchingPushoutι, h]

theorem externalProductLatchingPushoutι_of_snd {x : Set.Iio (⊤ : I × J)} (h : x.val.snd < ⊤) :
    externalProductLatchingPushoutι F G x =
      (F.map (homOfLE le_top) ⊗ₘ colimit.ι (G.latchingDiagram ⊤) ⟨x.val.snd, h⟩) ≫
        pushout.inl _ _ := by
  by_cases h₁ : x.val.fst < ⊤
  · rw [externalProductLatchingPushoutι_of_fst F G h₁]
    calc _ = ((colimit.ι (F.latchingDiagram ⊤) ⟨x.val.fst, h₁⟩ ⊗ₘ
          colimit.ι (G.latchingDiagram ⊤) ⟨x.val.snd, h⟩) ≫ (𝟙 _ ⊗ₘ G.latchingMap ⊤)) ≫
          pushout.inr _ _ := by
          rw [tensorHom_comp_tensorHom, Category.comp_id, ι_latchingMap]
      _ = ((colimit.ι (F.latchingDiagram ⊤) ⟨x.val.fst, h₁⟩ ⊗ₘ
          colimit.ι (G.latchingDiagram ⊤) ⟨x.val.snd, h⟩) ≫ (F.latchingMap ⊤ ⊗ₘ 𝟙 _)) ≫
          pushout.inl _ _ := by
          rw [id_tensorHom, tensorHom_id, Category.assoc, Category.assoc, pushout.condition]
      _ = _ := by rw [tensorHom_comp_tensorHom, Category.comp_id, ι_latchingMap]
  · simp [externalProductLatchingPushoutι, h₁]

/-- The cocone over `(F.externalProductDiagram G).latchingDiagram ⊤` whose vertex is the pushout of
`F.obj ⊤ ⊗ G.latchingObj ⊤` and `F.latchingObj ⊤ ⊗ G.obj ⊤` over
`F.latchingObj ⊤ ⊗ G.latchingObj ⊤`. -/
@[expose, simps]
noncomputable def externalProductLatchingPushoutCocone :
    Cocone ((F.externalProductDiagram G).latchingDiagram ⊤) where
  pt := pushout (F.latchingMap ⊤ ▷ G.latchingObj ⊤) (F.latchingObj ⊤ ◁ G.latchingMap ⊤)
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

variable [∀ X, PreservesColimit (F.latchingDiagram ⊤) (tensorRight X)]
  [∀ X, PreservesColimit (G.latchingDiagram ⊤) (tensorLeft X)]

variable {F G}

/-- The map `F.latchingObj ⊤ ⊗ G.obj ⊤ ⟶ s.pt` induced by the components of `s` at the
`(i, ⊤)` with `i < ⊤`. -/
private noncomputable def descInr (s : Cocone ((F.externalProductDiagram G).latchingDiagram ⊤)) :
    F.latchingObj ⊤ ⊗ G.obj ⊤ ⟶ s.pt :=
  (isColimitOfPreserves (tensorRight (G.obj ⊤)) (colimit.isColimit (F.latchingDiagram ⊤))).desc
    { pt := s.pt
      ι :=
        { app i := s.ι.app ⟨(i.val, ⊤), Prod.mk_lt_mk_of_lt_of_le i.property le_top⟩
          naturality i i' f := by
            simp only [Functor.comp_map]
            rw [Subsingleton.elim ((Set.principalSegIio ⊤).monotone.functor.map f)
              (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f)))]
            simpa using map_tensorHom_map_comp_ι_app_externalProductDiagram s (leOfHom f)
              (le_refl (⊤ : J)) (Prod.mk_lt_mk_of_lt_of_le i'.property le_top) } }

omit [HasColimit (G.latchingDiagram ⊤)] [HasPushouts C]
  [∀ X, PreservesColimit (G.latchingDiagram ⊤) (tensorLeft X)] in
private theorem whiskerRight_comp_descInr
    (s : Cocone ((F.externalProductDiagram G).latchingDiagram ⊤))
    (i : Set.Iio (⊤ : I)) :
    colimit.ι (F.latchingDiagram ⊤) i ▷ G.obj ⊤ ≫ descInr s =
      s.ι.app ⟨(i.val, ⊤), Prod.mk_lt_mk_of_lt_of_le i.property le_top⟩ :=
  (isColimitOfPreserves (tensorRight (G.obj ⊤)) (colimit.isColimit (F.latchingDiagram ⊤))).fac _ i

/-- The map `F.obj ⊤ ⊗ G.latchingObj ⊤ ⟶ s.pt` induced by the components of `s` at the
`(⊤, j)` with `j < ⊤`. -/
private noncomputable def descInl (s : Cocone ((F.externalProductDiagram G).latchingDiagram ⊤)) :
    F.obj ⊤ ⊗ G.latchingObj ⊤ ⟶ s.pt :=
  (isColimitOfPreserves (tensorLeft (F.obj ⊤)) (colimit.isColimit (G.latchingDiagram ⊤))).desc
    { pt := s.pt
      ι :=
        { app j := s.ι.app ⟨(⊤, j.val), Prod.mk_lt_mk_of_le_of_lt le_top j.property⟩
          naturality j j' f := by
            simp only [Functor.comp_map]
            rw [Subsingleton.elim ((Set.principalSegIio ⊤).monotone.functor.map f)
              (homOfLE (Subtype.coe_le_coe.mpr (leOfHom f)))]
            simpa using map_tensorHom_map_comp_ι_app_externalProductDiagram s
              (le_refl (⊤ : I)) (leOfHom f) (Prod.mk_lt_mk_of_le_of_lt le_top j'.property) } }

omit [HasColimit (F.latchingDiagram ⊤)] [HasPushouts C]
  [∀ X, PreservesColimit (F.latchingDiagram ⊤) (tensorRight X)] in
private theorem whiskerLeft_comp_descInl
    (s : Cocone ((F.externalProductDiagram G).latchingDiagram ⊤))
    (j : Set.Iio (⊤ : J)) :
    F.obj ⊤ ◁ colimit.ι (G.latchingDiagram ⊤) j ≫ descInl s =
      s.ι.app ⟨(⊤, j.val), Prod.mk_lt_mk_of_le_of_lt le_top j.property⟩ :=
  (isColimitOfPreserves (tensorLeft (F.obj ⊤)) (colimit.isColimit (G.latchingDiagram ⊤))).fac _ j

omit [HasPushouts C] in
private theorem descInl_condition (s : Cocone ((F.externalProductDiagram G).latchingDiagram ⊤)) :
    F.latchingMap ⊤ ▷ G.latchingObj ⊤ ≫ descInl s =
      F.latchingObj ⊤ ◁ G.latchingMap ⊤ ≫ descInr s := by
  refine (isColimitOfPreserves₂ (curriedTensor C) (colimit.isColimit _)
    (colimit.isColimit _)).hom_ext fun ⟨i, j⟩ => ?_
  have key : (colimit.ι (F.latchingDiagram ⊤) i ⊗ₘ colimit.ι (G.latchingDiagram ⊤) j) ≫
      F.latchingMap ⊤ ▷ G.latchingObj ⊤ ≫ descInl s =
      (colimit.ι (F.latchingDiagram ⊤) i ⊗ₘ colimit.ι (G.latchingDiagram ⊤) j) ≫
      F.latchingObj ⊤ ◁ G.latchingMap ⊤ ≫ descInr s := calc
    _ = (F.map (homOfLE le_top) ▷ G.obj j.val) ≫
        F.obj ⊤ ◁ colimit.ι (G.latchingDiagram ⊤) j ≫ descInl s := by
        simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.id_comp, ι_latchingMap]
    _ = (F.obj i.val ◁ G.map (homOfLE le_top)) ≫
        colimit.ι (F.latchingDiagram ⊤) i ▷ G.obj ⊤ ≫ descInr s := by
        rw [whiskerLeft_comp_descInl, whiskerRight_comp_descInr]
        simpa using (map_tensorHom_map_comp_ι_app_externalProductDiagram s
            (le_top : i.val ≤ ⊤) (le_refl j.val)
            (Prod.mk_lt_mk_of_le_of_lt le_top j.property)).trans
          (map_tensorHom_map_comp_ι_app_externalProductDiagram s (le_refl i.val)
            (le_top : j.val ≤ ⊤) (Prod.mk_lt_mk_of_lt_of_le i.property le_top)).symm
    _ = _ := by
        simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.id_comp, ι_latchingMap]
  simpa [tensorHom_def] using key

private theorem externalProductLatchingPushoutι_comp_desc
    (s : Cocone ((F.externalProductDiagram G).latchingDiagram ⊤)) (x : Set.Iio (⊤ : I × J)) :
    externalProductLatchingPushoutι F G x ≫
        pushout.desc (descInl s) (descInr s) (descInl_condition s) = s.ι.app x := by
  by_cases h : x.val.fst < ⊤
  · rw [externalProductLatchingPushoutι_of_fst F G h, Category.assoc, pushout.inr_desc,
      tensorHom_def', Category.assoc, whiskerRight_comp_descInr]
    simpa using map_tensorHom_map_comp_ι_app_externalProductDiagram s (le_refl x.val.fst)
      (le_top : x.val.snd ≤ ⊤) (Prod.mk_lt_mk_of_lt_of_le h le_top)
  · have h' := Prod.snd_lt_snd_of_lt_of_not_fst_lt x.property h
    rw [externalProductLatchingPushoutι_of_snd F G h', Category.assoc, pushout.inl_desc,
      tensorHom_def, Category.assoc, whiskerLeft_comp_descInl]
    simpa using map_tensorHom_map_comp_ι_app_externalProductDiagram s (le_top : x.val.fst ≤ ⊤)
      (le_refl x.val.snd) (Prod.mk_lt_mk_of_le_of_lt le_top h')

variable (F G)

/-- The pushout of `F.obj ⊤ ⊗ G.latchingObj ⊤` and `F.latchingObj ⊤ ⊗ G.obj ⊤` over
`F.latchingObj ⊤ ⊗ G.latchingObj ⊤` is the colimit of `(i, j) ↦ F.obj i ⊗ G.obj j` over the pairs
strictly below `⊤`. -/
noncomputable def isColimitExternalProductLatchingPushoutCocone :
    IsColimit (externalProductLatchingPushoutCocone F G) where
  desc s := pushout.desc (descInl s) (descInr s) (descInl_condition s)
  fac s x := externalProductLatchingPushoutι_comp_desc s x
  uniq s m hm := by
    refine pushout.hom_ext ?_ ?_
    · refine (isColimitOfPreserves (tensorLeft (F.obj ⊤))
        (colimit.isColimit (G.latchingDiagram ⊤))).hom_ext fun ⟨j, hj⟩ => ?_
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
        (colimit.isColimit (F.latchingDiagram ⊤))).hom_ext fun ⟨i, hi⟩ => ?_
      have := hm ⟨(i, ⊤), Prod.mk_lt_mk_of_lt_of_le hi le_top⟩
      rw [externalProductLatchingPushoutCocone_ι_app,
        externalProductLatchingPushoutι_of_fst F G
          (x := ⟨(i, ⊤), _⟩) (Set.mem_Iio.mp hi)] at this
      rw [show ∀ h : (⊤ : J) ≤ ⊤, homOfLE h = 𝟙 _ from homOfLE_refl, G.map_id,
        tensorHom_id] at this
      exact ((Category.assoc _ _ _).symm.trans this).trans
        ((whiskerRight_comp_descInr s ⟨i, hi⟩).symm.trans (congrArg (_ ≫ ·)
          (pushout.inr_desc (descInl s) (descInr s) (descInl_condition s)).symm))

instance hasColimit_latchingDiagram_externalProductDiagram :
    HasColimit ((F.externalProductDiagram G).latchingDiagram ⊤) :=
  ⟨⟨⟨_, isColimitExternalProductLatchingPushoutCocone F G⟩⟩⟩

omit [∀ X, PreservesColimit (F.latchingDiagram ⊤) (tensorRight X)]
  [∀ X, PreservesColimit (G.latchingDiagram ⊤) (tensorLeft X)] in
private theorem externalProductLatchingPushoutι_comp_ι (x : Set.Iio (⊤ : I × J)) :
    externalProductLatchingPushoutι F G x ≫
        (Arrow.mk (F.latchingMap ⊤) □ Arrow.mk (G.latchingMap ⊤)).hom =
      F.map (homOfLE le_top) ⊗ₘ G.map (homOfLE le_top) := by
  by_cases h : x.val.fst < ⊤
  · rw [externalProductLatchingPushoutι_of_fst F G h]
    have e : (colimit.ι (F.latchingDiagram ⊤) ⟨x.val.fst, h⟩ ⊗ₘ
        G.map (homOfLE (le_top (a := x.val.snd)))) ≫ F.latchingMap ⊤ ▷ G.obj ⊤ =
          F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ
            G.map (homOfLE (le_top (a := x.val.snd))) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, ι_latchingMap, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (F.latchingMap ⊤)
        (G.latchingMap ⊤)).inr_ι).trans e)
  · rw [externalProductLatchingPushoutι_of_snd F G
      (Prod.snd_lt_snd_of_lt_of_not_fst_lt x.property h)]
    have e : (F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ colimit.ι (G.latchingDiagram ⊤)
        ⟨x.val.snd, Prod.snd_lt_snd_of_lt_of_not_fst_lt x.property h⟩) ≫ F.obj ⊤ ◁ G.latchingMap ⊤ =
          F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ
            G.map (homOfLE (le_top (a := x.val.snd))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, ι_latchingMap, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (F.latchingMap ⊤)
        (G.latchingMap ⊤)).inl_ι).trans e)

/-- The latching map of `F.externalProductDiagram G` at `⊤ = (⊤, ⊤)` is isomorphic, as an arrow,
to the pushout-product of the latching maps of `F` and `G`, by an isomorphism that is the
identity of `F.obj ⊤ ⊗ G.obj ⊤` on the targets (`externalProductLatchingMapIso_hom_right`). -/
noncomputable def externalProductLatchingMapIso :
    Arrow.mk ((F.externalProductDiagram G).latchingMap ⊤) ≅
      (Arrow.mk (F.latchingMap ⊤) □ Arrow.mk (G.latchingMap ⊤)) :=
  Arrow.isoMk ((colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitExternalProductLatchingPushoutCocone F G)) (Iso.refl _) <| by
    refine colimit.hom_ext fun x => (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
        (isColimitExternalProductLatchingPushoutCocone F G) x)).trans <|
      (externalProductLatchingPushoutι_comp_ι F G x).trans <|
      (((F.externalProductDiagram G).ι_latchingMap ⊤ x).symm.trans
        (Category.comp_id _).symm).trans (Category.assoc _ _ _)

@[simp]
theorem externalProductLatchingMapIso_hom_right :
    (externalProductLatchingMapIso F G).hom.right = 𝟙 _ :=
  (rfl)

@[simp]
theorem externalProductLatchingMapIso_inv_right :
    (externalProductLatchingMapIso F G).inv.right = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
theorem ι_externalProductLatchingMapIso_hom_left (x : Set.Iio (⊤ : I × J)) :
    colimit.ι ((F.externalProductDiagram G).latchingDiagram ⊤) x ≫
        (externalProductLatchingMapIso F G).hom.left = externalProductLatchingPushoutι F G x :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    (isColimitExternalProductLatchingPushoutCocone F G) x

end ExternalProduct

end CategoryTheory.Functor

end
