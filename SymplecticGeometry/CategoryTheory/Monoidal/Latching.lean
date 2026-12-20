/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.PushoutProduct

/-!
# Latching maps of external tensor products over products of posets

For a diagram `F : I ⥤ C` over a preorder `I` with a greatest element, the latching object
`latchingObj F` is the colimit of `F` over the elements strictly below `⊤`, and the latching map
`latchingMap F : latchingObj F ⟶ F.obj ⊤` is induced by the maps `F.obj i ⟶ F.obj ⊤`.

Given diagrams `F : I ⥤ C` and `G : J ⥤ C` in a monoidal category `C`, their external tensor
product `(i, j) ↦ F.obj i ⊗ G.obj j` is a diagram over `I × J`, whose greatest element is
`(⊤, ⊤)`. The main result of this file is that, when tensoring on either side preserves the
colimits defining the latching objects of `F` and `G`, the latching map of the external tensor
product exists and is the pushout-product of the latching maps of `F` and `G`
(`SymplecticGeometry.externalTensorLatchingMapIso`).

The elements strictly below `(⊤, ⊤)` are those `(i, j)` with `i < ⊤` or `j < ⊤`. The colimit
over those with `i < ⊤` is `latchingObj F ⊗ G.obj ⊤`, over those with `j < ⊤` it is
`F.obj ⊤ ⊗ latchingObj G`, and over those with both it is `latchingObj F ⊗ latchingObj G`; the
colimit over all of them is the pushout of the first two over the third. Rather than proving a
general statement about colimits over a union of two lower sets, we build the cocone on this
pushout and show directly that it is a colimit cocone
(`SymplecticGeometry.isColimitExternalTensorLatchingPushoutCocone`). To compare maps out of
`latchingObj F ⊗ latchingObj G` we use `CategoryTheory.Limits.colimit.tensor_hom_ext`.
The pushout-product is Mathlib's `CategoryTheory.MonoidalCategory.Arrow.pushoutProduct`.

## Main definitions

* `SymplecticGeometry.latchingDiagram`, `SymplecticGeometry.latchingObj`,
  `SymplecticGeometry.latchingMap`: the latching object and map at `⊤`.
* `SymplecticGeometry.externalTensorLatchingDiagram`,
  `SymplecticGeometry.externalTensorLatchingMap`: the same for the external tensor product.

## Main results

* `SymplecticGeometry.externalTensorLatchingMapIso`: the latching map of the external tensor
  product is isomorphic, as an arrow and by the identity on the target, to the pushout-product
  `latchingMap F □ latchingMap G`, whenever tensoring on either side preserves the colimits that
  define `latchingObj F` and `latchingObj G`.
* `CategoryTheory.Limits.colimit.tensor_hom_ext`: maps out of the tensor product of two colimits
  are determined by their restrictions to the tensor products of the colimit injections.

## References

* [E. Riehl, D. Verity, *The theory and practice of Reedy categories*, Theory Appl. Categ. 29
  (2014), 256–301][RiehlVerity2014]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type*} [Category* A] {B : Type*} [Category* B] {K : A ⥤ C} {L : B ⥤ C}

/-- Two maps out of the tensor product of two colimits agree when they agree on each tensor
product of colimit injections, if tensoring on either side preserves these colimits. -/
theorem colimit.tensor_hom_ext [HasColimit K] [HasColimit L]
    [PreservesColimit K (tensorRight (colimit L))]
    [∀ a, PreservesColimit L (tensorLeft (K.obj a))] {Z : C} {φ ψ : colimit K ⊗ colimit L ⟶ Z}
    (h : ∀ a b, (colimit.ι K a ⊗ₘ colimit.ι L b) ≫ φ =
      (colimit.ι K a ⊗ₘ colimit.ι L b) ≫ ψ) :
    φ = ψ :=
  (isColimitOfPreserves (tensorRight (colimit L)) (colimit.isColimit K)).hom_ext fun a =>
    (isColimitOfPreserves (tensorLeft (K.obj a)) (colimit.isColimit L)).hom_ext fun b => by
      simpa [tensorHom_def'] using h a b

end CategoryTheory.Limits

namespace Prod

variable {I J : Type*} [Preorder I] [OrderTop I] [Preorder J] [OrderTop J]

/-- A pair whose first entry is strictly below `⊤` is strictly below `⊤`. -/
theorem mk_lt_top_of_fst_lt_top {i : I} (hi : i < ⊤) (j : J) : (i, j) < ⊤ :=
  mk_lt_mk.mpr (Or.inl ⟨hi, le_top⟩)

/-- A pair whose second entry is strictly below `⊤` is strictly below `⊤`. -/
theorem mk_lt_top_of_snd_lt_top (i : I) {j : J} (hj : j < ⊤) : (i, j) < ⊤ :=
  mk_lt_mk.mpr (Or.inr ⟨le_top, hj⟩)

/-- If a pair is strictly below `⊤` but its first entry is not, its second entry is. -/
theorem snd_lt_top_of_not_fst_lt_top {x : I × J} (hx : x < ⊤) (h : ¬ x.fst < ⊤) :
    x.snd < ⊤ :=
  ((Prod.lt_iff.mp hx).resolve_left fun h' => h h'.left).right

end Prod

namespace SymplecticGeometry

variable {C : Type u} [Category.{v} C]

section Latching

variable {I : Type*} [Preorder I] [OrderTop I]

/-- The restriction of a diagram over `I` to the elements strictly below `⊤`. -/
@[simps]
abbrev latchingDiagram (F : I ⥤ C) : {i : I // i < ⊤} ⥤ C where
  obj i := F.obj i.val
  map f := F.map (homOfLE (leOfHom f))
  map_comp _ _ := by rw [← F.map_comp]; rfl

/-- The cocone over `latchingDiagram F` with vertex `F.obj ⊤`, by the maps
`F.obj i ⟶ F.obj ⊤`. -/
@[expose, simps]
def latchingCocone (F : I ⥤ C) : Cocone (latchingDiagram F) where
  pt := F.obj ⊤
  ι :=
    { app _ := F.map (homOfLE le_top)
      naturality _ _ _ := (F.map_comp _ _).symm.trans (Category.comp_id _).symm }

/-- The latching object of `F` at `⊤`: the colimit of `F` over the elements strictly below
`⊤`. -/
noncomputable abbrev latchingObj (F : I ⥤ C) [HasColimit (latchingDiagram F)] : C :=
  colimit (latchingDiagram F)

/-- The latching map `latchingObj F ⟶ F.obj ⊤`, induced by the maps `F.obj i ⟶ F.obj ⊤`. -/
noncomputable def latchingMap (F : I ⥤ C) [HasColimit (latchingDiagram F)] :
    latchingObj F ⟶ F.obj ⊤ :=
  colimit.desc _ (latchingCocone F)

@[reassoc (attr := simp)]
theorem ι_latchingMap (F : I ⥤ C) [HasColimit (latchingDiagram F)] (i : {i : I // i < ⊤}) :
    colimit.ι (latchingDiagram F) i ≫ latchingMap F = F.map (homOfLE le_top) :=
  colimit.ι_desc _ _

/-- The colimit injections of `latchingDiagram F` are compatible with the maps
`F.obj i ⟶ F.obj i'`. -/
@[reassoc (attr := simp)]
theorem map_comp_ι_latchingDiagram (F : I ⥤ C) [HasColimit (latchingDiagram F)] {i i' : I}
    (h : i ≤ i') (hi' : i' < ⊤) :
    F.map (homOfLE h) ≫ colimit.ι (latchingDiagram F) ⟨i', hi'⟩ =
      colimit.ι (latchingDiagram F) ⟨i, h.trans_lt hi'⟩ :=
  colimit.w (latchingDiagram F)
    (homOfLE (show (⟨i, h.trans_lt hi'⟩ : {i : I // i < ⊤}) ≤ ⟨i', hi'⟩ from h))

end Latching

section ExternalTensor

variable [MonoidalCategory C] {I J : Type*} [Preorder I] [OrderTop I] [Preorder J] [OrderTop J]

/-- The external tensor product `(i, j) ↦ F.obj i ⊗ G.obj j`, restricted to the pairs strictly
below `⊤ = (⊤, ⊤)`. -/
@[simps]
abbrev externalTensorLatchingDiagram (F : I ⥤ C) (G : J ⥤ C) :
    {x : I × J // x < ⊤} ⥤ C where
  obj x := F.obj x.val.fst ⊗ G.obj x.val.snd
  map f := F.map (homOfLE (Prod.le_def.mp (leOfHom f)).left) ⊗ₘ
    G.map (homOfLE (Prod.le_def.mp (leOfHom f)).right)
  map_comp _ _ := by simp [← Functor.map_comp]

/-- The cocone over `externalTensorLatchingDiagram F G` with vertex `F.obj ⊤ ⊗ G.obj ⊤`. -/
@[expose, simps]
def externalTensorLatchingCocone (F : I ⥤ C) (G : J ⥤ C) :
    Cocone (externalTensorLatchingDiagram F G) where
  pt := F.obj ⊤ ⊗ G.obj ⊤
  ι :=
    { app _ := F.map (homOfLE le_top) ⊗ₘ G.map (homOfLE le_top)
      naturality _ _ _ := (tensorHom_comp_tensorHom _ _ _ _).trans <|
        ((congrArg₂ (· ⊗ₘ ·) (F.map_comp _ _) (G.map_comp _ _)).symm.trans
          (Category.comp_id _).symm) }

/-- The compatibility of a cocone over `externalTensorLatchingDiagram F G` with the maps of the
diagram. -/
theorem map_tensorHom_map_comp_ι_externalTensorLatchingDiagram {F : I ⥤ C} {G : J ⥤ C}
    (c : Cocone (externalTensorLatchingDiagram F G)) {i i' : I} {j j' : J} (hi : i ≤ i')
    (hj : j ≤ j') (h' : (i', j') < ⊤) :
    (F.map (homOfLE hi) ⊗ₘ G.map (homOfLE hj)) ≫ c.ι.app ⟨(i', j'), h'⟩ =
      c.ι.app ⟨(i, j), (Prod.mk_le_mk.mpr ⟨hi, hj⟩).trans_lt h'⟩ :=
  c.w (homOfLE (show (⟨(i, j), (Prod.mk_le_mk.mpr ⟨hi, hj⟩).trans_lt h'⟩ :
    {x : I × J // x < ⊤}) ≤ ⟨(i', j'), h'⟩ from Prod.mk_le_mk.mpr ⟨hi, hj⟩))

variable (F : I ⥤ C) (G : J ⥤ C) [HasColimit (latchingDiagram F)]
  [HasColimit (latchingDiagram G)] [HasPushouts C]

/-- The maps from the objects of `externalTensorLatchingDiagram F G` to the pushout of
`F.obj ⊤ ⊗ latchingObj G` and `latchingObj F ⊗ G.obj ⊤` over `latchingObj F ⊗ latchingObj G`:
through the second when `i < ⊤`, and through the first otherwise. -/
noncomputable def externalTensorLatchingPushoutι (x : {x : I × J // x < ⊤}) :
    F.obj x.val.fst ⊗ G.obj x.val.snd ⟶
      pushout (latchingMap F ▷ latchingObj G) (latchingObj F ◁ latchingMap G) :=
  open Classical in
  if h : x.val.fst < ⊤ then
    (colimit.ι (latchingDiagram F) ⟨x.val.fst, h⟩ ⊗ₘ G.map (homOfLE le_top)) ≫ pushout.inr _ _
  else
    (F.map (homOfLE le_top) ⊗ₘ colimit.ι (latchingDiagram G)
      ⟨x.val.snd, Prod.snd_lt_top_of_not_fst_lt_top x.property h⟩) ≫ pushout.inl _ _

theorem externalTensorLatchingPushoutι_of_fst {x : {x : I × J // x < ⊤}} (h : x.val.fst < ⊤) :
    externalTensorLatchingPushoutι F G x =
      (colimit.ι (latchingDiagram F) ⟨x.val.fst, h⟩ ⊗ₘ G.map (homOfLE le_top)) ≫
        pushout.inr _ _ := by
  simp [externalTensorLatchingPushoutι, h]

theorem externalTensorLatchingPushoutι_of_snd {x : {x : I × J // x < ⊤}} (h : x.val.snd < ⊤) :
    externalTensorLatchingPushoutι F G x =
      (F.map (homOfLE le_top) ⊗ₘ colimit.ι (latchingDiagram G) ⟨x.val.snd, h⟩) ≫
        pushout.inl _ _ := by
  by_cases h₁ : x.val.fst < ⊤
  · rw [externalTensorLatchingPushoutι_of_fst F G h₁]
    calc _ = ((colimit.ι (latchingDiagram F) ⟨x.val.fst, h₁⟩ ⊗ₘ
          colimit.ι (latchingDiagram G) ⟨x.val.snd, h⟩) ≫ (𝟙 _ ⊗ₘ latchingMap G)) ≫
          pushout.inr _ _ := by
          rw [tensorHom_comp_tensorHom, Category.comp_id, ι_latchingMap]
      _ = ((colimit.ι (latchingDiagram F) ⟨x.val.fst, h₁⟩ ⊗ₘ
          colimit.ι (latchingDiagram G) ⟨x.val.snd, h⟩) ≫ (latchingMap F ⊗ₘ 𝟙 _)) ≫
          pushout.inl _ _ := by
          rw [id_tensorHom, tensorHom_id, Category.assoc, Category.assoc, pushout.condition]
      _ = _ := by rw [tensorHom_comp_tensorHom, Category.comp_id, ι_latchingMap]
  · simp [externalTensorLatchingPushoutι, h₁]

/-- The cocone over `externalTensorLatchingDiagram F G` whose vertex is the pushout of
`F.obj ⊤ ⊗ latchingObj G` and `latchingObj F ⊗ G.obj ⊤` over
`latchingObj F ⊗ latchingObj G`. -/
@[expose, simps]
noncomputable def externalTensorLatchingPushoutCocone :
    Cocone (externalTensorLatchingDiagram F G) where
  pt := pushout (latchingMap F ▷ latchingObj G) (latchingObj F ◁ latchingMap G)
  ι :=
    { app := externalTensorLatchingPushoutι F G
      naturality x y f := by
        have h := Prod.le_def.mp (leOfHom f)
        by_cases hy : y.val.fst < ⊤
        · dsimp
          rw [externalTensorLatchingPushoutι_of_fst F G hy,
            externalTensorLatchingPushoutι_of_fst F G (h.left.trans_lt hy), Category.comp_id,
            tensorHom_comp_tensorHom_assoc, map_comp_ι_latchingDiagram, ← G.map_comp,
            homOfLE_comp]
        · have hy' := Prod.snd_lt_top_of_not_fst_lt_top y.property hy
          dsimp
          rw [externalTensorLatchingPushoutι_of_snd F G hy',
            externalTensorLatchingPushoutι_of_snd F G (h.right.trans_lt hy'), Category.comp_id,
            tensorHom_comp_tensorHom_assoc, map_comp_ι_latchingDiagram, ← F.map_comp,
            homOfLE_comp] }

variable [∀ X, PreservesColimit (latchingDiagram F) (tensorRight X)]
  [∀ X, PreservesColimit (latchingDiagram G) (tensorLeft X)]

variable {F G}

/-- The map `latchingObj F ⊗ G.obj ⊤ ⟶ s.pt` induced by the components of `s` at the
`(i, ⊤)` with `i < ⊤`. -/
private noncomputable def descInr (s : Cocone (externalTensorLatchingDiagram F G)) :
    latchingObj F ⊗ G.obj ⊤ ⟶ s.pt :=
  (isColimitOfPreserves (tensorRight (G.obj ⊤)) (colimit.isColimit (latchingDiagram F))).desc
    { pt := s.pt
      ι :=
        { app i := s.ι.app ⟨(i.val, ⊤), Prod.mk_lt_top_of_fst_lt_top i.property _⟩
          naturality i i' f := by
            simpa using map_tensorHom_map_comp_ι_externalTensorLatchingDiagram s (leOfHom f)
              (le_refl (⊤ : J)) (Prod.mk_lt_top_of_fst_lt_top i'.property _) } }

omit [HasColimit (latchingDiagram G)] [HasPushouts C]
  [∀ X, PreservesColimit (latchingDiagram G) (tensorLeft X)] in
private theorem whiskerRight_comp_descInr (s : Cocone (externalTensorLatchingDiagram F G))
    (i : {i : I // i < ⊤}) :
    colimit.ι (latchingDiagram F) i ▷ G.obj ⊤ ≫ descInr s =
      s.ι.app ⟨(i.val, ⊤), Prod.mk_lt_top_of_fst_lt_top i.property _⟩ :=
  (isColimitOfPreserves (tensorRight (G.obj ⊤)) (colimit.isColimit (latchingDiagram F))).fac _ i

/-- The map `F.obj ⊤ ⊗ latchingObj G ⟶ s.pt` induced by the components of `s` at the
`(⊤, j)` with `j < ⊤`. -/
private noncomputable def descInl (s : Cocone (externalTensorLatchingDiagram F G)) :
    F.obj ⊤ ⊗ latchingObj G ⟶ s.pt :=
  (isColimitOfPreserves (tensorLeft (F.obj ⊤)) (colimit.isColimit (latchingDiagram G))).desc
    { pt := s.pt
      ι :=
        { app j := s.ι.app ⟨(⊤, j.val), Prod.mk_lt_top_of_snd_lt_top _ j.property⟩
          naturality j j' f := by
            simpa using map_tensorHom_map_comp_ι_externalTensorLatchingDiagram s
              (le_refl (⊤ : I)) (leOfHom f) (Prod.mk_lt_top_of_snd_lt_top _ j'.property) } }

omit [HasColimit (latchingDiagram F)] [HasPushouts C]
  [∀ X, PreservesColimit (latchingDiagram F) (tensorRight X)] in
private theorem whiskerLeft_comp_descInl (s : Cocone (externalTensorLatchingDiagram F G))
    (j : {j : J // j < ⊤}) :
    F.obj ⊤ ◁ colimit.ι (latchingDiagram G) j ≫ descInl s =
      s.ι.app ⟨(⊤, j.val), Prod.mk_lt_top_of_snd_lt_top _ j.property⟩ :=
  (isColimitOfPreserves (tensorLeft (F.obj ⊤)) (colimit.isColimit (latchingDiagram G))).fac _ j

omit [HasPushouts C] in
private theorem descInl_condition (s : Cocone (externalTensorLatchingDiagram F G)) :
    latchingMap F ▷ latchingObj G ≫ descInl s =
      latchingObj F ◁ latchingMap G ≫ descInr s := by
  refine colimit.tensor_hom_ext fun i j => ?_
  calc _ = (F.map (homOfLE le_top) ▷ G.obj j.val) ≫
        F.obj ⊤ ◁ colimit.ι (latchingDiagram G) j ≫ descInl s := by
        simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.id_comp, ι_latchingMap]
    _ = (F.obj i.val ◁ G.map (homOfLE le_top)) ≫
        colimit.ι (latchingDiagram F) i ▷ G.obj ⊤ ≫ descInr s := by
        rw [whiskerLeft_comp_descInl, whiskerRight_comp_descInr]
        simpa using (map_tensorHom_map_comp_ι_externalTensorLatchingDiagram s
            (le_top : i.val ≤ ⊤) (le_refl j.val) (Prod.mk_lt_top_of_snd_lt_top _ j.property)).trans
          (map_tensorHom_map_comp_ι_externalTensorLatchingDiagram s (le_refl i.val)
            (le_top : j.val ≤ ⊤) (Prod.mk_lt_top_of_fst_lt_top i.property _)).symm
    _ = _ := by
        simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.id_comp, ι_latchingMap]

private theorem externalTensorLatchingPushoutι_comp_desc
    (s : Cocone (externalTensorLatchingDiagram F G)) (x : {x : I × J // x < ⊤}) :
    externalTensorLatchingPushoutι F G x ≫
        pushout.desc (descInl s) (descInr s) (descInl_condition s) = s.ι.app x := by
  by_cases h : x.val.fst < ⊤
  · rw [externalTensorLatchingPushoutι_of_fst F G h, Category.assoc, pushout.inr_desc,
      tensorHom_def', Category.assoc, whiskerRight_comp_descInr]
    simpa using map_tensorHom_map_comp_ι_externalTensorLatchingDiagram s (le_refl x.val.fst)
      (le_top : x.val.snd ≤ ⊤) (Prod.mk_lt_top_of_fst_lt_top h _)
  · have h' := Prod.snd_lt_top_of_not_fst_lt_top x.property h
    rw [externalTensorLatchingPushoutι_of_snd F G h', Category.assoc, pushout.inl_desc,
      tensorHom_def, Category.assoc, whiskerLeft_comp_descInl]
    simpa using map_tensorHom_map_comp_ι_externalTensorLatchingDiagram s (le_top : x.val.fst ≤ ⊤)
      (le_refl x.val.snd) (Prod.mk_lt_top_of_snd_lt_top _ h')

variable (F G)

/-- The pushout of `F.obj ⊤ ⊗ latchingObj G` and `latchingObj F ⊗ G.obj ⊤` over
`latchingObj F ⊗ latchingObj G` is the colimit of `(i, j) ↦ F.obj i ⊗ G.obj j` over the pairs
strictly below `⊤`. -/
noncomputable def isColimitExternalTensorLatchingPushoutCocone :
    IsColimit (externalTensorLatchingPushoutCocone F G) where
  desc s := pushout.desc (descInl s) (descInr s) (descInl_condition s)
  fac s x := externalTensorLatchingPushoutι_comp_desc s x
  uniq s m hm := by
    refine pushout.hom_ext ?_ ?_
    · refine (isColimitOfPreserves (tensorLeft (F.obj ⊤))
        (colimit.isColimit (latchingDiagram G))).hom_ext fun ⟨j, hj⟩ => ?_
      have := hm ⟨(⊤, j), Prod.mk_lt_top_of_snd_lt_top _ hj⟩
      rw [externalTensorLatchingPushoutCocone_ι_app,
        externalTensorLatchingPushoutι_of_snd F G hj] at this
      rw [show ∀ h : (⊤ : I) ≤ ⊤, homOfLE h = 𝟙 _ from homOfLE_refl, F.map_id,
        id_tensorHom] at this
      exact ((Category.assoc _ _ _).symm.trans this).trans
        ((whiskerLeft_comp_descInl s ⟨j, hj⟩).symm.trans (congrArg (_ ≫ ·)
          (pushout.inl_desc (descInl s) (descInr s) (descInl_condition s)).symm))
    · refine (isColimitOfPreserves (tensorRight (G.obj ⊤))
        (colimit.isColimit (latchingDiagram F))).hom_ext fun ⟨i, hi⟩ => ?_
      have := hm ⟨(i, ⊤), Prod.mk_lt_top_of_fst_lt_top hi _⟩
      rw [externalTensorLatchingPushoutCocone_ι_app,
        externalTensorLatchingPushoutι_of_fst F G hi] at this
      rw [show ∀ h : (⊤ : J) ≤ ⊤, homOfLE h = 𝟙 _ from homOfLE_refl, G.map_id,
        tensorHom_id] at this
      exact ((Category.assoc _ _ _).symm.trans this).trans
        ((whiskerRight_comp_descInr s ⟨i, hi⟩).symm.trans (congrArg (_ ≫ ·)
          (pushout.inr_desc (descInl s) (descInr s) (descInl_condition s)).symm))

instance hasColimit_externalTensorLatchingDiagram :
    HasColimit (externalTensorLatchingDiagram F G) :=
  ⟨⟨⟨_, isColimitExternalTensorLatchingPushoutCocone F G⟩⟩⟩

/-- The latching map of the external tensor product of `F` and `G` at `⊤ = (⊤, ⊤)`: the map
from the colimit of `(i, j) ↦ F.obj i ⊗ G.obj j` over the pairs strictly below `⊤` to
`F.obj ⊤ ⊗ G.obj ⊤`. -/
noncomputable def externalTensorLatchingMap :
    colimit (externalTensorLatchingDiagram F G) ⟶ F.obj ⊤ ⊗ G.obj ⊤ :=
  colimit.desc _ (externalTensorLatchingCocone F G)

@[reassoc (attr := simp)]
theorem ι_externalTensorLatchingMap (x : {x : I × J // x < ⊤}) :
    colimit.ι (externalTensorLatchingDiagram F G) x ≫ externalTensorLatchingMap F G =
      F.map (homOfLE le_top) ⊗ₘ G.map (homOfLE le_top) :=
  colimit.ι_desc _ _

omit [∀ X, PreservesColimit (latchingDiagram F) (tensorRight X)]
  [∀ X, PreservesColimit (latchingDiagram G) (tensorLeft X)] in
private theorem externalTensorLatchingPushoutι_comp_ι (x : {x : I × J // x < ⊤}) :
    externalTensorLatchingPushoutι F G x ≫
        (Arrow.mk (latchingMap F) □ Arrow.mk (latchingMap G)).hom =
      F.map (homOfLE le_top) ⊗ₘ G.map (homOfLE le_top) := by
  by_cases h : x.val.fst < ⊤
  · rw [externalTensorLatchingPushoutι_of_fst F G h]
    have e : (colimit.ι (latchingDiagram F) ⟨x.val.fst, h⟩ ⊗ₘ
        G.map (homOfLE (le_top (a := x.val.snd)))) ≫ latchingMap F ▷ G.obj ⊤ =
          F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ
            G.map (homOfLE (le_top (a := x.val.snd))) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, ι_latchingMap, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (latchingMap F)
        (latchingMap G)).inr_ι).trans e)
  · rw [externalTensorLatchingPushoutι_of_snd F G (Prod.snd_lt_top_of_not_fst_lt_top x.property h)]
    have e : (F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ colimit.ι (latchingDiagram G)
        ⟨x.val.snd, Prod.snd_lt_top_of_not_fst_lt_top x.property h⟩) ≫ F.obj ⊤ ◁ latchingMap G =
          F.map (homOfLE (le_top (a := x.val.fst))) ⊗ₘ
            G.map (homOfLE (le_top (a := x.val.snd))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, ι_latchingMap, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) (latchingMap F)
        (latchingMap G)).inl_ι).trans e)

/-- The latching map of the external tensor product of `F` and `G` at `(⊤, ⊤)` is isomorphic,
as an arrow, to the pushout-product of the latching maps of `F` and `G`, by an isomorphism that
is the identity of `F.obj ⊤ ⊗ G.obj ⊤` on the targets (`externalTensorLatchingMapIso_hom_right`).
This is the standard description of latching maps of external products as Leibniz products
(see Riehl–Verity), in the case of preorders with a greatest element and at that element only. -/
noncomputable def externalTensorLatchingMapIso :
    Arrow.mk (externalTensorLatchingMap F G) ≅
      (Arrow.mk (latchingMap F) □ Arrow.mk (latchingMap G)) :=
  Arrow.isoMk ((colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitExternalTensorLatchingPushoutCocone F G)) (Iso.refl _) <| by
    refine colimit.hom_ext fun x => (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
        (isColimitExternalTensorLatchingPushoutCocone F G) x)).trans <|
      (externalTensorLatchingPushoutι_comp_ι F G x).trans <|
      ((ι_externalTensorLatchingMap F G x).symm.trans (Category.comp_id _).symm).trans
        (Category.assoc _ _ _)

@[simp]
theorem externalTensorLatchingMapIso_hom_right :
    (externalTensorLatchingMapIso F G).hom.right = 𝟙 _ :=
  (rfl)

@[simp]
theorem externalTensorLatchingMapIso_inv_right :
    (externalTensorLatchingMapIso F G).inv.right = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
theorem ι_externalTensorLatchingMapIso_hom_left (x : {x : I × J // x < ⊤}) :
    colimit.ι (externalTensorLatchingDiagram F G) x ≫
        (externalTensorLatchingMapIso F G).hom.left = externalTensorLatchingPushoutι F G x :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    (isColimitExternalTensorLatchingPushoutCocone F G) x

end ExternalTensor

end SymplecticGeometry

end
