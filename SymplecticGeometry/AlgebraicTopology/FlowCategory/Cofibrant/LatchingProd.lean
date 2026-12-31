/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Cofibrant.Latching
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Stratum.TotalObjProd
public import SymplecticGeometry.CategoryTheory.Monoidal.Latching
import SymplecticGeometry.Algebra.Homology.Monoidal.Closed
import TauCeti.Algebra.Homology.Monoidal.Braiding

/-!
# The latching map of a flow module at a product of strata

For a flow module `W` in a monoidal category `C`, a product map `h : t.IsProd t₁ t₂` and strata
`s₁` of `W` at `t₁` and `s₂` of `W` at `t₂`, the latching map of `W` at the product stratum
`Stratum.prod h s₁ s₂` is the pushout-product of the latching maps of `W` at `s₁` and at `s₂`
[Pardon2016, §7.4], whenever tensoring on either side preserves the colimits that define the
latching objects at `s₁` and `s₂`. The pushout-product is Mathlib's
`CategoryTheory.MonoidalCategory.Arrow.pushoutProduct`, an instance of the Leibniz construction
of [RiehlVerity2014].

The strata of `W` below `Stratum.prod h s₁ s₂` are the products of those below `s₁` and below
`s₂` (`FlowModule.Iic_prod_inter_strata`), and the product of strata reflects the order
(`Stratum.prod_le_prod_iff`), so it identifies the poset of pairs with the strata below the
product (`FlowModule.iicProdEmbedding`). Along it, `FlowModule.totalObjProdIso` and
`FlowModule.stratumMap_prod_le_prod` identify the diagram of `W` below the product with the
external product of the diagrams below `s₁` and `s₂` (`FlowModule.iicDiagramProdIso`). The
result then follows from `CategoryTheory.Functor.latchingMapArrowIso` and
`CategoryTheory.Functor.externalProductLatchingMapIso`.

## Main definitions and results

* `FlowModule.iicProdEmbedding h s₁ s₂`: the product of strata, from pairs of strata of `W` below
  `s₁` and `s₂` to the strata of `W` below their product; every stratum of `W` below the product
  is in its range (`FlowModule.exists_iicProdEmbedding_eq`).
* `FlowModule.iicDiagramProdIso W empty h s₁ s₂`: the external product of
  `W.iicDiagram empty s₁` and `W.iicDiagram empty s₂` is the restriction of the diagram below the
  product along `FlowModule.iicProdEmbedding`, by `FlowModule.totalObjProdIso`.
* `FlowModule.hasColimit_latchingDiagram_iicDiagram_strataProdMk W empty h s₁ s₂`: the latching
  object of `W` at the product stratum exists when those at `s₁` and `s₂` do and tensoring
  preserves the colimits that define them.
* `FlowModule.stratumLatchingMapProdIso W empty h s₁ s₂`: the latching map of `W` at the product
  stratum is isomorphic, as an arrow, to the pushout-product of the latching maps at `s₁` and
  `s₂`, by `FlowModule.totalObjProdIso` on targets
  (`FlowModule.stratumLatchingMapProdIso_hom_right`).

The `example` at the end checks that the hypotheses hold for flow modules of cochain complexes of
modules over a commutative ring, through the closed monoidal structure of
`SymplecticGeometry.Algebra.Homology.Monoidal.Closed`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
* [E. Riehl, D. Verity, *The theory and practice of Reedy categories*, Theory Appl. Categ. 29
  (2014), 256–301][RiehlVerity2014]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace SymplecticGeometry

namespace FlowModule

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} {C : Type*} [Category C]
  [MonoidalCategory C] {W : FlowModule P C} {empty : C → Prop} {t t₁ t₂ : Triple P}

/-- The product of strata along a product map `h`, from pairs of strata of `W` below `s₁` and
below `s₂` to the strata of `W` below `Stratum.prod h s₁ s₂`, as an order embedding: the product
of strata reflects the order (`Stratum.prod_le_prod_iff`). -/
-- Exposed, so that the objects of the restriction of `FlowModule.iicDiagram` along it are the
-- objects `W.totalObj (Stratum.prod h s₁ s₂)` in the statement of `iicDiagramProdIso`.
@[expose]
def iicProdEmbedding (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁) (s₂ : W.strata empty t₂) :
    PosetProd (Set.Iic s₁) (Set.Iic s₂) ↪o Set.Iic (strataProdMk h s₁ s₂) :=
  OrderEmbedding.ofMapLEIff
    (fun x ↦ ⟨strataProdMk h x.fst.val x.snd.val,
      Stratum.prod_le_prod h x.fst.prop x.snd.prop⟩)
    fun x y ↦ (Stratum.prod_le_prod_iff h).trans (PosetProd.le_def (x := x) (y := y)).symm

@[simp]
lemma coe_coe_iicProdEmbedding_apply (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) (x : PosetProd (Set.Iic s₁) (Set.Iic s₂)) :
    ((iicProdEmbedding h s₁ s₂ x : W.strata empty t) : Stratum t) =
      Stratum.prod h x.fst.val.val x.snd.val.val := by
  unfold iicProdEmbedding
  rfl

lemma iicProdEmbedding_top (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) : iicProdEmbedding h s₁ s₂ ⊤ = ⊤ := by
  unfold iicProdEmbedding
  rfl

/-- Every stratum of `W` below `Stratum.prod h s₁ s₂` is the product of strata of `W` below `s₁`
and below `s₂`, since `FlowModule.iicProdOrderIso` is onto. -/
lemma exists_iicProdEmbedding_eq (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) (r : Set.Iic (strataProdMk h s₁ s₂)) :
    ∃ x, iicProdEmbedding h s₁ s₂ x = r := by
  refine ⟨PosetProd.mk ((iicProdOrderIso h s₁ s₂).symm r).1 ((iicProdOrderIso h s₁ s₂).symm r).2,
    Subtype.ext (Subtype.ext ?_)⟩
  rw [coe_coe_iicProdEmbedding_apply, PosetProd.fst_mk, PosetProd.snd_mk,
    prod_coe_coe_iicProdOrderIso_symm_apply]

/-- If the strata of `W` below `Stratum.prod h s₁ s₂` are finitely many, so are those below `s₁`:
`s₁' ↦ Stratum.prod h s₁' s₂` injects them into the former, through
`FlowModule.iicProdEmbedding`. -/
lemma finite_Iic_left_of_finite_Iic_strataProdMk (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) [Finite (Set.Iic (strataProdMk h s₁ s₂))] :
    Finite (Set.Iic s₁) :=
  Finite.of_injective (fun x ↦ iicProdEmbedding h s₁ s₂ (PosetProd.mk x ⊤))
    fun _ _ hxy ↦ by simpa using congrArg PosetProd.fst ((iicProdEmbedding _ _ _).injective hxy)

/-- If the strata of `W` below `Stratum.prod h s₁ s₂` are finitely many, so are those below `s₂`:
`s₂' ↦ Stratum.prod h s₁ s₂'` injects them into the former, through
`FlowModule.iicProdEmbedding`. -/
lemma finite_Iic_right_of_finite_Iic_strataProdMk (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) [Finite (Set.Iic (strataProdMk h s₁ s₂))] :
    Finite (Set.Iic s₂) :=
  Finite.of_injective (fun y ↦ iicProdEmbedding h s₁ s₂ (PosetProd.mk ⊤ y))
    fun _ _ hxy ↦ by simpa using congrArg PosetProd.snd ((iicProdEmbedding _ _ _).injective hxy)

variable (W empty)

/-- The external product of the diagrams of `W` below `s₁` and below `s₂` is the restriction of
the diagram of `W` below `Stratum.prod h s₁ s₂` along `FlowModule.iicProdEmbedding`: at a pair
`(s₁', s₂')` it is the inverse of `FlowModule.totalObjProdIso h s₁' s₂'`, natural by
`FlowModule.stratumMap_prod_le_prod`. -/
noncomputable def iicDiagramProdIso (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) :
    (W.iicDiagram empty s₁).externalProductDiagram (W.iicDiagram empty s₂) ≅
      (iicProdEmbedding h s₁ s₂).monotone.functor ⋙ W.iicDiagram empty (strataProdMk h s₁ s₂) :=
  NatIso.ofComponents (fun x ↦ (W.totalObjProdIso h x.fst.val.val x.snd.val.val).symm)
    fun {x y} f ↦ by
      have hf := PosetProd.le_def.mp (leOfHom f)
      exact ((Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2
        (W.stratumMap_prod_le_prod h hf.1 hf.2)).trans (Category.assoc _ _ _))).symm

@[simp]
lemma iicDiagramProdIso_hom_app (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) (x : PosetProd (Set.Iic s₁) (Set.Iic s₂)) :
    (W.iicDiagramProdIso empty h s₁ s₂).hom.app x =
      (W.totalObjProdIso h x.fst.val.val x.snd.val.val).inv :=
  (rfl)

@[simp]
lemma iicDiagramProdIso_inv_app (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁)
    (s₂ : W.strata empty t₂) (x : PosetProd (Set.Iic s₁) (Set.Iic s₂)) :
    (W.iicDiagramProdIso empty h s₁ s₂).inv.app x =
      (W.totalObjProdIso h x.fst.val.val x.snd.val.val).hom :=
  (rfl)

variable [HasPushouts C] (h : t.IsProd t₁ t₂) (s₁ : W.strata empty t₁) (s₂ : W.strata empty t₂)
  [HasColimit ((W.iicDiagram empty s₁).latchingDiagram ⊤)]
  [HasColimit ((W.iicDiagram empty s₂).latchingDiagram ⊤)]
  [∀ X, PreservesColimit ((W.iicDiagram empty s₁).latchingDiagram ⊤) (tensorRight X)]
  [∀ X, PreservesColimit ((W.iicDiagram empty s₂).latchingDiagram ⊤) (tensorLeft X)]

/-- The latching object of a flow module `W` at the product `Stratum.prod h s₁ s₂` of strata of
`W` exists when those at `s₁` and at `s₂` do, tensoring on the right preserves the colimit
defining the one at `s₁`, and tensoring on the left that at `s₂`: along
`FlowModule.iicDiagramProdIso`, its diagram is that of the external product of the diagrams below
`s₁` and `s₂`, which has a colimit by
`CategoryTheory.Functor.hasColimit_latchingDiagram_externalProductDiagram`. -/
lemma hasColimit_latchingDiagram_iicDiagram_strataProdMk :
    HasColimit ((W.iicDiagram empty (strataProdMk h s₁ s₂)).latchingDiagram ⊤) :=
  Functor.hasColimit_latchingDiagram_of_iso (iicProdEmbedding h s₁ s₂)
    (iicProdEmbedding_top h s₁ s₂) (fun r _ ↦ exists_iicProdEmbedding_eq h s₁ s₂ r)
    (W.iicDiagramProdIso empty h s₁ s₂)

/-- The latching map of a flow module `W` at the product `Stratum.prod h s₁ s₂` of strata of `W`
is isomorphic, as an arrow, to the pushout-product of the latching maps of `W` at `s₁` and at
`s₂` [Pardon2016, §7.4], when tensoring on the right preserves the colimit defining the latching
object at `s₁`, and tensoring on the left that at `s₂`; the latching object at the product
then exists by `FlowModule.hasColimit_latchingDiagram_iicDiagram_strataProdMk`. On targets the
isomorphism is `FlowModule.totalObjProdIso h s₁ s₂`
(`FlowModule.stratumLatchingMapProdIso_hom_right`). -/
noncomputable def stratumLatchingMapProdIso :
    haveI := W.hasColimit_latchingDiagram_iicDiagram_strataProdMk empty h s₁ s₂
    Arrow.mk (W.stratumLatchingMap empty (strataProdMk h s₁ s₂)) ≅
      (Arrow.mk (W.stratumLatchingMap empty s₁) □ Arrow.mk (W.stratumLatchingMap empty s₂)) :=
  haveI := W.hasColimit_latchingDiagram_iicDiagram_strataProdMk empty h s₁ s₂
  (Functor.latchingMapArrowIso (iicProdEmbedding h s₁ s₂) (iicProdEmbedding_top h s₁ s₂)
      (fun r _ ↦ exists_iicProdEmbedding_eq h s₁ s₂ r) (W.iicDiagramProdIso empty h s₁ s₂)).symm ≪≫
    Functor.externalProductLatchingMapIso _ _

@[simp]
lemma stratumLatchingMapProdIso_hom_right :
    (W.stratumLatchingMapProdIso empty h s₁ s₂).hom.right =
      (W.totalObjProdIso h s₁.val s₂.val).hom := by
  have := W.hasColimit_latchingDiagram_iicDiagram_strataProdMk empty h s₁ s₂
  rw [stratumLatchingMapProdIso, Iso.trans_hom, Iso.symm_hom, Arrow.comp_right,
    Functor.latchingMapArrowIso_inv_right, Functor.externalProductLatchingMapIso_hom_right]
  exact (Category.comp_id _).trans
    ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))

@[simp]
lemma stratumLatchingMapProdIso_inv_right :
    (W.stratumLatchingMapProdIso empty h s₁ s₂).inv.right =
      (W.totalObjProdIso h s₁.val s₂.val).inv := by
  have := W.hasColimit_latchingDiagram_iicDiagram_strataProdMk empty h s₁ s₂
  rw [stratumLatchingMapProdIso, Iso.trans_inv, Iso.symm_inv, Arrow.comp_right,
    Functor.latchingMapArrowIso_hom_right, Functor.externalProductLatchingMapIso_inv_right]
  exact (Category.id_comp _).trans
    ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _))

end FlowModule

/- For flow modules of cochain complexes of modules over a commutative ring, the latching objects
exist and tensoring with a fixed complex on either side preserves colimits
(`SymplecticGeometry.Algebra.Homology.Monoidal.Closed`), so the isomorphism applies with no
further hypothesis. -/
example {Z : SemiSSet.{u}} {P : Generators.{v, u} Z} (R : Type v) [CommRing R]
    (W : FlowModule P (CochainComplex (ModuleCat.{v} R) ℤ))
    (empty : CochainComplex (ModuleCat.{v} R) ℤ → Prop) {t t₁ t₂ : Triple P} (h : t.IsProd t₁ t₂)
    (s₁ : W.strata empty t₁) (s₂ : W.strata empty t₂) :
    Nonempty (Arrow.mk (W.stratumLatchingMap empty (FlowModule.strataProdMk h s₁ s₂)) ≅
      (Arrow.mk (W.stratumLatchingMap empty s₁) □ Arrow.mk (W.stratumLatchingMap empty s₂))) :=
  ⟨W.stratumLatchingMapProdIso empty h s₁ s₂⟩

end SymplecticGeometry

end
