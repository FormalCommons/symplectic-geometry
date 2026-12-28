/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.RightComm

/-!
# The product with a circle MF-set on the right is linear for the action of MF-sets

MF-sets act on circle MF-sets on the right by `SymplecticGeometry.CircleMFSet.prodMFSet`
(`SymplecticGeometry.CircleMFSet.instMonoidalRightAction`). For a circle MF-set `Y'`, the functor
`SymplecticGeometry.CircleMFSet.prodRight Y'` sends `Y` to `Y.prod Y'` and `f` to
`prodMap f (𝟙 Y')`. The mixed associator
`SymplecticGeometry.CircleMFSet.prodMFSetRightComm Y M Y' : (Y.prodMFSet M).prod Y' ≅
(Y.prod Y').prodMFSet M` makes it a right-linear functor for this action, in the sense of
Mathlib's `CategoryTheory.Functor.RightLinear`
(`SymplecticGeometry.CircleMFSet.instRightLinearProdRight`): its morphism `hom` is the oplax
structure map `δᵣ` and its inverse is the lax one `μᵣ`, so that Mathlib's API for linear functors
applies to it.

The axioms are those of the mixed associator:

* naturality in `Y` and in `M` is its naturality
  `SymplecticGeometry.CircleMFSet.prodMap_prodMFSetMap_comp_prodMFSetRightComm_hom`, with an
  identity on the other factors;
* associativity is its pentagon with the associator of products with MF-sets,
  `SymplecticGeometry.CircleMFSet.prodMFSetRightComm_prodMFSetAssoc_pentagon`, rearranged with the
  inverse of the associator, which is Mathlib's associativity isomorphism of the action
  (`SymplecticGeometry.CircleMFSet.prodMFSetRightComm_hom_comp_prodMFSetAssoc_inv`, and its
  inverse `SymplecticGeometry.CircleMFSet.prodMFSetRightComm_inv_comp_prodMap_prodMFSetAssoc_inv`);
* unitality is the compatibility of the mixed associator with the right unitor
  `SymplecticGeometry.CircleMFSet.prodMFSetPoint`
  (`SymplecticGeometry.CircleMFSet.prodMFSetRightComm_hom_comp_prodMFSetPoint_hom`): for the
  one-point MF-set, the mixed associator followed by the right unitor of `Y.prod Y'` is the
  product of the right unitor of `Y` with `Y'`. On spaces both ways are the identity; on the
  MF-sets of bases (`SymplecticGeometry.CircleMFSet.prodBaseRightComm_hom_comp_prodPoint_hom`)
  both send a point `(((n, m), n'), u)` of a cell to `((n, n'), u)`, and are compared on points
  as in the proof of `SymplecticGeometry.CircleMFSet.prodBaseRightComm_prodAssoc_pentagon`.

These are coherences of the products of an $S^1$-MF-set with an MF-set and with another
$S^1$-MF-set, for the products of Pardon [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodRight`: the product with a circle MF-set on the right, as a
  functor.
* `SymplecticGeometry.CircleMFSet.instRightLinearProdRight`: it is right-linear for the action of
  MF-sets, with the mixed associator as structure map. The simp lemmas
  `SymplecticGeometry.CircleMFSet.prodRight_δᵣ` and `SymplecticGeometry.CircleMFSet.prodRight_μᵣ`
  rewrite its structure maps `δᵣ` and `μᵣ` to `prodMFSetRightComm Y M Y'` and its inverse.

## Main results

* `SymplecticGeometry.CircleMFSet.prodMFSetRightComm_hom_comp_prodMFSetPoint_hom`: the
  compatibility of the mixed associator with the right unitor.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace CircleMFSet

universe v v'

section Unit

variable (Y : CircleMFSet.{v}) (Y' : CircleMFSet.{v'})

/-- On the MF-sets of bases, the mixed associator of `Y`, the one-point MF-set and `Y'`, followed
by the right unitor of `Y.prodBase Y'`, is the product of the right unitor of `Y` with `Y'`. -/
@[reassoc]
theorem prodBaseRightComm_hom_comp_prodPoint_hom :
    (prodBaseRightComm Y MFSet.point Y').hom ≫ (MFSet.prodPoint (Y.prodBase Y')).hom =
      prodBaseMap (prodMFSetPoint Y).hom (𝟙 Y') := by
  -- The morphism `(prodMFSetPoint Y).hom` is not exposed: it is replaced by a morphism with its
  -- morphism of bases and its shifts, which are then substituted.
  suffices ∀ f : Y.prodMFSet MFSet.point ⟶ Y, Hom.base f = (MFSet.prodPoint Y.base).hom →
      (∀ p n, Hom.shift f p n = 0) →
      (prodBaseRightComm Y MFSet.point Y').hom ≫ (MFSet.prodPoint (Y.prodBase Y')).hom =
        prodBaseMap f (𝟙 Y') from
    this _ (prodMFSetPoint_hom_base Y) (prodMFSetPoint_hom_shift_apply Y)
  rintro ⟨φ, hφ, b, h, hh, hm⟩ rfl hs
  obtain rfl : h = 0 := funext₂ hs
  refine MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  refine (MFSet.comp_iso_apply (prodBaseRightComm Y MFSet.point Y').hom
    (MFSet.prodPoint (Y.prodBase Y')).hom p x).trans ?_
  refine Eq.trans ?_ (prodBaseMap_iso_apply ⟨φ, hφ, _, 0, hh, hm⟩ (𝟙 Y') p x).symm
  simp only [MFSet.prodPoint_hom_iso, prodBaseRightComm_hom_iso_apply, id_shift_apply,
    Pi.zero_apply, sub_zero, zero_add]
  -- Both sides are `((x.1.1.1, x.1.2), x.2)`: `PLCell.prodSimplexZero` is the first projection
  -- and the morphism of bases of `𝟙 Y'` is the identity (`id_base`). The cells are those of the
  -- goal only up to definitional equality, so these are stated as terms.
  have hid : (Hom.base (𝟙 Y')).iso p.2 x.1.2 = x.1.2 := MFSet.id_iso_apply Y'.base p.2 x.1.2
  refine (congrFun (PLCell.coe_prodSimplexZero _) _).trans ?_
  rw [hid]
  exact congrArg (fun a => ((a, x.1.2), x.2)) (congrFun (PLCell.coe_prodSimplexZero _) x.1.1).symm

/-- The mixed associator of `Y`, the one-point MF-set and `Y'`, followed by the right unitor of
`Y.prod Y'`, is the product of the right unitor of `Y` with `Y'`. -/
@[reassoc]
theorem prodMFSetRightComm_hom_comp_prodMFSetPoint_hom :
    (prodMFSetRightComm Y MFSet.point Y').hom ≫ (prodMFSetPoint (Y.prod Y')).hom =
      prodMap (prodMFSetPoint Y).hom (𝟙 Y') :=
  hom_ext
    -- On spaces, both ways are the identity of `Y.space × Y'.space` by definition.
    (by
      simp only [comp_spaceMap, prodMFSetRightComm_hom_spaceMap, prodMFSetPoint_hom_spaceMap,
        prodMap_spaceMap, id_spaceMap]
      rfl)
    (by
      simp only [comp_base, prodMap_base, prodMFSetRightComm_hom_base, prodMFSetPoint_hom_base]
      exact prodBaseRightComm_hom_comp_prodPoint_hom Y Y')

end Unit

/-! ### The product with a circle MF-set on the right, as a functor -/

/-- The **product with a circle MF-set `Y'` on the right**, as a functor: it sends a circle
MF-set `Y` to `Y.prod Y'` and a morphism `f` to `prodMap f (𝟙 Y')`.

The body is exposed, and `implicit_reducible`, so that `(prodRight Y').obj Y` is `Y.prod Y'` in
the types of the structure maps of `instRightLinearProdRight`. -/
@[expose, implicit_reducible]
def prodRight (Y' : CircleMFSet.{v'}) : CircleMFSet.{v} ⥤ CircleMFSet.{max v v'} where
  obj Y := Y.prod Y'
  map f := prodMap f (𝟙 Y')
  map_id Y := prodMap_id Y Y'
  map_comp f g := by rw [← prodMap_comp, Category.comp_id]

@[simp]
theorem prodRight_obj (Y' : CircleMFSet.{v'}) (Y : CircleMFSet.{v}) :
    (prodRight Y').obj Y = Y.prod Y' :=
  (rfl)

@[simp]
theorem prodRight_map (Y' : CircleMFSet.{v'}) {Y Z : CircleMFSet.{v}} (f : Y ⟶ Z) :
    (prodRight Y').map f = prodMap f (𝟙 Y') :=
  (rfl)

/-! ### Right-linearity -/

section Assoc

variable (Y : CircleMFSet.{v}) (M M' : MFSet.{0}) (Y' : CircleMFSet.{v'})

/-- The pentagon `prodMFSetRightComm_prodMFSetAssoc_pentagon` of the mixed associator, with the
inverse of the associator of `Y.prod Y'` on the left side and that of `Y` on the right side. -/
@[reassoc]
theorem prodMFSetRightComm_hom_comp_prodMFSetAssoc_inv :
    (prodMFSetRightComm Y (M.prod M') Y').hom ≫ (prodMFSetAssoc (Y.prod Y') M M').inv =
      prodMap (prodMFSetAssoc Y M M').inv (𝟙 Y') ≫
        (prodMFSetRightComm (Y.prodMFSet M) M' Y').hom ≫
          prodMFSetMap (prodMFSetRightComm Y M Y').hom (𝟙 M') := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc,
    prodMFSetRightComm_prodMFSetAssoc_pentagon, ← Category.assoc, ← prodMap_comp,
    Iso.inv_hom_id, Category.id_comp, prodMap_id, Category.id_comp]

/-- The pentagon `prodMFSetRightComm_prodMFSetAssoc_pentagon` of the mixed associator, for the
inverses of the mixed associators, with the inverses of the associators. -/
@[reassoc]
theorem prodMFSetRightComm_inv_comp_prodMap_prodMFSetAssoc_inv :
    (prodMFSetRightComm Y (M.prod M') Y').inv ≫ prodMap (prodMFSetAssoc Y M M').inv (𝟙 Y') =
      (prodMFSetAssoc (Y.prod Y') M M').inv ≫
        prodMFSetMap (prodMFSetRightComm Y M Y').inv (𝟙 M') ≫
          (prodMFSetRightComm (Y.prodMFSet M) M' Y').inv := by
  have h : prodMFSetMap (prodMFSetRightComm Y M Y').hom (𝟙 M') ≫
      prodMFSetMap (prodMFSetRightComm Y M Y').inv (𝟙 M') = 𝟙 _ := by
    rw [← prodMFSetMap_comp, Iso.hom_inv_id, Category.comp_id, prodMFSetMap_id]
  rw [Iso.inv_comp_eq, ← Category.assoc, prodMFSetRightComm_hom_comp_prodMFSetAssoc_inv]
  simp only [Category.assoc, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

end Assoc

open MonoidalCategory MonoidalRightAction

variable (Y' : CircleMFSet.{v'})

-- In the axioms below, Mathlib's notation for the actions (`⊙ᵣ`, `⊴ᵣ`, `⊵ᵣ`, `αᵣ`, `ρᵣ`) and
-- `prodRight` unfold by definition to `prodMFSet`, `prodMFSetMap`, the inverse of
-- `prodMFSetAssoc`, `prodMFSetPoint` and `prod`, `prodMap` (`actionObj_eq`, `actionHom_eq`, ...,
-- `prodRight_obj`, `prodRight_map`). Those lemmas cannot rewrite the goals, whose compositions
-- depend on the objects, so the axioms are closed by lemmas stated with the unfolded terms.
/-- The **product with a circle MF-set `Y'` on the right is right-linear** for the action of
MF-sets on circle MF-sets by `prodMFSet`: the oplax structure map `δᵣ Y M` is the mixed associator
`(prodMFSetRightComm Y M Y').hom : (Y.prodMFSet M).prod Y' ⟶ (Y.prod Y').prodMFSet M`, and the lax
structure map `μᵣ Y M` is its inverse. -/
instance instRightLinearProdRight : (prodRight.{v} Y').RightLinear MFSet.{0} where
  μᵣ Y M := (prodMFSetRightComm Y M Y').inv
  δᵣ Y M := (prodMFSetRightComm Y M Y').hom
  μᵣ_comp_δᵣ Y M := (prodMFSetRightComm Y M Y').inv_hom_id
  δᵣ_comp_μᵣ Y M := (prodMFSetRightComm Y M Y').hom_inv_id
  δᵣ_naturality_right Y M M' g := by
    have h := prodMap_prodMFSetMap_comp_prodMFSetRightComm_hom (𝟙 Y) g (𝟙 Y')
    rw [prodMap_id] at h
    exact h
  δᵣ_naturality_left f M := prodMap_prodMFSetMap_comp_prodMFSetRightComm_hom f (𝟙 M) (𝟙 Y')
  δᵣ_associativity Y M M' := prodMFSetRightComm_hom_comp_prodMFSetAssoc_inv Y M M' Y'
  δᵣ_unitality_inv Y := by
    have h : (prodMFSetPoint (Y.prod Y')).inv =
        prodMap (prodMFSetPoint Y).inv (𝟙 Y') ≫ (prodMFSetRightComm Y MFSet.point Y').hom := by
      rw [← cancel_mono (prodMFSetPoint (Y.prod Y')).hom, Iso.inv_hom_id, Category.assoc,
        prodMFSetRightComm_hom_comp_prodMFSetPoint_hom, ← prodMap_comp, Iso.inv_hom_id,
        Category.id_comp, prodMap_id]
    exact h
  μᵣ_naturality_right Y M M' g := by
    have h := prodMap_prodMFSetMap_comp_prodMFSetRightComm_hom (𝟙 Y) g (𝟙 Y')
    rw [prodMap_id, ← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
    exact h.symm
  μᵣ_naturality_left f M := by
    have h := prodMap_prodMFSetMap_comp_prodMFSetRightComm_hom f (𝟙 M) (𝟙 Y')
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
    exact h.symm
  μᵣ_associativity Y M M' := prodMFSetRightComm_inv_comp_prodMap_prodMFSetAssoc_inv Y M M' Y'
  μᵣ_unitality Y := by
    rw [Iso.eq_inv_comp]
    exact prodMFSetRightComm_hom_comp_prodMFSetPoint_hom Y Y'

/-- The oplax structure map `δᵣ Y M` of `prodRight Y'` is the mixed associator
`(prodMFSetRightComm Y M Y').hom`. -/
@[simp]
theorem prodRight_δᵣ (Y : CircleMFSet.{v}) (M : MFSet.{0}) :
    Functor.OplaxRightLinear.δᵣ (prodRight Y') (C := MFSet.{0}) Y M =
      (prodMFSetRightComm Y M Y').hom :=
  (rfl)

/-- The lax structure map `μᵣ Y M` of `prodRight Y'` is the inverse
`(prodMFSetRightComm Y M Y').inv` of the mixed associator. -/
@[simp]
theorem prodRight_μᵣ (Y : CircleMFSet.{v}) (M : MFSet.{0}) :
    Functor.LaxRightLinear.μᵣ (prodRight Y') (C := MFSet.{0}) Y M =
      (prodMFSetRightComm Y M Y').inv :=
  (rfl)

end CircleMFSet

end SymplecticGeometry

end
