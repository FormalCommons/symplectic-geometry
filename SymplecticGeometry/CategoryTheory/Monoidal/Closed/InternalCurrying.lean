/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Swap

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Naturality and associativity of internal currying

For objects `x y` of a monoidal category with the needed `Closed` instances, Mathlib's
`CategoryTheory.MonoidalClosed.ihomCurryIso x y z : (ihom (x ⊗ y)).obj z ≅
(ihom y).obj ((ihom x).obj z)` is natural in `z`. This file proves that naturality and assembles
the components into an isomorphism of functors `ihom (x ⊗ y) ≅ ihom x ⋙ ihom y`, which it shows
to be coherent with the associator of `C`. It also proves the naturality in `x`, and the
naturality in `x` and `y` together, along a tensor product of morphisms `f ⊗ g`. In a braided
category, it shows that the two curryings and the braiding give Tau Ceti's exchange of internal
homs `[y, [x, z]] ≅ [x, [y, z]]`, that this exchange is natural in `x` and in `y`, and that it is
compatible with currying a tensor product. It also writes the components of `unitNatIso.hom` as
curries of the left unitor.

## Main results

* `CategoryTheory.MonoidalClosed.unitNatIso_hom_app`: the component of `unitNatIso.hom` is the curry
  of the left unitor.
* `CategoryTheory.MonoidalClosed.ihom_map_comp_ihomCurryIso_hom`: naturality of
  `ihomCurryIso x y z` in `z`.
* `CategoryTheory.MonoidalClosed.ihom_map_comp_ihomCurry`,
  `CategoryTheory.MonoidalClosed.ihom_map_ihom_map_comp_ihomUncurry`: the same naturality for
  `ihomCurry` and `ihomUncurry`, the simp normal forms of the two directions.
* `CategoryTheory.MonoidalClosed.ihomCurryNatIso`: the isomorphism of functors
  `ihom (x ⊗ y) ≅ ihom x ⋙ ihom y` whose components are `ihomCurryIso x y z`.
* `CategoryTheory.MonoidalClosed.preservesColimitsOfShape_ihom_tensor`: through
  `ihomCurryNatIso`, `ihom (x ⊗ y)` preserves the colimits of a shape that `ihom x` and `ihom y`
  preserve.
* `CategoryTheory.MonoidalClosed.ihomCurry_comp_ihom_map_ihomCurry`,
  `CategoryTheory.MonoidalClosed.ihomCurryNatIso_hom_comp_whiskerRight_comp_associator_hom`,
  `CategoryTheory.MonoidalClosed.ihomCurryNatIso_trans_isoWhiskerRight_trans_associator`:
  currying a function of three variables is coherent with the associator, on components, as
  natural transformations and as isomorphisms `ihom ((x ⊗ y) ⊗ z) ≅ ihom x ⋙ ihom y ⋙ ihom z`.
* `CategoryTheory.MonoidalClosed.pre_whiskerRight_app_comp_ihomCurryIso_hom`: naturality of
  `ihomCurryIso x y z` in `x`; and `CategoryTheory.MonoidalClosed.pre_tensorHom_app_comp_ihomCurry`,
  naturality of `ihomCurry x y z` along `f ⊗ g`.
* `CategoryTheory.MonoidalClosed.pre_app_comp_ihomCurry_comp_ihom_map_eq`,
  `CategoryTheory.MonoidalClosed.pre_comp_ihomCurryNatIso_hom_comp_whiskerRight_eq`: for two ways
  of writing an object as a triple tensor product, by morphisms that agree up to the associator,
  precomposition followed by currying twice gives the same map to `ihom x ⋙ ihom y ⋙ ihom z`, on
  components and as natural transformations.
* `CategoryTheory.MonoidalClosed.pre_app_comp_pre_app_comp_ihomCurry_comp_ihom_map_pre_app_eq`:
  precomposition followed by currying is natural in both factors of the tensor product, on
  components.
* `CategoryTheory.MonoidalClosed.ihomUncurry_comp_pre_app_comp_ihomCurry`: in a braided
  category, uncurrying, precomposing with the braiding and currying again is Tau Ceti's exchange
  of internal homs `CategoryTheory.MonoidalClosed.ihomCompIhomIso`.
* `CategoryTheory.MonoidalClosed.ihom_map_pre_app_comp_ihomCompIhomIso_hom_app`,
  `CategoryTheory.MonoidalClosed.pre_app_comp_ihomCompIhomIso_hom_app`: the exchange of internal
  homs is natural in each of its two objects.
* `CategoryTheory.MonoidalClosed.ihom_map_ihomCurry_comp_ihomCompIhomIso_hom_app_comp_ihom_map`:
  in a braided category, exchanging `y` past `x₁ ⊗ x₂` is exchanging it past `x₂` and then,
  inside `C(x₂, -)`, past `x₁`, once `C(x₁ ⊗ x₂, -)` is curried; this is the hexagon identity of
  the braiding, read on internal homs;
  `CategoryTheory.MonoidalClosed.ihomCompIhomIso_hom_app_comp_ihom_map_ihomCurry`, the same for
  exchanging `x₁ ⊗ x₂` past `y`, by the other hexagon identity.
* `CategoryTheory.MonoidalClosed.uncurry_uncurry_ihomCompIhomIso_hom_app`,
  `CategoryTheory.MonoidalClosed.uncurry_uncurry_comp_ihomCompIhomIso_hom_app`: uncurrying twice
  the exchange `ihomCompIhomIso A B`, alone or after a map `f`, braids `B` past `A` and evaluates
  at `B`, then at `A`; after a map `f`, it first whiskers `f` by `B` and `A`.
* `CategoryTheory.MonoidalClosed.ihomCompIhomIso_symm`: in a symmetric category, the exchanges
  `ihomCompIhomIso A B` and `ihomCompIhomIso B A` are inverse to each other.

The proofs of naturality in `z`, in `x` and along `f ⊗ g` uncurry twice, as Tau Ceti's
`CategoryTheory.MonoidalClosed.pre_whiskerLeft_app_comp_ihomCurryIso_hom`, the naturality in
`y`, does.
The coherence with the associator is proved the same way, by uncurrying three times.
The naturality of the exchange of internal homs in `x` and in `y` follows Tau Ceti's
`CategoryTheory.MonoidalClosed.ihomSwapEquiv_comp_pre_app` and
`CategoryTheory.MonoidalClosed.ihomSwapEquiv_comp`, which state it on hom-sets: after uncurrying,
the precomposition passes the braiding by its naturality.
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The component at `X` of `MonoidalClosed.unitNatIso.hom : 𝟭 C ⟶ ihom (𝟙_ C)` is the curry of
the left unitor of `X`; Tau Ceti's `CategoryTheory.MonoidalClosed.unitNatIso_inv_app` gives the
inverse. -/
theorem unitNatIso_hom_app [Closed (𝟙_ C)] (X : C) :
    unitNatIso.hom.app X = curry (λ_ X).hom := by
  simp [unitNatIso, curry_eq]

/-- The internal currying isomorphism `C(x ⊗ y, z) ≅ C(y, C(x, z))` is natural in `z`:
postcomposition with `f : z ⟶ z'` on `C(x ⊗ y, -)` corresponds to postcomposition with `f`
inside both internal homs of `C(y, C(x, -))`. -/
@[reassoc]
theorem ihom_map_comp_ihomCurryIso_hom (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)]
    {z z' : C} (f : z ⟶ z') :
    (ihom (x ⊗ y)).map f ≫ (ihomCurryIso x y z').hom =
      (ihomCurryIso x y z).hom ≫ (ihom y).map ((ihom x).map f) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_ihom_map, uncurry_natural_right,
    uncurry_natural_right, ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
    Category.assoc]

/-- Internal currying `ihomCurry x y z : C(x ⊗ y, z) ⟶ C(y, C(x, z))` is natural in `z`. This is
`ihom_map_comp_ihomCurryIso_hom` in simp normal form. -/
@[reassoc (attr := simp)]
theorem ihom_map_comp_ihomCurry (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)]
    {z z' : C} (f : z ⟶ z') :
    (ihom (x ⊗ y)).map f ≫ ihomCurry x y z' =
      ihomCurry x y z ≫ (ihom y).map ((ihom x).map f) := by
  simpa using ihom_map_comp_ihomCurryIso_hom x y f

/-- The internal currying isomorphism as an isomorphism of functors
`C(x ⊗ y, -) ≅ C(y, C(x, -))`, with components `ihomCurryIso x y z`. -/
def ihomCurryNatIso (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)] :
    ihom (x ⊗ y) ≅ ihom x ⋙ ihom y :=
  NatIso.ofComponents (fun z ↦ ihomCurryIso x y z) fun f ↦ ihom_map_comp_ihomCurryIso_hom x y f

/-- The component of `ihomCurryNatIso x y` at `z` is `ihomCurry x y z`. -/
@[simp]
theorem ihomCurryNatIso_hom_app (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)] (z : C) :
    (ihomCurryNatIso x y).hom.app z = ihomCurry x y z :=
  by simp [ihomCurryNatIso]

/-- The component of the inverse of `ihomCurryNatIso x y` at `z` is `ihomUncurry x y z`. -/
@[simp]
theorem ihomCurryNatIso_inv_app (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)] (z : C) :
    (ihomCurryNatIso x y).inv.app z = ihomUncurry x y z :=
  by simp [ihomCurryNatIso]

/-- The internal currying isomorphism `C(x ⊗ y, z) ≅ C(y, C(x, z))` is natural in `x`:
precomposition with `f ▷ y` on `C(x' ⊗ y, z)` corresponds to precomposition with `f` in the inner
internal hom of `C(y, C(x', z))`. -/
@[reassoc]
theorem pre_whiskerRight_app_comp_ihomCurryIso_hom {x x' : C} (y z : C) [Closed x] [Closed x']
    [Closed y] [Closed (x ⊗ y)] [Closed (x' ⊗ y)] (f : x ⟶ x') :
    (pre (f ▷ y)).app z ≫ (ihomCurryIso x y z).hom =
      (ihomCurryIso x' y z).hom ≫ (ihom y).map ((pre f).app z) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_natural_right, uncurry_pre_app,
    show (ihomCurryIso x' y z).hom = 𝟙 _ ≫ (ihomCurryIso x' y z).hom from
      (Category.id_comp _).symm,
    uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_id_eq_ev,
    associator_inv_naturality_left_assoc]

/-- Internal currying `ihomCurry x y z : C(x ⊗ y, z) ⟶ C(y, C(x, z))` is natural in `x` and `y`
together: precomposition with `f ⊗ g` on `C(x' ⊗ y', z)` corresponds to precomposition with `f`
inside and with `g` outside on `C(y', C(x', z))`. -/
@[reassoc]
theorem pre_tensorHom_app_comp_ihomCurry {x x' y y' : C} (z : C) [Closed x] [Closed x']
    [Closed y] [Closed y'] [Closed (x ⊗ y)] [Closed (x' ⊗ y')]
    (f : x ⟶ x') (g : y ⟶ y') :
    (pre (f ⊗ₘ g)).app z ≫ ihomCurry x y z =
      ihomCurry x' y' z ≫ (ihom y').map ((pre f).app z) ≫ (pre g).app ((ihom x).obj z) := by
  simp only [← ihomCurryIso_hom]
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre,
    ← Category.assoc (ihomCurryIso x' y' z).hom, uncurry_pre_app,
    uncurry_natural_left, uncurry_natural_right, uncurry_pre_app,
    show (ihomCurryIso x' y' z).hom = 𝟙 _ ≫ (ihomCurryIso x' y' z).hom from
      (Category.id_comp _).symm,
    uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_id_eq_ev, tensorHom_def', comp_whiskerRight,
    Category.assoc, ← associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc]

/-- Internal uncurrying `ihomUncurry x y z : C(y, C(x, z)) ⟶ C(x ⊗ y, z)` is natural in `z`. -/
@[reassoc (attr := simp)]
theorem ihom_map_ihom_map_comp_ihomUncurry (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)]
    {z z' : C} (f : z ⟶ z') :
    (ihom y).map ((ihom x).map f) ≫ ihomUncurry x y z' =
      ihomUncurry x y z ≫ (ihom (x ⊗ y)).map f := by
  simpa using (ihomCurryNatIso x y).inv.naturality f

/-- Internal currying is coherent with the associator, componentwise. As maps
`C((x ⊗ y) ⊗ z, w) ⟶ C(z, C(y, C(x, w)))`, splitting off `z` from `x ⊗ y` and then `y` from `x`
agrees with precomposing by `(α_ x y z).inv`, splitting off `y ⊗ z` from `x` and then `z` from
`y`. -/
@[reassoc]
theorem ihomCurry_comp_ihom_map_ihomCurry (x y z : C) [Closed x] [Closed y] [Closed z]
    [Closed (x ⊗ y)] [Closed (y ⊗ z)] [Closed ((x ⊗ y) ⊗ z)] [Closed (x ⊗ (y ⊗ z))] (w : C) :
    ihomCurry (x ⊗ y) z w ≫ (ihom z).map (ihomCurry x y w) =
      (pre (α_ x y z).inv).app w ≫ ihomCurry x (y ⊗ z) w ≫ ihomCurry y z ((ihom x).obj w) := by
  apply uncurry_injective
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_right, ← ihomCurryIso_hom x y w, uncurry_uncurry_comp_ihomCurryIso_hom,
    ← Category.assoc, ← ihomCurryIso_hom y z, uncurry_uncurry_comp_ihomCurryIso_hom,
    uncurry_natural_left, uncurry_natural_left, ← ihomCurryIso_hom x (y ⊗ z) w,
    uncurry_natural_left, ihomCurryIso_hom, uncurry_uncurry_ihomCurry, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, id_tensor_pre_app_comp_ev]
  simp only [Functor.id_obj, ← Category.assoc]
  congr 1
  monoidal

/-- Internal currying is coherent with the associator, as natural transformations
`ihom ((x ⊗ y) ⊗ z) ⟶ ihom x ⋙ ihom y ⋙ ihom z`: `ihomCurryNatIso (x ⊗ y) z` followed by
`ihomCurryNatIso x y` under `ihom z` agrees with precomposition by `(α_ x y z).inv` followed by
`ihomCurryNatIso x (y ⊗ z)` and `ihomCurryNatIso y z` after `ihom x`. -/
theorem ihomCurryNatIso_hom_comp_whiskerRight_comp_associator_hom (x y z : C) [Closed x]
    [Closed y] [Closed z] [Closed (x ⊗ y)] [Closed (y ⊗ z)] [Closed ((x ⊗ y) ⊗ z)]
    [Closed (x ⊗ (y ⊗ z))] :
    (ihomCurryNatIso (x ⊗ y) z).hom ≫ Functor.whiskerRight (ihomCurryNatIso x y).hom (ihom z) ≫
        (Functor.associator (ihom x) (ihom y) (ihom z)).hom =
      pre (α_ x y z).inv ≫ (ihomCurryNatIso x (y ⊗ z)).hom ≫
        Functor.whiskerLeft (ihom x) (ihomCurryNatIso y z).hom := by
  ext w
  simp [ihomCurry_comp_ihom_map_ihomCurry]

/-- Internal currying is coherent with the associator, as isomorphisms
`ihom ((x ⊗ y) ⊗ z) ≅ ihom x ⋙ ihom y ⋙ ihom z`: `ihomCurryNatIso (x ⊗ y) z` followed by
`ihomCurryNatIso x y` under `ihom z` is the isomorphism `Iso.ihomCongrLeft` of the associator,
with forward map `pre (α_ x y z).inv`, followed by
`ihomCurryNatIso x (y ⊗ z)` and `ihomCurryNatIso y z` after `ihom x`. -/
theorem ihomCurryNatIso_trans_isoWhiskerRight_trans_associator (x y z : C) [Closed x]
    [Closed y] [Closed z] [Closed (x ⊗ y)] [Closed (y ⊗ z)] [Closed ((x ⊗ y) ⊗ z)]
    [Closed (x ⊗ (y ⊗ z))] :
    ihomCurryNatIso (x ⊗ y) z ≪≫ Functor.isoWhiskerRight (ihomCurryNatIso x y) (ihom z) ≪≫
        Functor.associator (ihom x) (ihom y) (ihom z) =
      (α_ x y z).ihomCongrLeft ≪≫ ihomCurryNatIso x (y ⊗ z) ≪≫
        Functor.isoWhiskerLeft (ihom x) (ihomCurryNatIso y z) := by
  ext1
  simpa using ihomCurryNatIso_hom_comp_whiskerRight_comp_associator_hom x y z

/-- Precomposition and currying along two ways of writing an object as a triple tensor product
agree, componentwise. Let `fIK : y ⊗ l ⟶ m`, `κ : x₁ ⊗ x₂ ⟶ y`, `fJK : x₁ ⊗ n ⟶ m` and
`fIJ : x₂ ⊗ l ⟶ n` satisfy `(κ ▷ l) ≫ fIK = (α_ x₁ x₂ l).hom ≫ (x₁ ◁ fIJ) ≫ fJK`. Then, as maps
`C(m, w) ⟶ C(l, C(x₂, C(x₁, w)))`, precomposing with `fIK`, currying off `l`, and precomposing
with `κ` and currying off `x₂` inside agrees with precomposing with `fJK`, currying off `n`, and
precomposing with `fIJ` and currying off `l`. -/
@[reassoc]
theorem pre_app_comp_ihomCurry_comp_ihom_map_eq {x₁ x₂ y l m n : C} [Closed x₁] [Closed x₂]
    [Closed y] [Closed l] [Closed m] [Closed n] [Closed (x₁ ⊗ x₂)] [Closed (y ⊗ l)]
    [Closed (x₁ ⊗ n)] [Closed (x₂ ⊗ l)] [Closed ((x₁ ⊗ x₂) ⊗ l)] [Closed (x₁ ⊗ (x₂ ⊗ l))]
    (fIK : y ⊗ l ⟶ m) (κ : x₁ ⊗ x₂ ⟶ y) (fJK : x₁ ⊗ n ⟶ m) (fIJ : x₂ ⊗ l ⟶ n)
    (h : κ ▷ l ≫ fIK = (α_ x₁ x₂ l).hom ≫ x₁ ◁ fIJ ≫ fJK) (w : C) :
    (pre fIK).app w ≫ ihomCurry y l w ≫ (ihom l).map ((pre κ).app w ≫ ihomCurry x₁ x₂ w) =
      (pre fJK).app w ≫ ihomCurry x₁ n w ≫ (pre fIJ).app ((ihom x₁).obj w) ≫
        ihomCurry x₂ l ((ihom x₁).obj w) := by
  have hl := pre_whiskerRight_app_comp_ihomCurryIso_hom l w κ
  have hr := pre_whiskerLeft_app_comp_ihomCurryIso_hom (A := x₁) w fIJ
  simp only [ihomCurryIso_hom] at hl hr
  rw [Functor.map_comp, ← reassoc_of% hl, ihomCurry_comp_ihom_map_ihomCurry, ← reassoc_of% hr,
    ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
    ← pre_map, ← pre_map, ← pre_map, h, Iso.inv_hom_id_assoc]

/-- Precomposition and currying along two ways of writing an object as a triple tensor product
agree, as natural transformations `ihom m ⟶ ihom x₁ ⋙ ihom x₂ ⋙ ihom l`, under the hypothesis of
`pre_app_comp_ihomCurry_comp_ihom_map_eq`: precomposition with `fIK : y ⊗ l ⟶ m`, currying off
`l`, then precomposition with `κ : x₁ ⊗ x₂ ⟶ y` and currying off `x₂`, whiskered by `ihom l`,
agrees up to the associator of functors with precomposition with `fJK : x₁ ⊗ n ⟶ m`, currying
off `n`, then precomposition with `fIJ : x₂ ⊗ l ⟶ n` and currying off `l`, after `ihom x₁`. -/
theorem pre_comp_ihomCurryNatIso_hom_comp_whiskerRight_eq {x₁ x₂ y l m n : C} [Closed x₁]
    [Closed x₂] [Closed y] [Closed l] [Closed m] [Closed n] [Closed (x₁ ⊗ x₂)] [Closed (y ⊗ l)]
    [Closed (x₁ ⊗ n)] [Closed (x₂ ⊗ l)] [Closed ((x₁ ⊗ x₂) ⊗ l)] [Closed (x₁ ⊗ (x₂ ⊗ l))]
    (fIK : y ⊗ l ⟶ m) (κ : x₁ ⊗ x₂ ⟶ y) (fJK : x₁ ⊗ n ⟶ m) (fIJ : x₂ ⊗ l ⟶ n)
    (h : κ ▷ l ≫ fIK = (α_ x₁ x₂ l).hom ≫ x₁ ◁ fIJ ≫ fJK) :
    pre fIK ≫ (ihomCurryNatIso y l).hom ≫
        Functor.whiskerRight (pre κ ≫ (ihomCurryNatIso x₁ x₂).hom) (ihom l) ≫
        (Functor.associator (ihom x₁) (ihom x₂) (ihom l)).hom =
      pre fJK ≫ (ihomCurryNatIso x₁ n).hom ≫
        Functor.whiskerLeft (ihom x₁) (pre fIJ ≫ (ihomCurryNatIso x₂ l).hom) := by
  ext w
  simpa using pre_app_comp_ihomCurry_comp_ihom_map_eq fIK κ fJK fIJ h w

/-- Precomposition followed by currying is natural in both factors of the tensor product,
componentwise. Let `s : y ⊗ l ⟶ m`, `p : m ⟶ m'`, `μ : y' ⟶ y`, `s' : y' ⊗ l' ⟶ m'` and
`q : l ⟶ l'` satisfy `(μ ▷ l) ≫ s ≫ p = (y' ◁ q) ≫ s'`. Then, as maps
`C(m', w) ⟶ C(l, C(y', w))`, precomposing with `p` and with `s`, currying off `l`, and
precomposing with `μ` inside agrees with precomposing with `s'`, currying off `l'`, and
precomposing with `q` outside. -/
@[reassoc]
theorem pre_app_comp_pre_app_comp_ihomCurry_comp_ihom_map_pre_app_eq {y y' l l' m m' : C}
    [Closed y] [Closed y'] [Closed l] [Closed l'] [Closed m] [Closed m'] [Closed (y ⊗ l)]
    [Closed (y' ⊗ l)] [Closed (y' ⊗ l')]
    (s : y ⊗ l ⟶ m) (p : m ⟶ m') (μ : y' ⟶ y) (s' : y' ⊗ l' ⟶ m') (q : l ⟶ l')
    (h : μ ▷ l ≫ s ≫ p = y' ◁ q ≫ s') (w : C) :
    (pre p).app w ≫ (pre s).app w ≫ ihomCurry y l w ≫ (ihom l).map ((pre μ).app w) =
      (pre s').app w ≫ ihomCurry y' l' w ≫ (pre q).app ((ihom y').obj w) := by
  have h₁ := pre_tensorHom_app_comp_ihomCurry w μ (𝟙 l)
  have h₂ := pre_tensorHom_app_comp_ihomCurry w (𝟙 y') q
  simp only [pre_id, NatTrans.id_app, Category.comp_id, Functor.map_id, Category.id_comp,
    tensorHom_id, id_tensorHom] at h₁ h₂
  rw [← h₁, ← h₂]
  simp only [← NatTrans.comp_app_assoc, ← pre_map]
  rw [Category.assoc, h]

open Limits in
/-- If `ihom x` and `ihom y` preserve colimits of shape `K`, then so does `ihom (x ⊗ y)`, which is
isomorphic to `ihom x ⋙ ihom y` by `ihomCurryNatIso`. -/
instance preservesColimitsOfShape_ihom_tensor {K : Type*} [Category K] (x y : C) [Closed x]
    [Closed y] [Closed (x ⊗ y)] [PreservesColimitsOfShape K (ihom x)]
    [PreservesColimitsOfShape K (ihom y)] : PreservesColimitsOfShape K (ihom (x ⊗ y)) :=
  preservesColimitsOfShape_of_natIso (ihomCurryNatIso x y).symm

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- In a braided monoidal category, uncurrying `C(y, C(x, z)) ⟶ C(x ⊗ y, z)`, precomposing with
the braiding `β_ y x : y ⊗ x ⟶ x ⊗ y`, and currying `C(y ⊗ x, z) ⟶ C(x, C(y, z))` is the
component at `z` of Tau Ceti's exchange of internal homs `ihomCompIhomIso x y`. -/
theorem ihomUncurry_comp_pre_app_comp_ihomCurry (x y z : C) [Closed x] [Closed y]
    [Closed (x ⊗ y)] [Closed (y ⊗ x)] :
    ihomUncurry x y z ≫ (pre (β_ y x).hom).app z ≫ ihomCurry y x z =
      (ihomCompIhomIso x y).hom.app z := by
  rw [ihomCompIhomIso_hom_app]
  apply uncurry_injective
  apply uncurry_injective
  simp only [uncurry_curry, uncurry_natural_left]
  simp only [Functor.id_obj, uncurry_uncurry_ihomCurry]
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_right_assoc,
    id_tensor_pre_app_comp_ev, whisker_exchange_assoc,
    ← uncurry_eq (ihomUncurry x y z), uncurry_ihomUncurry]

/-- Tau Ceti's exchange of internal homs `ihomCompIhomIso x y : C(y, C(x, z)) ≅ C(x, C(y, z))` is
natural in `x`: for `f : x' ⟶ x`, precomposition with `f` in the inner internal hom of
`C(y, C(x, z))` corresponds to precomposition with `f` in the outer internal hom of
`C(x, C(y, z))`. On hom-sets this is Tau Ceti's `ihomSwapEquiv_comp_pre_app`. -/
@[reassoc]
theorem ihom_map_pre_app_comp_ihomCompIhomIso_hom_app {x x' : C} (f : x' ⟶ x) (y z : C)
    [Closed x] [Closed x'] [Closed y] :
    (ihom y).map ((pre f).app z) ≫ (ihomCompIhomIso x' y).hom.app z =
      (ihomCompIhomIso x y).hom.app z ≫ (pre f).app ((ihom y).obj z) := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_natural_left, ihomCompIhomIso_hom_app, ihomCompIhomIso_hom_app,
    uncurry_curry, uncurry_curry, ← curry_natural_left, ← curry_natural_left]
  congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ihom.ev_naturality,
    whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev]
  simp only [Functor.id_obj, whisker_exchange_assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc]

/-- Tau Ceti's exchange of internal homs `ihomCompIhomIso x y : C(y, C(x, z)) ≅ C(x, C(y, z))` is
natural in `y`: for `g : y' ⟶ y`, precomposition with `g` in the outer internal hom of
`C(y, C(x, z))` corresponds to precomposition with `g` in the inner internal hom of
`C(x, C(y, z))`. On hom-sets this is Tau Ceti's `ihomSwapEquiv_comp`. -/
@[reassoc]
theorem pre_app_comp_ihomCompIhomIso_hom_app (x : C) {y y' : C} (g : y' ⟶ y) (z : C)
    [Closed x] [Closed y] [Closed y'] :
    (pre g).app ((ihom x).obj z) ≫ (ihomCompIhomIso x y').hom.app z =
      (ihomCompIhomIso x y).hom.app z ≫ (ihom x).map ((pre g).app z) := by
  apply uncurry_injective
  rw [uncurry_natural_left, ihomCompIhomIso_hom_app, ihomCompIhomIso_hom_app,
    uncurry_curry, uncurry_natural_right, uncurry_curry, ← curry_natural_left]
  -- `curry_pre_app` does not match by `rw`: the source of the curried map is stated through
  -- `ihom x ⋙ ihom y` in `ihomCompIhomIso_hom_app`.
  refine Eq.trans ?_ (curry_pre_app g _).symm
  congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev,
    whiskerLeft_comp_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc]

/-- Double uncurrying of Tau Ceti's exchange of internal homs
`(ihomCompIhomIso A B).hom.app X : C(B, C(A, X)) ⟶ C(A, C(B, X))` braids `B` past `A` and
evaluates at `B` and then at `A`. -/
theorem uncurry_uncurry_ihomCompIhomIso_hom_app (A B X : C) [Closed A] [Closed B] :
    uncurry (uncurry ((ihomCompIhomIso A B).hom.app X)) =
      (α_ B A _).inv ≫ (β_ B A).hom ▷ _ ≫ (α_ A B _).hom ≫
        A ◁ (ihom.ev B).app _ ≫ (ihom.ev A).app X := by
  rw [ihomCompIhomIso_hom_app, uncurry_curry, uncurry_curry]

/-- Double uncurrying of a map `f : T ⟶ C(B, C(A, X))` followed by the exchange of internal homs
`ihomCompIhomIso A B` whiskers `f` by `B` and `A`, braids `B` past `A`, and evaluates at `B` and
then at `A`. -/
theorem uncurry_uncurry_comp_ihomCompIhomIso_hom_app {A B T X : C} [Closed A] [Closed B]
    (f : T ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry (uncurry (f ≫ (ihomCompIhomIso A B).hom.app X)) =
      B ◁ A ◁ f ≫ (α_ B A _).inv ≫ (β_ B A).hom ▷ _ ≫ (α_ A B _).hom ≫
        A ◁ (ihom.ev B).app _ ≫ (ihom.ev A).app X := by
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_uncurry_ihomCompIhomIso_hom_app]

/-- The exchange of internal homs past a tensor product, read through internal currying: as maps
`C(y, C(x₁ ⊗ x₂, z)) ⟶ C(x₂, C(x₁, C(y, z)))`, currying `x₁ ⊗ x₂` inside, exchanging `y` with
`x₂` and then, inside `C(x₂, -)`, `y` with `x₁`, agrees with exchanging `y` with `x₁ ⊗ x₂` and
then currying. This is the hexagon identity `BraidedCategory.braiding_tensor_right_hom` of the
braiding `β_ y (x₁ ⊗ x₂)`, read on internal homs. -/
@[reassoc]
theorem ihom_map_ihomCurry_comp_ihomCompIhomIso_hom_app_comp_ihom_map (x₁ x₂ y z : C)
    [Closed x₁] [Closed x₂] [Closed y] [Closed (x₁ ⊗ x₂)] :
    (ihom y).map (ihomCurry x₁ x₂ z) ≫ (ihomCompIhomIso x₂ y).hom.app ((ihom x₁).obj z) ≫
        (ihom x₂).map ((ihomCompIhomIso x₁ y).hom.app z) =
      (ihomCompIhomIso (x₁ ⊗ x₂) y).hom.app z ≫ ihomCurry x₁ x₂ ((ihom y).obj z) := by
  have h : x₁ ◁ x₂ ◁ ihomCurry x₁ x₂ z ≫ x₁ ◁ (ihom.ev x₂).app ((ihom x₁).obj z) ≫
      (ihom.ev x₁).app z = (α_ x₁ x₂ _).inv ≫ (ihom.ev (x₁ ⊗ x₂)).app z := by
    rw [← uncurry_uncurry_ihomCurry, uncurry_eq, uncurry_eq, whiskerLeft_comp, Category.assoc]
  apply uncurry_injective
  apply uncurry_injective
  apply uncurry_injective
  -- Uncurry the left side and move the exchanges and evaluations past the curried maps.
  rw [← Category.assoc, uncurry_natural_right, uncurry_natural_left, uncurry_natural_left,
    uncurry_uncurry_ihomCompIhomIso_hom_app, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← uncurry_eq (uncurry _), uncurry_uncurry_comp_ihomCompIhomIso_hom_app,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc x₂, ihom.ev_naturality]
  simp only [whiskerLeft_comp, Category.assoc, h]
  -- Uncurry the right side, then compare the braidings by the hexagon identity.
  rw [← ihomCurryIso_hom, uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_natural_left,
    uncurry_uncurry_ihomCompIhomIso_hom_app, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- The exchange of internal homs of a tensor product past an object, read through internal
currying: as maps `C(x₁ ⊗ x₂, C(y, z)) ⟶ C(y, C(x₂, C(x₁, z)))`, exchanging `x₁ ⊗ x₂` with `y`
and then currying `x₁ ⊗ x₂` inside agrees with currying, exchanging `x₁` with `y` inside
`C(x₂, -)` and then `x₂` with `y`. This is the hexagon identity
`BraidedCategory.braiding_tensor_left_hom` of the braiding `β_ (x₁ ⊗ x₂) y`, read on internal
homs. -/
@[reassoc]
theorem ihomCompIhomIso_hom_app_comp_ihom_map_ihomCurry (x₁ x₂ y z : C) [Closed x₁] [Closed x₂]
    [Closed y] [Closed (x₁ ⊗ x₂)] :
    (ihomCompIhomIso y (x₁ ⊗ x₂)).hom.app z ≫ (ihom y).map (ihomCurry x₁ x₂ z) =
      ihomCurry x₁ x₂ ((ihom y).obj z) ≫ (ihom x₂).map ((ihomCompIhomIso y x₁).hom.app z) ≫
        (ihomCompIhomIso y x₂).hom.app ((ihom x₁).obj z) := by
  have h : x₁ ◁ x₂ ◁ ihomCurry x₁ x₂ ((ihom y).obj z) ≫
      x₁ ◁ (ihom.ev x₂).app ((ihom x₁).obj ((ihom y).obj z)) ≫
      (ihom.ev x₁).app ((ihom y).obj z) = (α_ x₁ x₂ _).inv ≫ (ihom.ev (x₁ ⊗ x₂)).app _ := by
    rw [← uncurry_uncurry_ihomCurry, uncurry_eq, uncurry_eq, whiskerLeft_comp, Category.assoc]
  apply uncurry_injective
  apply uncurry_injective
  apply uncurry_injective
  -- Uncurry the left side, then the right side, moving the exchanges past the curried maps.
  rw [uncurry_natural_right, ← ihomCurryIso_hom, uncurry_uncurry_comp_ihomCurryIso_hom,
    uncurry_uncurry_ihomCompIhomIso_hom_app, ← Category.assoc (ihomCurry _ _ _),
    uncurry_uncurry_comp_ihomCompIhomIso_hom_app, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc, whiskerLeft_comp, whiskerLeft_comp,
    Category.assoc, ← whiskerLeft_comp_assoc y (x₂ ◁ (ihom x₂).map _)]
  simp only [ihom.ev_naturality, Functor.comp_obj]
  rw [whiskerLeft_comp_assoc, ← uncurry_eq ((ihomCompIhomIso y x₁).hom.app z)]
  simp only [uncurry_natural_left, uncurry_uncurry_ihomCompIhomIso_hom_app]
  rw [← whiskerLeft_comp_assoc x₁ (y ◁ x₂ ◁ _) (y ◁ _), ← whiskerLeft_comp y]
  -- The objects `(𝟭 C).obj _` in the types of the evaluations block the next rewrite.
  dsimp only [Functor.id_obj]
  -- Compare the braidings by the hexagon identity.
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc y, whiskerLeft_comp x₁,
    Category.assoc, h, BraidedCategory.braiding_tensor_left_hom]
  monoidal

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category, exchanging the internal homs `C(B, C(A, X))` to
`C(A, C(B, X))` and back is the identity. -/
@[reassoc (attr := simp)]
theorem ihomCompIhomIso_hom_app_comp_ihomCompIhomIso_hom_app (A B X : C) [Closed A] [Closed B] :
    (ihomCompIhomIso A B).hom.app X ≫ (ihomCompIhomIso B A).hom.app X = 𝟙 _ := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCompIhomIso_hom_app, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← uncurry_eq ((ihomCompIhomIso A B).hom.app X), ← uncurry_eq (uncurry _),
    uncurry_uncurry_ihomCompIhomIso_hom_app]
  simp only [Functor.comp_obj, uncurry_eq, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, whiskerLeft_id,
    Iso.inv_hom_id_assoc]

/-- In a symmetric monoidal category, the inverse of the exchange of internal homs
`ihomCompIhomIso A B` is the exchange `ihomCompIhomIso B A`. -/
@[simp]
theorem ihomCompIhomIso_inv (A B : C) [Closed A] [Closed B] :
    (ihomCompIhomIso A B).inv = (ihomCompIhomIso B A).hom :=
  Iso.inv_ext (NatTrans.ext (funext fun X ↦
    ihomCompIhomIso_hom_app_comp_ihomCompIhomIso_hom_app A B X))

/-- In a symmetric monoidal category, the exchanges of internal homs `ihomCompIhomIso A B` and
`ihomCompIhomIso B A` are inverse to each other. This is the internal form of Tau Ceti's
`CategoryTheory.MonoidalClosed.ihomSwapEquiv_symm`. -/
@[simp]
theorem ihomCompIhomIso_symm (A B : C) [Closed A] [Closed B] :
    (ihomCompIhomIso A B).symm = ihomCompIhomIso B A :=
  Iso.ext (ihomCompIhomIso_inv A B)

end Symmetric

end CategoryTheory.MonoidalClosed

end
