/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Cochain
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.FlagSum
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Basic
public import SymplecticGeometry.Order.Interval.Basic
import Mathlib.Tactic.LinearCombination
import SymplecticGeometry.Data.Finset.Sort
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# The product of interval diagrams

Let `A` be an interval diagram on a partially ordered set `S` and `B` one on `T`, with values in
a monoidal category `D`. Their product `TauCeti.IntervalDiagram.tensor A B` is the interval
diagram on `S × T` whose value on the interval `[(s, t), (s', t')]` is `A[s, s'] ⊗ B[t, t']`.
An interval of `S × T` is a pair of intervals of `S` and `T`, and inclusions are inclusions in
both factors (`NonemptyInterval.prodEquiv`), so the arrows of the product are the tensor
products of the arrows of `A` and `B`. For `D` the cochain complexes of modules over a
commutative ring, with Mathlib's tensor product of complexes, this is the diagram `A ⊗ B` on
which Pardon defines the product of homotopy colimits (Appendix A.7).

The product is built from Mathlib's external product of diagrams
`CategoryTheory.MonoidalCategory.externalProduct` (`A ⊠ B`, a diagram on pairs of intervals),
composed with the functor `TauCeti.IntervalDiagram.prodSplit` that splits an interval of `S × T`
into its two factors; the product of maps is Mathlib's `externalProductBifunctor` on maps.

For finite `S` and `T` and interval diagrams of cochain complexes of modules over a commutative
ring `R`, the shuffle map from `hocolim A ⊗ hocolim B` to `hocolim (tensor A B)` sends the
summand of flags `σ = {s₀ < ⋯ < sₚ}` and `τ = {t₀ < ⋯ < t_q}` to the signed sum, over the
`(p, q)`-shuffles, of the summands of the staircase flags of `σ` and `τ`, the simplices into which
Pardon subdivides a product of two simplices, each with the identity of `A[s₀, sₚ] ⊗ B[t₀, t_q]`.
This file builds it as a cochain of degree `0`, `TauCeti.IntervalDiagram.hocolimTensorCochain`,
before any compatibility with the differentials. Its signs are those of the signed staircase sum
`TauCeti.IntervalDiagram.staircaseSum`, the signs of the Eilenberg–Zilber shuffle map, times the
Koszul sign `(-1) ^ (q * a)`, `a` being the degree of the term of `A`; its shape, a sum over
shuffles summand by summand, is that of Tau Ceti's simplicial shuffle map `SSet.shuffle`.

The cochain is a cocycle (`TauCeti.IntervalDiagram.δ_hocolimTensorCochain`), so it is a map of
complexes, `TauCeti.IntervalDiagram.hocolimTensor`. On the summands of `σ` and `τ`, the shuffle map
followed by the differential of `hocolim (tensor A B)` is a flag sum of the faces of the staircase
sum (`TauCeti.IntervalDiagram.hocolimFlagSum_d`), which the boundary formula
`TauCeti.IntervalDiagram.flagFaceSum_staircaseSum_eq_sum_add_sum` splits into the faces of `σ` and
those of `τ`; these are the faces that the differentials of `hocolim A` and `hocolim B`
(`TauCeti.IntervalDiagram.hocolimι_d`) contribute, after the arrows of `A` and `B`. The internal
differentials match through the differential of Mathlib's tensor product of complexes and the
Koszul sign.

The shuffle map is natural in `A` and `B` (`TauCeti.IntervalDiagram.hocolimTensor_naturality`):
on each summand both sides apply the components of the two maps of diagrams, which commute with
the identifications of the values of the products on the staircase flags
(`TauCeti.IntervalDiagram.eqToHom_comp_tensorMap_app`).

Morphisms out of `(hocolim A).X i ⊗ (hocolim B).X j` are given summand by summand, for
complexes in any preadditive braided monoidal closed category `D` with coproducts: tensoring
with an object preserves direct sums, on the left since `D` is monoidal closed
(`MonoidalClosed.curry`, `TauCeti.IntervalDiagram.hocolimWhiskerLeftDesc`) and on the right
through the braiding (`TauCeti.IntervalDiagram.hocolimWhiskerRightDesc`).

## Main definitions

* `TauCeti.IntervalDiagram.prodSplit`: an interval of `S × T` as a pair of intervals of `S` and
  `T`, as a functor.
* `TauCeti.IntervalDiagram.tensor`: the product of two interval diagrams.
* `TauCeti.IntervalDiagram.tensorMap`: the product of two maps of interval diagrams.
* `TauCeti.IntervalDiagram.tensorAssocIso`: the products `(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)` of
  three interval diagrams agree by the associator of `D`, after reindexing the second along
  `OrderIso.prodAssoc`.
* `TauCeti.IntervalDiagram.hocolimWhiskerLeftDesc` and
  `TauCeti.IntervalDiagram.hocolimWhiskerRightDesc`: the morphisms out of `X ⊗ (hocolim A).X j`
  and `(hocolim A).X i ⊗ Y` given on the summands.
* `TauCeti.IntervalDiagram.hocolimTensorDesc`: the morphism out of
  `(hocolim A).X i ⊗ (hocolim B).X j` given on the summands, with the extensionality lemma
  `TauCeti.IntervalDiagram.hocolim_tensor_hom_ext`, and for three factors
  `TauCeti.IntervalDiagram.hocolim_tensor_tensor_hom_ext`.
* `TauCeti.IntervalDiagram.hocolimTensorCochain`: the shuffle map as a cochain of degree `0`,
  with its value on a summand `TauCeti.IntervalDiagram.ι_hocolimTensorCochain`.
* `TauCeti.IntervalDiagram.hocolimTensor`: the shuffle map as a map of complexes, with its value
  on a summand `TauCeti.IntervalDiagram.ι_hocolimTensor`.

## Main results

* `TauCeti.IntervalDiagram.ι_hocolimTensorCochain_eq_hocolimFlagSum`: the shuffle map on a summand
  is `TauCeti.IntervalDiagram.hocolimFlagSum` of the signed staircase sum, up to the Koszul sign.
* `TauCeti.IntervalDiagram.tensorHom_f_eqToHom_f_hocolimFlagSum_staircaseSum`: restricting
  along the arrows of `A` and `B` moves that flag sum to a larger interval.
* `TauCeti.IntervalDiagram.hocolimFlagSum_tensorHom_hocolimFlagSum_hocolimTensor`: the shuffle map
  on the tensor product of two flag sums is the flag sum of the staircase sums, up to the Koszul
  sign.
* `TauCeti.IntervalDiagram.hocolimFlagSum_tensorHom_hocolimι_hocolimTensor` and
  `TauCeti.IntervalDiagram.hocolimι_tensorHom_hocolimFlagSum_hocolimTensor`: the shuffle map on
  a flag sum in the first or the second factor, tensored with a summand of the other, is the
  flag sum of the staircase sums, up to the Koszul sign.
* `TauCeti.IntervalDiagram.δ_hocolimTensorCochain`: the shuffle map commutes with the
  differentials.
* `TauCeti.IntervalDiagram.hocolimTensor_naturality`: the shuffle map is natural in both interval
  diagrams.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite NonemptyInterval
open scoped MonoidalCategory.ExternalProduct CategoryTheory.Prod

universe w₁ w₂ w₃ v u

namespace TauCeti

namespace IntervalDiagram

variable {S : Type w₁} {T : Type w₂} {U : Type w₃} [PartialOrder S] [PartialOrder T]
  [PartialOrder U] {D : Type u} [Category.{v} D] [MonoidalCategory D]

variable (S T) in
/-- The functor sending an interval of `S × T` to the pair of its factors in `S` and `T`
(`NonemptyInterval.prodEquiv`), on the opposite categories of intervals ordered by inclusion. -/
@[expose]
def prodSplit :
    (NonemptyInterval (S × T))ᵒᵖ ⥤ (NonemptyInterval S)ᵒᵖ × (NonemptyInterval T)ᵒᵖ :=
  ((monotone_fst.comp prodEquiv.monotone).functor.prod'
    (monotone_snd.comp prodEquiv.monotone).functor).op ⋙ (prodOpEquiv _ _).functor

@[simp]
lemma prodSplit_obj (I : (NonemptyInterval (S × T))ᵒᵖ) :
    (prodSplit S T).obj I = (op (prodEquiv I.unop).1, op (prodEquiv I.unop).2) :=
  rfl

/-- The *product* of an interval diagram `A` on `S` and an interval diagram `B` on `T`: the
interval diagram on `S × T` whose value on the interval `[(s, t), (s', t')]` is
`A[s, s'] ⊗ B[t, t']`, and whose arrows are the tensor products of those of `A` and `B`
(Pardon, Appendix A.7). It is Mathlib's external product `A ⊠ B` composed with `prodSplit`. -/
@[expose]
def tensor (A : IntervalDiagram S D) (B : IntervalDiagram T D) : IntervalDiagram (S × T) D :=
  prodSplit S T ⋙ A ⊠ B

@[simp]
lemma tensor_obj (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (I : (NonemptyInterval (S × T))ᵒᵖ) :
    (tensor A B).obj I = A.obj (op (prodEquiv I.unop).1) ⊗
      B.obj (op (prodEquiv I.unop).2) :=
  rfl

@[simp]
lemma tensor_map (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    {I J : (NonemptyInterval (S × T))ᵒᵖ} (f : I ⟶ J) :
    (tensor A B).map f =
      A.map (homOfLE (Prod.le_def.1 (prodEquiv.le_iff_le.2 (leOfHom f.unop))).1).op ⊗ₘ
        B.map (homOfLE (Prod.le_def.1 (prodEquiv.le_iff_le.2 (leOfHom f.unop))).2).op := by
  rw [tensorHom_def]
  rfl

/-- The product `α ⊗ β : tensor A B ⟶ tensor A' B'` of maps of interval diagrams
`α : A ⟶ A'` and `β : B ⟶ B'`, the tensor product of their components: Mathlib's external
product of `α` and `β`, whiskered by `prodSplit`. -/
def tensorMap {A A' : IntervalDiagram S D} {B B' : IntervalDiagram T D} (α : A ⟶ A')
    (β : B ⟶ B') : tensor A B ⟶ tensor A' B' :=
  Functor.whiskerLeft (prodSplit S T)
    ((externalProductBifunctor (NonemptyInterval S)ᵒᵖ (NonemptyInterval T)ᵒᵖ D).map (α ×ₘ β))

@[simp]
lemma tensorMap_app {A A' : IntervalDiagram S D} {B B' : IntervalDiagram T D} (α : A ⟶ A')
    (β : B ⟶ B') (I : (NonemptyInterval (S × T))ᵒᵖ) :
    (tensorMap α β).app I = α.app (op (prodEquiv I.unop).1) ⊗ₘ
      β.app (op (prodEquiv I.unop).2) := by
  dsimp only [tensorMap, Functor.whiskerLeft_app, externalProductBifunctor_map_app, prodSplit_obj]
  rw [tensorHom_def]

@[simp]
lemma tensorMap_id (A : IntervalDiagram S D) (B : IntervalDiagram T D) :
    tensorMap (𝟙 A) (𝟙 B) = 𝟙 (tensor A B) := by
  ext
  simp

@[simp, reassoc] -- not `attr := simp`: simp already rewrites the `_assoc` form's left side
lemma tensorMap_comp {A A' A'' : IntervalDiagram S D} {B B' B'' : IntervalDiagram T D}
    (α : A ⟶ A') (α' : A' ⟶ A'') (β : B ⟶ B') (β' : B' ⟶ B'') :
    tensorMap (α ≫ α') (β ≫ β') = tensorMap α β ≫ tensorMap α' β' := by
  ext
  simp [tensorHom_comp_tensorHom]

/-- On an interval `I` of `S × T` with factors `J` and `K`, the component of the product of maps
`α : A ⟶ A'` and `β : B ⟶ B'` is `α[J] ⊗ β[K]`, under any identifications of the values of the
products on `I` with `A[J] ⊗ B[K]` and `A'[J] ⊗ B'[K]`. -/
@[reassoc]
lemma eqToHom_comp_tensorMap_app {A A' : IntervalDiagram S D} {B B' : IntervalDiagram T D}
    (α : A ⟶ A') (β : B ⟶ B') {I : NonemptyInterval (S × T)} {J : NonemptyInterval S}
    {K : NonemptyInterval T} (hI : prodEquiv I = (J, K))
    (h : A.obj (op J) ⊗ B.obj (op K) = (tensor A B).obj (op I))
    (h' : A'.obj (op J) ⊗ B'.obj (op K) = (tensor A' B').obj (op I)) :
    eqToHom h ≫ (tensorMap α β).app (op I) = (α.app (op J) ⊗ₘ β.app (op K)) ≫ eqToHom h' := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hI
  rw [tensorMap_app]
  -- With `J` and `K` the factors of `I`, both identifications are identities, up to unfolding
  -- `tensor_obj`.
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The product of three interval diagrams, taken as `(A ⊗ B) ⊗ C` on `(S × T) × U` and as
`A ⊗ (B ⊗ C)` on `S × (T × U)` reindexed along the order isomorphism `OrderIso.prodAssoc`: on
each interval the three intervals of the factors are the same, and the two values agree by the
associator of `D` (`tensorAssocIso_hom_app`). -/
def tensorAssocIso (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) :
    tensor (tensor A B) C ≅
      (NonemptyInterval.monotone_map (OrderIso.prodAssoc S T U).toOrderHom).functor.op ⋙
        tensor A (tensor B C) :=
  NatIso.ofComponents (fun _ ↦ α_ _ _ _) fun _ ↦ by
    simp only [Functor.comp_map, tensor_map]
    exact associator_naturality _ _ _

@[simp]
lemma tensorAssocIso_hom_app (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) (I : (NonemptyInterval ((S × T) × U))ᵒᵖ) :
    (tensorAssocIso A B C).hom.app I =
      (α_ (A.obj (op (prodEquiv (prodEquiv I.unop).1).1))
        (B.obj (op (prodEquiv (prodEquiv I.unop).1).2)) (C.obj (op (prodEquiv I.unop).2))).hom :=
  (rfl)

@[simp]
lemma tensorAssocIso_inv_app (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) (I : (NonemptyInterval ((S × T) × U))ᵒᵖ) :
    (tensorAssocIso A B C).inv.app I =
      (α_ (A.obj (op (prodEquiv (prodEquiv I.unop).1).1))
        (B.obj (op (prodEquiv (prodEquiv I.unop).1).2)) (C.obj (op (prodEquiv I.unop).2))).inv :=
  (rfl)

/-- On the interval of `(S × T) × U` with factors `I₁`, `I₂` and `I₃`, the component of
`tensorAssocIso A B C` is the associator of `A[I₁]`, `B[I₂]` and `C[I₃]`, under the identifications
of the values of the products with `(A[I₁] ⊗ B[I₂]) ⊗ C[I₃]` and `A[I₁] ⊗ (B[I₂] ⊗ C[I₃])`. -/
lemma tensorAssocIso_hom_app_prodEquiv_symm (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (C : IntervalDiagram U D) (I₁ : NonemptyInterval S) (I₂ : NonemptyInterval T)
    (I₃ : NonemptyInterval U) :
    (tensorAssocIso A B C).hom.app (op (prodEquiv.symm (prodEquiv.symm (I₁, I₂), I₃))) =
      eqToHom (by simp) ≫ (α_ (A.obj (op I₁)) (B.obj (op I₂)) (C.obj (op I₃))).hom ≫
        eqToHom (by simp [map_prodAssoc_prodEquiv_symm]) := by
  rw [tensorAssocIso_hom_app]
  -- The three factors of the interval are `I₁`, `I₂` and `I₃` up to unfolding `prodEquiv`, so
  -- both identifications are identities by definition.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On the interval of `S × T` whose factors are `I` and `J`, the product of interval diagrams
takes the value `A[I] ⊗ B[J]`. -/
lemma tensor_obj_prodEquiv_symm (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    (I : NonemptyInterval S) (J : NonemptyInterval T) :
    (tensor A B).obj (op (prodEquiv.symm (I, J))) = A.obj (op I) ⊗ B.obj (op J) := by
  rw [tensor_obj, OrderIso.apply_symm_apply]

open Finset in
/-- On a staircase flag of flags `σ` of `S` and `τ` of `T`, the product of interval diagrams takes
the value `A[s₀, sₚ] ⊗ B[t₀, t_q]`. -/
lemma tensor_obj_staircaseFlag (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} {p q : ℕ}
    {c : Finset (Fin (p + q))} (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) :
    (tensor A B).obj (op (flagInterval (isFlag_staircaseFlag hσ' hτ' hσ hτ hc))) =
      A.obj (op (flagInterval hσ')) ⊗ B.obj (op (flagInterval hτ')) := by
  rw [flagInterval_staircaseFlag, tensor_obj_prodEquiv_symm]

/-- The arrow of the product of interval diagrams from the interval of `S × T` with factors `I₁`
and `I₂` to the one with factors `J₁ ≤ I₁` and `J₂ ≤ I₂` is the tensor product of the arrows
`A[I₁] ⟶ A[J₁]` and `B[I₂] ⟶ B[J₂]`, under the identifications `tensor_obj_prodEquiv_symm`. -/
lemma tensor_map_homOfLE_prodEquiv_symm (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    {I₁ J₁ : NonemptyInterval S} {I₂ J₂ : NonemptyInterval T} (h₁ : J₁ ≤ I₁) (h₂ : J₂ ≤ I₂) :
    (tensor A B).map (homOfLE (prodEquiv.symm.monotone (Prod.mk_le_mk.2 ⟨h₁, h₂⟩))).op =
      eqToHom (tensor_obj_prodEquiv_symm A B I₁ I₂) ≫
        (A.map (homOfLE h₁).op ⊗ₘ B.map (homOfLE h₂).op) ≫
          eqToHom (tensor_obj_prodEquiv_symm A B J₁ J₂).symm := by
  -- Replace `I₁, I₂, J₁, J₂` by the factors of the intervals of `S × T`, so that the
  -- identifications become identities.
  suffices key : ∀ (K K' : NonemptyInterval (S × T)) (hK : prodEquiv K = (I₁, I₂))
      (hK' : prodEquiv K' = (J₁, J₂)) (h : K' ≤ K),
      (tensor A B).map (homOfLE h).op =
        eqToHom (by rw [tensor_obj, hK]) ≫ (A.map (homOfLE h₁).op ⊗ₘ B.map (homOfLE h₂).op) ≫
          eqToHom (by rw [tensor_obj, hK']) from
    key _ _ (OrderIso.apply_symm_apply _ _) (OrderIso.apply_symm_apply _ _) _
  intro K K' hK hK' h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hK
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hK'
  -- The identifications are now identities, up to unfolding `tensor_obj`.
  rw [tensor_map]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end IntervalDiagram

end TauCeti

/-! ### The shuffle map as a cochain of degree `0` -/

namespace TauCeti

namespace IntervalDiagram

open Finset MonoidalClosed CochainComplex.HomComplex Limits

section Desc

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCoproducts.{w₁} D]
  [MonoidalCategory D] [MonoidalClosed D] {S : Type w₁} {T : Type w₁}
  [PartialOrder S] [PartialOrder T] [Finite S] [Finite T]
  {A : IntervalDiagram S (CochainComplex D ℤ)} {B : IntervalDiagram T (CochainComplex D ℤ)}

/-- Morphisms out of `X ⊗ (hocolim A).X j` agree when they agree on `X ◁ M` for the summand `M`
of every flag. -/
lemma hocolim_whiskerLeft_hom_ext {j : ℤ} {X Z : D} {f g : X ⊗ (hocolim A).X j ⟶ Z}
    (h : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (hp : #s = p + 1) (a : ℤ)
      (ha : j + p = a), X ◁ A.hocolimι hs hp j a ha ≫ f = X ◁ A.hocolimι hs hp j a ha ≫ g) :
    f = g :=
  curry_injective (hocolim_hom_ext fun s hs p hp a ha ↦ by
    rw [← curry_natural_left, ← curry_natural_left, h s hs p hp a ha])

/-- The morphism out of `X ⊗ (hocolim A).X j` given on `X ⊗ M` for the summand `M` of every
flag. -/
def hocolimWhiskerLeftDesc {j : ℤ} {X Z : D}
    (f : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (_ : #s = p + 1) (a : ℤ),
      j + p = a → (X ⊗ (A.obj (op (flagInterval hs))).X a ⟶ Z)) :
    X ⊗ (hocolim A).X j ⟶ Z :=
  uncurry (A.hocolimDesc fun s hs p hp a ha ↦ curry (f s hs p hp a ha))

@[reassoc (attr := simp)]
lemma hocolimι_whiskerLeft_hocolimWhiskerLeftDesc {j : ℤ} {X Z : D}
    (f : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (_ : #s = p + 1) (a : ℤ),
      j + p = a → (X ⊗ (A.obj (op (flagInterval hs))).X a ⟶ Z))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (a : ℤ)
    (ha : j + p = a) :
    X ◁ A.hocolimι hs hp j a ha ≫ hocolimWhiskerLeftDesc f = f s hs p hp a ha := by
  rw [hocolimWhiskerLeftDesc, ← uncurry_natural_left, hocolimι_hocolimDesc, uncurry_curry]

variable [BraidedCategory D]

/-- Morphisms out of `(hocolim A).X i ⊗ Y` agree when they agree on `M ▷ Y` for the summand `M`
of every flag. -/
lemma hocolim_whiskerRight_hom_ext {i : ℤ} {Y Z : D} {f g : (hocolim A).X i ⊗ Y ⟶ Z}
    (h : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (hp : #s = p + 1) (a : ℤ)
      (ha : i + p = a), A.hocolimι hs hp i a ha ▷ Y ≫ f = A.hocolimι hs hp i a ha ▷ Y ≫ g) :
    f = g := by
  rw [← cancel_epi (β_ Y _).hom]
  refine hocolim_whiskerLeft_hom_ext fun s hs p hp a ha ↦ ?_
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc, h s hs p hp a ha]

/-- Morphisms out of `(hocolim A).X i ⊗ (hocolim B).X j` agree when they agree on the tensor
product of the summands of every flag `σ` of `S` and every flag `τ` of `T`. -/
lemma hocolim_tensor_hom_ext {i j : ℤ} {Z : D} {f g : (hocolim A).X i ⊗ (hocolim B).X j ⟶ Z}
    (h : ∀ (σ : Finset (LinearExtension S)) (hσ' : IsFlag σ) (p : ℕ) (hσ : #σ = p + 1) (a : ℤ)
      (ha : i + p = a) (τ : Finset (LinearExtension T)) (hτ' : IsFlag τ) (q : ℕ)
      (hτ : #τ = q + 1) (b : ℤ) (hb : j + q = b),
      (A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫ f =
        (A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫ g) :
    f = g :=
  hocolim_whiskerRight_hom_ext fun σ hσ' p hσ a ha ↦ hocolim_whiskerLeft_hom_ext
    fun τ hτ' q hτ b hb ↦ by
      rw [← Category.assoc, ← Category.assoc, whisker_exchange, ← tensorHom_def,
        h σ hσ' p hσ a ha τ hτ' q hτ b hb]

/-- Morphisms out of `((hocolim A).X i ⊗ (hocolim B).X j) ⊗ (hocolim C).X k` agree when they agree
on the tensor product of the summands of every flag `σ` of `S`, `τ` of `T` and `υ` of `U`. -/
lemma hocolim_tensor_tensor_hom_ext {U : Type w₁} [PartialOrder U] [Finite U]
    {C : IntervalDiagram U (CochainComplex D ℤ)} {i j k : ℤ} {Z : D}
    {f g : ((hocolim A).X i ⊗ (hocolim B).X j) ⊗ (hocolim C).X k ⟶ Z}
    (h : ∀ (σ : Finset (LinearExtension S)) (hσ' : IsFlag σ) (p : ℕ) (hσ : #σ = p + 1) (a : ℤ)
      (ha : i + p = a) (τ : Finset (LinearExtension T)) (hτ' : IsFlag τ) (q : ℕ)
      (hτ : #τ = q + 1) (b : ℤ) (hb : j + q = b) (υ : Finset (LinearExtension U))
      (hυ' : IsFlag υ) (r : ℕ) (hυ : #υ = r + 1) (c : ℤ) (hc : k + r = c),
      ((A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ⊗ₘ C.hocolimι hυ' hυ k c hc) ≫ f =
        ((A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ⊗ₘ
          C.hocolimι hυ' hυ k c hc) ≫ g) :
    f = g := by
  refine hocolim_whiskerLeft_hom_ext fun υ hυ' r hυ c hc ↦ ?_
  rw [← cancel_epi (β_ _ _).hom]
  refine curry_injective (hocolim_tensor_hom_ext fun σ hσ' p hσ a ha τ hτ' q hτ b hb ↦ ?_)
  simp only [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
    ← tensorHom_def_assoc, h σ hσ' p hσ a ha τ hτ' q hτ b hb υ hυ' r hυ c hc]

/-- The morphism out of `(hocolim A).X i ⊗ Y` given on `M ⊗ Y` for the summand `M` of every
flag: the braiding, followed by `hocolimWhiskerLeftDesc`. -/
def hocolimWhiskerRightDesc {i : ℤ} {Y Z : D}
    (f : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (_ : #s = p + 1) (a : ℤ),
      i + p = a → ((A.obj (op (flagInterval hs))).X a ⊗ Y ⟶ Z)) :
    (hocolim A).X i ⊗ Y ⟶ Z :=
  (β_ Y _).inv ≫ hocolimWhiskerLeftDesc fun s hs p hp a ha ↦ (β_ Y _).hom ≫ f s hs p hp a ha

@[reassoc (attr := simp)]
lemma hocolimι_whiskerRight_hocolimWhiskerRightDesc {i : ℤ} {Y Z : D}
    (f : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s) (p : ℕ) (_ : #s = p + 1) (a : ℤ),
      i + p = a → ((A.obj (op (flagInterval hs))).X a ⊗ Y ⟶ Z))
    {s : Finset (LinearExtension S)} (hs : IsFlag s) {p : ℕ} (hp : #s = p + 1) (a : ℤ)
    (ha : i + p = a) :
    A.hocolimι hs hp i a ha ▷ Y ≫ hocolimWhiskerRightDesc f = f s hs p hp a ha := by
  rw [hocolimWhiskerRightDesc, BraidedCategory.braiding_inv_naturality_left_assoc,
    hocolimι_whiskerLeft_hocolimWhiskerLeftDesc, Iso.inv_hom_id_assoc]

/-- The morphism out of `(hocolim A).X i ⊗ (hocolim B).X j` given on the tensor product of the
summands of every flag `σ` of `S` and every flag `τ` of `T`. -/
def hocolimTensorDesc {i j : ℤ} {Z : D}
    (f : ∀ (σ : Finset (LinearExtension S)) (hσ' : IsFlag σ) (p : ℕ) (_ : #σ = p + 1) (a : ℤ)
      (_ : i + p = a) (τ : Finset (LinearExtension T)) (hτ' : IsFlag τ) (q : ℕ)
      (_ : #τ = q + 1) (b : ℤ), j + q = b →
      ((A.obj (op (flagInterval hσ'))).X a ⊗ (B.obj (op (flagInterval hτ'))).X b ⟶ Z)) :
    (hocolim A).X i ⊗ (hocolim B).X j ⟶ Z :=
  hocolimWhiskerLeftDesc fun τ hτ' q hτ b hb ↦
    hocolimWhiskerRightDesc fun σ hσ' p hσ a ha ↦ f σ hσ' p hσ a ha τ hτ' q hτ b hb

@[reassoc (attr := simp)]
lemma hocolimι_tensorHom_hocolimι_hocolimTensorDesc {i j : ℤ} {Z : D}
    (f : ∀ (σ : Finset (LinearExtension S)) (hσ' : IsFlag σ) (p : ℕ) (_ : #σ = p + 1) (a : ℤ)
      (_ : i + p = a) (τ : Finset (LinearExtension T)) (hτ' : IsFlag τ) (q : ℕ)
      (_ : #τ = q + 1) (b : ℤ), j + q = b →
      ((A.obj (op (flagInterval hσ'))).X a ⊗ (B.obj (op (flagInterval hτ'))).X b ⟶ Z))
    {σ : Finset (LinearExtension S)} (hσ' : IsFlag σ) {p : ℕ} (hσ : #σ = p + 1) (a : ℤ)
    (ha : i + p = a) {τ : Finset (LinearExtension T)} (hτ' : IsFlag τ) {q : ℕ}
    (hτ : #τ = q + 1) (b : ℤ) (hb : j + q = b) :
    (A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫ hocolimTensorDesc f =
      f σ hσ' p hσ a ha τ hτ' q hτ b hb := by
  rw [hocolimTensorDesc, tensorHom_def, Category.assoc,
    hocolimι_whiskerLeft_hocolimWhiskerLeftDesc, hocolimι_whiskerRight_hocolimWhiskerRightDesc]

end Desc

section Shuffle

variable {R : Type v} [CommRing R] {S : Type v} {T : Type v} [PartialOrder S] [PartialOrder T]
  [Finite S] [Finite T] {A : IntervalDiagram S (CochainComplex (ModuleCat.{v} R) ℤ)}
  {B : IntervalDiagram T (CochainComplex (ModuleCat.{v} R) ℤ)}

variable (A B) in
/-- The *shuffle map* `hocolim A ⊗ hocolim B ⟶ hocolim (tensor A B)` as a cochain of degree `0`,
before any compatibility with the differentials (Pardon, Appendix A.7). On the summand
`A[s₀, sₚ]^a ⊗ B[t₀, t_q]^b` of flags `σ = {s₀ < ⋯ < sₚ}` and `τ = {t₀ < ⋯ < t_q}`, in the
summand of degrees `(a - p, b - q)` of Mathlib's tensor product of complexes, it is the sum over
the `(p, q)`-shuffles `c` of `(-1) ^ (q * a) * sign c.shufflePerm` times the inclusion of
`(A[s₀, sₚ] ⊗ B[t₀, t_q])^(a + b)` as the summand of the staircase flag of `σ` and `τ` along `c`
(`ι_hocolimTensorCochain`).

The sign of the shuffle is that of the Eilenberg–Zilber shuffle map, as in `staircaseSum`. The
Koszul sign `(-1) ^ (q * a)` moves the `q` simplicial degrees of `τ` past the degree `a` of the
term of `A`: with it, the differential of the homotopy colimit on a summand (`hocolimι_d`, with
the sign `(-1) ^ p` on the internal differential) and the differential of Mathlib's tensor
product for `ComplexShape.up ℤ` (with the sign `(-1) ^ (a - p)` on the differential of the second
factor) match the boundary formula `flagFaceSum_staircaseSum_eq_sum_add_sum`.

The coefficients are the modules over a commutative ring `R`, as Pardon's are: the construction
uses that tensoring with a module, on either side, preserves the direct sums that make up the
terms of a homotopy colimit, which holds as `ModuleCat R` is symmetric monoidal closed. -/
def hocolimTensorCochain : Cochain (hocolim A ⊗ hocolim B) (hocolim (tensor A B)) 0 :=
  Cochain.ofHoms fun n ↦ HomologicalComplex.mapBifunctorDesc fun i j hn ↦
    hocolimTensorDesc fun σ hσ' p hσ a ha τ hτ' q hτ b hb ↦
      ∑ c : {c : Finset (Fin (p + q)) // #c = p},
        (((q : ℤ) * a).negOnePow * Equiv.Perm.sign c.val.shufflePerm) •
          (HomologicalComplex.ιTensorObj _ _ a b (a + b) rfl ≫
            (eqToHom (tensor_obj_staircaseFlag A B hσ' hτ' hσ hτ c.property).symm).f (a + b) ≫
            (tensor A B).hocolimι (isFlag_staircaseFlag hσ' hτ' hσ hτ c.property)
              (card_staircaseFlag hσ hτ c.property) n (a + b)
              (by simp only [ComplexShape.π_def] at hn; push_cast; omega))

/-- The shuffle map on the tensor product of the summands of flags `σ = {s₀ < ⋯ < sₚ}` of `S`
and `τ = {t₀ < ⋯ < t_q}` of `T`: the sum over the `(p, q)`-shuffles `c` of
`(-1) ^ (q * a) * sign c.shufflePerm` times the inclusion of `(A[s₀, sₚ] ⊗ B[t₀, t_q])^(a + b)`
as the summand of the staircase flag of `σ` and `τ` along `c`. -/
@[reassoc]
lemma ι_hocolimTensorCochain {σ : Finset (LinearExtension S)} (hσ' : IsFlag σ) {p : ℕ}
    (hσ : #σ = p + 1) {τ : Finset (LinearExtension T)} (hτ' : IsFlag τ) {q : ℕ}
    (hτ : #τ = q + 1) (i j n a b : ℤ) (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) :
    (A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫
        (hocolimTensorCochain A B).v n n (add_zero n) =
      ∑ c : {c : Finset (Fin (p + q)) // #c = p},
        (((q : ℤ) * a).negOnePow * Equiv.Perm.sign c.val.shufflePerm) •
          (HomologicalComplex.ιTensorObj _ _ a b (a + b) rfl ≫
            (eqToHom (tensor_obj_staircaseFlag A B hσ' hτ' hσ hτ c.property).symm).f (a + b) ≫
            (tensor A B).hocolimι (isFlag_staircaseFlag hσ' hτ' hσ hτ c.property)
              (card_staircaseFlag hσ hτ c.property) n (a + b) (by push_cast; omega)) := by
  rw [hocolimTensorCochain, Cochain.ofHoms_v, HomologicalComplex.ι_mapBifunctorDesc,
    hocolimι_tensorHom_hocolimι_hocolimTensorDesc]

/-- The shuffle map on the tensor product of the summands of flags `σ = {s₀ < ⋯ < sₚ}` of `S`
and `τ = {t₀ < ⋯ < t_q}` of `T`, as `(-1) ^ (q * a)` times `hocolimFlagSum` of the signed
staircase sum `staircaseSum σ τ` on the interval of `S × T` with factors `[s₀, sₚ]` and
`[t₀, t_q]`, after the identification of `A[s₀, sₚ] ⊗ B[t₀, t_q]` with the value of
`tensor A B` on that interval (`tensor_obj_prodEquiv_symm`). -/
@[reassoc]
lemma ι_hocolimTensorCochain_eq_hocolimFlagSum {σ : Finset (LinearExtension S)}
    (hσ' : IsFlag σ) {p : ℕ} (hσ : #σ = p + 1) {τ : Finset (LinearExtension T)} (hτ' : IsFlag τ)
    {q : ℕ} (hτ : #τ = q + 1) (i j n a b : ℤ) (hn : i + j = n) (ha : i + p = a)
    (hb : j + q = b) :
    (A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫
        (hocolimTensorCochain A B).v n n (add_zero n) =
      ((q : ℤ) * a).negOnePow •
        (HomologicalComplex.ιTensorObj _ _ a b (a + b) rfl ≫
          (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f (a + b) ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', flagInterval hτ'))
            (p + q) n (a + b) (by push_cast; omega) (staircaseSum σ τ)) := by
  rw [ι_hocolimTensorCochain, staircaseSum_eq hσ hτ, map_sum, Preadditive.comp_sum,
    Preadditive.comp_sum, smul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  have hc := flagInterval_staircaseFlag hσ' hτ' hσ hτ c.property
  -- The arrow of `tensor A B` between two equal intervals is an `eqToHom`.
  have hmap : (homOfLE hc.le).op = eqToHom (congrArg op hc.symm) :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [map_zsmul, hocolimFlagSum_single _ _ _ (card_staircaseFlag hσ hτ c.property) hc.le,
    hmap, eqToHom_map, one_smul, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    ← HomologicalComplex.comp_f_assoc, eqToHom_trans, mul_smul, Units.smul_def (Equiv.Perm.sign _)]

/-- Restricting from the interval of `S × T` with factors `I` and `J` to the one with factors
`[s₀, sₚ]` and `[t₀, t_q]`, for flags `σ` of `S` and `τ` of `T` with `p + 1` and `q + 1` vertices
whose intervals lie in `I` and `J`, turns `hocolimFlagSum` of the signed staircase sum
`staircaseSum σ τ` on the smaller interval into `hocolimFlagSum` of the same function on the
larger one. The restriction is the tensor product of the arrows of `A` and `B`, as in
`tensor_map`, between the values identified by `tensor_obj_prodEquiv_symm`. -/
@[reassoc]
lemma tensorHom_f_eqToHom_f_hocolimFlagSum_staircaseSum {σ : Finset (LinearExtension S)}
    (hσ' : IsFlag σ) {τ : Finset (LinearExtension T)} (hτ' : IsFlag τ) {p q : ℕ}
    (hσp : #σ = p + 1) (hτq : #τ = q + 1) {I : NonemptyInterval S} {J : NonemptyInterval T}
    (h₁ : flagInterval hσ' ≤ I) (h₂ : flagInterval hτ' ≤ J) (n m : ℤ) (h : n + (p + q : ℕ) = m) :
    (A.map (homOfLE h₁).op ⊗ₘ B.map (homOfLE h₂).op).f m ≫
      (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f m ≫
        hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', flagInterval hτ'))
          (p + q) n m h (staircaseSum σ τ) =
      (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f m ≫
        hocolimFlagSum (tensor A B) (prodEquiv.symm (I, J)) (p + q) n m h (staircaseSum σ τ) := by
  rw [← map_f_hocolimFlagSum (tensor A B) (prodEquiv.symm.monotone (Prod.mk_le_mk.2 ⟨h₁, h₂⟩))
      n m h _ fun _ hs _ _ ↦
        (exists_isFlag_of_mem_support_staircaseSum hσ' hτ' hσp hτq rfl hs).2.2,
    tensor_map_homOfLE_prodEquiv_symm A B h₁ h₂, ← HomologicalComplex.comp_f_assoc,
    ← HomologicalComplex.comp_f_assoc]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-! ### The shuffle map is a map of complexes -/

section Cocycle

variable {σ : Finset (LinearExtension S)} (hσ' : IsFlag σ) {p : ℕ} (hσ : #σ = p + 1)
  {τ : Finset (LinearExtension T)} (hτ' : IsFlag τ) {q : ℕ} (hτ : #τ = q + 1)
include hσ' hσ hτ' hτ

/-- `ι_hocolimTensorCochain_eq_hocolimFlagSum`, precomposed with morphisms `f` and `g` into the
two summands, in a total degree `c` given by an equation. -/
private lemma tensorHom_comp_ι_hocolimTensorCochain (i j n a b c : ℤ) (hn : i + j = n)
    (ha : i + p = a) (hb : j + q = b) (hc : a + b = c) {X Y : ModuleCat.{v} R}
    (f : X ⟶ (A.obj (op (flagInterval hσ'))).X a) (g : Y ⟶ (B.obj (op (flagInterval hτ'))).X b) :
    ((f ≫ A.hocolimι hσ' hσ i a ha) ⊗ₘ (g ≫ B.hocolimι hτ' hτ j b hb)) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫
        (hocolimTensorCochain A B).v n n (add_zero n) =
      ((q : ℤ) * a).negOnePow • ((f ⊗ₘ g) ≫ HomologicalComplex.ιTensorObj _ _ a b c hc ≫
        (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f c ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', flagInterval hτ'))
            (p + q) n c (by push_cast; omega) (staircaseSum σ τ)) := by
  subst hc
  rw [← tensorHom_comp_tensorHom, Category.assoc, ι_hocolimTensorCochain_eq_hocolimFlagSum,
    Linear.comp_units_smul]

/-- The shuffle map on the summands of `σ` and `τ`, precomposed with the arrows of `A` and `B`
from intervals `I` and `J` containing those of `σ` and `τ`: the flag sum of `staircaseSum σ τ` on
the interval of `S × T` with factors `I` and `J`. -/
private lemma map_tensorHom_map_comp_ι_hocolimTensorCochain (i j n a b c : ℤ) (hn : i + j = n)
    (ha : i + p = a) (hb : j + q = b) (hc : a + b = c) {I : NonemptyInterval S}
    {J : NonemptyInterval T} (h₁ : flagInterval hσ' ≤ I) (h₂ : flagInterval hτ' ≤ J) :
    (((A.map (homOfLE h₁).op).f a ≫ A.hocolimι hσ' hσ i a ha) ⊗ₘ
        ((B.map (homOfLE h₂).op).f b ≫ B.hocolimι hτ' hτ j b hb)) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫
        (hocolimTensorCochain A B).v n n (add_zero n) =
      ((q : ℤ) * a).negOnePow • (HomologicalComplex.ιTensorObj _ _ a b c hc ≫
        (eqToHom (tensor_obj_prodEquiv_symm A B I J).symm).f c ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (I, J)) (p + q) n c (by push_cast; omega)
            (staircaseSum σ τ)) := by
  rw [tensorHom_comp_ι_hocolimTensorCochain hσ' hσ hτ' hτ i j n a b c hn ha hb hc,
    ← HomologicalComplex.ι_tensorHom_f_assoc,
    tensorHom_f_eqToHom_f_hocolimFlagSum_staircaseSum hσ' hτ' hσ hτ]

/-- The faces of `σ` in the differential of the homotopy colimit of `A`, followed by the shuffle
map, give the first sum of the boundary formula `flagFaceSum_staircaseSum_eq_sum_add_sum`. -/
private lemma faces_fst_comp_hocolimTensorCochain {r : ℕ} (hr : p + q = r + 1)
    (i j n a b c : ℤ) (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) (hc : a + b = c) :
    ((A.hocolimι hσ' hσ i a ha ≫ (hocolim A).d i (i + 1) -
        (p : ℤ).negOnePow • ((A.obj (op (flagInterval hσ'))).d a (a + 1) ≫
          A.hocolimι hσ' hσ (i + 1) (a + 1) (by omega))) ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) (i + 1) j (n + 1) (by omega) ≫
        (hocolimTensorCochain A B).v (n + 1) (n + 1) (add_zero _) =
      ((q : ℤ) * a).negOnePow • (HomologicalComplex.ιTensorObj _ _ a b c hc ≫
        (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f c ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', flagInterval hτ'))
            r (n + 1) c (by omega) (∑ k : Fin (p + 1), (-1 : ℤ) ^ (k : ℕ) •
              staircaseSum (σ.erase (σ.orderEmbOfFin hσ k)) τ)) := by
  rcases p with _ | p
  · -- A one-vertex flag has no faces, on either side.
    have h : ∀ k : Fin (0 + 1), σ.erase (σ.orderEmbOfFin hσ k) = ∅ := fun k ↦
      card_eq_zero.1 (card_erase_orderEmbOfFin hσ _)
    rw [hocolimι_d_of_card_eq_one]
    simp only [h, staircaseSum_empty_left, smul_zero, sum_const_zero]
    rw [map_zero, comp_zero, comp_zero, smul_zero]
    simp [MonoidalPreadditive.zero_tensor]
  obtain rfl : r = p + q := by omega
  have hd := hocolimFlagSum_d A (flagInterval hσ') i a ha (Finsupp.single σ 1) fun s hs ↦ by
    obtain rfl := ((Finsupp.mem_support_single _ _ _).1 hs).1
    exact ⟨hσ', hσ, le_rfl⟩
  rw [hocolimι_eq_hocolimFlagSum_single A hσ' hσ i a ha,
    hocolimι_eq_hocolimFlagSum_single A hσ' hσ (i + 1) (a + 1), hd, Units.smul_def,
    Int.coe_negOnePow_natCast, add_sub_cancel_right,
    flagFaceSum_single_eq_sum_fin hσ (by omega), one_smul, map_sum,
    sum_tensor, Preadditive.sum_comp, map_sum, Preadditive.comp_sum,
    Preadditive.comp_sum, smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk : #(σ.erase (σ.orderEmbOfFin hσ k)) = p + 1 := card_erase_orderEmbOfFin hσ _
  have hk' := hσ'.erase (by omega) (σ.orderEmbOfFin hσ k)
  have hle := flagInterval_mono hσ' hk' (erase_subset _ _)
  have hB : B.hocolimι hτ' hτ j b hb =
      (B.map (homOfLE (le_refl (flagInterval hτ'))).op).f b ≫ B.hocolimι hτ' hτ j b hb := by
    simp
  rw [map_zsmul, map_zsmul, hocolimFlagSum_single A _ hk' hk hle, one_smul, zsmul_tensorHom,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul, hB,
    map_tensorHom_map_comp_ι_hocolimTensorCochain hk' hk hτ' hτ (i + 1) j (n + 1) a b c
      (by omega) (by omega) hb hc hle le_rfl, smul_comm]

/-- The faces of `τ` in the differential of the homotopy colimit of `B`, followed by the shuffle
map, give the second sum of the boundary formula `flagFaceSum_staircaseSum_eq_sum_add_sum`, with
its sign `(-1) ^ p`. -/
private lemma faces_snd_comp_hocolimTensorCochain {r : ℕ} (hr : p + q = r + 1)
    (i j n a b c : ℤ) (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) (hc : a + b = c) :
    i.negOnePow • ((A.hocolimι hσ' hσ i a ha ⊗ₘ (B.hocolimι hτ' hτ j b hb ≫
        (hocolim B).d j (j + 1) - (q : ℤ).negOnePow •
          ((B.obj (op (flagInterval hτ'))).d b (b + 1) ≫
            B.hocolimι hτ' hτ (j + 1) (b + 1) (by omega)))) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i (j + 1) (n + 1) (by omega) ≫
        (hocolimTensorCochain A B).v (n + 1) (n + 1) (add_zero _)) =
      ((q : ℤ) * a).negOnePow • (HomologicalComplex.ιTensorObj _ _ a b c hc ≫
        (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f c ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', flagInterval hτ'))
            r (n + 1) c (by omega) ((-1 : ℤ) ^ p • ∑ l : Fin (q + 1), (-1 : ℤ) ^ (l : ℕ) •
              staircaseSum σ (τ.erase (τ.orderEmbOfFin hτ l)))) := by
  rcases q with _ | q
  · -- A one-vertex flag has no faces, on either side.
    have h : ∀ l : Fin (0 + 1), τ.erase (τ.orderEmbOfFin hτ l) = ∅ := fun l ↦
      card_eq_zero.1 (card_erase_orderEmbOfFin hτ _)
    rw [hocolimι_d_of_card_eq_one]
    simp only [h, staircaseSum_empty_right, smul_zero, sum_const_zero]
    rw [map_zero, comp_zero, comp_zero, smul_zero]
    simp [MonoidalPreadditive.tensor_zero]
  obtain rfl : r = p + q := by omega
  have hd := hocolimFlagSum_d B (flagInterval hτ') j b hb (Finsupp.single τ 1) fun s hs ↦ by
    obtain rfl := ((Finsupp.mem_support_single _ _ _).1 hs).1
    exact ⟨hτ', hτ, le_rfl⟩
  rw [hocolimι_eq_hocolimFlagSum_single B hτ' hτ j b hb,
    hocolimι_eq_hocolimFlagSum_single B hτ' hτ (j + 1) (b + 1), hd,
    Units.smul_def (((q + 1 : ℕ) : ℤ).negOnePow), Int.coe_negOnePow_natCast, add_sub_cancel_right,
    flagFaceSum_single_eq_sum_fin hτ (by omega), one_smul, map_sum,
    tensor_sum, Preadditive.sum_comp, smul_sum, map_zsmul, map_sum,
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, Preadditive.comp_sum, Preadditive.comp_sum,
    smul_sum, smul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have hl : #(τ.erase (τ.orderEmbOfFin hτ l)) = q + 1 := card_erase_orderEmbOfFin hτ _
  have hl' := hτ'.erase (by omega) (τ.orderEmbOfFin hτ l)
  have hle := flagInterval_mono hτ' hl' (erase_subset _ _)
  have hA : A.hocolimι hσ' hσ i a ha =
      (A.map (homOfLE (le_refl (flagInterval hσ'))).op).f a ≫ A.hocolimι hσ' hσ i a ha := by
    simp
  rw [map_zsmul, map_zsmul, hocolimFlagSum_single B _ hl' hl hle, one_smul, tensorHom_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul, hA,
    map_tensorHom_map_comp_ι_hocolimTensorCochain hσ' hσ hl' hl i (j + 1) (n + 1) a b c
      (by omega) ha (by omega) hc le_rfl hle]
  simp only [Units.smul_def, smul_smul]
  congr 1
  -- The signs agree as `a = i + p`.
  have h : i.negOnePow * ((q : ℤ) * a).negOnePow =
      (((q + 1 : ℕ) : ℤ) * a).negOnePow * (p : ℤ).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨-p, by subst ha; push_cast; ring⟩
  have h' := congrArg Units.val h
  push_cast [Int.coe_negOnePow_natCast] at h' ⊢
  linear_combination (-1 : ℤ) ^ (l : ℕ) * h'

/-- The internal differentials of `A` and `B`, followed by the shuffle map, give the
differential of `A[s₀, sₚ] ⊗ B[t₀, t_q]` followed by the flag sum of `staircaseSum σ τ`, with
the sign `(-1) ^ (p + q)` of the homotopy colimit of `tensor A B`. -/
private lemma internal_comp_hocolimTensorCochain {m : ℕ} (hm : p + q = m) (i j n a b c : ℤ)
    (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) (hc : a + b = c) :
    (((p : ℤ).negOnePow • ((A.obj (op (flagInterval hσ'))).d a (a + 1) ≫
          A.hocolimι hσ' hσ (i + 1) (a + 1) (by omega))) ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) (i + 1) j (n + 1) (by omega) ≫
        (hocolimTensorCochain A B).v (n + 1) (n + 1) (add_zero _) +
    i.negOnePow • ((A.hocolimι hσ' hσ i a ha ⊗ₘ
        (q : ℤ).negOnePow • ((B.obj (op (flagInterval hτ'))).d b (b + 1) ≫
          B.hocolimι hτ' hτ (j + 1) (b + 1) (by omega))) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i (j + 1) (n + 1) (by omega) ≫
        (hocolimTensorCochain A B).v (n + 1) (n + 1) (add_zero _)) =
      ((q : ℤ) * a).negOnePow • (m : ℤ).negOnePow •
        (HomologicalComplex.ιTensorObj _ _ a b c hc ≫
          (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f c ≫
          ((tensor A B).obj (op (prodEquiv.symm (flagInterval hσ', flagInterval hτ')))).d c
            (c + 1) ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', flagInterval hτ'))
            m (n + 1) (c + 1) (by omega) (staircaseSum σ τ)) := by
  subst hm
  rw [HomologicalComplex.Hom.comm_assoc, HomologicalComplex.ιTensorObj_tensor_d_assoc,
    ← tensorHom_id, ← id_tensorHom, ← Category.id_comp (B.hocolimι hτ' hτ j b hb),
    ← Category.id_comp (A.hocolimι hσ' hσ i a ha)]
  simp only [Units.smul_def, zsmul_tensorHom, tensorHom_zsmul, Preadditive.zsmul_comp]
  rw [tensorHom_comp_ι_hocolimTensorCochain hσ' hσ hτ' hτ (i + 1) j (n + 1) (a + 1) b (c + 1)
      (by omega) (by omega) hb (by omega),
    tensorHom_comp_ι_hocolimTensorCochain hσ' hσ hτ' hτ i (j + 1) (n + 1) a (b + 1) (c + 1)
      (by omega) ha (by omega) (by omega)]
  simp only [Units.smul_def, smul_smul, Preadditive.add_comp, Preadditive.zsmul_comp,
    Category.assoc, smul_add]
  -- The signs agree as `a = i + p`.
  congr 1 <;> congr 1 <;> simp only [← Units.val_mul, ← Int.negOnePow_add] <;> congr 1 <;>
    rw [Int.negOnePow_eq_iff]
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨-p, by subst ha; push_cast; ring⟩

/-- The shuffle map on the summands of `σ` and `τ`, as a flag sum, followed by the differential
of the homotopy colimit of `tensor A B`, split by the boundary formula
`flagFaceSum_staircaseSum_eq_sum_add_sum` into the terms that the differential of
`hocolim A ⊗ hocolim B` followed by the shuffle map gives. -/
private lemma hocolimFlagSum_staircaseSum_d {m : ℕ} (hm : p + q = m) (i j n a b c : ℤ)
    (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) (hc : a + b = c) (h : n + m = c) :
    ((q : ℤ) * a).negOnePow • (HomologicalComplex.ιTensorObj _ _ a b c hc ≫
        (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f c ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', flagInterval hτ'))
            m n c h (staircaseSum σ τ) ≫ (hocolim (tensor A B)).d n (n + 1)) =
    ((A.hocolimι hσ' hσ i a ha ≫ (hocolim A).d i (i + 1) -
        (p : ℤ).negOnePow • ((A.obj (op (flagInterval hσ'))).d a (a + 1) ≫
          A.hocolimι hσ' hσ (i + 1) (a + 1) (by omega))) ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) (i + 1) j (n + 1) (by omega) ≫
        (hocolimTensorCochain A B).v (n + 1) (n + 1) (add_zero _) +
    i.negOnePow • ((A.hocolimι hσ' hσ i a ha ⊗ₘ (B.hocolimι hτ' hτ j b hb ≫
        (hocolim B).d j (j + 1) - (q : ℤ).negOnePow •
          ((B.obj (op (flagInterval hτ'))).d b (b + 1) ≫
            B.hocolimι hτ' hτ (j + 1) (b + 1) (by omega)))) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i (j + 1) (n + 1) (by omega) ≫
        (hocolimTensorCochain A B).v (n + 1) (n + 1) (add_zero _)) +
    ((q : ℤ) * a).negOnePow • (m : ℤ).negOnePow •
      (HomologicalComplex.ιTensorObj _ _ a b c hc ≫
        (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f c ≫
          ((tensor A B).obj (op (prodEquiv.symm (flagInterval hσ', flagInterval hτ')))).d c
            (c + 1) ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', flagInterval hτ'))
            m (n + 1) (c + 1) (by omega) (staircaseSum σ τ)) := by
  rcases m with _ | r
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [hocolimFlagSum_d_of_card_eq_one _ _ _ _ _ _
        fun _ ↦ exists_isFlag_of_mem_support_staircaseSum hσ' hτ' hσ hτ hm,
      hocolimι_d_of_card_eq_one, hocolimι_d_of_card_eq_one]
    simp [MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero]
  rw [hocolimFlagSum_d _ _ _ _ _ _
      fun _ ↦ exists_isFlag_of_mem_support_staircaseSum hσ' hτ' hσ hτ hm,
    flagFaceSum_staircaseSum_eq_sum_add_sum hσ' hτ' hσ hτ, map_add]
  simp only [Preadditive.comp_add, smul_add, Preadditive.comp_zsmul]
  rw [faces_fst_comp_hocolimTensorCochain hσ' hσ hτ' hτ hm i j n a b c hn ha hb hc,
    faces_snd_comp_hocolimTensorCochain hσ' hσ hτ' hτ hm i j n a b c hn ha hb hc,
    ← Int.coe_negOnePow_natCast (r + 1), ← Units.smul_def (((r + 1 : ℕ) : ℤ).negOnePow)]

/-- The shuffle map commutes with the differentials on the tensor product of the summands of
`σ` and `τ`. -/
private lemma hocolimTensorCochain_d_comm (i j n a b : ℤ) (hn : i + j = n) (ha : i + p = a)
    (hb : j + q = b) :
    (A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫
        (hocolimTensorCochain A B).v n n (add_zero n) ≫ (hocolim (tensor A B)).d n (n + 1) =
    (A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫
        (hocolim A ⊗ hocolim B).d n (n + 1) ≫
          (hocolimTensorCochain A B).v (n + 1) (n + 1) (add_zero _) := by
  rw [ι_hocolimTensorCochain_eq_hocolimFlagSum_assoc, Linear.units_smul_comp, Category.assoc,
    Category.assoc, hocolimFlagSum_staircaseSum_d hσ' hσ hτ' hτ rfl i j n a b (a + b) hn ha hb rfl,
    HomologicalComplex.ιTensorObj_tensor_d_assoc, ← tensorHom_id, ← id_tensorHom]
  conv_rhs => simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  -- Split each differential into its faces and its internal part.
  conv_rhs => rw [← sub_add_cancel (A.hocolimι hσ' hσ i a ha ≫ (hocolim A).d i (i + 1))
      ((p : ℤ).negOnePow • ((A.obj (op (flagInterval hσ'))).d a (a + 1) ≫
        A.hocolimι hσ' hσ (i + 1) (a + 1) (by omega))),
    ← sub_add_cancel (B.hocolimι hτ' hτ j b hb ≫ (hocolim B).d j (j + 1))
      ((q : ℤ).negOnePow • ((B.obj (op (flagInterval hτ'))).d b (b + 1) ≫
        B.hocolimι hτ' hτ (j + 1) (b + 1) (by omega)))]
  rw [MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
    Preadditive.add_comp, smul_add, add_add_add_comm,
    internal_comp_hocolimTensorCochain hσ' hσ hτ' hτ rfl i j n a b (a + b) hn ha hb rfl]

omit hσ' hσ hτ' hτ

/-- The shuffle map `hocolimTensorCochain A B` is a cocycle: it commutes with the differentials. -/
theorem δ_hocolimTensorCochain : δ 0 1 (hocolimTensorCochain A B) = 0 := by
  refine Cochain.ext _ _ fun n m hnm ↦ ?_
  obtain rfl : m = n + 1 := by omega
  rw [δ_zero_cochain_v, Cochain.zero_v, sub_eq_zero]
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j hij ↦ ?_
  refine hocolim_tensor_hom_ext fun σ hσ' p hσ a ha τ hτ' q hτ b hb ↦ ?_
  simpa only [Category.assoc] using hocolimTensorCochain_d_comm hσ' hσ hτ' hτ i j n a b hij ha hb

variable (A B) in
/-- The *shuffle map* `hocolim A ⊗ hocolim B ⟶ hocolim (tensor A B)`, the map of complexes given
by the cocycle `hocolimTensorCochain A B` (Pardon, Appendix A.7). On the summand
`A[s₀, sₚ]^a ⊗ B[t₀, t_q]^b` of flags `σ = {s₀ < ⋯ < sₚ}` and `τ = {t₀ < ⋯ < t_q}`, it is the sum
over the `(p, q)`-shuffles `c` of `(-1) ^ (q * a) * sign c.shufflePerm` times the inclusion of
`(A[s₀, sₚ] ⊗ B[t₀, t_q])^(a + b)` as the summand of the staircase flag of `σ` and `τ` along `c`
(`ι_hocolimTensor`).

Milestone: *Homotopy colimit over a finite partially ordered set* (`9J86N`, `6DBAK@1`), the
chain map of the products; its naturality is `hocolimTensor_naturality` and its associativity
`hocolimTensor_assoc`. -/
def hocolimTensor : hocolim A ⊗ hocolim B ⟶ hocolim (tensor A B) :=
  Cocycle.homOf (Cocycle.mk (hocolimTensorCochain A B) 1 (zero_add 1) δ_hocolimTensorCochain)

variable (A B) in
/-- The components of the shuffle map are those of the cochain `hocolimTensorCochain A B`. -/
@[simp]
lemma hocolimTensor_f (n : ℤ) :
    (hocolimTensor A B).f n = (hocolimTensorCochain A B).v n n (add_zero n) :=
  (rfl)

variable (A B) in
/-- The shuffle map, as a cochain of degree `0`, is `hocolimTensorCochain A B`. -/
@[simp]
lemma ofHom_hocolimTensor : Cochain.ofHom (hocolimTensor A B) = hocolimTensorCochain A B :=
  Cocycle.cochain_ofHom_homOf_eq_coe _

/-- The shuffle map on the tensor product of the summands of flags `σ = {s₀ < ⋯ < sₚ}` of `S`
and `τ = {t₀ < ⋯ < t_q}` of `T`: the sum over the `(p, q)`-shuffles `c` of
`(-1) ^ (q * a) * sign c.shufflePerm` times the inclusion of `(A[s₀, sₚ] ⊗ B[t₀, t_q])^(a + b)`
as the summand of the staircase flag of `σ` and `τ` along `c`. -/
@[reassoc]
lemma ι_hocolimTensor {σ : Finset (LinearExtension S)} (hσ' : IsFlag σ) {p : ℕ}
    (hσ : #σ = p + 1) {τ : Finset (LinearExtension T)} (hτ' : IsFlag τ) {q : ℕ}
    (hτ : #τ = q + 1) (i j n a b : ℤ) (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) :
    (A.hocolimι hσ' hσ i a ha ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫ (hocolimTensor A B).f n =
      ∑ c : {c : Finset (Fin (p + q)) // #c = p},
        (((q : ℤ) * a).negOnePow * Equiv.Perm.sign c.val.shufflePerm) •
          (HomologicalComplex.ιTensorObj _ _ a b (a + b) rfl ≫
            (eqToHom (tensor_obj_staircaseFlag A B hσ' hτ' hσ hτ c.property).symm).f (a + b) ≫
            (tensor A B).hocolimι (isFlag_staircaseFlag hσ' hτ' hσ hτ c.property)
              (card_staircaseFlag hσ hτ c.property) n (a + b) (by push_cast; omega)) := by
  rw [hocolimTensor_f, ι_hocolimTensorCochain]

end Cocycle

/-- The shuffle map on the tensor product of flag sums `hocolimFlagSum A I p i a ha g` and
`hocolimFlagSum B J q j b hb g'`, for `g` supported on flags of `S` with `p + 1` vertices whose
interval lies in `I` and `g'` supported on flags of `T` with `q + 1` vertices whose interval lies
in `J`: it is `(-1) ^ (q * a)` times `hocolimFlagSum` of
`∑ σ, ∑ τ, (g σ * g' τ) • staircaseSum σ τ` on the interval of `S × T` with factors `I` and `J`,
after the identification `tensor_obj_prodEquiv_symm`. The Koszul sign is the same for every pair
of flags in the supports, since the numbers of their vertices are fixed. -/
@[reassoc]
lemma hocolimFlagSum_tensorHom_hocolimFlagSum_hocolimTensor {I : NonemptyInterval S} {p : ℕ}
    {g : Finset (LinearExtension S) →₀ ℤ}
    (hg : ∀ σ ∈ g.support, ∃ hσ' : IsFlag σ, #σ = p + 1 ∧ flagInterval hσ' ≤ I)
    {J : NonemptyInterval T} {q : ℕ} {g' : Finset (LinearExtension T) →₀ ℤ}
    (hg' : ∀ τ ∈ g'.support, ∃ hτ' : IsFlag τ, #τ = q + 1 ∧ flagInterval hτ' ≤ J)
    (i j n a b : ℤ) (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) :
    (hocolimFlagSum A I p i a ha g ⊗ₘ hocolimFlagSum B J q j b hb g') ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫ (hocolimTensor A B).f n =
      ((q : ℤ) * a).negOnePow •
        (HomologicalComplex.ιTensorObj _ _ a b (a + b) rfl ≫
          (eqToHom (tensor_obj_prodEquiv_symm A B I J).symm).f (a + b) ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (I, J)) (p + q) n (a + b)
            (by push_cast; omega)
            (g.sum fun σ k ↦ g'.sum fun τ l ↦ (k * l) • staircaseSum σ τ)) := by
  have hA : hocolimFlagSum A I p i a ha g =
      ∑ σ ∈ g.support, hocolimFlagSum A I p i a ha (Finsupp.single σ (g σ)) := by
    conv_lhs => rw [← g.sum_single]
    rw [Finsupp.sum, map_sum]
  have hB : hocolimFlagSum B J q j b hb g' =
      ∑ τ ∈ g'.support, hocolimFlagSum B J q j b hb (Finsupp.single τ (g' τ)) := by
    conv_lhs => rw [← g'.sum_single]
    rw [Finsupp.sum, map_sum]
  rw [hA, hB, sum_tensor, Preadditive.sum_comp, Finsupp.sum, map_sum, Preadditive.comp_sum,
    Preadditive.comp_sum, smul_sum]
  refine sum_congr rfl fun σ hσg ↦ ?_
  rw [tensor_sum, Preadditive.sum_comp, Finsupp.sum, map_sum, Preadditive.comp_sum,
    Preadditive.comp_sum, smul_sum]
  refine sum_congr rfl fun τ hτg ↦ ?_
  obtain ⟨hσ', hσ, hσI⟩ := hg σ hσg
  obtain ⟨hτ', hτ, hτJ⟩ := hg' τ hτg
  rw [hocolimFlagSum_single A I hσ' hσ hσI, hocolimFlagSum_single B J hτ' hτ hτJ,
    zsmul_tensorHom, tensorHom_zsmul, Preadditive.zsmul_comp, Preadditive.zsmul_comp,
    hocolimTensor_f, map_tensorHom_map_comp_ι_hocolimTensorCochain hσ' hσ hτ' hτ i j n a b (a + b)
      hn ha hb rfl hσI hτJ, map_zsmul, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
  simp only [Units.smul_def, smul_smul]
  congr 1
  ring

/-- The shuffle map on the tensor product of `hocolimFlagSum A I p i a ha g`, for a function `g`
supported on flags of `S` with `p + 1` vertices whose interval lies in an interval `I`, and the
summand of a flag `τ = {t₀ < ⋯ < t_q}` of `T`: it is `(-1) ^ (q * a)` times `hocolimFlagSum` of
`∑ σ, g σ • staircaseSum σ τ` on the interval of `S × T` with factors `I` and `[t₀, t_q]`, after
the identification `tensor_obj_prodEquiv_symm`. -/
@[reassoc]
lemma hocolimFlagSum_tensorHom_hocolimι_hocolimTensor {I : NonemptyInterval S} {p : ℕ}
    {g : Finset (LinearExtension S) →₀ ℤ}
    (hg : ∀ σ ∈ g.support, ∃ hσ' : IsFlag σ, #σ = p + 1 ∧ flagInterval hσ' ≤ I)
    {τ : Finset (LinearExtension T)} (hτ' : IsFlag τ) {q : ℕ} (hτ : #τ = q + 1)
    (i j n a b : ℤ) (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) :
    (hocolimFlagSum A I p i a ha g ⊗ₘ B.hocolimι hτ' hτ j b hb) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫ (hocolimTensor A B).f n =
      ((q : ℤ) * a).negOnePow •
        (HomologicalComplex.ιTensorObj _ _ a b (a + b) rfl ≫
          (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f (a + b) ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (I, flagInterval hτ')) (p + q) n (a + b)
            (by push_cast; omega) (g.sum fun σ k ↦ k • staircaseSum σ τ)) := by
  rw [hocolimι_eq_hocolimFlagSum_single B hτ' hτ,
    hocolimFlagSum_tensorHom_hocolimFlagSum_hocolimTensor hg (by simp [hτ', hτ]) i j n a b hn ha
      hb]
  simp [Finsupp.sum_single_index]

/-- The shuffle map on the tensor product of the summand of a flag `σ = {s₀ < ⋯ < sₚ}` of `S` and
`hocolimFlagSum B J q j b hb g`, for a function `g` supported on flags of `T` with `q + 1` vertices
whose interval lies in an interval `J`: it is `(-1) ^ (q * a)` times `hocolimFlagSum` of
`∑ τ, g τ • staircaseSum σ τ` on the interval of `S × T` with factors `[s₀, sₚ]` and `J`, after
the identification `tensor_obj_prodEquiv_symm`. -/
@[reassoc]
lemma hocolimι_tensorHom_hocolimFlagSum_hocolimTensor {σ : Finset (LinearExtension S)}
    (hσ' : IsFlag σ) {p : ℕ} (hσ : #σ = p + 1) {J : NonemptyInterval T} {q : ℕ}
    {g : Finset (LinearExtension T) →₀ ℤ}
    (hg : ∀ τ ∈ g.support, ∃ hτ' : IsFlag τ, #τ = q + 1 ∧ flagInterval hτ' ≤ J)
    (i j n a b : ℤ) (hn : i + j = n) (ha : i + p = a) (hb : j + q = b) :
    (A.hocolimι hσ' hσ i a ha ⊗ₘ hocolimFlagSum B J q j b hb g) ≫
      HomologicalComplex.ιTensorObj (hocolim A) (hocolim B) i j n hn ≫ (hocolimTensor A B).f n =
      ((q : ℤ) * a).negOnePow •
        (HomologicalComplex.ιTensorObj _ _ a b (a + b) rfl ≫
          (eqToHom (tensor_obj_prodEquiv_symm A B _ _).symm).f (a + b) ≫
          hocolimFlagSum (tensor A B) (prodEquiv.symm (flagInterval hσ', J)) (p + q) n (a + b)
            (by push_cast; omega) (g.sum fun τ k ↦ k • staircaseSum σ τ)) := by
  rw [hocolimι_eq_hocolimFlagSum_single A hσ' hσ,
    hocolimFlagSum_tensorHom_hocolimFlagSum_hocolimTensor (by simp [hσ', hσ]) hg i j n a b hn ha
      hb]
  simp [Finsupp.sum_single_index]

/-- The shuffle map is natural in both interval diagrams: for maps `α : A ⟶ A'` and
`β : B ⟶ B'`, it intertwines `hocolimMap α ⊗ hocolimMap β` with the map induced by their product
`tensorMap α β`. Taking `α` or `β` an identity gives the naturality in one diagram, by `simp`
(`hocolimMap_id`, `id_tensorHom`, `tensorHom_id`). -/
@[reassoc]
theorem hocolimTensor_naturality {A' : IntervalDiagram S (CochainComplex (ModuleCat.{v} R) ℤ)}
    {B' : IntervalDiagram T (CochainComplex (ModuleCat.{v} R) ℤ)} (α : A ⟶ A') (β : B ⟶ B') :
    (hocolimMap α ⊗ₘ hocolimMap β) ≫ hocolimTensor A' B' =
      hocolimTensor A B ≫ hocolimMap (tensorMap α β) := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j hij ↦ ?_
  refine hocolim_tensor_hom_ext fun σ hσ' p hσ a ha τ hτ' q hτ b hb ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [hocolimTensor_f, HomologicalComplex.ι_tensorHom_f_assoc,
    tensorHom_comp_tensorHom_assoc, hocolimι_hocolimMap]
  rw [← tensorHom_comp_tensorHom_assoc, ι_hocolimTensorCochain _ _ _ _ _ _ _ _ _ hij,
    ι_hocolimTensorCochain_assoc _ _ _ _ _ _ _ _ _ hij, Preadditive.comp_sum, Preadditive.sum_comp]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  congr 1
  -- On the summand of the staircase flag along `c`, move the components of `α` and `β` past the
  -- identification of its value with `A[s₀, sₚ] ⊗ B[t₀, t_q]` and the inclusion of the summand.
  rw [Category.assoc, Category.assoc, hocolimι_hocolimMap, ← HomologicalComplex.comp_f_assoc,
    eqToHom_comp_tensorMap_app α β ((congrArg prodEquiv
      (flagInterval_staircaseFlag hσ' hτ' hσ hτ c.property)).trans (OrderIso.apply_symm_apply _ _)),
    HomologicalComplex.comp_f_assoc, HomologicalComplex.ι_tensorHom_f_assoc]

end Shuffle

end IntervalDiagram

end TauCeti
