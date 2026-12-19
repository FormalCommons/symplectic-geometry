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
public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase
public import SymplecticGeometry.Order.Interval.Basic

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
  `TauCeti.IntervalDiagram.hocolim_tensor_hom_ext`.
* `TauCeti.IntervalDiagram.hocolimTensorCochain`: the shuffle map as a cochain of degree `0`,
  with its value on a summand `TauCeti.IntervalDiagram.ι_hocolimTensorCochain`.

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

@[simp, reassoc]
lemma tensorMap_comp {A A' A'' : IntervalDiagram S D} {B B' B'' : IntervalDiagram T D}
    (α : A ⟶ A') (α' : A' ⟶ A'') (β : B ⟶ B') (β' : B' ⟶ B'') :
    tensorMap (α ≫ α') (β ≫ β') = tensorMap α β ≫ tensorMap α' β' := by
  ext
  simp [tensorHom_comp_tensorHom]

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

open Finset in
/-- On a staircase flag of flags `σ` of `S` and `τ` of `T`, the product of interval diagrams takes
the value `A[s₀, sₚ] ⊗ B[t₀, t_q]`. -/
lemma tensor_obj_staircaseFlag (A : IntervalDiagram S D) (B : IntervalDiagram T D)
    {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} {p q : ℕ}
    {c : Finset (Fin (p + q))} (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) :
    (tensor A B).obj (op (flagInterval (isFlag_staircaseFlag hσ' hτ' hσ hτ hc))) =
      A.obj (op (flagInterval hσ')) ⊗ B.obj (op (flagInterval hτ')) := by
  rw [tensor_obj, prodEquiv_flagInterval_staircaseFlag]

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

end Shuffle

end IntervalDiagram

end TauCeti
