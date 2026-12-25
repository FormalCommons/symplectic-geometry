/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Base change of modules as a functor

For an `A`-algebra `B`, `ModuleCat.baseChange A B` is the functor from `A`-modules to `B`-modules
that sends `M` to `B ⊗[A] M`, with the `B`-module structure that the algebra structure gives, and
a linear map `f` to its base change `f.baseChange B`, which sends `b ⊗ m` to `b ⊗ f m`
(`ModuleCat.baseChange_map_tmul`). It is additive.

The functor is a definition and not reducible, so that `simp` keeps `(baseChange A B).map f` and
uses the lemmas about functors and natural transformations on it. The carrier of
`(baseChange A B).obj M` is then `B ⊗[A] M` only by unfolding, and `simp` lemmas such as
`eq_self`, `Function.comp_apply` and `id_eq` do not apply to elements of `B ⊗[A] M` taken in it.
`ModuleCat.baseChange_obj_eq_iff`, `ModuleCat.baseChange_obj_comp_apply` and
`ModuleCat.baseChange_obj_id_apply` restate those three for this carrier. With them, `simp`
closes an equation whose two sides are both typed as `B ⊗[A] M`, and evaluates the images of
composites and of identities on such elements.

A sum `x + y` or a scalar multiple `b • x` of elements of `B ⊗[A] M`, written in
`(baseChange A B).obj M`, is formed with the operations of `B ⊗[A] M`, so `map_add` and
`map_smul` do not apply to it. `ModuleCat.baseChange_obj_add_eq_add`,
`ModuleCat.baseChange_obj_add_tensorProduct` and their analogues for scalar multiplication write
such sums and scalar multiples in `B ⊗[A] M`, and `ModuleCat.baseChange_obj_map_add` and
`ModuleCat.baseChange_obj_map_smul` are `map_add` and `map_smul` for them, for every morphism out
of `(baseChange A B).obj M`. The lemmas `ModuleCat.baseChange_obj_map_neg`,
`ModuleCat.baseChange_obj_map_sub`, `ModuleCat.baseChange_obj_map_nsmul`,
`ModuleCat.baseChange_obj_map_zsmul`, `ModuleCat.baseChange_obj_map_sum` and
`ModuleCat.baseChange_obj_map_smul_eq_algebraMap_smul` do the same for negation, subtraction,
multiples by `k : ℕ` and `k : ℤ`, finite sums and scalar multiples by `a : A`, with lemmas like
the two above that write the terms in `B ⊗[A] M`; a morphism sends `a • x` to
`algebraMap A B a • φ x`, since a `B`-module need not have an action of `A`. Where `simp` cancels
such a combination to the `0` of `B ⊗[A] M`,
`ModuleCat.baseChange_obj_map_zero` is `map_zero` for it. With them, `simp` evaluates
`(baseChange A B).map f` on these combinations of pure tensors.

Rewriting along an equivalence between `(baseChange A B).obj M` and `B ⊗[A] M` would not replace
these lemmas: the terms that Lean elaborates mix the operations of `B ⊗[A] M` with the carrier
as type, and a lemma for each operation is what lets `simp` match them.

Mathlib's `ModuleCat.extendScalars` along `algebraMap A B` gives the same modules up to Tau Ceti's
isomorphism `ModuleCat.extendScalarsAlgebraMapIso`, but its tensor product is taken over the
`A`-module structure `Module.compHom` of `B`, so its modules are not `ModuleCat.of B (B ⊗[A] M)`
by unfolding. With this functor, they are, so that lemmas about `LinearMap.baseChange` apply to
its morphisms directly.

`ModuleCat.baseChangeIsoExtendScalars` is the natural isomorphism between the two functors, made
of the inverses of `ModuleCat.extendScalarsAlgebraMapIso`, and
`ModuleCat.baseChangeRestrictScalarsAdj` is the adjunction between base change and restriction of
scalars that it carries over from Mathlib's `ModuleCat.extendRestrictScalarsAdj`. Lemmas give the
values of both on elements, as Mathlib does for its adjunction, and base change is an instance of
`Functor.IsLeftAdjoint`. The value of the counit on `b ⊗ n` is given twice, for `n` typed in `N`
and in its restriction of scalars, so that `simp` also evaluates the counit on sums of pure
tensors.
-/

public section

noncomputable section

open CategoryTheory

open scoped TensorProduct ChangeOfRings

universe u v w

namespace ModuleCat

variable (A : Type u) (B : Type w) [CommRing A] [CommRing B] [Algebra A B]

/-- **Base change** to an `A`-algebra `B`, as a functor from `A`-modules to `B`-modules: it sends
`M` to `B ⊗[A] M` and a linear map `f` to `f.baseChange B`. -/
@[expose, simps obj]
def baseChange : ModuleCat.{v} A ⥤ ModuleCat.{max v w} B where
  obj M := of B (B ⊗[A] M)
  map f := ofHom (f.hom.baseChange B)
  map_id _ := hom_ext LinearMap.baseChange_id
  map_comp _ _ := hom_ext (LinearMap.baseChange_comp _ _)

variable {A B}

/-- `ModuleCat.baseChange` sends a morphism `f` to the base change of its linear map. -/
theorem hom_baseChange_map {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    ((baseChange A B).map f).hom = f.hom.baseChange B :=
  (rfl)

/-- `ModuleCat.baseChange` sends the morphism of a linear map `f` to the morphism of the base change
of `f`. -/
theorem baseChange_map_ofHom {M N : Type v} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (f : M →ₗ[A] N) :
    (baseChange A B).map (ofHom f) = ofHom (f.baseChange B) :=
  (rfl)

/-- The image of a morphism `f` under `ModuleCat.baseChange` sends `b ⊗ m` to `b ⊗ f m`. -/
@[simp]
theorem baseChange_map_tmul {M N : ModuleCat.{v} A} (f : M ⟶ N) (b : B) (m : M) :
    (baseChange A B).map f (b ⊗ₜ m) = b ⊗ₜ f m :=
  LinearMap.baseChange_tmul ..

/-- An equation between elements `x` and `y` of `B ⊗[A] M`, taken in `(baseChange A B).obj M`,
is the same equation in `B ⊗[A] M`.

`simp` needs this lemma to close such an equation: the carrier of `(baseChange A B).obj M` is
`B ⊗[A] M` only by unfolding `ModuleCat.baseChange`, so `eq_self` does not apply to it. -/
@[simp]
theorem baseChange_obj_eq_iff {M : ModuleCat.{v} A} (x y : B ⊗[A] M) :
    @Eq ((baseChange A B).obj M) x y ↔ x = y :=
  Iff.rfl

/-- A composite `ψ ∘ φ` of functions, with `φ` defined on `(baseChange A B).obj M`, sends an
element `x` of `B ⊗[A] M` to `ψ (φ x)`.

This is `Function.comp_apply`, which `simp` does not apply here for the reason given in
`ModuleCat.baseChange_obj_eq_iff`. With it, `simp` evaluates the image of a composite
morphism `(baseChange A B).map (f ≫ g)` on `b ⊗ m`. -/
@[simp]
theorem baseChange_obj_comp_apply {M : ModuleCat.{v} A} {X Y : Sort*}
    (φ : (baseChange A B).obj M → X) (ψ : X → Y) (x : B ⊗[A] M) :
    (ψ ∘ φ) x = ψ (φ x) :=
  rfl

/-- The identity function of `(baseChange A B).obj M` sends an element `x` of `B ⊗[A] M` to `x`.

This is `id_eq`, which `simp` does not apply here for the reason given in
`ModuleCat.baseChange_obj_eq_iff`. With it, `simp` evaluates the image of an identity morphism
`(baseChange A B).map (𝟙 M)` on an element of `B ⊗[A] M`. -/
@[simp]
theorem baseChange_obj_id_apply {M : ModuleCat.{v} A} (x : B ⊗[A] M) :
    @id ((baseChange A B).obj M) x = x :=
  rfl

/-- A sum `x + y` of elements of `B ⊗[A] M`, taken in `(baseChange A B).obj M`, is their sum in
`B ⊗[A] M`.

When `x + y` is written where an element of `(baseChange A B).obj M` is expected, Lean forms it
with the addition of `B ⊗[A] M` but gives it the type of the object's carrier, as on the left.
No lemma about additive maps applies to that term; this lemma rewrites it to the sum on the right,
to which `ModuleCat.baseChange_obj_map_add` applies. -/
@[simp]
theorem baseChange_obj_add_eq_add {M : ModuleCat.{v} A} (x y : B ⊗[A] M) :
    @HAdd.hAdd (B ⊗[A] M) (B ⊗[A] M) ((baseChange A B).obj M) instHAdd x y =
      @HAdd.hAdd (B ⊗[A] M) (B ⊗[A] M) (B ⊗[A] M) instHAdd x y :=
  rfl

/-- The sum in the carrier of `(baseChange A B).obj M` of two elements `x` and `y` of `B ⊗[A] M`
is their sum in `B ⊗[A] M`.

`map_add` for a morphism into `(baseChange A B).obj M` gives such sums, for example of the images
of two pure tensors under `(baseChange A B).map f` once `ModuleCat.baseChange_map_tmul` has
evaluated them. This lemma writes them as sums in `B ⊗[A] M`, as
`ModuleCat.baseChange_obj_add_eq_add` writes the sums that Lean forms, so that `simp` can compare
the two. -/
@[simp]
theorem baseChange_obj_add_tensorProduct {M : ModuleCat.{v} A} (x y : B ⊗[A] M) :
    @HAdd.hAdd ((baseChange A B).obj M) ((baseChange A B).obj M) ((baseChange A B).obj M)
        instHAdd x y =
      @HAdd.hAdd (B ⊗[A] M) (B ⊗[A] M) (B ⊗[A] M) instHAdd x y :=
  rfl

/-- A scalar multiple `b • x` of an element `x` of `B ⊗[A] M`, taken in `(baseChange A B).obj M`,
is the scalar multiple in `B ⊗[A] M`. This is the analogue of `ModuleCat.baseChange_obj_add_eq_add`
for scalar multiplication by `B`. -/
@[simp]
theorem baseChange_obj_smul_eq_smul {M : ModuleCat.{v} A} (b : B) (x : B ⊗[A] M) :
    @HSMul.hSMul B (B ⊗[A] M) ((baseChange A B).obj M) instHSMul b x =
      @HSMul.hSMul B (B ⊗[A] M) (B ⊗[A] M) instHSMul b x :=
  rfl

/-- The scalar multiple in the carrier of `(baseChange A B).obj M` of an element `x` of
`B ⊗[A] M` is the scalar multiple in `B ⊗[A] M`. This is the analogue of
`ModuleCat.baseChange_obj_add_tensorProduct` for scalar multiplication by `B`. -/
@[simp]
theorem baseChange_obj_smul_tensorProduct {M : ModuleCat.{v} A} (b : B) (x : B ⊗[A] M) :
    @HSMul.hSMul B ((baseChange A B).obj M) ((baseChange A B).obj M) instHSMul b x =
      @HSMul.hSMul B (B ⊗[A] M) (B ⊗[A] M) instHSMul b x :=
  rfl

/-- A morphism `φ` out of `(baseChange A B).obj M` sends a sum `x + y` in `B ⊗[A] M` to
`φ x + φ y`.

This is `map_add`, which does not apply here since `x + y` is not formed in the carrier of
`(baseChange A B).obj M`. -/
@[simp]
theorem baseChange_obj_map_add {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) (x y : B ⊗[A] M) :
    φ (x + y) = φ x + φ y :=
  map_add φ.hom x y

/-- A morphism `φ` out of `(baseChange A B).obj M` sends a scalar multiple `b • x` in `B ⊗[A] M`
to `b • φ x`.

This is `map_smul`, which does not apply here for the reason given in
`ModuleCat.baseChange_obj_map_add`. -/
@[simp]
theorem baseChange_obj_map_smul {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) (b : B) (x : B ⊗[A] M) :
    φ (b • x) = b • φ x :=
  map_smul φ.hom b x

/-- The negation in the carrier of `(baseChange A B).obj M` of an element `x` of `B ⊗[A] M` is its
negation in `B ⊗[A] M`. This is the analogue of `ModuleCat.baseChange_obj_add_tensorProduct` for
negation. -/
@[simp]
theorem baseChange_obj_neg_tensorProduct {M : ModuleCat.{v} A} (x : B ⊗[A] M) :
    @Neg.neg ((baseChange A B).obj M) _ x = @Neg.neg (B ⊗[A] M) _ x :=
  rfl

/-- A morphism `φ` out of `(baseChange A B).obj M` sends the negation `-x` in `B ⊗[A] M` to
`-φ x`. This is `map_neg`, which does not apply here for the reason given in
`ModuleCat.baseChange_obj_map_add`. -/
@[simp]
theorem baseChange_obj_map_neg {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) (x : B ⊗[A] M) :
    φ (-x) = -φ x :=
  map_neg φ.hom x

/-- A difference `x - y` of elements of `B ⊗[A] M`, taken in `(baseChange A B).obj M`, is their
difference in `B ⊗[A] M`. This is the analogue of `ModuleCat.baseChange_obj_add_eq_add` for
subtraction. -/
@[simp]
theorem baseChange_obj_sub_eq_sub {M : ModuleCat.{v} A} (x y : B ⊗[A] M) :
    @HSub.hSub (B ⊗[A] M) (B ⊗[A] M) ((baseChange A B).obj M) instHSub x y =
      @HSub.hSub (B ⊗[A] M) (B ⊗[A] M) (B ⊗[A] M) instHSub x y :=
  rfl

/-- The difference in the carrier of `(baseChange A B).obj M` of two elements `x` and `y` of
`B ⊗[A] M` is their difference in `B ⊗[A] M`. This is the analogue of
`ModuleCat.baseChange_obj_add_tensorProduct` for subtraction. -/
@[simp]
theorem baseChange_obj_sub_tensorProduct {M : ModuleCat.{v} A} (x y : B ⊗[A] M) :
    @HSub.hSub ((baseChange A B).obj M) ((baseChange A B).obj M) ((baseChange A B).obj M)
        instHSub x y =
      @HSub.hSub (B ⊗[A] M) (B ⊗[A] M) (B ⊗[A] M) instHSub x y :=
  rfl

/-- A morphism `φ` out of `(baseChange A B).obj M` sends a difference `x - y` in `B ⊗[A] M` to
`φ x - φ y`. This is `map_sub`, which does not apply here for the reason given in
`ModuleCat.baseChange_obj_map_add`. -/
@[simp]
theorem baseChange_obj_map_sub {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) (x y : B ⊗[A] M) :
    φ (x - y) = φ x - φ y :=
  map_sub φ.hom x y

/-- The multiple `k • x` by `k : ℕ`, in the carrier of `(baseChange A B).obj M`, of an element `x`
of `B ⊗[A] M` is the multiple in `B ⊗[A] M`. This is the analogue of
`ModuleCat.baseChange_obj_add_tensorProduct` for multiples by natural numbers. -/
@[simp]
theorem baseChange_obj_nsmul_tensorProduct {M : ModuleCat.{v} A} (k : ℕ) (x : B ⊗[A] M) :
    @HSMul.hSMul ℕ ((baseChange A B).obj M) ((baseChange A B).obj M) instHSMul k x =
      @HSMul.hSMul ℕ (B ⊗[A] M) (B ⊗[A] M) instHSMul k x :=
  rfl

/-- A morphism `φ` out of `(baseChange A B).obj M` sends the multiple `k • x` by `k : ℕ` in
`B ⊗[A] M` to `k • φ x`. This is `map_nsmul`, which does not apply here for the reason given in
`ModuleCat.baseChange_obj_map_add`. -/
@[simp]
theorem baseChange_obj_map_nsmul {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) (k : ℕ) (x : B ⊗[A] M) :
    φ (k • x) = k • φ x :=
  map_nsmul φ.hom k x

/-- The multiple `k • x` by `k : ℤ`, in the carrier of `(baseChange A B).obj M`, of an element `x`
of `B ⊗[A] M` is the multiple in `B ⊗[A] M`. This is the analogue of
`ModuleCat.baseChange_obj_add_tensorProduct` for multiples by integers. -/
@[simp]
theorem baseChange_obj_zsmul_tensorProduct {M : ModuleCat.{v} A} (k : ℤ) (x : B ⊗[A] M) :
    @HSMul.hSMul ℤ ((baseChange A B).obj M) ((baseChange A B).obj M) instHSMul k x =
      @HSMul.hSMul ℤ (B ⊗[A] M) (B ⊗[A] M) instHSMul k x :=
  rfl

/-- A morphism `φ` out of `(baseChange A B).obj M` sends the multiple `k • x` by `k : ℤ` in
`B ⊗[A] M` to `k • φ x`. This is `map_zsmul`, which does not apply here for the reason given in
`ModuleCat.baseChange_obj_map_add`. -/
@[simp]
theorem baseChange_obj_map_zsmul {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) (k : ℤ) (x : B ⊗[A] M) :
    φ (k • x) = k • φ x :=
  map_zsmul φ.hom k x

/-- A finite sum, in the carrier of `(baseChange A B).obj M`, of a family `g` of elements of
`B ⊗[A] M` is its sum in `B ⊗[A] M`.

Lean forms a sum `∑ i ∈ s, g i` written where an element of `(baseChange A B).obj M` is expected
in that carrier, and `map_sum` for a morphism into `(baseChange A B).obj M` gives such sums too.
This lemma writes both as sums in `B ⊗[A] M`, to which `ModuleCat.baseChange_obj_map_sum`
applies. -/
@[simp]
theorem baseChange_obj_sum_eq_sum {M : ModuleCat.{v} A} {ι : Type*} (s : Finset ι)
    (g : ι → B ⊗[A] M) :
    @Finset.sum ι ((baseChange A B).obj M) _ s g = @Finset.sum ι (B ⊗[A] M) _ s g :=
  rfl

/-- A morphism `φ` out of `(baseChange A B).obj M` sends a finite sum `∑ i ∈ s, g i` in
`B ⊗[A] M` to `∑ i ∈ s, φ (g i)`. This is `map_sum`, which does not apply here for the reason
given in `ModuleCat.baseChange_obj_map_add`. -/
@[simp]
theorem baseChange_obj_map_sum {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) {ι : Type*} (s : Finset ι) (g : ι → B ⊗[A] M) :
    φ (∑ i ∈ s, g i : B ⊗[A] M) = ∑ i ∈ s, φ (g i) :=
  map_sum φ.hom g s

/-- A scalar multiple `a • x` by `a : A` of an element `x` of `B ⊗[A] M`, taken in
`(baseChange A B).obj M`, is the scalar multiple in `B ⊗[A] M`. This is the analogue of
`ModuleCat.baseChange_obj_smul_eq_smul` for scalar multiplication by `A`, which the carrier of
`(baseChange A B).obj M`, a `B`-module, does not have. -/
@[simp]
theorem baseChange_obj_smul_eq_smul_of_tower {M : ModuleCat.{v} A} (a : A) (x : B ⊗[A] M) :
    @HSMul.hSMul A (B ⊗[A] M) ((baseChange A B).obj M) instHSMul a x =
      @HSMul.hSMul A (B ⊗[A] M) (B ⊗[A] M) instHSMul a x :=
  rfl

/-- A morphism `φ` out of `(baseChange A B).obj M` sends a scalar multiple `a • x` by `a : A` in
`B ⊗[A] M` to `algebraMap A B a • φ x`. This is `map_smul` for the scalar `algebraMap A B a`,
whose action on `B ⊗[A] M` is that of `a`. -/
@[simp]
theorem baseChange_obj_map_smul_eq_algebraMap_smul {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) (a : A) (x : B ⊗[A] M) :
    φ (a • x) = algebraMap A B a • φ x := by
  rw [← algebraMap_smul B a x]
  exact map_smul φ.hom _ x

/-- A morphism `φ` out of `(baseChange A B).obj M` sends the `0` of `B ⊗[A] M` to `0`. This is
`map_zero`, which does not apply here for the reason given in `ModuleCat.baseChange_obj_map_add`;
`simp` produces this `0` when it cancels a difference, a sum or an `A`-scalar multiple of
elements of `B ⊗[A] M`. -/
@[simp]
theorem baseChange_obj_map_zero {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) :
    φ (0 : B ⊗[A] M) = 0 :=
  map_zero φ.hom

instance : (baseChange.{u, v, w} A B).Additive where
  map_add := hom_ext (LinearMap.baseChange_add _ _)

variable (A B)

/-- Base change to `B` is naturally isomorphic to Mathlib's extension of scalars along
`algebraMap A B`: on an `A`-module `M`, its component is the inverse of
`ModuleCat.extendScalarsAlgebraMapIso M`, which sends `b ⊗ m` to `b ⊗ m`. -/
def baseChangeIsoExtendScalars :
    baseChange.{u, v, w} A B ≅ extendScalars (algebraMap A B) :=
  NatIso.ofComponents (fun M ↦ (extendScalarsAlgebraMapIso M).symm) fun f ↦ by
    have h := extendScalarsAlgebraMapIso_inv_naturality (S := B) f
    rw [← baseChange_map_ofHom, ofHom_hom] at h
    rw [Iso.symm_hom, Iso.symm_hom]
    -- `h` is the goal, with the objects `of B (B ⊗[A] M)` in place of `(baseChange A B).obj M`.
    exact h

/-- The component of `ModuleCat.baseChangeIsoExtendScalars` at `M` is the inverse of
`ModuleCat.extendScalarsAlgebraMapIso M`. -/
theorem baseChangeIsoExtendScalars_hom_app (M : ModuleCat.{v} A) :
    (baseChangeIsoExtendScalars A B).hom.app M = (extendScalarsAlgebraMapIso M).inv :=
  (rfl)

/-- The component of the inverse of `ModuleCat.baseChangeIsoExtendScalars` at `M` is
`ModuleCat.extendScalarsAlgebraMapIso M`. -/
theorem baseChangeIsoExtendScalars_inv_app (M : ModuleCat.{v} A) :
    (baseChangeIsoExtendScalars A B).inv.app M = (extendScalarsAlgebraMapIso M).hom :=
  (rfl)

/-- `ModuleCat.baseChangeIsoExtendScalars` sends `b ⊗ m` in `B ⊗[A] M` to `b ⊗ m` in the extension
of scalars of `M`. -/
@[simp]
theorem baseChangeIsoExtendScalars_hom_app_tmul (M : ModuleCat.{v} A) (b : B) (m : M) :
    (baseChangeIsoExtendScalars A B).hom.app M (b ⊗ₜ m) = b ⊗ₜ[A, algebraMap A B] m :=
  extendScalarsAlgebraMapIso_inv_tmul M b m

/-- The inverse of `ModuleCat.baseChangeIsoExtendScalars` sends `b ⊗ m` in the extension of scalars
of `M` to `b ⊗ m` in `B ⊗[A] M`. -/
@[simp]
theorem baseChangeIsoExtendScalars_inv_app_tmul (M : ModuleCat.{v} A) (b : B) (m : M) :
    (baseChangeIsoExtendScalars A B).inv.app M (b ⊗ₜ[A, algebraMap A B] m) =
      (b ⊗ₜ[A] m : B ⊗[A] M) :=
  extendScalarsAlgebraMapIso_hom_tmul M b m

/-- Base change to an `A`-algebra `B` is left adjoint to restriction of scalars along
`algebraMap A B`. -/
def baseChangeRestrictScalarsAdj :
    baseChange.{u, max v w, w} A B ⊣ restrictScalars.{max v w} (algebraMap A B) :=
  (extendRestrictScalarsAdj (algebraMap A B)).ofNatIsoLeft (baseChangeIsoExtendScalars A B).symm

variable {A B}

/-- The bijection of `ModuleCat.baseChangeRestrictScalarsAdj` sends a `B`-linear map
`φ : B ⊗[A] M → N` to the `A`-linear map `m ↦ φ (1 ⊗ m)`. -/
theorem baseChangeRestrictScalarsAdj_homEquiv_apply {M : ModuleCat.{max v w} A}
    {N : ModuleCat.{max v w} B} (φ : (baseChange A B).obj M ⟶ N) (m : M) :
    (baseChangeRestrictScalarsAdj A B).homEquiv _ _ φ m = φ ((1 : B) ⊗ₜ m) := by
  simp only [baseChangeRestrictScalarsAdj, Adjunction.homEquiv_ofNatIsoLeft_apply,
    extendRestrictScalarsAdj_homEquiv_apply, Iso.symm_hom]
  -- `ConcreteCategory.comp_apply` does not fire here: the `1` that Mathlib's lemma leaves lies in
  -- the restriction of scalars of `B`, so the composite is applied to it by unfolding.
  exact congr_arg φ.hom (baseChangeIsoExtendScalars_inv_app_tmul A B M 1 m)

/-- The unit of `ModuleCat.baseChangeRestrictScalarsAdj` sends `m` to `1 ⊗ m`. -/
theorem baseChangeRestrictScalarsAdj_unit_app_apply (M : ModuleCat.{max v w} A) (m : M) :
    (baseChangeRestrictScalarsAdj A B).unit.app M m = ((1 : B) ⊗ₜ[A] m : B ⊗[A] M) := by
  simp only [baseChangeRestrictScalarsAdj, Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerRight_app, ConcreteCategory.comp_apply, extendRestrictScalarsAdj_unit_app_apply,
    Iso.symm_hom]
  -- As above, `restrictScalars.map_apply` does not fire on this element; the map of a morphism
  -- under restriction of scalars is the same function by unfolding.
  exact baseChangeIsoExtendScalars_inv_app_tmul A B M 1 m

/-- The counit of `ModuleCat.baseChangeRestrictScalarsAdj` sends `b ⊗ n` to `b • n`.

The source and target of the counit are given explicitly, in the form that `simp` puts them in, so
that the left-hand side is in simp normal form. -/
@[simp]
theorem baseChangeRestrictScalarsAdj_counit_app_apply_tmul (N : ModuleCat.{max v w} B) (b : B)
    (n : N) :
    ConcreteCategory.hom (X := (baseChange A B).obj ((restrictScalars (algebraMap A B)).obj N))
      (Y := N) ((baseChangeRestrictScalarsAdj A B).counit.app N) (b ⊗ₜ[A] n) = b • n := by
  simp only [baseChangeRestrictScalarsAdj, Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerLeft_app, Iso.symm_inv]
  -- As above, the composite is applied to `b ⊗ n` by unfolding.
  exact (congr_arg ((extendRestrictScalarsAdj (algebraMap A B)).counit.app N).hom
    (baseChangeIsoExtendScalars_hom_app_tmul A B _ b n)).trans
    (ExtendRestrictScalarsAdj.Counit.map_hom_apply ..)

/-- The counit of `ModuleCat.baseChangeRestrictScalarsAdj` sends `b ⊗ n` to `b • n`, for `n` taken
in the restriction of scalars of `N`.

This is `ModuleCat.baseChangeRestrictScalarsAdj_counit_app_apply_tmul` for the pure tensors whose
second factor has the type of the carrier of `(restrictScalars (algebraMap A B)).obj N`, which is
that of `N` only by unfolding. Pure tensors of this form arise from sums: Lean elaborates each
summand of `b ⊗ₜ n + b' ⊗ₜ n'` without the expected type, so `n` and `n'` must already have that
type, and `map_add` then leaves the counit applied to `b ⊗ₜ n` and to `b' ⊗ₜ n'`. Its right-hand
side has the form of Tau Ceti's `ModuleCat.extendRestrictScalarsAdj_counit_app_apply_tmul`. -/
@[simp]
theorem baseChangeRestrictScalarsAdj_counit_app_apply_tmul_restrictScalars
    (N : ModuleCat.{max v w} B) (b : B) (n : (restrictScalars (algebraMap A B)).obj N) :
    ConcreteCategory.hom (X := (baseChange A B).obj ((restrictScalars (algebraMap A B)).obj N))
      (Y := N) ((baseChangeRestrictScalarsAdj A B).counit.app N) (b ⊗ₜ[A] n) =
      b • (show N from n) :=
  baseChangeRestrictScalarsAdj_counit_app_apply_tmul N b n

instance : (baseChange.{u, max v w, w} A B).IsLeftAdjoint :=
  (baseChangeRestrictScalarsAdj A B).isLeftAdjoint

end ModuleCat

end

end
