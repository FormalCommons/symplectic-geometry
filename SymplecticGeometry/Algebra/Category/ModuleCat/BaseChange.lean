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
composites and of identities on such elements. They do not make `map_add` or `map_smul` apply
to a sum or a scalar multiple formed in `B ⊗[A] M` and taken in the carrier.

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
`Functor.IsLeftAdjoint`.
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

instance : (baseChange.{u, max v w, w} A B).IsLeftAdjoint :=
  (baseChangeRestrictScalarsAdj A B).isLeftAdjoint

end ModuleCat

end

end
