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

Mathlib's `ModuleCat.extendScalars` along `algebraMap A B` gives the same modules up to Tau Ceti's
isomorphism `ModuleCat.extendScalarsAlgebraMapIso`, but its tensor product is taken over the
`A`-module structure `Module.compHom` of `B`, so its modules are not `ModuleCat.of B (B ⊗[A] M)`
by unfolding. With this functor, they are, so that lemmas about `LinearMap.baseChange` apply to
its morphisms directly.

The functor is reducible, so that the carrier of `(baseChange A B).obj M` is `B ⊗[A] M` at reducible
transparency. `simp` then treats elements of these modules as elements of the tensor product: it
evaluates `(baseChange A B).map f (b ⊗ₜ m)`, also for a composite `f ≫ g`, by
`LinearMap.baseChange_tmul`, and closes the equations that result. For the same reason, a `simp`
lemma about the linear map of a morphism out of or into `(baseChange A B).obj M` states the type
of that map with `B ⊗[A] M` in place of the object, since this is the form in which `simp` looks
it up.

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
@[simps obj]
abbrev baseChange : ModuleCat.{v} A ⥤ ModuleCat.{max v w} B where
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
theorem baseChange_map_tmul {M N : ModuleCat.{v} A} (f : M ⟶ N) (b : B) (m : M) :
    (baseChange A B).map f (b ⊗ₜ m) = b ⊗ₜ f m :=
  LinearMap.baseChange_tmul ..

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
of scalars of `M`.

The types of the linear map and of its argument are given as `simp` puts them, with `B ⊗[A] M` in
place of the object `(baseChange A B).obj M`, so that `simp` finds the lemma. -/
@[simp]
theorem baseChangeIsoExtendScalars_hom_app_tmul (M : ModuleCat.{v} A) (b : B) (m : M) :
    DFunLike.coe (F := B ⊗[A] M →ₗ[B] (extendScalars (algebraMap A B)).obj M) (α := B ⊗[A] M)
      ((baseChangeIsoExtendScalars A B).hom.app M).hom (b ⊗ₜ m) = b ⊗ₜ[A, algebraMap A B] m :=
  extendScalarsAlgebraMapIso_inv_tmul M b m

/-- The inverse of `ModuleCat.baseChangeIsoExtendScalars` sends `b ⊗ m` in the extension of scalars
of `M` to `b ⊗ m` in `B ⊗[A] M`.

The types are given explicitly for the same reason as in
`ModuleCat.baseChangeIsoExtendScalars_hom_app_tmul`. -/
@[simp]
theorem baseChangeIsoExtendScalars_inv_app_tmul (M : ModuleCat.{v} A) (b : B) (m : M) :
    DFunLike.coe (F := (extendScalars (algebraMap A B)).obj M →ₗ[B] B ⊗[A] M)
      (α := (extendScalars (algebraMap A B)).obj M) ((baseChangeIsoExtendScalars A B).inv.app M).hom
      (b ⊗ₜ[A, algebraMap A B] m) = (b ⊗ₜ[A] m : B ⊗[A] M) :=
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
  rw [baseChangeRestrictScalarsAdj, Adjunction.homEquiv_ofNatIsoLeft_apply,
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

The types of the linear map and of its argument are given as `simp` puts them, with the tensor
product in place of the object `(baseChange A B).obj _`, so that `simp` finds the lemma. -/
@[simp]
theorem baseChangeRestrictScalarsAdj_counit_app_apply_tmul (N : ModuleCat.{max v w} B) (b : B)
    (n : N) :
    DFunLike.coe (F := B ⊗[A] (restrictScalars (algebraMap A B)).obj N →ₗ[B] N)
      (α := B ⊗[A] (restrictScalars (algebraMap A B)).obj N)
      ((baseChangeRestrictScalarsAdj A B).counit.app N).hom (b ⊗ₜ[A] n) = b • n := by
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
