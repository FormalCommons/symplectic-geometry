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
a linear map `f` to its base change `f.baseChange B`. It is additive.

Mathlib's `ModuleCat.extendScalars` along `algebraMap A B` gives the same modules up to Tau Ceti's
isomorphism `ModuleCat.extendScalarsAlgebraMapIso`, but its tensor product is taken over the
`A`-module structure `Module.compHom` of `B`, so its modules are not `ModuleCat.of B (B ⊗[A] M)`
by unfolding. With this functor, they are, so that lemmas about `LinearMap.baseChange` apply to
its morphisms directly.

`ModuleCat.baseChangeIsoExtendScalars` is the natural isomorphism between the two functors, made
of the inverses of `ModuleCat.extendScalarsAlgebraMapIso`, and
`ModuleCat.baseChangeRestrictScalarsAdj` is the adjunction between base change and restriction of
scalars that it carries over from Mathlib's `ModuleCat.extendRestrictScalarsAdj`.
-/

public section

noncomputable section

open CategoryTheory

open scoped TensorProduct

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
@[simp]
theorem hom_baseChange_map {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    ((baseChange A B).map f).hom = f.hom.baseChange B :=
  (rfl)

/-- `ModuleCat.baseChange` sends the morphism of a linear map `f` to the morphism of the base change
of `f`. -/
theorem baseChange_map_ofHom {M N : Type v} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (f : M →ₗ[A] N) :
    (baseChange A B).map (ofHom f) = ofHom (f.baseChange B) :=
  (rfl)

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
@[simp]
theorem baseChangeIsoExtendScalars_hom_app (M : ModuleCat.{v} A) :
    (baseChangeIsoExtendScalars A B).hom.app M = (extendScalarsAlgebraMapIso M).inv :=
  (rfl)

/-- The component of the inverse of `ModuleCat.baseChangeIsoExtendScalars` at `M` is
`ModuleCat.extendScalarsAlgebraMapIso M`. -/
@[simp]
theorem baseChangeIsoExtendScalars_inv_app (M : ModuleCat.{v} A) :
    (baseChangeIsoExtendScalars A B).inv.app M = (extendScalarsAlgebraMapIso M).hom :=
  (rfl)

/-- Base change to an `A`-algebra `B` is left adjoint to restriction of scalars along
`algebraMap A B`. -/
def baseChangeRestrictScalarsAdj :
    baseChange.{u, max v w, w} A B ⊣ restrictScalars.{max v w} (algebraMap A B) :=
  (extendRestrictScalarsAdj (algebraMap A B)).ofNatIsoLeft (baseChangeIsoExtendScalars A B).symm

end ModuleCat

end

end
