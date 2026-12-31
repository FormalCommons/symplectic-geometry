/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import SymplecticGeometry.LinearAlgebra.TensorProduct.Basis
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic

/-!
# The orientation line over a commutative ring is the monoidal unit

For a finite-dimensional real normed space `V` and a commutative ring `k`, the scalar extension
`k ⊗ o_V` of the integral orientation module of `V` is free of rank one over `k`, with basis the
scalar extension of Tau Ceti's `TauCeti.orientationModuleBasis`, the generator selected by the
identity chart of `V`. This file records the resulting isomorphism with the monoidal unit `k` of
`ModuleCat k`. Unlike Tau Ceti's `Orientation.baseChangeOrientationModuleEquiv`, it needs no
chosen orientation of `V`: it is the library's `Module.Basis.baseChangeEquivSelf` for that
generator, and its lemmas are derived from the general ones.

## Main declarations

* `TauCeti.baseChangeOrientationModuleEquivSelf`: the linear equivalence `k ⊗ o_V ≃ k`, which
  sends `c ⊗ g` to `c`.
* `TauCeti.baseChangeOrientationModuleIsoUnit`: the same map as an isomorphism from `k ⊗ o_V`
  to `ModuleCat.of k k`, which is `𝟙_ (ModuleCat k)` by definition, with its `hom` and `inv`
  lemmas.
* `TauCeti.baseChangeOrientationModuleIsoUnit_hom_comp_ofHom_toSpanSingleton`: a `k`-linear map
  `f` out of `k ⊗ o_V` is this isomorphism followed by `c ↦ c • f (1 ⊗ g)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 4.1][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w

namespace TauCeti

variable (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (k : Type w) [CommRing k]

/-- **The coordinate of the orientation line.** Over a commutative ring `k`, the scalar
extension `k ⊗ o_V` of the orientation module of `V`, with `V` real, normed and of finite
dimension, is identified with `k` by the coordinate in the basis `1 ⊗ g`, for the generator `g`
selected by the identity chart (`TauCeti.orientationModuleBasis`): this is
`Module.Basis.baseChangeEquivSelf` for that generator. -/
def baseChangeOrientationModuleEquivSelf : k ⊗[ℤ] orientationModule V ≃ₗ[k] k :=
  (orientationModuleBasis V).baseChangeEquivSelf k

theorem baseChangeOrientationModuleEquivSelf_def :
    baseChangeOrientationModuleEquivSelf V k = (orientationModuleBasis V).baseChangeEquivSelf k :=
  (rfl)

/-- The coordinate `TauCeti.baseChangeOrientationModuleEquivSelf` sends `c ⊗ g` to `c`, for the
generator `g` of the orientation module selected by the identity chart. -/
@[simp]
theorem baseChangeOrientationModuleEquivSelf_apply_tmul (c : k) :
    baseChangeOrientationModuleEquivSelf V k (c ⊗ₜ orientationModuleBasis V ()) = c := by
  rw [baseChangeOrientationModuleEquivSelf_def, Module.Basis.baseChangeEquivSelf_apply_tmul]

/-- The inverse of `TauCeti.baseChangeOrientationModuleEquivSelf` sends `c` to `c ⊗ g`, for the
generator `g` of the orientation module selected by the identity chart. -/
@[simp]
theorem baseChangeOrientationModuleEquivSelf_symm_apply (c : k) :
    (baseChangeOrientationModuleEquivSelf V k).symm c = c ⊗ₜ orientationModuleBasis V () := by
  rw [baseChangeOrientationModuleEquivSelf_def, Module.Basis.baseChangeEquivSelf_symm_apply]

/-- Every element `x` of `k ⊗ o_V` is its coordinate `TauCeti.baseChangeOrientationModuleEquivSelf`
times `1 ⊗ g`, for the generator `g` of the orientation module selected by the identity chart. -/
theorem baseChangeOrientationModuleEquivSelf_smul_one_tmul (x : k ⊗[ℤ] orientationModule V) :
    baseChangeOrientationModuleEquivSelf V k x • ((1 : k) ⊗ₜ orientationModuleBasis V ()) = x := by
  rw [baseChangeOrientationModuleEquivSelf_def, Module.Basis.baseChangeEquivSelf_smul_one_tmul]

/-- A `k`-linear map `f` out of `k ⊗ o_V` sends `x` to its coordinate
`TauCeti.baseChangeOrientationModuleEquivSelf` times `f (1 ⊗ g)`, for the generator `g` of the
orientation module selected by the identity chart. -/
theorem baseChangeOrientationModuleEquivSelf_smul_map_one_tmul {M G : Type*} [AddCommGroup M]
    [Module k M] [FunLike G (k ⊗[ℤ] orientationModule V) M]
    [LinearMapClass G k (k ⊗[ℤ] orientationModule V) M] (f : G) (x : k ⊗[ℤ] orientationModule V) :
    baseChangeOrientationModuleEquivSelf V k x • f ((1 : k) ⊗ₜ orientationModuleBasis V ()) =
      f x := by
  rw [baseChangeOrientationModuleEquivSelf_def, Module.Basis.baseChangeEquivSelf_smul_map_one_tmul]

/-- A `k`-linear map `f` out of `k ⊗ o_V` is the coordinate
`TauCeti.baseChangeOrientationModuleEquivSelf` followed by `c ↦ c • f (1 ⊗ g)`, for the generator
`g` of the orientation module selected by the identity chart. -/
theorem toSpanSingleton_comp_baseChangeOrientationModuleEquivSelf {M : Type*} [AddCommGroup M]
    [Module k M] (f : k ⊗[ℤ] orientationModule V →ₗ[k] M) :
    LinearMap.toSpanSingleton k M (f ((1 : k) ⊗ₜ orientationModuleBasis V ())) ∘ₗ
        (baseChangeOrientationModuleEquivSelf V k).toLinearMap = f := by
  rw [baseChangeOrientationModuleEquivSelf_def,
    Module.Basis.toSpanSingleton_comp_baseChangeEquivSelf]

/-- **The orientation line is the monoidal unit.** Over a commutative ring `k`, the scalar
extension `k ⊗ o_V` of the orientation module of `V` is isomorphic to the unit `k` of
`ModuleCat k`, by the coordinate `TauCeti.baseChangeOrientationModuleEquivSelf`.

The target is written `ModuleCat.of k k`, which is `𝟙_ (ModuleCat k)` by definition, so that the
`hom` and `inv` lemmas below are usable by `simp`; the isomorphism can be passed where an
isomorphism with `𝟙_ (ModuleCat k)` is expected. -/
def baseChangeOrientationModuleIsoUnit :
    ModuleCat.of k (k ⊗[ℤ] orientationModule V) ≅ ModuleCat.of k k :=
  (baseChangeOrientationModuleEquivSelf V k).toModuleIso

/-- The forward map of `TauCeti.baseChangeOrientationModuleIsoUnit` is the coordinate
`TauCeti.baseChangeOrientationModuleEquivSelf`, so it sends `c ⊗ g` to `c`. -/
@[simp]
theorem baseChangeOrientationModuleIsoUnit_hom :
    (baseChangeOrientationModuleIsoUnit V k).hom =
      ModuleCat.ofHom (baseChangeOrientationModuleEquivSelf V k).toLinearMap := by
  rw [baseChangeOrientationModuleIsoUnit, LinearEquiv.toModuleIso_hom]

/-- The inverse map of `TauCeti.baseChangeOrientationModuleIsoUnit` is the inverse of the
coordinate `TauCeti.baseChangeOrientationModuleEquivSelf`, so it sends `c` to `c ⊗ g`. -/
@[simp]
theorem baseChangeOrientationModuleIsoUnit_inv :
    (baseChangeOrientationModuleIsoUnit V k).inv =
      ModuleCat.ofHom (baseChangeOrientationModuleEquivSelf V k).symm.toLinearMap := by
  rw [baseChangeOrientationModuleIsoUnit, LinearEquiv.toModuleIso_inv]

/-- A morphism of `ModuleCat k` given by a `k`-linear map `f` out of `k ⊗ o_V` is
`TauCeti.baseChangeOrientationModuleIsoUnit` followed by `c ↦ c • f (1 ⊗ g)`, for the generator
`g` of the orientation module selected by the identity chart. -/
theorem baseChangeOrientationModuleIsoUnit_hom_comp_ofHom_toSpanSingleton {M : Type w}
    [AddCommGroup M] [Module k M] (f : k ⊗[ℤ] orientationModule V →ₗ[k] M) :
    (baseChangeOrientationModuleIsoUnit V k).hom ≫
        ModuleCat.ofHom
          (LinearMap.toSpanSingleton k M (f ((1 : k) ⊗ₜ orientationModuleBasis V ()))) =
      ModuleCat.ofHom f := by
  rw [baseChangeOrientationModuleIsoUnit_hom, ← ModuleCat.ofHom_comp,
    toSpanSingleton_comp_baseChangeOrientationModuleEquivSelf]

end TauCeti

end
