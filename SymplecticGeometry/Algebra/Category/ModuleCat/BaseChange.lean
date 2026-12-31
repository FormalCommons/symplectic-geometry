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

The functor is a definition marked `instance_reducible`: Lean unfolds it when it unifies
instances, but not at reducible transparency. So `simp` keeps `(baseChange A B).map f`, and the
lemmas about functors and natural transformations, such as `Functor.map_comp`, `Functor.map_zero`
and naturality, apply to it under `simp` and `rw`. Yet the instances of the carrier of
`(baseChange A B).obj M` agree with those of `B ⊗[A] M` at instance transparency, so the generic
lemmas `map_add`, `map_sub`, `map_neg`, `map_zero`, `map_sum`, `map_nsmul`, `map_zsmul` and
`map_smul` apply to morphisms out of `(baseChange A B).obj M`, also where Lean forms a combination
of elements of `B ⊗[A] M` with the operations of `B ⊗[A] M` but gives it the carrier as type. So
`simp` evaluates `(baseChange A B).map f`, and every morphism out of `(baseChange A B).obj M`, on
sums, differences, negations, multiples and finite sums of pure tensors without a lemma for each
operation. A morphism `φ` sends a scalar multiple `a • x` by `a : A` to `algebraMap A B a • φ x`,
since a `B`-module need not have an action of `A`
(`ModuleCat.baseChange_obj_map_smul_eq_algebraMap_smul`).

In the types of the terms it visits, `simp` writes `(baseChange A B).obj M` as `of B (B ⊗[A] M)`
(`ModuleCat.baseChange_obj`), whose carrier is `B ⊗[A] M` by reduction. A `simp` lemma that
applies a morphism out of or into `(baseChange A B).obj M` to an element therefore gives the
type of the linear map explicitly, with `B ⊗[A] M` in place of the carrier, so that `simp` finds
it: so do `ModuleCat.baseChange_map_tmul`, `ModuleCat.baseChange_obj_map_smul_eq_algebraMap_smul`
and the lemmas below on the isomorphism with extension of scalars and on the counit. `rw` uses
them too. Since their types match only after that rewriting, `simp only` needs
`ModuleCat.baseChange_obj` listed next to them to use them on a goal written with
`(baseChange A B).obj M`. The counit lemmas also need `Functor.comp_obj`, since the source of the
counit at `N` is `(restrictScalars (algebraMap A B) ⋙ baseChange A B).obj N`.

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
@[expose, instance_reducible, simps obj]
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

/-- The image of a morphism `f` under `ModuleCat.baseChange` sends `b ⊗ m` to `b ⊗ f m`.

The type of the linear map is given explicitly, as `B ⊗[A] M →ₗ[B] B ⊗[A] N`, so that `simp`
finds the lemma once it has written the objects as `of B (B ⊗[A] _)`. -/
@[simp]
theorem baseChange_map_tmul {M N : ModuleCat.{v} A} (f : M ⟶ N) (b : B) (m : M) :
    DFunLike.coe (F := B ⊗[A] M →ₗ[B] B ⊗[A] N) (ConcreteCategory.hom ((baseChange A B).map f))
      (b ⊗ₜ m) = b ⊗ₜ f m :=
  LinearMap.baseChange_tmul ..

/-- A morphism `φ` out of `(baseChange A B).obj M` sends a scalar multiple `a • x` by `a : A` in
`B ⊗[A] M` to `algebraMap A B a • φ x`. This is `map_smul` for the scalar `algebraMap A B a`,
whose action on `B ⊗[A] M` is that of `a`; it is needed since the target of `φ`, a `B`-module,
need not have an action of `A`.

The type of the linear map of `φ` is given explicitly, as `B ⊗[A] M →ₗ[B] N`, so that `simp`
finds the lemma. -/
@[simp]
theorem baseChange_obj_map_smul_eq_algebraMap_smul {M : ModuleCat.{v} A} {N : ModuleCat.{max v w} B}
    (φ : (baseChange A B).obj M ⟶ N) (a : A) (x : B ⊗[A] M) :
    DFunLike.coe (F := B ⊗[A] M →ₗ[B] N) (ConcreteCategory.hom φ) (a • x) =
      algebraMap A B a • φ x := by
  rw [← algebraMap_smul B a x]
  exact map_smul φ.hom _ x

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

The type of the linear map is given explicitly, so that `simp` finds the lemma. -/
-- The equation is stated at the type of the right side, the tensor product over `A` with `B` an
-- `A`-module through `algebraMap A B`: the left side lies in the extension of scalars of `M`,
-- which is that tensor product only up to unfolding, and `simp` needs the two types to agree
-- reducibly to close the goal.
@[simp]
theorem baseChangeIsoExtendScalars_hom_app_tmul (M : ModuleCat.{v} A) (b : B) (m : M) :
    Eq (α := @TensorProduct A _ B M _ _ (Module.compHom B (algebraMap A B)) _)
      (DFunLike.coe (F := B ⊗[A] M →ₗ[B] (extendScalars (algebraMap A B)).obj M)
        (ConcreteCategory.hom ((baseChangeIsoExtendScalars A B).hom.app M)) (b ⊗ₜ m))
      (b ⊗ₜ[A, algebraMap A B] m) :=
  extendScalarsAlgebraMapIso_inv_tmul M b m

/-- The inverse of `ModuleCat.baseChangeIsoExtendScalars` sends `b ⊗ m` in the extension of scalars
of `M` to `b ⊗ m` in `B ⊗[A] M`.

The types of the linear map and of its argument are given explicitly, so that `simp` finds the
lemma: without the second, Lean would take the type of `b ⊗ m` as that of the argument. -/
@[simp]
theorem baseChangeIsoExtendScalars_inv_app_tmul (M : ModuleCat.{v} A) (b : B) (m : M) :
    DFunLike.coe (F := (extendScalars (algebraMap A B)).obj M →ₗ[B] B ⊗[A] M)
      (α := (extendScalars (algebraMap A B)).obj M)
      (ConcreteCategory.hom ((baseChangeIsoExtendScalars A B).inv.app M))
      (b ⊗ₜ[A, algebraMap A B] m) = b ⊗ₜ[A] m :=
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

The type of the linear map is given explicitly, as
`B ⊗[A] (restrictScalars (algebraMap A B)).obj N →ₗ[B] N`, so that `simp` finds the lemma.
Where the counit is applied to `b ⊗ₜ n` for `n` in `N`, Lean elaborates `b ⊗ₜ n` as a pure tensor
whose second factor has the type of the carrier of `(restrictScalars (algebraMap A B)).obj N`, as
on the left. -/
@[simp]
theorem baseChangeRestrictScalarsAdj_counit_app_apply_tmul (N : ModuleCat.{max v w} B) (b : B)
    (n : N) :
    DFunLike.coe (F := B ⊗[A] (restrictScalars (algebraMap A B)).obj N →ₗ[B] N)
      (ConcreteCategory.hom ((baseChangeRestrictScalarsAdj A B).counit.app N))
      (TensorProduct.tmul A (N := (restrictScalars (algebraMap A B)).obj N) b n) = b • n := by
  simp only [baseChangeRestrictScalarsAdj, Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerLeft_app, Iso.symm_inv]
  -- As above, the composite is applied to `b ⊗ n` by unfolding.
  exact (congr_arg ((extendRestrictScalarsAdj (algebraMap A B)).counit.app N).hom
    (baseChangeIsoExtendScalars_hom_app_tmul A B _ b n)).trans
    (ExtendRestrictScalarsAdj.Counit.map_hom_apply ..)

/-- The counit of `ModuleCat.baseChangeRestrictScalarsAdj` sends `b ⊗ n` to `b • n`, for `n` taken
in the restriction of scalars of `N`.

This is `ModuleCat.baseChangeRestrictScalarsAdj_counit_app_apply_tmul` for an `n` whose type is
the carrier of `(restrictScalars (algebraMap A B)).obj N`, which is that of `N` only by unfolding,
so that the lemma above does not match it. Such pure tensors arise from sums: Lean elaborates each
summand of `b ⊗ₜ n + b' ⊗ₜ n'` without the expected type, so `n` and `n'` must already have that
type, and `map_add` then leaves the counit applied to `b ⊗ₜ n` and to `b' ⊗ₜ n'`. Its right-hand
side has the form of Tau Ceti's `ModuleCat.extendRestrictScalarsAdj_counit_app_apply_tmul`. -/
@[simp]
theorem baseChangeRestrictScalarsAdj_counit_app_apply_tmul_restrictScalars
    (N : ModuleCat.{max v w} B) (b : B) (n : (restrictScalars (algebraMap A B)).obj N) :
    DFunLike.coe (F := B ⊗[A] (restrictScalars (algebraMap A B)).obj N →ₗ[B] N)
      (ConcreteCategory.hom ((baseChangeRestrictScalarsAdj A B).counit.app N)) (b ⊗ₜ[A] n) =
      b • (show N from n) :=
  baseChangeRestrictScalarsAdj_counit_app_apply_tmul N b n

instance : (baseChange.{u, max v w, w} A B).IsLeftAdjoint :=
  (baseChangeRestrictScalarsAdj A B).isLeftAdjoint

end ModuleCat

end

end
