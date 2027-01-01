/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import SymplecticGeometry.Topology.Sheaves.LocallyConstant.Generator
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom
import TauCeti.CategoryTheory.Sites.Linear
import SymplecticGeometry.LinearAlgebra.LinearMap.RankOne
import SymplecticGeometry.Topology.LocallyConstant.Units

/-!
# Endomorphisms of a locally constant sheaf of rank one

Let `k` be a commutative ring and `F` a sheaf of `k`-modules on a topological space `X`. A
locally constant function `c : X → k` acts on the sections of `F` over every open `U`, through
its restriction to `U` (Tau Ceti's `TopCat.Sheaf.instModuleLocallyConstant`), and this action is
a morphism of sheaves `F ⟶ F` (`TopCat.Sheaf.locallyConstantSMulEnd`). On the stalk at `x` it is
multiplication by `c x`. These morphisms form a ring homomorphism from `LocallyConstant X k` to
the endomorphism ring of `F`.

When `F` is locally constant with value `k`, this ring homomorphism is bijective: every
endomorphism `φ` of `F` is multiplication by a unique locally constant function, its coefficient
function. Each stalk `Fₓ` is free of rank one, so the stalk map of `φ` at `x` is multiplication
by a scalar `c x`. Near `x`, a section `s` freely generates the stalks
(`TopCat.Sheaf.isLocallyConstantIn_iff_forall_exists_bijective_smul_germ`); the sections `φ s`
and `c x • s` have the same germ at `x`, so they agree near `x`, and there `c` is constant. The
coefficient function is then a unit of `LocallyConstant X k`, that is, takes its values in `kˣ`,
exactly when `φ` is an isomorphism.

## Main definitions

* `TopCat.Sheaf.locallyConstantSMulEnd F c`: multiplication by a locally constant function `c`,
  as an endomorphism of a sheaf of `k`-modules `F`.
* `TopCat.Sheaf.locallyConstantSMulEndRingHom F`: the same, as a ring homomorphism
  `LocallyConstant X k →+* End F`.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.endRingEquiv hF`: for `F` locally constant with
  value `k`, that ring homomorphism as a ring isomorphism.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.coeff hF φ`: the coefficient function of an
  endomorphism `φ` of such a sheaf, the locally constant function that `φ` multiplies by.

## Main results

* `TopCat.Sheaf.germ_locallyConstantSMulEnd_hom_app_apply`,
  `TopCat.Sheaf.stalkFunctor_map_locallyConstantSMulEnd_apply`: on germs and on stalks,
  `locallyConstantSMulEnd F c` is multiplication by `c x`.
* `TopCat.Sheaf.locallyConstantSMulEnd_const`: multiplication by a constant function `c` is
  `c • 𝟙 F`.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.existsUnique_locallyConstantSMulEnd_eq`: every
  endomorphism of a sheaf locally constant with value `k` is multiplication by a unique locally
  constant function.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.stalkFunctor_map_apply_eq_coeff_smul`: the stalk map
  of an endomorphism at `x` is multiplication by the value of its coefficient function at `x`.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.isIso_iff_forall_isUnit_coeff`: an endomorphism is
  an isomorphism exactly when every value of its coefficient function is a unit.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.coeff_comp`: the coefficient function of a composite
  is the product of the coefficient functions.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.coeff_smul_id`: the coefficient function of `c • 𝟙 F`
  is the constant function `c`.
* `CategoryTheory.Sheaf.IsLocallyConstantIn.smul_id_eq_zero_iff`: over a nonempty space, a
  scalar acts as zero on such a sheaf exactly when it is zero.
* `TopCat.Sheaf.sheafCompose_ihom_map_locallyConstantSMulEnd`: for a `k`-module `L`, the twist
  `Hom(L, -)` sends multiplication by `c` on `F` to multiplication by `c` on `Hom(L, F)`.

## References

* [R. Hartshorne, *Algebraic Geometry*, Section II.1][Hartshorne1977]
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {k : Type u} [CommRing k] (F : X.Sheaf (ModuleCat.{u} k))

/-- The `k`-linear map of multiplication by the restriction of `c` to `U` on the sections over
`U`; the components of `locallyConstantSMulEnd`. -/
private def locallyConstantSMulₗ (c : LocallyConstant X k) (U : Opens X) :
    F.presheaf.obj (op U) →ₗ[k] F.presheaf.obj (op U) where
  toFun t := (c.comap ⟨Subtype.val, continuous_subtypeVal⟩ : LocallyConstant U k) • t
  map_add' := smul_add _
  map_smul' a t := Presheaf.section_ext F _ _ _ fun x hx ↦ by
    simp [smul_comm _ a]

/-- Multiplication by a locally constant function `c` on `X`, as an endomorphism of a sheaf of
`k`-modules `F`: on the sections over an open `U` it acts by the restriction of `c` to `U`. -/
def locallyConstantSMulEnd (c : LocallyConstant X k) : F ⟶ F where
  hom :=
    { app U := ModuleCat.ofHom (locallyConstantSMulₗ F c U.unop)
      naturality U V i := by
        ext t
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          locallyConstantSMulₗ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← i.op_unop, map_smul_locallyConstant]
        rfl }

variable {F}

/-- On the sections over `U`, `locallyConstantSMulEnd F c` acts by the restriction of `c` to
`U`. -/
theorem locallyConstantSMulEnd_hom_app_apply (c : LocallyConstant X k) (U : Opens X)
    (t : F.presheaf.obj (op U)) :
    (F.locallyConstantSMulEnd c).hom.app (op U) t =
      (c.comap ⟨Subtype.val, continuous_subtypeVal⟩ : LocallyConstant U k) • t :=
  (rfl)

/-- The germ at `x` of the image of a section under `locallyConstantSMulEnd F c` is `c x` times
its germ. -/
@[simp]
theorem germ_locallyConstantSMulEnd_hom_app_apply (c : LocallyConstant X k) (U : Opens X)
    (t : F.presheaf.obj (op U)) (x : X) (hx : x ∈ U) :
    F.presheaf.germ U x hx ((F.locallyConstantSMulEnd c).hom.app (op U) t) =
      c x • F.presheaf.germ U x hx t := by
  rw [locallyConstantSMulEnd_hom_app_apply, germ_smul, LocallyConstant.coe_comap_apply]
  rfl

/-- On the stalk at `x`, `locallyConstantSMulEnd F c` is multiplication by `c x`. -/
theorem stalkFunctor_map_locallyConstantSMulEnd_apply (c : LocallyConstant X k) (x : X)
    (y : F.presheaf.stalk x) :
    (Presheaf.stalkFunctor (ModuleCat k) x).map (F.locallyConstantSMulEnd c).hom y = c x • y := by
  obtain ⟨U, hx, t, rfl⟩ := Presheaf.exists_germ_eq F.presheaf y
  rw [Presheaf.stalkFunctor_map_germ_apply, germ_locallyConstantSMulEnd_hom_app_apply]

/-- A form of `stalkFunctor_map_locallyConstantSMulEnd_apply` whose left side is in `simp` normal
form, as Mathlib's `TopCat.Presheaf.stalkFunctor_map_germ_apply'`: `simp` rewrites the type
`(stalkFunctor _ x).obj F.presheaf` of the coercion to `F.presheaf.stalk x`. -/
@[simp]
theorem stalkFunctor_map_locallyConstantSMulEnd_apply' (c : LocallyConstant X k) (x : X)
    (y : F.presheaf.stalk x) :
    DFunLike.coe (F := F.presheaf.stalk x →ₗ[k] F.presheaf.stalk x)
      ((Presheaf.stalkFunctor (ModuleCat k) x).map (F.locallyConstantSMulEnd c).hom).hom y =
      c x • y :=
  stalkFunctor_map_locallyConstantSMulEnd_apply c x y

variable (F)

@[simp]
theorem locallyConstantSMulEnd_one : F.locallyConstantSMulEnd 1 = 𝟙 F := by
  ext ⟨U⟩ t
  exact Presheaf.section_ext F _ _ _ fun x hx ↦ by simp

@[simp]
theorem locallyConstantSMulEnd_zero : F.locallyConstantSMulEnd 0 = 0 := by
  ext ⟨U⟩ t
  exact Presheaf.section_ext F _ _ _ fun x hx ↦ by simp

@[simp]
theorem locallyConstantSMulEnd_add (c d : LocallyConstant X k) :
    F.locallyConstantSMulEnd (c + d) = F.locallyConstantSMulEnd c + F.locallyConstantSMulEnd d := by
  ext ⟨U⟩ t
  exact Presheaf.section_ext F _ _ _ fun x hx ↦ by simp [add_smul]

theorem locallyConstantSMulEnd_mul (c d : LocallyConstant X k) :
    F.locallyConstantSMulEnd (c * d) = F.locallyConstantSMulEnd c ≫ F.locallyConstantSMulEnd d := by
  ext ⟨U⟩ t
  exact Presheaf.section_ext F _ _ _ fun x hx ↦ by simp [mul_comm (c x), mul_smul]

/-- Multiplication by the constant function with value `c` is the scalar multiple `c • 𝟙 F` of
the identity. -/
@[simp]
theorem locallyConstantSMulEnd_const (c : k) :
    F.locallyConstantSMulEnd (LocallyConstant.const X c) = c • 𝟙 F := by
  ext ⟨U⟩ t
  exact Presheaf.section_ext F _ _ _ fun x hx ↦ by simp

/-- Multiplication by locally constant functions commutes with morphisms of sheaves of
`k`-modules. -/
@[reassoc]
theorem locallyConstantSMulEnd_comp {G : X.Sheaf (ModuleCat.{u} k)} (φ : F ⟶ G)
    (c : LocallyConstant X k) :
    F.locallyConstantSMulEnd c ≫ φ = φ ≫ G.locallyConstantSMulEnd c := by
  ext ⟨U⟩ t
  exact hom_app_smul φ _ t

/-- Multiplication by a locally constant function commutes with twists: for a `k`-module `L`, the
twist `Hom(L, -)` sends multiplication by `c` on `F` to multiplication by `c` on `Hom(L, F)`. -/
@[simp]
theorem sheafCompose_ihom_map_locallyConstantSMulEnd (L : ModuleCat.{u} k)
    (c : LocallyConstant X k) :
    (sheafCompose _ (ihom L)).map (F.locallyConstantSMulEnd c) =
      locallyConstantSMulEnd ((sheafCompose _ (ihom L)).obj F) c := by
  ext ⟨U⟩ φ
  rw [locallyConstantSMulEnd_hom_app_apply]
  refine (eq_smul_iff _ _ _ _).2 fun V i r hr ↦ ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun l ↦ ?_)
  dsimp
  simp only [ModuleCat.ihom_map_hom_apply, ModuleCat.ihom_hom_smul_apply]
  rw [locallyConstantSMulEnd_hom_app_apply]
  exact (eq_smul_iff F _ _ _).1 rfl V i r hr

/-- Multiplication by locally constant functions, as a ring homomorphism from
`LocallyConstant X k` to the endomorphism ring of a sheaf of `k`-modules `F`. -/
def locallyConstantSMulEndRingHom : LocallyConstant X k →+* End F where
  toFun c := .of (F.locallyConstantSMulEnd c)
  map_one' := End.ext F.locallyConstantSMulEnd_one
  map_mul' c d := End.ext <| by
    rw [End.mul_asHom, ← locallyConstantSMulEnd_mul, mul_comm]
  map_zero' := End.ext F.locallyConstantSMulEnd_zero
  map_add' c d := End.ext <| by
    simp

@[simp]
theorem locallyConstantSMulEndRingHom_apply_asHom (c : LocallyConstant X k) :
    (F.locallyConstantSMulEndRingHom c).asHom = F.locallyConstantSMulEnd c :=
  (rfl)

end TopCat.Sheaf

namespace CategoryTheory.Sheaf.IsLocallyConstantIn

open TopCat.Sheaf

variable {X : TopCat.{u}} {k : Type u} [CommRing k] {F : X.Sheaf (ModuleCat.{u} k)}
  (hF : F.IsLocallyConstantIn (Opens.grothendieckTopology X)
    (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure)
include hF

/-- On a sheaf locally constant with value `k`, multiplication by different locally constant
functions gives different endomorphisms, since each stalk is free of rank one. -/
theorem locallyConstantSMulEnd_injective :
    Function.Injective (F.locallyConstantSMulEnd (k := k)) := by
  intro c d h
  ext x
  obtain ⟨e⟩ := hF.nonempty_stalk_linearEquiv x
  have := congrArg
    (fun φ ↦ e ((TopCat.Presheaf.stalkFunctor (ModuleCat k) x).map φ.hom (e.symm 1))) h
  simp only [stalkFunctor_map_locallyConstantSMulEnd_apply, map_smul, e.apply_symm_apply,
    smul_eq_mul, mul_one] at this
  exact this

/-- Every endomorphism of a sheaf locally constant with value `k` is multiplication by a locally
constant function. -/
theorem exists_locallyConstantSMulEnd_eq (φ : F ⟶ F) :
    ∃ c : LocallyConstant X k, F.locallyConstantSMulEnd c = φ := by
  -- the scalar by which the stalk map of `φ` acts on the free rank-one stalk at `x`
  have hstalk (x : X) : ∃ a : k, ∀ y : F.presheaf.stalk x,
      (TopCat.Presheaf.stalkFunctor (ModuleCat k) x).map φ.hom y = a • y := by
    obtain ⟨e⟩ := hF.nonempty_stalk_linearEquiv x
    obtain ⟨a, ha⟩ :=
      e.exists_eq_smul_id ((TopCat.Presheaf.stalkFunctor (ModuleCat k) x).map φ.hom).hom
    exact ⟨a, fun y ↦ congr($ha y)⟩
  choose c hc using hstalk
  have hlc : IsLocallyConstant c := by
    refine (IsLocallyConstant.iff_exists_open c).2 fun x ↦ ?_
    obtain ⟨U, hxU, s, hs⟩ :=
      (isLocallyConstantIn_iff_forall_exists_bijective_smul_germ F).1 hF x
    -- the germ of `φ s` at `y` is `c y • s_y`, so `c` is locally constant on `U`
    obtain ⟨V, hV, hxV, hVc⟩ := (TopCat.Presheaf.isLocallyConstant_of_germ_eq_smul_germ F.presheaf
      (fun y hy ↦ (hs y hy).1) (t := φ.hom.app (op U) s) (a := fun y : U ↦ c y)
      fun y ↦ by rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply, hc]).exists_open ⟨x, hxU⟩
    refine ⟨Subtype.val '' V, U.isOpen.isOpenMap_subtypeVal V hV, ⟨_, hxV, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hVc y hy
  refine ⟨⟨c, hlc⟩, ?_⟩
  ext ⟨U⟩ t
  refine TopCat.Presheaf.section_ext F _ _ _ fun x hx ↦ ?_
  rw [germ_locallyConstantSMulEnd_hom_app_apply, ← TopCat.Presheaf.stalkFunctor_map_germ_apply,
    hc]
  rfl

/-- Every endomorphism of a sheaf locally constant with value `k` is multiplication by a unique
locally constant function. -/
theorem existsUnique_locallyConstantSMulEnd_eq (φ : F ⟶ F) :
    ∃! c : LocallyConstant X k, F.locallyConstantSMulEnd c = φ :=
  existsUnique_of_exists_of_unique (hF.exists_locallyConstantSMulEnd_eq φ)
    fun _ _ hc hd ↦ hF.locallyConstantSMulEnd_injective (hc.trans hd.symm)

/-- For a sheaf `F` locally constant with value `k`, multiplication by locally constant functions
is a ring isomorphism from `LocallyConstant X k` onto the endomorphism ring of `F`. -/
def endRingEquiv : LocallyConstant X k ≃+* End F :=
  RingEquiv.ofBijective F.locallyConstantSMulEndRingHom
    ⟨fun _ _ h ↦ hF.locallyConstantSMulEnd_injective congr($(h).asHom),
      fun φ ↦ (hF.exists_locallyConstantSMulEnd_eq φ.asHom).imp fun _ h ↦ End.ext h⟩

@[simp]
theorem endRingEquiv_apply_asHom (c : LocallyConstant X k) :
    (hF.endRingEquiv c).asHom = F.locallyConstantSMulEnd c :=
  (rfl)

/-- The coefficient function of an endomorphism `φ` of a sheaf locally constant with value `k`:
the unique locally constant function `c` such that `φ` is multiplication by `c`. -/
def coeff (φ : F ⟶ F) : LocallyConstant X k :=
  hF.endRingEquiv.symm (.of φ)

/-- An endomorphism is multiplication by its coefficient function. -/
@[simp]
theorem locallyConstantSMulEnd_coeff (φ : F ⟶ F) : F.locallyConstantSMulEnd (hF.coeff φ) = φ :=
  congr($(hF.endRingEquiv.apply_symm_apply (.of φ)).asHom)

/-- The coefficient function of multiplication by `c` is `c`. -/
@[simp]
theorem coeff_locallyConstantSMulEnd (c : LocallyConstant X k) :
    hF.coeff (F.locallyConstantSMulEnd c) = c :=
  hF.endRingEquiv.symm_apply_apply c

theorem coeff_eq_iff (φ : F ⟶ F) (c : LocallyConstant X k) :
    hF.coeff φ = c ↔ F.locallyConstantSMulEnd c = φ := by
  constructor
  · rintro rfl
    exact hF.locallyConstantSMulEnd_coeff φ
  · rintro rfl
    exact hF.coeff_locallyConstantSMulEnd c

@[simp]
theorem coeff_id : hF.coeff (𝟙 F) = 1 := by
  rw [coeff_eq_iff, locallyConstantSMulEnd_one]

@[simp]
theorem coeff_zero : hF.coeff (0 : F ⟶ F) = 0 := by
  rw [coeff_eq_iff, locallyConstantSMulEnd_zero]

@[simp]
theorem coeff_add (φ ψ : F ⟶ F) : hF.coeff (φ + ψ) = hF.coeff φ + hF.coeff ψ := by
  rw [coeff_eq_iff, locallyConstantSMulEnd_add, locallyConstantSMulEnd_coeff,
    locallyConstantSMulEnd_coeff]

@[simp]
theorem coeff_neg (φ : F ⟶ F) : hF.coeff (-φ) = -hF.coeff φ :=
  eq_neg_of_add_eq_zero_left (by rw [← coeff_add, neg_add_cancel, coeff_zero])

/-- The coefficient function of a composite is the product of the coefficient functions. -/
@[simp]
theorem coeff_comp (φ ψ : F ⟶ F) : hF.coeff (φ ≫ ψ) = hF.coeff φ * hF.coeff ψ := by
  rw [coeff_eq_iff, locallyConstantSMulEnd_mul, locallyConstantSMulEnd_coeff,
    locallyConstantSMulEnd_coeff]

/-- The coefficient function of the scalar multiple `c • 𝟙 F` of the identity is the constant
function `c`. -/
@[simp]
theorem coeff_smul_id (c : k) : hF.coeff (c • 𝟙 F) = LocallyConstant.const X c := by
  rw [coeff_eq_iff, locallyConstantSMulEnd_const]

/-- The stalk map of an endomorphism `φ` at `x` is multiplication by the value at `x` of its
coefficient function. -/
theorem stalkFunctor_map_apply_eq_coeff_smul (φ : F ⟶ F) (x : X) (y : F.presheaf.stalk x) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat k) x).map φ.hom y = hF.coeff φ x • y := by
  conv_lhs => rw [← hF.locallyConstantSMulEnd_coeff φ]
  exact stalkFunctor_map_locallyConstantSMulEnd_apply _ x y

/-- On sections over `U`, an endomorphism acts by the restriction to `U` of its coefficient
function. -/
theorem hom_app_apply_eq_coeff_smul (φ : F ⟶ F) (U : Opens X) (t : F.presheaf.obj (op U)) :
    φ.hom.app (op U) t =
      ((hF.coeff φ).comap ⟨Subtype.val, continuous_subtypeVal⟩ : LocallyConstant U k) • t := by
  conv_lhs => rw [← hF.locallyConstantSMulEnd_coeff φ]
  exact locallyConstantSMulEnd_hom_app_apply _ U t

/-- An endomorphism of a sheaf locally constant with value `k` is an isomorphism exactly when its
coefficient function takes its values in the units of `k`. -/
theorem isIso_iff_forall_isUnit_coeff (φ : F ⟶ F) : IsIso φ ↔ ∀ x, IsUnit (hF.coeff φ x) := by
  rw [← LocallyConstant.isUnit_iff, coeff, isUnit_map_iff]
  exact (isUnit_iff_isIso (End.of φ)).symm

/-- Multiplication by a locally constant function on a sheaf locally constant with value `k` is an
isomorphism exactly when the function takes its values in the units of `k`. -/
theorem isIso_locallyConstantSMulEnd_iff (c : LocallyConstant X k) :
    IsIso (F.locallyConstantSMulEnd c) ↔ ∀ x, IsUnit (c x) := by
  rw [hF.isIso_iff_forall_isUnit_coeff, coeff_locallyConstantSMulEnd]

/-- On a sheaf locally constant with value `k` over a nonempty space, a scalar `c : k` acts as
zero exactly when `c = 0`, since the coefficient function of `c • 𝟙 F` is the constant
function `c`. -/
theorem smul_id_eq_zero_iff [Nonempty X] {c : k} : c • 𝟙 F = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simpa using DFunLike.congr_fun congr(hF.coeff $h) (Classical.arbitrary X)

end CategoryTheory.Sheaf.IsLocallyConstantIn

end
