/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Analysis.Normed.Group.BallSphere
import all TauCeti.Topology.VectorBundle.Associated.Circle.Character
import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Inner products on the line of a character

Tau Ceti's `TauCeti.CharacterLine χ` is `ℂ`, on which a topological group `G` acts through a
continuous character `χ : G →ₜ* Circle`, with the norm and the complex and real normed space
structures of `ℂ`. This file adds the structures of `ℂ` that Tau Ceti's file does not give it,
for every character `χ`:

* the complex and real inner products of `ℂ`
  (`TauCeti.CharacterLine.instInnerProductSpaceComplex`,
  `TauCeti.CharacterLine.instInnerProductSpaceReal`), whose normed space structures are Tau Ceti's
  `TauCeti.CharacterLine.instNormedSpaceComplex` and `TauCeti.CharacterLine.instNormedSpaceReal`,
  and the real inner product as the real part of the complex one
  (`TauCeti.CharacterLine.real_inner_eq_re_inner`);
* the real dimension two (`TauCeti.CharacterLine.finrank_real_eq_two`), and the complex dimension
  one as a `Fact`;
* the isometric action of `G` (`TauCeti.CharacterLine.instIsIsometricSMul`), since `χ` takes its
  values in the unit circle, and its commutation with real scalars;
* Tau Ceti's identification `TauCeti.CharacterLine.toComplex` with `ℂ` as a complex linear
  isometry equivalence, `TauCeti.CharacterLine.toComplexLIE`, and with its scalars restricted to
  `ℝ`, `TauCeti.CharacterLine.toComplexReal`; the norm and the Hermitian inner product through
  `TauCeti.CharacterLine.toComplex` (`TauCeti.CharacterLine.norm_toComplex`,
  `TauCeti.CharacterLine.norm_toComplex_symm`,
  `TauCeti.CharacterLine.inner_toComplex`, `TauCeti.CharacterLine.inner_apply`).

For `G = Circle` and the character `z ↦ zᵏ` (`ContinuousMonoidHom.id Circle ^ k`), the file also
rewrites the action of `g` as multiplication by `g ^ k`
(`TauCeti.CharacterLine.smul_def_id_zpow`, `TauCeti.CharacterLine.toComplex_smul_id_zpow`), and
declares the notation `𝕃 k` for this line, scoped to the namespace `SymplecticGeometry`. The
weight `k` is read as an integer, so that `𝕃 k` for `k : ℕ` is the line of `zᵏ` with `k` cast to
`ℤ`.

The circle acts simply transitively on the unit circle of its line of weight one: for every unit
vector `v`, the orbit map `g ↦ g • v` is a homeomorphism from `Circle` onto the unit sphere, for the
action by isometries `TauCeti.Sphere.instMulActionOfIsIsometricSMul`
(`TauCeti.CharacterLine.isHomeomorph_smul_sphere`). The same holds for its action by
multiplication on the unit circle of `ℂ` lifted to any universe, `ULift ℂ`
(`Circle.isHomeomorph_smul_sphere_ulift`), the model fibre of a line bundle associated with a
principal `Circle`-bundle over a base in that universe. Both follow from one lemma,
`Circle.isHomeomorph_smul_sphere_of_injective`: the orbit maps of a distributive, continuous and
isometric action of `Circle` on a normed group are homeomorphisms onto its unit sphere, as soon as
an injective, norm-preserving map to `ℂ` turns the action of `g` into multiplication by `g`.

The inner products built from those of `ℂ` and the linear isometry `toComplexLIE` follow Tau
Ceti's model of the determinant line of a `Spinᶜ` structure,
`TauCeti.SpinCStructure.DeterminantModel`, with its `instInnerProductSpace` and its `toComplex`.

When `G = Circle`, the type `CharacterLine χ` also has, through its `ℂ`-module structure,
Mathlib's action of weight one of `Circle` on complex modules (`Circle.instSMul`,
`Circle.instMulAction`, `Circle.instDistribMulAction`), and `g • w` would elaborate to it. The
file gives Tau Ceti's action through `χ`, `TauCeti.CharacterLine.instDistribMulAction`, high
priority, and adds `SMul` and `MulAction` instances of high priority built from it
(`TauCeti.CharacterLine.instSMul`, `TauCeti.CharacterLine.instMulAction`). The definition of
`CharacterLine χ` as `ℂ` is not exposed by Tau Ceti's module, which this file imports with
`import all` to build its instances from those of `ℂ`.
-/

public section

noncomputable section

open Module

namespace Circle

/-- **The circle acts simply transitively on a unit sphere that it identifies with its own.**
Let `Circle` act distributively, continuously and by isometries on a normed group `F`, and let
`e : F → ℂ` be injective, preserve the norm and send the action of `g` to multiplication by `g`.
Then for every unit vector `v` of `F`, the orbit map `g ↦ g • v` is a homeomorphism from `Circle`
onto the unit sphere of `F`, for the action by isometries
`TauCeti.Sphere.instMulActionOfIsIsometricSMul`. -/
theorem isHomeomorph_smul_sphere_of_injective {F : Type*} [NormedAddGroup F]
    [DistribMulAction Circle F] [IsIsometricSMul Circle F] [ContinuousSMul Circle F]
    {e : F → ℂ} (he : Function.Injective e) (norm_e : ∀ x, ‖e x‖ = ‖x‖)
    (e_smul : ∀ (g : Circle) x, e (g • x) = g * e x) (v : Metric.sphere (0 : F) 1) :
    IsHomeomorph fun g : Circle ↦ g • v := by
  have hv : e v ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_e, norm_eq_of_mem_sphere]
    exact one_ne_zero
  have hsmul (g : Circle) : e ((g • v : Metric.sphere (0 : F) 1) : F) = g * e v := by
    rw [TauCeti.Sphere.coe_smul_of_isIsometricSMul, e_smul]
  refine isHomeomorph_iff_continuous_bijective.2 ⟨continuous_id.smul continuous_const,
    fun g h hgh ↦ Circle.ext (mul_right_cancel₀ hv ?_), fun w ↦ ?_⟩
  · rw [← hsmul, ← hsmul]
    exact congrArg (fun u : Metric.sphere (0 : F) 1 ↦ e u) hgh
  · have hw : ‖e w‖ = 1 := by rw [norm_e, norm_eq_of_mem_sphere]
    refine ⟨⟨e w / e v, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (he ?_)⟩
    · rw [norm_div, hw, norm_e, norm_eq_of_mem_sphere, div_one]
    · exact (hsmul _).trans (div_mul_cancel₀ _ hv)

end Circle

namespace TauCeti

namespace CharacterLine

variable {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

instance instInnerProductSpaceComplex : InnerProductSpace ℂ (CharacterLine χ) :=
  inferInstanceAs (InnerProductSpace ℂ ℂ)

instance instInnerProductSpaceReal : InnerProductSpace ℝ (CharacterLine χ) :=
  inferInstanceAs (InnerProductSpace ℝ ℂ)

example : (instInnerProductSpaceComplex χ).toNormedSpace = instNormedSpaceComplex χ := rfl

example : (instInnerProductSpaceReal χ).toNormedSpace = instNormedSpaceReal χ := rfl

instance instFiniteDimensionalReal : FiniteDimensional ℝ (CharacterLine χ) :=
  inferInstanceAs (FiniteDimensional ℝ ℂ)

variable {χ} in
/-- The real inner product of the line of a character is the real part of its Hermitian inner
product. -/
theorem real_inner_eq_re_inner (u w : CharacterLine χ) : inner ℝ u w = (inner ℂ u w).re :=
  _root_.real_inner_eq_re_inner ℂ u w

/-- The line of a character has complex dimension one, as a `Fact` for instance arguments. -/
instance instFactFinrankEqOne : Fact (finrank ℂ (CharacterLine χ) = 1) :=
  ⟨finrank_eq_one χ⟩

/-- The line of a character has real dimension two. -/
theorem finrank_real_eq_two : finrank ℝ (CharacterLine χ) = 2 :=
  SymplecticGeometry.finrank_real_eq_two_of_finrank_complex_eq_one (finrank_eq_one χ)

/- The action of `G` through `χ`, rather than an action through the `ℂ`-module structure, such
as Mathlib's `Circle.instDistribMulAction` when `G = Circle`. -/
attribute [instance high] instDistribMulAction

/-- The action of `G` through `χ`, rather than an action through the `ℂ`-module structure, such
as Mathlib's `Circle.instSMul` when `G = Circle`. -/
instance (priority := high) instSMul : SMul G (CharacterLine χ) :=
  (instDistribMulAction χ).toSMul

/-- The action of `G` through `χ`, rather than an action through the `ℂ`-module structure, such
as Mathlib's `Circle.instMulAction` when `G = Circle`. -/
instance (priority := high) instMulAction : MulAction G (CharacterLine χ) :=
  (instDistribMulAction χ).toMulAction

/-- For a character `ψ` of `Circle`, such as `z ↦ zᵏ`, the action of `g` on the line of `ψ` is
multiplication by `ψ g`, and not Mathlib's action of weight one. -/
example (ψ : Circle →ₜ* Circle) (g : Circle) (w : CharacterLine ψ) : g • w = (ψ g : ℂ) • w :=
  smul_def g w

/-- For a character `ψ` of `Circle`, the action on the line of `ψ` that distributes over addition
is the one through `ψ`. -/
example (ψ : Circle →ₜ* Circle) (g : Circle) (u w : CharacterLine ψ) :
    g • (u + w) = (ψ g : ℂ) • u + (ψ g : ℂ) • w := by
  rw [smul_add, smul_def, smul_def]

instance instSMulCommClassReal : SMulCommClass G ℝ (CharacterLine χ) where
  smul_comm g c w := by rw [smul_def, smul_def, smul_comm]

instance instIsIsometricSMul : IsIsometricSMul G (CharacterLine χ) where
  isometry_smul g := AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom _ g)
    fun w ↦ by rw [DistribSMul.toAddMonoidHom_apply, smul_def, norm_smul, Circle.norm_coe, one_mul]

/-- The line of a character as `ℂ`, as a complex linear isometry equivalence. As a continuous
linear equivalence it is Tau Ceti's `TauCeti.CharacterLine.toComplex`
(`TauCeti.CharacterLine.toContinuousLinearEquiv_toComplexLIE`). -/
def toComplexLIE : CharacterLine χ ≃ₗᵢ[ℂ] ℂ := LinearIsometryEquiv.refl ℂ ℂ

@[simp]
theorem toContinuousLinearEquiv_toComplexLIE :
    (toComplexLIE χ).toContinuousLinearEquiv = toComplex χ :=
  (rfl)

@[simp]
theorem coe_toComplexLIE : ⇑(toComplexLIE χ) = toComplex χ :=
  (rfl)

@[simp]
theorem coe_toComplexLIE_symm : ⇑(toComplexLIE χ).symm = (toComplex χ).symm :=
  (rfl)

variable {χ} in
/-- Tau Ceti's identification of the line of a character with `ℂ` preserves the norm. -/
@[simp]
theorem norm_toComplex (w : CharacterLine χ) : ‖toComplex χ w‖ = ‖w‖ :=
  (toComplexLIE χ).norm_map w

variable {χ} in
/-- The inverse of Tau Ceti's identification of the line of a character with `ℂ` preserves the
norm. -/
@[simp]
theorem norm_toComplex_symm (w : ℂ) : ‖(toComplex χ).symm w‖ = ‖w‖ :=
  (toComplexLIE χ).symm.norm_map w

variable {χ} in
/-- Tau Ceti's identification of the line of a character with `ℂ` preserves the Hermitian inner
product. -/
theorem inner_toComplex (u w : CharacterLine χ) :
    inner ℂ (toComplex χ u) (toComplex χ w) = inner ℂ u w :=
  (toComplexLIE χ).inner_map_map u w

open ComplexConjugate in
variable {χ} in
/-- The Hermitian inner product of the line of a character, computed in `ℂ` through Tau Ceti's
identification `TauCeti.CharacterLine.toComplex`, as for `RCLike.inner_apply`. -/
@[simp]
theorem inner_apply (u w : CharacterLine χ) :
    inner ℂ u w = toComplex χ w * conj (toComplex χ u) := by
  rw [← inner_toComplex, RCLike.inner_apply]

/-- The line of a character as `ℂ`, as a real continuous linear equivalence: Tau Ceti's
`TauCeti.CharacterLine.toComplex` with scalars restricted to `ℝ`. -/
def toComplexReal : CharacterLine χ ≃L[ℝ] ℂ :=
  (toComplex χ).restrictScalars ℝ

/-- `TauCeti.CharacterLine.toComplexReal` agrees with `TauCeti.CharacterLine.toComplex` as a
function. -/
@[simp]
theorem toComplexReal_apply (w : CharacterLine χ) : toComplexReal χ w = toComplex χ w :=
  (rfl)

/-- The inverse of `TauCeti.CharacterLine.toComplexReal` agrees with that of
`TauCeti.CharacterLine.toComplex`. -/
@[simp]
theorem toComplexReal_symm_apply (w : ℂ) : (toComplexReal χ).symm w = (toComplex χ).symm w :=
  (rfl)

/-! ### The line of the character `z ↦ zᵏ` of the circle -/

section IdZPow

variable {k : ℤ}

/-- On the line of the character `z ↦ zᵏ` of the circle, `g` acts as the complex scalar
`g ^ k`. -/
theorem smul_def_id_zpow (g : Circle) (w : CharacterLine (ContinuousMonoidHom.id Circle ^ k)) :
    g • w = ((g : ℂ) ^ k) • w := by
  rw [smul_def, ContinuousMonoidHom.zpow_apply, ContinuousMonoidHom.coe_id, id, Circle.coe_zpow]

/-- Through `TauCeti.CharacterLine.toComplex`, `g` acts on the line of the character `z ↦ zᵏ`
of the circle by multiplication by `g ^ k`. -/
theorem toComplex_smul_id_zpow (g : Circle)
    (w : CharacterLine (ContinuousMonoidHom.id Circle ^ k)) :
    toComplex _ (g • w) = (g : ℂ) ^ k * toComplex _ w := by
  rw [smul_def_id_zpow, map_smul, smul_eq_mul]

end IdZPow

/-! ### The unit circle of the line of the identity character -/

/-- The line of the identity character of the circle, `𝕃 1` in `SymplecticGeometry`. -/
local notation "𝕃₁" => CharacterLine (ContinuousMonoidHom.id Circle ^ (1 : ℤ))

/-- **The circle acts simply transitively on the unit circle of its line of weight one.** For
every unit vector `v` of the line of the character `z ↦ z` of the circle, the orbit map
`g ↦ g • v` is a homeomorphism from `Circle` onto the unit sphere. -/
theorem isHomeomorph_smul_sphere (v : Metric.sphere (0 : 𝕃₁) 1) :
    IsHomeomorph fun g : Circle ↦ g • v :=
  Circle.isHomeomorph_smul_sphere_of_injective (toComplex _).injective norm_toComplex
    (fun g w ↦ by rw [toComplex_smul_id_zpow, zpow_one]) v

end CharacterLine

end TauCeti

namespace Circle

universe u

-- The action of `Circle` on the unit sphere of `ULift ℂ` is the one that Tau Ceti's
-- `TauCeti.AssociatedBundle.sphereBundleHomeomorph` uses: the action by isometries
-- `TauCeti.Sphere.instMulActionOfIsIsometricSMul` of `Circle.instDistribMulAction`. With
-- `TauCeti.Sphere.instSMulOfIsIsometricSMul`, `g • v` would elaborate to the action on the sphere
-- of the lift `ULift.smulZeroClass'` of the action on `ℂ`, which the elaborator does not unify
-- with it.
attribute [local instance high] TauCeti.Sphere.instMulActionOfIsIsometricSMul
attribute [-instance] TauCeti.Sphere.instSMulOfIsIsometricSMul

/-- **The circle acts simply transitively on the unit circle of `ℂ` lifted to any universe.** For
every unit vector `v` of `ULift ℂ`, the orbit map `g ↦ g • v` is a homeomorphism from `Circle`
onto the unit sphere. The action on the sphere is the one by isometries
`TauCeti.Sphere.instMulActionOfIsIsometricSMul`, of Mathlib's action `g • up w = up (g * w)`. -/
theorem isHomeomorph_smul_sphere_ulift (v : Metric.sphere (0 : ULift.{u} ℂ) 1) :
    IsHomeomorph fun g : Circle ↦ g • v :=
  isHomeomorph_smul_sphere_of_injective ULift.down_injective (fun x ↦ (ULift.norm_def x).symm)
    (fun g x ↦ by rw [Circle.smul_def, ULift.smul_down, smul_eq_mul]) v

end Circle

namespace SymplecticGeometry

/-- `𝕃 k` is Tau Ceti's line `TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)` of the
character `z ↦ zᵏ` of the circle, the weight `k` being cast to `ℤ`. Being a `notation3`,
it is also printed: goals and messages show `𝕃 k` for `k : ℤ`, and `𝕃 ↑k` for `k : ℕ`. -/
scoped notation3 "𝕃 " k:max =>
  TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

end SymplecticGeometry

end
