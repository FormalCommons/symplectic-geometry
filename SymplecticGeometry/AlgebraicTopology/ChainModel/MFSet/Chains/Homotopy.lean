/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.SimplicialCylinder
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FromSimplicial

/-!
# Chain homotopies between pushforwards from the simplicial MF-set

The prism map `P = SymplecticGeometry.MFSet.intChainsPrism`, from the chains of degree `n` of the
standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial` to the chains of degree `n + 1`
of the cylinder MF-set
`triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation` of the standard
triangulation `SymplecticGeometry.MFSet.simplicialTriangulation`, satisfies
`∂ (P x) = (-1) ^ n (ι₁ x - ι₀ x) + P (∂ x)` in degree `n`
(`SymplecticGeometry.MFSet.intDifferential_intChainsPrism`), where `ι₀` and `ι₁` are the maps of
chains induced by the inclusions `triangulationCylinderι₀` and `triangulationCylinderι₁` of the two
ends. So the maps `(-1) ^ n • P` form a chain homotopy from the pushforward along
`triangulationCylinderι₁` to the pushforward along `triangulationCylinderι₀`, in Mathlib's
convention `ι₁ = d ∘ h + h ∘ d + ι₀` (`SymplecticGeometry.MFSet.intChainComplexPrismHomotopy`).
The base change to any commutative ring `R` gives the same over `R`
(`SymplecticGeometry.MFSet.chainsPrismHomotopy`).

For a saturated MF-set `Y` and two morphisms `f g : simplicial ⟶ Y`, there is a morphism
`h` to `Y` from that cylinder MF-set, with ends `f` and `g`
(`SymplecticGeometry.MFSet.IsSaturated.exists_triangulationCylinder_simplicialTriangulation_hom`).
Composing the homotopy
above with the pushforward along `h` shows that the pushforwards along `f` and `g` are chain
homotopic (`SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward`). This is the
step of the proof of [Pardon2016, Lemma 8.7.7] that shows that the pushforward from the simplicial
chains does not depend, up to homotopy, on the morphism.

## Main definitions

* `SymplecticGeometry.MFSet.intChainComplexPrismHomotopy`: the homotopy over `ℤ` between the
  pushforwards along the two ends of the cylinder MF-set, given by the prism map up to sign.
* `SymplecticGeometry.MFSet.chainsPrismHomotopy`: the same over a commutative ring `R`.

## Main results

* `SymplecticGeometry.MFSet.intChainComplexPrismHomotopy_hom_intChainsLof`: the homotopy over
  `ℤ` on the summand of a generator.
* `SymplecticGeometry.MFSet.chainsPrismHomotopy_hom_apply`,
  `SymplecticGeometry.MFSet.chainsPrismHomotopy_hom_chainsLof_apply`: the homotopy over `R` as
  the base change of the homotopy over `ℤ`, and on the summand of a generator.
* `SymplecticGeometry.MFSet.IsSaturated.nonempty_homotopy_chainsPushforward`: the pushforwards
  of chains along two morphisms from `simplicial` into a saturated MF-set are chain homotopic.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

open scoped TensorProduct

namespace SymplecticGeometry

namespace MFSet

universe u v w

variable {X : Type v} [TopologicalSpace X]

/-- The cylinder MF-set `stdCyl` of the standard triangulation of the standard simplices. -/
local notation "stdCyl" =>
  triangulationCylinder simplicialTriangulation isOrdered_simplicialTriangulation

/-- The inclusion of the standard simplicial MF-set at the end `0` of `stdCyl`. -/
local notation "stdCylι₀" =>
  triangulationCylinderι₀ simplicialTriangulation isOrdered_simplicialTriangulation

/-- The inclusion of the standard simplicial MF-set at the end `1` of `stdCyl`. -/
local notation "stdCylι₁" =>
  triangulationCylinderι₁ simplicialTriangulation isOrdered_simplicialTriangulation

/-! ### The homotopy over `ℤ` -/

variable (X) in
/-- The components of the prism homotopy: from degree `i` of the chains of `simplicial` to
degree `j = i + 1` of the chains of the cylinder MF-set, the prism map times `(-1) ^ i`. -/
private def prismHomotopyComponent (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    (simplicial.{u}.intChainComplex X).X i ⟶ ((stdCyl).intChainComplex X).X j :=
  ModuleCat.ofHom ((-1 : ℤ) ^ i • intChainsPrism X i) ≫
    eqToHom (congrArg ((stdCyl).intChainComplex X).X hij)

private theorem prismHomotopyComponent_succ (n : ℕ) :
    prismHomotopyComponent.{u} X n (n + 1) rfl =
      ModuleCat.ofHom ((-1 : ℤ) ^ n • intChainsPrism X n) := by
  rw [prismHomotopyComponent, eqToHom_refl, Category.comp_id]

variable (X) in
/-- The difference of the pushforwards along the two ends in degree `0`, as the prism map times
`(-1) ^ 0` followed by the differential. -/
private theorem intChainsPushforward_sub_eq_prism_zero (x : simplicial.{u}.intChains X 0) :
    intChainsPushforward stdCylι₁ 0 x - intChainsPushforward stdCylι₀ 0 x =
      (stdCyl).intDifferential X 0 (((-1 : ℤ) ^ 0 • intChainsPrism X 0) x) := by
  rw [pow_zero, one_smul, intDifferential_intChainsPrism_zero]

variable (X) in
/-- The difference of the pushforwards along the two ends in degree `n + 1`, as the sum of the
prism maps before and after the differential, with the signs of the homotopy. -/
private theorem intChainsPushforward_sub_eq_prism_succ (n : ℕ)
    (x : simplicial.{u}.intChains X (n + 1)) :
    intChainsPushforward stdCylι₁ (n + 1) x -
        intChainsPushforward stdCylι₀ (n + 1) x =
      ((-1 : ℤ) ^ n • intChainsPrism X n) (simplicial.intDifferential X n x) +
        (stdCyl).intDifferential X (n + 1)
          (((-1 : ℤ) ^ (n + 1) • intChainsPrism X (n + 1)) x) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul,
    intDifferential_intChainsPrism, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul, pow_succ, mul_neg_one]
  module

/-- The difference of the pushforwards along the two ends is the null-homotopic map of the
components `(-1) ^ i • P`. -/
private theorem intChainComplexPushforward_sub_eq_nullHomotopicMap' :
    intChainComplexPushforward X
        (triangulationCylinderι₁ simplicialTriangulation.{u} isOrdered_simplicialTriangulation) -
        intChainComplexPushforward X stdCylι₀ =
      Homotopy.nullHomotopicMap' (prismHomotopyComponent X) := by
  ext n : 1
  cases n with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 1) rfl (fun l h => by simp at h),
      intChainComplex_d, HomologicalComplex.sub_f_apply, intChainComplexPushforward_f,
      intChainComplexPushforward_f]
    exact ModuleCat.hom_ext (LinearMap.ext (intChainsPushforward_sub_eq_prism_zero X))
  | succ n =>
    rw [Homotopy.nullHomotopicMap'_f (k₂ := n + 2) (k₀ := n) rfl rfl, intChainComplex_d,
      intChainComplex_d, HomologicalComplex.sub_f_apply, intChainComplexPushforward_f,
      intChainComplexPushforward_f]
    exact ModuleCat.hom_ext (LinearMap.ext (intChainsPushforward_sub_eq_prism_succ X n))

variable (X) in
/-- **The prism homotopy over `ℤ`.** The chain homotopy, on the chains over `ℤ` of the standard
simplicial MF-set, from the pushforward along the inclusion `triangulationCylinderι₁` of the end `1`
of the cylinder MF-set to the pushforward along the inclusion `triangulationCylinderι₀` of the
end `0`. From degree `n` to degree `n + 1` it is `(-1) ^ n` times the prism map
`SymplecticGeometry.MFSet.intChainsPrism`. -/
-- The end `1` is written out with its universe, which keeps `u` the first universe parameter.
def intChainComplexPrismHomotopy :
    Homotopy (intChainComplexPushforward X
        (triangulationCylinderι₁ simplicialTriangulation.{u} isOrdered_simplicialTriangulation))
      (intChainComplexPushforward X stdCylι₀) :=
  Homotopy.equivSubZero.symm <|
    (Homotopy.ofEq intChainComplexPushforward_sub_eq_nullHomotopicMap').trans
      (Homotopy.nullHomotopy' _)

variable (X) in
/-- The prism homotopy over `ℤ` from degree `n` to degree `n + 1` is `(-1) ^ n` times the prism
map. -/
theorem intChainComplexPrismHomotopy_hom (n : ℕ) :
    (intChainComplexPrismHomotopy.{u} X).hom n (n + 1) =
      ModuleCat.ofHom ((-1 : ℤ) ^ n • intChainsPrism X n) := by
  simp only [intChainComplexPrismHomotopy, Homotopy.equivSubZero, Equiv.coe_fn_symm_mk,
    Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, zero_add]
  rw [Homotopy.nullHomotopy'_hom,
    dite_eq_left (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), prismHomotopyComponent_succ]

/-- The prism homotopy over `ℤ` on the summand of a generator `g` of degree `n`: `(-1) ^ n` times
the summand of the prism of `g`, on the orientation `z × [0, 1]`. -/
@[simp]
theorem intChainComplexPrismHomotopy_hom_intChainsLof {n : ℕ} (g : simplicial.{u}.Generator X n)
    (z : (simplicial.{u}.cell g.idx).orientation ⊤) :
    ((intChainComplexPrismHomotopy X).hom n (n + 1)).hom (simplicial.intChainsLof g z) =
      (-1 : ℤ) ^ n • (stdCyl).intChainsLof g.prism
        ((PLCell.simplex.{u} g.idx.down).orientationCylinderInterval ⊤ z) := by
  rw [intChainComplexPrismHomotopy_hom, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    intChainsPrism_intChainsLof]

/-! ### The homotopy over a commutative ring -/

section Chains

variable {R : Type w} [CommRing R]

variable (X R) in
/-- **The prism homotopy over `R`.** The chain homotopy, on the chains over a commutative ring `R`
of the standard simplicial MF-set, from the pushforward along `triangulationCylinderι₁` to the
pushforward along `triangulationCylinderι₀`: the base change of
`SymplecticGeometry.MFSet.intChainComplexPrismHomotopy`, its image under `ModuleCat.baseChange`. -/
-- The end `1` is written out with its universe, which keeps `u` the first universe parameter.
def chainsPrismHomotopy :
    Homotopy (chainsPushforward X R
        (triangulationCylinderι₁ simplicialTriangulation.{u} isOrdered_simplicialTriangulation))
      (chainsPushforward X R stdCylι₀) :=
  (ModuleCat.baseChange ℤ R).mapHomotopy (intChainComplexPrismHomotopy X)

variable (X R) in
/-- The prism homotopy over `R` is, in each pair of degrees, the base change of the prism
homotopy over `ℤ`. -/
@[simp]
theorem chainsPrismHomotopy_hom (i j : ℕ) :
    (chainsPrismHomotopy.{u} X R).hom i j =
      ModuleCat.ofHom (((intChainComplexPrismHomotopy X).hom i j).hom.baseChange R) :=
  (rfl)

variable (R) in
/-- The prism homotopy over `R` from degree `n` to degree `n + 1` on an element `x` is the base
change of `(-1) ^ n` times the prism map at `x`. -/
theorem chainsPrismHomotopy_hom_apply (n : ℕ) (x : R ⊗[ℤ] simplicial.{u}.intChains X n) :
    ((chainsPrismHomotopy X R).hom n (n + 1)).hom x =
      (((-1 : ℤ) ^ n • intChainsPrism X n).baseChange R x) := by
  rw [chainsPrismHomotopy_hom, intChainComplexPrismHomotopy_hom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom]

variable (R) in
/-- The prism homotopy over `R` on the summand of a generator `g` of degree `n`: `(-1) ^ n` times
the summand of the prism of `g`, after the base change of the map `z ↦ z × [0, 1]` of
orientations. -/
theorem chainsPrismHomotopy_hom_chainsLof {n : ℕ} (g : simplicial.{u}.Generator X n) :
    ((chainsPrismHomotopy X R).hom n (n + 1)).hom ∘ₗ chainsLof R g =
      (-1 : ℤ) ^ n • chainsLof R g.prism ∘ₗ
        (((PLCell.simplex.{u} g.idx.down).orientationCylinderInterval ⊤).toLinearMap :
          _ →ₗ[ℤ] ((stdCyl).cell g.prism.idx).orientation ⊤).baseChange
          R := by
  refine TensorProduct.AlgebraTensorModule.ext fun r z => ?_
  rw [LinearMap.comp_apply, chainsLof_tmul, chainsPrismHomotopy_hom_apply,
    LinearMap.baseChange_tmul, LinearMap.smul_apply, intChainsPrism_intChainsLof,
    TensorProduct.tmul_smul, LinearMap.smul_apply]
  -- The orientations of the prism of `g` are those of `interval ⊤` in the cylinder only up to
  -- unfolding the cylinder MF-set, so `rw` cannot rewrite inside the argument of `chainsLof`,
  -- and `LinearMap.comp_apply`, `LinearMap.baseChange_tmul` and `chainsLof_tmul` are applied as a
  -- term.
  exact congrArg _ (chainsLof_tmul g.prism r _).symm

variable (R) in
/-- The prism homotopy over `R` sends an element `x` of the summand of a generator `g` of degree
`n` to `(-1) ^ n` times the summand of the prism of `g`, applied to the base change of the map
`z ↦ z × [0, 1]` of orientations at `x`. -/
theorem chainsPrismHomotopy_hom_chainsLof_apply {n : ℕ} (g : simplicial.{u}.Generator X n)
    (x : R ⊗[ℤ] (simplicial.{u}.cell g.idx).orientation ⊤) :
    ((chainsPrismHomotopy X R).hom n (n + 1)).hom (chainsLof R g x) =
      (-1 : ℤ) ^ n • chainsLof R g.prism
        ((((PLCell.simplex.{u} g.idx.down).orientationCylinderInterval ⊤).toLinearMap :
          _ →ₗ[ℤ] ((stdCyl).cell g.prism.idx).orientation ⊤).baseChange
          R x) :=
  LinearMap.congr_fun (chainsPrismHomotopy_hom_chainsLof R g) x

variable {Y : MFSet.{u}}

variable (X R) in
/-- **Pushforwards from the simplicial MF-set into a saturated MF-set are homotopic.** For a
saturated MF-set `Y` and two morphisms `f g : simplicial ⟶ Y`, the maps of chains over a
commutative ring `R` that they induce, from the chains of `simplicial` on `X` to those of `Y`,
are chain homotopic. This is the homotopy in the proof of [Pardon2016, Lemma 8.7.7], for the
saturation `SymplecticGeometry.MFSet.IsSaturated` of this library, which is not Pardon's. -/
theorem IsSaturated.nonempty_homotopy_chainsPushforward (hY : Y.IsSaturated)
    (f g : simplicial.{u} ⟶ Y) :
    Nonempty (Homotopy (chainsPushforward X R f) (chainsPushforward X R g)) := by
  obtain ⟨h, rfl, rfl⟩ := hY.exists_triangulationCylinder_simplicialTriangulation_hom f g
  rw [chainsPushforward_comp, chainsPushforward_comp]
  exact ⟨((chainsPrismHomotopy X R).compRight (chainsPushforward X R h)).symm⟩

end Chains

end MFSet

end SymplecticGeometry

end
