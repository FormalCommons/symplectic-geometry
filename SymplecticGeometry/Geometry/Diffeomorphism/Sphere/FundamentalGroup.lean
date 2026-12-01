/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Smale
public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Topology.Homotopy.AddCircle
import SymplecticGeometry.RepresentationTheory.SU2.Basic
import SymplecticGeometry.Topology.Homotopy.AddCircle
import SymplecticGeometry.Topology.Homotopy.Covering
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# The rotation loop generates the fundamental group of `Diff⁺(S²)`

The rotation loop `SymplecticGeometry.rotationLoop 1` of degree `1`, which turns the Riemann
sphere once about the axis through `0` and `∞`, represents the nontrivial element of the
fundamental group of `SymplecticGeometry.diffPlus` at the identity, a group of order two by
Smale's theorem (`SymplecticGeometry.roundDiffPlusFundamentalGroupMulEquiv`).

## Main definitions

* `SymplecticGeometry.rotationLoopPath n`: the rotation loop of degree `n`, run once along the
  unit interval, as a loop at the identity of `diffPlus`.

## Main results

* `SymplecticGeometry.rotationLoopPath_one_eq`: the rotation loop of degree `1` at time `t` is
  the image, under `SU(2) → SO(3) → roundDiffPlus ≃ diffPlus`, of the element
  `diag(e^{-iπt}, e^{iπt})` of `SU(2)`.
* `SymplecticGeometry.not_homotopic_rotationLoopPath_one_refl` and
  `SymplecticGeometry.fromPath_rotationLoopPath_one_ne_one`: the rotation loop of degree `1` is
  not null-homotopic in `diffPlus`.
* `SymplecticGeometry.eq_one_or_eq_fromPath_rotationLoopPath_one`: every element of the
  fundamental group of `diffPlus` at the identity is `1` or the class of that loop.
* `SymplecticGeometry.exists_homotopic_mul_rotationLoop`: every continuous loop `γ` in `diffPlus`,
  parametrized by `AddCircle 1`, is freely homotopic to `θ ↦ γ 0 * rotationLoop ε θ` with
  `ε = 0` or `ε = 1`.

## Implementation notes

The path `t ↦ diag(e^{-iπt}, e^{iπt})` runs in `SU(2)` from `1` to `-1`, and the rotation loop of
degree `1` is its image in `diffPlus`: on the Riemann sphere the rotation by `e^{2πit}` is the
Möbius transformation of this matrix (`SymplecticGeometry.diffeomorphSmul_circleExp`), and its
conjugate on the round sphere is the rotation `SU2.toSO3` of the matrix
(`SymplecticGeometry.diffCongr_mobiusHom_toPSL`). A null-homotopy of the loop in `diffPlus` is
carried to `SO(3)` by the retraction `SymplecticGeometry.roundDiffPlusToSpecialOrthogonal`,
which is a left inverse of the inclusion of `SO(3)`. There the loop lifts, through Tau Ceti's
covering map `TauCeti.SU2.isCoveringMap_toSO3`, to a path that does not close up, so by the
homotopy invariance of lifts through a covering map
(`IsCoveringMap.not_homotopic_refl_of_lift`) it is not null-homotopic. The same argument, in the
general linear group, proves Tau Ceti's `TauCeti.not_homotopicRel_circleRotationLoop_const`. The
loop `rotationLoopPath n` is read off the circle by Tau Ceti's `ContinuousMap.toLoop`.

For a free loop `γ`, the loop `(γ 0)⁻¹ * γ` starts at the identity, so its class is that of
`rotationLoopPath 0` or of `rotationLoopPath 1`. A homotopy of these loops relative to their ends
is a free homotopy of the circle maps (`ContinuousMap.homotopic_of_homotopic_toLoop`), and left
multiplication by `γ 0` carries it back to `γ`.

## References

* [S. Smale, *Diffeomorphisms of the 2-sphere*][Smale1959].
-/

public section

open scoped unitInterval Real
open Matrix TauCeti

namespace SymplecticGeometry

open scoped TauCeti.DiffeomorphWeakWhitney TauCeti.ComplexManifold

/-- The rotation loop of degree `n`, run once along the unit interval: the loop
`t ↦ rotationLoop n t` at the identity of `diffPlus`. -/
noncomputable def rotationLoopPath (n : ℤ) : Path (1 : diffPlus) 1 :=
  (ContinuousMap.mk (rotationLoop n) (continuous_rotationLoop n)).toLoop.cast
    (rotationLoop_zero_right n).symm (rotationLoop_zero_right n).symm

/-- The loop `rotationLoopPath n` is the loop of the circle map `rotationLoop n`. -/
theorem rotationLoopPath_def (n : ℤ) :
    rotationLoopPath n =
      (ContinuousMap.mk (rotationLoop n) (continuous_rotationLoop n)).toLoop.cast
        (rotationLoop_zero_right n).symm (rotationLoop_zero_right n).symm :=
  (rfl)

/-- At time `t`, the loop `rotationLoopPath n` is `rotationLoop n t`. -/
@[simp]
theorem rotationLoopPath_apply (n : ℤ) (t : I) :
    rotationLoopPath n t = rotationLoop n ((t : ℝ) : AddCircle (1 : ℝ)) := by
  rw [rotationLoopPath, Path.cast_coe, ContinuousMap.toLoop_apply, mul_one, ContinuousMap.coe_mk]

/-- The rotation loop of degree `0` is the constant loop at the identity. -/
@[simp]
theorem rotationLoopPath_zero : rotationLoopPath 0 = Path.refl 1 := by
  ext t
  simp

/-- The rotation loop of degree `0` is the trivial class of the fundamental group. -/
theorem fromPath_rotationLoopPath_zero :
    FundamentalGroup.fromPath (.mk (rotationLoopPath 0)) = 1 := by
  rw [rotationLoopPath_zero, Path.Homotopic.Quotient.mk_refl, FundamentalGroup.one_def]

/-- **The rotation loop of degree `1` comes from `SU(2)`.** At time `t`, the rotation loop of
degree `1` is the conjugate on the Riemann sphere of the rotation `SU2.toSO3` of the matrix
`diag(e^{-iπt}, e^{iπt})` of `SU(2)`, restricted to the round sphere. -/
theorem rotationLoopPath_one_eq (t : I) :
    rotationLoopPath 1 t = diffPlusEquivRoundDiffPlus.symm
      (specialOrthogonalToRoundDiffPlus (SU2.toSO3 (SU2.torusExp (-(π * t))))) := by
  rw [ContinuousMulEquiv.eq_symm_apply]
  refine Subtype.ext ?_
  rw [coe_diffPlusEquivRoundDiffPlus_apply, coe_specialOrthogonalToRoundDiffPlus_apply,
    ← diffCongr_mobiusHom_toPSL, rotationLoopPath_apply, coe_rotationLoop, zpow_one,
    coe_circleRotationHom, AddCircle.toCircle_apply_mk, diffeomorphSmul_circleExp]
  congr 4
  ring

/-- **The rotation loop of degree `1` is not null-homotopic** in the orientation preserving
diffeomorphisms `diffPlus` of the sphere: one full turn about an axis is not homotopic, through
loops at the identity, to the constant loop. -/
theorem not_homotopic_rotationLoopPath_one_refl :
    ¬ (rotationLoopPath 1).Homotopic (Path.refl 1) := by
  intro H
  -- Read in `SO(3)` through the retraction, the loop lifts through `SU(2) → SO(3)` to the path
  -- `t ↦ diag(e^{-iπt}, e^{iπt})`, from `1` to `-1`.
  let g : C(diffPlus, specialOrthogonalGroup (Fin 3) ℝ) :=
    roundDiffPlusToSpecialOrthogonal.comp (diffPlusEquivRoundDiffPlus : C(diffPlus, roundDiffPlus))
  let Γ : Path (1 : SU2) (SU2.torusExp (-π)) :=
    { toFun t := SU2.torusExp (-(π * t))
      continuous_toFun := SU2.continuous_torusExp.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  refine SU2.isCoveringMap_toSO3.not_homotopic_refl_of_lift Γ (fun t ↦ ?_)
    SU2.torusExp_neg_pi_ne_one (H.map g)
  rw [Path.map_coe, Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
    rotationLoopPath_one_eq, ContinuousMulEquiv.apply_symm_apply,
    roundDiffPlusToSpecialOrthogonal_specialOrthogonalToRoundDiffPlus]
  simp only [Γ, Path.coe_mk_mk]

/-- **The rotation loop of degree `1` is the nontrivial class** of the fundamental group of
`diffPlus` at the identity. -/
theorem fromPath_rotationLoopPath_one_ne_one :
    FundamentalGroup.fromPath (.mk (rotationLoopPath 1)) ≠ 1 := fun h ↦
  not_homotopic_rotationLoopPath_one_refl
    (Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h))

/-- **The fundamental group of `Diff⁺(S²)` is generated by the rotation loop.** Every element of
the fundamental group of `diffPlus` at the identity is `1` or the class of the rotation loop of
degree `1`. -/
theorem eq_one_or_eq_fromPath_rotationLoopPath_one (x : FundamentalGroup diffPlus 1) :
    x = 1 ∨ x = FundamentalGroup.fromPath (.mk (rotationLoopPath 1)) := by
  let e : FundamentalGroup diffPlus 1 ≃* Multiplicative (ZMod 2) :=
    (FundamentalGroup.homeomorphMulEquivOfEq diffPlusEquivRoundDiffPlus.toHomeomorph
      (map_one diffPlusEquivRoundDiffPlus)).trans roundDiffPlusFundamentalGroupMulEquiv
  have key : ∀ u v : Multiplicative (ZMod 2), v ≠ 1 → u = 1 ∨ u = v := by decide
  have hv : e (FundamentalGroup.fromPath (.mk (rotationLoopPath 1))) ≠ 1 :=
    (map_ne_one_iff e e.injective).2 fromPath_rotationLoopPath_one_ne_one
  rcases key (e x) _ hv with h | h
  · exact Or.inl (e.injective (h.trans (map_one e).symm))
  · exact Or.inr (e.injective h)

/-- **Loops in `Diff⁺(S²)` up to homotopy.** Every continuous loop `γ` in `diffPlus`,
parametrized by `AddCircle 1`, is freely homotopic to the loop `θ ↦ γ 0 * rotationLoop ε θ` for
`ε = 0` or `ε = 1`: the constant loop at `γ 0` or the rotation loop of degree `1` translated
by `γ 0`. -/
theorem exists_homotopic_mul_rotationLoop (γ : C(AddCircle (1 : ℝ), diffPlus)) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      γ.Homotopic ⟨fun θ ↦ γ 0 * rotationLoop ε θ,
        continuous_const.mul (continuous_rotationLoop ε)⟩ := by
  -- The loop `δ = (γ 0)⁻¹ * γ` starts at the identity; its class is that of a rotation loop.
  let δ : C(AddCircle (1 : ℝ), diffPlus) := ⟨fun θ ↦ (γ 0)⁻¹ * γ θ, by fun_prop⟩
  have hδ : δ 0 = 1 := by simp [δ]
  obtain ⟨ε, hε, h⟩ : ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      FundamentalGroup.fromPath (.mk (δ.toLoop.cast hδ.symm hδ.symm)) =
        FundamentalGroup.fromPath (.mk (rotationLoopPath ε)) := by
    rcases eq_one_or_eq_fromPath_rotationLoopPath_one
      (FundamentalGroup.fromPath (.mk (δ.toLoop.cast hδ.symm hδ.symm))) with h | h
    · exact ⟨0, .inl rfl, h.trans fromPath_rotationLoopPath_zero.symm⟩
    · exact ⟨1, .inr rfl, h⟩
  replace h := Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h)
  rw [rotationLoopPath_def] at h
  -- So `δ` is homotopic to the rotation loop, and `γ = γ 0 * δ` to its translate.
  refine ⟨ε, hε, ?_⟩
  convert (ContinuousMap.Homotopic.refl (ContinuousMap.mulLeft (γ 0))).comp
    (ContinuousMap.homotopic_of_homotopic_toLoop (g := ⟨rotationLoop ε, continuous_rotationLoop ε⟩)
      hδ (rotationLoop_zero_right ε) h) using 1 <;>
    ext θ <;> simp [δ]

end SymplecticGeometry

end
