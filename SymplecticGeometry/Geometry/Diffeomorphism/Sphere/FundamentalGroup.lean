/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Covering.Basic
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Smale
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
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

* `IsCoveringMap.not_homotopic_refl_of_lift`: a loop downstairs that lifts through a covering map
  to a path with distinct endpoints is not homotopic to the constant loop.
* `SymplecticGeometry.rotationLoopPath_one_eq`: the rotation loop of degree `1` at time `t` is
  the image, under `SU(2) → SO(3) → roundDiffPlus ≃ diffPlus`, of the element
  `diag(e^{-iπt}, e^{iπt})` of `SU(2)`.
* `SymplecticGeometry.not_homotopic_rotationLoopPath_one_refl` and
  `SymplecticGeometry.fromPath_rotationLoopPath_one_ne_one`: the rotation loop of degree `1` is
  not null-homotopic in `diffPlus`.
* `SymplecticGeometry.eq_one_or_eq_fromPath_rotationLoopPath_one`: every element of the
  fundamental group of `diffPlus` at the identity is `1` or the class of that loop.

## Implementation notes

The path `t ↦ diag(e^{-iπt}, e^{iπt})` runs in `SU(2)` from `1` to `-1`, and the rotation loop of
degree `1` is its image in `diffPlus`: on the Riemann sphere the rotation by `e^{2πit}` is the
Möbius transformation of this matrix (`SymplecticGeometry.diffeomorphSmul_circleExp`), and its
conjugate on the round sphere is the rotation `SU2.toSO3` of the matrix
(`SymplecticGeometry.diffCongr_mobiusHom_toPSL`). A null-homotopy of the loop in `diffPlus` is
carried to `SO(3)` by the retraction `SymplecticGeometry.roundDiffPlusToSpecialOrthogonal`,
which is a left inverse of the inclusion of `SO(3)`. There the loop lifts, through Tau Ceti's
covering map `TauCeti.SU2.isCoveringMap_toSO3`, to a path that does not close up, so by the
homotopy invariance of the monodromy of a covering map (Mathlib's
`IsCoveringMap.monodromy_eq_apply_one`) it is not null-homotopic.

## References

* [S. Smale, *Diffeomorphisms of the 2-sphere*][Smale1959].
-/

public section

open scoped unitInterval Real
open Matrix TauCeti

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **A loop with a non-closed lift is not null-homotopic.** If a loop `γ` at `x` lifts through a
covering map `p` to a path from `e` to `e' ≠ e`, then `γ` is not homotopic to the constant loop
at `x`. -/
theorem not_homotopic_refl_of_lift (hp : IsCoveringMap p) {x : X} {γ : Path x x} {e e' : E}
    (Γ : Path e e') (hΓ : ∀ t, p (Γ t) = γ t) (he : e' ≠ e) :
    ¬ γ.Homotopic (Path.refl x) := by
  intro H
  have hx : p e = x := by rw [← Γ.source, hΓ, γ.source]
  have h₁ := hp.monodromy_eq_apply_one (γ := γ) (e := ⟨e, hx⟩) (Γ := Γ.toContinuousMap)
    (funext hΓ) Γ.source
  have h₂ := hp.monodromy_eq_apply_one (γ := Path.refl x) (e := ⟨e, hx⟩)
    (Γ := ContinuousMap.const I e) (funext fun _ ↦ hx) rfl
  rw [Path.Homotopic.Quotient.eq.2 H] at h₁
  exact he (by simpa using h₁.symm.trans h₂)

end IsCoveringMap

namespace SymplecticGeometry

open scoped TauCeti.DiffeomorphWeakWhitney TauCeti.ComplexManifold

/-- The rotation loop of degree `n`, run once along the unit interval: the loop
`t ↦ rotationLoop n t` at the identity of `diffPlus`. -/
noncomputable def rotationLoopPath (n : ℤ) : Path (1 : diffPlus) 1 where
  toFun t := rotationLoop n ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := (continuous_rotationLoop n).comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtypeVal)
  source' := by simp
  target' := by rw [Set.Icc.coe_one, AddCircle.coe_period, rotationLoop_zero_right]

/-- At time `t`, the loop `rotationLoopPath n` is `rotationLoop n t`. -/
@[simp]
theorem rotationLoopPath_apply (n : ℤ) (t : I) :
    rotationLoopPath n t = rotationLoop n ((t : ℝ) : AddCircle (1 : ℝ)) :=
  (rfl)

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

/-- The element `diag(e^{-iπ}, e^{iπ}) = -1` of `SU(2)` is not the identity. -/
private theorem torusExp_neg_pi_ne_one : SU2.torusExp (-π) ≠ 1 := by
  rw [Ne, SU2.torusExp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h : ((2 * n + 1 : ℤ) : ℝ) * π = 0 := by
    push_cast
    linarith
  rcases mul_eq_zero.1 h with h | h
  · have : 2 * n + 1 = 0 := by exact_mod_cast h
    omega
  · exact Real.pi_ne_zero h

/-- The element `diag(e^{-iπ}, e^{iπ}) = -1` of `SU(2)` acts trivially on `ℝ³`. -/
private theorem toSO3_torusExp_neg_pi : SU2.toSO3 (SU2.torusExp (-π)) = 1 := by
  rw [SU2.toSO3_eq_one_iff]
  refine Or.inr ?_
  ext i j
  rw [SU2.coe_torusExp]
  fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]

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
    torusExp_neg_pi_ne_one (H.map g)
  -- `g` is the retraction read in `SO(3)` after conjugation to the round sphere.
  change SU2.toSO3 (SU2.torusExp (-(π * t))) =
    roundDiffPlusToSpecialOrthogonal (diffPlusEquivRoundDiffPlus (rotationLoopPath 1 t))
  rw [rotationLoopPath_one_eq, ContinuousMulEquiv.apply_symm_apply,
    roundDiffPlusToSpecialOrthogonal_specialOrthogonalToRoundDiffPlus]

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

end SymplecticGeometry

end
