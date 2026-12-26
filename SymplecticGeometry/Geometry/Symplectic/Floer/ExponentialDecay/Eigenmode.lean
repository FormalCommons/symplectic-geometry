/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Slice
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import SymplecticGeometry.Analysis.Sobolev.Circle.OfContinuousMap
import SymplecticGeometry.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis

/-!
# The eigenmode equations of the slices of a map on the cylinder

Let `S : C(AddCircle 1, F →L[ℝ] F)` be a loop of infinitesimally symplectic maps of a
finite-dimensional complex inner product space `F`, and let `A = I • loopOperator 1 S` be the
asymptotic operator `i (d/dt - S)`, from `H¹` to `H⁰`. For a `C¹` map `ζ : ℝ × ℝ → F` of period
one in `t`, put `η = ∂ₛζ + i (∂ₜζ - S ζ)`, Tau Ceti's `TauCeti.Floer.stationaryCylinderOperator`
for the constant structure `i`. On the slices this reads `∂ₛζ(s) = -A ζ(s) + η(s)`. This file
projects that equation on an eigenvector `b = ι a` of `A`, `A a = λ b`, where `ι : H¹ → H⁰` is the
inclusion: the coefficient `w s = ⟪b, ι ζ(s)⟫` solves the scalar equation
`w' = -λ w + ⟪b, η(s)⟫`.

## Main results

* `TauCeti.Floer.stationaryCylinderOperator_add_snd`: the operator `η` of a map of
  period `c` in `t`, for `J` and `S` of period `c`, has period `c` in `t`.
* `SymplecticGeometry.Floer.ofContinuousMap_liftCurry_stationaryCylinderOperator`: the slice of
  `η` at `s`, in `H⁰`, is the slice of `∂ₛζ` plus `A` applied to the slice of `ζ` in `H¹`.
* `SymplecticGeometry.Floer.hasDerivAt_real_inner_inclusion_circleSobolevSlice`: the eigenmode
  equation `w' = -λ w + ⟪b, η(s)⟫`.

The derivative of `w` is computed under the integral over a period
(`TauCeti.CircleSobolev.hasDerivAt_real_inner_ofContinuousMap_liftCurry`). Moving `A` from the
slice onto the eigenvector uses the symmetry of `A`,
`TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm`, as Tau Ceti's
`TauCeti.CircleSobolev.compLpL_innerSL_cylinderOperator_ae_of_I_smul_loopOperator_eq_smul` does
for `W^{1,2}` trajectories, almost everywhere; here the equation holds at every `s` for a `C¹` map.

The scalar equations of the coefficients are a step of the proof of
`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop` and of its
counterpart at `-∞`, which are linear versions of the exponential decay results of
Robbin–Salamon [RobbinSalamon2001] and of Salamon's lectures [Salamon1999].

No copy of Salamon's lectures [Salamon1999] that is legally free to read was found, so nothing
in this file was compared with them.

## References

* [J. Robbin, D. Salamon, *Asymptotic behaviour of holomorphic strips*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 18 (2001)][RobbinSalamon2001]
* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public noncomputable section

namespace TauCeti.Floer


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The stationary cylinder operator `∂ₛξ + J_t (∂ₜξ - S_t ξ)` of a map `ξ` of period `c` in the
second variable, for `J` and `S` of period `c`, has period `c` in the second variable. -/
theorem stationaryCylinderOperator_add_snd {J : ℝ → AlmostComplexStructure V}
    {S : ℝ → V →L[ℝ] V} {ξ : ℝ × ℝ → V} {c : ℝ} (hJ : ∀ t, J (t + c) = J t)
    (hS : ∀ t, S (t + c) = S t) (hξ : ∀ s t, ξ (s, t + c) = ξ (s, t)) (s t : ℝ) :
    stationaryCylinderOperator J S ξ (s, t + c) =
      stationaryCylinderOperator J S ξ (s, t) := by
  simp only [stationaryCylinderOperator_def, fderiv_add_snd_of_periodic_snd hξ, hξ, hJ, hS]

end TauCeti.Floer

namespace SymplecticGeometry.Floer

open TauCeti TauCeti.CircleSobolev Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {ζ : ℝ × ℝ → F}

/-- The operator `η = ∂ₛζ + i (∂ₜζ - S ζ)` of a `C¹` map `ζ`, as Tau Ceti's stationary cylinder
operator for the constant structure `i` and the loop `S`, is continuous. -/
theorem continuous_stationaryCylinderOperator_ofComplexModule (hζ : ContDiff ℝ 1 ζ) :
    Continuous (Floer.stationaryCylinderOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun t : ℝ ↦ S t) ζ) :=
  Floer.continuous_stationaryCylinderOperator continuous_const
    (S.continuous.comp (AddCircle.continuous_mk' 1)) hζ

omit [FiniteDimensional ℂ F] in
/-- The operator `η = ∂ₛζ + i (∂ₜζ - S ζ)` of a map `ζ` of period one in `t` has period one in
`t`. -/
theorem stationaryCylinderOperator_ofComplexModule_add_one
    (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t)) (s t : ℝ) :
    Floer.stationaryCylinderOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) ζ (s, t + 1) =
      Floer.stationaryCylinderOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S t) ζ (s, t) :=
  Floer.stationaryCylinderOperator_add_snd (fun _ ↦ rfl) (fun t ↦ by simp) hper s t

variable (S) (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t)) (s : ℝ)

/-- **The cylinder equation on a slice.** For a `C¹` map `ζ`, `1`-periodic in `t`, the slice at
`s` of `η = ∂ₛζ + i (∂ₜζ - S ζ)`, in `H⁰`, is the slice of `∂ₛζ` plus the asymptotic operator
`i (d/dt - S)` applied to the slice `circleSobolevSlice hζ hper s` of `ζ` in `H¹`. -/
theorem ofContinuousMap_liftCurry_stationaryCylinderOperator :
    ofContinuousMap 1 (AddCircle.liftCurry
        (Floer.stationaryCylinderOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ S t) ζ)
        (continuous_stationaryCylinderOperator_ofComplexModule hζ)
        (stationaryCylinderOperator_ofComplexModule_add_one hper) s) =
      ofContinuousMap 1 (AddCircle.liftCurry (fun z ↦ fderiv ℝ ζ z (1, 0))
          ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper]) s) +
        I • loopOperator 1 S (circleSobolevSlice hζ hper s) := by
  rw [loopOperator_apply, derivative_circleSobolevSlice, mulLoop_apply,
    toContinuousMap_circleSobolevSlice, ← map_sub, ← map_smul, ← map_add]
  congr 1
  refine TauCeti.AddCircle.continuousMap_ext_coe fun t ↦ ?_
  simp [Floer.stationaryCylinderOperator_ofComplexModule, smul_sub]

/-- **The eigenmode equation.** Let `S` be infinitesimally symplectic, and let `a ∈ H¹` be an
eigenvector of the asymptotic operator `A = i (d/dt - S)`: `A a = λ ι a`, with `ι : H¹ → H⁰` the
inclusion. For a `C¹` map `ζ`, `1`-periodic in `t`, the coefficient `w s = ⟪ι a, ι ζ(s)⟫` of its
slices `ζ(s) = circleSobolevSlice hζ hper s` has derivative `-λ w s + ⟪ι a, η(s)⟫` at every `s`,
where `η(s)` is the slice in `H⁰` of `η = ∂ₛζ + i (∂ₜζ - S ζ)`. -/
theorem hasDerivAt_real_inner_inclusion_circleSobolevSlice
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    {a : CircleSobolev 1 F} {lam : ℝ}
    (ha : I • loopOperator 1 S a = lam • inclusion zero_le_one a) :
    HasDerivAt (fun s ↦ inner ℝ (inclusion zero_le_one a)
        (inclusion zero_le_one (circleSobolevSlice hζ hper s)))
      (-lam * inner ℝ (inclusion zero_le_one a)
          (inclusion zero_le_one (circleSobolevSlice hζ hper s)) +
        inner ℝ (inclusion zero_le_one a) (ofContinuousMap 1 (AddCircle.liftCurry
          (Floer.stationaryCylinderOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
            (fun t : ℝ ↦ S t) ζ)
          (continuous_stationaryCylinderOperator_ofComplexModule hζ)
          (stationaryCylinderOperator_ofComplexModule_add_one hper) s))) s := by
  have hA : inner ℝ (inclusion zero_le_one a) (I • loopOperator 1 S (circleSobolevSlice hζ hper s))
      = lam * inner ℝ (inclusion zero_le_one a)
          (inclusion zero_le_one (circleSobolevSlice hζ hper s)) := by
    rw [← real_inner_I_smul_loopOperator_comm 1 S hS, ha, real_inner_smul_left]
  have h := hasDerivAt_real_inner_ofContinuousMap_liftCurry
    (CircleSobolev.toContinuousMap 1 (by norm_num) a) hζ hper s
  rw [ofContinuousMap_toContinuousMap] at h
  rw [ofContinuousMap_liftCurry_stationaryCylinderOperator S hζ hper, inner_add_right, hA]
  simp only [inclusion_circleSobolevSlice hζ hper] at h ⊢
  convert h using 1
  ring

end SymplecticGeometry.Floer

end
