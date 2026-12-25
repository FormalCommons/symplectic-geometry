/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
public import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The slices of a periodic map on the cylinder as circle Sobolev loops

The exponential decay of a solution `ζ : ℝ × ℝ → F` of a linear Floer equation on a half-cylinder
is proved by expanding its slices `ζ (s, ·)` in an eigenbasis of the asymptotic operator, which
acts on Tau Ceti's Sobolev spaces `TauCeti.CircleSobolev` of loops. This file turns the slices of
a map of period one in `t` into such loops.

For a continuous `ζ` with `ζ (s, t + 1) = ζ (s, t)`, the path of its slices is Tau Ceti's
`TauCeti.AddCircle.liftCurry ζ`, a continuous path `ℝ → C(AddCircle 1, F)`. Its class in
`CircleSobolev 0 F` is `TauCeti.CircleSobolev.ofContinuousMap 1`.

## Main definitions and results

* `TauCeti.CircleSobolev.real_inner_ofContinuousMap_eq_intervalIntegral`: Parseval's identity for
  continuous loops of period `T`, with the mean written as an interval integral over `[0, T]`.
* `TauCeti.CircleSobolev.real_inner_ofContinuousMap_liftCurry`,
  `TauCeti.CircleSobolev.norm_ofContinuousMap_liftCurry_sq`: for maps of period one in `t`, the
  inner product of two slices in `CircleSobolev 0 F` is `∫ t in 0..1, Re ⟪ζ (s, t), η (s, t)⟫`,
  and the squared norm of a slice is `∫ t in 0..1, ‖ζ (s, t)‖ ^ 2`.
* `SymplecticGeometry.Floer.circleSobolevSlice`: for `ζ` of class `C¹`, the slice `ζ (s, ·)` as
  an element of `CircleSobolev 1 F`. Its continuous representative is the slice
  (`SymplecticGeometry.Floer.toContinuousMap_circleSobolevSlice`), its derivative is the class of
  `∂ₜζ (s, ·)` (`SymplecticGeometry.Floer.derivative_circleSobolevSlice`), and its image in
  `CircleSobolev 0 F` is the class of the slice
  (`SymplecticGeometry.Floer.inclusion_circleSobolevSlice`).

The element of `CircleSobolev 1 F` comes from Tau Ceti's
`TauCeti.CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq`, and is unique since a
continuous representative determines the Fourier coefficients
(`TauCeti.CircleSobolev.toContinuousMap_eq_iff`). The passage from the mean over the circle to an
integral over a period follows Tau Ceti's
`TauCeti.CircleSobolev.integral_norm_sq_eq_mul_norm_ofContinuousMap_sq`.

The slices of a map on a strip or a cylinder, read in `L²(S¹)` and expanded in eigenfunctions of
the asymptotic operator, are the setting of the decay estimates of Robbin–Salamon and Salamon.

## References

* [J. Robbin, D. Salamon, *Asymptotic behaviour of holomorphic strips*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 18 (2001)][RobbinSalamon2001]
* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.CircleSobolev

variable (T : ℝ) [Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- **Parseval's identity on a period.** The real inner product in `H⁰` of the Fourier
coefficient sequences of continuous loops `f`, `g` of period `T` is
`T⁻¹ * ∫ t in 0..T, Re ⟪f t, g t⟫`. -/
theorem real_inner_ofContinuousMap_eq_intervalIntegral (f g : C(AddCircle T, F)) :
    inner ℝ (ofContinuousMap T f) (ofContinuousMap T g) =
      T⁻¹ * ∫ t in 0..T, (inner ℂ (f t) (g t)).re := by
  have h := AddCircle.intervalIntegral_preimage T 0 fun x ↦ (inner ℂ (f x) (g x)).re
  rw [zero_add] at h
  rw [real_inner_ofContinuousMap, AddCircle.integral_haarAddCircle, smul_eq_mul, h]

variable {ζ η : ℝ × ℝ → F}

/-- **Parseval's identity for slices.** For continuous maps `ζ`, `η` on `ℝ × ℝ` of period one in
the second variable, the real inner product in `H⁰` of their slices at `s` is
`∫ t in 0..1, Re ⟪ζ (s, t), η (s, t)⟫`. -/
theorem real_inner_ofContinuousMap_liftCurry (hζ : Continuous ζ)
    (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t)) (hη : Continuous η)
    (hηper : ∀ s t, η (s, t + 1) = η (s, t)) (s : ℝ) :
    inner ℝ (ofContinuousMap 1 (AddCircle.liftCurry ζ hζ hζper s))
        (ofContinuousMap 1 (AddCircle.liftCurry η hη hηper s)) =
      ∫ t in 0..1, (inner ℂ (ζ (s, t)) (η (s, t))).re := by
  simp [real_inner_ofContinuousMap_eq_intervalIntegral]

/-- **Parseval's identity for a slice.** For a continuous map `ζ` on `ℝ × ℝ` of period one in the
second variable, the squared norm in `H⁰` of its slice at `s` is `∫ t in 0..1, ‖ζ (s, t)‖ ^ 2`. -/
theorem norm_ofContinuousMap_liftCurry_sq (hζ : Continuous ζ)
    (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t)) (s : ℝ) :
    ‖ofContinuousMap 1 (AddCircle.liftCurry ζ hζ hper s)‖ ^ 2 = ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_ofContinuousMap_liftCurry]
  simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

end TauCeti.CircleSobolev

namespace SymplecticGeometry.Floer

open TauCeti TauCeti.CircleSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ζ : ℝ × ℝ → F}

/-- A finite-dimensional complex space is complete, as continuous representatives need. -/
local instance instCompleteSpaceCircleSobolevSlice : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- The slice at `s` of a `C¹` map `ζ` of period one in the second variable is the continuous
representative of an element of `H¹` whose derivative is the class of the slice of `∂ₜζ`. -/
private theorem exists_circleSobolevSlice (hζ : ContDiff ℝ 1 ζ)
    (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t)) (s : ℝ) :
    ∃ a : CircleSobolev 1 F,
      CircleSobolev.toContinuousMap 1 (by norm_num) a =
          AddCircle.liftCurry ζ hζ.continuous hper s ∧
        derivative 1 (show (0 : ℝ) + 1 ≤ 1 by norm_num) a =
          ofContinuousMap 1 (AddCircle.liftCurry (fun z ↦ fderiv ℝ ζ z (0, 1))
            ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
            (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper]) s) :=
  exists_toContinuousMap_eq_and_derivative_eq 1 _ _ fun x ↦ by
    simpa using hasDerivAt_slice_right ((hζ.differentiable one_ne_zero) (s, x))

/-- The slice `t ↦ ζ (s, t)` of a `C¹` map `ζ` of period one in the second variable, as an
element of the Sobolev space `H¹` of loops on `AddCircle 1`: the element whose continuous
representative is the slice (`toContinuousMap_circleSobolevSlice`). Its derivative in `H⁰` is the
class of the slice of `∂ₜζ = fderiv ℝ ζ · (0, 1)` (`derivative_circleSobolevSlice`). -/
def circleSobolevSlice (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t)) (s : ℝ) :
    CircleSobolev 1 F :=
  (exists_circleSobolevSlice hζ hper s).choose

variable (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + 1) = ζ (s, t)) (s : ℝ)

/-- The continuous representative of `circleSobolevSlice hζ hper s` is the slice of `ζ` at `s`. -/
theorem toContinuousMap_circleSobolevSlice :
    CircleSobolev.toContinuousMap 1 (by norm_num) (circleSobolevSlice hζ hper s) =
      AddCircle.liftCurry ζ hζ.continuous hper s :=
  (exists_circleSobolevSlice hζ hper s).choose_spec.1

/-- The continuous representative of `circleSobolevSlice hζ hper s` takes the value `ζ (s, t)` at
the class of `t`. -/
@[simp]
theorem toContinuousMap_circleSobolevSlice_apply_coe (t : ℝ) :
    CircleSobolev.toContinuousMap 1 (by norm_num) (circleSobolevSlice hζ hper s) t = ζ (s, t) := by
  rw [toContinuousMap_circleSobolevSlice, AddCircle.liftCurry_apply_coe]

/-- The derivative in `H⁰` of `circleSobolevSlice hζ hper s` is the class of the slice at `s` of
the derivative `∂ₜζ = fderiv ℝ ζ · (0, 1)`. -/
theorem derivative_circleSobolevSlice (hc : Continuous fun z ↦ fderiv ℝ ζ z (0, 1))
    (hp : ∀ s t, fderiv ℝ ζ (s, t + 1) (0, 1) = fderiv ℝ ζ (s, t) (0, 1)) :
    derivative 1 (show (0 : ℝ) + 1 ≤ 1 by norm_num) (circleSobolevSlice hζ hper s) =
      ofContinuousMap 1 (AddCircle.liftCurry _ hc hp s) :=
  (exists_circleSobolevSlice hζ hper s).choose_spec.2

/-- The image of `circleSobolevSlice hζ hper s` in `H⁰` is the class of the slice of `ζ` at `s`. -/
theorem inclusion_circleSobolevSlice :
    inclusion zero_le_one (circleSobolevSlice hζ hper s) =
      ofContinuousMap 1 (AddCircle.liftCurry ζ hζ.continuous hper s) := by
  rw [← toContinuousMap_circleSobolevSlice hζ hper s, ofContinuousMap_toContinuousMap]

/-- **Parseval's identity for a `C¹` slice.** The squared norm in `H⁰` of the image of
`circleSobolevSlice hζ hper s` is `∫ t in 0..1, ‖ζ (s, t)‖ ^ 2`. -/
theorem norm_inclusion_circleSobolevSlice_sq :
    ‖inclusion zero_le_one (circleSobolevSlice hζ hper s)‖ ^ 2 = ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 := by
  rw [inclusion_circleSobolevSlice, norm_ofContinuousMap_liftCurry_sq]

end SymplecticGeometry.Floer

end
