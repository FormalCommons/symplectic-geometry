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
import SymplecticGeometry.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# The slices of a periodic map on the cylinder as circle Sobolev loops

The exponential decay of a solution `ζ : ℝ × ℝ → F` of a linear Floer equation on a half-cylinder
is proved by expanding its slices `ζ (s, ·)` in an eigenbasis of the asymptotic operator, which
acts on Tau Ceti's Sobolev spaces `TauCeti.CircleSobolev` of loops. This file turns the slices of
a map of period one in `t` into such loops.

For a continuous `ζ` with `ζ (s, t + 1) = ζ (s, t)`, the path of its slices is Tau Ceti's
`AddCircle.liftCurry ζ`, a continuous path `ℝ → C(AddCircle 1, F)`. Its class in
`CircleSobolev 0 F` is `TauCeti.CircleSobolev.ofContinuousMap 1`.

## Main definitions and results

* `SymplecticGeometry.Floer.circleSobolevSlice`: for `ζ` of class `C¹`, the slice `ζ (s, ·)` as
  an element of `CircleSobolev 1 F`. Its continuous representative is the slice
  (`SymplecticGeometry.Floer.toContinuousMap_circleSobolevSlice`), its derivative is the class of
  `∂ₜζ (s, ·)` (`SymplecticGeometry.Floer.derivative_circleSobolevSlice`), and its image in
  `CircleSobolev 0 F` is the class of the slice
  (`SymplecticGeometry.Floer.inclusion_circleSobolevSlice`).
* `SymplecticGeometry.Floer.norm_inclusion_circleSobolevSlice_sq`: Parseval's identity for that
  image, `∫ t in 0..1, ‖ζ (s, t)‖ ^ 2`, from
  `TauCeti.CircleSobolev.norm_ofContinuousMap_liftCurry_sq`.
* `SymplecticGeometry.Floer.norm_inclusion_circleSobolevSlice_le` and
  `SymplecticGeometry.Floer.intervalIntegral_norm_sq_le_of_norm_inclusion_circleSobolevSlice_le`:
  passing bounds between the slice `ζ (s, ·)` and the norm of that image.

The element of `CircleSobolev 1 F` comes from Tau Ceti's
`TauCeti.CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq`, and is unique since a
continuous representative determines the Fourier coefficients
(`TauCeti.CircleSobolev.toContinuousMap_eq_iff`).

`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop` and its
counterpart at `-∞` bound a solution through its slices, read in `L²(S¹)`; those theorems are
linear versions of the exponential decay results of Robbin–Salamon [RobbinSalamon2001] and of
Salamon's lectures [Salamon1999].

No copy of Salamon's lectures [Salamon1999] that is legally free to read was found, so nothing
in this file was compared with them.

## References

* [J. Robbin, D. Salamon, *Asymptotic behaviour of holomorphic strips*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 18 (2001)][RobbinSalamon2001]
* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public noncomputable section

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
theorem derivative_circleSobolevSlice :
    derivative 1 (show (0 : ℝ) + 1 ≤ 1 by norm_num) (circleSobolevSlice hζ hper s) =
      ofContinuousMap 1 (AddCircle.liftCurry (fun z ↦ fderiv ℝ ζ z (0, 1))
        ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper]) s) :=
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
  rw [inclusion_circleSobolevSlice, norm_ofContinuousMap_liftCurry_sq, inv_one, one_mul]

/-- A bound `‖ζ (s, t)‖ ≤ M` for every `t` bounds the norm in `H⁰` of the image of
`circleSobolevSlice hζ hper s` by `M`. -/
theorem norm_inclusion_circleSobolevSlice_le {M : ℝ} (h : ∀ t, ‖ζ (s, t)‖ ≤ M) :
    ‖inclusion zero_le_one (circleSobolevSlice hζ hper s)‖ ≤ M := by
  rw [inclusion_circleSobolevSlice]
  refine norm_ofContinuousMap_le_of_forall_norm_le_const fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | H t => simpa only [AddCircle.liftCurry_apply_coe] using h t

/-- If the image of `circleSobolevSlice hζ hper s` in `H⁰` has norm at most `r`, then
`∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 ≤ r ^ 2`. -/
theorem intervalIntegral_norm_sq_le_of_norm_inclusion_circleSobolevSlice_le {r : ℝ}
    (h : ‖inclusion zero_le_one (circleSobolevSlice hζ hper s)‖ ≤ r) :
    ∫ t in 0..1, ‖ζ (s, t)‖ ^ 2 ≤ r ^ 2 := by
  rw [← norm_inclusion_circleSobolevSlice_sq hζ hper s]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end SymplecticGeometry.Floer

end
