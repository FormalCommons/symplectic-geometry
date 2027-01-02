/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.Analysis.Calculus.ContDiff.OfReal

/-!
# Cylindrical coordinates of the punctured plane

Every `z ≠ 0` in `ℂ` is `exp (2π (s + i t))` for a unique `s : ℝ` and a unique class
`t : AddCircle (1 : ℝ)`, namely `s = log ‖z‖ / (2π)` and `t` the class of `arg z / (2π)`.
This identifies the punctured plane with the cylinder `ℝ × S¹`, `S¹ = ℝ / ℤ`, with `s → -∞`
at `0` and `s → +∞` at `∞`. These are the coordinates `(s, t)` on the cylinders of the domains
of Floer trajectories. The necks of the nodes of glued curves are read in the related
coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` of a punctured disc of radius `ρ₀`.

## Main definitions

* `Complex.cylinderCoord`: the map `z ↦ (log ‖z‖ / (2π), [arg z / (2π)])` from `ℂ` to
  `ℝ × AddCircle 1`; its value at `0` is `(0, 0)`.
* `Complex.cylinderExp`: the map `(s, t) ↦ exp (2π (s + i t))` from `ℝ × AddCircle 1` to `ℂ`.
* `Complex.cylinderCoordHomeomorph`: the homeomorphism `{z : ℂ // z ≠ 0} ≃ₜ ℝ × AddCircle 1`
  given by these two maps.
* `Complex.cylinderEnds`: the points `(s, t)` of `ℝ × ℝ` that `(s, t) ↦ exp (2π (s + i t))`
  sends into the open disc of radius `ρ₀` about `0` or about `∞`.
* `OnePoint.cylinderCoord`: the extension of `Complex.cylinderCoord` to the Riemann sphere
  `OnePoint ℂ`, with the value `(0, 0)` at `∞` as at `0`.
* `Complex.neckExp`: the neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` from `ℝ × ℝ` to `ℂ`.

## Main results

* `Complex.cylinderExp_re_div_im_div`: `exp L` is the point `(Re L / (2π), [Im L / (2π)])` of
  the cylinder.
* `Complex.cylinderExp_cylinderCoord`, `Complex.cylinderCoord_cylinderExp`: the two maps are
  inverse to each other on `ℂ \ {0}`; in particular `Complex.cylinderExp_injective`.
* `Complex.mem_cylinderEnds_iff_norm_cylinderExp`: the description of `Complex.cylinderEnds`
  through `Complex.cylinderExp`.
* `Complex.cylinderExp_add`, `Complex.cylinderCoord_mul`: they exchange addition on the
  cylinder and multiplication on `ℂ \ {0}`.
* `Complex.cylinderCoord_ofReal_of_nonneg`: the cylindrical coordinates of a real `r ≥ 0` are
  `(log r / (2π), 0)`.
* `OnePoint.cylinderCoord_coe_mul`: on the Riemann sphere, the dilation by `a ≠ 0` adds
  `Complex.cylinderCoord a` to the cylindrical coordinates, translating `s` by `log ‖a‖ / (2π)`
  and rotating `t` by the class of `arg a / (2π)`.
* `Complex.hasFDerivAt_cylinderExp_mk`, `Complex.contDiff_cylinderExp_mk`: the map
  `(s, t) ↦ Complex.cylinderExp (s, [t])` from `ℝ × ℝ` to `ℂ` is `C^n` for every `n`, with
  derivative `2π e^{2π(s + i t)}` times the identification `ℝ × ℝ ≃ ℂ`.
* `Complex.hasFDerivAt_neckExp`: the derivative `(a, b) ↦ -ρ₀ e^{-s - 2π i t} (a + 2π i b)` of
  the neck coordinates; in particular `Complex.continuous_neckExp`.
* `Complex.fderiv_neckExp_apply`, `Complex.fderiv_neckExp_apply_one_zero`: that derivative at
  `q` on `v` is `-z (v₁ + 2π i v₂)`, at `z = neckExp ρ₀ q`, and `-z` on `∂s`.
* `Complex.norm_neckExp`, `Complex.tendsto_neckExp_atTop_prod_top`: the neck coordinates have
  norm `|ρ₀| e^{-s}` and tend to `0` as `s → +∞`, uniformly in `t`.
* `Complex.injOn_neckExp`, `Complex.neckExp_image_Ici_prod_Ico`: they are injective on
  `ℝ × [0, 1)`, and map `[0, ∞) × [0, 1)` onto the punctured closed disc of radius `ρ₀ > 0`.
* `Complex.neckExp_mem_closedBall`: they send the half-plane `s ≥ 0` into the closed disc.
* `Complex.fderiv_comp_neckExp_apply`: the chain rule along the neck coordinates.
* `Complex.continuousOn_cylinderCoord`, `OnePoint.continuousOn_cylinderCoord`: continuity away
  from `0`, and away from `0` and `∞`.
* `Complex.tendsto_cylinderCoord_fst_nhdsNE_zero`, `Complex.tendsto_cylinderCoord_fst_cocompact`,
  `OnePoint.tendsto_cylinderCoord_fst_nhdsNE_coe_zero`,
  `OnePoint.tendsto_cylinderCoord_fst_nhdsNE_infty`: `s → -∞` at `0` and `s → +∞` at `∞`.
* `OnePoint.map_cylinderExp_atBot_prod_top`, `OnePoint.map_cylinderExp_atTop_prod_top`: the ends
  `s → -∞` and `s → +∞` of the cylinder are the punctured neighbourhoods of `0` and `∞`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer trajectory domains carry cylindrical
  coordinates on their cylinders.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6, for the coordinates on the
  necks of glued curves.
-/

public section

open Filter Real Topology

namespace Complex

/-- The cylindrical coordinates `(s, t) ∈ ℝ × ℝ/ℤ` of a complex number `z`, characterized for
`z ≠ 0` by `z = exp (2π (s + i t))`: `s = log ‖z‖ / (2π)` and `t` is the class of
`arg z / (2π)`. At `z = 0` the formula gives `(0, 0)`. -/
noncomputable def cylinderCoord (z : ℂ) : ℝ × AddCircle (1 : ℝ) :=
  (Real.log ‖z‖ / (2 * π), ((arg z / (2 * π) : ℝ) : AddCircle (1 : ℝ)))

theorem cylinderCoord_def (z : ℂ) :
    cylinderCoord z = (Real.log ‖z‖ / (2 * π), ((arg z / (2 * π) : ℝ) : AddCircle (1 : ℝ))) :=
  (rfl)

@[simp]
theorem cylinderCoord_fst (z : ℂ) : (cylinderCoord z).1 = Real.log ‖z‖ / (2 * π) := by
  rw [cylinderCoord_def]

@[simp]
theorem cylinderCoord_snd (z : ℂ) :
    (cylinderCoord z).2 = ((arg z / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [cylinderCoord_def]

@[simp]
theorem cylinderCoord_zero : cylinderCoord 0 = (0, 0) := by
  simp [cylinderCoord_def]

/-- The cylindrical coordinates of a nonnegative real `r` are `(log r / (2π), 0)`; for `r = 0`
both sides are `(0, 0)`. -/
@[simp]
theorem cylinderCoord_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    cylinderCoord (r : ℂ) = (Real.log r / (2 * π), 0) := by
  simp [cylinderCoord_def, arg_ofReal_of_nonneg hr, abs_of_nonneg hr]

/-- The angular coordinate of `z`, seen in the unit circle, is `exp (i arg z)`. -/
theorem toCircle_cylinderCoord_snd (z : ℂ) :
    AddCircle.toCircle (cylinderCoord z).2 = Circle.exp (arg z) := by
  rw [cylinderCoord_snd, AddCircle.toCircle_apply_mk]
  congr 1
  field_simp

/-- The parametrization `(s, t) ↦ exp (2π (s + i t))` of the punctured plane by the cylinder
`ℝ × ℝ/ℤ`, written as `e^{2πs} · e^{2πit}`. -/
noncomputable def cylinderExp (p : ℝ × AddCircle (1 : ℝ)) : ℂ :=
  (Real.exp (2 * π * p.1) : ℂ) * AddCircle.toCircle p.2

theorem cylinderExp_def (p : ℝ × AddCircle (1 : ℝ)) :
    cylinderExp p = (Real.exp (2 * π * p.1) : ℂ) * AddCircle.toCircle p.2 :=
  (rfl)

theorem cylinderExp_mk (s t : ℝ) :
    cylinderExp (s, (t : AddCircle (1 : ℝ))) = exp (2 * π * (s + t * I)) := by
  rw [cylinderExp_def, AddCircle.toCircle_apply_mk, Circle.coe_exp, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-- Every `L : ℂ` is a logarithm of the point of the cylinder with coordinates
`(Re L / (2π), [Im L / (2π)])`. -/
theorem cylinderExp_re_div_im_div (L : ℂ) :
    cylinderExp (L.re / (2 * π), ((L.im / (2 * π) : ℝ) : AddCircle (1 : ℝ))) = exp L := by
  rw [cylinderExp_mk]
  congr 1
  push_cast
  field_simp
  exact re_add_im L

@[simp]
theorem norm_cylinderExp (p : ℝ × AddCircle (1 : ℝ)) :
    ‖cylinderExp p‖ = Real.exp (2 * π * p.1) := by
  simp [cylinderExp_def, norm_exp]

@[simp]
theorem cylinderExp_ne_zero (p : ℝ × AddCircle (1 : ℝ)) : cylinderExp p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cylinderExp]
  exact (Real.exp_pos _).ne'

/-- **The ends of a cylinder, in the coordinates `(s, t)`**: the points `(s, t)` of `ℝ × ℝ` with
`e^{2π(s + i t)}` in the open disc of radius `ρ₀` about `0` or about `∞`, that is
`e^{2π s} < ρ₀` or `1 < ρ₀ e^{2π s}` (`Complex.mem_cylinderEnds_iff_norm_cylinderExp`). -/
def cylinderEnds (ρ₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | Real.exp (2 * π * q.1) < ρ₀ ∨ 1 < ρ₀ * Real.exp (2 * π * q.1)}

@[simp]
theorem mem_cylinderEnds_iff {ρ₀ : ℝ} {q : ℝ × ℝ} :
    q ∈ cylinderEnds ρ₀ ↔ Real.exp (2 * π * q.1) < ρ₀ ∨ 1 < ρ₀ * Real.exp (2 * π * q.1) :=
  Iff.rfl

/-- A point `(s, t)` is in the ends of the cylinder exactly when `e^{2π(s + i t)}` lies in the
open disc of radius `ρ₀` about `0`, or in the one about `∞`, where `ρ₀ ‖z‖ > 1`. -/
theorem mem_cylinderEnds_iff_norm_cylinderExp {ρ₀ : ℝ} {q : ℝ × ℝ} :
    q ∈ cylinderEnds ρ₀ ↔ ‖cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))‖ < ρ₀ ∨
      1 < ρ₀ * ‖cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))‖ := by
  rw [norm_cylinderExp, mem_cylinderEnds_iff]

theorem isOpen_cylinderEnds (ρ₀ : ℝ) : IsOpen (cylinderEnds ρ₀) := by
  have hc : Continuous fun q : ℝ × ℝ ↦ Real.exp (2 * π * q.1) := by fun_prop
  exact (isOpen_lt hc continuous_const).union (isOpen_lt continuous_const (continuous_const.mul hc))

theorem measurableSet_cylinderEnds (ρ₀ : ℝ) : MeasurableSet (cylinderEnds ρ₀) :=
  (isOpen_cylinderEnds ρ₀).measurableSet

/-- The parametrization turns addition on the cylinder into multiplication; in particular the
translation by `a` in `s` is the multiplication by `e^{2πa}`. -/
theorem cylinderExp_add (p q : ℝ × AddCircle (1 : ℝ)) :
    cylinderExp (p + q) = cylinderExp p * cylinderExp q := by
  rw [cylinderExp_def, cylinderExp_def, cylinderExp_def, Prod.fst_add, Prod.snd_add,
    AddCircle.toCircle_add, mul_add, Real.exp_add, Circle.coe_mul, ofReal_mul]
  ring

/-- The parametrization turns negation on the cylinder into inversion: the point `(-s, -t)` goes
to the inverse of the image of `(s, t)`. -/
theorem cylinderExp_neg (p : ℝ × AddCircle (1 : ℝ)) : cylinderExp (-p) = (cylinderExp p)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv₀ (cylinderExp_ne_zero _), ← cylinderExp_add, neg_add_cancel]
  simp [cylinderExp_def]

@[fun_prop]
theorem continuous_cylinderExp : Continuous cylinderExp := by
  rw [show cylinderExp = _ from funext cylinderExp_def]
  fun_prop

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to `ℂ` has derivative
`(a, b) ↦ 2π e^{2π(s + i t)} (a + i b)` at `(s, t)`. -/
theorem hasFDerivAt_cylinderExp_mk (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))))
      ((2 * π * cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ)))) •
        (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)) q := by
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * π * (equivRealProdCLM.symm p : ℂ))
      ((2 * π : ℂ) • (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)) q :=
    (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasFDerivAt.const_mul _
  convert h.cexp using 1
  · ext p
    rw [cylinderExp_mk, equivRealProdCLM_symm_apply]
  · rw [smul_smul, cylinderExp_mk, equivRealProdCLM_symm_apply, mul_comm]

/-- The map `(s, t) ↦ e^{2π(s + i t)}` from `ℝ × ℝ` to `ℂ` is `C^n` for every `n`, including
real-analytic. -/
theorem contDiff_cylinderExp_mk {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
  have h : (fun p : ℝ × ℝ ↦ cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ)))) =
      fun p ↦ exp (2 * π * (equivRealProdCLM.symm p : ℂ)) := by
    ext p
    rw [cylinderExp_mk, equivRealProdCLM_symm_apply]
  rw [h]
  exact (contDiff_const.mul (equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).contDiff).cexp

/-- **The neck coordinates** `(s, t) ↦ ρ₀ e^{-s - 2π i t}` from `ℝ × ℝ` to `ℂ`. For `ρ₀ > 0` they
send the half-cylinder `s ≥ 0` onto the punctured disc `0 < |w| ≤ ρ₀`, with `s = -log (|w| / ρ₀)`
and `t` of period `1`; the necks of the nodes of glued curves are read in them. -/
noncomputable def neckExp (ρ₀ : ℝ) (q : ℝ × ℝ) : ℂ :=
  ρ₀ * exp (-(q.1 + 2 * π * q.2 * I))

theorem neckExp_def (ρ₀ : ℝ) (q : ℝ × ℝ) :
    neckExp ρ₀ q = ρ₀ * exp (-(q.1 + 2 * π * q.2 * I)) :=
  (rfl)

theorem neckExp_mk (ρ₀ s t : ℝ) : neckExp ρ₀ (s, t) = ρ₀ * exp (-(s + 2 * π * t * I)) :=
  neckExp_def ρ₀ (s, t)

/-- The neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` have derivative
`(a, b) ↦ -ρ₀ e^{-s - 2π i t} (a + 2π i b)` at `(s, t)`. -/
theorem hasFDerivAt_neckExp (ρ₀ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (neckExp ρ₀)
      ((-neckExp ρ₀ q) • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) : (ℝ × ℝ) →L[ℝ] ℂ) q := by
  set G : (ℝ × ℝ) →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (2 * π * I) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) with hG
  have hGp (p : ℝ × ℝ) : G p = (p.1 : ℂ) + 2 * π * p.2 * I := by
    simp [hG]
    ring
  have h := ((-G).hasFDerivAt (x := q)).cexp.const_mul (ρ₀ : ℂ)
  have hf : neckExp ρ₀ = fun p ↦ (ρ₀ : ℂ) * exp ((-G) p) := by
    ext p
    rw [neckExp_def, IsNegApply.neg_apply, hGp]
  rw [hf]
  refine h.congr_fderiv ?_
  simp only [IsNegApply.neg_apply, hGp]
  rw [smul_smul, smul_neg, ← neg_smul]

/-- The derivative of the neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` at `q`, applied to
`v = (v₁, v₂)`, is `-z (v₁ + 2π i v₂)` at `z = neckExp ρ₀ q`. -/
theorem fderiv_neckExp_apply (ρ₀ : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (neckExp ρ₀) q v = -neckExp ρ₀ q * (v.1 + 2 * π * v.2 * I) := by
  rw [(hasFDerivAt_neckExp ρ₀ q).fderiv]
  simp
  ring

/-- The neck coordinates send `∂s = (1, 0)` at `q` to `-z`, at `z = neckExp ρ₀ q`. -/
theorem fderiv_neckExp_apply_one_zero (ρ₀ : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (neckExp ρ₀) q (1, 0) = -neckExp ρ₀ q := by
  simp [fderiv_neckExp_apply]

/-- The neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` are `C^n` for every `n`. -/
theorem contDiff_neckExp (ρ₀ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (neckExp ρ₀) := by
  simp only [funext_iff.mpr (neckExp_def ρ₀)]
  fun_prop

/-- The neck coordinates `(s, t) ↦ ρ₀ e^{-s - 2π i t}` are continuous. -/
@[fun_prop]
theorem continuous_neckExp (ρ₀ : ℝ) : Continuous (neckExp ρ₀) :=
  (contDiff_neckExp ρ₀ (n := 0)).continuous

/-- The neck coordinates have norm `‖ρ₀ e^{-s - 2π i t}‖ = |ρ₀| e^{-s}`. -/
@[simp]
theorem norm_neckExp (ρ₀ : ℝ) (q : ℝ × ℝ) : ‖neckExp ρ₀ q‖ = |ρ₀| * Real.exp (-q.1) := by
  simp [neckExp_def, norm_exp]

/-- **The neck coordinates tend to `0` as `s → +∞`**, uniformly in `t`: along `atTop ×ˢ ⊤`,
`ρ₀ e^{-s - 2π i t}` tends to `0`. -/
theorem tendsto_neckExp_atTop_prod_top (ρ₀ : ℝ) :
    Tendsto (neckExp ρ₀) (atTop ×ˢ ⊤) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simp_rw [norm_neckExp]
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_fst).const_mul |ρ₀|

section NeckDisc

open Metric Set

/-- On the half-plane `s ≥ 0`, the neck coordinates stay in the closed disc of radius `ρ₀ ≥ 0`. -/
theorem neckExp_mem_closedBall {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {q : ℝ × ℝ} (hq : 0 ≤ q.1) :
    neckExp ρ₀ q ∈ closedBall 0 ρ₀ := by
  rw [mem_closedBall_zero_iff, norm_neckExp, abs_of_nonneg hρ₀]
  exact mul_le_of_le_one_right hρ₀ (exp_le_one_iff.2 (neg_nonpos.2 hq))

/-- The chain rule along the neck coordinates: the derivative of `u ∘ neckExp ρ₀` at `q` on `v`
is the derivative of `u` at `z = neckExp ρ₀ q` on `-z (v₁ + 2π i v₂)`. -/
theorem fderiv_comp_neckExp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℂ → F} {ρ₀ : ℝ} {q : ℝ × ℝ} (hu : DifferentiableAt ℝ u (neckExp ρ₀ q)) (v : ℝ × ℝ) :
    fderiv ℝ (u ∘ neckExp ρ₀) q v =
      fderiv ℝ u (neckExp ρ₀ q) (-neckExp ρ₀ q * (v.1 + 2 * π * v.2 * I)) := by
  rw [(hu.hasFDerivAt.comp q (hasFDerivAt_neckExp ρ₀ q)).fderiv, ContinuousLinearMap.comp_apply,
    ← (hasFDerivAt_neckExp ρ₀ q).fderiv, fderiv_neckExp_apply]

/-- The neck coordinates are injective on `ℝ × [0, 1)` when `ρ₀ ≠ 0`. -/
theorem injOn_neckExp {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) : InjOn (neckExp ρ₀) (univ ×ˢ Ico 0 1) := by
  rintro ⟨s, t⟩ ⟨-, ht₀, ht₁⟩ ⟨s', t'⟩ ⟨-, ht₀', ht₁'⟩ h
  simp only [neckExp_mk] at h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hρ₀) h)
  have hre := congrArg re hn
  have him := congrArg im hn
  simp at hre him
  have hnt : (n : ℝ) = t' - t := by
    have := pi_pos
    nlinarith
  have h1 : (n : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < n := by linarith
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  rw [hn0, Int.cast_zero] at hnt
  rw [Prod.mk.injEq]
  exact ⟨by linarith, by linarith⟩

/-- For `ρ₀ > 0`, the neck coordinates map the half-strip `[0, ∞) × [0, 1)` onto the punctured
closed disc of radius `ρ₀` about `0`. -/
theorem neckExp_image_Ici_prod_Ico {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    neckExp ρ₀ '' (Ici 0 ×ˢ Ico 0 1) = closedBall 0 ρ₀ \ {0} := by
  ext w
  constructor
  · rintro ⟨q, ⟨hs, -⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact neckExp_mem_closedBall hρ₀.le hs
    · rw [mem_singleton_iff, ← norm_eq_zero, norm_neckExp]
      positivity
  · rintro ⟨hw, hw0⟩
    rw [mem_closedBall_zero_iff] at hw
    have hw0 : w ≠ 0 := hw0
    set c := log (w / ρ₀)
    set t₀ := -c.im / (2 * π)
    refine ⟨(-c.re, Int.fract t₀), ⟨?_, Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    · rw [mem_Ici, neg_nonneg, log_re]
      refine Real.log_nonpos (norm_nonneg _) ?_
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ₀.le]
      exact div_le_one_of_le₀ hw hρ₀.le
    · rw [neckExp_mk]
      have hexp : exp c = w / ρ₀ := exp_log (div_ne_zero hw0 (ofReal_ne_zero.2 hρ₀.ne'))
      have : exp (-((-c.re : ℝ) + 2 * π * (Int.fract t₀ : ℝ) * I)) = exp c := by
        rw [exp_eq_exp_iff_exists_int]
        refine ⟨⌊t₀⌋, ?_⟩
        rw [← Int.self_sub_floor t₀]
        apply Complex.ext <;> simp [-Int.self_sub_floor]
        simp only [t₀]
        field_simp
        ring
      rw [this, hexp]
      field_simp

end NeckDisc

@[simp]
theorem cylinderExp_cylinderCoord {z : ℂ} (hz : z ≠ 0) : cylinderExp (cylinderCoord z) = z := by
  rw [cylinderExp_def, toCircle_cylinderCoord_snd, cylinderCoord_fst,
    mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Real.exp_log (norm_pos_iff.2 hz),
    Circle.coe_exp, norm_mul_exp_arg_mul_I]

/-- For `z ≠ 0`, `z = exp (2π (s + i t))` with `s` the first cylindrical coordinate of `z` and
`t = arg z / (2π)` a representative of the second. -/
theorem exp_two_pi_mul_cylinderCoord {z : ℂ} (hz : z ≠ 0) :
    exp (2 * π * ((cylinderCoord z).1 + (arg z / (2 * π) : ℝ) * I)) = z := by
  conv_rhs => rw [← cylinderExp_cylinderCoord hz]
  rw [← cylinderExp_mk, ← cylinderCoord_snd]

@[simp]
theorem cylinderCoord_cylinderExp (p : ℝ × AddCircle (1 : ℝ)) :
    cylinderCoord (cylinderExp p) = p := by
  ext
  · rw [cylinderCoord_fst, norm_cylinderExp, Real.log_exp]
    field_simp
  · apply AddCircle.injective_toCircle one_ne_zero
    rw [toCircle_cylinderCoord_snd, cylinderExp_def, arg_ofReal_mul (Real.exp_pos _),
      Circle.exp_arg]

/-- The map `(s, t) ↦ exp (2π (s + i t))` from the cylinder to `ℂ` is injective. -/
theorem cylinderExp_injective : Function.Injective cylinderExp :=
  Function.LeftInverse.injective cylinderCoord_cylinderExp

/-- The cylindrical coordinates of `exp (2π (s + i t))` are `(s, [t])`. -/
@[simp]
theorem cylinderCoord_exp (s t : ℝ) :
    cylinderCoord (exp (2 * π * (s + t * I))) = (s, (t : AddCircle (1 : ℝ))) := by
  rw [← cylinderExp_mk, cylinderCoord_cylinderExp]

/-- On the punctured plane, the cylindrical coordinates turn multiplication into addition. -/
theorem cylinderCoord_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    cylinderCoord (z * w) = cylinderCoord z + cylinderCoord w := by
  rw [← cylinderCoord_cylinderExp (cylinderCoord z + cylinderCoord w), cylinderExp_add,
    cylinderExp_cylinderCoord hz, cylinderExp_cylinderCoord hw]

/-- The cylindrical coordinates are injective on the punctured plane. -/
theorem cylinderCoord_injOn : Set.InjOn cylinderCoord {z | z ≠ 0} := fun z hz w hw h => by
  rw [← cylinderExp_cylinderCoord hz, h, cylinderExp_cylinderCoord hw]

/-- Every point of the cylinder is the pair of cylindrical coordinates of a point. -/
theorem cylinderCoord_surjective : Function.Surjective cylinderCoord :=
  fun p => ⟨cylinderExp p, cylinderCoord_cylinderExp p⟩

/-- The cylindrical coordinates are continuous at every `z ≠ 0`. -/
theorem continuousAt_cylinderCoord {z : ℂ} (hz : z ≠ 0) : ContinuousAt cylinderCoord z := by
  refine ContinuousAt.prodMk ?_ ?_
  · exact ((continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hz)).div_const _
  · have h := (AddCircle.homeomorphAddCircle (2 * π) 1 (by positivity) one_ne_zero).continuous
      |>.continuousAt.comp (continuousAt_arg_coe_angle hz)
    refine h.congr (Eventually.of_forall fun w => ?_)
    -- `Real.Angle` is `AddCircle (2 * π)` by definition and `ℝ → Real.Angle` is the quotient
    -- map; restating the goal in `AddCircle (2 * π)` lets `homeomorphAddCircle_apply_mk` apply.
    change AddCircle.homeomorphAddCircle (2 * π) 1 _ _ ((arg w : ℝ) : AddCircle (2 * π)) =
      (cylinderCoord w).2
    rw [AddCircle.homeomorphAddCircle_apply_mk, cylinderCoord_snd]
    congr 1
    field_simp

theorem continuousOn_cylinderCoord : ContinuousOn cylinderCoord {0}ᶜ :=
  fun _ hz => (continuousAt_cylinderCoord hz).continuousWithinAt

/-- The homeomorphism between the punctured plane and the cylinder `ℝ × ℝ/ℤ` given by the
cylindrical coordinates; its inverse is `(s, t) ↦ exp (2π (s + i t))`. -/
noncomputable def cylinderCoordHomeomorph : {z : ℂ // z ≠ 0} ≃ₜ ℝ × AddCircle (1 : ℝ) where
  toFun z := cylinderCoord z
  invFun p := ⟨cylinderExp p, cylinderExp_ne_zero p⟩
  left_inv z := Subtype.ext (cylinderExp_cylinderCoord z.prop)
  right_inv := cylinderCoord_cylinderExp
  continuous_toFun := continuousOn_iff_continuous_domRestrict.1 continuousOn_cylinderCoord
  continuous_invFun := by fun_prop

@[simp]
theorem cylinderCoordHomeomorph_apply (z : {z : ℂ // z ≠ 0}) :
    cylinderCoordHomeomorph z = cylinderCoord z :=
  (rfl)

@[simp]
theorem coe_cylinderCoordHomeomorph_symm_apply (p : ℝ × AddCircle (1 : ℝ)) :
    (cylinderCoordHomeomorph.symm p : ℂ) = cylinderExp p :=
  (rfl)

/-- The parametrization `(s, t) ↦ exp (2π (s + i t))` of the punctured plane by the cylinder is an
open map to `ℂ`. -/
theorem isOpenMap_cylinderExp : IsOpenMap cylinderExp := by
  have h : cylinderExp = Subtype.val ∘ cylinderCoordHomeomorph.symm :=
    funext fun p ↦ (coe_cylinderCoordHomeomorph_symm_apply p).symm
  rw [h]
  exact (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.isOpenMap.comp
    cylinderCoordHomeomorph.symm.isOpenMap

/-- The first cylindrical coordinate tends to `-∞` at `0`. -/
theorem tendsto_cylinderCoord_fst_nhdsNE_zero :
    Tendsto (fun z => (cylinderCoord z).1) (𝓝[≠] 0) atBot := by
  simp only [cylinderCoord_fst]
  exact (tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).atBot_div_const (by positivity)

/-- The first cylindrical coordinate tends to `+∞` at `∞`. -/
theorem tendsto_cylinderCoord_fst_cocompact :
    Tendsto (fun z => (cylinderCoord z).1) (cocompact ℂ) atTop := by
  simp only [cylinderCoord_fst]
  exact (tendsto_log_atTop.comp tendsto_norm_cocompact_atTop).atTop_div_const (by positivity)

end Complex

namespace OnePoint

/-- The cylindrical coordinates `Complex.cylinderCoord` on the Riemann sphere `OnePoint ℂ`,
with the value `(0, 0)` at `∞`, the same as at `0`. -/
noncomputable def cylinderCoord (x : OnePoint ℂ) : ℝ × AddCircle (1 : ℝ) :=
  x.elim (0, 0) Complex.cylinderCoord

@[simp]
theorem cylinderCoord_coe (z : ℂ) : cylinderCoord z = Complex.cylinderCoord z :=
  (rfl)

@[simp]
theorem cylinderCoord_infty : cylinderCoord ∞ = (0, 0) :=
  (rfl)

/-- The cylindrical coordinates take the same value at `∞` as at `0`. -/
theorem cylinderCoord_infty_eq_coe_zero :
    cylinderCoord ∞ = cylinderCoord ((0 : ℂ) : OnePoint ℂ) := by
  simp

/-- The cylindrical coordinates on the Riemann sphere are continuous away from `0` and `∞`. -/
theorem continuousOn_cylinderCoord :
    ContinuousOn cylinderCoord {((0 : ℂ) : OnePoint ℂ), ∞}ᶜ := by
  intro x hx
  induction x using OnePoint.rec with
  | infty => simp at hx
  | coe z =>
    have hz : z ≠ 0 := fun h => hx (by simp [h])
    refine (continuousAt_coe.2 ?_).continuousWithinAt
    exact Complex.continuousAt_cylinderCoord hz

/-- On the Riemann sphere, the dilation `z ↦ a * z` by `a ≠ 0` acts on the cylindrical coordinates
of a point `z ≠ 0` by adding the cylindrical coordinates `Complex.cylinderCoord a` of `a`: it
translates `s` by `log ‖a‖ / (2π)` and rotates `t` by the class of `arg a / (2π)`. -/
theorem cylinderCoord_coe_mul {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    cylinderCoord ((a * z : ℂ) : OnePoint ℂ) =
      cylinderCoord (z : OnePoint ℂ) + Complex.cylinderCoord a := by
  rw [cylinderCoord_coe, cylinderCoord_coe, Complex.cylinderCoord_mul ha hz, add_comm]

/-- On the Riemann sphere, the first cylindrical coordinate tends to `+∞` at `∞`. -/
theorem tendsto_cylinderCoord_fst_nhdsNE_infty :
    Tendsto (fun x => (cylinderCoord x).1) (𝓝[≠] ∞) atTop := by
  rw [nhdsNE_infty_eq, coclosedCompact_eq_cocompact, tendsto_map'_iff]
  exact Complex.tendsto_cylinderCoord_fst_cocompact

/-- On the Riemann sphere, the first cylindrical coordinate tends to `-∞` at `0`. -/
theorem tendsto_cylinderCoord_fst_nhdsNE_coe_zero :
    Tendsto (fun x => (cylinderCoord x).1) (𝓝[≠] ((0 : ℂ) : OnePoint ℂ)) atBot := by
  have h : ((↑) : ℂ → OnePoint ℂ) ⁻¹' {((0 : ℂ) : OnePoint ℂ)}ᶜ = {0}ᶜ := by ext; simp
  rw [nhdsWithin_coe, h, tendsto_map'_iff]
  exact Complex.tendsto_cylinderCoord_fst_nhdsNE_zero

/-- **A point of the Riemann sphere other than `0` and `∞` on the cylinder.** Such a point is
`e^{2π(s + i t)}` with `s` its first cylindrical coordinate, for some `t : ℝ`. -/
theorem exists_eq_coe_cylinderExp {x : OnePoint ℂ} (h0 : x ≠ ((0 : ℂ) : OnePoint ℂ))
    (hinf : x ≠ ∞) :
    ∃ t : ℝ, x = ((Complex.cylinderExp ((cylinderCoord x).1, (t : AddCircle (1 : ℝ))) : ℂ) :
      OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hinf
  | coe z =>
    have hz : z ≠ 0 := fun h ↦ h0 (by rw [h])
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (Complex.cylinderCoord z).2
    refine ⟨t, ?_⟩
    rw [cylinderCoord_coe]
    have hp : ((Complex.cylinderCoord z).1, (t : AddCircle (1 : ℝ))) = Complex.cylinderCoord z :=
      Prod.ext rfl ht
    rw [hp, Complex.cylinderExp_cylinderCoord hz]

/-- **The end `s → -∞` of the cylinder is the punctured neighbourhood of `0`.** The image of
`atBot ×ˢ ⊤` under `(s, t) ↦ e^{2π(s + i t)}` is the filter of punctured neighbourhoods of `0` in
the Riemann sphere. -/
theorem map_cylinderExp_atBot_prod_top :
    map (fun p : ℝ × ℝ ↦ ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) :
      OnePoint ℂ)) (atBot ×ˢ ⊤) = 𝓝[≠] ((0 : ℂ) : OnePoint ℂ) := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun p h ↦
    Complex.cylinderExp_ne_zero _ (OnePoint.coe_injective h)⟩) fun U hU ↦ ?_
  · refine (continuous_coe.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    simp only [Complex.norm_cylinderExp]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_fst.const_mul_atBot (by positivity : (0 : ℝ) < 2 * π)))
  · obtain ⟨R, hR⟩ := mem_atBot_sets.1 (mem_prod_top.1 (mem_map.1 hU))
    filter_upwards [tendsto_cylinderCoord_fst_nhdsNE_coe_zero.eventually (eventually_le_atBot R),
      self_mem_nhdsWithin, nhdsWithin_le_nhds
        (isOpen_compl_singleton.mem_nhds (coe_ne_infty (0 : ℂ)))] with x hx h0 hinf
    obtain ⟨t, ht⟩ := exists_eq_coe_cylinderExp h0 hinf
    exact ht ▸ hR _ hx t

/-- **The end `s → +∞` of the cylinder is the punctured neighbourhood of `∞`.** The image of
`atTop ×ˢ ⊤` under `(s, t) ↦ e^{2π(s + i t)}` is the filter of punctured neighbourhoods of `∞` in
the Riemann sphere. -/
theorem map_cylinderExp_atTop_prod_top :
    map (fun p : ℝ × ℝ ↦ ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) :
      OnePoint ℂ)) (atTop ×ˢ ⊤) = 𝓝[≠] (∞ : OnePoint ℂ) := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun p h ↦
    coe_ne_infty _ h⟩) fun U hU ↦ ?_
  · refine tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simp only [Complex.norm_cylinderExp]
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_fst.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π)))
  · obtain ⟨R, hR⟩ := mem_atTop_sets.1 (mem_prod_top.1 (mem_map.1 hU))
    filter_upwards [tendsto_cylinderCoord_fst_nhdsNE_infty.eventually (eventually_ge_atTop R),
      self_mem_nhdsWithin, nhdsWithin_le_nhds
        (isOpen_compl_singleton.mem_nhds (coe_ne_infty (0 : ℂ)).symm)] with x hx hinf h0
    obtain ⟨t, ht⟩ := exists_eq_coe_cylinderExp h0 hinf
    exact ht ▸ hR _ hx t

end OnePoint

end
