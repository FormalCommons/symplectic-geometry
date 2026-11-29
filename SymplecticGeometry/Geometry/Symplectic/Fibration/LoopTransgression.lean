/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Symplectic.Flux.Eulerian
import SymplecticGeometry.Geometry.Manifold.DeRham.HomologyPeriod
import SymplecticGeometry.Geometry.Manifold.DeRham.Map
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The loop transgression of a symplectic trivialization along a loop

Let `Φ : ℝ × F → M` be a symplectic trivialization along a loop `γ` of the base
(`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong`). Read on the cylinder `F × [0, 1]`, it is
the map `(v, t) ↦ Φ (t, v)`, a homotopy from the slice `Φ (0, ·)` to the slice `Φ (1, ·)`, and these
two slices agree because `Φ` is `1`-periodic in time. For a two-form `τ` on `M`, the
*transgression form* of `Φ` is the one-form on `F` obtained by pulling `τ` back to the cylinder and
applying the homotopy operator `h` (`TauCeti.SmoothForm.homotopyOperator`), which integrates over
the time interval:
`(T τ)_v (w) = ∫₀¹ τ_{Φ (t, v)} (∂ₜ Φ (t, v), ∂_v Φ (t, v) w) dt`.

The homotopy formula for `Ψ (v, t) = Φ (t, v)` has no boundary term, since the two ends of
`Ψ` agree: `d (h (Ψ^* τ)) + h (Ψ^* dτ) = 0`
(`mextDerivₗ_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDerivₗ_eq_zero`
in `TauCeti.SmoothForm`). It shows that `T` sends closed forms to closed forms and exact
forms `dβ` to exact forms, `T (dβ) = -d (h (Ψ^* β))`. So `T` induces a linear map
`H²(M) → H¹(F)` on de Rham cohomology, the *loop transgression* of `Φ`.

## Main definitions

* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.transgressionForm hΦ`: the
  transgression form along `Φ`, a linear map from smooth two-forms on `M` to smooth one-forms
  on `F`.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.loopTransgression hΦ`: the linear map
  `H²(M) → H¹(F)` that it induces.

## Main results

* `IsSymplecticTrivializationAlong.transgressionForm_apply`: the value of the transgression form
  at `v` on `w` is `∫₀¹ τ (∂ₜ Φ (t, v), ∂_v Φ (t, v) w) dt`.
* `IsSymplecticTrivializationAlong.transgressionForm_add`,
  `IsSymplecticTrivializationAlong.transgressionForm_smul`: the transgression form is
  additive and homogeneous in `τ`, as a linear map.
* `IsSymplecticTrivializationAlong.mextDeriv_transgressionForm`: the transgression form of a
  closed form is closed.
* `IsSymplecticTrivializationAlong.transgressionForm_mem_closedForms_of_mextDeriv_apply_eq_zero`:
  the transgression form of `τ` is closed as soon as `dτ` vanishes on `∂ₜ Φ (t, v)` followed by
  two derivatives of the slice `v ↦ Φ (t, v)`, for then the integrand of `h (Ψ^* dτ)` vanishes.
* `IsSymplecticTrivializationAlong.transgressionForm_mem_closedForms_of_isVerticallyClosed`: so
  is the transgression form of a vertically closed form, which need not be closed, since the
  derivatives of a slice are vertical.
* `IsSymplecticTrivializationAlong.transgressionForm_mextDerivₗ`: the transgression form of an
  exact form `dβ` is `-d (h (Ψ^* β))`, so it is exact
  (`IsSymplecticTrivializationAlong.transgressionForm_mextDeriv_mem_exactForms`).
* `IsSymplecticTrivializationAlong.loopTransgression_mk`: the loop transgression sends the class
  of a closed form to the class of its transgression form.
* `IsSymplecticTrivializationAlong.transgressionForm_comp_diffeomorph`,
  `IsSymplecticTrivializationAlong.loopTransgression_comp_diffeomorph`: composing `Φ` in the fibre
  with a diffeomorphism `g` preserving `σ` pulls the transgression form and the loop
  transgression back along `g`. The cylinder map of the new trivialization is that of `Φ` after
  `g × id`, and the homotopy operator commutes with that pull-back
  (`TauCeti.SmoothForm.mpullback_homotopyOperator`).
* `IsSymplecticTrivializationAlong.pathIntegral_transgressionForm`: the line integral of the
  transgression form of `τ` along a curve `c` of `F` is minus the integral of `τ` over the
  surface `(s, t) ↦ Φ (t, c s)`, with the coordinates in the order `(s, t)` of
  `TauCeti.rectangleIntegral`.
* `IsSymplecticTrivializationAlong.transgressionForm_wedge_mpullback_apply`: the transgression
  form of `proj^* b ∧ α`, for one-forms `b` on the base and `α` on `M`, is the time integral of
  `b` on the velocity of `γ` times the pull-back of `α` along the slice `Φ (t, ·)`.
* `IsSymplecticTrivializationAlong.transgressionForm_wedge_mpullback_mem_closedForms`: for closed
  `b`, and `α` whose pull-backs along the slices are closed, this transgression form is closed.
  By the Leibniz rule `d (proj^* b ∧ α) = -proj^* b ∧ dα`, and
  `ContinuousAlternatingMap.pairedWedge_apply_eq_zero_of_mem` shows that this vanishes on
  `∂ₜ Φ` followed by two derivatives of a slice.
* `IsSymplecticTrivializationAlong.homologyPeriod_loopTransgression`: let `c` be a `C¹` curve of
  `F` that is a loop `δ` on `[0, 1]`. The period of the loop transgression of `[τ]` on the class
  of `δ` is minus the integral of `τ` over the torus `(s, t) ↦ Φ (t, c s)`, `(s, t) ∈ [0, 1]²`.
* `IsSymplecticTrivializationAlong.mk_transgressionForm_wedge_mpullback`: if moreover the
  pull-backs of `α` along the slices all have the class `c`, the class of the transgression form
  of `proj^* b ∧ α` is `(∫_γ b) • c`. Classes in degree one are determined by their periods on
  `H₁(F; ℤ)` (`TauCeti.deRhamCohomology.homologyPeriod_injective`), and the periods of a time
  integral of closed forms are the time integrals of their periods
  (`SymplecticGeometry.IsSmoothFamily.homologyPeriodHom_eq_intervalIntegral`).
* `IsSymplecticTrivializationAlong.interior_velocity_transportDiffeotopy_apply`: let `τ` restrict
  to `σ` along a smooth atlas, with horizontal spaces `horizontalDistribution IB proj τ` forming
  a smooth Ehresmann connection, and let `X_t` be the velocity of the transport diffeotopy read
  in `Φ`. Then `ι(X_t) σ` at `v` is minus the integrand of the homotopy operator of the pull-back
  of `τ` to the cylinder at `(v, t)`: `σ_v (X_t v, w) = -τ (∂ₜ Φ (t, v), ∂_v Φ (t, v) w)`.
* `IsSymplecticTrivializationAlong.coe_transgressionForm_eq_neg_eulerianFluxForm`: integrating
  this over `t ∈ [0, 1]`, the transgression form of `τ` is minus Tau Ceti's
  `TauCeti.Diffeotopy.eulerianFluxForm` of the transport diffeotopy.
* `IsSymplecticTrivializationAlong.flux_transportDiffeotopy`: for a vertically closed `τ` with
  these hypotheses, the transport diffeotopy is a symplectic isotopy
  (`TauCeti.SmoothTwoForm.IsVerticallyClosed.isSymplectic`), and its flux is minus the de Rham
  class of the transgression form of `τ`, by Tau Ceti's
  `TauCeti.Diffeotopy.flux_eq_mk_eulerianFluxForm`.
* `IsSymplecticTrivializationAlong.flux_transportDiffeotopy_add_wedge`: adding to `τ` a finite
  sum `∑ k, proj^* (b k) ∧ α k`, with closed one-forms `b k` on the base and one-forms `α k` whose
  pull-backs along the slices of `Φ` all have the class `c k` and whose exterior derivatives vanish
  on vertical pairs, subtracts `∑ k, (∫_γ b k) • c k` from the flux. The transgression form is
  linear, and `mk_transgressionForm_wedge_mpullback` gives the class of each added term.

The results on line integrals and periods follow the proofs of
`TauCeti.Diffeotopy.pathIntegral_fluxForm` and
`TauCeti.Diffeotopy.homologyPeriodHom_fluxForm_loopClass`: the first integrates the homotopy
operator along the curve with `TauCeti.pathIntegral_homotopyOperator`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5.
* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §4 (the
  homotopy operator).
-/

public noncomputable section

open Set TauCeti.HurewiczOne TauCeti.TopCat
open scoped Manifold ContDiff Interval

namespace TauCeti

namespace MapFiber.Atlas

namespace IsSymplecticTrivializationAlong

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {γ : ℝ → B} {Φ : ℝ × F → M}
  (hΦ : A.IsSymplecticTrivializationAlong IM σ γ Φ)
include hΦ

omit [IsManifold IM ∞ M] in
/-- A symplectic trivialization, read on the cylinder `F × [0, 1]` as `(v, t) ↦ Φ (t, v)`, is
smooth. -/
theorem contMDiff_cylinder :
    ContMDiff (IF.prod (𝓡∂ 1)) IM ∞ fun p : F × Icc (0 : ℝ) 1 ↦ Φ (p.2, p.1) :=
  hΦ.contMDiff.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst)

/-- The **transgression form** along a symplectic trivialization `Φ` of a loop: the linear map
taking a two-form `τ` on `M` to the homotopy operator (`TauCeti.SmoothForm.homotopyOperator`)
of the pull-back of `τ` along `(v, t) ↦ Φ (t, v)` on the cylinder `F × [0, 1]`. At `v` the
one-form `hΦ.transgressionForm τ` sends `w` to `∫₀¹ τ (∂ₜ Φ (t, v), ∂_v Φ (t, v) w) dt`. -/
def transgressionForm : SmoothForm IM M ℝ 2 →ₗ[ℝ] SmoothForm IF F ℝ 1 :=
  SmoothForm.homotopyOperator ∘ₗ SmoothForm.mpullback _ hΦ.contMDiff_cylinder

theorem transgressionForm_def (τ : SmoothForm IM M ℝ 2) :
    hΦ.transgressionForm τ =
      SmoothForm.homotopyOperator (SmoothForm.mpullback _ hΦ.contMDiff_cylinder τ) :=
  (rfl)

/-- The underlying rough form of the transgression form is Tau Ceti's homotopy operator of the
rough pull-back of `τ` along `(v, t) ↦ Φ (t, v)`. -/
theorem coe_transgressionForm (τ : SmoothForm IM M ℝ 2) :
    (hΦ.transgressionForm τ).val = homotopyOperator
      (mpullback (IF.prod (𝓡∂ 1)) IM (fun p : F × Icc (0 : ℝ) 1 ↦ Φ (p.2, p.1)) τ.val) := by
  rw [transgressionForm_def, SmoothForm.coe_homotopyOperator, SmoothForm.coe_mpullback]

/-- The transgression form along `Φ` at `v`, evaluated on a tangent vector `w 0` of `F`, is
`∫₀¹ τ (∂ₜ Φ (t, v), ∂_v Φ (t, v) (w 0)) dt`, where both derivatives are those of `Φ` at `(t, v)`,
along `(1, 0)` and along `(0, w 0)`. -/
theorem transgressionForm_apply (τ : SmoothForm IM M ℝ 2) (v : F) (w : Fin 1 → TangentSpace IF v) :
    (hΦ.transgressionForm τ).val v w = ∫ t in (0 : ℝ)..1,
      τ.val (Φ (t, v)) ![mfderiv (𝓘(ℝ, ℝ).prod IF) IM Φ (t, v) (1, 0),
        mfderiv (𝓘(ℝ, ℝ).prod IF) IM Φ (t, v) (0, w 0)] := by
  have hβ := (SmoothForm.mpullback _ hΦ.contMDiff_cylinder τ).isSmoothForm
  rw [SmoothForm.coe_mpullback] at hβ
  rw [coe_transgressionForm]
  refine (homotopyOperator_apply_apply (hβ.of_le (by simp)) v w).trans
    (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le zero_le_one] at ht
  rw [projIcc_of_mem zero_le_one ht, mpullback_apply,
    (hΦ.contMDiff.mdifferentiableAt (by simp)).mfderiv_comp_swap_subtypeVal_Icc_vecCons
      (s := ⟨t, ht⟩) w]
  congr 1
  funext i
  -- The entries of the `Matrix.vecCons` vectors reduce by definition; their evaluation lemmas do
  -- not rewrite, since the vectors live in tangent-space type synonyms.
  refine Fin.cases rfl (fun j ↦ ?_) i
  rw [Fin.fin_one_eq_zero j]
  exact ((hΦ.contMDiff.mdifferentiableAt (by simp)).mfderiv_uncurry_apply_zero_mk
    (f := Function.curry Φ) (w 0)).symm

/-- The transgression form is additive in the two-form. -/
theorem transgressionForm_add (τ τ' : SmoothForm IM M ℝ 2) :
    hΦ.transgressionForm (τ + τ') = hΦ.transgressionForm τ + hΦ.transgressionForm τ' :=
  map_add _ τ τ'

/-- The transgression form commutes with real scalar multiplication of the two-form. -/
theorem transgressionForm_smul (c : ℝ) (τ : SmoothForm IM M ℝ 2) :
    hΦ.transgressionForm (c • τ) = c • hΦ.transgressionForm τ :=
  map_smul _ c τ

/-- **A criterion for the transgression form to be closed.** Let `τ` be a two-form on `M` whose
exterior derivative vanishes, at every point `Φ (t, v)` with `t ∈ [0, 1]`, on the time derivative
`∂ₜ Φ (t, v)` followed by any two derivatives `∂_v Φ (t, v) w₀`, `∂_v Φ (t, v) w₁` of the slice.
Then the transgression form of `τ` along `Φ` is closed, though `τ` itself need not be. -/
theorem transgressionForm_mem_closedForms_of_mextDeriv_apply_eq_zero {τ : SmoothForm IM M ℝ 2}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (v : F) (w₀ w₁ : TangentSpace IF v),
      mextDeriv τ.val (Φ (t, v)) ![mfderiv (𝓘(ℝ, ℝ).prod IF) IM Φ (t, v) (1, 0),
        mfderiv IF IM (fun u ↦ Φ (t, u)) v w₀, mfderiv IF IM (fun u ↦ Φ (t, u)) v w₁] = 0) :
    hΦ.transgressionForm τ ∈ closedForms IF F 1 := by
  -- The homotopy operator of the pull-back of `dτ` vanishes: its integrand is `dτ` on the time
  -- derivative of `Φ` followed by two derivatives of a slice.
  have hd : SmoothForm.homotopyOperator
      (SmoothForm.mpullback _ hΦ.contMDiff_cylinder (mextDerivₗ IM 2 τ)) = 0 := by
    refine Subtype.ext (funext fun v ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
    have hβ := (SmoothForm.mpullback _ hΦ.contMDiff_cylinder (mextDerivₗ IM 2 τ)).isSmoothForm
    rw [SmoothForm.coe_mpullback] at hβ
    rw [SmoothForm.coe_homotopyOperator, SmoothForm.coe_mpullback]
    refine (homotopyOperator_apply_apply (hβ.of_le (by simp)) v w).trans ?_
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero]
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ ?_).trans
      intervalIntegral.integral_zero
    set t := projIcc 0 1 zero_le_one s
    have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v) :=
      hΦ.contMDiff.mdifferentiableAt (by simp)
    -- The derivatives of the cylinder map on the unit time vector and on the `(w i, 0)`.
    have hv := hΦd.mfderiv_comp_swap_subtypeVal_Icc_vecCons w
    have hw : (Matrix.vecCons (mfderiv (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v) (1, 0))
        (fun i ↦ mfderiv IF IM (fun u ↦ Φ ((t : ℝ), u)) v (w i)) :
          Fin 3 → TangentSpace IM (Φ ((t : ℝ), v))) =
        ![mfderiv (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v) (1, 0),
          mfderiv IF IM (fun u ↦ Φ ((t : ℝ), u)) v (w 0),
          mfderiv IF IM (fun u ↦ Φ ((t : ℝ), u)) v (w 1)] := by
      funext i
      -- The entries of the `Matrix.vecCons` vectors reduce by definition; their evaluation
      -- lemmas do not rewrite, since the vectors live in tangent-space type synonyms.
      refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ ?_) j) i
      rw [Fin.fin_one_eq_zero k]
      rfl
    rw [mpullback_apply, hv, hw, mextDerivₗ_apply]
    exact h t t.property v (w 0) (w 1)
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  open SmoothForm in
  have h :=
    mextDerivₗ_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDerivₗ_eq_zero (k := 1)
      hΦ.contMDiff_cylinder (fun v ↦ by simpa using (hΦ.periodic 0 v).symm) τ
  rwa [hd, add_zero, ← hΦ.transgressionForm_def] at h

/-- The transgression form of a closed form lies in the closed forms. -/
theorem transgressionForm_mem_closedForms {τ : SmoothForm IM M ℝ 2}
    (hτ : τ ∈ closedForms IM M 2) : hΦ.transgressionForm τ ∈ closedForms IF F 1 :=
  hΦ.transgressionForm_mem_closedForms_of_mextDeriv_apply_eq_zero fun _ _ _ _ _ ↦ by
    simp [(mem_closedForms IM τ).1 hτ]

/-- **The transgression form of a vertically closed form is closed.** Let `τ` be a vertically
closed two-form on `M`. Then the transgression form of `τ` along `Φ`
is closed, though `τ` itself need not be. -/
theorem transgressionForm_mem_closedForms_of_isVerticallyClosed {τ : SmoothTwoForm IM M}
    (hvc : SmoothTwoForm.IsVerticallyClosed IB proj τ) :
    hΦ.transgressionForm τ ∈ closedForms IF F 1 :=
  -- A slice lies in the fibre over `γ t`, so its derivatives are vertical.
  hΦ.transgressionForm_mem_closedForms_of_mextDeriv_apply_eq_zero fun t _ _ w₀ w₁ ↦
    hvc.mextDeriv_apply_eq_zero₁₂ (hΦ.mfderiv_proj_mfderiv_slice t _ w₀)
      (hΦ.mfderiv_proj_mfderiv_slice t _ w₁) _

/-- **The transgression form of a closed form is closed.** -/
theorem mextDeriv_transgressionForm {τ : SmoothForm IM M ℝ 2} (hτ : mextDeriv τ.val = 0) :
    mextDeriv (hΦ.transgressionForm τ).val = 0 :=
  (mem_closedForms IF _).1 (hΦ.transgressionForm_mem_closedForms ((mem_closedForms IM τ).2 hτ))

/-- **The transgression form of an exact form.** For a one-form `β` on `M`, the transgression
form of `dβ` is `-d (h (Ψ^* β))`, where `Ψ (v, t) = Φ (t, v)` and `h (Ψ^* β)` is the function
`v ↦ ∫₀¹ β (∂ₜ Φ (t, v)) dt` on `F`. -/
theorem transgressionForm_mextDerivₗ (β : SmoothForm IM M ℝ 1) :
    hΦ.transgressionForm (mextDerivₗ IM 1 β) =
      -mextDerivₗ IF 0
        (SmoothForm.homotopyOperator (SmoothForm.mpullback _ hΦ.contMDiff_cylinder β)) := by
  rw [transgressionForm_def, eq_neg_iff_add_eq_zero, add_comm]
  open SmoothForm in
  exact
    mextDerivₗ_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDerivₗ_eq_zero
      hΦ.contMDiff_cylinder (fun v ↦ by simpa using (hΦ.periodic 0 v).symm) β

/-- **The transgression form of an exact form is exact.** -/
theorem transgressionForm_mextDeriv_mem_exactForms (β : SmoothForm IM M ℝ 1) :
    hΦ.transgressionForm (mextDerivₗ IM 1 β) ∈ exactForms IF F 1 := by
  rw [hΦ.transgressionForm_mextDerivₗ, ← map_neg, exactForms_succ]
  exact LinearMap.mem_range_self _ _

/-- The transgression form followed by the class map, as a linear map from closed two-forms on
`M` to `H¹(F)`. A step of the definition of `loopTransgression`. -/
private def transgressionClass : closedForms IM M 2 →ₗ[ℝ] deRhamCohomology IF F 1 :=
  deRhamCohomology.mk IF 1 ∘ₗ
    hΦ.transgressionForm.restrict fun _ hτ ↦ hΦ.transgressionForm_mem_closedForms hτ

/-- Exact two-forms lie in the kernel of `transgressionClass`. -/
private theorem ker_mk_le_ker_transgressionClass :
    LinearMap.ker (deRhamCohomology.mk IM (M := M) 2) ≤ LinearMap.ker hΦ.transgressionClass := by
  intro τ hτ
  rw [LinearMap.mem_ker, deRhamCohomology.mk_eq_zero_iff, exactForms_succ] at hτ
  obtain ⟨β, hβ⟩ := hτ
  rw [LinearMap.mem_ker, transgressionClass, LinearMap.comp_apply,
    deRhamCohomology.mk_eq_zero_iff]
  have h := hΦ.transgressionForm_mextDeriv_mem_exactForms β
  rwa [hβ] at h

/-- The **loop transgression** of a symplectic trivialization `Φ` along a loop: the linear map
`H²(M) → H¹(F)` on de Rham cohomology that sends the class of a closed two-form `τ` to the class
of its transgression form (`loopTransgression_mk`). -/
def loopTransgression : deRhamCohomology IM M 2 →ₗ[ℝ] deRhamCohomology IF F 1 :=
  LinearMap.liftOfSurjective (R := ℝ) (M := closedForms IM M 2)
    (M₂ := deRhamCohomology IM M 2) (M₃ := deRhamCohomology IF F 1)
    (f := deRhamCohomology.mk IM (M := M) 2) (deRhamCohomology.mk_surjective IM (M := M) 2)
    ⟨hΦ.transgressionClass, hΦ.ker_mk_le_ker_transgressionClass⟩

/-- The loop transgression sends the class of a closed two-form `τ` to the class of its
transgression form. -/
@[simp]
theorem loopTransgression_mk (τ : closedForms IM M 2) :
    hΦ.loopTransgression (deRhamCohomology.mk IM 2 τ) =
      deRhamCohomology.mk IF 1
        ⟨hΦ.transgressionForm τ, hΦ.transgressionForm_mem_closedForms τ.property⟩ := by
  rw [loopTransgression, LinearMap.equivOfSurjective_apply, transgressionClass,
    LinearMap.comp_apply]
  exact congrArg _ (Subtype.ext (LinearMap.coe_restrict_apply _ τ))

/-- **The transgression form under a change of trivialization.** For a diffeomorphism `g` of `F`
preserving `σ`, the transgression form along the symplectic trivialization `(t, v) ↦ Φ (t, g v)`
(`comp_diffeomorph`) is the pull-back along `g` of the transgression form along `Φ`. -/
theorem transgressionForm_comp_diffeomorph {g : F ≃ₘ⟮IF, IF⟯ F}
    (hg : g ∈ SmoothForm.diffeomorphStabilizer σ) (τ : SmoothForm IM M ℝ 2) :
    (hΦ.comp_diffeomorph hg).transgressionForm τ =
      SmoothForm.mpullback g g.contMDiff (hΦ.transgressionForm τ) := by
  rw [transgressionForm_def, transgressionForm_def, SmoothForm.mpullback_homotopyOperator,
    SmoothForm.mpullback_mpullback]
  -- The cylinder map `(v, t) ↦ Φ (t, g v)` is `(v, t) ↦ Φ (t, v)` after `Prod.map g id`.
  rfl

/-- **The loop transgression under a change of trivialization.** For a diffeomorphism `g` of `F`
preserving `σ`, the loop transgression of the symplectic trivialization `(t, v) ↦ Φ (t, g v)`
(`comp_diffeomorph`) is that of `Φ` followed by the pull-back along `g` on `H¹(F)`. -/
theorem loopTransgression_comp_diffeomorph {g : F ≃ₘ⟮IF, IF⟯ F}
    (hg : g ∈ SmoothForm.diffeomorphStabilizer σ) (a : deRhamCohomology IM M 2) :
    (hΦ.comp_diffeomorph hg).loopTransgression a =
      deRhamCohomology.map g g.contMDiff 1 (hΦ.loopTransgression a) := by
  obtain ⟨τ, rfl⟩ := deRhamCohomology.mk_surjective IM 2 a
  rw [loopTransgression_mk, loopTransgression_mk, deRhamCohomology.map_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [closedForms.coe_mpullback]
  exact hΦ.transgressionForm_comp_diffeomorph hg τ

/-- **The line integral of the transgression form is a rectangle integral.** Along a curve `c`
of `F`, differentiable on `[a, b]`, the line integral of the transgression form of a two-form
`τ` is minus the integral of `τ` over the surface `(s, t) ↦ Φ (t, c s)` on `[a, b] × [0, 1]`,
with the coordinates in the order `(s, t)` of `TauCeti.rectangleIntegral`. The time is clamped
to `[0, 1]` by `projIcc`, as the cylinder `F × [0, 1]` requires. -/
theorem pathIntegral_transgressionForm (τ : SmoothForm IM M ℝ 2) {c : ℝ → F} {a b : ℝ}
    (hc : ∀ s ∈ [[a, b]], MDifferentiableAt 𝓘(ℝ) IF c s) :
    pathIntegral (hΦ.transgressionForm τ).val c a b =
      -rectangleIntegral τ.val (fun p ↦ Φ (projIcc 0 1 zero_le_one p.2, c p.1)) (a, 0) (b, 1) := by
  have hβ := (SmoothForm.mpullback _ hΦ.contMDiff_cylinder τ).isSmoothForm
  rw [SmoothForm.coe_mpullback] at hβ
  -- On the open rectangle, the curve and the interval coordinate are both differentiable.
  have hu : ∀ z ∈ uIoo a b ×ˢ uIoo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ)
      (IF.prod (𝓡∂ 1)) (fun p ↦ (c p.1, projIcc 0 1 zero_le_one p.2)) z := fun z hz ↦
    (hasMFDerivAt_prodMk_projIcc (hc z.1 (uIoo_subset_uIcc_self hz.1))
      (uIoo_of_le (zero_le_one (α := ℝ)) ▸ hz.2)).mdifferentiableAt
  rw [coe_transgressionForm, pathIntegral_homotopyOperator (hβ.of_le (by simp)) hc,
    rectangleIntegral_mpullback τ.val
      (fun _ _ ↦ hΦ.contMDiff_cylinder.mdifferentiableAt (by simp)) hu, Function.comp_def]

/-- **The transgression form of `proj^* b ∧ α`.** For a one-form `b` on the base and a one-form
`α` on `M`, the transgression form of `proj^* b ∧ α` along `Φ` at `v` sends `w` to the time
integral `∫₀¹ b (γ t) (γ' t) · (Φ_t^* α)_v (w) dt`, where `Φ_t = Φ (t, ·)` and `γ'` is the
velocity of `γ`, as in `TauCeti.pathIntegral`. The sign is `+`: in Tau Ceti's wedge,
`(β ∧ α) (∂ₜ, u) = β (∂ₜ) α (u) - β (u) α (∂ₜ)`, and `proj^* b` vanishes on the vertical vector
`u = ∂_v Φ (t, v) w`. No smoothness of `γ` is assumed: `γ = proj ∘ Φ (·, v)` is smooth. -/
theorem transgressionForm_wedge_mpullback_apply [IsManifold IB 1 B]
    (hproj : ContMDiff IM IB ∞ proj) (b : SmoothForm IB B ℝ 1) (α : SmoothForm IM M ℝ 1)
    (v : F) (w : Fin 1 → TangentSpace IF v) :
    (hΦ.transgressionForm (SmoothForm.wedge (SmoothForm.mpullback proj hproj b) α)).val v w =
      ∫ t in (0 : ℝ)..1, b.val (γ t) (fun _ ↦ Manifold.curveVelocity IB γ t) *
        mpullback IF IM (fun u ↦ Φ (t, u)) α.val v w := by
  set η : SmoothForm IM M ℝ 2 := SmoothForm.wedge (SmoothForm.mpullback proj hproj b) α
  have hβ := (SmoothForm.mpullback _ hΦ.contMDiff_cylinder η).isSmoothForm
  rw [SmoothForm.coe_mpullback] at hβ
  rw [coe_transgressionForm]
  refine (homotopyOperator_apply_apply (hβ.of_le (by simp)) v w).trans
    (intervalIntegral.integral_congr fun s hs ↦ ?_)
  set t := projIcc 0 1 zero_le_one s
  have ht : (t : ℝ) = s := by
    rw [uIcc_of_le zero_le_one] at hs
    simp only [t, projIcc_of_mem _ hs]
  rw [← ht]
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v) :=
    hΦ.contMDiff.mdifferentiableAt (by simp)
  -- The derivatives of the cylinder map on the unit time vector and on `(w 0, 0)`.
  have hargs := hΦd.mfderiv_comp_swap_subtypeVal_Icc_vecCons w
  set P := mfderiv (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v)
  set S := mfderiv IF IM (fun u ↦ Φ ((t : ℝ), u)) v
  -- The velocity of `γ` is the derivative of `proj` on the time derivative of `Φ`.
  have hγ' : Manifold.curveVelocity IB γ t =
      mfderiv IM IB proj (Φ ((t : ℝ), v)) (P (1, 0)) := by
    rw [hΦ.eq_proj_comp v, Manifold.curveVelocity_map (hproj.mdifferentiableAt (by simp)) ?_]
    · exact congrArg _ (MDifferentiableAt.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero
        (f := Function.curry Φ) (g := id) hΦd (hasDerivAt_id _))
    · exact hΦd.comp (t : ℝ) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hw : (fun i ↦ S (w i)) = ![S (w 0)] := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    -- The entry of `![S (w 0)]` reduces by definition; its evaluation lemma does not rewrite,
    -- since the vector lives in a tangent-space type synonym.
    rfl
  -- `proj^* b` vanishes on the vertical vector `S (w 0)`, and pairs with `P (1, 0)` to give
  -- `b` on the velocity of `γ`.
  rw [mpullback_apply, hargs, hw, SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one,
    (SmoothForm.isSemibasic_mpullback hproj b).apply_eq_zero _ ![S (w 0)] 0
      (hΦ.mfderiv_proj_mfderiv_slice t v (w 0)), zero_mul, sub_zero,
    SmoothForm.coe_mpullback, mpullback_apply, mpullback_apply, hγ']
  -- Reduce the projections `(v, t).1` and `(v, t).2` of the base point.
  dsimp only
  have e1 : (fun i : Fin 1 ↦ mfderiv IM IB proj (Φ ((t : ℝ), v)) (![P (1, 0)] i)) =
      fun _ ↦ mfderiv IM IB proj (Φ ((t : ℝ), v)) (P (1, 0)) :=
    -- The entries of the vectors reduce by definition; their evaluation lemmas do not rewrite,
    -- since the vectors live in tangent-space type synonyms.
    funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  rw [e1, ← hw, hΦ.proj_apply]

/-- **The transgression form of `proj^* b ∧ α` is closed.** Let `b` be a closed one-form on the
base, and `α` a one-form on `M` whose pull-back along every slice `Φ_t = Φ (t, ·)` is closed. Then
the transgression form of `proj^* b ∧ α` along `Φ` is closed. Here `proj^* b ∧ α` itself need not
be closed: its exterior derivative is `-proj^* b ∧ dα`, which vanishes on `∂ₜ Φ` followed by two
derivatives of a slice, since `proj^* b` kills the vertical vectors and `dα` the pairs of
derivatives of a slice. -/
theorem transgressionForm_wedge_mpullback_mem_closedForms [IsManifold IB 2 B]
    (hproj : ContMDiff IM IB ∞ proj) {b : SmoothForm IB B ℝ 1} (hb : b ∈ closedForms IB B 1)
    {α : SmoothForm IM M ℝ 1}
    (hα : ∀ t, SmoothForm.mpullback (fun v ↦ Φ (t, v)) (hΦ.contMDiff_slice t) α ∈
      closedForms IF F 1) :
    hΦ.transgressionForm (SmoothForm.wedge (SmoothForm.mpullback proj hproj b) α) ∈
      closedForms IF F 1 := by
  refine hΦ.transgressionForm_mem_closedForms_of_mextDeriv_apply_eq_zero fun t _ v w₀ w₁ ↦ ?_
  set x := Φ (t, v)
  set S := mfderiv IF IM (fun u ↦ Φ (t, u)) v
  have hdb : mextDeriv (SmoothForm.mpullback proj hproj b).val = 0 :=
    (mem_closedForms IM _).mp (SmoothForm.mpullback_mem_closedForms proj hproj hb)
  -- `proj^* b` vanishes on the derivatives of a slice, which are vertical.
  have hbS : ∀ u ∈ LinearMap.range S.toLinearMap,
      (SmoothForm.mpullback proj hproj b).val x ![u] = 0 := by
    rintro _ ⟨w, rfl⟩
    exact (SmoothForm.isSemibasic_mpullback hproj b).apply_eq_zero x ![S w] 0
      (hΦ.mfderiv_proj_mfderiv_slice t v w)
  -- `dα` vanishes on pairs of derivatives of a slice, since the pull-back of `α` is closed.
  have hdα : ∀ u ∈ LinearMap.range S.toLinearMap, ∀ u' ∈ LinearMap.range S.toLinearMap,
      mextDeriv α.val x ![u, u'] = 0 := by
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩
    rw [ContinuousLinearMap.coe_coe]
    have h := SmoothForm.mextDeriv_mpullback_apply_two (fun u ↦ Φ (t, u))
      (hΦ.contMDiff_slice t) α v w w'
    rw [(mem_closedForms IF _).mp (hα t)] at h
    exact h.symm
  rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, hdb]
  simp only [RoughForm.wedge_def, RoughForm.wedgeWith_apply', Pi.zero_apply,
    ContinuousAlternatingMap.pairedWedge_zero_left, ContinuousAlternatingMap.coe_zero, zero_add,
    Fin.cast_refl, Function.comp_id]
  refine smul_eq_zero_of_right _ ((ContinuousAlternatingMap.map_vecCons_rotate _ _ _ _).trans ?_)
  exact ContinuousAlternatingMap.pairedWedge_apply_eq_zero_of_mem _ _ hbS hdα
    (LinearMap.mem_range_self _ w₀) (LinearMap.mem_range_self _ w₁) _

end IsSymplecticTrivializationAlong

/-! ### The velocity of the transport diffeotopy -/

namespace IsSymplecticTrivializationAlong

section Transport

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [CompleteSpace EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [BoundarylessManifold IF F]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {γ : ℝ → B} {Φ : ℝ × F → M}
  (hΦ : A.IsSymplecticTrivializationAlong IM σ γ Φ) {τ : SmoothTwoForm IM M}
  (hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ))
  (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)

/-- **The contraction of `σ` with the transport velocity.** Let `τ` restrict to `σ` along a
smooth atlas `A`, with horizontal spaces `horizontalDistribution IB proj τ` forming a smooth
Ehresmann connection, and let `X_t` be the velocity of the transport diffeotopy read in a
symplectic trivialization `Φ`. Then, at `t ∈ [0, 1]` and `v`, the contraction `ι(X_t) σ` is minus
the pull-back of `τ` along `(v, t) ↦ Φ (t, v)` evaluated on the unit time vector followed by
`(w 0, 0)`: `σ_v (X_t v, w 0) = -τ (∂ₜ Φ (t, v), ∂_v Φ (t, v) (w 0))`. The right side is, up to its
sign, the integrand that `TauCeti.homotopyOperator_apply_apply` gives for the transgression form
of `τ` at `v`. -/
theorem interior_velocity_transportDiffeotopy_apply (hτ : A.RestrictsTo σ τ) (t : unitInterval)
    (v : F) (w : Fin 1 → TangentSpace IF v) :
    RoughForm.interior ((hΦ.transportDiffeotopy hD hfp hA hγ).velocity t) σ.val v w =
      -mpullback (IF.prod (𝓡∂ 1)) IM (fun p : F × Icc (0 : ℝ) 1 ↦ Φ (p.2, p.1)) τ.val (v, t)
        (Matrix.vecCons ((0 : EF), (1 : TangentSpace (𝓡∂ 1) t))
          fun i ↦ ((w i : EF), (0 : EuclideanSpace ℝ (Fin 1)))) := by
  set X := (hΦ.transportDiffeotopy hD hfp hA hγ).velocity t v
  set x := Φ ((t : ℝ), v)
  set P := mfderiv (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v)
  set S := mfderiv IF IM (fun u ↦ Φ ((t : ℝ), u)) v
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v) :=
    hΦ.contMDiff.mdifferentiableAt (by simp)
  -- `Φ` is `Function.uncurry (Function.curry Φ)` by definition.
  have hS (u : EF) : P (0, u) = S u := hΦd.mfderiv_uncurry_apply_zero_mk (f := Function.curry Φ) u
  -- The derivatives of the cylinder map on the unit time vector and on `(w 0, 0)`.
  have hargs := hΦd.mfderiv_comp_swap_subtypeVal_Icc_vecCons w
  -- A slice lies in the fibre over `γ t`, so its derivative is vertical.
  have hvert (u : EF) : S u ∈ (mfderiv IM IB proj x).ker :=
    hΦ.mfderiv_proj_mfderiv_slice t v u
  -- `∂ₜ Φ + dΦ_t X` is horizontal, so `τ` pairs it to zero with the vertical `dΦ_t (w 0)`.
  have h0 : τ.val x ![P (1, X), S (w 0)] = 0 :=
    SmoothTwoForm.val_eq_zero_of_mem_horizontalDistribution_of_mem_ker
      (hΦ.mfderiv_one_velocity_transportDiffeotopy_mem hD hfp hA hγ t v)
      (hvert (w 0))
  have hP : P (1, 0) = P (1, X) - S X :=
    (congrArg P (Prod.ext (sub_zero 1).symm (sub_self X).symm :
      ((1, 0) : ℝ × EF) = (1, X) - (0, X))).trans
      ((map_sub P _ _).trans (congrArg (P (1, X) - ·) (hS X)))
  have hσ : τ.val x ![S X, S (w 0)] = σ.val v ![X, w 0] :=
    (mpullback_apply_pair _ _ _ X (w 0)).symm.trans
      (DFunLike.congr_fun (congrFun (hΦ.mpullback_slice_eq hA hτ t) v) ![X, w 0])
  have hw : (fun i ↦ S (w i)) = ![S (w 0)] := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    -- The entry of `![S (w 0)]` reduces by definition; its evaluation lemma does not rewrite,
    -- since the vector lives in a tangent-space type synonym.
    rfl
  have hX : (Matrix.vecCons X w : Fin 2 → EF) = ![X, w 0] := by
    funext i
    -- The entries of `Matrix.vecCons` reduce by definition; their evaluation lemmas do not
    -- rewrite, since the vectors live in tangent-space type synonyms.
    refine Fin.cases rfl (fun j ↦ ?_) i
    rw [Fin.fin_one_eq_zero j]
    rfl
  rw [RoughForm.interior_apply, mpullback_apply, hargs, hw, hP,
    ContinuousAlternatingMap.map_vecCons_sub, h0, hσ, zero_sub, neg_neg]
  exact congrArg (σ.val v) hX

/-- **The transgression form is minus the Eulerian flux form of the transport diffeotopy.** Let
`τ` restrict to `σ` along a smooth atlas, with horizontal spaces `horizontalDistribution IB proj τ`
forming a smooth Ehresmann connection. Then the transgression form of `τ` along `Φ` is minus the
time integral `∫₀¹ ι(X_t) σ dt` of the contractions of `σ` with the velocity `X_t` of the
transport diffeotopy (`TauCeti.Diffeotopy.eulerianFluxForm`). -/
theorem coe_transgressionForm_eq_neg_eulerianFluxForm (hτ : A.RestrictsTo σ τ) :
    (hΦ.transgressionForm τ).val =
      -(hΦ.transportDiffeotopy hD hfp hA hγ).eulerianFluxForm σ := by
  funext v
  rw [coe_transgressionForm, homotopyOperator_apply, Pi.neg_apply,
    Diffeotopy.eulerianFluxForm_apply]
  refine (intervalIntegral.integral_congr fun t _ ↦ ContinuousAlternatingMap.ext fun w ↦ ?_).trans
    intervalIntegral.integral_neg
  refine Eq.trans ?_ (ContinuousAlternatingMap.neg_apply _ w).symm
  refine Eq.trans ?_ (congrArg Neg.neg
    (hΦ.interior_velocity_transportDiffeotopy_apply hD hfp hA hγ hτ _ v w).symm)
  refine Eq.trans ?_ (neg_neg _).symm
  -- The curried form on the unit time vector, evaluated on the included vectors, is the form on
  -- the unit time vector followed by those vectors.
  rfl

/-- **The flux of the transport diffeotopy is minus the class of the transgression form.** Let
`τ` be vertically closed and restrict to `σ` along a smooth atlas `A`, with horizontal spaces
`horizontalDistribution IB proj τ` forming a smooth Ehresmann connection. Then `σ` is closed
(`TauCeti.SmoothTwoForm.IsVerticallyClosed.isClosed_of_restrictsTo`), the transport diffeotopy
along `γ` read in a symplectic trivialization `Φ` is a symplectic isotopy, and its flux
(`TauCeti.Diffeotopy.flux`) is minus the de Rham class of the transgression form of `τ` along `Φ`.
The statement holds for any proofs `hσ` and `hfin` of the closedness of `σ` and of the
invariance of `σ` under the final map. -/
theorem flux_transportDiffeotopy (hτ : A.RestrictsTo σ τ)
    (hvc : SmoothTwoForm.IsVerticallyClosed IB proj τ) (hσ : σ ∈ closedForms IF F 2)
    (hfin : (hΦ.transportDiffeotopy hD hfp hA hγ).final ∈ SmoothForm.diffeomorphStabilizer σ) :
    (hΦ.transportDiffeotopy hD hfp hA hγ).flux ⟨σ, hσ⟩ hfin =
      -deRhamCohomology.mk IF 1 ⟨hΦ.transgressionForm τ,
        hΦ.transgressionForm_mem_closedForms_of_isVerticallyClosed hvc⟩ := by
  rw [Diffeotopy.flux_eq_mk_eulerianFluxForm _ ⟨σ, hσ⟩
    (hΦ.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer hD hfp hA hγ
      (hvc.isSymplectic hfp hA hD hτ)), ← map_neg]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  rw [Submodule.coe_neg, Submodule.coe_neg,
    hΦ.coe_transgressionForm_eq_neg_eulerianFluxForm hD hfp hA hγ hτ, neg_neg]

end Transport

end IsSymplecticTrivializationAlong

/-! ### Periods of the loop transgression -/

namespace IsSymplecticTrivializationAlong

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {γ : ℝ → B} {Φ : ℝ × F → M}
  (hΦ : A.IsSymplecticTrivializationAlong IM σ γ Φ)

/-- **The periods of the loop transgression are integrals over tori.** Let `τ` be a closed
two-form on `M`, and let `c` be a `C¹` curve of `F` which, on `[0, 1]`, is the loop `δ` at `x`.
The period (`TauCeti.deRhamCohomology.homologyPeriod`) of the loop transgression of the class of
`τ` on the class of `δ` in `H₁(F; ℤ)` is minus the integral of `τ` over the torus
`(s, t) ↦ Φ (t, c s)`, `(s, t) ∈ [0, 1] × [0, 1]`. The coordinates are in the order `(s, t)` of
`TauCeti.rectangleIntegral`, the loop parameter first; this order gives the sign. -/
theorem homologyPeriod_loopTransgression (τ : closedForms IM M 2) {c : ℝ → F}
    (hc : ContMDiff 𝓘(ℝ) IF 1 c) {x : F} {δ : Path x x} (hδ : ∀ t : unitInterval, δ t = c t) :
    deRhamCohomology.homologyPeriod (hΦ.loopTransgression (deRhamCohomology.mk IM 2 τ))
        (H₁AddEquivHomology ℤ (.of F) (loopClass ℤ (X := .of F) δ)) =
      -rectangleIntegral τ.val.val (fun p ↦ Φ (p.2, c p.1)) (0, 0) (1, 1) := by
  rw [loopTransgression_mk, deRhamCohomology.homologyPeriod_mk, homologyPeriodHom_loopClass,
    pathClassIntegral_mk_eq_pathIntegral ((hΦ.transgressionForm τ).isSmoothForm.of_le (by simp))
      ((mem_closedForms IF _).mp (hΦ.transgressionForm_mem_closedForms τ.property)) hc hδ,
    hΦ.pathIntegral_transgressionForm _ fun s _ ↦ hc.mdifferentiableAt one_ne_zero]
  -- On the closed square the clamped time is the time itself.
  refine congrArg Neg.neg (rectangleIntegral_congr fun p hp ↦ ?_)
  rw [uIcc_of_le zero_le_one] at hp
  simp only [projIcc_of_mem _ hp.2]

/-- **The class of the transgression form of `proj^* b ∧ α`.** Let `b` be a closed one-form on the
base, and `α` a one-form on `M` whose pull-back along every slice `Φ_t = Φ (t, ·)` is closed with
de Rham class `c`. Then the class of the transgression form of `proj^* b ∧ α` along `Φ` (closed by
`transgressionForm_wedge_mpullback_mem_closedForms`) is `(∫_γ b) • c`, the line integral of `b`
along `γ` over `[0, 1]` times `c`. The fibre is a boundaryless manifold, as the comparison of
periods that the proof uses requires. -/
theorem mk_transgressionForm_wedge_mpullback [IsManifold IB 2 B] [BoundarylessManifold IF F]
    (hproj : ContMDiff IM IB ∞ proj) {b : SmoothForm IB B ℝ 1} (hb : b ∈ closedForms IB B 1)
    {α : SmoothForm IM M ℝ 1} {c : deRhamCohomology IF F 1}
    (hα : ∀ t, ∃ hαt : SmoothForm.mpullback (fun v ↦ Φ (t, v))
        (hΦ.contMDiff_slice t) α ∈ closedForms IF F 1,
      deRhamCohomology.mk IF 1 ⟨_, hαt⟩ = c) :
    deRhamCohomology.mk IF 1
        ⟨hΦ.transgressionForm (SmoothForm.wedge (SmoothForm.mpullback proj hproj b) α),
          hΦ.transgressionForm_wedge_mpullback_mem_closedForms hproj hb fun t ↦ (hα t).1⟩ =
      pathIntegral b.val γ 0 1 • c := by
  obtain ⟨h₀, hc⟩ := hα 0
  rcases isEmpty_or_nonempty F with hF | hF
  · -- On an empty fibre there is only one form.
    rw [← hc, ← map_smul]
    exact congrArg _ (Subtype.ext (Subtype.ext (funext isEmptyElim)))
  -- The pull-backs of `α` along the slices, and their products with a real parameter.
  set β : ℝ → SmoothForm IF F ℝ 1 := fun t ↦
    SmoothForm.mpullback (fun v ↦ Φ (t, v)) (hΦ.contMDiff_slice t) α
  set A : ℝ × ℝ → SmoothForm IF F ℝ 1 := fun p ↦ p.1 • β p.2
  have hA : SymplecticGeometry.IsSmoothFamily (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) A :=
    (((SymplecticGeometry.isSmoothFamily_const (J := 𝓘(ℝ, ℝ)) α).mpullback_family
      hΦ.contMDiff).comp Prod.snd contMDiff_snd).fun_smul contMDiff_fst
  have hcl (p : ℝ × ℝ) : A p ∈ closedForms IF F 1 := Submodule.smul_mem _ _ (hα p.2).1
  -- The integrand `b (γ t) (γ' t)` is continuous, since `γ` is smooth.
  set f : ℝ → ℝ := fun t ↦ b.val (γ t) fun _ ↦ Manifold.curveVelocity IB γ t
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ := hΦ.contMDiff_curve hproj
  have hf : Continuous f :=
    (b.isSmoothForm.of_le (by simp)).continuous_apply_curveVelocity (hγ.of_le (by simp))
  set u : ℝ → ℝ × ℝ := fun t ↦ (f t, t)
  have hu : Continuous u := hf.prodMk continuous_id
  -- Pointwise, the transgression form is the time integral of the family along `u`.
  have hη (x : F) :
      (hΦ.transgressionForm (SmoothForm.wedge (SmoothForm.mpullback proj hproj b) α)).val x =
        intervalIntegral (E := EF [⋀^Fin 1]→L[ℝ] ℝ)
          (fun t ↦ (A (u t) : RoughForm IF F ℝ 1) x) 0 1 MeasureTheory.volume := by
    refine ContinuousAlternatingMap.ext fun w ↦ ?_
    rw [hΦ.transgressionForm_wedge_mpullback_apply hproj b α x w]
    have hint : IntervalIntegrable (ε := EF [⋀^Fin 1]→L[ℝ] ℝ) (fun t ↦ (A (u t)).val x)
        MeasureTheory.volume 0 1 :=
      ((hA.contMDiff_val_apply x).continuous.comp hu).intervalIntegrable 0 1
    refine Eq.trans ?_
      (ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousAlternatingMap.apply ℝ EF ℝ w) hint)
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [A, u, β, f, Submodule.coe_smul, SmoothForm.coe_mpullback, Pi.smul_apply]
    -- `ContinuousAlternatingMap.apply` evaluates by definition; its evaluation lemma does not
    -- rewrite, since the covector lives in a tangent-space type synonym.
    exact (ContinuousAlternatingMap.smul_apply (M := EF) (N := ℝ) (R' := ℝ) (A := ℝ) _ _ w).symm
  have hηs := (hΦ.transgressionForm
    (SmoothForm.wedge (SmoothForm.mpullback proj hproj b) α)).isSmoothForm
  refine deRhamCohomology.homologyPeriod_injective ?_
  ext z
  rw [deRhamCohomology.homologyPeriod_mk, map_smul, AddMonoidHom.smul_apply,
    SymplecticGeometry.IsSmoothFamily.homologyPeriodHom_eq_intervalIntegral hA hcl hu
      (hηs.of_le (by simp)) ((mem_closedForms IF _).mp
        (hΦ.transgressionForm_wedge_mpullback_mem_closedForms hproj hb fun t ↦ (hα t).1)) hη z,
    pathIntegral_def, smul_eq_mul, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  obtain ⟨hβt, hct⟩ := hα t
  rw [Submodule.coe_smul, homologyPeriodHom_smul, AddMonoidHom.smul_apply, smul_eq_mul, ← hct,
    deRhamCohomology.homologyPeriod_mk]

end IsSymplecticTrivializationAlong

/-! ### The shift of the flux under adding wedges with closed one-forms from the base -/

namespace IsSymplecticTrivializationAlong

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {γ : ℝ → B} {Φ : ℝ × F → M}
  (hΦ : A.IsSymplecticTrivializationAlong IM σ γ Φ) {τ : SmoothTwoForm IM M}
  (hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ))
  (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)

/-- **The shift of the flux under adding wedges with closed one-forms from the base.** Let `τ` be
vertically closed and restrict to `σ` along a smooth atlas `A`, with horizontal spaces forming a
smooth Ehresmann connection, and let `Φ` be a symplectic trivialization along `γ`. Let `b k` be
finitely many closed one-forms on the base, and `α k` one-forms on `M` whose exterior derivatives
vanish on every pair of vertical vectors and whose pull-backs along every slice `Φ (t, ·)` are
closed with the same de Rham class `c k` for all `t`. Then `τ' = τ + ∑ k, proj^* (b k) ∧ α k`
also restricts to `σ` and is vertically closed, and if its horizontal spaces form a smooth
Ehresmann connection too, the flux of its transport diffeotopy along `γ` read in `Φ` is that of
`τ` minus `∑ k, (∫_γ b k) • c k`. Here `∫_γ b k` is `pathIntegral (b k).val γ 0 1`, the integral
of `b k` along `γ` over `[0, 1]` in increasing time. The statement holds for any proofs `hσ` of
the closedness of `σ` and `hfin`, `hfin'` of the invariance of `σ` under the two final maps. -/
theorem flux_transportDiffeotopy_add_wedge (hτ : A.RestrictsTo σ τ)
    (hvc : SmoothTwoForm.IsVerticallyClosed IB proj τ) (hσ : σ ∈ closedForms IF F 2)
    (hfin : (hΦ.transportDiffeotopy hD hfp hA hγ).final ∈ SmoothForm.diffeomorphStabilizer σ)
    (hproj : ContMDiff IM IB ∞ proj) {ι : Type*} [Fintype ι] {b : ι → SmoothForm IB B ℝ 1}
    (hb : ∀ k, b k ∈ closedForms IB B 1) {α : ι → SmoothForm IM M ℝ 1}
    {c : ι → deRhamCohomology IF F 1}
    (hα : ∀ k t, ∃ hαt : SmoothForm.mpullback (fun v ↦ Φ (t, v)) (hΦ.contMDiff_slice t) (α k) ∈
        closedForms IF F 1,
      deRhamCohomology.mk IF 1 ⟨_, hαt⟩ = c k)
    (hdα : ∀ k x, ∀ η₁ ∈ (mfderiv IM IB proj x).ker, ∀ η₂ ∈ (mfderiv IM IB proj x).ker,
      mextDeriv (α k).val x ![η₁, η₂] = 0)
    (hD' : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj
      (τ + ∑ k, SmoothForm.wedge (SmoothForm.mpullback proj hproj (b k)) (α k))))
    (hfin' : (hΦ.transportDiffeotopy hD' hfp hA hγ).final ∈ SmoothForm.diffeomorphStabilizer σ) :
    (hΦ.transportDiffeotopy hD' hfp hA hγ).flux ⟨σ, hσ⟩ hfin' =
      (hΦ.transportDiffeotopy hD hfp hA hγ).flux ⟨σ, hσ⟩ hfin -
        ∑ k, pathIntegral (b k).val γ 0 1 • c k := by
  rw [hΦ.flux_transportDiffeotopy hD' hfp hA hγ
      (hτ.add_sum_wedge_mpullback one_ne_zero hproj Finset.univ b α)
      (hvc.add_sum_wedge_mpullback hproj Finset.univ b fun k _ ↦ hdα k) hσ hfin',
    hΦ.flux_transportDiffeotopy hD hfp hA hγ hτ hvc hσ hfin, sub_eq_add_neg, ← neg_add, neg_inj]
  rw [← Finset.sum_congr rfl fun k _ ↦
    hΦ.mk_transgressionForm_wedge_mpullback hproj (hb k) (hα k), ← map_sum, ← map_add]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  simp only [map_add, map_sum, Submodule.coe_add, Submodule.coe_sum]

end IsSymplecticTrivializationAlong

end MapFiber.Atlas

end TauCeti

end
