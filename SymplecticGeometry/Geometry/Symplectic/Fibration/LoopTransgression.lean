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

* `IsSymplecticTrivializationAlong.transgressionForm_add`,
  `IsSymplecticTrivializationAlong.transgressionForm_smul`: the transgression form is
  additive and homogeneous in `τ`, as a linear map.
* `IsSymplecticTrivializationAlong.mextDeriv_transgressionForm`: the transgression form of a
  closed form is closed.
* `IsSymplecticTrivializationAlong.transgressionForm_mextDerivₗ`: the transgression form of an
  exact form `dβ` is `-d (h (Ψ^* β))`, so it is exact
  (`IsSymplecticTrivializationAlong.transgressionForm_mextDeriv_mem_exactForms`).
* `IsSymplecticTrivializationAlong.loopTransgression_mk`: the loop transgression sends the class
  of a closed form to the class of its transgression form.
* `IsSymplecticTrivializationAlong.pathIntegral_transgressionForm`: the line integral of the
  transgression form of `τ` along a curve `c` of `F` is minus the integral of `τ` over the
  surface `(s, t) ↦ Φ (t, c s)`, with the coordinates in the order `(s, t)` of
  `TauCeti.rectangleIntegral`.
* `IsSymplecticTrivializationAlong.homologyPeriod_loopTransgression`: let `c` be a `C¹` curve of
  `F` that is a loop `δ` on `[0, 1]`. The period of the loop transgression of `[τ]` on the class
  of `δ` is minus the integral of `τ` over the torus `(s, t) ↦ Φ (t, c s)`, `(s, t) ∈ [0, 1]²`.

These two results follow the proofs of `TauCeti.Diffeotopy.pathIntegral_fluxForm` and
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

/-- The transgression form is additive in the two-form. -/
theorem transgressionForm_add (τ τ' : SmoothForm IM M ℝ 2) :
    hΦ.transgressionForm (τ + τ') = hΦ.transgressionForm τ + hΦ.transgressionForm τ' :=
  map_add _ τ τ'

/-- The transgression form commutes with real scalar multiplication of the two-form. -/
theorem transgressionForm_smul (c : ℝ) (τ : SmoothForm IM M ℝ 2) :
    hΦ.transgressionForm (c • τ) = c • hΦ.transgressionForm τ :=
  map_smul _ c τ

/-- The transgression form of a closed form lies in the closed forms. -/
theorem transgressionForm_mem_closedForms {τ : SmoothForm IM M ℝ 2}
    (hτ : τ ∈ closedForms IM M 2) : hΦ.transgressionForm τ ∈ closedForms IF F 1 := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero] at hτ ⊢
  open SmoothForm in
  have h :=
    mextDerivₗ_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDerivₗ_eq_zero (k := 1)
      hΦ.contMDiff_cylinder (fun v ↦ by simpa using (hΦ.periodic 0 v).symm) τ
  rwa [hτ, map_zero, map_zero, add_zero, ← hΦ.transgressionForm_def] at h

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

end IsSymplecticTrivializationAlong

end MapFiber.Atlas

end TauCeti

end
