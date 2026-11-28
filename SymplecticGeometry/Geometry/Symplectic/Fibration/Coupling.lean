/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.FiberIntegral.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.RestrictsTo
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Symplectic.Fibration.HorizontalDistribution
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Descent
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Volume
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.FiberIntegral.Calculus
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
import SymplecticGeometry.Geometry.Manifold.Submersion.HorizontalLiftField
import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
import SymplecticGeometry.Geometry.Symplectic.Manifold.LiouvilleMeasure
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Wedge.Pow
import SymplecticGeometry.Topology.FiberBundle.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Coupling forms: normalization and uniqueness

This file defines the coupling two-forms of McDuff–Salamon [McDuffSalamon2017], §6.4, and
Guillemin–Lerman–Sternberg [GuilleminLermanSternberg1996], §1.4, proves that they are unique,
and gathers the two ingredients of that proof.

## The fibre integral of a two-form on horizontal lifts

Let `proj : M → B` carry an Ehresmann connection `hD` and an atlas `A` with model fibre `F`, and let
`σ` be a nondegenerate two-form on `F`, of dimension `2 * k`, with symplectic orientation `o`. For
a two-form `τ` on `M`, a point `b` and tangent vectors `w₁ w₂` at `b`, the number
`TauCeti.IsEhresmannConnection.fiberMean hD A hσ hk τ b w₁ w₂` is the integral over `F`, against
the symplectic volume form `σᵏ / k!` and the orientation `o`, of the function
`y ↦ τ(w₁♯, w₂♯)` at `e⁻¹ (b, y)`, where `e = A.trivAt b` and `wᵢ♯` is the horizontal lift of `wᵢ`
at that point. It is not divided by the symplectic volume of `F`. It serves to state the
normalization of coupling forms of McDuff–Salamon [McDuffSalamon2017], equations
(6.4.3)–(6.4.5).

If the coordinate changes of `A` preserve `σ`, the integral may be read through any chart of `A`
whose base set contains `b` (`fiberMean_coordChange`): the coordinate change is a diffeomorphism
of `F` that preserves `σ`, so it preserves the volume form (Tau Ceti's
`TauCeti.SmoothTwoForm.mpullback_volumeForm`) and the orientation
(`TauCeti.SmoothForm.diffeomorphStabilizer_le_orientationPreservingSubgroup`), and Tau Ceti's
change of variables
`Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt` applies. The
argument is that of `TauCeti.MapFiber.Atlas.integralTopForm_fiberIntegrand_trivAt`, with this
integrand.

For compact `F`, the integral is additive in `τ` (`fiberMean_add`), and adding the pull-back of a
two-form `β` on `B` adds `V • β(w₁, w₂)`, where `V` is the integral of `σᵏ / k!` over `F`
(`fiberMean_add_mpullback`), since the horizontal lifts project to `w₁` and `w₂`; `V` is positive
when `F` is nonempty (`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_pos`).

Let now `τ` restrict to `σ` on the fibres and have `D` as its horizontal distribution, and let
the atlas preserve the symplectic orientation of `F`. The fibre integral of `τ ^ (k + 1)`, a form
of degree `2 + 2 * k` after the cast `2 * (k + 1) = 2 + 2 * k`, takes the value
`(k + 1) * k! * fiberMean τ b w₁ w₂` at `b` on `w₁, w₂` (`fiberIntegral_wedgePow_apply`). It is
computed from `MapFiber.Atlas.fiberIntegral_apply_of_lift` with the horizontal lifts as the lifts
of `w₁` and `w₂`: these are `τ`-orthogonal to the tangent spaces of the fibres, so
`ContinuousAlternatingMap.wedgePow_succ_apply_append_of_eq_zero` turns the integrand into
`(k + 1) τ(w₁♯, w₂♯) σᵏ`, and `σᵏ = k! • σᵏ / k!`. So the fibre integral of `τ ^ (k + 1)`
vanishes exactly when `fiberMean τ` does (`fiberIntegral_wedgePow_eq_zero_iff`); this is how
[McDuffSalamon2017], equations (6.4.3) and (6.4.4), relate the two normalizations.

## Closed forms with the same fibres and connection

Let `A` be a smooth atlas of `proj : M → B` with model fibre `F`, and let `τ` and `τ'` be closed
two-forms on `M` that both restrict to a nondegenerate form `σ` on `F` along `A` and have the same
horizontal spaces. Their difference `τ' - τ` is then semibasic for `proj`
(`TauCeti.MapFiber.Atlas.isSemibasic_sub_of_horizontalDistribution_eq`), and, when `F` is
preconnected, basic for `proj`, in the sense of Tau Ceti's `TauCeti.RoughForm.IsBasic`
(`TauCeti.MapFiber.Atlas.isBasic_sub_of_horizontalDistribution_eq`): its value at a point
depends only on the image of the point under `proj` and on the images of its arguments under the
derivative of `proj`. This is a step of the uniqueness of coupling forms, McDuff–Salamon
[McDuffSalamon2017], Theorem 6.4.1.

The argument:

* The two forms agree on pairs of vertical vectors, since both pull back to `σ` on each fibre
  (`TauCeti.MapFiber.Atlas.RestrictsTo.apply_eq`). Having the same horizontal
  spaces, they then agree on `(η, v)` for every vertical `η`
  (`TauCeti.SmoothTwoForm.horizontalDistribution_eq_iff`). So `τ' - τ` is semibasic, and at each
  point its value only depends on the images of its arguments under the derivative of `proj`
  (`TauCeti.RoughForm.IsSemibasicAt.apply_eq_of_mfderiv_eq`).
* Hence it is enough to compare its values on horizontal lifts `w₁♯, w₂♯` of fields `w₁ w₂` on
  `B` that are smooth at a point `b`, at two points over `b`. The functions `τ(w₁♯, w₂♯)` and
  `τ'(w₁♯, w₂♯)` have the same derivative along vertical vectors at every point where both
  forms are closed
  (`TauCeti.IsEhresmannConnection.mvfderiv_val_horizontalLiftField_eq_of_mextDeriv_eq_zero`), so
  their difference is constant along the fibre over `b`, which is preconnected
  (`TauCeti.MapFiber.Atlas.apply_eq_of_mfderiv_eq_zero_of_proj_eq`).

The argument only uses closedness along the fibre over `b`: for forms that are closed at every
point of that fibre, the value of `τ' - τ` on two pairs of vectors over `b` with the same images
under the derivative of `proj` is the same
(`TauCeti.MapFiber.Atlas.apply_sub_eq_of_horizontalDistribution_eq`).

When `F` is connected, hence nonempty, `proj` is a surjective smooth submersion
(`TauCeti.MapFiber.Atlas.IsContMDiff.isSubmersion`), so the basic form `τ' - τ` descends to a
smooth form `β` on `B` with `τ' - τ = proj^* β`, by Tau Ceti's
`TauCeti.SmoothForm.descendedForm`; `β` is closed since `τ' - τ` is
(`TauCeti.SmoothForm.isClosed_descendedForm_iff`), and it is the only form with that pull-back
(`TauCeti.SmoothForm.eq_descendedForm_iff`). This is the uniqueness part of McDuff–Salamon
[McDuffSalamon2017], Theorem 6.4.1 (`TauCeti.MapFiber.Atlas.eq_add_mpullback_of_isClosed`).

## Coupling two-forms

A coupling two-form of the connection `hD` (`TauCeti.IsEhresmannConnection.IsCouplingTwoForm`)
is a closed two-form `τ` on `M` that restricts to `σ` on the fibres, has `D` as its horizontal
distribution, and whose top wedge power `τ ^ (k + 1)` has zero fibre integral; this is the
normalization of McDuff–Salamon [McDuffSalamon2017], Theorem 6.4.1, and of
Guillemin–Lerman–Sternberg [GuilleminLermanSternberg1996], §1.4. Since the fibre integral needs a
smooth atlas whose coordinate changes preserve the symplectic orientation of `F`, the
normalization is asked for under those hypotheses. By `fiberIntegral_wedgePow_eq_zero_iff`, it
says that `fiberMean τ` vanishes (`isCouplingTwoForm_iff_fiberMean`).

Let `A` be a smooth atlas with connected model fibre `F`, `σ` a nondegenerate two-form on `F` of
dimension `2 * k`, and `V` a set of points of `B`. Two forms that restrict to `σ`, have `D` as
their horizontal distribution, are closed at every point over `V`, and whose `fiberMean`
vanishes at every point of `V`, agree at every point over `V`
(`TauCeti.IsEhresmannConnection.val_eq_of_fiberMean_eq_zero`). Over a point `b` of `V`, their
difference takes the same value `c` on the horizontal lifts of `w₁` and `w₂` at every point of the
fibre (`TauCeti.MapFiber.Atlas.apply_sub_eq_of_horizontalDistribution_eq`), so its `fiberMean`
is `c` times the symplectic volume of `F` (`fiberMean_eq_mul_of_forall_eq`), which is positive
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_pos`); hence `c = 0`. This
needs no orientation hypothesis on `A`.

If moreover the coordinate changes of `A` preserve the symplectic orientation of `σ`, two coupling
two-forms `τ` and `τ'` of one connection, for `A` and `σ`, are equal
(`TauCeti.IsEhresmannConnection.IsCouplingTwoForm.unique`): the orientation hypothesis is used
only to read the normalization as the vanishing of `fiberMean` (`isCouplingTwoForm_iff_fiberMean`),
and the previous result with `V = univ` concludes.

## Normalizing a form on `M`

Under the hypotheses of `fiberIntegral_wedgePow_apply`, with `F` nonempty of symplectic volume
`V`, let `β` be the fibre integral of `τ ^ (k + 1)` and `c = ((k + 1) * k! * V)⁻¹`. The form
`TauCeti.MapFiber.Atlas.normalizeTwoForm hA hσ hk ho τ = τ - c • proj^* β` is the
normalization step of the proof of McDuff–Salamon [McDuffSalamon2017], Theorem 6.4.1, done on
`M` itself rather than on a product `U × F` (compare
`SymplecticGeometry.isClosed_sub_smul_mpullback_fst_prodFiberIntegral`).

* Since `proj^* β` is semibasic, the normalized form agrees with `τ` on every pair with a vertical
  vector (`normalizeTwoForm_apply_of_mfderiv_eq_zero`); so it restricts to the same form on the
  fibres (`RestrictsTo.normalizeTwoForm`, by `RestrictsTo.add_mpullback`) and has the same
  horizontal distribution (`horizontalDistribution_normalizeTwoForm`).
* By `fiberMean_add_mpullback` and `fiberIntegral_wedgePow_apply`, its `fiberMean` is
  `fiberMean τ - V * c * (k + 1) * k! * fiberMean τ = 0`
  (`TauCeti.IsEhresmannConnection.fiberMean_normalizeTwoForm`).
* It is closed at `x` as soon as `τ` is closed along the fibre through `x`
  (`mextDeriv_normalizeTwoForm_apply_eq_zero`): `d (proj^* β) = proj^* dβ`, `dβ` is the fibre
  integral of `d (τ ^ (k + 1))` (`TauCeti.MapFiber.Atlas.fiberIntegral_mextDeriv`), which
  vanishes on that fibre by the Leibniz rule
  (`TauCeti.SmoothForm.mextDeriv_wedgePow_apply_eq_zero`), and a fibre integral at `b` only
  sees the fibre over `b` (`TauCeti.MapFiber.Atlas.fiberIntegral_apply_eq_zero_of_forall`). So a
  form closed over `proj ⁻¹' V` stays closed there after normalization.

## Main definitions

* `TauCeti.IsEhresmannConnection.fiberMean`: the fibre integral of `τ(w₁♯, w₂♯) σᵏ / k!`.
* `TauCeti.IsEhresmannConnection.IsCouplingTwoForm`: coupling two-forms of a connection.
* `TauCeti.MapFiber.Atlas.normalizeTwoForm`: `τ - c • proj^* β`, with `β` the fibre integral of
  `τ ^ (k + 1)`.

## Main results

* `TauCeti.IsEhresmannConnection.fiberMean_eq_mul_of_forall_eq`: for an integrand constant along
  the fibre, the constant times the symplectic volume of `F`.
* `TauCeti.IsEhresmannConnection.fiberMean_coordChange`: for an atlas whose coordinate changes
  preserve `σ`, the integral through any chart at `b`.
* `TauCeti.IsEhresmannConnection.continuous_apply_horizontalLift`: the coefficient of the integrand
  is continuous.
* `TauCeti.IsEhresmannConnection.fiberMean_add`: additivity in `τ`.
* `TauCeti.IsEhresmannConnection.fiberMean_add_mpullback`: the effect of adding a pull-back from
  the base.
* `TauCeti.IsEhresmannConnection.fiberIntegral_wedgePow_apply`: the fibre integral of
  `τ ^ (k + 1)` is `(k + 1) * k!` times `fiberMean τ`.
* `TauCeti.IsEhresmannConnection.fiberIntegral_wedgePow_eq_zero_iff`: it vanishes exactly when
  `fiberMean τ` does.
* `TauCeti.MapFiber.Atlas.isSemibasic_sub_of_horizontalDistribution_eq`: the difference of two
  forms with the same restriction to the fibres and the same connection is semibasic.
* `TauCeti.MapFiber.Atlas.apply_sub_eq_of_horizontalDistribution_eq`: for two such forms that
  are closed along a fibre, the difference takes the same value on vectors over that fibre with
  the same images under the derivative of `proj`.
* `TauCeti.MapFiber.Atlas.isBasic_sub_of_horizontalDistribution_eq`: the difference of two closed
  forms with the same restriction to the fibres and the same connection is basic.
* `TauCeti.MapFiber.Atlas.eq_add_mpullback_of_isClosed`: two such closed forms differ by the
  pull-back of a unique closed two-form on the base.
* `TauCeti.IsEhresmannConnection.isCouplingTwoForm_iff_fiberMean`: the normalization of coupling
  two-forms in terms of `fiberMean`.
* `TauCeti.IsEhresmannConnection.IsCouplingTwoForm.unique`: for a fixed atlas `A` and fibre form
  `σ`, where `A` is smooth with connected model fibre and its coordinate changes preserve the
  symplectic orientation of a nondegenerate `σ`, a connection has at most one coupling two-form.
* `TauCeti.IsEhresmannConnection.val_eq_of_fiberMean_eq_zero`: two forms with the same
  restriction to the fibres and the same connection, closed over a set of points of the base and
  with vanishing `fiberMean` there, agree over that set.
* `TauCeti.MapFiber.Atlas.normalizeTwoForm_apply_of_mfderiv_eq_zero`,
  `TauCeti.MapFiber.Atlas.RestrictsTo.normalizeTwoForm`,
  `TauCeti.MapFiber.Atlas.horizontalDistribution_normalizeTwoForm`: the normalized form has the
  same vertical part and the same connection.
* `TauCeti.MapFiber.Atlas.mextDeriv_normalizeTwoForm_apply_eq_zero`: it is closed wherever `τ`
  is closed along the fibre.
* `TauCeti.IsEhresmannConnection.fiberMean_normalizeTwoForm`: its `fiberMean` vanishes.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4, equations (6.4.3)–(6.4.5) and Theorem 6.4.1.
* [D. McDuff, D. Salamon, errata to the third edition][McDuffSalamon2019Errata], the entries for
  §6.4.
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.4.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {n : ℕ∞ω}
  {σ : SmoothTwoForm IF F} {k : ℕ}

/-- **The fibre integral of a two-form on horizontal lifts.** For an Ehresmann connection `hD` on
`proj : M → B`, an atlas `A` of `proj` with model fibre `F`, a nondegenerate two-form `σ` on `F` of
dimension `2 * k`, a two-form `τ` on `M`, a point `b` and tangent vectors `w₁ w₂` at `b`: the
integral over `F`, against the symplectic orientation of `σ`, of the top form
`y ↦ τ(w₁♯, w₂♯) • σᵏ / k!`, where `τ` and the horizontal lifts `wᵢ♯` are taken at `e⁻¹ (b, y)`
for the chart `e = A.trivAt b`. This is an integral, not a mean: it is not divided by the
symplectic volume of `F`. -/
def fiberMean (hD : IsEhresmannConnection IM IB n proj D) (A : MapFiber.Atlas F proj)
    (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k) (τ : SmoothTwoForm IM M) (b : B)
    (w₁ w₂ : TangentSpace IB b) : ℝ :=
  integralTopForm (hσ.volumeOrientation hk) fun y ↦
    τ.val ((A.trivAt b).toOpenPartialHomeomorph.symm (b, y))
        ![(hD.horizontalLift _ w₁).val, (hD.horizontalLift _ w₂).val] •
      (σ.volumeForm k).val y

theorem fiberMean_def (hD : IsEhresmannConnection IM IB n proj D) (A : MapFiber.Atlas F proj)
    (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k) (τ : SmoothTwoForm IM M) (b : B)
    (w₁ w₂ : TangentSpace IB b) :
    hD.fiberMean A hσ hk τ b w₁ w₂ = integralTopForm (hσ.volumeOrientation hk) fun y ↦
      τ.val ((A.trivAt b).toOpenPartialHomeomorph.symm (b, y))
          ![(hD.horizontalLift _ w₁).val, (hD.horizontalLift _ w₂).val] •
        (σ.volumeForm k).val y :=
  (rfl)

/-- **The fibre integral of a function constant along the fibre.** If `τ(w₁♯, w₂♯)` takes the
value `c` at every point `e⁻¹ (b, y)` of the fibre over `b`, for the chart `e = A.trivAt b`, then
`fiberMean τ b w₁ w₂` is `c` times the integral over `F` of `σᵏ / k!`, the symplectic volume of
`F`. -/
theorem fiberMean_eq_mul_of_forall_eq (hD : IsEhresmannConnection IM IB n proj D)
    (A : MapFiber.Atlas F proj) (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k)
    (τ : SmoothTwoForm IM M) {b : B} (w₁ w₂ : TangentSpace IB b) {c : ℝ}
    (hc : ∀ y : F, τ.val ((A.trivAt b).toOpenPartialHomeomorph.symm (b, y))
      ![(hD.horizontalLift _ w₁).val, (hD.horizontalLift _ w₂).val] = c) :
    hD.fiberMean A hσ hk τ b w₁ w₂ =
      c * integralTopForm (hσ.volumeOrientation hk) (σ.volumeForm k).val := by
  rw [fiberMean_def, ← integralTopForm_smul]
  congr 1
  funext y
  rw [hc, Pi.smul_apply]

variable [IsManifold IB 1 B] (hD : IsEhresmannConnection IM IB n proj D)

variable (IF) in
include IF in
omit [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] in
/-- **The coefficient of the integrand of `fiberMean` is continuous.** Along a fibre inclusion
`y ↦ e⁻¹ (b, y)` of a trivialization of a `C^1` map `proj`, the function `y ↦ τ(w₁♯, w₂♯)` on
`F`, with `τ` and the horizontal lifts of two fixed tangent vectors at `b` taken at
`e⁻¹ (b, y)`, is continuous. -/
theorem continuous_apply_horizontalLift (hproj : ContMDiff IM IB 1 proj)
    (τ : SmoothTwoForm IM M) (e : Trivialization F proj) {b : B} (hb : b ∈ e.baseSet)
    (w₁ w₂ : TangentSpace IB b) :
    Continuous fun y : F ↦ τ.val (e.toOpenPartialHomeomorph.symm (b, y))
      ![(hD.horizontalLift _ w₁).val, (hD.horizontalLift _ w₂).val] := by
  have hg : ContMDiff IF IM 0 fun y : F ↦ e.toOpenPartialHomeomorph.symm (b, y) :=
    contMDiff_zero_iff.2 (e.coe_fiberInclusionMap hb ▸ (e.fiberInclusionMap hb).continuous)
  have hproj₀ : ContMDiff IM IB (0 + 1) proj := by simpa using hproj
  have h₁ := (hD.of_le (zero_le (a := n))).contMDiff_horizontalLift
    (w := fun _ ↦ (⟨b, w₁⟩ : TangentBundle IB B))
    (fun _ ↦ (e.proj_symm_apply' hb).symm) hproj₀ hg contMDiff_const
  have h₂ := (hD.of_le (zero_le (a := n))).contMDiff_horizontalLift
    (w := fun _ ↦ (⟨b, w₂⟩ : TangentBundle IB B))
    (fun _ ↦ (e.proj_symm_apply' hb).symm) hproj₀ hg contMDiff_const
  have h := contMDiff_zero_iff.1 (SmoothForm.contMDiff_apply τ h₁ h₂)
  simp only [SmoothBundleForm.eval₂_apply] at h
  convert h using 6 <;> rw [horizontalLift_of_le hD (zero_le (a := n))]

omit [IsManifold IB 1 B] in
/-- **The fibre integral through any chart.** Let the coordinate changes of the atlas `A` preserve
`σ`. For every chart `e = A.trivAt b'` whose base set contains `b`, `fiberMean` is the integral of
`y ↦ τ(w₁♯, w₂♯) • σᵏ / k!` with `τ` and the lifts taken at `e⁻¹ (b, y)`. -/
theorem fiberMean_coordChange {A : MapFiber.Atlas F proj}
    (hA : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsNondegenerate)
    (hk : finrank ℝ EF = 2 * k) (τ : SmoothTwoForm IM M) {b b' : B}
    (hb : b ∈ (A.trivAt b').baseSet) (w₁ w₂ : TangentSpace IB b) :
    hD.fiberMean A hσ hk τ b w₁ w₂ = integralTopForm (hσ.volumeOrientation hk) fun y ↦
      τ.val ((A.trivAt b').toOpenPartialHomeomorph.symm (b, y))
          ![(hD.horizontalLift _ w₁).val, (hD.horizontalLift _ w₂).val] •
        (σ.volumeForm k).val y := by
  obtain ⟨φ, hφ, hφe⟩ :=
    MapFiber.Atlas.hasStructureGroup_iff.1 hA b' b b hb (A.mem_baseSet_trivAt b)
  have hvol : mpullback IF IF φ (σ.volumeForm k).val = (σ.volumeForm k).val :=
    SmoothTwoForm.mpullback_volumeForm
      (funext (SmoothForm.mem_diffeomorphStabilizer_iff_forall.1 hφ))
  -- The point `e'⁻¹ (b, y)` is `e⁻¹ (b, φ y)`, for `e = A.trivAt b` and `e' = A.trivAt b'`.
  have hpt (y : F) : (A.trivAt b').toOpenPartialHomeomorph.symm (b, y) =
      (A.trivAt b).toOpenPartialHomeomorph.symm (b, φ y) := by
    rw [hφe, ← Trivialization.fiberInclusionMap_apply _ (A.mem_baseSet_trivAt b),
      Trivialization.fiberInclusionMap_coordChange _ _ hb, Trivialization.fiberInclusionMap_apply]
  -- `rw` cannot move the point alone: the lifted vectors live in the tangent space at it.
  have hval {x x' : M} (h : x = x') :
      τ.val x ![(hD.horizontalLift x w₁).val, (hD.horizontalLift x w₂).val] =
        τ.val x' ![(hD.horizontalLift x' w₁).val, (hD.horizontalLift x' w₂).val] := by
    subst h
    rfl
  have he := φ.toHomeomorph.isOpenEmbedding
  rw [fiberMean_def, ← he.integralTopForm_mpullback_of_isOrientationPreservingAt
    (Diffeomorph.mem_orientationPreservingSubgroup_iff.mp
      (SmoothForm.diffeomorphStabilizer_le_orientationPreservingSubgroup hσ hk hφ)) (by simp)]
  congr 1
  funext y
  ext v
  rw [mpullback_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ← mpullback_apply, Diffeomorph.coe_toHomeomorph, hvol, hval (hpt y)]

/-- **`fiberMean` is additive in the two-form**, for a compact model fibre and a `C^1` map
`proj`. -/
theorem fiberMean_add [CompactSpace F] (hproj : ContMDiff IM IB 1 proj) (A : MapFiber.Atlas F proj)
    (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k) (τ τ' : SmoothTwoForm IM M) (b : B)
    (w₁ w₂ : TangentSpace IB b) :
    hD.fiberMean A hσ hk (τ + τ') b w₁ w₂ =
      hD.fiberMean A hσ hk τ b w₁ w₂ + hD.fiberMean A hσ hk τ' b w₁ w₂ := by
  simp only [fiberMean_def]
  rw [← integralTopForm_add_smul_of_compactSpace _ (σ.volumeForm k).isSmoothForm
    (hD.continuous_apply_horizontalLift IF hproj τ _ (A.mem_baseSet_trivAt b) w₁ w₂)
    (hD.continuous_apply_horizontalLift IF hproj τ' _ (A.mem_baseSet_trivAt b) w₁ w₂)]
  rfl

/-- **Adding a pull-back from the base.** For a compact model fibre, a smooth map `proj` and a
two-form `β` on `B`, adding the pull-back of `β` to `τ` adds `V * β(w₁, w₂)` to `fiberMean`,
where `V` is the integral over `F` of the symplectic volume form `σᵏ / k!`, the symplectic volume
of `F` (positive when `F` is nonempty, by
`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_volumeForm_pos`). -/
theorem fiberMean_add_mpullback [CompactSpace F] [IsManifold IB ∞ B]
    (hproj : ContMDiff IM IB ∞ proj) (A : MapFiber.Atlas F proj) (hσ : σ.IsNondegenerate)
    (hk : finrank ℝ EF = 2 * k) (τ : SmoothTwoForm IM M) (β : SmoothTwoForm IB B) (b : B)
    (w₁ w₂ : TangentSpace IB b) :
    hD.fiberMean A hσ hk (τ + SmoothForm.mpullback proj hproj β) b w₁ w₂ =
      hD.fiberMean A hσ hk τ b w₁ w₂ +
        integralTopForm (hσ.volumeOrientation hk) (σ.volumeForm k).val * β.val b ![w₁, w₂] := by
  have hβ (y : F) :
      (SmoothForm.mpullback proj hproj β).val ((A.trivAt b).toOpenPartialHomeomorph.symm (b, y))
          ![(hD.horizontalLift _ w₁).val, (hD.horizontalLift _ w₂).val] = β.val b ![w₁, w₂] := by
    -- As above, `rw` cannot move the base point alone, since `w₁` and `w₂` are read at it.
    have hb {p : B} (h : p = b) : β.val p ![w₁, w₂] = β.val b ![w₁, w₂] := by
      subst h
      rfl
    rw [SmoothForm.coe_mpullback, mpullback_apply_pair, hD.mfderiv_horizontalLift _ w₁,
      hD.mfderiv_horizontalLift _ w₂]
    exact hb ((A.trivAt b).proj_symm_apply' (A.mem_baseSet_trivAt b))
  rw [fiberMean_add hD (hproj.of_le (by simp)), mul_comm,
    fiberMean_eq_mul_of_forall_eq hD A hσ hk _ w₁ w₂ hβ]

variable [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [BoundarylessManifold IB B] [CompactSpace F]
  [T2Space F]

omit [IsManifold IB 1 B] in
/-- **The fibre integral of the top wedge power.** Let `τ` restrict to `σ` along a smooth atlas `A`
of `proj` whose coordinate changes preserve the symplectic orientation of `F`, and let `D` be the
horizontal distribution of `τ`. Then the fibre integral of `τ ^ (k + 1)`, read in degree
`2 + 2 * k`, takes the value `(k + 1) * k! * fiberMean τ b w₁ w₂` at `b` on `w₁, w₂`. -/
theorem fiberIntegral_wedgePow_apply {A : MapFiber.Atlas F proj} (hA : A.IsContMDiff ∞ IB IF IM)
    (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k) {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (hσ.volumeOrientation hk)))
    {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ)
    (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D) (b : B)
    (w₁ w₂ : TangentSpace IB b) :
    (A.fiberIntegral hA ho (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm IM M ℝ q)
        (by ring : 2 * (k + 1) = 2 + 2 * k) (τ.wedgePow (k + 1)))).val b ![w₁, w₂] =
      (k + 1) * k.factorial * hD.fiberMean A hσ hk τ b w₁ w₂ := by
  have hb := A.mem_baseSet_trivAt b
  rw [MapFiber.Atlas.fiberIntegral_apply_of_lift _ hA ho _ hb ![w₁, w₂]
    (X := fun i y ↦ (hD.horizontalLift _ (![w₁, w₂] i)).val)
    (fun i y ↦ hD.mfderiv_horizontalLift _ _), fiberMean_def, ← integralTopForm_smul]
  congr 1
  funext y
  ext v
  set x := (A.trivAt b).toOpenPartialHomeomorph.symm (b, y)
  set dι := mfderiv IF IM (fun y ↦ (A.trivAt b).toOpenPartialHomeomorph.symm (b, y)) y
  -- On the fibre, `τ ^ k` is `σ ^ k`, since `τ` restricts to `σ`.
  have hσk : (σ.val y).wedgePow k v = (τ.val x).wedgePow k (fun i ↦ dι (v i)) := by
    rw [← MapFiber.Atlas.restrictsTo_iff.1 hτ b b hb, ← TauCeti.mpullback_wedgePow_apply,
      TauCeti.mpullback_apply, SmoothForm.wedgePow_apply, Trivialization.coe_fiberInclusionMap]
  -- The horizontal lift of `w₁` pairs to zero with every vector tangent to the fibre.
  have hlift (j : Fin (2 * k)) : τ.val x ![(hD.horizontalLift x w₁).val, dι (v j)] = 0 := by
    have hη := (A.trivAt b).mfderiv_proj_mfderiv_fiberInclusionMap_apply (IM := IM) (IB := IB)
      hb y (v j)
    rw [Trivialization.coe_fiberInclusionMap] at hη
    subst hτD
    exact SmoothTwoForm.val_eq_zero_of_mem_horizontalDistribution_of_mem_ker
      (hD.horizontalLift _ w₁).property hη
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.appendLeft_apply, SmoothForm.cast_apply, SmoothForm.wedgePow_apply,
    ContinuousAlternatingMap.wedgePow_succ_apply_append_of_eq_zero _ hlift]
  have hu : (fun i ↦ (hD.horizontalLift x (![w₁, w₂] i)).val) =
      ![(hD.horizontalLift x w₁).val, (hD.horizontalLift x w₂).val] := by
    ext i
    fin_cases i <;> simp
  rw [Function.comp_def, ← hσk, hu, ← SmoothForm.wedgePow_apply,
    SmoothTwoForm.wedgePow_eq_factorial_smul_volumeForm]
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, Submodule.coe_smul, smul_eq_mul]
  ring

omit [IsManifold IB 1 B] in
/-- **The normalization in terms of `fiberMean`.** Under the hypotheses of
`fiberIntegral_wedgePow_apply`, the fibre integral of `τ ^ (k + 1)` vanishes exactly when
`fiberMean τ b w₁ w₂` vanishes for every point `b` and all tangent vectors `w₁ w₂` at `b`. -/
theorem fiberIntegral_wedgePow_eq_zero_iff {A : MapFiber.Atlas F proj}
    (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k)
    {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (hσ.volumeOrientation hk)))
    {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ)
    (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D) :
    A.fiberIntegral hA ho (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm IM M ℝ q)
        (by ring : 2 * (k + 1) = 2 + 2 * k) (τ.wedgePow (k + 1))) = 0 ↔
      ∀ b w₁ w₂, hD.fiberMean A hσ hk τ b w₁ w₂ = 0 := by
  have hc : ((k : ℝ) + 1) * k.factorial ≠ 0 := by positivity
  refine ⟨fun h b w₁ w₂ ↦ ?_, fun h ↦ SmoothBundleForm.ext fun b v ↦ ?_⟩
  · have hb := hD.fiberIntegral_wedgePow_apply hA hσ hk ho hτ hτD b w₁ w₂
    rw [h] at hb
    exact (mul_eq_zero.1 hb.symm).resolve_left hc
  · rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm,
      hD.fiberIntegral_wedgePow_apply hA hσ hk ho hτ hτD, h, mul_zero,
      SmoothBundleForm.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]

end TauCeti.IsEhresmannConnection

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF ∞ F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {τ τ' : SmoothTwoForm IM M}

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IM.Boundaryless] in
/-- **Forms with the same fibres and connection differ by a semibasic form.** Let `A` be a
smooth atlas of `proj : M → B`, and let `τ` and `τ'` be two-forms on `M` that restrict to the same
nondegenerate form `σ` on the model fibre and have the same horizontal spaces. Then `τ' - τ` is
semibasic for `proj`: it vanishes as soon as one of its arguments is vertical. -/
theorem isSemibasic_sub_of_horizontalDistribution_eq (hA : A.IsContMDiff ∞ IB IF IM)
    (hσ : σ.IsNondegenerate) (hτ : A.RestrictsTo σ τ) (hτ' : A.RestrictsTo σ τ')
    (hD : SmoothTwoForm.horizontalDistribution IB proj τ =
      SmoothTwoForm.horizontalDistribution IB proj τ') :
    RoughForm.IsSemibasic IB proj (τ' - τ).val := by
  -- The forms agree as soon as one argument is vertical.
  have hmix := (SmoothTwoForm.horizontalDistribution_eq_iff (hτ.isVerticallyNondegenerate hA hσ)
    fun x η₁ hη₁ η₂ hη₂ ↦ by
      simp only [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
      exact hτ.apply_eq hA hτ' (Fin.forall_fin_two.2 ⟨hη₁, hη₂⟩)).1 hD
  refine SmoothForm.isSemibasic_iff_ker_mfderiv_le.2 fun x η hη ↦ ?_
  ext v
  have h := hmix x η hη v
  simp only [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] at h
  simp only [SmoothForm.bilinFormAt_apply, LinearMap.zero_apply, SmoothBundleForm.eval₂_apply,
    Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, h, sub_self]

/-- **Forms closed along a fibre, with the same fibres and connection.** Let `A` be a smooth
atlas of `proj : M → B` with preconnected model fibre `F`, and let `τ` and `τ'` be two-forms on
`M` that restrict to the same nondegenerate form `σ` on `F` and have the same horizontal spaces.
Let `x` and `y` be points with `proj x = proj y`, such that the exterior derivatives of `τ` and
`τ'` vanish at every point of the fibre over `proj x`. Then `(τ' - τ)_x(v) = (τ' - τ)_y(w)`
whenever the derivatives of `proj` send `v` and `w` to the same vectors. -/
theorem apply_sub_eq_of_horizontalDistribution_eq [PreconnectedSpace F]
    (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate) (hτ : A.RestrictsTo σ τ)
    (hτ' : A.RestrictsTo σ τ')
    (hD : SmoothTwoForm.horizontalDistribution IB proj τ =
      SmoothTwoForm.horizontalDistribution IB proj τ')
    {x y : M} (hxy : proj x = proj y) (hτc : ∀ z, proj z = proj x → mextDeriv τ.val z = 0)
    (hτ'c : ∀ z, proj z = proj x → mextDeriv τ'.val z = 0) (v : Fin 2 → TangentSpace IM x)
    (w : Fin 2 → TangentSpace IM y)
    (hvw : ∀ i, mfderiv IM IB proj x (v i) =
      tangentSpaceCast IB (proj y) (proj x) (mfderiv IM IB proj y (w i))) :
    (τ' - τ).val x v = (τ' - τ).val y w := by
  have hE := (hτ.isVerticallyNondegenerate hA hσ).isEhresmannConnection
    (hA.isSubmersion ENat.LEInfty.out)
  have hproj : ContMDiff IM IB 2 proj := (hA.isSubmersion ENat.LEInfty.out).contMDiff.of_le
    (by simp)
  have hsemi := isSemibasic_sub_of_horizontalDistribution_eq hA hσ hτ hτ' hD
  -- The forms agree as soon as one argument is vertical.
  have hmix : ∀ x, ∀ η ∈ (mfderiv IM IB proj x).ker, ∀ v : TangentSpace IM x,
      τ.bilinFormAt x η v = τ'.bilinFormAt x η v := fun x η hη v ↦ by
    have h := LinearMap.congr_fun (SmoothForm.isSemibasic_iff_ker_mfderiv_le.1 hsemi x hη) v
    simp only [SmoothForm.bilinFormAt_apply, LinearMap.zero_apply, SmoothBundleForm.eval₂_apply,
      Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, sub_eq_zero] at h ⊢
    exact h.symm
  -- Extend the images of the arguments to fields on `B`, smooth at `proj x`.
  let U₁ := FiberBundle.extend EB (mfderiv IM IB proj x (v 0))
  let U₂ := FiberBundle.extend EB (mfderiv IM IB proj x (v 1))
  -- The values of two-forms on the horizontal lifts of `U₁` and `U₂`.
  let G : SmoothTwoForm IM M → M → ℝ := fun ρ z ↦
    ρ.val z ![hE.horizontalLiftField U₁ z, hE.horizontalLiftField U₂ z]
  let g : M → ℝ := G τ' - G τ
  -- At any point over `proj x`, the value of `τ' - τ` on lifts of the images of `v` is that of `g`.
  have hlift : ∀ z, proj z = proj x → ∀ u : Fin 2 → TangentSpace IM z,
      (∀ i, mfderiv IM IB proj z (u i) = mfderiv IM IB proj x (v i)) → (τ' - τ).val z u = g z := by
    intro z hz u hu
    refine ((RoughForm.isSemibasic_def.1 hsemi z).apply_eq_of_mfderiv_eq
      (w := ![hE.horizontalLiftField U₁ z, hE.horizontalLiftField U₂ z]) fun i ↦ ?_).trans ?_
    swap
    · simp only [g, G, Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
    rw [hu i]
    -- The fields `U₁` and `U₂` take the prescribed values over `proj z = proj x`.
    fin_cases i <;>
      exact (eq_of_heq ((congr_arg_heq _ hz).trans
        (heq_of_eq (FiberBundle.extend_apply_self _ _)))).symm.trans
          (hE.mfderiv_horizontalLiftField _ z).symm
  have hU₁ : ContMDiffAt IB IB.tangent 1 (T% U₁) (proj x) :=
    FiberBundle.contMDiffAt_extend (I := IB) EB _
  have hU₂ : ContMDiffAt IB IB.tangent 1 (T% U₂) (proj x) :=
    FiberBundle.contMDiffAt_extend (I := IB) EB _
  -- At each point over `proj x`, the two functions making up `g` are differentiable.
  have hdiff : ∀ z, proj z = proj x → ∀ ρ : SmoothTwoForm IM M,
      MDifferentiableAt IM 𝓘(ℝ, ℝ) (G ρ) z := by
    intro z hz ρ
    have h₁ := hE.mdifferentiableAt_horizontalLiftField (by simp) (hproj z) (hz ▸ hU₁)
    have h₂ := hE.mdifferentiableAt_horizontalLiftField (by simp) (hproj z) (hz ▸ hU₂)
    exact ρ.mdifferentiableAt_apply_two h₁ h₂
  -- `g` is constant on the fibre over `proj x`: along vertical vectors, its two halves have the
  -- same derivative.
  have hconst : g x = g y := by
    refine apply_eq_of_mfderiv_eq_zero_of_proj_eq hA (by simp) hxy
      (fun z hz ↦ (hdiff z hz τ').sub (hdiff z hz τ)) fun z hz η hη ↦ ?_
    rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_sub (hdiff _ hz τ') (hdiff _ hz τ), sub_apply]
    refine sub_eq_zero.2 ?_
    exact TauCeti.IsEhresmannConnection.mvfderiv_val_horizontalLiftField_eq_of_mextDeriv_eq_zero
      hE (by simp) hproj hmix (hτc z hz) (hτ'c z hz) (by rwa [hz]) (by rwa [hz]) hη
  refine (hlift x rfl v fun _ ↦ rfl).trans (hconst.trans (hlift y hxy.symm w fun i ↦ ?_).symm)
  -- The images of `w` and `v` agree, read over `proj y = proj x`.
  exact eq_of_heq ((heq_tangentSpaceCast hxy.symm _).symm.trans (heq_of_eq (hvw i).symm))

/-- **Closed forms with the same fibres and connection differ by a basic form.** Let `A` be a
smooth atlas of `proj : M → B` with preconnected model fibre `F`, and let `τ` and `τ'` be closed
two-forms on `M` that restrict to the same nondegenerate form `σ` on `F` and have the same
horizontal spaces. Then `τ' - τ` is basic for `proj`: `(τ' - τ)_x(v) = (τ' - τ)_y(w)` whenever
`proj x = proj y` and the derivatives of `proj` send `v` and `w` to the same vectors. -/
theorem isBasic_sub_of_horizontalDistribution_eq [PreconnectedSpace F]
    (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate) (hτc : τ.IsClosed)
    (hτ'c : τ'.IsClosed) (hτ : A.RestrictsTo σ τ) (hτ' : A.RestrictsTo σ τ')
    (hD : SmoothTwoForm.horizontalDistribution IB proj τ =
      SmoothTwoForm.horizontalDistribution IB proj τ') :
    RoughForm.IsBasic IB proj (τ' - τ).val :=
  RoughForm.isBasic_iff.2 fun _ _ hxy ↦ apply_sub_eq_of_horizontalDistribution_eq hA hσ hτ hτ' hD
    hxy (fun z _ ↦ congrFun ((SmoothForm.isClosed_def τ).1 hτc) z)
    (fun z _ ↦ congrFun ((SmoothForm.isClosed_def τ').1 hτ'c) z)

/-- **Closed forms with the same fibres and connection differ by a closed form on the base.** Let
`A` be a smooth atlas of `proj : M → B` with connected model fibre `F`, and let `τ` and `τ'` be
closed two-forms on `M` that restrict to the same nondegenerate form `σ` on `F` and have the same
horizontal spaces. Then there is exactly one closed two-form `β` on `B` with `τ' = τ + proj^* β`. -/
theorem eq_add_mpullback_of_isClosed [ConnectedSpace F] (hA : A.IsContMDiff ∞ IB IF IM)
    (hσ : σ.IsNondegenerate) (hτc : τ.IsClosed) (hτ'c : τ'.IsClosed) (hτ : A.RestrictsTo σ τ)
    (hτ' : A.RestrictsTo σ τ')
    (hD : SmoothTwoForm.horizontalDistribution IB proj τ =
      SmoothTwoForm.horizontalDistribution IB proj τ') :
    ∃! β : SmoothTwoForm IB B,
      β.IsClosed ∧ τ' = τ + SmoothForm.mpullback proj hA.contMDiff_proj β := by
  have hsub : Manifold.IsSubmersion IM IB ∞ proj := hA.isSubmersion ENat.LEInfty.out
  -- `proj` is onto, since the model fibre is nonempty.
  have hsurj := A.surjective_proj
  have hbasic := isBasic_sub_of_horizontalDistribution_eq hA hσ hτc hτ'c hτ hτ' hD
  have hpull : SmoothForm.mpullback proj hA.contMDiff_proj
      (SmoothForm.descendedForm hsub hsurj (τ' - τ) hbasic) = τ' - τ :=
    SmoothForm.mpullback_descendedForm
  refine ⟨SmoothForm.descendedForm hsub hsurj (τ' - τ) hbasic,
    ⟨SmoothForm.isClosed_descendedForm_iff.2 (hτ'c.sub hτc), by
      rw [hpull, add_sub_cancel]⟩, fun β ⟨_, hβ⟩ ↦ SmoothForm.eq_descendedForm_iff.2 ?_⟩
  rw [hβ, add_sub_cancel_left]

end TauCeti.MapFiber.Atlas

namespace TauCeti.IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [BoundarylessManifold IB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [CompactSpace F] [T2Space F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {n : ℕ∞ω}
  {σ : SmoothTwoForm IF F} {k : ℕ}

/-- **Coupling two-forms.** A two-form `τ` on `M` is a coupling two-form of the Ehresmann
connection `hD` on `proj : M → B`, for an atlas `A` of `proj` and a two-form `σ` on its model
fibre `F`, when `τ` is closed, restricts to `σ` on the fibres along `A`, has `D` as its horizontal
distribution, and is normalized: the fibre integral of `τ ^ (k + 1)`, read in degree `2 + 2 * k`,
vanishes. The normalization is asked for whenever that fibre integral is defined, that is, when
`A` is smooth, `σ` is nondegenerate on `F` of dimension `2 * k`, and the coordinate changes of `A`
preserve the symplectic orientation of `σ`. -/
structure IsCouplingTwoForm (hD : IsEhresmannConnection IM IB n proj D)
    (A : MapFiber.Atlas F proj) (σ : SmoothTwoForm IF F) (τ : SmoothTwoForm IM M) : Prop where
  /-- A coupling two-form is closed. -/
  isClosed : τ.IsClosed
  /-- A coupling two-form restricts to `σ` on the fibres. -/
  restrictsTo : A.RestrictsTo σ τ
  /-- The horizontal distribution of a coupling two-form is the connection. -/
  horizontalDistribution_eq : SmoothTwoForm.horizontalDistribution IB proj τ = D
  /-- The fibre integral of the top wedge power of a coupling two-form vanishes. -/
  fiberIntegral_eq_zero : ∀ (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate) {k : ℕ}
    (hk : finrank ℝ EF = 2 * k) {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (hσ.volumeOrientation hk))),
    A.fiberIntegral hA ho (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm IM M ℝ q)
      (by ring : 2 * (k + 1) = 2 + 2 * k) (τ.wedgePow (k + 1))) = 0

variable (hD : IsEhresmannConnection IM IB n proj D) {A : MapFiber.Atlas F proj}

/-- **Coupling two-forms through `fiberMean`.** For a smooth atlas `A` whose coordinate changes
preserve the symplectic orientation of a nondegenerate `σ` on `F` of dimension `2 * k`, `τ` is a
coupling two-form of `hD` exactly when it is closed, restricts to `σ`, has `D` as its horizontal
distribution, and `fiberMean τ b w₁ w₂` vanishes for every point `b` and all tangent vectors
`w₁ w₂` at `b`. -/
theorem isCouplingTwoForm_iff_fiberMean (hA : A.IsContMDiff ∞ IB IF IM)
    (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k) {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (hσ.volumeOrientation hk)))
    {τ : SmoothTwoForm IM M} :
    hD.IsCouplingTwoForm A σ τ ↔ τ.IsClosed ∧ A.RestrictsTo σ τ ∧
      SmoothTwoForm.horizontalDistribution IB proj τ = D ∧
        ∀ b w₁ w₂, hD.fiberMean A hσ hk τ b w₁ w₂ = 0 := by
  refine ⟨fun h ↦ ⟨h.isClosed, h.restrictsTo, h.horizontalDistribution_eq,
    (hD.fiberIntegral_wedgePow_eq_zero_iff hA hσ hk ho h.restrictsTo
      h.horizontalDistribution_eq).1 (h.fiberIntegral_eq_zero hA hσ hk ho)⟩,
    fun ⟨hc, hr, hh, hz⟩ ↦ ⟨hc, hr, hh, fun _ _ k' hk' _ _ ↦ ?_⟩⟩
  obtain rfl : k' = k := by omega
  exact (hD.fiberIntegral_wedgePow_eq_zero_iff hA hσ hk ho hr hh).2 hz

variable {hD}

variable (hD) in
omit [BoundarylessManifold IB B] [T2Space F] in
/-- **Normalized forms closed over a set agree there.** Let `A` be a smooth atlas with connected,
compact model fibre `F`, let `σ` be a nondegenerate two-form on `F` of dimension `2 * k`, and let
`V` be a set of points of `B`. Let `τ₁` and `τ₂` be two-forms on `M` that restrict to `σ` along
`A`, both have the distribution `D` of the Ehresmann connection `hD` as their horizontal
distribution, have vanishing exterior derivative at every point over `V`, and satisfy
`fiberMean τᵢ b w₁ w₂ = 0` for every `b ∈ V` and all tangent vectors `w₁ w₂` at `b`. Then `τ₁`
and `τ₂` agree at every point over `V`. -/
theorem val_eq_of_fiberMean_eq_zero [FiniteDimensional ℝ EM] [IM.Boundaryless]
    [ConnectedSpace F] (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate)
    (hk : finrank ℝ EF = 2 * k) {V : Set B} {τ₁ τ₂ : SmoothTwoForm IM M}
    (hτ₁ : A.RestrictsTo σ τ₁) (hτ₂ : A.RestrictsTo σ τ₂)
    (hτ₁D : SmoothTwoForm.horizontalDistribution IB proj τ₁ = D)
    (hτ₂D : SmoothTwoForm.horizontalDistribution IB proj τ₂ = D)
    (hτ₁c : ∀ p ∈ proj ⁻¹' V, mextDeriv τ₁.val p = 0)
    (hτ₂c : ∀ p ∈ proj ⁻¹' V, mextDeriv τ₂.val p = 0)
    (hτ₁V : ∀ b ∈ V, ∀ w₁ w₂, hD.fiberMean A hσ hk τ₁ b w₁ w₂ = 0)
    (hτ₂V : ∀ b ∈ V, ∀ w₁ w₂, hD.fiberMean A hσ hk τ₂ b w₁ w₂ = 0) :
    ∀ p ∈ proj ⁻¹' V, τ₁.val p = τ₂.val p := by
  intro p hp
  -- Over `proj p`, the value of `τ₂ - τ₁` depends only on the images of its arguments.
  have hbasic {x y : M} (hx : proj x = proj p) (hxy : proj x = proj y)
      (v : Fin 2 → TangentSpace IM x) (w : Fin 2 → TangentSpace IM y)
      (hvw : ∀ i, mfderiv IM IB proj x (v i) =
        tangentSpaceCast IB (proj y) (proj x) (mfderiv IM IB proj y (w i))) :
      (τ₂ - τ₁).val x v = (τ₂ - τ₁).val y w :=
    MapFiber.Atlas.apply_sub_eq_of_horizontalDistribution_eq hA hσ hτ₁ hτ₂
      (hτ₁D.trans hτ₂D.symm) hxy (fun z hz ↦ hτ₁c z (by rwa [Set.mem_preimage, hz, hx]))
      (fun z hz ↦ hτ₂c z (by rwa [Set.mem_preimage, hz, hx])) v w hvw
  -- On horizontal lifts at `p`, `τ₂ - τ₁` vanishes: its value there is the same at every point of
  -- the fibre, so its fibre integral is that value times the positive symplectic volume of `F`.
  have hc (w₁ w₂ : TangentSpace IB (proj p)) :
      (τ₂ - τ₁).val p ![(hD.horizontalLift p w₁).val, (hD.horizontalLift p w₂).val] = 0 := by
    -- The point over `proj p` with fibre coordinate `y` in the chart `A.trivAt (proj p)`.
    let pt (y : F) : M := (A.trivAt (proj p)).toOpenPartialHomeomorph.symm (proj p, y)
    have hy (y : F) :
        (τ₂ - τ₁).val (pt y)
            ![(hD.horizontalLift (pt y) w₁).val, (hD.horizontalLift (pt y) w₂).val] =
          (τ₂ - τ₁).val p ![(hD.horizontalLift p w₁).val, (hD.horizontalLift p w₂).val] := by
      have hpr := (A.trivAt (proj p)).proj_symm_apply' (A.mem_baseSet_trivAt (proj p)) (x := y)
      refine hbasic hpr hpr _ _ fun i ↦ ?_
      fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hD.mfderiv_horizontalLift p]
        exact (hD.mfderiv_horizontalLift _ _).trans <|
          eq_of_heq (heq_tangentSpaceCast (I := IB) hpr.symm _).symm
    have h := fiberMean_add hD (hA.contMDiff_proj.of_le (by simp)) A hσ hk τ₁ (τ₂ - τ₁) (proj p)
      w₁ w₂
    rw [add_sub_cancel, hτ₂V _ hp, hτ₁V _ hp, zero_add,
      fiberMean_eq_mul_of_forall_eq hD A hσ hk _ w₁ w₂ hy] at h
    exact (mul_eq_zero.1 h.symm).resolve_right
      (hσ.integralTopForm_volumeForm_pos (M := F) hk).ne'
  -- Every pair of vectors at `p` has the same value as the pair of horizontal lifts of its images.
  refine ContinuousAlternatingMap.ext fun u ↦ ?_
  have h := hbasic rfl rfl u
    ![(hD.horizontalLift p (mfderiv IM IB proj p (u 0))).val,
      (hD.horizontalLift p (mfderiv IM IB proj p (u 1))).val]
    fun i ↦ by fin_cases i <;> simp [hD.mfderiv_horizontalLift]
  rw [hc] at h
  simp only [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, sub_eq_zero] at h
  exact h.symm

/-- **Uniqueness of coupling two-forms.** For a smooth atlas `A` with connected model fibre `F`
whose coordinate changes preserve the symplectic orientation of a nondegenerate `σ` on `F` of
dimension `2 * k`, two coupling two-forms of the same Ehresmann connection are equal. -/
theorem IsCouplingTwoForm.unique [FiniteDimensional ℝ EM] [IM.Boundaryless] [ConnectedSpace F]
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k) {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (hσ.volumeOrientation hk)))
    {τ τ' : SmoothTwoForm IM M} (h : hD.IsCouplingTwoForm A σ τ)
    (h' : hD.IsCouplingTwoForm A σ τ') : τ = τ' := by
  -- The orientation hypothesis turns the normalization into vanishing `fiberMean`s.
  have hz := ((isCouplingTwoForm_iff_fiberMean hD hA hσ hk ho).1 h).2.2.2
  have hz' := ((isCouplingTwoForm_iff_fiberMean hD hA hσ hk ho).1 h').2.2.2
  exact SmoothBundleForm.ext fun p v ↦ congrFun (congrArg DFunLike.coe <|
    val_eq_of_fiberMean_eq_zero (V := Set.univ) hD hA hσ hk h.restrictsTo h'.restrictsTo
      h.horizontalDistribution_eq h'.horizontalDistribution_eq
      (fun p _ ↦ congrFun ((SmoothForm.isClosed_def τ).1 h.isClosed) p)
      (fun p _ ↦ congrFun ((SmoothForm.isClosed_def τ').1 h'.isClosed) p)
      (fun b _ ↦ hz b) (fun b _ ↦ hz' b) p (Set.mem_univ _)) v

end TauCeti.IsEhresmannConnection

namespace TauCeti.MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [BoundarylessManifold IB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [CompactSpace F] [T2Space F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → B} {A : Atlas F proj} {σ : SmoothTwoForm IF F} {k : ℕ}

/-- **Normalizing a two-form by the fibre integral of its top wedge power.** Let `A` be a smooth
atlas of `proj : M → B` whose coordinate changes preserve the symplectic orientation of a
nondegenerate two-form `σ` on the model fibre `F`, of dimension `2 * k`, with symplectic volume
`V`. For a two-form `τ` on `M`, let `β` be the fibre integral of `τ ^ (k + 1)`, read in degree
`2 + 2 * k`. The normalized form is `τ - c • proj^* β`, where `c = ((k + 1) * k! * V)⁻¹`. -/
def normalizeTwoForm (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate)
    (hk : finrank ℝ EF = 2 * k) {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (hσ.volumeOrientation hk)))
    (τ : SmoothTwoForm IM M) : SmoothTwoForm IM M :=
  τ - (((k : ℝ) + 1) * k.factorial *
      integralTopForm (hσ.volumeOrientation hk) (σ.volumeForm k).val)⁻¹ •
    SmoothForm.mpullback proj hA.contMDiff_proj
      (A.fiberIntegral hA ho (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm IM M ℝ q)
        (by ring : 2 * (k + 1) = 2 + 2 * k) (τ.wedgePow (k + 1))))

variable (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate) (hk : finrank ℝ EF = 2 * k)
  {hn : (∞ : ℕ∞ω) ≠ 0}
  (ho : A.HasStructureGroup
    (Diffeomorph.orientationPreservingSubgroup hn (hσ.volumeOrientation hk)))

theorem normalizeTwoForm_def (τ : SmoothTwoForm IM M) :
    normalizeTwoForm hA hσ hk ho τ = τ - (((k : ℝ) + 1) * k.factorial *
        integralTopForm (hσ.volumeOrientation hk) (σ.volumeForm k).val)⁻¹ •
      SmoothForm.mpullback proj hA.contMDiff_proj
        (A.fiberIntegral hA ho (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm IM M ℝ q)
          (by ring : 2 * (k + 1) = 2 + 2 * k) (τ.wedgePow (k + 1)))) :=
  (rfl)

/-- **The normalized form agrees with the form on vertical vectors.** At every point `x`, the
normalized form takes the same value as `τ` on every pair `(u, v)` whose second vector is
vertical. -/
theorem normalizeTwoForm_apply_of_mfderiv_eq_zero (τ : SmoothTwoForm IM M) {x : M}
    (u : TangentSpace IM x) {v : TangentSpace IM x} (hv : mfderiv IM IB proj x v = 0) :
    (normalizeTwoForm hA hσ hk ho τ).val x ![u, v] = τ.val x ![u, v] := by
  rw [normalizeTwoForm_def, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    (SmoothForm.isSemibasic_mpullback hA.contMDiff_proj _).apply_eq_zero x _ 1 hv, smul_zero,
    sub_zero]

/-- **The normalized form is closed where the form is closed along a fibre.** If `dτ` vanishes at
every point of the fibre through `x`, then `d` of the normalized form vanishes at `x`: the
exterior derivative of `proj^* β` at `x` is the pull-back of the fibre integral of
`d (τ ^ (k + 1))` at `proj x`, which only sees the fibre over `proj x`. -/
theorem mextDeriv_normalizeTwoForm_apply_eq_zero [BoundarylessManifold IF F]
    {τ : SmoothTwoForm IM M} {x : M} (hτ : ∀ y, proj y = proj x → mextDeriv τ.val y = 0) :
    mextDeriv (normalizeTwoForm hA hσ hk ho τ).val x = 0 := by
  have hβ : (A.fiberIntegral hA ho (LinearEquiv.cast (R := ℝ)
      (M := fun q ↦ SmoothForm IM M ℝ q) (by omega : 2 + 2 * k + 1 = 2 + 1 + 2 * k)
      (mextDerivₗ IM (2 + 2 * k) (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm IM M ℝ q)
        (by ring : 2 * (k + 1) = 2 + 2 * k) (τ.wedgePow (k + 1)))))).val (proj x) = 0 :=
    fiberIntegral_apply_eq_zero_of_forall _ hA ho fun y hy ↦ by
      ext v
      rw [SmoothForm.cast_apply, SmoothForm.mextDerivₗ_cast, SmoothForm.cast_apply,
        mextDerivₗ_apply, SmoothForm.mextDeriv_wedgePow_apply_eq_zero (hτ y hy)]
      simp
  rw [← mextDerivₗ_apply, normalizeTwoForm_def, map_sub, map_smul,
    SmoothForm.mextDerivₗ_mpullback, ← fiberIntegral_mextDeriv, Submodule.coe_sub,
    Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, mextDerivₗ_apply, hτ x rfl,
    SmoothForm.coe_mpullback]
  ext v
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, mpullback_apply,
    hβ]
  simp

/-- **The normalized form adds the pull-back of a form on the base.** The normalized form is
`τ + proj^* (-(c • β))`, with `β` and `c` as in `normalizeTwoForm`. -/
theorem normalizeTwoForm_eq_add_mpullback (τ : SmoothTwoForm IM M) :
    normalizeTwoForm hA hσ hk ho τ = τ + SmoothForm.mpullback proj hA.contMDiff_proj
      (-((((k : ℝ) + 1) * k.factorial *
          integralTopForm (hσ.volumeOrientation hk) (σ.volumeForm k).val)⁻¹ •
        A.fiberIntegral hA ho (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm IM M ℝ q)
          (by ring : 2 * (k + 1) = 2 + 2 * k) (τ.wedgePow (k + 1))))) := by
  rw [normalizeTwoForm_def, map_neg, map_smul, ← sub_eq_add_neg]

/-- **The normalized form restricts to the same fibre form.** -/
theorem RestrictsTo.normalizeTwoForm {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ) :
    A.RestrictsTo σ (normalizeTwoForm hA hσ hk ho τ) := by
  rw [normalizeTwoForm_def, sub_eq_add_neg, ← neg_smul (M := SmoothTwoForm IM M)]
  exact hτ.add_mpullback two_ne_zero _ _ _

/-- **The normalized form has the same horizontal distribution.** -/
@[simp]
theorem horizontalDistribution_normalizeTwoForm (τ : SmoothTwoForm IM M) :
    SmoothTwoForm.horizontalDistribution IB proj (normalizeTwoForm hA hσ hk ho τ) =
      SmoothTwoForm.horizontalDistribution IB proj τ := by
  rw [normalizeTwoForm_eq_add_mpullback]
  exact SmoothTwoForm.horizontalDistribution_add_of_isSemibasic
    (SmoothForm.isSemibasic_mpullback _ _) τ

end TauCeti.MapFiber.Atlas

namespace TauCeti.IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [BoundarylessManifold IB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [CompactSpace F] [T2Space F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {n : ℕ∞ω}
  {σ : SmoothTwoForm IF F} {k : ℕ}

/-- **The normalized form has zero `fiberMean`.** Let `τ` restrict to `σ` along a smooth atlas `A`
of `proj` with nonempty model fibre, whose coordinate changes preserve the symplectic orientation
of `σ`, and let `D`, the distribution of the connection `hD`, be the horizontal distribution of
`τ`. Then `fiberMean` of the normalized form `MapFiber.Atlas.normalizeTwoForm hA hσ hk ho τ`
vanishes at every point `b` on all tangent vectors `w₁ w₂` at `b`. -/
theorem fiberMean_normalizeTwoForm [Nonempty F] (hD : IsEhresmannConnection IM IB n proj D)
    {A : MapFiber.Atlas F proj} (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsNondegenerate)
    (hk : finrank ℝ EF = 2 * k) {hn : (∞ : ℕ∞ω) ≠ 0}
    (ho : A.HasStructureGroup
      (Diffeomorph.orientationPreservingSubgroup hn (hσ.volumeOrientation hk)))
    {τ : SmoothTwoForm IM M} (hτ : A.RestrictsTo σ τ)
    (hτD : SmoothTwoForm.horizontalDistribution IB proj τ = D) (b : B)
    (w₁ w₂ : TangentSpace IB b) :
    hD.fiberMean A hσ hk (MapFiber.Atlas.normalizeTwoForm hA hσ hk ho τ) b w₁ w₂ = 0 := by
  have hV := hσ.integralTopForm_volumeForm_pos (M := F) hk
  rw [MapFiber.Atlas.normalizeTwoForm_eq_add_mpullback,
    fiberMean_add_mpullback hD hA.contMDiff_proj, SmoothBundleForm.neg_apply,
    SmoothBundleForm.smul_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, hD.fiberIntegral_wedgePow_apply hA hσ hk ho hτ hτD,
    smul_eq_mul]
  field_simp
  ring

end TauCeti.IsEhresmannConnection
