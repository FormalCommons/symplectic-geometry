/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Quasiholomorphic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.TwoForm.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# The primitive of the symplectic form away from the zeros of a section

Let `P → M` be a smooth principal `Circle`-bundle with a connection form `α` whose curvature is
`-(2π) σ` for a two-form `σ` on `M`, `k ≠ 0` an integer and `s` a smooth section of
`PowerBundle P k`. On the open set `W = Bundle.nonzeroOpens hs` where `s` does not vanish, the
unit section `u = ‖s‖⁻¹ • s` is smooth, and `D_k u = (i β) • u` for the real one-form
`β = ⟪i u, D_k u⟫`, where `D_k = powerConnection α k`; this is
`SymplecticGeometry.connectionCovector α k s`. Its exterior derivative is
`dβ = k F_α = -2πk σ` (`SymplecticGeometry.mextDeriv_real_inner_I_smul_powerConnection_apply`),
so `λ_s = -(2πk)⁻¹ β` is a primitive of the restriction of `σ` to `W`. This is the one-form of
Giroux's proof of Lemma 12, the Liouville form whose dual field is a pseudogradient of
`-log ‖s‖`, and that of Giroux's Section A on the complement of a transverse zero set.

The form is defined on `M` and restricted to `W` along the inclusion: `W` is an open subset, so
its tangent spaces are those of `M` and the restriction does not change the values
(`TauCeti.mpullback_subtype_val_apply`). Tau Ceti's `TauCeti.mpullback_mextDeriv_at` moves the
exterior derivative through the restriction, at each point of `W` where the form on `M` is of
class `C¹`. No transversality of `s` is used.

## Main definitions

* `SymplecticGeometry.zeroSetPrimitive`: the smooth one-form `λ_s = -(2πk)⁻¹ ⟪i u, D_k u⟫` on
  the open set where `s` does not vanish.

## Main results

* `SymplecticGeometry.zeroSetPrimitive_apply`: its value on a tangent vector.
* `SymplecticGeometry.mextDeriv_zeroSetPrimitive`: if the curvature of `α` is `-(2π) σ` and
  `k ≠ 0`, then `dλ_s` is the restriction of `σ` to the open set where `s` does not vanish.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B, proof of
  Lemma 12.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff Topology InnerProductSpace

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [∀ b, Nonempty (P b)]

attribute [local instance] finrank_real_complex_fact'

variable {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℤ}
  {s : Π y, PowerBundle P k y}

/-- At a point where the smooth section `s` does not vanish, the one-form
`-(2πk)⁻¹ β` on `B`, for the connection covector `β = connectionCovector α k s`, is smooth. -/
private theorem contMDiffAt_zeroSetPrimitive_aux (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) {x : B} (hx : s x ≠ 0) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] ℝ) y
        ((-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
          (TangentSpace IB y) ℝ (0 : Fin 1) (connectionCovector α k s y) :
            RoughForm IB B ℝ 1) y)) x := by
  simp only [connectionCovector_def]
  have hu : ContMDiffAt IB (IB.prod 𝓘(ℝ, PowerModel k)) (∞ + 1)
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (‖s y‖⁻¹ • s y)) x :=
    (hs x).inv_norm_smul_bundle hx
  exact (contMDiffAt_real_inner_I_smul_powerConnection α k hα le_rfl hu
    (eventually_norm_inv_norm_smul_eq_one (hs x) hx)).const_smul_section
    (a := -(2 * Real.pi * k)⁻¹)

variable (α k) in
/-- **The primitive away from the zeros of a section.** For a connection form `α` and a smooth
section `s` of `PowerBundle P k`, the smooth one-form `λ_s = -(2πk)⁻¹ ⟪i u, D_k u⟫` on the open set
`Bundle.nonzeroOpens hs` where `s` does not vanish, for the unit section `u = ‖s‖⁻¹ • s` and the
real inner product of the fibres; that is, `λ_s = -(2πk)⁻¹ β` for the connection covector
`β = connectionCovector α k s`. -/
def zeroSetPrimitive (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    SmoothForm IB (nonzeroOpens hs) ℝ 1 :=
  ⟨TauCeti.mpullback IB IB Subtype.val
    (-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace IB y) ℝ (0 : Fin 1) (connectionCovector α k s y) : RoughForm IB B ℝ 1),
    ((isSmoothForm_def _ _).2 fun x ↦
      (contMDiffAt_zeroSetPrimitive_aux hα hs (mem_nonzeroOpens.1 x.property)).mpullback_form
        (contMDiff_subtypeVal (n := ∞)).contMDiffAt (by simp)).mem_smoothBundleForms⟩

variable (α k) in
/-- `zeroSetPrimitive` is the restriction to the open set where `s` does not vanish of the rough
form `-(2πk)⁻¹ β` on `B`, for the connection covector `β = connectionCovector α k s`. -/
theorem coe_zeroSetPrimitive (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    (zeroSetPrimitive α k hα hs).val = TauCeti.mpullback IB IB Subtype.val
      (-(2 * Real.pi * k)⁻¹ • fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace IB y) ℝ (0 : Fin 1) (connectionCovector α k s y) : RoughForm IB B ℝ 1) :=
  (rfl)

variable (α k) in
/-- The value of `zeroSetPrimitive` on a tangent vector `v` at `x`:
`λ_s(v) = -(2πk)⁻¹ β_x v` for the connection covector `β_x = connectionCovector α k s x`, so
`β_x v = ⟪i u x, D_k u x v⟫` for `u = ‖s‖⁻¹ • s` (`connectionCovector_apply`). -/
theorem zeroSetPrimitive_apply (hα : IsCircleConnectionForm α)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (x : nonzeroOpens hs) (v : TangentSpace IB x) :
    (zeroSetPrimitive α k hα hs).val x ![v] =
      -(2 * Real.pi * k)⁻¹ * connectionCovector α k s x v := by
  rw [coe_zeroSetPrimitive, mpullback_subtype_val_apply]
  -- The values of the form lie in `Trivial B ℝ x`, whose scalar action is that of `ℝ`.
  exact ContinuousAlternatingMap.smul_apply _ _ _

variable [CompleteSpace EB] [IB.Boundaryless]

variable (α) in
/-- **The primitive away from the zeros of a section is a primitive.** Let `α` be a connection
form with curvature `-(2π) σ`, `k ≠ 0` and `s` a smooth section of `PowerBundle P k`. Then
`dλ_s = σ` on the open set where `s` does not vanish, for the restriction of `σ` to it. -/
theorem mextDeriv_zeroSetPrimitive (hα : IsCircleConnectionForm α) {σ : SmoothTwoForm IB B}
    (hασ : hα.curvature = -(2 * Real.pi) • σ) (hk : k ≠ 0)
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y))) :
    TauCeti.mextDeriv (zeroSetPrimitive α k hα hs).val =
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ).val := by
  funext x
  have hx : s x ≠ 0 := mem_nonzeroOpens.1 x.property
  rw [SmoothForm.coe_mpullback_subtype_val_apply, coe_zeroSetPrimitive,
    ← mpullback_mextDeriv_at contMDiff_subtypeVal.contMDiffAt
      ((contMDiffAt_zeroSetPrimitive_aux hα hs hx).of_le (by simp)),
    mpullback_subtype_val_apply, mextDeriv_smul, Pi.smul_apply]
  simp only [connectionCovector_def]
  rw [mextDeriv_real_inner_I_smul_powerConnection_apply α k hα
      (((hs x).inv_norm_smul_bundle hx).of_le (by simp))
      (eventually_norm_inv_norm_smul_eq_one (hs x) hx), hασ]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hc : -(2 * Real.pi * k)⁻¹ * k * -(2 * Real.pi) = 1 := by
    field_simp
  rw [Submodule.coe_smul, Pi.smul_apply, smul_smul, smul_smul, hc, one_smul]

end SymplecticGeometry

end
