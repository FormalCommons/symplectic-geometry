/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Connection
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
import SymplecticGeometry.Analysis.Normed.Operator.BoundedSMul
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic

/-!
# Quasiholomorphic sections

Let `P` be a principal `Circle`-bundle over an almost complex manifold `(M, J)` with a Riemannian
metric, `α` a connection form on `P`, and `D_k = SymplecticGeometry.powerConnection α k` the
induced covariant derivative on the line bundle `PowerBundle P k`. Following Giroux, a section `s`
of `PowerBundle P k` is `κ`-quasiholomorphic (`SymplecticGeometry.IsQuasiholomorphic`) when at
every point `x` the `(0,1)`-part of `D_k s` is controlled by its `(1,0)`-part:
`‖∂̄ s(x)‖ ≤ κ ‖∂ s(x)‖`, where `∂ s(x) = J.oneZeroPart (D_k s x)` and
`∂̄ s(x) = J.zeroOnePart (D_k s x)`, and the norms are the operator norms for the Riemannian metric
on `M` and the norm of the fibre, as in `SymplecticGeometry.transversalityQuantity`.

Giroux takes `κ ∈ [0, 1)`. The predicate is defined for every real `κ`; the results that need
`κ < 1` take it as a hypothesis.

## Main definitions

* `SymplecticGeometry.IsQuasiholomorphic`: `κ`-quasiholomorphic sections of `PowerBundle P k`.

## Main results

* `SymplecticGeometry.IsQuasiholomorphic.mono`: the condition is monotone in `κ`.
* `SymplecticGeometry.isQuasiholomorphic_zero`: the zero section is `κ`-quasiholomorphic for
  every `κ`.
* `SymplecticGeometry.IsQuasiholomorphic.const_smul`: multiplying a differentiable section by a
  complex constant preserves the condition.
* `SymplecticGeometry.isQuasiholomorphic_const_smul_iff`: multiplying a differentiable section by
  a nonzero complex constant does not change the condition.
* `SymplecticGeometry.isQuasiholomorphic_zero_iff_zeroOnePart_eq_zero`: a section is
  `0`-quasiholomorphic exactly when the `(0,1)`-part of its covariant derivative vanishes
  everywhere.
* `SymplecticGeometry.powerConnection_eq_smul_inv_norm_smul`: at a point `x` where a section `s`
  is differentiable and nonzero, with `ρ = ‖s‖` and `u = ‖s‖⁻¹ • s`,
  `D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x` for the real covector `β_x v = ⟪i u x, D_k u x v⟫`.
  Near `x` the section `u` has norm one, so `D_k u x v` is orthogonal to `u x` and is
  `(i β_x v) • u x` (`eq_I_mul_real_inner_smul_of_real_inner_eq_zero`); the Leibniz rule for
  `s = ρ • u`, which holds at every point, gives the rest.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B,
  Definition 11 and the proof of Lemma 12
-/

public section

open scoped Manifold ContDiff Topology InnerProductSpace
open TauCeti Bundle

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A section `s` of `PowerBundle P k` is **`κ`-quasiholomorphic**, for the almost complex
structure `J` and the connection form `α`, when at every point `x` the norm of the `(0,1)`-part
`J.zeroOnePart` of the covariant derivative `powerConnection α k s x` is at most `κ` times the
norm of its `(1,0)`-part `J.oneZeroPart`. The norms are the operator norms for the Riemannian
metric on `M` and the norm of the fibre.

Both sides are operator norms on the same tangent space, so multiplying the Riemannian metric by
a positive constant, such as passing from `g` to `k g`, multiplies them by the same factor and
leaves the condition unchanged. -/
def IsQuasiholomorphic (J : SmoothAlmostComplexStructure I M)
    (α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1) (k : ℤ) (κ : ℝ)
    (s : Π y, PowerBundle P k y) : Prop :=
  ∀ x, ‖J.zeroOnePart (powerConnection α k s x)‖ ≤ κ * ‖J.oneZeroPart (powerConnection α k s x)‖

variable {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k : ℤ} {κ κ' : ℝ}
  {s : Π y, PowerBundle P k y}

theorem isQuasiholomorphic_def :
    IsQuasiholomorphic J α k κ s ↔
      ∀ x, ‖J.zeroOnePart (powerConnection α k s x)‖ ≤
        κ * ‖J.oneZeroPart (powerConnection α k s x)‖ :=
  Iff.rfl

/-- A `κ`-quasiholomorphic section is `κ'`-quasiholomorphic for every `κ' ≥ κ`. -/
theorem IsQuasiholomorphic.mono (hs : IsQuasiholomorphic J α k κ s) (hκ : κ ≤ κ') :
    IsQuasiholomorphic J α k κ' s := fun x ↦
  (hs x).trans (mul_le_mul_of_nonneg_right hκ (ContinuousLinearMap.opNorm_nonneg _))

/-- The zero section is `κ`-quasiholomorphic for every `κ`, since its covariant derivative
vanishes. -/
@[simp]
theorem isQuasiholomorphic_zero : IsQuasiholomorphic J α k κ (0 : Π y, PowerBundle P k y) := by
  intro x
  simp only [CovariantDerivative.zero, Pi.zero_apply, J.zeroOnePart_zero, J.oneZeroPart_zero,
    ContinuousLinearMap.opNorm_zero, mul_zero, le_refl]

/-- Multiplying a section that is differentiable at every point by a complex constant keeps it
`κ`-quasiholomorphic, since `D_k`, the `(1,0)`-part and the `(0,1)`-part commute with complex
constants. -/
theorem IsQuasiholomorphic.const_smul (hs : IsQuasiholomorphic J α k κ s)
    (hd : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) (c : ℂ) :
    IsQuasiholomorphic J α k κ (c • s) := by
  intro x
  rw [powerConnection_const_smul α k c (hd x), J.zeroOnePart_complex_smul,
    J.oneZeroPart_complex_smul, norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hs x) (norm_nonneg c)

/-- For a section that is differentiable at every point and a nonzero complex constant `c`, the
section `c • s` is `κ`-quasiholomorphic exactly when `s` is. -/
theorem isQuasiholomorphic_const_smul_iff
    (hd : ∀ x, MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) {c : ℂ} (hc : c ≠ 0) :
    IsQuasiholomorphic J α k κ (c • s) ↔ IsQuasiholomorphic J α k κ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_smul hd c⟩
  simpa only [inv_smul_smul₀ hc] using
    h.const_smul (fun x ↦ (hd x).const_smul_section c) c⁻¹

/-- A section is `0`-quasiholomorphic exactly when the `(0,1)`-part of its covariant derivative
vanishes at every point. -/
theorem isQuasiholomorphic_zero_iff_zeroOnePart_eq_zero :
    IsQuasiholomorphic J α k 0 s ↔ ∀ x, J.zeroOnePart (powerConnection α k s x) = 0 := by
  simp only [isQuasiholomorphic_def, zero_mul]
  refine forall_congr' fun x ↦ ?_
  rw [← ContinuousLinearMap.opNorm_zero_iff]
  exact ⟨fun h ↦ le_antisymm h (ContinuousLinearMap.opNorm_nonneg _), le_of_eq⟩

omit [RiemannianBundle fun x : M ↦ TangentSpace I x] in
/-- **The local form of `D_k s` at a point where `s ≠ 0`.** Let `s` be a section of
`PowerBundle P k` that is differentiable at `x`, with `s x ≠ 0`. Write `ρ = ‖s‖` and let
`u = ‖s‖⁻¹ • s`, a section of norm one near `x`. Then `D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x`,
where `β_x v = ⟪i u x, D_k u x v⟫` for the real inner product of the fibre. Only the
differentiability of `s` at `x` is assumed: `s` may vanish at other points. -/
theorem powerConnection_eq_smul_inv_norm_smul {s : Π y, PowerBundle P k y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) (v : TangentSpace I x) :
    powerConnection α k s x v =
      ((mvfderiv I (fun y ↦ ‖s y‖) x v : ℝ) + Complex.I * ((‖s x‖ *
        ⟪Complex.I • (‖s x‖⁻¹ • s x),
          powerConnection α k (fun y ↦ ‖s y‖⁻¹ • s y) x v⟫_ℝ : ℝ) : ℂ)) •
        (‖s x‖⁻¹ • s x) := by
  set ρ : M → ℝ := fun y ↦ ‖s y‖
  set u : Π y, PowerBundle P k y := fun y ↦ ‖s y‖⁻¹ • s y
  have hρ : MDifferentiableAt I 𝓘(ℝ) ρ x := hs.norm_bundle hx
  have hρx : ρ x ≠ 0 := norm_ne_zero_iff.2 hx
  have hu : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x :=
    ((differentiableAt_inv hρx).mdifferentiableAt.comp x hρ).smul_section hs
  have hun (y : M) (hy : s y ≠ 0) : ‖u y‖ = 1 := norm_smul_inv_norm hy
  -- `s = ρ • u` everywhere: both sides vanish where `s` does.
  have hsu : s = ρ • u := by
    funext y
    by_cases h : s y = 0
    · simp [u, h]
    · simp [ρ, u, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  -- `u` has norm one near `x`, so `D_k u x v` is orthogonal to `u x`, as `D_k` is metric.
  have hone : (fun y ↦ ⟪u y, u y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hρ.continuousAt.eventually_ne hρx] with y hy
    rw [real_inner_self_eq_norm_sq, hun y (norm_ne_zero_iff.1 hy), one_pow]
  have horth := (isMetricCompatible_powerConnection α k
    ).inner_apply_self_eq_zero_of_eventuallyEq_const hu hone v
  have hDu := eq_I_mul_real_inner_smul_of_real_inner_eq_zero (PowerBundle.finrank_eq_one P k x)
    (hun x hx) horth
  set β := ⟪Complex.I • u x, powerConnection α k u x v⟫_ℝ
  -- The Leibniz rule for `s = ρ • u`.
  conv_lhs => rw [hsu]
  rw [(powerConnection α k).isCovariantDerivativeOnUniv.leibniz_apply hu hρ v, hDu, add_smul,
    add_comm, Complex.coe_smul]
  congr 1
  simp only [Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  exact smul_comm (ρ x) Complex.I (β • u x)

end SymplecticGeometry

end
