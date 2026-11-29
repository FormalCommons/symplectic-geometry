/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Connection
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Normed.Operator.BoundedSMul
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Log
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.UnitFrame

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
* `SymplecticGeometry.connectionCovector`: for a section `s` and a point `x`, the real covector
  `β_x v = ⟪i u x, D_k u x v⟫` of the unit section `u = ‖s‖⁻¹ • s`, through which the results
  below state the local form of `D_k s` where `s ≠ 0`.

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
  `D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x`, where `β_x = connectionCovector α k s x`.
  Near `x` the section `u` has norm one, so `D_k u x v` is orthogonal to `u x` and is
  `(i β_x v) • u x` (`powerConnection_eq_I_mul_real_inner_smul`); the Leibniz rule for
  `s = ρ • u`, which holds at every point, gives the rest.
* `SymplecticGeometry.IsQuasiholomorphic.norm_mvfderiv_sub_le_mul_norm_mvfderiv_add`: at such a
  point of a `κ`-quasiholomorphic section, if `J x` preserves the norm of the metric,
  `‖dρ_x - ρ(x) β_x ∘ J x‖ ≤ κ ‖dρ_x + ρ(x) β_x ∘ J x‖`. By the local form, `D_k s x` is the
  rank-one form `(dρ_x + i ρ(x) β_x) ⊗ u x`, and the norms of its two parts are half the norms of
  these two covectors (`TauCeti.SmoothAlmostComplexStructure.norm_oneZeroPart_smulRight`,
  `TauCeti.SmoothAlmostComplexStructure.norm_zeroOnePart_smulRight`).
* `SymplecticGeometry.IsQuasiholomorphic.one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply`: the
  pointwise estimate of the proof of Giroux's Lemma 12. With `φ = -log ‖s‖` and `X` a vector with
  `⟪X, v⟫ = -β_x (J x v)` for every `v`, the dual through the metric of `-β_x ∘ J x`,
  `(1 - κ²) (‖X‖² + ‖dφ_x‖²) ≤ 2 (1 + κ²) dφ_x X`. Since `dφ_x = -ρ(x)⁻¹ dρ_x` (by
  `mvfderiv_log_comp`), dividing the previous inequality by `ρ(x)` gives
  `‖dφ_x + β_x ∘ J x‖ ≤ κ ‖dφ_x - β_x ∘ J x‖`, and
  `one_sub_sq_mul_le_real_inner_neg_of_norm_add_le_mul_norm_sub`, applied to the dual vectors
  (`InnerProductSpace.toDual` is an isometry), gives the estimate.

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

section ConnectionCovector

omit [RiemannianBundle fun x : M ↦ TangentSpace I x]

variable (α k) in
/-- The **connection covector** of a section `s` of `PowerBundle P k` at a point `x`: the real
covector `β_x v = ⟪i u x, D_k u x v⟫` on the tangent space at `x`, where `u = ‖s‖⁻¹ • s` is the
unit section, `D_k = powerConnection α k`, and the inner product is the real inner product of the
fibre. Where `s` is differentiable at `x` and `s x ≠ 0`, the section `u` has norm one near `x`,
so `D_k u x v = (i β_x v) • u x`
(`powerConnection_inv_norm_smul_eq_I_mul_connectionCovector_smul`), and `β_x` enters the local
form `powerConnection_eq_smul_inv_norm_smul` of `D_k s x`. Where `s x = 0`, it is `0`. -/
noncomputable def connectionCovector (s : Π y, PowerBundle P k y) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  innerSL ℝ (Complex.I • (‖s x‖⁻¹ • s x)) ∘L powerConnection α k (fun y ↦ ‖s y‖⁻¹ • s y) x

variable (α k) in
theorem connectionCovector_def (s : Π y, PowerBundle P k y) (x : M) :
    connectionCovector α k s x =
      innerSL ℝ (Complex.I • (‖s x‖⁻¹ • s x)) ∘L
        powerConnection α k (fun y ↦ ‖s y‖⁻¹ • s y) x :=
  (rfl)

variable (α k) in
theorem connectionCovector_apply (s : Π y, PowerBundle P k y) (x : M) (v : TangentSpace I x) :
    connectionCovector α k s x v =
      ⟪Complex.I • (‖s x‖⁻¹ • s x), powerConnection α k (fun y ↦ ‖s y‖⁻¹ • s y) x v⟫_ℝ := by
  rw [connectionCovector_def, ContinuousLinearMap.comp_apply, coe_innerSL_apply]

/-- The connection covector vanishes at a zero of the section. -/
theorem connectionCovector_of_eq_zero {s : Π y, PowerBundle P k y} {x : M} (hx : s x = 0) :
    connectionCovector α k s x = 0 := by
  ext v
  simp [connectionCovector_apply, hx]

/-- Let `s` be a section of `PowerBundle P k` that is differentiable at `x`, with `s x ≠ 0`. The
unit section `u = ‖s‖⁻¹ • s` has norm one near `x`, so its covariant derivative at `x` is an
imaginary multiple of `u x`: `D_k u x v = (i β_x v) • u x`, where
`β_x = connectionCovector α k s x`. -/
theorem powerConnection_inv_norm_smul_eq_I_mul_connectionCovector_smul
    {s : Π y, PowerBundle P k y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) (v : TangentSpace I x) :
    powerConnection α k (fun y ↦ ‖s y‖⁻¹ • s y) x v =
      (Complex.I * (connectionCovector α k s x v : ℂ)) • (‖s x‖⁻¹ • s x) := by
  have hρ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖s y‖) x := hs.norm_bundle hx
  have hρx : ‖s x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [connectionCovector_apply]
  refine powerConnection_eq_I_mul_real_inner_smul α k
    (((differentiableAt_inv hρx).mdifferentiableAt.comp x hρ).smul_section hs) ?_ v
  filter_upwards [hρ.continuousAt.eventually_ne hρx] with y hy
  exact norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.1 hy)

/-- **The local form of `D_k s` at a point where `s ≠ 0`.** Let `s` be a section of
`PowerBundle P k` that is differentiable at `x`, with `s x ≠ 0`. Write `ρ = ‖s‖` and let
`u = ‖s‖⁻¹ • s`, a section of norm one near `x`. Then `D_k s x v = (dρ_x v + i ρ(x) β_x v) • u x`,
where `β_x v = ⟪i u x, D_k u x v⟫` is `connectionCovector α k s x v`. Only the
differentiability of `s` at `x` is assumed: `s` may vanish at other points. -/
theorem powerConnection_eq_smul_inv_norm_smul {s : Π y, PowerBundle P k y} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) (v : TangentSpace I x) :
    powerConnection α k s x v =
      ((mvfderiv I (fun y ↦ ‖s y‖) x v : ℝ) +
        Complex.I * ((‖s x‖ * connectionCovector α k s x v : ℝ) : ℂ)) • (‖s x‖⁻¹ • s x) := by
  have hDu := powerConnection_inv_norm_smul_eq_I_mul_connectionCovector_smul (α := α) hs hx v
  set ρ : M → ℝ := fun y ↦ ‖s y‖
  set u : Π y, PowerBundle P k y := fun y ↦ ‖s y‖⁻¹ • s y
  have hρ : MDifferentiableAt I 𝓘(ℝ) ρ x := hs.norm_bundle hx
  have hρx : ρ x ≠ 0 := norm_ne_zero_iff.2 hx
  have hu : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (u y)) x :=
    ((differentiableAt_inv hρx).mdifferentiableAt.comp x hρ).smul_section hs
  -- `s = ρ • u` everywhere: both sides vanish where `s` does.
  have hsu : s = ρ • u := by
    funext y
    by_cases h : s y = 0
    · simp [u, h]
    · simp [ρ, u, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]
  set β := connectionCovector α k s x v
  -- The Leibniz rule for `s = ρ • u`.
  conv_lhs => rw [hsu]
  rw [(powerConnection α k).isCovariantDerivativeOnUniv.leibniz_apply hu hρ v, hDu, add_smul,
    add_comm, Complex.coe_smul]
  congr 1
  simp only [Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  exact smul_comm (ρ x) Complex.I (β • u x)

end ConnectionCovector

/-- **The inequality of Giroux's Lemma 12 at a point where `s ≠ 0`.** Let `s` be a
`κ`-quasiholomorphic section of `PowerBundle P k`, differentiable at `x` with `s x ≠ 0`, and
suppose that `J x` preserves the norm of the Riemannian metric at `x`. Write `ρ = ‖s‖`,
`u = ‖s‖⁻¹ • s`, and `β_x = connectionCovector α k s x`, so that `β_x v = ⟪i u x, D_k u x v⟫`
as in `SymplecticGeometry.powerConnection_eq_smul_inv_norm_smul`. Then the real covectors
`a = dρ_x + ρ(x) β_x ∘ J x` and `b = dρ_x - ρ(x) β_x ∘ J x` at `x` satisfy `‖b‖ ≤ κ ‖a‖`: up to
the same factor `1 / 2`, they are the norms of the `(1,0)`- and `(0,1)`-parts of `D_k s x`. -/
theorem IsQuasiholomorphic.norm_mvfderiv_sub_le_mul_norm_mvfderiv_add
    (hs : IsQuasiholomorphic J α k κ s) {x : M} (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) :
    ‖mvfderiv I (fun y ↦ ‖s y‖) x - ‖s x‖ • (connectionCovector α k s x ∘L J.toEndomorphism x)‖ ≤
      κ * ‖mvfderiv I (fun y ↦ ‖s y‖) x +
        ‖s x‖ • (connectionCovector α k s x ∘L J.toEndomorphism x)‖ := by
  set dρ := mvfderiv I (fun y ↦ ‖s y‖) x
  set β := connectionCovector α k s x
  -- The complex one-form `dρ_x + i ρ(x) β_x`, so that `D_k s x = η ⊗ u x` by the local form.
  set η : TangentSpace I x →L[ℝ] ℂ :=
    Complex.ofRealCLM ∘L dρ + Complex.I • (Complex.ofRealCLM ∘L (‖s x‖ • β))
  have hD : powerConnection α k s x = η.smulRight (‖s x‖⁻¹ • s x) := by
    ext v
    rw [powerConnection_eq_smul_inv_norm_smul hd hx v]
    simp only [Complex.ofReal_mul, ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply,
      ContinuousLinearMap.smulRight_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul, η, dρ, β]
  have ha : Complex.reCLM ∘L η + Complex.imCLM ∘L η ∘L J.toEndomorphism x =
      dρ + ‖s x‖ • (β ∘L J.toEndomorphism x) := by
    ext v; simp [η]
  have hb : Complex.reCLM ∘L η - Complex.imCLM ∘L η ∘L J.toEndomorphism x =
      dρ - ‖s x‖ • (β ∘L J.toEndomorphism x) := by
    ext v; simp [η]
  have hu : ‖‖s x‖⁻¹ • s x‖ = 1 := norm_smul_inv_norm hx
  have h := hs x
  rw [hD, J.norm_zeroOnePart_smulRight hJ, J.norm_oneZeroPart_smulRight hJ, ha, hb, hu] at h
  linarith

/-- **The pointwise estimate of Giroux's Lemma 12.** Let `s` be a `κ`-quasiholomorphic section
of `PowerBundle P k`, differentiable at `x` with `s x ≠ 0`, and suppose that `J x` preserves the
norm of the Riemannian metric at `x`. Let `φ = -log ‖s‖`, let `β_x = connectionCovector α k s x`,
so that `β_x v = ⟪i u x, D_k u x v⟫` for the unit section `u = ‖s‖⁻¹ • s`, and let
`X` be a tangent vector at `x` with `⟪X, v⟫ = -β_x (J x v)` for every `v`, that is,
the vector dual, through the Riemannian metric, to the covector `-β_x ∘ J x`. Then
`(1 - κ²) (‖X‖² + ‖dφ_x‖²) ≤ 2 (1 + κ²) dφ_x X`.

For `0 ≤ κ < 1`, as Giroux takes it, this says that `dφ_x X` is at least
`(1 - κ²) / (2 (1 + κ²))` times `‖X‖² + ‖dφ_x‖²`. -/
theorem IsQuasiholomorphic.one_sub_sq_mul_le_mvfderiv_neg_log_norm_apply [CompleteSpace E]
    (hs : IsQuasiholomorphic J α k κ s) {x : M} (hJ : ∀ v : TangentSpace I x, ‖J x v‖ = ‖v‖)
    (hd : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x)
    (hx : s x ≠ 0) {X : TangentSpace I x}
    (hX : ∀ v, ⟪X, v⟫_ℝ = -connectionCovector α k s x (J x v)) :
    (1 - κ ^ 2) * (‖X‖ ^ 2 + ‖mvfderiv I (fun y ↦ -Real.log ‖s y‖) x‖ ^ 2) ≤
      2 * (1 + κ ^ 2) * mvfderiv I (fun y ↦ -Real.log ‖s y‖) x X := by
  set dρ := mvfderiv I (fun y ↦ ‖s y‖) x
  set B := connectionCovector α k s x ∘L J.toEndomorphism x
  set e := InnerProductSpace.toDual ℝ (TangentSpace I x)
  -- `X` is the dual vector of `-B`.
  obtain rfl : X = -e.symm B := ext_inner_right ℝ fun v ↦ by
    rw [hX, inner_neg_left, InnerProductSpace.toDual_symm_apply]
    simp [B]
  have h := hs.norm_mvfderiv_sub_le_mul_norm_mvfderiv_add hJ hd hx
  have hρ : 0 < ‖s x‖ := norm_pos_iff.2 hx
  -- `dφ_x = -ρ(x)⁻¹ dρ_x`.
  rw [show (fun y ↦ -Real.log ‖s y‖) = -fun y ↦ Real.log ‖s y‖ from rfl, mvfderiv_neg,
    mvfderiv_log_comp (hd.norm_bundle hx) hρ.ne', ← neg_smul]
  set ρ := ‖s x‖
  -- `dφ_x + B = -ρ(x)⁻¹ (dρ_x - ρ(x) B)` and `dφ_x - B = -ρ(x)⁻¹ (dρ_x + ρ(x) B)`.
  have hadd : e.symm (-ρ⁻¹ • dρ) + e.symm B = -ρ⁻¹ • e.symm (dρ - ρ • B) := by
    simp only [map_sub, map_smul, map_neg, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hρ.ne',
      neg_smul, one_smul]
    abel
  have hsub : e.symm (-ρ⁻¹ • dρ) - e.symm B = -ρ⁻¹ • e.symm (dρ + ρ • B) := by
    simp only [map_add, map_smul, map_neg, smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hρ.ne',
      neg_smul, one_smul]
    abel
  have key : ‖e.symm (-ρ⁻¹ • dρ) + e.symm B‖ ≤ κ * ‖e.symm (-ρ⁻¹ • dρ) - e.symm B‖ := by
    rw [hadd, hsub, norm_smul, norm_smul, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have := one_sub_sq_mul_le_real_inner_neg_of_norm_add_le_mul_norm_sub key
  rw [add_comm, InnerProductSpace.toDual_symm_apply] at this
  simpa only [norm_neg, LinearIsometryEquiv.norm_map, map_neg, inner_neg_right] using this

end SymplecticGeometry

end
