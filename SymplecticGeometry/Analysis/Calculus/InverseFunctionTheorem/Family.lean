/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Inverting a family of functions of one variable

Let `f : E → 𝕂 → 𝕂`, over `𝕂 = ℝ` or `ℂ` and with `E` complete, be a family of functions of one
variable, `C^n` (`n ≠ 0`) jointly in `(u, r)` at `(u, r)`, with `∂f/∂r (u, r) ≠ 0`. Let `g` invert
the family near `(u, r)`: `g u' (f u' r') = r'` for `(u', r')` near `(u, r)`. Then `g`, as a
function of both variables, is `C^n` at `(u, f u r)`, and its partial derivatives there are those
of the implicit function of `f u' r' = R`:

* `ContDiffAt.uncurry_of_local_left_inverse`: `(u, R) ↦ g u R` is `C^n` at `(u, f u r)`.
* `ContDiffAt.hasStrictFDerivAt_uncurry_of_local_left_inverse`: its strict derivative there is
  `(z, w) ↦ (∂f/∂r (u, r))⁻¹ • (w - D_u f (u, r) z)`.
* `ContDiffAt.hasStrictDerivAt_right_of_local_left_inverse`,
  `ContDiffAt.deriv_right_of_local_left_inverse`: `∂g/∂R (u, f u r) = (∂f/∂r (u, r))⁻¹`, also
  for `E` not complete. This is Mathlib's `HasStrictDerivAt.to_local_left_inverse` for the
  slice `f u`.
* `ContDiffAt.hasStrictDerivAt_left_of_local_left_inverse`,
  `ContDiffAt.deriv_left_of_local_left_inverse`: for `E = 𝕂`,
  `∂g/∂u (u, f u r) = -∂f/∂u (u, r) / ∂f/∂r (u, r)`.
* `ContDiffAt.deriv_right_pos_of_local_left_inverse`,
  `ContDiffAt.deriv_left_neg_of_local_left_inverse`: over `ℝ`, if `∂f/∂r (u, r) > 0` then
  `∂g/∂R > 0` at `(u, f u r)`, and if moreover `∂f/∂u (u, r) > 0` then `∂g/∂u < 0` there.
* `Function.eventually_invFunOn_apply_of_injOn`: if `f u'` is injective on a neighbourhood `I`
  of `r` for every `u'` near `u`, for instance strictly monotone, then the inverses
  `u' ↦ Function.invFunOn (f u') I` satisfy the left-inverse hypothesis above near `(u, r)`.

No continuity of `g` is assumed. By the local uniqueness of Tau Ceti's joint implicit function
(`HasStrictFDerivAt.eventuallyEq_jointImplicitFunctionOfProdDomain`), `g` agrees near
`(u, f u r)` with the joint implicit function of `(u, r) ↦ f u r`, which is `C^n`
(`HasStrictFDerivAt.contDiffAt_jointImplicitFunctionOfProdDomain`) and whose derivative
is given by `HasStrictFDerivAt.hasStrictFDerivAt_jointImplicitFunctionOfProdDomain`. This is the
argument of Tau Ceti's `ContDiffOn.parametric_invFunOn`, at one point and with the derivative.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5–4.6, where the leaves of a foliation are read as curves over the radius in this way.
-/

public section

open Filter Topology Function

variable {𝕂 : Type*} [RCLike 𝕂] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]

namespace ContDiffAt

variable {f g : E → 𝕂 → 𝕂} {u : E} {r : 𝕂} {n : WithTop ℕ∞}

/-- **The inverse of a `C^n` family of functions of one variable is `C^n` in both variables.**
Let `f : E → 𝕂 → 𝕂`, with `E` complete, be `C^n` at `(u, r)` as a function of `(u, r)`, `n ≠ 0`,
with `∂f/∂r (u, r) ≠ 0`, and let `g u' (f u' r') = r'` for `(u', r')` near `(u, r)`. Then
`(u, R) ↦ g u R` is `C^n` at `(u, f u r)`. -/
theorem uncurry_of_local_left_inverse [CompleteSpace E]
    (hf : ContDiffAt 𝕂 n (uncurry f) (u, r)) (hn : n ≠ 0) (hr : deriv (f u) r ≠ 0)
    (hg : ∀ᶠ p in 𝓝 (u, r), g p.1 (f p.1 p.2) = p.2) :
    ContDiffAt 𝕂 n (uncurry g) (u, f u r) := by
  have hA := (hf.differentiableAt hn).isInvertible_fderiv_comp_inr_iff.2 hr
  exact ((hf.hasStrictFDerivAt_fderiv hn).contDiffAt_jointImplicitFunctionOfProdDomain
    hA hf).congr_of_eventuallyEq
    ((hf.hasStrictFDerivAt_fderiv hn).eventuallyEq_jointImplicitFunctionOfProdDomain hA hg)

/-- **The derivative of the inverse of a family.** Under the hypotheses of
`ContDiffAt.uncurry_of_local_left_inverse`, `(u, R) ↦ g u R` has at `(u, f u r)` the strict
derivative `(z, w) ↦ (∂f/∂r (u, r))⁻¹ • (w - D_u f (u, r) z)`, where `D_u f (u, r)` is the
derivative of `u' ↦ f u' r` at `u`. -/
theorem hasStrictFDerivAt_uncurry_of_local_left_inverse [CompleteSpace E]
    (hf : ContDiffAt 𝕂 n (uncurry f) (u, r)) (hn : n ≠ 0) (hr : deriv (f u) r ≠ 0)
    (hg : ∀ᶠ p in 𝓝 (u, r), g p.1 (f p.1 p.2) = p.2) :
    HasStrictFDerivAt (uncurry g) ((deriv (f u) r)⁻¹ •
      (.snd 𝕂 E 𝕂 - (fderiv 𝕂 (fun u' ↦ f u' r) u).comp (.fst 𝕂 E 𝕂))) (u, f u r) := by
  have hd := hf.differentiableAt hn
  have hA := hd.isInvertible_fderiv_comp_inr_iff.2 hr
  have dfu := hf.hasStrictFDerivAt_fderiv hn
  have hJ := dfu.hasStrictFDerivAt_jointImplicitFunctionOfProdDomain hA
  refine (hJ.congr_of_eventuallyEq
    (dfu.eventuallyEq_jointImplicitFunctionOfProdDomain hA hg).symm)
    |>.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, hA.inverse_apply_eq]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd, uncurry_apply_pair,
    fderiv_eq_smul_deriv, map_zero, add_zero, zero_add, smul_eq_mul]
  field_simp

/-- **The partial derivative in `R` of the inverse of a family.** Under the hypotheses of
`ContDiffAt.uncurry_of_local_left_inverse`, but with `E` not necessarily complete, `R ↦ g u R`
has the strict derivative `(∂f/∂r (u, r))⁻¹` at `f u r`. -/
theorem hasStrictDerivAt_right_of_local_left_inverse (hf : ContDiffAt 𝕂 n (uncurry f) (u, r))
    (hn : n ≠ 0) (hr : deriv (f u) r ≠ 0) (hg : ∀ᶠ p in 𝓝 (u, r), g p.1 (f p.1 p.2) = p.2) :
    HasStrictDerivAt (g u) (deriv (f u) r)⁻¹ (f u r) :=
  have hfu : ContDiffAt 𝕂 n (f u) r := hf.comp r (contDiffAt_const.prodMk contDiffAt_id)
  (hfu.hasStrictDerivAt (hfu.differentiableAt hn).hasDerivAt hn).to_local_left_inverse
    (g := g u) hr ((continuousAt_const.prodMk continuousAt_id).eventually hg)

/-- Under the hypotheses of `ContDiffAt.uncurry_of_local_left_inverse`, with `E` not necessarily
complete, `∂g/∂R (u, f u r) = (∂f/∂r (u, r))⁻¹`. -/
theorem deriv_right_of_local_left_inverse (hf : ContDiffAt 𝕂 n (uncurry f) (u, r)) (hn : n ≠ 0)
    (hr : deriv (f u) r ≠ 0) (hg : ∀ᶠ p in 𝓝 (u, r), g p.1 (f p.1 p.2) = p.2) :
    deriv (g u) (f u r) = (deriv (f u) r)⁻¹ :=
  (hf.hasStrictDerivAt_right_of_local_left_inverse hn hr hg).hasDerivAt.deriv

end ContDiffAt

namespace ContDiffAt

variable {f g : 𝕂 → 𝕂 → 𝕂} {u r : 𝕂} {n : WithTop ℕ∞}

/-- **The partial derivative in the parameter of the inverse of a family.** Under the
hypotheses of `ContDiffAt.uncurry_of_local_left_inverse`, with parameter in `𝕂`,
`u' ↦ g u' (f u r)` has the strict derivative `-∂f/∂u (u, r) / ∂f/∂r (u, r)` at `u`. -/
theorem hasStrictDerivAt_left_of_local_left_inverse (hf : ContDiffAt 𝕂 n (uncurry f) (u, r))
    (hn : n ≠ 0) (hr : deriv (f u) r ≠ 0) (hg : ∀ᶠ p in 𝓝 (u, r), g p.1 (f p.1 p.2) = p.2) :
    HasStrictDerivAt (fun u' ↦ g u' (f u r)) (-deriv (fun u' ↦ f u' r) u / deriv (f u) r) u := by
  have h := (hf.hasStrictFDerivAt_uncurry_of_local_left_inverse hn hr hg).comp u
    ((hasStrictFDerivAt_id (𝕜 := 𝕂) u).prodMk (hasStrictFDerivAt_const (f u r) u))
  convert h.hasStrictDerivAt using 1
  · ext; simp
  · simp [fderiv_eq_smul_deriv, div_eq_inv_mul]

/-- Under the hypotheses of `ContDiffAt.uncurry_of_local_left_inverse`, with parameter in `𝕂`,
`∂g/∂u (u, f u r) = -∂f/∂u (u, r) / ∂f/∂r (u, r)`. -/
theorem deriv_left_of_local_left_inverse (hf : ContDiffAt 𝕂 n (uncurry f) (u, r)) (hn : n ≠ 0)
    (hr : deriv (f u) r ≠ 0) (hg : ∀ᶠ p in 𝓝 (u, r), g p.1 (f p.1 p.2) = p.2) :
    deriv (fun u' ↦ g u' (f u r)) u = -deriv (fun u' ↦ f u' r) u / deriv (f u) r :=
  (hf.hasStrictDerivAt_left_of_local_left_inverse hn hr hg).hasDerivAt.deriv

end ContDiffAt

namespace ContDiffAt

variable {f g : ℝ → ℝ → ℝ} {u r : ℝ} {n : WithTop ℕ∞}

/-- The inverse `g` of a `C^n` family `f` of real functions, increasing in `r` at `(u, r)`, is
increasing in `R` at `(u, f u r)`: if `∂f/∂r (u, r) > 0` then `∂g/∂R (u, f u r) > 0`. -/
theorem deriv_right_pos_of_local_left_inverse (hf : ContDiffAt ℝ n (uncurry f) (u, r))
    (hn : n ≠ 0) (hr : 0 < deriv (f u) r) (hg : ∀ᶠ p in 𝓝 (u, r), g p.1 (f p.1 p.2) = p.2) :
    0 < deriv (g u) (f u r) := by
  rw [hf.deriv_right_of_local_left_inverse hn hr.ne' hg]
  exact inv_pos.2 hr

/-- The inverse `g` of a `C^n` family `f` of real functions, increasing in `r` and in `u` at
`(u, r)`, is decreasing in `u` at `(u, f u r)`: if `∂f/∂r (u, r) > 0` and `∂f/∂u (u, r) > 0`, then
`∂g/∂u (u, f u r) < 0`. -/
theorem deriv_left_neg_of_local_left_inverse (hf : ContDiffAt ℝ n (uncurry f) (u, r))
    (hn : n ≠ 0) (hr : 0 < deriv (f u) r) (hu : 0 < deriv (fun u' ↦ f u' r) u)
    (hg : ∀ᶠ p in 𝓝 (u, r), g p.1 (f p.1 p.2) = p.2) :
    deriv (fun u' ↦ g u' (f u r)) u < 0 := by
  rw [hf.deriv_left_of_local_left_inverse hn hr.ne' hg]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hu) hr

end ContDiffAt

/-- **Inverses of a family of injective functions are local left inverses.** Let `I` be a
neighbourhood of `r`, and let `f u'` be injective on `I` for all `u'` near `u`. Then
`Function.invFunOn (f u') I (f u' r') = r'` for all `(u', r')` near `(u, r)`. -/
theorem Function.eventually_invFunOn_apply_of_injOn {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [Nonempty β] {f : α → β → γ} {I : Set β} {u : α} {r : β}
    (hI : I ∈ 𝓝 r) (hf : ∀ᶠ u' in 𝓝 u, Set.InjOn (f u') I) :
    ∀ᶠ p in 𝓝 (u, r), invFunOn (f p.1) I (f p.1 p.2) = p.2 := by
  filter_upwards [prod_mem_nhds hf hI] with p hp
  exact hp.1.leftInvOn_invFunOn hp.2
