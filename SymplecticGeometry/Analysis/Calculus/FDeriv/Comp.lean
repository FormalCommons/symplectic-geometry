/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import SymplecticGeometry.Analysis.Calculus.FDeriv.Prod.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Derivatives of a composite

For `g : F → G` and `f : E → F`, both `C²`, Tau Ceti's second-order chain rule
`TauCeti.fderiv_fderiv_comp_apply` writes the second derivative of `g ∘ f` as
`D²g(f x)(Df v, Df w) + Dg(f x)(D²f(v, w))`. This file turns it into a bound on the operator
norm:

`‖D²(g ∘ f)(x)‖ ≤ ‖D²g(f x)‖ ‖Df(x)‖² + ‖Dg(f x)‖ ‖D²f(x)‖`

(`SymplecticGeometry.norm_fderiv_fderiv_comp_le`).

For a function `H : 𝕜 × 𝕜 → G` of two coordinates and `φ : E → 𝕜 × 𝕜`, the bounds are taken
component by component instead: if the first derivatives of `φ.1` and `φ.2` at `x` have norms
at most `a` and `b`, then `‖D(H ∘ φ)(x)‖ ≤ a ‖Hₛ‖ + b ‖Hₜ‖`
(`SymplecticGeometry.norm_fderiv_comp_le_of_norm_fderiv_fst_snd_le`), and if moreover their second
derivatives have norms at most `c` and `d`, then, over `ℝ` or `ℂ`,
`‖D²(H ∘ φ)(x)‖ ≤ c ‖Hₛ‖ + d ‖Hₜ‖ + a² ‖Hₛₛ‖ + 2 a b ‖Hₛₜ‖ + b² ‖Hₜₜ‖`
(`SymplecticGeometry.norm_fderiv_fderiv_comp_le_of_norm_fderiv_fst_snd_le`), where `Hₛ`, `Hₜ`,
`Hₛₛ`, `Hₛₜ`, `Hₜₜ` are the partial derivatives of `H` at `φ x`.

For `ℓ : F → (F →L G)` and `τ : E → F`, Mathlib's `HasFDerivAt.clm_comp` and
`HasFDerivAt.comp` give the derivative of `w ↦ ℓ (τ w) ∘L Dτ(w)`
(`SymplecticGeometry.hasFDerivAt_comp_clm_comp_fderiv`), which in the direction `v` is
`ℓ (τ x) ∘L D²τ(x) v + Dℓ(τ x) (Dτ(x) v) ∘L Dτ(x)`
(`SymplecticGeometry.fderiv_comp_clm_comp_fderiv_apply`); this is how a form read through a
change of coordinates `τ` is differentiated.

When `f : E → 𝕜` is scalar and `φ : 𝕜 → F` is a function of one variable, the derivative of
`φ ∘ f` is `(Df x).smulRight (φ'(f x))` (`SymplecticGeometry.fderiv_scalar_comp`), so its norm
is `‖φ'(f x)‖ ‖Df(x)‖` (`SymplecticGeometry.norm_fderiv_scalar_comp`); and the bound above, read
with Tau Ceti's `TauCeti.norm_fderiv_fderiv` and Mathlib's
`norm_iteratedFDeriv_eq_norm_iteratedDeriv`, becomes
`‖D²(φ ∘ f)(x)‖ ≤ ‖φ''(f x)‖ ‖Df(x)‖² + ‖φ'(f x)‖ ‖D²f(x)‖`
(`SymplecticGeometry.norm_fderiv_fderiv_scalar_comp_le`), the norm form of Tau Ceti's
`TauCeti.fderiv_fderiv_scalar_comp_apply`. Hence, if `‖φ'(f x)‖ ≤ a` and `‖φ''(f x)‖ ≤ b`,
the first and second derivatives of `φ ∘ f` have norm at most
`a ‖D²f(x)‖ + b ‖Df(x)‖² + a ‖Df(x)‖`
(`SymplecticGeometry.max_norm_fderiv_fderiv_norm_fderiv_scalar_comp_le`).

If `H : 𝕜 × 𝕜 → G` is constant on the graph of `T : 𝕜 → 𝕜` near `s`, differentiating
`x ↦ H (x, T x)` at `s` gives `Hₛ + T' • Hₜ = 0`
(`SymplecticGeometry.fderiv_add_deriv_smul_eq_zero_of_graph`); for `H : ℝ × ℝ → ℝ` and `T` `C²`,
Tau Ceti's `TauCeti.iteratedDeriv_two_comp` along the curve `x ↦ (x, T x)` gives
`Hₛₛ + 2 T' Hₛₜ + T'² Hₜₜ + Hₜ T'' = 0`
(`SymplecticGeometry.fderiv_fderiv_add_iteratedDeriv_mul_eq_zero_of_graph`).

If `g` is a left inverse of `h` near `x`, and `T` has the same value and derivative as
`h` at `x`, then `g ∘ T` has derivative the identity at `x`
(`SymplecticGeometry.fderiv_comp_eq_id_of_eventuallyEq_id`).

At a critical point `φ b` of `f`, Tau Ceti's `TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero`
writes the second derivative of `f ∘ φ` at `b` as `D²f(φ b)(Dφ v, Dφ w)`. When `Dφ(b)` is onto,
the kernel of `D²(f ∘ φ)(b)` is therefore the preimage under `Dφ(b)` of the kernel of
`D²f(φ b)` (`SymplecticGeometry.ker_fderiv_fderiv_comp_of_fderiv_eq_zero`); the proof follows
Tau Ceti's `TauCeti.ker_criticalHessian_comp`, which shows the same for the critical Hessian
along a submersion of manifolds. One order higher, differentiating the second-order chain rule
once more at `b` shows that, if moreover `Dφ(b) v` lies in the kernel of `D²f(φ b)`, then
`D³(f ∘ φ)(b)(v, v, v) = D³f(φ b)(Dφ v, Dφ v, Dφ v)`
(`SymplecticGeometry.fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero`): the remaining terms
contain `Df(φ b)`, or `D²f(φ b)` with `Dφ(b) v` in a slot, which vanishes by the symmetry of the
second derivative.
-/

public section

namespace SymplecticGeometry

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {x : E}

/-- **The second derivative of a composite.** For `g` `C²` at `f x` and `f` `C²` at `x`, the
second derivative of `g ∘ f` at `x` has norm at most
`‖D²g(f x)‖ ‖Df(x)‖² + ‖Dg(f x)‖ ‖D²f(x)‖`. -/
theorem norm_fderiv_fderiv_comp_le {g : F → G} {f : E → F} (hg : ContDiffAt 𝕜 2 g (f x))
    (hf : ContDiffAt 𝕜 2 f x) :
    ‖fderiv 𝕜 (fderiv 𝕜 (g ∘ f)) x‖ ≤
      ‖fderiv 𝕜 (fderiv 𝕜 g) (f x)‖ * ‖fderiv 𝕜 f x‖ ^ 2 +
        ‖fderiv 𝕜 g (f x)‖ * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  rw [TauCeti.fderiv_fderiv_comp_apply hg hf]
  refine (norm_add_le _ _).trans ?_
  have h1 := (fderiv 𝕜 f x).le_opNorm v
  have h2 := (fderiv 𝕜 f x).le_opNorm w
  have h3 := (fderiv 𝕜 (fderiv 𝕜 g) (f x)).le_opNorm₂ (fderiv 𝕜 f x v) (fderiv 𝕜 f x w)
  have h4 := (fderiv 𝕜 g (f x)).le_opNorm (fderiv 𝕜 (fderiv 𝕜 f) x v w)
  have h5 := (fderiv 𝕜 (fderiv 𝕜 f) x).le_opNorm₂ v w
  calc _ ≤ ‖fderiv 𝕜 (fderiv 𝕜 g) (f x)‖ * ‖fderiv 𝕜 f x v‖ * ‖fderiv 𝕜 f x w‖ +
        ‖fderiv 𝕜 g (f x)‖ * ‖fderiv 𝕜 (fderiv 𝕜 f) x v w‖ := add_le_add h3 h4
    _ ≤ ‖fderiv 𝕜 (fderiv 𝕜 g) (f x)‖ * (‖fderiv 𝕜 f x‖ * ‖v‖) * (‖fderiv 𝕜 f x‖ * ‖w‖) +
        ‖fderiv 𝕜 g (f x)‖ * (‖fderiv 𝕜 (fderiv 𝕜 f) x‖ * ‖v‖ * ‖w‖) := by gcongr
    _ = _ := by ring

/-- **The derivative of a function of two coordinates.** Let `φ : E → 𝕜 × 𝕜` be differentiable
at `x`, and `H : 𝕜 × 𝕜 → G` differentiable at `φ x`, with partial derivatives
`Hₛ = DH(φ x)(1, 0)` and `Hₜ = DH(φ x)(0, 1)`. If the derivatives at `x` of the two components
of `φ` have norms at most `a` and `b`, then the derivative of `H ∘ φ` at `x` has norm at most
`a ‖Hₛ‖ + b ‖Hₜ‖`. -/
theorem norm_fderiv_comp_le_of_norm_fderiv_fst_snd_le {H : 𝕜 × 𝕜 → G} {φ : E → 𝕜 × 𝕜}
    {a b : ℝ} (hH : DifferentiableAt 𝕜 H (φ x)) (hφ : DifferentiableAt 𝕜 φ x)
    (ha : ‖fderiv 𝕜 (fun y ↦ (φ y).1) x‖ ≤ a) (hb : ‖fderiv 𝕜 (fun y ↦ (φ y).2) x‖ ≤ b) :
    ‖fderiv 𝕜 (H ∘ φ) x‖ ≤ a * ‖fderiv 𝕜 H (φ x) (1, 0)‖ + b * ‖fderiv 𝕜 H (φ x) (0, 1)‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 := (fderiv 𝕜 (fun y ↦ (φ y).1) x).le_of_opNorm_le ha v
  have h2 := (fderiv 𝕜 (fun y ↦ (φ y).2) x).le_of_opNorm_le hb v
  rw [fderiv.fst hφ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] at h1
  rw [fderiv.snd hφ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h2
  rw [fderiv_comp x hH hφ, ContinuousLinearMap.comp_apply, ← Prod.mk.eta (p := fderiv 𝕜 φ x v),
    ContinuousLinearMap.apply_mk_eq_smul_add_smul]
  refine (norm_add_le_of_le (norm_smul_le _ _) (norm_smul_le _ _)).trans ?_
  calc _ ≤ a * ‖v‖ * ‖fderiv 𝕜 H (φ x) (1, 0)‖ + b * ‖v‖ * ‖fderiv 𝕜 H (φ x) (0, 1)‖ := by
        gcongr
    _ = _ := by ring

/-- **The second derivative of a function of two coordinates.** Over `ℝ` or `ℂ`, let
`φ : E → 𝕜 × 𝕜` be `C²` at `x`, and `H : 𝕜 × 𝕜 → G` be `C²` at `φ x`, with first partial
derivatives `Hₛ`, `Hₜ` and second partial derivatives `Hₛₛ`, `Hₛₜ`, `Hₜₜ` there. If the first
derivatives at `x` of the two components of `φ` have norms at most `a` and `b`, and their second
derivatives norms at most `c` and `d`, then the second derivative of `H ∘ φ` at `x` has norm at
most `c ‖Hₛ‖ + d ‖Hₜ‖ + a² ‖Hₛₛ‖ + 2 a b ‖Hₛₜ‖ + b² ‖Hₜₜ‖`. -/
theorem norm_fderiv_fderiv_comp_le_of_norm_fderiv_fst_snd_le [IsRCLikeNormedField 𝕜]
    {H : 𝕜 × 𝕜 → G} {φ : E → 𝕜 × 𝕜} {a b c d : ℝ} (hH : ContDiffAt 𝕜 2 H (φ x))
    (hφ : ContDiffAt 𝕜 2 φ x) (ha : ‖fderiv 𝕜 (fun y ↦ (φ y).1) x‖ ≤ a)
    (hb : ‖fderiv 𝕜 (fun y ↦ (φ y).2) x‖ ≤ b)
    (hc : ‖fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).1)) x‖ ≤ c)
    (hd : ‖fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).2)) x‖ ≤ d) :
    ‖fderiv 𝕜 (fderiv 𝕜 (H ∘ φ)) x‖ ≤
      c * ‖fderiv 𝕜 H (φ x) (1, 0)‖ + d * ‖fderiv 𝕜 H (φ x) (0, 1)‖ +
        (a ^ 2 * ‖fderiv 𝕜 (fderiv 𝕜 H) (φ x) (1, 0) (1, 0)‖ +
          2 * a * b * ‖fderiv 𝕜 (fderiv 𝕜 H) (φ x) (1, 0) (0, 1)‖ +
          b ^ 2 * ‖fderiv 𝕜 (fderiv 𝕜 H) (φ x) (0, 1) (0, 1)‖) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hc0 : 0 ≤ c := (norm_nonneg (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).1)) x)).trans hc
  have hd0 : 0 ≤ d := (norm_nonneg (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).2)) x)).trans hd
  have hd1 := hφ.differentiableAt (by norm_num)
  have hsymm := hH.isSymmSndFDerivAt (by simp)
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  -- The first and second derivatives of `φ` are the pairs of those of its components.
  have e1 (u : E) : fderiv 𝕜 φ x u =
      (fderiv 𝕜 (fun y ↦ (φ y).1) x u, fderiv 𝕜 (fun y ↦ (φ y).2) x u) := by
    rw [fderiv.fst hd1, fderiv.snd hd1, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have e2 : fderiv 𝕜 (fderiv 𝕜 φ) x v w =
      (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).1)) x v w,
        fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).2)) x v w) :=
    fderiv_fderiv_prodMk_apply hφ.fst hφ.snd v w
  set B := fderiv 𝕜 (fderiv 𝕜 H) (φ x)
  set L := fderiv 𝕜 H (φ x)
  rw [TauCeti.fderiv_fderiv_comp_apply hH hφ, e1, e1, e2, B.apply_mk_eq_smul_add_smul,
    add_apply, smul_apply,
    smul_apply, (B (1, 0)).apply_mk_eq_smul_add_smul,
    (B (0, 1)).apply_mk_eq_smul_add_smul, L.apply_mk_eq_smul_add_smul, hsymm (0, 1) (1, 0)]
  have h1 (u : E) := (fderiv 𝕜 (fun y ↦ (φ y).1) x).le_of_opNorm_le ha u
  have h2 (u : E) := (fderiv 𝕜 (fun y ↦ (φ y).2) x).le_of_opNorm_le hb u
  have h3 := (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).1)) x).le_of_opNorm₂_le_of_le hc
    (le_refl ‖v‖) (le_refl ‖w‖)
  have h4 := (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).2)) x).le_of_opNorm₂_le_of_le hd
    (le_refl ‖v‖) (le_refl ‖w‖)
  have hs (r : 𝕜) (u : G) {R : ℝ} (h : ‖r‖ ≤ R) : ‖r • u‖ ≤ R * ‖u‖ :=
    (norm_smul_le r u).trans (by gcongr)
  have hrow (r : 𝕜) {R : ℝ} (hr : ‖r‖ ≤ R) (P Q : G) :
      ‖r • (fderiv 𝕜 (fun y ↦ (φ y).1) x w • P + fderiv 𝕜 (fun y ↦ (φ y).2) x w • Q)‖ ≤
        R * (a * ‖w‖ * ‖P‖ + b * ‖w‖ * ‖Q‖) :=
    (hs _ _ hr).trans (mul_le_mul_of_nonneg_left
      (norm_add_le_of_le (hs _ _ (h1 w)) (hs _ _ (h2 w))) ((norm_nonneg r).trans hr))
  refine (norm_add_le_of_le (norm_add_le_of_le (hrow _ (h1 v) _ _) (hrow _ (h2 v) _ _))
    (norm_add_le_of_le (hs _ _ h3) (hs _ _ h4))).trans (le_of_eq ?_)
  ring

/-- **The derivative of `w ↦ ℓ (τ w) ∘L Dτ(w)`.** For `ℓ : F → (F →L G)` differentiable at
`τ x`, and `τ` and its derivative differentiable at `x`, the map `w ↦ ℓ (τ w) ∘L Dτ(w)` has at `x`
the derivative `v ↦ ℓ (τ x) ∘L D²τ(x) v + Dℓ(τ x) (Dτ(x) v) ∘L Dτ(x)`, written with
`ContinuousLinearMap.compL` as in Mathlib's `HasFDerivAt.clm_comp`. -/
theorem hasFDerivAt_comp_clm_comp_fderiv {ℓ : F → F →L[𝕜] G} {τ : E → F}
    (hℓ : DifferentiableAt 𝕜 ℓ (τ x))
    (hτ : DifferentiableAt 𝕜 τ x) (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x) :
    HasFDerivAt (fun w ↦ ℓ (τ w) ∘L fderiv 𝕜 τ w)
      ((ContinuousLinearMap.compL 𝕜 E F G (ℓ (τ x))).comp (fderiv 𝕜 (fderiv 𝕜 τ) x) +
        ((ContinuousLinearMap.compL 𝕜 E F G).flip (fderiv 𝕜 τ x)).comp
          ((fderiv 𝕜 ℓ (τ x)).comp (fderiv 𝕜 τ x))) x :=
  (hℓ.hasFDerivAt.comp x hτ.hasFDerivAt).clm_comp (c := fun w ↦ ℓ (τ w)) hτ'.hasFDerivAt

/-- **The derivative of `w ↦ ℓ (τ w) ∘L Dτ(w)`, applied.** For `ℓ : F → (F →L G)`
differentiable at `τ x`, and `τ` and its derivative differentiable at `x`, the derivative at `x`
of `w ↦ ℓ (τ w) ∘L Dτ(w)` in the direction `v` is
`ℓ (τ x) ∘L D²τ(x) v + Dℓ(τ x) (Dτ(x) v) ∘L Dτ(x)`. -/
theorem fderiv_comp_clm_comp_fderiv_apply {ℓ : F → F →L[𝕜] G} {τ : E → F}
    (hℓ : DifferentiableAt 𝕜 ℓ (τ x))
    (hτ : DifferentiableAt 𝕜 τ x) (hτ' : DifferentiableAt 𝕜 (fderiv 𝕜 τ) x) (v : E) :
    fderiv 𝕜 (fun w ↦ ℓ (τ w) ∘L fderiv 𝕜 τ w) x v =
      ℓ (τ x) ∘L fderiv 𝕜 (fderiv 𝕜 τ) x v +
        fderiv 𝕜 ℓ (τ x) (fderiv 𝕜 τ x v) ∘L fderiv 𝕜 τ x := by
  rw [(hasFDerivAt_comp_clm_comp_fderiv hℓ hτ hτ').fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]

variable {f : E → 𝕜} {φ : 𝕜 → F}

/-- The derivative of `φ ∘ f`, for `φ` of one variable differentiable at `f x` and `f : E → 𝕜`
differentiable at `x`, is `Df(x)` scaled by `φ'(f x)`. -/
theorem fderiv_scalar_comp (hφ : DifferentiableAt 𝕜 φ (f x)) (hf : DifferentiableAt 𝕜 f x) :
    fderiv 𝕜 (φ ∘ f) x = (fderiv 𝕜 f x).smulRight (deriv φ (f x)) := by
  rw [fderiv_comp x hφ hf, ← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_comp]

/-- The derivative of `φ ∘ f`, for `φ` of one variable differentiable at `f x` and `f : E → 𝕜`
differentiable at `x`, has norm `‖φ'(f x)‖ ‖Df(x)‖`. -/
theorem norm_fderiv_scalar_comp (hφ : DifferentiableAt 𝕜 φ (f x))
    (hf : DifferentiableAt 𝕜 f x) :
    ‖fderiv 𝕜 (φ ∘ f) x‖ = ‖deriv φ (f x)‖ * ‖fderiv 𝕜 f x‖ := by
  rw [fderiv_scalar_comp hφ hf, ContinuousLinearMap.norm_smulRight_apply, mul_comm]

/-- **The second derivative of a composite with a function of one variable.** For `φ` of one
variable `C²` at `f x` and `f : E → 𝕜` `C²` at `x`, the second derivative of `φ ∘ f` at `x` has
norm at most `‖φ''(f x)‖ ‖Df(x)‖² + ‖φ'(f x)‖ ‖D²f(x)‖`. -/
theorem norm_fderiv_fderiv_scalar_comp_le (hφ : ContDiffAt 𝕜 2 φ (f x))
    (hf : ContDiffAt 𝕜 2 f x) :
    ‖fderiv 𝕜 (fderiv 𝕜 (φ ∘ f)) x‖ ≤
      ‖iteratedDeriv 2 φ (f x)‖ * ‖fderiv 𝕜 f x‖ ^ 2 +
        ‖deriv φ (f x)‖ * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← TauCeti.norm_fderiv_fderiv,
    norm_deriv_eq_norm_fderiv]
  exact norm_fderiv_fderiv_comp_le hφ hf

/-- **The first two derivatives of a composite with a function of one variable, together.** Let
`φ` of one variable be `C²` at `f x` and `f : E → 𝕜` be `C²` at `x`. If `‖φ'(f x)‖ ≤ a` and
`‖φ''(f x)‖ ≤ b`, then the first and second derivatives of `φ ∘ f` at `x` both have norm at
most `a ‖D²f(x)‖ + b ‖Df(x)‖² + a ‖Df(x)‖`. -/
theorem max_norm_fderiv_fderiv_norm_fderiv_scalar_comp_le (hφ : ContDiffAt 𝕜 2 φ (f x))
    (hf : ContDiffAt 𝕜 2 f x) {a b : ℝ} (h₁ : ‖deriv φ (f x)‖ ≤ a)
    (h₂ : ‖iteratedDeriv 2 φ (f x)‖ ≤ b) :
    max ‖fderiv 𝕜 (fderiv 𝕜 (φ ∘ f)) x‖ ‖fderiv 𝕜 (φ ∘ f) x‖ ≤
      a * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ + b * ‖fderiv 𝕜 f x‖ ^ 2 + a * ‖fderiv 𝕜 f x‖ := by
  have ha : 0 ≤ a := (norm_nonneg _).trans h₁
  have hb : 0 ≤ b := (norm_nonneg _).trans h₂
  have hD := norm_fderiv_scalar_comp (hφ.differentiableAt (by norm_num))
    (hf.differentiableAt (by norm_num))
  have hD2 := norm_fderiv_fderiv_scalar_comp_le hφ hf
  have h1 : ‖deriv φ (f x)‖ * ‖fderiv 𝕜 f x‖ ≤ a * ‖fderiv 𝕜 f x‖ := by gcongr
  have h2 : ‖deriv φ (f x)‖ * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ ≤ a * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ := by
    gcongr
  have h3 : ‖iteratedDeriv 2 φ (f x)‖ * ‖fderiv 𝕜 f x‖ ^ 2 ≤ b * ‖fderiv 𝕜 f x‖ ^ 2 := by
    gcongr
  have h4 : 0 ≤ b * ‖fderiv 𝕜 f x‖ ^ 2 := by positivity
  have h5 : 0 ≤ a * ‖fderiv 𝕜 f x‖ := by positivity
  have h6 : 0 ≤ a * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ := by positivity
  exact max_le (by linarith) (by linarith)

/-- Let `g : F → E` be a left inverse of `h : E → F` near `x`, differentiable at `h x`, and let
`T : E → F` have the same value and the same derivative as `h` at `x`, with `h` and `T`
differentiable at `x`. Then `g ∘ T` has derivative the identity at `x`. -/
theorem fderiv_comp_eq_id_of_eventuallyEq_id {g : F → E} {h T : E → F}
    (hg : DifferentiableAt 𝕜 g (h x)) (hh : DifferentiableAt 𝕜 h x)
    (hT : DifferentiableAt 𝕜 T x) (hTx : T x = h x) (hT' : fderiv 𝕜 T x = fderiv 𝕜 h x)
    (hgh : g ∘ h =ᶠ[nhds x] id) : fderiv 𝕜 (g ∘ T) x = ContinuousLinearMap.id 𝕜 E := by
  rw [fderiv_comp x (hTx ▸ hg) hT, hT', hTx, ← fderiv_comp x hg hh, hgh.fderiv_eq, fderiv_id]

/-- **The kernel of the Hessian after a change of coordinates.** Let `f` be `C²` at `φ b` with
`Df(φ b) = 0`, and let `φ` be `C²` at `b` with `Dφ(b)` onto. Then a vector `v` lies in the kernel
of the second derivative of `f ∘ φ` at `b` exactly when `Dφ(b) v` lies in the kernel of the second
derivative of `f` at `φ b`. -/
theorem ker_fderiv_fderiv_comp_of_fderiv_eq_zero {f : E → G} {φ : F → E} {b : F}
    (hf : ContDiffAt 𝕜 2 f (φ b)) (hφ : ContDiffAt 𝕜 2 φ b) (hc : fderiv 𝕜 f (φ b) = 0)
    (hsurj : Function.Surjective (fderiv 𝕜 φ b)) :
    (fderiv 𝕜 (fderiv 𝕜 (f ∘ φ)) b).ker =
      (fderiv 𝕜 (fderiv 𝕜 f) (φ b)).ker.comap (fderiv 𝕜 φ b).toLinearMap := by
  ext v
  simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hv ↦ ContinuousLinearMap.ext fun e ↦ ?_, fun hv ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hsurj e
    have := congr($hv w)
    rwa [TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero hf hφ hc] at this
  · rw [TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero hf hφ hc, hv,
      zero_apply, zero_apply]

open Topology in
/-- **The third derivative of a composite at a critical point, along a Hessian-kernel vector.**
Let `f` be `C^{minSmoothness 𝕜 3}` at `φ b` (so `C³` over `ℝ` or `ℂ`) with `Df(φ b) = 0`, let `φ`
be `C³` at `b`, and let `v` be such that `Dφ(b) v` lies in the kernel of `D²f(φ b)`. Then
`D³(f ∘ φ)(b)(v, v, v) = D³f(φ b)(Dφ(b) v, Dφ(b) v, Dφ(b) v)`: the other terms of the third-order
chain rule contain `Df(φ b)` or `D²f(φ b)` with `Dφ(b) v` in one of its slots. -/
theorem fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero {n : WithTop ℕ∞} {f : E → G}
    {φ : F → E} {b : F} (hf : ContDiffAt 𝕜 n f (φ b)) (hn : minSmoothness 𝕜 3 ≤ n)
    (hφ : ContDiffAt 𝕜 3 φ b) (hc : fderiv 𝕜 f (φ b) = 0) {v : F}
    (hv : fderiv 𝕜 (fderiv 𝕜 f) (φ b) (fderiv 𝕜 φ b v) = 0) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 (f ∘ φ))) b v v v =
      fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) (φ b) (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b v)
        (fderiv 𝕜 φ b v) := by
  have hf3 : ContDiffAt 𝕜 3 f (φ b) := hf.of_le (le_minSmoothness.trans hn)
  have hsymm := hf.isSymmSndFDerivAt ((minSmoothness_monotone (by norm_num)).trans hn)
  -- Derivatives at `b` of the four factors of the second-order chain rule.
  have hφ0 : HasFDerivAt φ (fderiv 𝕜 φ b) b := (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hA : HasFDerivAt (fun y ↦ fderiv 𝕜 f (φ y))
      ((fderiv 𝕜 (fderiv 𝕜 f) (φ b)).comp (fderiv 𝕜 φ b)) b :=
    (hf3.hasFDerivAt_fderiv (by norm_num)).comp b hφ0
  have hQ : HasFDerivAt (fun y ↦ fderiv 𝕜 (fderiv 𝕜 f) (φ y))
      ((fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) (φ b)).comp (fderiv 𝕜 φ b)) b :=
    ((hf3.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).comp b hφ0
  have hB := hφ.hasFDerivAt_fderiv_apply (by norm_num) v
  have hC := ((hφ.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv_apply le_rfl v).clm_apply
    (hasFDerivAt_const v b)
  -- Near `b`, the second derivative of `f ∘ φ` along `v` is given by the chain rule.
  have hev : (fun y ↦ fderiv 𝕜 (fderiv 𝕜 f) (φ y) (fderiv 𝕜 φ y v) (fderiv 𝕜 φ y v) +
      fderiv 𝕜 f (φ y) (fderiv 𝕜 (fderiv 𝕜 φ) y v v)) =ᶠ[𝓝 b]
      fun y ↦ fderiv 𝕜 (fderiv 𝕜 (f ∘ φ)) y v v := by
    filter_upwards [hφ0.continuousAt.eventually (hf3.eventually (by simp)),
      hφ.eventually (by simp)] with y hfy hφy
    exact (TauCeti.fderiv_fderiv_comp_apply (hfy.of_le (by norm_num))
      (hφy.of_le (by norm_num)) v v).symm
  have hD := (((hQ.clm_apply hB).clm_apply hB).add (hA.clm_apply hC)).congr_of_eventuallyEq
    hev.symm
  have hH : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 (f ∘ φ))) b :=
    (((hf3.comp b hφ).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hH, hD.fderiv]
  simp [hc, hv, hsymm.eq _ (fderiv 𝕜 φ b v)]

open Filter Topology in
/-- **Implicit differentiation along a graph, first order.** If `H : 𝕜 × 𝕜 → G` is
differentiable at `q`, `T : 𝕜 → 𝕜` is differentiable at `q.1` with `T q.1 = q.2`, and `H` is
constant on the graph of `T` near `q.1`, then `Hₛ + T' • Hₜ = 0`, where `Hₛ`, `Hₜ` are the
partial derivatives of `H` at `q` and `T'` is the derivative of `T` at `q.1`. -/
theorem fderiv_add_deriv_smul_eq_zero_of_graph {H : 𝕜 × 𝕜 → G} {T : 𝕜 → 𝕜} {q : 𝕜 × 𝕜}
    (hH : DifferentiableAt 𝕜 H q) (hT : DifferentiableAt 𝕜 T q.1) (hTq : T q.1 = q.2)
    (hlev : ∀ᶠ x in 𝓝 q.1, H (x, T x) = H q) :
    fderiv 𝕜 H q (1, 0) + deriv T q.1 • fderiv 𝕜 H q (0, 1) = 0 := by
  have hφs : (q.1, T q.1) = q := by rw [hTq]
  have hH' : HasFDerivAt H (fderiv 𝕜 H q) (q.1, T q.1) := hφs ▸ hH.hasFDerivAt
  have h := (hH'.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk hT.hasDerivAt)).deriv
  have hlev' : (H ∘ fun x ↦ (id x, T x)) =ᶠ[𝓝 q.1] fun _ ↦ H q := hlev
  rw [hlev'.deriv_eq, deriv_const, ContinuousLinearMap.apply_mk_eq_smul_add_smul, one_smul] at h
  exact h.symm

open Filter Topology in
/-- **Implicit differentiation along a graph, second order.** Let `H : ℝ × ℝ → ℝ` be `C²` at
`q` and `T : ℝ → ℝ` be `C²` at `q.1`, with `T q.1 = q.2`, and let `H` be constant on the graph
of `T` near `q.1`. Then, with `Hₜ`, `Hₛₛ`, `Hₛₜ`, `Hₜₜ` the partial derivatives of `H` at `q`
and `T'`, `T''` the derivatives of `T` at `q.1`, `Hₛₛ + 2 T' Hₛₜ + T'² Hₜₜ + Hₜ T'' = 0`. -/
theorem fderiv_fderiv_add_iteratedDeriv_mul_eq_zero_of_graph {H : ℝ × ℝ → ℝ} {T : ℝ → ℝ}
    {q : ℝ × ℝ} (hH : ContDiffAt ℝ 2 H q) (hT : ContDiffAt ℝ 2 T q.1) (hTq : T q.1 = q.2)
    (hlev : ∀ᶠ x in 𝓝 q.1, H (x, T x) = H q) :
    fderiv ℝ (fderiv ℝ H) q (1, 0) (1, 0) +
        2 * deriv T q.1 * fderiv ℝ (fderiv ℝ H) q (1, 0) (0, 1) +
        deriv T q.1 ^ 2 * fderiv ℝ (fderiv ℝ H) q (0, 1) (0, 1) +
        fderiv ℝ H q (0, 1) * iteratedDeriv 2 T q.1 = 0 := by
  set s := q.1
  set γ : ℝ → ℝ × ℝ := fun x ↦ (x, T x)
  have hγs : γ s = q := by simp [γ, s, hTq]
  have hγ : ContDiffAt ℝ 2 γ s := contDiffAt_id.prodMk hT
  -- `γ' = (1, T')` near `s`, so `γ''(s) = (0, T''(s))`.
  have hdγ : deriv γ =ᶠ[𝓝 s] fun x ↦ ((1 : ℝ), deriv T x) := by
    filter_upwards [hT.eventually (by simp)] with x hx
    exact ((hasDerivAt_id x).prodMk ((hx.differentiableAt two_ne_zero).hasDerivAt)).deriv
  have hTT : HasDerivAt (deriv T) (iteratedDeriv 2 T s) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hT.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd2γ : iteratedDeriv 2 γ s = ((0 : ℝ), iteratedDeriv 2 T s) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdγ.deriv_eq]
    exact ((hasDerivAt_const s (1 : ℝ)).prodMk hTT).deriv
  have h := TauCeti.iteratedDeriv_two_comp (hγs ▸ hH) hγ
  have hlev' : H ∘ γ =ᶠ[𝓝 s] fun _ ↦ H q := hlev
  rw [hlev'.iteratedDeriv_eq 2, iteratedDeriv_const, hγs,
    show deriv γ s = (1, deriv T s) from hdγ.self_of_nhds, hd2γ] at h
  have hsymm := hH.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
  rw [(fderiv ℝ (fderiv ℝ H) q).apply_mk_eq_smul_add_smul 1 (deriv T s),
    (fderiv ℝ H q).apply_mk_eq_smul_add_smul 0 (iteratedDeriv 2 T s)] at h
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, add_apply, smul_apply, one_smul,
    smul_eq_mul] at h
  rw [(fderiv ℝ (fderiv ℝ H) q (1, 0)).apply_mk_eq_smul_add_smul 1 (deriv T s),
    (fderiv ℝ (fderiv ℝ H) q (0, 1)).apply_mk_eq_smul_add_smul 1 (deriv T s)] at h
  simp only [smul_eq_mul] at h
  linear_combination -h - deriv T s * hsymm

end SymplecticGeometry

end
