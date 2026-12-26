/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import SymplecticGeometry.Analysis.Calculus.ContDiff.Lipschitz
import SymplecticGeometry.Analysis.Calculus.FDeriv.Prod.Basic
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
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

Two composites `T ∘ G₁` and `T ∘ G₀` with the same outer map are compared the same way: writing
`DT(G₁ x) DG₁ - DT(G₀ x) DG₀` and the difference of the two second-order chain rules as sums in
which one factor changes at a time bounds the differences of their first and second derivatives
at `x` by the differences of `DT`, `D²T` between `G₁ x` and `G₀ x` and of the derivatives of `G₁`
and `G₀` (`SymplecticGeometry.norm_fderiv_comp_sub_fderiv_comp_le`,
`SymplecticGeometry.norm_fderiv_fderiv_comp_sub_fderiv_fderiv_comp_le`). Over `ℝ` or `ℂ`, when
`T` is `C³` at every point of a compact set `K` containing `G₀ x` and `G₁ x`, the map `T` and its
first two derivatives are bounded and Lipschitz on `K`
(`IsCompact.exists_lipschitzOnWith_of_contDiffAt`), and this gives a constant `C`, depending only
on `T`, `K` and a bound `B` on `DG₀`, `DG₁` and `D²G₁` at `x`, for which the differences of the
two composites at `x` and of their first two derivatives have norms with sum at most
`C (‖G₁ x - G₀ x‖ + ‖DG₁(x) - DG₀(x)‖ + ‖D²G₁(x) - D²G₀(x)‖)`
(`SymplecticGeometry.exists_norm_comp_sub_comp_add_le`). The case where `G₀ = A` is continuous
linear into a product `F' × H'` and `G₁ = A + (0, v)` moves it in the second factor needs only
bounds on `v`: the sum is then at most `C (‖v x‖ + ‖Dv(x)‖ + ‖D²v(x)‖)` once
`‖Dv(x)‖, ‖D²v(x)‖ ≤ 1` (`SymplecticGeometry.exists_norm_comp_add_inr_sub_comp_add_le`).

For a function `H : 𝕜 × 𝕜 → G` of two coordinates and `φ : E → 𝕜 × 𝕜`, the bounds are taken
component by component instead: if the first derivatives of `φ.1` and `φ.2` at `x` have norms
at most `a` and `b`, then `‖D(H ∘ φ)(x)‖ ≤ a ‖Hₛ‖ + b ‖Hₜ‖`
(`SymplecticGeometry.norm_fderiv_comp_le_of_norm_fderiv_fst_snd_le`). The second derivative of
`H ∘ φ` is written out in the partial derivatives of `H` and the first and second derivatives of
`φ.1` and `φ.2` (`SymplecticGeometry.fderiv_fderiv_comp_apply_fst_snd`), from the second-order
chain rule and the symmetry of `D²H`, through
`ContinuousLinearMap.apply_mk_apply_mk_eq_smul_add_smul_add_smul`. If the first
derivatives of `φ.1` and `φ.2` have norms at most `a` and `b` and their second derivatives norms
at most `c` and `d`, then, over `ℝ` or `ℂ`,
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

If `g` is a left inverse of `h` near `x`, and `T` has the same value and derivative as
`h` at `x`, then `g ∘ T` has derivative the identity at `x`
(`SymplecticGeometry.fderiv_comp_eq_id_of_eventuallyEq_id`).

At a critical point `φ b` of `f`, Tau Ceti's `TauCeti.fderiv_fderiv_comp_apply_of_fderiv_eq_zero`
writes the second derivative of `f ∘ φ` at `b` as `D²f(φ b)(Dφ v, Dφ w)`. When `Dφ(b)` is onto,
the kernel of `D²(f ∘ φ)(b)` is therefore the preimage under `Dφ(b)` of the kernel of
`D²f(φ b)` (`SymplecticGeometry.ker_fderiv_fderiv_comp_of_fderiv_eq_zero`); the proof follows
Tau Ceti's `TauCeti.ker_criticalHessian_comp`, which shows the same for the critical Hessian
along a submersion of manifolds.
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

/-- **The derivatives of two composites with the same outer map.** For `T` differentiable at
`G₀ x` and `G₁ x`, and `G₀`, `G₁` differentiable at `x`, the derivatives of `T ∘ G₁` and
`T ∘ G₀` at `x` differ in norm by at most
`‖DT(G₁ x) - DT(G₀ x)‖ ‖DG₁(x)‖ + ‖DT(G₀ x)‖ ‖DG₁(x) - DG₀(x)‖`. -/
theorem norm_fderiv_comp_sub_fderiv_comp_le {T : F → G} {G₀ G₁ : E → F}
    (hT₀ : DifferentiableAt 𝕜 T (G₀ x)) (hT₁ : DifferentiableAt 𝕜 T (G₁ x))
    (h₀ : DifferentiableAt 𝕜 G₀ x) (h₁ : DifferentiableAt 𝕜 G₁ x) :
    ‖fderiv 𝕜 (T ∘ G₁) x - fderiv 𝕜 (T ∘ G₀) x‖ ≤
      ‖fderiv 𝕜 T (G₁ x) - fderiv 𝕜 T (G₀ x)‖ * ‖fderiv 𝕜 G₁ x‖ +
        ‖fderiv 𝕜 T (G₀ x)‖ * ‖fderiv 𝕜 G₁ x - fderiv 𝕜 G₀ x‖ := by
  rw [fderiv_comp x hT₁ h₁, fderiv_comp x hT₀ h₀, ← sub_add_sub_cancel _
    (fderiv 𝕜 T (G₀ x) ∘L fderiv 𝕜 G₁ x), ← ContinuousLinearMap.sub_comp,
    ← ContinuousLinearMap.comp_sub]
  exact norm_add_le_of_le (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _)

/-- **The second derivatives of two composites with the same outer map.** For `T` `C²` at `G₀ x`
and `G₁ x`, and `G₀`, `G₁` `C²` at `x`, the second derivatives of `T ∘ G₁` and `T ∘ G₀` at `x`
differ in norm by at most
`‖D²T(G₁ x) - D²T(G₀ x)‖ ‖DG₁‖² + ‖D²T(G₀ x)‖ (‖DG₁‖ + ‖DG₀‖) ‖DG₁ - DG₀‖ +
‖DT(G₁ x) - DT(G₀ x)‖ ‖D²G₁‖ + ‖DT(G₀ x)‖ ‖D²G₁ - D²G₀‖`, the derivatives of `G₀` and `G₁`
being taken at `x`. -/
theorem norm_fderiv_fderiv_comp_sub_fderiv_fderiv_comp_le {T : F → G} {G₀ G₁ : E → F}
    (hT₀ : ContDiffAt 𝕜 2 T (G₀ x)) (hT₁ : ContDiffAt 𝕜 2 T (G₁ x))
    (h₀ : ContDiffAt 𝕜 2 G₀ x) (h₁ : ContDiffAt 𝕜 2 G₁ x) :
    ‖fderiv 𝕜 (fderiv 𝕜 (T ∘ G₁)) x - fderiv 𝕜 (fderiv 𝕜 (T ∘ G₀)) x‖ ≤
      ‖fderiv 𝕜 (fderiv 𝕜 T) (G₁ x) - fderiv 𝕜 (fderiv 𝕜 T) (G₀ x)‖ * ‖fderiv 𝕜 G₁ x‖ ^ 2 +
        ‖fderiv 𝕜 (fderiv 𝕜 T) (G₀ x)‖ * (‖fderiv 𝕜 G₁ x‖ + ‖fderiv 𝕜 G₀ x‖) *
          ‖fderiv 𝕜 G₁ x - fderiv 𝕜 G₀ x‖ +
        ‖fderiv 𝕜 T (G₁ x) - fderiv 𝕜 T (G₀ x)‖ * ‖fderiv 𝕜 (fderiv 𝕜 G₁) x‖ +
        ‖fderiv 𝕜 T (G₀ x)‖ * ‖fderiv 𝕜 (fderiv 𝕜 G₁) x - fderiv 𝕜 (fderiv 𝕜 G₀) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  rw [sub_apply, sub_apply, TauCeti.fderiv_fderiv_comp_apply hT₁ h₁,
    TauCeti.fderiv_fderiv_comp_apply hT₀ h₀]
  set A₁ := fderiv 𝕜 (fderiv 𝕜 T) (G₁ x)
  set A₀ := fderiv 𝕜 (fderiv 𝕜 T) (G₀ x)
  set L₁ := fderiv 𝕜 T (G₁ x)
  set L₀ := fderiv 𝕜 T (G₀ x)
  set D₁ := fderiv 𝕜 G₁ x
  set D₀ := fderiv 𝕜 G₀ x
  set S₁ := fderiv 𝕜 (fderiv 𝕜 G₁) x
  set S₀ := fderiv 𝕜 (fderiv 𝕜 G₀) x
  -- Change one factor at a time.
  have key : A₁ (D₁ v) (D₁ w) + L₁ (S₁ v w) - (A₀ (D₀ v) (D₀ w) + L₀ (S₀ v w)) =
      (A₁ - A₀) (D₁ v) (D₁ w) + A₀ ((D₁ - D₀) v) (D₁ w) + A₀ (D₀ v) ((D₁ - D₀) w) +
        (L₁ - L₀) (S₁ v w) + L₀ ((S₁ - S₀) v w) := by
    simp only [sub_apply, map_sub]
    abel
  rw [key]
  have e1 := (A₁ - A₀).le_opNorm₂ (D₁ v) (D₁ w)
  have e2 := A₀.le_opNorm₂ ((D₁ - D₀) v) (D₁ w)
  have e3 := A₀.le_opNorm₂ (D₀ v) ((D₁ - D₀) w)
  have e4 := (L₁ - L₀).le_opNorm (S₁ v w)
  have e5 := L₀.le_opNorm ((S₁ - S₀) v w)
  have f1 := D₁.le_opNorm v
  have f2 := D₁.le_opNorm w
  have f3 := D₀.le_opNorm v
  have f4 := (D₁ - D₀).le_opNorm v
  have f5 := (D₁ - D₀).le_opNorm w
  have f6 := S₁.le_opNorm₂ v w
  have f7 := (S₁ - S₀).le_opNorm₂ v w
  calc _ ≤ ‖A₁ - A₀‖ * ‖D₁ v‖ * ‖D₁ w‖ + ‖A₀‖ * ‖(D₁ - D₀) v‖ * ‖D₁ w‖ +
        ‖A₀‖ * ‖D₀ v‖ * ‖(D₁ - D₀) w‖ + ‖L₁ - L₀‖ * ‖S₁ v w‖ + ‖L₀‖ * ‖(S₁ - S₀) v w‖ :=
        norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le e1 e2) e3)
          e4) e5
    _ ≤ ‖A₁ - A₀‖ * (‖D₁‖ * ‖v‖) * (‖D₁‖ * ‖w‖) +
        ‖A₀‖ * (‖D₁ - D₀‖ * ‖v‖) * (‖D₁‖ * ‖w‖) +
        ‖A₀‖ * (‖D₀‖ * ‖v‖) * (‖D₁ - D₀‖ * ‖w‖) + ‖L₁ - L₀‖ * (‖S₁‖ * ‖v‖ * ‖w‖) +
        ‖L₀‖ * (‖S₁ - S₀‖ * ‖v‖ * ‖w‖) := by
        gcongr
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

/-- **The second derivative of a function of two coordinates, in partial derivatives.** Let
`φ : E → 𝕜 × 𝕜` be `C²` at `x`, with components `φ₁`, `φ₂`, and let `H : 𝕜 × 𝕜 → G` be
`C^{minSmoothness 𝕜 2}` at `φ x` (so `C²` over `ℝ` or `ℂ`), with first partial derivatives
`Hₛ = DH(φ x)(1, 0)`, `Hₜ = DH(φ x)(0, 1)` and second partial derivatives
`Hₛₛ`, `Hₛₜ`, `Hₜₜ` there. Then
`D²(H ∘ φ)(x)(v, w) = D²φ₁(v, w) Hₛ + D²φ₂(v, w) Hₜ + Dφ₁ v Dφ₁ w Hₛₛ +
(Dφ₁ v Dφ₂ w + Dφ₂ v Dφ₁ w) Hₛₜ + Dφ₂ v Dφ₂ w Hₜₜ`. -/
theorem fderiv_fderiv_comp_apply_fst_snd {n : WithTop ℕ∞} {H : 𝕜 × 𝕜 → G} {φ : E → 𝕜 × 𝕜}
    (hH : ContDiffAt 𝕜 n H (φ x)) (hn : minSmoothness 𝕜 2 ≤ n) (hφ : ContDiffAt 𝕜 2 φ x)
    (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (H ∘ φ)) x v w =
      fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).1)) x v w • fderiv 𝕜 H (φ x) (1, 0) +
        fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).2)) x v w • fderiv 𝕜 H (φ x) (0, 1) +
        ((fderiv 𝕜 (fun y ↦ (φ y).1) x v * fderiv 𝕜 (fun y ↦ (φ y).1) x w) •
            fderiv 𝕜 (fderiv 𝕜 H) (φ x) (1, 0) (1, 0) +
          (fderiv 𝕜 (fun y ↦ (φ y).1) x v * fderiv 𝕜 (fun y ↦ (φ y).2) x w +
              fderiv 𝕜 (fun y ↦ (φ y).2) x v * fderiv 𝕜 (fun y ↦ (φ y).1) x w) •
            fderiv 𝕜 (fderiv 𝕜 H) (φ x) (1, 0) (0, 1) +
          (fderiv 𝕜 (fun y ↦ (φ y).2) x v * fderiv 𝕜 (fun y ↦ (φ y).2) x w) •
            fderiv 𝕜 (fderiv 𝕜 H) (φ x) (0, 1) (0, 1)) := by
  have hd1 := hφ.differentiableAt (by norm_num)
  -- The first and second derivatives of `φ` are the pairs of those of its components.
  have e1 (u : E) : fderiv 𝕜 φ x u =
      (fderiv 𝕜 (fun y ↦ (φ y).1) x u, fderiv 𝕜 (fun y ↦ (φ y).2) x u) := by
    rw [fderiv.fst hd1, fderiv.snd hd1, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [TauCeti.fderiv_fderiv_comp_apply (hH.of_le (le_minSmoothness.trans hn)) hφ, e1, e1,
    fderiv_fderiv_prodMk_apply hφ.fst hφ.snd v w,
    ContinuousLinearMap.apply_mk_apply_mk_eq_smul_add_smul_add_smul
      (hH.isSymmSndFDerivAt hn (0, 1) (1, 0)),
    (fderiv 𝕜 H (φ x)).apply_mk_eq_smul_add_smul (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).1)) x v w)]
  abel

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
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  rw [fderiv_fderiv_comp_apply_fst_snd hH (by simp) hφ]
  have h1 (u : E) := (fderiv 𝕜 (fun y ↦ (φ y).1) x).le_of_opNorm_le ha u
  have h2 (u : E) := (fderiv 𝕜 (fun y ↦ (φ y).2) x).le_of_opNorm_le hb u
  have h3 := (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).1)) x).le_of_opNorm₂_le_of_le hc
    (le_refl ‖v‖) (le_refl ‖w‖)
  have h4 := (fderiv 𝕜 (fderiv 𝕜 (fun y ↦ (φ y).2)) x).le_of_opNorm₂_le_of_le hd
    (le_refl ‖v‖) (le_refl ‖w‖)
  have hs (r : 𝕜) (u : G) {R : ℝ} (h : ‖r‖ ≤ R) : ‖r • u‖ ≤ R * ‖u‖ :=
    (norm_smul_le r u).trans (by gcongr)
  have hm {r r' : 𝕜} {R R' : ℝ} (h : ‖r‖ ≤ R) (h' : ‖r'‖ ≤ R') : ‖r * r'‖ ≤ R * R' :=
    (norm_mul_le r r').trans (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))
  refine (norm_add_le_of_le (norm_add_le_of_le (hs _ _ h3) (hs _ _ h4))
    (norm_add_le_of_le (norm_add_le_of_le (hs _ _ (hm (h1 v) (h1 w)))
      (hs _ _ (norm_add_le_of_le (hm (h1 v) (h2 w)) (hm (h2 v) (h1 w)))))
      (hs _ _ (hm (h2 v) (h2 w))))).trans (le_of_eq ?_)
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

section RCLike

variable {𝕂 E' F' G' : Type*} [RCLike 𝕂] [NormedAddCommGroup E'] [NormedSpace 𝕂 E']
  [NormedAddCommGroup F'] [NormedSpace 𝕂 F'] [NormedAddCommGroup G'] [NormedSpace 𝕂 G']

/-- **Two composites with the same outer map, up to second order.** Over `ℝ` or `ℂ`, let
`T : F' → G'` be `C³` at every point of a compact set `K`. For every `B` there is `C` such that,
whenever `G₀` and `G₁` are `C²` at `x` and send `x` into `K`, with `‖DG₀(x)‖ ≤ B`, `‖DG₁(x)‖ ≤ B`
and `‖D²G₁(x)‖ ≤ B`, the differences of `T ∘ G₁` and `T ∘ G₀` at `x` and of their first and
second derivatives there have norms whose sum is at most `C` times
`‖G₁ x - G₀ x‖ + ‖DG₁(x) - DG₀(x)‖ + ‖D²G₁(x) - D²G₀(x)‖`. -/
theorem exists_norm_comp_sub_comp_add_le {T : F' → G'} {K : Set F'} (hK : IsCompact K)
    (hT : ∀ y ∈ K, ContDiffAt 𝕂 3 T y) (B : ℝ) :
    ∃ C, ∀ (x : E') (G₀ G₁ : E' → F'), ContDiffAt 𝕂 2 G₀ x → ContDiffAt 𝕂 2 G₁ x →
      G₀ x ∈ K → G₁ x ∈ K → ‖fderiv 𝕂 G₀ x‖ ≤ B → ‖fderiv 𝕂 G₁ x‖ ≤ B →
      ‖fderiv 𝕂 (fderiv 𝕂 G₁) x‖ ≤ B →
      ‖T (G₁ x) - T (G₀ x)‖ + ‖fderiv 𝕂 (T ∘ G₁) x - fderiv 𝕂 (T ∘ G₀) x‖ +
          ‖fderiv 𝕂 (fderiv 𝕂 (T ∘ G₁)) x - fderiv 𝕂 (fderiv 𝕂 (T ∘ G₀)) x‖ ≤
        C * (‖G₁ x - G₀ x‖ + ‖fderiv 𝕂 G₁ x - fderiv 𝕂 G₀ x‖ +
          ‖fderiv 𝕂 (fderiv 𝕂 G₁) x - fderiv 𝕂 (fderiv 𝕂 G₀) x‖) := by
  have hT1 (y) (hy : y ∈ K) : ContDiffAt 𝕂 2 (fderiv 𝕂 T) y := (hT y hy).fderiv_right le_rfl
  have hT2 (y) (hy : y ∈ K) : ContDiffAt 𝕂 1 (fderiv 𝕂 (fderiv 𝕂 T)) y :=
    (hT1 y hy).fderiv_right le_rfl
  obtain ⟨L₀, hL₀⟩ := hK.exists_lipschitzOnWith_of_contDiffAt fun y hy ↦
    (hT y hy).of_le (by norm_num)
  obtain ⟨L₁, hL₁⟩ := hK.exists_lipschitzOnWith_of_contDiffAt fun y hy ↦
    (hT1 y hy).of_le (by norm_num)
  obtain ⟨L₂, hL₂⟩ := hK.exists_lipschitzOnWith_of_contDiffAt hT2
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (f := fderiv 𝕂 T) fun y hy ↦
    (hT1 y hy).continuousAt.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (f := fderiv 𝕂 (fderiv 𝕂 T)) fun y hy ↦
    (hT2 y hy).continuousAt.continuousWithinAt
  refine ⟨L₀ + 2 * L₁ * B + L₂ * B ^ 2 + 2 * M₁ + 2 * M₂ * B,
    fun x G₀ G₁ h₀ h₁ hx₀ hx₁ hD₀ hD₁ hS₁ ↦ ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans hD₀
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ _ hx₀)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ hx₀)
  have z := hL₀.dist_le_mul _ hx₁ _ hx₀
  have l1 := hL₁.dist_le_mul _ hx₁ _ hx₀
  have l2 := hL₂.dist_le_mul _ hx₁ _ hx₀
  simp only [dist_eq_norm] at z l1 l2
  have d1 := norm_fderiv_comp_sub_fderiv_comp_le ((hT _ hx₀).differentiableAt (by norm_num))
    ((hT _ hx₁).differentiableAt (by norm_num)) (h₀.differentiableAt (by norm_num))
    (h₁.differentiableAt (by norm_num))
  have d2 := norm_fderiv_fderiv_comp_sub_fderiv_fderiv_comp_le ((hT _ hx₀).of_le (by norm_num))
    ((hT _ hx₁).of_le (by norm_num)) h₀ h₁
  have ha := norm_nonneg (G₁ x - G₀ x)
  have hb := norm_nonneg (fderiv 𝕂 G₁ x - fderiv 𝕂 G₀ x)
  have hc := norm_nonneg (fderiv 𝕂 (fderiv 𝕂 G₁) x - fderiv 𝕂 (fderiv 𝕂 G₀) x)
  set a := ‖G₁ x - G₀ x‖
  set b := ‖fderiv 𝕂 G₁ x - fderiv 𝕂 G₀ x‖
  set c := ‖fderiv 𝕂 (fderiv 𝕂 G₁) x - fderiv 𝕂 (fderiv 𝕂 G₀) x‖
  have m1 := hM₁ _ hx₀
  have m2 := hM₂ _ hx₀
  have d1' : ‖fderiv 𝕂 (T ∘ G₁) x - fderiv 𝕂 (T ∘ G₀) x‖ ≤ L₁ * a * B + M₁ * b :=
    d1.trans (by gcongr)
  have d2' : ‖fderiv 𝕂 (fderiv 𝕂 (T ∘ G₁)) x - fderiv 𝕂 (fderiv 𝕂 (T ∘ G₀)) x‖ ≤
      L₂ * a * B ^ 2 + M₂ * (B + B) * b + L₁ * a * B + M₁ * c :=
    d2.trans (by gcongr)
  have : 0 ≤ (2 * M₁ + 2 * M₂ * B) * a + (L₀ + 2 * L₁ * B + L₂ * B ^ 2 + M₁) * b +
      (L₀ + 2 * L₁ * B + L₂ * B ^ 2 + M₁ + 2 * M₂ * B) * c := by positivity
  linarith

open scoped Topology in
/-- **A linear map moved in its second factor, up to second order.** Over `ℝ` or `ℂ`, let
`T : F' × H' → G'` be `C³` at every point of a compact set `K`, and `A : E' →L F' × H'`. There
is `C` such that, whenever `v : E' → H'` is `C²` at `x`, with `‖Dv(x)‖ ≤ 1` and `‖D²v(x)‖ ≤ 1`,
and `A x` and `A x + (0, v x)` lie in `K`, the differences of `y ↦ T (A y + (0, v y))` and
`T ∘ A` at `x` and of their first and second derivatives there have norms whose sum is at most
`C (‖v x‖ + ‖Dv(x)‖ + ‖D²v(x)‖)`. This is `exists_norm_comp_sub_comp_add_le` for
`G₀ = A` and `G₁ = A + (0, v)`. -/
theorem exists_norm_comp_add_inr_sub_comp_add_le {H' : Type*} [NormedAddCommGroup H']
    [NormedSpace 𝕂 H'] {T : F' × H' → G'} {K : Set (F' × H')} (hK : IsCompact K)
    (hT : ∀ y ∈ K, ContDiffAt 𝕂 3 T y) (A : E' →L[𝕂] F' × H') :
    ∃ C, ∀ (x : E') (v : E' → H'), ContDiffAt 𝕂 2 v x → A x ∈ K → A x + (0, v x) ∈ K →
      ‖fderiv 𝕂 v x‖ ≤ 1 → ‖fderiv 𝕂 (fderiv 𝕂 v) x‖ ≤ 1 →
      ‖T (A x + (0, v x)) - T (A x)‖ +
          ‖fderiv 𝕂 (fun y ↦ T (A y + (0, v y))) x - fderiv 𝕂 (T ∘ A) x‖ +
          ‖fderiv 𝕂 (fderiv 𝕂 (fun y ↦ T (A y + (0, v y)))) x -
            fderiv 𝕂 (fderiv 𝕂 (T ∘ A)) x‖ ≤
        C * (‖v x‖ + ‖fderiv 𝕂 v x‖ + ‖fderiv 𝕂 (fderiv 𝕂 v) x‖) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_comp_sub_comp_add_le (E' := E') hK hT (‖A‖ + 1)
  refine ⟨max C₁ 0, fun x v hv hA hAv hv1 hv2 ↦ ?_⟩
  set j := ContinuousLinearMap.inr 𝕂 F' H'
  set G₁ : E' → F' × H' := fun y ↦ A y + j (v y)
  have hG₁ : (fun y ↦ T (A y + (0, v y))) = T ∘ G₁ := by
    funext y
    simp [G₁, j]
  rw [hG₁]
  have hj : ‖j‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one 𝕂 F' H'
  set L := ContinuousLinearMap.compL 𝕂 E' H' (F' × H') j
  have hL : ‖L‖ ≤ 1 :=
    (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.norm_compL_le 𝕂 E' H' (F' × H')) (norm_nonneg _)).trans <|
      by simpa using hj
  have hvd : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕂 v y :=
    (hv.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  -- the derivatives of `A` and `G₁`
  have hdG₁ : fderiv 𝕂 G₁ =ᶠ[𝓝 x] fun y ↦ A + L (fderiv 𝕂 v y) := by
    filter_upwards [hvd] with y hy
    exact (A.hasFDerivAt.add (j.hasFDerivAt.comp y hy.hasFDerivAt)).fderiv
  have hdG₁x : fderiv 𝕂 G₁ x = A + L (fderiv 𝕂 v x) := hdG₁.eq_of_nhds
  have hddG₁ : fderiv 𝕂 (fderiv 𝕂 G₁) x = L.comp (fderiv 𝕂 (fderiv 𝕂 v) x) := by
    rw [hdG₁.fderiv_eq]
    exact ((hasFDerivAt_const _ _).add (L.hasFDerivAt.comp _
      (((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt))).fderiv.trans (zero_add _)
  have hddA : fderiv 𝕂 (fderiv 𝕂 A) x = 0 := by
    rw [show fderiv 𝕂 A = fun _ ↦ A from funext fun _ ↦ A.fderiv, fderiv_const_apply]
  have hD₁ : ‖fderiv 𝕂 G₁ x‖ ≤ ‖A‖ + 1 := by
    rw [hdG₁x]
    calc _ ≤ ‖A‖ + ‖L‖ * ‖fderiv 𝕂 v x‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (L.le_opNorm _))
      _ ≤ ‖A‖ + 1 * 1 := by gcongr
      _ = _ := by rw [mul_one]
  have hS₁ : ‖fderiv 𝕂 (fderiv 𝕂 G₁) x‖ ≤ ‖A‖ + 1 := by
    rw [hddG₁]
    calc _ ≤ ‖L‖ * ‖fderiv 𝕂 (fderiv 𝕂 v) x‖ := L.opNorm_comp_le _
      _ ≤ 1 * 1 := by gcongr
      _ ≤ ‖A‖ + 1 := by simp
  have h := hC₁ x A G₁ A.contDiff.contDiffAt
    (A.contDiff.contDiffAt.add (j.contDiff.contDiffAt.comp _ hv))
    hA (by simpa [G₁, j] using hAv) (by rw [A.fderiv]; linarith [norm_nonneg A]) hD₁ hS₁
  -- the differences of `G₁` and `A` are bounded by `v` and its derivatives
  have hdiff : ‖G₁ x - A x‖ + ‖fderiv 𝕂 G₁ x - fderiv 𝕂 A x‖ +
      ‖fderiv 𝕂 (fderiv 𝕂 G₁) x - fderiv 𝕂 (fderiv 𝕂 A) x‖ ≤
      ‖v x‖ + ‖fderiv 𝕂 v x‖ + ‖fderiv 𝕂 (fderiv 𝕂 v) x‖ := by
    rw [hdG₁x, hddG₁, hddA, A.fderiv]
    simp only [G₁, add_sub_cancel_left]
    gcongr
    · exact (j.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    · exact (L.le_opNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (fderiv 𝕂 v x)))
    · calc _ = ‖L.comp (fderiv 𝕂 (fderiv 𝕂 v) x)‖ := congrArg norm (sub_zero _)
        _ ≤ ‖L‖ * ‖fderiv 𝕂 (fderiv 𝕂 v) x‖ := L.opNorm_comp_le _
        _ ≤ 1 * ‖fderiv 𝕂 (fderiv 𝕂 v) x‖ := by gcongr
        _ = _ := one_mul _
  calc _ ≤ C₁ * (‖G₁ x - A x‖ + ‖fderiv 𝕂 G₁ x - fderiv 𝕂 A x‖ +
        ‖fderiv 𝕂 (fderiv 𝕂 G₁) x - fderiv 𝕂 (fderiv 𝕂 A) x‖) := h
    _ ≤ max C₁ 0 * (‖G₁ x - A x‖ + ‖fderiv 𝕂 G₁ x - fderiv 𝕂 A x‖ +
        ‖fderiv 𝕂 (fderiv 𝕂 G₁) x - fderiv 𝕂 (fderiv 𝕂 A) x‖) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (le_max_right _ _)

end RCLike

end SymplecticGeometry

end
