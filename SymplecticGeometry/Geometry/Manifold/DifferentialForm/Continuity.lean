/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Continuity of slice pullbacks in the parameter

This file extends Tau Ceti's `TauCeti.Geometry.Manifold.DifferentialForm.Continuity`. For a `C¹`
map `f : M × N → M'` and a continuous form `φ` on `M'`, the slices `x ↦ f (x, y)` pull `φ` back to
forms on `M` whose value at a fixed point on fixed tangent vectors depends continuously on the
parameter `y` (`TauCeti.IsSmoothForm.continuous_mpullback_prodMk_apply`). It is the case of
continuous forms and a constant base point of Tau Ceti's `ContMDiffAt.mpullback_form_family`,
read in one fibre of the bundle of forms. No interior assumption is made on `N`: for a manifold
with boundary this gives continuity of the slices up to the boundary.

For a `C¹` map `Ψ : ℝ × M → M'` and a continuous two-form `φ` on `M'`, the integrand
`t ↦ φ (∂ₜ Ψ (t, x), ∂_x Ψ (t, x) v)` of a homotopy operator is continuous in `t`
(`TauCeti.IsSmoothForm.continuous_apply_mfderiv_prod`), by the previous result for the map
`((s, x), t) ↦ Ψ (s + t, x)`. Here `∂ₜ Ψ (t, x)` is the derivative of `Ψ` at `(t, x)` along
`(1, 0)`, and `∂_x Ψ (t, x) v` is the derivative on `v` of the slice `Ψ (t, ·)` at `x`. Under a
reparametrization `Ψ ∘ Prod.map g id` of time by a `C¹` function `g` it scales by `g' t`, so its
integral over `[a, b]` is that of the integrand of `Ψ` over `[g a, g b]`
(`TauCeti.IsSmoothForm.intervalIntegral_apply_mfderiv_prod_comp_prodMap`), by
`intervalIntegral.integral_comp_mul_deriv`. This change of variables follows the one in Tau Ceti's
`TauCeti.rectangleIntegral_comp_prodMap`, for integrals of two-forms over rectangles.

## Main results

* `TauCeti.IsSmoothForm.continuous_mpullback_prodMk_apply`: the value of the pullback of a
  continuous form along the slices of a `C¹` map is continuous in the slice parameter.
* `TauCeti.IsSmoothForm.continuous_apply_mfderiv_prod`: the value of a continuous two-form on
  the time and space derivatives of a `C¹` map `ℝ × M → M'` is continuous in time.
* `TauCeti.IsSmoothForm.intervalIntegral_apply_mfderiv_prod_comp_prodMap`: the time integral of
  that value is unchanged, up to the endpoints, by a `C¹` reparametrization of time.
-/

public section

open Bundle Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {E'' H'' M' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M'] [ChartedSpace H'' M']
  [IsManifold I' 1 M'] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- **Slices of a `C¹` map pull a continuous form back continuously in the parameter.** For a `C¹`
map `f : M × N → M'`, a continuous form `φ` on `M'`, a point `x` of `M` and tangent vectors `v` at
`x`, the value `(f(·, y)^* φ)_x(v)` is a continuous function of `y`. -/
theorem IsSmoothForm.continuous_mpullback_prodMk_apply {φ : RoughForm I' M' F k}
    (hφ : IsSmoothForm I' 0 φ) {f : M × N → M'} (hf : ContMDiff (I.prod J) I' 1 f) (x : M)
    (v : Fin k → TangentSpace I x) :
    Continuous fun y : N ↦ TauCeti.mpullback I I' (fun x' ↦ f (x', y)) φ x v := by
  -- The pullbacks at `x` form a continuous section over the constant map `y ↦ x`.
  have h : Continuous fun y : N ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) x
      (TauCeti.mpullback I I' (fun x' ↦ f (x', y)) φ x) :=
    continuous_iff_continuousAt.2 fun y ↦ (ContMDiffAt.mpullback_form_family (m := 0) (n := 1)
      (f := fun y x' ↦ f (x', y)) (g := fun _ ↦ x) (hφ.contMDiff _)
      ((hf _).comp _ (contMDiffAt_snd.prodMk contMDiffAt_fst)) contMDiffAt_const
      (by simp)).continuousAt
  exact (continuous_eval_const v).comp
    ((FiberBundle.totalSpaceMk_isInducing _ _ x).continuous_iff.2 h)

section Time

variable {φ : RoughForm I' M' ℝ 2} {Ψ : ℝ × M → M'}

/-- For a `C¹` map `Ψ : ℝ × M → M'` and a continuous two-form `φ` on `M'`, the value of `φ` at
`Ψ (s, x)` on the derivative of `Ψ` at `(s, x)` along `(1, 0)` and the derivative on `v` of the
slice `Ψ (s, ·)` at `x` is continuous in `s`. -/
theorem IsSmoothForm.continuous_apply_mfderiv_prod (hφ : IsSmoothForm I' 0 φ)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I' 1 Ψ) (x : M) (v : E) :
    Continuous fun s : ℝ ↦ φ (Ψ (s, x))
      ![mfderiv (𝓘(ℝ, ℝ).prod I) I' Ψ (s, x) (1, 0), mfderiv I I' (fun u ↦ Ψ (s, u)) x v] := by
  have hT : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) 1
      fun p : (ℝ × M) × ℝ ↦ (p.1.1 + p.2, p.1.2) :=
    ((contMDiff_fst.comp contMDiff_fst).add contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  have h := hφ.continuous_mpullback_prodMk_apply (hΨ.comp hT) ((0 : ℝ), x)
    (![(1, 0), (0, v)] : Fin 2 → TangentSpace (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), x))
  refine h.congr fun s ↦ ?_
  have hd := (hasDerivAt_id' (0 : ℝ)).add_const s
  have hs : (fun t : ℝ ↦ t + s) 0 = s := zero_add s
  have hΨs := (hΨ (s, x)).mdifferentiableAt one_ne_zero
  -- `Ψ` is `Function.uncurry (Function.curry Ψ)` by definition.
  have hS : mfderiv (𝓘(ℝ, ℝ).prod I) I' Ψ (s, x) (0, v) = mfderiv I I' (fun u ↦ Ψ (s, u)) x v :=
    hΨs.mfderiv_uncurry_apply_zero_mk (f := Function.curry Ψ) v
  rw [← hS]
  -- The slice at `s` of `Ψ ∘ T` is `Ψ ∘ Prod.map (· + s) id` by the definitions of `Function.comp`
  -- and `Prod.map`; the chain rule `HasDerivAt.mfderiv_comp_prodMap_id_apply` needs that form.
  rw [show (fun x' : ℝ × M ↦ (Ψ ∘ fun p : (ℝ × M) × ℝ ↦ (p.1.1 + p.2, p.1.2)) (x', s)) =
      Ψ ∘ Prod.map (fun t : ℝ ↦ t + s) id from rfl]
  refine (mpullback_apply_pair _ _ ((0 : ℝ), x) ((1, 0) : ℝ × E) ((0, v) : ℝ × E)).trans ?_
  rw [hd.mfderiv_comp_prodMap_id_apply hs hΨs, hd.mfderiv_comp_prodMap_id_apply hs hΨs, mul_one,
    mul_zero, Function.comp_apply, Prod.map_apply, zero_add, id_eq]

/-- **Reparametrizing time in the integrand of a homotopy operator.** Let `Ψ : ℝ × M → M'` be
`C¹`, `φ` a continuous two-form on `M'`, and `g : ℝ → ℝ` a `C¹` function. If `Ψ'` agrees with
`Ψ ∘ Prod.map g id` near `(t, x)` for every `t ∈ (a, b)`, with `a ≤ b`, then the integral over
`[a, b]` of the value of `φ` on the derivative of `Ψ'` at `(t, x)` along `(1, 0)` and the
derivative on `v` of the slice `Ψ' (t, ·)` at `x` is the integral over `[g a, g b]` of the same
expression for `Ψ`. -/
theorem IsSmoothForm.intervalIntegral_apply_mfderiv_prod_comp_prodMap (hφ : IsSmoothForm I' 0 φ)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I' 1 Ψ) {Ψ' : ℝ × M → M'} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (x : M) (v : E) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, Ψ' =ᶠ[𝓝 (t, x)] Ψ ∘ Prod.map g id) :
    ∫ t in a..b, φ (Ψ' (t, x)) ![mfderiv (𝓘(ℝ, ℝ).prod I) I' Ψ' (t, x) (1, 0),
        mfderiv I I' (fun u ↦ Ψ' (t, u)) x v] =
      ∫ t in g a..g b, φ (Ψ (t, x)) ![mfderiv (𝓘(ℝ, ℝ).prod I) I' Ψ (t, x) (1, 0),
        mfderiv I I' (fun u ↦ Ψ (t, u)) x v] := by
  have hg' (t : ℝ) : HasDerivAt g (deriv g t) t := (hg.differentiable one_ne_zero t).hasDerivAt
  rw [← intervalIntegral.integral_comp_mul_deriv (fun t _ ↦ hg' t)
    (hg.continuous_deriv le_rfl).continuousOn (hφ.continuous_apply_mfderiv_prod hΨ x v)]
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun t ht ↦ ?_
  have hev := h t ht
  have hΨt : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' Ψ (g t, x) :=
    (hΨ _).mdifferentiableAt one_ne_zero
  have hd (c : ℝ × E) : mfderiv (𝓘(ℝ, ℝ).prod I) I' Ψ' (t, x) c =
      mfderiv (𝓘(ℝ, ℝ).prod I) I' (Ψ ∘ Prod.map g id) (t, x) c := by
    rw [hev.mfderiv_eq]
    -- `tangentSpaceCast` is the identity of the model space, by definition; Mathlib states no
    -- evaluation lemma for it.
    rfl
  -- Near `x`, the slice `Ψ' (t, ·)` agrees with the slice `Ψ (g t, ·)`.
  have hs : mfderiv I I' (fun u ↦ Ψ' (t, u)) x v = mfderiv I I' (fun u ↦ Ψ (g t, u)) x v := by
    have hs' : (fun u ↦ Ψ' (t, u)) =ᶠ[𝓝 x] fun u ↦ Ψ (g t, u) :=
      ((continuous_const.prodMk continuous_id).tendsto x).eventually hev
    rw [hs'.mfderiv_eq]
    -- As for `hd`.
    rfl
  rw [hd, hs, (hg' t).mfderiv_comp_prodMap_id_apply rfl hΨt, mul_one,
    Function.comp_apply, hev.eq_of_nhds]
  generalize mfderiv (𝓘(ℝ, ℝ).prod I) I' Ψ (g t, x) = L
  have hL : L (deriv g t, 0) = deriv g t • L (1, 0) := by
    refine (congrArg L ?_).trans (L.map_smul _ _)
    exact Prod.ext (mul_one _).symm (smul_zero _).symm
  rw [hL, ContinuousAlternatingMap.vecCons_smul, smul_eq_mul, mul_comm, Function.comp_apply,
    Prod.map_apply, id_eq]

end Time

end TauCeti

end
