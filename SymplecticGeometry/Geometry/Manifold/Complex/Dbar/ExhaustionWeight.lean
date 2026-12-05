/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.UniformLeviBound
import Mathlib.Analysis.Convex.Deriv
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Deriv
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Functions of the exhaustion `-log (c - ρ)`

Let `ρ : M → ℝ` be a function on a manifold and `c` a real number. On `{ρ < c}` the function
`s = -log (c - ρ)` tends to `∞` where `ρ` tends to `c`, and `e^s = (c - ρ)⁻¹`. For a domain
`Ω` with compact closure, with `ρ < c` on `Ω` and `ρ = c` on its frontier, this makes `s` an
exhaustion of `Ω`, and the weights of
Hörmander's existence theorem for `∂̄` on `Ω` are functions `h ∘ s` of it. This file proves the
bounds on such functions that the weights need.

## Main results

* `SymplecticGeometry.closure_inter_preimage_Iic_sub_subset`,
  `SymplecticGeometry.setOf_neg_log_sub_le_subset`: if `ρ < c` on `Ω` and `ρ = c` on
  `frontier Ω`, each sublevel set `{x ∈ Ω | s x ≤ t}` lies in `closure Ω ∩ {ρ ≤ c - e^{-t}}`,
  which is contained in `Ω`. That set is closed when `ρ` is continuous on `closure Ω`, and then
  compact when `closure Ω` is (`LowerSemicontinuousOn.isCompact_inter_preimage_Iic`), so `s` is
  an exhaustion of `Ω`.
* `SymplecticGeometry.contMDiffOn_comp_neg_log_sub`: if `h` is `C^n` and `ρ` is `C^n` on a set
  `U` on which `ρ < c`, then `h ∘ s` is `C^n` on `U`.
* `SymplecticGeometry.exists_pos_forall_mul_le_re_manifoldLeviForm_comp_neg_log_sub`: on a complex
  manifold with a continuous Riemannian metric, let `ρ` be `C²` near a compact set `L` and
  strictly plurisubharmonic at every point of `L`. There is `m > 0` such that for every
  monotone convex `C²` function `h : ℝ → ℝ`, every `x ∈ L` with `ρ x < c` and every tangent
  vector `v` at `x`, `m h'(s x) e^{s x} ⟪v, v⟫ ≤ Re L_{h ∘ s}(x)(v, v)`.
* `SymplecticGeometry.exists_forall_norm_mvfderiv_comp_neg_log_sub_le`: on a manifold with a
  continuous Riemannian metric, let `ρ` be `C¹` near a compact set `L`. There is `K ≥ 0` such
  that `‖d(h ∘ s)(x)‖ ≤ |h'(s x)| K e^{s x}` for every `h` differentiable at `s x` and every
  `x ∈ L` with `ρ x < c`.

For the Levi form, `s = f ∘ ρ` with `f r = -log (c - r)`, which has `f' r = (c - r)⁻¹ > 0` and
`f'' r = (c - r)⁻² ≥ 0` for `r < c` (`Real.contDiffAt_neg_log_sub`,
`Real.iteratedDeriv_two_neg_log_sub`). Tau Ceti's composition rule
`TauCeti.le_re_manifoldLeviForm_scalar_comp_apply_self` gives `Re L_s ≥ f'(ρ) Re L_ρ`, and
applied again to `h`, whose second derivative is nonnegative by convexity, `Re L_{h ∘ s} ≥
h'(s) Re L_s`. The lower bound `Re L_ρ ≥ m ⟪·, ·⟫` on `L` is
`IsCompact.exists_pos_forall_mul_inner_le_re_manifoldLeviForm`. For the differential, the chain
rule `TauCeti.mvfderiv_scalar_comp` gives `d(h ∘ s) = h'(s) f'(ρ) dρ`, and `K` bounds `‖dρ‖` on
`L` (`IsCompact.exists_pos_bound_norm_mvfderiv`).

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Set
open scoped Manifold ContDiff InnerProductSpace

namespace SymplecticGeometry

section Sublevel

variable {M : Type*} [TopologicalSpace M] {ρ : M → ℝ} {c : ℝ}

/-- If `ρ = c` on the frontier of `Ω`, then for `δ > 0` the points of `closure Ω` where
`ρ ≤ c - δ` lie in `Ω`. -/
theorem closure_inter_preimage_Iic_sub_subset {Ω : Set M} {δ : ℝ} (hδ : 0 < δ)
    (hfr : ∀ x ∈ frontier Ω, ρ x = c) : closure Ω ∩ ρ ⁻¹' Iic (c - δ) ⊆ Ω := by
  rintro x ⟨hxc, hxρ⟩
  by_contra hxΩ
  have := hfr x ⟨hxc, fun hxi ↦ hxΩ (interior_subset hxi)⟩
  simp only [mem_preimage, mem_Iic] at hxρ
  linarith

/-- If `ρ < c` on `Ω`, the points of `Ω` where `s = -log (c - ρ)` is at most `t` are points of
`closure Ω` where `ρ ≤ c - e^{-t}`. -/
theorem setOf_neg_log_sub_le_subset {Ω : Set M} (hρc : ∀ x ∈ Ω, ρ x < c) (t : ℝ) :
    {x ∈ Ω | -Real.log (c - ρ x) ≤ t} ⊆ closure Ω ∩ ρ ⁻¹' Iic (c - Real.exp (-t)) := by
  rintro x ⟨hxΩ, hxt⟩
  refine ⟨subset_closure hxΩ, ?_⟩
  have : Real.exp (-t) ≤ c - ρ x := by
    rw [← Real.exp_log (sub_pos.2 (hρc x hxΩ))]
    exact Real.exp_le_exp.2 (by linarith)
  simp only [mem_preimage, mem_Iic]
  linarith

end Sublevel

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ρ : M → ℝ} {c : ℝ}

/-- A `C^n` function `h` of `s = -log (c - ρ)` is `C^n` on every set `U` on which `ρ` is `C^n`
and `ρ < c`. -/
theorem contMDiffOn_comp_neg_log_sub {n : WithTop ℕ∞} {U : Set M} {h : ℝ → ℝ}
    (hh : ContDiff ℝ n h) (hρ : ContMDiffOn I 𝓘(ℝ) n ρ U) (hρc : ∀ x ∈ U, ρ x < c) :
    ContMDiffOn I 𝓘(ℝ) n (h ∘ fun x ↦ -Real.log (c - ρ x)) U := fun x hx ↦
  hh.contDiffAt.comp_contMDiffWithinAt (x := x)
    ((Real.contDiffAt_neg_log_sub (hρc x hx)).comp_contMDiffWithinAt (hρ x hx))

end Smooth

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {ρ : M → ℝ} {c : ℝ}

/-- **The differential of a function of `-log (c - ρ)`.** Let `ρ` be `C¹` on an open set `W`
containing a compact set `L`, on a manifold with a continuous Riemannian metric. There is
`K ≥ 0` such that for every `h : ℝ → ℝ` and every `x ∈ L` with `ρ x < c` at whose value
`s x = -log (c - ρ x)` the function `h` is differentiable, `‖d(h ∘ s)(x)‖ ≤ |h'(s x)| K e^{s x}`,
for the Riemannian norm. -/
theorem exists_forall_norm_mvfderiv_comp_neg_log_sub_le {L W : Set M} (hL : IsCompact L)
    (hW : IsOpen W) (hLW : L ⊆ W) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ W) :
    ∃ K ≥ 0, ∀ h : ℝ → ℝ, ∀ x ∈ L, ρ x < c → DifferentiableAt ℝ h (-Real.log (c - ρ x)) →
      ‖mvfderiv I (h ∘ fun y ↦ -Real.log (c - ρ y)) x‖ ≤
        |deriv h (-Real.log (c - ρ x))| * K * Real.exp (-Real.log (c - ρ x)) := by
  have hρL (x : M) (hx : x ∈ L) : ContMDiffAt I 𝓘(ℝ) 1 ρ x :=
    (hρ x (hLW hx)).contMDiffAt (hW.mem_nhds (hLW hx))
  obtain ⟨K, hK, hKL⟩ := hL.exists_pos_bound_norm_mvfderiv hρL
  refine ⟨K, hK.le, fun h x hx hxc hh ↦ ?_⟩
  have hf := Real.hasDerivAt_neg_log_sub hxc
  have hρx := (hρL x hx).mdifferentiableAt one_ne_zero
  have hpos : 0 < c - ρ x := sub_pos.2 hxc
  have hs : (fun y ↦ -Real.log (c - ρ y)) = (fun r ↦ -Real.log (c - r)) ∘ ρ := rfl
  rw [hs, TauCeti.mvfderiv_scalar_comp (hf.differentiableAt.comp_mdifferentiableAt hρx) hh,
    TauCeti.mvfderiv_scalar_comp hρx hf.differentiableAt, hf.deriv, Real.exp_neg,
    Real.exp_log hpos]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [smul_apply, smul_apply, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  calc |deriv h (-Real.log (c - ρ x))| * ((c - ρ x)⁻¹ * ‖mvfderiv I ρ x v‖)
      ≤ |deriv h (-Real.log (c - ρ x))| * ((c - ρ x)⁻¹ * (K * ‖v‖)) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hKL x hx) (norm_nonneg v))
    _ = _ := by ring

end Differential

section LeviForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 2 M]
  [IsManifold 𝓘(ℝ, E) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {ρ : M → ℝ} {c : ℝ}

open TauCeti

/-- **The Levi form of a function of `-log (c - ρ)`.** On a complex manifold with a continuous
Riemannian metric on its real tangent spaces, let `ρ` be `C²` on an open set `W` containing a
compact set `L`, and strictly plurisubharmonic at every point of `L`. There is `m > 0` such that
for every monotone convex `C²` function `h : ℝ → ℝ`, every `x ∈ L` with `ρ x < c` and every
tangent vector `v` at `x`, `m h'(s x) e^{s x} ⟪v, v⟫ ≤ Re L_{h ∘ s}(x)(v, v)`, where
`s = -log (c - ρ)`. -/
theorem exists_pos_forall_mul_le_re_manifoldLeviForm_comp_neg_log_sub {L W : Set M}
    (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W) (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ W)
    (hsp : ∀ p ∈ L, IsManifoldStrictlyPlurisubharmonicAt E ρ p) :
    ∃ m > 0, ∀ h : ℝ → ℝ, ContDiff ℝ 2 h → Monotone h → ConvexOn ℝ univ h →
      ∀ x ∈ L, ρ x < c → ∀ v : TangentSpace 𝓘(ℝ, E) x,
        m * deriv h (-Real.log (c - ρ x)) * Real.exp (-Real.log (c - ρ x)) * ⟪v, v⟫_ℝ ≤
          (manifoldLeviForm E (h ∘ fun y ↦ -Real.log (c - ρ y)) x v v).re := by
  have hρL (x : M) (hx : x ∈ L) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ x :=
    (hρ x (hLW hx)).contMDiffAt (hW.mem_nhds (hLW hx))
  obtain ⟨m, hm, hmL⟩ := hL.exists_pos_forall_mul_inner_le_re_manifoldLeviForm hρL hsp
  refine ⟨m, hm, fun h hh hmono hconv x hx hxc v ↦ ?_⟩
  set f : ℝ → ℝ := fun r ↦ -Real.log (c - r)
  have hpos : 0 < c - ρ x := sub_pos.2 hxc
  have hf : ContDiffAt ℝ 2 f (ρ x) := Real.contDiffAt_neg_log_sub hxc
  have hf₂ : 0 ≤ iteratedDeriv 2 f (ρ x) := by
    rw [Real.iteratedDeriv_two_neg_log_sub hxc]
    positivity
  -- `h'' ≥ 0` by convexity.
  have hh₂ : 0 ≤ iteratedDeriv 2 h (-Real.log (c - ρ x)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (monotoneOn_univ.1 (hconv.monotoneOn_deriv fun y _ ↦
      hh.differentiable two_ne_zero y)).deriv_nonneg
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (f ∘ ρ) x := hf.comp_contMDiffAt (hρL x hx)
  have h₁ := le_re_manifoldLeviForm_scalar_comp_apply_self hf (hρL x hx) hf₂ v
  have h₂ := le_re_manifoldLeviForm_scalar_comp_apply_self hh.contDiffAt hs hh₂ v
  rw [(Real.hasDerivAt_neg_log_sub hxc).deriv] at h₁
  have hd : 0 ≤ deriv h (-Real.log (c - ρ x)) := hmono.deriv_nonneg
  rw [Real.exp_neg, Real.exp_log hpos]
  calc m * deriv h (-Real.log (c - ρ x)) * (c - ρ x)⁻¹ * ⟪v, v⟫_ℝ
      = deriv h (-Real.log (c - ρ x)) * ((c - ρ x)⁻¹ * (m * ⟪v, v⟫_ℝ)) := by ring
    _ ≤ deriv h (-Real.log (c - ρ x)) * (c - ρ x)⁻¹ * (manifoldLeviForm E ρ x v v).re := by
      rw [mul_assoc]
      gcongr
      exact hmL x hx v
    _ ≤ deriv h (-Real.log (c - ρ x)) * (manifoldLeviForm E (f ∘ ρ) x v v).re := by
      rw [mul_assoc]
      gcongr
    _ ≤ _ := h₂

end LeviForm

end SymplecticGeometry

end
