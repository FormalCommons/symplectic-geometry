/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# No opposite differentials over the band of the relative surrounding

Let `Φ : V → M` be a partial diffeomorphism and `f : M → ℝ` a function that, near each point
`x` below a level `c`, agrees with `θ'`, or else `x ∈ Φ '' H` and `f` agrees near `x` with
`(1 + Ψ) ∘ Φ.symm`. This is the form of the function `f` that
`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` gives, with
`H = {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2}`. Let `θ'` agree with `φ` near every
point off a set `W₀`, and let `φ'` be a second function. This file shows that `df` is not
a negative multiple of `dφ'` at a point `x ≠ Φ 0` with `f x < c` and `|f x| ≤ δ₁`, given that
each of the three pieces is excluded where it enters:

* where `f = θ'` near `x` and `x ∉ W₀`, then `f = φ` near `x`, and `dφ` is not a nonpositive
  multiple of `dφ'` on the band `{|φ| ≤ δ₁}`; for a Stein germ `φ'` that agrees with `φ` on
  `{φ ≤ 0}`, `SymplecticGeometry.exists_pos_mfderiv_ne_neg_smul_of_eqOn` gives such a band;
* where `x = Φ q` with `q ∈ G`, `G ⊆ Φ.source`, and `f = (1 + Ψ) ∘ Φ.symm` near `x`, then
  `d(f ∘ Φ) q = dΨ q` and the chain rule through `Φ`
  (`PartialDiffeomorph.fderiv_comp_symm`, applied to `Φ.symm`) reduces the
  claim to `dΨ q ≠ -μ • d(φ' ∘ Φ) q`, which
  `SymplecticGeometry.IsHolomorphicToOrderAlongCore.exists_isOpen_fderiv_ne_neg_smul_comp`
  gives on an open `G` around the core, away from `0`;
* where `f = θ'` near `x` and `x ∈ W₀`, the claim is that `dθ'` is not a nonpositive multiple of
  `dφ'` on `W₀`, which
  `SymplecticGeometry.exists_isOpen_mfderiv_ne_neg_smul_of_near_segments` gives on an open set
  around the attaching sphere, if `W₀` is taken inside it.

The second result reads this for `S = A * h ∘ f - b` with `A > 0` and `h' > 0`, whose
differential `A * h' (f x) • df` is then a positive multiple of `df`, so that
`SymplecticGeometry.mvfderiv_comp_ne_neg_smul`, for the outer map `t ↦ A * h t - b`, reduces it
to the first. Where a smoothed
maximum of `φ'` and `S` has a critical point at which the two functions are close,
`SymplecticGeometry.mem_criticalPoints_or_of_mem_criticalPoints_smoothedMax` gives such an
opposite differential, so this excludes those critical points.

## Main results

* `SymplecticGeometry.mfderiv_ne_neg_smul_of_eventuallyEq_or_comp_symm`: `df x` is not
  `-μ • dφ' x` for `μ > 0`.
* `SymplecticGeometry.mvfderiv_comp_ne_neg_smul_of_eventuallyEq_or_comp_symm`: the same for
  `y ↦ A * h (f y) - b`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Theorem 8.5 and Proposition 3.26
-/

public section

open Manifold Set Filter
open scoped ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **No opposite differentials over the band.** Let `Φ : V → M` be a partial diffeomorphism,
and `f`, `θ'`, `φ`, `φ' : M → ℝ`, `Ψ : V → ℝ`, with:

* near every `x` with `f x < c`, either `f = θ'`, or `x ∈ Φ '' H` and `f = (1 + Ψ) ∘ Φ.symm`;
* `θ' = φ` near every point off `W₀`;
* `dφ x ≠ -μ • dφ' x` for `μ ≥ 0` wherever `φ x ∈ [-δ₁, δ₁]`;
* `Φ '' H ⊆ Φ '' G` with `G ⊆ Φ.source`, and `dΨ p ≠ -μ • d(φ' ∘ Φ) p` for `μ > 0` at every
  `p ∈ G` other than `0`;
* `dθ' x ≠ -μ • dφ' x` for `μ ≥ 0` at every `x ∈ W₀`.

Then at every `x ≠ Φ 0` with `f x < c` and `f x ∈ [-δ₁, δ₁]`, `df x ≠ -μ • dφ' x` for `μ > 0`. -/
theorem mfderiv_ne_neg_smul_of_eventuallyEq_or_comp_symm
    {Φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V M ∞} {f θ' φ φ' : M → ℝ} {Ψ : V → ℝ}
    {H G : Set V} {W₀ : Set M} {c δ₁ : ℝ}
    (hc : ∀ x, f x < c → f =ᶠ[𝓝 x] θ' ∨
      x ∈ Φ '' H ∧ f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm)
    (hθ' : ∀ x ∉ W₀, θ' =ᶠ[𝓝 x] φ)
    (hφ : ∀ x, φ x ∈ Icc (-δ₁) δ₁ → ∀ μ : ℝ, 0 ≤ μ →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x)
    (hHG : Φ '' H ⊆ Φ '' G) (hG : G ⊆ Φ.source)
    (hΨ : ∀ p ∈ G, p ≠ 0 → ∀ μ : ℝ, 0 < μ → fderiv ℝ Ψ p ≠ -μ • fderiv ℝ (φ' ∘ Φ) p)
    (hW₀ : ∀ x ∈ W₀, ∀ μ : ℝ, 0 ≤ μ →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) θ' x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x)
    {x : M} (hxc : f x < c) (hxδ : f x ∈ Icc (-δ₁) δ₁) (hx0 : x ≠ Φ 0) {μ : ℝ} (hμ : 0 < μ) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x := by
  rcases hc x hxc with hfθ | ⟨hxH, hfΨ⟩
  · rw [hfθ.mfderiv_eq]
    by_cases hxW : x ∈ W₀
    · exact hW₀ x hxW μ hμ.le
    · -- Off `W₀`, `f = θ' = φ` near `x`.
      have hfφ := hfθ.trans (hθ' x hxW)
      rw [← hfθ.mfderiv_eq, hfφ.mfderiv_eq]
      exact hφ x (hfφ.eq_of_nhds ▸ hxδ) μ hμ.le
  · obtain ⟨q, hqG, rfl⟩ := hHG hxH
    have hq := hG hqG
    -- Near `q`, `f ∘ Φ = 1 + Ψ`, since `Φ.symm ∘ Φ` is the identity near `q`.
    have hfΦ : f ∘ Φ =ᶠ[𝓝 q] fun p ↦ 1 + Ψ p := by
      filter_upwards [((Φ.mdifferentiableAt (by simp) hq).continuousAt).eventually hfΨ,
        Φ.open_source.mem_nhds hq] with p hp hps
      rw [Function.comp_apply, hp, Function.comp_apply,
        ← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv hps]
    intro heq
    apply hΨ q hqG (by rintro rfl; exact hx0 rfl) μ hμ
    have hq' : q ∈ Φ.symm.target := by simpa using hq
    -- The chain rule through `Φ`, read as `Φ.symm.symm`.
    have hchain (g : M → ℝ) := Φ.symm.fderiv_comp_symm (G := ℝ) (by simp) g hq'
    simp only [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_symm] at hchain
    rw [← fderiv_const_add 1, ← hfΦ.fderiv_eq, hchain f, hchain φ']
    -- The tangent spaces of `ℝ` at the two values are not syntactically equal, so the equality
    -- of differentials on `M` is applied pointwise.
    exact ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun heq _

/-- **No opposite differentials over the band, for a reparametrization of `f`.** Under the
hypotheses of `mfderiv_ne_neg_smul_of_eventuallyEq_or_comp_symm`, let `f` be differentiable at
`x`, `A > 0`, and `h : ℝ → ℝ` differentiable at `f x` with `h' (f x) > 0`. Then the differential
of `y ↦ A * h (f y) - b` at `x` is not `-μ • dφ' x` for `μ > 0`. -/
theorem mvfderiv_comp_ne_neg_smul_of_eventuallyEq_or_comp_symm
    {Φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V M ∞} {f θ' φ φ' : M → ℝ} {Ψ : V → ℝ}
    {H G : Set V} {W₀ : Set M} {c δ₁ : ℝ}
    (hc : ∀ x, f x < c → f =ᶠ[𝓝 x] θ' ∨
      x ∈ Φ '' H ∧ f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm)
    (hθ' : ∀ x ∉ W₀, θ' =ᶠ[𝓝 x] φ)
    (hφ : ∀ x, φ x ∈ Icc (-δ₁) δ₁ → ∀ μ : ℝ, 0 ≤ μ →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x)
    (hHG : Φ '' H ⊆ Φ '' G) (hG : G ⊆ Φ.source)
    (hΨ : ∀ p ∈ G, p ≠ 0 → ∀ μ : ℝ, 0 < μ → fderiv ℝ Ψ p ≠ -μ • fderiv ℝ (φ' ∘ Φ) p)
    (hW₀ : ∀ x ∈ W₀, ∀ μ : ℝ, 0 ≤ μ →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) θ' x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x)
    {x : M} (hxc : f x < c) (hxδ : f x ∈ Icc (-δ₁) δ₁) (hx0 : x ≠ Φ 0)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x) {h : ℝ → ℝ} (hh : DifferentiableAt ℝ h (f x))
    (hh' : 0 < deriv h (f x)) {A : ℝ} (hA : 0 < A) (b : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ A * h (f y) - b) x ≠ -μ • mvfderiv 𝓘(ℝ, E) φ' x := by
  refine mvfderiv_comp_ne_neg_smul (g := fun t ↦ A * h t - b) hf ((hh.const_mul A).sub_const b)
    (by simpa using mul_pos hA hh') (fun ν hν heq ↦ ?_) hμ
  refine mfderiv_ne_neg_smul_of_eventuallyEq_or_comp_symm hc hθ' hφ hHG hG hΨ hW₀ hxc hxδ hx0 hν
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv := DFunLike.congr_fun heq v
  rw [smul_apply, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hv
  -- `hv` is the goal read in `ℝ`: the two sides of the goal lie in the tangent spaces of `ℝ` at
  -- `f x` and at `φ' x`, which are `ℝ` by definition but differ syntactically.
  exact hv

end SymplecticGeometry

end
