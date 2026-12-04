/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Smoothing
import TauCeti.Geometry.Manifold.Morse.ScalarComposition

/-!
# The critical points of the glued function of the relative surrounding

Let `D'` be open with closure in an open set `D`, let `φ'` be differentiable on `D`, and let
`S = g ∘ f` for a differentiable `f : M → ℝ` and a strictly increasing differentiable
`g : ℝ → ℝ` with nowhere vanishing derivative, with `φ' + ε₀ < S` on the frontier of `D'`. The
glued function `ψ'` equals `smoothedMax ε₀ φ' S` on `D'` and `S` off `D'`. In the relative
surrounding, `g t = A * h t - 2 * ε₀` for the reparametrization `h` of the surrounding and a
large `A > 0`, and the level of interest is `c₀ = g δ''`.

By `SymplecticGeometry.mem_criticalPoints_or_of_mem_criticalPoints_piecewise_smoothedMax`, a
critical point of `ψ'` is a critical point of `φ'` in `D'` where `φ'` dominates, a critical point
of `S` where `ψ' = S`, or a point of the band `{|S - φ'| < ε₀}` in `D'` at which `dS` is a
negative multiple of `dφ'`. This file excludes or locates each kind:

* a critical point of `φ'` in `D` is a given point `p₀` or lies in `{φ < 0}`, where `φ' = φ`, so
  that it is a critical point of `φ`;
* a critical point of `S` with `S ≤ c₀` is one of `f` with `f ≤ δ''` (as `g' ≠ 0` and `g` is
  strictly increasing), hence `p₀` or a critical point of `φ` near which `f = φ`, and as `φ` has
  no critical value in `[0, δ'']`, one with `φ < 0`;
* the band holds no such point other than `p₀`, by hypothesis (which
  `SymplecticGeometry.mvfderiv_comp_ne_neg_smul_of_eventuallyEq_or_comp_symm` gives in the
  application).

The critical points of `φ` in `{φ < 0}` lie off `U`, where `ψ' = κ ∘ φ` near them. When `ψ'`
is below `c₀` at `p₀` and `κ` is below `c₀` on `(-∞, 0)`, it follows that `c₀` is a regular value
of `ψ'`.

## Main results

* `SymplecticGeometry.eq_or_mem_criticalPoints_of_mem_criticalPoints_piecewise_smoothedMax`: a
  critical point `x` of `ψ'` with `ψ' x ≤ c₀` is `p₀`, or lies off `U` and is a critical point of
  `φ` with `φ x < 0` near which `ψ' = κ ∘ φ`.
* `SymplecticGeometry.isRegularValue_piecewise_smoothedMax`: `c₀` is then a regular value of
  `ψ'`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Theorem 8.5 and Proposition 3.26
-/

public section

open Set Filter TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ φ' f : M → ℝ} {g κ : ℝ → ℝ} {D D' U : Set M} [∀ y, Decidable (y ∈ D')] {p₀ : M}
  {ε₀ δ'' : ℝ}

/-- **The critical points of the glued function below the level `g δ''`.** Let `D'` be open
with closure in an open set `D`, `φ` continuous, `φ'` differentiable on `D` with `φ' = φ` on
`{φ ≤ 0}`, `f` differentiable, and `g : ℝ → ℝ` strictly increasing and differentiable with
`g' ≠ 0`, with `φ' + ε₀ < g ∘ f` on the frontier of `D'` and `ε₀ > 0`. Let
`ψ'` be `smoothedMax ε₀ φ' (g ∘ f)` on `D'` and `g ∘ f` off `D'`. Suppose that

* every critical point of `φ'` in `D` is `p₀` or lies in `{φ < 0}`;
* every critical point `x` of `f` with `f x ≤ δ''` is `p₀`, or a critical point of `φ` near
  which `f = φ`;
* `φ` has no critical point in `φ ⁻¹' Icc 0 δ''`;
* at every `x ∈ D'` other than `p₀` with `|g (f x) - φ' x| < ε₀`, the differential of `g ∘ f` is
  not `-μ` times that of `φ'`, for `μ > 0`;
* `U` contains no critical point of `φ` in `{φ < 0}`, and `ψ' = κ ∘ φ` near every point off
  `U` at which `φ < 0`.

Then every critical point `x` of `ψ'` with `ψ' x ≤ g δ''` is `p₀`, or lies off `U` and is a
critical point of `φ` with `φ x < 0` near which `ψ' = κ ∘ φ`. -/
theorem eq_or_mem_criticalPoints_of_mem_criticalPoints_piecewise_smoothedMax (hε₀ : 0 < ε₀)
    (hD : IsOpen D) (hD' : IsOpen D') (hDD' : closure D' ⊆ D) (hφ : Continuous φ)
    (hφ' : MDifferentiableOn I 𝓘(ℝ) φ' D) (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : StrictMono g) (hgd : Differentiable ℝ g) (hg' : ∀ t, deriv g t ≠ 0)
    (hfr : ∀ x ∈ frontier D', φ' x + ε₀ < g (f x)) (hφ'φ : EqOn φ' φ (φ ⁻¹' Iic 0))
    (hφ'c : ∀ x ∈ D, x ∈ criticalPoints I φ' → x = p₀ ∨ φ x < 0)
    (hfc : ∀ x ∈ criticalPoints I f, f x ≤ δ'' →
      x = p₀ ∨ x ∈ criticalPoints I φ ∧ f =ᶠ[𝓝 x] φ)
    (hφc : criticalPoints I φ ∩ φ ⁻¹' Icc 0 δ'' = ∅)
    (hband : ∀ x ∈ D', x ≠ p₀ → |g (f x) - φ' x| < ε₀ → ∀ μ : ℝ, 0 < μ →
      mvfderiv I (g ∘ f) x ≠ -μ • mvfderiv I φ' x)
    (hU : Disjoint U (criticalPoints I φ ∩ φ ⁻¹' Iio 0))
    (hκ : ∀ x ∉ U, φ x < 0 →
      D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (f y))) (g ∘ f) =ᶠ[𝓝 x] κ ∘ φ)
    {x : M} (hx : x ∈ criticalPoints I
      (D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (f y))) (g ∘ f)))
    (hxc : D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (f y))) (g ∘ f) x ≤ g δ'') :
    x = p₀ ∨ x ∉ U ∧ x ∈ criticalPoints I φ ∧ φ x < 0 ∧
      D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (f y))) (g ∘ f) =ᶠ[𝓝 x] κ ∘ φ := by
  -- A critical point of `φ` in `{φ < 0}` lies off `U`, where `ψ' = κ ∘ φ` near it.
  have hneg : ∀ y ∈ criticalPoints I φ, φ y < 0 → y = p₀ ∨ y ∉ U ∧ y ∈ criticalPoints I φ ∧
      φ y < 0 ∧
      D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (f y))) (g ∘ f) =ᶠ[𝓝 y] κ ∘ φ := by
    intro y hy hφy
    have hyU : y ∉ U := fun hyU ↦ hU.ne_of_mem hyU ⟨hy, hφy⟩ rfl
    exact .inr ⟨hyU, hy, hφy, hκ y hyU hφy⟩
  -- A critical point of `g ∘ f` below `g δ''` is `p₀` or a critical point of `φ` in `{φ < 0}`.
  have hS : ∀ y ∈ criticalPoints I (g ∘ f), g (f y) ≤ g δ'' →
      y = p₀ ∨ y ∈ criticalPoints I φ ∧ φ y < 0 := by
    intro y hy hle
    rw [mem_criticalPoints_scalar_comp_iff (hf y) (hg' _)] at hy
    rcases hfc y hy (hg.le_iff_le.1 hle) with h | ⟨hφy, hfφ⟩
    · exact .inl h
    refine .inr ⟨hφy, lt_of_not_ge fun h0 ↦ hφc.subset ⟨hφy, h0, ?_⟩⟩
    rw [← hfφ.eq_of_nhds]
    exact hg.le_iff_le.1 hle
  rcases mem_criticalPoints_or_of_mem_criticalPoints_piecewise_smoothedMax hε₀ hD hD' hDD' hφ'
      (fun y ↦ (hgd (f y)).comp_mdifferentiableAt (hf y)) hfr hx with
    ⟨-, heq, hxS⟩ | ⟨hxD', ⟨hxφ', -⟩ | ⟨hxS, hle⟩ | ⟨hband', μ, hμ, hdS⟩⟩
  · rcases hS x hxS (heq.eq_of_nhds.symm.trans_le hxc) with h | ⟨hφx, hφx'⟩
    · exact .inl h
    · exact hneg x hφx hφx'
  · rcases hφ'c x (hDD' (subset_closure hxD')) hxφ' with h | hφx
    · exact .inl h
    -- Near `x`, `φ < 0`, so `φ' = φ` there.
    have heq : φ' =ᶠ[𝓝 x] φ := by
      filter_upwards [(hφ.isOpen_preimage _ isOpen_Iio).mem_nhds hφx] with y hy
      exact hφ'φ (le_of_lt hy)
    exact hneg x (heq.mem_criticalPoints_iff.1 hxφ') hφx
  · rw [piecewise_eq_of_mem _ _ _ hxD', smoothedMax_eq_right (b := g (f x)) hε₀ hle] at hxc
    rcases hS x hxS hxc with h | ⟨hφx, hφx'⟩
    · exact .inl h
    · exact hneg x hφx hφx'
  · by_contra hne
    exact hband x hxD' (fun h ↦ hne (.inl h)) (by rwa [abs_sub_comm]) μ hμ hdS

/-- **The level `g δ''` is regular for the glued function.** Under the hypotheses of
`eq_or_mem_criticalPoints_of_mem_criticalPoints_piecewise_smoothedMax`, if moreover the glued
function `ψ'` is below `g δ''` at `p₀`, and `κ y < g δ''` for every `y < 0`, then `g δ''` is a
regular value of `ψ'`. -/
theorem isRegularValue_piecewise_smoothedMax (hε₀ : 0 < ε₀)
    (hD : IsOpen D) (hD' : IsOpen D') (hDD' : closure D' ⊆ D) (hφ : Continuous φ)
    (hφ' : MDifferentiableOn I 𝓘(ℝ) φ' D) (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : StrictMono g) (hgd : Differentiable ℝ g) (hg' : ∀ t, deriv g t ≠ 0)
    (hfr : ∀ x ∈ frontier D', φ' x + ε₀ < g (f x)) (hφ'φ : EqOn φ' φ (φ ⁻¹' Iic 0))
    (hφ'c : ∀ x ∈ D, x ∈ criticalPoints I φ' → x = p₀ ∨ φ x < 0)
    (hfc : ∀ x ∈ criticalPoints I f, f x ≤ δ'' →
      x = p₀ ∨ x ∈ criticalPoints I φ ∧ f =ᶠ[𝓝 x] φ)
    (hφc : criticalPoints I φ ∩ φ ⁻¹' Icc 0 δ'' = ∅)
    (hband : ∀ x ∈ D', x ≠ p₀ → |g (f x) - φ' x| < ε₀ → ∀ μ : ℝ, 0 < μ →
      mvfderiv I (g ∘ f) x ≠ -μ • mvfderiv I φ' x)
    (hU : Disjoint U (criticalPoints I φ ∩ φ ⁻¹' Iio 0))
    (hκ : ∀ x ∉ U, φ x < 0 →
      D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (f y))) (g ∘ f) =ᶠ[𝓝 x] κ ∘ φ)
    (hp₀ : D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (f y))) (g ∘ f) p₀ < g δ'')
    (hκc : ∀ y < 0, κ y < g δ'') :
    IsRegularValue I 𝓘(ℝ)
      (D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (f y))) (g ∘ f)) (g δ'') := by
  rw [isRegularValue_iff_notMem_image_criticalPoints]
  rintro ⟨x, hx, hxc⟩
  rcases eq_or_mem_criticalPoints_of_mem_criticalPoints_piecewise_smoothedMax hε₀ hD hD' hDD'
      hφ hφ' hf hg hgd hg' hfr hφ'φ hφ'c hfc hφc hband hU hκ hx hxc.le with rfl | ⟨-, -, hφx, hκx⟩
  · exact hp₀.ne hxc
  · rw [hκx.eq_of_nhds] at hxc
    exact (hκc _ hφx).ne hxc

end SymplecticGeometry

end
