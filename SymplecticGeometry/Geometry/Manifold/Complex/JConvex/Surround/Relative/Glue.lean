/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Smoothing

/-!
# The glued function of the surrounding relative to a Stein germ

Let `φ` be a function on a complex manifold `M`, `D'` an open set, and
`S y = A * h (f y) - 2 * ε₀` with `A > 0`, `ε₀ > 0` and `h` strictly increasing. This file studies
the function `ψ'` equal to `smoothedMax ε₀ (φ y) (S y)` on `D'` and to `S` off `D'`, at levels
`c₀ = A * h δ - 2 * ε₀`. Since the smoothed maximum lies above `S`, `ψ' ≤ c₀` forces `f ≤ δ`.
Hence:

* `SymplecticGeometry.le_of_piecewise_smoothedMax_mul_sub_two_mul_le`: `ψ' x ≤ c₀` gives
  `f x ≤ δ`;
* `SymplecticGeometry.isCompact_piecewise_smoothedMax_mul_sub_two_mul_le`: if `ψ'` is continuous
  and `f ⁻¹' Iic δ` is compact, then so is `{ψ' ≤ c₀}`;
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_mul_sub_two_mul`:
  if `φ` is strictly plurisubharmonic on `D'` and `S` at the points of `{f ≤ δ}`, then `ψ'` is
  strictly plurisubharmonic at every point of `{ψ' ≤ c₀}`.

That `ψ'` is smooth is `SymplecticGeometry.contMDiff_piecewise_smoothedMax`, and that it agrees
with `φ` on an open set containing the points of `D'` where `S + ε₀ < φ` is
`SymplecticGeometry.exists_isOpen_eqOn_piecewise_smoothedMax_left`. The constant `A` comes from
`SymplecticGeometry.exists_pos_mul_lt_and_mul_sub_two_mul_lt`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proofs of Proposition 3.26 and Theorem 8.5.
-/

public section

open Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti

section Level

variable {X : Type*} {φ f : X → ℝ} {h : ℝ → ℝ} {D' : Set X} [∀ y, Decidable (y ∈ D')]
  {ε₀ A δ : ℝ}

/-- Let `ε₀ > 0`, `A > 0` and `h` strictly increasing, and let `ψ'` equal
`smoothedMax ε₀ φ S` on `D'` and `S` off `D'`, with `S y = A * h (f y) - 2 * ε₀`. If
`ψ' x ≤ A * h δ - 2 * ε₀`, then `f x ≤ δ`. -/
theorem le_of_piecewise_smoothedMax_mul_sub_two_mul_le (hε₀ : 0 < ε₀) (hA : 0 < A)
    (hh : StrictMono h) {x : X}
    (hx : D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (A * h (f y) - 2 * ε₀))
      (fun y ↦ A * h (f y) - 2 * ε₀) x ≤ A * h δ - 2 * ε₀) : f x ≤ δ := by
  have hS : A * h (f x) - 2 * ε₀ ≤ D'.piecewise
      (fun y ↦ smoothedMax ε₀ (φ y) (A * h (f y) - 2 * ε₀)) (fun y ↦ A * h (f y) - 2 * ε₀) x := by
    by_cases hxD : x ∈ D' <;> simp [hxD, le_smoothedMax_right hε₀]
  exact hh.le_iff_le.1 (le_of_mul_le_mul_left (by linarith) hA)

/-- Let `ε₀ > 0`, `A > 0` and `h` strictly increasing, and let `ψ'` equal
`smoothedMax ε₀ φ S` on `D'` and `S` off `D'`, with `S y = A * h (f y) - 2 * ε₀`. If `ψ'` is
continuous and `f ⁻¹' Iic δ` is compact, then `{x | ψ' x ≤ A * h δ - 2 * ε₀}` is compact. -/
theorem isCompact_piecewise_smoothedMax_mul_sub_two_mul_le [TopologicalSpace X]
    (hε₀ : 0 < ε₀) (hA : 0 < A) (hh : StrictMono h)
    (hψ : Continuous (D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (A * h (f y) - 2 * ε₀))
      (fun y ↦ A * h (f y) - 2 * ε₀)))
    (hf : IsCompact (f ⁻¹' Iic δ)) :
    IsCompact {x | D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (A * h (f y) - 2 * ε₀))
      (fun y ↦ A * h (f y) - 2 * ε₀) x ≤ A * h δ - 2 * ε₀} :=
  hf.of_isClosed_subset (isClosed_le hψ continuous_const)
    fun _ hx ↦ le_of_piecewise_smoothedMax_mul_sub_two_mul_le hε₀ hA hh hx

end Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {n : ℕ∞} {φ f : M → ℝ} {h : ℝ → ℝ} {D D' : Set M} [∀ y, Decidable (y ∈ D')] {ε₀ A δ : ℝ}

/-- Let `φ` be `C^n` (`n ≥ 2`) on an open set `D` and strictly plurisubharmonic on an open
`D'` with closure in `D`. Let `S y = A * h (f y) - 2 * ε₀`, with `f` and `h` `C^n`, `h` strictly
increasing, `A > 0` and `ε₀ > 0`, be strictly plurisubharmonic at the points where `f ≤ δ`, and
let `φ + ε₀ < S` on the frontier of `D'`. Then the function equal to `smoothedMax ε₀ φ S` on
`D'` and to `S` off `D'` is strictly plurisubharmonic at every point where it is at most
`A * h δ - 2 * ε₀`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_mul_sub_two_mul
    (hn : 2 ≤ n) (hε₀ : 0 < ε₀) (hA : 0 < A) (hD : IsOpen D) (hD' : IsOpen D')
    (hDD' : closure D' ⊆ D) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) n φ D)
    (hφD : ∀ x ∈ D', IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hhd : ContDiff ℝ n h) (hh : StrictMono h) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n f)
    (hSf : ∀ x, f x ≤ δ →
      IsManifoldStrictlyPlurisubharmonicAt E (fun y ↦ A * h (f y) - 2 * ε₀) x)
    (hfr : ∀ x ∈ frontier D', φ x + ε₀ < A * h (f x) - 2 * ε₀) {x : M}
    (hx : D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (A * h (f y) - 2 * ε₀))
      (fun y ↦ A * h (f y) - 2 * ε₀) x ≤ A * h δ - 2 * ε₀) :
    IsManifoldStrictlyPlurisubharmonicAt E
      (D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (A * h (f y) - 2 * ε₀))
        (fun y ↦ A * h (f y) - 2 * ε₀)) x :=
  isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax hn hε₀ hD hD' hDD' hφ hφD
    (((contDiff_const.mul hhd).sub contDiff_const).comp_contMDiff hf) hfr
    (hSf x (le_of_piecewise_smoothedMax_mul_sub_two_mul_le hε₀ hA hh hx))

end SymplecticGeometry

end
