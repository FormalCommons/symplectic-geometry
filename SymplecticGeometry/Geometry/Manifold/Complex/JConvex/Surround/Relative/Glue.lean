/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Smoothing

/-!
# The glued function of the surrounding relative to a Stein germ

Let `φ` be a function on a complex manifold `M`, `D'` an open set, `f : M → ℝ`, and
`g : ℝ → ℝ` strictly increasing. This file studies the function `ψ'` equal to
`smoothedMax ε₀ (φ y) (g (f y))` on `D'` and to `g ∘ f` off `D'`, at the level `g δ`. In the
surrounding, `g t = A * h t - 2 * ε₀` with `A > 0` and `h` strictly increasing, which is strictly
increasing by `StrictMono.const_mul` and `StrictMono.add_const`. Since `g` is strictly
increasing, `g (f x) ≤ g δ` means `f x ≤ δ`, so the general facts on the sublevel sets of such a
gluing (`SymplecticGeometry.isCompact_piecewise_smoothedMax_le` and
`SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_of_le`) give:

* `SymplecticGeometry.isCompact_piecewise_smoothedMax_comp_le`: if `ψ'` is continuous and
  `f ⁻¹' Iic δ` is compact, then so is `{ψ' ≤ g δ}`;
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_comp`: if `φ` is
  strictly plurisubharmonic at the points of `{ψ' ≤ g δ}` in `D'` and `g ∘ f` at the points of
  `{f ≤ δ}`, then `ψ'` is strictly plurisubharmonic at every point of `{ψ' ≤ g δ}`.

That `ψ'` is smooth is `SymplecticGeometry.contMDiff_piecewise_smoothedMax`, and that it agrees
with `φ` on an open set containing the points of `D'` where `g ∘ f + ε₀ < φ` is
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

/-- Let `ε₀ > 0` and `g` be strictly increasing, and let `ψ'` equal `smoothedMax ε₀ φ (g ∘ f)` on
`D'` and `g ∘ f` off `D'`. If `ψ'` is continuous and `f ⁻¹' Iic δ` is compact, then
`{x | ψ' x ≤ g δ}` is compact. -/
theorem isCompact_piecewise_smoothedMax_comp_le {X : Type*} [TopologicalSpace X]
    {φ f : X → ℝ} {g : ℝ → ℝ} {D' : Set X} [∀ y, Decidable (y ∈ D')] {ε₀ δ : ℝ}
    (hε₀ : 0 < ε₀) (hg : StrictMono g)
    (hψ : Continuous (D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (g (f y))) (g ∘ f)))
    (hf : IsCompact (f ⁻¹' Iic δ)) :
    IsCompact {x | D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (g (f y))) (g ∘ f) x ≤ g δ} :=
  isCompact_piecewise_smoothedMax_le hε₀ hψ (by simpa [Set.preimage, hg.le_iff_le] using hf)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {n : ℕ∞} {φ f : M → ℝ} {g : ℝ → ℝ} {D D' : Set M} [∀ y, Decidable (y ∈ D')] {ε₀ δ : ℝ}

/-- Let `φ` be `C^n` (`n ≥ 2`) on an open set `D`, and `D'` be open with closure in `D`. Let `g`
be strictly increasing, let `g ∘ f` be `C^n` and strictly plurisubharmonic at the points where
`f ≤ δ`, and let `φ + ε₀ < g ∘ f` on the frontier of `D'`, with `ε₀ > 0`. Then the function equal
to `smoothedMax ε₀ φ (g ∘ f)` on `D'` and to `g ∘ f` off `D'` is strictly plurisubharmonic at
every point `x` where it is at most `g δ` and at which `φ` is strictly plurisubharmonic if
`x ∈ D'`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_comp
    (hn : 2 ≤ n) (hε₀ : 0 < ε₀) (hD : IsOpen D) (hD' : IsOpen D')
    (hDD' : closure D' ⊆ D) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) n φ D)
    (hg : StrictMono g) (hS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (g ∘ f))
    (hSf : ∀ x, f x ≤ δ → IsManifoldStrictlyPlurisubharmonicAt E (g ∘ f) x)
    (hfr : ∀ x ∈ frontier D', φ x + ε₀ < g (f x)) {x : M}
    (hφD : x ∈ D' → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hx : D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (g (f y))) (g ∘ f) x ≤ g δ) :
    IsManifoldStrictlyPlurisubharmonicAt E
      (D'.piecewise (fun y ↦ smoothedMax ε₀ (φ y) (g (f y))) (g ∘ f)) x :=
  isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_of_le hn hε₀ hD hD' hDD' hφ hS
    hfr (fun y hy ↦ hSf y (hg.le_iff_le.1 hy)) hφD hx

end SymplecticGeometry

end
