/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Attachment
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Symplectic.Liouville.TimeChange

/-!
# A compact domain of a Stein manifold as a sublevel of the Stein function

Let `M` be a complex manifold modelled on `E` and `φ` a smooth function on `M` whose Liouville
data `(ω_φ, X_φ, φ)` form a Weinstein structure, where `λ_φ = -dφ ∘ J`, `ω_φ = dλ_φ` and
`X_φ = dCLiouvilleField φ`. Let `ρ` be a smooth function whose zero level is crossed upwards by
`X_φ` (`0 < dρ(X_φ)` there), with every critical point of `φ` in `{ρ < 0}`, and let `v` be a
value above `φ` on `{ρ ≤ 0}`. This file moves the domain `{ρ ≤ 0}` onto the sublevel `{φ ≤ v}` by
a time change `Ψ x = Φ (τ x) x` along the flow `Φ` of `X_φ`, carrying `ρ ⁻¹' {0}` onto the level
`φ ⁻¹' {v}`, and computes `Ψ^* λ_φ = e^τ λ_φ`.

The move is
`SymplecticGeometry.IsWeinsteinStructure.exists_diffeomorph_image_sublevel_eq_image_level_eq`
(`Weinstein/Handle/Attachment.lean`), for `g = ρ` and `b = v`. The pullback is the time-change
formula `TauCeti.mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq`
(`Liouville/TimeChange.lean`), since `ι_{X_φ} ω_φ = λ_φ`
(`SymplecticGeometry.interior_dCLiouvilleField`) and `dλ_φ = ω_φ`.

This is the first step of Giroux's proof of Corollary 18 [Giroux2017], which makes the boundary of
a Weinstein domain inside a Stein manifold a regular level of a strictly plurisubharmonic
function.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_diffeomorph_image_sublevel_eq_mpullback_eq`:
  the time change `Ψ`, with `0 < 1 + dτ(X_φ)`, `Ψ '' {ρ ≤ 0} = {φ ≤ v}`,
  `Ψ '' (ρ ⁻¹' {0}) = φ ⁻¹' {v}` and `Ψ^* λ_φ = e^τ λ_φ` at every point.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Corollary 18.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.1.
-/

public section

open Set TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

namespace IsWeinsteinStructure

/-- **A domain transverse to the Liouville field of `φ` is moved onto a sublevel of `φ`.** Let
`(ω_φ, X_φ, φ)` be a Weinstein structure, with `λ_φ = -dφ ∘ J`, `ω_φ = dλ_φ` and flow `Φ`, and
let `ρ` be smooth with `0 < dρ(X_φ)` on `ρ ⁻¹' {0}`, every critical point of `φ` in `{ρ < 0}`, and
`φ < v` on `{ρ ≤ 0}`. Then there are a smooth, nonnegative, compactly supported `τ` with
`0 < 1 + dτ(X_φ)` everywhere and a diffeomorphism `Ψ x = Φ (τ x) x` of `M` that carries
`{ρ ≤ 0}` onto `{φ ≤ v}` and `ρ ⁻¹' {0}` onto `φ ⁻¹' {v}`, and pulls `λ_φ` back to `e^τ λ_φ`. -/
theorem exists_diffeomorph_image_sublevel_eq_mpullback_eq {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hW : IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) (dCLiouvilleField φ) φ)
    {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hρ : ∀ x, ρ x = 0 → 0 < mvfderiv 𝓘(ℝ, E) ρ x (dCLiouvilleField φ x))
    (hc : criticalPoints 𝓘(ℝ, E) φ ⊆ ρ ⁻¹' Iio 0) {v : ℝ} (hv : ∀ x, ρ x ≤ 0 → φ x < v) :
    ∃ τ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) τ ∧ (∀ x, 0 ≤ τ x) ∧ HasCompactSupport τ ∧
      (∀ x, 0 < 1 + mvfderiv 𝓘(ℝ, E) τ x (dCLiouvilleField φ x)) ∧
      ∃ Ψ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        (∀ x, Ψ x = hW.flow (τ x) x) ∧
        Ψ '' (ρ ⁻¹' Iic 0) = φ ⁻¹' Iic v ∧ Ψ '' (ρ ⁻¹' {0}) = φ ⁻¹' {v} ∧
        ∀ x, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ
            ((ofComplexManifold E M).covectorComplexStructure
              (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x =
          Real.exp (τ x) • ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))).val x := by
  obtain ⟨τ, hτ, hτ0, hτc, hpos, Ψ, hΨ, hΨK, hΨL⟩ :=
    hW.exists_diffeomorph_image_sublevel_eq_image_level_eq (g := ρ) ρ.contMDiff hρ hc hv
  have hIic (h : M → ℝ) (c : ℝ) : h ⁻¹' Iic c = {x | h x ≤ c} := by
    ext
    simp
  have hsing (h : M → ℝ) (c : ℝ) : h ⁻¹' {c} = {x | h x = c} := by
    ext
    simp
  refine ⟨τ, hτ, hτ0, hτc, hpos, Ψ, hΨ, by rwa [hIic, hIic], by rwa [hsing, hsing], fun x ↦ ?_⟩
  set lφ := (ofComplexManifold E M).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))
  -- `λ_φ = ι_{X_φ} ω_φ`, so the time-change formula applies to it.
  have hl : RoughForm.interior (dCLiouvilleField φ) (mextDerivₗ 𝓘(ℝ, E) 1 lφ).val = lφ.val :=
    interior_dCLiouvilleField φ hW.isSymplectic.isNondegenerate
  have hΨf : ⇑Ψ = fun z ↦ hW.flow (τ z) z := funext hΨ
  rw [hΨf, flow_def, ← hl]
  exact mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq _
    (hl ▸ lφ.contMDiff.mdifferentiable (by simp)) hW.mextDeriv_interior rfl _
    (hτ.mdifferentiableAt (by simp))

end IsWeinsteinStructure

end SymplecticGeometry

end
