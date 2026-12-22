/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear maps that keep a cone map graphs to graphs

On a product `Eₛ × Eᵤ` of normed spaces, consider the cone of vectors `v` with
`‖v.1‖ ≤ S ‖v.2‖`. The graph `{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` lies
in this cone. This file shows that, when `Eᵤ` is finite-dimensional, a continuous linear map of
`Eₛ × Eᵤ` that keeps the cone, and sends no vector `v` of it with `v.2 ≠ 0` to one whose second
component vanishes, maps such a graph onto the graph of another linear map of norm at most `S`.
This is the linear step of the graph transform in the λ-lemma.

## Main results

* `ContinuousLinearMap.exists_nnnorm_le_and_map_range_prod_eq`: such a map sends the graph
  `LinearMap.range (τ.prod id)` of `τ` with `‖τ‖₊ ≤ S` onto the graph of some `τ'` with
  `‖τ'‖₊ ≤ S`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ]
  [NormedSpace ℝ Eᵤ]

/-- Let `Eᵤ` be finite-dimensional, and let `D` be a linear map of `Eₛ × Eᵤ` that maps the cone
`‖v.1‖ ≤ S ‖v.2‖` into itself and sends no vector of that cone with `v.2 ≠ 0` to one with
`(D v).2 = 0`. Then `D` maps the graph `{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with
`‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S`. -/
theorem exists_nnnorm_le_and_map_range_prod_eq [FiniteDimensional ℝ Eᵤ] {S : ℝ≥0}
    (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)
    (hD₁ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → ‖(D v).1‖ ≤ S * ‖(D v).2‖)
    (hD₂ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → (D v).2 = 0 → v.2 = 0)
    {τ : Eᵤ →L[ℝ] Eₛ} (hτ : ‖τ‖₊ ≤ S) :
    ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
  set L := D ∘L τ.prod (.id ℝ Eᵤ)
  have hcone (u : Eᵤ) : ‖(τ.prod (.id ℝ Eᵤ) u).1‖ ≤ S * ‖(τ.prod (.id ℝ Eᵤ) u).2‖ := by
    simpa using τ.le_of_opNorm_le (by exact_mod_cast hτ) u
  -- The unstable part `A` of `L` is injective, hence a linear equivalence `e` of `Eᵤ`.
  set A := ContinuousLinearMap.snd ℝ Eₛ Eᵤ ∘L L
  have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu ↦ by
    simpa [A, L] using hD₂ _ (hcone u) (by simpa [A, L] using hu)
  set e : Eᵤ ≃L[ℝ] Eᵤ := (LinearEquiv.ofInjectiveEndo (A : Eᵤ →ₗ[ℝ] Eᵤ) hA).toContinuousLinearEquiv
  have he (u : Eᵤ) : e u = (L u).2 := by simp [e, A]
  set τ' := (ContinuousLinearMap.fst ℝ Eₛ Eᵤ ∘L L) ∘L (e.symm : Eᵤ →L[ℝ] Eᵤ)
  refine ⟨τ', ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine τ'.opNorm_le_bound S.coe_nonneg fun w ↦ ?_
    calc ‖τ' w‖ = ‖(L (e.symm w)).1‖ := by simp [τ']
      _ ≤ S * ‖(L (e.symm w)).2‖ := hD₁ _ (hcone (e.symm w))
      _ = S * ‖w‖ := by rw [← he, e.apply_symm_apply]
  · have hL : (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) =
        (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (e : Eᵤ →ₗ[ℝ] Eᵤ) := by
      ext u
      · simp [τ', L]
      · simp [he, L]
    rw [← LinearMap.range_comp, hL,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.toLinearEquiv)]

end ContinuousLinearMap

end
