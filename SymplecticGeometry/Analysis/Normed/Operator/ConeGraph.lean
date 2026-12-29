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
component vanishes, maps such a graph onto the graph of another linear map of norm at most `S`;
more generally, a map that sends this cone into the cone of slope `S'` maps it onto a graph of
slope at most `S'`.
This is the linear step of the graph transform in the λ-lemma.

## Main definitions

* `ContinuousLinearMap.MapsConeGraphs D S`: the map `D` of `Eₛ × Eᵤ` sends the graph
  `LinearMap.range (τ.prod id)` of every `τ` with `‖τ‖₊ ≤ S` onto the graph of some `τ'` with
  `‖τ'‖₊ ≤ S`.

## Main results

* `ContinuousLinearMap.mapsConeGraphs_def`,
  `ContinuousLinearMap.MapsConeGraphs.exists_map_range_prod_eq`: the predicate unfolded, and
  applied to one `τ`.
* `ContinuousLinearMap.mapsConeGraphs_id`, `ContinuousLinearMap.MapsConeGraphs.comp`: the identity
  has this property, and it passes to composites.
* `ContinuousLinearMap.mapsConeGraphs_of_mapsTo_cone`: a map that keeps the cone, as above, has
  this property.
* `ContinuousLinearMap.exists_map_range_prod_eq_of_mapsTo_cone`: the same with two slopes. A map
  that sends the cone of slope `S` into that of slope `S'`, and sends no vector `v` of the first
  with `v.2 ≠ 0` to one whose second component vanishes, maps the graph of each linear map of norm
  at most `S` onto the graph of one of norm at most `S'`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ]
  [NormedSpace ℝ Eᵤ]

/-- The continuous linear map `D` of `Eₛ × Eᵤ` maps the graph `{(τ u, u)}` of every linear map
`τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S`. -/
def MapsConeGraphs (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ) (S : ℝ≥0) : Prop :=
  ∀ τ : Eᵤ →L[ℝ] Eₛ, ‖τ‖₊ ≤ S → ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S ∧
    Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
      (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
        LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)

theorem mapsConeGraphs_def {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {S : ℝ≥0} :
    D.MapsConeGraphs S ↔ ∀ τ : Eᵤ →L[ℝ] Eₛ, ‖τ‖₊ ≤ S → ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) :=
  (Iff.rfl)

/-- If `D` maps graphs of linear maps of norm at most `S` onto such graphs, then it maps the graph
of a given `τ` with `‖τ‖₊ ≤ S` onto the graph of some `τ'` with `‖τ'‖₊ ≤ S`. -/
theorem MapsConeGraphs.exists_map_range_prod_eq {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {S : ℝ≥0}
    (hD : D.MapsConeGraphs S) {τ : Eᵤ →L[ℝ] Eₛ} (hτ : ‖τ‖₊ ≤ S) :
    ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) :=
  mapsConeGraphs_def.1 hD τ hτ

/-- The identity maps the graph of each linear map of norm at most `S` onto itself. -/
theorem mapsConeGraphs_id (S : ℝ≥0) : MapsConeGraphs (.id ℝ (Eₛ × Eᵤ)) S :=
  mapsConeGraphs_def.2 fun τ hτ ↦ ⟨τ, hτ, by rw [coe_id, Submodule.map_id]⟩

/-- If `D` and `D'` map graphs of linear maps of norm at most `S` onto such graphs, then so does
`D' ∘L D`. -/
theorem MapsConeGraphs.comp {D D' : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {S : ℝ≥0}
    (hD' : MapsConeGraphs D' S) (hD : MapsConeGraphs D S) : MapsConeGraphs (D' ∘L D) S :=
  mapsConeGraphs_def.2 fun τ hτ ↦ by
    obtain ⟨τ₁, hτ₁, h₁⟩ := hD.exists_map_range_prod_eq hτ
    obtain ⟨τ', hτ', h'⟩ := hD'.exists_map_range_prod_eq hτ₁
    exact ⟨τ', hτ', by rw [toLinearMap_comp, Submodule.map_comp, h₁, h']⟩

/-- Let `Eᵤ` be finite-dimensional, and let `D` be a linear map of `Eₛ × Eᵤ` that maps the cone
`‖v.1‖ ≤ S ‖v.2‖` into the cone `‖v.1‖ ≤ S' ‖v.2‖` and sends no vector of the first cone with
`v.2 ≠ 0` to one with `(D v).2 = 0`. Then `D` maps the graph `{(τ u, u)}` of each linear map
`τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S'`. -/
theorem exists_map_range_prod_eq_of_mapsTo_cone [FiniteDimensional ℝ Eᵤ] {S S' : ℝ≥0}
    (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)
    (hD₁ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → ‖(D v).1‖ ≤ S' * ‖(D v).2‖)
    (hD₂ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → (D v).2 = 0 → v.2 = 0)
    {τ : Eᵤ →L[ℝ] Eₛ} (hτ : ‖τ‖₊ ≤ S) :
    ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S' ∧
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
    refine τ'.opNorm_le_bound S'.coe_nonneg fun w ↦ ?_
    calc ‖τ' w‖ = ‖(L (e.symm w)).1‖ := by simp [τ']
      _ ≤ S' * ‖(L (e.symm w)).2‖ := hD₁ _ (hcone (e.symm w))
      _ = S' * ‖w‖ := by rw [← he, e.apply_symm_apply]
  · have hL : (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) =
        (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (e : Eᵤ →ₗ[ℝ] Eᵤ) := by
      ext u
      · simp [τ', L]
      · simp [he, L]
    rw [← LinearMap.range_comp, hL,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.toLinearEquiv)]

/-- Let `Eᵤ` be finite-dimensional, and let `D` be a linear map of `Eₛ × Eᵤ` that maps the cone
`‖v.1‖ ≤ S ‖v.2‖` into itself and sends no vector of that cone with `v.2 ≠ 0` to one with
`(D v).2 = 0`. Then `D` maps the graph `{(τ u, u)}` of each linear map `τ : Eᵤ →L[ℝ] Eₛ` with
`‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S`. -/
theorem mapsConeGraphs_of_mapsTo_cone [FiniteDimensional ℝ Eᵤ] {S : ℝ≥0}
    (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)
    (hD₁ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → ‖(D v).1‖ ≤ S * ‖(D v).2‖)
    (hD₂ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → (D v).2 = 0 → v.2 = 0) :
    MapsConeGraphs D S :=
  mapsConeGraphs_def.2 fun _ hτ ↦ D.exists_map_range_prod_eq_of_mapsTo_cone hD₁ hD₂ hτ

end ContinuousLinearMap

end
