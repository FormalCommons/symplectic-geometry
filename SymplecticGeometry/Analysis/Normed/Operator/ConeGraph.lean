/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear maps that send a cone into a cone map graphs to graphs

On a product `Eₛ × Eᵤ` of normed spaces, consider the cone of vectors `v` with
`‖v.1‖ ≤ S ‖v.2‖`. The graph `{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` lies
in this cone. This file shows that, when `Eᵤ` is finite-dimensional, a continuous linear map of
`Eₛ × Eᵤ` that sends this cone into the cone of slope `S'`, and sends no vector `v` of the first
cone with `v.2 ≠ 0` to one whose second component vanishes, maps such a graph onto the graph of
a linear map of norm at most `S'`. This is the linear step of the graph transform in the λ-lemma.

## Main definitions

* `ContinuousLinearMap.MapsConeGraphs D S S'`: the map `D` of `Eₛ × Eᵤ` sends the graph
  `LinearMap.range (τ.prod id)` of every `τ` with `‖τ‖₊ ≤ S` onto the graph of some `τ'` with
  `‖τ'‖₊ ≤ S'`.

## Main results

* `ContinuousLinearMap.mapsConeGraphs_def`,
  `ContinuousLinearMap.MapsConeGraphs.exists_map_range_prod_eq`: the predicate unfolded, and
  applied to one `τ`.
* `ContinuousLinearMap.mapsConeGraphs_id`, `ContinuousLinearMap.MapsConeGraphs.comp`,
  `ContinuousLinearMap.MapsConeGraphs.mono`: the identity has the property with equal slopes, the
  slopes chain along composites, and the property persists for a smaller source slope and a
  larger target slope.
* `ContinuousLinearMap.MapsConeGraphs.comp_pow_mul_add_div`,
  `ContinuousLinearMap.mapsConeGraphs_list_prod_pow_mul_add_div`,
  `ContinuousLinearMap.exists_forall_mapsConeGraphs_list_prod`: if each map sends slope `S` to
  slope `(k S + ε) / m` with `k < m`, a composite of `n` of them sends slope `S` to slope
  `(k / m) ^ n S + ε / (m - k)`, hence below any `δ > ε / (m - k)` once `n` is large.
* `ContinuousLinearMap.mapsConeGraphs_of_mapsTo_cone`: a map that sends the cone of slope `S` into
  that of slope `S'`, as above, maps graphs of slope at most `S` onto graphs of slope at most `S'`.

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
`τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S'`. -/
def MapsConeGraphs (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ) (S S' : ℝ≥0) : Prop :=
  ∀ τ : Eᵤ →L[ℝ] Eₛ, ‖τ‖₊ ≤ S → ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S' ∧
    Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
      (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
        LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)

theorem mapsConeGraphs_def {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {S S' : ℝ≥0} :
    D.MapsConeGraphs S S' ↔ ∀ τ : Eᵤ →L[ℝ] Eₛ, ‖τ‖₊ ≤ S → ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S' ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) :=
  (Iff.rfl)

/-- If `D` maps graphs of linear maps of norm at most `S` onto graphs of linear maps of norm at
most `S'`, then it maps the graph of a given `τ` with `‖τ‖₊ ≤ S` onto the graph of some `τ'` with
`‖τ'‖₊ ≤ S'`. -/
theorem MapsConeGraphs.exists_map_range_prod_eq {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {S S' : ℝ≥0}
    (hD : D.MapsConeGraphs S S') {τ : Eᵤ →L[ℝ] Eₛ} (hτ : ‖τ‖₊ ≤ S) :
    ∃ τ' : Eᵤ →L[ℝ] Eₛ, ‖τ'‖₊ ≤ S' ∧
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) :=
  mapsConeGraphs_def.1 hD τ hτ

/-- The identity maps the graph of each linear map of norm at most `S` onto itself. -/
theorem mapsConeGraphs_id (S : ℝ≥0) : MapsConeGraphs (.id ℝ (Eₛ × Eᵤ)) S S :=
  mapsConeGraphs_def.2 fun τ hτ ↦ ⟨τ, hτ, by rw [coe_id, Submodule.map_id]⟩

/-- If `D` maps graphs of slope at most `S` onto graphs of slope at most `S'`, and `D'` maps
graphs of slope at most `S'` onto graphs of slope at most `S''`, then `D' ∘L D` maps graphs of
slope at most `S` onto graphs of slope at most `S''`. -/
theorem MapsConeGraphs.comp {D D' : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {S S' S'' : ℝ≥0}
    (hD' : MapsConeGraphs D' S' S'') (hD : MapsConeGraphs D S S') :
    MapsConeGraphs (D' ∘L D) S S'' :=
  mapsConeGraphs_def.2 fun τ hτ ↦ by
    obtain ⟨τ₁, hτ₁, h₁⟩ := hD.exists_map_range_prod_eq hτ
    obtain ⟨τ', hτ', h'⟩ := hD'.exists_map_range_prod_eq hτ₁
    exact ⟨τ', hτ', by rw [toLinearMap_comp, Submodule.map_comp, h₁, h']⟩

/-- If `D` maps graphs of slope at most `S` onto graphs of slope at most `S'`, then it maps graphs
of slope at most `T ≤ S` onto graphs of slope at most `T' ≥ S'`. -/
theorem MapsConeGraphs.mono {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {S S' T T' : ℝ≥0}
    (hD : MapsConeGraphs D S S') (hT : T ≤ S) (hT' : S' ≤ T') : MapsConeGraphs D T T' :=
  mapsConeGraphs_def.2 fun _ hτ ↦
    (hD.exists_map_range_prod_eq (hτ.trans hT)).imp fun _ h ↦ ⟨h.1.trans hT', h.2⟩

/-- One step of the iterated slope recursion. Let `k < m`. If `D` maps graphs of slope at most
`S` onto graphs of slope at most `T = (k / m) ^ n * S + ε / (m - k)`, and `D'` maps graphs of slope
at most `T` onto graphs of slope at most `(k * T + ε) / m`, then `D' ∘L D` maps graphs of slope at
most `S` onto graphs of slope at most `(k / m) ^ (n + 1) * S + ε / (m - k)`. -/
theorem MapsConeGraphs.comp_pow_mul_add_div {D D' : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {k m ε S : ℝ≥0}
    {n : ℕ} (hkm : k < m)
    (hD' : MapsConeGraphs D' ((k / m) ^ n * S + ε / (m - k))
      ((k * ((k / m) ^ n * S + ε / (m - k)) + ε) / m))
    (hD : MapsConeGraphs D S ((k / m) ^ n * S + ε / (m - k))) :
    MapsConeGraphs (D' ∘L D) S ((k / m) ^ (n + 1) * S + ε / (m - k)) := by
  convert hD'.comp hD using 1
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (pos_of_gt hkm).ne'
  have hmk : (m : ℝ) - k ≠ 0 := sub_ne_zero.2 (NNReal.coe_lt_coe.2 hkm).ne'
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub hkm.le, div_pow]
  field_simp
  ring

/-- The iterated slope recursion. Let `k < m`, and let `l` be a list of continuous linear maps of
`Eₛ × Eᵤ` each of which maps graphs of slope at most `S` onto graphs of slope at most
`(k * S + ε) / m`, for every `S`. Then their composite `l.prod` maps graphs of slope at most `S`
onto graphs of slope at most `(k / m) ^ l.length * S + ε / (m - k)`. -/
theorem mapsConeGraphs_list_prod_pow_mul_add_div {l : List (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)}
    {k m ε : ℝ≥0} (hkm : k < m) (hl : ∀ D ∈ l, ∀ S, MapsConeGraphs D S ((k * S + ε) / m))
    (S : ℝ≥0) : MapsConeGraphs l.prod S ((k / m) ^ l.length * S + ε / (m - k)) := by
  induction l generalizing S with
  | nil =>
    simpa [one_def] using (mapsConeGraphs_id S).mono le_rfl le_self_add
  | cons D l ih =>
    rw [List.prod_cons, mul_def, List.length_cons]
    exact (hl D List.mem_cons_self _).comp_pow_mul_add_div hkm
      (ih (fun D' hD' ↦ hl D' (List.mem_cons_of_mem D hD')) S)

/-- Let `k < m` and `ε / (m - k) < δ`. For every `S` there is `N` such that every composite of
at least `N` continuous linear maps of `Eₛ × Eᵤ`, each of which maps graphs of slope at most `R`
onto graphs of slope at most `(k * R + ε) / m` for every `R`, maps graphs of slope at most `S`
onto graphs of slope at most `δ`. -/
theorem exists_forall_mapsConeGraphs_list_prod {k m ε δ : ℝ≥0} (hkm : k < m)
    (hδ : ε / (m - k) < δ) (S : ℝ≥0) :
    ∃ N : ℕ, ∀ l : List (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ), N ≤ l.length →
      (∀ D ∈ l, ∀ R, MapsConeGraphs D R ((k * R + ε) / m)) → MapsConeGraphs l.prod S δ := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (k / m) ^ n * S + ε / (m - k)) Filter.atTop
      (nhds (ε / (m - k))) := by
    simpa using ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      ((div_lt_one (pos_of_gt hkm)).2 hkm)).mul_const S).add_const (ε / (m - k))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun l hl hD ↦
    (mapsConeGraphs_list_prod_pow_mul_add_div hkm hD S).mono le_rfl (hN _ hl).le⟩

/-- Let `Eᵤ` be finite-dimensional, and let `D` be a linear map of `Eₛ × Eᵤ` that maps the cone
`‖v.1‖ ≤ S ‖v.2‖` into the cone `‖v.1‖ ≤ S' ‖v.2‖` and sends no vector of the first cone with
`v.2 ≠ 0` to one with `(D v).2 = 0`. Then `D` maps the graph `{(τ u, u)}` of each linear map
`τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ S'`. -/
theorem mapsConeGraphs_of_mapsTo_cone [FiniteDimensional ℝ Eᵤ] {S S' : ℝ≥0}
    (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)
    (hD₁ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → ‖(D v).1‖ ≤ S' * ‖(D v).2‖)
    (hD₂ : ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ → (D v).2 = 0 → v.2 = 0) :
    MapsConeGraphs D S S' := by
  refine mapsConeGraphs_def.2 fun τ hτ ↦ ?_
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

end ContinuousLinearMap

end
