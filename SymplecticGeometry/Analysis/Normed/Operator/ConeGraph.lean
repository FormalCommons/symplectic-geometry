/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Dynamics.HadamardPerron.SlopeTransform
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear

/-!
# Linear maps that send a cone into a cone map graphs to graphs

On a product `Eₛ × Eᵤ` of normed spaces, consider the cone of vectors `v` with
`‖v.1‖ ≤ S ‖v.2‖`. The graph `{(τ u, u)}` of a linear map `τ : Eᵤ →L[ℝ] Eₛ` with `‖τ‖₊ ≤ S` lies
in this cone. This file shows that, when `Eᵤ` is finite-dimensional, a continuous linear map of
`Eₛ × Eᵤ` that sends this cone into the cone of slope `S'`, and sends no vector `v` of the first
cone with `v.2 ≠ 0` to one whose second component vanishes, maps such a graph onto the graph of
a linear map of norm at most `S'`. This is the linear step of the graph transform in the λ-lemma.
It also says when `D` maps the graph of `τ` onto the graph of a given `τ'`, and shows that the
image graph depends continuously on `(D, τ)`: maps near `D` send graphs near that of `τ` onto
graphs near the image graph, when `Eᵤ` is finite-dimensional.

## Main definitions

* `ContinuousLinearMap.MapsConeGraphs D S S'`: the map `D` of `Eₛ × Eᵤ` sends the graph
  `LinearMap.range (τ.prod id)` of every `τ` with `‖τ‖₊ ≤ S` onto the graph of some `τ'` with
  `‖τ'‖₊ ≤ S'`.

## Main results

* `ContinuousLinearMap.range_prod_id_injective`: the graph `{(τ u, u)}` determines `τ`.
* `ContinuousLinearMap.prod_id_comp_snd_comp_of_range_le`,
  `ContinuousLinearMap.comp_eq_coe_trans_of_range_le_range_prod`: a map into the graph of `τ`
  factors through its second component, so composites through graphs compose their projections.
* `ContinuousLinearMap.mapsConeGraphs_def`,
  `ContinuousLinearMap.MapsConeGraphs.exists_map_range_prod_eq`: the predicate unfolded, and
  applied to one `τ`.
* `ContinuousLinearMap.mapsConeGraphs_id`, `ContinuousLinearMap.MapsConeGraphs.comp`,
  `ContinuousLinearMap.MapsConeGraphs.mono`: the identity has the property with equal slopes, the
  slopes chain along composites, and the property persists for a smaller source slope and a
  larger target slope.
* `ContinuousLinearMap.mapsConeGraphs_zero_zero_iff`: with both slopes `0`, the property says
  that `D` maps the second factor onto itself.
* `ContinuousLinearMap.MapsConeGraphs.comp_pow_mul_add_div`,
  `ContinuousLinearMap.mapsConeGraphs_list_prod_pow_mul_add_div`,
  `ContinuousLinearMap.exists_forall_mapsConeGraphs_list_prod`: if each map sends slope `S` to
  slope `(k S + ε) / m` with `k < m`, a composite of `n` of them sends slope `S` to slope
  `(k / m) ^ n S + ε / (m - k)`, hence below any `δ > ε / (m - k)` once `n` is large.
  The versions `…_of_le` ask this only for slopes up to a cap `S₁ ≥ S + ε / (m - k)`.
* `ContinuousLinearMap.pow_length_mul_norm_snd_le_and_norm_fst_le_list_prod_apply`: if each
  map keeps the cone of slope `S` and multiplies the second component of its vectors by at least
  `m` in norm, a composite of `n` of them multiplies it by at least `m ^ n` and keeps the cone.
* `ContinuousLinearMap.mapsConeGraphs_of_mapsTo_cone`: a map that sends the cone of slope `S` into
  that of slope `S'`, as above, maps graphs of slope at most `S` onto graphs of slope at most `S'`.
* `ContinuousLinearMap.map_range_prod_eq_range_prod_of_surjective`: `D` maps the graph of `τ`
  onto the graph of `τ'` when `u ↦ (D (τ u, u)).2` is surjective and `τ'` sends
  `(D (τ u, u)).2` to `(D (τ u, u)).1` for every `u`.
* `ContinuousLinearMap.map_range_prod_eq_range_prod_iff`: for `Eᵤ` finite-dimensional, `D` maps
  the graph of `τ` onto the graph of `τ'` exactly when `u ↦ (D (τ u, u)).2` is invertible and `τ'`
  sends `(D (τ u, u)).2` to `(D (τ u, u)).1` for every `u`.
* `ContinuousLinearMap.exists_eventually_map_range_prod_eq_and_tendsto`: for `Eᵤ`
  finite-dimensional, if `D` maps the graph of `τ` onto the graph of `τ'`, and `Dₐ → D` and
  `τₐ → τ` along a filter `l`, then eventually along `l` the map `Dₐ` sends the graph of `τₐ` onto
  the graph of some `τₐ'`, where `τₐ' → τ'` along `l`.
* `ContinuousLinearMap.exists_eventually_range_eq_range_prod_and_tendsto`: for `Eᵤ`
  finite-dimensional, if maps `Aₐ : G → Eₛ × Eᵤ` tend to a map whose second component is an
  isomorphism, then eventually the range of `Aₐ` is the graph of some `τₐ`, and `τₐ` converges.
* `IsCompact.eventually_forall_exists_map_range_prod_eq`: a version uniform over a compact set of
  parameters. If `D (t, x₀)` maps the graph of `τ₀` onto a graph for every `t` in a compact `K`,
  and `D` is continuous at each `(t, x₀)`, then `D (t, x)` maps the graph of `τ` onto a graph for
  every `t ∈ K` once `(x, τ)` is near `(x₀, τ₀)`.

The result along a filter is proved by conjugating with the swap of the factors and applying
Tau Ceti's `TauCeti.HadamardPerron.continuousAt_slopeTransform`, which is stated for graphs over
the first factor. The uniform version follows from it by the tube lemma
`IsCompact.eventually_forall_of_forall_eventually`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter
open scoped NNReal Topology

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

/-- A graph `{(τ u, u)}` over the second factor determines the linear map `τ`. -/
theorem range_prod_id_injective :
    Function.Injective fun τ : Eᵤ →L[ℝ] Eₛ ↦
      LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := fun a b h ↦ by
  ext u
  have hu : (a u, u) ∈ LinearMap.range (a.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := ⟨u, rfl⟩
  obtain ⟨v, hv⟩ : (a u, u) ∈ LinearMap.range (b.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
    simpa only [← h] using hu
  obtain ⟨hb, rfl⟩ := Prod.mk.inj hv
  exact hb.symm

/-- A map `L` whose range lies in the graph `{(τ u, u)}` of `τ` is `u ↦ (τ u, u)` applied to its
second component. -/
theorem prod_id_comp_snd_comp_of_range_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : G →L[ℝ] Eₛ × Eᵤ} {τ : Eᵤ →L[ℝ] Eₛ}
    (h : LinearMap.range (L : G →ₗ[ℝ] Eₛ × Eᵤ) ≤
      LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) :
    τ.prod (.id ℝ Eᵤ) ∘L snd ℝ Eₛ Eᵤ ∘L L = L := by
  ext1 x
  obtain ⟨u, hu⟩ := h (LinearMap.mem_range_self (L : G →ₗ[ℝ] Eₛ × Eᵤ) x)
  rw [comp_apply, comp_apply, ← coe_coe L, ← hu]
  simp

/-- If the range of `L` lies in the graph of `τ` and its second component is `F₁`, and `A`
composed with `u ↦ (τ u, u)` is `F₂`, then `A ∘ L` is `F₂ ∘ F₁`. -/
theorem comp_eq_coe_trans_of_range_le_range_prod {G V : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V] {L : G →L[ℝ] Eₛ × Eᵤ}
    {τ : Eᵤ →L[ℝ] Eₛ}
    (h : LinearMap.range (L : G →ₗ[ℝ] Eₛ × Eᵤ) ≤
      LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ))
    {A : Eₛ × Eᵤ →L[ℝ] V} {F₁ : G ≃L[ℝ] Eᵤ} (hF₁ : (F₁ : G →L[ℝ] Eᵤ) = snd ℝ Eₛ Eᵤ ∘L L)
    {F₂ : Eᵤ ≃L[ℝ] V} (hF₂ : (F₂ : Eᵤ →L[ℝ] V) = A ∘L τ.prod (.id ℝ Eᵤ)) :
    A ∘L L = (F₁.trans F₂ : G ≃L[ℝ] V) := by
  rw [← ContinuousLinearEquiv.comp_coe, hF₁, hF₂, comp_assoc,
    prod_id_comp_snd_comp_of_range_le h]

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

/-- With both slopes `0`, `D` has the property exactly when it maps the second factor, the graph
`{(0, u)}` of the zero map, onto itself. -/
theorem mapsConeGraphs_zero_zero_iff {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} :
    D.MapsConeGraphs 0 0 ↔ Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range ((0 : Eᵤ →L[ℝ] Eₛ).prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
      LinearMap.range ((0 : Eᵤ →L[ℝ] Eₛ).prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
  refine ⟨fun hD ↦ ?_, fun h ↦ mapsConeGraphs_def.2 fun τ hτ ↦ ?_⟩
  · obtain ⟨τ', hτ', h⟩ := hD.exists_map_range_prod_eq (τ := 0) (by simp)
    rwa [nnNorm_eq_zero.1 (le_antisymm hτ' zero_le)] at h
  · rw [nnNorm_eq_zero.1 (le_antisymm hτ zero_le)]
    exact ⟨0, by simp, h⟩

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

/-- The iterated slope recursion with a cap. Let `k < m` and `S + ε / (m - k) ≤ S₁`, and let `l`
be a list of continuous linear maps of `Eₛ × Eᵤ` each of which maps graphs of slope at most `R`
onto graphs of slope at most `(k * R + ε) / m`, for every `R ≤ S₁`. Then their composite `l.prod`
maps graphs of slope at most `S` onto graphs of slope at most
`(k / m) ^ l.length * S + ε / (m - k)`. -/
theorem mapsConeGraphs_list_prod_pow_mul_add_div_of_le {l : List (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)}
    {k m ε S S₁ : ℝ≥0} (hkm : k < m)
    (hl : ∀ D ∈ l, ∀ R ≤ S₁, MapsConeGraphs D R ((k * R + ε) / m)) (hS : S + ε / (m - k) ≤ S₁) :
    MapsConeGraphs l.prod S ((k / m) ^ l.length * S + ε / (m - k)) := by
  induction l with
  | nil =>
    simpa [one_def] using (mapsConeGraphs_id S).mono le_rfl le_self_add
  | cons D l ih =>
    rw [List.prod_cons, mul_def, List.length_cons]
    -- The slopes of the recursion stay below `S + ε / (m - k) ≤ S₁`.
    have hpow : (k / m) ^ l.length * S ≤ S :=
      mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le ((div_le_one (pos_of_gt hkm)).2 hkm.le))
    exact (hl D List.mem_cons_self _ ((add_le_add_left hpow _).trans hS)).comp_pow_mul_add_div
      hkm (ih fun D' hD' ↦ hl D' (List.mem_cons_of_mem D hD'))

/-- The iterated slope recursion. Let `k < m`, and let `l` be a list of continuous linear maps of
`Eₛ × Eᵤ` each of which maps graphs of slope at most `S` onto graphs of slope at most
`(k * S + ε) / m`, for every `S`. Then their composite `l.prod` maps graphs of slope at most `S`
onto graphs of slope at most `(k / m) ^ l.length * S + ε / (m - k)`. -/
theorem mapsConeGraphs_list_prod_pow_mul_add_div {l : List (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)}
    {k m ε : ℝ≥0} (hkm : k < m) (hl : ∀ D ∈ l, ∀ S, MapsConeGraphs D S ((k * S + ε) / m))
    (S : ℝ≥0) : MapsConeGraphs l.prod S ((k / m) ^ l.length * S + ε / (m - k)) :=
  mapsConeGraphs_list_prod_pow_mul_add_div_of_le hkm (fun D hD R _ ↦ hl D hD R) le_rfl

/-- **Expansion along a product of cone maps.** If each map of a list keeps the cone
`‖v.1‖ ≤ S ‖v.2‖` of `Eₛ × Eᵤ` and multiplies the second component of each of its vectors by at
least `m` in norm, then so does their product with `m ^ n` in place of `m`, `n` being the length
of the list. -/
theorem pow_length_mul_norm_snd_le_and_norm_fst_le_list_prod_apply
    {l : List (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)} {m S : ℝ≥0}
    (hl : ∀ D ∈ l, ∀ v : Eₛ × Eᵤ, ‖v.1‖ ≤ S * ‖v.2‖ →
      m * ‖v.2‖ ≤ ‖(D v).2‖ ∧ ‖(D v).1‖ ≤ S * ‖(D v).2‖)
    {v : Eₛ × Eᵤ} (hv : ‖v.1‖ ≤ S * ‖v.2‖) :
    (m : ℝ) ^ l.length * ‖v.2‖ ≤ ‖(l.prod v).2‖ ∧ ‖(l.prod v).1‖ ≤ S * ‖(l.prod v).2‖ := by
  induction l with
  | nil => simpa using hv
  | cons D l ih =>
    obtain ⟨h₁, h₂⟩ := ih fun D' hD' ↦ hl D' (List.mem_cons_of_mem _ hD')
    obtain ⟨h₃, h₄⟩ := hl D List.mem_cons_self _ h₂
    rw [List.prod_cons, List.length_cons, mul_def, comp_apply]
    refine ⟨?_, h₄⟩
    calc (m : ℝ) ^ (l.length + 1) * ‖v.2‖ = m * ((m : ℝ) ^ l.length * ‖v.2‖) := by ring
      _ ≤ m * ‖(l.prod v).2‖ := by gcongr
      _ ≤ ‖(D (l.prod v)).2‖ := h₃

/-- Let `k < m`, `ε / (m - k) < δ` and `S + ε / (m - k) ≤ S₁`. There is `N` such that every
composite of at least `N` continuous linear maps of `Eₛ × Eᵤ`, each of which maps graphs of slope
at most `R` onto graphs of slope at most `(k * R + ε) / m` for every `R ≤ S₁`, maps graphs of slope
at most `S` onto graphs of slope at most `δ`. -/
theorem exists_forall_mapsConeGraphs_list_prod_of_le {k m ε δ S S₁ : ℝ≥0} (hkm : k < m)
    (hδ : ε / (m - k) < δ) (hS : S + ε / (m - k) ≤ S₁) :
    ∃ N : ℕ, ∀ l : List (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ), N ≤ l.length →
      (∀ D ∈ l, ∀ R ≤ S₁, MapsConeGraphs D R ((k * R + ε) / m)) → MapsConeGraphs l.prod S δ := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (k / m) ^ n * S + ε / (m - k)) Filter.atTop
      (nhds (ε / (m - k))) := by
    simpa using ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      ((div_lt_one (pos_of_gt hkm)).2 hkm)).mul_const S).add_const (ε / (m - k))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun l hl hD ↦
    (mapsConeGraphs_list_prod_pow_mul_add_div_of_le hkm hD hS).mono le_rfl (hN _ hl).le⟩

/-- Let `k < m` and `ε / (m - k) < δ`. For every `S` there is `N` such that every composite of
at least `N` continuous linear maps of `Eₛ × Eᵤ`, each of which maps graphs of slope at most `R`
onto graphs of slope at most `(k * R + ε) / m` for every `R`, maps graphs of slope at most `S`
onto graphs of slope at most `δ`. -/
theorem exists_forall_mapsConeGraphs_list_prod {k m ε δ : ℝ≥0} (hkm : k < m)
    (hδ : ε / (m - k) < δ) (S : ℝ≥0) :
    ∃ N : ℕ, ∀ l : List (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ), N ≤ l.length →
      (∀ D ∈ l, ∀ R, MapsConeGraphs D R ((k * R + ε) / m)) → MapsConeGraphs l.prod S δ :=
  (exists_forall_mapsConeGraphs_list_prod_of_le hkm hδ le_rfl).imp fun _ hN l hl hD ↦
    hN l hl fun D hD' R _ ↦ hD D hD' R

/-- If the map `u ↦ (D (τ u, u)).2` of `Eᵤ` is surjective and `τ'` sends `(D (τ u, u)).2` to
`(D (τ u, u)).1` for every `u`, then the continuous linear map `D` of `Eₛ × Eᵤ` maps the graph
`{(τ u, u)}` of `τ` onto the graph `{(τ' w, w)}` of `τ'`. -/
theorem map_range_prod_eq_range_prod_of_surjective {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ}
    {τ τ' : Eᵤ →L[ℝ] Eₛ} (hA : Function.Surjective (snd ℝ Eₛ Eᵤ ∘L D ∘L τ.prod (.id ℝ Eᵤ)))
    (hfst : ∀ u, τ' (D (τ u, u)).2 = (D (τ u, u)).1) :
    Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
  set A := snd ℝ Eₛ Eᵤ ∘L D ∘L τ.prod (.id ℝ Eᵤ)
  have hL : (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) =
      (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (A : Eᵤ →ₗ[ℝ] Eᵤ) := by
    ext u
    · simp [A, hfst]
    · simp [A]
  rw [← LinearMap.range_comp, hL,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hA)]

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
  · refine map_range_prod_eq_range_prod_of_surjective (fun w ↦ ⟨e.symm w, ?_⟩) fun u ↦ ?_
    · simpa [L] using (he (e.symm w)).symm.trans (e.apply_symm_apply w)
    · have hu : (D (τ u, u)).2 = e u := by simp [he, L]
      simp [τ', L, hu]

/-- For `Eᵤ` finite-dimensional, the continuous linear map `D` of `Eₛ × Eᵤ` maps the graph
`{(τ u, u)}` of `τ` onto the graph `{(τ' w, w)}` of `τ'` exactly when `u ↦ (D (τ u, u)).2` is an
isomorphism of `Eᵤ` and `τ' (D (τ u, u)).2 = (D (τ u, u)).1` for every `u`. -/
theorem map_range_prod_eq_range_prod_iff [FiniteDimensional ℝ Eᵤ] {D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ}
    {τ τ' : Eᵤ →L[ℝ] Eₛ} :
    Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ↔
      (snd ℝ Eₛ Eᵤ ∘L D ∘L τ.prod (.id ℝ Eᵤ)).IsInvertible ∧
        ∀ u, τ' (D (τ u, u)).2 = (D (τ u, u)).1 := by
  set A := snd ℝ Eₛ Eᵤ ∘L D ∘L τ.prod (.id ℝ Eᵤ)
  constructor
  · intro h
    have hfst (u : Eᵤ) : τ' (D (τ u, u)).2 = (D (τ u, u)).1 := by
      have hu : D (τ u, u) ∈ Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
          (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) :=
        Submodule.mem_map_of_mem ⟨u, rfl⟩
      obtain ⟨w, hw⟩ := h ▸ hu
      rw [← hw]
      simp
    have hsurj : Function.Surjective A := fun w ↦ by
      have hw : (τ' w, w) ∈ Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
          (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) := h ▸ ⟨w, rfl⟩
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hw
      exact ⟨u, by simpa [A] using congrArg Prod.snd hu⟩
    have hinj : Function.Injective (A : Eᵤ →ₗ[ℝ] Eᵤ) :=
      LinearMap.injective_iff_surjective.2 hsurj
    exact ⟨⟨.ofBijective A (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩, hfst⟩
  · exact fun ⟨hA, hfst⟩ ↦ map_range_prod_eq_range_prod_of_surjective hA.surjective hfst

/-- Let `Eᵤ` be finite-dimensional, and let the continuous linear map `D` of `Eₛ × Eᵤ` map the
graph `{(τ u, u)}` of `τ : Eᵤ →L[ℝ] Eₛ` onto the graph of `τ'`. If `Dₐ → D` and `τₐ → τ` along a
filter `l`, then eventually along `l` the map `Dₐ` sends the graph of `τₐ` onto the graph of a
linear map `τₐ'`, where `τₐ' → τ'` along `l`. -/
theorem exists_eventually_map_range_prod_eq_and_tendsto [FiniteDimensional ℝ Eᵤ]
    {α : Type*} {l : Filter α} {D : α → Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {D₀ : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ}
    {τ : α → Eᵤ →L[ℝ] Eₛ} {τ₀ τ₀' : Eᵤ →L[ℝ] Eₛ} (hD : Tendsto D l (𝓝 D₀))
    (hτ : Tendsto τ l (𝓝 τ₀))
    (h₀ : Submodule.map (D₀ : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ₀.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ₀'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) :
    ∃ τ' : α → Eᵤ →L[ℝ] Eₛ,
      (∀ᶠ a in l, Submodule.map (D a : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range ((τ a).prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range ((τ' a).prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) ∧
      Tendsto τ' l (𝓝 τ₀') := by
  -- Conjugate by the swap of the factors, to read graphs over `Eᵤ` as Tau Ceti's planes.
  let c : (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ) → (Eᵤ × Eₛ →L[ℝ] Eᵤ × Eₛ) := fun D ↦
    (ContinuousLinearEquiv.prodComm ℝ Eₛ Eᵤ : Eₛ × Eᵤ →L[ℝ] Eᵤ × Eₛ) ∘L D ∘L
      (ContinuousLinearEquiv.prodComm ℝ Eᵤ Eₛ : Eᵤ × Eₛ →L[ℝ] Eₛ × Eᵤ)
  have hfst (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ) (τ : Eᵤ →L[ℝ] Eₛ) :
      fst ℝ Eᵤ Eₛ ∘L c D ∘L (ContinuousLinearMap.id ℝ Eᵤ).prod τ =
        snd ℝ Eₛ Eᵤ ∘L D ∘L τ.prod (.id ℝ Eᵤ) := by
    ext u
    simp [c]
  have key (D : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ) (τ τ' : Eᵤ →L[ℝ] Eₛ)
      (hA : (snd ℝ Eₛ Eᵤ ∘L D ∘L τ.prod (.id ℝ Eᵤ)).IsInvertible) :
      Submodule.map (D : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
          (LinearMap.range (τ.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
            LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ↔
        τ' = TauCeti.HadamardPerron.slopeTransform (c D) τ := by
    rw [map_range_prod_eq_range_prod_iff,
      TauCeti.HadamardPerron.eq_slopeTransform_iff (by rwa [hfst])]
    simp [c, hA]
  obtain ⟨hA₀, -⟩ := map_range_prod_eq_range_prod_iff.1 h₀
  refine ⟨fun a ↦ TauCeti.HadamardPerron.slopeTransform (c (D a)) (τ a), ?_, ?_⟩
  · filter_upwards [(tendsto_const_nhds.clm_comp
      (hD.clm_comp (hτ.clm_prod tendsto_const_nhds))).eventually hA₀.eventually_nhds] with a ha
    exact (key _ _ _ ha).2 rfl
  · rw [(key _ _ _ hA₀).1 h₀]
    exact (TauCeti.HadamardPerron.continuousAt_slopeTransform (by rwa [hfst])).tendsto.comp
      ((tendsto_const_nhds.clm_comp (hD.clm_comp tendsto_const_nhds)).prodMk_nhds hτ)

/-- Let `Eᵤ` be finite-dimensional, and let continuous linear maps `A a : G → Eₛ × Eᵤ` tend along
`l` to a map `A₀` whose second component is a continuous linear equivalence `e₀ : G ≃L[ℝ] Eᵤ`.
Then there are linear maps `τ a : Eᵤ →L[ℝ] Eₛ` such that eventually along `l` the range of `A a`
is the graph `{(τ a u, u)}` of `τ a`, and `τ a` tends to `u ↦ (A₀ (e₀⁻¹ u)).1`, the map whose
graph is the range of `A₀`. -/
theorem exists_eventually_range_eq_range_prod_and_tendsto [FiniteDimensional ℝ Eᵤ] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : Type*} {l : Filter α}
    {A : α → G →L[ℝ] Eₛ × Eᵤ} {A₀ : G →L[ℝ] Eₛ × Eᵤ} {e₀ : G ≃L[ℝ] Eᵤ} (hA : Tendsto A l (𝓝 A₀))
    (he₀ : snd ℝ Eₛ Eᵤ ∘L A₀ = e₀) :
    ∃ τ : α → Eᵤ →L[ℝ] Eₛ,
      (∀ᶠ a in l, LinearMap.range (A a : G →ₗ[ℝ] Eₛ × Eᵤ) =
        LinearMap.range ((τ a).prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) ∧
      Tendsto τ l (𝓝 (fst ℝ Eₛ Eᵤ ∘L A₀ ∘L (e₀.symm : Eᵤ →L[ℝ] G))) := by
  -- Precomposing with `e₀⁻¹ ∘ snd` turns `A a` into an endomorphism of `Eₛ × Eᵤ` that maps the
  -- second factor, the graph of `0`, onto the range of `A a`.
  set p : Eₛ × Eᵤ →L[ℝ] G := (e₀.symm : Eᵤ →L[ℝ] G) ∘L snd ℝ Eₛ Eᵤ
  have hsurj : LinearMap.range (e₀.symm : Eᵤ →ₗ[ℝ] G) = ⊤ :=
    LinearMap.range_eq_top.2 e₀.symm.surjective
  have hgraph (B : G →L[ℝ] Eₛ × Eᵤ) : Submodule.map ((B ∘L p : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ) :
      Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) (LinearMap.range ((0 : Eᵤ →L[ℝ] Eₛ).prod (.id ℝ Eᵤ) :
        Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) = LinearMap.range (B : G →ₗ[ℝ] Eₛ × Eᵤ) := by
    have h : ((B ∘L p : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ) : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ
        ((0 : Eᵤ →L[ℝ] Eₛ).prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) =
          (B : G →ₗ[ℝ] Eₛ × Eᵤ) ∘ₗ (e₀.symm : Eᵤ →ₗ[ℝ] G) := by
      ext u <;> simp [p]
    rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ hsurj]
  have h₀ : (fst ℝ Eₛ Eᵤ ∘L A₀ ∘L (e₀.symm : Eᵤ →L[ℝ] G)).prod (.id ℝ Eᵤ) =
      A₀ ∘L (e₀.symm : Eᵤ →L[ℝ] G) := by
    ext u
    · simp
    · simpa using congrArg (fun L : G →L[ℝ] Eᵤ ↦ L (e₀.symm u)) he₀.symm
  obtain ⟨τ, hτ, hlim⟩ := exists_eventually_map_range_prod_eq_and_tendsto
    (hA.clm_comp (tendsto_const_nhds (x := p))) (tendsto_const_nhds (x := (0 : Eᵤ →L[ℝ] Eₛ)))
    (by
      rw [hgraph, h₀, toLinearMap_comp]
      exact (LinearMap.range_comp_of_range_eq_top _ hsurj).symm)
  exact ⟨τ, hτ.mono fun a ha ↦ (hgraph (A a)).symm.trans ha, hlim⟩

end ContinuousLinearMap

/-- Let `Eᵤ` be finite-dimensional, `K` a compact subset of a space `T`, and
`D : T × X → (Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ)` continuous at `(t, x₀)` for every `t ∈ K`. If for every
`t ∈ K` the map `D (t, x₀)` sends the graph `{(τ₀ u, u)}` of `τ₀ : Eᵤ →L[ℝ] Eₛ` onto the graph of
some linear map, then for all `(x, τ)` near `(x₀, τ₀)` and all `t ∈ K` the map `D (t, x)` sends
the graph of `τ` onto the graph of some linear map. -/
theorem IsCompact.eventually_forall_exists_map_range_prod_eq
    {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ]
    [NormedSpace ℝ Eᵤ] [FiniteDimensional ℝ Eᵤ]
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] {K : Set T} (hK : IsCompact K)
    {D : T × X → Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ} {x₀ : X} {τ₀ : Eᵤ →L[ℝ] Eₛ}
    (hD : ∀ t ∈ K, ContinuousAt D (t, x₀))
    (h₀ : ∀ t ∈ K, ∃ τ' : Eᵤ →L[ℝ] Eₛ, Submodule.map (D (t, x₀) : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (τ₀.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) :
    ∀ᶠ p : X × (Eᵤ →L[ℝ] Eₛ) in 𝓝 (x₀, τ₀), ∀ t ∈ K, ∃ τ' : Eᵤ →L[ℝ] Eₛ,
      Submodule.map (D (t, p.1) : Eₛ × Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)
        (LinearMap.range (p.2.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ)) =
          LinearMap.range (τ'.prod (.id ℝ Eᵤ) : Eᵤ →ₗ[ℝ] Eₛ × Eᵤ) := by
  refine hK.eventually_forall_of_forall_eventually fun t ht ↦ ?_
  obtain ⟨τ₀', h⟩ := h₀ t ht
  have hz : Tendsto (fun z : (X × (Eᵤ →L[ℝ] Eₛ)) × T ↦ (z.2, z.1.1)) (𝓝 ((x₀, τ₀), t))
      (𝓝 (t, x₀)) :=
    (continuous_snd.prodMk (continuous_fst.comp continuous_fst)).tendsto _
  obtain ⟨τ', hτ', -⟩ := ContinuousLinearMap.exists_eventually_map_range_prod_eq_and_tendsto
    ((hD t ht).tendsto.comp hz) ((continuous_snd.comp continuous_fst).tendsto _) h
  exact hτ'.mono fun z hz ↦ ⟨τ' z, hz⟩

end
