/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Unstable
public import Mathlib.Topology.Algebra.Module.Complement
import SymplecticGeometry.Analysis.Normed.Operator.GraphLimit
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity

/-!
# From the local unstable disc of a box chart, graphs of small slope carry the unstable orientation

Let `r` be a nondegenerate critical point of a `C²` function `f`, `or` an orientation of
`unstableTangent g hf r`, and `q` a box chart at `r`: a chart of the maximal `C^n` atlas, `n ≥ 1`,
with `q r = 0`, a radius `ρ` and a linear map `P` such that `q` reads the unstable set `W^u(r)` as
`ker P` on the closed ball of radius `ρ`. The differential of `q` at `r`,
`SymplecticGeometry.unstableTangentChartKerEquiv`, carries `or` to an orientation of `ker P`.

Take a point `x₀ ∈ W^u(r)` whose backward orbit stays in the open ball of `q`, a time `s`, points
`xₙ → x₀`, and subspaces `Gₙ` at `xₙ` whose readings through the differential of `q` are the
graphs `{k + φₙ k}` over `ker P` of linear maps `φₙ → 0` into a subspace `C`, each oriented as
the image of the orientation of `ker P` given by `or` under the graph map `k ↦ k + φₙ k`.
Read the tangent spaces at the images by the time-`s` map in a chart `e` of the maximal `C¹`
atlas at `φ_s x₀`, and choose a topological complement `H` of the reading `V` of the tangent space
of `W^u(r)` at `φ_s x₀`. This file shows that, for large `n`, the derivative of the time-`s` map
at `xₙ` sends `Gₙ` onto a subspace read as a graph over `V` of a linear map into `H`, these maps
tending to `0`, and that the derivative followed by the projection onto `V` along `H` carries the
orientation of `Gₙ` to the orientation of `W^u(r)` at `φ_s x₀`, read through `e`.

## Main results

* `SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientation_map_eq`:
  the graphs at the time `s` and the orientation they carry, as above.
* `SymplecticGeometry.exists_eventually_norm_le_mul_norm_projectionOntoL_comp`: the derivatives
  on the graphs, followed by the projection onto `V`, are bounded below by one constant for large
  `n`.
* `SymplecticGeometry.coe_unstableSetChartKerEquiv_symm_trans_apply`: in the limit, the
  derivative read in the charts restricts on `ker P` to the transport of the tangent space of
  `W^u(r)`.

The derivatives of `e ∘ φ_s ∘ q.symm` at `q xₙ` tend to the one at `q x₀`, since the map is `C¹`
(`ContMDiffAt.continuousAt_mfderiv_comp_mfderiv_comp_inverse_mfderiv_chart`), and the limit maps
`ker P` onto `V`. The statement on graphs and the orientation of the projection then follow from
the linear algebra of `Analysis/Normed/Operator/GraphLimit.lean`
(`ContinuousLinearMap.exists_tendsto_zero_eventually_map_range_graph_eq`,
`ContinuousLinearMap.eventually_exists_projectionOntoL_comp_graph_eq_and_map_eq`), and the
orientation that the limit carries is identified by
`SymplecticGeometry.orientation_map_unstableSetChartKerEquiv_symm_trans_unstableSetTangentEquiv`.
The uniform lower bound comes from the same convergence to an invertible limit
(`Filter.Tendsto.eventually_norm_le_mul_norm_apply`).
This is the
step of the λ-lemma that follows tangent spaces near the unstable manifold for a bounded time
([PalisdeMelo1982], Chapter 2, §7).

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
  {r : M} (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
  {P : E →L[ℝ] E} {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
  (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
  (hρq : Metric.closedBall (0 : E) ρ ⊆ q.target)
  (hU : ∀ w ∈ Metric.closedBall (0 : E) ρ,
    (q.symm w ∈ (negGradientFlow g hf).unstableSet r ↔ P w = 0))

/-- **On `ker P`, the derivative of a time map read from a box chart is the transport of the
tangent spaces of the unstable set.** Let `q` be a box chart at `r` that reads the unstable set
`W^u(r)` as `ker P` on the closed ball of radius `ρ`, `x₀` a point of the source of `q` read in
the open ball with `P (q x₀) = 0`, `e` a partial homeomorphism from `M` to `E`, and `D` a linear
equivalence, given by the differential of `e` at `φ_s x₀`, from the tangent space of the unstable
set at `φ_s x₀` onto a subspace `V` of `E`. Then `SymplecticGeometry.unstableSetChartKerEquiv`
inverted, followed by
`SymplecticGeometry.unstableSetTangentEquiv` and `D`, sends `v ∈ ker P` to the derivative of the
time-`s` map at `x₀`, read through the differentials of `q` at `x₀` and of `e` at `φ_s x₀`,
applied to `v`. -/
theorem coe_unstableSetChartKerEquiv_symm_trans_apply {x₀ : M} (hx₀q : x₀ ∈ q.source)
    (hx₀ρ : ‖q x₀‖ < ρ) (hPx₀ : P (q x₀) = 0) (s : ℝ) {e : OpenPartialHomeomorph M E}
    {V : Submodule ℝ E}
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r)
      (negGradientFlow g hf s x₀)) ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) (v : E))
    (v : LinearMap.ker (P : E →ₗ[ℝ] E)) :
    ((unstableSetChartKerEquiv g hf hn hq hρq hU hx₀q hx₀ρ hPx₀).symm.trans
        ((unstableSetTangentEquiv g hf r s x₀).trans D) v : E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x₀ ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x₀).inverse : E →L[ℝ] E) v := by
  have hinv := coe_unstableSetChartKerEquiv_symm_apply g hf hn hq hρq hU hx₀q hx₀ρ hPx₀ v
  simp only [LinearEquiv.trans_apply]
  rw [hD, unstableSetTangentEquiv_apply]
  -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`.
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e _)
    (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x₀) hinv)

/-- **From the local unstable disc of a box chart, graphs of small slope carry the unstable
orientation for a time `s`.** Let `q` be a box chart at the nondegenerate critical point `r`, as in
`SymplecticGeometry.unstableSetBoxChartEquiv`, and `x₀` a point of the unstable set of `r` whose
orbit lies in the open ball of `q` at every time `u ≤ 0`. Let `xₙ → x₀`, and let `φₙ → 0` be
linear maps from `ker P` to a subspace `C` of `E`. Through the differential of `q` at `xₙ`, the
graph `{k + φₙ k}` of `φₙ` is a subspace `Gₙ` of the tangent space at `xₙ`; orient `Gₙ` as the
image under the graph map `k ↦ k + φₙ k` of the orientation of `ker P` that
`SymplecticGeometry.unstableTangentChartKerEquiv`, the differential of `q` at `r`, gives to `or`.
Let `e` be a chart of the maximal `C¹` atlas at `φ_s x₀`, `D` the linear equivalence, given by
the differential of `e` at `φ_s x₀`, from the tangent space of the unstable set at `φ_s x₀`
onto a subspace `V` of `E`, and `H` a topological complement of `V`. Write `Aₙ` for the derivative
of the time-`s` map at `xₙ`, read through the differential of `q` at `xₙ` and that of `e` at
`φ_s xₙ`.

Then there are linear maps `ψₙ : V →L[ℝ] H` tending to `0` such that, for large `n`, `Aₙ` maps the
graph of `φₙ` onto the graph `{v + ψₙ v}` of `ψₙ` over `V`, and `Aₙ` on the graph of `φₙ`
followed by the projection onto `V` along `H`, as a map from `ker P` to `V`, is a continuous linear
equivalence carrying the orientation of `ker P` given by `or` to the image under `D` of
`SymplecticGeometry.unstableSetOrientation g hf hr or` at `φ_s x₀`. As the graph map of `φₙ`
carries the orientation of `ker P` to that of `Gₙ`, the last statement says that the derivative
of the time-`s` map followed by the projection along `H` carries the orientation of `Gₙ` to that
of the unstable manifold. -/
theorem exists_tendsto_zero_eventually_map_range_graph_eq_and_orientation_map_eq
    (hrq : r ∈ q.source) (hr0 : q r = 0)
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    {x₀ : M} (hx₀ : x₀ ∈ (negGradientFlow g hf).unstableSet r)
    (hs : ∀ u ≤ 0, negGradientFlow g hf u x₀ ∈ q.source ∧ ‖q (negGradientFlow g hf u x₀)‖ < ρ)
    (s : ℝ) {x : ℕ → M} (hx : Tendsto x atTop (𝓝 x₀)) {C : Submodule ℝ E}
    {φ : ℕ → LinearMap.ker (P : E →ₗ[ℝ] E) →L[ℝ] C} (hφ : Tendsto φ atTop (𝓝 0))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hse : negGradientFlow g hf s x₀ ∈ e.source) {V H : Submodule ℝ E}
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r)
      (negGradientFlow g hf s x₀)) ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) (v : E))
    (hH : V.IsTopCompl H) :
    ∃ ψ : ℕ → V →L[ℝ] H, Tendsto ψ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      Submodule.map ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s (x k)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) (x k) ∘L
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (x k)).inverse : E →L[ℝ] E) : E →ₗ[ℝ] E)
        (LinearMap.range (((LinearMap.ker (P : E →ₗ[ℝ] E)).subtypeL + C.subtypeL ∘L φ k :
          LinearMap.ker (P : E →ₗ[ℝ] E) →L[ℝ] E) : LinearMap.ker (P : E →ₗ[ℝ] E) →ₗ[ℝ] E)) =
        LinearMap.range ((V.subtypeL + H.subtypeL ∘L ψ k : V →L[ℝ] E) : V →ₗ[ℝ] E) ∧
      ∃ F : LinearMap.ker (P : E →ₗ[ℝ] E) ≃L[ℝ] V,
        (F : LinearMap.ker (P : E →ₗ[ℝ] E) →L[ℝ] V) = V.projectionOntoL H hH ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s (x k)) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) (x k) ∘L
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (x k)).inverse : E →L[ℝ] E) ∘L
            ((LinearMap.ker (P : E →ₗ[ℝ] E)).subtypeL + C.subtypeL ∘L φ k) ∧
        Orientation.map _ F.toLinearEquiv
          (Orientation.map _ (unstableTangentChartKerEquiv g hf hn hq hρq hU
            ((norm_nonneg _).trans_lt (hs 0 le_rfl).2) hrq hr0) or) =
          Orientation.map _ D
            (unstableSetOrientation g hf hr or (Flow.isInvariant_unstableSet _ r s hx₀)) := by
  have hq₁ : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq
  have hx₀q : x₀ ∈ q.source := by simpa using (hs 0 le_rfl).1
  have hx₀ρ : ‖q x₀‖ < ρ := by simpa using (hs 0 le_rfl).2
  have hPx₀ := apply_chart_eq_zero_of_mem_unstableSet hU hx₀ hx₀q hx₀ρ.le
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf s) :=
    contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf s
  -- The derivatives of `e ∘ φ_s ∘ q.symm` at `q xₙ` tend to the one at `q x₀`.
  have hA : Tendsto (fun k ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s (x k)) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) (x k) ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (x k)).inverse : E →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x₀ ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x₀).inverse : E →L[ℝ] E)) := by
    exact (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hse)
      ).continuousAt_mfderiv_comp_mfderiv_comp_inverse_mfderiv_chart hφs.contMDiffAt hq₁
        hx₀q).tendsto.comp hx
  -- In the limit, `ker P` is carried onto `V` by the transport, read at both ends.
  set K₀ := unstableSetChartKerEquiv g hf hn hq hρq hU hx₀q hx₀ρ hPx₀
  let e₀ : LinearMap.ker (P : E →ₗ[ℝ] E) ≃L[ℝ] V :=
    (K₀.symm.trans ((unstableSetTangentEquiv g hf r s x₀).trans D)).toContinuousLinearEquiv
  have he₀ (v : LinearMap.ker (P : E →ₗ[ℝ] E)) :
      (e₀ v : E) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x₀ ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x₀).inverse : E →L[ℝ] E) v := by
    rw [LinearEquiv.coe_toContinuousLinearEquiv']
    exact coe_unstableSetChartKerEquiv_symm_trans_apply g hf hn hq hρq hU hx₀q hx₀ρ hPx₀ s D hD v
  have hι : Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)) =
      Module.finrank ℝ (LinearMap.ker (P : E →ₗ[ℝ] E)) :=
    (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent hr).trans
      (unstableTangentChartKerEquiv g hf hn hq hρq hU ((norm_nonneg _).trans_lt hx₀ρ) hrq
        hr0).finrank_eq
  obtain ⟨ψ, hψ, hgraph⟩ :=
    ContinuousLinearMap.exists_tendsto_zero_eventually_map_range_graph_eq hH hA hφ he₀
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hgraph,
    ContinuousLinearMap.eventually_exists_projectionOntoL_comp_graph_eq_and_map_eq hH hA hφ he₀
      hι] with k hk ⟨F, hF, hFo⟩
  refine ⟨hk, F, hF, ?_⟩
  rw [hFo, LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, ← Orientation.map_trans,
    ← orientation_map_unstableSetChartKerEquiv_symm_trans_unstableSetTangentEquiv g hf hr or hx₀
      hn hq hρq hU hrq hr0 hx₀q hx₀ρ hs s, ← Orientation.map_trans, ← Orientation.map_trans]
  rw [LinearEquiv.trans_assoc]

include hn hq hρq hU in
/-- **Out of a box chart, the projected derivatives on graphs of small slope have uniformly bounded
inverses.** Let `q` be a box chart at `r` that reads the unstable set `W^u(r)` as `ker P` on the
closed ball of radius `ρ`, as in
`SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientation_map_eq`, and
`x₀ ∈ W^u(r)` a point of the source of `q` read in the open ball. Let `xₙ → x₀`, `φₙ → 0` linear
maps from `ker P` to a subspace `C` of `E`, `e` a chart of the maximal `C¹` atlas at `φ_s x₀`, `D`
the linear equivalence, given by the differential of `e` at `φ_s x₀`, from the tangent space of the
unstable set at `φ_s x₀` onto a subspace `V` of `E`, and `H` a topological complement of `V`.
Write `Aₙ` for the derivative of the time-`s` map at `xₙ`, read through the differential of `q` at
`xₙ` and that of `e` at `φ_s xₙ`.

Then there is a constant `K` such that, for large `n`, `‖v‖ ≤ K * ‖Fₙ v‖` for every `v ∈ ker P`,
where `Fₙ` is the graph map `v ↦ v + φₙ v` followed by `Aₙ` and the projection onto `V` along `H`:
the maps that
`SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientation_map_eq`
shows to be eventually invertible. -/
theorem exists_eventually_norm_le_mul_norm_projectionOntoL_comp
    {x₀ : M} (hx₀ : x₀ ∈ (negGradientFlow g hf).unstableSet r) (hx₀q : x₀ ∈ q.source)
    (hx₀ρ : ‖q x₀‖ < ρ) (s : ℝ) {x : ℕ → M} (hx : Tendsto x atTop (𝓝 x₀))
    {C : Submodule ℝ E} {φ : ℕ → LinearMap.ker (P : E →ₗ[ℝ] E) →L[ℝ] C}
    (hφ : Tendsto φ atTop (𝓝 0))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hse : negGradientFlow g hf s x₀ ∈ e.source) {V H : Submodule ℝ E}
    (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r)
      (negGradientFlow g hf s x₀)) ≃ₗ[ℝ] V)
    (hD : ∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) (v : E))
    (hH : V.IsTopCompl H) :
    ∃ K : ℝ, ∀ᶠ k in atTop, ∀ v : LinearMap.ker (P : E →ₗ[ℝ] E), ‖v‖ ≤ K *
      ‖(V.projectionOntoL H hH ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s (x k)) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) (x k) ∘L
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (x k)).inverse : E →L[ℝ] E) ∘L
          ((LinearMap.ker (P : E →ₗ[ℝ] E)).subtypeL + C.subtypeL ∘L φ k)) v‖ := by
  have hq₁ : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq
  have hPx₀ := apply_chart_eq_zero_of_mem_unstableSet hU hx₀ hx₀q hx₀ρ.le
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf s) :=
    contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf s
  -- The derivatives of `e ∘ φ_s ∘ q.symm` at `q xₙ` tend to the one at `q x₀`, which carries
  -- `ker P` onto `V` by `e₀`.
  have hA := (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hse)
    ).continuousAt_mfderiv_comp_mfderiv_comp_inverse_mfderiv_chart hφs.contMDiffAt hq₁
      hx₀q).tendsto.comp hx
  let e₀ : LinearMap.ker (P : E →ₗ[ℝ] E) ≃L[ℝ] V :=
    ((unstableSetChartKerEquiv g hf hn hq hρq hU hx₀q hx₀ρ hPx₀).symm.trans
      ((unstableSetTangentEquiv g hf r s x₀).trans D)).toContinuousLinearEquiv
  have he₀ (v : LinearMap.ker (P : E →ₗ[ℝ] E)) :
      (e₀ v : E) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x₀ ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x₀).inverse : E →L[ℝ] E) v := by
    rw [LinearEquiv.coe_toContinuousLinearEquiv']
    exact coe_unstableSetChartKerEquiv_symm_trans_apply g hf hn hq hρq hU hx₀q hx₀ρ hPx₀ s D hD v
  exact ⟨_, (ContinuousLinearMap.tendsto_projectionOntoL_comp hH
    (ContinuousLinearMap.tendsto_comp_subtypeL_add_subtypeL_comp hA hφ he₀)
      ).eventually_norm_le_mul_norm_apply fun v ↦ by
    simpa using (e₀.symm : V →L[ℝ] LinearMap.ker (P : E →ₗ[ℝ] E)).le_opNorm (e₀ v)⟩

end SymplecticGeometry

end
