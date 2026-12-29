/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Unstable
public import Mathlib.Topology.Algebra.Module.Complement
import SymplecticGeometry.Analysis.Normed.Operator.GraphLimit
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# From the local unstable disc of a box chart, graphs of small slope carry the unstable orientation

Let `r` be a nondegenerate critical point of a `C²` function `f`, `or` an orientation of
`unstableTangent g hf r`, and `q` a box chart at `r`: a chart of the maximal `C^n` atlas, `n ≥ 1`,
with `q r = 0`, a radius `ρ` and a linear map `P` such that `q` reads the unstable set `W^u(r)` as
`ker P` on the closed ball of radius `ρ`. The differential of `q` at `r` carries `or` to an
orientation of `ker P`.

Take a point `x₀ ∈ W^u(r)` whose backward orbit stays in the open ball of `q`, a time `s`, points
`xₙ → x₀`, and subspaces `Gₙ` at `xₙ` whose readings through the differential of `q` are the
graphs `{k + φₙ k}` over `ker P` of linear maps `φₙ → 0` into a subspace `C`, each oriented so
that the projection onto `ker P` along `C` carries it to the orientation of `ker P` given by `or`.
Read the tangent spaces at the images by the time-`s` map in a chart `e` of the maximal `C¹`
atlas at `φ_s x₀`, and choose a topological complement `H` of the reading `V` of the tangent space
of `W^u(r)` at `φ_s x₀`. This file shows that, for large `n`, the derivative of the time-`s` map
at `xₙ` sends `Gₙ` onto a subspace read as a graph over `V` of a linear map into `H`, these maps
tending to `0`, and that the derivative followed by the projection onto `V` along `H` carries the
orientation of `Gₙ` to the orientation of `W^u(r)` at `φ_s x₀`, read through `e`.

## Main results

* `SymplecticGeometry.orientationMap_unstableSetChartKerEquiv_symm_trans_unstableSetTangentEquiv`:
  at a point `x₀` of the local unstable disc, the inverse of the reading of the tangent space of
  `W^u(r)` on `ker P`, followed by the transport for the time `s`, carries the orientation of
  `ker P` given by `or` to `SymplecticGeometry.unstableSetOrientation g hf hr or` at `φ_s x₀`;
* `SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientationMap_eq`:
  the graphs at the time `s` and the orientation they carry, as above.

The derivatives of `e ∘ φ_s ∘ q.symm` at `q xₙ` tend to the one at `q x₀`, since the map is `C¹`
(`ContMDiffAt.continuousAt_mfderiv_comp_inverse_mfderiv_chart`), and the limit maps
`ker P` onto `V`. The statement on graphs and the orientation of the projection then follow from
the linear algebra of `Analysis/Normed/Operator/GraphLimit.lean`
(`ContinuousLinearMap.exists_tendsto_zero_eventually_map_range_graph_eq`,
`ContinuousLinearMap.eventually_exists_projectionOntoL_comp_graph_eq_and_map_eq`), and the
orientation that the limit carries is identified by
`SymplecticGeometry.orientationMap_unstableSetOrientation` and
`SymplecticGeometry.orientationMap_unstableSetTangentEquiv_unstableSetOrientation`. This is the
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

/-- **The unstable orientation read on `ker P`, carried by the flow.** Let `q` be a box chart at
the nondegenerate critical point `r`, as in `SymplecticGeometry.unstableSetBoxChartEquiv`, and
`x₀` a point of the unstable set of `r` whose orbit lies in the open ball of `q` at every time
`u ≤ 0`. Then the inverse of the reading `SymplecticGeometry.unstableSetChartKerEquiv` of the
tangent space of the unstable set at `x₀` on `ker P`, followed by the transport
`SymplecticGeometry.unstableSetTangentEquiv` for a time `s`, sends the orientation of `ker P` that
the differential of `q` at `r` gives to `or` to the orientation
`SymplecticGeometry.unstableSetOrientation g hf hr or` at the image of `x₀` at time `s`. -/
theorem orientationMap_unstableSetChartKerEquiv_symm_trans_unstableSetTangentEquiv
    (hrq : r ∈ q.source) (hr0 : q r = 0)
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    {x₀ : M} (hx₀ : x₀ ∈ (negGradientFlow g hf).unstableSet r) (hx₀q : x₀ ∈ q.source)
    (hx₀ρ : ‖q x₀‖ < ρ)
    (hs : ∀ u ≤ 0, negGradientFlow g hf u x₀ ∈ q.source ∧ ‖q (negGradientFlow g hf u x₀)‖ < ρ)
    (s : ℝ) :
    Orientation.map _ ((unstableSetChartKerEquiv g hf hn hq hρq hU hx₀q hx₀ρ
        (apply_chart_eq_zero_of_mem_unstableSet hU hx₀ hx₀q hx₀ρ.le)).symm.trans
          (unstableSetTangentEquiv g hf r s x₀))
      (Orientation.map _ ((LinearEquiv.ofEq (unstableTangent g hf r)
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) r : Set E))
        (unstableTangent_def g hf r)).trans
        (unstableSetChartKerEquiv g hf hn hq hρq hU hrq
          (by simpa [hr0] using (norm_nonneg _).trans_lt hx₀ρ) (by simp [hr0]))) or) =
      unstableSetOrientation g hf hr or (Flow.isInvariant_unstableSet _ r s hx₀) := by
  have hPx₀ := apply_chart_eq_zero_of_mem_unstableSet hU hx₀ hx₀q hx₀ρ.le
  set K₀ := unstableSetChartKerEquiv g hf hn hq hρq hU hx₀q hx₀ρ hPx₀
  set B₀ := unstableSetBoxChartEquiv g hf hn hq hρq hU hrq hr0 hx₀q hx₀ρ hPx₀
  -- At time `0` the transport followed by the box-chart isomorphism is the box-chart isomorphism.
  have hB : (unstableSetTangentEquiv g hf r 0 x₀).trans
      (unstableSetBoxChartEquiv g hf hn hq hρq hU hrq hr0 (hs 0 le_rfl).1 (hs 0 le_rfl).2
        (apply_chart_eq_zero_of_mem_unstableSet hU (Flow.isInvariant_unstableSet _ r 0 hx₀)
          (hs 0 le_rfl).1 (hs 0 le_rfl).2.le)) = B₀ :=
    LinearEquiv.ext fun v ↦ unstableSetBoxChartEquiv_apply_congr g hf hn hq hρq hU hn hq hrq hr0
      _ _ _ hx₀q hx₀ρ hPx₀ (Flow.map_zero_apply _ x₀) _ v
      (unstableSetTangentEquiv_zero_apply g hf r x₀ v)
  have h₀ := orientationMap_unstableSetOrientation g hf hr or hx₀ hn hq hρq hU hrq hr0 hs
  rw [hB] at h₀
  -- The box-chart isomorphism followed by the reading at `r` is the reading at `x₀`.
  have hK : B₀.trans ((LinearEquiv.ofEq (unstableTangent g hf r)
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) r : Set E))
        (unstableTangent_def g hf r)).trans
      (unstableSetChartKerEquiv g hf hn hq hρq hU hrq
        (by simpa [hr0] using (norm_nonneg _).trans_lt hx₀ρ) (by simp [hr0]))) = K₀ := by
    ext v
    -- `rw [LinearEquiv.trans_apply]` does not match, the module structures of `E` and of the
    -- tangent space at `r` agreeing only up to unfolding.
    refine (congrArg Subtype.val (LinearEquiv.trans_apply v)).trans ?_
    refine (congrArg Subtype.val (LinearEquiv.trans_apply (B₀ v))).trans ?_
    refine (coe_unstableSetChartKerEquiv_apply g hf hn hq hρq hU hrq _ _ _).trans ?_
    exact (mfderiv_unstableSetBoxChartEquiv_apply g hf hn hq hρq hU hrq hr0 hx₀q hx₀ρ hPx₀ v).trans
      (coe_unstableSetChartKerEquiv_apply g hf hn hq hρq hU hx₀q hx₀ρ hPx₀ v).symm
  conv_lhs => rw [← h₀]
  rw [← Orientation.map_trans, ← Orientation.map_trans, ← LinearEquiv.trans_assoc, hK,
    ← LinearEquiv.trans_assoc,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_trans,
    orientationMap_unstableSetTangentEquiv_unstableSetOrientation]

/-- **From the local unstable disc of a box chart, graphs of small slope carry the unstable
orientation for a time `s`.** Let `q` be a box chart at the nondegenerate critical point `r`, as in
`SymplecticGeometry.unstableSetBoxChartEquiv`, and `x₀` a point of the unstable set of `r` whose
orbit lies in the open ball of `q` at every time `u ≤ 0`. Let `xₙ → x₀`, and let `φₙ → 0` be
linear maps from `ker P` to a subspace `C` of `E`. Through the differential of `q` at `xₙ`, the
graph `{k + φₙ k}` of `φₙ` is a subspace `Gₙ` of the tangent space at `xₙ`; orient `Gₙ` so that
the projection onto `ker P` along `C` carries it to the orientation of `ker P` that the
differential of `q` at `r` gives to `or`. Let `e` be a chart of the maximal `C¹` atlas at
`φ_s x₀`, `D` the linear equivalence, given by the differential of `e` at `φ_s x₀`, from the
tangent space of the unstable set at `φ_s x₀` onto a subspace `V` of `E`, and `H` a topological
complement of `V`. Write `Aₙ` for the derivative of the time-`s` map at `xₙ`, read through the
differential of `q` at `xₙ` and that of `e` at `φ_s xₙ`.

Then there are linear maps `ψₙ : V →L[ℝ] H` tending to `0` such that, for large `n`, `Aₙ` maps the
graph of `φₙ` onto the graph `{v + ψₙ v}` of `ψₙ` over `V`, and `Aₙ` on the graph of `φₙ`
followed by the projection onto `V` along `H`, as a map from `ker P` to `V`, is a continuous linear
equivalence carrying the orientation of `ker P` given by `or` to the image under `D` of
`SymplecticGeometry.unstableSetOrientation g hf hr or` at `φ_s x₀`. As the graph map of `φₙ`
carries the orientation of `ker P` to that of `Gₙ`, the last statement says that the derivative
of the time-`s` map followed by the projection along `H` carries the orientation of `Gₙ` to that
of the unstable manifold. -/
theorem exists_tendsto_zero_eventually_map_range_graph_eq_and_orientationMap_eq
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
          (Orientation.map _ ((LinearEquiv.ofEq (unstableTangent g hf r)
            (Submodule.span ℝ
              (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) r : Set E))
            (unstableTangent_def g hf r)).trans
            (unstableSetChartKerEquiv g hf hn hq hρq hU hrq
              (by simpa [hr0] using (norm_nonneg _).trans_lt (hs 0 le_rfl).2)
              (by simp [hr0]))) or) =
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
  have hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (e ∘ negGradientFlow g hf s) x₀ :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hse)).comp x₀
      hφs.contMDiffAt
  have hcomp : ∀ᶠ z in 𝓝 x₀, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ negGradientFlow g hf s) z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s z) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) z := by
    filter_upwards [hφs.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hse)]
      with z hz
    exact mfderiv_comp z (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hz)).mdifferentiableAt one_ne_zero)
      (hφs.mdifferentiableAt one_ne_zero)
  have hA : Tendsto (fun k ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s (x k)) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) (x k) ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (x k)).inverse : E →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x₀ ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x₀).inverse : E →L[ℝ] E)) := by
    have hc := (hh.continuousAt_mfderiv_comp_inverse_mfderiv_chart hq₁ hx₀q).tendsto.comp hx
    rw [hcomp.self_of_nhds] at hc
    refine hc.congr' ((hx.eventually hcomp).mono fun k hk ↦ ?_)
    simp only [Function.comp_apply, hk]
    exact ContinuousLinearMap.comp_assoc _ _ _
  -- In the limit, `ker P` is carried onto `V` by the transport, read at both ends.
  set K₀ := unstableSetChartKerEquiv g hf hn hq hρq hU hx₀q hx₀ρ hPx₀
  let e₀ : LinearMap.ker (P : E →ₗ[ℝ] E) ≃L[ℝ] V :=
    (K₀.symm.trans ((unstableSetTangentEquiv g hf r s x₀).trans D)).toContinuousLinearEquiv
  have he₀ (v : LinearMap.ker (P : E →ₗ[ℝ] E)) :
      (e₀ v : E) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x₀ ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x₀).inverse : E →L[ℝ] E) v := by
    have hv := coe_unstableSetChartKerEquiv_apply g hf hn hq hρq hU hx₀q hx₀ρ hPx₀ (K₀.symm v)
    rw [LinearEquiv.apply_symm_apply] at hv
    have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x₀).inverse (v : E) = (K₀.symm v : E) := by
      rw [hv]
      exact (isInvertible_mfderiv_chart hq₁ hx₀q).inverse_apply_self _
    simp only [e₀, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply]
    rw [hD, unstableSetTangentEquiv_apply]
    -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`.
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e _)
      (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x₀) hinv.symm)
  have hι : Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)) =
      Module.finrank ℝ (LinearMap.ker (P : E →ₗ[ℝ] E)) :=
    (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent hr).trans
      ((LinearEquiv.ofEq (unstableTangent g hf r)
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) r : Set E))
        (unstableTangent_def g hf r)).trans
        (unstableSetChartKerEquiv g hf hn hq hρq hU hrq
          (by simpa [hr0] using (norm_nonneg _).trans_lt hx₀ρ) (by simp [hr0]))).finrank_eq
  obtain ⟨ψ, hψ, hgraph⟩ :=
    ContinuousLinearMap.exists_tendsto_zero_eventually_map_range_graph_eq hH hA hφ he₀
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hgraph,
    ContinuousLinearMap.eventually_exists_projectionOntoL_comp_graph_eq_and_map_eq hH hA hφ he₀
      hι] with k hk ⟨F, hF, hFo⟩
  refine ⟨hk, F, hF, ?_⟩
  rw [hFo, LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, ← Orientation.map_trans,
    ← orientationMap_unstableSetChartKerEquiv_symm_trans_unstableSetTangentEquiv g hf hr hn hq hρq
      hU hrq hr0 or hx₀ hx₀q hx₀ρ hs s, ← Orientation.map_trans, ← Orientation.map_trans]
  rw [LinearEquiv.trans_assoc]

end SymplecticGeometry

end
