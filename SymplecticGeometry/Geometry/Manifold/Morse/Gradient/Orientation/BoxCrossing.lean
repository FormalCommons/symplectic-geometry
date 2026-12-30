/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxExit
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxTransit
import SymplecticGeometry.Analysis.Normed.Operator.ConeGraph
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.UnstableExpansion
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity

/-!
# Through a box chart and out of it: graphs over the unstable factor carry the unstable orientation

Let `B` be a box chart at a nondegenerate critical point `r` of a `C²` function `f` whose Morse
index is neither `0` nor `finrank ℝ E`, `φ` the negative gradient flow, and `or` an orientation
of `unstableTangent g hf r`. Suppose that `B` reads the unstable set of `r` as `ker B.P` on a
closed ball of radius `ρ` in the target of its chart. Take readings `wₙ → w₀`, passage times
`tₙ → ∞` and graphs `{(τₙ u, u)}` with `τₙ → τ₀`, as in
`eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto`,
and suppose that the ends `φ_{tₙ} (B.read wₙ)` of the passages tend to a point `x₀` of the
unstable set of `r` whose backward orbit stays in the open ball of radius `ρ`. Take a time `s`, a
chart `e` at `φ_s x₀` and a complement `H` of the reading `V` of the tangent space of the unstable
set there, as in
`SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientation_map_eq`.

This file shows that, for large `n`, the derivative of the time-`(tₙ + s)` map at `B.read wₙ`,
read through the box chart at the start and through `e` at the end, maps the graph of `τₙ` onto
graphs over `V` of linear maps into `H` tending to `0`, and that this derivative on the graph,
followed by the projection onto `V` along `H`, carries the orientation of `B.unstable` given by
`or` to the orientation of the unstable set at `φ_s x₀`, read through `e`. It also shows that
these maps from `B.unstable` to `V` have inverses whose norms tend to `0`.

## Main results

* `NegGradientBoxChart.eventually_exists_tendsto_zero_map_range_prod_eq_and_orientation_map_eq`:
  the graphs at the end and the orientation that they carry, as above.
* `eventually_exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_projectionOntoL_comp`:
  constants `Cₙ → 0` with `‖u‖ ≤ Cₙ ‖Fₙ u‖`, where `Fₙ` is the projected derivative on the graph.
* `NegGradientBoxChart.mfderiv_negGradientFlow_add_comp_addL_comp_prod_eq`: the factorization of
  the derivative on the graph that both proofs use.

The chain rule splits the time-`(tₙ + s)` map at `φ_{tₙ} (B.read wₙ)`. The passage through the box
(`eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto`)
carries the graph of `τₙ` onto graphs of slopes `τₙ' → 0`, with an isomorphism of positive
determinant between the unstable factors, which keeps every orientation; read as linear maps from
`ker B.P` to `range B.P`, the slopes `τₙ'` are the input of the bounded leg out of the box
(`SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientation_map_eq`).
For the bound, the passage has inverses of norm at most `Cₙ' → 0`
(`NegGradientBoxChart.exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_of_tendsto`) and
the leg out of the box has inverses of bounded norm
(`SymplecticGeometry.exists_eventually_norm_le_mul_norm_projectionOntoL_comp`). This is the
passage of tangent spaces through a box, and beyond it for a bounded time, in the
λ-lemma ([PalisdeMelo1982], Chapter 2, §7).

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {r : M} (B : NegGradientBoxChart g hf r)

/-- Linear maps `B.unstable →L[ℝ] B.stable` tending to `0`, read as linear maps from `ker B.P` to
`range B.P` through `B.unstableEquivKer` and `B.stableEquivRange`, tend to `0`. -/
theorem tendsto_stableEquivRange_comp_comp_unstableEquivKer_symm {α : Type*} {l : Filter α}
    {τ : α → B.unstable →L[ℝ] B.stable} :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Tendsto τ l (𝓝 0) → Tendsto (fun a ↦
      (B.stableEquivRange : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E)) ∘L τ a ∘L
        (B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable))
      l (𝓝 0) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hτ
  have hc : Continuous fun σ : B.unstable →L[ℝ] B.stable ↦
      (B.stableEquivRange : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E)) ∘L σ ∘L
        (B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable) := by
    fun_prop
  simpa [Function.comp_def] using (hc.tendsto 0).comp hτ

/-- **Through a box chart and out of it, the derivative on a graph factors through the passage.**
Let `y = B.read w` and `x = φ_t y` lie in the source of `B.q`, and suppose that `Dₜ`, the
derivative at `B.addL w` of the time map `B.q ∘ φ t ∘ B.q.symm` read in `B.stable × B.unstable`,
maps the graph `{(τ u, u)}` onto the graph `{(τ' u, u)}`. Let `e` be a partial homeomorphism of
`M` into `E` and `s` a time. Then the derivative of the time-`(t + s)` map at `y`, read through
`B.addL` and the differential of `B.q` at `y` at the start and through the differential of `e` at
the end, is on the graph of `τ` the composite of the passage `u ↦ (Dₜ (τ u, u)).2` of
`B.unstable`, the equivalence `B.unstableEquivKer` onto `ker B.P`, the graph map `k ↦ k + φ' k`,
where `φ'` is `τ'` read as a linear map from `ker B.P` to `range B.P`, and the derivative of the
time-`s` map at `x`, read through the differential of `B.q` at `x` and that of `e`. -/
theorem mfderiv_negGradientFlow_add_comp_addL_comp_prod_eq
    {e : OpenPartialHomeomorph M E} {w : B.stable × B.unstable} {t s : ℝ}
    {τ τ' : B.unstable →L[ℝ] B.stable} (hwq : B.addL w ∈ B.q.target)
    (hxq : negGradientFlow g hf t (B.read w) ∈ B.q.source)
    (hgraph : Submodule.map ((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL w))).comp B.addL :
          B.stable × B.unstable →L[ℝ] B.stable × B.unstable) :
            B.stable × B.unstable →ₗ[ℝ] B.stable × B.unstable)
        (LinearMap.range (τ.prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
      LinearMap.range (τ'.prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) :
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (t + s) (B.read w)) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (t + s)) (B.read w) ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (B.read w)).inverse : E →L[ℝ] E) ∘L B.addL) ∘L
        τ.prod (.id ℝ B.unstable) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s (negGradientFlow g hf t (B.read w))) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) (negGradientFlow g hf t (B.read w)) ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf t (B.read w))).inverse :
            E →L[ℝ] E) ∘L
        ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).subtypeL +
          (LinearMap.range (B.P : E →ₗ[ℝ] E)).subtypeL ∘L
            ((B.stableEquivRange : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E)) ∘L τ' ∘L
              (B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable))) ∘L
        (B.unstableEquivKer : B.unstable →L[ℝ] LinearMap.ker (B.P : E →ₗ[ℝ] E)) ∘L
        (ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
          (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
            (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL w))).comp B.addL) ∘L
          τ.prod (.id ℝ B.unstable)) := by
  -- The norm on `B.unstable` that `ContinuousLinearMap.map_range_prod_eq_range_prod_iff` uses.
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hq₁ := B.mem_maximalAtlas_one
  set y := B.read w
  set x := negGradientFlow g hf t y
  have hy : y ∈ B.q.source := B.read_mem_source hwq
  have hφd (u : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (negGradientFlow g hf u) :=
    contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf u
  -- The derivative of the passage, read in the chart `B.q` at both ends.
  set T := fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL w)
  -- The chain rule splits the time-`(t + s)` map at `x`.
  have hadd : negGradientFlow g hf (t + s) = negGradientFlow g hf s ∘
      negGradientFlow g hf t := funext fun z ↦ by
    rw [add_comm, Function.comp_apply, Flow.map_add]
  have hsplit : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (t + s) y) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (t + s)) y ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q y).inverse : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s) x ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q x).inverse : E →L[ℝ] E) ∘L T := by
    have h := mfderiv_comp_comp_inverse_mfderiv_chart_eq_comp_fderiv hq₁ hq₁ hy hxq
      ((hφd s).mdifferentiableAt one_ne_zero) ((hφd t).mdifferentiableAt one_ne_zero)
    rw [B.apply_read hwq] at h
    rw [hadd]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`.
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e _) (DFunLike.congr_fun h v)
  -- The passage carries `(τ u, u)` to `(τ' (L u), L u)`.
  have hfst := (ContinuousLinearMap.map_range_prod_eq_range_prod_iff.1 hgraph).2
  set L := ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
    (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp T).comp B.addL) ∘L
      τ.prod (.id ℝ B.unstable) with hL
  set G : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] E :=
    (LinearMap.ker (B.P : E →ₗ[ℝ] E)).subtypeL +
      (LinearMap.range (B.P : E →ₗ[ℝ] E)).subtypeL ∘L
        ((B.stableEquivRange : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E)) ∘L τ' ∘L
          (B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable)) with hG
  have hTu (u : B.unstable) : T (B.addL (τ u, u)) = G (B.unstableEquivKer (L u)) := by
    have h := hfst u
    rw [← B.addL_addLEquiv_symm (T (B.addL (τ u, u)))]
    have hR : B.addLEquiv.symm (T (B.addL (τ u, u))) = (τ' (L u), L u) :=
      Prod.ext (by simpa [hL] using h.symm) (by simp [hL])
    rw [hR, addL_apply_eq_add, hG]
    simp [add_comm]
  rw [hsplit]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp [← hTu]

/-- **Through a box chart and out of it for a bounded time, graphs over the unstable factor carry
the unstable orientation.** Let `B` be a box chart at a nondegenerate critical point `r` whose
Morse index is neither `0` nor `finrank ℝ E`, `φ` the negative gradient flow, and `or` an
orientation of `unstableTangent g hf r`, which the differential of `B.q` at `r`
(`SymplecticGeometry.unstableTangentChartKerEquiv`) followed by `B.unstableEquivKer.symm` carries
to an orientation of `B.unstable`. Suppose that the closed ball of radius `ρ` lies in the target
of `B.q` and that `B.q.symm w`, for `w` in it, lies in the unstable set of `r` exactly when
`B.P w = 0`.

Then for every small `δ > 0` the following holds; the set of such `δ` depends only on `B`, `r`,
`or`, `ρ` and the hypotheses above, so that `δ` may be chosen before the point `x₀` below. Let
`x₀` be a point of the unstable set of `r` whose orbit lies in the source of `B.q`, with readings
in the open ball of radius `ρ`, at every time `u ≤ 0`; let `s` be a time, `e` a chart of the
maximal `C¹` atlas at `φ_s x₀`, `D` the linear equivalence given by the differential of `e` from
the tangent space of the unstable set at `φ_s x₀` onto a subspace `V` of `E`, and `H` a
topological complement of `V`. Let `wₙ`, `w₀`, `tₙ`, `τₙ`, `τ₀` be as in
`eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto`
for `δ`, and suppose that `φ_{tₙ} (B.read wₙ)` tends to `x₀`. Write `Aₙ` for the derivative of the
time-`(tₙ + s)` map at `B.read wₙ`, read through `B.addL` and the differential of `B.q` at the
start and through the differential of `e` at the end. Then there are linear maps
`ψₙ : V →L[ℝ] H` tending to `0` such that, for large `n`, `Aₙ` maps the graph `{(τₙ u, u)}` onto
the graph `{v + ψₙ v}` of `ψₙ` over `V`, and `Aₙ` on the graph of `τₙ` followed by the projection
onto `V` along `H`, as a map from `B.unstable` to `V`, is a continuous linear equivalence carrying
the orientation of `B.unstable` given by `or` to the image under `D` of
`SymplecticGeometry.unstableSetOrientation g hf hr or` at `φ_s x₀`. -/
theorem eventually_exists_tendsto_zero_map_range_prod_eq_and_orientation_map_eq
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E)
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    {ρ : ℝ} (hρq : closedBall (0 : E) ρ ⊆ B.q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ (negGradientFlow g hf).unstableSet r ↔ B.P w = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0,
      ∀ {x₀ : M} (hx₀ : x₀ ∈ (negGradientFlow g hf).unstableSet r)
        (hs : ∀ u ≤ 0, negGradientFlow g hf u x₀ ∈ B.q.source ∧
          ‖B.q (negGradientFlow g hf u x₀)‖ < ρ)
        (s : ℝ) {e : OpenPartialHomeomorph M E}, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M →
        negGradientFlow g hf s x₀ ∈ e.source → ∀ {V H : Submodule ℝ E}
        (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r)
          (negGradientFlow g hf s x₀)) ≃ₗ[ℝ] V),
        (∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) (v : E)) →
        ∀ hH : V.IsTopCompl H,
      ∀ (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable) (t : ℕ → ℝ)
        (τ : ℕ → B.unstable →L[ℝ] B.stable) (τ₀ : B.unstable →L[ℝ] B.stable),
      Tendsto w atTop (𝓝 w₀) → Tendsto τ atTop (𝓝 τ₀) → Tendsto t atTop atTop →
      B.addL w₀ ∈ B.q.target →
      (∀ u, 0 ≤ u → negGradientFlow g hf u (B.read w₀) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read w₀))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) →
      (∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read (w n)))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      Tendsto (fun n ↦ negGradientFlow g hf (t n) (B.read (w n))) atTop (𝓝 x₀) →
      ∃ ψ : ℕ → V →L[ℝ] H, Tendsto ψ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        Submodule.map (((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e
            (negGradientFlow g hf (t n + s) (B.read (w n))) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (t n + s)) (B.read (w n)) ∘L
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (B.read (w n))).inverse : E →L[ℝ] E) ∘L B.addL :
              B.stable × B.unstable →L[ℝ] E) : B.stable × B.unstable →ₗ[ℝ] E)
          (LinearMap.range
            ((τ n).prod (.id ℝ B.unstable) : B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
          LinearMap.range ((V.subtypeL + H.subtypeL ∘L ψ n : V →L[ℝ] E) : V →ₗ[ℝ] E) ∧
        ∃ F : B.unstable ≃L[ℝ] V,
          (F : B.unstable →L[ℝ] V) = V.projectionOntoL H hH ∘L
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (t n + s) (B.read (w n))) ∘L
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (t n + s)) (B.read (w n)) ∘L
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (B.read (w n))).inverse : E →L[ℝ] E) ∘L
              B.addL) ∘L (τ n).prod (.id ℝ B.unstable) ∧
          Orientation.map _ F.toLinearEquiv
            (Orientation.map _ B.unstableEquivKer.symm.toLinearEquiv
              (Orientation.map _ (unstableTangentChartKerEquiv g hf one_le_two B.mem_maximalAtlas
                hρq hU ((norm_nonneg _).trans_lt (hs 0 le_rfl).2) B.mem_source B.apply_self)
                or)) =
            Orientation.map _ D
              (unstableSetOrientation g hf hr or (Flow.isInvariant_unstableSet _ r s hx₀)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hpass :=
    B.eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto hr
      hind hind'
  filter_upwards [hpass] with δ hδ x₀ hx₀ hs s e he hse V H D hD hH w w₀ t τ τ₀ hw hτ ht hw₀q hw₀
    hwn hx
  obtain ⟨τ', hτ'0, hτ'⟩ := hδ w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  -- The slopes at the end of the passage, read as linear maps from `ker B.P` to `range B.P`.
  set φ' : ℕ → LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E) :=
    fun n ↦ (B.stableEquivRange : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E)) ∘L τ' n ∘L
      (B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable) with hφ'
  have hφ'0 : Tendsto φ' atTop (𝓝 0) :=
    B.tendsto_stableEquivRange_comp_comp_unstableEquivKer_symm hτ'0
  obtain ⟨ψ, hψ, hexit⟩ :=
    SymplecticGeometry.exists_tendsto_zero_eventually_map_range_graph_eq_and_orientation_map_eq
    g hf hr one_le_two B.mem_maximalAtlas hρq hU B.mem_source B.apply_self or hx₀ hs s hx hφ'0 he
    hse D hD hH
  refine ⟨ψ, hψ, ?_⟩
  have hwq : ∀ᶠ n in atTop, B.addL (w n) ∈ B.q.target :=
    ((B.addL.continuous.tendsto w₀).comp hw).eventually (B.q.open_target.mem_nhds hw₀q)
  filter_upwards [hτ', hexit, hwn, hwq, ht.eventually_ge_atTop 0]
    with n ⟨hgraph, hdet⟩ ⟨hk, F', hF', hFo⟩ hwn hwq ht0
  have hxq : negGradientFlow g hf (t n) (B.read (w n)) ∈ B.q.source :=
    (hwn (t n) ⟨ht0, le_rfl⟩).1
  -- On the graph of `τₙ`, the whole derivative factors through the graph map of `φ' n`, after
  -- the passage `L`, which is invertible.
  obtain ⟨Le, hLe⟩ := (ContinuousLinearMap.map_range_prod_eq_range_prod_iff.1 hgraph).1
  have hcomp := B.mfderiv_negGradientFlow_add_comp_addL_comp_prod_eq (e := e) (s := s) hwq hxq
    hgraph
  rw [← hLe] at hcomp
  have hsurj : LinearMap.range (((B.unstableEquivKer : B.unstable →L[ℝ]
      LinearMap.ker (B.P : E →ₗ[ℝ] E)) ∘L (Le : B.unstable →L[ℝ] B.unstable) :
        B.unstable →L[ℝ] LinearMap.ker (B.P : E →ₗ[ℝ] E)) :
          B.unstable →ₗ[ℝ] LinearMap.ker (B.P : E →ₗ[ℝ] E)) = ⊤ :=
    LinearMap.range_eq_top.2 fun k ↦ ⟨Le.symm (B.unstableEquivKer.symm k), by simp⟩
  refine ⟨?_, Le.trans (B.unstableEquivKer.trans F'), ?_, ?_⟩
  · rw [← hk, ← LinearMap.range_comp, ← ContinuousLinearMap.toLinearMap_comp, hcomp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
      ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp_of_range_eq_top _ hsurj]
  · rw [hcomp]
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simpa [hφ'] using congrArg (fun A : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] V ↦
      A (B.unstableEquivKer (Le u))) hF'
  · -- The passage keeps the orientation of `B.unstable`, since `L` has positive determinant.
    have hcard : Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)) =
        Module.finrank ℝ B.unstable :=
      (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent hr).trans
        ((unstableTangentChartKerEquiv g hf one_le_two B.mem_maximalAtlas hρq hU
          ((norm_nonneg _).trans_lt (hs 0 le_rfl).2) B.mem_source
            B.apply_self).finrank_eq.trans B.unstableEquivKer.toLinearEquiv.finrank_eq.symm)
    rw [← hLe] at hdet
    rw [ContinuousLinearEquiv.trans_toLinearEquiv, ContinuousLinearEquiv.trans_toLinearEquiv,
      Orientation.map_trans, (Orientation.map_eq_iff_det_pos _ _ hcard).2 hdet,
      ← Orientation.map_trans, ← LinearEquiv.trans_assoc, ContinuousLinearEquiv.toLinearEquiv_symm,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_trans]
    exact hFo

/-- **Through a box chart and out of it for a bounded time, the inverses of the projected
derivatives on graphs tend to `0`.** Let `B` be a box chart at a nondegenerate critical point `r`
whose Morse index is neither `0` nor `finrank ℝ E`, and `φ` the negative gradient flow. Suppose
that the closed ball of radius `ρ` lies in the target of `B.q` and that `B.q.symm w`, for `w` in
it, lies in the unstable set of `r` exactly when `B.P w = 0`.

Then for every small `δ > 0` the following holds; the set of such `δ` depends only on `B`, `r`
and the hypotheses above. Let `x₀` be a point of the unstable set of `r` in the source of `B.q`
with `‖B.q x₀‖ < ρ`, `s` a time, `e` a chart of the maximal `C¹` atlas at `φ_s x₀`, `D` the
linear equivalence given by the differential of `e` from the tangent space of the unstable set at
`φ_s x₀` onto a subspace `V` of `E`, and `H` a topological complement of `V`. Let `wₙ`, `w₀`,
`tₙ`, `τₙ`, `τ₀` be as in
`eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto` for `δ`,
and suppose that `φ_{tₙ} (B.read wₙ)` tends to `x₀`. Write `Aₙ` for the derivative of the
time-`(tₙ + s)` map at `B.read wₙ`, read through `B.addL` and the differential of `B.q` at the
start and through the differential of `e` at the end. Then there are constants `Cₙ → 0` such that,
for large `n`, `‖u‖ ≤ Cₙ ‖Fₙ u‖` for every `u : B.unstable`, where `Fₙ` is `Aₙ` on the graph
`{(τₙ u, u)}` followed by the projection onto `V` along `H`: the maps that
`eventually_exists_tendsto_zero_map_range_prod_eq_and_orientation_map_eq` shows to be eventually
continuous linear equivalences. The norm on `B.unstable` is the one given by the metric `g`. -/
theorem eventually_exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_projectionOntoL_comp
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E)
    {ρ : ℝ} (hρq : closedBall (0 : E) ρ ⊆ B.q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ (negGradientFlow g hf).unstableSet r ↔ B.P w = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0,
      ∀ {x₀ : M}, x₀ ∈ (negGradientFlow g hf).unstableSet r → x₀ ∈ B.q.source → ‖B.q x₀‖ < ρ →
        ∀ (s : ℝ) {e : OpenPartialHomeomorph M E}, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M →
        negGradientFlow g hf s x₀ ∈ e.source → ∀ {V H : Submodule ℝ E}
        (D : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r)
          (negGradientFlow g hf s x₀)) ≃ₗ[ℝ] V),
        (∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s x₀) (v : E)) →
        ∀ hH : V.IsTopCompl H,
      ∀ (w : ℕ → B.stable × B.unstable) (w₀ : B.stable × B.unstable) (t : ℕ → ℝ)
        (τ : ℕ → B.unstable →L[ℝ] B.stable) (τ₀ : B.unstable →L[ℝ] B.stable),
      Tendsto w atTop (𝓝 w₀) → Tendsto τ atTop (𝓝 τ₀) → Tendsto t atTop atTop →
      B.addL w₀ ∈ B.q.target →
      (∀ u, 0 ≤ u → negGradientFlow g hf u (B.read w₀) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read w₀))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read w₀)) = 0) →
      (∀ᶠ n in atTop, ∀ u ∈ Icc 0 (t n), negGradientFlow g hf u (B.read (w n)) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read (w n)))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      Tendsto (fun n ↦ negGradientFlow g hf (t n) (B.read (w n))) atTop (𝓝 x₀) →
      ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ u : B.unstable,
        ‖u‖ ≤ C n * ‖(V.projectionOntoL H hH ∘L
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (t n + s) (B.read (w n))) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (t n + s)) (B.read (w n)) ∘L
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (B.read (w n))).inverse : E →L[ℝ] E) ∘L
            B.addL) ∘L (τ n).prod (.id ℝ B.unstable)) u‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  filter_upwards [
    B.eventually_exists_tendsto_zero_and_eventually_map_range_prod_eq_and_det_pos_of_tendsto hr hind
      hind',
    B.exists_tendsto_zero_and_eventually_forall_norm_le_mul_norm_of_tendsto hr hind hind']
    with δ hδ hδC x₀ hx₀ hx₀q hx₀ρ s e he hse V H D hD hH w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn hx
  obtain ⟨τ', hτ'0, hτ'⟩ := hδ w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  obtain ⟨C', hC'0, hC'⟩ := hδC w w₀ t τ τ₀ hw hτ ht hw₀q hw₀ hwn
  -- The leg out of the box has uniformly bounded inverses, and the passage has inverses `→ 0`.
  obtain ⟨K, hK⟩ := exists_eventually_norm_le_mul_norm_projectionOntoL_comp g hf one_le_two
    B.mem_maximalAtlas hρq hU hx₀ hx₀q hx₀ρ s hx
    (B.tendsto_stableEquivRange_comp_comp_unstableEquivKer_symm hτ'0) he hse D hD hH
  set c := ‖(B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable)‖
  refine ⟨fun n ↦ |C' n| * c * K, by simpa using (hC'0.abs.mul_const c).mul_const K, ?_⟩
  have hwq : ∀ᶠ n in atTop, B.addL (w n) ∈ B.q.target :=
    ((B.addL.continuous.tendsto w₀).comp hw).eventually (B.q.open_target.mem_nhds hw₀q)
  filter_upwards [hτ', hC', hK, hwn, hwq, ht.eventually_ge_atTop 0]
    with n ⟨hgraph, _⟩ hC' hK hwn hwq ht0 u
  have hxq : negGradientFlow g hf (t n) (B.read (w n)) ∈ B.q.source :=
    (hwn (t n) ⟨ht0, le_rfl⟩).1
  rw [B.mfderiv_negGradientFlow_add_comp_addL_comp_prod_eq (e := e) (s := s) hwq hxq hgraph]
  -- The derivative on the graph is the passage `L`, then `B.unstableEquivKer`, then the leg
  -- `F` out of the box.
  set L := ContinuousLinearMap.snd ℝ B.stable B.unstable ∘L
    (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
      (fderiv ℝ (B.q ∘ negGradientFlow g hf (t n) ∘ B.q.symm) (B.addL (w n)))).comp B.addL) ∘L
        (τ n).prod (.id ℝ B.unstable)
  set F := V.projectionOntoL H hH ∘L
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s (negGradientFlow g hf (t n)
      (B.read (w n)))) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s)
        (negGradientFlow g hf (t n) (B.read (w n))) ∘L
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf (t n) (B.read (w n)))).inverse :
          E →L[ℝ] E) ∘L
      ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).subtypeL +
        (LinearMap.range (B.P : E →ₗ[ℝ] E)).subtypeL ∘L
          ((B.stableEquivRange : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E)) ∘L τ' n ∘L
            (B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable)))
  have hF : (V.projectionOntoL H hH ∘L
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf s (negGradientFlow g hf (t n)
        (B.read (w n)))) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf s)
          (negGradientFlow g hf (t n) (B.read (w n))) ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) B.q (negGradientFlow g hf (t n) (B.read (w n)))).inverse :
            E →L[ℝ] E) ∘L
        ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).subtypeL +
          (LinearMap.range (B.P : E →ₗ[ℝ] E)).subtypeL ∘L
            ((B.stableEquivRange : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E)) ∘L τ' n ∘L
              (B.unstableEquivKer.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable))) ∘L
        (B.unstableEquivKer : B.unstable →L[ℝ] LinearMap.ker (B.P : E →ₗ[ℝ] E)) ∘L L)) u =
      F (B.unstableEquivKer (L u)) := by
    simp only [F, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hF]
  have hLu : ‖L u‖ ≤ c * ‖B.unstableEquivKer (L u)‖ := by
    simpa using (B.unstableEquivKer.symm :
      LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable).le_opNorm (B.unstableEquivKer (L u))
  calc ‖u‖ ≤ |C' n| * ‖L u‖ :=
        (hC' u).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    _ ≤ |C' n| * (c * (K * ‖F (B.unstableEquivKer (L u))‖)) := by
      gcongr
      exact hLu.trans (mul_le_mul_of_nonneg_left (hK _) (by positivity))
    _ = |C' n| * c * K * ‖F (B.unstableEquivKer (L u))‖ := by ring

end NegGradientBoxChart

end SymplecticGeometry

end
