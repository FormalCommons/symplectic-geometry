/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BoxTransition
public import SymplecticGeometry.Analysis.Normed.Operator.ConeGraph
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Analysis.Normed.Module.BoundedComplement
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerStep
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Derivative
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
import SymplecticGeometry.LinearAlgebra.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# A bound on the linear slices, uniform along an orbit into the next box

Let the negative gradient of `f` be Morse–Smale, `c` and `c'` critical points with box charts `B`
and `B'`, and `z` a point of the unstable factor of `B` whose orbit under the negative gradient
flow `φ` tends to `c'`. For a time `T`, let `V_T` be the image of `ker B.P` under the derivative
of the transition `B'.q ∘ φ T ∘ B.q.symm` at the reading of `z`, read in
`range B'.P × ker B'.P`. This is the tangent space of the unstable set of `c` carried to box `c'`,
and `exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` (`CornerStep.lean`) builds the
entrance discs of box `c'` with any slope above that of a linear map
`σ : ker B'.P →L[ℝ] range B'.P` whose graph lies in `V_T` and whose values lie in a complement
`C` of the slice space `{x | (x, 0) ∈ V_T}`.

This file shows that such a `σ` can be chosen of norm at most a constant `K` that does not
depend on `T`, for all `T` after some `T₀`: the theorem
`SymplecticGeometry.exists_forall_ge_exists_isCompl_nnnorm_le_comp_negGradientFlow`. When one
glues through several boxes, this gives a slope bound for box `c'` that serves every transition
time, so that the radius of box `c'` can be chosen after it.
`SymplecticGeometry.exists_forall_ge_lipschitzOnWith_read_image_exits_comp_negGradientFlow` puts
this bound into the theorem of `CornerStep.lean`: one slope `L'` for the entrance discs of box
`c'` that serves every transition time `T ≥ T₁`, while the entrance point read in `B'` tends to
`0`. The `σ` that the theorem of `CornerStep.lean` returns for the complement `C` is the one of
norm at most `K`, since a linear map with values in `C` and graph in `V_T` is unique.

The proof follows the orbit into box `c'`. After some time `T₀` the orbit reads in the open box
of a radius `δ` on the stable axis of `B'`
(`SymplecticGeometry.NegGradientBoxChart.eventually_negGradientFlow_mem_box_of_tendsto`). At `T₀`,
the transversality of the stable set of `c'` to the unstable set of `c`
(`SymplecticGeometry.map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_inl_eq_top`) makes
`V_{T₀}` contain the graph of a linear map, of some slope `S₀` in box coordinates. For `T ≥ T₀`,
the chain rule (`SymplecticGeometry.fderiv_comp_negGradientFlow_add_comp_symm`) writes the
derivative at time `T` as the derivative of the box time map for `T - T₀` composed with that at
`T₀`. Along the stable axis the box derivative keeps graphs of every slope `R ≥ L`
(`SymplecticGeometry.NegGradientBoxChart.exists_forall_mapsConeGraphs_of_snd_eq_zero`), where `L`
and `δ` are chosen before `T₀`, so `V_T` contains a graph of slope at most `max S₀ L`
(`SymplecticGeometry.exists_nnnorm_le_forall_prodMk_mem_map_fderiv_comp_negGradientFlow`). Graphs
are moved between box coordinates and `range B'.P × ker B'.P` by
`SymplecticGeometry.NegGradientBoxChart.forall_prodMk_mem_map_symm_iff_forall_addL_mem`. A
complement with a bounded projection
(`Submodule.exists_isCompl_and_norm_le_sqrt_finrank_add_mul`) then gives `C` and `σ`.

This is the step of the λ-lemma that follows tangent spaces along an orbit
([PalisdeMelo1982], Chapter 2, §7).

## Main results

* `SymplecticGeometry.exists_nnnorm_le_forall_prodMk_mem_map_fderiv_comp_negGradientFlow`: once
  the orbit reads in a box of `B'` on its stable axis, a graph of slope at most `R` in `V_{T₀}`
  gives, at every later time `T`, a graph in `V_T` over `ker B'.P` whose norm is bounded
  independently of `T`.
* `SymplecticGeometry.exists_forall_ge_exists_isCompl_nnnorm_le_comp_negGradientFlow`: the bound
  `K` and the time `T₀`.
* `SymplecticGeometry.exists_forall_ge_lipschitzOnWith_read_image_exits_comp_negGradientFlow`:
  the entrance discs of `CornerStep.lean` at one slope `L'`, chosen before the transition time.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **Graphs of bounded slope propagate along the orbit into the next box.** Let `z₁` lie in the
target of the chart of the box chart `B` and let `W` be a subspace of the model space. Let `R` be
a slope that the derivatives of the box time maps of `B'` keep along every piece of orbit that
reads in the open `δ`-box of `B'` on its stable axis, and let the orbit of `B.q.symm z₁` read in
that box at every time `t ≥ T₀`: in the source of `B'.q`, in `range B'.P`, and with stable
coordinate of norm less than `δ`. If the image `V_{T₀}` of `W` under the derivative at `z₁` of
`B'.q ∘ φ T₀ ∘ B.q.symm` contains the graph, read through `B'.addL`, of a map
`τ : B'.unstable →L[ℝ] B'.stable` of norm at most `R`, then for every `T ≥ T₀` the image `V_T`
for time `T`, read in `range B'.P × ker B'.P`, contains the graph of a map
`σ : ker B'.P →L[ℝ] range B'.P` of norm at most
`‖B'.stableEquivRange‖₊ * R * ‖B'.unstableEquivKer.symm‖₊`. -/
theorem exists_nnnorm_le_forall_prodMk_mem_map_fderiv_comp_negGradientFlow
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {c c' : M} (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c') {z₁ : E}
    (hz₁ : z₁ ∈ B.q.target) {δ : ℝ} (hδ : 0 < δ) {R : ℝ≥0}
    (hR : ∀ t ≥ (0 : ℝ), ∀ y : B'.stable × B'.unstable, B'.addL y ∈ B'.q.target →
      (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B'.read y) ∈ B'.q.source ∧
        B'.addLEquiv.symm (B'.q (negGradientFlow g hf u (B'.read y))) ∈
          ball (0 : B'.stable) δ ×ˢ ball (0 : B'.unstable) δ ∧
        (B'.addLEquiv.symm (B'.q (negGradientFlow g hf u (B'.read y)))).2 = 0) →
      ContinuousLinearMap.MapsConeGraphs
        (((B'.addLEquiv.symm : E →L[ℝ] B'.stable × B'.unstable).comp
          (fderiv ℝ (B'.q ∘ negGradientFlow g hf t ∘ B'.q.symm) (B'.addL y))).comp B'.addL) R)
    {T₀ : ℝ} (hT₀ : ∀ t ≥ T₀, negGradientFlow g hf t (B.q.symm z₁) ∈ B'.q.source ∧
      B'.q (negGradientFlow g hf t (B.q.symm z₁)) ∈ range B'.P ∧
      ‖B'.readStable (negGradientFlow g hf t (B.q.symm z₁))‖ < δ)
    (W : Submodule ℝ E) {τ : B'.unstable →L[ℝ] B'.stable} (hτR : ‖τ‖₊ ≤ R)
    (hτ : ∀ u, B'.addL (τ u, u) ∈
      W.map (fderiv ℝ (B'.q ∘ negGradientFlow g hf T₀ ∘ B.q.symm) z₁ : E →ₗ[ℝ] E))
    {T : ℝ} (hT : T₀ ≤ T) :
    ∃ σ : LinearMap.ker (B'.P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E),
      (∀ w, (σ w, w) ∈
        (W.map (fderiv ℝ (B'.q ∘ negGradientFlow g hf T ∘ B.q.symm) z₁ : E →ₗ[ℝ] E)).map
          ((Submodule.prodEquivOfIsCompl _ _
            (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)).symm :
            E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E))) ∧
      ‖σ‖₊ ≤ ‖(B'.stableEquivRange : B'.stable →L[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E))‖₊ *
        R * ‖(B'.unstableEquivKer.symm :
          LinearMap.ker (B'.P : E →ₗ[ℝ] E) →L[ℝ] B'.unstable)‖₊ := by
  set φ := negGradientFlow g hf
  set x₀ := B.q.symm z₁
  have hq : B.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B.mem_maximalAtlas
  have hq' : B'.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B'.mem_maximalAtlas
  have hx₀ : x₀ ∈ B.q.source := B.q.map_target hz₁
  -- After `T₀`, the chart value of the orbit is the sum `B'.addL` of its stable coordinate and `0`.
  have haddL (t : ℝ) (ht : T₀ ≤ t) :
      B'.addL (B'.readStable (φ t x₀), 0) = B'.q (φ t x₀) := by
    rw [B'.addL_apply_eq_add, B'.stableEquivRange_readStable, map_zero, ZeroMemClass.coe_zero,
      add_zero]
    exact ContinuousLinearMap.IsIdempotentElem.apply_coe_range B'.isIdempotentElem_P
      ⟨_, (hT₀ t ht).2.1⟩
  obtain ⟨hs₀, -, -⟩ := hT₀ T₀ le_rfl
  -- The box point `y₀` at `T₀`, and the derivative `G` of the box time map for `T - T₀`.
  set y₀ : B'.stable × B'.unstable := (B'.readStable (φ T₀ x₀), 0)
  set G := fderiv ℝ (B'.q ∘ φ (T - T₀) ∘ B'.q.symm) (B'.addL y₀)
  have hy₀ : B'.addL y₀ = B'.q (φ T₀ x₀) := haddL T₀ le_rfl
  -- The box derivative keeps graphs of slope at most `R`.
  have hcone : ContinuousLinearMap.MapsConeGraphs
      (((B'.addLEquiv.symm : E →L[ℝ] B'.stable × B'.unstable).comp G).comp B'.addL) R := by
    refine hR (T - T₀) (sub_nonneg.2 hT) y₀ (hy₀ ▸ B'.q.map_source hs₀) fun u hu ↦ ?_
    have hut : T₀ ≤ u + T₀ := by linarith [hu.1]
    have hflow : φ u (B'.read y₀) = φ (u + T₀) x₀ := by
      rw [B'.read_def, hy₀, B'.q.left_inv hs₀, ← Flow.map_add]
    obtain ⟨hsu, -, hru⟩ := hT₀ (u + T₀) hut
    rw [hflow, ← haddL _ hut, B'.addLEquiv_symm_addL]
    exact ⟨hsu, ⟨mem_ball_zero_iff.2 hru, mem_ball_zero_iff.2 (by simpa using hδ)⟩, rfl⟩
  -- The chain rule: the derivative at time `T` is `G` after the derivative at time `T₀`.
  have hchain : fderiv ℝ (B'.q ∘ φ T ∘ B.q.symm) z₁ =
      G.comp (fderiv ℝ (B'.q ∘ φ T₀ ∘ B.q.symm) z₁) := by
    have h := fderiv_comp_negGradientFlow_add_comp_symm g hf hq hq' hq' (T - T₀) T₀ hx₀ hs₀
      (by rw [sub_add_cancel]; exact (hT₀ T hT).1)
    rwa [sub_add_cancel, B.q.right_inv hz₁, ← hy₀] at h
  -- `G` carries the graph of `τ` onto the graph of some `τ'` of norm at most `R`, which lies in
  -- `V_T`; read in `range B'.P × ker B'.P`, it is the graph of `σ`.
  obtain ⟨τ', hτ'R, hτ'⟩ := hcone.exists_map_range_prod_eq hτR
  refine ⟨B'.unstableEquivKer.arrowCongr B'.stableEquivRange τ',
    (B'.forall_prodMk_mem_map_symm_iff_forall_addL_mem τ' _).2 fun u ↦ ?_, ?_⟩
  · have hmem : (τ' u, u) ∈ Submodule.map
        (((B'.addLEquiv.symm : E →L[ℝ] B'.stable × B'.unstable).comp G).comp B'.addL :
          B'.stable × B'.unstable →ₗ[ℝ] B'.stable × B'.unstable)
        (LinearMap.range (τ.prod (.id ℝ B'.unstable) : B'.unstable →ₗ[ℝ] _)) := by
      rw [hτ']
      exact ⟨u, rfl⟩
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hmem
    obtain ⟨x, hx, hxe⟩ := hτ v
    have hpt : B'.addL (τ' u, u) = G (B'.addL (τ v, v)) := by
      rw [← hv]
      simp [B'.addL_addLEquiv_symm]
    rw [hchain, hpt]
    exact ⟨x, hx, by simp [← hxe]⟩
  · have h : B'.unstableEquivKer.arrowCongr B'.stableEquivRange τ' =
        (B'.stableEquivRange : B'.stable →L[ℝ] _) ∘L τ' ∘L
          (B'.unstableEquivKer.symm : _ →L[ℝ] B'.unstable) := by
      ext w
      simp
    rw [h, mul_assoc]
    refine (ContinuousLinearMap.opNNNorm_comp_le _ _).trans ?_
    gcongr
    exact (ContinuousLinearMap.opNNNorm_comp_le _ _).trans (by gcongr)

/-- **A bound on the linear slices, uniform along the orbit into the next box.** Let the negative
gradient of `f` be Morse–Smale, `c` and `c'` critical points with box charts `B` and `B'`, and
`c'` nondegenerate of Morse index neither `0` nor `finrank ℝ E`. Let `ρ` and `ρ' > 0` be radii
such that the closed balls of these radii lie in the targets of `B.q` and `B'.q`, and, read in
these charts, the unstable set of `c` is `ker B.P` on the first ball and the stable set of `c'` is
`range B'.P` on the second. Let `z ∈ B.unstable` have reading `z₁ = B.unstableEquivKer z` of norm
less than `ρ`, and let the orbit of `B.q.symm z₁` under the negative gradient flow `φ` tend to
`c'`.

For a time `T`, let `V_T` be the image of `ker B.P` under the derivative at `z₁` of
`B'.q ∘ φ T ∘ B.q.symm`, read in `range B'.P × ker B'.P`. Then there are `K` and `T₀` such that
for every `T ≥ T₀` the point `φ T (B.q.symm z₁)` lies in the source of `B'.q` and is read there in
`range B'.P` with norm less than `ρ'`, and the slice space `{x | (x, 0) ∈ V_T}` has a complement
`C` with a linear map `σ : ker B'.P →L[ℝ] range B'.P`, with values in `C` and graph in `V_T`, of
norm at most `K`. -/
theorem exists_forall_ge_exists_isCompl_nnnorm_le_comp_negGradientFlow
    (hMS : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c' = 0)
    (hnd' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c')
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c')
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c' < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c') {ρ ρ' : ℝ}
    (hρ' : 0 < ρ') (hρq : closedBall (0 : E) ρ ⊆ B.q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ B.P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ B'.q.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      (B'.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range B'.P))
    {z : B.unstable} (hzρ : ‖(B.unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t (B.q.symm (B.unstableEquivKer z))) atTop
      (𝓝 c')) :
    ∃ K : ℝ≥0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)) ∈ B'.q.source ∧
      ‖B'.q (negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)))‖ < ρ' ∧
      B'.q (negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z))) ∈ range B'.P ∧
      ∃ C : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E)),
        IsCompl ((((LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
          (fderiv ℝ (B'.q ∘ negGradientFlow g hf T ∘ B.q.symm) (B.unstableEquivKer z) :
            E →ₗ[ℝ] E)).map
          ((Submodule.prodEquivOfIsCompl _ _
            (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)).symm :
            E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E))).comap
          (LinearMap.inl ℝ _ _)) C ∧
        ∃ σ : LinearMap.ker (B'.P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E),
          (∀ w, σ w ∈ C ∧ (σ w, w) ∈ ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
            (fderiv ℝ (B'.q ∘ negGradientFlow g hf T ∘ B.q.symm) (B.unstableEquivKer z) :
              E →ₗ[ℝ] E)).map
            ((Submodule.prodEquivOfIsCompl _ _
              (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)).symm :
              E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E))) ∧
          ‖σ‖₊ ≤ K := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  set z₁ : E := (B.unstableEquivKer z : E)
  set W := LinearMap.ker (B.P : E →ₗ[ℝ] E)
  set eS := (B'.stableEquivRange : B'.stable →L[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E))
  set eU' := (B'.unstableEquivKer.symm : LinearMap.ker (B'.P : E →ₗ[ℝ] E) →L[ℝ] B'.unstable)
  have hq : B.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B.mem_maximalAtlas
  have hq' : B'.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B'.mem_maximalAtlas
  have hz₁t : z₁ ∈ B.q.target := hρq (mem_closedBall_zero_iff.2 hzρ.le)
  -- The slope bound `L` of box `c'` along its stable axis, and a radius `δ` where it holds.
  obtain ⟨L, -, hL⟩ := B'.exists_forall_mapsConeGraphs_of_snd_eq_zero hnd' hind hind' 1 one_pos
  obtain ⟨δ, hδL, hδ⟩ := (hL.and self_mem_nhdsWithin).exists
  -- The time `T₀` after which the orbit reads in the `δ`-box on the stable axis of `B'`.
  obtain ⟨T₀, hT₀⟩ := (B'.eventually_negGradientFlow_mem_box_of_tendsto hρ'
    (fun w hw ↦ (hS' w hw).1) hz hδ).exists_forall_of_atTop
  obtain ⟨hs₀, hb₀, hP₀, -⟩ := hT₀ T₀ le_rfl
  -- Transversality at `T₀` gives a linear map `σ₀` whose graph lies in `V_{T₀}`; its reading in
  -- box coordinates is `τ₀`.
  have htop := map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_inl_eq_top g hMS hf hc hc'
    B'.isIdempotentElem_P hq hq' hρq hU hρq' hS' hzρ (B.unstableEquivKer z).property
    (hb₀.trans_le (min_le_right _ _)) hP₀ (T := T₀) (B'.q.left_inv hs₀).symm
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (((W.map
    (fderiv ℝ (B'.q ∘ φ T₀ ∘ B.q.symm) z₁ : E →ₗ[ℝ] E)).map
    ((Submodule.prodEquivOfIsCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)).symm :
      E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E))).comap
    (LinearMap.inl ℝ _ _))
  obtain ⟨σ₀, hσ₀, -⟩ := Submodule.existsUnique_linearMap_mem_and_prodMk_mem htop hC₀
  set τ₀ := (B'.unstableEquivKer.arrowCongr B'.stableEquivRange).symm
    (LinearMap.toContinuousLinearMap σ₀)
  have hτ₀ : ∀ u, B'.addL (τ₀ u, u) ∈ W.map (fderiv ℝ (B'.q ∘ φ T₀ ∘ B.q.symm) z₁ : E →ₗ[ℝ] E) :=
    (B'.forall_prodMk_mem_map_symm_iff_forall_addL_mem τ₀ _).1 fun w ↦ by
      rw [ContinuousLinearEquiv.apply_symm_apply, LinearMap.coe_toContinuousLinearMap']
      exact (hσ₀ w).2
  -- The bound `R = max ‖τ₀‖₊ L` along the orbit after `T₀`, and the constant `K`.
  set R : ℝ≥0 := max ‖τ₀‖₊ L
  set K : ℝ≥0 := (NNReal.sqrt (Module.finrank ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E))) + 1) *
    (‖eS‖₊ * R * ‖eU'‖₊)
  refine ⟨K, T₀, fun T hT ↦ ?_⟩
  obtain ⟨hsT, hbT, hPT, -⟩ := hT₀ T hT
  refine ⟨hsT, hbT.trans_le (min_le_right _ _), hPT, ?_⟩
  obtain ⟨σ', hσ', hσ'n⟩ := exists_nnnorm_le_forall_prodMk_mem_map_fderiv_comp_negGradientFlow g hf
    B B' hz₁t hδ (hδL R (le_max_right _ _))
    (fun t ht ↦ ⟨(hT₀ t ht).1, (hT₀ t ht).2.2.1, (hT₀ t ht).2.2.2.1⟩) W (le_max_left _ _) hτ₀ hT
  -- A complement with a bounded projection gives `C` and `σ`.
  obtain ⟨C, hC, σ, hσ, hσn⟩ := Submodule.exists_isCompl_and_norm_le_sqrt_finrank_add_mul _ σ'
    hσ' one_pos
  refine ⟨C, hC, σ, hσ, ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine hσn.trans ?_
  simp only [K, NNReal.coe_mul, NNReal.coe_add, Real.coe_sqrt, NNReal.coe_one]
  rw [← coe_nnNorm σ']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hσ'n) (by positivity)

/-- **The entrance discs at the next box, with one slope for all late transition times.** Take
the hypotheses of `exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow` that do not
involve the transition time: the charts, the radii `ρ`, `ρ'` with `0 < ρ'`, the exit graphs `h`
of box `c`, and the point `z` of the unstable factor of `B`. Let `c'` be nondegenerate of Morse
index neither `0` nor `finrank ℝ E`, and let the orbit `t ↦ φ t x` of `x = B.q.symm z₁`,
`z₁ = B.unstableEquivKer z`, tend to `c'`.

Then there are a slope `L'` and a time `T₁` such that `B'.q (φ T x)` tends to `0` as `T → ∞`, and
for every `T ≥ T₁` the point `φ T x` lies in the source of `B'.q`, is read there in `range B'.P`
with norm less than `ρ'`, and, for every `z'`, `Ψ` and `V` given by `T` as in that theorem, some
complement `C` of the slice space of `V` gives the conclusion of that theorem at slope `L'`:
discs `Γ'` that are `L'`-Lipschitz, with the maps `ν` and all the other properties listed there.
So `L'` is chosen before `T`, and hence before the radius of box `c'`, which only has to exceed
`‖B'.q (φ T x)‖`. -/
theorem exists_forall_ge_lipschitzOnWith_read_image_exits_comp_negGradientFlow
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c' = 0)
    (hnd' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c')
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c')
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c' < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c') {ρ ρ' : ℝ}
    (hρ' : 0 < ρ')
    (hρq : closedBall (0 : E) ρ ⊆ B.q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ B.P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ B'.q.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      (B'.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range B'.P))
    {δ ρ₀ T₀ : ℝ} {X : Type*} [TopologicalSpace X] {Q : Set X} {γ : X → B.unstable → B.stable}
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {h : X → ℝ → B.unstable → B.stable}
    (hsmall : EventuallyFlatOn (𝓝[≥] 0) Q (fun τ p ↦ h p τ) (closedBall 0 δ))
    (hjoint : ContinuousOn (fun x : (ℝ × X) × B.unstable ↦ h x.1.2 x.1.1 x.2)
      ((Icc 0 (Real.exp (-T₀)) ×ˢ Q) ×ˢ closedBall 0 δ))
    (hexit : ∀ p ∈ Q, ∀ τ ∈ Ioc 0 (Real.exp (-T₀)), ∀ v ∈ closedBall (0 : B.unstable) δ,
      ∃ w ∈ closedBall (0 : B.unstable) ρ₀,
        (∀ u ∈ Icc 0 (-Real.log τ),
          Φ u (γ p w, w) ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ ∧
          negGradientFlow g hf u (B.read (γ p w, w)) ∈ B.q.source ∧
          negGradientFlow g hf u (B.read (γ p w, w)) = B.read (Φ u (γ p w, w))) ∧
        negGradientFlow g hf (-Real.log τ) (B.read (γ p w, w)) = B.read (h p τ v, v))
    {z : B.unstable} (hzδ : ‖z‖ < δ) (hzρ : ‖(B.unstableEquivKer z : E)‖ < ρ)
    (hz : Tendsto (fun t ↦ negGradientFlow g hf t (B.q.symm (B.unstableEquivKer z))) atTop
      (𝓝 c')) :
    ∃ L' : ℝ≥0, ∃ T₁ : ℝ,
    Tendsto (fun T ↦ B'.q (negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)))) atTop
      (𝓝 0) ∧
    ∀ T ≥ T₁,
    negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)) ∈ B'.q.source ∧
    ‖B'.q (negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)))‖ < ρ' ∧
    B'.q (negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z))) ∈ range B'.P ∧
    ∀ {z' : E}, ‖z'‖ < ρ' → ∀ hPz' : z' ∈ range B'.P,
    negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)) = B'.q.symm z' →
    ∀ {Ψ : LinearMap.range (B.P : E →ₗ[ℝ] E) × LinearMap.ker (B.P : E →ₗ[ℝ] E) →
      LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)},
    (∀ x, Ψ x = (Submodule.prodEquivOfIsCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)).symm
        ((B'.q ∘ negGradientFlow g hf T ∘ B.q.symm)
          (Submodule.prodEquivOfIsCompl _ _
            (ContinuousLinearMap.IsIdempotentElem.isCompl B.isIdempotentElem_P) x))) →
    ∀ {V : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E))},
    V = ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (B'.q ∘ negGradientFlow g hf T ∘ B.q.symm) (B.unstableEquivKer z) :
          E →ₗ[ℝ] E)).map
        ((Submodule.prodEquivOfIsCompl _ _
          (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)).symm :
          E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)) →
    ∃ C : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E)),
    ∃ hC : IsCompl (V.comap (LinearMap.inl ℝ _ _)) C,
    ∃ τ₀ > (0 : ℝ), ∃ ρ₁ > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      ∃ Γ' : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → B'.unstable → B'.stable,
      ∃ ν : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → B'.unstable → B.unstable,
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        LipschitzOnWith L' (Γ' τ p s) (closedBall 0 δ₂)) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × B'.unstable ↦
          Γ' x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
        B'.stableEquivRange (Γ' τ p s v) - ⟨z', hPz'⟩ - s ∈ C ∧
          Submodule.projectionOnto _ C hC (B'.stableEquivRange (Γ' τ p s v) - ⟨z', hPz'⟩) = s) ∧
      (∀ τ ∈ Ioc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
        ∃ w₀ ∈ closedBall (0 : B.unstable) ρ₀,
          (∀ u ∈ Icc 0 (-Real.log τ),
            ∃ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
              negGradientFlow g hf u (B.read (γ p w₀, w₀)) = B.read y) ∧
          negGradientFlow g hf (-Real.log τ) (B.read (γ p w₀, w₀)) =
            B.read (h p τ (ν τ p s v), ν τ p s v)) ∧
      (∀ p ∈ Q, ∀ p' ∈ Q, Γ' 0 p = Γ' 0 p') ∧
      (∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
        B'.read (Γ' 0 p s v, v) ∈ Flow.unstableSet (negGradientFlow g hf) c ∧
          (v = 0 → B'.read (Γ' 0 p s v, v) ∈ Flow.stableSet (negGradientFlow g hf) c')) ∧
      (∀ p ∈ Q, ∃ G : closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁ ≃ₜ
          {y : B'.stable |
            (B'.stableEquivRange y, 0) ∈
                Ψ '' ((fun u ↦ (0, u)) '' closedBall (B.unstableEquivKer z) ρ₁) ∧
              ‖Submodule.projectionOnto _ C hC (B'.stableEquivRange y - ⟨z', hPz'⟩)‖ ≤ δ₁},
        ∀ s, (G s : B'.stable) = Γ' 0 p s 0) ∧
      (∀ p ∈ Q, Γ' 0 p 0 0 = B'.stableEquivRange.symm ⟨z', hPz'⟩) ∧
      ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) × B'.unstable ↦
          ν x.1.1 x.1.2 x.2.1 x.2.2)
        ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₂) ∧
      (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
        ∀ v ∈ closedBall (0 : B'.unstable) δ₂,
        ν τ p s v ∈ closedBall (0 : B.unstable) δ ∧
          negGradientFlow g hf T (B.read (h p τ (ν τ p s v), ν τ p s v)) =
            B'.read (Γ' τ p s v, v)) ∧
      (∀ δ₁'' > (0 : ℝ), ∀ ρ'' > (0 : ℝ), ∃ τ₃ ∈ Ioc 0 τ₀, ∃ ε > (0 : ℝ),
        ∀ τ ∈ Icc 0 τ₃, ∀ p ∈ Q, ∀ v ∈ closedBall z ε,
        ∃ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) (min δ₁ δ₁''),
          ∃ u ∈ closedBall (0 : B'.unstable) (min δ₂ ρ''), ν τ p s u = v) := by
  obtain ⟨K, T₀, hK⟩ := exists_forall_ge_exists_isCompl_nnnorm_le_comp_negGradientFlow g hMS hf
    hc hc' hnd' hind hind' B B' hρ' hρq hU hρq' hS' hzρ hz
  set eS := (B'.stableEquivRange.symm : LinearMap.range (B'.P : E →ₗ[ℝ] E) →L[ℝ] B'.stable)
  set eU := (B'.unstableEquivKer : B'.unstable →L[ℝ] LinearMap.ker (B'.P : E →ₗ[ℝ] E))
  refine ⟨‖eS‖₊ * K * ‖eU‖₊ + 1, T₀, ?_, fun T hT₀ ↦ ?_⟩
  · -- The orbit tends to `c'`, which `B'.q` reads as `0`.
    rw [← B'.apply_self]
    exact ((B'.q.continuousAt B'.mem_source).tendsto).comp hz
  obtain ⟨hsrc, hlt, hmem, C, hC, σ', hσ', hσK⟩ := hK T hT₀
  refine ⟨hsrc, hlt, hmem, fun {z'} hz' hPz' hT Ψ hΨ V hV ↦ ?_⟩
  subst hV
  obtain ⟨σ, hσ, H⟩ :=
    exists_lipschitzOnWith_read_image_exits_comp_negGradientFlow g hMS hf hc hc' B B' hρq hU hρq'
      hS' hsmall hjoint hexit hzδ hzρ hz' hPz' hT hΨ rfl hC
  -- Both `σ` and `σ'` have values in `C` and graph in `V_T`, which is transverse to the first
  -- factor as it contains a graph, so they agree.
  have hσσ : σ = σ' := ContinuousLinearMap.coe_injective <|
    (Submodule.existsUnique_linearMap_mem_and_prodMk_mem
      (Submodule.sup_range_inl_eq_top_of_forall_prodMk_mem fun w ↦ (hσ' w).2) hC).unique
      hσ hσ'
  refine ⟨C, hC, H _ ?_⟩
  rw [hσσ]
  calc ‖eS‖₊ * ‖σ'‖₊ * ‖eU‖₊ ≤ ‖eS‖₊ * K * ‖eU‖₊ := by gcongr
    _ < ‖eS‖₊ * K * ‖eU‖₊ + 1 := lt_add_one _

end SymplecticGeometry

end
