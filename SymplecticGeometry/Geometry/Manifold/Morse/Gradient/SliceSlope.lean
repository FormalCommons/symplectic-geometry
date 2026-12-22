/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BoxTransition
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Analysis.Normed.Module.BoundedComplement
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
and `δ` are chosen before `T₀`, so `V_T` contains a graph of slope at most `max S₀ L`. A
complement with a bounded projection
(`Submodule.exists_isCompl_and_norm_le_sqrt_finrank_add_mul`) then gives `C` and `σ`.

This is the step of the λ-lemma that follows tangent spaces along an orbit
([PalisdeMelo1982], Chapter 2, §7).

## Main results

* `SymplecticGeometry.exists_forall_ge_exists_isCompl_nnnorm_le_comp_negGradientFlow`: the bound
  `K` and the time `T₀`.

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
  set x₀ := B.q.symm z₁
  set e' := Submodule.prodEquivOfIsCompl _ _
    (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)
  set eS := B'.stableEquivRange
  set eU := B'.unstableEquivKer
  have hq : B.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B.mem_maximalAtlas
  have hq' : B'.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B'.mem_maximalAtlas
  have hz₁t : z₁ ∈ B.q.target := hρq (mem_closedBall_zero_iff.2 hzρ.le)
  have hx₀ : x₀ ∈ B.q.source := B.q.map_target hz₁t
  have hPz₁ : B.P z₁ = 0 := (B.unstableEquivKer z).property
  -- The membership in `V_T` of a pair, read in `E` through `e'`.
  have hmemV (T : ℝ) (x : LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)) :
      x ∈ ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (B'.q ∘ φ T ∘ B.q.symm) z₁ : E →ₗ[ℝ] E)).map
        (e'.symm : E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) ×
          LinearMap.ker (B'.P : E →ₗ[ℝ] E)) ↔
      (x.1 : E) + x.2 ∈ (LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (B'.q ∘ φ T ∘ B.q.symm) z₁ : E →ₗ[ℝ] E) := by
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.coe_prodEquivOfIsCompl']
  -- The slope bound `L` of box `c'` along its stable axis, and a radius `δ` where it holds.
  obtain ⟨L, -, hL⟩ := B'.exists_forall_mapsConeGraphs_of_snd_eq_zero hnd' hind hind' 1 one_pos
  obtain ⟨δ, hδL, hδ⟩ := (hL.and self_mem_nhdsWithin).exists
  -- The time `T₀` after which the orbit reads in the `δ`-box on the stable axis of `B'`.
  obtain ⟨T₀, hT₀⟩ := (B'.eventually_negGradientFlow_mem_box_of_tendsto hρ'
    (fun w hw ↦ (hS' w hw).1) hz hδ).exists_forall_of_atTop
  -- The chart value of the orbit after `T₀` is the sum `B'.addL` of its stable coordinate and `0`.
  have haddL (t : ℝ) (ht : T₀ ≤ t) :
      B'.addL (B'.readStable (φ t x₀), 0) = B'.q (φ t x₀) := by
    obtain ⟨-, -, hP, -⟩ := hT₀ t ht
    rw [B'.addL_apply_eq_add, B'.stableEquivRange_readStable, map_zero, ZeroMemClass.coe_zero,
      add_zero]
    exact ContinuousLinearMap.IsIdempotentElem.apply_coe_range B'.isIdempotentElem_P ⟨_, hP⟩
  obtain ⟨hs₀, hb₀, hP₀, -⟩ := hT₀ T₀ le_rfl
  -- Transversality at `T₀` gives a linear map `σ₀` whose graph lies in `V_{T₀}`.
  have htop := map_ker_fderiv_comp_negGradientFlow_comp_symm_sup_range_inl_eq_top g hMS hf hc hc'
    B'.isIdempotentElem_P hq hq' hρq hU hρq' hS' hzρ hPz₁ (hb₀.trans_le (min_le_right _ _)) hP₀
    (T := T₀) (B'.q.left_inv hs₀).symm
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl ((((LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
    (fderiv ℝ (B'.q ∘ φ T₀ ∘ B.q.symm) z₁ : E →ₗ[ℝ] E)).map
    (e'.symm : E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) ×
      LinearMap.ker (B'.P : E →ₗ[ℝ] E))).comap
    (LinearMap.inl ℝ _ _))
  obtain ⟨σ₀, hσ₀, -⟩ := Submodule.existsUnique_linearMap_mem_and_prodMk_mem htop hC₀
  -- Its reading `τ₀` in `B'.stable × B'.unstable`, and the bound `R = max ‖τ₀‖₊ L`.
  set lS : B'.stable →L[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) := eS.toContinuousLinearMap
  set lS' : LinearMap.range (B'.P : E →ₗ[ℝ] E) →L[ℝ] B'.stable := eS.symm.toContinuousLinearMap
  set lU : B'.unstable →L[ℝ] LinearMap.ker (B'.P : E →ₗ[ℝ] E) := eU.toContinuousLinearMap
  set lU' : LinearMap.ker (B'.P : E →ₗ[ℝ] E) →L[ℝ] B'.unstable := eU.symm.toContinuousLinearMap
  set τ₀ : B'.unstable →L[ℝ] B'.stable := lS' ∘L LinearMap.toContinuousLinearMap σ₀ ∘L lU
  set R : ℝ≥0 := max ‖τ₀‖₊ L
  set K : ℝ≥0 := (NNReal.sqrt (Module.finrank ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E))) + 1) *
    (‖lS‖₊ * R * ‖lU'‖₊)
  refine ⟨K, T₀, fun T hT ↦ ?_⟩
  obtain ⟨hsT, hbT, hPT, -⟩ := hT₀ T hT
  refine ⟨hsT, hbT.trans_le (min_le_right _ _), hPT, ?_⟩
  -- The box point `y₀` at `T₀`, and the derivative `G` of the box time map for `T - T₀`.
  set y₀ : B'.stable × B'.unstable := (B'.readStable (φ T₀ x₀), 0)
  set G := fderiv ℝ (B'.q ∘ φ (T - T₀) ∘ B'.q.symm) (B'.addL y₀)
  have hy₀ : B'.addL y₀ = B'.q (φ T₀ x₀) := haddL T₀ le_rfl
  have hy₀t : B'.addL y₀ ∈ B'.q.target := hy₀ ▸ B'.q.map_source hs₀
  -- The box derivative keeps graphs of slope at most `R`.
  have hcone : ContinuousLinearMap.MapsConeGraphs
      (((B'.addLEquiv.symm : E →L[ℝ] B'.stable × B'.unstable).comp G).comp B'.addL) R := by
    refine hδL R (le_max_right _ _) (T - T₀) (sub_nonneg.2 hT) y₀ hy₀t fun u hu ↦ ?_
    have hut : T₀ ≤ u + T₀ := by linarith [hu.1]
    have hflow : φ u (B'.read y₀) = φ (u + T₀) x₀ := by
      rw [B'.read_def, hy₀, B'.q.left_inv hs₀, ← Flow.map_add]
    obtain ⟨hsu, -, -, hru, -⟩ := hT₀ (u + T₀) hut
    rw [hflow, ← haddL _ hut, B'.addLEquiv_symm_addL]
    exact ⟨hsu, ⟨mem_ball_zero_iff.2 hru, mem_ball_zero_iff.2 (by simpa using hδ)⟩, rfl⟩
  -- The chain rule: the derivative at time `T` is `G` after the derivative at time `T₀`.
  have hchain : fderiv ℝ (B'.q ∘ φ T ∘ B.q.symm) z₁ =
      G.comp (fderiv ℝ (B'.q ∘ φ T₀ ∘ B.q.symm) z₁) := by
    have h := fderiv_comp_negGradientFlow_add_comp_symm g hf hq hq' hq' (T - T₀) T₀ hx₀ hs₀
      (by rwa [sub_add_cancel])
    rwa [sub_add_cancel, B.q.right_inv hz₁t, ← hy₀] at h
  -- The graph of `τ₀` is carried by `G` onto the graph of some `τ'` of norm at most `R`.
  obtain ⟨τ', hτ'R, hτ'⟩ := hcone.exists_map_range_prod_eq (le_max_left _ _)
  set σ' : LinearMap.ker (B'.P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) :=
    lS ∘L τ' ∘L lU'
  have hσ' (w : LinearMap.ker (B'.P : E →ₗ[ℝ] E)) : (σ' w, w) ∈ ((LinearMap.ker
      (B.P : E →ₗ[ℝ] E)).map (fderiv ℝ (B'.q ∘ φ T ∘ B.q.symm) z₁ : E →ₗ[ℝ] E)).map
      (e'.symm : E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) ×
        LinearMap.ker (B'.P : E →ₗ[ℝ] E)) := by
    have hmem : (τ' (eU.symm w), eU.symm w) ∈ Submodule.map
        (((B'.addLEquiv.symm : E →L[ℝ] B'.stable × B'.unstable).comp G).comp B'.addL :
          B'.stable × B'.unstable →ₗ[ℝ] B'.stable × B'.unstable)
        (LinearMap.range (τ₀.prod (.id ℝ B'.unstable) : B'.unstable →ₗ[ℝ] _)) := by
      rw [hτ']
      exact ⟨eU.symm w, rfl⟩
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hmem
    rw [hmemV, hchain]
    -- The pair is read in `E` as `G` of the reading of the graph point of `τ₀` over `u`.
    have hpt : ((σ' w : E) + w) = G (B'.addL (τ₀ u, u)) := by
      have h : B'.addL (τ' (eU.symm w), eU.symm w) = G (B'.addL (τ₀ u, u)) := by
        rw [← hu]
        simp [B'.addL_addLEquiv_symm]
      rw [B'.addL_apply_eq_add, ContinuousLinearEquiv.apply_symm_apply] at h
      simpa only [σ', lS, lU', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        using h
    have hgr : B'.addL (τ₀ u, u) ∈ (LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
        (fderiv ℝ (B'.q ∘ φ T₀ ∘ B.q.symm) z₁ : E →ₗ[ℝ] E) := by
      have h := (hmemV T₀ _).1 (hσ₀ (eU u)).2
      convert h using 1
      rw [B'.addL_apply_eq_add]
      simp only [τ₀, lS', lU, eS, eU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearMap.coe_toContinuousLinearMap', ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨v, hv, hve⟩ := hgr
    exact ⟨v, hv, by simp [hpt, ← hve]⟩
  obtain ⟨C, hC, σ, hσ, hσn⟩ := Submodule.exists_isCompl_and_norm_le_sqrt_finrank_add_mul _ σ'
    hσ' one_pos
  refine ⟨C, hC, σ, hσ, ?_⟩
  have hσ'n : ‖σ'‖₊ ≤ ‖lS‖₊ * R * ‖lU'‖₊ := by
    refine (ContinuousLinearMap.opNNNorm_comp_le _ _).trans ?_
    rw [mul_assoc]
    gcongr
    exact (ContinuousLinearMap.opNNNorm_comp_le _ _).trans (by gcongr)
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine hσn.trans ?_
  simp only [K, NNReal.coe_mul, NNReal.coe_add, Real.coe_sqrt, NNReal.coe_one]
  rw [← coe_nnNorm σ']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hσ'n) (by positivity)

end SymplecticGeometry

end
