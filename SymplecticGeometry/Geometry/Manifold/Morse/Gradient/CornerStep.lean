/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BoxTransition
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Passage
import SymplecticGeometry.Analysis.Normed.Operator.LipschitzFamily

/-!
# One box followed by the transition to the next, for a family of entrance discs

Let `f` be a `C²` function on a compact boundaryless manifold with a Riemannian metric whose
negative gradient is Morse–Smale, `c` a nondegenerate critical point of index neither `0` nor the
dimension, with a box chart `B`, and `c'` a critical point with a box chart `B'`. Take an orbit
of the negative gradient flow `φ` from a point `z` of the unstable factor of `B` to a point `z'` of
the stable factor of `B'`, in time `T`. This file combines two earlier results:

* the exits of box `c` of a continuous family of entrance discs, `p ∈ Q`, form Lipschitz graphs
  `h p τ` over the unstable factor that tend to it as the gluing parameter `τ = e ^ (-t)` tends to
  `0`, uniformly in `p`, with `h p 0 = 0`
  (`SymplecticGeometry.exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow`);
* the transition `q' ∘ φ T ∘ q.symm` from box `c` to box `c'` carries a family of graphs tending
  to the unstable factor near `z` into entrance discs at `c'`, uniformly in the family
  (`exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm_uniform`).

The result, `SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow`, gives
entrance discs at `c'` indexed by the gluing parameter `τ ∈ [0, τ₀]`, the member `p ∈ Q` and a
point `s` of a ball of the slice space: one Lipschitz constant for all of them, continuity in all
the variables, each point of a disc with `τ > 0` reached by `φ` from the entrance disc of `p`
through box `c`, and at `τ = 0` discs that do not depend on `p` and lie in the unstable set of
`c`. These are the entrance discs of the next box when one glues through several boxes.

Uniformity over `p` at `τ = 0` needs no finite cover of `Q`: the graphs `h p τ` tend to the
unstable factor uniformly in `p`, and the uniform box transition takes the whole family at once.
So no compactness of `Q` is needed.

The step follows Tau Ceti's model of the gluing through two boxes,
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`
(`TauCeti.Analysis.Calculus.Morse.Gluing.Corner`), where the exits of the first box are carried
into the second by a transition map. There the transition is controlled through its strict
derivative, by `TauCeti.hasStrictFDerivAt_toLp_smul_smul`; here the Lipschitz control of the
uniform box transition takes its place.

## Main results

* `SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow`: the entrance
  discs at `c'` obtained from the exits of box `c` of a family of entrance discs.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **One box followed by the transition to the next, uniformly over a family of entrance
discs.** Let the negative gradient of `f` be Morse–Smale, `c` a nondegenerate critical point of
index neither `0` nor `finrank ℝ E` with a box chart `B`, and `c'` a critical point with a box
chart `B'`. Let `ρ`, `ρ'` be radii such that the closed balls of these radii lie in the targets of
`B.q` and `B'.q`, and, read in these charts, the unstable set of `c` is `ker B.P` on the first
ball and the stable set of `c'` is `range B'.P` on the second.

For every `σ > 0` there is a slope bound `L ≥ σ` with the following property for every small box
radius `δ`. Let `0 < ρ₀ ≤ δ` and let the entrance discs be graphs of maps `γ p`, `p ∈ Q`, as in
`exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow`: `L`-Lipschitz on the
ball of radius `ρ₀` of `B.unstable`, with values in the ball of radius `δ`, and continuous in `p`.
Then there are maps `h p τ : B.unstable → B.stable` with `h p 0 = 0`, which are `δ'`-Lipschitz
and bounded by `δ'` on the ball of radius `δ` for all `τ ≥ 0` near `0`, uniformly in `p ∈ Q`,
such that the following holds. Let `z ∈ B.unstable` with `‖z‖ < δ`, whose reading `z₁` in `E`
has norm less than `ρ`, let `z' ∈ range B'.P` with `‖z'‖ < ρ'`, and `T` with
`φ T (B.q.symm z₁) = B'.q.symm z'`. Let `Ψ`, `V` and `C` be the transition in the two products,
the image of `ker B.P` under its derivative, and a complement of the slice space
`W = {x | (x, 0) ∈ V}`, as in
`exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm_uniform`. Then there are
`τ₀ > 0`, a constant `L'`, a radius `δ₁ > 0` and maps `Γ τ p s : ker B'.P → range B'.P`, for
`s ∈ W`, such that for `τ ∈ [0, τ₀]`, `p ∈ Q` and `s`, `w` in the balls of radius `δ₁`:

* each `Γ τ p s` is `L'`-Lipschitz on the ball of radius `δ₁`, and `Γ` is continuous in
  `(τ, p, s, w)`;
* for `τ > 0`, the point `B'.q.symm (Γ τ p s w + w)` is `φ T` of an exit
  `B.q.symm (B.addL (h p τ v, v))`, `‖v‖ ≤ δ`, of box `c`, and that exit is the point at time
  `-log τ` of the orbit from a point `B.q.symm (B.addL (γ p w₀, w₀))`, `‖w₀‖ ≤ ρ₀`, of the
  entrance disc of `p`, an orbit that stays in the source of `B.q` over `[0, -log τ]`;
* at `τ = 0`, `Γ 0 p` does not depend on `p ∈ Q`, the points `B'.q.symm (Γ 0 p s w + w)` lie in
  the unstable set of `c`, and `B'.q.symm (Γ 0 p s 0)` lies in the stable set of `c'`. -/
theorem exists_lipschitzOnWith_image_exits_comp_negGradientFlow
    (hMS : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c c' : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (hc' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c' = 0)
    (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c') {ρ ρ' : ℝ}
    (hρq : closedBall (0 : E) ρ ⊆ B.q.target)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      (B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ B.P w = 0))
    (hρq' : closedBall (0 : E) ρ' ⊆ B'.q.target)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      (B'.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range B'.P)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
      ∀ (X : Type*) [TopologicalSpace X] (Q : Set X) (γ : X → B.unstable → B.stable),
        (∀ p ∈ Q, LipschitzOnWith L (γ p) (closedBall 0 ρ₀)) →
        (∀ p ∈ Q, MapsTo (γ p) (closedBall 0 ρ₀) (closedBall 0 δ)) →
        (∀ w ∈ closedBall (0 : B.unstable) ρ₀, ContinuousOn (fun p ↦ γ p w) Q) →
        ∃ h : X → ℝ → B.unstable → B.stable, (∀ p, h p 0 = 0) ∧
          (∀ δ' : ℝ≥0, 0 < δ' → ∀ᶠ τ in 𝓝[≥] 0, ∀ p ∈ Q,
            LipschitzOnWith δ' (h p τ) (closedBall 0 δ) ∧
              ∀ v ∈ closedBall (0 : B.unstable) δ, ‖h p τ v‖ ≤ δ') ∧
          ∀ z : B.unstable, ‖z‖ < δ → ‖(B.unstableEquivKer z : E)‖ < ρ →
          ∀ z' : E, ‖z'‖ < ρ' → z' ∈ range B'.P → ∀ T : ℝ,
          negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)) = B'.q.symm z' →
          ∀ Ψ : LinearMap.range (B.P : E →ₗ[ℝ] E) × LinearMap.ker (B.P : E →ₗ[ℝ] E) →
            LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E),
          (∀ x, Ψ x = (Submodule.prodEquivOfIsCompl _ _
            (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)).symm
              ((B'.q ∘ negGradientFlow g hf T ∘ B.q.symm)
                (Submodule.prodEquivOfIsCompl _ _
                  (ContinuousLinearMap.IsIdempotentElem.isCompl B.isIdempotentElem_P) x))) →
          ∀ V : Submodule ℝ
            (LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)),
          V = ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
              (fderiv ℝ (B'.q ∘ negGradientFlow g hf T ∘ B.q.symm) (B.unstableEquivKer z) :
                E →ₗ[ℝ] E)).map
              ((Submodule.prodEquivOfIsCompl _ _
                (ContinuousLinearMap.IsIdempotentElem.isCompl B'.isIdempotentElem_P)).symm :
                E →ₗ[ℝ] LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)) →
          ∀ C : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E)),
          IsCompl (V.comap (LinearMap.inl ℝ _ _)) C →
          ∃ τ₀ > (0 : ℝ), ∃ L' : ℝ≥0, ∃ δ₁ > (0 : ℝ),
            ∃ Γ : ℝ → X → V.comap (LinearMap.inl ℝ _ _) → LinearMap.ker (B'.P : E →ₗ[ℝ] E) →
              LinearMap.range (B'.P : E →ₗ[ℝ] E),
            (∀ τ ∈ Icc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
              LipschitzOnWith L' (Γ τ p s) (closedBall 0 δ₁)) ∧
            ContinuousOn (fun x : (ℝ × X) × V.comap (LinearMap.inl ℝ _ _) ×
                LinearMap.ker (B'.P : E →ₗ[ℝ] E) ↦ Γ x.1.1 x.1.2 x.2.1 x.2.2)
              ((Icc 0 τ₀ ×ˢ Q) ×ˢ closedBall 0 δ₁ ×ˢ closedBall 0 δ₁) ∧
            (∀ τ ∈ Ioc 0 τ₀, ∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
              ∀ w ∈ closedBall (0 : LinearMap.ker (B'.P : E →ₗ[ℝ] E)) δ₁,
              ∃ v ∈ closedBall (0 : B.unstable) δ, ∃ w₀ ∈ closedBall (0 : B.unstable) ρ₀,
                (∀ u ∈ Icc 0 (-Real.log τ),
                  negGradientFlow g hf u (B.q.symm (B.addL (γ p w₀, w₀))) ∈ B.q.source) ∧
                negGradientFlow g hf (-Real.log τ) (B.q.symm (B.addL (γ p w₀, w₀))) =
                  B.q.symm (B.addL (h p τ v, v)) ∧
                negGradientFlow g hf T (B.q.symm (B.addL (h p τ v, v))) =
                  B'.q.symm ((Γ τ p s w : E) + w)) ∧
            (∀ p ∈ Q, ∀ p' ∈ Q, Γ 0 p = Γ 0 p') ∧
            (∀ p ∈ Q, ∀ s ∈ closedBall (0 : V.comap (LinearMap.inl ℝ _ _)) δ₁,
              ∀ w ∈ closedBall (0 : LinearMap.ker (B'.P : E →ₗ[ℝ] E)) δ₁,
              B'.q.symm ((Γ 0 p s w : E) + w) ∈ Flow.unstableSet (negGradientFlow g hf) c ∧
                (w = 0 → B'.q.symm (Γ 0 p s w : E) ∈
                  Flow.stableSet (negGradientFlow g hf) c')) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, -, -, hpass⟩ :=
    exists_homeomorph_closure_biUnion_boxGluingPairs_comp_negGradientFlow g hf hc hind hind' B
  intro σ hσ
  obtain ⟨L, hσL, hev⟩ := hpass σ hσ
  refine ⟨L, hσL, ?_⟩
  filter_upwards [hev] with δ hδ ρ₀ hρ₀ hρ₀δ X _ Q γ hγ hγr hγc
  obtain ⟨T₀, -, h, -, h0, hsmall, hjoint, -, -, hexit, -⟩ := hδ ρ₀ hρ₀ hρ₀δ X Q γ hγ hγr hγc
  refine ⟨h, h0, hsmall, fun z hzδ hzρ z' hz' hPz' T hT Ψ hΨ V hV C hC ↦ ?_⟩
  set φ := negGradientFlow g hf
  set e := B.unstableEquivKer
  set e₁ : B.stable →L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E) :=
    B.stableEquivRange.toContinuousLinearMap
  set z₁ : E := (e z : E)
  have hPz : B.P z₁ = 0 := LinearMap.mem_ker.1 (e z).property
  -- A ball around `z₁` on which the time-`T` map lands in the source of `B'.q`.
  have hz₁t : z₁ ∈ B.q.target := hρq (mem_closedBall_zero_iff.2 hzρ.le)
  have hTs : φ T (B.q.symm z₁) ∈ B'.q.source := by
    rw [hT]
    exact B'.q.map_target (hρq' (mem_closedBall_zero_iff.2 hz'.le))
  have hN : (φ T ∘ B.q.symm) ⁻¹' B'.q.source ∈ 𝓝 z₁ :=
    ((φ.continuous continuous_const continuous_id).continuousAt.comp
      (B.q.continuousAt_symm hz₁t)).preimage_mem_nhds (B'.q.open_source.mem_nhds hTs)
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  -- The radius `R` of the ball around `e z` in `ker B.P` on which the graphs are carried.
  obtain ⟨K, hK, hKe⟩ := (e.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable).bound
  set R := min (r / 2) ((δ - ‖z‖) / (K + 1))
  have hR : 0 < R := lt_min (half_pos hr) (div_pos (sub_pos.2 hzδ) (by linarith))
  have hmaps : MapsTo e.symm (closedBall (e z) R) (closedBall 0 δ) := fun u hu ↦ by
    rw [mem_closedBall_zero_iff]
    have hu' : ‖u - e z‖ ≤ (δ - ‖z‖) / (K + 1) := (mem_closedBall_iff_norm.1 hu).trans
      (min_le_right _ _)
    have hdiv : (K + 1) * ((δ - ‖z‖) / (K + 1)) = δ - ‖z‖ :=
      mul_div_cancel₀ _ (by linarith)
    have hq : 0 ≤ (δ - ‖z‖) / (K + 1) := div_nonneg (sub_pos.2 hzδ).le (by linarith)
    calc ‖e.symm u‖ = ‖e.symm (u - e z) + z‖ := by simp
      _ ≤ K * ‖u - e z‖ + ‖z‖ := (norm_add_le _ _).trans
          (add_le_add_left (hKe _) _)
      _ ≤ (K + 1) * ((δ - ‖z‖) / (K + 1)) + ‖z‖ := by
          gcongr ?_ + _
          nlinarith [norm_nonneg (u - e z)]
      _ = δ := by rw [hdiv]; ring
  -- The exit graphs read in `range B.P × ker B.P`.
  set k : ℝ → X → LinearMap.ker (B.P : E →ₗ[ℝ] E) → LinearMap.range (B.P : E →ₗ[ℝ] E) :=
    fun τ p u ↦ e₁ (h p τ (e.symm u))
  have hkc : ∀ u ∈ closedBall (⟨z₁, hPz⟩ : LinearMap.ker (B.P : E →ₗ[ℝ] E)) R,
      ContinuousOn (fun x : ℝ × X ↦ k x.1 x.2 u) (Icc 0 (Real.exp (-T₀)) ×ˢ Q) := fun u hu ↦
    e₁.continuous.comp_continuousOn (hjoint.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, hmaps hu⟩)
  have hk : ∀ δ' : ℝ≥0, 0 < δ' → ∀ᶠ τ in 𝓝[≥] 0, ∀ p ∈ Q,
      LipschitzOnWith δ' (k τ p) (closedBall ⟨z₁, hPz⟩ R) ∧
        ∀ u ∈ closedBall (⟨z₁, hPz⟩ : LinearMap.ker (B.P : E →ₗ[ℝ] E)) R, ‖k τ p u‖ ≤ δ' :=
    e₁.eventually_forall_lipschitzOnWith_comp_and_norm_le (h := fun τ p ↦ h p τ)
      (e.symm : LinearMap.ker (B.P : E →ₗ[ℝ] E) →L[ℝ] B.unstable).lipschitzWith.lipschitzOnWith
        hmaps
      hsmall
  obtain ⟨L', ρ₁, -, hρ₁R, δ₁, hδ₁, τ₀, hτ₀, Γ, hΓL, hΓ, -, hΓc, hΓ0, hΓu, -⟩ :=
    exists_lipschitzOnWith_slice_image_graph_comp_negGradientFlow_comp_symm_uniform g hMS hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hc.mem_criticalPoints) hc'
      B.isIdempotentElem_P B'.isIdempotentElem_P
      (IsManifold.maximalAtlas_subset_of_le one_le_two B.mem_maximalAtlas)
      (IsManifold.maximalAtlas_subset_of_le one_le_two B'.mem_maximalAtlas) hρq hU hρq' hS'
      hzρ hPz hz' hPz' hT hΨ hV hC hR (Real.exp_pos (-T₀)) hkc hk
  -- For small `τ` the graphs stay within `r / 4` of `ker B.P`.
  obtain ⟨ε, hε, hεk⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hk (r / 4).toNNReal (Real.toNNReal_pos.2 (by linarith)))
  set τ₂ := min (min τ₀ (ε / 2)) (Real.exp (-T₀))
  have hτ₂ : 0 < τ₂ := lt_min (lt_min hτ₀ (half_pos hε)) (Real.exp_pos _)
  have hτ₂₀ : Icc 0 τ₂ ⊆ Icc 0 τ₀ :=
    Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨τ₂, hτ₂, L', δ₁, hδ₁, Γ, fun τ hτ ↦ hΓL τ (hτ₂₀ hτ),
    hΓc.mono (prod_mono (prod_mono hτ₂₀ subset_rfl) subset_rfl),
    fun τ hτ p hp s hs w hw ↦ ?_, hΓ0, hΓu⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hΨu⟩ := (hΓ τ (hτ₂₀ (Ioc_subset_Icc_self hτ)) p hp s hs w hw).1
  have huR : u ∈ closedBall (e z) R := closedBall_subset_closedBall hρ₁R hu
  obtain ⟨w₀, hw₀, hseg, hend⟩ := hexit p hp τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩ (e.symm u)
    (hmaps huR)
  refine ⟨e.symm u, hmaps huR, w₀, hw₀, fun t ht ↦ ?_, ?_, ?_⟩
  · simpa only [NegGradientBoxChart.addL_apply] using (hseg t ht).2.1
  · simpa only [NegGradientBoxChart.addL_apply] using hend
  · -- The exit over `e.symm u` is `k τ p u + u` in `E`, and `Ψ` sends it to the disc point.
    have hadd : B.addL (h p τ (e.symm u), e.symm u) = (k τ p u : E) + u := by
      rw [NegGradientBoxChart.addL_apply_eq_add]
      simp [k, e₁, e]
    have hFu : (B'.q ∘ φ T ∘ B.q.symm) ((k τ p u : E) + u) = (Γ τ p s w : E) + w := by
      rw [hΨ, LinearEquiv.symm_apply_eq] at hΨu
      simpa [Submodule.coe_prodEquivOfIsCompl'] using hΨu
    have hsmallk : ‖k τ p u‖ ≤ r / 4 := by
      have := ((hεk ⟨hτ.1.le, hτ.2.trans_lt ((min_le_left _ _).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hε)))⟩) p hp).2 u huR
      rwa [Real.coe_toNNReal _ (by linarith)] at this
    have hmem : (k τ p u : E) + u ∈ ball z₁ r := by
      rw [mem_ball_iff_norm]
      have hu' : ‖(u : E) - z₁‖ ≤ r / 2 := by
        have := (mem_closedBall_iff_norm.1 huR).trans (min_le_left _ _)
        simpa [z₁] using this
      calc ‖(k τ p u : E) + u - z₁‖ ≤ ‖(k τ p u : E)‖ + ‖(u : E) - z₁‖ := by
            rw [add_sub_assoc]; exact norm_add_le _ _
        _ ≤ r / 4 + r / 2 := add_le_add (by simpa using hsmallk) hu'
        _ < r := by linarith
    rw [hadd, ← hFu]
    exact (B'.q.left_inv (hrN hmem)).symm

end SymplecticGeometry

end
