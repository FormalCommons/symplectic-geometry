/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Closed
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A Floer solution of finite energy has a limit at a puncture

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and suppose that a
`C³` map `u` solves the Floer equation `(du - X_K)^{0,1} = 0`, for domain-dependent structures
`J(z, x)` and a Hamiltonian perturbation `K_s ds + K_t dt`, on a punctured disc `B_R(z₀) \ {z₀}` of
`ℝ × ℝ`, with integrable energy density. This file shows that `u` has a limit at `z₀`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_nhdsNE_of_isUniformFloerData`): the
existence half of the removal of singularities. The other half, that `u` extended by this limit
is smooth and solves the equation at `z₀`, is
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_update_and_isComplexLinearMap_of_tendsto`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/RemovableSingularity.lean`).

The data are asked to satisfy `IsNondegenerate.IsUniformFloerData` over the closed disc, at some
parameter: they are `C²` in charts, tamed by `ω`, uniformly tame through an injective
differentiable map `e : M → F`, and have bounded Hamiltonian vector fields.

## Proof

The energy of `u` on the disc of radius `3b` about `z₀` tends to `0` with `b`
(`MeasureTheory.IntegrableOn.tendsto_setIntegral_ball_nhds_zero`). So, for small `b`, every
annulus `a / 4 ≤ |w - w₀| ≤ 2b` in the complex coordinate `w` has energy and `b²` below the
threshold of the uniform neck estimate
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Closed.lean`), whatever `a > 0`.
Taking `a` at most the distances of two points of the punctured disc of radius `b` to `w₀`, their
images are close through `e`: the images through `e` of the punctured neighbourhoods of `z₀`
form a Cauchy filter. Since `M` is compact, `u` has a cluster point `q` at `z₀`, so this filter
converges to `e q` (`le_nhds_of_cauchy_adhp`), and as `e` is a closed embedding, `u` tends to `q`.

The proof adapts that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_nhdsNE_of_finite_energy` as it stands on
Tau Ceti's main branch (`TauCeti/Geometry/Symplectic/Floer/Compactness/RemovableSingularity.lean`,
commit `dc60463d8c`, TauCetiProject/TauCeti#20885), where it is `private`. The pinned Tau Ceti has a
`private` theorem of that name only for a fixed structure without Hamiltonian term, proved in
another way. This proof follows the same steps: the complex coordinate `w`, the
annulus `a / 4 ≤ |w - w₀| ≤ 2b` with `a` the smaller of the two distances to `w₀`, the uniform neck
estimate, and the Cauchy filter. What changed:

* the data are a parametric family satisfying `IsUniformFloerData` at the parameter `p`, with a
  given injective differentiable map `e`, where Tau Ceti takes `C²` data on the disc, chooses a
  Whitney embedding for `e` and obtains the uniform constants inside the proof;
* the neck estimate is the library's parametric one, and the small energy of the annulus comes from
  the small energy of small discs, where Tau Ceti uses its bound on integrals over small annuli;
* the limit comes from a cluster point of `u`, which exists as `M` is compact, through
  `le_nhds_of_cauchy_adhp`, where Tau Ceti uses the completeness of the target and the closed range
  of the embedding.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities) and Section 8.1 (inhomogeneous equations).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **A Floer solution of finite energy on a punctured disc has a limit at the puncture.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `e : M → F` an injective
differentiable map into a normed space, and let the Floer data `J_p`, `K_{s,p}`, `K_{t,p}`
satisfy `IsUniformFloerData` over a set `C` of parameters and the closed disc
`closedBall z₀ R`, `R > 0`. Let `p ∈ C`, and let `u` be `C³` and solve the Floer equation for the
data at `p` on the punctured disc `B_R(z₀) \ {z₀}`, with energy density integrable on `B_R(z₀)`.
Then `u` has a limit at `z₀`. -/
theorem IsNondegenerate.exists_tendsto_nhdsNE_of_isUniformFloerData (hω : ω.IsNondegenerate)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {z₀ : ℝ × ℝ} {R c B : ℝ}
    (hF : hω.IsUniformFloerData e J Ks Kt W C (closedBall z₀ R) c B) {p : P} (hp : p ∈ C)
    (hR : 0 < R) {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ R \ {z₀}))
    (hfl : ∀ y ∈ ball z₀ R \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J p y (u y)) (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ R)) :
    ∃ q, Tendsto u (𝓝[≠] z₀) (𝓝 q) := by
  /- **Setup.** The domain is read in the complex coordinate `w`, with `z = L' w` and
  `w₀ = L'⁻¹ z₀`; `f` is the energy density read there. -/
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set w₀ := L'.symm z₀
  set f : ℂ → ℝ := fun w ↦ ω.floerEnergyDensity (Ks p) (Kt p) u (L' w)
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have hpunct {w : ℂ} (hw : w ∈ ball w₀ R \ {w₀}) : L' w ∈ ball z₀ R \ {z₀} :=
    mapsTo_equivRealProdCLM_ball_diff_singleton z₀ R hw
  have hfint : IntegrableOn f (ball w₀ R) := integrableOn_comp_equivRealProdCLM_ball hint
  -- The energy density is nonnegative off the puncture, so almost everywhere on the disc.
  have hf0 : 0 ≤ᵐ[volume.restrict (ball w₀ R)] f := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton w₀))] with w hw hw'
    exact floerEnergyDensity_nonneg hω
      (hF.tames p hp _ (ball_subset_closedBall (hpunct ⟨hw, hw'⟩).1) _) (hfl _ (hpunct ⟨hw, hw'⟩))
  /- **Small punctured discs have small image.** For a small radius `b`, the energy on the disc
  of radius `3 b` and `b²` are below the threshold of the neck estimate, which then applies to
  every annulus `a / 4 ≤ |w - w₀| ≤ 2 b`. -/
  have hcauchy : ∀ ε > 0, ∃ b > 0, ∀ w₁ ∈ ball w₀ b \ {w₀}, ∀ w₂ ∈ ball w₀ b \ {w₀},
      dist (e (u (L' w₁))) (e (u (L' w₂))) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hest⟩ := hω.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric he he_inj
      isCompact_singleton (isCompact_closedBall z₀ R)
      (hF.mono (singleton_subset_iff.2 hp) subset_rfl) hε
    have h3 : Tendsto (fun b : ℝ ↦ 3 * b) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun b : ℝ ↦ b ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨b, ⟨⟨hbR, hb2⟩, hbE⟩, hb⟩ :=
      (((h3.eventually (gt_mem_nhds hR)).and (h2.eventually (gt_mem_nhds hδ))).and
        (((hfint.tendsto_setIntegral_ball_nhds_zero w₀).comp h3).eventually
          (gt_mem_nhds hδ))).and self_mem_nhdsWithin |>.exists
    refine ⟨b, hb, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    have hn₁ : 0 < ‖w₁ - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw₁.2)
    have hn₂ : 0 < ‖w₂ - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw₂.2)
    have hb₁ : ‖w₁ - w₀‖ < b := mem_ball_iff_norm.1 hw₁.1
    have hb₂ : ‖w₂ - w₀‖ < b := mem_ball_iff_norm.1 hw₂.1
    set a := min ‖w₁ - w₀‖ ‖w₂ - w₀‖
    have ha : 0 < a := lt_min hn₁ hn₂
    set A := {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}
    -- The annulus lies in the punctured disc of radius `3 b ≤ R`.
    have hA3 : A ⊆ ball w₀ (3 * b) := fun w hw ↦ mem_ball_iff_norm.2 (by linarith [hw.2])
    have hAR : A ⊆ ball w₀ R := hA3.trans (ball_subset_ball hbR.le)
    have hAΩ : ∀ w ∈ A, L' w ∈ ball z₀ R \ {z₀} := fun w hw ↦ hpunct ⟨hAR hw, fun h ↦ by
      have h0 := (mem_singleton_iff.1 h ▸ hw).1
      rw [sub_self, norm_zero] at h0
      linarith⟩
    have hEA : ∫ w in A, f w < δ := by
      calc ∫ w in A, f w = ∫ w in A, f w ∂(volume.restrict (ball w₀ R)) := by
            rw [Measure.restrict_restrict_of_subset hAR]
        _ ≤ ∫ w in ball w₀ (3 * b), f w ∂(volume.restrict (ball w₀ R)) :=
            setIntegral_mono_set hfint.integrableOn (ae_restrict_of_ae hf0) (ae_of_all _ hA3)
        _ < δ := hbE
    exact hest (mem_singleton p) ha (isOpen_ball.sdiff isClosed_singleton)
      (sdiff_subset.trans ball_subset_closedBall) hu hfl hAΩ hEA hb2
      w₁ ⟨by linarith [min_le_left ‖w₁ - w₀‖ ‖w₂ - w₀‖], by linarith⟩
      w₂ ⟨by linarith [min_le_right ‖w₁ - w₀‖ ‖w₂ - w₀‖], by linarith⟩
  /- **Conclusion.** Through `e`, the images of the punctured neighbourhoods of `w₀` form a Cauchy
  filter. Since `M` is compact, `u` has a cluster point `q` at `z₀`, so they converge to `e q`; and
  `e` is a closed embedding. -/
  have hcau : Cauchy (map (fun w ↦ e (u (L' w))) (𝓝[≠] w₀)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨b, hb, hbε⟩ := hcauchy ε hε
    refine ⟨_, image_mem_map (sdiff_mem_nhdsWithin_compl (ball_mem_nhds w₀ hb) _), ?_⟩
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    exact hbε w₁ hw₁ w₂ hw₂
  have hmap : map L' (𝓝[≠] w₀) = 𝓝[≠] z₀ := map_equivRealProdCLM_nhdsNE z₀
  obtain ⟨q, hq⟩ := exists_clusterPt_of_compactSpace (map (fun w ↦ u (L' w)) (𝓝[≠] w₀))
  refine ⟨q, ?_⟩
  rw [← hmap, tendsto_map'_iff]
  exact (hecont.isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff.2
    (le_nhds_of_cauchy_adhp hcau
      (hq.map hecont.continuousAt (tendsto_map'_iff.2 tendsto_map)))

end TauCeti.SmoothTwoForm

end
