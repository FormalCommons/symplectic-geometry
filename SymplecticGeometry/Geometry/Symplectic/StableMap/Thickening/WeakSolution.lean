/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FibreRegularity
import SymplecticGeometry.Analysis.Complex.CauchyRiemann.IsothermalChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The graph coordinates in isothermal charts are weak Cauchy–Riemann solutions

Let `c k → c₀` be a sequence in the thickened space of a finite set `A` of data whose
charts have unfoldings everywhere, and let the graph coordinates of `c₀` along a fibre chart
`σ α`, read in charts (`thickened.graphCoordInCharts`), satisfy at a point `w₀` the hypotheses of
`thickened.exists_isOpen_eventually_forall_graphCoordInCharts`. This file reads them, for all
but finitely many `k`, in isothermal charts `ε k` of the fibre structures over the points
`thickened.chartBase A α (c k)`, and shows that they then have every property that Tau Ceti's
compactness theorems for the Cauchy–Riemann equation ask of a sequence:

* `thickened.exists_isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm`, in the namespace
  `SymplecticGeometry.StableMap`:
  there are isothermal charts `ε k → ε₀` on one open set around `w₀`, converging in `C¹` there and
  with inverses converging in `C¹` on one open set `T` around `ε₀ w₀`, and fields `J k → J₀` on
  `(A → ℂ) × F`, smooth on the whole space and converging in every `C^ℓ` locally uniformly, such
  that the maps `u k`, the graph coordinates of `c (k + N)` after `(ε k)⁻¹`, and their limit
  `u₀`, the graph coordinates of `c₀` after `ε₀⁻¹`, are weak solutions on `T` of the equations
  `∂ₛu + J k (u) ∂ₜu = 0` and `∂ₛu + J₀ (u) ∂ₜu = 0`, along which the fields square to `-1`; the
  `u k` take their values in one compact set and converge to `u₀` uniformly on `T`.

These are the hypotheses of
`TauCeti.exists_norm_fderiv_le_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn` and of
`TauCeti.forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn`.

The proof assembles earlier steps. `thickened.exists_isOpen_eventually_forall_graphCoordInCharts`
gives an open set `U ∋ w₀` on which the graph coordinates of every `c` near `c₀` are smooth and
holomorphic from the fibre structure to the skew structure of the data read in charts, and
converge uniformly on compact sets. On a closed disc in `U`, the values of the limit form a
compact set, and a closed thickening of it still lies where the skew structure is read in charts;
`SymplecticGeometry.StableMap.exists_contDiff_cutoff_skewStructureInCharts` cuts off the skew
structures at the parameters `thickened.chartParameter A b₀ (c k)`, which converge by
`thickened.continuousOn_chartParameter`, outside it. The isothermal charts are those of
`NodalCurveFamily.exists_isothermal_charts_verticalStructureInChart_tendstoUniformlyOn`
along the converging points `thickened.chartBase A α (c k)`, and
`TauCeti.isWeakCauchyRiemannOn_comp_symm_of_isComplexLinear` makes each map read in them a weak
solution. The uniform convergence on `T` is Tau Ceti's
`TendstoUniformlyOn.comp_tendstoUniformlyOn`. Finitely many early terms of the sequence, for
which the charts or the cut-off fields may not yet behave, are dropped.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10, where the maps of the
  thickened space near a point are read in local holomorphic coordinates of the domain so that
  elliptic estimates apply to them.
-/

public noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set TauCeti

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **The graph coordinates in isothermal charts are weak Cauchy–Riemann solutions along a
sequence.** For a target modelled without boundary on a finite-dimensional space and a jointly
smooth family `Jfam`, let the charts of all the data of `A` have unfoldings everywhere,
let `c₀`, `α`, `σ`, `R`, `b₀`, `y₀` and `w₀` satisfy the hypotheses of
`thickened.exists_isOpen_eventually_forall_graphCoordInCharts`, and let `c k → c₀`. Write
`G c = thickened.graphCoordInCharts A α (σ α) R y₀ c` and `V = (A → ℂ) × F`. Then for some `N`
there are partial homeomorphisms `ε₀`, `ε k` of `ℂ`, an open set `T` and fields `J₀`, `J k` on
`V` such that:

* `ε₀` and every `ε k` have one source containing `w₀`, are `C¹` there, and the `ε k` converge to
  `ε₀` with their derivatives uniformly on it; their derivatives carry the fibre structure read in
  `σ α` over `thickened.chartBase A α c₀`, resp. over `thickened.chartBase A α (c (k + N))`, to
  multiplication by `i`;
* `T` contains `ε₀ w₀` and lies in the targets of `ε₀` and of every `ε k`, the inverses are `C¹`
  on `T`, and they converge to `ε₀⁻¹` with their derivatives uniformly on `T`;
* the fields `(z, v) ↦ J k v` and `(z, v) ↦ J₀ v` on `ℂ × V` are smooth, and the derivatives of
  every order of the former converge locally uniformly to those of the latter;
* `u k = G (c (k + N)) ∘ (ε k)⁻¹` and `u₀ = G c₀ ∘ ε₀⁻¹` are weak solutions on `T`, for every
  exponent, of `∂ₛu + J k (u) ∂ₜu = 0` and `∂ₛu + J₀ (u) ∂ₜu = 0`, and `J k (u k z)` and
  `J₀ (u₀ z)` square to `-1` for `z ∈ T`;
* the `u k` take their values on `T` in one compact set, and converge to `u₀` uniformly on `T`. -/
theorem thickened.exists_isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm
    [FiniteDimensional ℝ F] [I.Boundaryless]
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {c₀ : thickened Jfam g n β A} {w₀ : ℂ}
    (hw : (thickened.chartBase A α c₀, w₀) ∈ (σ α).source)
    (hγ : ∀ γ, γ ≠ α → (thickened.graphCoord A α (σ α) c₀ w₀).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target)
    (hb : ∀ γ, thickened.chartBase A γ c₀ ∈
      (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : (thickened.graphCoord A α (σ α) c₀ w₀).1 ∈ (extChartAt I y₀).source)
    {c : ℕ → thickened Jfam g n β A} (hc : Tendsto c atTop (𝓝 c₀)) :
    ∃ (N : ℕ) (ε₀ : OpenPartialHomeomorph ℂ ℂ) (ε : ℕ → OpenPartialHomeomorph ℂ ℂ),
      w₀ ∈ ε₀.source ∧ ContDiffOn ℝ 1 ε₀ ε₀.source ∧
      (∀ z ∈ ε₀.source, ∀ v, fderiv ℝ ε₀ z (α.val.chart.family.verticalStructureInChart (σ α)
        (thickened.chartBase A α c₀) z v) = Complex.I * fderiv ℝ ε₀ z v) ∧
      (∀ k, (ε k).source = ε₀.source ∧ ContDiffOn ℝ 1 (ε k) ε₀.source ∧
        ∀ z ∈ ε₀.source, ∀ v, fderiv ℝ (ε k) z (α.val.chart.family.verticalStructureInChart
          (σ α) (thickened.chartBase A α (c (k + N))) z v) = Complex.I * fderiv ℝ (ε k) z v) ∧
      TendstoUniformlyOn (fun k ↦ ⇑(ε k)) ε₀ atTop ε₀.source ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (ε k)) (fderiv ℝ ε₀) atTop ε₀.source ∧
      ∃ T : TopologicalSpace.Opens ℂ, ε₀ w₀ ∈ T ∧ (T : Set ℂ) ⊆ ε₀.target ∧
        (∀ k, (T : Set ℂ) ⊆ (ε k).target) ∧ ContDiffOn ℝ 1 ε₀.symm T ∧
        (∀ k, ContDiffOn ℝ 1 (ε k).symm T) ∧
        TendstoUniformlyOn (fun k ↦ ⇑(ε k).symm) ε₀.symm atTop T ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (ε k).symm) (fderiv ℝ ε₀.symm) atTop T ∧
        ∃ (J₀ : (A → ℂ) × F → (A → ℂ) × F →L[ℝ] (A → ℂ) × F)
          (J : ℕ → (A → ℂ) × F → (A → ℂ) × F →L[ℝ] (A → ℂ) × F),
          ContDiff ℝ ∞ (fun z : ℂ × ((A → ℂ) × F) ↦ J₀ z.2) ∧
          (∀ k, ContDiff ℝ ∞ (fun z : ℂ × ((A → ℂ) × F) ↦ J k z.2)) ∧
          (∀ ℓ : ℕ, TendstoLocallyUniformly
            (fun k ↦ iteratedFDeriv ℝ ℓ (fun z : ℂ × ((A → ℂ) × F) ↦ J k z.2))
            (iteratedFDeriv ℝ ℓ (fun z : ℂ × ((A → ℂ) × F) ↦ J₀ z.2)) atTop) ∧
          (∀ p, IsWeakCauchyRiemannOn p T (fun _ ↦ J₀) 0
            (thickened.graphCoordInCharts A α (σ α) R y₀ c₀ ∘ ε₀.symm)) ∧
          (∀ z ∈ (T : Set ℂ),
            J₀ (thickened.graphCoordInCharts A α (σ α) R y₀ c₀ (ε₀.symm z)) *
              J₀ (thickened.graphCoordInCharts A α (σ α) R y₀ c₀ (ε₀.symm z)) = -1) ∧
          (∀ k p, IsWeakCauchyRiemannOn p T (fun _ ↦ J k) 0
            (thickened.graphCoordInCharts A α (σ α) R y₀ (c (k + N)) ∘ (ε k).symm)) ∧
          (∀ k, ∀ z ∈ (T : Set ℂ),
            J k (thickened.graphCoordInCharts A α (σ α) R y₀ (c (k + N)) ((ε k).symm z)) *
              J k (thickened.graphCoordInCharts A α (σ α) R y₀ (c (k + N)) ((ε k).symm z)) =
              -1) ∧
          (∃ K : Set ((A → ℂ) × F), IsCompact K ∧ ∀ k,
            MapsTo (thickened.graphCoordInCharts A α (σ α) R y₀ (c (k + N)) ∘ (ε k).symm) T K) ∧
          TendstoUniformlyOn
            (fun k ↦ thickened.graphCoordInCharts A α (σ α) R y₀ (c (k + N)) ∘ (ε k).symm)
            (thickened.graphCoordInCharts A α (σ α) R y₀ c₀ ∘ ε₀.symm) atTop T := by
  set G := thickened.graphCoordInCharts A α (σ α) R y₀
  have hA₀ : A ≠ ∅ := Finset.ne_empty_of_mem α.property
  -- An open set `U ∋ w₀` on which the graph coordinates near `c₀` are holomorphic and converge.
  obtain ⟨U, hUo, hw₀U, hev, hconv⟩ :=
    thickened.exists_isOpen_eventually_forall_graphCoordInCharts hA hσ hR hw hγ hb hu
  have h0 := hev.self_of_nhds
  obtain ⟨r, hr0, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hw₀U)
  set Kc := Metric.closedBall w₀ r
  have hKc : IsCompact Kc := isCompact_closedBall w₀ r
  have hconvK : TendstoUniformlyOn (fun k ↦ G (c k)) (G c₀) atTop Kc :=
    (hconv Kc hrU hKc).comp_tendsto hc
  have hG0 : ContinuousOn (G c₀) Kc := fun w hw ↦
    ((h0 w (hrU hw)).1.1.continuousAt).continuousWithinAt
  -- A compact set of values, a closed thickening of the values of `G c₀` on `Kc`, on which the
  -- skew structure at the parameter of `c₀` is read in charts.
  set q₀ := thickened.chartParameter A b₀ c₀
  have hS : IsOpen {p : (A → ℂ) × F | (q₀, p) ∈ chartsSource P σ b₀ y₀} :=
    isOpen_chartsSource.preimage (Continuous.prodMk_right q₀)
  have hK0 : IsCompact (G c₀ '' Kc) := hKc.image_of_continuousOn hG0
  obtain ⟨δ, hδ, hδS⟩ := hK0.exists_cthickening_subset_open hS (by
    rintro _ ⟨w, hw, rfl⟩
    exact (h0 w (hrU hw)).2)
  set K := Metric.cthickening δ (G c₀ '' Kc)
  have hKcpt : IsCompact K := hK0.cthickening
  have hKev : ∀ᶠ k in atTop, ∀ w ∈ Kc, G (c k) w ∈ K := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconvK δ hδ] with k hk w hw
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨w, hw, rfl⟩ (dist_comm (G c₀ w) _ ▸ hk w hw).le
  -- The cut-off fields along the parameters of the `c k`.
  have hqc : Tendsto (fun k ↦ thickened.chartParameter A b₀ (c k)) atTop (𝓝 q₀) := by
    refine ((thickened.continuousOn_chartParameter hA₀ b₀).continuousAt ?_).tendsto.comp hc
    exact Filter.eventually_all.2 fun γ ↦
      (thickened.continuous_chartBase γ).continuousAt.eventually_mem
        ((isOpen_extChartAt_source _).mem_nhds (hb γ))
  obtain ⟨W, -, hKW, J₀, J, hJ₀, hJi, hJ₀W, hJ₀2, hJiW, -, hJt⟩ :=
    exists_contDiff_cutoff_skewStructureInCharts hσ hJ hKcpt (fun p hp ↦ hδS hp) hqc ℂ
  -- The isothermal charts along the points of the base of the `c k`.
  have hbs : Tendsto (fun k ↦ thickened.chartBase A α (c k)) atTop
      (𝓝 (thickened.chartBase A α c₀)) :=
    (thickened.continuous_chartBase α).continuousAt.tendsto.comp hc
  obtain ⟨Vε, -, hw₀V, hVs, e, es, heV, he1, heinv, heiso, hes, hesC, hesD, T, hTo, heT, hTe,
      he1s, hesT, hesS, hesSD⟩ :=
    α.val.chart.family.exists_isothermal_charts_verticalStructureInChart_tendstoUniformlyOn
      (hσ α) hw (Metric.ball_mem_nhds w₀ hr0) hbs
  have hVK : Vε ⊆ Kc := hVs.trans Metric.ball_subset_closedBall
  -- Drop the early terms.
  -- Drop the early terms.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((hc.eventually hev).and (hKev.and (hesT.and (hes.and hJiW))))
  have hNk (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
  simp only [and_assoc] at hNk
  choose hcU hcK hTk h1sk hsk h1k hik hisok hJk hJk2 using hNk
  have hshift : Tendsto (fun k ↦ k + N) atTop atTop := tendsto_add_atTop_nat N
  -- The inverse charts send `T` into `Kc`, and the maps read in the charts take values in `K`.
  have hsrc (k : ℕ) : MapsTo (es (k + N)).symm T Kc := fun w hw ↦
    hVK (hsk k ▸ (es (k + N)).map_target (hTk k hw))
  have hsrc₀ : MapsTo e.symm T Kc := fun w hw ↦ hVK (heV ▸ e.map_target (hTe hw))
  have hmaps (k : ℕ) : ∀ w ∈ T, G (c (k + N)) ((es (k + N)).symm w) ∈ K := fun _ hw ↦
    hcK k _ (hsrc k hw)
  have hmaps₀ : ∀ w ∈ T, G c₀ (e.symm w) ∈ W := fun _ hw ↦
    hKW (Metric.self_subset_cthickening _ ⟨_, hsrc₀ hw, rfl⟩)
  refine ⟨N, e, fun k ↦ es (k + N), heV ▸ hw₀V, heV ▸ he1, heV ▸ heiso,
    fun k ↦ ⟨heV ▸ hsk k, heV ▸ h1k k, heV ▸ hisok k⟩, heV ▸ hesC.comp_tendsto hshift,
    heV ▸ hesD.comp_tendsto hshift, ⟨T, hTo⟩, heT, hTe, hTk, he1s, h1sk,
    hesS.comp_tendsto hshift, hesSD.comp_tendsto hshift, J₀, fun k ↦ J (k + N),
    hJ₀.comp contDiff_snd, fun k ↦ (hJi (k + N)).comp contDiff_snd,
    fun ℓ ↦ (hJt ℓ).comp_tendsto hshift, fun p ↦ ?_, fun z hz ↦ hJ₀2 _ (hmaps₀ z hz),
    fun k p ↦ ?_, fun k z hz ↦ hJk2 k _ (hKW (hmaps k z hz)),
    ⟨K, hKcpt, fun k w hw ↦ hmaps k w hw⟩, ?_⟩
  · -- The limit is a weak solution.
    refine isWeakCauchyRiemannOn_comp_symm_of_isComplexLinear (heV ▸ he1)
      (heV ▸ heinv) (heV ▸ heiso) hTe (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      fun w hw ↦ hJ₀2 _ (hmaps₀ w hw)
    · exact (h0 _ (hrU (hsrc₀ hw))).1.1.of_le (by exact_mod_cast le_top)
    · rw [hJ₀W (hmaps₀ w hw)]
      exact (h0 _ (hrU (hsrc₀ hw))).1.2
  · -- Each map read in its chart is a weak solution.
    refine isWeakCauchyRiemannOn_comp_symm_of_isComplexLinear (hsk k ▸ h1k k) (hsk k ▸ hik k)
      (hsk k ▸ hisok k) (hTk k) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      fun w hw ↦ hJk2 k _ (hKW (hmaps k w hw))
    · exact (hcU k _ (hrU (hsrc k hw))).1.of_le (by exact_mod_cast le_top)
    · rw [hJk k (hKW (hmaps k w hw))]
      exact (hcU k _ (hrU (hsrc k hw))).2.1
  · -- Uniform convergence on `T`.
    exact TendstoUniformlyOn.comp_tendstoUniformlyOn (G := fun k ↦ G (c (k + N))) (g := G c₀)
      (F := fun k ↦ (es (k + N)).symm) (f := e.symm) (hconvK.comp_tendsto hshift)
      (hKc.uniformContinuousOn_of_continuous hG0) (hesS.comp_tendsto hshift)
      (Filter.Eventually.of_forall hsrc) hsrc₀

end StableMap

end SymplecticGeometry

end
