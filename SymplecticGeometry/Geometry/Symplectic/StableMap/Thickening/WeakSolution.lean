/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FibreRegularity
import SymplecticGeometry.Analysis.Calculus.FDeriv.UniformConvergence
import SymplecticGeometry.Analysis.Complex.CauchyRiemann.DerivativeBound
import SymplecticGeometry.Analysis.Complex.CauchyRiemann.IsothermalChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Presented
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The graph coordinates in isothermal charts are weak Cauchy–Riemann solutions

Let `c k → c₀` be a sequence in the thickened space of a finite set `A` of data, and let
the graph coordinates of its presented map `c₀.toPresented A` along a fibre chart `σ α`, read
in charts (`PresentedMap.graphCoordInCharts`), satisfy at a point `w₀` the hypotheses of
`PresentedMap.exists_isOpen_eventually_forall_graphCoordInCharts`. This file reads them, for all
but finitely many `k`, in isothermal charts `ε k` of the fibre structures over the points
`(thickened.toPresented A (c k)).b α`, and shows that they then have every property that Tau Ceti's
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

The proof assembles earlier steps.
`PresentedMap.exists_isOpen_eventually_forall_graphCoordInCharts`, composed with the continuity of
`thickened.toPresented`, gives an open set `U ∋ w₀` on which the graph coordinates of every `c`
near `c₀` are smooth and holomorphic from the fibre structure to the skew structure of the data
read in charts, and converge uniformly on compact sets. On a closed disc in `U`, the values of the
limit form a compact set; a compact neighbourhood of it (Mathlib's `exists_compact_between`)
still lies where the skew structure is read in charts, and Tau Ceti's
`TendstoUniformlyOn.eventually_mapsTo` puts the values of the nearby maps in it;
`SymplecticGeometry.StableMap.exists_contDiff_cutoff_skewStructureInCharts` cuts off the skew
structures at the parameters `((c k).toPresented A).chartParameter b₀`, which converge by
`PresentedMap.continuousOn_chartParameter`, outside it. The isothermal charts are those of
`NodalCurveFamily.exists_isothermal_charts_verticalStructureInChart_tendstoUniformlyOn`
along the converging points `(thickened.toPresented A (c k)).b α`.
`thickened.isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm` shows, for one point `c` and one
such chart, with `TauCeti.isWeakCauchyRiemannOn_comp_symm_of_isComplexLinear`, that the map read
in it is a weak solution; it is applied to `c₀` and to each `c (k + N)`. The uniform convergence
on `T` is Tau Ceti's `TendstoUniformlyOn.comp_tendstoUniformlyOn`. Finitely many early terms of
the sequence, for which the charts or the cut-off fields may not yet behave, are dropped.

From these properties,
`thickened.exists_isOpen_tendstoUniformlyOn_fderiv_graphCoordInCharts` derives that the graph
coordinates of the `c k` themselves converge in `C¹` near `w₀`. In the isothermal charts, the
maps converge in `C¹` locally uniformly on `T`, by
`TauCeti.tendstoLocallyUniformlyOn_fderiv_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn`,
with no passage to subsequences. On a closed disc around `w₀` the graph coordinates of `c k` are
the maps in the charts after `ε k`, which for large `k` sends the disc into one compact subset of
`T`; so their derivatives converge uniformly on the disc by the chain rule for moving inner maps,
`TendstoUniformlyOn.fderiv_comp_of_tendstoUniformlyOn`.

When `M` is pseudo-metrizable, the thickened space is first countable
(`SymplecticGeometry.StableMap.firstCountableTopology_thickened`), so this convergence along
every sequence, with Mathlib's `TendstoUniformlyOn.tendsto_comp`, makes
`(c, w) ↦ fderiv ℝ ((c.toPresented A).graphCoordInCharts α (σ α) R y₀) w` continuous at `(c₀, w₀)`:
`thickened.continuousAt_fderiv_graphCoordInCharts`.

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
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} [TopologicalSpace P] {EP HP : Type}
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [ChartedSpace HP P] [IsManifold IP ∞ P] {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M}
  {A : Finset (Datum I M g n)}

omit [TopologicalSpace P] in
/-- The graph coordinates of one point `c` of the thickened space, read in a `C¹` chart `e` of `ℂ`
with invertible derivatives that carry the fibre structure over `(c.toPresented A).b α` to
multiplication by `i`, are a weak solution, for every exponent, on an open set `T` in the target
of `e`, of the homogeneous equation for a field `J` on `(A → ℂ) × F`. This holds if `e⁻¹` maps
`T` into a set `U` on which the graph coordinates are smooth and holomorphic from the fibre
structure to the skew structure read in charts, and along the solution `J` agrees with that skew
structure and squares to `-1`. -/
theorem thickened.isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm [FiniteDimensional ℝ F]
    {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    {R : (γ : A) → γ.val.chart.X → ℂ} {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M}
    {c : thickened Jfam g n β A} {U : Set ℂ}
    (hU : ∀ w ∈ U, ContDiffAt ℝ ∞ ((c.toPresented A).graphCoordInCharts α (σ α) R y₀) w ∧
      IsComplexLinear (α.val.chart.family.verticalStructureInChart (σ α)
          ((c.toPresented A).b α) w).toLinearMap
        (skewStructureInCharts Jfam σ b₀ y₀ ((c.toPresented A).chartParameter b₀)
          ((c.toPresented A).graphCoordInCharts α (σ α) R y₀ w)).toLinearMap
        (fderiv ℝ ((c.toPresented A).graphCoordInCharts α (σ α) R y₀) w).toLinearMap)
    {e : OpenPartialHomeomorph ℂ ℂ} (he : ContDiffOn ℝ 1 e e.source)
    (heinv : ∀ z ∈ e.source, (fderiv ℝ e z).IsInvertible)
    (hej : ∀ z ∈ e.source, ∀ v, fderiv ℝ e z (α.val.chart.family.verticalStructureInChart (σ α)
      ((c.toPresented A).b α) z v) = Complex.I * fderiv ℝ e z v)
    {T : TopologicalSpace.Opens ℂ} (hT : (T : Set ℂ) ⊆ e.target) (hTU : MapsTo e.symm T U)
    {J : (A → ℂ) × F → (A → ℂ) × F →L[ℝ] (A → ℂ) × F}
    (hJ : ∀ w ∈ (T : Set ℂ), J ((c.toPresented A).graphCoordInCharts α (σ α) R y₀ (e.symm w)) =
      skewStructureInCharts Jfam σ b₀ y₀ ((c.toPresented A).chartParameter b₀)
        ((c.toPresented A).graphCoordInCharts α (σ α) R y₀ (e.symm w)))
    (hJ2 : ∀ w ∈ (T : Set ℂ),
      J ((c.toPresented A).graphCoordInCharts α (σ α) R y₀ (e.symm w)) *
        J ((c.toPresented A).graphCoordInCharts α (σ α) R y₀ (e.symm w)) = -1) (p : ENNReal) :
    IsWeakCauchyRiemannOn p T (fun _ ↦ J) 0
      ((c.toPresented A).graphCoordInCharts α (σ α) R y₀ ∘ e.symm) := by
  refine isWeakCauchyRiemannOn_comp_symm_of_isComplexLinear he heinv hej hT
    (fun w hw ↦ (hU _ (hTU hw)).1.of_le (by exact_mod_cast le_top)) (fun w hw ↦ ?_) hJ2
  rw [hJ w hw]
  exact (hU _ (hTU hw)).2

/-- A step of `thickened.exists_isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm`. Let the graph
coordinates `G c` near `c₀` converge to `G c₀` uniformly on the compact subsets of an open set
`U ∋ w₀`, on which `G c₀` is continuous with values where the skew structure at the parameter of
`c₀` is read in charts, and let `c k → c₀`. Then some closed disc around `w₀` lies in `U`, the
`G (c k)` converge to `G c₀` uniformly on it, and a compact set `K` of such values contains the
values of `G c₀` on the disc in its interior and, for all large `k`, those of `G (c k)`. -/
private theorem thickened.exists_closedBall_isCompact_eventually_mapsTo [FiniteDimensional ℝ F]
    [I.Boundaryless] {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    {R : (γ : A) → γ.val.chart.X → ℂ} {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M}
    {c₀ : thickened Jfam g n β A} {U : Set ℂ} {w₀ : ℂ} (hU : IsOpen U) (hw₀ : w₀ ∈ U)
    (h0 : ∀ w ∈ U, ContinuousAt ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀) w ∧
      ((c₀.toPresented A).chartParameter b₀, (c₀.toPresented A).graphCoordInCharts α (σ α) R y₀ w) ∈
        chartsSource P σ b₀ y₀)
    (hconv : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn
      (fun c : thickened Jfam g n β A ↦ (c.toPresented A).graphCoordInCharts α (σ α) R y₀)
      ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀) (𝓝 c₀) K)
    {c : ℕ → thickened Jfam g n β A} (hc : Tendsto c atTop (𝓝 c₀)) :
    ∃ r > 0, Metric.closedBall w₀ r ⊆ U ∧
      TendstoUniformlyOn (fun k ↦ ((c k).toPresented A).graphCoordInCharts α (σ α) R y₀)
        ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀) atTop (Metric.closedBall w₀ r) ∧
      ContinuousOn ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀) (Metric.closedBall w₀ r) ∧
      ∃ K : Set ((A → ℂ) × F), IsCompact K ∧
        (∀ p ∈ K, ((c₀.toPresented A).chartParameter b₀, p) ∈ chartsSource P σ b₀ y₀) ∧
        MapsTo ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀) (Metric.closedBall w₀ r)
          (interior K) ∧
        ∀ᶠ k in atTop, MapsTo (((c k).toPresented A).graphCoordInCharts α (σ α) R y₀)
          (Metric.closedBall w₀ r) K := by
  set G := (fun c : thickened Jfam g n β A ↦ (c.toPresented A).graphCoordInCharts α (σ α) R y₀)
  obtain ⟨r, hr0, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hw₀)
  have hKc : IsCompact (Metric.closedBall w₀ r) := isCompact_closedBall w₀ r
  have hconvK : TendstoUniformlyOn (fun k ↦ G (c k)) (G c₀) atTop (Metric.closedBall w₀ r) :=
    (hconv _ hrU hKc).comp_tendsto hc
  have hG0 : ContinuousOn (G c₀) (Metric.closedBall w₀ r) := fun w hw ↦
    (h0 w (hrU hw)).1.continuousWithinAt
  have hS : IsOpen {p : (A → ℂ) × F | ((c₀.toPresented A).chartParameter b₀, p) ∈
      chartsSource P σ b₀ y₀} :=
    isOpen_chartsSource.preimage (Continuous.prodMk_right _)
  have hK0 := hKc.image_of_continuousOn hG0
  obtain ⟨K, hKcpt, hK0K, hKS⟩ := exists_compact_between hK0 hS (by
    rintro _ ⟨w, hw, rfl⟩
    exact (h0 w (hrU hw)).2)
  exact ⟨r, hr0, hrU, hconvK, hG0, K, hKcpt, hKS, image_subset_iff.1 hK0K,
    hconvK.eventually_mapsTo (mapsTo_image _ _) hK0 (subset_interior_iff_mem_nhdsSet.1 hK0K)⟩

/-- **The graph coordinates in isothermal charts are weak Cauchy–Riemann solutions along a
sequence.** For a target modelled without boundary on a finite-dimensional space and a jointly
smooth family `Jfam` over a manifold `P` with model `IP`, possibly with boundary, let `c₀`,
`α`, `σ`, `R`, `b₀`, `y₀` and `w₀` satisfy, for `c₀.toPresented A`, the hypotheses of
`PresentedMap.exists_isOpen_eventually_forall_graphCoordInCharts`, and let `c k → c₀`. Write
`G c = (c.toPresented A).graphCoordInCharts α (σ α) R y₀` and `V = (A → ℂ) × F`. Then for some `N`
there are partial homeomorphisms `ε₀`, `ε k` of `ℂ`, an open set `T` and fields `J₀`, `J k` on
`V` such that:

* `ε₀` and every `ε k` have one source containing `w₀`, are `C¹` there, and the `ε k` converge to
  `ε₀` with their derivatives uniformly on it; their derivatives carry the fibre structure read in
  `σ α` over `(c₀.toPresented A).b α`, resp. over `(thickened.toPresented A (c (k + N))).b α`, to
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
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {c₀ : thickened Jfam g n β A} {w₀ : ℂ}
    (hw : ((c₀.toPresented A).b α, w₀) ∈ (σ α).source)
    (hγ : ∀ γ, γ ≠ α → ((c₀.toPresented A).graphCoord α (σ α) w₀).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target)
    (hb : ∀ γ, (c₀.toPresented A).b γ ∈
      (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : ((c₀.toPresented A).graphCoord α (σ α) w₀).1 ∈ (extChartAt I y₀).source)
    {c : ℕ → thickened Jfam g n β A} (hc : Tendsto c atTop (𝓝 c₀)) :
    ∃ (N : ℕ) (ε₀ : OpenPartialHomeomorph ℂ ℂ) (ε : ℕ → OpenPartialHomeomorph ℂ ℂ),
      w₀ ∈ ε₀.source ∧ ContDiffOn ℝ 1 ε₀ ε₀.source ∧
      (∀ z ∈ ε₀.source, ∀ v, fderiv ℝ ε₀ z (α.val.chart.family.verticalStructureInChart (σ α)
        ((c₀.toPresented A).b α) z v) = Complex.I * fderiv ℝ ε₀ z v) ∧
      (∀ k, (ε k).source = ε₀.source ∧ ContDiffOn ℝ 1 (ε k) ε₀.source ∧
        ∀ z ∈ ε₀.source, ∀ v, fderiv ℝ (ε k) z (α.val.chart.family.verticalStructureInChart
          (σ α) ((thickened.toPresented A (c (k + N))).b α) z v) = Complex.I * fderiv ℝ (ε k) z v) ∧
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
            ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀ ∘ ε₀.symm)) ∧
          (∀ z ∈ (T : Set ℂ),
            J₀ ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀ (ε₀.symm z)) *
              J₀ ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀ (ε₀.symm z)) = -1) ∧
          (∀ k p, IsWeakCauchyRiemannOn p T (fun _ ↦ J k) 0
            (((c (k + N)).toPresented A).graphCoordInCharts α (σ α) R y₀ ∘ (ε k).symm)) ∧
          (∀ k, ∀ z ∈ (T : Set ℂ),
            J k (((c (k + N)).toPresented A).graphCoordInCharts α (σ α) R y₀ ((ε k).symm z)) *
              J k (((c (k + N)).toPresented A).graphCoordInCharts α (σ α) R y₀ ((ε k).symm z)) =
              -1) ∧
          (∃ K : Set ((A → ℂ) × F), IsCompact K ∧ ∀ k,
            MapsTo (((c (k + N)).toPresented A).graphCoordInCharts α (σ α) R y₀ ∘ (ε k).symm) T K) ∧
          TendstoUniformlyOn
            (fun k ↦ ((c (k + N)).toPresented A).graphCoordInCharts α (σ α) R y₀ ∘ (ε k).symm)
            ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀ ∘ ε₀.symm) atTop T := by
  set G := (fun c : thickened Jfam g n β A ↦ (c.toPresented A).graphCoordInCharts α (σ α) R y₀)
  have hA₀ : A ≠ ∅ := Finset.ne_empty_of_mem α.property
  -- An open set `U ∋ w₀` on which the graph coordinates near `c₀` are holomorphic and converge.
  -- It is read at the presented maps of the points, which depend continuously on them.
  have hP := (thickened.continuous_toPresented hA₀).tendsto c₀
  obtain ⟨U, hUo, hw₀U, hev, hconv⟩ :=
    PresentedMap.exists_isOpen_eventually_forall_graphCoordInCharts hσ hR hw hγ hb hu
  have h0 := hev.self_of_nhds
  replace hev := hP.eventually hev
  replace hconv := fun K hKU hK ↦ (hconv K hKU hK).comp_tendsto hP
  -- A closed disc `Kc` around `w₀` in `U`, and a compact set `K` of values on which the skew
  -- structure at the parameter of `c₀` is read in charts, containing those of `G c₀` on `Kc` in
  -- its interior and eventually those of every `G (c k)`.
  obtain ⟨r, hr0, hrU, hconvK, hG0, K, hKcpt, hKS, hK0K, hKev⟩ :=
    thickened.exists_closedBall_isCompact_eventually_mapsTo hUo hw₀U
      (fun w hw ↦ ⟨(h0 w hw).1.1.continuousAt, (h0 w hw).2⟩) hconv hc
  set Kc := Metric.closedBall w₀ r
  -- The cut-off fields along the parameters of the `c k`.
  have hqc : Tendsto (fun k ↦ ((c k).toPresented A).chartParameter b₀) atTop
      (𝓝 ((c₀.toPresented A).chartParameter b₀)) := by
    refine ((PresentedMap.continuousOn_chartParameter b₀).continuousAt ?_).tendsto.comp
      (hP.comp hc)
    exact Filter.eventually_all.2 fun γ ↦
      (PresentedMap.continuous_b γ).continuousAt.eventually_mem
        ((isOpen_extChartAt_source _).mem_nhds (hb γ))
  obtain ⟨W, -, hKW, J₀, J, hJ₀, hJi, hJ₀W, hJ₀2, hJiW, -, hJt⟩ :=
    exists_contDiff_cutoff_skewStructureInCharts hσ hJ hKcpt hKS hqc ℂ
  -- The isothermal charts along the points of the base of the `c k`.
  obtain ⟨-, -, hw₀V, hVs, e, es, rfl, he1, heinv, heiso, hes, hesC, hesD, T, hTo, heT, hTe,
      he1s, hesT, hesS, hesSD⟩ :=
    α.val.chart.family.exists_isothermal_charts_verticalStructureInChart_tendstoUniformlyOn
      (hσ α) hw (Metric.ball_mem_nhds w₀ hr0)
      ((thickened.continuous_b_toPresented α).continuousAt.tendsto.comp hc)
  have hVK : e.source ⊆ Kc := hVs.trans Metric.ball_subset_closedBall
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
  have hsrc₀ : MapsTo e.symm T Kc := fun w hw ↦ hVK (e.map_target (hTe hw))
  have hmaps (k : ℕ) : ∀ w ∈ T, G (c (k + N)) ((es (k + N)).symm w) ∈ K := fun _ hw ↦
    hcK k (hsrc k hw)
  have hmaps₀ : ∀ w ∈ T, G c₀ (e.symm w) ∈ W := fun _ hw ↦
    hKW (interior_subset (hK0K (hsrc₀ hw)))
  refine ⟨N, e, fun k ↦ es (k + N), hw₀V, he1, heiso, fun k ↦ ⟨hsk k, h1k k, hisok k⟩,
    hesC.comp_tendsto hshift, hesD.comp_tendsto hshift, ⟨T, hTo⟩, heT, hTe, hTk, he1s, h1sk,
    hesS.comp_tendsto hshift, hesSD.comp_tendsto hshift, J₀, fun k ↦ J (k + N),
    hJ₀.comp contDiff_snd, fun k ↦ (hJi (k + N)).comp contDiff_snd,
    fun ℓ ↦ (hJt ℓ).comp_tendsto hshift,
    thickened.isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm (fun w hw ↦ (h0 w hw).1) he1
      heinv heiso hTe (fun _ hw ↦ hrU (hsrc₀ hw)) (fun w hw ↦ hJ₀W (hmaps₀ w hw))
      (fun w hw ↦ hJ₀2 _ (hmaps₀ w hw)),
    fun z hz ↦ hJ₀2 _ (hmaps₀ z hz),
    fun k ↦ thickened.isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm
      (fun w hw ↦ ⟨(hcU k w hw).1, (hcU k w hw).2.1⟩) (hsk k ▸ h1k k) (hsk k ▸ hik k)
      (hsk k ▸ hisok k) (hTk k) (fun _ hw ↦ hrU (hsrc k hw))
      (fun w hw ↦ hJk k (hKW (hmaps k w hw))) (fun w hw ↦ hJk2 k _ (hKW (hmaps k w hw))),
    fun k z hz ↦ hJk2 k _ (hKW (hmaps k z hz)), ⟨K, hKcpt, fun k w hw ↦ hmaps k w hw⟩, ?_⟩
  -- Uniform convergence on `T`.
  exact TendstoUniformlyOn.comp_tendstoUniformlyOn (G := fun k ↦ G (c (k + N))) (g := G c₀)
    (F := fun k ↦ (es (k + N)).symm) (f := e.symm) (hconvK.comp_tendsto hshift)
    ((isCompact_closedBall w₀ r).uniformContinuousOn_of_continuous hG0) (hesS.comp_tendsto hshift)
    (Filter.Eventually.of_forall hsrc) hsrc₀

/-- **The graph coordinates in charts converge in `C¹` along a sequence.** Under the hypotheses of
`thickened.exists_isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm`, with
`c k → c₀` and `G c = (c.toPresented A).graphCoordInCharts α (σ α) R y₀`, there is an open set
`U ∋ w₀` on which `G c₀` is `C¹` and on which the `G (c k)` converge to `G c₀` uniformly, and
their derivatives converge uniformly to that of `G c₀`. -/
theorem thickened.exists_isOpen_tendstoUniformlyOn_fderiv_graphCoordInCharts
    [FiniteDimensional ℝ F] [I.Boundaryless]
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {c₀ : thickened Jfam g n β A} {w₀ : ℂ}
    (hw : ((c₀.toPresented A).b α, w₀) ∈ (σ α).source)
    (hγ : ∀ γ, γ ≠ α → ((c₀.toPresented A).graphCoord α (σ α) w₀).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target)
    (hb : ∀ γ, (c₀.toPresented A).b γ ∈
      (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : ((c₀.toPresented A).graphCoord α (σ α) w₀).1 ∈ (extChartAt I y₀).source)
    {c : ℕ → thickened Jfam g n β A} (hc : Tendsto c atTop (𝓝 c₀)) :
    ∃ U : Set ℂ, IsOpen U ∧ w₀ ∈ U ∧
      ContDiffOn ℝ 1 ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀) U ∧
      TendstoUniformlyOn (fun k ↦ ((c k).toPresented A).graphCoordInCharts α (σ α) R y₀)
        ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀) atTop U ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (((c k).toPresented A).graphCoordInCharts α (σ α) R y₀))
        (fderiv ℝ ((c₀.toPresented A).graphCoordInCharts α (σ α) R y₀)) atTop U := by
  set G := (fun c : thickened Jfam g n β A ↦ (c.toPresented A).graphCoordInCharts α (σ α) R y₀)
  obtain ⟨N, ε₀, ε, hw₀, hε₀1, -, hεk, hεC, hεD, T, hT₀, -, -, -, -, -, -, J₀, J, -, hJk, hJt,
      -, -, hsol, hsol2, -, huC⟩ :=
    thickened.exists_isWeakCauchyRiemannOn_graphCoordInCharts_comp_symm hJ hσ hR hw hγ hb hu hc
  -- The maps read in the isothermal charts converge in `C¹` on `T`.
  obtain ⟨hu1, hu₀1, hDconv⟩ :=
    tendstoLocallyUniformlyOn_fderiv_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn
      (p := 3) (J := fun k _ ↦ J k) (J₀ := fun _ ↦ J₀) (by norm_num)
      (fun k ↦ (hJk k).of_le (by exact_mod_cast le_top)) (fun i _ ↦ hJt i)
      (fun k ↦ (MeasureTheory.ae_restrict_iff' T.isOpen.measurableSet).2 (.of_forall (hsol2 k)))
      (fun k ↦ hsol k 3) huC.tendstoLocallyUniformlyOn
  -- A closed disc `Q` around `w₀` that `ε₀` maps into `T`, and a compact `L ⊆ T` into which the
  -- `ε k` map it for large `k`.
  obtain ⟨r, hr0, hrS⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((ε₀.isOpen_inter_preimage T.isOpen).mem_nhds ⟨hw₀, hT₀⟩)
  set Q := Metric.closedBall w₀ r
  have hQ : IsCompact Q := isCompact_closedBall w₀ r
  have hQs : Q ⊆ ε₀.source := fun x hx ↦ (hrS hx).1
  have hε₀c : ContinuousOn ε₀ Q := ε₀.continuousOn.mono hQs
  have hQ₀ : IsCompact (ε₀ '' Q) := hQ.image_of_continuousOn hε₀c
  obtain ⟨L, hL, hQL, hLT⟩ := exists_compact_between hQ₀ T.isOpen
    (image_subset_iff.2 fun x hx ↦ (hrS hx).2)
  have hεQ := hεC.mono hQs
  have hεL : ∀ᶠ k in atTop, MapsTo (ε k) Q L :=
    hεQ.eventually_mapsTo (mapsTo_image _ _) hQ₀ (subset_interior_iff_mem_nhdsSet.1 hQL)
  have hε₀L : MapsTo ε₀ Q L := fun x hx ↦ interior_subset (hQL (mem_image_of_mem _ hx))
  have hdiff (e : OpenPartialHomeomorph ℂ ℂ) (he : ContDiffOn ℝ 1 e ε₀.source) {x : ℂ}
      (hx : x ∈ Q) : DifferentiableAt ℝ e x :=
    ((he.contDiffAt (ε₀.open_source.mem_nhds (hQs hx))).differentiableAt one_ne_zero)
  have hdiffT {f : ℂ → (A → ℂ) × F} (hf : ContDiffOn ℝ 1 f T) {y : ℂ} (hy : y ∈ L) :
      DifferentiableAt ℝ f y :=
    (hf.contDiffAt (T.isOpen.mem_nhds (hLT hy))).differentiableAt one_ne_zero
  -- Near a point of `Q`, the graph coordinates are the maps in the charts after the chart.
  have heq (c' : thickened Jfam g n β A) (e : OpenPartialHomeomorph ℂ ℂ)
      (hes : e.source = ε₀.source) {x : ℂ} (hx : x ∈ Q) : G c' =ᶠ[𝓝 x] (G c' ∘ e.symm) ∘ e :=
    Filter.eventually_of_mem (e.open_source.mem_nhds (hes ▸ hQs hx)) fun y hy ↦ by
      simp [e.left_inv hy]
  have hval (c' : thickened Jfam g n β A) (e : OpenPartialHomeomorph ℂ ℂ)
      (hes : e.source = ε₀.source) {x : ℂ} (hx : x ∈ Q) : G c' x = (G c' ∘ e.symm) (e x) :=
    (heq c' e hes hx).eq_of_nhds
  have hu₀d : ContinuousOn (fderiv ℝ (G c₀ ∘ ε₀.symm)) T :=
    hu₀1.continuousOn_fderiv_of_isOpen T.isOpen le_rfl
  -- Uniform convergence on `Q` of the maps, and of their derivatives.
  have hC0 : TendstoUniformlyOn (fun k ↦ G (c (k + N))) (G c₀) atTop Q := by
    refine (TendstoUniformlyOn.comp_tendstoUniformlyOn (huC.mono hLT)
      (hL.uniformContinuousOn_of_continuous (hu₀1.continuousOn.mono hLT)) hεQ hεL hε₀L).congr
      (.of_forall fun k x hx ↦ (hval _ _ (hεk k).1 hx).symm) |>.congr_right
      fun x hx ↦ (hval _ _ rfl hx).symm
  have hC1 :
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (G (c (k + N)))) (fderiv ℝ (G c₀)) atTop Q := by
    refine (TendstoUniformlyOn.fderiv_comp_of_tendstoUniformlyOn
      (u := fun k ↦ G (c (k + N)) ∘ (ε k).symm) (ε := fun k ↦ ε k) hL hQ
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact T.isOpen).1 hDconv L hLT hL)
      (hu₀d.mono hLT) (.of_forall fun k _ hy ↦ hdiffT (hu1 k) hy) (fun _ hy ↦ hdiffT hu₀1 hy)
      hεQ (hεD.mono hQs) ((hε₀1.continuousOn_fderiv_of_isOpen ε₀.open_source le_rfl).mono hQs)
      (.of_forall fun k _ hx ↦ hdiff _ (hεk k).2.1 hx) (fun _ hx ↦ hdiff _ hε₀1 hx) hεL
      hε₀L).congr (.of_forall fun k x hx ↦ (heq _ _ (hεk k).1 hx).fderiv_eq.symm) |>.congr_right
      fun x hx ↦ (heq _ _ rfl hx).fderiv_eq.symm
  refine ⟨Metric.ball w₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr0, ?_, ?_, ?_⟩
  · refine (hu₀1.comp (hε₀1.mono hQs) fun x hx ↦ hLT (hε₀L hx)).congr
      (fun x hx ↦ hval _ _ rfl hx)
      |>.mono Metric.ball_subset_closedBall
  · rw [← map_add_atTop_eq_nat N]
    exact tendstoUniformlyOn_map_iff.2 (hC0.mono Metric.ball_subset_closedBall)
  · rw [← map_add_atTop_eq_nat N]
    exact tendstoUniformlyOn_map_iff.2 (hC1.mono Metric.ball_subset_closedBall)

/-- **The derivatives of the graph coordinates in charts are jointly continuous.** Under the
hypotheses of `thickened.exists_isOpen_tendstoUniformlyOn_fderiv_graphCoordInCharts`, without the
sequence, and when `M` is pseudo-metrizable,
the map `(c, w) ↦ fderiv ℝ ((c.toPresented A).graphCoordInCharts α (σ α) R y₀) w`
is continuous at `(c₀, w₀)`. -/
theorem thickened.continuousAt_fderiv_graphCoordInCharts
    [FiniteDimensional ℝ F] [I.Boundaryless] [TopologicalSpace.PseudoMetrizableSpace M]
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {c₀ : thickened Jfam g n β A} {w₀ : ℂ}
    (hw : ((c₀.toPresented A).b α, w₀) ∈ (σ α).source)
    (hγ : ∀ γ, γ ≠ α → ((c₀.toPresented A).graphCoord α (σ α) w₀).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target)
    (hb : ∀ γ, (c₀.toPresented A).b γ ∈
      (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : ((c₀.toPresented A).graphCoord α (σ α) w₀).1 ∈ (extChartAt I y₀).source) :
    ContinuousAt (fun q : thickened Jfam g n β A × ℂ ↦
      fderiv ℝ ((q.1.toPresented A).graphCoordInCharts α (σ α) R y₀) q.2) (c₀, w₀) := by
  -- The thickened space is first countable, so it is enough to check sequences. The parameter
  -- manifold is first countable, as a charted space over the model `IP`.
  have : FirstCountableTopology HP := IP.isClosedEmbedding.isInducing.firstCountableTopology
  have := ChartedSpace.firstCountableTopology (H := HP) (X := P)
  have := firstCountableTopology_thickened (Jfam := Jfam) (g := g) (n := n) (β := β)
    (Finset.ne_empty_of_mem α.property)
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro x hx
  obtain ⟨U, hU, hwU, hC1, -, hD⟩ :=
    thickened.exists_isOpen_tendstoUniformlyOn_fderiv_graphCoordInCharts hJ hσ hR hw hγ hb hu
      ((continuous_fst.tendsto _).comp hx)
  have hx₂ : Tendsto (fun k ↦ (x k).2) atTop (𝓝[U] w₀) := by
    have h := (continuous_snd.tendsto _).comp hx
    exact tendsto_nhdsWithin_iff.2 ⟨h, h.eventually_mem (hU.mem_nhds hwU)⟩
  exact hD.tendsto_comp ((hC1.continuousOn_fderiv_of_isOpen hU le_rfl).continuousWithinAt hwU) hx₂

end StableMap

end SymplecticGeometry

end
