/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.Pi
public import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
public import SymplecticGeometry.Geometry.Manifold.C1CloseInCharts
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import SymplecticGeometry.Geometry.Manifold.Complex.TangentCoordinates
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.LinearAlgebra.TotallyReal.Complex
import SymplecticGeometry.Topology.VectorBundle.TotallyReal
import TauCeti.Geometry.Manifold.Complex.TotallyReal.Stability
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Stability of totally real maps

Let `M` be a complex manifold, seen as a real manifold whose complex structure is Tau Ceti's
`ofComplexManifold E M`. This file shows that maximal total reality of the tangent images of a
real `C¹` map `φ : F → M`, from a finite-dimensional real space `F` of half the real dimension of
`M`, survives `C¹`-small changes of `φ` on compact sets. It also shows that, for a fixed map into a
real manifold with a continuous almost complex structure, maximal total reality of the tangent
images is an open condition on the point, where the map is `C¹` with injective differential, and
so is total reality that need not be maximal.

Closeness is measured in finitely many holomorphic charts `e k ∈ atlas E M`, given in advance,
on compact sets `C k` that `φ` maps into the sources of the charts: this describes a basic
neighbourhood of `φ` for the compact-open `C¹` topology, and is
`SymplecticGeometry.C1CloseInCharts`. Of it, only the closeness of the derivatives is used.

## Main results

* `MDifferentiableAt.isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp`: in a
  holomorphic chart `e`, the tangent image of a map `f` is maximal totally real exactly when the
  range of the derivative of `e ∘ f` is maximal totally real for multiplication by `i`. The real
  derivative of a holomorphic chart is a real linear isomorphism that commutes with `i`.
* `MDifferentiableAt.isTotallyReal_range_fderiv_chart_comp`: the same transport through the chart
  for total reality that need not be maximal, in one direction.
* `MDifferentiableAt.isInvertible_complexExtension_fderiv_chart_comp`: for `φ : ℝⁿ → M`, `n`
  the complex dimension of `M`, with maximal totally real tangent image at `x₀`, read in a
  holomorphic chart followed by a complex-linear `L : E ≃ ℂⁿ`, the complex-linear extension of
  the derivative at `x₀` is invertible. By the transport through the chart above, the range of
  the derivative is maximal totally real for `i`, so the derivative is injective
  (`TauCeti.IsMaximalTotallyReal.injective_of_two_mul_finrank_eq`), and `L` keeps the range
  totally real (`TauCeti.IsTotallyReal.map`).
* `ContMDiffOn.exists_pos_isMaximalTotallyReal_of_near`: the stability theorem. On each `C k`
  it applies Tau Ceti's linear `TauCeti.exists_pos_isMaximalTotallyReal_range_of_continuousOn` to
  the continuous family `fderiv ℝ (e k ∘ φ)` and multiplication by `i`, and takes the least of the
  finitely many radii. Tau Ceti's `TauCeti.exists_pos_forall_isMaximalTotallyReal_of_isCompact`
  is the counterpart in which the almost complex structure moves and the map is fixed.
* `TauCeti.ContMDiffAlmostComplexStructure.eventually_isMaximalTotallyReal_range_mfderiv`: for a
  fixed map `f` and almost complex structure `J`, the tangent image of `f` is maximal totally
  real for `J` near each point where it is and where `f` is `C¹` with injective differential.
  It applies Tau Ceti's `TauCeti.exists_pos_eventually_isMaximalTotallyReal_range_mfderiv` to
  `J (f x₀)`, with the continuity of `J` along `f` read in the chart at `f x₀`, as in the proof
  of Tau Ceti's `TauCeti.eventually_forall_isMaximalTotallyReal_of_isCompact`.
* `TauCeti.ContMDiffAlmostComplexStructure.eventually_nhdsSet_isMaximalTotallyReal_range_mfderiv`:
  the same on a neighbourhood of any set of such points.
* In the same namespace,
  `eventually_isMaximalTotallyReal_range_mfderiv_of_two_mul_finrank_eq` and its form near a set:
  the same two statements without the injectivity hypothesis, when the model space of `M` has
  twice the dimension of that of the source. Injectivity of the differential then follows from
  maximal total reality.
* `TauCeti.ContMDiffAlmostComplexStructure.eventually_isTotallyReal_range_mfderiv` and
  `TauCeti.ContMDiffAlmostComplexStructure.eventually_nhdsSet_isTotallyReal_range_mfderiv`: the
  same two statements for total reality that need not be maximal. The proof follows Tau Ceti's
  `TauCeti.exists_pos_eventually_isMaximalTotallyReal_range_mfderiv`, with injectivity of the
  doubled frame (`ContinuousLinearMap.isOpen_injective`) in place of its ε-stability. Read in
  the charts at `x₀` and `f x₀`, the doubled frame `(u, v) ↦ D u + J (D v)` of the differential
  `D` is injective at `x₀` (`TauCeti.IsTotallyReal.injective_coprod`), hence near `x₀`, since
  injective maps from a finite-dimensional space form an open set. Its injectivity gives total
  reality back (`TauCeti.isTotallyReal_range_of_injective_coprod`), and
  `TauCeti.isTotallyReal_inCoordinates_iff` takes it out of the charts.
* In the same namespace, `exists_isOpen_isMaximalTotallyReal_range_mfderiv_comp_piOfRealCLM`:
  for a map `f` from `ℂ^ι` whose differential is bijective and carries `i` to `J` at the real
  points of a set `K`, the restriction of `f` to the real points `ℝ^ι` is maximal totally real on
  an open neighbourhood of `K`, by `TauCeti.isMaximalTotallyReal_range_comp_piOfRealCLM`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 5.
-/

public section

open Set Module Filter Function Topology TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- In a holomorphic chart `e` of a complex manifold `M` whose source contains `f x`, the tangent
image at `x` of a real map `f`, differentiable at `x`, is maximal totally real for the complex
structure of `M` exactly when the range of the derivative at `x` of `e ∘ f` is maximal totally
real for multiplication by `i` on `E`. -/
theorem MDifferentiableAt.isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {f : F → M} {x : F}
    (hx : f x ∈ e.source) (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) f x) :
    IsMaximalTotallyReal ((ofComplexManifold E M).almostComplexStructureAt (f x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap) ↔
      IsMaximalTotallyReal (Complex.I • ContinuousLinearMap.id ℝ E).toLinearMap
        (LinearMap.range (fderiv ℝ (e ∘ f) x).toLinearMap) := by
  obtain ⟨D, hD⟩ :=
    isInvertible_mfderiv_chart (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) he) hx
  have hDJ := congrArg ContinuousLinearMap.toLinearMap
    (SymplecticGeometry.mfderiv_chart_comp_toEndomorphism_ofComplexManifold
      (IsManifold.subset_maximalAtlas he) hx)
  rw [← hD] at hDJ
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (f x) := mdifferentiableAt_atlas he hx
  rw [hR.range_fderiv_comp_eq_map hf, ← hD, almostComplexStructureAt_toLinearMap]
  exact (D.toLinearEquiv.isMaximalTotallyReal_map_iff hDJ.symm).symm

/-- In a holomorphic chart `e` of a complex manifold `M` whose source contains `f x`, if the
tangent image at `x` of a real map `f`, differentiable at `x`, is totally real for the complex
structure of `M`, then the range of the derivative at `x` of `e ∘ f` is totally real for
multiplication by `i` on `E`. -/
theorem MDifferentiableAt.isTotallyReal_range_fderiv_chart_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {f : F → M} {x : F}
    (hx : f x ∈ e.source) (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) f x)
    (hL : IsTotallyReal ((ofComplexManifold E M).toEndomorphism (f x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap)) :
    IsTotallyReal (Complex.I • ContinuousLinearMap.id ℝ E).toLinearMap
      (LinearMap.range (fderiv ℝ (e ∘ f) x).toLinearMap) := by
  obtain ⟨D, hD⟩ :=
    isInvertible_mfderiv_chart (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) he) hx
  have hDJ := congrArg ContinuousLinearMap.toLinearMap
    (SymplecticGeometry.mfderiv_chart_comp_toEndomorphism_ofComplexManifold
      (IsManifold.subset_maximalAtlas he) hx)
  rw [← hD] at hDJ
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (f x) := mdifferentiableAt_atlas he hx
  rw [hR.range_fderiv_comp_eq_map hf, ← hD]
  exact hL.map D.injective hDJ

/-- Let `φ : ℝⁿ → M` be differentiable at `x₀`, with `n` the complex dimension of `M`, and read
it in a holomorphic chart `e` at `φ x₀`, followed by a complex-linear isomorphism
`L : E ≃ ℂⁿ`, and in the Euclidean coordinates of `ℝⁿ`. If the tangent image of `φ` at `x₀` is
maximal totally real, the complex-linear extension of the derivative of this reading at `x₀` is
invertible. -/
theorem MDifferentiableAt.isInvertible_complexExtension_fderiv_chart_comp {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = finrank ℂ E) {φ : (ι → ℝ) → M} {x₀ : ι → ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀) {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) (hpe : φ x₀ ∈ e.source)
    (htr : IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap))
    (L : E ≃L[ℂ] EuclideanSpace ℂ ι) :
    (ContinuousLinearMap.complexExtension ι _
      (fderiv ℝ (fun x ↦ L (e (φ (EuclideanSpace.equiv ι ℝ x))))
        ((EuclideanSpace.equiv ι ℝ).symm x₀))).IsInvertible := by
  set q := EuclideanSpace.equiv ι ℝ
  set D := fderiv ℝ (e ∘ φ) x₀
  have hdD : DifferentiableAt ℝ (e ∘ φ) x₀ :=
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas he hpe).comp x₀ hφ)
  have hdψ : fderiv ℝ (fun x ↦ L (e (φ (q x)))) (q.symm x₀) =
      ((L : E →L[ℂ] EuclideanSpace ℂ ι).restrictScalars ℝ).comp (D.comp (q : _ →L[ℝ] _)) := by
    have h1 : HasFDerivAt (e ∘ φ) D (q (q.symm x₀)) :=
      (q.apply_symm_apply x₀).symm ▸ hdD.hasFDerivAt
    exact (((L : E →L[ℂ] EuclideanSpace ℂ ι).restrictScalars ℝ).hasFDerivAt.comp _
      (h1.comp _ q.hasFDerivAt)).fderiv
  have hD : IsMaximalTotallyReal (Complex.I • ContinuousLinearMap.id ℝ E).toLinearMap
      (LinearMap.range D.toLinearMap) :=
    (hφ.isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp he hpe).1 htr
  have hJc : Function.Injective (Complex.I • ContinuousLinearMap.id ℝ E) := by
    simpa [Pi.smul_def] using smul_right_injective E Complex.I_ne_zero
  have hDinj : Function.Injective D :=
    IsMaximalTotallyReal.injective_of_two_mul_finrank_eq hD (hJc.comp Subtype.val_injective)
      (by rw [finrank_fintype_fun_eq_card, hcard, finrank_real_of_complex, mul_comm])
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2
    (ContinuousLinearMap.complexExtension_injective ?_ ?_)
  · rw [hdψ]
    exact L.injective.comp (hDinj.comp q.injective)
  -- The image of the derivative is the image under `L` of that of `D`, which is totally real.
  have hr : LinearMap.range (fderiv ℝ (fun x ↦ L (e (φ (q x)))) (q.symm x₀)).toLinearMap =
      (LinearMap.range D.toLinearMap).map
        ((L : E →L[ℂ] EuclideanSpace ℂ ι).restrictScalars ℝ).toLinearMap := by
    rw [hdψ, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp]
    exact congrArg _ (LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 q.surjective))
  rw [hr]
  refine hD.isTotallyReal.map L.injective ?_
  ext v
  simp

/-- **Total reality is stable under `C¹`-small changes of the map.** Let `F` be a
finite-dimensional real space whose dimension is the complex dimension of `M`, and let
`φ : F → M` be `C¹` on an open set `U`.
Let `e k`, for `k` in a finite type `κ`, be holomorphic charts of `M`, and `C k ⊆ U` compact
sets that `φ` maps into the sources of `e k`. If the tangent images of `φ` at the points of each
`C k` are maximal totally real for the complex structure of `M`, there is `ε > 0` such that so are
those of every map `ψ` that is differentiable at the points of each `C k` and `C¹`-close to `φ`
within `ε` along `(e, C)` (`SymplecticGeometry.C1CloseInCharts`). Only the closeness of the
derivatives, and that `ψ` maps each `C k` into the source of `e k`, are used. -/
theorem ContMDiffOn.exists_pos_isMaximalTotallyReal_of_near {F κ : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite κ] (hF : finrank ℝ F = finrank ℂ E)
    {e : κ → OpenPartialHomeomorph M E} (he : ∀ k, e k ∈ atlas E M)
    {C : κ → Set F} (hC : ∀ k, IsCompact (C k)) {U : Set F} (hU : IsOpen U)
    (hCU : ∀ k, C k ⊆ U) {φ : F → M} (hφ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ U)
    (hφe : ∀ k, MapsTo φ (C k) (e k).source)
    (hφC : ∀ k, ∀ x ∈ C k,
      IsMaximalTotallyReal ((ofComplexManifold E M).almostComplexStructureAt (φ x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ x).toLinearMap)) :
    ∃ ε > 0, ∀ ψ : F → M,
      (∀ k, ∀ x ∈ C k, MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ψ x) →
      SymplecticGeometry.C1CloseInCharts ℝ e C ε φ ψ →
      ∀ k, ∀ x ∈ C k,
        IsMaximalTotallyReal ((ofComplexManifold E M).almostComplexStructureAt (ψ x)).toLinearMap
          (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ x).toLinearMap) := by
  set Jc : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  have hJc : Function.Injective Jc := by
    simpa [Jc, Pi.smul_def] using smul_right_injective E Complex.I_ne_zero
  have hdim : 2 * finrank ℝ F = finrank ℝ E := by
    rw [hF, finrank_real_of_complex, mul_comm]
  -- One radius for each chart, from the linear stability theorem along `C k`.
  have hrad (k : κ) : ∃ ε > 0, ∀ x ∈ C k, ∀ B : F →L[ℝ] E,
      ‖B - fderiv ℝ (e k ∘ φ) x‖ < ε →
        IsMaximalTotallyReal Jc.toLinearMap (LinearMap.range B.toLinearMap) := by
    have hW : IsOpen (U ∩ φ ⁻¹' (e k).source) :=
      hφ.continuousOn.isOpen_inter_preimage hU (e k).open_source
    have hd : ContDiffOn ℝ 1 (e k ∘ φ) (U ∩ φ ⁻¹' (e k).source) :=
      contMDiffOn_iff_contDiffOn.1 <|
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (he k))).comp
          (hφ.mono inter_subset_left) fun _ hx ↦ hx.2
    have hcont : ContinuousOn (fun x ↦ fderiv ℝ (e k ∘ φ) x) (C k) :=
      (hd.continuousOn_fderiv_of_isOpen hW le_rfl).mono fun x hx ↦ ⟨hCU k hx, hφe k hx⟩
    have hL (x : F) (hx : x ∈ C k) :
        IsMaximalTotallyReal Jc.toLinearMap
          (LinearMap.range (fderiv ℝ (e k ∘ φ) x).toLinearMap) :=
      (MDifferentiableAt.isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp (he k)
        (hφe k hx) ((hφ.mdifferentiableOn one_ne_zero x (hCU k hx)).mdifferentiableAt
          (hU.mem_nhds (hCU k hx)))).1 (hφC k x hx)
    have hA (x : F) (hx : x ∈ C k) : Function.Injective (fderiv ℝ (e k ∘ φ) x) :=
      IsMaximalTotallyReal.injective_of_two_mul_finrank_eq (hL x hx)
        (hJc.comp Subtype.val_injective) hdim
    obtain ⟨ε, hε, h⟩ := exists_pos_isMaximalTotallyReal_range_of_continuousOn (hC k) hcont
      (continuousOn_const (c := Jc)) hA
      (fun x hx ↦ by simpa only [ContinuousLinearMap.coe_comp] using hJc.comp (hA x hx)) hL
    exact ⟨ε, hε, fun x hx B hB ↦ h x hx B Jc hB (by simpa using hε)⟩
  choose ε hε hrad using hrad
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun _ _ _ k ↦ isEmptyElim k⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min ε
  refine ⟨ε k₀, hε k₀, fun ψ hψ hψφ k x hx ↦ ?_⟩
  exact (MDifferentiableAt.isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp (he k)
    (hψφ.mapsTo k hx) (hψ k x hx)).2
    (hrad k x hx _ ((hψφ.norm_fderiv_sub_lt hx).trans_le (hk₀ k)))

namespace TauCeti.ContMDiffAlmostComplexStructure

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {n : ℕ∞}

/-- **Maximal total reality of tangent images is an open condition.** Let `J` be a continuous
almost complex structure on `M` and `f : N → M` a map from a finite-dimensional manifold that is
`C¹` at `x₀`, with injective differential at `x₀`. If the tangent image of `f` at `x₀` is
maximal totally real for `J (f x₀)`, then the tangent image of `f` at `x` is maximal totally real
for `J (f x)` for all `x` near `x₀`. -/
theorem eventually_isMaximalTotallyReal_range_mfderiv (J : ContMDiffAlmostComplexStructure I n M)
    {f : N → M} {x₀ : N} (hf : ContMDiffAt I' I 1 f x₀) (hinj : Injective (mfderiv I' I f x₀))
    (h : IsMaximalTotallyReal (J.almostComplexStructureAt (f x₀)).toLinearMap
      (LinearMap.range (mfderiv I' I f x₀).toLinearMap)) :
    ∀ᶠ x in 𝓝 x₀, IsMaximalTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap) := by
  simp only [almostComplexStructureAt_toLinearMap] at h ⊢
  obtain ⟨ε, hε, hloc⟩ := exists_pos_eventually_isMaximalTotallyReal_range_mfderiv hf
    ((J.injective (f x₀)).comp hinj) h
  -- `J` along `f`, read in the chart at `f x₀`, is continuous at `x₀`.
  have hc := ((continuousAt_hom_bundle (RingHom.id ℝ) _).1
    (J.toEndomorphism.contMDiff.continuous.continuousAt.comp (x := x₀) hf.continuousAt)).2
  filter_upwards [hloc, hc.eventually (Metric.ball_mem_nhds _ hε)] with x hx hJx
  simp only [Function.comp_apply, Manifold.inCoordinates_tangentSpace_self] at hJx
  exact hx _ hJx

/-- **Maximal total reality of tangent images holds near a set where it holds.** Let `J` be a
continuous almost complex structure on `M` and `f : N → M` a map from a finite-dimensional
manifold that is `C¹` at the points of a set `K`, with injective differentials there. If the
tangent images of `f` at the points of `K` are maximal totally real for `J`, then so are those at
all points of a neighbourhood of `K`. No compactness of `K` is needed. -/
theorem eventually_nhdsSet_isMaximalTotallyReal_range_mfderiv
    (J : ContMDiffAlmostComplexStructure I n M) {f : N → M} {K : Set N}
    (hf : ∀ x ∈ K, ContMDiffAt I' I 1 f x) (hinj : ∀ x ∈ K, Injective (mfderiv I' I f x))
    (h : ∀ x ∈ K, IsMaximalTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap)) :
    ∀ᶠ x in 𝓝ˢ K, IsMaximalTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap) :=
  eventually_nhdsSet_iff_forall.2 fun x hx ↦
    J.eventually_isMaximalTotallyReal_range_mfderiv (hf x hx) (hinj x hx) (h x hx)

/-- **Maximal total reality of tangent images is an open condition, in half the dimension.** Let
`J` be a continuous almost complex structure on `M` and `f : N → M` a map that is `C¹` at `x₀`,
where the model space of `M` has twice the dimension of that of `N`. If the tangent image of `f`
at `x₀` is maximal totally real for `J (f x₀)`, then the tangent image of `f` at `x` is maximal
totally real for `J (f x)` for all `x` near `x₀`. The differential at `x₀` is then injective,
by `TauCeti.IsMaximalTotallyReal.injective_of_two_mul_finrank_eq`. -/
theorem eventually_isMaximalTotallyReal_range_mfderiv_of_two_mul_finrank_eq
    (J : ContMDiffAlmostComplexStructure I n M) (hdim : 2 * finrank ℝ F = finrank ℝ E)
    {f : N → M} {x₀ : N} (hf : ContMDiffAt I' I 1 f x₀)
    (h : IsMaximalTotallyReal (J.almostComplexStructureAt (f x₀)).toLinearMap
      (LinearMap.range (mfderiv I' I f x₀).toLinearMap)) :
    ∀ᶠ x in 𝓝 x₀, IsMaximalTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap) := by
  refine J.eventually_isMaximalTotallyReal_range_mfderiv hf ?_ h
  by_cases hE : FiniteDimensional ℝ E
  · exact h.injective_of_two_mul_finrank_eq (AlmostComplexStructure.injective_domRestrict _ _)
      hdim
  -- Otherwise `finrank ℝ E = 0`, so `F` is trivial.
  rw [finrank_of_not_finite hE, mul_eq_zero, or_iff_right two_ne_zero,
    finrank_zero_iff] at hdim
  exact fun u v _ ↦ Subsingleton.elim (α := F) u v

/-- **Maximal total reality of tangent images holds near a set where it holds, in half the
dimension.** Let `J` be a continuous almost complex structure on `M` and `f : N → M` a map that
is `C¹` at the points of a set `K`, where the model space of `M` has twice the dimension of that
of `N`. If the tangent images of `f` at the points of `K` are maximal totally real for `J`, then
so are those at all points of a neighbourhood of `K`. -/
theorem eventually_nhdsSet_isMaximalTotallyReal_range_mfderiv_of_two_mul_finrank_eq
    (J : ContMDiffAlmostComplexStructure I n M) (hdim : 2 * finrank ℝ F = finrank ℝ E)
    {f : N → M} {K : Set N} (hf : ∀ x ∈ K, ContMDiffAt I' I 1 f x)
    (h : ∀ x ∈ K, IsMaximalTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap)) :
    ∀ᶠ x in 𝓝ˢ K, IsMaximalTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap) :=
  eventually_nhdsSet_iff_forall.2 fun x hx ↦
    J.eventually_isMaximalTotallyReal_range_mfderiv_of_two_mul_finrank_eq hdim (hf x hx) (h x hx)

/-- **Total reality of tangent images is an open condition.** Let `J` be a continuous almost
complex structure on `M` and `f : N → M` a map from a finite-dimensional manifold that is `C¹`
at `x₀`, with injective differential at `x₀`. If the tangent image of `f` at `x₀` is totally real
for `J (f x₀)`, then the tangent image of `f` at `x` is totally real for `J (f x)` for all `x`
near `x₀`. -/
theorem eventually_isTotallyReal_range_mfderiv (J : ContMDiffAlmostComplexStructure I n M)
    {f : N → M} {x₀ : N} (hf : ContMDiffAt I' I 1 f x₀) (hinj : Injective (mfderiv I' I f x₀))
    (h : IsTotallyReal (J.almostComplexStructureAt (f x₀)).toLinearMap
      (LinearMap.range (mfderiv I' I f x₀).toLinearMap)) :
    ∀ᶠ x in 𝓝 x₀, IsTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap) := by
  simp only [almostComplexStructureAt_toLinearMap] at h ⊢
  -- The differential of `f` and `J` along `f`, read in the charts at `x₀` and `f x₀`.
  let D : N → F →L[ℝ] E := inTangentCoordinates I' I id f (mfderiv I' I f) x₀
  let K : N → E →L[ℝ] E := fun x ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
    (TangentSpace I) (f x₀) (f x) (f x₀) (f x) (J.toEndomorphism (f x))
  have hD : ContinuousAt D x₀ := (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have hD₀ : D x₀ = mfderiv I' I f x₀ :=
    Manifold.inTangentCoordinates_eq_self_of_eq id f _ rfl rfl
  have hK : ContinuousAt K x₀ := ((continuousAt_hom_bundle (RingHom.id ℝ) _).1
    (J.toEndomorphism.contMDiff.continuous.continuousAt.comp (x := x₀) hf.continuousAt)).2
  have hK₀ : K x₀ = J.toEndomorphism (f x₀) := Manifold.inCoordinates_tangentSpace_self _ _ _
  -- The doubled frame `(u, v) ↦ D u + K (D v)` is injective at `x₀`, hence near `x₀`.
  let Φ : N → F × F →L[ℝ] E := fun x ↦ (D x).coprod ((K x).comp (D x))
  have hΦ : ContinuousAt Φ x₀ := by
    simp only [Φ, ← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (hD.clm_comp continuousAt_const).add ((hK.clm_comp hD).clm_comp continuousAt_const)
  -- `Φ x` is the doubled frame of `D x` and `K x`, as a function.
  have hΦc (x : N) : ⇑(Φ x) = (D x).toLinearMap.coprod ((K x).toLinearMap ∘ₗ (D x).toLinearMap) :=
    funext fun _ ↦ by simp [Φ]
  have hΦ₀ : Injective (Φ x₀) := by
    rw [hΦc, hD₀, hK₀]
    exact h.injective_coprod ((J.injective (f x₀)).comp hinj)
  filter_upwards [hΦ.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hΦ₀),
    chart_source_mem_nhds H' x₀, hf.continuousAt.preimage_mem_nhds (chart_source_mem_nhds H (f x₀))]
    with x hΦx hx hy
  -- `D x` is by definition the coordinate expression of `mfderiv I' I f x`, for which Mathlib
  -- states no unfolding lemma.
  exact (isTotallyReal_inCoordinates_iff (F₁ := F) (F₂ := E) hx hy (mfderiv I' I f x)
    (J.toEndomorphism (f x))).1
    (isTotallyReal_range_of_injective_coprod (hΦc x ▸ hΦx))

/-- **Total reality of tangent images holds near a set where it holds.** Let `J` be a continuous
almost complex structure on `M` and `f : N → M` a map from a finite-dimensional manifold that is
`C¹` at the points of a set `K`, with injective differentials there. If the tangent images of `f`
at the points of `K` are totally real for `J`, then so are those at all points of a
neighbourhood of `K`. -/
theorem eventually_nhdsSet_isTotallyReal_range_mfderiv
    (J : ContMDiffAlmostComplexStructure I n M) {f : N → M} {K : Set N}
    (hf : ∀ x ∈ K, ContMDiffAt I' I 1 f x) (hinj : ∀ x ∈ K, Injective (mfderiv I' I f x))
    (h : ∀ x ∈ K, IsTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap)) :
    ∀ᶠ x in 𝓝ˢ K, IsTotallyReal (J.almostComplexStructureAt (f x)).toLinearMap
      (LinearMap.range (mfderiv I' I f x).toLinearMap) :=
  eventually_nhdsSet_iff_forall.2 fun x hx ↦
    J.eventually_isTotallyReal_range_mfderiv (hf x hx) (hinj x hx) (h x hx)

/-- **Maximal total reality of the real points near a set.** Let `J` be a continuous almost
complex structure on `M`, `f : ℂ^ι → M` a map that is `C¹` on an open set `s`, and `K ⊆ ℝ^ι` a
set whose real points lie in `s`, at which the differential of `f` is bijective and carries
multiplication by `i` to `J`. Then on an open neighbourhood `U` of `K` the real points lie in `s`,
and the tangent images of the restriction of `f` to the real points are maximal totally real for
`J`. -/
theorem exists_isOpen_isMaximalTotallyReal_range_mfderiv_comp_piOfRealCLM
    (J : ContMDiffAlmostComplexStructure I n M) {ι : Type*} [Fintype ι] {f : (ι → ℂ) → M}
    {s : Set (ι → ℂ)} (hs : IsOpen s) (hf : ContMDiffOn 𝓘(ℝ, ι → ℂ) I 1 f s) {K : Set (ι → ℝ)}
    (hK : ∀ y ∈ K, Complex.piOfRealCLM ι y ∈ s)
    (hD : ∀ y ∈ K, Bijective (mfderiv 𝓘(ℝ, ι → ℂ) I f (Complex.piOfRealCLM ι y)))
    (hJ : ∀ y ∈ K, ∀ v : ι → ℂ,
      mfderiv 𝓘(ℝ, ι → ℂ) I f (Complex.piOfRealCLM ι y) (Complex.I • v) =
        J.almostComplexStructureAt (f (Complex.piOfRealCLM ι y))
          (mfderiv 𝓘(ℝ, ι → ℂ) I f (Complex.piOfRealCLM ι y) v)) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ K ⊆ U ∧ ∀ y ∈ U, Complex.piOfRealCLM ι y ∈ s ∧
      IsMaximalTotallyReal (J.almostComplexStructureAt (f (Complex.piOfRealCLM ι y))).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) I (f ∘ Complex.piOfRealCLM ι) y).toLinearMap) := by
  set re := Complex.piOfRealCLM ι
  have hfre (y : ι → ℝ) (hy : re y ∈ s) : ContMDiffAt 𝓘(ℝ, ι → ℂ) I 1 f (re y) :=
    hf.contMDiffAt (hs.mem_nhds hy)
  -- The differential of `f ∘ re` is that of `f` on the real vectors. Its codomain is a tangent
  -- space, so `ContinuousLinearMap.coe_comp` does not rewrite it; the uses below close by `exact`.
  have hdr (y : ι → ℝ) (hy : re y ∈ s) :
      mfderiv 𝓘(ℝ, ι → ℝ) I (f ∘ re) y = (mfderiv 𝓘(ℝ, ι → ℂ) I f (re y)).comp re :=
    mfderiv_comp_continuousLinearMap re ((hfre y hy).mdifferentiableAt one_ne_zero)
  have hinj (y : ι → ℝ) (hy : y ∈ K) : Injective (mfderiv 𝓘(ℝ, ι → ℝ) I (f ∘ re) y) := by
    rw [hdr y (hK y hy)]
    exact (hD y hy).injective.comp Complex.piOfRealCLM_injective
  have hmax (y : ι → ℝ) (hy : y ∈ K) :
      IsMaximalTotallyReal (J.almostComplexStructureAt (f (re y))).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) I (f ∘ re) y).toLinearMap) := by
    rw [hdr y (hK y hy)]
    exact isMaximalTotallyReal_range_comp_piOfRealCLM (hD y hy) (hJ y hy)
  obtain ⟨U, hUo, hKU, hU⟩ := mem_nhdsSet_iff_exists.1
    ((J.eventually_nhdsSet_isMaximalTotallyReal_range_mfderiv
      (fun y hy ↦ (hfre y (hK y hy)).comp _ re.contDiff.contMDiff.contMDiffAt) hinj hmax).and
    ((hs.preimage re.continuous).mem_nhdsSet.2 hK))
  exact ⟨U, hUo, hKU, fun y hy ↦ ⟨(hU hy).2, (hU hy).1⟩⟩

end TauCeti.ContMDiffAlmostComplexStructure
