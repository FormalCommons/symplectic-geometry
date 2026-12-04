/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import TauCeti.Analysis.Normed.Module.TotallyReal
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Complex.TotallyReal.Stability
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.TotallyReal.Finrank
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Stability of totally real maps

Let `M` be a complex manifold, seen as a real manifold whose complex structure is Tau Ceti's
`ofComplexManifold E M`. This file shows that maximal total reality of the tangent images of a
real `C¹` map `φ : F → M`, from a finite-dimensional real space `F` of half the real dimension of
`M`, survives `C¹`-small changes of `φ` on compact sets. It also shows that, for a fixed map into a
real manifold with a continuous almost complex structure, maximal total reality of the tangent
images is an open condition on the point, where the map is `C¹` with injective differential.

Closeness is measured in finitely many holomorphic charts `e k ∈ atlas E M`, given in advance,
on compact sets `C k` that `φ` maps into the sources of the charts: this describes a basic
neighbourhood of `φ` for the compact-open `C¹` topology. Only the derivatives matter, so only
their closeness is assumed.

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
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (f x) := mdifferentiableAt_atlas he hx
  have hC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (f x) := mdifferentiableAt_atlas he hx
  obtain ⟨D, hD⟩ :=
    isInvertible_mfderiv_chart (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) he) hx
  have key (v : F) : fderiv ℝ (e ∘ f) x v = D (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x v) := by
    rw [fderiv_comp_apply_eq_mfderiv hR hf, ← hD, ContinuousLinearEquiv.coe_coe]
  refine (D.toLinearEquiv.isMaximalTotallyReal_map_iff
    (K := (Complex.I • ContinuousLinearMap.id ℝ E).toLinearMap)
    (LinearMap.ext fun v ↦ ?_)).symm.trans ?_
  · have h := hC.mfderiv_ofComplexManifold_apply v
    simp only [almostComplexStructureAt_toLinearMap,
      toEndomorphism_ofComplexManifold, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ← hD] at h ⊢
    -- The tangent spaces of `M` and of `E` are `E`, by definition, and `D` acts on them as on `E`.
    exact h.symm
  · have hr : LinearMap.range (fderiv ℝ (e ∘ f) x).toLinearMap =
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap).map
          D.toLinearEquiv.toLinearMap := by
      -- Membership in a range and in an image, unfolded: the two sides live in `E`, which is the
      -- tangent space at `e (f x)` by definition, so `simp` sees no common form for them.
      ext w
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨_, ⟨y, rfl⟩, (key y).symm.trans hy⟩,
        fun ⟨_, ⟨y, hy⟩, hw⟩ ↦ ⟨y, (key y).trans (hy ▸ hw)⟩⟩
    rw [hr]
    -- `hr` identifies the two submodules of `E` up to the definition of the tangent space.
    exact Iff.rfl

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
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (f x) := mdifferentiableAt_atlas he hx
  have hC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (f x) := mdifferentiableAt_atlas he hx
  obtain ⟨D, hD⟩ :=
    isInvertible_mfderiv_chart (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) he) hx
  have key (v : F) : fderiv ℝ (e ∘ f) x v = D (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x v) := by
    rw [fderiv_comp_apply_eq_mfderiv hR hf, ← hD, ContinuousLinearEquiv.coe_coe]
  have hr : LinearMap.range (fderiv ℝ (e ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap).map
        D.toLinearEquiv.toLinearMap := by
    -- As in the maximal case above: the two sides live in `E`, which is the tangent space at
    -- `e (f x)` by definition, so `simp` sees no common form for them.
    ext w
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨_, ⟨y, rfl⟩, (key y).symm.trans hy⟩,
      fun ⟨_, ⟨y, hy⟩, hw⟩ ↦ ⟨y, (key y).trans (hy ▸ hw)⟩⟩
  rw [hr]
  refine hL.map D.injective (LinearMap.ext fun v ↦ ?_)
  have h := hC.mfderiv_ofComplexManifold_apply v
  simp only [toEndomorphism_ofComplexManifold, ← hD] at h ⊢
  -- The tangent spaces of `M` and of `E` are `E`, by definition, and `D` acts on them as on `E`.
  exact h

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
  have hJc : Function.Injective (Complex.I • ContinuousLinearMap.id ℝ E) := fun v w h ↦ by
    simpa [Complex.I_ne_zero] using h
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
those of every map `ψ` that is differentiable at the points of each `C k`, maps `C k` into the
source of `e k`, and has `‖fderiv ℝ (e k ∘ ψ) x - fderiv ℝ (e k ∘ φ) x‖ < ε` for `x ∈ C k`. -/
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
      (∀ k, MapsTo ψ (C k) (e k).source) →
      (∀ k, ∀ x ∈ C k, ‖fderiv ℝ (e k ∘ ψ) x - fderiv ℝ (e k ∘ φ) x‖ < ε) →
      ∀ k, ∀ x ∈ C k,
        IsMaximalTotallyReal ((ofComplexManifold E M).almostComplexStructureAt (ψ x)).toLinearMap
          (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ x).toLinearMap) := by
  set Jc : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  have hJc : Function.Injective Jc := fun v w h ↦ by
    simpa [Jc, Complex.I_ne_zero] using h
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
  · exact ⟨1, one_pos, fun _ _ _ _ k ↦ isEmptyElim k⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min ε
  refine ⟨ε k₀, hε k₀, fun ψ hψ hψe hψφ k x hx ↦ ?_⟩
  exact (MDifferentiableAt.isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp (he k)
    (hψe k hx) (hψ k x hx)).2 (hrad k x hx _ ((hψφ k x hx).trans_le (hk₀ k)))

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

end TauCeti.ContMDiffAlmostComplexStructure
