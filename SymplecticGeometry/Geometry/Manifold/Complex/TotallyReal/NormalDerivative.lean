/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.Analysis.Calculus.ContDiff.NormalDerivative
import SymplecticGeometry.Geometry.Manifold.Complex.TangentCoordinates
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Stability
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Correcting the normal derivative of a function along a totally real disc

Let `M` be a complex manifold, seen as a real manifold with the complex structure
`J = ofComplexManifold E M`, and `ι : F → M` a smooth embedding of a real normed space, which
is then finite-dimensional. This file corrects the derivative of a smooth function `h : M → ℝ` in
the directions `J (dι u)` near one point of the disc. If the tangent image of `ι` at `x₀` is
totally real, there is a function `c`, smooth on an open neighbourhood `O` of `ι x₀`, which
vanishes at the points of the disc in `O` and whose derivative there agrees with that of `h` on
the vectors `J (dι u)`
(`Manifold.IsSmoothEmbedding.exists_contMDiffOn_eq_zero_and_mvfderiv_toEndomorphism_eq`). So
`h - c` keeps the values of `h` along the disc and its derivative vanishes on `J (range dι)`
there; cut-offs then glue these local corrections along a compact part of the disc.

In the holomorphic chart `φ` at `ι x₀`, `J` is multiplication by `i`
(`SymplecticGeometry.mvfderiv_ofComplexManifold_eq_fderiv_comp_symm`), and total reality carries
over to the range of `D(φ ∘ ι) x₀` (`MDifferentiableAt.isTotallyReal_range_fderiv_chart_comp`).
Since `dφ` and `dι` are injective, `TauCeti.IsTotallyReal.injective_coprod`
(`SymplecticGeometry/LinearAlgebra/TotallyReal/Basic.lean`) then makes
`(u, v) ↦ D(φ ∘ ι) u + i D(φ ∘ ι) v` injective at `x₀`, and `c` is `g ∘ φ` for the function `g` of
`ContDiffOn.exists_contDiffOn_eq_zero_and_fderiv_eq`
(`SymplecticGeometry/Analysis/Calculus/ContDiff/NormalDerivative.lean`), with
`N s = i D(φ ∘ ι) s` and `b s` the derivative of `h` read in the chart along `N s`. Since `ι` is
an embedding, `O` can be shrunk so that the points of the disc in `O` are images of points near
`x₀`.

The global form
(`Manifold.IsSmoothEmbedding.exists_eq_comp_and_mvfderiv_toEndomorphism_eq_zero`) works along a
compact set `K` of `F` whose tangent images are totally real, given an open `U` on which `dh`
already kills `J (range dι)` and an open `W ⊇ ι '' (K \ U)` outside which nothing may change. On
a compact neighbourhood of `ι '' (K \ U)` in `M`, Tau Ceti's
`IsCompact.exists_finite_smooth_sum_eq_one_subordinate` gives smooth `σ k`, supported in `W` and in
the sets `O` of the local corrections `c k`, with `∑ σ k = 1` there; then
`φ₁ = h - ∑ σ k • c k`. Each `c k` vanishes along the disc, so at a point `ι x` the derivative of
`φ₁` on `J (dι u)` is `(1 - ∑ σ k) • dh (J (dι u))`, which is zero both where `∑ σ k = 1` and on
`U`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Lemma 8.7.
-/

public section

open Set Filter Function Topology
open scoped ContDiff
section Manifold

open TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped Manifold TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The normal correction near one point of a totally real disc.** Let `ι : F → M` be a smooth
embedding into a complex manifold whose tangent image at `x₀` is totally real for the complex
structure `J` of `M`, and `h : M → ℝ` a smooth function. Then there are an open neighbourhood `O`
of `ι x₀` and a function `c`, smooth on `O`, such that at every point `ι x` of the disc in `O`,
`c (ι x) = 0` and `dc (J (dι u)) = dh (J (dι u))` for all `u`. -/
theorem Manifold.IsSmoothEmbedding.exists_contMDiffOn_eq_zero_and_mvfderiv_toEndomorphism_eq
    {ι : F → M} (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) {x₀ : F}
    (hιJ : IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀).toLinearMap))
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h) :
    ∃ O : Set M, IsOpen O ∧ ι x₀ ∈ O ∧ ∃ c : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ c O ∧
      (∀ x, ι x ∈ O → c (ι x) = 0) ∧
      ∀ x, ι x ∈ O → ∀ u,
        mvfderiv 𝓘(ℝ, E) c (ι x) ((ofComplexManifold E M).toEndomorphism (ι x)
            (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) =
          mvfderiv 𝓘(ℝ, E) h (ι x) ((ofComplexManifold E M).toEndomorphism (ι x)
            (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) := by
  set φ := chartAt E (ι x₀)
  set U := ι ⁻¹' φ.source
  have hιc : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι := hι.isImmersion.contMDiff
  have hU : IsOpen U := φ.open_source.preimage hι.isEmbedding.continuous
  have hx₀ : x₀ ∈ U := mem_chart_source E (ι x₀)
  have hγ : ContDiffOn ℝ ∞ (φ ∘ ι) U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chart (I := 𝓘(ℝ, E))).comp hιc.contMDiffOn
      fun _ hx ↦ hx)
  have hk : ContDiffOn ℝ ∞ (h ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))))
  set jE : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  set N : F → F →L[ℝ] E := fun s ↦ jE ∘L fderiv ℝ (φ ∘ ι) s with hN_def
  have hN : ContDiffOn ℝ ∞ N U := contDiffOn_const.clm_comp (hγ.fderiv_of_isOpen hU (by simp))
  have hγU : MapsTo (φ ∘ ι) U φ.target := fun x hx ↦ φ.map_source hx
  have hb : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (h ∘ φ.symm) ((φ ∘ ι) s) ∘L N s) U :=
    ((hk.fderiv_of_isOpen φ.open_target (by simp)).comp hγ hγU).clm_comp hN
  have hφ : φ ∈ atlas E M := chart_mem_atlas E (ι x₀)
  have hιd (x : F) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x := (hιc x).mdifferentiableAt (by simp)
  -- In the chart `φ`, which is holomorphic, the complex structure of `M` is multiplication by `i`.
  have hchart (k : M → ℝ) {x : F} (hx : x ∈ U) (u : F) :
      mvfderiv 𝓘(ℝ, E) k (ι x) ((ofComplexManifold E M).toEndomorphism (ι x)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = fderiv ℝ (k ∘ φ.symm) ((φ ∘ ι) x) (N x u) := by
    rw [SymplecticGeometry.mvfderiv_ofComplexManifold_eq_fderiv_comp_symm hφ hx, hN_def,
      ContinuousLinearMap.comp_apply,
      fderiv_comp_apply_eq_mfderiv (mdifferentiableAt_atlas hφ hx) (hιd x)]
    simp only [jE, Function.comp_apply]
  have hinj : Injective ((fderiv ℝ (φ ∘ ι) x₀).coprod (N x₀)) := by
    have hR0 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x₀) := mdifferentiableAt_atlas hφ hx₀
    obtain ⟨D, hD⟩ := isInvertible_mfderiv_chart
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) hφ) (mem_chart_source E (ι x₀))
    have hA : Injective (fderiv ℝ (φ ∘ ι) x₀) := fun u v h ↦ by
      simp only [fderiv_comp_apply_eq_mfderiv hR0 (hιd x₀), ← hD,
        ContinuousLinearEquiv.coe_coe] at h
      exact hι.isImmersion.mfderiv_injective (by simp) x₀ (D.injective h)
    have hjE : Injective jE := fun v w h ↦ by simpa [jE, Complex.I_ne_zero] using h
    exact IsTotallyReal.injective_coprod
      ((hιd x₀).isTotallyReal_range_fderiv_chart_comp hφ (mem_chart_source E (ι x₀)) hιJ)
      (hjE.comp hA)
  obtain ⟨V, hV, g, hg, hev⟩ :=
    ContDiffOn.exists_contDiffOn_eq_zero_and_fderiv_eq hU hx₀ (by simp) hγ hN hb hinj
  obtain ⟨S, hSP, hSo, hx₀S⟩ := eventually_nhds_iff.1 hev
  obtain ⟨O', hO', hO'S⟩ := hι.isEmbedding.isInducing.isOpen_iff.1 (hSo.inter hU)
  have hmemO' (x : F) : ι x ∈ O' ↔ x ∈ S ∩ U := by rw [← mem_preimage, hO'S]
  refine ⟨(φ.source ∩ φ ⁻¹' V) ∩ O',
    (φ.continuousOn.isOpen_inter_preimage φ.open_source hV).inter hO',
    ⟨⟨mem_chart_source E _, (hSP x₀ hx₀S).1⟩, (hmemO' x₀).2 ⟨hx₀S, hx₀⟩⟩, g ∘ φ,
    (contMDiffOn_iff_contDiffOn.2 hg).comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, E))).mono fun y hy ↦ hy.1.1) fun y hy ↦ hy.1.2,
    fun x hx ↦ (hSP x ((hmemO' x).1 hx.2).1).2.1, fun x hx u ↦ ?_⟩
  obtain ⟨hxS, hxU⟩ := (hmemO' x).1 hx.2
  obtain ⟨-, -, hgd⟩ := hSP x hxS
  have hcg : (g ∘ φ) ∘ φ.symm =ᶠ[𝓝 ((φ ∘ ι) x)] g := by
    filter_upwards [φ.open_target.mem_nhds (hγU hxU)] with p hp
    simp [φ.right_inv hp]
  refine (hchart _ hxU u).trans ?_
  refine Eq.trans ?_ (hchart h hxU u).symm
  rw [hcg.fderiv_eq]
  exact hgd u

/-- **A function whose derivative vanishes on `J (range dι)` along a totally real disc.** Let
`ι : F → M` be a smooth embedding into a Hausdorff complex manifold, `K` a compact set of `F` at
whose points the tangent image of `ι` is totally real for the complex structure `J` of `M`, and
`h : M → ℝ` a smooth function whose derivative already vanishes on the vectors `J (dι u)` at the
points `ι x` with `x` in an open set `U`. For every open `W ⊇ ι '' (K \ U)` there is a smooth `φ₁`
that agrees with `h` near every point off `W`, and such that for `x` near `K`,
`φ₁ (ι x) = h (ι x)` and `dφ₁ (J (dι u)) = 0` at `ι x` for all `u`. -/
theorem Manifold.IsSmoothEmbedding.exists_eq_comp_and_mvfderiv_toEndomorphism_eq_zero
    [T2Space M] {ι : F → M} (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    {K : Set F} (hK : IsCompact K)
    (hιJ : ∀ x ∈ K, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    {h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {U : Set F} (hU : IsOpen U)
    (hhU : ∀ x ∈ U, ∀ u, mvfderiv 𝓘(ℝ, E) h (ι x)
      ((ofComplexManifold E M).toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = 0)
    {W : Set M} (hW : IsOpen W) (hKW : ι '' (K \ U) ⊆ W) :
    ∃ φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ y ∉ W, (φ₁ : M → ℝ) =ᶠ[𝓝 y] h) ∧
      ∀ᶠ x in 𝓝ˢ K, φ₁ (ι x) = h (ι x) ∧
        ∀ u, mvfderiv 𝓘(ℝ, E) φ₁ (ι x)
          ((ofComplexManifold E M).toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = 0 := by
  -- The local corrections at the points of `K \ U`.
  choose O hO hxO c hc hc0 hcd using fun x : ↥(K \ U) ↦
    hι.exists_contMDiffOn_eq_zero_and_mvfderiv_toEndomorphism_eq (hιJ x x.property.1) h.contMDiff
  -- A compact neighbourhood `C` of `ι '' (K \ U)` in `W` and in the union of the `O x`.
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hA : IsCompact (ι '' (K \ U)) := (hK.diff hU).image hι.isEmbedding.continuous
  have hAV : ι '' (K \ U) ⊆ W ∩ ⋃ x, O x := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hKW ⟨x, hx, rfl⟩, mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩⟩
  obtain ⟨C, hC, hAC, hCV⟩ :=
    exists_compact_between hA (hW.inter (isOpen_iUnion hO)) hAV
  obtain ⟨n, σ, j, hσ, hσ1⟩ := hC.exists_finite_smooth_sum_eq_one_subordinate 𝓘(ℝ, E)
    (U := fun x ↦ O x ∩ W) (fun x ↦ (hO x).inter hW) fun y hy ↦ by
      obtain ⟨hyW, hyO⟩ := hCV hy
      obtain ⟨x, hx⟩ := mem_iUnion.1 hyO
      exact mem_iUnion.2 ⟨x, hx, hyW⟩
  -- The cut-off corrections `σ k • c (j k)`, global and smooth.
  set g : Fin n → M → ℝ := fun k y ↦ σ k y • c (j k) y with hg_def
  have hg (k : Fin n) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g k) :=
    (hc (j k)).contMDiff_smul_of_tsupport_subset (hO _) (σ k).contMDiff.contMDiffOn
      ((hσ k).trans inter_subset_left)
  have hgd (k : Fin n) (y : M) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g k) y :=
    (hg k y).mdifferentiableAt (by simp)
  -- Off the supports of the `σ k`, every `g k` vanishes.
  have hg0 (k : Fin n) {y : M} (hy : y ∉ tsupport (σ k)) : g k =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with z hz
    simp [hg_def, image_eq_zero_of_notMem_tsupport hz]
  -- Along the disc, each `g k` vanishes and its derivative on `J (dι u)` is `σ k` times that
  -- of `h`.
  have hgι (k : Fin n) (x : F) : g k (ι x) = 0 ∧ ∀ u,
      mvfderiv 𝓘(ℝ, E) (g k) (ι x)
          ((ofComplexManifold E M).toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) =
        σ k (ι x) • mvfderiv 𝓘(ℝ, E) h (ι x)
          ((ofComplexManifold E M).toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) := by
    by_cases hy : ι x ∈ O (j k)
    · have hcx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (c (j k)) (ι x) :=
        ((hc (j k)).contMDiffAt ((hO _).mem_nhds hy)).mdifferentiableAt (by simp)
      refine ⟨by simp [hg_def, hc0 _ x hy], fun u ↦ ?_⟩
      rw [hg_def, mvfderiv_fun_smul ((σ k).contMDiff.mdifferentiableAt (by simp)) hcx]
      rw [← hcd _ x hy u]
      simp [hc0 _ x hy]
    · have hσx : ι x ∉ tsupport (σ k) := fun h' ↦ hy ((hσ k h').1)
      refine ⟨(hg0 k hσx).self_of_nhds, fun u ↦ ?_⟩
      rw [(hg0 k hσx).mvfderiv_eq, image_eq_zero_of_notMem_tsupport hσx, mvfderiv_zero,
        zero_apply, zero_smul]
  have hS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun y ↦ ∑ k, g k y := contMDiff_finsetSum fun k _ ↦ hg k
  let φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun y ↦ h y - ∑ k, g k y, h.contMDiff.sub hS⟩
  have hφ₁ : (φ₁ : M → ℝ) = fun y ↦ h y - ∑ k, g k y := ContMDiffMap.coeFn_mk _ _
  refine ⟨φ₁, fun y hy ↦ ?_, ?_⟩
  · -- Near a point off `W`, every `σ k` vanishes.
    have hyS : y ∉ ⋃ k, tsupport (σ k) := fun h' ↦ by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h'
      exact hy (hσ k hk).2
    have hSc : IsClosed (⋃ k, tsupport (σ k)) :=
      isClosed_iUnion_of_finite fun k ↦ isClosed_tsupport _
    filter_upwards [hSc.isOpen_compl.mem_nhds hyS] with z hz
    have hz' (k : Fin n) : z ∉ tsupport (σ k) := fun h' ↦ hz (mem_iUnion.2 ⟨k, h'⟩)
    simp [hφ₁, fun k ↦ (hg0 k (hz' k)).self_of_nhds]
  · -- The required neighbourhood of `K`: the points of `U`, and those sent into `interior C`.
    have hN : IsOpen (ι ⁻¹' interior C ∪ U) :=
      (isOpen_interior.preimage hι.isEmbedding.continuous).union hU
    have hKN : K ⊆ ι ⁻¹' interior C ∪ U := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · exact Or.inl (hAC ⟨x, ⟨hx, hxU⟩, rfl⟩)
    filter_upwards [hN.mem_nhdsSet.2 hKN] with x hx
    refine ⟨by simp [hφ₁, fun k ↦ (hgι k x).1], fun u ↦ ?_⟩
    rw [hφ₁, mvfderiv_fun_sub (h.contMDiff.mdifferentiableAt (by simp))
      ((hS _).mdifferentiableAt (by simp)),
      mvfderiv_fun_sum fun k _ ↦ hgd k _, sub_apply, sum_apply]
    simp_rw [fun k ↦ (hgι k x).2 u, ← Finset.sum_smul]
    rcases hx with hx | hx
    · rw [hσ1 _ (interior_subset hx), one_smul, sub_self]
    · rw [hhU x hx u, smul_zero, sub_zero]

end Manifold

end
