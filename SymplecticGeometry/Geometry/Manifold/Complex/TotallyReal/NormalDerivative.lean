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
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Correcting the normal derivative of a function along a totally real disc

Let `M` be a complex manifold, seen as a real manifold with the complex structure
`J = ofComplexManifold E M`, and `ι : F → M` a smooth embedding of a finite-dimensional real
space. This file corrects the derivative of a smooth function `h : M → ℝ` in the directions
`J (dι u)` near one point of the disc. If the tangent image of `ι` at `x₀` is totally real, there
is a function `c`, smooth on an open neighbourhood `O` of `ι x₀`, which vanishes at the points of
the disc in `O` and whose derivative there agrees with that of `h` on the vectors `J (dι u)`
(`Manifold.IsSmoothEmbedding.exists_contMDiffOn_eq_zero_and_mvfderiv_toEndomorphism_eq`). So
`h - c` keeps the values of `h` along the disc and its derivative vanishes on `J (range dι)`
there; cut-offs then glue these local corrections along a compact part of the disc.

In the holomorphic chart `φ` at `ι x₀`, `J` is multiplication by `i`, and `dφ` is injective.
Total reality and the injectivity of `dι` thus make `(u, v) ↦ D(φ ∘ ι) u + i D(φ ∘ ι) v`
injective at `x₀`, and `c` is `g ∘ φ` for the function `g` of
`ContDiffOn.exists_contDiffOn_eq_zero_and_fderiv_eq`
(`SymplecticGeometry/Analysis/Calculus/ContDiff/NormalDerivative.lean`), with
`N s = i D(φ ∘ ι) s` and `b s` the derivative of `h` read in the chart along `N s`. Since `ι` is
an embedding, `O` can be shrunk so that the points of the disc in `O` are images of points near
`x₀`.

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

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
  -- In the chart `φ`, which is holomorphic, the complex structure of `M` is multiplication by `i`.
  have hchart (k : M → ℝ) {x : F} (hx : x ∈ U)
      (hkx : DifferentiableAt ℝ (k ∘ φ.symm) ((φ ∘ ι) x)) (u : F) :
      mvfderiv 𝓘(ℝ, E) k (ι x) ((ofComplexManifold E M).toEndomorphism (ι x)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = fderiv ℝ (k ∘ φ.symm) ((φ ∘ ι) x) (N x u) := by
    have hxs : ι x ∈ φ.source := hx
    have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x) :=
      mdifferentiableAt_atlas (chart_mem_atlas E (ι x₀)) hxs
    have hC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) φ (ι x) :=
      mdifferentiableAt_atlas (chart_mem_atlas E (ι x₀)) hxs
    have hιx : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x := (hιc x).mdifferentiableAt (by simp)
    have heq : k =ᶠ[𝓝 (ι x)] (k ∘ φ.symm) ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hxs] with y hy
      simp [φ.left_inv hy]
    have hJ := hC.mfderiv_ofComplexManifold_apply (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)
    simp only [toEndomorphism_ofComplexManifold] at hJ
    rw [heq.mvfderiv_eq, mvfderiv_comp_apply (ι x) hkx.mdifferentiableAt hR, mvfderiv_eq_fderiv,
      toEndomorphism_ofComplexManifold]
    simp only [hJ, hN_def, jE,
      ContinuousLinearMap.comp_apply, fderiv_comp_apply_eq_mfderiv hR hιx]
    rw [ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply, comp_apply]
    -- The two sides differ only in typing the vectors in a tangent space of `M` or in `E`.
    rfl
  have hinj : Injective ((fderiv ℝ (φ ∘ ι) x₀).coprod (N x₀)) := by
    have hR0 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x₀) :=
      mdifferentiableAt_atlas (chart_mem_atlas E (ι x₀)) (mem_chart_source E (ι x₀))
    have hC0 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) φ (ι x₀) :=
      mdifferentiableAt_atlas (chart_mem_atlas E (ι x₀)) (mem_chart_source E (ι x₀))
    have hι0 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ := (hιc x₀).mdifferentiableAt (by simp)
    have hφinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x₀)) := by
      obtain ⟨D, hD⟩ := isInvertible_mfderiv_chart
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) (chart_mem_atlas E (ι x₀)))
        (mem_chart_source E (ι x₀))
      rw [← hD]
      exact D.injective
    have hιinj := hι.isImmersion.mfderiv_injective (by simp) x₀
    have hJ (w : TangentSpace 𝓘(ℝ, E) (ι x₀)) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x₀)
        ((ofComplexManifold E M).toEndomorphism (ι x₀) w) =
          jE (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x₀) w) := by
      have := hC0.mfderiv_ofComplexManifold_apply w
      beta_reduce at this
      rw [toEndomorphism_ofComplexManifold (M := E)] at this
      exact this
    refine (injective_iff_map_eq_zero _).2 fun ⟨u, v⟩ huv ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, hN_def, ContinuousLinearMap.comp_apply,
      fderiv_comp_apply_eq_mfderiv hR0 hι0] at huv
    have key : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x₀) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ u +
        (ofComplexManifold E M).toEndomorphism (ι x₀) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ v)) = 0 := by
      rw [map_add, hJ]
      exact huv
    have h0 := hφinj (key.trans (map_zero _).symm)
    have hu : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ u = 0 := by
      refine Submodule.disjoint_def.1 hιJ.disjoint _ ⟨u, rfl⟩
        ⟨-mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ v, neg_mem ⟨v, rfl⟩, ?_⟩
      rw [ContinuousLinearMap.coe_coe, map_neg]
      exact (eq_neg_of_add_eq_zero_left h0).symm
    rw [hu, zero_add] at h0
    have hv : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ v = 0 := by
      refine hφinj ((?_ : _ = (0 : E)).trans (map_zero _).symm)
      have h1 := hJ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ v)
      rw [h0, map_zero] at h1
      have hjE (z : E) (hz : jE z = 0) : z = 0 := by
        simpa [jE, Complex.I_ne_zero] using hz
      exact hjE _ h1.symm
    obtain rfl := hιinj (hu.trans (map_zero _).symm)
    obtain rfl := hιinj (hv.trans (map_zero _).symm)
    rfl
  obtain ⟨V, hV, g, hg, hev⟩ :=
    ContDiffOn.exists_contDiffOn_eq_zero_and_fderiv_eq hU hx₀ hγ hN hb hinj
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
  obtain ⟨hV', -, hgd⟩ := hSP x hxS
  have hcg : (g ∘ φ) ∘ φ.symm =ᶠ[𝓝 ((φ ∘ ι) x)] g := by
    filter_upwards [φ.open_target.mem_nhds (hγU hxU)] with p hp
    simp [φ.right_inv hp]
  have hgdx : DifferentiableAt ℝ g ((φ ∘ ι) x) :=
    (hg.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hV')
  refine (hchart _ hxU (hcg.differentiableAt_iff.2 hgdx) u).trans ?_
  refine Eq.trans ?_ (hchart h hxU ((hk.differentiableOn (by simp)).differentiableAt
    (φ.open_target.mem_nhds (hγU hxU))) u).symm
  rw [hcg.fderiv_eq]
  exact hgd u

end Manifold

end
