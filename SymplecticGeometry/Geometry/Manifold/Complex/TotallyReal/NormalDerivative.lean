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
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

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
  have hchart (k : M → ℝ) {x : F} (hx : x ∈ U)
      (hkx : DifferentiableAt ℝ (k ∘ φ.symm) ((φ ∘ ι) x)) (u : F) :
      mvfderiv 𝓘(ℝ, E) k (ι x) ((ofComplexManifold E M).toEndomorphism (ι x)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = fderiv ℝ (k ∘ φ.symm) ((φ ∘ ι) x) (N x u) := by
    rw [SymplecticGeometry.mvfderiv_ofComplexManifold_eq_fderiv_comp_symm hφ hx hkx, hN_def,
      ContinuousLinearMap.comp_apply,
      fderiv_comp_apply_eq_mfderiv (mdifferentiableAt_atlas hφ hx) (hιd x)]
    -- `jE z` is `Complex.I • z` by definition; the vectors are typed in a tangent space or in `E`.
    rfl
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
