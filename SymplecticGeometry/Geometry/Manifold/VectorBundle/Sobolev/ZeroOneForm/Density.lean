/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SMul
import SymplecticGeometry.Geometry.Manifold.BumpFunction
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.SMulConvergence

/-!
# Smooth `(0,1)`-forms supported away from a finite set are dense in `L^p`

Let `A` be a finite bundle atlas of a complex vector bundle `V` over a Hausdorff complex curve
`M`, and let `1 ≤ p < ∞`. Tau Ceti shows that smooth `(0,1)`-forms with values in `V` are dense
in the Sobolev `(0,1)`-forms of order zero (`TauCeti.denseRange_smoothZeroOneSectionsToSobolev`).
This file shows that for a finite set `Z ⊆ M`, the smooth forms whose closed support
(`ContMDiffSection.tsupport`) misses `Z` are still dense
(`TauCeti.dense_image_smoothZeroOneSectionsToSobolev_disjoint_tsupport`).

## Proof

Take smooth cutoffs `χ k` with values in `[0, 1]`, each vanishing near `Z`, and at each point off
`Z` equal to `1` for all large `k`
(`Set.Finite.exists_seq_contMDiff_eventually_zero_eventually_one`). For a smooth `(0,1)`-form `η`,
the forms `χ k • η` are smooth `(0,1)`-forms supported in `tsupport (χ k)`, which misses `Z`
(`ContMDiffSection.tsupport_smul_function_subset`). Their Sobolev sections are the products of
that of `η` by `χ k` (`TauCeti.SobolevSection.contMDiffSMulL_ofContMDiffSection`), and these tend
to it since `Z` is countable and `p < ∞`
(`TauCeti.SobolevSection.tendsto_contMDiffSMulL_of_tendsto_one`). So the Sobolev section of every
smooth `(0,1)`-form lies in the closure of the set of the statement, and density follows from
Tau Ceti's.
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] in
/-- The product of a smooth `(0,1)`-form by a smooth real function is a smooth `(0,1)`-form. -/
theorem smul_mem_smoothZeroOneSections (f : C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯)
    {η : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    (hη : η ∈ smoothZeroOneSections F V) : f • η ∈ smoothZeroOneSections F V :=
  mem_smoothZeroOneSections_iff.2 fun x ↦ by
    rw [ContMDiffSection.smul_apply, ← mem_zeroOneFormSubmodule_iff]
    exact Submodule.smul_of_tower_mem _ (f x)
      ((mem_zeroOneFormSubmodule_iff _ x _).2 (mem_smoothZeroOneSections_iff.1 hη x))

/-- The Sobolev section of the product `f • η` of a smooth `(0,1)`-form `η` by a smooth real
function `f` is that of `η` multiplied by `f`. -/
theorem coe_smoothZeroOneSectionsToSobolev_smul (f : C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯)
    (η : smoothZeroOneSections F V) :
    (smoothZeroOneSectionsToSobolev A p ⟨f • η.val, smul_mem_smoothZeroOneSections f η.property⟩ :
        SobolevSection A.tangentHom volume p 0) =
      SobolevSection.contMDiffSMulL A.tangentHom volume p 0 f.contMDiff
        (smoothZeroOneSectionsToSobolev A p η) := by
  rw [coe_smoothZeroOneSectionsToSobolev, coe_smoothZeroOneSectionsToSobolev,
    SobolevSection.contMDiffSMulL_ofContMDiffSection]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ?_)
  simp only [ContMDiffSection.coeFn_mk]
  exact ContMDiffSection.smul_apply f η.val x

variable [T2Space M] in
/-- **Density of smooth `(0,1)`-forms supported away from a finite set.** For `p ≠ ∞` and a
finite set `Z`, the Sobolev sections of the smooth `(0,1)`-forms whose closed support misses `Z`
are dense in the Sobolev `(0,1)`-forms of order zero. -/
theorem dense_image_smoothZeroOneSectionsToSobolev_disjoint_tsupport (hp_top : p ≠ ⊤)
    {Z : Set M} (hZ : Z.Finite) :
    Dense (smoothZeroOneSectionsToSobolev A p '' {η | Disjoint η.val.tsupport Z}) := by
  obtain ⟨χ, hχ, hχ01, hχZ, hχ1⟩ :=
    hZ.exists_seq_contMDiff_eventually_zero_eventually_one (I := 𝓘(ℝ, ℂ)) (n := ∞)
  set g : ℕ → C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯ := fun k ↦ ⟨χ k, hχ k⟩
  have hg (k : ℕ) : ⇑(g k) = χ k := ContMDiffMap.coeFn_mk _ _
  refine dense_closure.1 ((denseRange_smoothZeroOneSectionsToSobolev A hp_top).mono ?_)
  rintro _ ⟨η, rfl⟩
  refine mem_closure_of_tendsto (b := atTop) (f := fun k ↦ smoothZeroOneSectionsToSobolev A p
    ⟨g k • η.val, smul_mem_smoothZeroOneSections (g k) η.property⟩) ?_
    (.of_forall fun k ↦ ⟨_, ?_, rfl⟩)
  · refine tendsto_subtype_rng.2 ?_
    simp only [coe_smoothZeroOneSectionsToSobolev_smul]
    refine SobolevSection.tendsto_contMDiffSMulL_of_tendsto_one hp_top (l := atTop)
      (fun k ↦ (g k).contMDiff)
      (C := 1) (.of_forall fun k x ↦ ?_) hZ.countable (fun x hx ↦ ?_) _
    · rw [hg]
      exact abs_le.2 ⟨by linarith [(hχ01 k x).1], (hχ01 k x).2⟩
    · simp only [hg]
      exact tendsto_const_nhds.congr' ((hχ1 x hx).mono fun _ h ↦ h.symm)
  · -- The support of `g k • η` lies in that of `g k`, which misses `Z` as `g k` vanishes near it.
    refine Set.disjoint_of_subset_left ((ContMDiffSection.tsupport_smul_function_subset
      (g k) η.val).trans Set.inter_subset_left) (Set.disjoint_right.2 fun z hz ↦ ?_)
    rw [hg]
    exact notMem_tsupport_iff_eventuallyEq.2 ((hχZ k).filter_mono (nhds_le_nhdsSet hz))

end TauCeti

end
