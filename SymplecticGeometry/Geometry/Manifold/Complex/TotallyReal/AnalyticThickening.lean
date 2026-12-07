/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.Pi
public import SymplecticGeometry.Geometry.Manifold.Complex.OfIntegrable
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.AnalyticApproximation
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# Real analytic approximation of a thickened totally real disc, read in a chart

Let `J` be a smooth almost complex structure on `V`, integrable on an open set `U₀`, and
`Ψ : ℂⁿ ⊇ S → V` a partial diffeomorphism, `n` the complex dimension of `V`, such that
`L = Ψ ∘ re` (`re = Complex.piOfRealCLM (Fin n)`, the inclusion of the real points) is, on an
open set `U ⊆ ℝⁿ` in the source of `Ψ`, with values in `U₀` and maximal totally real tangent
images; it is then injective there.
This file approximates `L` near a compact `K ⊆ U` by a real analytic map `ψ` into the complex
manifold of `J` on `U₀` (`IntegrableModel`), and reads it in the chart `Ψ`: the map
`Ψ⁻¹ ∘ ψ` is `C¹`-close to `re` on `K`
(`SymplecticGeometry.exists_contMDiffOn_omega_near_piOfRealCLM`).

## The argument

* `L` lifts to a smooth map `L'` into the complex manifold `N` of `J` on `U₀`, through the
  inverse of the injective local diffeomorphism `IntegrableModel.val`, which is
  pseudoholomorphic; so `L'` is injective with maximal totally real tangent images
  (`IntegrableModel.isMaximalTotallyReal_range_mfderiv_val_comp_iff`).
* `K` is covered by finitely many closed balls `C j ⊆ U`, each sent by `L'` into the source of
  a chart `e j` of `N`.
* The real analytic approximation theorem in a complex manifold
  (`ContMDiffOn.exists_contMDiffOn_omega_near`) gives `ψ`, close to `L'` in each `e j` on
  `C j`, within a tolerance chosen in advance by
  `IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt_of_mem_atlas`: closeness in a chart `e`
  on a compact set gives closeness after any map `g` that is `C¹` near the image, here
  `g = Ψ⁻¹ ∘ val`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 5.53 and Chapter 8.
-/

public section

open Set Metric Filter Function Module TopologicalSpace TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace V] [T2Space V] [SecondCountableTopology V] [ChartedSpace E V]
  [IsManifold 𝓘(ℝ, E) ∞ V]

open IntegrableModel in
/-- **Real analytic approximation of a thickened disc, read in its chart.** Let `J` be a smooth
almost complex structure on `V`, integrable on a nonempty open set `U₀`, `n` the complex
dimension of the model, `Ψ` a partial diffeomorphism from `ℂⁿ` to `V`, and `re` the inclusion
`Complex.piOfRealCLM (Fin n)` of the real points. Let `K ⊆ U ⊆ ℝⁿ` with `K` compact and `U`
open, such that on `U`, `re` maps into the source of `Ψ`, and `Ψ ∘ re` maps into `U₀` and
has tangent images maximal totally real for `J`. For every `ε > 0` there are an
open `U'` with `K ⊆ U' ⊆ U` and a map `ψ` into the complex manifold `N` of `J` on `U₀`, real
analytic on `U'`, injective on `K`, with tangent images maximal totally real for the complex
structure of `N` at the points of `U'`, such that `val ∘ ψ` maps `U'` into the target of `Ψ`,
`φ = Ψ⁻¹ ∘ val ∘ ψ` is smooth on `U'`, and at every point of `K`, `φ` and its derivative are
within `ε` of `re` and of its derivative `re`. -/
theorem exists_contMDiffOn_omega_near_piOfRealCLM (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V)
    {U₀ : Opens V} (hJ : (J.restrictOpen U₀).IsIntegrable) (hU₀ : (U₀ : Set V).Nonempty)
    {n : ℕ} (hn : finrank ℂ E = n)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (Fin n → ℂ) V ∞)
    {K U : Set (Fin n → ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUS : ∀ y ∈ U, Complex.piOfRealCLM (Fin n) y ∈ Ψ.source)
    (hUU₀ : ∀ y ∈ U, Ψ (Complex.piOfRealCLM (Fin n) y) ∈ U₀)
    (htr : ∀ y ∈ U, IsMaximalTotallyReal
      (J.toEndomorphism (Ψ (Complex.piOfRealCLM (Fin n) y))).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
        (Ψ ∘ Complex.piOfRealCLM (Fin n)) y).toLinearMap))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U', IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧
      ∃ ψ : (Fin n → ℝ) → (J.restrictOpen U₀).IntegrableModel hJ,
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ω ψ U' ∧ InjOn ψ K ∧
      (∀ x ∈ U', IsMaximalTotallyReal
        ((ofComplexManifold E _).almostComplexStructureAt (ψ x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ψ x).toLinearMap)) ∧
      MapsTo (val hJ ∘ ψ) U' Ψ.target ∧ ContDiffOn ℝ ∞ (Ψ.symm ∘ val hJ ∘ ψ) U' ∧
      ∀ x ∈ K, ‖(Ψ.symm ∘ val hJ ∘ ψ) x - Complex.piOfRealCLM (Fin n) x‖ < ε ∧
        ‖fderiv ℝ (Ψ.symm ∘ val hJ ∘ ψ) x - Complex.piOfRealCLM (Fin n)‖ < ε := by
  set re := Complex.piOfRealCLM (Fin n)
  set N := (J.restrictOpen U₀).IntegrableModel hJ
  obtain ⟨p₀, hp₀⟩ := hU₀
  have : Nonempty N := ⟨ofModel ⟨p₀, hp₀⟩⟩
  -- `L = Ψ ∘ re`, transported to the complex manifold `N` as `L'`
  set L := Ψ ∘ re
  have hL : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ L U :=
    Ψ.contMDiffOn.comp re.contDiff.contMDiff.contMDiffOn hUS
  set L' : (Fin n → ℝ) → N := invFunOn (val hJ) univ ∘ L
  have hvalL (y) (hy : y ∈ U) : val hJ (L' y) = L y :=
    invFunOn_eq (f := val hJ) ⟨ofModel ⟨_, hUU₀ y hy⟩, trivial, val_ofModel hJ _⟩
  have hL' : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) ∞ L' U := by
    refine (((isLocalDiffeomorph_val hJ).isLocalDiffeomorphOn univ).contMDiffOn_invFunOn
      isOpen_univ (val_injective hJ).injOn).comp hL fun y hy ↦ ?_
    exact ⟨ofModel ⟨_, hUU₀ y hy⟩, trivial, val_ofModel hJ _⟩
  have hinj : InjOn L U :=
    Ψ.toPartialEquiv.injOn.comp Complex.piOfRealCLM_injective.injOn fun y hy ↦ hUS y hy
  have hL'inj : InjOn L' U := fun x hx y hy hxy ↦
    hinj hx hy (by rw [← hvalL x hx, ← hvalL y hy, hxy])
  have hL'tr (y) (hy : y ∈ U) : IsMaximalTotallyReal
      ((ofComplexManifold E N).almostComplexStructureAt (L' y)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) L' y).toLinearMap) := by
    have heq : L =ᶠ[𝓝 y] val hJ ∘ L' := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact (hvalL z hz).symm
    have hd : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) L y =
        mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) (val hJ ∘ L') y := by
      ext v
      rw [heq.mfderiv_eq, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        tangentSpaceCast_apply]
      -- the same vector of `E` on both sides, typed as a tangent vector at `L y` on the left and
      -- at `val hJ (L' y)` on the right; these points are equal only propositionally
      rfl
    have h := htr y hy
    rw [hd] at h
    rw [← isMaximalTotallyReal_range_mfderiv_val_comp_iff hJ
      ((hL' y hy).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (hU.mem_nhds hy)),
      hvalL y hy]
    exact h
  -- finitely many charts of `N` covering `L' '' K`, with compact balls `C j` around points of `K`
  have hnhds (x) (hx : x ∈ K) : ∃ r > 0,
      closedBall x r ⊆ U ∩ L' ⁻¹' (chartAt E (L' x)).source :=
    nhds_basis_closedBall.mem_iff.1 <| (hL'.continuousOn.isOpen_inter_preimage hU
      (chartAt E (L' x)).open_source).mem_nhds ⟨hKU hx, mem_chart_source E (L' x)⟩
  choose! r hr hrsub using hnhds
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ closedBall x (r x))
    fun x hx ↦ closedBall_mem_nhds x (hr x hx)
  set C : t → Set (Fin n → ℝ) := fun j ↦ closedBall j.val (r j.val)
  set e : t → OpenPartialHomeomorph N E := fun j ↦ chartAt E (L' j.val)
  have he (j) : e j ∈ atlas E N := chart_mem_atlas E _
  have hC (j) : IsCompact (C j) := isCompact_closedBall _ _
  have hCU (j) : C j ⊆ U := fun x hx ↦ (hrsub j.val (htK j.val j.property) hx).1
  have hCe (j) : MapsTo L' (C j) (e j).source := fun x hx ↦
    (hrsub j.val (htK j.val j.property) hx).2
  have hKC : K ⊆ ⋃ j, C j := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  -- `g = Ψ⁻¹ ∘ val` is smooth on `W = val ⁻¹' Ψ.target`, and `g ∘ L' = re` on `U`
  set g : N → Fin n → ℂ := Ψ.symm ∘ val hJ
  set W := val hJ ⁻¹' Ψ.target
  have hWo : IsOpen W :=
    Ψ.toOpenPartialHomeomorph.open_target.preimage (contMDiff_val hJ).continuous
  have hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℂ) ∞ g W :=
    Ψ.symm.contMDiffOn.comp (contMDiff_val hJ).contMDiffOn fun _ hp ↦ hp
  have hgL (y) (hy : y ∈ U) : g (L' y) = re y := by
    simp only [g, comp_apply, hvalL y hy, L]
    exact Ψ.toPartialEquiv.left_inv (hUS y hy)
  -- in each chart, closeness to `L'` gives closeness of `g ∘ ψ` to `re`
  have hchart (j : t) := (hC j).exists_pos_forall_mem_and_norm_comp_sub_lt_of_mem_atlas (he j) hWo
    (hg.of_le (by simp)) hU (hCU j) (hL'.of_le (by simp)) (fun x hx ↦ ⟨hCe j hx, by
      simp only [W, mem_preimage, hvalL x (hCU j hx)]
      exact Ψ.toPartialEquiv.map_source (hUS x (hCU j hx))⟩) hε
  choose η hη hηj using hchart
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ η₀ > 0, ∀ j, η₀ ≤ η j := by
    rcases isEmpty_or_nonempty t with ht | ht
    · exact ⟨1, one_pos, fun j ↦ isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min η
      exact ⟨η j₀, hη j₀, hj₀⟩
  -- the real analytic approximation `ψ` of `L'`
  obtain ⟨U'', hU''o, hU''U, hCU'', ψ, hψω, hψinj, hψclose, hψtr⟩ :=
    hL'.exists_contMDiffOn_omega_near (by simp [hn]) hU hL'inj hL'tr he hC hCU hCe hη₀
  have hψd (j) (x) (hx : x ∈ C j) : ψ x ∈ (e j).source →
      DifferentiableAt ℝ (e j ∘ ψ) x := fun hxe ↦ by
    have hxU : x ∈ U'' := hCU'' (mem_iUnion.2 ⟨j, hx⟩)
    have hψ1 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) 1 ψ x :=
      ((hψω x hxU).contMDiffAt (hU''o.mem_nhds hxU)).of_le (by simp)
    exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) (he j)) hxe).comp x
      hψ1)).differentiableAt one_ne_zero
  have hψc (x) (hx : x ∈ U'') : ContinuousAt ψ x :=
    (hψω x hx).continuousWithinAt.continuousAt (hU''o.mem_nhds hx)
  have hfin (j) := hηj j ψ (fun x hx ↦ hψc x (hCU'' (mem_iUnion.2 ⟨j, hx⟩)))
    (fun x hx ↦ hψd j x hx (hψclose.mapsTo j hx)) fun x hx ↦
      ⟨hψclose.mapsTo j hx, (hψclose.norm_sub_lt hx).trans_le (hη₀le j),
        (hψclose.norm_fderiv_sub_lt hx).trans_le (hη₀le j)⟩
  -- the open set `U'`, on which `val ∘ ψ` lies in the target of `Ψ`
  set U' := U'' ∩ (val hJ ∘ ψ) ⁻¹' Ψ.target
  have hU'o : IsOpen U' := ((contMDiff_val hJ).continuous.comp_continuousOn
    hψω.continuousOn).isOpen_inter_preimage hU''o Ψ.toOpenPartialHomeomorph.open_target
  refine ⟨U', hU'o, fun x hx ↦ ⟨hCU'' (hKC hx), ?_⟩, inter_subset_left.trans hU''U, ψ,
    hψω.mono inter_subset_left, hψinj.mono hKC, fun x hx ↦ hψtr x hx.1, fun x hx ↦ hx.2, ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hKC hx)
    exact (hfin j x hj).1
  · refine contMDiffOn_iff_contDiffOn.1 ?_
    exact hg.comp (hψω.mono inter_subset_left |>.of_le (by simp)) fun x hx ↦ hx.2
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hKC hx)
    obtain ⟨-, h0, h1⟩ := hfin j x hj
    have hreq : g ∘ L' =ᶠ[𝓝 x] re := by
      filter_upwards [hU.mem_nhds (hKU hx)] with y hy
      exact hgL y hy
    rw [hreq.fderiv_eq, re.fderiv] at h1
    rw [hgL x (hKU hx)] at h0
    exact ⟨h0, h1⟩

end SymplecticGeometry

end
