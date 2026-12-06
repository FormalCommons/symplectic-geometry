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
import TauCeti.Analysis.Calculus.FDeriv.Perturbation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Real analytic approximation of a thickened totally real disc, read in a chart

Let `J` be a smooth almost complex structure on `V`, integrable on an open set `U₀`, and
`Ψ : ℂⁿ ⊇ S → V` a partial diffeomorphism, `n` the complex dimension of `V`, such that
`L = Ψ ∘ re` (`re = Complex.piOfRealCLM (Fin n)`, the inclusion of the real points) is, on an
open set `U ⊆ ℝⁿ`, injective with values in `U₀` and maximal totally real tangent images.
This file approximates `L` near a compact `K ⊆ U` by a real analytic map `ψ` into the complex
manifold of `J` on `U₀` (`IntegrableModel`), and reads it in the chart `Ψ`: the map
`Ψ⁻¹ ∘ ψ` is `C¹`-close to `re` on `K`
(`SymplecticGeometry.exists_contMDiffOn_omega_near_piOfRealCLM`).

## The argument

* `L` lifts to a smooth map `L'` into the complex manifold `N` of `J` on `U₀`, through the
  inverse of the local diffeomorphism `IntegrableModel.val`, which is pseudoholomorphic; so `L'`
  is injective with maximal totally real tangent images
  (`LinearEquiv.isMaximalTotallyReal_map_iff`).
* `K` is covered by finitely many closed balls `C j ⊆ U`, each sent by `L'` into the source of
  a chart `e j` of `N`.
* The real analytic approximation theorem in a complex manifold
  (`ContMDiffOn.exists_contMDiffOn_omega_near`) gives `ψ`, close to `L'` in each `e j` on
  `C j`, within a tolerance chosen in advance by `SymplecticGeometry.exists_pos_near_of_near_chart`:
  closeness in a chart `e` on a compact set gives closeness after any map `g` that is `C¹` near
  the image, here `g = Ψ⁻¹ ∘ val`. Its proof is Tau Ceti's estimate for compositions of
  `C¹`-close maps (`IsCompact.exists_pos_forall_differentiableAt_comp_and_norm_sub_le`) applied
  to `g ∘ e⁻¹` and `e ∘ ψ`, as in the proof of `ContMDiffOn.exists_contMDiffOn_omega_near`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 5.53 and Chapter 8.
-/

public section

open Set Metric Filter Function Module TopologicalSpace TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

section Chart

variable {F E G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]

/-- **Closeness in a chart gives closeness after a `C¹` map.** Let `e` be a chart of a `C¹`
manifold `N`, `g : N → G` a map `C¹` on an open `W`, and `a : F → N` a map `C¹` on an open
`Ua` that sends a compact `C ⊆ Ua` into `e.source ∩ W`. For every `ε > 0` there is `η > 0` such
that every `ψ : F → N` continuous at the points of `C`, with `e ∘ ψ` differentiable there, and
which at every `x ∈ C` lies in `e.source` with `e ∘ ψ` and its derivative within `η` of
`e ∘ a` and its derivative, satisfies at every `x ∈ C`: `ψ x ∈ W`, and `g ∘ ψ` and its
derivative are within `ε` of `g ∘ a` and its derivative. -/
theorem exists_pos_near_of_near_chart {e : OpenPartialHomeomorph N E} (he : e ∈ atlas E N)
    {g : N → G} {W : Set N} (hWo : IsOpen W) (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, G) 1 g W)
    {a : F → N} {Ua C : Set F} (hUa : IsOpen Ua) (hC : IsCompact C) (hCUa : C ⊆ Ua)
    (ha : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 a Ua) (haC : MapsTo a C (e.source ∩ W))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ψ : F → N, (∀ x ∈ C, ContinuousAt ψ x) →
      (∀ x ∈ C, DifferentiableAt ℝ (e ∘ ψ) x) →
      (∀ x ∈ C, ψ x ∈ e.source ∧ ‖e (ψ x) - e (a x)‖ < η ∧
        ‖fderiv ℝ (e ∘ ψ) x - fderiv ℝ (e ∘ a) x‖ < η) → ∀ x ∈ C,
      ψ x ∈ W ∧ ‖g (ψ x) - g (a x)‖ < ε ∧
        ‖fderiv ℝ (g ∘ ψ) x - fderiv ℝ (g ∘ a) x‖ < ε := by
  -- `f₁ = e ∘ a` is `C¹` on the open set `Ua ∩ a ⁻¹' e.source`
  set Ue := Ua ∩ a ⁻¹' e.source
  have hUe : IsOpen Ue := ha.continuousOn.isOpen_inter_preimage hUa e.open_source
  have hCUe : C ⊆ Ue := fun x hx ↦ ⟨hCUa hx, (haC hx).1⟩
  have hf₁ : ContDiffOn ℝ 1 (e ∘ a) Ue := contMDiffOn_iff_contDiffOn.1 <|
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1)
      he)).comp (ha.mono inter_subset_left) fun _ hx ↦ hx.2
  -- `f₂ = g ∘ e.symm` is `C¹` on the open set `Wj = e.target ∩ e.symm ⁻¹' W`
  set Wj := e.target ∩ e.symm ⁻¹' W
  have hWj : IsOpen Wj := e.continuousOn_symm.isOpen_inter_preimage e.open_target hWo
  have hf₂ : ContDiffOn ℝ 1 (g ∘ e.symm) Wj := contMDiffOn_iff_contDiffOn.1 <|
    hg.comp ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (I := 𝓘(ℝ, E)) (n := 1) he)).mono inter_subset_left) fun _ hy ↦ hy.2
  have hf₁C : (e ∘ a) '' C ⊆ Wj := image_subset_iff.2 fun x hx ↦
    ⟨e.map_source (haC hx).1, by simpa [e.left_inv (haC hx).1] using (haC hx).2⟩
  have hU : Wj ∈ 𝓝ˢ ((e ∘ a) '' C) := hWj.mem_nhdsSet.2 hf₁C
  have hd₁ (x) (hx : x ∈ C) : DifferentiableAt ℝ (e ∘ a) x :=
    (hf₁.differentiableOn one_ne_zero x (hCUe hx)).differentiableAt (hUe.mem_nhds (hCUe hx))
  have hd₂ (y) (hy : y ∈ Wj) : DifferentiableAt ℝ (g ∘ e.symm) y :=
    (hf₂.differentiableOn one_ne_zero y hy).differentiableAt (hWj.mem_nhds hy)
  obtain ⟨δ, hδ, H⟩ := hC.exists_pos_forall_differentiableAt_comp_and_norm_sub_le
    (f₂ := g ∘ e.symm) hd₁ ((hf₁.continuousOn_fderiv_of_isOpen hUe le_rfl).mono hCUe)
    (fun y hy ↦ hd₂ y (hf₁C hy))
    (fun y hy ↦ (hf₂.continuousOn_fderiv_of_isOpen hWj le_rfl).continuousAt
      (hWj.mem_nhds (hf₁C hy))) (half_pos hε) hU
  obtain ⟨r, hr, hrU⟩ := (hC.image_of_continuousOn fun x hx ↦
    (hd₁ x hx).continuousAt.continuousWithinAt).exists_pos_forall_mem_and_dist_lt hU
    (fun _ _ ↦ continuousAt_id) one_pos
  refine ⟨min δ r, lt_min hδ hr, fun ψ hψc hψd hψ x hx ↦ ?_⟩
  obtain ⟨hψe, h0, -⟩ := hψ x hx
  have hWψ : e (ψ x) ∈ Wj := (hrU _ (mem_image_of_mem _ hx) _
    (by rw [dist_eq_norm]; exact h0.trans_le (min_le_right _ _))).1
  obtain ⟨-, H0, H1⟩ := H (e ∘ ψ) (g ∘ e.symm) hψd (fun x hx ↦ (hψ x hx).2.1.le.trans
    (min_le_left _ _)) (fun x hx ↦ (hψ x hx).2.2.le.trans (min_le_left _ _)) hd₂
    (fun _ _ ↦ by simpa using hδ.le) (fun _ _ ↦ by simpa using hδ.le) x hx
  -- near `x`, `g ∘ ψ` and `g ∘ a` factor through `e` as `(g ∘ e.symm) ∘ (e ∘ _)`
  have hψeq : g ∘ ψ =ᶠ[𝓝 x] (g ∘ e.symm) ∘ (e ∘ ψ) := by
    filter_upwards [(hψc x hx).preimage_mem_nhds (e.open_source.mem_nhds hψe)] with y hy
    simp [e.left_inv hy]
  have haeq : g ∘ a =ᶠ[𝓝 x] (g ∘ e.symm) ∘ (e ∘ a) := by
    filter_upwards [((ha x (hCUa hx)).continuousWithinAt.continuousAt
      (hUa.mem_nhds (hCUa hx))).preimage_mem_nhds (e.open_source.mem_nhds (haC hx).1)]
      with y hy
    simp [e.left_inv hy]
  refine ⟨by simpa [e.left_inv hψe] using hWψ.2, ?_, ?_⟩
  · rw [show g (ψ x) = _ from hψeq.eq_of_nhds, show g (a x) = _ from haeq.eq_of_nhds]
    exact H0.trans_lt (half_lt_self hε)
  · rw [hψeq.fderiv_eq, haeq.fderiv_eq]
    exact H1.trans_lt (half_lt_self hε)

end Chart

section Thickening

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace V] [T2Space V] [SecondCountableTopology V] [ChartedSpace E V]
  [IsManifold 𝓘(ℝ, E) ∞ V]

open IntegrableModel in
/-- **Real analytic approximation of a thickened disc, read in its chart.** Let `J` be a smooth
almost complex structure on `V`, integrable on a nonempty open set `U₀`, `n` the complex
dimension of the model, `Ψ` a partial diffeomorphism from `ℂⁿ` to `V`, and `re` the inclusion
`Complex.piOfRealCLM (Fin n)` of the real points. Let `K ⊆ U ⊆ ℝⁿ` with `K` compact and `U`
open, such that on `U`, `re` maps into the source of `Ψ`, and `Ψ ∘ re` maps into `U₀`, is
injective, and has tangent images maximal totally real for `J`. For every `ε > 0` there are an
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
    (hinj : InjOn (Ψ ∘ Complex.piOfRealCLM (Fin n)) U)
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
  have hL'inj : InjOn L' U := fun x hx y hy hxy ↦
    hinj hx hy (by rw [← hvalL x hx, ← hvalL y hy, hxy])
  have hL'tr (y) (hy : y ∈ U) : IsMaximalTotallyReal
      ((ofComplexManifold E N).almostComplexStructureAt (L' y)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) L' y).toLinearMap) := by
    have hd : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) L y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) (L' y)).comp
          (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E) L' y) := by
      have heq : L =ᶠ[𝓝 y] val hJ ∘ L' := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact (hvalL z hz).symm
      rw [heq.mfderiv_eq]
      exact mfderiv_comp y ((contMDiff_val hJ).mdifferentiableAt (by simp))
        ((hL' y hy).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (hU.mem_nhds hy))
    let D := LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) (L' y)).toLinearMap
      (bijective_mfderiv_val hJ (L' y))
    have hD : (J.toEndomorphism (L y)).toLinearMap ∘ₗ D.toLinearMap =
        D.toLinearMap ∘ₗ
          ((ofComplexManifold E N).almostComplexStructureAt (L' y)).toLinearMap := by
      rw [almostComplexStructureAt_toLinearMap]
      ext w
      have h := (isPseudoholomorphic_iff.1 (isPseudoholomorphic_val hJ)
        (L' y)).mfderiv_apply_commute w
      rw [hvalL y hy] at h
      exact h.symm
    rw [← D.isMaximalTotallyReal_map_iff hD, ← LinearMap.range_comp]
    convert htr y hy using 2
    rw [hd]
    rfl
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
  have hchart (j : t) := exists_pos_near_of_near_chart (he j) hWo (hg.of_le (by simp)) hU (hC j)
    (hCU j) (hL'.of_le (by simp)) (fun x hx ↦ ⟨hCe j hx, by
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
    (fun x hx ↦ hψd j x hx (hψclose j x hx).1) fun x hx ↦
      ⟨(hψclose j x hx).1, (hψclose j x hx).2.1.trans_le (hη₀le j),
        (hψclose j x hx).2.2.trans_le (hη₀le j)⟩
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

end Thickening

end SymplecticGeometry

end
