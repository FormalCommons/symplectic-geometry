/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.Analysis.Analytic.HeatApproximation
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.RealPoints
import SymplecticGeometry.Analysis.Complex.Pi
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.HolomorphicApproximation
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.HolomorphicChart
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Stability
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import TauCeti.LinearAlgebra.TotallyReal.Finrank
import TauCeti.Topology.Compactness.Normed

/-!
# Real analytic approximation of a totally real map into a complex manifold

Let `M` be a Hausdorff, second countable complex manifold of complex dimension `n`, and
`φ : ℝⁿ → M` smooth and injective on an open set `U`, with maximal totally real tangent images.
Closeness of maps into `M` is measured, as for a basic neighbourhood of `φ` in the compact-open
`C¹` topology, in finitely many holomorphic charts `e j` on compact sets `C j ⊆ U` that `φ` maps
into their sources. This file approximates `φ` within any `ε` in this sense by a map `ψ` that is
real analytic on an open set containing every `C j`, injective on their union, and still has
maximal totally real tangent images there (`ContMDiffOn.exists_contMDiffOn_omega_near`).

## The argument

Let `K` be the union of the `C j`, and `K ⊆ interior K'`, `K' ⊆ interior K''`, `K'' ⊆ U`
compact.

* Holomorphic approximation on a totally real set (`ContMDiffOn.exists_mdifferentiableOn_near`)
  of the coordinates `x ↦ (x i : ℂ)` along `φ` on `K''` gives `G : M → ℂⁿ`, holomorphic near
  `φ '' K''`, with `G ∘ φ` close in `C¹` to the inclusion of the real points.
* Such a `G` is a holomorphic chart near `φ '' K'`
  (`MDifferentiableOn.exists_pos_injOn_of_near`): injective with bijective differential on an
  open `V'`, so that its inverse `g` on `G '' V'` is holomorphic
  (`IsLocalDiffeomorphOn.contMDiffOn_invFunOn`), hence real analytic.
* Heat kernel smoothing (`ContDiffOn.exists_analyticOnNhd_pi_near`) gives a real analytic `T`
  close in `C¹` to `G ∘ φ` on `K'`, and `ψ = g ∘ T`. Uniform continuity of `e j ∘ g` and of its
  derivative near the compact `(G ∘ φ) '' C j` turns the closeness of `T` to `G ∘ φ` into that of
  `ψ` to `φ = g ∘ G ∘ φ`.
* Total reality of `ψ` on the union of the `C j` is its stability under `C¹`-small changes
  (`ContMDiffOn.exists_pos_isMaximalTotallyReal_of_near`); it holds near that union since it is
  an open condition
  (`TauCeti.ContMDiffAlmostComplexStructure.eventually_nhdsSet_isMaximalTotallyReal_range_mfderiv`).
  `T`, being close to the inclusion of the real points, is injective on `K`
  (`SymplecticGeometry.injOn_of_hasFDerivAt_of_norm_sub_ofReal_le`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 5.53.
-/

public section

open Set Metric Filter Function Module TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {ι E M : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The coordinates of a map into `ι → ℂ` holomorphic near `φ '' K`, each `C¹`-close along `φ` on
`K` to the corresponding coordinate `x ↦ (x i : ℂ)` of the real points within `σ / 2`, assemble
into a map holomorphic near `φ '' K` that is `C¹`-close along `φ` within `σ` to the inclusion of
the real points. -/
private theorem exists_pi_near_piOfRealCLM {φ : (ι → ℝ) → M} {K U : Set (ι → ℝ)}
    (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) (hKU : K ⊆ U) {σ : ℝ}
    (hσ : 0 < σ)
    (h : ∀ i : ι, ∃ V, IsOpen V ∧ φ '' K ⊆ V ∧ ∃ F : M → ℂ,
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) F V ∧ ∀ x ∈ K, ‖F (φ x) - (x i : ℂ)‖ < σ / 2 ∧
        ‖fderiv ℝ (F ∘ φ) x - fderiv ℝ (fun x : ι → ℝ ↦ (x i : ℂ)) x‖ < σ / 2) :
    ∃ V, IsOpen V ∧ φ '' K ⊆ V ∧ ∃ G : M → ι → ℂ,
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G V ∧ ∀ x ∈ K,
        ‖G (φ x) - Complex.piOfRealCLM ι x‖ < σ ∧
        ‖fderiv ℝ (G ∘ φ) x - Complex.piOfRealCLM ι‖ < σ := by
  choose V hV hφV F hF hFK using h
  refine ⟨⋂ i, V i, isOpen_iInter_of_finite hV, subset_iInter hφV, fun p i ↦ F i p,
    mdifferentiableOn_pi_space_iff.2 fun i ↦ (hF i).mono (iInter_subset _ i), fun x hx ↦ ?_⟩
  have hhalf : σ / 2 < σ := half_lt_self hσ
  have hdi (i : ι) : DifferentiableAt ℝ (F i ∘ φ) x := by
    have hFa : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (F i) (φ x) :=
      ((hF i) _ (hφV i ⟨x, hx, rfl⟩)).mdifferentiableAt ((hV i).mem_nhds (hφV i ⟨x, hx, rfl⟩))
    have hGR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (F i) (φ x) := by
      simpa only [modelWithCornersSelf_restrictScalars] using hFa.restrictScalars ℝ
    exact mdifferentiableAt_iff_differentiableAt.1 (hGR.comp x
      ((hφ.mdifferentiableOn (by simp) x (hKU hx)).mdifferentiableAt
        (hU.mem_nhds (hKU hx))))
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i ↦ ?_) |>.trans_lt hhalf
    simpa [Complex.piOfRealCLM_apply] using ((hFK i x hx).1).le
  · have hfd : fderiv ℝ ((fun p i ↦ F i p) ∘ φ) x =
        ContinuousLinearMap.pi fun i ↦ fderiv ℝ (F i ∘ φ) x :=
      fderiv_pi (φ := fun i y ↦ F i (φ y)) hdi
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans_lt hhalf
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hfi : fderiv ℝ (fun x : ι → ℝ ↦ (x i : ℂ)) x =
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) :=
      have he : (fun x : ι → ℝ ↦ (x i : ℂ)) =
          ⇑(Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)) := by
        ext; simp
      he ▸ ContinuousLinearMap.fderiv _
    have := ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hFK i x hx).2.le (norm_nonneg v)))
    rw [hfi] at this
    simpa [hfd, Complex.piOfRealCLM_apply] using this

omit [FiniteDimensional ℂ E] in
/-- Let `g : (ι → ℂ) → M` be `C¹` on an open `W`, `e` a holomorphic chart, and `a` a map
differentiable at the points of a compact `C`, with values in `W` there, derivative at most `B`
in norm, and `φ = g ∘ a` near each point of `C`, where `φ` maps `C` into the source of `e`. For
every `ε > 0` there is `η > 0` such that, for every differentiable `T` within `η` of `a` in value
and derivative at a point `x` of `C`, `g (T x)` lies in the source of `e`, and `e ∘ g ∘ T` and its
derivative at `x` are within `ε` of `e ∘ φ` and its derivative. -/
private theorem exists_pos_near_comp {g : (ι → ℂ) → M} {W : Set (ι → ℂ)} (hWo : IsOpen W)
    (hg : ContMDiffOn 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E) 1 g W) {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) {φ : (ι → ℝ) → M} {a : (ι → ℝ) → ι → ℂ} {C : Set (ι → ℝ)}
    (hC : IsCompact C) (hac : ContinuousOn a C) (hda : ∀ x ∈ C, DifferentiableAt ℝ a x)
    {B : ℝ} (hB : 0 ≤ B) (hDa : ∀ x ∈ C, ‖fderiv ℝ a x‖ ≤ B) (haW : MapsTo a C W)
    (hφa : ∀ x ∈ C, φ =ᶠ[𝓝 x] g ∘ a) (hφe : MapsTo φ C e.source) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ T : (ι → ℝ) → ι → ℂ, Differentiable ℝ T →
      ∀ x ∈ C, ‖T x - a x‖ < η → ‖fderiv ℝ T x - fderiv ℝ a x‖ < η →
        g (T x) ∈ e.source ∧ ‖e (g (T x)) - e (φ x)‖ < ε ∧
        ‖fderiv ℝ (e ∘ (g ∘ T)) x - fderiv ℝ (e ∘ φ) x‖ < ε := by
  set Wj := W ∩ g ⁻¹' e.source
  have hWj : IsOpen Wj := hg.continuousOn.isOpen_inter_preimage hWo e.open_source
  set h := e ∘ g
  have hh : ContDiffOn ℝ 1 h Wj := contMDiffOn_iff_contDiffOn.1 <|
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1)
      he)).comp (hg.mono inter_subset_left) fun _ hy ↦ hy.2
  have hgaφ (x) (hx : x ∈ C) : g (a x) = φ x := ((hφa x hx).eq_of_nhds).symm
  have hQj : a '' C ⊆ Wj := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨haW hx, ?_⟩
    rw [mem_preimage, hgaφ x hx]
    exact hφe hx
  have hhc : ContinuousOn (fderiv ℝ h) Wj := hh.continuousOn_fderiv_of_isOpen hWj le_rfl
  obtain ⟨rj, hrj, hrjW⟩ := (hC.image_of_continuousOn hac).exists_thickening_subset_open
    hWj hQj
  obtain ⟨δ₁, hδ₁, hδ₁h⟩ := hC.exists_pos_forall_norm_sub_le hac (Φ := fun q ↦ h q.2)
    (fun p hp ↦ ContinuousAt.comp (g := h) (f := Prod.snd) (x := (p, a p))
      (hh.continuousOn.continuousAt (hWj.mem_nhds (hQj ⟨p, hp, rfl⟩))) continuousAt_snd)
    (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂h⟩ := hC.exists_pos_forall_norm_sub_le hac
    (Φ := fun q ↦ fderiv ℝ h q.2)
    (fun p hp ↦ ContinuousAt.comp (g := fderiv ℝ h) (f := Prod.snd) (x := (p, a p))
      (hhc.continuousAt (hWj.mem_nhds (hQj ⟨p, hp, rfl⟩))) continuousAt_snd)
    (show 0 < ε / (4 * (B + 1)) by positivity)
  obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn (f := fun x ↦ fderiv ℝ h (a x))
    (hhc.comp hac fun x hx ↦ hQj ⟨x, hx, rfl⟩)
  refine ⟨min (min δ₁ δ₂) (min rj (min 1 (ε / (4 * (|A| + 1))))), by positivity,
    fun T hT x hx hTx hDTx ↦ ?_⟩
  have hTxW : T x ∈ Wj := hrjW <| mem_thickening_iff.2
    ⟨a x, ⟨x, hx, rfl⟩, by
      rw [dist_eq_norm]
      exact hTx.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hd1 : ‖T x - a x‖ ≤ δ₁ := hTx.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd2 : ‖T x - a x‖ ≤ δ₂ := hTx.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hDT1 : ‖fderiv ℝ T x - fderiv ℝ a x‖ ≤ 1 :=
    hDTx.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hDT2 : ‖fderiv ℝ T x - fderiv ℝ a x‖ ≤ ε / (4 * (|A| + 1)) :=
    hDTx.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hTxW.2, ?_, ?_⟩
  · rw [← hgaφ x hx]
    exact (hδ₁h x hx _ hd1).trans_lt (half_lt_self hε)
  -- `e ∘ φ` is `h ∘ a` near `x`, and `e ∘ (g ∘ T)` is `h ∘ T`
  have hdh (y) (hy : y ∈ Wj) : DifferentiableAt ℝ h y :=
    (hh.differentiableOn one_ne_zero y hy).differentiableAt (hWj.mem_nhds hy)
  rw [((hφa x hx).fun_comp e).fderiv_eq, ← comp_assoc, ← comp_assoc,
    fderiv_comp x (hdh _ hTxW) (hT x), fderiv_comp x (hdh _ (hQj ⟨x, hx, rfl⟩)) (hda x hx)]
  have hsplit : fderiv ℝ h (T x) ∘L fderiv ℝ T x - fderiv ℝ h (a x) ∘L fderiv ℝ a x =
      (fderiv ℝ h (T x) - fderiv ℝ h (a x)) ∘L fderiv ℝ T x +
        fderiv ℝ h (a x) ∘L (fderiv ℝ T x - fderiv ℝ a x) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  have hDT : ‖fderiv ℝ T x‖ ≤ B + 1 := by
    linarith [norm_le_insert' (fderiv ℝ T x) (fderiv ℝ a x), hDa x hx]
  have h1 := hδ₂h x hx _ hd2
  have h2 : ‖fderiv ℝ h (a x)‖ ≤ |A| := (hA x hx).trans (le_abs_self A)
  have h3 : |A| * (ε / (4 * (|A| + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg A]
  have h4 : ε / (4 * (B + 1)) * (B + 1) = ε / 4 := by field_simp
  rw [hsplit]
  calc _ ≤ ‖fderiv ℝ h (T x) - fderiv ℝ h (a x)‖ * ‖fderiv ℝ T x‖ +
        ‖fderiv ℝ h (a x)‖ * ‖fderiv ℝ T x - fderiv ℝ a x‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ ε / (4 * (B + 1)) * (B + 1) + |A| * (ε / (4 * (|A| + 1))) := by gcongr
    _ < ε := by linarith

variable [T2Space M]

/-- **Real analytic approximation into a complex manifold.** Let `M` be a Hausdorff, second
countable complex manifold whose complex dimension is `n = Fintype.card ι`, and `φ : ℝⁿ → M`
smooth and injective on an open set `U`, with maximal totally real tangent images at the points of
`U`. Let `e j`, for `j` in a finite type, be holomorphic charts of `M`, and `C j ⊆ U` compact
sets that `φ` maps into the sources of the `e j`. For every `ε > 0` there are an open `U' ⊆ U`
containing every `C j` and a map `ψ`, real analytic on `U'` and injective on the union of the
`C j`, with maximal totally real tangent images at the points of that union, such that at every
point `x` of each `C j`, `ψ x` lies in the source of `e j`, and `e j ∘ ψ` and its derivative at
`x` are within `ε` of `e j ∘ φ` and its derivative. -/
theorem _root_.ContMDiffOn.exists_contMDiffOn_omega_near [SecondCountableTopology M]
    (hcard : Fintype.card ι = finrank ℂ E) {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) (hinj : InjOn φ U)
    (htr : ∀ x ∈ U, IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap))
    {J : Type*} [Finite J] {e : J → OpenPartialHomeomorph M E} (he : ∀ j, e j ∈ atlas E M)
    {C : J → Set (ι → ℝ)} (hC : ∀ j, IsCompact (C j)) (hCU : ∀ j, C j ⊆ U)
    (hφe : ∀ j, MapsTo φ (C j) (e j).source) {ε : ℝ} (hε : 0 < ε) :
    ∃ U', IsOpen U' ∧ U' ⊆ U ∧ (⋃ j, C j) ⊆ U' ∧ ∃ ψ : (ι → ℝ) → M,
      ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ω ψ U' ∧ InjOn ψ (⋃ j, C j) ∧
      (∀ j, ∀ x ∈ C j, ψ x ∈ (e j).source ∧ ‖e j (ψ x) - e j (φ x)‖ < ε ∧
        ‖fderiv ℝ (e j ∘ ψ) x - fderiv ℝ (e j ∘ φ) x‖ < ε) ∧
      ∀ x ∈ U', IsMaximalTotallyReal
        ((ofComplexManifold E M).almostComplexStructureAt (ψ x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ψ x).toLinearMap) := by
  set K := ⋃ j, C j
  have hK : IsCompact K := isCompact_iUnion hC
  have hKU : K ⊆ U := iUnion_subset hCU
  have hCK (j) : C j ⊆ K := subset_iUnion C j
  rcases K.eq_empty_or_nonempty with hK0 | ⟨x₀, -⟩
  · have hC0 (j) : C j = ∅ := subset_empty_iff.1 (hK0 ▸ hCK j)
    refine ⟨∅, isOpen_empty, empty_subset _, hK0.le, φ, contMDiffOn_empty, ?_, ?_, ?_⟩
    · rw [hK0]; exact injOn_empty _
    · intro j x hx; simp [hC0 j] at hx
    · intro x hx; exact absurd hx (notMem_empty x)
  have : Nonempty M := ⟨φ x₀⟩
  -- compact neighbourhoods `K ⊆ interior K'`, `K' ⊆ interior K''`, `K'' ⊆ U`
  obtain ⟨K'', hK''c, hKK'', hK''U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K', hK'c, hKK', hK'K''⟩ := exists_compact_between hK isOpen_interior hKK''
  have hK'U : K' ⊆ U := hK'K''.trans (interior_subset.trans hK''U)
  have hCK' (j) : C j ⊆ interior K' := (hCK j).trans hKK'
  -- the radius of stability of total reality
  obtain ⟨ε₁, hε₁, hstab⟩ := (hφ.of_le (by simp)).exists_pos_isMaximalTotallyReal_of_near
    (by rw [finrank_fintype_fun_eq_card, hcard]) he hC hU hCU hφe
    (fun j x hx ↦ htr x (hCU j hx))
  set ε₀ := min ε ε₁
  have hε₀ : 0 < ε₀ := lt_min hε hε₁
  -- the holomorphic chart `G`
  obtain ⟨ε₂, hε₂, hchart⟩ := MDifferentiableOn.exists_pos_injOn_of_near hcard
    ((hφ.mdifferentiableOn (by simp)).mono hK''U) hK'c hK'K''
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open isOpen_interior hKK'
  set σ := min ε₂ (min (1 / 4) (δ / 4))
  have hσ : 0 < σ := by positivity
  obtain ⟨V, hVo, hφV, G, hG, hGφ⟩ := exists_pi_near_piOfRealCLM hU hφ hK''U hσ fun i ↦
    hφ.exists_mdifferentiableOn_near hcard hU hinj hK''c hK''U (fun x hx ↦ htr x (hK''U hx))
      (f := fun x ↦ (x i : ℂ))
      ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)).contDiffOn)
      (half_pos hσ)
  obtain ⟨V', hV'o, hφV', hV'V, hGinj, hGbij⟩ := hchart G V hVo hφV hG fun x hx ↦
    ⟨(hGφ x hx).1.trans_le (min_le_left _ _), (hGφ x hx).2.trans_le (min_le_left _ _)⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) ω G V' := fun y ↦
    hG.isLocalDiffeomorphAt_of_bijective_mfderiv (hVo.mem_nhds (hV'V y.property))
      (hGbij y y.property)
  -- its inverse `g`, real analytic on `W = G '' V'`
  set W := G '' V'
  have hWo : IsOpen W := hloc.isLocalHomeomorphOn.isOpen_image hV'o
  set g := invFunOn G V'
  have hgω : ContMDiffOn 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E) ω g W := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (hloc.contMDiffOn_invFunOn hV'o hGinj).restrictScalars ℝ
  have hgG (p) (hp : p ∈ V') : g (G p) = p := hGinj.leftInvOn_invFunOn hp
  have hGg (y) (hy : y ∈ W) : G (g y) = y := invFunOn_eq hy
  -- `a = G ∘ φ`, smooth near `K'`
  set a := G ∘ φ
  set Uo := U ∩ φ ⁻¹' V
  have hUo : IsOpen Uo := hφ.continuousOn.isOpen_inter_preimage hU hVo
  have ha : ContDiffOn ℝ ∞ a Uo := by
    have hGR : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ι → ℂ) ∞ G V := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        ((hG.contMDiffOn hVo (n := ∞)).restrictScalars ℝ)
    exact contMDiffOn_iff_contDiffOn.1 (hGR.comp (hφ.mono inter_subset_left) fun _ hx ↦ hx.2)
  have hK'Uo : K' ⊆ Uo := fun x hx ↦ ⟨hK'U hx, hV'V (hφV' ⟨x, hx, rfl⟩)⟩
  have haW : MapsTo a K' W := fun x hx ↦ ⟨φ x, hφV' ⟨x, hx, rfl⟩, rfl⟩
  have hac : ContinuousOn a K' := ha.continuousOn.mono hK'Uo
  have hda (x) (hx : x ∈ K') : DifferentiableAt ℝ a x :=
    (ha.differentiableOn (by simp) x (hK'Uo hx)).differentiableAt (hUo.mem_nhds (hK'Uo hx))
  have hDa (x) (hx : x ∈ K') : ‖fderiv ℝ a x - Complex.piOfRealCLM ι‖ < 1 / 4 :=
    (hGφ x (interior_subset (hK'K'' hx))).2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨r, hr, hrW⟩ := (hK'c.image_of_continuousOn hac).exists_thickening_subset_open hWo
    (image_subset_iff.2 haW)
  -- in each chart, the closeness of `T` to `a` gives that of `g ∘ T` to `φ`
  have hchartj (j : J) := exists_pos_near_comp hWo (hgω.of_le le_top) (he j) (hC j)
    (hac.mono ((hCK' j).trans interior_subset))
    (fun x hx ↦ hda x (interior_subset (hCK' j hx))) (by norm_num : (0 : ℝ) ≤ 2)
    (fun x hx ↦ by
      have hx' := interior_subset (hCK' j hx)
      linarith [norm_le_insert' (fderiv ℝ a x) (Complex.piOfRealCLM ι), hDa x hx',
        Complex.norm_piOfRealCLM_le (ι := ι)])
    (haW.mono_left ((hCK' j).trans interior_subset))
    (fun x hx ↦ by
      filter_upwards [isOpen_interior.mem_nhds (hCK' j hx)] with u hu
      exact (hgG _ (hφV' ⟨u, interior_subset hu, rfl⟩)).symm)
    (hφe j) hε₀
  choose η hη hηj using hchartj
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ η₀ > 0, ∀ j, η₀ ≤ η j := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · exact ⟨1, one_pos, fun j ↦ isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min η
      exact ⟨η j₀, hη j₀, hj₀⟩
  -- the analytic approximation `T` of `a`, and `ψ = g ∘ T`
  set η₁ := min η₀ (min r (min (1 / 4) (δ / 4)))
  have hη₁ : 0 < η₁ := by positivity
  obtain ⟨T, hTa, hT⟩ := (ha.of_le (by simp)).exists_analyticOnNhd_pi_near hUo hK'c hK'Uo hη₁
  have hTd : Differentiable ℝ T := fun x ↦ (hTa x (mem_univ x)).differentiableAt
  have hTW : MapsTo T K' W := fun x hx ↦ hrW <| mem_thickening_iff.2
    ⟨a x, ⟨x, hx, rfl⟩, by
      rw [dist_eq_norm]
      exact (hT x hx).1.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hψ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ω (g ∘ T) (interior K') :=
    hgω.comp (contMDiffOn_iff_contDiffOn.2
      ((hTa.contDiffOn uniqueDiffOn_univ).mono (subset_univ _)))
      fun x hx ↦ hTW (interior_subset hx)
  have hclose (j) (x) (hx : x ∈ C j) := hηj j T hTd x hx
    ((hT x (interior_subset (hCK' j hx))).1.trans_le ((min_le_left _ _).trans (hη₀le j)))
    ((hT x (interior_subset (hCK' j hx))).2.trans_le ((min_le_left _ _).trans (hη₀le j)))
  -- `T` is injective on `K`, being close to the inclusion of the real points
  have hTinj : InjOn T K := by
    refine injOn_of_hasFDerivAt_of_norm_sub_ofReal_le (δ := δ) (fun u _ ↦ (hTd u).hasFDerivAt)
      (fun u hu ↦ ?_) fun x hx ↦ ?_
    · have hu' : u ∈ K' := interior_subset (hδK hu)
      have h1 : ‖fderiv ℝ T u - fderiv ℝ a u‖ < 1 / 4 :=
        (hT u hu').2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))
      linarith [norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ T u) (fderiv ℝ a u)
        (Complex.piOfRealCLM ι), hDa u hu']
    · have hx' : x ∈ K' := interior_subset (hKK' hx)
      have h1 : ‖T x - a x‖ < δ / 4 :=
        (hT x hx').1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))
      have h2 : ‖a x - Complex.piOfRealCLM ι x‖ < δ / 4 :=
        (hGφ x (interior_subset (hK'K'' hx'))).1.trans_le
          ((min_le_right _ _).trans (min_le_right _ _))
      linarith [norm_sub_le_norm_sub_add_norm_sub (T x) (a x) (Complex.piOfRealCLM ι x)]
  -- total reality on `K`, by stability, and then near `K`, since it is an open condition
  have hψK : ∀ x ∈ K, IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt ((g ∘ T) x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (g ∘ T) x).toLinearMap) := by
    have := hstab (g ∘ T)
      (fun j x hx ↦ (hψ.mdifferentiableOn (by simp) x (hCK' j hx)).mdifferentiableAt
        (isOpen_interior.mem_nhds (hCK' j hx)))
      (fun j x hx ↦ (hclose j x hx).1) fun j x hx ↦ (hclose j x hx).2.2.trans_le
        (min_le_right _ _)
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact this j x hj
  have hψ1 (x) (hx : x ∈ K) : ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) 1 (g ∘ T) x :=
    ((hψ x (hKK' hx)).contMDiffAt (isOpen_interior.mem_nhds (hKK' hx))).of_le (by simp)
  have hψinj (x) (hx : x ∈ K) : Injective (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (g ∘ T) x) := by
    have h := hψK x hx
    rw [almostComplexStructureAt_toLinearMap] at h
    exact IsMaximalTotallyReal.injective_of_two_mul_finrank_eq h
      (((ofComplexManifold E M).injective _).comp Subtype.val_injective)
      (by
        have h2 : 2 * finrank ℝ (ι → ℝ) = finrank ℝ E := by
          rw [finrank_fintype_fun_eq_card, hcard, finrank_real_of_complex, mul_comm]
        -- the tangent spaces are the model spaces `ι → ℝ` and `E`
        exact h2)
  have hev := ContMDiffAlmostComplexStructure.eventually_nhdsSet_isMaximalTotallyReal_range_mfderiv
    ((ofComplexManifold E M).toContMDiff 1) hψ1 hψinj
    (by rwa [toContMDiff_almostComplexStructureAt])
  rw [toContMDiff_almostComplexStructureAt] at hev
  obtain ⟨O, hOo, hKO, hO⟩ := mem_nhdsSet_iff_exists.1 hev
  refine ⟨interior K' ∩ O, isOpen_interior.inter hOo, inter_subset_left.trans
    (interior_subset.trans hK'U), subset_inter hKK' hKO, g ∘ T, hψ.mono inter_subset_left,
    fun x hx y hy hxy ↦ hTinj hx hy ?_, fun j x hx ↦ ?_, fun x hx ↦ hO hx.2⟩
  · rw [← hGg _ (hTW (interior_subset (hKK' hx))), ← hGg _ (hTW (interior_subset (hKK' hy)))]
    exact congrArg G hxy
  · obtain ⟨h1, h2, h3⟩ := hclose j x hx
    exact ⟨h1, h2.trans_le (min_le_left _ _), h3.trans_le (min_le_left _ _)⟩

end SymplecticGeometry

end
