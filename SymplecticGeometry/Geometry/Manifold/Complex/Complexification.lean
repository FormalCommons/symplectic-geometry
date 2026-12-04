/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Analysis.Complex.Pi
import SymplecticGeometry.Geometry.Manifold.Complex.IdentityTheorem
import SymplecticGeometry.Geometry.Manifold.IsManifold.ExtChartAt
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.PiBall
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Holomorphic extension of a real analytic map into a complex manifold

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)`, seen as a real analytic manifold modelled on
`𝓘(ℝ, E)` with the same charts (Tau Ceti's `IsManifold.restrictScalars_of_ne_zero`), and let `ι`
be finite. A map `φ : (ι → ℝ) → M` that is `C^ω` extends holomorphically to a neighbourhood of the
real points in `ι → ℂ`, and such an extension is unique. When `ι` has as many elements as the
complex dimension of `M` and the real tangent images of `φ` are maximal totally real, the extension
is a biholomorphism onto its image from a neighbourhood of the real points of a compact set on
which `φ` is injective.

## Main results

* `ContMDiffAt.exists_complexification`: a map `(ι → ℝ) → M` that is `C^ω` at `x` agrees at the
  real points of a polydisc about `x` with a map holomorphic on that polydisc.
* `MDifferentiableOn.eqOn_of_forall_real`: two holomorphic maps into a Hausdorff `M` on an open
  preconnected set `C ⊆ ι → ℂ` that contains the real part of each of its points, and that agree
  at the real points of `C`, agree on `C`.
* `ContMDiffOn.exists_complexification`: a map that is `C^ω` on an open set `U ⊆ ι → ℝ` agrees at
  the points of `U` with a map holomorphic on an open set `W ⊆ ι → ℂ` whose real points are
  exactly those of `U`.
* `MDifferentiableAt.bijective_mfderiv_of_isMaximalTotallyReal`: at a real point where the real
  tangent image of `φ` is maximal totally real, and `ι` has as many elements as the complex
  dimension of `E`, the complex differential of a holomorphic extension `Φ` is bijective.
* `MDifferentiableOn.exists_isOpen_injOn_bijective_mfderiv`: if moreover `φ` is injective on a
  compact set `K`, then `Φ` is injective, with bijective differentials, on an open neighbourhood of
  the real points of `K`.

The first is proved in a chart, from Tau Ceti's `AnalyticAt.exists_complexification_pi` applied to
the coordinates in a real basis. The second applies the identity theorem
`MDifferentiableOn.eqOn_of_preconnected_of_eventuallyEq`, with Tau Ceti's
`AnalyticAt.eventuallyEq_of_eventually_real`, read in a chart, giving a real point near which the
maps agree. The third glues the local extensions as the proof of Tau Ceti's
`AnalyticOnNhd.exists_complexification` does (its private gluing step
`exists_complexification_of_local`, there for functions into a normed space). For the fourth, the
real differential of `φ` is the complex differential of `Φ` on real vectors (Tau Ceti's
`MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply`), so the image of the
complex differential contains the tangent image and its image under `i`, which span. The fifth
applies Tau Ceti's holomorphic inverse function theorem
`MDifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv` at the real points of `K`, and
Tau Ceti's `Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 5.40.
-/

public section

open Set Metric Filter
open scoped Topology Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

section Local

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Local holomorphic extension of a real analytic map into a complex manifold.** A map
`φ : (ι → ℝ) → M` that is `C^ω` at `x`, for the real analytic structure of the complex manifold
`M`, agrees at the real points of a polydisc about `x` with a map `Φ : (ι → ℂ) → M` holomorphic on
that polydisc. -/
theorem _root_.ContMDiffAt.exists_complexification {φ : (ι → ℝ) → M} {x : ι → ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ω φ x) :
    ∃ s > (0 : ℝ), ∃ Φ : (ι → ℂ) → M,
      MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ (ball (fun i ↦ (x i : ℂ)) s) ∧
        ∀ y ∈ ball x s, Φ (fun i ↦ (y i : ℂ)) = φ y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨hcont, hg⟩ := contMDiffAt_iff_target.1 hφ
  set e := extChartAt 𝓘(ℂ, E) (φ x)
  -- `φ` read in the chart at `φ x`, which is also the real chart there
  set g : (ι → ℝ) → E := e ∘ φ
  have hga : AnalyticAt ℝ g x := (contMDiffAt_iff_contDiffAt.1 hg).analyticAt
  -- its coordinates in a real basis of `E` complexify
  let b := Module.finBasis ℝ E
  obtain ⟨r, hr, F, hF, hFg, -⟩ :=
    (b.equivFunL.analyticAt (g x) |>.comp hga).exists_complexification_pi
  let G : (ι → ℂ) → E := fun z ↦ ∑ k, F z k • (b k : E)
  have hG : AnalyticOnNhd ℂ G (ball (fun i ↦ (x i : ℂ)) r) := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun k _ ↦
      ((analyticAt_pi_iff.1 (hF z hz)) k).smul analyticAt_const
  have hGg (y : ι → ℝ) (hy : y ∈ ball x r) : G (fun i ↦ (y i : ℂ)) = g y := by
    simp only [G, hFg y hy, Function.comp_apply, Complex.coe_smul]
    exact b.sum_equivFun (g y)
  have hx : (fun i ↦ (x i : ℂ)) ∈ ball (fun i ↦ (x i : ℂ)) r := mem_ball_self hr
  -- shrink the polydisc so that `G` maps it into the chart's target, and its real points into
  -- the chart's source
  have hGt : G ⁻¹' e.target ∈ 𝓝 fun i ↦ (x i : ℂ) :=
    (hG _ hx).continuousAt.preimage_mem_nhds (by
      rw [hGg x (mem_ball_self hr)]
      exact extChartAt_target_mem_nhds (φ x))
  have hφs : φ ⁻¹' (chartAt E (φ x)).source ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (chart_source_mem_nhds E (φ x))
  obtain ⟨s₁, hs₁, hs₁t⟩ := Metric.mem_nhds_iff.1 hGt
  obtain ⟨s₂, hs₂, hs₂s⟩ := Metric.mem_nhds_iff.1 hφs
  refine ⟨min r (min s₁ s₂), lt_min hr (lt_min hs₁ hs₂), e.symm ∘ G, ?_, fun y hy ↦ ?_⟩
  · have hsub : ball (fun i ↦ (x i : ℂ)) (min r (min s₁ s₂)) ⊆ ball (fun i ↦ (x i : ℂ)) r :=
      ball_subset_ball (min_le_left _ _)
    refine (mdifferentiableOn_extChartAt_symm (x := φ x)).comp
      (fun z hz ↦ ((hG z (hsub hz)).differentiableAt.mdifferentiableAt).mdifferentiableWithinAt)
      fun z hz ↦ hs₁t (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
  · have hyr : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
    have hys : φ y ∈ (chartAt E (φ x)).source :=
      hs₂s (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)
    simp only [Function.comp_apply, hGg y hyr, g]
    exact e.left_inv (by rwa [extChartAt_source])

end Local

section Uniqueness

variable [CompleteSpace E] [IsManifold 𝓘(ℂ, E) 1 M] [T2Space M]

/-- **Uniqueness of holomorphic extensions into a complex manifold.** Two maps into a Hausdorff
complex manifold `M` that are holomorphic on an open preconnected set `C ⊆ ι → ℂ`, which contains
the real part of each of its points, and that agree at the real points of `C`, agree on `C`. -/
theorem _root_.MDifferentiableOn.eqOn_of_forall_real {Φ Ψ : (ι → ℂ) → M} {C : Set (ι → ℂ)}
    (hΦ : MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ C)
    (hΨ : MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Ψ C) (hC : IsOpen C) (hCc : IsPreconnected C)
    (hre : ∀ z ∈ C, (fun i ↦ ((z i).re : ℂ)) ∈ C)
    (h : ∀ x : ι → ℝ, (fun i ↦ (x i : ℂ)) ∈ C → Φ (fun i ↦ (x i : ℂ)) = Ψ fun i ↦ (x i : ℂ)) :
    EqOn Φ Ψ C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  -- the maps agree near the real part `a` of `z₀`, as they do in the chart at their value there
  set a : ι → ℝ := fun i ↦ (z₀ i).re
  have ha : (fun i ↦ (a i : ℂ)) ∈ C := hre z₀ hz₀
  have hCa := hC.mem_nhds ha
  have hsrc := chart_source_mem_nhds E (Φ fun i ↦ (a i : ℂ))
  have hcont : Continuous fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ) :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  refine hΦ.eqOn_of_preconnected_of_eventuallyEq hΨ hC hCc ha
    (Filter.EventuallyEq.of_extChartAt_comp
      ((hΦ.mdifferentiableAt hCa).continuousAt.preimage_mem_nhds hsrc)
      ((hΨ.mdifferentiableAt hCa).continuousAt.preimage_mem_nhds (h a ha ▸ hsrc))
      ((hΦ.analyticAt_extChartAt_comp hCa (mem_chart_source E _)).eventuallyEq_of_eventually_real
        (hΨ.analyticAt_extChartAt_comp hCa (h a ha ▸ mem_chart_source E _)) ?_))
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hCa] with y hy
  simp only [Function.comp_apply, h y hy]

end Uniqueness

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- **Holomorphic extension of a real analytic map into a complex manifold.** A map
`φ : (ι → ℝ) → M` into a Hausdorff complex manifold that is `C^ω` on an open set `U`, for the real
analytic structure of `M`, agrees at the points of `U` with a map `Φ : (ι → ℂ) → M` that is
holomorphic on an open set `W ⊆ ι → ℂ` whose real points are exactly those of `U`. -/
theorem _root_.ContMDiffOn.exists_complexification {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)}
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ω φ U) (hU : IsOpen U) :
    ∃ W : Set (ι → ℂ), IsOpen W ∧ (∀ x : ι → ℝ, (fun i ↦ (x i : ℂ)) ∈ W ↔ x ∈ U) ∧
      ∃ Φ : (ι → ℂ) → M, MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ W ∧
        ∀ x ∈ U, Φ (fun i ↦ (x i : ℂ)) = φ x := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : Nonempty M := ⟨φ 0⟩
  -- local extensions on polydiscs about the points of `U`, whose real points lie in `U`
  have hloc (x : U) : ∃ r > (0 : ℝ), ball (x : ι → ℝ) r ⊆ U ∧ ∃ Φ : (ι → ℂ) → M,
      MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ (ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) r) ∧
        ∀ y ∈ ball (x : ι → ℝ) r, Φ (fun i ↦ (y i : ℂ)) = φ y := by
    obtain ⟨r, hr, Φ, hΦ, hΦφ⟩ :=
      (hφ.contMDiffAt (hU.mem_nhds x.property)).exists_complexification
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x x.property
    exact ⟨min r ε, lt_min hr hε, (ball_subset_ball (min_le_right _ _)).trans hεU, Φ,
      hΦ.mono (ball_subset_ball (min_le_left _ _)),
      fun y hy ↦ hΦφ y (ball_subset_ball (min_le_left _ _) hy)⟩
  choose r hr hrU Φ hΦ hΦφ using hloc
  -- two local extensions agree on the intersection of their polydiscs
  have hagree (x y : U) : EqOn (Φ x) (Φ y)
      (ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) (r x) ∩ ball (fun i ↦ ((y : ι → ℝ) i : ℂ)) (r y)) := by
    refine (hΦ x).mono inter_subset_left |>.eqOn_of_forall_real
      ((hΦ y).mono inter_subset_right) (isOpen_ball.inter isOpen_ball)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (fun z hz ↦ ⟨Complex.pi_ofReal_re_mem_ball hz.1, Complex.pi_ofReal_re_mem_ball hz.2⟩)
      fun v hv ↦ ?_
    have hvx := Complex.pi_re_mem_ball hv.1
    have hvy := Complex.pi_re_mem_ball hv.2
    simp only [Complex.ofReal_re] at hvx hvy
    rw [hΦφ x v hvx, hΦφ y v hvy]
  set W := ⋃ x : U, ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) (r x)
  -- the glued extension, using any polydisc containing the point
  let G : (ι → ℂ) → M := fun z ↦
    if h : z ∈ W then Φ (mem_iUnion.1 h).choose z else Classical.arbitrary M
  have hG (x : U) {z : ι → ℂ} (hz : z ∈ ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) (r x)) :
      G z = Φ x z := by
    have h : z ∈ W := mem_iUnion.2 ⟨x, hz⟩
    simp only [G, h, ↓reduceDIte]
    exact hagree _ _ ⟨(mem_iUnion.1 h).choose_spec, hz⟩
  refine ⟨W, isOpen_iUnion fun _ ↦ isOpen_ball,
    fun _ ↦ Complex.pi_ofReal_mem_iUnion_ball_iff hr hrU, G, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hz
    exact ((hΦ x z hx).mdifferentiableAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hx) fun z' hz' ↦ hG x hz')
      |>.mdifferentiableWithinAt
  · rw [hG ⟨x, hx⟩ (mem_ball_self (hr _)), hΦφ ⟨x, hx⟩ x (mem_ball_self (hr _))]

omit [T2Space M] in
/-- **The differential of a holomorphic extension at a totally real point.** Let `Φ` be
holomorphic at the real point of `x` and agree with `φ` at the real points near `x`, let `ι` have
as many elements as the complex dimension of `E`, and let the image of the real differential of
`φ` at `x` be maximal totally real for the complex structure of `M`. Then the complex differential
of `Φ` at the real point of `x` is bijective. -/
theorem _root_.MDifferentiableAt.bijective_mfderiv_of_isMaximalTotallyReal
    {φ : (ι → ℝ) → M} {Φ : (ι → ℂ) → M} {x : ι → ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ fun i ↦ (x i : ℂ))
    (hΦφ : φ =ᶠ[𝓝 x] fun y ↦ Φ fun i ↦ (y i : ℂ))
    (hcard : Fintype.card ι = Module.finrank ℂ E)
    (htr : TauCeti.IsMaximalTotallyReal
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
        (φ x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap)) :
    Function.Bijective (mfderiv 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ fun i ↦ (x i : ℂ)) := by
  set D : (ι → ℂ) →L[ℂ] E := mfderiv 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ fun i ↦ (x i : ℂ)
  let u := Complex.piOfRealCLM ι
  have hu (y : ι → ℝ) : u y = fun i ↦ (y i : ℂ) := Complex.piOfRealCLM_apply y
  -- the real derivative of `φ` is that of `Φ` along the real points
  have hR : MDifferentiableAt 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E) Φ (u x) := by
    simpa only [modelWithCornersSelf_restrictScalars, hu] using hΦ.restrictScalars ℝ
  have hD (v : ι → ℝ) : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x v = D (u v) := by
    have hcomp : (fun y : ι → ℝ ↦ Φ fun i ↦ (y i : ℂ)) = Φ ∘ u := by
      ext y; simp [hu]
    rw [hΦφ.mfderiv_eq, hcomp, mfderiv_comp_continuousLinearMap u hR]
    have h := hΦ.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (u v)
    rw [← hu x] at h
    exact h.trans (by rw [hu x]; rfl)
  set L : (ι → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x
  have hJ : TauCeti.IsMaximalTotallyReal (Complex.I • ContinuousLinearMap.id ℝ E).toLinearMap
      (LinearMap.range L.toLinearMap) := by
    rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at htr
    -- `htr` states this with the module instances of the tangent spaces, which are `E`'s
    exact htr
  have hsurj : Function.Surjective D := by
    intro w
    obtain ⟨⟨⟨a, v₁, rfl⟩, ⟨b, ⟨b', ⟨v₂, rfl⟩, rfl⟩⟩⟩, rfl, -⟩ := hJ.existsUnique_add w
    refine ⟨u v₁ + Complex.I • u v₂, ?_⟩
    simp only [map_add, map_smul, ContinuousLinearMap.coe_coe, smul_apply,
      ContinuousLinearMap.id_apply]
    rw [← hD, ← hD]
    -- the two sides differ only in the module instances of the tangent spaces, which are `E`'s
    rfl
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  simp [hcard]

/-- **A holomorphic extension is biholomorphic near a compact totally real set.** Let `Φ` be
holomorphic on an open set `W ⊆ ι → ℂ` and agree with `φ` at the real points of an open set
`U ⊆ ι → ℝ`, all of which lie in `W`, and let `ι` have as many elements as the complex dimension of
`E`. If `K ⊆ U` is compact, `φ` is injective on `K`, and the image of the real differential of `φ`
at each point of `K` is maximal totally real for the complex structure of `M`, then there is an
open `V ⊆ W` containing the real points of `K` on which `Φ` is injective with bijective complex
differentials. By `MDifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv`, `Φ` is then a
biholomorphism from `V` onto its image, which is open. -/
theorem _root_.MDifferentiableOn.exists_isOpen_injOn_bijective_mfderiv
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} {W : Set (ι → ℂ)} {Φ : (ι → ℂ) → M}
    (hΦ : MDifferentiableOn 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ W) (hW : IsOpen W) (hU : IsOpen U)
    (hUW : ∀ x ∈ U, (fun i ↦ (x i : ℂ)) ∈ W) (hΦφ : ∀ x ∈ U, Φ (fun i ↦ (x i : ℂ)) = φ x)
    (hcard : Fintype.card ι = Module.finrank ℂ E) {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hinj : InjOn φ K)
    (htr : ∀ x ∈ K, TauCeti.IsMaximalTotallyReal
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
        (φ x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap)) :
    ∃ V : Set (ι → ℂ), IsOpen V ∧ V ⊆ W ∧ (∀ x ∈ K, (fun i ↦ (x i : ℂ)) ∈ V) ∧ InjOn Φ V ∧
      ∀ z ∈ V, Function.Bijective (mfderiv 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ z) := by
  have hcont : Continuous fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ) :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  -- `Φ` is injective on the real points of `K`, and a local biholomorphism at each of them
  have hinj' : InjOn Φ ((fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ)) '' K) :=
    (hinj.congr fun x hx ↦ (hΦφ x (hKU hx)).symm).image_of_comp
  have hloc : ∀ z ∈ (fun y : ι → ℝ ↦ fun i ↦ (y i : ℂ)) '' K,
      IsLocalDiffeomorphAt 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) 1 Φ z := by
    rintro _ ⟨x, hx, rfl⟩
    have hWx := hW.mem_nhds (hUW x (hKU hx))
    refine hΦ.isLocalDiffeomorphAt_of_bijective_mfderiv hWx
      ((hΦ.mdifferentiableAt hWx).bijective_mfderiv_of_isMaximalTotallyReal ?_ hcard (htr x hx))
    filter_upwards [hU.mem_nhds (hKU hx)] with y hy using (hΦφ y hy).symm
  obtain ⟨V, hVo, hKV, hVinj, hVloc⟩ :=
    hinj'.exists_isOpen_superset_isLocalDiffeomorphOn (hK.image hcont) hloc
  refine ⟨V ∩ W, hVo.inter hW, inter_subset_right,
    fun x hx ↦ ⟨hKV (mem_image_of_mem _ hx), hUW x (hKU hx)⟩, hVinj.mono inter_subset_left,
    fun z hz ↦ ?_⟩
  exact (hΦ.isLocalDiffeomorphAt_iff_bijective_mfderiv (hW.mem_nhds hz.2) one_ne_zero).1
    (hVloc ⟨z, hz.1⟩)

end SymplecticGeometry

end
