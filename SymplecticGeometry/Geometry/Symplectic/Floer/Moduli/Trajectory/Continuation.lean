/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Transverse
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import SymplecticGeometry.Geometry.Manifold.Transversality.IntersectionContinuation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.EssBoundary

/-!
# Continuing a transverse intersection point with a divisor along a family

Let `D ⊆ M × S¹ × Δⁿ` be a divisor with a chart at each of its points, and let
`f : P × S → M × S¹ × ℝⁿ` be a family of maps from a surface `S`, of class `C^k` (`1 ≤ k`) near
`(p₀, z₀)` and with values in `M × S¹ × Δⁿ` there. If `f (p₀, ·)` meets `D` transversally at `z₀`,
at a point that is not in the essential boundary of `D`, then the intersection point continues to
a `C^k` map `ζ` of the parameter, and `ζ p` is the only intersection point of `f (p, ·)` with `D`
near `z₀` (`SymplecticGeometry.Floer.IsTransverseAt.exists_contMDiffOn_continuation_mfderiv`). Its
derivative at `p₀` keeps `f (p, ζ p)` in `D` to first order: the derivative of `f (p₀, ·)` applied
to that of `ζ`, plus the partial derivative of `f` in `p`, lies in the kernel of the normal
coordinates of any chart of `D` at `f (p₀, z₀)` (`SymplecticGeometry.Floer.PreservesNormalAt`).

The divisor is described only by its charts, not as the image of a manifold, so the continuation
of `SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv` does not apply to it
directly. Off the essential boundary, a chart has no `extra` coordinate, so on its source a point
of `M × S¹ × Δⁿ` lies in `D` exactly when the two normal coordinates of its image vanish
(`SymplecticGeometry.Floer.DivisorChart.mem_image_iff_normalMap_eq_zero`). The intersection points
of `f (p, ·)` with `D` near `z₀` are then those of the map `g` of the normal coordinates of
`c.chart ∘ f` with the point `0` of `ℝ × ℝ`, the image of the constant map from `ℝ⁰`; the
continuation theorem applies to `g` and that map, with transversality given by
`SymplecticGeometry.Floer.isTransverseAt_iff_surjective_mfderiv`. The derivative of `g` is the
normal derivative of the chart composed with that of `f`
(`SymplecticGeometry.Floer.DivisorChart.mfderiv_normalMap_comp`), which turns the first-order
condition into membership in the kernel of `DivisorChart.normalDeriv`, for one chart and then,
by `SymplecticGeometry.Floer.DivisorChart.ker_normalDeriv_eq`, for all.

## Main results

* `SymplecticGeometry.Floer.IsTransverseAt.exists_contMDiffOn_continuation_mfderiv`: the `C^k`
  continuation of a transverse intersection point with `D` off its essential boundary, with its
  first-order condition.
* `SymplecticGeometry.Floer.IsTransverseAt.exists_contMDiffAt_continuation_of_isOpenMap`: the
  same, with the intersection points read through an open map, near the image of `z₀`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.2 for the continuation of transverse intersection
  points with the divisors, and §10 for the divisors of the thickening data of Floer trajectories.
-/

public section

open Set Filter Module
open scoped Manifold Topology ContDiff

namespace SymplecticGeometry.Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
  {D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))}

variable {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {E_S H_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [TopologicalSpace H_S]
  {I_S : ModelWithCorners ℝ E_S H_S} {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]

/-- **Continuing a transverse intersection point with a divisor.** Let `D ⊆ M × S¹ × Δⁿ` have a
chart at each of its points, let `S` be a manifold of dimension `2` and `P` a manifold whose model
space is complete, let `1 ≤ k ≤ ∞`, and let `f : P × S → M × S¹ × ℝⁿ` be of class `C^k` near
`(p₀, z₀)`, with values in `M × S¹ × Δⁿ` near `(p₀, z₀)`, where `p₀` and `z₀` are interior
points. Suppose that `f (p₀, z₀)` lies in `D` but not in its essential boundary, and that
`f (p₀, ·)` is transverse to `D` at `z₀`. Then for every neighbourhood `U` of `p₀` there are an
open neighbourhood `V ⊆ U` of `p₀`, a neighbourhood `W` of `z₀` and a map `ζ : P → S`, of class
`C^k` on `V`, with `ζ p₀ = z₀`, such that for `p ∈ V` the point `ζ p` is the only `z ∈ W` with
`f (p, z) ∈ D`. Moreover, for every tangent vector `v` of `P` at `p₀`, the derivative of `ζ` along
`v` keeps the normal coordinates to first order (`PreservesNormalAt`) against the partial
derivative of `f` in `p` at `(p₀, z₀)` along `v`: for every chart `c` of `D` whose source contains
`f (p₀, z₀)`, the derivative of `f (p₀, ·)` at `z₀` applied to the first, plus the second, lies in
the kernel of the normal coordinates of `c` at `f (p₀, z₀)`.

The continuation comes from the implicit function theorem, read through a chart of the divisor:
`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv` applies to the normal
coordinates of the chart composed with `f`. The point `f (p₀, z₀)` must be off the essential
boundary: there the divisor has a boundary of its own, given by the `extra` coordinate of its
charts, through which the intersection point can leave `D`. -/
theorem IsTransverseAt.exists_contMDiffOn_continuation_mfderiv {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hk' : k ≤ ∞) [CompleteSpace EP] [IsManifold IP k P] [IsManifold I_S k S]
    (hD : IsDivisorModel I D)
    {f : P × S → M × AddCircle (1 : ℝ) × (Fin n → ℝ)} {p₀ : P} {z₀ : S}
    (htr : IsTransverseAt I_S I D (fun z ↦ f (p₀, z)) z₀)
    (hf : ∀ᶠ q in 𝓝 (p₀, z₀),
      ContMDiffAt (IP.prod I_S) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) k f q)
    (hfr : ∀ᶠ q in 𝓝 (p₀, z₀), f q ∈ range (simplexIncl M n))
    (hp₀ : IP.IsInteriorPoint p₀) (hz₀ : I_S.IsInteriorPoint z₀) (hS : finrank ℝ E_S = 2)
    (hmem : f (p₀, z₀) ∈ simplexIncl M n '' D)
    (hess : f (p₀, z₀) ∉ simplexIncl M n '' essBoundary I D) :
    ∀ U ∈ 𝓝 p₀, ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ∃ W ∈ 𝓝 z₀, ∃ ζ : P → S,
      ζ p₀ = z₀ ∧ ContMDiffOn IP I_S k ζ V ∧
      (∀ p ∈ V, ζ p ∈ W ∧ f (p, ζ p) ∈ simplexIncl M n '' D ∧
        ∀ z ∈ W, f (p, z) ∈ simplexIncl M n '' D → z = ζ p) ∧
      ∀ v : TangentSpace IP p₀, PreservesNormalAt I_S I D (fun z ↦ f (p₀, z)) z₀
        (mfderiv IP I_S ζ p₀ v)
        (mfderiv IP (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (fun p ↦ f (p, z₀)) p₀ v) := by
  have : FiniteDimensional ℝ E_S := Module.finite_of_finrank_eq_succ hS
  intro U hU
  obtain ⟨q₀, hq₀D, hq₀⟩ := hmem
  obtain ⟨c⟩ := isDivisorModel_iff.1 hD q₀ hq₀D
  -- the chart at `q₀` has no `extra` coordinate, since `q₀` is off the essential boundary
  have hextra : c.model.extra = none := by
    rw [← Option.not_isSome_iff_eq_none, ← c.mem_essBoundary_iff_isSome]
    exact fun h ↦ hess ⟨q₀, h, hq₀⟩
  have hsrc₀ : f (p₀, z₀) ∈ c.chart.source := hq₀ ▸ c.mem_source
  have hsrc : ∀ᶠ q in 𝓝 (p₀, z₀), f q ∈ c.chart.source :=
    hf.self_of_nhds.continuousAt.preimage_mem_nhds (c.chart.open_source.mem_nhds hsrc₀)
  -- the normal coordinates of `f` read in the chart, and the point `0` of `ℝ × ℝ` as the image of
  -- the constant map from `ℝ⁰`
  set g : P × S → ℝ × ℝ := c.model.normalMap ∘ c.chart ∘ f
  set ι : (Fin 0 → ℝ) → ℝ × ℝ := fun _ ↦ 0
  have hgs : ∀ᶠ q in 𝓝 (p₀, z₀), ContMDiffAt (IP.prod I_S) 𝓘(ℝ, ℝ × ℝ) k g q := by
    filter_upwards [hf, hsrc] with q hq hqs
    exact c.model.normalMap.contMDiff.contMDiffAt.comp q
      (((c.contMDiffOn_chart.of_le hk').contMDiffAt (c.chart.open_source.mem_nhds hqs)).comp q hq)
  have hg₀ : g (p₀, z₀) = ι 0 :=
    (c.mem_image_iff_normalMap_eq_zero hextra hsrc₀ (hq₀ ▸ mem_range_self _)).1 ⟨q₀, hq₀D, hq₀⟩
  have hfd : MDifferentiableAt (IP.prod I_S) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) f (p₀, z₀) :=
    hf.self_of_nhds.mdifferentiableAt (by rintro rfl; simp at hk)
  have hfz : MDifferentiableAt I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (fun z ↦ f (p₀, z)) z₀ :=
    hfd.comp z₀ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hfp : MDifferentiableAt IP (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (fun p ↦ f (p, z₀)) p₀ :=
    hfd.comp p₀ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have htr' : LinearMap.range
        (mfderiv I_S 𝓘(ℝ, ℝ × ℝ) (fun z ↦ g (p₀, z)) z₀ : E_S →L[ℝ] ℝ × ℝ).toLinearMap ⊔
      LinearMap.range
        (mfderiv 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ × ℝ) ι 0 : (Fin 0 → ℝ) →L[ℝ] ℝ × ℝ).toLinearMap = ⊤ := by
    refine eq_top_iff.2 (le_sup_of_le_left (LinearMap.range_eq_top.2 ?_).ge)
    exact (isTransverseAt_iff_surjective_mfderiv (f := fun z ↦ f (p₀, z))
      ⟨q₀, hq₀D, hq₀⟩ c hsrc₀ hfz).1 htr
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hsrc.and hfr)
  obtain ⟨V, hVo, hp₀V, hVU, W, hW, ζ, hζ₀, hζ, hζV, hder⟩ :=
    exists_contMDiffOn_mem_range_continuation_mfderiv (Topology.IsInducing.of_subsingleton ι)
      (Eventually.of_forall fun _ ↦ contMDiffAt_const) hg₀ hgs hk hp₀ hz₀
      BoundarylessManifold.isInteriorPoint htr' (by simp [hS]) (U ∩ A) (inter_mem hU hA)
  -- on `A ×ˢ B`, a point of `M × S¹ × Δⁿ` lies in `D` exactly when `g` vanishes there
  have hiff : ∀ p ∈ A, ∀ z ∈ B, f (p, z) ∈ simplexIncl M n '' D ↔ g (p, z) ∈ range ι :=
    fun p hp z hz ↦ (c.mem_image_iff_normalMap_eq_zero hextra (hAB ⟨hp, hz⟩).1
      (hAB ⟨hp, hz⟩).2).trans ⟨fun h ↦ ⟨0, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  refine ⟨V ∩ ζ ⁻¹' interior B, hζ.continuousOn.isOpen_inter_preimage hVo isOpen_interior,
    ⟨hp₀V, by rw [mem_preimage, hζ₀]; exact mem_interior_iff_mem_nhds.2 hB⟩,
    fun p hp ↦ (hVU hp.1).1, W ∩ B, inter_mem hW hB, ζ, hζ₀, hζ.mono inter_subset_left,
    fun p ⟨hpV, hpB⟩ ↦ ?_, fun v ↦ preservesNormalAt_def.2 fun p' c' hsrc' ↦ ?_⟩
  · obtain ⟨hζW, hgζ, huniq⟩ := hζV p hpV
    have hpA := (hVU hpV).2
    refine ⟨⟨hζW, interior_subset hpB⟩, (hiff p hpA _ (interior_subset hpB)).2 hgζ,
      fun z ⟨hzW, hzB⟩ hz ↦ huniq z hzW ((hiff p hpA z hzB).1 hz)⟩
  · -- the first-order condition for `g` says that the normal derivative of `c` vanishes on the
    -- vector, and the kernels of the normal derivatives of two charts agree
    rw [← DivisorChart.ker_normalDeriv_eq c c' ⟨q₀, hq₀D, hq₀⟩ hsrc₀ hsrc', LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_add]
    obtain ⟨w, hw⟩ := (hder v).1
    have h0 : mfderiv 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ × ℝ) ι 0 = 0 := mfderiv_const
    have hz : mfderiv I_S 𝓘(ℝ, ℝ × ℝ) (fun z ↦ g (p₀, z)) z₀ =
        (c.normalDeriv (f (p₀, z₀))).comp
          (mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (fun z ↦ f (p₀, z)) z₀) :=
      c.mfderiv_normalMap_comp hfz hsrc₀
    have hp : mfderiv IP 𝓘(ℝ, ℝ × ℝ) (fun p ↦ g (p, z₀)) p₀ =
        (c.normalDeriv (f (p₀, z₀))).comp
          (mfderiv IP (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (fun p ↦ f (p, z₀)) p₀) :=
      c.mfderiv_normalMap_comp hfp hsrc₀
    rw [ContinuousLinearMap.coe_coe, h0, hz, hp] at hw
    exact hw.symm

/-- **Continuing a transverse intersection point with a divisor, read through an open map.** Under
the hypotheses of `IsTransverseAt.exists_contMDiffOn_continuation_mfderiv`, let `Φ : S → Z` be an
open map and `T : P → Set Z` a family of sets such that `Φ z ∈ T p` exactly when
`f (p, z) ∈ D`. Then there are a map `ζ : P → S` with `ζ p₀ = z₀` and a neighbourhood `N` of
`Φ z₀` such that, for `p` near `p₀`, `ζ` is `C^k` at `p`, `Φ (ζ p)` lies in `N`, and `Φ (ζ p)` is
the only point of `N` in `T p`. Moreover, for every tangent vector `v` of `P` at `p₀`, the
derivative of `ζ` along `v` keeps the normal coordinates to first order (`PreservesNormalAt`)
against the partial derivative of `f` in `p` at `(p₀, z₀)` along `v`. -/
theorem IsTransverseAt.exists_contMDiffAt_continuation_of_isOpenMap {k : WithTop ℕ∞}
    (hk : 1 ≤ k) (hk' : k ≤ ∞) [CompleteSpace EP] [IsManifold IP k P] [IsManifold I_S k S]
    (hD : IsDivisorModel I D)
    {f : P × S → M × AddCircle (1 : ℝ) × (Fin n → ℝ)} {p₀ : P} {z₀ : S}
    (htr : IsTransverseAt I_S I D (fun z ↦ f (p₀, z)) z₀)
    (hf : ∀ᶠ q in 𝓝 (p₀, z₀),
      ContMDiffAt (IP.prod I_S) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) k f q)
    (hfr : ∀ᶠ q in 𝓝 (p₀, z₀), f q ∈ range (simplexIncl M n))
    (hp₀ : IP.IsInteriorPoint p₀) (hz₀ : I_S.IsInteriorPoint z₀) (hS : finrank ℝ E_S = 2)
    (hmem : f (p₀, z₀) ∈ simplexIncl M n '' D)
    (hess : f (p₀, z₀) ∉ simplexIncl M n '' essBoundary I D)
    {Z : Type*} [TopologicalSpace Z] {Φ : S → Z} (hΦ : IsOpenMap Φ) {T : P → Set Z}
    (hT : ∀ p z, Φ z ∈ T p ↔ f (p, z) ∈ simplexIncl M n '' D) :
    ∃ ζ : P → S, ζ p₀ = z₀ ∧ ∃ N ∈ 𝓝 (Φ z₀),
      (∀ᶠ p in 𝓝 p₀, ContMDiffAt IP I_S k ζ p ∧ Φ (ζ p) ∈ N ∧
        ∀ z ∈ N, z ∈ T p ↔ z = Φ (ζ p)) ∧
      ∀ v : TangentSpace IP p₀, PreservesNormalAt I_S I D (fun z ↦ f (p₀, z)) z₀
        (mfderiv IP I_S ζ p₀ v)
        (mfderiv IP (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) (fun p ↦ f (p, z₀)) p₀ v) := by
  obtain ⟨V, hVo, hV₀, -, W, hW, ζ, hζ₀, hζ, hζV, hder⟩ :=
    htr.exists_contMDiffOn_continuation_mfderiv hk hk' hD hf hfr hp₀ hz₀ hS hmem hess univ
      univ_mem
  have hWi : z₀ ∈ interior W := mem_interior_iff_mem_nhds.2 hW
  refine ⟨ζ, hζ₀, Φ '' interior W, (hΦ _ isOpen_interior).mem_nhds (mem_image_of_mem _ hWi),
    ?_, hder⟩
  filter_upwards [hVo.mem_nhds hV₀,
    (hζ.continuousOn.continuousAt (hVo.mem_nhds hV₀)).preimage_mem_nhds
      (hζ₀ ▸ isOpen_interior.mem_nhds hWi)] with p hpV hpW
  obtain ⟨-, hfζ, huniq⟩ := hζV p hpV
  refine ⟨hζ.contMDiffAt (hVo.mem_nhds hpV), mem_image_of_mem _ hpW, fun z hz ↦
    ⟨fun hzT ↦ ?_, fun h ↦ h ▸ (hT p (ζ p)).2 hfζ⟩⟩
  obtain ⟨y, hyW, rfl⟩ := hz
  rw [huniq y (interior_subset hyW) ((hT p y).1 hzT)]

end SymplecticGeometry.Floer

end
