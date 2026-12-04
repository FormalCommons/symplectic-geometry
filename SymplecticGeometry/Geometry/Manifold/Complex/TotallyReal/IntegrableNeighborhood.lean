/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import SymplecticGeometry.Analysis.Complex.Pi
public import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.FirstOrderExtension
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.RealPoints
import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import SymplecticGeometry.LinearAlgebra.TotallyReal.Finrank
import TauCeti.Analysis.Normed.Module.TotallyReal

/-!
# The integrable structure near a totally real disc, in a chart

This file works in `ι → ℂ`, whose real points are the image of the inclusion
`Complex.piOfRealCLM ι : (ι → ℝ) →L[ℝ] ι → ℂ`, `x ↦ (x i : ℂ)ᵢ`. It is the local part of
the construction, after [CieliebakEliashberg2012], Proposition 8.12, of an integrable complex
structure near a totally real disc that agrees with a given one where that one is integrable.

The first step interpolates, by a cutoff `c : (ι → ℝ) → ℝ` with values in `[0, 1]`, between the
inclusion of the real points and a map `φ` (a real analytic parametrization, in the
construction): the map `y ↦ AffineMap.lineMap (y i : ℂ)ᵢ (φ y) (c y)`, which is `φ` where
`c = 1` and the inclusion where `c = 0` (`AffineMap.lineMap_apply_one`,
`AffineMap.lineMap_apply_zero`). Its differentiability and its `C¹` distance to the inclusion are
the case `f = Complex.piOfRealCLM ι` of the general results
`DifferentiableAt.lineMap_of_mem_tsupport`,
`SymplecticGeometry.norm_lineMap_sub_le_of_mem_tsupport` and
`SymplecticGeometry.norm_fderiv_lineMap_sub_le_of_mem_tsupport`: where `φ` is `C¹`-close to the
inclusion on the closed support of `c`, so is the interpolated map, everywhere, with a loss of a
factor `1 + L`, `L` a bound on the derivative of `c`.

This file proves the next step: any map that is `C¹`-close enough to the inclusion on a
neighbourhood of a compact set `B` is injective on `B` and has maximal totally real tangent
images for a field of linear maps `J` that is continuous at the real points of `B` and for which
those real points are maximal totally real; how close depends only on `J` and `B`.

It then makes the chart of the construction. On the product model `V × V`, where
`(v, w) ↦ (-w, v)` stands for multiplication by `i`, the blend
`SymplecticGeometry.adaptedNormalBlend ρ J Φ β` of the adapted normal extension of `ρ` with a
map `Φ` that is holomorphic for `J` is a partial diffeomorphism near a compact set `K` of real
points, with values in a given open set. At the real points over `K` it is `ρ` and its
differential carries `(v, w) ↦ (-w, v)` to `J`; and it is holomorphic for `J` at the points of
its source whose base coordinate lies outside the closure of a set `P` off which the cut-off
`β` is `1`. Nothing is claimed at the other points off the real points: where `β` is not
`1`, the adapted normal extension enters the blend, and it is in general holomorphic only to
first order along the real points.

## Main results

* `SymplecticGeometry.exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM`: maps
  `C¹`-close to the inclusion of the real points are injective and maximal totally real. The
  injectivity is `SymplecticGeometry.injOn_of_hasFDerivAt_of_norm_sub_ofReal_le`, the total
  reality Tau Ceti's `TauCeti.exists_pos_isMaximalTotallyReal_range_of_continuousOn`, which
  perturbs the subspace and the linear structure together.
* `SymplecticGeometry.exists_partialDiffeomorph_adaptedNormalBlend_of_holomorphicOn`: the blended
  chart, holomorphic off the closure of a set `P` outside which `β = 1`. It shrinks the
  source of `SymplecticGeometry.exists_partialDiffeomorph_adaptedNormalBlend` and reads the
  differential at real points from `SymplecticGeometry.hasFDerivAt_adaptedNormalBlend_zero` and
  Tau Ceti's `TauCeti.fderiv_adaptedNormalExtension_intertwines`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 8, proof of Proposition 8.12.
-/

public section

open Set Metric Function Filter Topology TauCeti

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-- **Maps near the real points are injective and maximal totally real.** Let `B ⊆ ι → ℝ` be
compact and `U` an open neighbourhood of `B`, and let `J` be a field of real linear maps of
`ι → ℂ`, continuous at the real points `(x i : ℂ)ᵢ` of `B`, for which the real points
`Complex.piOfRealCLM ι` span a maximal totally real subspace there. Then there is `ε > 0`
such that every map `ρ : (ι → ℝ) → ι → ℂ` with derivative `ρ'` on `U` within `ε` of the
inclusion of the real points, and with values on `B` within `ε` of it, is injective on `B` and
has at each `x ∈ B` a tangent image `ρ' x` that is maximal totally real for `J (ρ x)`. -/
theorem exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM
    {J : (ι → ℂ) → (ι → ℂ) →L[ℝ] ι → ℂ} {B U : Set (ι → ℝ)} (hB : IsCompact B)
    (hU : IsOpen U) (hBU : B ⊆ U) (hJc : ∀ x ∈ B, ContinuousAt J (Complex.piOfRealCLM ι x))
    (hJ : ∀ x ∈ B, IsMaximalTotallyReal (J (Complex.piOfRealCLM ι x)).toLinearMap
      (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap)) :
    ∃ ε > 0, ∀ (ρ : (ι → ℝ) → ι → ℂ) (ρ' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℂ),
      (∀ x ∈ U, HasFDerivAt ρ (ρ' x) x) → (∀ x ∈ U, ‖ρ' x - Complex.piOfRealCLM ι‖ < ε) →
      (∀ x ∈ B, ‖ρ x - Complex.piOfRealCLM ι x‖ < ε) →
      InjOn ρ B ∧ ∀ x ∈ B, IsMaximalTotallyReal (J (ρ x)).toLinearMap
        (LinearMap.range (ρ' x).toLinearMap) := by
  set A := Complex.piOfRealCLM ι
  have hA : Injective A := Complex.piOfRealCLM_injective
  have hJA : ∀ x ∈ B, Injective ((J (A x)).comp A) := fun x hx ↦
    (hJ x hx).injective_comp_of_two_mul_finrank_eq hA
      (by simp [Module.finrank_fintype_fun_eq_card])
  -- The radius of the linear stability theorem along the real points of `B`.
  obtain ⟨ε₁, hε₁, hrad⟩ := exists_pos_isMaximalTotallyReal_range_of_continuousOn hB
    (continuousOn_const (c := A))
    (fun x hx ↦ ((hJc x hx).comp A.continuous.continuousAt).continuousWithinAt)
    (fun _ _ ↦ hA) hJA hJ
  -- A radius `η` on the values that keeps `J` within `ε₁` of its values at the real points.
  obtain ⟨η, hη, hJη⟩ := Metric.mem_uniformity_dist.1
    ((hB.image A.continuous).uniformContinuousAt_of_continuousAt J
      (by rintro _ ⟨x, hx, rfl⟩; exact hJc x hx) (Metric.dist_mem_uniformity hε₁))
  -- A thickening of `B` inside `U`, for the injectivity.
  obtain ⟨δ, hδ, hδU⟩ := hB.exists_thickening_subset_open hU hBU
  refine ⟨min (min (δ / 2) (1 / 2)) (min η ε₁), by positivity, fun ρ ρ' hρ hρ' hρB ↦ ⟨?_, ?_⟩⟩
  · refine injOn_of_hasFDerivAt_of_norm_sub_ofReal_le (fun x hx ↦ hρ x (hδU hx))
      (fun x hx ↦ ((hρ' x (hδU hx)).trans_le ?_).le) (fun x hx ↦ ?_)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [← Complex.piOfRealCLM_apply]
      exact (hρB x hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · intro x hx
    refine hrad x hx (ρ' x) (J (ρ x)) ((hρ' x (hBU hx)).trans_le ?_) ?_
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [← dist_eq_norm, dist_comm]
      refine hJη ?_ (mem_image_of_mem A hx)
      rw [dist_eq_norm, norm_sub_rev]
      exact (hρB x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))

section BlendedChart

open scoped Manifold ContDiff

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] {ρ : V → W} {J : W → W →L[𝕜] W}
  {Φ : V × V → W} {β : V → 𝕜}

/-- **The blended chart, holomorphic where the cut-off is `1`.** On the product model `V × V`,
in which `(v, w) ↦ (-w, v)` plays the part of multiplication by `i`, let `ρ` be `C^(n+1)` on an
open `U`, `J` be `C^n` on an open `Ω ⊇ ρ '' U`, `β` be `C^n` on `U` and equal to `1` off a set
`P`, and `Φ` be `C^n` and holomorphic for `J` on an open `t`:
`DΦ p (-w, v) = J (Φ p) (DΦ p (v, w))` for `p ∈ t`. Let `K` be compact, `ρ` injective on `K`
with values in an open `S`, and at each `x ∈ K` let `Dρ x` be injective with image maximal
totally real for `J (ρ x)`, `J (ρ x) ^ 2 = -1`, and, if `x` lies in the support of `β`, let
`(x, 0) ∈ t` and `Φ` agree with the adapted normal extension to first order at `(x, 0)`.

Then the blend `G = adaptedNormalBlend ρ J Φ β` restricts to a `C^n` partial diffeomorphism
from an open subset of `U ×ˢ univ` containing `K ×ˢ {0}` onto an open subset of `S`, with
`G (x, 0) = ρ x` and `DG` carrying `(v, w) ↦ (-w, v)` to `J (ρ x)` at the real points over
`K`, and with `G` holomorphic for `J` at every point of its source whose base coordinate lies
outside the closure of `P`. -/
theorem exists_partialDiffeomorph_adaptedNormalBlend_of_holomorphicOn {n : WithTop ℕ∞}
    (hn : 1 ≤ n) {U : Set V} {Ω S : Set W} {t : Set (V × V)} {K P : Set V}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hS : IsOpen S) (ht : IsOpen t)
    (hρ : ContDiffOn 𝕜 (n + 1) ρ U) (hJ : ContDiffOn 𝕜 n J Ω) (hρΩ : MapsTo ρ U Ω)
    (hΦ : ContDiffOn 𝕜 n Φ t)
    (hΦhol : ∀ p ∈ t, ∀ v w, fderiv 𝕜 Φ p (-w, v) = J (Φ p) (fderiv 𝕜 Φ p (v, w)))
    (hβ : ContDiffOn 𝕜 n β U) (hβP : ∀ x ∉ P, β x = 1)
    (hK : IsCompact K) (hKU : K ⊆ U) (hρK : InjOn ρ K) (hρS : MapsTo ρ K S)
    (hsq : ∀ x ∈ K, ∀ v, J (ρ x) (J (ρ x) v) = -v)
    (hinj : ∀ x ∈ K, Function.Injective (fderiv 𝕜 ρ x))
    (htr : ∀ x ∈ K, TauCeti.IsMaximalTotallyReal (J (ρ x)).toLinearMap (fderiv 𝕜 ρ x).range)
    (hΦK : ∀ x ∈ K, x ∈ tsupport β → (x, 0) ∈ t ∧ Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0)) :
    ∃ e : PartialDiffeomorph 𝓘(𝕜, V × V) 𝓘(𝕜, W) (V × V) W n,
      ⇑e = adaptedNormalBlend ρ J Φ β ∧ K ×ˢ {0} ⊆ e.source ∧ e.source ⊆ U ×ˢ univ ∧
      e.target ⊆ S ∧
      (∀ x ∈ K, e (x, 0) = ρ x ∧
        ∀ v w, fderiv 𝕜 e (x, 0) (-w, v) = J (ρ x) (fderiv 𝕜 e (x, 0) (v, w))) ∧
      ∀ p ∈ e.source, p.1 ∉ closure P →
        ∀ v w, fderiv 𝕜 e p (-w, v) = J (e p) (fderiv 𝕜 e p (v, w)) := by
  set G := adaptedNormalBlend ρ J Φ β
  -- the points where the blend only involves `Φ` where `Φ` is smooth
  set s₀ : Set (V × V) := (U ×ˢ univ) ∩ ((tsupport β)ᶜ ×ˢ univ ∪ t)
  have hs₀ : IsOpen s₀ :=
    (hU.prod isOpen_univ).inter (((isClosed_tsupport β).isOpen_compl.prod isOpen_univ).union ht)
  have hβt : ∀ p ∈ s₀, p ∉ t → p.1 ∉ tsupport β := by
    rintro p ⟨-, (⟨hp, -⟩ | hp)⟩ hpt
    exacts [hp, absurd hp hpt]
  have hGc : ContinuousOn G s₀ :=
    (contDiffOn_adaptedNormalBlend hU hs₀ inter_subset_left ht hρ hJ hρΩ hΦ hβ
      hβt).continuousOn
  set s := s₀ ∩ G ⁻¹' S
  have hs : IsOpen s := hGc.isOpen_inter_preimage hs₀ hS
  have hreal : ∀ x ∈ K, G (x, 0) = ρ x := fun x hx ↦ adaptedNormalBlend_zero <| by
    by_cases hxβ : x ∈ tsupport β
    · exact Or.inr (hΦK x hx hxβ).2.1
    · exact Or.inl (image_eq_zero_of_notMem_tsupport hxβ)
  have hKs : K ×ˢ {0} ⊆ s := by
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    refine ⟨⟨mk_mem_prod (hKU hx) (mem_univ _), ?_⟩, ?_⟩
    · by_cases hxβ : x ∈ tsupport β
      · exact Or.inr (hΦK x hx hxβ).1
      · exact Or.inl (mk_mem_prod hxβ (mem_univ _))
    · simpa only [mem_preimage, hreal x hx] using hρS hx
  obtain ⟨e, he, hKe, hes⟩ := exists_partialDiffeomorph_adaptedNormalBlend hn hU hΩ hs
    (inter_subset_left.trans inter_subset_left) ht hρ hJ hρΩ hΦ hβ
    (fun p hp ↦ hβt p hp.1) hK hKs hρK hsq hinj htr fun x hx hxβ ↦ (hΦK x hx hxβ).2
  refine ⟨e, he, hKe, hes.trans (inter_subset_left.trans inter_subset_left), ?_, fun x hx ↦ ?_,
    fun p hp hpP v w ↦ ?_⟩
  · rw [← e.image_source_eq_target]
    rintro _ ⟨p, hp, rfl⟩
    rw [he]
    exact (hes hp).2
  · have hxU := hU.mem_nhds (hKU hx)
    have hρx : ContDiffAt 𝕜 1 ρ x := (hρ.contDiffAt hxU).of_le (hn.trans le_self_add)
    have hJx : ContinuousAt J (ρ x) := hJ.continuousOn.continuousAt (hΩ.mem_nhds (hρΩ (hKU hx)))
    have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
    have hd := hasFDerivAt_adaptedNormalBlend_zero hρx hJx
      ((hβ.contDiffAt hxU).differentiableAt hn0) fun hxβ ↦ (hΦK x hx hxβ).2
    rw [he, hd.fderiv, ← TauCeti.fderiv_adaptedNormalExtension_zero hρx hJx]
    exact ⟨hreal x hx, TauCeti.fderiv_adaptedNormalExtension_intertwines hρx hJx (hsq x hx)⟩
  · -- off the closure of `P` the blend is `Φ` near `p`, and `p ∈ t`
    have hβ1 : ∀ᶠ q : V × V in 𝓝 p, β q.1 = 1 :=
      continuousAt_fst.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hpP)
        |> Filter.mem_of_superset <| fun q hq ↦ hβP q.1 fun hqP ↦ hq (subset_closure hqP)
    have hGΦ : adaptedNormalBlend ρ J Φ β =ᶠ[𝓝 p] Φ :=
      hβ1.mono fun q hq ↦ adaptedNormalBlend_of_eq_one hq
    have hpt : p ∈ t := by
      obtain ⟨-, (⟨hp', -⟩ | hp')⟩ := (hes hp).1
      · exact absurd (subset_tsupport β (by simp [hβP p.1 fun h ↦ hpP (subset_closure h)]))
          hp'
      · exact hp'
    rw [he, hGΦ.fderiv_eq, hGΦ.eq_of_nhds]
    exact hΦhol p hpt v w

end BlendedChart

end SymplecticGeometry

end
