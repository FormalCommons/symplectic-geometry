/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.NearDisc
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Convex
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Band
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Core
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Critical
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Glue
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Sphere
import SymplecticGeometry.Geometry.Manifold.RegularValue.LevelBand
import SymplecticGeometry.Topology.MetricSpace.Ball
import SymplecticGeometry.Topology.Order.Sublevel

/-!
# The J-convex surrounding relative to a Stein germ

Let `φ` be a smooth function on a complex manifold, strictly plurisubharmonic on a sublevel
`{φ ≤ δ₀}` with `δ₀ > 0`, and `ι` a disc attached J-orthogonally to `{φ ≤ 0}`. Let `φ'` be a
second function, smooth and strictly plurisubharmonic on an open set `D` around `{φ ≤ 0}` and
the disc, equal to `φ` on `{φ ≤ 0}`, with a nondegenerate critical point of the right signs at
the centre `ι 0` of the disc and decreasing like `φ' (ι 0) (1 - ‖x‖²)` along it. This file builds
a smooth function `ψ'` that agrees with `φ'` near the disc and near `{a₀ ≤ φ ≤ 0}` off a
neighbourhood `U` of the disc, with a convex reparametrization `κ ∘ φ` of `φ` elsewhere below
the level `0`, and that is strictly plurisubharmonic on a compact sublevel `{ψ' ≤ c₀}` with
`c₀ > φ' (ι 0)` regular, whose critical points are `ι 0` and critical points of `φ`.

The function `ψ'` is the smoothed maximum `smoothedMax ε₀ φ' S` on an open set `D'` with
closure in `D`, and `S = A * ψ - 2 * ε₀` off `D'`, where `ψ = h ∘ f` is the J-convex surrounding
of `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` and `A` is
large. The steps are those of `design/stein-weinstein.md`, row 19h5:

* the band `{|φ| ≤ δ₁}` on which `dφ` is not a nonpositive multiple of `dφ'`
  (`SymplecticGeometry.exists_pos_mfderiv_ne_neg_smul_of_eqOn`), and the open set `D'`
  (`SymplecticGeometry.exists_isOpen_preimage_Iio_union_subset`);
* the chart `Φ` along the disc, then the open sets near the core
  (`SymplecticGeometry.IsHolomorphicToOrderAlongCore.exists_isOpen_fderiv_ne_neg_smul_comp`) and
  near the sphere (`SymplecticGeometry.exists_isOpen_mfderiv_ne_neg_smul_of_near_segments`) on
  which the differentials of `f` and `φ'` are not opposite, which give `U`;
* the surrounding `ψ`, the levels `δ''` and `δ₃`, and `A`
  (`SymplecticGeometry.exists_pos_mul_lt_and_mul_sub_two_mul_lt`), with the profile
  `κ y = smoothedMax ε₀ y (A * h y - 2 * ε₀)` (`SymplecticGeometry.smoothedMax_id_mul_sub_two_mul`);
* the properties of the glued function: smoothness
  (`SymplecticGeometry.contMDiff_piecewise_smoothedMax`), strict plurisubharmonicity and compactness of the sublevel
  (`Surround/Relative/Glue.lean`), its critical points and the regularity of `c₀`
  (`Surround/Relative/Critical.lean`), with the band lemma of `Surround/Relative/Band.lean`.

## Main results

* `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 8.5, Proposition 3.26 and the proof of Proposition 13.12.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology Pointwise TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace IsJOrthogonallyAttached

/-- **The J-convex surrounding relative to a Stein germ.** Let `φ : M → ℝ` be smooth on a
Hausdorff complex manifold, strictly plurisubharmonic at every point of `{φ ≤ δ₀}` for some
`δ₀ > 0`, with `{φ ≤ δ₀}` compact and no critical point in `{0 ≤ φ ≤ δ₀}`, and let `ι : F → M` be
a smooth embedding with totally real tangent images, attached J-orthogonally to `{φ ≤ 0}`; these
strengthen the hypotheses of `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround`. Let
`φ'` be smooth and strictly plurisubharmonic on an open set `D` containing `{φ ≤ 0}` and
`ι '' ball 0 r`, `1 < r`, equal to `φ` on `{φ ≤ 0}`, with every critical point in `D` equal to
`ι 0` or in `{φ < 0}`, and with `φ' (ι x) = φ' (ι 0) * (1 - ‖x‖ ^ 2)` on `ball 0 r`, where
`0 < φ' (ι 0)`. Let `ι 0` be a critical point of `φ'`, and `C` a complex complement of the
complex span of the tangent image `T` of `ι` at `0` such that the critical Hessian of `φ'` at
`ι 0` is negative definite on `T`, positive definite on the real span `N` of `i • T` and `C`,
and zero on `T × N`. Let `a₀ < 0` and `U₀` be an open set containing `ι '' closedBall 0 1`.

Then there are an open `U` with compact closure, `ι '' closedBall 0 1 ⊆ U ⊆ U₀ ∩ D`, a smooth
`κ : ℝ → ℝ` with `κ' > 0`, `κ'' ≥ 0` and `κ = id` on `[a₀, 0]`, a smooth `ψ' : M → ℝ`, a level
`c₀ > φ' (ι 0)` and an open `V'` such that:

* `ψ' = φ'` on `V'`, which contains `ι '' closedBall 0 1` and the points of `{a₀ ≤ φ ≤ 0}` off
  `U`;
* `ψ' = κ ∘ φ` near every point off `U` where `φ < 0`;
* `ψ'` is strictly plurisubharmonic at every point of `{ψ' ≤ c₀}`, which is compact, `c₀` is a
  regular value of `ψ'`, and `{ψ' < c₀}` contains the disc and the points of `{φ ≤ 0}` off `U`;
* every critical point `x` of `ψ'` with `ψ' x ≤ c₀` is `ι 0`, or lies off `U` and is a
  critical point of `φ` with `φ x < 0`, near which `ψ' = κ ∘ φ`. -/
theorem exists_surround_eqOn_steinGerm {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hφs : ∀ x, φ x ≤ δ₀ → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hK : IsCompact (φ ⁻¹' Iic δ₀))
    (hφc : ∀ x, φ x ∈ Icc 0 δ₀ → x ∉ criticalPoints 𝓘(ℝ, E) φ) {ι : F → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (h : IsJOrthogonallyAttached E φ ι) {φ' : M → ℝ} {D : Set M} {r : ℝ} (hD : IsOpen D)
    (hr : 1 < r) (hDφ : φ ⁻¹' Iic 0 ∪ ι '' ball 0 r ⊆ D)
    (hφ'D : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ' D)
    (hφ's : ∀ x ∈ D, IsManifoldStrictlyPlurisubharmonicAt E φ' x)
    (hφ'φ : EqOn φ' φ (φ ⁻¹' Iic 0))
    (hφ'c : ∀ x ∈ D, x ∈ criticalPoints 𝓘(ℝ, E) φ' → x = ι 0 ∨ φ x < 0)
    (hφ'ι : ∀ x ∈ ball (0 : F) r, φ' (ι x) = φ' (ι 0) * (1 - ‖x‖ ^ 2)) (hφ'0 : 0 < φ' (ι 0))
    (hcrit : ι 0 ∈ criticalPoints 𝓘(ℝ, E) φ') {C : Submodule ℂ E}
    (hC : IsCompl (Submodule.span ℂ (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E)) C)
    (hT : ((-(criticalHessian 𝓘(ℝ, E) φ' (ι 0)).toBilinForm.toQuadraticMap).restrict
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap)).PosDef)
    (hNpos : ((criticalHessian 𝓘(ℝ, E) φ' (ι 0)).toBilinForm.toQuadraticMap.restrict
      (Submodule.span ℝ
        (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E) ∪ (C : Set E)))).PosDef)
    (hTN : ∀ v ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0),
      ∀ w ∈ Submodule.span ℝ
        (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E) ∪ (C : Set E)),
        criticalHessian 𝓘(ℝ, E) φ' (ι 0) v w = 0)
    {a₀ : ℝ} (ha₀ : a₀ < 0) {U₀ : Set M} (hU₀ : IsOpen U₀) (hιU₀ : ι '' closedBall 0 1 ⊆ U₀) :
    ∃ U : Set M, IsOpen U ∧ IsCompact (closure U) ∧ ι '' closedBall 0 1 ⊆ U ∧ U ⊆ U₀ ∩ D ∧
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ y, 0 < deriv κ y) ∧ (∀ y, 0 ≤ iteratedDeriv 2 κ y) ∧
      EqOn κ id (Icc a₀ 0) ∧
    ∃ ψ' : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ' ∧
    ∃ c₀ : ℝ, φ' (ι 0) < c₀ ∧
    ∃ V' : Set M, IsOpen V' ∧ EqOn ψ' φ' V' ∧ ι '' closedBall 0 1 ∪ (φ ⁻¹' Icc a₀ 0 \ U) ⊆ V' ∧
      (∀ x ∉ U, φ x < 0 → ψ' =ᶠ[𝓝 x] κ ∘ φ) ∧
      (∀ x, ψ' x ≤ c₀ → IsManifoldStrictlyPlurisubharmonicAt E ψ' x) ∧
      IsCompact {x | ψ' x ≤ c₀} ∧ IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) ψ' c₀ ∧
      ι '' closedBall 0 1 ∪ (φ ⁻¹' Iic 0 \ U) ⊆ {x | ψ' x < c₀} ∧
      ∀ x ∈ criticalPoints 𝓘(ℝ, E) ψ', ψ' x ≤ c₀ →
        x = ι 0 ∨ x ∉ U ∧ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ φ x < 0 ∧ ψ' =ᶠ[𝓝 x] κ ∘ φ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hφ1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 φ := hφ.of_le (by simp)
  have hφ'1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 1 φ' D := hφ'D.of_le (by simp)
  have hφ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0 := by
    rw [isRegularValue_iff_notMem_image_criticalPoints]
    rintro ⟨x, hx, hx0⟩
    exact hφc x ⟨hx0.ge, hx0.trans_le hδ₀.le⟩ hx
  have hιcb : IsCompact (ι '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image hι.contMDiff.continuous
  have hιD : ι '' closedBall 0 1 ⊆ D :=
    (image_mono (closedBall_subset_ball hr)).trans (subset_union_right.trans hDφ)
  -- On the closed disc, `0 ≤ φ`.
  have hφι : ∀ y ∈ closedBall (0 : F) 1, 0 ≤ φ (ι y) := by
    intro y hy
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hy | hy
    · exact (h.pos y hy).le
    · exact (h.eq_zero y hy).ge
  -- Step 1: the levels `δ₂` and `δ₁` and the open set `D'`.
  obtain ⟨δ₂, hδ₂, hδ₂D, hδ₂K⟩ := exists_mem_Ioo_preimage_Iic_subset hφ.continuous hδ₀ hK hD
    (subset_union_left.trans hDφ)
  obtain ⟨D', hD'o, hD'c, hD'D, hD'sub, hD'fr⟩ :=
    exists_isOpen_preimage_Iio_union_subset hφ.continuous hδ₂K hD hδ₂D hιcb hιD
  obtain ⟨δ₁, hδ₁, hδ₁₂, -, hband₁⟩ := exists_pos_mfderiv_ne_neg_smul_of_eqOn hφ1 hφ'1 hD
    (subset_union_left.trans hDφ) hφ'φ hδ₀ hK
    (fun x hx ↦ hφc x ⟨hx.ge, hx.trans_le hδ₀.le⟩) hδ₂.1
  -- Step 2: the chart along the disc.
  obtain ⟨m, -, L, τ, σ, Φ, hτ, hτpos, hτ0, hστ, hσball, hσs, hval, hΦ, hΦC, hφΦ, hU'⟩ :=
    h.exists_surround_comp_modelChart_symm hφ (fun x hx ↦ hφs x (hx.trans hδ₀.le)) hφ0 hι hιR
      hC (η := 1 / 8) (by norm_num)
  have hσcb : σ '' closedBall 0 1 = closedBall 0 1 :=
    σ.toEquiv.image_closedBall_eq_of_eqOn_sphere (by simpa using hσball)
      fun x hx ↦ hσs x (by simpa using hx)
  have hσ0 : σ 0 = 0 := by rw [hστ, smul_zero]
  have hΦ0 : Φ 0 = ι 0 := by
    have := hval 0
    rwa [map_zero, hσ0, map_zero] at this
  -- Step 3: the open sets near the core and near the sphere, and `U`.
  obtain ⟨G, hGo, hcoreG, hGsub, hGΨ⟩ := hΦ.exists_isOpen_fderiv_ne_neg_smul_comp (by norm_num)
    (hτ.of_le (by simp)) hτpos hτ0 hστ
    (fun x hx ↦ by rw [← hσcb]; exact mem_image_of_mem σ hx) hval hΦC hD (hφ'D.of_le (by simp))
    hr (subset_union_right.trans hDφ) hφ'ι hφ'0 hcrit hT hNpos hTN
  obtain ⟨Ns, hNso, hsphNs, hNssub, hNs⟩ := exists_isOpen_mfderiv_ne_neg_smul_of_near_segments
    h.eq_zero hφ1 (fun x hx ↦ by rw [hval, hσs x hx]) (fun x _ ↦
      hΦ.range_modelDisc_subset_source ⟨x, rfl⟩) hφΦ hD
    ((image_mono sphere_subset_closedBall).trans hιD) hφ'1 hφ'φ 64
  have hΦGo : IsOpen (Φ '' G) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hGo (hGsub.trans inter_subset_left)
  have hιG : ι '' closedBall 0 1 ⊆ Φ '' G := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ : L.symm x ∈ σ '' closedBall 0 1 := by
      rw [hσcb]
      simpa using hx
    exact ⟨modelDisc _ m z, hcoreG (mem_image_of_mem _ hz), by rw [hval, hzx]; simp⟩
  set Z := criticalPoints 𝓘(ℝ, E) φ ∩ φ ⁻¹' Iic δ₀
  have hZ : IsClosed Z := (isClosed_criticalPoints hφ1).inter (isClosed_Iic.preimage hφ.continuous)
  have hιZ : ι '' closedBall 0 1 ⊆ Zᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨hc, hle⟩
    exact hφc _ ⟨hφι y hy, hle⟩ hc
  obtain ⟨U, hUo, hιU, hUW, hUc⟩ := exists_open_between_and_isCompact_closure hιcb
    (((hU₀.inter hD'o).inter hΦGo).inter hZ.isOpen_compl)
    (subset_inter (subset_inter (subset_inter hιU₀ (hD'sub.trans' subset_union_right)) hιG) hιZ)
  have hUD' : closure U ⊆ D' := fun x hx ↦ (hUW hx).1.1.2
  have hUZ : Disjoint (closure U) Z := disjoint_left.2 fun x hx ↦ (hUW hx).2
  sorry

end IsJOrthogonallyAttached

end SymplecticGeometry

end
