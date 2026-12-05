/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.NearDisc
import SymplecticGeometry.Analysis.Convex.Deriv
import SymplecticGeometry.Analysis.Convex.Jensen
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Convex
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Band
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Core
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Critical
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Glue
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Sphere
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Manifold.RegularValue.LevelBand
import SymplecticGeometry.Geometry.Manifold.SmoothedMax
import SymplecticGeometry.Topology.MetricSpace.Ball
import SymplecticGeometry.Topology.Order.Sublevel
import TauCeti.Geometry.Manifold.Morse.ScalarComposition

/-!
# The J-convex surrounding relative to a Stein germ

Let `φ` be a smooth function on a complex manifold, strictly plurisubharmonic on a sublevel
`{φ ≤ δ₀}` with `δ₀ > 0`, and `ι` a disc attached J-orthogonally to `{φ ≤ 0}`. Let `φ'` be a
second function, smooth and strictly plurisubharmonic on an open set `D` around `{φ ≤ 0}` and
the disc, equal to `φ` on `{φ ≤ 0}`, with a critical point at the centre `ι 0` of the disc whose
critical Hessian is negative along the disc and positive across it, and equal to
`φ' (ι 0) (1 - ‖x‖²)` along the disc. This file builds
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
  (`SymplecticGeometry.contMDiff_piecewise_smoothedMax`), strict plurisubharmonicity and
  compactness of the sublevel (`Surround/Relative/Glue.lean`), its critical points and the
  regularity of `c₀`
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

/-- Let `ψ = hh ∘ f` with `hh 0 = 0` and `hh' > 0`, and let every critical point `x` of `ψ` with
`ψ x ≤ 0` be `p₀` or a critical point of `φ` near which `ψ = hh ∘ φ`. Then every critical point
`x` of `f` with `f x < 0` is `p₀`, or a critical point of `φ` near which `f = φ`. -/
private theorem eq_or_mem_criticalPoints_of_comp_of_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {φ f : M → ℝ}
    {hh : ℝ → ℝ} {p₀ : M} (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) (hh0 : hh 0 = 0)
    (hh' : ∀ y, 0 < deriv hh y)
    (hψcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) (hh ∘ f), (hh ∘ f) x ≤ 0 →
      x = p₀ ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ hh ∘ f =ᶠ[𝓝 x] hh ∘ φ)
    {x : M} (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) (hneg : f x < 0) :
    x = p₀ ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ f =ᶠ[𝓝 x] φ := by
  have hhmono : StrictMono hh := strictMono_of_deriv_pos hh'
  rw [← mem_criticalPoints_scalar_comp_iff (hf x) (hh' _).ne'] at hx
  rcases hψcrit x hx (hh0 ▸ hhmono.monotone hneg.le) with h | ⟨hφx, hψx⟩
  · exact .inl h
  · refine .inr ⟨hφx, ?_⟩
    filter_upwards [hψx] with y hy
    exact hhmono.injective hy

/-- The levels and open sets of steps 1 and 3 of the construction. Let `φ` be `C¹` with
`{φ ≤ δ₀}` compact and no critical point in `{0 ≤ φ ≤ δ₀}`, let `φ'` be `C¹` on an open
`D ⊇ {φ ≤ 0}` and equal to `φ` on `{φ ≤ 0}`, and let `K ⊆ D ∩ W` be compact with `φ ≥ 0` on `K`,
`W` open. Then there are `δ₂ ∈ (0, δ₀)`, `δ₁ ∈ (0, δ₂)` such that `dφ` is not a nonpositive
multiple of `dφ'` on `{|φ| ≤ δ₁}`, an open `D'` with compact closure in `D` that contains
`{φ < δ₂}` and `K` and whose frontier lies in `{φ ≥ δ₂}`, and an open `U ⊇ K` with compact
closure in `W ∩ D'` that misses the critical points of `φ` in `{φ ≤ δ₀}`. -/
private theorem exists_levels_and_isOpen_subset {φ φ' : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 φ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hK : IsCompact (φ ⁻¹' Iic δ₀))
    (hφc : ∀ x, φ x ∈ Icc 0 δ₀ → x ∉ criticalPoints 𝓘(ℝ, E) φ) {D : Set M} (hD : IsOpen D)
    (hφD : φ ⁻¹' Iic 0 ⊆ D) (hφ'D : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 1 φ' D)
    (hφ'φ : EqOn φ' φ (φ ⁻¹' Iic 0)) {K W : Set M} (hKc : IsCompact K) (hKD : K ⊆ D)
    (hW : IsOpen W) (hKW : K ⊆ W) (hKφ : ∀ x ∈ K, 0 ≤ φ x) :
    ∃ δ₂ ∈ Ioo 0 δ₀, ∃ δ₁, 0 < δ₁ ∧ δ₁ < δ₂ ∧
      (∀ x, φ x ∈ Icc (-δ₁) δ₁ → ∀ μ : ℝ, 0 ≤ μ →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x) ∧
    ∃ D', IsOpen D' ∧ IsCompact (closure D') ∧ closure D' ⊆ D ∧ φ ⁻¹' Iio δ₂ ∪ K ⊆ D' ∧
      frontier D' ⊆ φ ⁻¹' Ici δ₂ ∧
    ∃ U, IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ W ∩ D' ∧
      Disjoint (closure U) (criticalPoints 𝓘(ℝ, E) φ ∩ φ ⁻¹' Iic δ₀) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨δ₂, hδ₂, hδ₂D, hδ₂K⟩ := exists_mem_Ioo_preimage_Iic_subset hφ.continuous hδ₀ hK hD hφD
  obtain ⟨D', hD'o, hD'c, hD'D, hD'sub, hD'fr⟩ :=
    exists_isOpen_preimage_Iio_union_subset hφ.continuous hδ₂K hD hδ₂D hKc hKD
  obtain ⟨δ₁, hδ₁, hδ₁₂, -, hband₁⟩ := exists_pos_mfderiv_ne_neg_smul_of_eqOn hφ hφ'D hD hφD
    hφ'φ hδ₀ hK (fun x hx ↦ hφc x ⟨hx.ge, hx.trans_le hδ₀.le⟩) hδ₂.1
  set Z := criticalPoints 𝓘(ℝ, E) φ ∩ φ ⁻¹' Iic δ₀
  have hZ : IsClosed Z := (isClosed_criticalPoints hφ).inter (isClosed_Iic.preimage hφ.continuous)
  have hKZ : K ⊆ Zᶜ := fun x hx hxZ ↦ hφc x ⟨hKφ x hx, hxZ.2⟩ hxZ.1
  obtain ⟨U, hUo, hKU, hUW, hUc⟩ := exists_open_between_and_isCompact_closure hKc
    ((hW.inter hD'o).inter hZ.isOpen_compl)
    (subset_inter (subset_inter hKW (hD'sub.trans' subset_union_right)) hKZ)
  exact ⟨δ₂, hδ₂, δ₁, hδ₁, hδ₁₂, hband₁, D', hD'o, hD'c, hD'D, hD'sub, hD'fr, U, hUo, hKU, hUc,
    fun x hx ↦ (hUW hx).1, disjoint_left.2 fun x hx ↦ (hUW hx).2⟩

omit [T2Space M] in
/-- The level of step 5 of the construction. Let `f` be smooth with `{f ≤ δ₀}` compact, `δ₀ > 0`,
and `0` a regular value, and let the smooth `ψ` be strictly plurisubharmonic on `{f ≤ 0}`. Then
for every `b > 0` there is `δ'' ∈ (0, b)`, `δ'' ≤ δ₀`, with `{f ≤ δ''}` compact, `ψ` strictly
plurisubharmonic on it, and every critical point of `f` in it in `{f < 0}`. -/
private theorem exists_level_of_isRegularValue {f ψ : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hfδ₀ : IsCompact (f ⁻¹' Iic δ₀)) (hf0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f 0)
    (hψs : ∀ x, f x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ x) {b : ℝ} (hb : 0 < b) :
    ∃ δ'', 0 < δ'' ∧ δ'' < b ∧ δ'' ≤ δ₀ ∧ IsCompact (f ⁻¹' Iic δ'') ∧
      (∀ x, f x ≤ δ'' → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
      ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ≤ δ'' → f x < 0 := by
  obtain ⟨a', ha', ha'c⟩ := exists_mem_Ioc_forall_notMem_criticalPoints (hf.of_le (by simp))
    hδ₀ (hfδ₀.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) fun x hx ↦ hx.2) hf0
  obtain ⟨δs, hδs, hδsO, hδsK⟩ := exists_mem_Ioo_preimage_Iic_subset hf.continuous hδ₀ hfδ₀
    (isOpen_setOf_isManifoldStrictlyPlurisubharmonicAt (hψ.of_le (by simp))) fun x hx ↦ hψs x hx
  have ha'' : min (b / 2) (min a' δs) ≤ a' := (min_le_right _ _).trans (min_le_left _ _)
  have hs'' : min (b / 2) (min a' δs) ≤ δs := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨min (b / 2) (min a' δs), lt_min (half_pos hb) (lt_min ha'.1 hδs.1),
    (min_le_left _ _).trans_lt (half_lt_self hb), ha''.trans ha'.2,
    hδsK.of_isClosed_subset (isClosed_Iic.preimage hf.continuous)
      (preimage_mono (Iic_subset_Iic.2 hs'')),
    fun x hx ↦ hδsO (show f x ≤ δs from hx.trans hs''),
    fun x hx hxδ ↦ lt_of_not_ge fun h0 ↦ ha'c x hx ⟨h0, hxδ.trans ha''⟩⟩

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
`κ : ℝ → ℝ` with `κ' > 0`, `κ'' ≥ 0`, `κ = id` on `[a₀, 0]` and so `κ 0 = 0`, a smooth
`ψ' : M → ℝ`, a level `c₀ > φ' (ι 0)` and an open `V'` such that:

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
      EqOn κ id (Icc a₀ 0) ∧ κ 0 = 0 ∧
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
  have hφι : ∀ x ∈ ι '' closedBall 0 1, 0 ≤ φ x := by
    rintro _ ⟨y, hy, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hy | hy
    · exact (h.pos y hy).le
    · exact (h.eq_zero y hy).ge
  -- Step 2: the chart along the disc.
  obtain ⟨m, P, hU'⟩ :=
    h.exists_surround_comp_modelChart_symm hφ (fun x hx ↦ hφs x (hx.trans hδ₀.le)) hφ0 hι hιR
      hC (η := 1 / 8) (by norm_num)
  have hσcb : P.reparam '' closedBall 0 1 = closedBall 0 1 :=
    P.reparam.toEquiv.image_closedBall_eq_of_eqOn_sphere (by simpa using P.norm_reparam_lt_one_iff)
      fun x hx ↦ P.reparam_eq_self x (by simpa using hx)
  have hσ0 : P.reparam 0 = 0 := by rw [P.reparam_apply, smul_zero]
  have hΦ0 : P.chart 0 = ι 0 := by
    have := P.chart_modelDisc 0
    rwa [map_zero, hσ0, map_zero] at this
  -- Step 3: the open sets near the core and near the sphere.
  obtain ⟨G, hGo, hcoreG, hGsub, hGΨ⟩ :=
    P.isHolomorphicToOrderAlongCore_chart.exists_isOpen_fderiv_ne_neg_smul_comp (by norm_num)
    (P.contDiff_radialFactor.of_le (by simp)) P.radialFactor_pos P.radialFactor_eventuallyEq_one
    P.reparam_apply (fun x hx ↦ by rw [← hσcb]; exact mem_image_of_mem P.reparam hx)
    P.chart_modelDisc P.mfderiv_chart_zero_zero_prod_mem hD (hφ'D.of_le (by simp))
    hr (subset_union_right.trans hDφ) hφ'ι hφ'0 hcrit hT hNpos hTN
  obtain ⟨Ns, hNso, hsphNs, -, hNs⟩ := exists_isOpen_mfderiv_ne_neg_smul_of_near_segments
    h.eq_zero hφ1 (fun x hx ↦ by rw [P.chart_modelDisc, P.reparam_eq_self x hx]) (fun x _ ↦
      P.isHolomorphicToOrderAlongCore_chart.range_modelDisc_subset_source ⟨x, rfl⟩)
    P.fderiv_comp_chart_modelDisc hD
    ((image_mono sphere_subset_closedBall).trans hιD) hφ'1 hφ'φ 64
  have hΦGo : IsOpen (P.chart '' G) :=
    P.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source hGo
      (hGsub.trans inter_subset_left)
  have hιG : ι '' closedBall 0 1 ⊆ P.chart '' G := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ : P.isometryEquiv.symm x ∈ P.reparam '' closedBall 0 1 := by
      rw [hσcb]
      simpa using hx
    exact ⟨modelDisc _ m z, hcoreG (mem_image_of_mem _ hz), by rw [P.chart_modelDisc, hzx]; simp⟩
  -- Steps 1 and 3: the levels `δ₂` and `δ₁`, and the open sets `D'` and `U`.
  obtain ⟨δ₂, hδ₂, δ₁, hδ₁, hδ₁₂, hband₁, D', hD'o, hD'c, hD'D, hD'sub, hD'fr, U, hUo, hιU, hUc,
      hUW, hUZ⟩ :=
    exists_levels_and_isOpen_subset hφ1 hδ₀ hK hφc hD (subset_union_left.trans hDφ) hφ'1 hφ'φ
      hιcb hιD (hU₀.inter hΦGo) (subset_inter hιU₀ hιG) hφι
  have hUD' : closure U ⊆ D' := fun x hx ↦ (hUW hx).2
  -- Step 4: the surrounding for `U` and `Ns`.
  obtain ⟨S⟩ := hU' U hUo hιU Ns hNso hsphNs
  obtain ⟨c, hc, hcf⟩ := S.exists_join_eventuallyEq
  have hhmono : StrictMono S.convexReparam := strictMono_of_deriv_pos S.deriv_convexReparam_pos
  have hhd : Differentiable ℝ S.convexReparam := S.contDiff_convexReparam.differentiable (by simp)
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 S.join := S.contMDiff_join.of_le (by simp)
  -- Off `U`, `f = φ` near every point.
  have hfφ : ∀ x ∉ U, S.join =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [S.surround_eventuallyEq x hx] with y hy
    exact hhmono.injective (by simpa [S.surround_eq] using hy)
  have hfδ₀ : IsCompact (S.join ⁻¹' Iic δ₀) :=
    (hUc.union hK).of_isClosed_subset (isClosed_Iic.preimage S.contMDiff_join.continuous)
      fun x hx ↦ by
        by_cases hxU : x ∈ U
        · exact .inl (subset_closure hxU)
        · exact .inr (show φ x ≤ δ₀ from (hfφ x hxU).eq_of_nhds ▸ hx)
  have hf0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) S.join 0 :=
    IsRegularValue.of_scalar_comp (hf1.mdifferentiable one_ne_zero)
      (S.deriv_convexReparam_pos 0).ne'
      (by rw [S.convexReparam_zero, ← S.surround_eq]; exact S.isRegularValue_surround)
  -- Step 5: `ε₀ > 0`, any, and the level `δ''`.
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, 0 < ε₀ := ⟨1, one_pos⟩
  obtain ⟨δ'', hδ''pos, hδ''b, hδ''₀, hfδ'', hψδ'', hfneg⟩ :=
    exists_level_of_isRegularValue S.contMDiff_join S.contMDiff_surround hδ₀ hfδ₀ hf0
      (fun x hx ↦ S.isManifoldStrictlyPlurisubharmonicAt_surround x (by
        rw [S.surround_eq, Function.comp_apply, ← S.convexReparam_zero]
        exact hhmono.monotone hx))
      (lt_min hδ₁ hc)
  have hδ''₁ : δ'' < δ₁ := hδ''b.trans_le (min_le_left _ _)
  have hδ''c : δ'' < c := hδ''b.trans_le (min_le_right _ _)
  -- Step 6: `δ₃` and `A`, with the bounds of `φ'` on the closure of `D'`.
  have hφ'cl : ContinuousOn φ' (closure D') := hφ'D.continuousOn.mono hD'D
  obtain ⟨lo, hlo⟩ := (hD'c.bddBelow_image hφ'cl)
  obtain ⟨hi, hhi⟩ := (hD'c.bddAbove_image hφ'cl)
  have hlo' : ∀ x ∈ closure D', lo ≤ φ' x := fun x hx ↦ hlo (mem_image_of_mem _ hx)
  have hhi' : ∀ x ∈ closure D', φ' x ≤ hi := fun x hx ↦ hhi (mem_image_of_mem _ hx)
  set δ₃ := δ'' / 2
  have hδ₃ : 0 < δ₃ := half_pos hδ''pos
  obtain ⟨A, hA, hAa₀, hAlo, hAhi⟩ :=
    exists_pos_mul_lt_and_mul_sub_two_mul_lt hhmono S.convexReparam_zero ha₀ hδ₃ ε₀ lo hi
  set g : ℝ → ℝ := fun t ↦ A * S.convexReparam t - 2 * ε₀
  have hgmono : StrictMono g := (hhmono.const_mul hA).add_const _
  have hgd : ∀ t, deriv g t ≠ 0 := fun t ↦ by
    simp only [g]
    rw [deriv_sub_const, deriv_const_mul _ (hhd t)]
    exact (mul_pos hA (S.deriv_convexReparam_pos t)).ne'
  have hgS : g ∘ S.join = fun y ↦ A * S.surround y + -(2 * ε₀) := by
    ext y; simp [g, S.surround_eq, sub_eq_add_neg]
  have hS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g ∘ S.join) := by
    rw [hgS]; exact (contMDiff_const.mul S.contMDiff_surround).add contMDiff_const
  obtain ⟨hκs, hκ', hκ'', hκid⟩ :=
    smoothedMax_id_mul_sub_two_mul S.contDiff_convexReparam (by simp) S.convexReparam_zero
      S.deriv_convexReparam_pos S.iteratedDeriv_two_convexReparam_nonneg
    hε₀ hA hAa₀.le
  set κ : ℝ → ℝ := fun y ↦ smoothedMax ε₀ y (A * S.convexReparam y - 2 * ε₀)
  set ψ' := D'.piecewise (fun y ↦ smoothedMax ε₀ (φ' y) (g (S.join y))) (g ∘ S.join)
  have hδ₃₂ : δ₃ < δ₂ := (half_lt_self hδ''pos).trans (hδ''₁.trans hδ₁₂)
  -- On the frontier of `D'`, which misses the closure of `U`, `S = g ∘ φ > φ' + ε₀`.
  have hfr : ∀ x ∈ frontier D', φ' x + ε₀ < g (S.join x) := by
    intro x hx
    have hxU : x ∉ U := fun hxU ↦ (hD'o.frontier_eq ▸ hx).2 (hUD' (subset_closure hxU))
    have hφx : δ₂ ≤ φ x := hD'fr hx
    rw [(hfφ x hxU).eq_of_nhds]
    calc φ' x + ε₀ ≤ hi + ε₀ := by gcongr; exact hhi' x hx.1
      _ < g δ₃ := hAhi
      _ ≤ g (φ x) := hgmono.monotone (hδ₃₂.le.trans hφx)
  -- On the band `|S - φ'| < ε₀` inside `D'`, `|f| < δ₃`.
  have hfband : ∀ x ∈ closure D', |g (S.join x) - φ' x| < ε₀ → S.join x ∈ Ioo (-δ₃) δ₃ :=
    fun x hx hxb ↦ by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hxb
      exact ⟨hgmono.lt_iff_lt.1 (by linarith [hlo' x hx]),
        hgmono.lt_iff_lt.1 (by linarith [hhi' x hx])⟩
  -- Near points off `U` where `φ < 0`, `ψ' = κ ∘ φ`.
  have hκφ : ∀ x ∉ U, φ x < 0 → ψ' =ᶠ[𝓝 x] κ ∘ φ := by
    intro x hxU hφx
    have hneg : ∀ᶠ y in 𝓝 x, φ y < 0 := hφ.continuous.continuousAt.eventually_lt_const hφx
    filter_upwards [hfφ x hxU, hneg] with y hfy hy
    have hyD' : y ∈ D' := hD'sub (.inl (show φ y < δ₂ from hy.trans hδ₂.1))
    simp only [ψ', piecewise_eq_of_mem _ _ _ hyD', Function.comp_apply, κ, g, hfy,
      hφ'φ (show φ y ≤ 0 from hy.le)]
  -- The open set `V'` on which `ψ' = φ'`.
  obtain ⟨V', hV'o, hV'eq, hV'sub⟩ := exists_isOpen_eqOn_piecewise_smoothedMax_left hε₀ hD'o
    (hφ'D.continuousOn.mono fun x hx ↦ hD'D (subset_closure hx))
    (f := φ') (g := g ∘ S.join) hS.continuous.continuousOn
  -- On `[a₀, 0]`, `A * h y - ε₀ < y`, by convexity of `h`.
  have hAy : ∀ y ∈ Icc a₀ 0, A * S.convexReparam y - ε₀ < y := fun y hy ↦ by
    have := ((convexOn_univ_of_iteratedDeriv_two_nonneg (S.contDiff_convexReparam.of_le (by simp))
      S.iteratedDeriv_two_convexReparam_nonneg).smul hA.le).sub_id_lt_of_mem_Icc (mem_univ _)
      (mem_univ _) (c := ε₀)
      (by simp only [smul_eq_mul]; linarith) (by simp [S.convexReparam_zero, hε₀]) hy
    simp only [smul_eq_mul] at this
    linarith
  have hιV' : ι '' closedBall 0 1 ∪ (φ ⁻¹' Icc a₀ 0 \ U) ⊆ V' := by
    rintro x (⟨y, hy, rfl⟩ | ⟨hx, hxU⟩)
    · refine hV'sub ⟨hUD' (subset_closure (hιU (mem_image_of_mem _ hy))), ?_⟩
      have hfx : S.join (ι y) < 0 := by
        have := S.image_closedBall_subset_surround_neg (mem_image_of_mem _ hy)
        rw [mem_ofPred_eq, S.surround_eq, Function.comp_apply, ← S.convexReparam_zero] at this
        exact hhmono.lt_iff_lt.1 this
      have hφ'y : 0 ≤ φ' (ι y) := by
        rw [hφ'ι y (closedBall_subset_ball hr hy)]
        have : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
        exact mul_nonneg hφ'0.le (by nlinarith [norm_nonneg y])
      have : g (S.join (ι y)) < g 0 := hgmono hfx
      simp only [Function.comp_apply, g, S.convexReparam_zero] at this ⊢
      linarith
    · have hxD' : x ∈ D' := hD'sub (.inl (show φ x < δ₂ from hx.2.trans_lt hδ₂.1))
      refine hV'sub ⟨hxD', ?_⟩
      simp only [Function.comp_apply, g, (hfφ x hxU).eq_of_nhds, hφ'φ (show φ x ≤ 0 from hx.2)]
      linarith [hAy _ hx]
  have hψ'V' : EqOn ψ' φ' V' := hV'eq
  -- The level `c₀ = g δ''` and the hypotheses of the lemmas on the glued function.
  have hψ'smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ' :=
    contMDiff_piecewise_smoothedMax hε₀ hD hD'o hD'D hφ'D hS hfr
  have hι0 : ι 0 ∈ ι '' closedBall 0 1 := mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  -- On the disc, `φ' ≤ hi < g δ₃ < g δ''`.
  have hιc : ∀ x ∈ ι '' closedBall 0 1, φ' x < g δ'' := fun x hx ↦ by
    have := hhi' _ (subset_closure (hUD' (subset_closure (hιU hx))))
    have := hgmono (half_lt_self hδ''pos)
    linarith
  have hc₀ : φ' (ι 0) < g δ'' := hιc _ hι0
  have hκ0 : κ 0 = 0 := hκid ⟨ha₀.le, le_rfl⟩
  have hκc : ∀ y < 0, κ y < g δ'' := fun y hy ↦
    ((strictMono_of_deriv_pos hκ') hy).trans_le (hκ0.trans_le (hφ'0.trans hc₀).le)
  have hp₀ : ψ' (ι 0) < g δ'' := by rw [hψ'V' (hιV' (.inl hι0))]; exact hc₀
  have hfc : ∀ x ∈ criticalPoints 𝓘(ℝ, E) S.join, S.join x ≤ δ'' →
      x = ι 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ S.join =ᶠ[𝓝 x] φ := fun x hx hxδ ↦
    eq_or_mem_criticalPoints_of_comp_of_neg (hf1.mdifferentiable one_ne_zero) S.convexReparam_zero
      S.deriv_convexReparam_pos
      (S.surround_eq ▸ S.eq_or_mem_criticalPoints_of_surround_nonpos) hx (hfneg x hx hxδ)
  have hφcδ : criticalPoints 𝓘(ℝ, E) φ ∩ φ ⁻¹' Icc 0 δ'' = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx ↦ hφc x ⟨hx.2.1, hx.2.2.trans hδ''₀⟩ hx.1
  have hband : ∀ x ∈ D', x ≠ ι 0 → |g (S.join x) - φ' x| < ε₀ → ∀ μ : ℝ, 0 < μ →
      mvfderiv 𝓘(ℝ, E) (g ∘ S.join) x ≠ -μ • mvfderiv 𝓘(ℝ, E) φ' x := by
    intro x hx hx0 hxb μ hμ
    obtain ⟨h₁, h₂⟩ := hfband x (subset_closure hx) hxb
    have hδ₃'' : δ₃ < δ'' := half_lt_self hδ''pos
    exact mvfderiv_comp_ne_neg_smul_of_eventuallyEq_or_comp_symm hcf S.handleLevel_eventuallyEq
      hband₁ (S.image_handle_subset.trans fun y hy ↦ (hUW (subset_closure hy)).1.2)
      (hGsub.trans inter_subset_left)
      (hGΨ S.handle S.fderiv_handle_modelDisc_modelDiscProj_nonpos
        S.fderiv_handle_sub_modelDisc_modelDiscProj_pos)
      (fun y hy ν hν ↦ (hNs (1 / 8) le_rfl S.level S.handleLevel
        S.exists_norm_fderiv_level_comp_chart_sub_le
        S.exists_norm_fderiv_handleLevel_comp_chart_sub_le y (S.outer_subset hy).1.2 ν hν).2)
      (by linarith) ⟨by linarith, by linarith⟩ (by rwa [hΦ0]) (hf1.mdifferentiableAt one_ne_zero)
      (hhd _) (S.deriv_convexReparam_pos _) hA (2 * ε₀) hμ
  have hUφ : Disjoint U (criticalPoints 𝓘(ℝ, E) φ ∩ φ ⁻¹' Iio 0) :=
    (hUZ.mono_left subset_closure).mono_right (inter_subset_inter_right _
      fun y (hy : φ y < 0) ↦ show φ y ≤ δ₀ from hy.le.trans hδ₀.le)
  have hφ'd : MDifferentiableOn 𝓘(ℝ, E) 𝓘(ℝ) φ' D := hφ'D.mdifferentiableOn (by simp)
  have hfd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) S.join := S.contMDiff_join.mdifferentiable (by simp)
  refine ⟨U, hUo, hUc, hιU, fun x hx ↦ show x ∈ U₀ ∩ D from ⟨(hUW (subset_closure hx)).1.1,
      hD'D (subset_closure (hUD' (subset_closure hx)))⟩, κ, hκs, hκ', hκ'', hκid, hκ0, ψ',
    hψ'smooth,
    g δ'', hc₀, V', hV'o, hψ'V', hιV', hκφ, fun x hx ↦ ?_,
    isCompact_piecewise_smoothedMax_comp_le hε₀ hgmono hψ'smooth.continuous hfδ'',
    isRegularValue_piecewise_smoothedMax hε₀ hD hD'o hD'D hφ.continuous hφ'd hfd hgmono hgd hfr
      hφ'φ hφ'c hfc hφcδ hband hUφ hκφ hp₀ hκc, ?_, fun x hx hxc ↦
    eq_or_mem_criticalPoints_of_mem_criticalPoints_piecewise_smoothedMax hε₀ hD hD'o hD'D
      hφ.continuous hφ'd hfd hgmono hgd hfr hφ'φ hφ'c hfc hφcδ hband hUφ hκφ hx hxc⟩
  · refine isManifoldStrictlyPlurisubharmonicAt_piecewise_smoothedMax_comp (n := ⊤) (by simp) hε₀
      hD hD'o hD'D hφ'D (fun y hy ↦ hφ's y (hD'D (subset_closure hy))) hgmono hS
      (fun y hy ↦ ?_) hfr hx
    rw [hgS]
    exact (hψδ'' y hy).const_mul_add _ hA
  · rintro x (hx | ⟨hx, hxU⟩)
    · rw [mem_ofPred_eq, hψ'V' (hιV' (.inl hx))]
      exact hιc x hx
    · rw [mem_ofPred_eq]
      rcases (show φ x ≤ 0 from hx).lt_or_eq with hlt | heq
      · rw [(hκφ x hxU hlt).eq_of_nhds]
        exact hκc _ hlt
      · rw [hψ'V' (hιV' (.inr ⟨⟨heq ▸ ha₀.le, heq.le⟩, hxU⟩)), hφ'φ (show φ x ≤ 0 from heq.le),
          heq]
        exact hφ'0.trans hc₀

end IsJOrthogonallyAttached

end SymplecticGeometry

end
