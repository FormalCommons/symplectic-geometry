/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.NormalForm

import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Lemmas
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Interpolation
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Handle
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Basic
import SymplecticGeometry.Topology.MetricSpace.Ball
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# The model handle function joined to the normal form near the attaching sphere

Let `M` be a Hausdorff complex manifold, `ι : ℝᵏ → M` a smooth embedding with totally real
tangent images at the points of `sphere 0 1` and `Φ` a chart along it from `ℂᵏ × ℂᵐ`,
holomorphic to order `N ≥ 2` along the core, with `Φ ∘ modelDisc k m = ι`. Let `θ : M → ℝ`
be smooth and equal to the model level `modelLevel k m ∘ Φ.symm` on an open set `V₀`
containing `ι '' sphere 0 1`, as
`SymplecticGeometry.IsJOrthogonallyAttached.exists_normalForm` gives it. This file changes `θ`
once more near the sphere, into a function `θ'` equal to `(1 + Ψst) ∘ Φ.symm` there, where
`Ψst = modelHandle k m 1 64` is the model handle function of the standard handle. This is the
second interpolation of Step 5 of the proof of Theorem 8.5 of Cieliebak–Eliashberg.

The model level is `1 + modelHandle k m 1 2` (`SymplecticGeometry.modelLevel_eq`), so it
differs from `1 + Ψst` by `-62 t`, with `(s, t) = shape p`; `t` vanishes with its differential
on the core `range (modelDisc k m)`. So `θ` and `(1 + Ψst) ∘ Φ.symm` have the same 1-jet at the
points `ι y` with `ι y ∈ V₀`, a neighbourhood of the sphere. Both are strictly plurisubharmonic
at the points of `ι '' sphere 0 1`: near them `θ` is the model level read through `Φ`, which
`exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm` covers, and
`exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm`
covers `(1 + Ψst) ∘ Φ.symm`.
The interpolation along a totally real submanifold, in the form
`IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_interpolate_norm_fderiv_comp_sub_le`
that also bounds the differential read through the chart `Φ` (the route of Proposition 3.26 of
Cieliebak–Eliashberg), is applied to the disc `ι` itself with the compact set `K = sphere 0 1`,
with `O = Φ.target` and with `V₀` as the open set that contains the change. It gives `θ'`,
smooth on `Φ.target` and equal to `θ` near every point off a set inside `Φ.target`, hence smooth
on `M`.

The file then assembles Step 5. The normal form (`exists_normalForm`, with `N = 8`) gives `σ` and
the chart `Φ`, whose differential at `0` maps `0 × ℂᵐ` into a given complex complement `C` of the
tangent image, before the open set `U` is given; the later steps use `U`. After the normal form and
`θ'`, `exists_modelSurround_comp_modelChart_symm` gives the function `Ψ` inside the bent
hypersurface on a handle `H γ = {t ≤ γ², s ≤ (1 + γ)²}`, read through `Φ`. The widths are chosen
with the lemmas of `Surround/Shape/Handle.lean`: a shell around the sphere inside the set where
`θ' = (1 + Ψst) ∘ Φ.symm`, and a handle `H γ'` inside `U` on whose part `s ≤ (1 - ε)²` the
function `φ` is positive. A cutoff `β` equal to `1` near `H γ` with compact support in `H γ'`
(`exists_contDiff_cutoff_setOfPred_shape_le`) joins `θ'` to `(1 + Ψ) ∘ Φ.symm` into
`f = θ' + 1_{Φ.target} · (β ∘ Φ.symm) • ((1 + Ψ) ∘ Φ.symm - θ')`, smooth by
`PartialDiffeomorph.contMDiff_add_indicator_smul_sub`: off `H γ` and where `s ≤ 4` we have
`Ψ = Ψst`, so the join changes nothing near the shell, and below the shell both functions are
positive. Off the interior of `H γ`
and below the shell, the support of `β` is compact and `f` is positive on it, so it has a
positive lower bound `c` there; so the description of `f` near the points of `{f ≤ 0}` holds on
`{f < c}`. At a point `modelDisc k m x` of the core with `1 < ‖x‖`, where `t = 0`, the model
level and `1 + Ψst` are `1 - ‖x‖²`, and `1 + Ψ = 1 + e (-‖x‖²) < 1 + e (-1) < 0` where the cutoff
does not vanish; so `f`, which lies between these and `φ`, is negative there wherever `φ` is.

For a given `η > 0`, the differentials of `θ` (from `exists_normalForm`) and of `θ'` read
through `Φ` are convex combinations of those of the functions they join, up to `η` times the
norm of the first.

## Main results

* `SymplecticGeometry.exists_interpolate_const_add_modelHandle_comp_symm`: open sets
  `V ⊆ W ⊆ V₀ ∩ Φ.target` about `ι '' sphere 0 1` and a smooth `θ'` equal to
  `(1 + Ψst) ∘ Φ.symm` on `V`, to `θ` near every point off `W`, between the two everywhere,
  and strictly plurisubharmonic and without critical points on `W`, if `θ` has no critical
  point on `ι '' sphere 0 1`, with a bound on the differential of `θ' ∘ Φ`.
* `SymplecticGeometry.ModelSurroundChart` and `SymplecticGeometry.ModelSurroundImplant`: the
  conclusion of `exists_modelSurround_implant`, split into the data chosen before the open sets
  (`σ` and `Φ`) and the data chosen for given `U` and `U₁` (`θ`, `θ'`, the widths, `Ψ`, `g`,
  `f` and `h`).
* `SymplecticGeometry.IsJOrthogonallyAttached.exists_modelSurround_implant`: a smooth `f` equal
  to `φ` off `W₀ ∪ Φ '' H γ'` and to `(1 + Ψ) ∘ Φ.symm` on `Φ '' H γ`, with no critical
  points in `{f ≤ 0}` but `ι (σ 0)` and critical points of `φ` near which `f = φ`, equal to `θ'`
  or to the model near every point of `{f < c}` for some `c > 0`, with `0` a regular value and
  the disc in `{f < 0}`, negative at the points of the core beyond the sphere where `φ < 0`,
  and `h y = g (y - 1) - g (-1)` with `h ∘ f` strictly plurisubharmonic on `{f ≤ 0}`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.26 and Step 5 of the proof of Theorem 8.5.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {k m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] {N : ℕ}

/-- **The model handle function joined to the normal form near the attaching sphere.** Let
`ι : ℝᵏ → M` be a smooth embedding into a Hausdorff complex manifold, with totally real
tangent images at the points of `sphere 0 1`, and `Φ` a smooth partial diffeomorphism from
`ℂᵏ × ℂᵐ` to `M`, holomorphic to order `N ≥ 2` along the core, with `Φ ∘ modelDisc k m = ι`.
Let `θ : M → ℝ` be smooth, equal to `modelLevel k m ∘ Φ.symm` on an open set
`V₀ ⊇ ι '' sphere 0 1`, and without critical points on `ι '' sphere 0 1`. With
`Ψst = modelHandle k m 1 64`, there
are open sets `V ⊆ W` with `ι '' sphere 0 1 ⊆ V` and `W ⊆ V₀ ∩ Φ.target`, and a smooth
`θ' : M → ℝ` equal to `(1 + Ψst) ∘ Φ.symm` on `V`, to `θ` near every point outside `W`,
lying between `θ` and `(1 + Ψst) ∘ Φ.symm` everywhere, and strictly plurisubharmonic and
without critical points at every point of `W`. Moreover, for a given `0 < η`, at every
`p ∈ Φ.source` there is `t ∈ [0, 1]` such that `fderiv ℝ (θ' ∘ Φ) p` differs from
`(1 - t) • fderiv ℝ (θ ∘ Φ) p + t • fderiv ℝ Ψst p` by at most `η * ‖fderiv ℝ (θ ∘ Φ) p‖`.

The interpolation along a totally real submanifold is applied to the disc `ι` with the compact
set `K = sphere 0 1`. -/
theorem exists_interpolate_const_add_modelHandle_comp_symm
    {ι : EuclideanSpace ℝ (Fin k) → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap))
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hval : ∀ x, Φ (modelDisc k m x) = ι x)
    (hΦ : IsHolomorphicToOrderAlongCore N Φ) (hN : 2 ≤ N)
    {V₀ : Set M} (hV₀ : IsOpen V₀) (hιV₀ : ι '' sphere 0 1 ⊆ V₀)
    {θ : M → ℝ} (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (hθV₀ : EqOn θ (modelLevel k m ∘ Φ.symm) V₀)
    (hθc : ∀ x ∈ ι '' sphere 0 1, mvfderiv 𝓘(ℝ, E) θ x ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ V W : Set M, IsOpen V ∧ IsOpen W ∧ ι '' sphere 0 1 ⊆ V ∧ V ⊆ W ∧ W ⊆ V₀ ∩ Φ.target ∧
      ∃ θ' : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ' ∧
        EqOn θ' ((fun p ↦ 1 + modelHandle k m 1 64 p) ∘ Φ.symm) V ∧
        (∀ x ∉ W, θ' =ᶠ[𝓝 x] θ) ∧
        (∀ x, min (θ x) (1 + modelHandle k m 1 64 (Φ.symm x)) ≤ θ' x ∧
          θ' x ≤ max (θ x) (1 + modelHandle k m 1 64 (Φ.symm x))) ∧
        (∀ x ∈ W, IsManifoldStrictlyPlurisubharmonicAt E θ' x) ∧
        (∀ x ∈ W, mvfderiv 𝓘(ℝ, E) θ' x ≠ 0) ∧
        ∀ p ∈ Φ.source, ∃ t ∈ Icc (0 : ℝ) 1,
          ‖fderiv ℝ (θ' ∘ Φ) p - ((1 - t) • fderiv ℝ (θ ∘ Φ) p +
            t • fderiv ℝ (modelHandle k m 1 64) p)‖ ≤ η * ‖fderiv ℝ (θ ∘ Φ) p‖ := by
  have hsrc := hΦ.range_modelDisc_subset_source
  set ψ : M → ℝ := (fun p ↦ 1 + modelHandle k m 1 64 p) ∘ Φ.symm
  have hsph : Φ '' (modelDisc k m '' sphere 0 1) = ι '' sphere 0 1 := by
    rw [image_image]
    exact image_congr fun x _ ↦ hval x
  -- Both the model level and `1 + Ψst` are strictly plurisubharmonic through `Φ` near the sphere.
  obtain ⟨V₁, -, hV₁t, hsV₁, hψs⟩ :=
    exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp_modelChart_symm
      Φ hΦ hN (a := 1) (b := 64) (by norm_num) (by norm_num)
  obtain ⟨V₂, -, -, hsV₂, hlev⟩ :=
    exists_isOpen_isManifoldStrictlyPlurisubharmonicAt_modelLevel_comp_modelChart_symm Φ hΦ hN
  rw [hsph] at hsV₁ hsV₂
  have hψsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ Φ.target :=
    (contDiff_const.add (contDiff_modelHandle 1 64)).contMDiff.comp_contMDiffOn
      Φ.symm.contMDiffOn
  -- Near the points of `V₀`, `θ` is the model level read through `Φ`.
  have hθloc {x : M} (hx : x ∈ V₀) : θ =ᶠ[𝓝 x] modelLevel k m ∘ Φ.symm :=
    eventuallyEq_of_mem (hV₀.mem_nhds hx) hθV₀
  -- The 1-jets of `θ` and `ψ` agree at the points `ι y` of `V₀`.
  have hjet (y : EuclideanSpace ℝ (Fin k)) (hy : ι y ∈ V₀) :
      θ (ι y) = ψ (ι y) ∧ mvfderiv 𝓘(ℝ, E) θ (ι y) = mvfderiv 𝓘(ℝ, E) ψ (ι y) := by
    have hp : Φ.symm (ι y) = modelDisc k m y := hval y ▸ Φ.left_inv (hsrc (mem_range_self y))
    have hιt : ι y ∈ Φ.target := hval y ▸ Φ.map_source (hsrc (mem_range_self y))
    refine ⟨?_, ?_⟩
    · rw [hθV₀ hy, Function.comp_apply, hp]
      simp only [ψ, Function.comp_apply, hp, modelLevel_modelDisc, modelHandle_modelDisc]
      ring
    -- On the core, `t` and its differential vanish, so the two differentials agree.
    have hfd : fderiv ℝ (modelLevel k m) (modelDisc k m y) =
        fderiv ℝ (fun p ↦ 1 + modelHandle k m 1 64 p) (modelDisc k m y) := by
      rw [fderiv_const_add, fderiv_modelHandle_one_modelDisc]
    rw [(hθloc hy).mvfderiv_eq]
    ext v
    rw [mvfderiv_comp_apply_of_differentiableAt
        ((contDiff_modelLevel (n := 1)).differentiable one_ne_zero _)
        (Φ.symm.mdifferentiableAt (by simp) hιt),
      mvfderiv_comp_apply_of_differentiableAt
        ((contDiff_const.add (contDiff_modelHandle (n := 1) 1 64)).differentiable
          one_ne_zero _)
        (Φ.symm.mdifferentiableAt (by simp) hιt), hp, hfd]
  have hιt : ι '' sphere 0 1 ⊆ Φ.target := hsV₁.trans hV₁t
  obtain ⟨V, W, hV, hW, hKV, hVW, hWV₀, θ', hθ'O, hθ'ψ, hθ'θ, hθ's, hθ'b, hθ'c, hθ'η⟩ :=
    hι.exists_isManifoldStrictlyPlurisubharmonicAt_interpolate_norm_fderiv_comp_sub_le
      (isCompact_sphere 0 1) hιR Φ.open_target hιt hθ.contMDiffOn hψsm
      (fun x hx ↦ (hlev x (hsV₂ hx)).congr_of_eventuallyEq (hθloc (hιV₀ hx)))
      (fun x hx ↦ hψs 1 x (hsV₁ hx))
      (eventually_of_mem ((hV₀.preimage hι.contMDiff.continuous).mem_nhdsSet.2
        fun y hy ↦ hιV₀ ⟨y, hy, rfl⟩) hjet) hV₀ hιV₀ hθc Φ (by simp) hιt hη
  refine ⟨V, W, hV, hW, hKV, hVW, fun x hx ↦ (hWV₀ hx).1, θ', fun x ↦ ?_, hθ'ψ, hθ'θ, hθ'b,
    hθ's, hθ'c, fun p hp ↦ ?_⟩
  · by_cases hx : x ∈ Φ.target
    · exact hθ'O.contMDiffAt (Φ.open_target.mem_nhds hx)
    · exact (hθ x).congr_of_eventuallyEq (hθ'θ x fun hxW ↦ hx (hWV₀ hxW).2)
  · -- On the open set `Φ.source`, `ψ ∘ Φ` is `1 + Ψst`, whose derivative is that of `Ψst`.
    have hd : fderiv ℝ (ψ ∘ Φ) p = fderiv ℝ (modelHandle k m 1 64) p :=
      (Φ.toOpenPartialHomeomorph.eventuallyEq_comp_symm_comp
        (f := fun q ↦ 1 + modelHandle k m 1 64 q) hp).fderiv_eq.symm.trans (fderiv_const_add _)
    rw [← hd]
    exact hθ'η p hp

section Steps

/-! ### Steps of `IsJOrthogonallyAttached.exists_modelSurround_implant` -/

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- The widths of the shell and of the handle in `exists_modelSurround_implant`. Let `Φ` be a
chart with `Φ ∘ modelDisc k m = ι'`, let `V` and `U` be open sets containing `ι' '' sphere 0 1`
and `ι' '' closedBall 0 1`, and let `φ` be continuous and positive at the points `ι' y` with
`‖y‖ < 1`. Then for `0 < γ₀ ≤ 1` there are `0 < γ' < ε < γ₀` such that `Φ` is defined on the
shell of width `ε` and maps it into `V`, is defined on the handle of width `γ'` and maps it into
`U`, and `φ ∘ Φ` is positive on the part `s ≤ (1 - ε) ^ 2` of that handle. -/
private theorem exists_shell_subset_handle_subset
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞)
    (hsrc : range (modelDisc k m) ⊆ Φ.source) {ι' : EuclideanSpace ℝ (Fin k) → M}
    (hval : ∀ y, Φ (modelDisc k m y) = ι' y) {V U : Set M} (hV : IsOpen V)
    (hsV : ι' '' sphere 0 1 ⊆ V) (hU : IsOpen U) (hιU : ι' '' closedBall 0 1 ⊆ U)
    {φ : M → ℝ} (hφ : Continuous φ) (hφpos : ∀ y, ‖y‖ < 1 → 0 < φ (ι' y)) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₀1 : γ₀ ≤ 1) :
    ∃ ε γ', 0 < γ' ∧ γ' < ε ∧ ε < γ₀ ∧
      {p | (shape p).2 ≤ ε ^ 2 ∧ (1 - ε) ^ 2 ≤ (shape p).1 ∧ (shape p).1 ≤ (1 + ε) ^ 2} ⊆
        Φ.source ∩ Φ ⁻¹' V ∧
      {p | (shape p).2 ≤ γ' ^ 2 ∧ (shape p).1 ≤ (1 + γ') ^ 2} ⊆ Φ.source ∩ Φ ⁻¹' U ∧
      ∀ p ∈ {p | (shape p).2 ≤ γ' ^ 2 ∧ (shape p).1 ≤ (1 + γ') ^ 2},
        (shape p).1 ≤ (1 - ε) ^ 2 → 0 < φ (Φ p) := by
  have hdisc {S : Set (EuclideanSpace ℝ (Fin k))} {O : Set M} (hSO : ι' '' S ⊆ O) :
      modelDisc k m '' S ⊆ Φ.source ∩ Φ ⁻¹' O := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hsrc (mem_range_self y), by rw [mem_preimage, hval]; exact hSO ⟨y, hy, rfl⟩⟩
  obtain ⟨ε, hε, hεV⟩ := exists_setOfPred_shape_shell_subset
    (Φ.isOpen_inter_preimage hV) (hdisc hsV) hγ₀
  obtain ⟨γ₁, hγ₁, hγ₁U⟩ := exists_setOfPred_shape_le_subset
    (Φ.isOpen_inter_preimage hU) (hdisc hιU) hε.1
  obtain ⟨γ₂, hγ₂, hγ₂φ⟩ := exists_setOfPred_shape_le_inter_setOfPred_shape_le_subset
    (Φ.isOpen_inter_preimage (isOpen_lt continuous_const hφ))
    (r := 1 - ε) (by linarith [hε.2])
    (hdisc fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hφpos y (by
      linarith [mem_closedBall_zero_iff.1 hy, hε.1])) hε.1
  have hγ'0 : 0 < min γ₁ γ₂ := lt_min hγ₁.1 hγ₂.1
  have hmono {a : ℝ} (ha : min γ₁ γ₂ ≤ a) :=
    setOfPred_shape_le_subset_setOfPred_shape_le (k := k) (m := m) hγ'0.le ha
  exact ⟨ε, min γ₁ γ₂, hγ'0, (min_le_left _ _).trans_lt hγ₁.2, hε.2, hεV,
    (hmono (min_le_left _ _)).trans hγ₁U,
    fun p hp hs ↦ (hγ₂φ ⟨hmono (min_le_right _ _) hp, hs⟩).2⟩

/-- In `exists_modelSurround_implant`, `θ'` is positive at the points `Φ p` with `p ∈ Φ.source`,
`s p < 1` and `0 < φ (Φ p)`, if `θ` is at least the minimum of `φ` and the model level
`modelLevel k m ∘ Φ.symm` on `W₀` and equal to `φ` near every point off `W₀`, and if `θ'` is
at least the minimum of `θ` and `1 + Ψst ∘ Φ.symm` everywhere. -/
private theorem pos_of_pos_of_shape_fst_lt_one
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    {φ θ θ' : M → ℝ} {W₀ : Set M} (hθφ : ∀ x ∉ W₀, θ =ᶠ[𝓝 x] φ)
    (hθb : ∀ x ∈ W₀, min (φ x) (modelLevel k m (Φ.symm x)) ≤ θ x)
    (hθ'b : ∀ x, min (θ x) (1 + modelHandle k m 1 64 (Φ.symm x)) ≤ θ' x)
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hp : p ∈ Φ.source)
    (hs : (shape p).1 < 1) (hφp : 0 < φ (Φ p)) : 0 < θ' (Φ p) := by
  have hθp : 0 < θ (Φ p) := by
    by_cases hW : Φ p ∈ W₀
    · refine (lt_min hφp ?_).trans_le (hθb _ hW)
      rw [← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv hp]
      exact modelLevel_pos hs
    · rw [(hθφ _ hW).eq_of_nhds]
      exact hφp
  refine (lt_min hθp ?_).trans_le (hθ'b _)
  rw [← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv hp]
  exact one_add_modelHandle_one_pos (by norm_num) hs

/-- In `exists_modelSurround_implant`, the join `f` is negative at the points `Φ (ι₀ x)` of the
core with `1 < ‖x‖`, `ι₀ x ∈ Φ.source` and `φ (Φ (ι₀ x)) < 0`, where `ι₀ = modelDisc k m`. Here
`f` is on `Φ.target` the join `θ' + (β ∘ Φ.symm) * ((1 + Ψ) ∘ Φ.symm - θ')` by a cutoff `β` with
values in `[0, 1]` that vanishes where `4 < s`; `θ` is equal to `φ` near every point off `W₀`
and at most the maximum of `φ` and the model level `modelLevel k m ∘ Φ.symm` on `W₀`; `θ'` is
at most the maximum of `θ` and `1 + Ψst ∘ Φ.symm` everywhere; `Ψ = e ∘ Ψst` where `s ≤ 4` and
`t < t₀`, for a strictly increasing `e` and `t₀ > 0`; and `Ψ ∘ ι₀ < -1` on the closed unit
ball. -/
private theorem neg_of_one_lt_norm
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    {φ θ θ' f : M → ℝ} {Ψ β : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ}
    {W₀ : Set M} {e : ℝ → ℝ} {t₀ : ℝ} (hθφ : ∀ x ∉ W₀, θ =ᶠ[𝓝 x] φ)
    (hθb : ∀ x ∈ W₀, θ x ≤ max (φ x) (modelLevel k m (Φ.symm x)))
    (hθ'b : ∀ x, θ' x ≤ max (θ x) (1 + modelHandle k m 1 64 (Φ.symm x)))
    (hβ01 : range β ⊆ Icc 0 1) (hβ4 : ∀ p, β p ≠ 0 → (shape p).1 ≤ 4)
    (hfΦ : ∀ x ∈ Φ.target, f x = θ' x + β (Φ.symm x) * (1 + Ψ (Φ.symm x) - θ' x))
    (he : StrictMono e) (ht₀ : 0 < t₀)
    (hΨe : ∀ p, (shape p).1 ≤ 4 → (shape p).2 < t₀ → Ψ p = e (modelHandle k m 1 64 p))
    (hΨdisc : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, Ψ (modelDisc k m x) < -1)
    {x : EuclideanSpace ℝ (Fin k)} (hx : 1 < ‖x‖) (hxsrc : modelDisc k m x ∈ Φ.source)
    (hφx : φ (Φ (modelDisc k m x)) < 0) : f (Φ (modelDisc k m x)) < 0 := by
  have hl : Φ.symm (Φ (modelDisc k m x)) = modelDisc k m x := Φ.left_inv hxsrc
  have hs : 1 < ‖x‖ ^ 2 := by nlinarith
  -- `θ` is `φ` there, or at most the maximum of `φ` and the model level `1 - ‖x‖²`.
  have hθ : θ (Φ (modelDisc k m x)) < 0 := by
    by_cases hW : Φ (modelDisc k m x) ∈ W₀
    · refine (hθb _ hW).trans_lt (max_lt hφx ?_)
      rw [hl, modelLevel_modelDisc]
      linarith
    · rw [(hθφ _ hW).eq_of_nhds]
      exact hφx
  have hθ' : θ' (Φ (modelDisc k m x)) < 0 := by
    refine (hθ'b _).trans_lt (max_lt hθ ?_)
    rw [hl, modelHandle_modelDisc]
    linarith
  rw [hfΦ _ (Φ.map_source hxsrc), hl]
  obtain ⟨hβ0, hβ1⟩ := hβ01 (mem_range_self (modelDisc k m x))
  by_cases hβ : β (modelDisc k m x) = 0
  · rwa [hβ, zero_mul, add_zero]
  -- Where `β ≠ 0`, `s ≤ 4`, so `1 + Ψ = 1 + e (-‖x‖²) < 1 + e (-1)`, and `e (-1) < -1` is the
  -- value of `Ψ` on the unit sphere of the core.
  have hΨ : 1 + Ψ (modelDisc k m x) < 0 := by
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have h1 := hΨdisc _ (mem_closedBall_zero_iff.2 hu.le)
    rw [hΨe _ (by rw [shape_modelDisc, hu]; norm_num) (by simpa using ht₀), modelHandle_modelDisc,
      hu] at h1
    rw [hΨe _ (by simpa using hβ4 _ hβ) (by simpa using ht₀), modelHandle_modelDisc]
    have := he (show -(1 * ‖x‖ ^ 2) < -(1 * 1 ^ 2) by linarith)
    linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hβ1) hθ'.le,
    mul_neg_of_pos_of_neg (lt_of_le_of_ne hβ0 (Ne.symm hβ)) hΨ]

/-- The lower bound `c` of `exists_modelSurround_implant`. Let `f` be continuous, equal near
every point off `Φ '' tsupport β` to `θ'`, equal on `Φ.target` to the join
`θ' + (β ∘ Φ.symm) * ((1 + Ψ) ∘ Φ.symm - θ')` by a cutoff `β` with values in `[0, 1]` and
compact support inside the handle `H γ'`, and equal to `(1 + Ψ) ∘ Φ.symm` near `Φ '' H γ`. Let
`Ψ = Ψst` off `H γ` where `s ≤ 4`, let `θ' = (1 + Ψst) ∘ Φ.symm` on an open set `V` into which
`Φ` maps the shell of width `ε`, and let `θ' ∘ Φ` be positive on the part `s ≤ (1 - ε) ^ 2` of
`H γ'`, with `0 < γ < γ' < ε < 1`. Then there is `c > 0` such that near every point of
`{f < c}`, `f` is `θ'`, or the point lies in `Φ '' H γ` and `f` is `(1 + Ψ) ∘ Φ.symm` near it. -/
private theorem exists_pos_eventuallyEq_of_lt
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    {θ' f : M → ℝ} {Ψ β : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ}
    {V : Set M} {γ γ' ε : ℝ} (hγ : 0 < γ) (hγγ' : γ < γ') (hγ'ε : γ' < ε) (hε1 : ε < 1)
    (hf : Continuous f) (hV : IsOpen V)
    (hθ'V : EqOn θ' ((fun p ↦ 1 + modelHandle k m 1 64 p) ∘ Φ.symm) V)
    (hεV : {p | (shape p).2 ≤ ε ^ 2 ∧ (1 - ε) ^ 2 ≤ (shape p).1 ∧ (shape p).1 ≤ (1 + ε) ^ 2} ⊆
      Φ.source ∩ Φ ⁻¹' V)
    (hγ'src : {p | (shape p).2 ≤ γ' ^ 2 ∧ (shape p).1 ≤ (1 + γ') ^ 2} ⊆ Φ.source)
    (hβ01 : range β ⊆ Icc 0 1) (hβc : HasCompactSupport β)
    (hβs : tsupport β ⊆ {p | (shape p).2 ≤ γ' ^ 2 ∧ (shape p).1 ≤ (1 + γ') ^ 2})
    (hfΦ : ∀ x ∈ Φ.target, f x = θ' x + β (Φ.symm x) * (1 + Ψ (Φ.symm x) - θ' x))
    (hfθ' : ∀ x ∉ Φ '' tsupport β, f =ᶠ[𝓝 x] θ')
    (hfΨ : ∀ p ∈ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2},
      f =ᶠ[𝓝 (Φ p)] (fun p ↦ 1 + Ψ p) ∘ Φ.symm)
    (hΨst : ∀ p, (shape p).1 ≤ 4 → γ ^ 2 ≤ (shape p).2 ∨ (1 + γ) ^ 2 ≤ (shape p).1 →
      Ψ p = modelHandle k m 1 64 p)
    (hθ'pos : ∀ p ∈ {p | (shape p).2 ≤ γ' ^ 2 ∧ (shape p).1 ≤ (1 + γ') ^ 2},
      (shape p).1 ≤ (1 - ε) ^ 2 → 0 < θ' (Φ p)) :
    ∃ c > 0, ∀ x, f x < c → f =ᶠ[𝓝 x] θ' ∨
      x ∈ Φ '' {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ∧
        f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm := by
  have hshape := continuous_shape (k := k) (m := m)
  -- Off `H γ`, one of its two bounds is reached.
  have hnotH {q : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
      (hq : q ∉ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2}) :
      γ ^ 2 ≤ (shape q).2 ∨ (1 + γ) ^ 2 ≤ (shape q).1 := by
    simp only [mem_ofPred_eq, not_and_or, not_le] at hq
    exact hq.imp le_of_lt le_of_lt
  -- On the support of `β`, `Φ` is defined and `s < 4`.
  have hsupp {p} (hp : p ∈ tsupport β) : p ∈ Φ.source ∧ (shape p).1 < 4 :=
    ⟨hγ'src (hβs hp), (hβs hp).2.trans_lt (by nlinarith)⟩
  -- Below the shell and off the interior of `H γ`, `f` is positive on the support of `β`:
  -- there `Ψ = Ψst`, and `f` is a convex combination of positive numbers.
  have hpos (p) (hp : p ∈ tsupport β) (hγp : γ ^ 2 ≤ (shape p).2 ∨ (1 + γ) ^ 2 ≤ (shape p).1)
      (hs : (shape p).1 ≤ (1 - ε) ^ 2) : 0 < f (Φ p) := by
    obtain ⟨hpsrc, hs4⟩ := hsupp hp
    have hst : 0 < 1 + modelHandle k m 1 64 p :=
      one_add_modelHandle_one_pos (by norm_num) (hs.trans_lt (by nlinarith))
    rw [hfΦ _ (Φ.map_source hpsrc), ← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv hpsrc,
      hΨst p hs4.le hγp]
    simpa using (convex_Ioi (0 : ℝ)).add_smul_sub_mem (hθ'pos p (hβs hp) hs) hst
      (hβ01 (mem_range_self p))
  -- That part is compact, so `f ∘ Φ` is at least some `c > 0` there.
  obtain ⟨c, hc, hQc⟩ := ((hβc.isCompact.inter_right
      ((isClosed_le continuous_const (continuous_snd.comp hshape)).union
        (isClosed_le continuous_const (continuous_fst.comp hshape)))).inter_right
      (isClosed_le (continuous_fst.comp hshape) continuous_const)).exists_forall_le'
    (hf.comp_continuousOn (Φ.contMDiffOn.continuousOn.mono fun p hp ↦ (hsupp hp.1.1).1))
    fun p hp ↦ hpos p hp.1.1 hp.1.2 hp.2
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  by_cases hxK : x ∉ Φ '' tsupport β
  · exact .inl (hfθ' x hxK)
  obtain ⟨p, hp, rfl⟩ := not_not.1 hxK
  by_cases hpγ : p ∈ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2}
  · exact .inr ⟨⟨p, hpγ, rfl⟩, hfΨ p hpγ⟩
  obtain ⟨hpsrc, hs4⟩ := hsupp hp
  by_cases hs : (1 - ε) ^ 2 ≤ (shape p).1
  · -- In the shell, `θ' = 1 + Ψst = 1 + Ψ` near `Φ p`, since `Ψ = Ψst` near `p`.
    left
    have hΨloc : ∀ᶠ q in 𝓝 p, Ψ q = modelHandle k m 1 64 q := by
      filter_upwards [(isCompact_setOfPred_shape_le _ _).isClosed.isOpen_compl.mem_nhds hpγ,
        (isOpen_lt (continuous_fst.comp hshape) continuous_const).mem_nhds hs4] with q hq hq4
      exact hΨst q hq4.le (hnotH hq)
    have hpV : Φ p ∈ V := (hεV ⟨(hβs hp).1.trans (by gcongr; linarith), hs,
      (hβs hp).2.trans (by gcongr; linarith)⟩).2
    filter_upwards [hV.mem_nhds hpV, Φ.open_target.mem_nhds (Φ.map_source hpsrc),
      Φ.toOpenPartialHomeomorph.tendsto_symm hpsrc hΨloc] with y hyV hyt hyΨ
    have h1 : Ψ (Φ.symm y) = modelHandle k m 1 64 (Φ.symm y) := hyΨ
    have h2 : θ' y = 1 + modelHandle k m 1 64 (Φ.symm y) := hθ'V hyV
    rw [hfΦ y hyt, h1, h2]
    ring
  · -- Below the shell, `f ≥ c`.
    exact absurd hx (not_lt.2 (hQc p ⟨⟨hp, hnotH hpγ⟩, (not_le.1 hs).le⟩))

/-- The alternative of `exists_pos_eventuallyEq_of_lt` at a point of `{f ≤ 0}`. If near `x`
the function `f` is `θ'`, or `x ∈ Φ '' S` for some `S ⊆ Φ.source` and `f` is
`(1 + Ψ) ∘ Φ.symm` near `x`, and `f x ≤ 0`, then in the second case `x = Φ p` with `p ∈ S` and
`Ψ p ≤ -1`. -/
private theorem eventuallyEq_or_exists_le_neg_one_of_nonpos
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    {θ' f : M → ℝ} {Ψ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ}
    {S : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))} (hS : S ⊆ Φ.source) {x : M}
    (hx : f =ᶠ[𝓝 x] θ' ∨ x ∈ Φ '' S ∧ f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm) (hx0 : f x ≤ 0) :
    f =ᶠ[𝓝 x] θ' ∨ ∃ p ∈ S, p ∈ Φ.source ∧ Φ p = x ∧ Ψ p ≤ -1 ∧
      f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm := by
  refine hx.imp_right ?_
  rintro ⟨⟨p, hp, rfl⟩, hΨx⟩
  refine ⟨p, hp, hS hp, rfl, ?_, hΨx⟩
  rw [hΨx.eq_of_nhds, Function.comp_apply, ← PartialDiffeomorph.coe_toPartialEquiv_symm,
    Φ.left_inv (hS hp)] at hx0
  linarith

/-- The critical points of the join `f` at the points of `{f ≤ 0}` in
`exists_modelSurround_implant`. Suppose that near `x` the function `f` is `θ'`, or that
`x = Φ p` for some `p ∈ H γ ∩ Φ.source` with `Ψ p ≤ -1` and that near `x` the function `f` is
`(1 + Ψ) ∘ Φ.symm`. Let `θ'` have no critical point on `W₁` and equal `θ` near every point off
`W₁`, let `θ` have no critical point on `W₀` and equal `φ` near every point off `W₀`, and let `0`
be the only critical point of `Ψ` in `H γ ∩ {Ψ ≤ -1}`. Then a critical point `x` of `f` is
`Φ 0`, or a critical point of `φ` near which `f = φ`. -/
private theorem eq_or_mem_criticalPoints_of_eventuallyEq
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    {φ θ θ' f : M → ℝ} {Ψ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ}
    {W₀ W₁ : Set M} {γ : ℝ} (hθφ : ∀ x ∉ W₀, θ =ᶠ[𝓝 x] φ)
    (hθc : ∀ x ∈ W₀, mvfderiv 𝓘(ℝ, E) θ x ≠ 0) (hθ'θ : ∀ x ∉ W₁, θ' =ᶠ[𝓝 x] θ)
    (hθ'c : ∀ x ∈ W₁, mvfderiv 𝓘(ℝ, E) θ' x ≠ 0)
    (hΨcrit : ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 → Ψ p ≤ -1 →
      fderiv ℝ Ψ p = 0 → p = 0)
    {x : M} (hxc : x ∈ criticalPoints 𝓘(ℝ, E) f)
    (hx : f =ᶠ[𝓝 x] θ' ∨ ∃ p ∈ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2},
      p ∈ Φ.source ∧ Φ p = x ∧ Ψ p ≤ -1 ∧ f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm) :
    x = Φ 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ f =ᶠ[𝓝 x] φ := by
  rcases hx with hθ'x | ⟨p, hp, hpsrc, rfl, hΨp, hΨx⟩
  · -- `θ'` and `θ` have no critical points on `W₁` and `W₀`, and `θ = φ` off `W₀`.
    rw [hθ'x.mem_criticalPoints_iff] at hxc
    have hxW₁ : x ∉ W₁ := fun hxW ↦ hθ'c x hxW (mem_criticalPoints.1 hxc)
    rw [(hθ'θ x hxW₁).mem_criticalPoints_iff] at hxc
    have hxW₀ : x ∉ W₀ := fun hxW ↦ hθc x hxW (mem_criticalPoints.1 hxc)
    exact .inr ⟨(hθφ x hxW₀).mem_criticalPoints_iff.1 hxc,
      (hθ'x.trans (hθ'θ x hxW₁)).trans (hθφ x hxW₀)⟩
  · -- On the handle, the only critical point of `Ψ` in `{Ψ ≤ -1}` is `0`.
    left
    rw [hΨx.mem_criticalPoints_iff,
      (Φ.symm.isLocalDiffeomorphAt _ _ _ (Φ.map_source hpsrc)).mem_criticalPoints_comp_iff
        (by simp), ← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv hpsrc,
      mem_criticalPoints_iff_fderiv_eq_zero, fderiv_const_add] at hxc
    rw [hΨcrit p hp.1 hp.2 hΨp hxc]

/-- The reparametrized join `h ∘ f` of `exists_modelSurround_implant` is strictly
plurisubharmonic at a point `x` of `{f ≤ 0}`, if near `x` the function `f` is `θ'`, strictly
plurisubharmonic on `{θ' ≤ 0}`, or if `x = Φ p` for some `p ∈ H γ` with `Ψ p ≤ -1` and
near `x` the function `f` is `(1 + Ψ) ∘ Φ.symm`. Here `h` is smooth with `h' > 0` and
`h'' ≥ 0`, `h y = g (y - 1) - g (-1)`, and `g ∘ Ψ ∘ Φ.symm` is strictly plurisubharmonic at the
points `Φ p` with `p ∈ H γ` and `Ψ p ≤ -1`. -/
private theorem isManifoldStrictlyPlurisubharmonicAt_comp_of_eventuallyEq
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    {θ' f : M → ℝ} {Ψ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ}
    {g h : ℝ → ℝ} {γ : ℝ} (hh : ContDiff ℝ ∞ h)
    (hhg : ∀ y, h y = g (y - 1) - g (-1)) (hh1 : ∀ y, 0 < deriv h y)
    (hh2 : ∀ y, 0 ≤ iteratedDeriv 2 h y) (hθ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ')
    (hθ'psh : ∀ x, θ' x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E θ' x)
    (hpsh : ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 → Ψ p ≤ -1 →
      IsManifoldStrictlyPlurisubharmonicAt E (g ∘ Ψ ∘ Φ.symm) (Φ p))
    {x : M} (hx0 : f x ≤ 0)
    (hx : f =ᶠ[𝓝 x] θ' ∨ ∃ p ∈ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2},
      Φ p = x ∧ Ψ p ≤ -1 ∧ f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm) :
    IsManifoldStrictlyPlurisubharmonicAt E (h ∘ f) x := by
  rcases hx with hθ'x | ⟨p, hp, rfl, hΨp, hΨx⟩
  · rw [hθ'x.eq_of_nhds] at hx0
    exact ((hθ'psh x hx0).scalar_comp (φ := h) (hh.contDiffAt.of_le (by simp))
      ((hθ' x).of_le (by simp)) (hh1 _) (hh2 _)).congr_of_eventuallyEq (hθ'x.fun_comp h)
  · refine ((hpsh p hp.1 hp.2 hΨp).const_mul_add (-g (-1)) one_pos).congr_of_eventuallyEq ?_
    filter_upwards [hΨx] with y hy
    simp only [Function.comp_apply, hy, hhg, add_sub_cancel_left, one_mul, ← sub_eq_add_neg]

/-- The disc lies in `{f < 0}` in `exists_modelSurround_implant`. Let `Φ` be a chart with
`Φ ∘ modelDisc k m = ι'`, let `f` be `(1 + Ψ) ∘ Φ.symm` near the points of `Φ '' H γ` for some
`γ ≥ 0`, and let `Ψ < -1` on `modelDisc k m '' closedBall 0 1`. Then `f < 0` on
`ι' '' closedBall 0 1`. -/
private theorem image_closedBall_subset_setOf_lt_zero
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hsrc : range (modelDisc k m) ⊆ Φ.source) {ι' : EuclideanSpace ℝ (Fin k) → M}
    (hval : ∀ y, Φ (modelDisc k m y) = ι' y) {f : M → ℝ}
    {Ψ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hfΨ : ∀ p ∈ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2},
      f =ᶠ[𝓝 (Φ p)] (fun p ↦ 1 + Ψ p) ∘ Φ.symm)
    (hΨdisc : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, Ψ (modelDisc k m y) < -1) :
    ι' '' closedBall 0 1 ⊆ {x | f x < 0} := by
  rintro _ ⟨y, hy, rfl⟩
  have hyH : modelDisc k m y ∈ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} := by
    simp only [mem_ofPred_eq, shape_modelDisc]
    exact ⟨by positivity, by nlinarith [norm_nonneg y, mem_closedBall_zero_iff.1 hy]⟩
  rw [mem_ofPred_eq, ← hval, (hfΨ _ hyH).eq_of_nhds, Function.comp_apply,
    ← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv (hsrc (mem_range_self y))]
  linarith [hΨdisc y hy]


/-- In `exists_modelSurround_implant`, `θ'` is strictly plurisubharmonic on `{θ' ≤ 0}`, if it is
strictly plurisubharmonic on `W₁` and equal to `θ` near every point off `W₁`, and `θ` is strictly
plurisubharmonic on `{θ ≤ 0}`. -/
private theorem isManifoldStrictlyPlurisubharmonicAt_of_nonpos {θ θ' : M → ℝ} {W₁ : Set M}
    (hθs : ∀ x, θ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E θ x)
    (hθ'θ : ∀ x ∉ W₁, θ' =ᶠ[𝓝 x] θ)
    (hθ's : ∀ x ∈ W₁, IsManifoldStrictlyPlurisubharmonicAt E θ' x) {x : M} (hx : θ' x ≤ 0) :
    IsManifoldStrictlyPlurisubharmonicAt E θ' x := by
  by_cases hxW : x ∈ W₁
  · exact hθ's x hxW
  exact (hθs x (by simpa [(hθ'θ x hxW).eq_of_nhds] using hx)).congr_of_eventuallyEq (hθ'θ x hxW)

/-- The reparametrization `h y = g (y - 1) - g (-1)` of `exists_modelSurround_implant`: for a
smooth `g` with `g' > 0` and `g'' ≥ 0`, it is smooth, `h 0 = 0`, `h' > 0` and `h'' ≥ 0`. -/
private theorem contDiff_sub_comp_sub_one {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg1 : ∀ y, 0 < deriv g y) (hg2 : ∀ y, 0 ≤ iteratedDeriv 2 g y) :
    ContDiff ℝ ∞ (fun y ↦ g (y - 1) - g (-1)) ∧ g (0 - 1) - g (-1) = 0 ∧
      (∀ y, 0 < deriv (fun y ↦ g (y - 1) - g (-1)) y) ∧
      ∀ y, 0 ≤ iteratedDeriv 2 (fun y ↦ g (y - 1) - g (-1)) y := by
  refine ⟨(hg.comp (contDiff_id.sub contDiff_const)).sub contDiff_const, by simp, fun y ↦ ?_,
    fun y ↦ ?_⟩
  · simpa only [deriv_sub_const, deriv_comp_sub_const] using hg1 (y - 1)
  · rw [iteratedDeriv_sub_const (f := fun y ↦ g (y - 1)) two_pos, iteratedDeriv_comp_sub_const]
    exact hg2 (y - 1)

/-- The join `f` of `exists_modelSurround_implant`. Let `Φ` be a chart with
`Φ ∘ modelDisc k m = ι'`, let `θ` equal `φ` near every point off `W₀` and have no critical point
on `W₀`, and let `θ'` be smooth, equal to `(1 + Ψst) ∘ Φ.symm` on an open `V₁`, equal to `θ`
near every point off `W₁ ⊆ W₀`, and without critical point on `W₁`. Let `0 < γ < γ' < ε < 1`,
let `Φ` be defined on the handle `H γ'` and map the shell of width `ε` into `V₁`, and let
`θ' ∘ Φ` be positive on the part `s ≤ (1 - ε) ^ 2` of `H γ'`. Let `Ψ` be smooth, equal to `Ψst`
off `H γ` where `s ≤ 4`, with `0` its only critical point in `H γ ∩ {Ψ ≤ -1}` and `Ψ < -1` on
the disc. Then the join of `θ'` and `(1 + Ψ) ∘ Φ.symm` along a cutoff between `H γ` and `H γ'`
is a smooth `f` equal to `φ` near every point off `W₀ ∪ Φ '' H γ'` and to `(1 + Ψ) ∘ Φ.symm` on
`Φ '' H γ`, equal near every point of `{f < c}`, for some `c > 0`, to `θ'` or, at the points of
`Φ '' H γ`, to `(1 + Ψ) ∘ Φ.symm`, whose critical points in `{f ≤ 0}` are `ι' 0` and critical
points of `φ` near which `f = φ`, with `0` a regular value if it is one of `φ`, and with
`ι' '' closedBall 0 1 ⊆ {f < 0}`. If moreover `θ` is at most `max φ (modelLevel k m ∘ Φ.symm)`
on `W₀`, `θ'` is at most `max θ ((1 + Ψst) ∘ Φ.symm)`, and `Ψ = e ∘ Ψst` where `s ≤ 4` and
`t < t₀`, for a strictly increasing `e` and `t₀ > 0`, then `f < 0` at the points
`Φ (modelDisc k m x)` with `1 < ‖x‖` and `modelDisc k m x ∈ Φ.source` at which `φ < 0`. Near
every point `x` of `{f ≤ 0}`, `f` is `θ'`, or `x = Φ p` with `p ∈ H γ` and `Ψ p ≤ -1` and `f`
is `(1 + Ψ) ∘ Φ.symm` near `x`. -/
private theorem exists_join_modelSurround [T2Space M]
    {Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞}
    (hsrc : range (modelDisc k m) ⊆ Φ.source) {ι' : EuclideanSpace ℝ (Fin k) → M}
    (hval : ∀ y, Φ (modelDisc k m y) = ι' y) {φ θ θ' : M → ℝ} {W₀ V₁ W₁ : Set M}
    (hφ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) (hθφ : ∀ x ∉ W₀, θ =ᶠ[𝓝 x] φ)
    (hθc : ∀ x ∈ W₀, mvfderiv 𝓘(ℝ, E) θ x ≠ 0) (hV₁ : IsOpen V₁) (hW₁W₀ : W₁ ⊆ W₀)
    (hθ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ')
    (hθ'V₁ : EqOn θ' ((fun p ↦ 1 + modelHandle k m 1 64 p) ∘ Φ.symm) V₁)
    (hθ'θ : ∀ x ∉ W₁, θ' =ᶠ[𝓝 x] θ) (hθ'c : ∀ x ∈ W₁, mvfderiv 𝓘(ℝ, E) θ' x ≠ 0)
    {γ γ' ε : ℝ} (hγ : 0 < γ) (hγγ' : γ < γ') (hγ'ε : γ' < ε) (hε1 : ε < 1)
    (hεV₁ : {p | (shape p).2 ≤ ε ^ 2 ∧ (1 - ε) ^ 2 ≤ (shape p).1 ∧ (shape p).1 ≤ (1 + ε) ^ 2} ⊆
      Φ.source ∩ Φ ⁻¹' V₁)
    (hγ'src : {p | (shape p).2 ≤ γ' ^ 2 ∧ (shape p).1 ≤ (1 + γ') ^ 2} ⊆ Φ.source)
    (hθ'pos : ∀ p ∈ {p | (shape p).2 ≤ γ' ^ 2 ∧ (shape p).1 ≤ (1 + γ') ^ 2},
      (shape p).1 ≤ (1 - ε) ^ 2 → 0 < θ' (Φ p))
    {Ψ : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨst : ∀ p, (shape p).1 ≤ 4 → γ ^ 2 ≤ (shape p).2 ∨ (1 + γ) ^ 2 ≤ (shape p).1 →
      Ψ p = modelHandle k m 1 64 p)
    (hΨcrit : ∀ p, (shape p).2 ≤ γ ^ 2 → (shape p).1 ≤ (1 + γ) ^ 2 → Ψ p ≤ -1 →
      fderiv ℝ Ψ p = 0 → p = 0)
    (hΨdisc : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, Ψ (modelDisc k m y) < -1)
    (hθb : ∀ x ∈ W₀, θ x ≤ max (φ x) (modelLevel k m (Φ.symm x)))
    (hθ'b : ∀ x, θ' x ≤ max (θ x) (1 + modelHandle k m 1 64 (Φ.symm x)))
    {e : ℝ → ℝ} (he : StrictMono e) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hΨe : ∀ p, (shape p).1 ≤ 4 → (shape p).2 < t₀ → Ψ p = e (modelHandle k m 1 64 p)) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧
      (∀ x ∉ W₀ ∪ Φ '' {p | (shape p).2 ≤ γ' ^ 2 ∧ (shape p).1 ≤ (1 + γ') ^ 2},
        f =ᶠ[𝓝 x] φ) ∧
      EqOn f ((fun p ↦ 1 + Ψ p) ∘ Φ.symm)
        (Φ '' {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2}) ∧
      (∃ c > 0, ∀ x, f x < c → f =ᶠ[𝓝 x] θ' ∨
        x ∈ Φ '' {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ∧
          f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm) ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ≤ 0 →
        x = ι' 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ f =ᶠ[𝓝 x] φ) ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f 0 ∧ ι' '' closedBall 0 1 ⊆ {x | f x < 0} ∧
      (∀ x, 1 < ‖x‖ → modelDisc k m x ∈ Φ.source → φ (Φ (modelDisc k m x)) < 0 →
        f (Φ (modelDisc k m x)) < 0) ∧
      ∀ x, f x ≤ 0 → f =ᶠ[𝓝 x] θ' ∨
        ∃ p ∈ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2}, Φ p = x ∧ Ψ p ≤ -1 ∧
          f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm := by
  have hγsrc := (setOfPred_shape_le_subset_setOfPred_shape_le hγ.le hγγ'.le).trans hγ'src
  -- The cutoff `β`, equal to `1` near `H γ` and supported in `H γ'`.
  obtain ⟨β, hβ, hβ01, hβ1, hβc, hβγ'⟩ := exists_contDiff_cutoff_setOfPred_shape_le hγ.le hγγ'
  have hβΦ : tsupport β ⊆ Φ.source := hβγ'.trans hγ'src
  -- The join `f`: `θ'` off `Φ '' tsupport β`, and `(1 + Ψ) ∘ Φ.symm` near `Φ '' H γ`.
  set Ψ₁ : M → ℝ := (fun p ↦ 1 + Ψ p) ∘ Φ.symm
  set f : M → ℝ := θ' + Φ.target.indicator fun x ↦ β (Φ.symm x) • (Ψ₁ x - θ' x)
  have hfΦ (x) (hx : x ∈ Φ.target) :
      f x = θ' x + β (Φ.symm x) * (1 + Ψ (Φ.symm x) - θ' x) :=
    (PartialDiffeomorph.add_indicator_smul_sub_apply_of_mem (f := θ') (g := Ψ₁) (β := β) hx).trans
      (by simp only [smul_eq_mul, Ψ₁, Function.comp_apply])
  have hfθ' (x) (hx : x ∉ Φ '' tsupport β) : f =ᶠ[𝓝 x] θ' :=
    PartialDiffeomorph.add_indicator_smul_sub_eventuallyEq_of_notMem hβc.isCompact hβΦ hx
  have hfsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f :=
    PartialDiffeomorph.contMDiff_add_indicator_smul_sub hβ.contMDiff hβc.isCompact hβΦ hθ'
      ((contDiff_const.add hΨ).contMDiff.comp_contMDiffOn Φ.symm.contMDiffOn)
  have hfΨ (p) (hp : p ∈ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2}) :
      f =ᶠ[𝓝 (Φ p)] Ψ₁ :=
    PartialDiffeomorph.add_indicator_smul_sub_eventuallyEq_of_eventually_eq_one (hγsrc hp)
      (hβ1 p hp)
  -- Near a point of `{f < c}`, for some `c > 0`, `f` is `θ'` or `(1 + Ψ) ∘ Φ.symm`.
  obtain ⟨c, hc, hcases⟩ := exists_pos_eventuallyEq_of_lt hγ hγγ' hγ'ε hε1 hfsm.continuous hV₁
    hθ'V₁ hεV₁ hγ'src hβ01 hβc hβγ' hfΦ hfθ' hfΨ hΨst hθ'pos
  -- In `{f ≤ 0}`, at the points of `Φ '' H γ` where `f` is the model, `Ψ ≤ -1`.
  have hcases₀ (x) (hx : f x ≤ 0) :=
    eventuallyEq_or_exists_le_neg_one_of_nonpos hγsrc (hcases x (hx.trans_lt hc)) hx
  have hcrit (x) (hxc : x ∈ criticalPoints 𝓘(ℝ, E) f) (hx : f x ≤ 0) :
      x = ι' 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ f =ᶠ[𝓝 x] φ :=
    (eq_or_mem_criticalPoints_of_eventuallyEq hθφ hθc hθ'θ hθ'c hΨcrit hxc
      (hcases₀ x hx)).imp_left fun hx0 ↦ hx0.trans (by simpa using hval 0)
  have hfdisc : ι' '' closedBall 0 1 ⊆ {x | f x < 0} :=
    image_closedBall_subset_setOf_lt_zero hsrc hval hγ.le hfΨ hΨdisc
  refine ⟨f, hfsm, fun x hx ↦ ?_, fun _ ⟨p, hp, hx⟩ ↦ hx ▸ (hfΨ p hp).eq_of_nhds, ⟨c, hc, hcases⟩,
    hcrit, ?_, hfdisc,
    fun x ↦ neg_of_one_lt_norm hθφ hθb hθ'b hβ01
      (fun p hp ↦ (hβγ' (subset_tsupport β hp)).2.trans (by nlinarith)) hfΦ he ht₀ hΨe hΨdisc,
    fun x hx ↦ (hcases₀ x hx).imp_right fun ⟨p, hp, _, hpx⟩ ↦ ⟨p, hp, hpx⟩⟩
  · -- Off `W₀ ∪ Φ '' H γ'`, `f` is `θ'`, hence `θ`, hence `φ`.
    rw [mem_union, not_or] at hx
    have hxK : x ∉ Φ '' tsupport β := fun ⟨p, hp, hpx⟩ ↦ hx.2 ⟨p, hβγ' hp, hpx⟩
    exact ((hfθ' x hxK).trans (hθ'θ x fun hxW ↦ hx.1 (hW₁W₀ hxW))).trans (hθφ x hx.1)
  · -- The critical points of `f` in `{f ≤ 0}` are the centre of the disc, where `f < 0`, and
    -- critical points of `φ`, where `f = φ`.
    rw [isRegularValue_iff_notMem_image_criticalPoints] at hφ0 ⊢
    rintro ⟨x, hxc, hx0⟩
    rcases hcrit x hxc hx0.le with rfl | ⟨hxφ, hfφ⟩
    · exact (hfdisc ⟨0, by simp, rfl⟩).ne hx0
    · exact hφ0 ⟨x, hxφ, hfφ.eq_of_nhds ▸ hx0⟩

end Steps

section ModelSurroundData

variable (E) in
omit [FiniteDimensional ℂ E] [T2Space M] in
/-- **The chart of the implanted model surrounding.** For `φ : M → ℝ`, a disc
`ι : ℝᵏ → M` and a complex subspace `C` of `E`, this bundles the data of
`IsJOrthogonallyAttached.exists_modelSurround_implant` that is chosen before the open sets `U`
and `U₁`:
* a radial factor `radialFactor`, smooth, positive and equal to `1` near `0`, and the
  diffeomorphism `reparam x = radialFactor x • x` of `ℝᵏ`, which keeps the open unit ball, fixes
  every point of the unit sphere, and makes `ι ∘ reparam` attached J-orthogonally to
  `{φ ≤ 0}`;
* a chart `chart` with `chart (modelDisc k m x) = ι (reparam x)`, holomorphic to order `8`
  along the core, whose differential at `0` sends `0 × ℂᵐ` into `C`, and such that
  `φ ∘ chart` has the derivative of `modelLevel k m` at the points `modelDisc k m x` with
  `‖x‖ = 1`. -/
@[ext]
structure ModelSurroundChart (m : ℕ) (φ : M → ℝ) (ι : EuclideanSpace ℝ (Fin k) → M)
    (C : Submodule ℂ E) where
  /-- The radial factor `τ` of the reparametrization `x ↦ τ x • x`. -/
  radialFactor : EuclideanSpace ℝ (Fin k) → ℝ
  contDiff_radialFactor : ContDiff ℝ ∞ radialFactor
  radialFactor_pos (x) : 0 < radialFactor x
  radialFactor_eventuallyEq_one : radialFactor =ᶠ[𝓝 0] 1
  /-- The radial reparametrization `σ` of the disc. -/
  reparam : EuclideanSpace ℝ (Fin k) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k)
  reparam_apply (x) : reparam x = radialFactor x • x
  norm_reparam_lt_one_iff (x) : ‖reparam x‖ < 1 ↔ ‖x‖ < 1
  reparam_eq_self (x) : ‖x‖ = 1 → reparam x = x
  isJOrthogonallyAttached : IsJOrthogonallyAttached E φ (ι ∘ reparam)
  /-- The chart `Φ` along `ι ∘ σ`. -/
  chart : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    𝓘(ℝ, E) (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) M ∞
  chart_modelDisc (x) : chart (modelDisc k m x) = ι (reparam x)
  isHolomorphicToOrderAlongCore_chart : IsHolomorphicToOrderAlongCore 8 chart
  mfderiv_chart_zero_zero_prod_mem (w) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) chart 0 (0, w) ∈ C
  fderiv_comp_chart_modelDisc (x) : ‖x‖ = 1 →
    fderiv ℝ (φ ∘ chart) (modelDisc k m x) = fderiv ℝ (modelLevel k m) (modelDisc k m x)

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- **The implanted model surrounding in given open sets.** Given the chart `D` of the
implanted model surrounding, an open set `U` (meant to contain `ι '' closedBall 0 1`), an
open set `U₁` (meant to contain `ι '' sphere 0 1`) and `η`, this bundles the data of
`IsJOrthogonallyAttached.exists_modelSurround_implant` chosen for `U` and `U₁`. Write
`Φ = D.chart`, `(s, t) = shape p`, `H γ = {p | t ≤ γ ^ 2 ∧ s ≤ (1 + γ) ^ 2}` and
`Ψst = modelHandle k m 1 64`.
* The first interpolation: open sets `inner ⊆ outer ⊆ U ∩ U₁ ∩ Φ.target` with
  `ι '' sphere 0 1 ⊆ inner`, and a smooth `level` equal to `modelLevel k m ∘ Φ.symm` on
  `inner`, to `φ` near every point outside `outer`, between the two on `outer`, strictly
  plurisubharmonic on `outer ∪ {level ≤ 0}` and without critical points on `outer`, whose
  derivative read through `Φ` is at every point of `Φ.source` within
  `η * ‖fderiv ℝ (φ ∘ Φ) p‖` of a convex combination of those of `φ ∘ Φ` and `modelLevel k m`.
* The second interpolation: open sets `handleInner ⊆ handleOuter ⊆ inner ∩ Φ.target` with
  `ι '' sphere 0 1 ⊆ handleInner`, and a smooth `handleLevel` equal to `(1 + Ψst) ∘ Φ.symm`
  on `handleInner`, to `level` near every point outside `handleOuter`, between the two
  everywhere, strictly plurisubharmonic and without critical points on `handleOuter`, whose
  derivative read through `Φ` is at every point of `Φ.source` within
  `η * ‖fderiv ℝ (level ∘ Φ) p‖` of a convex combination of those of `level ∘ Φ` and `Ψst`.
* The widths `0 < innerWidth < outerWidth < 1` of two handles, both inside `Φ.source` with
  images under `Φ` inside `U`.
* The function `handle` (`Ψ`) inside the bent hypersurface and the function `profile` (`g`),
  as `exists_modelSurround_comp_modelChart_symm` gives them for `innerWidth`.
* The join `join` (`f`) of `handleLevel` and `(1 + handle) ∘ Φ.symm`.
* The reparametrization `convexReparam y = profile (y - 1) - profile (-1)`, with
  `convexReparam ∘ join` strictly plurisubharmonic on `{join ≤ 0}`. -/
@[ext]
structure ModelSurroundImplant {m : ℕ} {φ : M → ℝ} {ι : EuclideanSpace ℝ (Fin k) → M}
    {C : Submodule ℂ E} (D : ModelSurroundChart E m φ ι C) (U U₁ : Set M) (η : ℝ) where
  /-- The open set `V₀` near the sphere on which `θ` is the model level. -/
  inner : Set M
  /-- The open set `W₀` outside which `θ` is `φ`. -/
  outer : Set M
  isOpen_inner : IsOpen inner
  isOpen_outer : IsOpen outer
  image_sphere_subset_inner : ι '' sphere 0 1 ⊆ inner
  inner_subset_outer : inner ⊆ outer
  outer_subset : outer ⊆ U ∩ U₁ ∩ D.chart.target
  /-- The first interpolated function `θ`, of `φ` and the model level. -/
  level : M → ℝ
  contMDiff_level : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ level
  eqOn_level : EqOn level (modelLevel k m ∘ D.chart.symm) inner
  level_eventuallyEq (x) : x ∉ outer → level =ᶠ[𝓝 x] φ
  min_le_level (x) : x ∈ outer → min (φ x) (modelLevel k m (D.chart.symm x)) ≤ level x
  level_le_max (x) : x ∈ outer → level x ≤ max (φ x) (modelLevel k m (D.chart.symm x))
  isManifoldStrictlyPlurisubharmonicAt_level (x) : x ∈ outer ∪ {x | level x ≤ 0} →
    IsManifoldStrictlyPlurisubharmonicAt E level x
  mvfderiv_level_ne_zero (x) : x ∈ outer → mvfderiv 𝓘(ℝ, E) level x ≠ 0
  exists_norm_fderiv_level_comp_chart_sub_le (p) : p ∈ D.chart.source → ∃ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (level ∘ D.chart) p - ((1 - t) • fderiv ℝ (φ ∘ D.chart) p +
      t • fderiv ℝ (modelLevel k m) p)‖ ≤ η * ‖fderiv ℝ (φ ∘ D.chart) p‖
  /-- The open set `V₁` near the sphere on which `θ'` is `1 + Ψst` through the chart. -/
  handleInner : Set M
  /-- The open set `W₁` outside which `θ'` is `θ`. -/
  handleOuter : Set M
  isOpen_handleInner : IsOpen handleInner
  isOpen_handleOuter : IsOpen handleOuter
  image_sphere_subset_handleInner : ι '' sphere 0 1 ⊆ handleInner
  handleInner_subset_handleOuter : handleInner ⊆ handleOuter
  handleOuter_subset : handleOuter ⊆ inner ∩ D.chart.target
  /-- The second interpolated function `θ'`, of `θ` and the model handle function. -/
  handleLevel : M → ℝ
  contMDiff_handleLevel : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ handleLevel
  eqOn_handleLevel :
    EqOn handleLevel ((fun p ↦ 1 + modelHandle k m 1 64 p) ∘ D.chart.symm) handleInner
  handleLevel_eventuallyEq (x) : x ∉ handleOuter → handleLevel =ᶠ[𝓝 x] level
  min_le_handleLevel (x) :
    min (level x) (1 + modelHandle k m 1 64 (D.chart.symm x)) ≤ handleLevel x
  handleLevel_le_max (x) :
    handleLevel x ≤ max (level x) (1 + modelHandle k m 1 64 (D.chart.symm x))
  isManifoldStrictlyPlurisubharmonicAt_handleLevel (x) : x ∈ handleOuter →
    IsManifoldStrictlyPlurisubharmonicAt E handleLevel x
  mvfderiv_handleLevel_ne_zero (x) : x ∈ handleOuter → mvfderiv 𝓘(ℝ, E) handleLevel x ≠ 0
  exists_norm_fderiv_handleLevel_comp_chart_sub_le (p) : p ∈ D.chart.source →
    ∃ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (handleLevel ∘ D.chart) p - ((1 - t) • fderiv ℝ (level ∘ D.chart) p +
        t • fderiv ℝ (modelHandle k m 1 64) p)‖ ≤ η * ‖fderiv ℝ (level ∘ D.chart) p‖
  /-- The width `γ` of the handle on which the join is the model surrounding. -/
  innerWidth : ℝ
  /-- The width `γ'` of the handle outside which the join is `θ'`. -/
  outerWidth : ℝ
  innerWidth_mem : innerWidth ∈ Ioo (0 : ℝ) 1
  outerWidth_mem : outerWidth ∈ Ioo innerWidth 1
  outerWidth_handle_subset_source :
    {p | (shape p).2 ≤ outerWidth ^ 2 ∧ (shape p).1 ≤ (1 + outerWidth) ^ 2} ⊆ D.chart.source
  image_outerWidth_handle_subset :
    D.chart '' {p | (shape p).2 ≤ outerWidth ^ 2 ∧ (shape p).1 ≤ (1 + outerWidth) ^ 2} ⊆ U
  innerWidth_handle_subset_source :
    {p | (shape p).2 ≤ innerWidth ^ 2 ∧ (shape p).1 ≤ (1 + innerWidth) ^ 2} ⊆ D.chart.source
  image_innerWidth_handle_subset :
    D.chart '' {p | (shape p).2 ≤ innerWidth ^ 2 ∧ (shape p).1 ≤ (1 + innerWidth) ^ 2} ⊆ U
  /-- The function `Ψ` inside the bent hypersurface. -/
  handle : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ
  /-- The function `g` from which the reparametrization `h` is made. -/
  profile : ℝ → ℝ
  contDiff_handle : ContDiff ℝ ∞ handle
  contDiff_profile : ContDiff ℝ ∞ profile
  handle_eq_modelHandle (p) : (shape p).1 ≤ 4 →
    innerWidth ^ 2 ≤ (shape p).2 ∨ (1 + innerWidth) ^ 2 ≤ (shape p).1 →
    handle p = modelHandle k m 1 64 p
  eq_zero_of_fderiv_handle_eq_zero (p) : (shape p).2 ≤ innerWidth ^ 2 →
    (shape p).1 ≤ (1 + innerWidth) ^ 2 → handle p ≤ -1 → fderiv ℝ handle p = 0 → p = 0
  fderiv_handle_modelDisc_modelDiscProj_nonpos (p) :
    fderiv ℝ handle p (modelDisc k m (modelDiscProj k m p)) ≤ 0
  fderiv_handle_sub_modelDisc_modelDiscProj_pos (p) : (shape p).1 ≤ 1 → 0 < (shape p).2 →
    0 < fderiv ℝ handle p (p - modelDisc k m (modelDiscProj k m p))
  exists_handle_eq_comp_modelHandle : ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧ (∀ y, 0 < deriv e y) ∧
    ∃ t₀ > 0, ∀ p, (shape p).1 ≤ 4 → (shape p).2 < t₀ → handle p = e (modelHandle k m 1 64 p)
  /-- The join `f` of `θ'` and `(1 + Ψ) ∘ Φ.symm`. -/
  join : M → ℝ
  contMDiff_join : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ join
  join_eventuallyEq (x) :
    x ∉ outer ∪ D.chart '' {p | (shape p).2 ≤ outerWidth ^ 2 ∧ (shape p).1 ≤ (1 + outerWidth) ^ 2} →
    join =ᶠ[𝓝 x] φ
  eqOn_join : EqOn join ((fun p ↦ 1 + handle p) ∘ D.chart.symm)
    (D.chart '' {p | (shape p).2 ≤ innerWidth ^ 2 ∧ (shape p).1 ≤ (1 + innerWidth) ^ 2})
  exists_join_eventuallyEq : ∃ c > 0, ∀ x, join x < c → join =ᶠ[𝓝 x] handleLevel ∨
    x ∈ D.chart '' {p | (shape p).2 ≤ innerWidth ^ 2 ∧ (shape p).1 ≤ (1 + innerWidth) ^ 2} ∧
      join =ᶠ[𝓝 x] (fun p ↦ 1 + handle p) ∘ D.chart.symm
  eq_or_mem_criticalPoints_of_join_nonpos (x) : x ∈ criticalPoints 𝓘(ℝ, E) join → join x ≤ 0 →
    x = ι (D.reparam 0) ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ join =ᶠ[𝓝 x] φ
  isRegularValue_join : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) join 0
  image_closedBall_subset_join_neg : ι '' closedBall 0 1 ⊆ {x | join x < 0}
  join_chart_modelDisc_neg (x) : 1 < ‖x‖ → modelDisc k m x ∈ D.chart.source →
    φ (D.chart (modelDisc k m x)) < 0 → join (D.chart (modelDisc k m x)) < 0
  /-- The convex reparametrization `h` of the join. -/
  convexReparam : ℝ → ℝ
  convexReparam_apply (y) : convexReparam y = profile (y - 1) - profile (-1)
  convexReparam_zero : convexReparam 0 = 0
  deriv_convexReparam_pos (y) : 0 < deriv convexReparam y
  iteratedDeriv_two_convexReparam_nonneg (y) : 0 ≤ iteratedDeriv 2 convexReparam y
  contDiff_convexReparam : ContDiff ℝ ∞ convexReparam
  isManifoldStrictlyPlurisubharmonicAt_convexReparam_comp_join (x) : join x ≤ 0 →
    IsManifoldStrictlyPlurisubharmonicAt E (convexReparam ∘ join) x

end ModelSurroundData

namespace IsJOrthogonallyAttached

/-- **The model handle joined to the normal form near the attaching sphere.** Let `φ : M → ℝ` be
smooth on a Hausdorff complex manifold modelled on `E` with `dim_ℂ E = k + m`, strictly
plurisubharmonic on `{φ ≤ 0}` and with `0` a regular value, and let `ι : ℝᵏ → M` be a smooth
embedding with totally real tangent images, attached J-orthogonally to `{φ ≤ 0}`. Let `C` be a
complex complement of the complex span of the tangent image of `ι` at `0`. Write
`(s, t) = shape p`, `H γ = {p | t ≤ γ ^ 2 ∧ s ≤ (1 + γ) ^ 2}` and `Ψst = modelHandle k m 1 64`,
and let `0 < η`. Then there is `D : ModelSurroundChart E m φ ι C`, made of
* a smooth `τ : ℝᵏ → ℝ`, positive and equal to `1` near `0`, and the diffeomorphism
  `σ x = τ x • x` of `ℝᵏ`, fixing the sphere and preserving the open unit ball, with
  `ι ∘ σ` attached J-orthogonally to `{φ ≤ 0}`;
* a chart `Φ` with `Φ ∘ modelDisc k m = ι ∘ σ`, holomorphic to order `8` along the core, whose
  differential at `0` maps `0 × ℂᵐ` into `C`, and such that `φ ∘ Φ` and `modelLevel k m` have
  the same derivative at every point `modelDisc k m x` with `‖x‖ = 1`;

and then, for every open `U` containing `ι '' closedBall 0 1` and every open `U₁` containing
`ι '' sphere 0 1`, a `ModelSurroundImplant D U U₁ η`, made of
* open sets `V₀ ⊆ W₀` with `ι '' sphere 0 1 ⊆ V₀` and `W₀ ⊆ U ∩ U₁ ∩ Φ.target`, and a
  smooth `θ` equal to the model level through `Φ` on `V₀`, to `φ` near every point off `W₀`,
  between `φ` and the model level on `W₀`, strictly plurisubharmonic on `W₀ ∪ {θ ≤ 0}`,
  without critical points on `W₀`, and whose differential read through `Φ` is at every point
  of `Φ.source` a convex combination of those of `φ ∘ Φ` and `modelLevel k m` up to
  `η ‖d(φ ∘ Φ)‖`;
* a smooth `θ'` equal to `(1 + Ψst) ∘ Φ.symm` on `V₁ ⊇ ι '' sphere 0 1`, to `θ` near every
  point off `W₁ ⊆ V₀ ∩ Φ.target`, between the two everywhere, strictly plurisubharmonic
  without critical points on `W₁`, and whose differential read through `Φ` is at every point of
  `Φ.source` a convex combination of those of `θ ∘ Φ` and `Ψst` up to `η ‖d(θ ∘ Φ)‖`;
* `0 < γ < γ' < 1` with `H γ` and `H γ'` inside `Φ.source` and their images under `Φ` inside
  `U`, and smooth `Ψ` and `g` as `exists_modelSurround_comp_modelChart_symm` gives them for
  `Φ` and `γ`: `Ψ = Ψst` off `H γ` where `s ≤ 4`, every critical point of `Ψ` in
  `H γ ∩ {Ψ ≤ -1}` is `0`, the derivative of `Ψ` at `p` is `≤ 0` on the real part
  `X p = modelDisc k m (modelDiscProj k m p)` of `p` and `> 0` on `p - X p` where `s ≤ 1` and
  `t > 0`, and `Ψ = e ∘ Ψst` near the core where `s ≤ 4`, for a smooth `e` with `e' > 0`;
* a smooth `f : M → ℝ` equal to `φ` near every point off `W₀ ∪ Φ '' H γ'` and to
  `(1 + Ψ) ∘ Φ.symm` on `Φ '' H γ`, equal, for some `c > 0`, near every point of `{f < c}` to
  `θ'` or, at the points of `Φ '' H γ`, to `(1 + Ψ) ∘ Φ.symm`, whose critical points in
  `{f ≤ 0}` are `ι (σ 0)` and critical points of `φ` near which `f = φ`, with `0` a regular
  value, `ι '' closedBall 0 1 ⊆ {f < 0}`, and `f < 0` at the points `Φ (modelDisc k m x)` of the
  core with `1 < ‖x‖` and `modelDisc k m x ∈ Φ.source` at which `φ < 0`;
* the function `h y = g (y - 1) - g (-1)`, smooth with `h 0 = 0`, `h' > 0` and `h'' ≥ 0`, such
  that `h ∘ f` is strictly plurisubharmonic on `{f ≤ 0}`. -/
theorem exists_modelSurround_implant {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφs : ∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hφ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0)
    {ι : EuclideanSpace ℝ (Fin k) → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap))
    (hdim : Module.finrank ℂ E = k + m) (h : IsJOrthogonallyAttached E φ ι) {C : Submodule ℂ E}
    (hC : IsCompl (Submodule.span ℂ
      (range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0) : Set E)) C)
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ModelSurroundChart E m φ ι C, ∀ U : Set M, IsOpen U → ι '' closedBall 0 1 ⊆ U →
      ∀ U₁ : Set M, IsOpen U₁ → ι '' sphere 0 1 ⊆ U₁ →
      Nonempty (ModelSurroundImplant D U U₁ η) := by
  -- Step 1: the normal form, with `N = 8`. The radial reparametrization, the frame and the chart
  -- come before `U`, which only the later steps use.
  obtain ⟨D, hU'⟩ :=
    h.exists_normalForm (N := 8) hφ hφs hι hιR hdim hC isOpen_univ (subset_univ _) (by norm_num) hη
  refine ⟨{ radialFactor := D.radialFactor
            contDiff_radialFactor := D.contDiff_radialFactor
            radialFactor_pos := D.radialFactor_pos
            radialFactor_eventuallyEq_one := D.radialFactor_eventuallyEq_one
            reparam := D.reparam
            reparam_apply := D.reparam_apply
            norm_reparam_lt_one_iff := D.norm_reparam_lt_one_iff
            reparam_eq_self _ := D.reparam_eq_self
            isJOrthogonallyAttached := D.isJOrthogonallyAttached
            chart := D.chart
            chart_modelDisc := D.chart_modelDisc
            isHolomorphicToOrderAlongCore_chart := D.isHolomorphicToOrderAlongCore_chart
            mfderiv_chart_zero_zero_prod_mem := D.mfderiv_chart_zero_zero_prod_mem
            fderiv_comp_chart_modelDisc := D.fderiv_comp_chart_modelDisc },
    fun U hU hιU U₁ hU₁ hιU₁ ↦ ?_⟩
  obtain ⟨L⟩ := hU' (U ∩ U₁) (hU.inter hU₁)
    (subset_inter ((image_mono sphere_subset_closedBall).trans hιU) hιU₁)
  have hsrc := D.isHolomorphicToOrderAlongCore_chart.range_modelDisc_subset_source
  have hσcb : D.reparam '' closedBall 0 1 = closedBall 0 1 :=
    D.reparam.toEquiv.image_closedBall_eq_of_eqOn_sphere (by simpa using D.norm_reparam_lt_one_iff)
      fun _ hx ↦ D.reparam_eq_self (by simpa using hx)
  have hsph : (ι ∘ D.reparam) '' sphere 0 1 = ι '' sphere 0 1 :=
    image_congr fun _ hx ↦ congrArg ι (D.reparam_eq_self (by simpa using hx))
  -- Step 2: the second interpolation `θ'`.
  obtain ⟨V₁, W₁, hV₁, hW₁, hsV₁, hV₁W₁, hW₁V₀, θ', hθ', hθ'V₁, hθ'θ, hθ'b, hθ's, hθ'c, hθ'η⟩ :=
    exists_interpolate_const_add_modelHandle_comp_symm (N := 8)
      (isSmoothEmbedding_comp_diffeomorph D.reparam hι)
      (fun x _ ↦ (hιR (D.reparam x)).range_mfderiv_comp
        (hι.contMDiff.mdifferentiableAt (by simp))
        (D.reparam.contMDiff.mdifferentiableAt (by simp)))
      D.chart D.chart_modelDisc D.isHolomorphicToOrderAlongCore_chart (by norm_num) L.isOpen_inner
      L.image_sphere_subset_inner L.contMDiff_level L.eqOn_level
      (fun x hx ↦ L.mvfderiv_level_ne_zero x
        (L.inner_subset_outer (L.image_sphere_subset_inner hx))) hη
  replace hsV₁ : ι '' sphere 0 1 ⊆ V₁ := by rw [← hsph]; exact hsV₁
  -- Step 3: the constant `γ₀` of the function inside the bent hypersurface.
  obtain ⟨γ₀, hγ₀, hmodel⟩ :=
    exists_modelSurround_comp_modelChart_symm D.chart D.isHolomorphicToOrderAlongCore_chart le_rfl
  have hdisc (y : EuclideanSpace ℝ (Fin k)) : D.chart (modelDisc k m y) = ι (D.reparam y) :=
    D.chart_modelDisc y
  -- Steps 4 and 5: the shell of width `ε` lies in `V₁`, and the handle of width `γ'` in `U`,
  -- with `φ > 0` on its part with `s ≤ (1 - ε) ^ 2`.
  obtain ⟨ε, γ', hγ'0, hγ'ε, hεγ₀, hεV₁, hγ'U, hγ'φ⟩ :=
    exists_shell_subset_handle_subset (ι' := ι ∘ D.reparam) D.chart hsrc hdisc hV₁
      (hsph.trans_subset hsV₁) hU (by rw [image_comp, hσcb]; exact hιU) hφ.continuous
      (fun y hy ↦ h.pos (D.reparam y) ((D.norm_reparam_lt_one_iff y).2 hy)) hγ₀.1
      (hγ₀.2.trans (by norm_num))
  have hε1 : ε < 1 := hεγ₀.trans_le (hγ₀.2.trans (by norm_num))
  -- Step 6: `Ψ` and `g` for `γ = γ' / 4`.
  set γ := γ' / 4 with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγγ' : γ < γ' := by linarith
  have hγU := (setOfPred_shape_le_subset_setOfPred_shape_le hγ0.le hγγ'.le).trans hγ'U
  obtain ⟨-, Ψ, g, hΨ, hg, hg1, hg2, hpsh, hΨst, hΨcrit, hΨdisc, hΨX, hΨY, he⟩ :=
    hmodel γ ⟨hγ0, by linarith⟩
  -- Step 7: the join `f` of `θ'` and `(1 + Ψ) ∘ Φ.symm` along a cutoff between `H γ` and `H γ'`.
  obtain ⟨e, -, he', t₀, ht₀, hΨe⟩ := id he
  obtain ⟨f, hfsm, hfφ, hfΨ, hcasesc, hcrit, hf0, hfdisc, hcore, hcases⟩ :=
    exists_join_modelSurround (ι' := ι ∘ D.reparam) hsrc hdisc hφ0 L.level_eventuallyEq
      L.mvfderiv_level_ne_zero hV₁
      (fun x hx ↦ L.inner_subset_outer (hW₁V₀ hx).1) hθ' hθ'V₁ hθ'θ hθ'c hγ0 hγγ' hγ'ε hε1 hεV₁
      (fun p hp ↦ (hγ'U hp).1)
      (fun p hp hs ↦ pos_of_pos_of_shape_fst_lt_one L.level_eventuallyEq L.min_le_level
        (fun x ↦ (hθ'b x).1) (hγ'U hp).1 (hs.trans_lt (by nlinarith)) (hγ'φ p hp hs))
      hΨ hΨst hΨcrit hΨdisc L.level_le_max (fun x ↦ (hθ'b x).2)
      (strictMono_of_deriv_pos he') ht₀ hΨe
  -- Step 8: the reparametrization `h`.
  obtain ⟨hhd, hh0, hh1, hh2⟩ := contDiff_sub_comp_sub_one hg hg1 hg2
  exact ⟨{
    inner := L.inner
    outer := L.outer
    isOpen_inner := L.isOpen_inner
    isOpen_outer := L.isOpen_outer
    image_sphere_subset_inner := hsph.symm.trans_subset L.image_sphere_subset_inner
    inner_subset_outer := L.inner_subset_outer
    outer_subset := L.outer_subset
    level := L.level
    contMDiff_level := L.contMDiff_level
    eqOn_level := L.eqOn_level
    level_eventuallyEq := L.level_eventuallyEq
    min_le_level := L.min_le_level
    level_le_max := L.level_le_max
    isManifoldStrictlyPlurisubharmonicAt_level := L.isManifoldStrictlyPlurisubharmonicAt_level
    mvfderiv_level_ne_zero := L.mvfderiv_level_ne_zero
    exists_norm_fderiv_level_comp_chart_sub_le := L.exists_norm_fderiv_comp_chart_sub_le
    handleInner := V₁
    handleOuter := W₁
    isOpen_handleInner := hV₁
    isOpen_handleOuter := hW₁
    image_sphere_subset_handleInner := hsV₁
    handleInner_subset_handleOuter := hV₁W₁
    handleOuter_subset := hW₁V₀
    handleLevel := θ'
    contMDiff_handleLevel := hθ'
    eqOn_handleLevel := hθ'V₁
    handleLevel_eventuallyEq := hθ'θ
    min_le_handleLevel x := (hθ'b x).1
    handleLevel_le_max x := (hθ'b x).2
    isManifoldStrictlyPlurisubharmonicAt_handleLevel := hθ's
    mvfderiv_handleLevel_ne_zero := hθ'c
    exists_norm_fderiv_handleLevel_comp_chart_sub_le := hθ'η
    innerWidth := γ
    outerWidth := γ'
    innerWidth_mem := ⟨hγ0, by linarith⟩
    outerWidth_mem := ⟨hγγ', by linarith⟩
    outerWidth_handle_subset_source p hp := (hγ'U hp).1
    image_outerWidth_handle_subset := fun _ ⟨p, hp, hx⟩ ↦ hx ▸ (hγ'U hp).2
    innerWidth_handle_subset_source p hp := (hγU hp).1
    image_innerWidth_handle_subset := fun _ ⟨p, hp, hx⟩ ↦ hx ▸ (hγU hp).2
    handle := Ψ
    profile := g
    contDiff_handle := hΨ
    contDiff_profile := hg
    handle_eq_modelHandle := hΨst
    eq_zero_of_fderiv_handle_eq_zero := hΨcrit
    fderiv_handle_modelDisc_modelDiscProj_nonpos := hΨX
    fderiv_handle_sub_modelDisc_modelDiscProj_pos := hΨY
    exists_handle_eq_comp_modelHandle := he
    join := f
    contMDiff_join := hfsm
    join_eventuallyEq := hfφ
    eqOn_join := hfΨ
    exists_join_eventuallyEq := hcasesc
    eq_or_mem_criticalPoints_of_join_nonpos := hcrit
    isRegularValue_join := hf0
    image_closedBall_subset_join_neg := by simpa only [image_comp, hσcb] using hfdisc
    join_chart_modelDisc_neg := hcore
    convexReparam y := g (y - 1) - g (-1)
    convexReparam_apply _ := rfl
    convexReparam_zero := hh0
    deriv_convexReparam_pos := hh1
    iteratedDeriv_two_convexReparam_nonneg := hh2
    contDiff_convexReparam := hhd
    isManifoldStrictlyPlurisubharmonicAt_convexReparam_comp_join x hx :=
      isManifoldStrictlyPlurisubharmonicAt_comp_of_eventuallyEq hhd (fun _ ↦ rfl) hh1 hh2 hθ'
        (fun _ ↦ isManifoldStrictlyPlurisubharmonicAt_of_nonpos
          (fun x hx ↦ L.isManifoldStrictlyPlurisubharmonicAt_level x (.inr hx)) hθ'θ hθ's)
        hpsh hx (hcases x hx) }⟩

end IsJOrthogonallyAttached

end SymplecticGeometry

end
