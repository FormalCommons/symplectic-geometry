/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Implant

import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Topology.MetricSpace.Ball
import TauCeti.Geometry.Manifold.Morse.ScalarComposition

/-!
# The J-convex surrounding read through the chart near the disc

Let `M` be a Hausdorff complex manifold, `φ : M → ℝ` smooth, strictly plurisubharmonic on
`{φ ≤ 0}` and with `0` as a regular value, and `ι : F → M` a smooth embedding with totally real
tangent images, attached J-orthogonally to `{φ ≤ 0}`. This file first fixes a chart `Φ` along
the disc, whose differential at the centre maps the second factor into a given complex
complement `C` of the complex span of the tangent image there. Along the sphere of the core,
`φ` read through `Φ` has the derivative of the model level `modelLevel k m`, as
`SymplecticGeometry.IsJOrthogonallyAttached.exists_normalForm` gives it. Then, for every open `U`
containing the disc
`ι '' closedBall 0 1` (and every open `U₁` containing its boundary sphere), it gives a J-convex
surrounding `ψ = h ∘ f` of the disc as
`SymplecticGeometry.IsJOrthogonallyAttached.exists_modelSurround_implant` builds it, together with
a description of `ψ` near the disc: there it is a reparametrization `k₁ ∘ Ψst ∘ Φ.symm` of the
model handle function `Ψst = modelHandle k m 1 64` read through `Φ`. It also keeps the data of
the construction that later steps read near the disc: `f` and the handle function `Ψ` with the
signs of its derivative, the functions `θ` and `θ'` near the sphere with the bounds on their
differentials, the open set `W₀ ⊆ U ∩ U₁` off which they are `φ`, and the level `c`. Since `Φ` is
chosen before `U`, these can be compared on a neighbourhood of the disc that does not depend on
`U`.

The proof follows the assembly of Step 5 of the proof of Theorem 8.5 of Cieliebak–Eliashberg.
With `k = finrank ℝ F`, the totally real tangent space of the disc at `0` gives `k ≤ finrank ℂ E`,
so `finrank ℂ E = k + m`, and the disc is reparametrized by the linear isometry `L` from `ℝᵏ`
onto `F` given by the standard orthonormal basis
(`SymplecticGeometry.IsJOrthogonallyAttached.comp_stdOrthonormalBasis_repr_symm`); then
`exists_modelSurround_implant` applies to `ι ∘ L`, whose tangent image at `0` is that of `ι`
(`Diffeomorph.range_mfderiv_comp_diffeomorph`). On the image `Φ '' H γ` of a handle,
`f = (1 + Ψ) ∘ Φ.symm`, and `Ψ = e ∘ Ψst` close to the core where `s ≤ 4`; the core points of the
closed disc lie in the open part of the handle on which both hold, so `ψ = k₁ ∘ Ψst ∘ Φ.symm` there
with `k₁ y = h (1 + e y)`. Since `h' > 0`, a critical point of `ψ` in `{ψ ≤ 0}` is one of `f`
in `{f ≤ 0}`, and `exists_modelSurround_implant` classifies those.

## Main results

* `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm`: a chart `Φ`
  along the disc, holomorphic to order `8` along the core, whose differential at the centre maps
  `0 × ℂᵐ` into a given complex complement `C` of the complex span of the tangent image of `ι`
  at `0`; and then, for a given `η > 0` and for every open `U ⊇ ι '' closedBall 0 1` and
  `U₁ ⊇ ι '' sphere 0 1`, the J-convex surrounding `ψ`, equal near every point outside `U` to a
  convex reparametrization `h ∘ φ`, with `0` a regular value and the disc in `{ψ < 0}`, equal
  on a neighbourhood `O` of the disc to `k₁ ∘ modelHandle k m 1 64 ∘ Φ.symm`, and with no
  critical points in `{ψ ≤ 0}` other than `ι 0` and critical points of `φ` near which
  `ψ = h ∘ φ`, and negative at the points of the core beyond the sphere where `φ < 0`; together
  with `f`, `Ψ`, `W₀`, `θ`, `θ'` and `c` as above.
* `SymplecticGeometry.SurroundChart` and `SymplecticGeometry.SurroundNearDisc`: the data of that
  theorem chosen before the open sets `U` and `U₁`, and the data chosen for them.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Step 5 of the proof of Theorem 8.5.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

section SurroundData

variable (E) in
omit [FiniteDimensional ℂ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- **The chart of the surrounding near the disc.** For `φ : M → ℝ`, a disc `ι : F → M` and a
complex subspace `C` of `E`, this bundles the data of
`IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` that is chosen before the open
sets `U` and `U₁`. Write `k = finrank ℝ F`. It consists of
* the identity `finrank ℂ E = k + m`;
* a linear isometry equivalence `isometryEquiv : ℝᵏ ≃ F`;
* a radial factor `radialFactor`, smooth, positive and equal to `1` near `0`, and the
  diffeomorphism `reparam x = radialFactor x • x` of `ℝᵏ`, which keeps the open unit ball and
  fixes every point of the unit sphere;
* a chart `chart` with `chart (modelDisc k m x) = ι (isometryEquiv (reparam x))`, holomorphic
  to order `8` along the core, whose differential at `0` sends `0 × ℂᵐ` into `C`, and such that
  `φ ∘ chart` has the derivative of `modelLevel k m` at the points `modelDisc k m x` with
  `‖x‖ = 1`. -/
@[ext]
structure SurroundChart (m : ℕ) (φ : M → ℝ) (ι : F → M) (C : Submodule ℂ E) where
  finrank_eq : Module.finrank ℂ E = Module.finrank ℝ F + m
  /-- The linear isometry `L : ℝᵏ ≃ F` through which the disc is read. -/
  isometryEquiv : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃ₗᵢ[ℝ] F
  /-- The radial factor `τ` of the reparametrization `x ↦ τ x • x`. -/
  radialFactor : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) → ℝ
  contDiff_radialFactor : ContDiff ℝ ∞ radialFactor
  radialFactor_pos (x) : 0 < radialFactor x
  radialFactor_eventuallyEq_one : radialFactor =ᶠ[𝓝 0] 1
  /-- The radial reparametrization `σ` of the disc. -/
  reparam : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ
    (Fin (Module.finrank ℝ F))), 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))⟯
    EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  reparam_apply (x) : reparam x = radialFactor x • x
  norm_reparam_lt_one_iff (x) : ‖reparam x‖ < 1 ↔ ‖x‖ < 1
  reparam_eq_self (x) : ‖x‖ = 1 → reparam x = x
  /-- The chart `Φ` along `ι ∘ L ∘ σ`. -/
  chart : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) ×
    EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E)
    (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) × EuclideanSpace ℂ (Fin m)) M ∞
  chart_modelDisc (x) : chart (modelDisc _ m x) = ι (isometryEquiv (reparam x))
  isHolomorphicToOrderAlongCore_chart : IsHolomorphicToOrderAlongCore 8 chart
  mfderiv_chart_zero_zero_prod_mem (w) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) × EuclideanSpace ℂ (Fin m))
      𝓘(ℝ, E) chart 0 (0, w) ∈ C
  fderiv_comp_chart_modelDisc (x) : ‖x‖ = 1 →
    fderiv ℝ (φ ∘ chart) (modelDisc _ m x) = fderiv ℝ (modelLevel _ m) (modelDisc _ m x)

namespace SurroundChart

variable {m : ℕ} {φ : M → ℝ} {ι : F → M} {C : Submodule ℂ E} (D : SurroundChart E m φ ι C)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℝ F] in
/-- The radial reparametrization fixes the centre of the disc. -/
@[simp]
theorem reparam_zero : D.reparam 0 = 0 := by
  rw [D.reparam_apply, smul_zero]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℝ F] in
/-- The chart sends the origin to the centre of the disc. -/
theorem chart_zero : D.chart 0 = ι 0 := by
  simpa using D.chart_modelDisc 0

end SurroundChart

omit [FiniteDimensional ℂ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- **The surrounding near the disc in given open sets.** Given the chart `D` of the surrounding
near the disc, an open set `U` (meant to contain `ι '' closedBall 0 1`), an open set `U₁`
(meant to contain `ι '' sphere 0 1`) and `η`, this bundles the data of
`IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm` chosen for `U` and `U₁`. Write
`k = finrank ℝ F`, `Φ = D.chart`, `(s, t) = shape p`,
`H γ = {p | t ≤ γ ^ 2 ∧ s ≤ (1 + γ) ^ 2}` and `Ψst = modelHandle k m 1 64`.
* A smooth `convexReparam` (`h`) with `h 0 = 0`, `h' > 0` and `h'' ≥ 0`, and a smooth
  `surround` (`ψ`) equal to `h ∘ φ` near every point outside `U`, strictly plurisubharmonic
  at every point of `{ψ ≤ 0}`, with `0` as a regular value and `ι '' closedBall 0 1 ⊆ {ψ < 0}`.
* An open `discNbhd` (`O`) with `ι '' closedBall 0 1 ⊆ O ⊆ Φ.target` and a smooth
  `handleReparam` (`k₁`) with `k₁' > 0` such that `ψ = k₁ ∘ Ψst ∘ Φ.symm` on `O`.
* Every critical point `x` of `ψ` with `ψ x ≤ 0` is `ι 0`, or a critical point of `φ` near
  which `ψ = h ∘ φ`; and `ψ < 0` at every point `Φ (modelDisc k m x)` of the core with
  `1 < ‖x‖` and `modelDisc k m x ∈ Φ.source` at which `φ < 0`.
* A smooth `join` (`f`) with `ψ = h ∘ f`; a width `γ ∈ Ioo 0 1` with `H γ ⊆ Φ.source` and
  `Φ '' H γ ⊆ U`; and a smooth `handle` (`Ψ`) with `f = (1 + Ψ) ∘ Φ.symm` on `Φ '' H γ`, whose
  derivative at `p` is `≤ 0` on the real part `X p = modelDisc k m (modelDiscProj k m p)` of `p`,
  and `> 0` on `p - X p` where `s ≤ 1` and `t > 0`.
* An open `outer` (`W₀`) with `W₀ ⊆ U ∩ U₁ ∩ Φ.target`, and smooth `level` (`θ`) and
  `handleLevel` (`θ'`), both equal to `φ` near every point off `W₀`, whose differentials read
  through `Φ` are at every point of `Φ.source` within `η ‖d(φ ∘ Φ)‖` of a convex combination of
  those of `φ ∘ Φ` and `modelLevel k m`, and within `η ‖d(θ ∘ Φ)‖` of a convex combination of
  those of `θ ∘ Φ` and `Ψst`, respectively.
* A level `c > 0` such that near every point `x` with `f x < c`, `f = θ'`, or `x ∈ Φ '' H γ`
  and `f = (1 + Ψ) ∘ Φ.symm`. -/
@[ext]
structure SurroundNearDisc {m : ℕ} {φ : M → ℝ} {ι : F → M} {C : Submodule ℂ E}
    (D : SurroundChart E m φ ι C) (U U₁ : Set M) (η : ℝ) where
  /-- The convex reparametrization `h` of `φ` that `ψ` agrees with outside `U`. -/
  convexReparam : ℝ → ℝ
  contDiff_convexReparam : ContDiff ℝ ∞ convexReparam
  convexReparam_zero : convexReparam 0 = 0
  deriv_convexReparam_pos (y) : 0 < deriv convexReparam y
  iteratedDeriv_two_convexReparam_nonneg (y) : 0 ≤ iteratedDeriv 2 convexReparam y
  /-- The J-convex surrounding `ψ` of the disc. -/
  surround : M → ℝ
  contMDiff_surround : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ surround
  surround_eventuallyEq (x) : x ∉ U → surround =ᶠ[𝓝 x] convexReparam ∘ φ
  isManifoldStrictlyPlurisubharmonicAt_surround (x) : surround x ≤ 0 →
    IsManifoldStrictlyPlurisubharmonicAt E surround x
  isRegularValue_surround : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) surround 0
  image_closedBall_subset_surround_neg : ι '' closedBall 0 1 ⊆ {x | surround x < 0}
  /-- The neighbourhood `O` of the disc on which `ψ` is read through the chart. -/
  discNbhd : Set M
  isOpen_discNbhd : IsOpen discNbhd
  image_closedBall_subset_discNbhd : ι '' closedBall 0 1 ⊆ discNbhd
  discNbhd_subset_target : discNbhd ⊆ D.chart.target
  /-- The reparametrization `k₁` of the model handle function that `ψ` is on `O`. -/
  handleReparam : ℝ → ℝ
  contDiff_handleReparam : ContDiff ℝ ∞ handleReparam
  deriv_handleReparam_pos (y) : 0 < deriv handleReparam y
  eqOn_surround :
    EqOn surround (handleReparam ∘ modelHandle _ m 1 64 ∘ D.chart.symm) discNbhd
  eq_or_mem_criticalPoints_of_surround_nonpos (x) : x ∈ criticalPoints 𝓘(ℝ, E) surround →
    surround x ≤ 0 →
    x = ι 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ surround =ᶠ[𝓝 x] convexReparam ∘ φ
  surround_chart_modelDisc_neg (x) : 1 < ‖x‖ → modelDisc _ m x ∈ D.chart.source →
    φ (D.chart (modelDisc _ m x)) < 0 → surround (D.chart (modelDisc _ m x)) < 0
  /-- The join `f` with `ψ = h ∘ f`. -/
  join : M → ℝ
  contMDiff_join : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ join
  surround_eq : surround = convexReparam ∘ join
  /-- The width `γ` of the handle on which the join is read through the chart. -/
  width : ℝ
  width_mem : width ∈ Ioo (0 : ℝ) 1
  width_handle_subset_source :
    {p | (shape p).2 ≤ width ^ 2 ∧ (shape p).1 ≤ (1 + width) ^ 2} ⊆ D.chart.source
  image_width_handle_subset :
    D.chart '' {p | (shape p).2 ≤ width ^ 2 ∧ (shape p).1 ≤ (1 + width) ^ 2} ⊆ U
  /-- The function `Ψ` inside the bent hypersurface. -/
  handle : EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) × EuclideanSpace ℂ (Fin m) → ℝ
  contDiff_handle : ContDiff ℝ ∞ handle
  eqOn_join : EqOn join ((fun p ↦ 1 + handle p) ∘ D.chart.symm)
    (D.chart '' {p | (shape p).2 ≤ width ^ 2 ∧ (shape p).1 ≤ (1 + width) ^ 2})
  fderiv_handle_modelDisc_modelDiscProj_nonpos (p) :
    fderiv ℝ handle p (modelDisc _ m (modelDiscProj _ m p)) ≤ 0
  fderiv_handle_sub_modelDisc_modelDiscProj_pos (p) : (shape p).1 ≤ 1 → 0 < (shape p).2 →
    0 < fderiv ℝ handle p (p - modelDisc _ m (modelDiscProj _ m p))
  /-- The open set `W₀` outside which `θ` and `θ'` are `φ`. -/
  outer : Set M
  isOpen_outer : IsOpen outer
  outer_subset : outer ⊆ U ∩ U₁ ∩ D.chart.target
  /-- The first interpolated function `θ`, of `φ` and the model level. -/
  level : M → ℝ
  /-- The second interpolated function `θ'`, of `θ` and the model handle function. -/
  handleLevel : M → ℝ
  contMDiff_level : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ level
  contMDiff_handleLevel : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ handleLevel
  level_eventuallyEq (x) : x ∉ outer → level =ᶠ[𝓝 x] φ
  handleLevel_eventuallyEq (x) : x ∉ outer → handleLevel =ᶠ[𝓝 x] φ
  exists_norm_fderiv_level_comp_chart_sub_le (p) : p ∈ D.chart.source → ∃ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (level ∘ D.chart) p - ((1 - t) • fderiv ℝ (φ ∘ D.chart) p +
      t • fderiv ℝ (modelLevel _ m) p)‖ ≤ η * ‖fderiv ℝ (φ ∘ D.chart) p‖
  exists_norm_fderiv_handleLevel_comp_chart_sub_le (p) : p ∈ D.chart.source →
    ∃ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (handleLevel ∘ D.chart) p - ((1 - t) • fderiv ℝ (level ∘ D.chart) p +
        t • fderiv ℝ (modelHandle _ m 1 64) p)‖ ≤ η * ‖fderiv ℝ (level ∘ D.chart) p‖
  exists_join_eventuallyEq : ∃ c > 0, ∀ x, join x < c → join =ᶠ[𝓝 x] handleLevel ∨
    x ∈ D.chart '' {p | (shape p).2 ≤ width ^ 2 ∧ (shape p).1 ≤ (1 + width) ^ 2} ∧
      join =ᶠ[𝓝 x] (fun p ↦ 1 + handle p) ∘ D.chart.symm

end SurroundData

/-- **The J-convex surrounding read through the chart near the disc.** Let `φ : M → ℝ` be smooth
on a Hausdorff complex manifold, strictly plurisubharmonic on `{φ ≤ 0}`, with `0` as a regular
value, and let `ι : F → M` be a smooth embedding with totally real tangent images, attached
J-orthogonally to `{φ ≤ 0}`. Let `C` be a complex complement of the complex span of the tangent
image of `ι` at `0`, and `0 < η`. Put `k = finrank ℝ F` and
write `(s, t) = shape p`, `H γ = {p | t ≤ γ ^ 2 ∧ s ≤ (1 + γ) ^ 2}` and
`Ψst = modelHandle k m 1 64`.
Then there are `m` and `D : SurroundChart E m φ ι C`, made of

* `finrank ℂ E = k + m`, a linear isometry equivalence `L : ℝᵏ ≃ F`, a diffeomorphism
  `σ x = τ x • x` of `ℝᵏ`, for a smooth positive `τ` equal to `1` near `0`, that fixes
  `sphere 0 1` and keeps points in the open ball and out of it, and a chart
  `Φ : ℂᵏ × ℂᵐ → M`, holomorphic to order `8` along the core, with
  `Φ ∘ modelDisc k m = ι ∘ L ∘ σ`, whose differential at `0` maps `0 × ℂᵐ` into `C`, and such
  that `φ ∘ Φ` and `modelLevel k m` have the same derivative at every point `modelDisc k m x`
  with `‖x‖ = 1`;

and then, for every open `U` containing `ι '' closedBall 0 1` and every open `U₁` containing
`ι '' sphere 0 1`, a `SurroundNearDisc D U U₁ η`, made of

* a smooth `h : ℝ → ℝ` with `h 0 = 0`, `h' > 0` and `h'' ≥ 0`, and a smooth `ψ : M → ℝ` equal to
  `h ∘ φ` near every point outside `U`, strictly plurisubharmonic at every point of `{ψ ≤ 0}`,
  with `0` as a regular value and `ι '' closedBall 0 1 ⊆ {ψ < 0}`;
* an open `O` with `ι '' closedBall 0 1 ⊆ O ⊆ Φ.target` and a smooth `k₁ : ℝ → ℝ` with `k₁' > 0`
  such that `ψ = k₁ ∘ Ψst ∘ Φ.symm` on `O`;
* every critical point `x` of `ψ` with `ψ x ≤ 0` is `ι 0`, or a critical point of `φ` near
  which `ψ = h ∘ φ`;
* `ψ < 0` at every point `Φ (modelDisc k m x)` of the core with `1 < ‖x‖` and
  `modelDisc k m x ∈ Φ.source` at which `φ < 0`;
* a smooth `f : M → ℝ` with `ψ = h ∘ f`;
* `γ ∈ Ioo 0 1` with `H γ ⊆ Φ.source` and `Φ '' H γ ⊆ U`, and a smooth `Ψ` with
  `f = (1 + Ψ) ∘ Φ.symm` on `Φ '' H γ`, whose derivative at `p` is `≤ 0` on the real part
  `X p = modelDisc k m (modelDiscProj k m p)` of `p`, and `> 0` on `p - X p` where `s ≤ 1` and
  `t > 0`;
* an open `W₀ ⊆ U ∩ U₁ ∩ Φ.target` and smooth `θ`, `θ'`, both equal to `φ` near every point off
  `W₀`, whose differentials read through `Φ` are at every point of `Φ.source` a convex
  combination of those of `φ ∘ Φ` and `modelLevel k m` up to `η ‖d(φ ∘ Φ)‖`, and of those of
  `θ ∘ Φ` and `Ψst` up to `η ‖d(θ ∘ Φ)‖`, respectively;
* a level `c > 0` such that near every point `x` with `f x < c`, `f = θ'`, or `x ∈ Φ '' H γ` and
  `f = (1 + Ψ) ∘ Φ.symm`. -/
theorem IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm {φ : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφs : ∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hφ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) {ι : F → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (h : IsJOrthogonallyAttached E φ ι) {C : Submodule ℂ E}
    (hC : IsCompl (Submodule.span ℂ (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E)) C)
    {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (D : SurroundChart E m φ ι C), ∀ U : Set M, IsOpen U → ι '' closedBall 0 1 ⊆ U →
      ∀ U₁ : Set M, IsOpen U₁ → ι '' sphere 0 1 ⊆ U₁ →
      Nonempty (SurroundNearDisc D U U₁ η) := by
  -- Step 1: the dimension count and the disc read from `ℝᵏ`.
  obtain ⟨hk, hL, hLR, hLA, hLball⟩ := h.comp_stdOrthonormalBasis_repr_symm hι hιR
  set L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃ₗᵢ[ℝ] F :=
    (stdOrthonormalBasis ℝ F).repr.symm
  obtain ⟨m, hdim⟩ := Nat.exists_eq_add_of_le hk
  -- Step 2: the model handle joined to the normal form. The tangent image of `ι ∘ L` at `0` is
  -- that of `ι`, so `C` is a complement of its complex span too.
  have hrange : range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) 𝓘(ℝ, E)
      (ι ∘ L) 0) = range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) := by
    have h := (L.toContinuousLinearEquiv.toDiffeomorph : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
      ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))), 𝓘(ℝ, F)⟯ F)
      |>.range_mfderiv_comp_diffeomorph (K := 𝓘(ℝ, E)) (by simp) ι 0
    rw [ContinuousLinearEquiv.coe_toDiffeomorph, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      L.map_zero] at h
    exact congrArg SetLike.coe h
  obtain ⟨D, hU'⟩ := hLA.exists_modelSurround_implant hφ hφs hφ0 hL hLR hdim (hrange ▸ hC) hη
  refine ⟨m, { finrank_eq := hdim
               isometryEquiv := L
               radialFactor := D.radialFactor
               contDiff_radialFactor := D.contDiff_radialFactor
               radialFactor_pos := D.radialFactor_pos
               radialFactor_eventuallyEq_one := D.radialFactor_eventuallyEq_one
               reparam := D.reparam
               reparam_apply := D.reparam_apply
               norm_reparam_lt_one_iff := D.norm_reparam_lt_one_iff
               reparam_eq_self := D.reparam_eq_self
               chart := D.chart
               chart_modelDisc := D.chart_modelDisc
               isHolomorphicToOrderAlongCore_chart := D.isHolomorphicToOrderAlongCore_chart
               mfderiv_chart_zero_zero_prod_mem := D.mfderiv_chart_zero_zero_prod_mem
               fderiv_comp_chart_modelDisc := D.fderiv_comp_chart_modelDisc },
    fun U hU hιU U₁ hU₁ hιU₁ ↦ ?_⟩
  have hLsph : (ι ∘ L) '' sphere 0 1 = ι '' sphere 0 1 := by
    rw [image_comp, LinearIsometryEquiv.image_sphere, map_zero]
  obtain ⟨I⟩ := hU' U hU (hLball ▸ hιU) U₁ hU₁ (hLsph ▸ hιU₁)
  have hfdisc : ι '' closedBall 0 1 ⊆ {x | I.join x < 0} :=
    hLball ▸ I.image_closedBall_subset_join_neg
  have hhmono : StrictMono I.convexReparam := strictMono_of_deriv_pos I.deriv_convexReparam_pos
  have hh0 := I.convexReparam_zero
  have hγ := I.innerWidth_mem
  have hγ' := I.outerWidth_mem
  -- Step 3: the checks.
  have hψU (x) (hx : x ∉ U) : I.convexReparam ∘ I.join =ᶠ[𝓝 x] I.convexReparam ∘ φ := by
    refine (I.join_eventuallyEq x fun hx' ↦ hx ?_).fun_comp I.convexReparam
    rcases hx' with hx' | hx'
    · exact (I.outer_subset hx').1.1
    · exact I.image_outerWidth_handle_subset hx'
  have hψs (x) (hx : (I.convexReparam ∘ I.join) x ≤ 0) :
      IsManifoldStrictlyPlurisubharmonicAt E (I.convexReparam ∘ I.join) x :=
    I.isManifoldStrictlyPlurisubharmonicAt_convexReparam_comp_join x
      (by rwa [Function.comp_apply, ← hh0, hhmono.le_iff_le] at hx)
  have hψ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (I.convexReparam ∘ I.join) 0 := by
    simpa [hh0] using
      IsRegularValue.scalar_comp (I.contMDiff_join.mdifferentiable (by simp)) hhmono.injective
        (fun x ↦ (I.deriv_convexReparam_pos _).ne') I.isRegularValue_join
  -- The neighbourhood `O` of the disc, the image of the open part of the handle `H γ` where
  -- `t < t₀`, and the reparametrization `k₁`.
  obtain ⟨e, he, he', t₀, ht₀, hΨe⟩ := I.exists_handle_eq_comp_modelHandle
  set γ := I.innerWidth
  set O' : Set (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) × EuclideanSpace ℂ (Fin m)) :=
    {p | (shape p).2 < min (γ ^ 2) t₀ ∧ (shape p).1 < (1 + γ) ^ 2}
  have hO' : IsOpen O' :=
    (isOpen_lt (continuous_snd.comp continuous_shape) continuous_const).inter
      (isOpen_lt (continuous_fst.comp continuous_shape) continuous_const)
  have hO'H : O' ⊆ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} :=
    fun p hp ↦ ⟨(hp.1.trans_le (min_le_left _ _)).le, hp.2.le⟩
  have hO'src : O' ⊆ D.chart.source := fun p hp ↦ I.outerWidth_handle_subset_source
    ⟨(hO'H hp).1.trans (by nlinarith [hγ.1, hγ'.1]), (hO'H hp).2.trans (by nlinarith [hγ.1, hγ'.1])⟩
  have hσcb : D.reparam '' closedBall 0 1 = closedBall 0 1 :=
    D.reparam.toEquiv.image_closedBall_eq_of_eqOn_sphere
      (by simpa using D.norm_reparam_lt_one_iff) fun x hx ↦ D.reparam_eq_self x (by simpa using hx)
  have hιO : ι '' closedBall 0 1 ⊆ D.chart '' O' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ : L.symm x ∈ D.reparam '' closedBall 0 1 := by
      rw [hσcb]
      simpa using hx
    refine ⟨modelDisc _ m z, ?_, by rw [D.chart_modelDisc, hzx]; simp⟩
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    simp only [O', mem_ofPred_eq, shape_modelDisc]
    exact ⟨lt_min (pow_pos hγ.1 2) ht₀, by nlinarith [norm_nonneg z, hγ.1]⟩
  have hk₁ (y) : 0 < deriv (fun y ↦ I.convexReparam (1 + e y)) y := by
    have hd := (I.contDiff_convexReparam.differentiable (by simp) (1 + e y)).hasDerivAt.comp y
      ((he.differentiable (by simp) y).hasDerivAt.const_add 1)
    simp only [Function.comp_def] at hd
    rw [hd.deriv]
    exact mul_pos (I.deriv_convexReparam_pos _) (he' y)
  have hψO : EqOn (I.convexReparam ∘ I.join)
      ((fun y ↦ I.convexReparam (1 + e y)) ∘ modelHandle _ m 1 64 ∘ D.chart.symm)
      (D.chart '' O') := by
    rintro _ ⟨p, hp, rfl⟩
    have hpt : (shape p).2 < min (γ ^ 2) t₀ := hp.1
    have hps : (shape p).1 < (1 + γ) ^ 2 := hp.2
    have hl : D.chart.symm (D.chart p) = p := D.chart.left_inv (hO'src hp)
    have hfp : I.join (D.chart p) = 1 + I.handle p := by
      rw [I.eqOn_join ⟨p, hO'H hp, rfl⟩, Function.comp_apply, hl]
    simp only [Function.comp_apply]
    rw [hfp, hl, hΨe p (by nlinarith [hγ.1, hγ.2]) (hpt.trans_le (min_le_right _ _))]
  -- The critical points in `{ψ ≤ 0}` are those of `f` in `{f ≤ 0}`.
  have hcrit (x) (hxc : x ∈ criticalPoints 𝓘(ℝ, E) (I.convexReparam ∘ I.join))
      (hx : (I.convexReparam ∘ I.join) x ≤ 0) : x = ι 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧
        I.convexReparam ∘ I.join =ᶠ[𝓝 x] I.convexReparam ∘ φ := by
    have hfx : I.join x ≤ 0 := by rwa [Function.comp_apply, ← hh0, hhmono.le_iff_le] at hx
    rw [mem_criticalPoints_scalar_comp_iff (I.contMDiff_join.mdifferentiable (by simp) x)
      (I.deriv_convexReparam_pos _).ne'] at hxc
    rcases I.eq_or_mem_criticalPoints_of_join_nonpos x hxc hfx with rfl | ⟨hxφ, hfφ'⟩
    · simp [D.reparam_apply]
    · exact .inr ⟨hxφ, hfφ'.fun_comp I.convexReparam⟩
  -- `W₁ ⊆ V₀ ⊆ W₀`, so off `W₀` the function `θ'` is `θ`, which is `φ` there.
  have hθ'φ (x) (hx : x ∉ I.outer) : I.handleLevel =ᶠ[𝓝 x] φ :=
    (I.handleLevel_eventuallyEq x fun hx₁ ↦
      hx (I.inner_subset_outer (I.handleOuter_subset hx₁).1)).trans (I.level_eventuallyEq x hx)
  exact ⟨{
    convexReparam := I.convexReparam
    contDiff_convexReparam := I.contDiff_convexReparam
    convexReparam_zero := hh0
    deriv_convexReparam_pos := I.deriv_convexReparam_pos
    iteratedDeriv_two_convexReparam_nonneg := I.iteratedDeriv_two_convexReparam_nonneg
    surround := I.convexReparam ∘ I.join
    contMDiff_surround := I.contDiff_convexReparam.comp_contMDiff I.contMDiff_join
    surround_eventuallyEq := hψU
    isManifoldStrictlyPlurisubharmonicAt_surround := hψs
    isRegularValue_surround := hψ0
    image_closedBall_subset_surround_neg _ hx := hh0 ▸ hhmono (hfdisc hx)
    discNbhd := D.chart '' O'
    isOpen_discNbhd := D.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO' hO'src
    image_closedBall_subset_discNbhd := hιO
    discNbhd_subset_target := image_subset_iff.2 fun p hp ↦ D.chart.map_source (hO'src hp)
    handleReparam y := I.convexReparam (1 + e y)
    contDiff_handleReparam := I.contDiff_convexReparam.comp (contDiff_const.add he)
    deriv_handleReparam_pos := hk₁
    eqOn_surround := hψO
    eq_or_mem_criticalPoints_of_surround_nonpos := hcrit
    surround_chart_modelDisc_neg x hx hxs hφx :=
      hh0 ▸ hhmono (I.join_chart_modelDisc_neg x hx hxs hφx)
    join := I.join
    contMDiff_join := I.contMDiff_join
    surround_eq := rfl
    width := γ
    width_mem := hγ
    width_handle_subset_source := I.innerWidth_handle_subset_source
    image_width_handle_subset := I.image_innerWidth_handle_subset
    handle := I.handle
    contDiff_handle := I.contDiff_handle
    eqOn_join := I.eqOn_join
    fderiv_handle_modelDisc_modelDiscProj_nonpos := I.fderiv_handle_modelDisc_modelDiscProj_nonpos
    fderiv_handle_sub_modelDisc_modelDiscProj_pos := I.fderiv_handle_sub_modelDisc_modelDiscProj_pos
    outer := I.outer
    isOpen_outer := I.isOpen_outer
    outer_subset := I.outer_subset
    level := I.level
    handleLevel := I.handleLevel
    contMDiff_level := I.contMDiff_level
    contMDiff_handleLevel := I.contMDiff_handleLevel
    level_eventuallyEq := I.level_eventuallyEq
    handleLevel_eventuallyEq := hθ'φ
    exists_norm_fderiv_level_comp_chart_sub_le := I.exists_norm_fderiv_level_comp_chart_sub_le
    exists_norm_fderiv_handleLevel_comp_chart_sub_le :=
      I.exists_norm_fderiv_handleLevel_comp_chart_sub_le
    exists_join_eventuallyEq := I.exists_join_eventuallyEq }⟩

end SymplecticGeometry

end
