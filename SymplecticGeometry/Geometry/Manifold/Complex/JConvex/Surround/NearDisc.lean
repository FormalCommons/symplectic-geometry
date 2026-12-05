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

/-- **The J-convex surrounding read through the chart near the disc.** Let `φ : M → ℝ` be smooth
on a Hausdorff complex manifold, strictly plurisubharmonic on `{φ ≤ 0}`, with `0` as a regular
value, and let `ι : F → M` be a smooth embedding with totally real tangent images, attached
J-orthogonally to `{φ ≤ 0}`. Let `C` be a complex complement of the complex span of the tangent
image of `ι` at `0`, and `0 < η`. Put `k = finrank ℝ F` and
write `(s, t) = shape p`, `H γ = {p | t ≤ γ ^ 2 ∧ s ≤ (1 + γ) ^ 2}` and
`Ψst = modelHandle k m 1 64`.
Then `finrank ℂ E = k + m` for some `m`, and there are

* a linear isometry equivalence `L : ℝᵏ ≃ F`, a diffeomorphism `σ x = τ x • x` of `ℝᵏ`, for a
  smooth positive `τ` equal to `1` near `0`, that fixes `sphere 0 1` and keeps points in the
  open ball and out of it, and a chart `Φ : ℂᵏ × ℂᵐ → M`, holomorphic to order `8` along the
  core, with `Φ ∘ modelDisc k m = ι ∘ L ∘ σ`, whose differential at `0` maps `0 × ℂᵐ` into `C`,
  and such that `φ ∘ Φ` and `modelLevel k m` have the same derivative at every point
  `modelDisc k m x` with `‖x‖ = 1`;

and then, for every open `U` containing `ι '' closedBall 0 1` and every open `U₁` containing
`ι '' sphere 0 1`,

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
    ∃ m : ℕ, Module.finrank ℂ E = Module.finrank ℝ F + m ∧
    ∃ (L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃ₗᵢ[ℝ] F)
      (τ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) → ℝ)
      (σ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ
        (Fin (Module.finrank ℝ F))), 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))
      (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) ×
        EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E)
        (EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) × EuclideanSpace ℂ (Fin m)) M ∞),
      ContDiff ℝ ∞ τ ∧ (∀ x, 0 < τ x) ∧ τ =ᶠ[𝓝 0] 1 ∧ (∀ x, σ x = τ x • x) ∧
      (∀ x, ‖σ x‖ < 1 ↔ ‖x‖ < 1) ∧ (∀ x, ‖x‖ = 1 → σ x = x) ∧
      (∀ x, Φ (modelDisc _ m x) = ι (L (σ x))) ∧
      IsHolomorphicToOrderAlongCore 8 Φ ∧
      (∀ w, mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) × EuclideanSpace ℂ (Fin m))
        𝓘(ℝ, E) Φ 0 (0, w) ∈ C) ∧
      (∀ x, ‖x‖ = 1 → fderiv ℝ (φ ∘ Φ) (modelDisc _ m x) =
        fderiv ℝ (modelLevel _ m) (modelDisc _ m x)) ∧
    ∀ U : Set M, IsOpen U → ι '' closedBall 0 1 ⊆ U →
    ∀ U₁ : Set M, IsOpen U₁ → ι '' sphere 0 1 ⊆ U₁ →
    ∃ (hh : ℝ → ℝ) (ψ : M → ℝ), ContDiff ℝ ∞ hh ∧ hh 0 = 0 ∧ (∀ y, 0 < deriv hh y) ∧
      (∀ y, 0 ≤ iteratedDeriv 2 hh y) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ ∧
      (∀ x ∉ U, ψ =ᶠ[𝓝 x] hh ∘ φ) ∧
      (∀ x, ψ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) ψ 0 ∧ ι '' closedBall 0 1 ⊆ {x | ψ x < 0} ∧
    ∃ O : Set M, IsOpen O ∧ ι '' closedBall 0 1 ⊆ O ∧ O ⊆ Φ.target ∧
    ∃ k₁ : ℝ → ℝ, ContDiff ℝ ∞ k₁ ∧ (∀ y, 0 < deriv k₁ y) ∧
      EqOn ψ (k₁ ∘ modelHandle _ m 1 64 ∘ Φ.symm) O ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) ψ, ψ x ≤ 0 →
        x = ι 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ ψ =ᶠ[𝓝 x] hh ∘ φ) ∧
      (∀ x, 1 < ‖x‖ → modelDisc _ m x ∈ Φ.source → φ (Φ (modelDisc _ m x)) < 0 →
        ψ (Φ (modelDisc _ m x)) < 0) ∧
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ ψ = hh ∘ f ∧
    ∃ γ ∈ Ioo (0 : ℝ) 1,
      {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ Φ.source ∧
      Φ '' {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ⊆ U ∧
    ∃ Ψ : EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) × EuclideanSpace ℂ (Fin m) → ℝ,
      ContDiff ℝ ∞ Ψ ∧
      EqOn f ((fun p ↦ 1 + Ψ p) ∘ Φ.symm)
        (Φ '' {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2}) ∧
      (∀ p, fderiv ℝ Ψ p (modelDisc _ m (modelDiscProj _ m p)) ≤ 0) ∧
      (∀ p, (shape p).1 ≤ 1 → 0 < (shape p).2 →
        0 < fderiv ℝ Ψ p (p - modelDisc _ m (modelDiscProj _ m p))) ∧
    ∃ W₀ : Set M, IsOpen W₀ ∧ W₀ ⊆ U ∩ U₁ ∩ Φ.target ∧
    ∃ θ θ' : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ' ∧
      (∀ x ∉ W₀, θ =ᶠ[𝓝 x] φ) ∧ (∀ x ∉ W₀, θ' =ᶠ[𝓝 x] φ) ∧
      (∀ p ∈ Φ.source, ∃ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (θ ∘ Φ) p - ((1 - t) • fderiv ℝ (φ ∘ Φ) p +
          t • fderiv ℝ (modelLevel _ m) p)‖ ≤ η * ‖fderiv ℝ (φ ∘ Φ) p‖) ∧
      (∀ p ∈ Φ.source, ∃ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (θ' ∘ Φ) p - ((1 - t) • fderiv ℝ (θ ∘ Φ) p +
          t • fderiv ℝ (modelHandle _ m 1 64) p)‖ ≤ η * ‖fderiv ℝ (θ ∘ Φ) p‖) ∧
    ∃ c > 0, ∀ x, f x < c → f =ᶠ[𝓝 x] θ' ∨
      x ∈ Φ '' {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} ∧
        f =ᶠ[𝓝 x] (fun p ↦ 1 + Ψ p) ∘ Φ.symm := by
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
  refine ⟨m, hdim, L, D.radialFactor, D.reparam, D.chart, D.contDiff_radialFactor,
    D.radialFactor_pos, D.radialFactor_eventuallyEq_one, D.reparam_apply,
    D.norm_reparam_lt_one_iff, D.reparam_eq_self, D.chart_modelDisc,
    D.isHolomorphicToOrderAlongCore_chart, D.mfderiv_chart_zero_zero_prod_mem,
    D.fderiv_comp_chart_modelDisc, fun U hU hιU U₁ hU₁ hιU₁ ↦ ?_⟩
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
  refine ⟨I.convexReparam, I.convexReparam ∘ I.join, I.contDiff_convexReparam, hh0,
    I.deriv_convexReparam_pos, I.iteratedDeriv_two_convexReparam_nonneg,
    I.contDiff_convexReparam.comp_contMDiff I.contMDiff_join, fun x hx ↦ ?_,
    fun x hx ↦ I.isManifoldStrictlyPlurisubharmonicAt_convexReparam_comp_join x ?_, ?_,
    fun x hx ↦ ?_, ?_⟩
  · refine (I.join_eventuallyEq x fun hx' ↦ hx ?_).fun_comp I.convexReparam
    rcases hx' with hx' | hx'
    · exact (I.outer_subset hx').1.1
    · exact I.image_outerWidth_handle_subset hx'
  · rwa [Function.comp_apply, ← hh0, hhmono.le_iff_le] at hx
  · simpa [hh0] using
      IsRegularValue.scalar_comp (I.contMDiff_join.mdifferentiable (by simp)) hhmono.injective
        (fun x ↦ (I.deriv_convexReparam_pos _).ne') I.isRegularValue_join
  · exact hh0 ▸ hhmono (hfdisc hx)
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
  refine ⟨D.chart '' O', D.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO' hO'src,
    ?_, image_subset_iff.2 fun p hp ↦ D.chart.map_source (hO'src hp),
    fun y ↦ I.convexReparam (1 + e y), I.contDiff_convexReparam.comp (contDiff_const.add he),
    fun y ↦ ?_, ?_, fun x hxc hx ↦ ?_,
    fun x hx hxs hφx ↦ hh0 ▸ hhmono (I.join_chart_modelDisc_neg x hx hxs hφx),
    I.join, I.contMDiff_join, rfl, γ, hγ, I.innerWidth_handle_subset_source,
    I.image_innerWidth_handle_subset, I.handle, I.contDiff_handle, I.eqOn_join,
    I.fderiv_handle_modelDisc_modelDiscProj_nonpos, I.fderiv_handle_sub_modelDisc_modelDiscProj_pos,
    I.outer, I.isOpen_outer, I.outer_subset, I.level, I.handleLevel, I.contMDiff_level,
    I.contMDiff_handleLevel, I.level_eventuallyEq, fun x hx ↦ ?_,
    I.exists_norm_fderiv_level_comp_chart_sub_le,
    I.exists_norm_fderiv_handleLevel_comp_chart_sub_le, I.exists_join_eventuallyEq⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ : L.symm x ∈ D.reparam '' closedBall 0 1 := by
      rw [hσcb]
      simpa using hx
    refine ⟨modelDisc _ m z, ?_, by rw [D.chart_modelDisc, hzx]; simp⟩
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    simp only [O', mem_ofPred_eq, shape_modelDisc]
    exact ⟨lt_min (pow_pos hγ.1 2) ht₀, by nlinarith [norm_nonneg z, hγ.1]⟩
  · have hd := (I.contDiff_convexReparam.differentiable (by simp) (1 + e y)).hasDerivAt.comp y
      ((he.differentiable (by simp) y).hasDerivAt.const_add 1)
    simp only [Function.comp_def] at hd
    rw [hd.deriv]
    exact mul_pos (I.deriv_convexReparam_pos _) (he' y)
  · rintro _ ⟨p, hp, rfl⟩
    have hpt : (shape p).2 < min (γ ^ 2) t₀ := hp.1
    have hps : (shape p).1 < (1 + γ) ^ 2 := hp.2
    have hl : D.chart.symm (D.chart p) = p := D.chart.left_inv (hO'src hp)
    have hfp : I.join (D.chart p) = 1 + I.handle p := by
      rw [I.eqOn_join ⟨p, hO'H hp, rfl⟩, Function.comp_apply, hl]
    simp only [Function.comp_apply]
    rw [hfp, hl, hΨe p (by nlinarith [hγ.1, hγ.2]) (hpt.trans_le (min_le_right _ _))]
  · -- The critical points in `{ψ ≤ 0}` are those of `f` in `{f ≤ 0}`.
    have hfx : I.join x ≤ 0 := by rwa [Function.comp_apply, ← hh0, hhmono.le_iff_le] at hx
    rw [mem_criticalPoints_scalar_comp_iff (I.contMDiff_join.mdifferentiable (by simp) x)
      (I.deriv_convexReparam_pos _).ne'] at hxc
    rcases I.eq_or_mem_criticalPoints_of_join_nonpos x hxc hfx with rfl | ⟨hxφ, hfφ'⟩
    · simp [D.reparam_apply]
    · exact .inr ⟨hxφ, hfφ'.fun_comp I.convexReparam⟩
  · -- `W₁ ⊆ V₀ ⊆ W₀`, so off `W₀` the function `θ'` is `θ`, which is `φ` there.
    exact (I.handleLevel_eventuallyEq x fun hx₁ ↦
      hx (I.inner_subset_outer (I.handleOuter_subset hx₁).1)).trans (I.level_eventuallyEq x hx)

end SymplecticGeometry

end
