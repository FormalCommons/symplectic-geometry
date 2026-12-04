/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Implant

import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import SymplecticGeometry.Topology.MetricSpace.Ball
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# The J-convex surrounding read through the chart near the disc

Let `M` be a Hausdorff complex manifold, `φ : M → ℝ` smooth, strictly plurisubharmonic on
`{φ ≤ 0}` and with `0` as a regular value, and `ι : F → M` a smooth embedding with totally real
tangent images, attached J-orthogonally to `{φ ≤ 0}`. For every open `U` containing the disc
`ι '' closedBall 0 1`, this file gives a J-convex surrounding `ψ = h ∘ f` of the disc as
`SymplecticGeometry.IsJOrthogonallyAttached.exists_modelSurround_implant` builds it, together with
a description of `ψ` near the disc: there it is a reparametrization `k₁ ∘ Ψst ∘ Φ.symm` of the
model handle function `Ψst = modelHandle k m 1 64` read through the chart `Φ` along the disc.

The proof follows the assembly of Step 5 of the proof of Theorem 8.5 of Cieliebak–Eliashberg.
With `k = finrank ℝ F`, the totally real tangent space of the disc at `0` gives `k ≤ finrank ℂ E`
(Tau Ceti's `TauCeti.IsTotallyReal.finrank_span_complex`), so `finrank ℂ E = k + m`. The disc is
reparametrized by the linear isometry `L` from `ℝᵏ` onto `F` given by the standard orthonormal
basis, and `exists_modelSurround_implant` applies to `ι ∘ L`. On the image `Φ '' H γ` of a handle,
`f = (1 + Ψ) ∘ Φ.symm`, and `Ψ = e ∘ Ψst` close to the core where `s ≤ 4`; the core points of the
closed disc lie in the open part of the handle on which both hold, so `ψ = k₁ ∘ Ψst ∘ Φ.symm` there
with `k₁ y = h (1 + e y)`. A critical point of `ψ` in `{ψ ≤ 0}` is one of `f`; near it `f` is
either the second interpolation `θ'` or the model. The first has no critical points on `W₁` and
is the first interpolation `θ` off it, which has none on `W₀` and is `φ` off it; the only
critical point of the model in `{ψ ≤ 0}` is the centre of the disc.

## Main results

* `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm`: the
  J-convex surrounding `ψ`, equal near every point outside `U` to a convex reparametrization
  `h ∘ φ`, with `0` a regular value and the disc in `{ψ < 0}`, and equal on a neighbourhood `O`
  of the disc to `k₁ ∘ modelHandle k m 1 64 ∘ Φ.symm` for a chart `Φ` along the disc holomorphic
  to order `8` along the core, and with no critical points in `{ψ ≤ 0}` other than `ι 0` and
  critical points of `φ` near which `ψ = h ∘ φ`.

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
J-orthogonally to `{φ ≤ 0}`, and `U` an open set containing `ι '' closedBall 0 1`. Put
`k = finrank ℝ F`. Then `finrank ℂ E = k + m` for some `m`, and there are

* a smooth `h : ℝ → ℝ` with `h 0 = 0`, `h' > 0` and `h'' ≥ 0`, and a smooth `ψ : M → ℝ` equal to
  `h ∘ φ` near every point outside `U`, strictly plurisubharmonic at every point of `{ψ ≤ 0}`,
  with `0` as a regular value and `ι '' closedBall 0 1 ⊆ {ψ < 0}`;
* a linear isometry equivalence `L : ℝᵏ ≃ F`, a diffeomorphism `σ x = τ x • x` of `ℝᵏ`, for a
  smooth positive `τ` equal to `1` near `0`, that fixes `sphere 0 1` and keeps points in the
  open ball and out of it, and a chart `Φ : ℂᵏ × ℂᵐ → M`, holomorphic to order `8` along the
  core, with `range (modelDisc k m) ⊆ Φ.source` and `Φ ∘ modelDisc k m = ι ∘ L ∘ σ`;
* an open `O` with `ι '' closedBall 0 1 ⊆ O ⊆ Φ.target` and a smooth `k₁ : ℝ → ℝ` with `k₁' > 0`
  such that `ψ = k₁ ∘ modelHandle k m 1 64 ∘ Φ.symm` on `O`;
* every critical point `x` of `ψ` with `ψ x ≤ 0` is `ι 0`, or a critical point of `φ` near
  which `ψ = h ∘ φ`. -/
theorem IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm {φ : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφs : ∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hφ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) {ι : F → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (h : IsJOrthogonallyAttached E φ ι) {U : Set M} (hU : IsOpen U)
    (hιU : ι '' closedBall 0 1 ⊆ U) :
    ∃ m : ℕ, Module.finrank ℂ E = Module.finrank ℝ F + m ∧
    ∃ (hh : ℝ → ℝ) (ψ : M → ℝ), ContDiff ℝ ∞ hh ∧ hh 0 = 0 ∧ (∀ y, 0 < deriv hh y) ∧
      (∀ y, 0 ≤ iteratedDeriv 2 hh y) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ ∧
      (∀ x ∉ U, ψ =ᶠ[𝓝 x] hh ∘ φ) ∧
      (∀ x, ψ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) ψ 0 ∧ ι '' closedBall 0 1 ⊆ {x | ψ x < 0} ∧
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
      range (modelDisc _ m) ⊆ Φ.source ∧ (∀ x, Φ (modelDisc _ m x) = ι (L (σ x))) ∧
      IsHolomorphicToOrderAlongCore 8 Φ ∧
    ∃ O : Set M, IsOpen O ∧ ι '' closedBall 0 1 ⊆ O ∧ O ⊆ Φ.target ∧
    ∃ k₁ : ℝ → ℝ, ContDiff ℝ ∞ k₁ ∧ (∀ y, 0 < deriv k₁ y) ∧
      EqOn ψ (k₁ ∘ modelHandle _ m 1 64 ∘ Φ.symm) O ∧
    ∀ x ∈ criticalPoints 𝓘(ℝ, E) ψ, ψ x ≤ 0 →
      x = ι 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ ψ =ᶠ[𝓝 x] hh ∘ φ := by
  set k := Module.finrank ℝ F
  -- Step 1: the dimension count and the disc read from `ℝᵏ`.
  let L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ F).repr.symm
  have hk : k ≤ Module.finrank ℂ E := by
    have hR := hιR 0
    rw [toEndomorphism_ofComplexManifold] at hR
    have hR' : IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap) := by
      have hJ : ((Complex.I • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ := LinearMap.ext fun v ↦ by simp
      rw [← hJ]
      exact hR
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) :=
      hι.isImmersion.mfderiv_injective (by simp) 0
    calc k = Module.finrank ℝ
          (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap) :=
          (LinearMap.finrank_range_of_inj hinj).symm
      _ = _ := hR'.finrank_span_complex.symm
      _ ≤ Module.finrank ℂ E := Submodule.finrank_le _
  obtain ⟨m, hdim⟩ := Nat.exists_eq_add_of_le hk
  have hL : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ (ι ∘ L) :=
    isSmoothEmbedding_comp_diffeomorph_of_boundaryless L.toContinuousLinearEquiv.toDiffeomorph
      (by simp) hι
  have hLR (x : EuclideanSpace ℝ (Fin k)) :
      IsTotallyReal ((ofComplexManifold E M).toEndomorphism ((ι ∘ L) x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ L) x).toLinearMap) :=
    (hιR (L x)).range_mfderiv_comp (hι.contMDiff.mdifferentiableAt (by simp))
      (L.toContinuousLinearEquiv.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  have hLball : (ι ∘ L) '' closedBall 0 1 = ι '' closedBall 0 1 := by
    rw [image_comp, L.image_closedBall, map_zero]
  -- Step 2: the model handle joined to the normal form.
  obtain ⟨τ, σ, Φ, hτ, hτpos, hτ0, hστ, hσball, hσs, -, hsrc, hval, hΦ, V₀, W₀, -, -, -, -, hW₀U,
      θ, -, -, hθφ, -, -, hθc, V₁, W₁, -, -, -, -, -, θ', -, -, hθ'θ, -, -, hθ'c, γ, hγ, γ', hγ',
      hHsrc, hHU, Ψ, g, -, -, -, hΨcrit, ⟨e, he, he', t₀, ht₀, hΨe⟩, f, hf, hfφ, hfΨ, hfcases,
      hf0, hfdisc, hh, -, hh0, hh', hh'', hhs, hhf⟩ :=
    h.comp_linearIsometry L.toLinearIsometry |>.exists_modelSurround_implant hφ hφs hφ0 hL hLR
      hdim hU (hLball ▸ hιU)
  replace hfdisc : ι '' closedBall 0 1 ⊆ {x | f x < 0} := hLball ▸ hfdisc
  have hhmono : StrictMono hh := strictMono_of_deriv_pos hh'
  -- Step 3: the checks.
  refine ⟨m, hdim, hh, hh ∘ f, hhs, hh0, hh', hh'', hhs.comp_contMDiff hf, fun x hx ↦ ?_,
    fun x hx ↦ hhf x ?_, ?_, fun x hx ↦ ?_, L, τ, σ, Φ, hτ, hτpos, hτ0, hστ, hσball, hσs, hsrc,
    hval, hΦ, ?_⟩
  · refine (hfφ x fun hx' ↦ hx ?_).fun_comp hh
    rcases hx' with hx' | hx'
    · exact (hW₀U hx').1
    · exact hHU hx'
  · rwa [Function.comp_apply, ← hh0, hhmono.le_iff_le] at hx
  · simpa [hh0] using
      IsRegularValue.scalar_comp (hf.mdifferentiable (by simp)) hhmono.injective
        (fun x ↦ (hh' _).ne') hf0
  · exact hh0 ▸ hhmono (hfdisc hx)
  -- The neighbourhood `O` of the disc, the image of the open part of the handle `H γ` where
  -- `t < t₀`, and the reparametrization `k₁`.
  set O' : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
    {p | (shape p).2 < min (γ ^ 2) t₀ ∧ (shape p).1 < (1 + γ) ^ 2}
  have hO' : IsOpen O' :=
    (isOpen_lt (continuous_snd.comp continuous_shape) continuous_const).inter
      (isOpen_lt (continuous_fst.comp continuous_shape) continuous_const)
  have hO'H : O' ⊆ {p | (shape p).2 ≤ γ ^ 2 ∧ (shape p).1 ≤ (1 + γ) ^ 2} :=
    fun p hp ↦ ⟨(hp.1.trans_le (min_le_left _ _)).le, hp.2.le⟩
  have hO'src : O' ⊆ Φ.source := fun p hp ↦ hHsrc
    ⟨(hO'H hp).1.trans (by nlinarith [hγ.1, hγ'.1]), (hO'H hp).2.trans (by nlinarith [hγ.1, hγ'.1])⟩
  have hσcb : σ '' closedBall 0 1 = closedBall 0 1 :=
    σ.toEquiv.image_closedBall_eq_of_eqOn_sphere (by simpa using hσball)
      fun x hx ↦ hσs x (by simpa using hx)
  refine ⟨Φ '' O', Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO' hO'src, ?_,
    image_subset_iff.2 fun p hp ↦ Φ.map_source (hO'src hp), fun y ↦ hh (1 + e y),
    hhs.comp (contDiff_const.add he), fun y ↦ ?_, ?_, fun x hxc hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ : L.symm x ∈ σ '' closedBall 0 1 := by
      rw [hσcb]
      simpa using hx
    refine ⟨modelDisc _ m z, ?_, by rw [hval, hzx]; simp⟩
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    simp only [O', mem_ofPred_eq, shape_modelDisc]
    exact ⟨lt_min (pow_pos hγ.1 2) ht₀, by nlinarith [norm_nonneg z, hγ.1]⟩
  · have hd := (hhs.differentiable (by simp) (1 + e y)).hasDerivAt.comp y
      ((he.differentiable (by simp) y).hasDerivAt.const_add 1)
    simp only [Function.comp_def] at hd
    rw [hd.deriv]
    exact mul_pos (hh' _) (he' y)
  · rintro _ ⟨p, hp, rfl⟩
    have hpt : (shape p).2 < min (γ ^ 2) t₀ := hp.1
    have hps : (shape p).1 < (1 + γ) ^ 2 := hp.2
    have hl : Φ.symm (Φ p) = p := Φ.left_inv (hO'src hp)
    have hfp : f (Φ p) = 1 + Ψ p := by rw [hfΨ ⟨p, hO'H hp, rfl⟩, Function.comp_apply, hl]
    simp only [Function.comp_apply]
    rw [hfp, hl, hΨe p (by nlinarith [hγ.1, hγ.2]) (hpt.trans_le (min_le_right _ _))]
  · -- The critical points in `{ψ ≤ 0}`: near such a point `f` is `θ'` or the model.
    have hfx : f x ≤ 0 := by rwa [Function.comp_apply, ← hh0, hhmono.le_iff_le] at hx
    rw [mem_criticalPoints_scalar_comp_iff (hf.mdifferentiable (by simp) x) (hh' _).ne'] at hxc
    rcases hfcases x hfx with hθ'x | ⟨⟨p, hp, rfl⟩, hΨx⟩
    · -- `θ'` and `θ` have no critical points on `W₁` and `W₀`, and `θ = φ` off `W₀`.
      rw [hθ'x.mem_criticalPoints_iff] at hxc
      have hxW₁ : x ∉ W₁ := fun hxW ↦ hθ'c x hxW (mem_criticalPoints.1 hxc)
      rw [(hθ'θ x hxW₁).mem_criticalPoints_iff] at hxc
      have hxW₀ : x ∉ W₀ := fun hxW ↦ hθc x hxW (mem_criticalPoints.1 hxc)
      exact .inr ⟨(hθφ x hxW₀).mem_criticalPoints_iff.1 hxc,
        ((hθ'x.trans (hθ'θ x hxW₁)).trans (hθφ x hxW₀)).fun_comp hh⟩
    · -- On the handle, the only critical point of `Ψ` in `{Ψ ≤ -1}` is `0`.
      left
      have hpsrc : p ∈ Φ.source :=
        hHsrc ⟨hp.1.trans (by nlinarith [hγ.1, hγ'.1]), hp.2.trans (by nlinarith [hγ.1, hγ'.1])⟩
      have hl : Φ.symm (Φ p) = p := Φ.left_inv hpsrc
      have hΨp : Ψ p ≤ -1 := by
        have := hΨx.eq_of_nhds ▸ hfx
        simp only [Function.comp_apply, hl] at this
        linarith
      rw [hΨx.mem_criticalPoints_iff,
        (Φ.symm.isLocalDiffeomorphAt _ _ _ (Φ.map_source hpsrc)).mem_criticalPoints_comp_iff
          (by simp), hl, mem_criticalPoints_iff_fderiv_eq_zero,
        fderiv_const_add] at hxc
      obtain rfl := hΨcrit p hp.1 hp.2 hΨp hxc
      simpa [hστ] using hval 0

end SymplecticGeometry

end
