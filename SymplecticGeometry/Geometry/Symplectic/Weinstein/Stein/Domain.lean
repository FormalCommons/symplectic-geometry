/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Completion
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Global
import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.FiniteType
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Level
import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# A Weinstein domain in a Stein manifold

Let `(W, σ, Y, f)` be a compact Weinstein domain with top level `c`, modelled on the half-space
`𝓡∂ (n + 1)`, and `E` a finite-dimensional complex vector space of real dimension `n + 1`. This file
puts `W` inside a complex manifold `N` modelled on `E`, carrying a Stein function `φ`, so that the
form `ω_φ = d(-dφ ∘ i)` of `φ` restricts to `σ` on `W`, the embedding sends `Y` to the Liouville
field of `φ` near the boundary of `W`, and every critical point of `φ` is the image of an interior
point of `W`. This is the first half of Giroux's Corollary 18 [Giroux2017]. The second half makes
`∂W` a regular level: after a diffeomorphism of `N`, `W` becomes the sublevel `{ψ ≤ 0}` of a
smooth function `ψ`, strictly plurisubharmonic there, with `∂W` the regular level `{ψ = 0}` and
with the form of `ψ` restricting to `σ`.

## Main results

* `SymplecticGeometry.IsWeinsteinDomain.exists_isSteinFunction_preimage_Iic_eq_range`: the
  embedding of a compact Weinstein domain in a Stein manifold, with its form, together with a
  function `ρ` whose sublevel `{ρ ≤ 0}` is the image of `W`, whose zero level is the image of `∂W`
  and is crossed upwards by the Liouville field of `φ`, and which is negative at the critical
  points of `φ`.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isSteinFunction_mpullback_eq`: the embedding of a
  compact Weinstein domain in a Stein manifold, with its form.
* `SymplecticGeometry.IsWeinsteinDomain.exists_isManifoldStrictlyPlurisubharmonicAt_mpullback_eq`:
  the boundary of a compact Weinstein domain as a regular level of a function that is strictly
  plurisubharmonic on its sublevel, with its form and finitely many critical points.

## Implementation notes

The completion `Ŵ` of `W` carries a Weinstein structure `(ω̂, Ŷ, F)`
(`SymplecticGeometry.IsWeinsteinDomain.exists_completion_function` and
`SymplecticGeometry.IsWeinsteinDomain.isWeinsteinStructure_completion`), with `F = c` on `∂W`
and `F > c` on the rest of the end. `Ŵ` is modelled on `EuclideanSpace ℝ (Fin (n + 1))`; a real
linear equivalence of that space with `E` re-models it on `E` (`SymplecticGeometry.Remodel`), and
the Weinstein structure moves there along `(remodelDiffeomorph Φ Ŵ).symm`
(`SymplecticGeometry.IsWeinsteinStructure.pullback`). All critical points of `F` lie below `c`, so
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_top_of_criticalPoints_subset`
gives a Stein structure on all of the re-modelled completion with the same form, whose field is
`Ŷ` above a level `c₁ < c`, and whose critical points lie below `c₁`. Its function is a Stein
function on the complex manifold `N` of the integrable structure
(`SymplecticGeometry.IsSteinStructureOn.exists_isSteinFunction_of_top`), and `W` maps to `N` by
the inclusion in `Ŵ` followed by the two diffeomorphisms. The form restricts to `σ` by
`SymplecticGeometry.IsStrongFilling.mpullback_toCompletion_completionForm`, the field is `Y` where
`F > c₁` by `SymplecticGeometry.IsStrongFilling.mfderiv_toCompletion_apply`, and a point below
the level `c` of `Ŵ` is the image of an interior point of `W`.

The function `ρ` is `F - c` read in `N`. Since `F` increases strictly along the lines of the end
(`SymplecticGeometry.IsGradientLike.strictMonoOn_comp`), `F < c` at the interior points of `W`,
so `{F ≤ c}` is `W` and `{F = c}` is `∂W`. For the regular level,
`SymplecticGeometry.IsSteinFunction.exists_diffeomorph_image_eq_mpullback_eq`
(`Weinstein/Stein/Level.lean`) moves `{ρ ≤ 0}` onto the sublevel `{ψ ≤ 0}` of a new function `ψ`
by a diffeomorphism `Θ` with `Θ^* ω_ψ = ω_φ` on `{ρ ≤ 0}`; the critical points of `ψ` there are
among those of `φ`, which lie in the compact image of `W` and are finitely many there, since `φ`
is generalized Morse.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Corollary 18
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Function Module TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

universe u

variable {n : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
  {f : W → ℝ} {c : ℝ}

namespace IsWeinsteinDomain

/-- A function on the completion as in `exists_completion_function`, for which the field of the
completion is gradient-like and which is `c` on `∂W`, is less than `c` at the interior points of
`W`: off the collar it is `f`, and on the collar it increases strictly along the lines of the end
up to the value `c` on `∂W`. -/
private theorem lt_of_mem_interior_of_completion (hW : IsWeinsteinDomain σW Y f c) {δ : ℝ}
    (hδ : 2 * δ < hW.isStrongFilling.collarWidth) {F : hW.isStrongFilling.Completion → ℝ}
    (hF : IsWeinsteinStructure hW.isStrongFilling.completionForm
      hW.isStrongFilling.completionField F)
    (hFf : ∀ p ∉ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ),
      F (hW.isStrongFilling.toCompletion p) = f p)
    (hFc : ∀ x, F (hW.isStrongFilling.completionEnd (0, x)) = c)
    (hFpos : ∀ z ∈ hW.isStrongFilling.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ),
      0 < mvfderiv (𝓡 (n + 1)) F z (hW.isStrongFilling.completionField z))
    {p : W} (hp : p ∈ (𝓡∂ (n + 1)).interior W) :
    F (hW.isStrongFilling.toCompletion p) < c := by
  by_cases hpc : p ∈ hW.isStrongFilling.collarFlow '' (Ioc (-δ) 0 ×ˢ univ)
  · obtain ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩ := hpc
    dsimp only at hs
    have hs0 : s < 0 := by
      refine hs.2.lt_of_ne fun hs0 ↦ ?_
      rw [← (𝓡∂ (n + 1)).compl_boundary] at hp
      exact hp (by rw [hs0, hW.isStrongFilling.collarFlow_zero]; exact x.property)
    -- Along the line of the end through `x`, `F` is strictly increasing on `(-2δ, ∞)`.
    have hmono : StrictMonoOn (F ∘ fun s ↦ hW.isStrongFilling.completionEnd (s, x))
        (Ioi (-(2 * δ))) :=
      hF.isGradientLike.strictMonoOn_comp (convex_Ioi _)
        ((hW.isStrongFilling.isMIntegralCurveOn_completionEnd x).mono
          (Ioi_subset_Ioi (by linarith)))
        fun t ht hcrit ↦ by
          have := hFpos _ ⟨(t, x), ⟨ht, trivial⟩, rfl⟩
          rw [mem_criticalPoints.1 hcrit] at this
          exact lt_irrefl _ this
    rw [← hW.isStrongFilling.completionEnd_eq_toCompletion ⟨by linarith [hs.1], hs.2⟩]
    exact (hmono (show -(2 * δ) < s by linarith [hs.1]) (show -(2 * δ) < 0 by linarith [hs.1])
      hs0).trans_eq (hFc x)
  · rw [hFf p hpc]
    exact hW.lt_of_mem_interior p hp

/-- **A Weinstein domain in a Stein manifold, as a sublevel.** The embedding of
`SymplecticGeometry.IsWeinsteinDomain.exists_isSteinFunction_mpullback_eq`, into a Hausdorff
manifold `N`, together with a smooth function `ρ` on `N` with `{ρ ≤ 0}` the image of `ι` and
`{ρ = 0}` the image of the boundary of `W`, such that the Liouville field `X_φ` of `φ` increases
`ρ` along `{ρ = 0}` and every critical point of `φ` lies in `{ρ < 0}`. -/
theorem exists_isSteinFunction_preimage_Iic_eq_range
    (hW : IsWeinsteinDomain σW Y f c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hE : finrank ℝ E = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (_ : T2Space N) (ι : W → N)
      (hι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ ι) (φ ρ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
      Injective ι ∧ IsSteinFunction E φ ∧
      IsWeinsteinStructure
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))
        (dCLiouvilleField φ) φ ∧
      SmoothForm.mpullback ι hι
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) = σW ∧
      (∀ᶠ p in 𝓝ˢ ((𝓡∂ (n + 1)).boundary W),
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) ι p (Y p) = dCLiouvilleField φ (ι p)) ∧
      criticalPoints 𝓘(ℝ, E) φ ⊆ ι '' (𝓡∂ (n + 1)).interior W ∧
      ρ ⁻¹' Iic 0 = range ι ∧ ρ ⁻¹' {0} = ι '' (𝓡∂ (n + 1)).boundary W ∧
      (∀ p, ρ p = 0 → 0 < mvfderiv 𝓘(ℝ, E) ρ p (dCLiouvilleField φ p)) ∧
      criticalPoints 𝓘(ℝ, E) φ ⊆ ρ ⁻¹' Iio 0 := by
  set h := hW.isStrongFilling
  obtain ⟨ε, hε, δ, hδ0, hδ, F, hFs, hFf, hFend, hFpos, hFp, hFbdd⟩ := hW.exists_completion_function
  have hF := hW.isWeinsteinStructure_completion hδ0 hδ hFs hFf hFpos hFp hFbdd
  -- `F` is `c` on the boundary of `W`.
  have hFc (x : (𝓡∂ (n + 1)).boundary W) : F (h.completionEnd (0, x)) = c := by
    rw [hFend 0 le_rfl x, Real.exp_zero, sub_self, mul_zero, add_zero]
  have hFb (x : (𝓡∂ (n + 1)).boundary W) : F (h.toCompletion x) = c := by
    rw [← h.completionEnd_zero, hFc]
  have hint (p : W) (hp : p ∈ (𝓡∂ (n + 1)).interior W) : F (h.toCompletion p) < c :=
    hW.lt_of_mem_interior_of_completion hδ hF hFf hFc hFpos hp
  have hle (z : h.Completion) : F z ≤ c ↔ z ∈ range h.toCompletion := by
    refine ⟨fun hz ↦ ?_, ?_⟩
    · rcases (h.range_toCompletion_union ▸ mem_univ z :
          z ∈ range h.toCompletion ∪ h.completionEnd '' (Ioi 0 ×ˢ univ)) with hz' | ⟨q, hq, rfl⟩
      · exact hz'
      · refine absurd hz (not_le.2 ?_)
        rw [hFend q.1 hq.1.le q.2]
        exact lt_add_of_pos_right c (mul_pos hε (sub_pos.2 (Real.one_lt_exp_iff.2 hq.1)))
    · rintro ⟨p, rfl⟩
      by_cases hb : p ∈ (𝓡∂ (n + 1)).boundary W
      · exact (hFb ⟨p, hb⟩).le
      · exact (hint p (by rw [← (𝓡∂ (n + 1)).compl_boundary]; exact hb)).le
  have heq (z : h.Completion) :
      F z = c ↔ z ∈ h.toCompletion '' (𝓡∂ (n + 1)).boundary W := by
    refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := (hle z).1 hz.le
      refine ⟨p, by_contra fun hb ↦ ?_, rfl⟩
      exact (hint p (by rw [← (𝓡∂ (n + 1)).compl_boundary]; exact hb)).ne hz
    · rintro ⟨p, hp, rfl⟩
      exact hFb ⟨p, hp⟩
  -- A point of `Ŵ` where `F < c` is the image of an interior point of `W`.
  have hlt {z : h.Completion} (hz : F z < c) :
      ∃ p ∈ (𝓡∂ (n + 1)).interior W, h.toCompletion p = z := by
    obtain ⟨p, rfl⟩ := (hle z).1 hz.le
    refine ⟨p, ?_, rfl⟩
    rw [← (𝓡∂ (n + 1)).compl_boundary]
    exact fun hb ↦ (hFb ⟨p, hb⟩).not_lt hz
  -- The critical points of `F` lie below `c`.
  have hcritF : criticalPoints (𝓡 (n + 1)) F ⊆ F ⁻¹' Iio c := by
    intro z hz
    by_cases hzE : z ∈ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ)
    · have := hFpos z hzE
      rw [mem_criticalPoints.1 hz] at this
      exact absurd this (lt_irrefl _)
    obtain ⟨p, hp, rfl⟩ := h.exists_mem_interior_toCompletion_eq (by positivity) hzE
    exact hint p hp
  -- Re-model the completion on `E`.
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  let Ψ := (remodelDiffeomorph L.toDiffeomorph h.Completion).symm
  have hR := hF.pullback Ψ
  have hcrit : criticalPoints 𝓘(ℝ, E) (F ∘ Ψ) ⊆ (F ∘ Ψ) ⁻¹' Iio c := by
    rw [Ψ.isLocalDiffeomorph.criticalPoints_comp (by simp)]
    exact fun z hz ↦ hcritF hz
  obtain ⟨J, X', φ, c₁, hS, hWX, hc₁, hX', hφcrit, -⟩ :=
    hR.exists_isSteinStructureOn_top_of_criticalPoints_subset hcrit
  obtain ⟨N, _, _, _, e, φN, hφN, hSt, hω, hXN, hWN⟩ := hS.exists_isSteinFunction_of_top hWX
  have hι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (e.symm ∘ Ψ.symm ∘ h.toCompletion) :=
    e.symm.contMDiff.comp (Ψ.symm.contMDiff.comp h.contMDiff_toCompletion)
  -- The function `ρ = F - c`, read in `N`.
  have hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun y : N ↦ F (Ψ (e y)) - c :=
    (hFs.comp (Ψ.contMDiff.comp e.contMDiff)).sub contMDiff_const
  let ρ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯ := ⟨fun y ↦ F (Ψ (e y)) - c, hρ⟩
  have hρc : ⇑ρ = fun y ↦ ((F ∘ Ψ) ∘ e) y - c := ContMDiffMap.coeFn_mk _ hρ
  have hρy (y : N) : ρ y = F (Ψ (e y)) - c := by simp only [hρc, comp_apply]
  have hι_eq {y : N} {p : W} : e.symm (Ψ.symm (h.toCompletion p)) = y ↔
      h.toCompletion p = Ψ (e y) := by
    exact ⟨fun hy ↦ by rw [← hy]; simp, fun hy ↦ by rw [hy]; simp⟩
  refine ⟨N, _, _, ‹_›, e.toHomeomorph.isEmbedding.t2Space, e.symm ∘ Ψ.symm ∘ h.toCompletion, hι,
    φN, ρ,
    e.symm.injective.comp (Ψ.symm.injective.comp h.injective_toCompletion), hSt, hWN, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- The form.
    rw [← hω, ← SmoothForm.mpullback_mpullback _ _
        (Ψ.symm.contMDiff.comp h.contMDiff_toCompletion) e.symm.contMDiff,
      SmoothForm.mpullback_symm_mpullback, ← SmoothForm.mpullback_mpullback _ _
        h.contMDiff_toCompletion Ψ.symm.contMDiff, SmoothForm.mpullback_symm_mpullback,
      h.mpullback_toCompletion_completionForm]
  · -- The field, where `F > c₁`, which holds near the boundary, where `F = c`.
    have hU : IsOpen {p : W | c₁ < F (h.toCompletion p)} :=
      isOpen_lt continuous_const (hFs.continuous.comp h.contMDiff_toCompletion.continuous)
    refine Filter.eventually_of_mem (hU.mem_nhdsSet.2 fun x hx ↦ ?_) fun p hp ↦ ?_
    · rw [mem_ofPred_eq, hFb ⟨x, hx⟩]
      exact hc₁
    -- The inclusion of `W` in the re-modelled completion sends `Y` to the pulled-back field.
    have hA : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Ψ.symm ∘ h.toCompletion) p (Y p) =
        VectorField.mpullback 𝓘(ℝ, E) (𝓡 (n + 1)) Ψ h.completionField
          (Ψ.symm (h.toCompletion p)) := by
      rw [mfderiv_comp_apply p (Ψ.symm.mdifferentiable (by simp) _)
          (h.contMDiff_toCompletion.mdifferentiable (by simp) p), h.mfderiv_toCompletion_apply]
      exact Ψ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp)
        (Ψ.mfderiv_apply_mpullback (by simp) _) _
    have hc : c₁ ≤ (F ∘ Ψ) (Ψ.symm (h.toCompletion p)) := by
      rw [comp_apply, Ψ.apply_symm_apply]
      exact hp.le
    rw [← hXN, mfderiv_comp_apply p (e.symm.mdifferentiable (by simp) _)
        ((Ψ.symm.contMDiff.comp h.contMDiff_toCompletion).mdifferentiable (by simp) p),
      hA, comp_apply, ← hX' _ hc]
    exact e.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp)
      (e.mfderiv_apply_mpullback (by simp) _) _
  · -- The critical points.
    intro y hy
    rw [hφN, e.isLocalDiffeomorph.criticalPoints_comp (by simp)] at hy
    have hy' := hφcrit hy
    obtain ⟨p, hp, hpz⟩ := hlt (z := Ψ (e y)) (lt_trans hy' hc₁)
    refine ⟨p, hp, ?_⟩
    simp only [comp_apply, hpz, Diffeomorph.symm_apply_apply]
  · -- `{ρ ≤ 0}` is the image of `W`.
    ext y
    simp only [mem_preimage, mem_Iic, hρy, sub_nonpos, hle, mem_range, comp_apply, hι_eq]
  · -- `{ρ = 0}` is the image of the boundary.
    ext y
    simp only [mem_preimage, mem_singleton_iff, hρy, sub_eq_zero, heq, mem_image, comp_apply,
      hι_eq]
  · -- `X_φ` increases `ρ` along `{ρ = 0}`, as `Ŷ` increases `F` along the boundary.
    intro y hy
    rw [hρy, sub_eq_zero] at hy
    obtain ⟨x, hx, hxy⟩ := (heq _).1 hy
    have hc : c₁ ≤ (F ∘ Ψ) (e y) := by
      rw [comp_apply, hy]
      exact hc₁.le
    have hmem : Ψ (e y) ∈ h.completionEnd '' (Ioi (-(2 * δ)) ×ˢ univ) :=
      ⟨(0, ⟨x, hx⟩), ⟨by simp only [mem_Ioi]; linarith, trivial⟩, by
        rw [h.completionEnd_zero, hxy]⟩
    have hdF : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) F (Ψ (e y)) :=
      hFs.mdifferentiableAt (by simp)
    have hdFΨ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (F ∘ Ψ) (e y) :=
      (hFs.comp Ψ.contMDiff).mdifferentiableAt (by simp)
    rw [hρc, mvfderiv_sub_const, ← hXN]
    rw [VectorField.mvfderiv_comp_apply_mpullback hdFΨ (e.isInvertible_mfderiv (by simp)),
      hX' _ hc, VectorField.mvfderiv_comp_apply_mpullback hdF (Ψ.isInvertible_mfderiv (by simp))]
    exact hFpos _ hmem
  · -- The critical points lie in `{ρ < 0}`.
    intro y hy
    rw [hφN, e.isLocalDiffeomorph.criticalPoints_comp (by simp)] at hy
    rw [mem_preimage, mem_Iio, hρy, sub_neg]
    exact lt_trans (hφcrit hy) hc₁

/-- **A Weinstein domain in a Stein manifold, with its form.** Let `(W, σW, Y, f)` be a compact
Weinstein domain with top level `c`, modelled on `𝓡∂ (n + 1)`, and `E` a finite-dimensional complex
normed space of real dimension `n + 1`. Then there are a complex manifold `N` modelled on `E`, a
smooth injective map `ι : W → N` and a Stein function `φ` on `N` such that, with
`ω_φ = d(-dφ ∘ i)` the form of `φ` and `X_φ` its Liouville field, `(ω_φ, X_φ, φ)` is a Weinstein
structure, `ι` pulls `ω_φ` back to `σW`, the differential of `ι` sends `Y` to `X_φ` near the
boundary of `W`, and every critical point of `φ` is the image under `ι` of an interior point
of `W`. -/
theorem exists_isSteinFunction_mpullback_eq
    (hW : IsWeinsteinDomain σW Y f c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hE : finrank ℝ E = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (ι : W → N)
      (hι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ ι) (φ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
      Injective ι ∧ IsSteinFunction E φ ∧
      IsWeinsteinStructure
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))
        (dCLiouvilleField φ) φ ∧
      SmoothForm.mpullback ι hι
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) = σW ∧
      (∀ᶠ p in 𝓝ˢ ((𝓡∂ (n + 1)).boundary W),
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) ι p (Y p) = dCLiouvilleField φ (ι p)) ∧
      criticalPoints 𝓘(ℝ, E) φ ⊆ ι '' (𝓡∂ (n + 1)).interior W := by
  obtain ⟨N, _, _, _, -, ι, hι, φ, -, hinj, hSt, hWN, hω, hY, hcrit, -⟩ :=
    hW.exists_isSteinFunction_preimage_Iic_eq_range hE
  exact ⟨N, _, _, ‹_›, ι, hι, φ, hinj, hSt, hWN, hω, hY, hcrit⟩

/-- **The boundary of a Weinstein domain as a regular level of a strictly plurisubharmonic
function.** Let `(W, σW, Y, f)` be a compact Weinstein domain with top level `c`, modelled on
`𝓡∂ (n + 1)`, and `E` a finite-dimensional complex normed space of real dimension `n + 1`. Then
there are a complex manifold `N` modelled on `E`, a smooth injective map `ι : W → N` and a smooth
function `ψ` on `N` such that `ι` maps `W` onto `{ψ ≤ 0}` and its boundary onto `{ψ = 0}`, `ψ`
is strictly plurisubharmonic on `{ψ ≤ 0}` with no critical point on `{ψ = 0}` and finitely many
in `{ψ ≤ 0}`, and `ι` pulls the form `ω_ψ = d(-dψ ∘ i)` of `ψ` back to `σW`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_mpullback_eq
    (hW : IsWeinsteinDomain σW Y f c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hE : finrank ℝ E = n + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace E N)
      (_ : IsManifold 𝓘(ℂ, E) ∞ N) (ι : W → N)
      (hι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ ι) (ψ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯),
      Injective ι ∧ range ι = ψ ⁻¹' Iic 0 ∧
      ι '' (𝓡∂ (n + 1)).boundary W = ψ ⁻¹' {0} ∧
      (∀ p, ψ p ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ p) ∧
      (∀ p, ψ p = 0 → p ∉ criticalPoints 𝓘(ℝ, E) ψ) ∧
      SmoothForm.mpullback ι hι
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E N).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction ψ)))) = σW ∧
      (criticalPoints 𝓘(ℝ, E) ψ ∩ ψ ⁻¹' Iic 0).Finite := by
  obtain ⟨N, _, _, _, _, ι, hι, φ, ρ, hinj, hSt, hWN, hω, -, hcrit, hK, hL, hρ, hcρ⟩ :=
    hW.exists_isSteinFunction_preimage_Iic_eq_range hE
  have hKc : IsCompact (ρ ⁻¹' Iic 0) := hK ▸ isCompact_range hι.continuous
  obtain ⟨ψ, Θ, hΘK, hΘL, hψ, hψc, hψcrit, hΘω⟩ :=
    hSt.exists_diffeomorph_image_eq_mpullback_eq hWN hKc hρ hcρ
  have hΘι : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (Θ ∘ ι) := Θ.contMDiff.comp hι
  refine ⟨N, _, _, ‹_›, Θ ∘ ι, hΘι, ψ, Θ.injective.comp hinj, ?_, ?_, hψ, hψc, ?_, ?_⟩
  · rw [range_comp, ← hK, hΘK]
  · rw [image_comp, ← hL, hΘL]
  · -- `Θ^* ω_ψ` agrees with `ω_φ` on the image of `ι`, so both pull back to `σW`.
    rw [← SmoothForm.mpullback_mpullback _ _ hι Θ.contMDiff, ← hω]
    refine Subtype.ext (funext fun p ↦ ?_)
    ext v
    rw [SmoothForm.mpullback_apply ι, SmoothForm.mpullback_apply ι,
      hΘω (ι p) (by have := mem_range_self (f := ι) p; rw [← hK] at this; exact this)]
  · -- The critical points of `ψ` there are among those of `φ`, which lie in the compact image
    -- of `ι`, so they are finitely many.
    have hfin := hWN.isGeneralizedMorse.finite_criticalPoints_inter (isCompact_range hι.continuous)
    refine (hfin.subset ?_).subset hψcrit
    intro p hp
    obtain ⟨q, -, rfl⟩ := hcrit hp
    exact ⟨hp, mem_range_self q⟩

end IsWeinsteinDomain

end SymplecticGeometry

end
