/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Velocity
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.SmoothIsotopy.Family
import SymplecticGeometry.Geometry.Symplectic.Moser.Family
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Isotopies of symplectic submanifolds

Let `σ` be a closed two-form on a boundaryless manifold `M`, `i : Q → M` an embedding of a
compact boundaryless manifold, and `e` a smooth isotopy of embeddings from `i` along which every
slice `e_t` pulls `σ` back to a nondegenerate form on `Q`. Then a diffeotopy `Ψ` of `Q` can be
chosen so that the isotopy `e'_t = e_t ∘ Ψ_t` has zero velocity form and keeps the pullback of
`σ` fixed: `e'_t^* σ = i^* σ` for every `t`
(`TauCeti.SmoothIsotopy.exists_diffeotopy_velocityForm_precompDiffeotopy_eq_zero`). The second
conclusion is the hypothesis of
`TauCeti.SmoothIsotopy.exists_isSymplectic_extension_of_mpullback_eq`
(`IsotopyExtension/Submanifold.lean`) for `e'`.

## The proof

1. Isotopy extension at every time
   (`TauCeti.SmoothIsotopy.exists_contMDiff_diffeomorph_forall_apply_eq`) gives a jointly smooth
   family `ψ_t` of diffeomorphisms of `M` over all real times with `ψ_t ∘ i = e_t` for
   `t ∈ [0, 1]`. Let `τ` be the pullback of `σ` to `ℝ × Q` by `(t, q) ↦ ψ_t (i q)` and
   `γ = ι_{∂_t} τ`. As `τ` is closed, Cartan's formula gives `∂_t τ_t = dγ_t`
   (`TauCeti.SmoothForm.mextDerivₗ_timeInterior`), as in the proof of
   `TauCeti.SmoothIsotopy.exists_isSymplectic_extension_of_mpullback_eq`. For `t ∈ [0, 1]` the
   slice `τ_t` is `e_t^* σ`, and `γ_t` is the slice of the velocity form of `e`
   (`TauCeti.SmoothIsotopy.mpullback_prodMk_velocityForm_eq_timeInterior`).
2. Moser's argument along a family
   (`TauCeti.SmoothForm.exists_diffeotopy_mpullback_apply_eq_of_timeDeriv`), with the compact set
   all of `Q`, gives a diffeotopy `Ψ` of `Q` with `Ψ_t^* τ_t = τ_0 = i^* σ` and whose velocity
   `X_t` satisfies `ι_{X_t} τ_t = -γ_t` for `t ∈ [0, 1]`.
3. The slice of the velocity form of `e'` is `Ψ_t^* (γ_t + ι_{X_t} e_t^* σ)`
   (`TauCeti.SmoothIsotopy.mpullback_prodMk_velocityForm_precompDiffeotopy`), which is `0`, and a
   velocity form whose slices vanish is zero (`TauCeti.SmoothIsotopy.velocityForm_eq_zero_iff`).

## Main results

* `TauCeti.SmoothIsotopy.exists_diffeotopy_velocityForm_precompDiffeotopy_eq_zero`: a diffeotopy
  of the source that makes the velocity form of the isotopy zero and its pullbacks of `σ`
  constant.

## Implementation notes

The form on `M` is called `σ` and its pullback to `ℝ × Q` is called `τ`, since `ω` is a token
once the scope `ContDiff` is open.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.2
  (Moser's argument), §3.3 (velocity forms, Theorem 3.3.2) and Exercise 3.4.20.
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001], §6.2.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff

namespace TauCeti.SmoothIsotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [CompactSpace Q]

/-- **A diffeotopy of the source that makes the velocity form zero.** Let `σ` be a closed
two-form on a finite-dimensional, Hausdorff, σ-compact, boundaryless manifold `M`, let
`i : Q → M` be an embedding of a compact boundaryless manifold, and let `e` be a smooth isotopy
of embeddings from `i` whose slices `e_t` pull `σ` back to nondegenerate forms on `Q`. Then there
is a diffeotopy `Ψ` of `Q` such that the isotopy `(t, q) ↦ e (t, Ψ (t, q))` has zero velocity
form for `σ`, and each of its slices pulls `σ` back to `i^* σ`. -/
theorem exists_diffeotopy_velocityForm_precompDiffeotopy_eq_zero [SigmaCompactSpace M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) (i : SmoothEmbedding J I ∞ Q M)
    {f₁ : C^∞⟮J, Q; I, M⟯} (e : SmoothIsotopy i.toContMDiffMap f₁)
    (he : ∀ t, SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ)) :
    ∃ Ψ : Diffeotopy J ∞ Q, (e.precompDiffeotopy Ψ).velocityForm σ = 0 ∧
      ∀ t, TauCeti.mpullback J I (fun q ↦ e (t, Ψ (t, q))) σ.val =
        TauCeti.mpullback J I i σ.val := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨Diffeotopy.refl J ∞ Q, SmoothBundleForm.ext_eval₁ fun p ↦ isEmptyElim p.2,
      fun t ↦ funext fun q ↦ isEmptyElim q⟩
  -- The model of `Q` is finite-dimensional, since `i` is an immersion into `M`.
  have : FiniteDimensional ℝ E' := finiteDimensional_of_injective_mfderiv
    (i.isImmersion.mfderiv_injective (by simp) (Classical.arbitrary Q))
  have : T2Space Q := i.isEmbedding.t2Space
  obtain ⟨ψ, hψ, -, -, -, -, hψe⟩ :=
    e.exists_contMDiff_diffeomorph_forall_apply_eq (isCompact_univ (X := Q))
  set A : ℝ × Q → M := fun p ↦ ψ p.1 (i p.2)
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ A :=
    hψ.comp (contMDiff_fst.prodMk (i.contMDiff.comp contMDiff_snd))
  have hAe (p : unitInterval × Q) : e p = A (p.1, p.2) := (hψe p.1 p.2 (mem_univ _)).symm
  set τ := SmoothForm.mpullback A hA σ
  have hτ : τ.IsClosed := hσ.mpullback A hA
  have hslice (t : unitInterval) :
      SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id) τ =
        SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_eq_mpullback_iff]
    congr 1
    funext q
    simp [A, hAe, SmoothIsotopy.timeSlice_apply]
  have hγ (p : ℝ × Q) :
      (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
          τ.timeDeriv).val p.2 =
        mextDeriv (SmoothForm.mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id)
          τ.timeInterior).val p.2 := by
    rw [← SmoothForm.mextDerivₗ_timeInterior hτ, ← SmoothForm.mextDerivₗ_mpullback,
      mextDerivₗ_apply]
  obtain ⟨Ψ, -, -, U, -, hU, hX, hΨ⟩ := τ.exists_diffeotopy_mpullback_apply_eq_of_timeDeriv
    (fun t _ ↦ hτ.mpullback _ _) τ.timeInterior isCompact_univ (Eventually.of_forall hγ)
    (fun t ht x _ ↦ by rw [hslice ⟨t, ht⟩]; exact (he _).nondegenerate_bilinFormAt x)
  have hUt (t : unitInterval) (x : Q) : ((t : ℝ), x) ∈ U := hU ⟨t.property, mem_univ x⟩
  refine ⟨Ψ, (velocityForm_eq_zero_iff σ _).2 fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [mpullback_prodMk_velocityForm_precompDiffeotopy,
      mpullback_prodMk_velocityForm_eq_timeInterior σ e hA hAe t, ← hslice t]
    have hι : SmoothForm.interiorProduct (Ψ.smoothVelocity t)
        (SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id) τ) =
        -SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id)
          τ.timeInterior :=
      Subtype.ext (funext fun x ↦ by
        rw [SmoothForm.coe_interiorProduct, Diffeotopy.coe_smoothVelocity, hX t x (hUt t x)]
        exact (SmoothBundleForm.neg_apply _ x).symm)
    rw [hι, add_neg_cancel, map_zero]
  · -- `Ψ_t^* e_t^* σ = Ψ_t^* τ_t = τ_0 = i^* σ`.
    have h₀ : SmoothForm.mpullback (e.timeSlice 0) (e.timeSlice 0).contMDiff σ =
        SmoothForm.mpullback i i.contMDiff σ := by
      rw [SmoothForm.mpullback_eq_mpullback_iff]
      congr 1
      funext q
      simp [SmoothIsotopy.timeSlice_apply, SmoothIsotopy.apply_zero]
    have h : SmoothForm.mpullback (Ψ.timeSlice t) (Ψ.timeSlice t).contMDiff
        (SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ) =
        SmoothForm.mpullback i i.contMDiff σ := by
      refine Subtype.ext (funext fun x ↦ ?_)
      rw [← hslice t, hΨ t x fun s _ ↦ hUt s _, ← h₀, ← hslice 0]
      -- The real time `((0 : unitInterval) : ℝ)` is `0` by definition.
      rfl
    have hf : (fun q ↦ e (t, Ψ (t, q))) = ⇑(e.timeSlice t) ∘ ⇑(Ψ.timeSlice t) :=
      funext fun q ↦ by simp [SmoothIsotopy.timeSlice_apply, Diffeotopy.timeSlice_apply]
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_eq_mpullback_iff] at h
    rw [hf]
    exact h

end TauCeti.SmoothIsotopy
