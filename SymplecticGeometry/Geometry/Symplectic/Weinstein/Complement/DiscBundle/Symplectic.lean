/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Symplectic.Liouville.Flow.Basic

/-!
# The disc bundle embedding is symplectic

This file is for Giroux's Corollary 8, continuing `Complement/DiscBundle/Embedding.lean`.

Let `(W, σ_W, Y)` be a strong filling with a smooth map `ι : W → nonzeroOpens hs`, as in
`Complement/Liouville/Pullback.lean`, and let `Ψ' = truncationInteriorDiffeomorph` be the
diffeomorphism from the charted interior of the truncation `W' = {completionHeight ≤ T}`,
`T = -log (1 - π k ε²)`, of the completion of `W` onto `nonzeroOpens hs`. Then `Ψ'` carries the
completion field `Ŷ`, read on that interior, to the Liouville field `X' = correctedLiouvilleField`
of the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh`
(`PowerBundle.mfderiv_truncationInteriorDiffeomorph_completionField`).

The proof: `Ψ'` pulls the restriction of `σ` back to the form of `W'` on the interior
(`PowerBundle.isSymplecticMap_truncationInteriorDiffeomorph`) and `λ'` back to the contraction of
`Ŷ` with that form (`PowerBundle.mpullback_truncationInteriorDiffeomorph_correctedPrimitive`).
The field `X'` contracts with `σ` to `λ'` by its definition, and the restriction of `σ` to
`nonzeroOpens hs` is nondegenerate, so Tau Ceti's
`IsLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq` gives the statement.

## Main results

* `SymplecticGeometry.PowerBundle.mfderiv_truncationInteriorDiffeomorph_completionField`: the
  interior diffeomorphism of the truncation carries the completion field to the corrected
  Liouville field.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A,
  Corollary 8.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.5.
-/

public section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff

namespace SymplecticGeometry

attribute [local instance] finrank_real_complex_fact'

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {s : Π x, PowerBundle P k x} {σ : SmoothTwoForm I M}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}
  {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

/-- **The interior diffeomorphism of the truncation carries the completion field to the corrected
Liouville field.** In the setting of `isSymplecticMap_truncationInteriorDiffeomorph`, at each point
`z` of the charted interior of the truncation `W' = {completionHeight ≤ T}`,
`T = -log (1 - π k ε²)`, the differential of `truncationInteriorDiffeomorph` at `z` sends the
completion field, read on that interior, to the Liouville field `X' = correctedLiouvilleField` of
`λ' = zeroSetPrimitive α k hα hs - dh` at the image of `z`. -/
theorem mfderiv_truncationInteriorDiffeomorph_completionField (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hbandr : {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    (hW : IsStrongFilling σW U Y) (ι : C(W, M))
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1)
    (hsrc :
      ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
    (e :
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hdim : Module.finrank ℝ E = n + 1) (hεr : ε < r₁)
    (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y)
    (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs))
    (hισ : SmoothForm.mpullback _ hιs
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I (fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)) p (Y p) =
      correctedLiouvilleField k α hα hs hσ hh ⟨ι p, hι p⟩) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    haveI := hW.isManifold_truncationChartedSpace
      (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    ∀ z, mfderiv (𝓡 (n + 1)) I
        (truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
          (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hW hι hιs hισ hdim) hεr hcollar hιinj
          hband hcover) z
        (VectorField.mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val
          (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) Subtype.val hW.completionField) z) =
      correctedLiouvilleField k α hα hs hσ hh
        (truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
          (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hW hι hιs hισ hdim) hεr hcollar hιinj
          hband hcover z) := by
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have _ := hW.isManifold_truncationChartedSpace hT.le
  set q := truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
    (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hW hι hιs hισ hdim) hεr hcollar hιinj hband
    hcover
  -- The form of the truncation, and the completion field read on the truncation.
  set σT := SmoothForm.mpullback Subtype.val
    (contMDiff_subtypeVal_scalarRegularSublevel
      (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT.le)
      finrank_euclideanSpace_fin (by simp) hW.contMDiff_completionHeight) hW.completionForm
  set Y' := VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1))
    (Subtype.val : {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} → hW.Completion)
    hW.completionField
  have hval := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior
    (M := {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)}) (n := ∞)
  -- The field on the interior contracts with the form of the interior to the pull-back of
  -- `ι_{Y'} σT`.
  have hZ : RoughForm.interior (VectorField.mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val Y')
      (SmoothForm.mpullback Subtype.val hval.contMDiff σT).val =
      mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val (RoughForm.interior Y' σT.val) := by
    rw [SmoothForm.coe_mpullback]
    exact (mpullback_interior _ _ _ _ fun z ↦ (hval z).mfderiv_apply_mpullback (by simp) Y').symm
  -- The corrected Liouville field contracts with `σ` to `λ'`.
  have hZ₂ : RoughForm.interior (correctedLiouvilleField k α hα hs hσ hh)
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ).val =
      (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val := by
    rw [correctedLiouvilleField_def, hσ.interior_interiorEquiv_symm]
  have hq := (SmoothTwoForm.isSymplecticMap_iff_mpullback_eq q.contMDiff).1
    (isSymplecticMap_truncationInteriorDiffeomorph f hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr
      hprim hW ι hε hkε hsrc e he hι hpq hdim hεr hcollar hιinj hband hcover hιs hισ hιY)
  exact q.isLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq hσ hq
    (mpullback_truncationInteriorDiffeomorph_correctedPrimitive f hk hα hασ hcurv hτ hΨ hs h0 hσ
      hh hbandr hprim hW ι hε hkε hsrc e he hι hpq hdim hεr hcollar hιinj hband hcover hιs hισ hιY)
    hZ hZ₂

end PowerBundle

end SymplecticGeometry

end
