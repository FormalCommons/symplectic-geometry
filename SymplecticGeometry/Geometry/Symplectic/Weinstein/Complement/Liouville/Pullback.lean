/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Basic
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Completion
import SymplecticGeometry.Geometry.Symplectic.Liouville.Scaling
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelInterior
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap

/-!
# Pull-backs along the radial map and the interior of the truncation

This file is for Giroux's Proposition 5, continuing `Complement/Liouville/Basic.lean`. Let `W` be
a strong filling `(W, σ_W, Y)` with a smooth map `ι : W → nonzeroOpens hs` that pulls the
restriction of `σ` back to `σ_W` and sends `Y` to the Liouville field
`X' = correctedLiouvilleField` of the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh`,
as the region `W_ε` outside a thin tube does with its inclusion. Let `e : S ≃ ∂W` satisfy
`ι (e φ) = Ψ (discBundlePolar (φ, ε))`, and let `Φ = radialMap : ℝ × ∂W → nonzeroOpens hs` be
the radial map, `Φ (t, x) = Ψ (discBundlePolar (e⁻¹ x, ρ t))`, `ρ = radialRadius k ε`, at the times
`t < T` with `ρ t < r₁`, where `T = -log (1 - π k ε²)`.

Then at those times `Φ` pulls `λ'` back to the symplectization form `-(e^t α)` of the contact
form `α = fillingContactForm σ_W Y` of `∂W`
(`PowerBundle.mpullback_radialMap_correctedPrimitive`); for `t > -collarWidth` this is minus the
pull-back of the primitive of the completion of `W` along its end, by
`IsStrongFilling.mpullback_completionEnd_completionPrimitive` and Tau Ceti's
`SmoothForm.symplectization_neg`. At those times `Φ` also pulls `σ` back to the pull-back of the
form of the completion along its end (`PowerBundle.mpullback_radialMap_eq_completionForm`).

The proof: `ι_{X'} σ = λ'` by the definition of `X'` and `dλ' = σ` on `nonzeroOpens hs`
(`mextDeriv_zeroSetPrimitive_sub_mextDerivₗ`), so `X'` is the Liouville field of `λ'`. The lines
of `Φ` are integral curves of `X'` (`isMIntegralCurveOn_correctedLiouvilleField_radialMap`) on
an interval `(a, T)` around `0` and `t`, since `ρ` decreases, so the Liouville scaling
`TauCeti.mpullback_apply_eq_symplectization_of_isMIntegralCurveOn` writes `Φ^* λ'` as `e^t`
times the pull-back of `λ'` to the slice `t = 0`. That slice is `ι` on `∂W`, and `ι` pulls
`λ' = ι_{X'} σ` back to `ι_Y σ_W` (Tau Ceti's `mpullback_interior`), whose restriction to `∂W` is
`-α`. Taking exterior derivatives near `(t, x)` gives the statement for `σ`.

With this, the diffeomorphism `Ψ' = truncationInteriorDiffeomorph` from the charted interior of
the truncation `W' = {completionHeight ≤ T}` onto `nonzeroOpens hs` is symplectic, for the
restriction to that interior of the form of `W'` and the restriction of `σ` to `nonzeroOpens hs`
(`PowerBundle.isSymplecticMap_truncationInteriorDiffeomorph`). Read in `M`, `Ψ'` is
`completionMap` after the inclusion `j` of that interior in the completion, a local
diffeomorphism (`TauCeti.isLocalDiffeomorph_coe_interior_scalarRegularSublevel`), so by the
chain rule it is enough that `completionMap` pulls `σ` back to `completionForm` at the points
`j z`. These are of two kinds (`IsStrongFilling.interior_setOf_completionHeight_le`). Over an
interior point `p` of `W`, the inclusion `toCompletion` of `W` is a local diffeomorphism at `p`
(`IsStrongFilling.isLocalDiffeomorphAt_toCompletion`), along which `completionMap` pulls back to
`ι`, so the identity there is the hypothesis on `ι` and
`IsStrongFilling.mpullback_toCompletion_completionForm_apply`
(`PowerBundle.mpullback_completionMap_toCompletion_apply`). At a point `(t, x)` of the end with
`0 ≤ t < T`, the end map `completionEnd` is a local diffeomorphism
(`IsStrongFilling.isLocalDiffeomorphOn_completionEnd`), along which `completionMap` is the radial
map near `(t, x)`, so the identity there is `PowerBundle.mpullback_radialMap_eq_completionForm`
(`PowerBundle.mpullback_completionMap_completionEnd_apply`). In both cases a pointwise identity
of pulled-back forms along the local diffeomorphism gives the identity of the forms
(`TauCeti.mpullback_apply_eq_iff_of_comp_eventuallyEq`). Near a point of the end, `completionMap`
read on the end is the radial map followed by the inclusion of `nonzeroOpens hs`
(`PowerBundle.completionMap_comp_completionEnd_eventuallyEq_radialMap`).

The same diffeomorphism `Ψ'` pulls `λ'` back to the restriction to the interior of
`ι_{Y'} σ_{W'}`, where `σ_{W'}` and `Y'` are the pull-backs of `completionForm` and
`completionField` along the inclusion of `W'` in the completion
(`PowerBundle.mpullback_truncationInteriorDiffeomorph_correctedPrimitive`). The form
`ι_{Y'} σ_{W'}` is the pull-back of `-λ̂` along that inclusion
(`IsStrongFilling.interior_mpullback_completionField_completionForm`), and `Ψ'` is `completionMap`
after `j` (`PowerBundle.val_comp_truncationInteriorDiffeomorph`), a local diffeomorphism at `j z`
(`PowerBundle.isLocalDiffeomorphAt_completionMap_of_mem_interior`), so it is enough that
`completionMap` pulls `λ'` back to `-λ̂` at the points `j z`, with the same two kinds of points.
At each of them `completionMap`, read through a local diffeomorphism, agrees near the point with a
map into `nonzeroOpens hs`, which reduces the identity to one for that map
(`TauCeti.apply_mfderiv_mfderiv_eq_mpullback_apply_of_eventuallyEq`). Over `W`, `ι`
pulls `λ' = ι_{X'} σ` back to `ι_Y σ_W` (Tau Ceti's `mpullback_interior`), which is `-λ̂` read on
`W` (`IsStrongFilling.mpullback_toCompletion_completionPrimitive_apply`). On the end, the radial
map pulls `λ'` back to `-(e^t α)` (`PowerBundle.mpullback_radialMap_correctedPrimitive`), which is
`-λ̂` read on the end (`IsStrongFilling.mpullback_completionEnd_completionPrimitive`).

These two theorems do not assume that `ι` is a local diffeomorphism at the interior points of
`W`, as `truncationInteriorDiffeomorph` does, but that `M` has dimension `n + 1`, like `W`.
Since `ι` pulls the restriction of `σ` back to the symplectic form `σ_W`, its differential is
injective, so bijective, and `ι` is a local diffeomorphism at those points
(`SymplecticGeometry.PowerBundle.isLocalDiffeomorphAt_of_mpullback_nonzeroOpens`).

## Main results

* `SymplecticGeometry.PowerBundle.mpullback_radialMap_correctedPrimitive`: the radial map pulls
  the corrected primitive back to `-(e^t α)`.
* `SymplecticGeometry.PowerBundle.mpullback_radialMap_eq_completionForm`: the radial map pulls
  `σ` back to the form of the completion on its end.
* `SymplecticGeometry.PowerBundle.mpullback_completionMap_toCompletion_apply` and
  `SymplecticGeometry.PowerBundle.mpullback_completionMap_completionEnd_apply`: the map
  `completionMap` pulls `σ` back to the form of the completion over the interior of `W` and on
  the end below `T`.
* `SymplecticGeometry.PowerBundle.isSymplecticMap_truncationInteriorDiffeomorph`: the
  diffeomorphism of the interior of the truncation onto the complement of the zero set is
  symplectic.
* `SymplecticGeometry.PowerBundle.mpullback_truncationInteriorDiffeomorph_correctedPrimitive`: it
  pulls the corrected primitive back to the Liouville primitive of the truncation.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, proof of
  Proposition 5.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.5.
-/

public section

open Bundle Set Filter TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff Topology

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
  {Ψ : haveI := nonempty_fiber_of_nonempty Circle P
    PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}
  {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

omit [I.Boundaryless] [T2Space M] in
/-- **The radial map near a time.** In the setting of
`isMIntegralCurveOn_correctedLiouvilleField_radialMap`, let `0 < ε < r₁` with `π k ε² < 1`,
`ρ = radialRadius k ε`, `T = -log (1 - π k ε²)`, `e` a bijection from the frames `S` onto a type
`Z`, and `ι : Z → nonzeroOpens hs` with `ι (e φ) = Ψ (discBundlePolar (φ, ε))`. Let
`Φ = radialMap : ℝ × Z → nonzeroOpens hs`. Then each time `t < T` with `ρ t < r₁` lies, together
with `0`, in an interval `(a, T)` on which every line `t ↦ Φ (t, y)` is an integral curve of
`correctedLiouvilleField`, and the slice `t = 0` of `Φ` is `ι`. -/
theorem exists_Ioo_isMIntegralCurveOn_radialMap (hk : 0 < k) (hα : IsCircleConnectionForm α)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    {Z : Type*} {ι : Z → nonzeroOpens hs}
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        Z)
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1) (hεr : ε < r₁)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, (ι (e φ) : M) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    {t : ℝ} (ht : t < -log (1 - π * k * ε ^ 2)) (htr : radialRadius k ε t < r₁) :
    ∃ a, t ∈ Ioo a (-log (1 - π * k * ε ^ 2)) ∧ (0 : ℝ) ∈ Ioo a (-log (1 - π * k * ε ^ 2)) ∧
      (∀ y, IsMIntegralCurveOn (fun t ↦ radialMap f hs h0 hband e hε hεr (t, y))
        (correctedLiouvilleField k α hα hs hσ hh) (Ioo a (-log (1 - π * k * ε ^ 2)))) ∧
      (fun y ↦ radialMap f hs h0 hband e hε hεr (0, y)) = ι := by
  have := nonempty_fiber_of_nonempty Circle P
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  obtain ⟨a, hta, h0a, hsub⟩ := exists_Ioo_subset_radialRadius_lt hk' hε hkε hεr ht htr
  refine ⟨a, hta, h0a, fun y ↦ ?_, ?_⟩
  · exact (isMIntegralCurveOn_correctedLiouvilleField_radialMap f hk hα hcurv hτ hΨ hs h0 hσ hh
      hband hprim e hε hkε hεr y).mono hsub
  · funext y
    apply Subtype.ext
    rw [coe_radialMap_apply f hk hkε h0a.2 (hsub h0a).2, radialRadius_zero hk' hε.le, ← he,
      e.apply_symm_apply]

/-- **The radial map is smooth.** In the setting of `exists_Ioo_isMIntegralCurveOn_radialMap`,
with `M` Hausdorff and boundaryless, `Z` a charted space and `ι : Z → nonzeroOpens hs` smooth, the
radial map `Φ = radialMap` is smooth at each point `(t, x)` with `t < T` and `ρ t < r₁`, as the
flow of `correctedLiouvilleField` out of the slice `t = 0`. -/
theorem contMDiffAt_radialMap (hk : 0 < k) (hα : IsCircleConnectionForm α)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    {E' H' Z : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
    {ι : Z → nonzeroOpens hs} (hι : ContMDiff J I ∞ ι)
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        Z)
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1) (hεr : ε < r₁)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, (ι (e φ) : M) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    {t : ℝ} (ht : t < -log (1 - π * k * ε ^ 2)) (htr : radialRadius k ε t < r₁)
    (x : Z) :
    ContMDiffAt (𝓘(ℝ).prod J) I ∞ (radialMap f hs h0 hband e hε hεr) (t, x) := by
  have := nonempty_fiber_of_nonempty Circle P
  obtain ⟨a, hta, h0a, hΦZ, hslice⟩ := exists_Ioo_isMIntegralCurveOn_radialMap f hk hα hcurv hτ
    hΨ hs h0 hσ hh hband hprim e hε hkε hεr he ht htr
  exact contMDiffAt_of_isMIntegralCurveOn le_top
    (correctedLiouvilleField k α hα hs hσ hh).contMDiff
    hΦZ h0a (hslice ▸ hι) hta x

omit [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)] in
/-- **The radial map pulls the corrected primitive back to the symplectization form.** In the
setting of `isMIntegralCurveOn_correctedLiouvilleField_radialMap`, with `M` Hausdorff and
boundaryless, `α` of curvature `-(2π) σ`, and `λ' = zeroSetPrimitive α k hα hs - dh` with
Liouville field `X' = correctedLiouvilleField`, let `(W, σ_W, Y)` be a strong filling and
`ι : W → nonzeroOpens hs` a smooth map that pulls the restriction of `σ` back to `σ_W` and sends
`Y` to `X'`. Let `0 < ε < r₁` with `π k ε² < 1`, `ρ = radialRadius k ε`,
`T = -log (1 - π k ε²)`, and `e` a bijection from the frames `S` onto `∂W` with
`ι (e φ) = Ψ (discBundlePolar (φ, ε))`. Then at each point `(t, x)` with `t < T` and `ρ t < r₁`,
the radial map `Φ = radialMap` pulls `λ'` back to the symplectization form of
`-fillingContactForm σ_W Y`. -/
theorem mpullback_radialMap_correctedPrimitive (hk : 0 < k) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    (hW : IsStrongFilling σW U Y) {ι : W → nonzeroOpens hs}
    (hι : ContMDiff (𝓡∂ (n + 1)) I ∞ ι)
    (hισ : SmoothForm.mpullback ι hι
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I ι p (Y p) = correctedLiouvilleField k α hα hs hσ hh (ι p))
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        (𝓡∂ (n + 1)).boundary W)
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1) (hεr : ε < r₁)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, (ι (e φ) : M) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    {t : ℝ} (ht : t < -log (1 - π * k * ε ^ 2)) (htr : radialRadius k ε t < r₁)
    (x : (𝓡∂ (n + 1)).boundary W) :
    mpullback (𝓘(ℝ).prod (𝓡 n)) I (radialMap f hs h0 hband e hε hεr)
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
        (t, x) =
      (-fillingContactForm σW ⟨Y, hW.isOutwardPointingField.contMDiff⟩).symplectization.val
        (t, x) := by
  have := nonempty_fiber_of_nonempty Circle P
  set σN := SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ
  set X' := correctedLiouvilleField k α hα hs hσ hh with hX'
  set β := zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
    ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)
  -- `X'` is the Liouville field of `λ'`: `ι_{X'} dλ' = ι_{X'} σ = λ'`.
  have hβ : RoughForm.interior X' σN.val = β.val := by
    rw [hX', correctedLiouvilleField_def]
    exact hσ.interior_interiorEquiv_symm _
  have hZα : (mextDeriv β.val).interior X' = β.val := by
    rw [mextDeriv_zeroSetPrimitive_sub_mextDerivₗ α hα hασ hk.ne' hs]
    exact hβ
  obtain ⟨a, hta, h0a, hΦZ, hslice⟩ := exists_Ioo_isMIntegralCurveOn_radialMap f hk hα hcurv hτ
    hΨ hs h0 hσ hh hband hprim (ι := ι ∘ Subtype.val) e hε hkε hεr he ht htr
  have hΦ₀ : ContMDiff (𝓡 n) I ∞ fun y ↦ radialMap f hs h0 hband e hε hεr (0, y) :=
    hslice ▸ hι.comp (isSmoothEmbedding_subtypeVal_boundary W).contMDiff
  rw [mpullback_apply_eq_symplectization_of_isMIntegralCurveOn X'.contMDiff hZα hΦZ h0a hΦ₀ hta x,
    sub_zero]
  -- `ι` pulls `λ' = ι_{X'} σ` back to `ι_Y σ_W`, so the slice pulls it back to `-α`.
  have hpull : SmoothForm.mpullback (ι ∘ Subtype.val)
      (hι.comp (isSmoothEmbedding_subtypeVal_boundary W).contMDiff) β =
      -fillingContactForm σW ⟨Y, hW.isOutwardPointingField.contMDiff⟩ := by
    rw [← SmoothForm.mpullback_mpullback Subtype.val ι
      (isSmoothEmbedding_subtypeVal_boundary W).contMDiff hι, fillingContactForm_def, neg_neg]
    congr 1
    rw [SmoothForm.mpullback_eq_iff, ← hβ, SmoothTwoForm.coe_interiorₗ,
      mpullback_interior _ _ _ _ hιY, (SmoothForm.mpullback_eq_iff hι).1 hισ]
    rw [ContMDiffSection.coeFn_mk]
  rw [SmoothForm.mpullback_congr hΦ₀
    (hι.comp (isSmoothEmbedding_subtypeVal_boundary W).contMDiff) hslice, hpull]

/-- **The radial map pulls `σ` back to the form of the completion.** In the setting of
`mpullback_radialMap_correctedPrimitive`, at each point `(t, x)` with `-collarWidth < t < T` and
`ρ t < r₁`, the radial map `Φ = radialMap` pulls the restriction of `σ` to `nonzeroOpens hs` back
to the pull-back of the form `completionForm` of the completion of `W` along its end
`completionEnd`. -/
theorem mpullback_radialMap_eq_completionForm (hk : 0 < k) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    (hW : IsStrongFilling σW U Y) {ι : W → nonzeroOpens hs}
    (hι : ContMDiff (𝓡∂ (n + 1)) I ∞ ι)
    (hισ : SmoothForm.mpullback ι hι
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I ι p (Y p) = correctedLiouvilleField k α hα hs hσ hh (ι p))
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        (𝓡∂ (n + 1)).boundary W)
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1) (hεr : ε < r₁)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, (ι (e φ) : M) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    {t : ℝ} (ht : t < -log (1 - π * k * ε ^ 2)) (htr : radialRadius k ε t < r₁)
    (htc : -hW.collarWidth < t) (x : (𝓡∂ (n + 1)).boundary W) :
    mpullback (𝓘(ℝ).prod (𝓡 n)) I (radialMap f hs h0 hband e hε hεr)
        (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ).val
        (t, x) =
      mpullback (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) hW.completionEnd hW.completionForm.val (t, x) := by
  have := nonempty_fiber_of_nonempty Circle P
  -- Near `(t, x)`, the map `Φ` pulls `λ'` back to the symplectization form of `-α`.
  have hopen : IsOpen {q : ℝ × (𝓡∂ (n + 1)).boundary W |
      q.1 < -log (1 - π * k * ε ^ 2) ∧ radialRadius k ε q.1 < r₁} :=
    (isOpen_Iio.preimage continuous_fst).inter
      (isOpen_Iio.preimage ((continuous_radialRadius k ε).comp continuous_fst))
  have hev : ∀ᶠ q in 𝓝 (t, x), mpullback (𝓘(ℝ).prod (𝓡 n)) I (radialMap f hs h0 hband e hε hεr)
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val q =
      (-fillingContactForm σW ⟨Y, hW.isOutwardPointingField.contMDiff⟩).symplectization.val q :=
    eventually_of_mem (hopen.mem_nhds ⟨ht, htr⟩) fun q hq ↦
      mpullback_radialMap_correctedPrimitive f hk hα hασ hcurv hτ hΨ hs h0 hσ hh hband hprim hW
        hι hισ hιY e hε hkε hεr he hq.1 hq.2 q.2
  have hΦt := contMDiffAt_radialMap f hk hα hcurv hτ hΨ hs h0 hσ hh hband hprim
    (hι.comp (isSmoothEmbedding_subtypeVal_boundary W).contMDiff) e hε hkε hεr he ht htr x
  -- Taking exterior derivatives, with `dλ' = σ`.
  rw [← mextDeriv_zeroSetPrimitive_sub_mextDerivₗ α hα hασ hk.ne' hs,
    mpullback_mextDeriv_at (hΦt.of_le (by simp)) ((SmoothForm.contMDiff _ _).of_le (by simp)),
    mextDeriv_congr_of_eventuallyEq hev,
    hW.mpullback_completionEnd_completionForm (t, x) ⟨htc, trivial⟩, mextDerivₗ_apply]

/-! ### The interior diffeomorphism of the truncation is symplectic -/

section TruncationInterior

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [I.Boundaryless]
  [T2Space M] in
/-- **The completion map pulls `σ` back to the form of the completion over `W`.** In the setting
of `completionMap`, suppose that `ι` is smooth and pulls `σ` back to `σ_W`. Then at the image of
each interior point `p` of `W` in the completion, `completionMap` pulls `σ` back to the form
`completionForm` of the completion. -/
theorem mpullback_completionMap_toCompletion_apply (hW : IsStrongFilling σW U Y) (ι : C(W, M))
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃ₜ
        (𝓡∂ (n + 1)).boundary W)
    {ε : ℝ} (hk : 0 < k) (hε : 0 ≤ ε) (hkε : π * k * ε ^ 2 < 1)
    (hsrc : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ ι) (hισ : SmoothForm.mpullback ι hιs σ = σW)
    {p : W} (hp : p ∈ (𝓡∂ (n + 1)).interior W) :
    mpullback (𝓡 (n + 1)) I (completionMap f hW ι e hk hε hkε hsrc he) σ.val (hW.toCompletion p) =
      hW.completionForm.val (hW.toCompletion p) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hTo := hW.isLocalDiffeomorphAt_toCompletion hp
  -- On `W`, the completion map is `ι`.
  have hGι : completionMap f hW ι e hk hε hkε hsrc he ∘ hW.toCompletion = ι :=
    funext fun p ↦ completionMap_toCompletion f hW ι e hk hε hkε hsrc he p
  have hGd : MDifferentiableAt (𝓡 (n + 1)) I (completionMap f hW ι e hk hε hkε hsrc he)
      (hW.toCompletion p) := by
    refine (hTo.mdifferentiableAt_comp_iff (by simp)).1 ?_
    rw [hGι]
    exact hιs.mdifferentiableAt (by simp)
  refine (mpullback_apply_eq_iff_of_comp_eventuallyEq (hTo.mdifferentiableAt (by simp))
    (hTo.isInvertible_mfderiv (by simp)).surjective hGd (.of_eq hGι)).2 ?_
  rw [← SmoothForm.coe_mpullback _ hιs, hισ, hW.mpullback_toCompletion_completionForm_apply]


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- **The completion map near a point of the end is the radial map.** In the setting of
`completionMap_comp_completionEnd_eventuallyEq`, let the band `|r| < r₁` lie inside
`polarQuotientOpens`, let `0 < ε < r₁`, and let `-collarWidth < t < T = -log (1 - π k ε²)` with
`ρ t < r₁`, `ρ = radialRadius k ε`. Then near `(t, x)` the completion map, read on the end
`completionEnd`, is `radialMap` followed by the inclusion of `nonzeroOpens hs`. -/
theorem completionMap_comp_completionEnd_eventuallyEq_radialMap (hk : 0 < k)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    {r₁ : ℝ}
    (hbandr : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hW : IsStrongFilling σW U Y) (ι : C(W, M))
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1)
    (hsrc : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    {t : ℝ} (htc : -hW.collarWidth < t) (htT : t < -log (1 - π * k * ε ^ 2))
    (hρ : radialRadius k ε t < r₁) (x : (𝓡∂ (n + 1)).boundary W) :
    completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he ∘ hW.completionEnd
      =ᶠ[𝓝 (t, x)] Subtype.val ∘ radialMap f hs h0 hbandr e.toEquiv hε hεr := by
  have := nonempty_fiber_of_nonempty Circle P
  filter_upwards [completionMap_comp_completionEnd_eventuallyEq f hW ι e.toHomeomorph hk hε.le hkε
      hsrc he hcollar htc hρ x,
    ((isOpen_Iio.preimage (continuous_radialRadius k ε)).preimage continuous_fst).mem_nhds
      (show (t, x) ∈ Prod.fst ⁻¹' (radialRadius k ε ⁻¹' Iio r₁) from hρ),
    (isOpen_Iio.preimage continuous_fst).mem_nhds
      (show (t, x) ∈ Prod.fst ⁻¹' Iio (-log (1 - π * k * ε ^ 2)) from htT)] with q hq hq2 hq3
  rw [hq, Function.comp_apply, coe_radialMap_apply f hk hkε hq3 hq2,
    Diffeomorph.coe_toHomeomorph_symm, Diffeomorph.toEquiv_coe_symm]

/-- **The completion map pulls `σ` back to the form of the completion on the end.** In the
setting of `mpullback_radialMap_eq_completionForm` and of
`isLocalDiffeomorphAt_completionMap_completionEnd`, let `ι : C(W, M)` take its values in
`nonzeroOpens hs`, and suppose that `ι`, read as a smooth map to `nonzeroOpens hs`, pulls the
restriction of `σ` back to `σ_W` and sends `Y` to `X' = correctedLiouvilleField`. Then at the
point `(t, x)` of the end with `0 ≤ t < -log (1 - π k ε²)`, `completionMap` pulls `σ` back to
the form `completionForm` of the completion. -/
theorem mpullback_completionMap_completionEnd_apply (hk : 0 < k) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hbandr : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    (hW : IsStrongFilling σW U Y) (ι : C(W, M))
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1)
    (hsrc : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs))
    (hισ : SmoothForm.mpullback _ hιs
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I (fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)) p (Y p) =
      correctedLiouvilleField k α hα hs hσ hh ⟨ι p, hι p⟩)
    (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    {t : ℝ} (ht : 0 ≤ t) (htT : t < -log (1 - π * k * ε ^ 2)) (x : (𝓡∂ (n + 1)).boundary W) :
    mpullback (𝓡 (n + 1)) I (completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he) σ.val
        (hW.completionEnd (t, x)) =
      hW.completionForm.val (hW.completionEnd (t, x)) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have htc : -hW.collarWidth < t := (neg_neg_of_pos hW.collarWidth_pos).trans_le ht
  have hρ : radialRadius k ε t < r₁ := (radialRadius_le hk' hε.le hkε.le ht).trans_lt hεr
  have h4a := mpullback_radialMap_eq_completionForm f hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr
    hprim hW hιs hισ hιY e.toEquiv hε hkε hεr he htT hρ htc x
  have hΦt := contMDiffAt_radialMap f hk hα hcurv hτ hΨ hs h0 hσ hh hbandr hprim
    (hιs.comp (isSmoothEmbedding_subtypeVal_boundary W).contMDiff) e.toEquiv hε hkε hεr he
    htT hρ x
  have heq := completionMap_comp_completionEnd_eventuallyEq_radialMap f hk hs h0 hbandr hW ι hε
    hkε hsrc e he hεr hcollar htc htT hρ x
  have hEnd := hW.isLocalDiffeomorphOn_completionEnd ⟨(t, x), htc, trivial⟩
  have hGd := (isLocalDiffeomorphAt_completionMap_completionEnd f hW ι hk hε.le hkε hsrc e he hεr
    hcollar ht htT x).mdifferentiableAt (by simp)
  refine (mpullback_apply_eq_iff_of_comp_eventuallyEq (hEnd.mdifferentiableAt (by simp))
    (hEnd.isInvertible_mfderiv (by simp)).surjective hGd heq).2 ?_
  rw [mpullback_comp_at (hΦt.mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero),
    ← SmoothForm.coe_mpullback _ contMDiff_subtypeVal]
  exact h4a


omit [I.Boundaryless] [T2Space M] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)] in
/-- **A map of a strong filling pulling back `σ` is a local diffeomorphism on the interior.**
Let `ι : W → M` take values in `nonzeroOpens hs`, be smooth as a map to `nonzeroOpens hs`, and
pull the restriction of `σ` to `nonzeroOpens hs` back to the symplectic form `σ_W` of a strong
filling, and let the model space of `M` have dimension `n + 1`. Then `ι` is a smooth local
diffeomorphism at each interior point of `W`. -/
theorem isLocalDiffeomorphAt_of_mpullback_nonzeroOpens (hW : IsStrongFilling σW U Y)
    {hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x)}
    {ι : C(W, M)} (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs))
    (hισ : SmoothForm.mpullback _ hιs
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hdim : Module.finrank ℝ E = n + 1) :
    haveI := nonempty_fiber_of_nonempty Circle P
    ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p := fun _ hp ↦
  IsLocalDiffeomorphAt.subtypeVal_comp_iff.2
    (((SmoothTwoForm.isSymplecticMap_iff_mpullback_eq hιs).2 hισ).isLocalDiffeomorphAt
      hW.isSymplectic.isNondegenerate hιs (finrank_euclideanSpace_fin.trans hdim.symm) hp)

/-- **The interior diffeomorphism of the truncation is symplectic.** In the setting of
`truncationInteriorDiffeomorph` and of `mpullback_radialMap_eq_completionForm`, suppose that `ι`,
read as a smooth map to `nonzeroOpens hs`, pulls the restriction of `σ` back to `σ_W` and sends
`Y` to `X' = correctedLiouvilleField`, and that the model space of `M` has dimension `n + 1`.
The hypothesis of `truncationInteriorDiffeomorph` that `ι` is a local diffeomorphism at the
interior points of `W` is not assumed: it follows from these, as `σ_W` is nondegenerate. Then
the diffeomorphism `truncationInteriorDiffeomorph`, from the charted interior of the truncation
`W' = {completionHeight ≤ T}`, `T = -log (1 - π k ε²)`, onto `nonzeroOpens hs`, pulls the
restriction of `σ` to `nonzeroOpens hs` back to the restriction to that interior of the form of
`W'`, the pull-back of `completionForm` along the inclusion of `W'` in the completion. -/
theorem isSymplecticMap_truncationInteriorDiffeomorph (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hbandr : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    (hW : IsStrongFilling σW U Y) (ι : C(W, M))
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1)
    (hsrc : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hdim : Module.finrank ℝ E = n + 1) (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y)
    (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs))
    (hισ : SmoothForm.mpullback _ hιs
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I (fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)) p (Y p) =
      correctedLiouvilleField k α hα hs hσ hh ⟨ι p, hι p⟩) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    haveI := hW.isManifold_truncationChartedSpace
      (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    SmoothTwoForm.IsSymplecticMap
      (SmoothForm.mpullback Subtype.val
        ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff
        (SmoothForm.mpullback Subtype.val
          (contMDiff_subtypeVal_scalarRegularSublevel
            (IsStrongFilling.isRegularValue_completionHeight (h := hW)
              (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le)
            finrank_euclideanSpace_fin (by simp) hW.contMDiff_completionHeight)
          hW.completionForm))
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ)
      (truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
        (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hW hι hιs hισ hdim) hεr hcollar hιinj
        hband hcover) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hW hι hιs hισ hdim
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have _ := hW.isManifold_truncationChartedSpace hT.le
  set q := truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε hιW hεr
    hcollar hιinj hband hcover
  set G := completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he
  -- The inclusion `j` of the charted interior of the truncation into the completion.
  have hj := isLocalDiffeomorph_coe_interior_scalarRegularSublevel
    (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT.le) finrank_euclideanSpace_fin
    (by simp) hW.contMDiff_completionHeight
  rw [SmoothTwoForm.isSymplecticMap_iff_mpullback_eq q.contMDiff, SmoothForm.mpullback_eq_iff]
  funext z
  -- Read in `M`, the map `q` is `G ∘ j`, and `G` is a local diffeomorphism at `j z`.
  have hqG : Subtype.val ∘ ⇑q =
      G ∘ fun z : (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} ↦
        ((z : {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)}) : hW.Completion) :=
    val_comp_truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε hιW hεr
      hcollar hιinj hband hcover
  have hGz := isLocalDiffeomorphAt_completionMap_of_mem_interior f hW ι hk hε.le hkε hsrc e he
    hT.le le_rfl hιW hεr hcollar z
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    ← mpullback_comp_at (q.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero),
    ← mpullback_comp_at
      (((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff.mdifferentiableAt
        (by simp))
      ((contMDiff_subtypeVal_scalarRegularSublevel
        (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT.le)
        finrank_euclideanSpace_fin (by simp) hW.contMDiff_completionHeight).mdifferentiableAt
          (by simp)),
    hqG, mpullback_comp_at ((hj z).mdifferentiableAt (by simp)) (hGz.mdifferentiableAt (by simp))]
  refine mpullback_apply_congr ?_
  -- The completion map pulls `σ` back to `completionForm` at `j z`, by the two kinds of points.
  rcases (IsStrongFilling.interior_setOf_completionHeight_le (h := hW) hT.le).subset z.property with
    ⟨p, hp, hpz⟩ | ⟨⟨t, x⟩, ⟨ht, -⟩, htz⟩
  · rw [← hpz]
    exact mpullback_completionMap_toCompletion_apply f hW ι e.toHomeomorph hk hε.le hkε hsrc he
      (contMDiff_subtypeVal.comp hιs)
      ((SmoothForm.mpullback_mpullback _ _ hιs contMDiff_subtypeVal σ).symm.trans hισ) hp
  · rw [← htz]
    exact mpullback_completionMap_completionEnd_apply f hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr
      hprim hW ι hε hkε hsrc e he hι hιs hισ hιY hεr hcollar ht.1 ht.2 x

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [I.Boundaryless] [T2Space M] in
/-- Over an interior point `p` of `W`, the completion map pulls the corrected primitive back to
minus the primitive of the completion. -/
private theorem correctedPrimitive_completionMap_toCompletion (hα : IsCircleConnectionForm α)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs))
    (hW : IsStrongFilling σW U Y) (ι : C(W, M))
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃ₜ
        (𝓡∂ (n + 1)).boundary W)
    {ε : ℝ} (hk : 0 < k) (hε : 0 ≤ ε) (hkε : π * k * ε ^ 2 < 1)
    (hsrc : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs))
    (hισ : SmoothForm.mpullback _ hιs
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I (fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)) p (Y p) =
      correctedLiouvilleField k α hα hs hσ hh ⟨ι p, hι p⟩)
    {p : W} (hp : p ∈ (𝓡∂ (n + 1)).interior W) {c : hW.Completion} (hc : hW.toCompletion p = c)
    (hGd : MDifferentiableAt (𝓡 (n + 1)) I (completionMap f hW ι e hk hε hkε hsrc he) c)
    (hG : completionMap f hW ι e hk hε hkε hsrc he c ∈ nonzeroOpens hs)
    (v : Fin 1 → TangentSpace (𝓡 (n + 1)) c) :
    (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
        ⟨_, hG⟩ (fun i ↦ mfderiv (𝓡 (n + 1)) I (completionMap f hW ι e hk hε hkε hsrc he) c (v i)) =
      -hW.completionPrimitive.val c v := by
  have := nonempty_fiber_of_nonempty Circle P
  subst hc
  set ι' : W → nonzeroOpens hs := fun p ↦ ⟨ι p, hι p⟩
  have hTo := hW.isLocalDiffeomorphAt_toCompletion hp
  choose w hw using fun i ↦ (hTo.isInvertible_mfderiv (by simp)).surjective (v i)
  obtain rfl : v = fun i ↦ mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) hW.toCompletion p (w i) :=
    funext fun i ↦ (hw i).symm
  -- Read through `toCompletion`, the completion map is `ι`.
  rw [apply_mfderiv_mfderiv_eq_mpullback_apply_of_eventuallyEq (Φ := ι')
    (.of_eq (funext fun p ↦ completionMap_toCompletion f hW ι e hk hε hkε hsrc he p)) hGd
    (hTo.mdifferentiableAt (by simp))]
  -- `ι` pulls `λ' = ι_{X'} σ` back to `ι_Y σ_W`, which is `-λ̂` read on `W`.
  have h1 := DFunLike.congr_fun (congrFun (mpullback_interior ι' Y _
    (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ).val hιY) p) w
  rw [correctedLiouvilleField_def, hσ.interior_interiorEquiv_symm,
    (SmoothForm.mpullback_eq_iff hιs).1 hισ] at h1
  have h2 : -hW.completionPrimitive.val (hW.toCompletion p)
      (fun i ↦ mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) hW.toCompletion p (w i)) =
        RoughForm.interior Y σW.val p w := by
    rw [← mpullback_apply, hW.mpullback_toCompletion_completionPrimitive_apply p]
    simp
  rw [h1, h2]

/-- On the end below `T`, the completion map pulls the corrected primitive back to minus the
primitive of the completion. -/
private theorem correctedPrimitive_completionMap_completionEnd (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hbandr : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    (hW : IsStrongFilling σW U Y) (ι : C(W, M))
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1)
    (hsrc : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs))
    (hισ : SmoothForm.mpullback _ hιs
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I (fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)) p (Y p) =
      correctedLiouvilleField k α hα hs hσ hh ⟨ι p, hι p⟩)
    (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    {t : ℝ} (htc : -hW.collarWidth < t) (htT : t < -log (1 - π * k * ε ^ 2))
    (hρ : radialRadius k ε t < r₁) (x : (𝓡∂ (n + 1)).boundary W)
    {c : hW.Completion} (hc : hW.completionEnd (t, x) = c)
    (hGd : MDifferentiableAt (𝓡 (n + 1)) I
      (completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he) c)
    (hG : completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he c ∈ nonzeroOpens hs)
    (v : Fin 1 → TangentSpace (𝓡 (n + 1)) c) :
    (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val
        ⟨_, hG⟩ (fun i ↦ mfderiv (𝓡 (n + 1)) I
          (completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he) c (v i)) =
      -hW.completionPrimitive.val c v := by
  have := nonempty_fiber_of_nonempty Circle P
  subst hc
  have heq := completionMap_comp_completionEnd_eventuallyEq_radialMap f hk hs h0 hbandr hW ι hε
    hkε hsrc e he hεr hcollar htc htT hρ x
  have hEnd := hW.isLocalDiffeomorphOn_completionEnd ⟨(t, x), htc, trivial⟩
  choose w hw using fun i ↦ (hEnd.isInvertible_mfderiv (by simp)).surjective (v i)
  obtain rfl : v = fun i ↦
      mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) hW.completionEnd (t, x) (w i) :=
    funext fun i ↦ (hw i).symm
  -- Read on the end near `(t, x)`, the completion map is `radialMap`.
  rw [apply_mfderiv_mfderiv_eq_mpullback_apply_of_eventuallyEq heq hGd
    (hEnd.mdifferentiableAt (by simp))]
  -- The radial map pulls `λ'` back to `-(e^t α)`, which is `-λ̂` read on the end.
  have h1 := DFunLike.congr_fun (mpullback_radialMap_correctedPrimitive f hk hα hασ hcurv hτ hΨ hs
    h0 hσ hh hbandr hprim hW hιs hισ hιY e.toEquiv hε hkε hεr he htT hρ x) w
  have h2 := DFunLike.congr_fun
    (hW.mpullback_completionEnd_completionPrimitive (t, x) ⟨htc, trivial⟩) w
  rw [mpullback_apply] at h2
  rw [SmoothForm.symplectization_neg, NegMemClass.coe_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply] at h1
  rw [h1, h2]

/-- **The interior diffeomorphism of the truncation pulls the corrected primitive back to the
Liouville primitive.** In the setting of `isSymplecticMap_truncationInteriorDiffeomorph`, the
diffeomorphism `truncationInteriorDiffeomorph`, from the charted interior of the truncation
`W' = {completionHeight ≤ T}`, `T = -log (1 - π k ε²)`, onto `nonzeroOpens hs`, pulls the
corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` back to the restriction to that interior
of `ι_{Y'} σ_{W'}`, where `σ_{W'}` and `Y'` are the pull-backs of `completionForm` and of
`completionField` along the inclusion of `W'` in the completion. -/
theorem mpullback_truncationInteriorDiffeomorph_correctedPrimitive (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hbandr : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    (hW : IsStrongFilling σW U Y) (ι : C(W, M))
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1)
    (hsrc : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hdim : Module.finrank ℝ E = n + 1) (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y)
    (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs))
    (hισ : SmoothForm.mpullback _ hιs
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) = σW)
    (hιY : ∀ p, mfderiv (𝓡∂ (n + 1)) I (fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)) p (Y p) =
      correctedLiouvilleField k α hα hs hσ hh ⟨ι p, hι p⟩) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    haveI := hW.isManifold_truncationChartedSpace
      (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    mpullback (𝓡 (n + 1)) I
        (truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
          (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hW hι hιs hισ hdim) hεr hcollar hιinj
          hband hcover)
        (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
          ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩)).val =
      mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val
        (RoughForm.interior
          (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) Subtype.val hW.completionField)
          (SmoothForm.mpullback Subtype.val
            (contMDiff_subtypeVal_scalarRegularSublevel
              (IsStrongFilling.isRegularValue_completionHeight (h := hW)
                (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le)
              finrank_euclideanSpace_fin (by simp) hW.contMDiff_completionHeight)
            hW.completionForm).val) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hιW := isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hW hι hιs hισ hdim
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have _ := hW.isManifold_truncationChartedSpace hT.le
  set q := truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε hιW hεr
    hcollar hιinj hband hcover
  set G := completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  -- The right side is the pull-back of `-λ̂` along the inclusion `j` of the interior.
  rw [IsStrongFilling.interior_mpullback_completionField_completionForm (h := hW) hT.le,
    SmoothForm.coe_mpullback]
  funext z
  rw [← mpullback_comp_at
      (((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff.mdifferentiableAt
        (by simp))
      ((contMDiff_subtypeVal_scalarRegularSublevel
        (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT.le)
        finrank_euclideanSpace_fin (by simp) hW.contMDiff_completionHeight).mdifferentiableAt
          (by simp))]
  ext w
  -- Read in `M`, the map `q` is `G ∘ j`, and `G` is a local diffeomorphism at `j z`.
  have hqG := val_comp_truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε
    hιW hεr hcollar hιinj hband hcover
  have hj := isLocalDiffeomorph_coe_interior_scalarRegularSublevel
    (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT.le) finrank_euclideanSpace_fin
    (by simp) hW.contMDiff_completionHeight z
  have hGd := (isLocalDiffeomorphAt_completionMap_of_mem_interior f hW ι hk hε.le hkε hsrc e he
    hT.le le_rfl hιW hεr hcollar z).mdifferentiableAt (by simp)
  have hG : G ((z : {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)}) : hW.Completion) ∈
      nonzeroOpens hs := congrFun hqG z ▸ (q z).property
  rw [← apply_mfderiv_mfderiv_eq_mpullback_apply_of_eventuallyEq (G := G)
      (φ := Subtype.val ∘ Subtype.val) (Φ := q) (.of_eq hqG.symm) hGd
      (hj.mdifferentiableAt (by simp)) _ hG,
    mpullback_apply, NegMemClass.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  -- The two kinds of points of the interior of the truncation.
  rcases (IsStrongFilling.interior_setOf_completionHeight_le (h := hW) hT.le).subset z.property with
    ⟨p, hp, hpz⟩ | ⟨⟨t, x⟩, ⟨ht, -⟩, htz⟩
  · exact correctedPrimitive_completionMap_toCompletion f hα hs hσ hh hW ι e.toHomeomorph hk hε.le
      hkε hsrc he hι hιs hισ hιY hp hpz hGd hG _
  · exact correctedPrimitive_completionMap_completionEnd f hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr
      hprim hW ι hε hkε hsrc e he hι hιs hισ hιY hεr hcollar
      ((neg_neg_of_pos hW.collarWidth_pos).trans_le ht.1) ht.2
      ((radialRadius_le hk' hε.le hkε.le ht.1).trans_lt hεr) x htz hGd hG _


end TruncationInterior

end PowerBundle

end SymplecticGeometry

end
