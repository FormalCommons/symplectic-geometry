/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The radial derivative of the polar map of the disc bundle at the zero section

Let `Q → B` be a principal `Circle`-bundle and `k` an integer. The polar map
`SymplecticGeometry.PowerBundle.discBundlePolar Q k` sends a unitary frame `φ` of the fibre of
`PowerBundle Q k` over `x` and `r` to `r • φ 1` in the disc bundle of area `1/k`, and sends
`(φ, 0)` to the point of the zero section over `x`. This file computes its derivative there in
the radial direction `(0, 1)`, up to the tangent space of the zero section: the normal class of
that tangent vector is the class of the unit vector `φ 1`, under the identification
`SymplecticGeometry.PowerBundle.discBundleZeroSectionNormalEquiv` of the normal space of the zero
section with the fibre of `PowerBundle Q k`.

This is the step of Giroux's Section A that identifies the value at `r = 0` of a section pulled
back along the tube in polar coordinates and divided by the radius.

## Main results

* `SymplecticGeometry.PowerBundle.normalClass_mfderiv_discBundlePolar_zero`: the normal class of
  the derivative of the polar map at `(φ, 0)` on `(0, 1)` is the class of `φ 1`.

## Implementation notes

The derivative on `(0, 1)` is that of the slice `r ↦ discBundlePolar Q k (φ, r)` at `0` on `1`
(Tau Ceti's `MDifferentiableAt.mfderiv_uncurry_apply_zero_mk`). Read in the total space of
`PowerBundle Q k`, this slice is near `0` the line `r ↦ r • φ 1` of the fibre over `x`, whose
velocity has vertical part `φ 1`
(`TauCeti.Bundle.zeroSectionVerticalPart_mfderiv_totalSpaceMk_comp`), and
`discBundleZeroSectionNormalEquiv_normalClass` reads the normal class through that vertical part.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'
  SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] {k : ℤ}

/-- **The radial derivative of the polar map at the zero section.** For a unitary frame `φ` of
the fibre of `PowerBundle Q k` over `x`, the derivative of the polar map `discBundlePolar Q k` at
`(φ, 0)`, a point of the zero section, on the radial vector `(0, 1)` has the normal class to the
zero section that corresponds to the unit vector `φ 1` under
`discBundleZeroSectionNormalEquiv`. -/
theorem normalClass_mfderiv_discBundlePolar_zero (x : B)
    (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) :
    (discBundleZeroSection IB Q k).isImmersion.normalClass x ENat.coe_top_ne_zero
        (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar Q k)
          (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, 0) (0, 1)) =
      (discBundleZeroSectionNormalEquiv IB Q k x).symm (φ.frame 1) := by
  set Φ := ManifoldTotalSpace.homeomorph Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)
    ⟨x, φ⟩
  set e := ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)
  -- The polar map is smooth near `(φ, 0)`.
  have hU : {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
      π * k * p.2 ^ 2 < 1} ∈ nhds (Φ, (0 : ℝ)) :=
    (isOpen_lt (continuous_const.mul (continuous_snd.pow 2)) continuous_const).mem_nhds
      (by simp)
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (Φ, 0) :=
    ((contMDiffOn_discBundlePolar IB Q k).contMDiffAt hU).mdifferentiableAt (by simp)
  have hslice : MDifferentiableAt 𝓘(ℝ) (IB.prod 𝓘(ℝ, PowerModel k))
      (fun r : ℝ ↦ discBundlePolar Q k (Φ, r)) 0 :=
    hpolar.comp (0 : ℝ) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  -- Read in the total space, the slice `r ↦ discBundlePolar Q k (Φ, r)` is the line `r ↦ r • φ 1`
  -- near `0`.
  have hline : (e.symm ∘ Subtype.val) ∘ (fun r : ℝ ↦ discBundlePolar Q k (Φ, r)) =ᶠ[nhds 0]
      fun r ↦ TotalSpace.mk' (PowerModel k) x
        (ContinuousLinearMap.toSpanSingleton ℝ (φ.frame 1) r) := by
    have h0 : {r : ℝ | π * k * r ^ 2 < 1} ∈ nhds (0 : ℝ) :=
      (isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const).mem_nhds
        (by simp)
    filter_upwards [h0] with r hr
    simp [val_discBundlePolar (p := (Φ, r)) hr, e, Φ]
  have key : ∀ y, discBundlePolar Q k (Φ, 0) = y →
      mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) (IB.prod 𝓘(ℝ, PowerModel k)) e.symm y
          (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
            (discBundlePolar Q k) (Φ, 0) (0, 1)) =
        mfderiv 𝓘(ℝ) (IB.prod 𝓘(ℝ, PowerModel k))
          (fun r ↦ TotalSpace.mk' (PowerModel k) x
            (ContinuousLinearMap.toSpanSingleton ℝ (φ.frame 1) r)) 0 1 := by
    rintro _ rfl
    have he : MDifferentiableAt (IB.prod 𝓘(ℝ, PowerModel k)) (IB.prod 𝓘(ℝ, PowerModel k))
        e.symm (discBundlePolar Q k (Φ, 0) : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k)) :=
      (ManifoldTotalSpace.contMDiff_homeomorph_symm (IB := IB) ∞ (PowerModel k)
        (PowerBundle Q k) _).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (IB.prod 𝓘(ℝ, PowerModel k)) (IB.prod 𝓘(ℝ, PowerModel k))
        (Subtype.val : discBundleOpens Q k → _) (discBundlePolar Q k (Φ, 0)) :=
      contMDiff_subtypeVal.mdifferentiableAt (n := 1) (by simp)
    refine (congrArg _ ((hpolar.mfderiv_uncurry_apply_zero_mk
      (f := Function.curry (discBundlePolar Q k)) (1 : ℝ)).trans
        (TauCeti.Manifold.mfderiv_subtype_val_apply (I := IB.prod 𝓘(ℝ, PowerModel k))
          (discBundlePolar Q k (Φ, 0)) _).symm)).trans ?_
    refine ((mfderiv_comp_apply _ he hval _).symm.trans
      (mfderiv_comp_apply (0 : ℝ) (he.comp _ hval) hslice _).symm).trans ?_
    exact (DFunLike.congr_fun hline.mfderiv_eq (1 : ℝ)).trans (tangentSpaceCast_apply _ _ _)
  rw [ContinuousLinearEquiv.eq_symm_apply]
  refine ((discBundleZeroSectionNormalEquiv_normalClass x _).trans
    ((congrArg _ (key _ (by rw [discBundlePolar_zero IB Φ]; simp [Φ]))).trans
      (TauCeti.Bundle.zeroSectionVerticalPart_mfderiv_totalSpaceMk_comp (IB := IB) x _ 1))).trans
    ?_
  exact (ContinuousLinearMap.toSpanSingleton_apply _ _ _).trans (one_smul ℝ _)

end PowerBundle

end SymplecticGeometry

end
