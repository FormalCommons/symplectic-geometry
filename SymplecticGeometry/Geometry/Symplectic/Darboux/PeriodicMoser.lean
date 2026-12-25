/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import SymplecticGeometry.Geometry.Symplectic.Moser.Family
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Moser's argument for a periodic family of forms on a vector space

Let `F` be a finite-dimensional real normed space, `ω₀` a constant two-form on `F`, and
`σ_t`, `t ∈ ℝ`, a family of two-forms on `F` of period `1` in `t`, jointly smooth in `(t, y)`, with
a family of primitives `β_t` of `σ_t - ω₀`, also of period `1` and jointly smooth, that vanish to
first order at the origin. If the forms `ω₀ + s (σ_t(0) - ω₀)`, `s ∈ [0, 1]`, are nondegenerate,
then `SymplecticGeometry.exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq` gives
diffeomorphisms `χ_t` of `F`, of period `1` in `t` and jointly smooth in `(t, y)`, that fix the
origin with differential the identity there and pull `σ_t` back to `ω₀` on one ball around the
origin for all `t`.

The proof reads `σ` and `β` as smooth families of forms over the circle `AddCircle 1`, through
the periodic lifts `Function.Periodic.lift`: their joint smoothness on `AddCircle 1 × F` follows
from that on `ℝ × F`, since the quotient map `ℝ × F → AddCircle 1 × F` is a surjective local
diffeomorphism (Tau Ceti's `AddCircle.isLocalDiffeomorph_coe` and
`IsLocalDiffeomorph.contMDiff_comp_iff`). Moser's argument with a parameter in the compact
manifold `AddCircle 1`, relative to the compact set `{0}`, in `Moser/Family.lean`,
`TauCeti.SmoothTwoForm.exists_contMDiff_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub`
then gives the maps `χ_p`, `p ∈ AddCircle 1`, and `χ_t` is `χ_p` at the class
of `t`; it is periodic because it factors through the circle. The neighbourhood of `0` on which
that theorem pulls `σ_p` back to `ω₀` serves every parameter at once, which gives the ball.

This is the step of the proof of Darboux's theorem along a loop in which Moser's argument is run
for all points of the loop at once; see McDuff–Salamon, §3.2, for Moser's argument.

## Main results

* `SymplecticGeometry.exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq`: Moser's
  argument for a periodic family of two-forms on a vector space, relative to the origin.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.2
  (Moser's argument).
-/

public section

open Set Function Metric Filter TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Moser's argument for a periodic family of forms on a vector space, relative to the
origin.** Let `F` be a finite-dimensional real normed space, `ω₀` a constant two-form on `F`, and
`σ_t` two-forms and `β_t` one-forms on `F`, `t ∈ ℝ`, of period `1` in `t` and jointly smooth in
`(t, y)`, with `dβ_t = σ_t - ω₀`, such that `β_t` vanishes at `0` with zero derivative there and
every form `ω₀ + s (σ_t(0) - ω₀)`, `s ∈ [0, 1]`, is nondegenerate. Then there are
diffeomorphisms `χ_t` of `F`, of period `1` in `t`, jointly smooth in `(t, y)`, all equal to the
identity outside one compact set, with `χ_t(0) = 0` and `D χ_t(0) = id`, and a radius `ρ > 0`
such that `χ_t^* σ_t = ω₀` on the ball of radius `ρ` about `0` for every `t`. -/
theorem exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq
    {ω₀ : F [⋀^Fin 2]→L[ℝ] ℝ} {σ : ℝ → F → F [⋀^Fin 2]→L[ℝ] ℝ}
    {β : ℝ → F → F [⋀^Fin 1]→L[ℝ] ℝ} (hσp : Periodic σ 1) (hβp : Periodic β 1)
    (hσ : ContDiff ℝ ∞ fun q : ℝ × F ↦ σ q.1 q.2) (hβ : ContDiff ℝ ∞ fun q : ℝ × F ↦ β q.1 q.2)
    (hdβ : ∀ t y, extDeriv (β t) y = σ t y - ω₀) (hβ0 : ∀ t, β t 0 = 0)
    (hβ0' : ∀ t, HasFDerivAt (β t) (0 : F →L[ℝ] F [⋀^Fin 1]→L[ℝ] ℝ) 0)
    (hnd : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (MultilinearMap.toBilinMap (ω₀ + s • (σ t 0 - ω₀)).toMultilinearMap).Nondegenerate) :
    ∃ χ : ℝ → F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F, ContDiff ℝ ∞ (fun q : ℝ × F ↦ χ q.1 q.2) ∧
      Periodic χ 1 ∧ (∃ C, IsCompact C ∧ ∀ t, ∀ y ∉ C, χ t y = y) ∧ (∀ t, χ t 0 = 0) ∧
      (∀ t, fderiv ℝ (χ t) 0 = ContinuousLinearMap.id ℝ F) ∧
      ∃ ρ > 0, ∀ t, ∀ y ∈ ball (0 : F) ρ,
        (σ t (χ t y)).compContinuousLinearMap (fderiv ℝ (χ t) y) = ω₀ := by
  -- Joint smoothness on `AddCircle 1 × F` of the lift of a family of period `1`.
  have hlift {k : ℕ} {G : ℝ → F → F [⋀^Fin k]→L[ℝ] ℝ} (hGp : Periodic G 1)
      (hG : ContDiff ℝ ∞ fun q : ℝ × F ↦ G q.1 q.2) :
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun q : AddCircle (1 : ℝ) × F ↦ hGp.lift q.1 q.2) := by
    rw [← ((AddCircle.isLocalDiffeomorph_coe 1 ∞).prodMap
      (Diffeomorph.refl 𝓘(ℝ, F) F ∞).isLocalDiffeomorph).contMDiff_comp_iff
      (QuotientAddGroup.mk_surjective.prodMap surjective_id) le_rfl]
    have h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun q : ℝ × F ↦ G q.1 q.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hG.contMDiff
    convert h using 1
    funext q
    exact congrFun (hGp.lift_coe q.1) q.2
  have hslice {k : ℕ} {G : ℝ → F → F [⋀^Fin k]→L[ℝ] ℝ} (hGp : Periodic G 1)
      (hG : ContDiff ℝ ∞ fun q : ℝ × F ↦ G q.1 q.2) (p : AddCircle (1 : ℝ)) :
      ContDiff ℝ ∞ (hGp.lift p) :=
    contMDiff_iff_contDiff.mp ((hlift hGp hG).comp (contMDiff_const.prodMk contMDiff_id))
  -- The slices as smooth forms on `F`, indexed by the circle.
  let σf : AddCircle (1 : ℝ) → SmoothTwoForm 𝓘(ℝ, F) F := fun p ↦
    ⟨hσp.lift p, (isSmoothForm_modelSpace_iff.2 (hslice hσp hσ p)).mem_smoothBundleForms⟩
  let βf : AddCircle (1 : ℝ) → SmoothForm 𝓘(ℝ, F) F ℝ 1 := fun p ↦
    ⟨hβp.lift p, (isSmoothForm_modelSpace_iff.2 (hslice hβp hβ p)).mem_smoothBundleForms⟩
  let ω₀f : SmoothTwoForm 𝓘(ℝ, F) F :=
    ⟨fun _ ↦ ω₀, (isSmoothForm_modelSpace_iff.2 contDiff_const).mem_smoothBundleForms⟩
  obtain ⟨Sg, hSg⟩ :=
    isSmoothFamily_def.mp (IsSmoothFamily.of_contMDiff_val (α := σf) (hlift hσp hσ))
  obtain ⟨B, hB⟩ :=
    isSmoothFamily_def.mp (IsSmoothFamily.of_contMDiff_val (α := βf) (hlift hβp hβ))
  have hω₀ : ω₀f.IsClosed := (SmoothForm.isClosed_def _).2 (mextDeriv_const ω₀)
  have hσf (t : ℝ) : (σf t).val = σ t := hσp.lift_coe t
  have hβf (t : ℝ) : (βf t).val = β t := hβp.lift_coe t
  obtain ⟨χ, hχs, ⟨C, hC, hχC⟩, hχ0, hχ, hχd⟩ :=
    SmoothTwoForm.exists_contMDiff_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub
      hω₀ Sg B isCompact_univ (isCompact_singleton (x := (0 : F)))
      (fun p _ ↦ by
        induction p using QuotientAddGroup.induction_on with | H t => ?_
        rw [hB, hSg]
        funext y
        rw [mextDeriv_eq_extDeriv, SmoothBundleForm.sub_apply, hβf, hσf, hdβ]
        -- The value of `ω₀f` is `ω₀` by definition, in the tangent spaces of `F`, which are `F`
        -- by definition.
        rfl)
      (fun p _ x hx ↦ by
        induction p using QuotientAddGroup.induction_on with | H t => ?_
        rw [mem_singleton_iff.1 hx, hB, hβf]
        exact hβ0 t)
      (fun p _ x hx s hs ↦ by
        induction p using QuotientAddGroup.induction_on with | H t => ?_
        rw [mem_singleton_iff.1 hx, hSg, SmoothForm.bilinFormAt_def, SmoothBundleForm.add_apply,
          SmoothBundleForm.smul_apply, SmoothBundleForm.sub_apply, hσf]
        exact hnd t s hs)
  refine ⟨fun t ↦ χ t, ?_, fun t ↦ congrArg χ (AddCircle.coe_add_period 1 t),
    ⟨C, hC, fun t ↦ hχC t⟩, fun t ↦ hχ0 t 0 (by rw [hB, hβf]; exact hβ0 t), fun t ↦ ?_, ?_⟩
  · have h := hχs.comp ((AddCircle.isLocalDiffeomorph_coe 1 ∞).contMDiff.prodMap
      (contMDiff_id (I := 𝓘(ℝ, F))))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.mp h
  · beta_reduce
    rw [← mfderiv_eq_fderiv']
    refine hχd t (mem_univ _) 0 rfl ?_
    rw [hB, RoughForm.inChartAt_modelSpace, hβf]
    exact hβ0' t
  · rw [nhdsSet_singleton, Metric.eventually_nhds_iff_ball] at hχ
    obtain ⟨ρ, hρ, hχρ⟩ := hχ
    refine ⟨ρ, hρ, fun t y hy ↦ ?_⟩
    have h := hχρ y hy t (mem_univ _)
    rw [hSg, SmoothForm.coe_mpullback, mpullback_eq_flat, hσf] at h
    exact h

end SymplecticGeometry

end
