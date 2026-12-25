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
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Instances.AddCircle
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.Instances.AddCircle
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Analysis.Calculus.DifferentialForm.Poincare
import SymplecticGeometry.Topology.MetricSpace.Tube
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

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
from that on `ℝ × F` (`Function.Periodic.contMDiff_uncurry_lift_iff`). Moser's argument with a
parameter in the compact manifold `AddCircle 1`, relative to the compact set `{0}`, in
`Moser/Family.lean`,
`TauCeti.SmoothTwoForm.exists_contMDiff_diffeomorph_fix_eventually_mpullback_eq_of_mextDeriv_eq_sub`
then gives the maps `χ_p`, `p ∈ AddCircle 1`, and `χ_t` is `χ_p` at the class
of `t`; it is periodic because it factors through the circle. The neighbourhood of `0` on which
that theorem pulls `σ_p` back to `ω₀` serves every parameter at once, which gives the ball.

`exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq_of_extDeriv_eq_zero`
needs no primitive: for a periodic family of closed two-forms `σ_t` on a ball about `0`, all equal
to a nondegenerate `ω₀` at `0`, it takes for `β_t` Tau Ceti's Poincaré homotopy operator
`TauCeti.poincareHomotopy 0 (σ_t - ω₀)`, a primitive of `σ_t - ω₀` on the ball
(`StarConvex.extDeriv_poincareHomotopy`), jointly smooth in `(t, y)`
(`Convex.contDiffOn_uncurry_poincareHomotopy`), with zero derivative at `0`
(`TauCeti.hasFDerivAt_poincareHomotopy_self`). It multiplies `β_t` by a bump function equal to `1`
near `0` and supported in the ball, applies the theorem above to the forms `ω₀ + dβ_t`, which equal
`σ_t` near `0`, and shrinks the ball, uniformly in `t` by compactness of `[0, 1]` and periodicity,
so that every `χ_t` maps it into the region where the two families agree.

This is the step of the proof of Darboux's theorem along a loop in which Moser's argument is run
for all points of the loop at once; see McDuff–Salamon, §3.2, for Moser's argument.

## Main results

* `SymplecticGeometry.exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq`: Moser's
  argument for a periodic family of two-forms on a vector space, relative to the origin.
* `exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq_of_extDeriv_eq_zero`:
  the same for a periodic family of closed two-forms on a ball, equal to `ω₀` at the origin.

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
        (fun q : AddCircle (1 : ℝ) × F ↦ hGp.lift q.1 q.2) :=
    hGp.contMDiff_uncurry_lift_iff.2 (contMDiff_prod_modelWithCornersSelf_iff.2 hG.contMDiff)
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
    exact contMDiff_iff_contDiff.mp (contMDiff_prod_modelWithCornersSelf_iff.1 h)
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

/-- **Moser's argument for a periodic family of closed forms on a ball, relative to the origin.**
Let `ω₀` be a constant nondegenerate two-form on `F` and `σ_t`, `t ∈ ℝ`, two-forms on the ball
of radius `r > 0` about `0`, of period `1` in `t`, jointly smooth in `(t, y)` there, closed, and
equal to `ω₀` at `0`. Then there are diffeomorphisms `χ_t` of `F`, of period `1` in `t` and
jointly smooth in `(t, y)`, with `χ_t(0) = 0` and `D χ_t(0) = id`, and a radius `ρ > 0` such
that, for every `t`, `χ_t` maps the ball of radius `ρ` into the ball of radius `r` and
`χ_t^* σ_t = ω₀` on it.

The primitive of `σ_t - ω₀` is its Poincaré homotopy operator with centre `0`, cut off away from
`0`, call it `β_t`; `exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq` then applies
to the family `ω₀ + dβ_t`, which agrees with `σ_t` near `0`. -/
theorem exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq_of_extDeriv_eq_zero
    {ω₀ : F [⋀^Fin 2]→L[ℝ] ℝ} {σ : ℝ → F → F [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ} (hr : 0 < r)
    (hσp : Periodic σ 1) (hσ : ContDiffOn ℝ ∞ (fun q : ℝ × F ↦ σ q.1 q.2) (univ ×ˢ ball 0 r))
    (hdσ : ∀ t, ∀ y ∈ ball (0 : F) r, extDeriv (σ t) y = 0) (hσ0 : ∀ t, σ t 0 = ω₀)
    (hω₀ : (MultilinearMap.toBilinMap ω₀.toMultilinearMap).Nondegenerate) :
    ∃ χ : ℝ → F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F, ContDiff ℝ ∞ (fun q : ℝ × F ↦ χ q.1 q.2) ∧
      Periodic χ 1 ∧ (∀ t, χ t 0 = 0) ∧ (∀ t, fderiv ℝ (χ t) 0 = ContinuousLinearMap.id ℝ F) ∧
      ∃ ρ > 0, ∀ t, MapsTo (χ t) (ball 0 ρ) (ball 0 r) ∧ ∀ y ∈ ball (0 : F) ρ,
        (σ t (χ t y)).compContinuousLinearMap (fderiv ℝ (χ t) y) = ω₀ := by
  have hball : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : F) r) := isOpen_univ.prod isOpen_ball
  have hσt (t : ℝ) : ContDiffOn ℝ ∞ (σ t) (ball 0 r) :=
    hσ.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨mem_univ _, hy⟩
  -- The radial primitive `β_t` of `σ_t - ω₀` on the ball.
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ → F → F [⋀^Fin 1]→L[ℝ] ℝ,
      β = fun t ↦ poincareHomotopy 0 (fun y ↦ σ t y - ω₀) := ⟨_, rfl⟩
  have hβs : ContDiffOn ℝ ∞ (fun q : ℝ × F ↦ β q.1 q.2) (univ ×ˢ ball 0 r) := by
    subst hβdef
    have hω : ContDiffOn ℝ ∞ (uncurry fun t y ↦ σ t y - ω₀) (univ ×ˢ ball 0 r) :=
      hσ.sub contDiffOn_const
    have := Convex.contDiffOn_uncurry_poincareHomotopy (x₀ := (0 : F)) (n := 1) (r := ⊤)
      convex_univ uniqueDiffOn_univ (convex_ball (0 : F) r) isOpen_ball.uniqueDiffOn
      (mem_ball_self hr) hω
    exact this
  have hβp : Periodic β 1 := fun t ↦ by simp only [hβdef, hσp t]
  have hβ0 (t : ℝ) : β t 0 = 0 := by simp only [hβdef, poincareHomotopy_self]
  have hdβ (t : ℝ) {y : F} (hy : y ∈ ball (0 : F) r) : extDeriv (β t) y = σ t y - ω₀ := by
    rw [hβdef]
    refine ((convex_ball 0 r).starConvex (mem_ball_self hr)).extDeriv_poincareHomotopy isOpen_ball
      (((hσt t).sub contDiffOn_const).of_le (by simp)) (fun z hz ↦ ?_) hy
    rw [extDeriv, fderiv_sub_const, ← extDeriv, hdσ t z hz]
  have hβ0' (t : ℝ) : HasFDerivAt (β t) (0 : F →L[ℝ] F [⋀^Fin 1]→L[ℝ] ℝ) 0 := by
    rw [hβdef]
    refine hasFDerivAt_poincareHomotopy_self ?_
    have h : ContinuousAt (fun y ↦ σ t y - ω₀) 0 :=
      ((hσt t).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).sub
        continuousAt_const
    simpa [hσ0] using h.tendsto
  -- A cutoff equal to `1` on `closedBall 0 (r / 4)` and supported in `closedBall 0 (r / 2)`.
  let ψ : ContDiffBump (0 : F) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  obtain ⟨β', hβ'def⟩ : ∃ β' : ℝ → F → F [⋀^Fin 1]→L[ℝ] ℝ, β' = fun t y ↦ ψ y • β t y :=
    ⟨_, rfl⟩
  have hβ' : ContDiff ℝ ∞ (fun q : ℝ × F ↦ β' q.1 q.2) := by
    subst hβ'def
    refine hβs.contDiff_smul_of_tsupport_subset (ψ := fun q : ℝ × F ↦ ψ q.2) hball
      (ψ.contDiff.comp contDiff_snd).contDiffOn ?_
    refine (tsupport_comp_subset_preimage ψ continuous_snd).trans fun q hq ↦ ⟨mem_univ _, ?_⟩
    rw [mem_preimage, ψ.tsupport_eq] at hq
    exact closedBall_subset_ball (half_lt_self hr) hq
  have hβ'p : Periodic β' 1 := fun t ↦ by simp only [hβ'def, hβp t]
  have hβ'eq (t : ℝ) {y : F} (hy : y ∈ ball (0 : F) (r / 4)) : β' t =ᶠ[𝓝 y] β t := by
    filter_upwards [ψ.eventuallyEq_one_of_mem_ball hy] with z hz
    simp [hβ'def, show ψ z = 1 from hz]
  -- The modified family `σ'_t = ω₀ + dβ'_t`, which agrees with `σ_t` on `ball 0 (r / 4)`.
  obtain ⟨σ', hσ'def⟩ : ∃ σ' : ℝ → F → F [⋀^Fin 2]→L[ℝ] ℝ,
      σ' = fun t y ↦ ω₀ + extDeriv (β' t) y := ⟨_, rfl⟩
  have hσ'eq (t : ℝ) {y : F} (hy : y ∈ ball (0 : F) (r / 4)) : σ' t y = σ t y := by
    have hy' : y ∈ ball (0 : F) r := ball_subset_ball (by linarith) hy
    simp only [hσ'def]
    rw [(hβ'eq t hy).extDeriv_eq, hdβ t hy', add_sub_cancel]
  have hσ'p : Periodic σ' 1 := fun t ↦ by simp only [hσ'def, hβ'p t]
  have hσ' : ContDiff ℝ ∞ (fun q : ℝ × F ↦ σ' q.1 q.2) := by
    have h : (fun q : ℝ × F ↦ σ' q.1 q.2) = fun q ↦
        ω₀ + ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F ℝ (fderiv ℝ (β' q.1) q.2) := by
      funext q
      simp only [hσ'def, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
    rw [h]
    exact contDiff_const.add <|
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F ℝ).contDiff.comp
      (ContDiff.fderiv (f := fun (q : ℝ × F) (y : F) ↦ β' q.1 y)
        (hβ'.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp))
  obtain ⟨χ, hχs, hχp, -, hχ0, hχd, ρ₀, hρ₀, hχρ⟩ :=
    exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq hσ'p hβ'p hσ' hβ'
      (fun t y ↦ by rw [hσ'def]; exact (add_sub_cancel_left ω₀ _).symm)
      (fun t ↦ by simp only [hβ'def, hβ0, smul_zero])
      (fun t ↦ (hβ0' t).congr_of_eventuallyEq (hβ'eq t (mem_ball_self (by positivity))))
      (fun t s _ ↦ by
        rwa [hσ'eq t (mem_ball_self (by positivity)), hσ0, sub_self, smul_zero, add_zero])
  -- One radius `ρ₁` on which every `χ_t` maps into `ball 0 (r / 4)`, by compactness of `[0, 1]`
  -- and periodicity.
  obtain ⟨ρ₁, hρ₁, hχρ₁⟩ : ∃ ρ₁ > 0, ∀ t, MapsTo (χ t) (ball 0 ρ₁) (ball 0 (r / 4)) := by
    have hU : IsOpen {q : ℝ × F | χ q.1 q.2 ∈ ball (0 : F) (r / 4)} :=
      isOpen_ball.preimage hχs.continuous
    obtain ⟨ρ₁, hρ₁, hρ₁U⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_prod_ball_subset (y := (0 : F)) hU
        fun q hq ↦ by
          obtain ⟨-, h0⟩ := hq
          simp [mem_singleton_iff.1 h0, hχ0, show (0 : ℝ) < r / 4 by positivity]
    refine ⟨ρ₁, hρ₁, fun t y hy ↦ ?_⟩
    obtain ⟨s, hs, hst⟩ := hχp.exists_mem_Ico₀ one_pos t
    rw [hst]
    exact hρ₁U (mk_mem_prod (Ico_subset_Icc_self hs) hy)
  refine ⟨χ, hχs, hχp, hχ0, hχd, min ρ₀ ρ₁, lt_min hρ₀ hρ₁, fun t ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · exact ball_subset_ball (by linarith) (hχρ₁ t (ball_subset_ball (min_le_right _ _) hy))
  · rw [← hσ'eq t (hχρ₁ t (ball_subset_ball (min_le_right _ _) hy))]
    exact hχρ t y (ball_subset_ball (min_le_left _ _) hy)

end SymplecticGeometry

end
