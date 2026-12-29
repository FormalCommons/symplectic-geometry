/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Sobolev.Cylinder.ReflectedAdjoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary

/-!
# The reflected adjoint of a stationary field and its limits at the ends

The reflected adjoint `TauCeti.CylinderSobolev.reflectedAdjointCoeff a` of a coefficient field
`a` on jets of maps `ℝ × ℝ → F`
(`SymplecticGeometry.Analysis.Sobolev.Cylinder.ReflectedAdjoint.Basic`)
is the field of the formal adjoint of the operator of `a`, conjugated by the reflection
`(s, t) ↦ (-s, t)`. This file treats the stationary fields of Floer theory: the stationary
operator `∂ₛ + i ∂ₜ - i S_t` of a loop `S` that is infinitesimally symplectic for `Im ⟪·, ·⟫`
is its own reflected adjoint, and the reflection exchanges the two ends of the cylinder.

## Main results

* `SymplecticGeometry.Floer.reflectedAdjointCoeff_stationaryJetCoeff`: for a loop `S` that is
  infinitesimally symplectic for `Im ⟪·, ·⟫`, the stationary field
  `TauCeti.Floer.stationaryJetCoeff i S` is its own reflected adjoint, since `-i S_t` is
  self-adjoint for `Re ⟪·, ·⟫`.
* `SymplecticGeometry.Floer.tendstoUniformlyOn_reflectedAdjointCoeff_atBot` and
  `SymplecticGeometry.Floer.tendstoUniformlyOn_reflectedAdjointCoeff_atTop`: if `a` tends to that
  stationary field uniformly in `t ∈ [0, 1]` at one end of the cylinder, then `a†` tends to it at
  the other end.

The formal adjoint is computed as in Appendix C.1 of McDuff–Salamon; this file was not compared
with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix C.1][McDuffSalamon2012]
-/

public noncomputable section

open Complex Filter Set Topology TauCeti TauCeti.Floer
open ContinuousLinearMap (inl)
open TauCeti.CylinderSobolev (reflectedAdjointCoeff reflectedAdjointCoeff_apply
  norm_reflectedAdjointCoeff_sub_le)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace SymplecticGeometry.Floer

open ContinuousLinearMap (realAdjoint realAdjoint_eq_iff)

variable {a : ℝ × ℝ → F × F × F →L[ℝ] F}

section Limit

variable {S : ℝ → F →L[ℝ] F}

/-- **The stationary operator of a loop that is infinitesimally symplectic for `Im ⟪·, ·⟫` is
its own reflected adjoint.** Its zero-order part `-i S_t` is self-adjoint for `Re ⟪·, ·⟫`. -/
theorem reflectedAdjointCoeff_stationaryJetCoeff
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    reflectedAdjointCoeff
        (stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S) =
      stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S := by
  funext z
  have h : realAdjoint ((stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S
      (-z.1, z.2)).comp (inl ℝ F (F × F))) =
      (stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S
        z).comp (inl ℝ F (F × F)) := by
    refine (realAdjoint_eq_iff _ _).2 fun v w ↦ ?_
    have := hS z.2 v w
    simp [stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply, inner_smul_left,
      inner_smul_right, inner_neg_left, inner_neg_right]
    linarith
  ext v <;> simp [reflectedAdjointCoeff_apply, stationaryJetCoeff_apply, h]

/-- If `a` tends to the stationary field of `S` uniformly on `K` along `l`, and `S` is
infinitesimally symplectic for `Im ⟪·, ·⟫`, then the reflected adjoint field of `a` tends to the
same stationary field uniformly on `K` along any filter `l'` that `s ↦ -s` sends to `l`. -/
theorem tendstoUniformlyOn_reflectedAdjointCoeff_of_tendsto_neg
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) {l l' : Filter ℝ}
    (hl : Tendsto Neg.neg l' l) {K : Set ℝ}
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S (0, t))
      l K) :
    TendstoUniformlyOn (fun s t ↦ reflectedAdjointCoeff a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S (0, t))
      l' K := by
  refine (Metric.tendstoUniformlyOn_iff (X := F × F × F →L[ℝ] F)).2 fun ε hε ↦ ?_
  have hlim' := (Metric.tendstoUniformlyOn_iff (X := F × F × F →L[ℝ] F)).1 hlim ε hε
  filter_upwards [hl.eventually hlim'] with s hs t ht
  have h := norm_reflectedAdjointCoeff_sub_le
    (stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S) a (s, t)
  rw [reflectedAdjointCoeff_stationaryJetCoeff hS,
    stationaryJetCoeff_eq_of_snd_eq (z := (s, t)) (z' := (0, t)) rfl,
    stationaryJetCoeff_eq_of_snd_eq (z := (-(s, t).1, (s, t).2)) (z' := (0, t)) rfl] at h
  rw [dist_eq_norm (E := F × F × F →L[ℝ] F)]
  have hs' := hs t ht
  rw [dist_eq_norm (E := F × F × F →L[ℝ] F)] at hs'
  exact h.trans_lt hs'

/-- If `a` tends to the stationary field of `S` uniformly in `t ∈ [0, 1]` as `s → ∞`, and `S`
is infinitesimally symplectic for `Im ⟪·, ·⟫`, then the reflected adjoint field of `a` tends to
the same field uniformly in `t ∈ [0, 1]` as `s → -∞`. -/
theorem tendstoUniformlyOn_reflectedAdjointCoeff_atBot
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S (0, t))
      atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ reflectedAdjointCoeff a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S (0, t))
      atBot (Icc 0 1) :=
  tendstoUniformlyOn_reflectedAdjointCoeff_of_tendsto_neg hS tendsto_neg_atBot_atTop hlim

/-- If `a` tends to the stationary field of `S` uniformly in `t ∈ [0, 1]` as `s → -∞`, and `S`
is infinitesimally symplectic for `Im ⟪·, ·⟫`, then the reflected adjoint field of `a` tends to
the same field uniformly in `t ∈ [0, 1]` as `s → ∞`. -/
theorem tendstoUniformlyOn_reflectedAdjointCoeff_atTop
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S (0, t))
      atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ reflectedAdjointCoeff a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S (0, t))
      atTop (Icc 0 1) :=
  tendstoUniformlyOn_reflectedAdjointCoeff_of_tendsto_neg hS tendsto_neg_atTop_atBot hlim

end Limit

end SymplecticGeometry.Floer
