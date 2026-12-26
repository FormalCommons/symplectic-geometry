/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
public import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Topology.UniformSpace.UniformConvergence.ENorm
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic
import SymplecticGeometry.Analysis.Normed.Operator.Prod.Fst
import SymplecticGeometry.Analysis.Sobolev.Circle.OfContinuousMap
import SymplecticGeometry.Geometry.Symplectic.Floer.Sobolev.Stationary

/-!
# The right-hand side of a linear Floer equation near an end

Let `a : ℝ × ℝ → V × V × V →L[ℝ] V` be a field of coefficients of a first-order operator on the
cylinder, with the principal part `(v, v_s, v_t) ↦ v_s + J_t v_t` of Tau Ceti's stationary
operator `TauCeti.Floer.stationaryJetCoeff J S`, `(v, v_s, v_t) ↦ v_s + J_t (v_t - S_t v)`, and
tending to it along a filter in `s`, such as `atTop` or `atBot`. Then the stationary operator
applied to a map `ζ` differs from `a (jet ζ)` by a term of order zero whose size tends to zero:
this file bounds `η = ∂ₛζ + J_t (∂ₜζ - S_t ζ)` by `‖a (jet ζ)‖ + ε s * ‖ζ‖` with `ε s → 0`,
pointwise and, for the standard structure `J_t = i` of a complex inner product space, in `L²` on
the slices `t ↦ η (s, t)`.
This is the form in which the right-hand side enters the decay of the slices of a solution of
`a (jet ζ) ≈ 0` near an end.

## Main results

* `SymplecticGeometry.Floer.exists_eventually_norm_stationaryJetCoeff_apply_le`: for a field `a` of
  period one in `t`, with that principal part and tending to `stationaryJetCoeff J S (0, t)`
  uniformly in `t ∈ [0, 1]` along a filter `l`, there is `ε ≥ 0` tending to zero along `l` with
  `‖stationaryJetCoeff J S (s, t) v‖ ≤ ‖a (s, t) v‖ + ε s * ‖v.1‖` eventually along `l`.
* `SymplecticGeometry.Floer.eventually_norm_stationaryJetCoeff_apply_le`: the same bound with
  `ε s` replaced by `1`.
* `SymplecticGeometry.Floer.exists_eventually_norm_ofContinuousMap_slice_le`: if moreover
  `‖a (s, t) (jet ζ (s, t))‖ ≤ r s` for every `t`, eventually along `l`, then the slice of
  `η = ∂ₛζ + i (∂ₜζ - S ζ)` at `s` has norm at most `ε s * ‖ζ (s, ·)‖ + r s` in
  `CircleSobolev 0 F`, eventually along `l`.

`SymplecticGeometry.Floer.exists_intervalIntegral_norm_sq_le_mul_exp_atTop` and its counterpart
at `-∞` prove that the slices of a solution of a linear Cauchy–Riemann type equation on a
half-cylinder decay, by writing them as `∂ₛζ = -A ζ + g` with `A` the asymptotic operator; this
file supplies the bound on `g`. Those theorems are linear versions, for the `L²` norms of the
slices, of the exponential decay results of Robbin–Salamon [RobbinSalamon2001] and of Salamon's
lectures [Salamon1999].

No copy of Salamon's lectures [Salamon1999] that is legally free to read was found, so nothing
in this file was compared with them.

## References

* [J. Robbin, D. Salamon, *Asymptotic behaviour of holomorphic strips*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 18 (2001)][RobbinSalamon2001]
* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

namespace SymplecticGeometry.Floer

open Filter Set Topology TauCeti TauCeti.Floer TauCeti.CircleSobolev
open TauCeti.StripSobolev (jet jet_apply)

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V}

/-- **The order-zero error of a field near an end.** Let `a` be a field of linear maps on jets, of
period one in `t`, whose principal part is that of the stationary operator,
`a z (0, b, c) = b + J_t c`, and which tends to `stationaryJetCoeff J S (0, t)` uniformly in
`t ∈ [0, 1]` along a filter `l` in `s`, for a loop `S` of period one. Then there is `ε ≥ 0`
tending to zero along `l` with `‖stationaryJetCoeff J S (s, t) v‖ ≤ ‖a (s, t) v‖ + ε s * ‖v.1‖`
for every `t` and every jet `v`, eventually along `l`. Applied to `v = jet ζ (s, t)`, this bounds
`∂ₛζ + J_t (∂ₜζ - S_t ζ)` by `‖a (jet ζ)‖ + ε s * ‖ζ‖`. -/
theorem exists_eventually_norm_stationaryJetCoeff_apply_le (hS : Function.Periodic S 1)
    {a : ℝ × ℝ → V × V × V →L[ℝ] V} {l : Filter ℝ}
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) (ha : ∀ z b c, a z (0, b, c) = b + J z.2 c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t)) (fun t ↦ stationaryJetCoeff J S (0, t)) l
      (Icc 0 1)) :
    ∃ ε : ℝ → ℝ, (∀ s, 0 ≤ ε s) ∧ Tendsto ε l (𝓝 0) ∧ ∀ᶠ s in l, ∀ t (v : V × V × V),
      ‖stationaryJetCoeff J S (s, t) v‖ ≤ ‖a (s, t) v‖ + ε s * ‖v.1‖ := by
  have hJ : Function.Periodic J 1 := fun t ↦ by
    ext c
    simpa [ha] using DFunLike.congr_fun (hper 0 t) (0, 0, c)
  have hlimper : Function.Periodic (fun t ↦ stationaryJetCoeff J S (0, t)) 1 := fun t ↦
    ContinuousLinearMap.ext fun v ↦ by simp only [stationaryJetCoeff_apply, hJ t, hS t]
  have hunif := (Function.Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc
    (fun s t ↦ hper s t) hlimper one_pos hlim).tendstoUniformlyOn (s := univ)
  have htend := hunif.tendsto_iSup_enorm_sub
  refine ⟨fun s ↦ (⨆ t ∈ univ, ‖a (s, t) - stationaryJetCoeff J S (0, t)‖ₑ).toReal,
    fun s ↦ ENNReal.toReal_nonneg, ?_, ?_⟩
  · simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  · filter_upwards [(ENNReal.tendsto_nhds_zero.1 htend) 1 one_pos] with s hs t v
    have hst : stationaryJetCoeff J S (s, t) = stationaryJetCoeff J S (0, t) :=
      stationaryJetCoeff_eq_of_snd_eq rfl
    refine (ContinuousLinearMap.norm_apply_le_of_forall_apply_zero_eq (fun n ↦ ?_) v).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) _)
    · simp [ha, stationaryJetCoeff_apply]
    · rw [hst, norm_sub_rev, ← toReal_eNorm]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hs)
        (le_iSup₂ (f := fun t (_ : t ∈ univ) ↦ ‖a (s, t) - stationaryJetCoeff J S (0, t)‖ₑ) t
          (mem_univ t))

/-- **The order-zero term near an end.** Under the hypotheses of
`exists_eventually_norm_stationaryJetCoeff_apply_le`, eventually along `l`,
`‖stationaryJetCoeff J S (s, t) v‖ ≤ ‖a (s, t) v‖ + ‖v.1‖` for every `t` and every jet `v`. -/
theorem eventually_norm_stationaryJetCoeff_apply_le (hS : Function.Periodic S 1)
    {a : ℝ × ℝ → V × V × V →L[ℝ] V} {l : Filter ℝ}
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) (ha : ∀ z b c, a z (0, b, c) = b + J z.2 c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t)) (fun t ↦ stationaryJetCoeff J S (0, t)) l
      (Icc 0 1)) :
    ∀ᶠ s in l, ∀ t (v : V × V × V),
      ‖stationaryJetCoeff J S (s, t) v‖ ≤ ‖a (s, t) v‖ + ‖v.1‖ := by
  obtain ⟨ε, -, hε, hεb⟩ := exists_eventually_norm_stationaryJetCoeff_apply_le hS hper ha hlim
  filter_upwards [hε.eventually (eventually_le_nhds zero_lt_one), hεb] with s hs1 hs t v
  exact (hs t v).trans (by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hs1)

end General

section Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : ℝ → F →L[ℝ] F}

/-- **The right-hand side of a linear Floer equation in `L²(S¹)`.** Let `a` be a field of linear
maps on jets, of period one in `t`, with principal part `a z (0, b, c) = b + i c`, tending to the
stationary operator `stationaryJetCoeff i S (0, t)` of a loop `S` of period one uniformly in
`t ∈ [0, 1]` along a filter `l` in `s`. Let `ζ` be continuous and of period one in `t`, and
`η = ∂ₛζ + i (∂ₜζ - S ζ)` continuous and of period one in `t`. If eventually along `l`,
`‖a (s, t) (jet ζ (s, t))‖ ≤ r s` for every `t`, then there is `ε ≥ 0` tending to zero along `l`
such that, eventually along `l`, the slice `η (s, ·)` has norm at most
`ε s * ‖ζ (s, ·)‖ + r s` in `CircleSobolev 0 F`. -/
theorem exists_eventually_norm_ofContinuousMap_slice_le (hS : Function.Periodic S 1)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} {l : Filter ℝ} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + Complex.I • c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S (0, t))
      l (Icc 0 1))
    {ζ η : ℝ × ℝ → F} (hζ : Continuous ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (hη : Continuous η) (hηper : ∀ s t, η (s, t + 1) = η (s, t))
    (hηeq : ∀ z, η z = fderiv ℝ ζ z (1, 0) + Complex.I • (fderiv ℝ ζ z (0, 1) - S z.2 (ζ z)))
    {r : ℝ → ℝ} (hr : ∀ᶠ s in l, ∀ t, ‖a (s, t) (jet ζ (s, t))‖ ≤ r s) :
    ∃ ε : ℝ → ℝ, (∀ s, 0 ≤ ε s) ∧ Tendsto ε l (𝓝 0) ∧ ∀ᶠ s in l,
      ‖ofContinuousMap 1 (AddCircle.liftCurry η hη hηper s)‖ ≤
        ε s * ‖ofContinuousMap 1 (AddCircle.liftCurry ζ hζ hζper s)‖ + r s := by
  obtain ⟨ε, hε0, hεlim, hε⟩ := exists_eventually_norm_stationaryJetCoeff_apply_le
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) hS hper
    (fun z b c ↦ by rw [ha, AlmostComplexStructure.ofComplexModule_apply]) hlim
  refine ⟨ε, hε0, hεlim, ?_⟩
  filter_upwards [hε, hr] with s hs hrs
  have hpt (t : ℝ) : ‖η (s, t)‖ ≤ ε s * ‖ζ (s, t)‖ + r s := by
    have h := hs t (jet ζ (s, t))
    have h1 : (jet ζ (s, t)).1 = ζ (s, t) := by rw [jet_apply]
    rw [stationaryJetCoeff_jet, stationaryCylinderOperator_ofComplexModule, ← hηeq (s, t),
      h1] at h
    linarith [hrs t]
  refine norm_ofContinuousMap_le_mul_add (hε0 s) ((norm_nonneg _).trans (hrs 0)) fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | H t => simpa only [AddCircle.liftCurry_apply_coe] using hpt t

end Complex

end SymplecticGeometry.Floer

end
