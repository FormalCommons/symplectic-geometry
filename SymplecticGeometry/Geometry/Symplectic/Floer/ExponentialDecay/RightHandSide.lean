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
import SymplecticGeometry.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# The right-hand side of a linear Floer equation near an end

Let `a : ℝ × ℝ → V × V × V →L[ℝ] V` be a field of coefficients of a first-order operator on the
cylinder, with the principal part `(v, v_s, v_t) ↦ v_s + J_t v_t` of Tau Ceti's stationary
operator `TauCeti.Floer.stationaryJetCoeff J S`, `(v, v_s, v_t) ↦ v_s + J_t (v_t - S_t v)`, and
tending to it as `s → ∞`. Then the stationary operator applied to a map `ζ` differs from
`a (jet ζ)` by a term of order zero whose size tends to zero: this file bounds
`η = ∂ₛζ + J_t (∂ₜζ - S_t ζ)` by `‖a (jet ζ)‖ + ε s * ‖ζ‖` with `ε s → 0`, pointwise and, for the
standard structure `J_t = i` of a complex inner product space, in `L²` on the slices `t ↦ η (s, t)`.
This is the form in which the right-hand side enters the decay of the slices of a solution of
`a (jet ζ) ≈ 0` near an end.

## Main results

* `SymplecticGeometry.Floer.norm_stationaryJetCoeff_apply_le`: if `a` and `stationaryJetCoeff J S z`
  agree on `(0, v_s, v_t)`, then
  `‖stationaryJetCoeff J S z v‖ ≤ ‖a v‖ + ‖stationaryJetCoeff J S z - a‖ * ‖v.1‖`.
* `SymplecticGeometry.Floer.exists_eventually_norm_stationaryJetCoeff_apply_le`: for a field `a` of
  period one in `t`, with that principal part and tending to `stationaryJetCoeff J S (0, t)`
  uniformly in `t ∈ [0, 1]`, there is `ε ≥ 0` tending to zero at `+∞` with
  `‖stationaryJetCoeff J S (s, t) v‖ ≤ ‖a (s, t) v‖ + ε s * ‖v.1‖` for `s` large.
* `TauCeti.Floer.stationaryCylinderOperator_ofComplexModule`: for `J_t = i` the stationary
  cylinder operator is `∂ₛζ + i (∂ₜζ - S_t ζ)`.
* `SymplecticGeometry.Floer.exists_eventually_norm_ofContinuousMap_slice_le`: if moreover
  `‖a z (jet ζ z)‖ ≤ C * exp (-ν * z.1)` for `z.1 ≥ s₀`, then the slice of
  `η = ∂ₛζ + i (∂ₜζ - S ζ)` at `s` has norm at most `ε s * ‖ζ (s, ·)‖ + C * exp (-ν * s)` in
  `CircleSobolev 0 F`, for `s` large.

The decay of the slices of a solution of a linear Cauchy–Riemann type equation on a half-cylinder,
by writing it as `∂ₛζ = -A ζ + g` with `A` the asymptotic operator and `g` small in `L²(S¹)`, is the
linear argument of Robbin–Salamon and of Salamon's lectures; this file supplies the bound on `g`.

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

/-- If a linear map `a` on jets has the principal part of the stationary operator at `z`, that is,
agrees with `stationaryJetCoeff J S z` on `(0, v_s, v_t)`, then the stationary operator on a jet `v`
is bounded by `‖a v‖` plus the norm of the difference times the zeroth component of `v`. -/
theorem norm_stationaryJetCoeff_apply_le {z : ℝ × ℝ} {a : V × V × V →L[ℝ] V}
    (ha : ∀ b c, a (0, b, c) = stationaryJetCoeff J S z (0, b, c)) (v : V × V × V) :
    ‖stationaryJetCoeff J S z v‖ ≤ ‖a v‖ + ‖stationaryJetCoeff J S z - a‖ * ‖v.1‖ := by
  have hv : (stationaryJetCoeff J S z - a) v = (stationaryJetCoeff J S z - a) (v.1, 0, 0) := by
    have hsplit : v = (v.1, 0, 0) + (0, v.2.1, v.2.2) := by ext <;> simp
    have h0 : (stationaryJetCoeff J S z - a) (0, v.2.1, v.2.2) = 0 := by simp [ha]
    conv_lhs => rw [hsplit]
    rw [map_add, h0, add_zero]
  have hn : ‖((v.1, 0, 0) : V × V × V)‖ = ‖v.1‖ := by simp [Prod.norm_def]
  calc ‖stationaryJetCoeff J S z v‖ = ‖a v + (stationaryJetCoeff J S z - a) v‖ := by simp
    _ ≤ ‖a v‖ + ‖stationaryJetCoeff J S z - a‖ * ‖v.1‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [hv, ← hn]
        exact (stationaryJetCoeff J S z - a).le_opNorm _

/-- **The order-zero error of a field near an end.** Let `a` be a field of linear maps on jets, of
period one in `t`, whose principal part is that of the stationary operator,
`a z (0, b, c) = b + J_t c`, and which tends to `stationaryJetCoeff J S (0, t)` uniformly in
`t ∈ [0, 1]` as `s → ∞`, for loops `J` and `S` of period one. Then there is `ε ≥ 0` tending to zero
at `+∞` with `‖stationaryJetCoeff J S (s, t) v‖ ≤ ‖a (s, t) v‖ + ε s * ‖v.1‖` for every `t` and
every jet `v`, once `s` is large. Applied to `v = jet ζ (s, t)`, this bounds
`∂ₛζ + J_t (∂ₜζ - S_t ζ)` by `‖a (jet ζ)‖ + ε s * ‖ζ‖`. -/
theorem exists_eventually_norm_stationaryJetCoeff_apply_le (hJ : Function.Periodic J 1)
    (hS : Function.Periodic S 1) {a : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hper : ∀ s t, a (s, t + 1) = a (s, t)) (ha : ∀ z b c, a z (0, b, c) = b + J z.2 c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t)) (fun t ↦ stationaryJetCoeff J S (0, t)) atTop
      (Icc 0 1)) :
    ∃ ε : ℝ → ℝ, (∀ s, 0 ≤ ε s) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ s in atTop, ∀ t (v : V × V × V),
      ‖stationaryJetCoeff J S (s, t) v‖ ≤ ‖a (s, t) v‖ + ε s * ‖v.1‖ := by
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
    refine (norm_stationaryJetCoeff_apply_le (fun b c ↦ ?_) v).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) _)
    · simp [ha, stationaryJetCoeff_apply]
    · rw [hst, norm_sub_rev, ← toReal_eNorm]
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hs)
        (le_iSup₂ (f := fun t (_ : t ∈ univ) ↦ ‖a (s, t) - stationaryJetCoeff J S (0, t)‖ₑ) t
          (mem_univ t))

end General

/-- For the standard structure `J_t = i` of a complex space, the stationary cylinder operator is
`∂ₛζ + i (∂ₜζ - S_t ζ)`. -/
theorem _root_.TauCeti.Floer.stationaryCylinderOperator_ofComplexModule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (S : ℝ → E →L[ℝ] E) (ζ : ℝ × ℝ → E) (z : ℝ × ℝ) :
    stationaryCylinderOperator (fun _ ↦ AlmostComplexStructure.ofComplexModule E) S ζ z =
      fderiv ℝ ζ z (1, 0) + Complex.I • (fderiv ℝ ζ z (0, 1) - S z.2 (ζ z)) := by
  rw [stationaryCylinderOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
    AlmostComplexStructure.ofComplexModule_apply]

section Complex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : ℝ → F →L[ℝ] F}

/-- **The right-hand side of a linear Floer equation in `L²(S¹)`.** Let `a` be a field of linear
maps on jets, of period one in `t`, with principal part `a z (0, b, c) = b + i c`, tending to the
stationary operator `stationaryJetCoeff i S (0, t)` of a loop `S` of period one uniformly in
`t ∈ [0, 1]` as `s → ∞`. Let `ζ` be continuous and of period one in `t`, and
`η = ∂ₛζ + i (∂ₜζ - S ζ)` continuous and of period one in `t`. If
`‖a z (jet ζ z)‖ ≤ C * exp (-ν * z.1)` for `z.1 ≥ s₀`, then there is `ε ≥ 0` tending to zero at
`+∞` such that for `s` large the slice `η (s, ·)` has norm at most
`ε s * ‖ζ (s, ·)‖ + C * exp (-ν * s)` in `CircleSobolev 0 F`. -/
theorem exists_eventually_norm_ofContinuousMap_slice_le (hS : Function.Periodic S 1)
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + Complex.I • c)
    (hlim : TendstoUniformlyOn (fun s t ↦ a (s, t))
      (fun t ↦ stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S (0, t))
      atTop (Icc 0 1))
    {ζ η : ℝ × ℝ → F} (hζ : Continuous ζ) (hζper : ∀ s t, ζ (s, t + 1) = ζ (s, t))
    (hη : Continuous η) (hηper : ∀ s t, η (s, t + 1) = η (s, t))
    (hηeq : ∀ z, η z = fderiv ℝ ζ z (1, 0) + Complex.I • (fderiv ℝ ζ z (0, 1) - S z.2 (ζ z)))
    {C ν s₀ : ℝ} (hC : ∀ z : ℝ × ℝ, s₀ ≤ z.1 → ‖a z (jet ζ z)‖ ≤ C * Real.exp (-ν * z.1)) :
    ∃ ε : ℝ → ℝ, (∀ s, 0 ≤ ε s) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ s in atTop,
      ‖ofContinuousMap 1 (AddCircle.liftCurry η hη hηper s)‖ ≤
        ε s * ‖ofContinuousMap 1 (AddCircle.liftCurry ζ hζ hζper s)‖ + C * Real.exp (-ν * s) := by
  obtain ⟨ε, hε0, hεlim, hε⟩ := exists_eventually_norm_stationaryJetCoeff_apply_le
    (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun _ ↦ rfl) hS hper
    (fun z b c ↦ by rw [ha, AlmostComplexStructure.ofComplexModule_apply]) hlim
  refine ⟨ε, hε0, hεlim, ?_⟩
  filter_upwards [hε, eventually_ge_atTop s₀] with s hs hs₀
  have hpt (t : ℝ) : ‖η (s, t)‖ ≤ ε s * ‖ζ (s, t)‖ + C * Real.exp (-ν * s) := by
    have h := hs t (jet ζ (s, t))
    have h1 : (jet ζ (s, t)).1 = ζ (s, t) := by rw [jet_apply]
    rw [stationaryJetCoeff_jet, stationaryCylinderOperator_ofComplexModule, ← hηeq (s, t),
      h1] at h
    linarith [hC (s, t) hs₀]
  refine norm_ofContinuousMap_le_mul_add (hε0 s)
    ((norm_nonneg _).trans (hC (s, 0) hs₀)) fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | H t => simpa only [AddCircle.liftCurry_apply_coe] using hpt t

end Complex

end SymplecticGeometry.Floer

end
