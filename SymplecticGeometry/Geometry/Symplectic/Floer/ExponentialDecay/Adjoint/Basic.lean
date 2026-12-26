/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The reflected adjoint of a coefficient field on the cylinder

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
a coefficient field on jets `(v, b, c)` (value, `∂ₛ`, `∂ₜ`) of maps `ℝ × ℝ → F`, with principal
part `b + i c` and zero-order part `B z = a z ∘ inl`. For the real inner product `Re ⟪·, ·⟫`,
multiplication by `i` and `∂ₜ` are both skew, so `i ∂ₜ` is symmetric and the formal adjoint of
`∂ₛ + i ∂ₜ + B` is `-∂ₛ + i ∂ₜ + Bᵀ`. After the reflection `(s, t) ↦ (-s, t)` it becomes again an
operator with principal part `∂ₛ + i ∂ₜ`, whose field is
`SymplecticGeometry.Floer.reflectedAdjointCoeff a`:
`(v, b, c) ↦ b + i c + (B (-s, t))ᵀ v` at `(s, t)`.

This is the cylinder version, for jet coefficient fields and the constant complex structure `i`,
of Tau Ceti's `TauCeti.crReflectedAdjointCoeff` and `TauCeti.crReflectedAdjointZeroth`, which treat
`∂ₛ + J ∂ₜ + S` on open subsets of `ℂ` with the reflection `z ↦ -conj z`. For `J = i` the first
is `i` again (`TauCeti.crReflectedAdjointCoeff_mul_I`) and the second is `Bᵀ` at the reflected
point; the fields here live on `ℝ × ℝ` and act on jets, in the form of the decay theorems of
`SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay`, so they are defined anew.

## Main definitions

* `ContinuousLinearMap.realAdjoint`: the adjoint of a real-linear map of `F` for `Re ⟪·, ·⟫`.
* `SymplecticGeometry.Floer.reflectedAdjointCoeff`: the reflected adjoint field `a†`.

## Main results

* `SymplecticGeometry.Floer.reflectedAdjointCoeff_apply_zero`: the principal part of `a†` is
  `b + i c`; `SymplecticGeometry.Floer.re_inner_reflectedAdjointCoeff_apply_inl`: its zero-order
  part is the adjoint of that of `a` at the reflected point.
* `SymplecticGeometry.Floer.reflectedAdjointCoeff_add_one`,
  `SymplecticGeometry.Floer.continuous_reflectedAdjointCoeff`,
  `SymplecticGeometry.Floer.contDiff_reflectedAdjointCoeff`,
  `SymplecticGeometry.Floer.memLp_top_reflectedAdjointCoeff`: period one in `t`, continuity,
  smoothness and essential boundedness on the strip pass from `a` to `a†`.
* `SymplecticGeometry.Floer.reflectedAdjointCoeff_sub_smul_fst`: subtracting `λ(s) v` from `a`
  subtracts `λ(-s) v` from `a†`.
* `SymplecticGeometry.Floer.reflectedAdjointCoeff_stationaryJetCoeff`: for a loop `S` that is
  infinitesimally symplectic for `Im ⟪·, ·⟫`, the stationary field
  `TauCeti.Floer.stationaryJetCoeff i S` is its own reflected adjoint, since `-i S_t` is
  self-adjoint for `Re ⟪·, ·⟫`.
* `SymplecticGeometry.Floer.tendstoUniformlyOn_reflectedAdjointCoeff_atBot` and
  `SymplecticGeometry.Floer.tendstoUniformlyOn_reflectedAdjointCoeff_atTop`: if `a` tends to that
  stationary field uniformly in `t ∈ [0, 1]` at one end of the cylinder, then `a†` tends to it at
  the other end.

The formal adjoint is computed as in Appendix C.1 of McDuff–Salamon, which Tau Ceti's file
cites; this file was not compared with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix C.1][McDuffSalamon2012]
-/

public noncomputable section

open Complex Filter Set Topology MeasureTheory TauCeti TauCeti.Floer
open ContinuousLinearMap (fst inl)
open TauCeti.StripSobolev (stripMeasure)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace ContinuousLinearMap

/-- The adjoint of a real-linear map of a finite-dimensional complex inner product space `F` for
the real inner product `Re ⟪·, ·⟫` of `F`, as a real-linear isometric equivalence. -/
def realAdjoint : (F →L[ℝ] F) ≃ₗᵢ[ℝ] F →L[ℝ] F :=
  letI : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)

/-- The defining property of `ContinuousLinearMap.realAdjoint`:
`Re ⟪Aᵀ v, w⟫ = Re ⟪v, A w⟫`. -/
theorem re_inner_realAdjoint_apply (A : F →L[ℝ] F) (v w : F) :
    (inner ℂ (realAdjoint A v) w).re = (inner ℂ v (A w)).re := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  exact ContinuousLinearMap.adjoint_inner_left A w v

/-- `B` is the adjoint of `A` for `Re ⟪·, ·⟫` exactly when `Re ⟪B v, w⟫ = Re ⟪v, A w⟫` for all
`v` and `w`. -/
theorem realAdjoint_eq_iff (A B : F →L[ℝ] F) :
    realAdjoint A = B ↔ ∀ v w, (inner ℂ (B v) w).re = (inner ℂ v (A w)).re := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  exact eq_comm.trans (ContinuousLinearMap.eq_adjoint_iff B A)

@[simp]
theorem realAdjoint_id : realAdjoint (ContinuousLinearMap.id ℝ F) = ContinuousLinearMap.id ℝ F :=
  (realAdjoint_eq_iff _ _).2 fun _ _ ↦ rfl

end ContinuousLinearMap

namespace TauCeti.StripSobolev

/-- The reflection `(s, t) ↦ (-s, t)` preserves the measure of the strip `ℝ × [0, 1]`. -/
theorem measurePreserving_neg_fst_strip :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (-z.1, z.2)) stripMeasure stripMeasure := by
  have h : MeasurePreserving (fun z : ℝ × ℝ ↦ (-z.1, z.2)) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
  replace h := h.restrict_preimage
    (MeasurableSet.univ.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
  have hpre : (fun z : ℝ × ℝ ↦ (-z.1, z.2)) ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) =
      univ ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp
  rwa [hpre] at h

end TauCeti.StripSobolev

namespace SymplecticGeometry.Floer

open ContinuousLinearMap (realAdjoint re_inner_realAdjoint_apply realAdjoint_eq_iff)

/-- The map `x ↦ (x ∘ inl)ᵀ ∘ fst` on coefficient fields on jets `(v, b, c)`, where `ᵀ` is the
adjoint for `Re ⟪·, ·⟫`: it replaces the zero-order part `x ∘ inl` of `x` by its adjoint and
drops the first-order part. -/
def adjointZeroth : (F × F × F →L[ℝ] F) →ₗ[ℝ] F × F × F →L[ℝ] F where
  toFun x := (realAdjoint (x.comp (inl ℝ F (F × F)))).comp (fst ℝ F (F × F))
  map_add' x y := by simp [ContinuousLinearMap.add_comp]
  map_smul' c x := by simp [ContinuousLinearMap.smul_comp]

theorem adjointZeroth_apply (x : F × F × F →L[ℝ] F) :
    adjointZeroth x = (realAdjoint (x.comp (inl ℝ F (F × F)))).comp (fst ℝ F (F × F)) :=
  (rfl)

/-- `SymplecticGeometry.Floer.adjointZeroth` does not increase the operator norm. -/
theorem norm_adjointZeroth_le (x : F × F × F →L[ℝ] F) : ‖adjointZeroth x‖ ≤ ‖x‖ := by
  have hinl : ‖x.comp (inl ℝ F (F × F))‖ ≤ ‖x‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun w ↦ by
      simpa using x.le_opNorm (w, 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
  rw [adjointZeroth_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  refine ((realAdjoint _).le_opNorm v.1).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul hinl (norm_fst_le v) (norm_nonneg v.1) (norm_nonneg x)

theorem continuous_adjointZeroth : Continuous (adjointZeroth (F := F)) :=
  AddMonoidHomClass.continuous_of_bound (adjointZeroth (F := F)) 1 fun x ↦ by
    simpa using norm_adjointZeroth_le x

/-- **The reflected adjoint of a coefficient field.** For a coefficient field `a` on jets
`(v, b, c)` of maps `ℝ × ℝ → F`, with zero-order part `B z = a z ∘ inl`, the field
`(v, b, c) ↦ b + i c + (B (-s, t))ᵀ v` at `(s, t)`, where `ᵀ` is the adjoint for
`Re ⟪·, ·⟫`. When `a` has principal part `b + i c`, so that its operator is
`D = ∂ₛ + i ∂ₜ + B`, the operator of this field sends `η ∘ ρ` to `(D* η) ∘ ρ`, where
`ρ (s, t) = (-s, t)` and `D* = -∂ₛ + i ∂ₜ + Bᵀ` is the formal adjoint of `D`. -/
def reflectedAdjointCoeff (a : ℝ × ℝ → F × F × F →L[ℝ] F) (z : ℝ × ℝ) : F × F × F →L[ℝ] F :=
  firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F)
    (realAdjoint ((a (-z.1, z.2)).comp (inl ℝ F (F × F))))

variable {a : ℝ × ℝ → F × F × F →L[ℝ] F}

theorem reflectedAdjointCoeff_def (a : ℝ × ℝ → F × F × F →L[ℝ] F) (z : ℝ × ℝ) :
    reflectedAdjointCoeff a z = firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F)
      (realAdjoint ((a (-z.1, z.2)).comp (inl ℝ F (F × F)))) :=
  (rfl)

theorem reflectedAdjointCoeff_apply (a : ℝ × ℝ → F × F × F →L[ℝ] F) (z : ℝ × ℝ)
    (v : F × F × F) :
    reflectedAdjointCoeff a z v =
      v.2.1 + I • v.2.2 + realAdjoint ((a (-z.1, z.2)).comp (inl ℝ F (F × F))) v.1 := by
  simp [reflectedAdjointCoeff_def]

/-- The reflected adjoint field is the constant field `(v, b, c) ↦ b + i c` plus the adjoint of
the zero-order part of `a` at the reflected point. -/
theorem reflectedAdjointCoeff_eq_add (a : ℝ × ℝ → F × F × F →L[ℝ] F) (z : ℝ × ℝ) :
    reflectedAdjointCoeff a z = firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F) 0 +
      adjointZeroth (a (-z.1, z.2)) := by
  ext v <;> simp [reflectedAdjointCoeff_apply, adjointZeroth_apply]

/-- The principal part of the reflected adjoint field is `(0, b, c) ↦ b + i c`. -/
@[simp]
theorem reflectedAdjointCoeff_apply_zero (a : ℝ × ℝ → F × F × F →L[ℝ] F) (z : ℝ × ℝ)
    (b c : F) : reflectedAdjointCoeff a z (0, b, c) = b + I • c := by
  simp [reflectedAdjointCoeff_apply]

/-- On the slot of the value, the reflected adjoint field at `(s, t)` is the adjoint, for
`Re ⟪·, ·⟫`, of the zero-order part of `a` at `(-s, t)`. -/
theorem re_inner_reflectedAdjointCoeff_apply_inl (a : ℝ × ℝ → F × F × F →L[ℝ] F) (z : ℝ × ℝ)
    (v w : F) :
    (inner ℂ (reflectedAdjointCoeff a z (v, 0, 0)) w).re =
      (inner ℂ v (a (-z.1, z.2) (w, 0, 0))).re := by
  simpa [reflectedAdjointCoeff_apply, Prod.mk_zero_zero] using
    re_inner_realAdjoint_apply ((a (-z.1, z.2)).comp (inl ℝ F (F × F))) v w

/-- The reflected adjoint field has period one in `t` when `a` has. -/
theorem reflectedAdjointCoeff_add_one (hper : ∀ s t, a (s, t + 1) = a (s, t)) (s t : ℝ) :
    reflectedAdjointCoeff a (s, t + 1) = reflectedAdjointCoeff a (s, t) := by
  simp only [reflectedAdjointCoeff_def, hper]

/-- The difference of the reflected adjoint fields of `a` and `b` at `(s, t)` comes from the
difference of `a` and `b` at `(-s, t)`. -/
theorem reflectedAdjointCoeff_sub (a b : ℝ × ℝ → F × F × F →L[ℝ] F) (z : ℝ × ℝ) :
    reflectedAdjointCoeff a z - reflectedAdjointCoeff b z =
      adjointZeroth (a (-z.1, z.2) - b (-z.1, z.2)) := by
  simp [reflectedAdjointCoeff_eq_add]

theorem norm_reflectedAdjointCoeff_sub_le (a b : ℝ × ℝ → F × F × F →L[ℝ] F) (z : ℝ × ℝ) :
    ‖reflectedAdjointCoeff a z - reflectedAdjointCoeff b z‖ ≤
      ‖a (-z.1, z.2) - b (-z.1, z.2)‖ := by
  rw [reflectedAdjointCoeff_sub]
  exact norm_adjointZeroth_le _

/-- Subtracting a scalar term `λ(s) v` from `a` subtracts `λ(-s) v` from its reflected adjoint
field. -/
theorem reflectedAdjointCoeff_sub_smul_fst (a : ℝ × ℝ → F × F × F →L[ℝ] F) (l : ℝ → ℝ)
    (z : ℝ × ℝ) :
    reflectedAdjointCoeff (fun z ↦ a z - l z.1 • fst ℝ F (F × F)) z =
      reflectedAdjointCoeff a z - l (-z.1) • fst ℝ F (F × F) := by
  have h : adjointZeroth (fst ℝ F (F × F)) = fst ℝ F (F × F) := by
    rw [adjointZeroth_apply, ContinuousLinearMap.fst_comp_inl, ContinuousLinearMap.realAdjoint_id,
      ContinuousLinearMap.id_comp]
  simp only [reflectedAdjointCoeff_eq_add, map_sub, map_smul, h, add_sub_assoc]

theorem continuous_reflectedAdjointCoeff (ha : Continuous a) :
    Continuous (reflectedAdjointCoeff a) := by
  simp_rw [funext (reflectedAdjointCoeff_eq_add a)]
  exact continuous_const.add
    (continuous_adjointZeroth.comp (ha.comp (continuous_fst.neg.prodMk continuous_snd)))

theorem contDiff_reflectedAdjointCoeff {n : WithTop ℕ∞} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (reflectedAdjointCoeff a) := by
  simp_rw [funext (reflectedAdjointCoeff_eq_add a), adjointZeroth_apply]
  exact contDiff_const.add (((realAdjoint (F := F)).contDiff.comp
    ((ha.comp (contDiff_fst.neg.prodMk contDiff_snd)).clm_comp contDiff_const)).clm_comp
      contDiff_const)

/-- The reflected adjoint field is essentially bounded on the strip when `a` is. -/
theorem memLp_top_reflectedAdjointCoeff (ha : MemLp a ⊤ stripMeasure) :
    MemLp (reflectedAdjointCoeff a) ⊤ stripMeasure := by
  have ha' := ha.comp_measurePreserving StripSobolev.measurePreserving_neg_fst_strip
  simp_rw [funext (reflectedAdjointCoeff_eq_add a)]
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ adjointZeroth (a (-z.1, z.2))) stripMeasure :=
    continuous_adjointZeroth.comp_aestronglyMeasurable ha'.aestronglyMeasurable
  refine (memLp_top_const (firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F) 0)).add
    (MemLp.of_le (g := a ∘ fun z ↦ (-z.1, z.2)) ha' hm (ae_of_all _ fun z ↦ ?_))
  exact (norm_adjointZeroth_le (a (-z.1, z.2))).trans_eq (by simp)
/-! ### The stationary model and the limits at the ends -/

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
  refine (Metric.tendstoUniformlyOn_iff (α := F × F × F →L[ℝ] F)).2 fun ε hε ↦ ?_
  have hlim' := (Metric.tendstoUniformlyOn_iff (α := F × F × F →L[ℝ] F)).1 hlim ε hε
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
