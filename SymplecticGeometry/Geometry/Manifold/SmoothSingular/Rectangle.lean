/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Manifold.SmoothSingular.Torus
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Periodize
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Topology.Homotopy.AddCircle
import SymplecticGeometry.Geometry.Manifold.Instances.AddCircle
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Rectangle integrals of closed two-forms as periods

Let `σ` be a closed two-form on a manifold `M` and `u : ℝ × ℝ → M` a smooth map with period `1`
in each variable. Then the rectangle integral `∫_{[0,1]²} u^* σ` (Tau Ceti's
`TauCeti.rectangleIntegral`) is a period of `σ` on the integral homology `H₂(M; ℤ)`, a value of
`TauCeti.closedFormHomologyPeriod σ`.

The proof goes through the torus `T² = AddCircle 1 × AddCircle 1`. The integral over the torus of
the pullback of `σ` by a smooth map is the period of `σ` on the image of the class of the torus
(Tau Ceti's `TauCeti.closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass`).
The map `u` descends along the quotient map `ℝ × ℝ → T²` to a smooth map `v : T² → M`
(`AddCircle.exists_contMDiff_comp_prodMap_coe_eq`). The integral of `v^* σ` over
the torus is the integral over the square `[0, 1) × [0, 1)` of `v^* σ` on the standard frame
(`AddCircle.integralTopForm_prod_eq_setIntegral`, applied as in Tau Ceti's
`AddCircle.integralTopForm_wedge_timeForm`). Since the quotient map has the identity as derivative,
pulling back along it keeps the values of a form (`AddCircle.mpullback_prodMap_coe_apply`), so that
integrand is the one of `u^* σ`. Up to a null set
the square is `[0, 1]²`, where Fubini's theorem
(`TauCeti.IsSmoothForm.setIntegral_eq_rectangleIntegral`) turns the integral into the rectangle
integral.

A smooth map `u` of the plane that only agrees on opposite edges of the unit square,
`u (1, t) = u (0, t)` and `u (s, 1) = u (s, 0)` for `s, t ∈ [0, 1]` (the edge conditions of
Tau Ceti's `TauCeti.VanishesOnTori`), is first flattened near the edges. The collared smooth
transition `ρ` (`TauCeti.collaredSmoothTransition`) is `0` near `0` and `1` near `1`, so the map
`(t, s) ↦ u (ρ (fract t), ρ (fract s))` has period `1` in both variables, and it is smooth
(`TauCeti.contMDiff_comp_prodMap_collaredSmoothTransition_fract`). On the unit square the
periodized map agrees with `u ∘ Prod.map ρ ρ`, whose rectangle integral is that of `u`
(`TauCeti.rectangleIntegral_comp_prodMap_of_contDiff` and
`TauCeti.rectangleIntegral_comp_prodMap_snd_of_contDiff`), which gives
`TauCeti.rectangleIntegral_comp_prodMap_collaredSmoothTransition_fract`.

The class is explicit: for a smooth map `v` of the torus, the rectangle integral of its lift to
`ℝ × ℝ` is the period on `v_*[T]`, and for `u` as above and any continuous map `f` of the torus
with `f ([s], [t]) = u (s, t)` on the unit square, the rectangle integral of `u` is the period
on `f_*[T]`. The map that the flattened and periodized `u` induces on the torus is `f` read
through the circle map `[t] ↦ [ρ (fract t)]` in each factor, which is homotopic to the identity
(`AddCircle.homotopic_id_of_apply_coe_eq`), so it pushes the class of the torus to the same
class as `f` (`ContinuousMap.singularHomologyMap_eq_of_homotopic`).

## Main results

* `TauCeti.rectangleIntegral_comp_prodMap_coe`: the rectangle integral of a closed two-form over
  the lift of a smooth map `v` of the torus is its period on `v_*[T]`.
* `TauCeti.rectangleIntegral_eq_closedFormHomologyPeriod`: the rectangle integral over a smooth
  map `u` of `ℝ²` is the period on `f_*[T]`, for a continuous map `f` of the torus that is `u`
  on the unit square.
* `TauCeti.rectangleIntegral_comp_prodMap_collaredSmoothTransition_fract`: flattening a map near
  the edges of the unit square and periodizing it keeps its rectangle integral.
* `TauCeti.rectangleIntegral_mem_range_closedFormHomologyPeriod_of_periodic`: the rectangle
  integral of a closed two-form over a smooth map of `ℝ²` with period `1` in both variables is a
  period of the form on `H₂(M; ℤ)`.
* `TauCeti.rectangleIntegral_mem_range_closedFormHomologyPeriod`: the same for a smooth map of
  `ℝ²` that agrees on opposite edges of the unit square.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §10.2.
-/

public section

open Set MeasureTheory
open scoped Manifold ContDiff Interval

noncomputable section

namespace TauCeti

section Flatten

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Flattening a `C¹` map `u` of `ℝ × ℝ` with `u (1, t) = u (0, t)` and `u (s, 1) = u (s, 0)` for
`s, t ∈ [0, 1]` near the edges of the unit square by `ρ = collaredSmoothTransition` and
periodizing it does not change the rectangle integral of a continuous two-form `φ` over the unit
square: `∫_{[0,1]²}` of `φ` over `(a, b) ↦ u (ρ (fract a), ρ (fract b))` is `∫_{[0,1]²} u^* φ`. -/
theorem rectangleIntegral_comp_prodMap_collaredSmoothTransition_fract {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = u (0, t))
    (h₂ : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = u (s, 0)) :
    rectangleIntegral φ (fun p : ℝ × ℝ ↦
        u (collaredSmoothTransition (Int.fract p.1), collaredSmoothTransition (Int.fract p.2)))
        (0, 0) (1, 1) =
      rectangleIntegral φ u (0, 0) (1, 1) := by
  set ρ := collaredSmoothTransition
  have hρ : ContDiff ℝ 1 ρ := contDiff_collaredSmoothTransition (by simp)
  -- On the unit square the periodized map is `u ∘ Prod.map ρ ρ`: periodize in the second
  -- coordinate, then in the first.
  have hsq : EqOn (u ∘ Prod.map ρ ρ) (fun p : ℝ × ℝ ↦ u (ρ (Int.fract p.1), ρ (Int.fract p.2)))
      ([[((0 : ℝ), (0 : ℝ)).1, ((1 : ℝ), (1 : ℝ)).1]] ×ˢ
        [[((0 : ℝ), (0 : ℝ)).2, ((1 : ℝ), (1 : ℝ)).2]]) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    simp only [uIcc_of_le zero_le_one] at hs ht
    have m := collaredSmoothTransition_mem
    have e₂ := eqOn_comp_collaredSmoothTransition_fract
      (γ := fun r ↦ u (ρ (Int.fract s), r)) (h₂ _ (m _)).symm ht
    have e₁ := eqOn_comp_collaredSmoothTransition_fract
      (γ := fun r ↦ u (r, ρ t)) (h₁ _ (m _)).symm hs
    exact e₁.symm.trans e₂.symm
  -- Reparametrizing by `ρ` in each coordinate does not change the rectangle integral.
  have h0 : ρ 0 = 0 := collaredSmoothTransition_zero
  have h1 : ρ 1 = 1 := collaredSmoothTransition_one
  have hcomp : u ∘ Prod.map ρ ρ = (u ∘ Prod.map id ρ) ∘ Prod.map ρ id := rfl
  rw [← rectangleIntegral_congr hsq, hcomp, rectangleIntegral_comp_prodMap_of_contDiff hφ
    (hu.comp (contDiff_id.prodMap hρ).contMDiff) hρ,
    rectangleIntegral_comp_prodMap_snd_of_contDiff hφ hu hρ, h0, h1]

end Flatten

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Rectangle integrals over smooth tori are periods.** Let `σ` be a closed two-form on `M` and
`v : AddCircle 1 × AddCircle 1 → M` a smooth map. Then the rectangle integral `∫_{[0,1]²}` of `σ`
over the lift `(t, s) ↦ v ([t], [s])` of `v` to `ℝ × ℝ` is the period of `σ` on the image
`v_*[T]` of the class `TauCeti.addCircleProdFundamentalClass 1 1` of the torus. -/
theorem rectangleIntegral_comp_prodMap_coe (σ : closedForms I M 2)
    {v : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → M} (hv : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ v) :
    rectangleIntegral σ.val.val (v ∘ Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (↑)) (0, 0) (1, 1) =
      closedFormHomologyPeriod σ (ContinuousMap.singularHomologyMap ℤ 2 ⟨v, hv.continuous⟩
        (addCircleProdFundamentalClass 1 1)) := by
  set Q := Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ))
  have hQ := AddCircle.isLocalDiffeomorph_prodMap_coe (1 : ℝ) 1 ∞
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (v ∘ Q) := hv.comp hQ.contMDiff
  -- The period on the image of the class of the torus is the integral over the torus.
  rw [closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass hv σ,
    SmoothForm.coe_mpullback]
  -- It is the integral over the fundamental square of `v^* σ` on the standard frame.
  have hσ : IsSmoothForm I 1 σ.val.val := σ.val.isSmoothForm.of_le (by simp)
  have hint : IntegrableTopForm (mpullback (𝓘(ℝ).prod 𝓘(ℝ)) I v σ.val.val) :=
    (hσ.mpullback (hv.of_le (by simp))).integrableTopForm
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
      (Module.Basis.finTwoProd ℝ)
  rw [AddCircle.integralTopForm_prod_eq_setIntegral 1 1 hint 0 0]
  -- Since `Q` has derivative the identity, that integrand is the one of `(v ∘ Q)^* σ`.
  have hpt (z : ℝ × ℝ) :
      mpullback (𝓘(ℝ).prod 𝓘(ℝ)) I v σ.val.val
          ((z.1 : AddCircle (1 : ℝ)), (z.2 : AddCircle (1 : ℝ)))
        ![(1, 0), (0, 1)] = mpullback 𝓘(ℝ, ℝ × ℝ) I (v ∘ Q) σ.val.val z ![(1, 0), (0, 1)] := by
    symm
    rw [mpullback_comp_at (hQ.contMDiff.mdifferentiableAt (by simp) (x := z))
      (hv.mdifferentiableAt (by simp))]
    exact AddCircle.mpullback_prodMap_coe_apply _ z _
  simp_rw [hpt, zero_add]
  -- By Fubini (`IsSmoothForm.setIntegral_eq_rectangleIntegral`) the rectangle integral is the
  -- integral over the closed square, which differs from the half-open one by a null set.
  rw [← (hσ.of_le zero_le_one).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
    (a := (0, 0)) (b := (1, 1)) (by simp), Icc_prod_eq, Measure.volume_eq_prod,
    setIntegral_congr_set (Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc)]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z _ ↦ ?_
  -- The frame vectors lie in `ℝ × ℝ` rather than in its tangent spaces, so the evaluation lemma
  -- is applied by `exact` rather than by `rw`.
  exact (mpullback_apply_pair _ _ _ (1, 0) (0, 1)).symm

/-- **Rectangle integrals over doubly periodic maps are periods.** Let `σ` be a closed two-form on
`M` and `u : ℝ × ℝ → M` a smooth map with `u (t + 1, s) = u (t, s)` and `u (t, s + 1) = u (t, s)`.
Then `∫_{[0,1]²} u^* σ` is the period of `σ` on some class of `H₂(M; ℤ)`. -/
theorem rectangleIntegral_mem_range_closedFormHomologyPeriod_of_periodic (σ : closedForms I M 2)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (h₁ : ∀ t s, u (t + 1, s) = u (t, s))
    (h₂ : ∀ t s, u (t, s + 1) = u (t, s)) :
    rectangleIntegral σ.val.val u (0, 0) (1, 1) ∈ range (closedFormHomologyPeriod σ) := by
  obtain ⟨v, hv, rfl⟩ := AddCircle.exists_contMDiff_comp_prodMap_coe_eq hu h₁ h₂
  exact ⟨_, (rectangleIntegral_comp_prodMap_coe σ hv).symm⟩

/-- **Rectangle integrals over maps agreeing on opposite edges are periods.** Let `σ` be a closed
two-form on `M` and `u : ℝ × ℝ → M` a smooth map with `u (1, t) = u (0, t)` and
`u (s, 1) = u (s, 0)` for `s, t ∈ [0, 1]`. Then `∫_{[0,1]²} u^* σ` is the period of `σ` on some
class of `H₂(M; ℤ)`. -/
theorem rectangleIntegral_mem_range_closedFormHomologyPeriod (σ : closedForms I M 2)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = u (0, t))
    (h₂ : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = u (s, 0)) :
    rectangleIntegral σ.val.val u (0, 0) (1, 1) ∈ range (closedFormHomologyPeriod σ) := by
  rw [← rectangleIntegral_comp_prodMap_collaredSmoothTransition_fract
    (σ.val.isSmoothForm.of_le (by simp)) (hu.of_le (by simp)) h₁ h₂]
  exact rectangleIntegral_mem_range_closedFormHomologyPeriod_of_periodic σ
    (contMDiff_comp_prodMap_collaredSmoothTransition_fract le_rfl hu h₁ h₂) (fun t s ↦ by simp)
    fun t s ↦ by simp

/-- **Rectangle integrals as periods on the class of a torus.** Let `σ` be a closed two-form on
`M`, `u : ℝ × ℝ → M` a smooth map and `f : AddCircle 1 × AddCircle 1 → M` a continuous map with
`f ([s], [t]) = u (s, t)` for `s, t ∈ [0, 1]`. Then `∫_{[0,1]²} u^* σ` is the period of `σ` on the
image `f_*[T]` of the class `TauCeti.addCircleProdFundamentalClass 1 1` of the torus. -/
theorem rectangleIntegral_eq_closedFormHomologyPeriod (σ : closedForms I M 2)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (f : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), M))
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f (s, t) = u (s, t)) :
    rectangleIntegral σ.val.val u (0, 0) (1, 1) =
      closedFormHomologyPeriod σ
        (ContinuousMap.singularHomologyMap ℤ 2 f (addCircleProdFundamentalClass 1 1)) := by
  have m₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
  have h₁ : ∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = u (0, t) := fun t ht ↦ by
    rw [← hf _ m₁ _ ht, ← hf _ m₀ _ ht, e]
  have h₂ : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = u (s, 0) := fun s hs ↦ by
    rw [← hf _ hs _ m₁, ← hf _ hs _ m₀, e]
  -- The flattened and periodized `u` descends to a smooth map `v` of the torus.
  obtain ⟨v, hv, hvQ⟩ := AddCircle.exists_contMDiff_comp_prodMap_coe_eq (p := 1) (q := 1)
    (contMDiff_comp_prodMap_collaredSmoothTransition_fract le_rfl hu h₁ h₂)
    (fun t s ↦ by simp) fun t s ↦ by simp
  rw [← rectangleIntegral_comp_prodMap_collaredSmoothTransition_fract
    (σ.val.isSmoothForm.of_le (by simp)) (hu.of_le (by simp)) h₁ h₂, ← hvQ,
    rectangleIntegral_comp_prodMap_coe σ hv]
  congr 1
  -- `v` is `f` read through the circle map `g : [t] ↦ [ρ (fract t)]` in each factor, which is
  -- homotopic to the identity.
  set ρ := collaredSmoothTransition
  have hρ₀ : ρ 0 = 0 := collaredSmoothTransition_zero
  have hρ₁ : ρ 1 = 1 := collaredSmoothTransition_one
  have hρ : Continuous ρ := (contDiff_collaredSmoothTransition (n := ∞) le_rfl).continuous
  let g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    ⟨AddCircle.liftIco 1 0 fun s ↦ (ρ s : AddCircle (1 : ℝ)),
      AddCircle.liftIco_zero_continuous (by simp only [hρ₀, hρ₁, e]) (by fun_prop)⟩
  have hg (t : ℝ) : g t = (ρ (Int.fract t) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_fract t, ContinuousMap.coe_mk,
      AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
  have hgg := AddCircle.homotopic_id_of_apply_coe_eq hρ hρ₀ hρ₁ hg
  have hfg : f.comp (g.prodMap g) = ⟨v, hv.continuous⟩ := by
    ext z
    obtain ⟨⟨a, b⟩, rfl⟩ := AddCircle.prodMap_coe_surjective (1 : ℝ) 1 z
    rw [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, Prod.map_apply, Prod.map_apply,
      hg, hg, hf _ (collaredSmoothTransition_mem _) _ (collaredSmoothTransition_mem _)]
    exact (congrFun hvQ (a, b)).symm
  have hid : (ContinuousMap.id (AddCircle (1 : ℝ))).prodMap (ContinuousMap.id (AddCircle (1 : ℝ))) =
      ContinuousMap.id _ := by
    ext z <;> simp
  have hfg' : f.Homotopic (f.comp (g.prodMap g)) := by
    simpa [hid] using (ContinuousMap.Homotopic.refl f).comp (hgg.prodMap hgg)
  rw [← hfg, ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 2 hfg']

end TauCeti

end
