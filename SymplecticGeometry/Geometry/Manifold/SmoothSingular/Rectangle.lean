/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Manifold.SmoothSingular.Torus
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Fract
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Periodize
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Topology.Homotopy.AddCircle
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Instances.AddCircle.UnitInterval

/-!
# Rectangle integrals of closed two-forms as periods

Let `σ` be a closed two-form on a manifold `M` and `u : ℝ × ℝ → M` a smooth map with period `1`
in each variable. Then the rectangle integral `∫_{[0,1]²} u^* σ` (Tau Ceti's
`TauCeti.rectangleIntegral`) is a period of `σ` on the integral homology `H₂(M; ℤ)`, a value of
`TauCeti.closedFormHomologyPeriod σ`.

The proof goes through the torus `T² = AddCircle 1 × AddCircle 1`. The integral over the torus of
the pullback of `σ` by a smooth map is the period of `σ` on the image of the class of the torus
(Tau Ceti's `TauCeti.closedFormHomologyPeriod_singularHomologyMap_addCircleProdFundamentalClass`).
The map `u` descends along the quotient map `ℝ × ℝ → T²`, a
surjective local diffeomorphism (`AddCircle.isLocalDiffeomorph_prodMap_coe`), to a smooth map
`v : T² → M` (`IsLocalDiffeomorph.existsUnique_contMDiff_comp_eq`). The integral of `v^* σ` over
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
`(t, s) ↦ u (ρ (fract t), ρ (fract s))` has period `1` in both variables. It is smooth: by the
edge conditions, `u ∘ Prod.map ρ ρ` is periodic in each variable just below `0`, so its
periodization in that variable is smooth (Tau Ceti's `ContMDiff.comp_fract_snd`, used once for
each variable). On the unit square the
periodized map agrees with `u ∘ Prod.map ρ ρ`, whose rectangle integral is that of `u`
(`TauCeti.rectangleIntegral_comp_prodMap_of_contDiff` and
`TauCeti.rectangleIntegral_comp_prodMap_snd_of_contDiff`).

The class is explicit: for a smooth map `v` of the torus, the rectangle integral of its lift to
`ℝ × ℝ` is the period on `v_*[T]`, and for `u` as above and any continuous map `f` of the torus
with `f ([s], [t]) = u (s, t)` on the unit square, the rectangle integral of `u` is the period
on `f_*[T]`. The map that the flattened and periodized `u` induces on the torus is `f` read
through the circle map `[t] ↦ [ρ (fract t)]` in each factor, which is homotopic to the identity,
so it pushes the class of the torus to the same class as `f`
(`ContinuousMap.singularHomologyMap_eq_of_homotopic`).

## Main results

* `TauCeti.rectangleIntegral_comp_prodMap_coe`: the rectangle integral of a closed two-form over
  the lift of a smooth map `v` of the torus is its period on `v_*[T]`.
* `TauCeti.rectangleIntegral_eq_closedFormHomologyPeriod`: the rectangle integral over a smooth
  map `u` of `ℝ²` is the period on `f_*[T]`, for a continuous map `f` of the torus that is `u`
  on the unit square.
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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A smooth map `u` of `ℝ × ℝ` with period `1` in each variable descends to the torus: there is
a smooth map `v : AddCircle 1 × AddCircle 1 → M` with `v ([t], [s]) = u (t, s)`. -/
theorem _root_.ContMDiff.exists_comp_prodMap_coe_eq {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (h₁ : ∀ t s, u (t + 1, s) = u (t, s))
    (h₂ : ∀ t s, u (t, s + 1) = u (t, s)) :
    ∃ v : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → M, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ v ∧
      v ∘ Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (↑) = u := by
  have hQ := AddCircle.isLocalDiffeomorph_prodMap_coe (1 : ℝ) 1 ∞
  have hQs := AddCircle.prodMap_coe_surjective (1 : ℝ) 1
  -- `u` is constant on the fibres of the quotient map, so it descends to the torus.
  have hfac : Function.FactorsThrough u
      (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ))) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    obtain ⟨h₁', h₂'⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h₁')
    obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h₂')
    have p₁ (s : ℝ) : Function.Periodic (fun t ↦ u (t, s)) 1 := fun t ↦ h₁ t s
    have p₂ (t : ℝ) : Function.Periodic (fun s ↦ u (t, s)) 1 := fun s ↦ h₂ t s
    have eb₁ : b₁ = a₁ + k • (1 : ℝ) := by linarith
    have eb₂ : b₂ = a₂ + l • (1 : ℝ) := by linarith
    rw [eb₁, eb₂]
    exact ((p₁ a₂).zsmul k a₁).symm.trans ((p₂ _).zsmul l a₂).symm
  obtain ⟨v, ⟨hv, hvQ⟩, -⟩ := hQ.existsUnique_contMDiff_comp_eq hQs le_rfl hu hfac
  exact ⟨v, hv, hvQ⟩

/-- **Rectangle integrals over doubly periodic maps are periods.** Let `σ` be a closed two-form on
`M` and `u : ℝ × ℝ → M` a smooth map with `u (t + 1, s) = u (t, s)` and `u (t, s + 1) = u (t, s)`.
Then `∫_{[0,1]²} u^* σ` is the period of `σ` on some class of `H₂(M; ℤ)`. -/
theorem rectangleIntegral_mem_range_closedFormHomologyPeriod_of_periodic (σ : closedForms I M 2)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (h₁ : ∀ t s, u (t + 1, s) = u (t, s))
    (h₂ : ∀ t s, u (t, s + 1) = u (t, s)) :
    rectangleIntegral σ.val.val u (0, 0) (1, 1) ∈ range (closedFormHomologyPeriod σ) := by
  obtain ⟨v, hv, rfl⟩ := hu.exists_comp_prodMap_coe_eq h₁ h₂
  exact ⟨_, (rectangleIntegral_comp_prodMap_coe σ hv).symm⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- A smooth map `u` of `ℝ × ℝ` with `u (1, t) = u (0, t)` and `u (s, 1) = u (s, 0)` for
`s, t ∈ [0, 1]`, flattened near the edges of the unit square by `ρ = collaredSmoothTransition`
and periodized: `W (a, b) = u (ρ (fract a), ρ (fract b))` is smooth, has period `1` in each
variable and has the rectangle integral of `u` over the unit square. -/
theorem exists_periodic_rectangleIntegral_eq {u : ℝ × ℝ → M} (σ : closedForms I M 2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = u (0, t))
    (h₂ : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = u (s, 0)) :
    ∃ W : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ W ∧ (∀ t s, W (t + 1, s) = W (t, s)) ∧
      (∀ t s, W (t, s + 1) = W (t, s)) ∧
      (∀ a b, W (a, b) = u (collaredSmoothTransition (Int.fract a),
        collaredSmoothTransition (Int.fract b))) ∧
      rectangleIntegral σ.val.val W (0, 0) (1, 1) =
        rectangleIntegral σ.val.val u (0, 0) (1, 1) := by
  set ρ := collaredSmoothTransition
  have hρ : ContDiff ℝ ∞ ρ := contDiff_collaredSmoothTransition le_rfl
  have hρ₀ {t : ℝ} (ht : t ≤ 0) : ρ t = 0 := collaredSmoothTransition_eq_zero_of_le (by linarith)
  have hρ₁ {t : ℝ} (ht : -(1 / 4) < t) : ρ (t + 1) = 1 :=
    collaredSmoothTransition_eq_one_of_ge (by linarith)
  -- Periodizing a smooth map in the second coordinate keeps it smooth if the map is periodic
  -- just below `0` (Tau Ceti's `ContMDiff.comp_fract_snd`, read on the product model).
  have hfract {F : ℝ × ℝ → M} (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ F)
      (hF₁ : ∀ y {t : ℝ}, -(1 / 4) < t → t < 0 → F (y, t + 1) = F (y, t)) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun w : ℝ × ℝ ↦ F (w.1, Int.fract w.2) :=
    contMDiff_prod_modelWithCornersSelf_iff.1 <|
      (contMDiff_prod_modelWithCornersSelf_iff.2 hF).comp_fract_snd (by norm_num) hF₁
  -- Flatten `u` by `ρ` and periodize it in the second coordinate, then in the first.
  set G : ℝ × ℝ → M := fun w ↦ u (ρ w.1, ρ (Int.fract w.2))
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G :=
    hfract (F := fun w ↦ u (ρ w.1, ρ w.2)) (hu.comp (hρ.prodMap hρ).contMDiff)
      fun y t ht₀ ht₁ ↦ by
        simp only [hρ₁ ht₀, hρ₀ ht₁.le]
        exact h₂ _ (collaredSmoothTransition_mem _)
  have hsw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun w : ℝ × ℝ ↦ (w.2, w.1) :=
    (contDiff_snd.prodMk contDiff_fst).contMDiff
  set W : ℝ × ℝ → M := fun w ↦ u (ρ (Int.fract w.1), ρ (Int.fract w.2))
  have hW : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ W :=
    (hfract (F := fun w ↦ G (w.2, w.1)) (hG.comp hsw)
      fun y t ht₀ ht₁ ↦ by
        simp only [G, hρ₁ ht₀, hρ₀ ht₁.le]
        exact h₁ _ (collaredSmoothTransition_mem _)).comp hsw
  refine ⟨W, hW, fun t s ↦ by simp [W], fun t s ↦ by simp [W], fun a b ↦ rfl, ?_⟩
  have h0 : ρ 0 = 0 := collaredSmoothTransition_zero
  have h1 : ρ 1 = 1 := collaredSmoothTransition_one
  -- On the unit square the periodized map is `u ∘ Prod.map ρ ρ`: periodize in the second
  -- coordinate, then in the first.
  have hsq : EqOn (u ∘ Prod.map ρ ρ) W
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
  have hφ : IsSmoothForm I 0 σ.val.val := σ.val.isSmoothForm.of_le (by simp)
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by simp)
  have hρ₁' : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hcomp : u ∘ Prod.map ρ ρ = (u ∘ Prod.map id ρ) ∘ Prod.map ρ id := rfl
  rw [← rectangleIntegral_congr hsq, hcomp, rectangleIntegral_comp_prodMap_of_contDiff hφ
    (hu₁.comp (contDiff_id.prodMap hρ₁').contMDiff) hρ₁',
    rectangleIntegral_comp_prodMap_snd_of_contDiff hφ hu₁ hρ₁', h0, h1]

/-- **Rectangle integrals over maps agreeing on opposite edges are periods.** Let `σ` be a closed
two-form on `M` and `u : ℝ × ℝ → M` a smooth map with `u (1, t) = u (0, t)` and
`u (s, 1) = u (s, 0)` for `s, t ∈ [0, 1]`. Then `∫_{[0,1]²} u^* σ` is the period of `σ` on some
class of `H₂(M; ℤ)`. -/
theorem rectangleIntegral_mem_range_closedFormHomologyPeriod (σ : closedForms I M 2)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = u (0, t))
    (h₂ : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = u (s, 0)) :
    rectangleIntegral σ.val.val u (0, 0) (1, 1) ∈ range (closedFormHomologyPeriod σ) := by
  obtain ⟨W, hW, hW₁, hW₂, -, hWu⟩ := exists_periodic_rectangleIntegral_eq σ hu h₁ h₂
  exact hWu ▸ rectangleIntegral_mem_range_closedFormHomologyPeriod_of_periodic σ hW hW₁ hW₂

/-- The circle map `[t] ↦ [ρ (fract t)]`, for `ρ = collaredSmoothTransition`, is the end of a
homotopy from the identity: `H (·, 0)` is the identity and `H (·, 1)` is that map. -/
private theorem exists_homotopy_collaredSmoothTransition :
    ∃ H : C(AddCircle (1 : ℝ) × unitInterval, AddCircle (1 : ℝ)), (∀ a, H (a, 0) = a) ∧
      ∀ t : ℝ, H (t, 1) = (collaredSmoothTransition (Int.fract t) : AddCircle (1 : ℝ)) := by
  set ρ := collaredSmoothTransition
  have hρ : Continuous ρ := (contDiff_collaredSmoothTransition (n := ∞) le_rfl).continuous
  -- The straight-line homotopy from `s` to `ρ s` on `[0, 1]`, which fixes both ends, read
  -- in the circle.
  let w : ContinuousMap.Homotopy (ContinuousMap.const unitInterval (0 : AddCircle (1 : ℝ)))
      (ContinuousMap.const unitInterval 0) :=
    { toFun := fun p ↦ (((1 - p.2 : ℝ) * p.1 + p.2 * ρ p.1 : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := by fun_prop
      map_zero_left := fun r ↦ by simp [ρ, collaredSmoothTransition_zero]
      map_one_left := fun r ↦ by
        simp [ρ, collaredSmoothTransition_one, AddCircle.coe_period] }
  have hw (p : unitInterval × unitInterval) :
      w p = (((1 - p.2 : ℝ) * p.1 + p.2 * ρ p.1 : ℝ) : AddCircle (1 : ℝ)) := rfl
  obtain ⟨F, hF⟩ := w.exists_apply_ofUnitInterval_eq (p := 1)
  refine ⟨F, fun a ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := AddCircle.surjective_ofUnitInterval (p := 1) a
    rw [hF, hw]
    simp [AddCircle.ofUnitInterval_apply]
  · have ht : (t : AddCircle (1 : ℝ)) =
        AddCircle.ofUnitInterval 1 ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ := by
      simp [AddCircle.ofUnitInterval_apply]
    rw [ht, hF, hw]
    simp [ρ]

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
  obtain ⟨W, hW, hW₁, hW₂, hWapp, hWu⟩ := exists_periodic_rectangleIntegral_eq σ hu
    (fun t ht ↦ by rw [← hf _ m₁ _ ht, ← hf _ m₀ _ ht, e])
    (fun s hs ↦ by rw [← hf _ hs _ m₁, ← hf _ hs _ m₀, e])
  obtain ⟨v, hv, hvQ⟩ := hW.exists_comp_prodMap_coe_eq hW₁ hW₂
  rw [← hWu, ← hvQ, rectangleIntegral_comp_prodMap_coe σ hv]
  congr 1
  -- `v` is `f` read through the circle map `[t] ↦ [ρ (fract t)]` in each factor, which is
  -- homotopic to the identity.
  obtain ⟨H, hH₀, hH₁⟩ := exists_homotopy_collaredSmoothTransition
  have hmem := collaredSmoothTransition_mem
  let G : ContinuousMap.Homotopy f ⟨v, hv.continuous⟩ :=
    { toFun := fun p ↦ f (H (p.2.1, p.1), H (p.2.2, p.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by simp [hH₀]
      map_one_left := fun z ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := AddCircle.prodMap_coe_surjective (1 : ℝ) 1 z
        simp only [Prod.map_apply, ContinuousMap.coe_mk]
        rw [hH₁, hH₁, hf _ (hmem _) _ (hmem _), ← hWapp]
        exact (congrFun hvQ (a, b)).symm }
  rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 2 ⟨G⟩]

end TauCeti

end
