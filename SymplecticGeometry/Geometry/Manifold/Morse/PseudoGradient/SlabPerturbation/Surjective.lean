/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Duhamel
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.VectorField.Chart.Spanning

/-!
# Perturbations near one point of an orbit move its end point in every direction

Let `X₀` be a smooth vector field on a compact Hausdorff manifold `M` modelled on a
finite-dimensional space, `φ = flowOf X₀`, `x` a point, `T > 0` a time and `y = φ(σ₀, x)` a point
of the orbit segment from `x`, `σ₀ ∈ [0, T]`, through which that segment passes only once. For any
neighbourhood `W` of `y` there is a finite family `Y` of smooth vector fields, all vanishing outside
one compact subset of `W`, such that the derivative at `s = 0` of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) T x` is onto the tangent space at `φ(T, x)`
(`TauCeti.exists_range_mfderiv_flowOf_add_sum_smul_eq_top`). In particular its range spans that
tangent space together with the line of `X₀` there, which is what transversality by perturbation
asks for.

By Duhamel's formula
(`TauCeti.mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral`), the field `Y i`
contributes `dφ_T(x) (∫ u in 0..T, dφ₋ᵤ(φᵤ x) (Y i (φᵤ x)))` to that range, and `dφ_T(x)` is
invertible. So it is enough that these integrals, for `Y i` running over the smooth fields
supported in a compact subset of `W`, span `T_x M`; a basis among them gives the family. If a
nonzero covector `ℓ` killed all of them, choose a smooth field `V` with `ℓ(dφ₋σ₀(y) (V y)) ≠ 0`
(from Tau Ceti's spanning fields `TauCeti.exists_span_range_eq_top_of_isCompact`). The function
`u ↦ ℓ(dφ₋ᵤ(φᵤ x) (V (φᵤ x)))` keeps the sign of its value at `σ₀` on an interval around `σ₀`,
and the orbit segment meets a small neighbourhood of `y` only for times in that interval. A smooth
bump `ρ ≥ 0`, equal to `1` at `y` and supported in that neighbourhood, then makes the integrand of
`ℓ` applied to the contribution of `ρ • V` of one sign, and nonzero at `σ₀`; so that contribution
is not killed by `ℓ`.

This is the analogue on a manifold, for perturbations of the field rather than of a function, of
Tau Ceti's `TauCeti.exists_admissible_range_fderiv_perturbedFlow_sup_span_eq_top`
(`TauCeti/Analysis/Calculus/Morse/MorseSmale/Surjective.lean`). The passage from the spanning of
the contributions to the family, by `Submodule.exists_fun_fin_finrank_span_eq` and the transport by
`dφ_T(x)`, follows the proof of that theorem. The spanning of the contributions is proved
differently: Tau Ceti tests against perturbations of a function, which only reach the directions
transverse to the flow and need a vanishing lemma for integrals against bumps, while a general
perturbation of the field reaches every direction, and the sign argument above suffices.

## Main results

* `TauCeti.exists_range_mfderiv_flowOf_add_sum_smul_eq_top`: a finite family of smooth fields
  supported in a compact subset of a prescribed neighbourhood of a point of the orbit, whose
  parameter derivative at `0` at the time `T` is onto.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- The vectors `∫ u in 0..T, dφ₋ᵤ(φᵤ x) (Z (φᵤ x))`, `φ = flowOf X₀`, for `Z` running over the
smooth fields vanishing outside a compact subset of a neighbourhood `W` of a point `φ(σ₀, x)` that
the orbit segment over `[0, T]` passes only once, span `T_x M`. -/
private theorem span_range_integral_mfderiv_flowOf_neg_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {x : M} {T σ₀ : ℝ} (hT : 0 < T) (hσ₀ : σ₀ ∈ Icc 0 T)
    (hret : ∀ u ∈ Icc 0 T, flowOf X₀ u x = flowOf X₀ σ₀ x → u = σ₀)
    {W : Set M} (hW : W ∈ 𝓝 (flowOf X₀ σ₀ x)) :
    Submodule.span ℝ (range fun Z : {Z : (p : M) → TangentSpace 𝓘(ℝ, E) p //
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun p ↦ (⟨p, Z p⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
          ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ p ∉ K, Z p = 0} ↦
      ∫ u in (0 : ℝ)..T, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-u)) (flowOf X₀ u x)
        (Z.val (flowOf X₀ u x)) : E)) = ⊤ := by
  have hv : CMDiff 1 (fun y ↦ (⟨y, X₀ y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hX₀.of_le (by simp)
  have hcomplete := isCompleteVectorField_of_compactSpace hv
  set y := flowOf X₀ σ₀ x
  set N : ℝ → E →L[ℝ] E := fun u ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-u)) (flowOf X₀ u x)
  have hγ : Continuous fun u ↦ flowOf X₀ u x :=
    continuous_iff_continuousAt.2 fun u ↦
      (mdifferentiableAt_flowOf hv (hcomplete.mem_flowDomain u x)).continuousAt
  by_contra hS
  obtain ⟨ℓ, hℓ0, hℓS⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hS) inferInstance
  -- A smooth field `V` whose value at `y`, transported back to `x`, is not killed by `ℓ`.
  obtain ⟨k, V, -, -, -, hV, -, hVspan⟩ := exists_span_range_eq_top_of_isCompact
    (I := 𝓘(ℝ, E)) (isCompact_singleton (x := y)) isOpen_univ (subset_univ _)
  obtain ⟨j, hj⟩ : ∃ j, ℓ (N σ₀ (V j y)) ≠ 0 := by
    by_contra! h
    obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
      by_contra! h'
      exact hℓ0 (LinearMap.ext h')
    have hmem : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ σ₀) x w : TangentSpace 𝓘(ℝ, E) y) ∈
        Submodule.span ℝ (range fun i ↦ V i y) := by
      rw [hVspan y rfl]
      exact Submodule.mem_top
    have hker : Submodule.span ℝ (range fun i ↦ V i y) ≤
        LinearMap.ker (ℓ ∘ₗ (N σ₀ : E →ₗ[ℝ] E)) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
    have h0 : ℓ (N σ₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ σ₀) x w)) = 0 :=
      LinearMap.mem_ker.1 (hker hmem)
    have hNw : N σ₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ σ₀) x w) = w :=
      mfderiv_flowOf_neg_mfderiv_flowOf_apply hv (hcomplete.mem_flowDomain σ₀ x) w
    exact hw (hNw ▸ h0)
  set a := ℓ (N σ₀ (V j y))
  -- The covector `ℓ` applied to `V` along the orbit, transported back to `x`.
  set g : ℝ → ℝ := fun u ↦ ℓ (N u (V j (flowOf X₀ u x)))
  have hNV : Continuous fun u ↦ N u (V j (flowOf X₀ u x)) := by
    have h := continuous_mfderiv_flowOf_neg_apply_sum_smul hX₀ (Y := fun _ : Fin 1 ↦ V j)
      (fun _ ↦ hV j) x 1
    simp only [Fin.sum_univ_one, Pi.one_apply, one_smul] at h
    -- `h` is stated with the derivative as a map of tangent spaces, `N u` reads it in `E`.
    exact h
  have hg : Continuous g := (LinearMap.continuous_of_finiteDimensional ℓ).comp hNV
  -- `a * g` is positive on an interval around `σ₀`.
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1
    ((continuous_const.mul hg).continuousAt.eventually
      (lt_mem_nhds (show 0 < a * g σ₀ from mul_self_pos.2 hj)))
  -- Outside that interval, the orbit segment stays away from a neighbourhood of `y`.
  set C := (fun u ↦ flowOf X₀ u x) '' {u ∈ Icc 0 T | δ ≤ dist u σ₀}
  have hC : IsCompact C :=
    ((isCompact_Icc).inter_right (isClosed_le continuous_const
      (continuous_id.dist continuous_const))).image hγ
  have hyC : y ∉ C := by
    rintro ⟨u, ⟨hu, hδu⟩, hyu⟩
    rw [hret u hu hyu, dist_self] at hδu
    exact hδ.not_ge hδu
  obtain ⟨t, ht, htc, htO⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (interior_mem_nhds.2 hW) (hC.isClosed.isOpen_compl.mem_nhds hyC))
  -- A smooth bump `ρ`, equal to `1` at `y` and vanishing outside `t`.
  obtain ⟨ρ, hρ, hρr, hρ0, hρ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl (isClosed_singleton (x := y))
    (Set.disjoint_singleton_right.2 (not_not.2 (mem_interior_iff_mem_nhds.2 ht)))
  have hρt : ∀ p ∉ t, ρ p = 0 := fun p hp ↦ (hρ0 p).1 fun hp' ↦ hp (interior_subset hp')
  have hρnn : ∀ p, 0 ≤ ρ p := fun p ↦ (hρr (mem_range_self p)).1
  have hρy : ρ y = 1 := (hρ1 y).1 rfl
  -- The contribution of `ρ • V` is killed by `ℓ`.
  have hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun p ↦ (⟨p, (ρ • V j) p⟩ : TangentBundle 𝓘(ℝ, E) M)) := hρ.smul_section (hV j)
  have hZt : ∀ p ∉ t, (ρ • V j) p = 0 := fun p hp ↦ by simp [hρt p hp]
  have hℓZ := (Submodule.mem_bot ℝ).1 (hℓS ▸ Submodule.mem_map_of_mem (f := ℓ)
    (Submodule.subset_span (mem_range_self
      (⟨ρ • V j, hZ, t, htc.isCompact, fun p hp ↦ interior_subset (htO hp).1, hZt⟩ :
        {Z : (p : M) → TangentSpace 𝓘(ℝ, E) p // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun p ↦ (⟨p, Z p⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
            ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ p ∉ K, Z p = 0}))))
  have hpt : ∀ u, N u ((ρ • V j) (flowOf X₀ u x)) =
      ρ (flowOf X₀ u x) • N u (V j (flowOf X₀ u x)) := fun u ↦ by
    rw [Pi.smul_apply']
    exact map_smul (N u) _ _
  have hint : IntervalIntegrable (fun u ↦ N u ((ρ • V j) (flowOf X₀ u x)))
      MeasureTheory.volume 0 T := by
    simp_rw [hpt]
    exact ((hρ.continuous.comp hγ).smul hNV).intervalIntegrable 0 T
  have hcomm : ℓ (∫ u in (0 : ℝ)..T, N u ((ρ • V j) (flowOf X₀ u x))) =
      ∫ u in (0 : ℝ)..T, ρ (flowOf X₀ u x) * g u := by
    rw [← LinearMap.coe_toContinuousLinearMap' ℓ,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [LinearMap.coe_toContinuousLinearMap', hpt, map_smul, smul_eq_mul, g]
  -- But `a` times the integrand is nonnegative, and positive at `σ₀`.
  have hpos : (∫ _ in (0 : ℝ)..T, (0 : ℝ)) <
      ∫ u in (0 : ℝ)..T, a * (ρ (flowOf X₀ u x) * g u) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
      continuousOn_const
      (continuous_const.mul ((hρ.continuous.comp hγ).mul hg)).continuousOn
      (fun u hu ↦ ?_) ⟨σ₀, hσ₀, ?_⟩
    · by_cases hδu : dist u σ₀ < δ
      · rw [mul_left_comm]
        exact mul_nonneg (hρnn _) (hδg hδu).le
      · have huC : flowOf X₀ u x ∈ C :=
          ⟨u, ⟨Ioc_subset_Icc_self hu, not_lt.1 hδu⟩, rfl⟩
        rw [hρt _ fun h ↦ (htO h).2 huC]
        simp
    · rw [hρy, one_mul]
      exact mul_self_pos.2 hj
  rw [intervalIntegral.integral_zero, intervalIntegral.integral_const_mul, ← hcomm] at hpos
  -- `N u` is the derivative read as a map of `E`, so `hℓZ` states this up to that reading.
  have h0 : ℓ (∫ u in (0 : ℝ)..T, N u ((ρ • V j) (flowOf X₀ u x))) = 0 := hℓZ
  rw [h0, mul_zero] at hpos
  exact hpos.false

/-- **Perturbations near one point of an orbit move its end point in every direction.** On a
compact Hausdorff manifold modelled on a finite-dimensional space, let `X₀` be a smooth vector
field, `x` a point, `T > 0`, and `σ₀ ∈ [0, T]` a time such that the orbit segment
`u ↦ flowOf X₀ u x`, `u ∈ [0, T]`, passes through `flowOf X₀ σ₀ x` only at `u = σ₀`. For every
neighbourhood `W` of `flowOf X₀ σ₀ x` there are finitely many smooth vector fields `Y i`, all
vanishing outside one compact subset of `W`, such that the derivative at `s = 0` of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) T x` is onto the tangent space at `flowOf X₀ T x`.

This is the analogue, for perturbations of the field on a manifold, of Tau Ceti's
`TauCeti.exists_admissible_range_fderiv_perturbedFlow_sup_span_eq_top`; there the perturbations
are those of a function, and the range only spans together with the line of the flow. -/
theorem exists_range_mfderiv_flowOf_add_sum_smul_eq_top
    (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {x : M} {T σ₀ : ℝ} (hT : 0 < T) (hσ₀ : σ₀ ∈ Icc 0 T)
    (hret : ∀ u ∈ Icc 0 T, flowOf X₀ u x = flowOf X₀ σ₀ x → u = σ₀)
    {W : Set M} (hW : W ∈ 𝓝 (flowOf X₀ σ₀ x)) :
    ∃ (n : ℕ) (Y : Fin n → (p : M) → TangentSpace 𝓘(ℝ, E) p) (K : Set M),
      IsCompact K ∧ K ⊆ W ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun p ↦ (⟨p, Y i p⟩ : TangentBundle 𝓘(ℝ, E) M))) ∧
      (∀ i, ∀ p ∉ K, Y i p = 0) ∧
      LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
        (fun s : Fin n → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) 0).toLinearMap = ⊤ := by
  have hv : CMDiff 1 (fun y ↦ (⟨y, X₀ y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hX₀.of_le (by simp)
  have hTx := (isCompleteVectorField_of_compactSpace hv).mem_flowDomain T x
  have htop := span_range_integral_mfderiv_flowOf_neg_eq_top hX₀ hT hσ₀ hret hW
  set S := range fun Z : {Z : (p : M) → TangentSpace 𝓘(ℝ, E) p //
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun p ↦ (⟨p, Z p⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
        ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ p ∉ K, Z p = 0} ↦
    ∫ u in (0 : ℝ)..T, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-u)) (flowOf X₀ u x)
      (Z.val (flowOf X₀ u x)) : E)
  obtain ⟨v, hvS, hvspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  choose Z hZ using hvS
  choose K hK hKW hZK using fun i ↦ (Z i).property.2
  have hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun p ↦ (⟨p, (Z i).val p⟩ : TangentBundle 𝓘(ℝ, E) M)) := fun i ↦ (Z i).property.1
  refine ⟨_, fun i ↦ (Z i).val, ⋃ i, K i, isCompact_iUnion hK, iUnion_subset hKW, hY,
    fun i p hp ↦ hZK i p fun h ↦ hp (mem_iUnion.2 ⟨i, h⟩), ?_⟩
  -- All tangent spaces are `E`; the two derivatives are read as maps into `E`.
  let D : (Fin (Module.finrank ℝ (Submodule.span ℝ S)) → ℝ) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (Submodule.span ℝ S)) → ℝ) 𝓘(ℝ, E)
      (fun s : Fin (Module.finrank ℝ (Submodule.span ℝ S)) → ℝ ↦
        flowOf (X₀ + ∑ i, s i • (Z i).val) T x) 0
  let MT : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ T) x
  -- `dφ_T(x)` carries the contribution of each field of the family into the range of `D`.
  have hDv : ∀ i, D (Pi.single i 1) = MT (v i) := fun i ↦ by
    have hsum : ∀ u, ∑ j, (Pi.single i 1 : Fin _ → ℝ) j • (Z j).val (flowOf X₀ u x) =
        (Z i).val (flowOf X₀ u x) := fun u ↦ by simp [Pi.single_apply]
    have h := mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral hX₀ hY x
      (Pi.single i 1) T
    simp only [hsum] at h
    rw [← hZ i]
    -- `h` is Duhamel's formula between tangent spaces; `D` and `MT` read both sides in `E`.
    exact h
  have hsurj : Function.Surjective D := by
    intro w
    -- Transported back to `x`, `w` is a combination of the contributions `v i`.
    have hw : (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-T)) (flowOf X₀ T x) w) ∈
        Submodule.span ℝ (range v) := by
      rw [hvspan, htop]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
    refine ⟨c, ?_⟩
    have hc' : ∑ i, c i • Pi.single i (1 : ℝ) = c := by
      ext j
      simp [Pi.single_apply]
    calc D c = D (∑ i, c i • Pi.single i 1) := by rw [hc']
      _ = MT (∑ i, c i • v i) := by simp only [map_sum, map_smul, hDv]
      _ = w := by
        rw [hc]
        exact mfderiv_flowOf_mfderiv_flowOf_neg_apply hv hTx w
  exact LinearMap.range_eq_top.2 hsurj

end TauCeti

end
