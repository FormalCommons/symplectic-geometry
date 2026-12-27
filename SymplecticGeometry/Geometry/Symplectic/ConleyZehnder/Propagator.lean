/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.ODE.ReturnMap
public import SymplecticGeometry.Analysis.ODE.DysonSeries
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.ConleyZehnder.Parity
public import TauCeti.Topology.Instances.AddCircle.Coe
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow

/-!
# The Conley–Zehnder index of the propagator of a nondegenerate loop

Let `(V, ω)` be a finite-dimensional symplectic vector space and `S` a loop of operators of `V`
whose propagator `dysonSeriesLeft S` is nondegenerate at time one
(`IsNondegenerateDysonSeriesLeft S 1`). A path of linear symplectic maps that agrees on `[0, 1]`
with the propagator is `1` at time zero, and its value at time one has no eigenvalue one, so
`TauCeti.SymplecticForm.exists_int_conleyZehnderIndex_eq_of_one` says that its Conley–Zehnder
index is an integer (`IsNondegenerateDysonSeriesLeft.exists_int_conleyZehnderIndex_eq`).

For a continuous `S`, the propagator on `[0, 1]` read as a path (`dysonSeriesLeftPath`, from
`Analysis/ODE/DysonSeries.lean`) preserves `ω` when every `S t` is infinitesimally symplectic
(`apply_dysonSeriesLeftPath_apply`); for the form `Im ⟪·, ·⟫` of a complex inner product space
this is `imInnerSymplecticForm_dysonSeriesLeftPath`. Shifting a loop `T` of such operators to
`T - c i` keeps the Conley–Zehnder index of its propagator when the shifts `T - c' i`, for `c'`
between `0` and `c`, are all nondegenerate
(`conleyZehnderIndex_dysonSeriesLeftPath_eq_of_sub_smul_I`): this is Tau Ceti's
`TauCeti.Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`, with its
invertibility hypotheses read as nondegeneracy, and for shifts of either sign.
-/

public section

open TauCeti

namespace SymplecticGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

/-- The propagator of a path `S` of infinitesimally symplectic operators preserves `ω`. -/
theorem apply_dysonSeriesLeftPath_apply {S : ℝ → V →L[ℝ] V} (hS : Continuous S)
    (hskew : ∀ r u w, ω (S r u) w + ω u (S r w) = 0) (t : unitInterval) (u v : V) :
    ω (dysonSeriesLeftPath hS t u) (dysonSeriesLeftPath hS t v) = ω u v := by
  have hB (u w : V) : ω.toBilinForm.toContinuousBilinearMap u w = ω u w :=
    LinearMap.toContinuousBilinearMap_apply _ _ _
  simpa only [hB, dysonSeriesLeftPath_apply] using apply_dysonSeriesLeft_apply_dysonSeriesLeft hS
    ω.toBilinForm.toContinuousBilinearMap (fun r u w ↦ by simpa only [hB] using hskew r u w) t u v

/-- A path of linear symplectic maps that agrees on `[0, 1]` with the propagator of a loop `S`
that is nondegenerate at time one has an integer Conley–Zehnder index. -/
theorem IsNondegenerateDysonSeriesLeft.exists_int_conleyZehnderIndex_eq {S : ℝ → V →L[ℝ] V}
    (hS : IsNondegenerateDysonSeriesLeft S 1) {A B : V →L[ℝ] V} (P : Path A B)
    (hP : ∀ t u v, ω (P t u) (P t v) = ω u v)
    (hPS : ∀ t : unitInterval, P t = dysonSeriesLeft S t) :
    ∃ k : ℤ, ω.conleyZehnderIndex P hP = k := by
  obtain rfl : A = 1 := by rw [← P.source, hPS, Set.Icc.coe_zero, dysonSeriesLeft_zero]
  obtain rfl : B = dysonSeriesLeft S 1 := by rw [← P.target, hPS, Set.Icc.coe_one]
  obtain ⟨k, hk, -⟩ := ω.exists_int_conleyZehnderIndex_eq_of_one P hP hS.eigenspace_one_eq_bot
  exact ⟨k, hk⟩

section ImInner

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The propagator of a path `S` of infinitesimally symplectic operators for `Im ⟪·, ·⟫` preserves
that form. -/
theorem imInnerSymplecticForm_dysonSeriesLeftPath [FiniteDimensional ℝ F] {S : ℝ → F →L[ℝ] F}
    (hS : Continuous S) (hskew : ∀ r v w, (⟪S r v, w⟫_ℂ).im + (⟪v, S r w⟫_ℂ).im = 0)
    (t : unitInterval) (u v : F) :
    imInnerSymplecticForm F (dysonSeriesLeftPath hS t u) (dysonSeriesLeftPath hS t v) =
      imInnerSymplecticForm F u v :=
  apply_dysonSeriesLeftPath_apply hS (fun r u w ↦ by
    simpa only [imInnerSymplecticForm_apply] using hskew r u w) t u v

/-- **Shifting a loop by a multiple of `i` keeps its Conley–Zehnder index** as long as no shift on
the way is degenerate. Let `T` be a loop of infinitesimally symplectic operators for `Im ⟪·, ·⟫`,
and `T'` its shift `T - c i`. If the propagator of `T - c' i` is nondegenerate at time one for
every `c'` between `0` and `c`, the propagators of `T'` and of `T` on `[0, 1]` have the same
Conley–Zehnder index. -/
theorem conleyZehnderIndex_dysonSeriesLeftPath_eq_of_sub_smul_I [FiniteDimensional ℂ F]
    {T T' : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hT : ∀ θ v w, (⟪T θ v, w⟫_ℂ).im + (⟪v, T θ w⟫_ℂ).im = 0) {c : ℝ}
    (hT' : ∀ θ, T' θ = T θ - c • Complex.I • ContinuousLinearMap.id ℝ F)
    (hT's : ∀ θ v w, (⟪T' θ v, w⟫_ℂ).im + (⟪v, T' θ w⟫_ℂ).im = 0)
    (h : ∀ c' ∈ Set.uIcc 0 c, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ T t - c' • Complex.I • ContinuousLinearMap.id ℝ F) 1) :
    (imInnerSymplecticForm F).conleyZehnderIndex
        (dysonSeriesLeftPath (AddCircle.continuous_comp_coe T'))
        (imInnerSymplecticForm_dysonSeriesLeftPath _ fun r ↦ hT's r) =
      (imInnerSymplecticForm F).conleyZehnderIndex
        (dysonSeriesLeftPath (AddCircle.continuous_comp_coe T))
        (imInnerSymplecticForm_dysonSeriesLeftPath _ fun r ↦ hT r) := by
  have hΨ := imInnerSymplecticForm_dysonSeriesLeftPath (AddCircle.continuous_comp_coe T)
    fun r ↦ hT r
  have hΨ' := imInnerSymplecticForm_dysonSeriesLeftPath (AddCircle.continuous_comp_coe T')
    fun r ↦ hT's r
  have hJ : LinearMap.toContinuousLinearMap
      (AlmostComplexStructure.ofComplexModule F).toLinearMap =
        Complex.I • ContinuousLinearMap.id ℝ F :=
    Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id F
  have hinv (c' : ℝ) (hc' : c' ∈ Set.uIcc 0 c) : (Complex.I • CircleSobolev.loopOperator 1 T -
      c' • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible := by
    rw [Floer.isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero, hJ]
    exact isNondegenerateDysonSeriesLeft_iff_det_ne_zero.1 (h c' hc')
  have h₀ (t : unitInterval) : dysonSeriesLeftPath (AddCircle.continuous_comp_coe T) t =
      dysonSeriesLeft (fun r ↦ T r - (0 : ℝ) • LinearMap.toContinuousLinearMap
        (AlmostComplexStructure.ofComplexModule F).toLinearMap) t := by
    simp only [dysonSeriesLeftPath_apply, zero_smul, sub_zero]
  have h₁ (t : unitInterval) : dysonSeriesLeftPath (AddCircle.continuous_comp_coe T') t =
      dysonSeriesLeft (fun r ↦ T r - c • LinearMap.toContinuousLinearMap
        (AlmostComplexStructure.ofComplexModule F).toLinearMap) t := by
    simp only [dysonSeriesLeftPath_apply, hT', hJ]
  rcases le_total 0 c with hc | hc
  · exact Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible hT hc
      (fun c' hc' ↦ hinv c' (Set.Icc_subset_uIcc hc')) _ _ hΨ hΨ' h₀ h₁
  · exact (Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible hT hc
      (fun c' hc' ↦ hinv c' (Set.Icc_subset_uIcc' hc')) _ _ hΨ' hΨ h₁ h₀).symm

end ImInner

end SymplecticGeometry

end
