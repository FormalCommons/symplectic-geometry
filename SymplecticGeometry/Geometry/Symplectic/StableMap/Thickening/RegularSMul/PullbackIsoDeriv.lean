/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackIsoDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# The derivative of the pullback along an unfolding moved by the group of the chart

For a thickening datum `α`, an unfolding `w` of its chart at `b` and an element `γ` of the group
of the chart, let `ε = α.chart.fibreIso γ b` be the arrow from the fibre over `b` to the fibre over
`γ • b`, and `w.smul γ` the unfolding at `γ • b` that `ε` carries `w` to
(`CurveChart.Unfolding.smul`). This file compares the derivatives in the marks of the pullbacks
along the two unfoldings (`SymplecticGeometry.CurveChart.pullbackIsoDeriv`), the one along
`w.smul γ` being taken for the vector `α.ρ γ e` and at the point `ε z`.

* `SymplecticGeometry.StableMap.Datum.pullback_smul_iso_fibreIso`: at each position `y` of the
  marks over `γ • b`, the pullback of `α.ρ γ e` at `ε z` along `(w.smul γ).iso y` is the pullback
  of `e` at `z` along `w.iso x`, `x` the position that `ε⁻¹` carries `y` to, composed with the real
  differential of `ε⁻¹` at `ε z`. The arrow of `w.smul γ` is `ε⁻¹`, then `w.iso x`, then
  `α.chart.fibreIso γ`, so this is the pullback along a composite
  (`CurveChart.pullback_trans_apply`) and the invariance of the perturbations
  (`Datum.pullback_perturbation_trans_fibreIso`).
* `SymplecticGeometry.StableMap.Datum.pullbackIsoDeriv_smul_unfolding_apply`: the derivative of
  the first pullback in the marks, on a tuple `v` of tangent vectors, is the derivative of the
  second at the image of `v` under the differential of `AuxiliaryIso.mapPosition` for `ε⁻¹`,
  composed with the real differential of `ε⁻¹` at `ε z`. The differential of `ε⁻¹` at `ε z`
  does not depend on the marks, and `mapPosition` carries the present position of the marks over
  `γ • b` to the one over `b`, so this is the chain rule. The differential of `mapPosition` is
  given entrywise by
  `TauCeti.NodalGluing.AuxiliaryIso.mfderiv_mapPosition_apply`.

This is a step of the regularity of the perturbation of a thickened map under the groups of the
data, after the moving marks of [Pardon2016], §9.1 and Definition 9.2.5.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definition 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing CategoryTheory

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace Datum

variable (α : Datum I M g n) (e : α.E) {b : α.chart.B} (w : α.chart.Unfolding b) (γ : α.Γ)

/-- **The pullback along an unfolding moved by the group of the chart.** Let
`ε = α.chart.fibreIso γ b`. At a position `y` of the marks over `γ • b`, the pullback of the
perturbation of `α.ρ γ e` at `ε z` along the arrow of `w.smul γ` at `y`, for the constant map with
value `q`, is the pullback of the perturbation of `e` at `z` along the arrow of `w` at the position
that `ε⁻¹` carries `y` to, composed with the real differential of `ε⁻¹` at `ε z`. -/
theorem pullback_smul_iso_fibreIso (y : (w.smul γ).U) (z : Σ i, (α.chart.fibre b).X i)
    (q : M) :
    (α.chart.pullback (α.perturbation (α.ρ γ e)).val ((w.smul γ).iso y) (fun _ ↦ q)
        ((α.chart.fibreIso γ b).toIso z) :
        ℂ →ₗ[ℝ] TangentSpace I q) =
      (α.chart.pullback (α.perturbation e).val (w.iso ⟨_, (w.mem_smul_U_iff γ).mp y.property⟩)
          (fun _ ↦ q) z :
        ℂ →ₗ[ℝ] TangentSpace I q) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Groupoid.inv (α.chart.fibreIso γ b)).toIso
          ((α.chart.fibreIso γ b).toIso z) : ℂ →L[ℝ] ℂ).toLinearMap := by
  set ε := α.chart.fibreIso γ b
  set x : w.U := ⟨_, (w.mem_smul_U_iff γ).mp y.property⟩
  have hz : (Groupoid.inv ε).toIso (ε.toIso z) = z := by
    rw [AuxiliaryMarkedCurve.toIso_groupoid_inv, Iso.symm_apply_apply]
  -- The point of the fibre over `b` is fixed by the dependent types: generalize it.
  have key : ∀ z₁, z₁ = z → ∀ v₁ : ℂ,
      α.chart.pullback (α.perturbation e).val (w.iso x) (fun _ ↦ q) z₁ v₁ =
        α.chart.pullback (α.perturbation e).val (w.iso x) (fun _ ↦ q) z v₁ := by
    rintro _ rfl _
    rfl
  set A := (Groupoid.inv ε).withAuxiliary y.val ((w.smul γ).subset_auxiliaryPositions y.property)
  have hA : ⇑A = ⇑(Groupoid.inv ε).toIso := by
    rw [AuxiliaryIso.coe_withAuxiliary, AuxiliaryIso.coe_toIso]
  ext v
  have h := α.chart.pullback_trans_apply (α.perturbation (α.ρ γ e)).val A
    ((w.iso x).trans (α.chart.fibreIso γ (w.base x)))
    (fun _ ↦ q) (ε.toIso z) v
  have h2 := α.pullback_perturbation_trans_fibreIso γ e (w.iso x) (fun _ ↦ q) (A (ε.toIso z))
  rw [CurveChart.Unfolding.smul_iso, AuxiliaryMarkedCurve.comp_def]
  refine h.trans ((LinearMap.congr_fun h2 _).trans ((key _ (hA ▸ hz) _).trans ?_))
  have hD : ∀ v₁ : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A (ε.toIso z) v₁ : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Groupoid.inv ε).toIso (ε.toIso z) v₁ := fun v₁ ↦ by rw [hA]
  exact (congrArg _ (hD v)).trans (LinearMap.comp_apply _ _ _).symm

/-- **The derivative of the pullback along an unfolding moved by the group of the chart.** Let
`ε = α.chart.fibreIso γ b`. The derivative in the marks of the pullback of the perturbation of
`α.ρ γ e` at `ε z` along `w.smul γ`, for the constant map with value `q`, on a tuple `v` of
tangent vectors at the present position of the marks over `γ • b`, is the derivative of the
pullback of the perturbation of `e` at `z` along `w`, on the image of `v` under the differential
of `AuxiliaryIso.mapPosition` for `ε⁻¹` at that position, composed with the real differential of
`ε⁻¹` at `ε z`. The differential of `mapPosition` moves each entry of `v` by the differential of
`ε⁻¹` and permutes the entries (`AuxiliaryIso.mfderiv_mapPosition_apply`). -/
theorem pullbackIsoDeriv_smul_unfolding_apply (z : Σ i, (α.chart.fibre b).X i) (q : M)
    (v : Fin α.r → ℂ) :
    α.chart.pullbackIsoDeriv (α.perturbation (α.ρ γ e)).val (w.smul γ)
        ((α.chart.fibreIso γ b).toIso z) q v =
      (α.chart.pullbackIsoDeriv (α.perturbation e).val w z q
        (mfderiv (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
          (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
          (Groupoid.inv (α.chart.fibreIso γ b)).mapPosition
          ((α.chart.fibre (γ • b)).marking.point ∘ Sum.inr) v)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Groupoid.inv (α.chart.fibreIso γ b)).toIso
          ((α.chart.fibreIso γ b).toIso z) : ℂ →L[ℝ] ℂ) := by
  set ε := α.chart.fibreIso γ b
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Groupoid.inv ε).toIso (ε.toIso z)
  -- The positions over `b` that `ε⁻¹` carries the positions of `(w.smul γ).U` to.
  let m : (w.smul γ).U → w.U :=
    fun y ↦ ⟨(Groupoid.inv ε).mapPosition y, (w.mem_smul_U_iff γ).mp y.property⟩
  have hm : ContMDiff (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)) ∞ m :=
    ContMDiff.restrictPreimage (Groupoid.inv ε).contMDiff_mapPosition w.U
  set G : w.U → ℂ →L[ℝ] F := fun x ↦ LinearMap.toContinuousLinearMap
    (α.chart.pullback (α.perturbation e).val (w.iso x) (fun _ ↦ q) z : ℂ →ₗ[ℝ] TangentSpace I q)
  have hfun : (fun y : (w.smul γ).U ↦ (LinearMap.toContinuousLinearMap
      (α.chart.pullback (α.perturbation (α.ρ γ e)).val ((w.smul γ).iso y) (fun _ ↦ q) (ε.toIso z) :
        ℂ →ₗ[ℝ] TangentSpace I q) : ℂ →L[ℝ] F)) = fun y ↦ (G (m y)).comp D :=
    funext fun y ↦ ContinuousLinearMap.ext fun v₁ ↦
      LinearMap.congr_fun (α.pullback_smul_iso_fibreIso e w γ y z q) v₁
  set c : (w.smul γ).U := ⟨_, (w.smul γ).center_mem⟩
  have hc : m c = ⟨_, w.center_mem⟩ :=
    Subtype.ext (AuxiliaryIso.mapPosition_point_comp_inr (Groupoid.inv ε))
  have hG : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] F) G
      (m c) (α.chart.pullbackIsoDeriv (α.perturbation e).val w z q) := by
    rw [hc, CurveChart.pullbackIsoDeriv_def]
    have hs := α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property
    exact ((α.chart.contMDiff_pullback_iso hs w z q).mdifferentiable (by simp) _).hasMFDerivAt
  have hmd : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)) m c
      (mfderiv (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ))
        (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)) (Groupoid.inv ε).mapPosition
        ((α.chart.fibre (γ • b)).marking.point ∘ Sum.inr)) := by
    exact ((hm.mdifferentiable (by simp) c).hasMFDerivAt).congr_mfderiv
      (TauCeti.Manifold.mfderiv_restrictPreimage (AuxiliaryIso.continuous_mapPosition _) w.U)
  have hP := ((ContinuousLinearMap.compL ℝ ℂ ℂ F).flip D).hasMFDerivAt (x := G (m c))
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin α.r ↦ 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ →L[ℝ] F)
      (fun y ↦ (G (m y)).comp D) c _ := hP.comp c (hG.comp c hmd)
  rw [CurveChart.pullbackIsoDeriv_def, hfun, h.mfderiv]
  -- `rfl`: the two sides agree by `ContinuousLinearMap.comp_apply`, `flip_apply` and
  -- `compL_apply`, but the composites are typed through tangent spaces that are the model spaces
  -- only after unfolding `TangentSpace`, so `rw` with these lemmas fails on the motive.
  rfl

end Datum

end StableMap

end SymplecticGeometry

end
