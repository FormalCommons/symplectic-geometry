/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.SmoothSingular.CylinderClass
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.EndArea
import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.EndArea
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops

/-!
# The area of the end of an asymptotic cylinder at `-∞`

Let `w : ℝ × ℝ → M` be a smooth cylinder into a compact manifold whose loops converge in `C¹`, in
local charts, to a smooth loop `x` as `s → -∞` (`SymplecticGeometry.Floer.TendstoLoopC1`). For a
height `b`, the cylinder clamped below `b`, `(s, t) ↦ w (min s b, t)`, runs from `x` to the loop
of `w` at the height `b`, and has a class of cylinders
`SymplecticGeometry.CylinderClass.ofAsymptotic`. This file proves that the area of that class for
a closed two-form tends to `0` as `b → -∞`
(`SymplecticGeometry.CylinderClass.tendsto_area_ofAsymptotic_min_atBot`).

## Proof

Below some height `b₀` the cylinder lies in a tube around `x` (`TauCeti.Floer.exists_isTube`, a
public copy of a private lemma of Tau Ceti): a smooth map `Φ` of `M` into a Euclidean space and a
smooth retraction `R`, defined on an open set `V`, of a neighbourhood `U` of the image of `x`,
such that the segments from `Φ (w (b, t))` to `Φ (x t)` lie in `V` for `b ≤ b₀`. Retracted by
`R`, with the parameter `smoothTransition r` on the segments, they form a smooth cylinder from the
loop at the height `b` to `x` (`TauCeti.Floer.IsTube.contMDiff_comp_lineMap`). That cylinder is
homotopic relative to its ends to the reversed clamped cylinder, by the straight homotopy between
the two read through `Φ` and retracted by `R`; so it represents the reversed class
(`SymplecticGeometry.CylinderClass.mk_eq_mk_of_homotopic`), and the area of the class is minus its
rectangle integral (`SymplecticGeometry.CylinderClass.area_eq`,
`SymplecticGeometry.CylinderClass.area_symm`). These integrals tend to `0` by Tau Ceti's
`TauCeti.tendsto_rectangleIntegral_comp_lineMap`, since the loops converge with their velocities
in the tangent bundle
(`SymplecticGeometry.Floer.tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist`).

The proof adapts that of Tau Ceti's
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`,
which takes the same tube. Where that proof deforms the tail of the cylinder and lifts caps along
it, a class of cylinders needs only the straight cylinder, since the deformation to it stays inside
the tube.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open Filter Real Set Topology TauCeti TauCeti.Floer SymplecticGeometry.Floer
open scoped Manifold ContDiff

namespace SymplecticGeometry.CylinderClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- **The area of the end of an asymptotic cylinder at `-∞` tends to `0`.** Let `w` be a smooth
cylinder into a compact manifold whose loops converge in `C¹`, in local charts, to the smooth
loop `x` as `s → -∞`, and let `y b` be the loop `t ↦ w (b, t)` of `w` at the height `b`. For a
closed two-form `σ`, the area of the class `ofAsymptotic` from `x` to `y b` of the clamped cylinder
`(s, t) ↦ w (min s b, t)` tends to `0` as `b → -∞`. -/
theorem tendsto_area_ofAsymptotic_min_atBot (σ : closedForms I M 2) {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) {x : C(AddCircle (1 : ℝ), M)}
    (hx : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ x t) (hconv : TendstoLoopC1 I w (fun t ↦ x t) atBot)
    {y : ℝ → C(AddCircle (1 : ℝ), M)} (hy : ∀ b (t : ℝ), y b t = w (b, t))
    {hv : ∀ b, Continuous fun z : ℝ × ℝ ↦ w (min z.1 b, z.2)}
    {hloop : ∀ b s, w (min s b, 0) = w (min s b, 1)}
    {h₀ : ∀ b (t : unitInterval), Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 b, z.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.toLoop t))}
    {h₁ : ∀ b (t : unitInterval), Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 b, z.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((y b).toLoop t))} :
    Tendsto (fun b ↦ area σ (ofAsymptotic (hv b) (hloop b) (h₀ b) (h₁ b))) atBot (𝓝 0) := by
  -- The loops converge with their velocities in the tangent bundle, and so pointwise.
  have hvel (t : ℝ) : Tendsto (fun p : ℝ × ℝ ↦
      (⟨w p, Manifold.curveVelocity I (fun t ↦ w (p.1, t)) p.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨x t, Manifold.curveVelocity I (fun t : ℝ ↦ x t) t⟩) := by
    obtain ⟨ρ, hρ, hsrc, hc⟩ := tendstoLoopC1_iff.1 hconv t
    exact tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist hρ (hw.of_le (by simp))
      (hx.of_le (by simp)) hsrc hc
  have hpt (t : ℝ) : Tendsto w (atBot ×ˢ 𝓝 t) (𝓝 (x t)) :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp (hvel t)
  -- Below some height `b₀`, the cylinder lies in a Euclidean tube around `x`.
  have hwp (z : ℝ × ℝ) : w (z.1, z.2 + 1) = w z := by
    rw [← hy, ← hy, AddCircle.coe_add_period]
  have hxp : Function.Periodic (fun t : ℝ ↦ x t) 1 := fun t ↦ by
    simp only [AddCircle.coe_add_period]
  obtain ⟨n, Φ, R, V, U, δ, hΦ, hR, b₀, hb₀⟩ := exists_isTube hx hxp hwp fun t _ ↦ hpt t
  have hT := hb₀ b₀ le_rfl
  have hΦc : Continuous Φ := hT.continuous
  have hxc : Continuous x := x.continuous
  have hRΦ := hT.apply_apply
  have hδ : 0 < δ := dist_nonneg.trans_lt (hT.close b₀ le_rfl 0).2
  have hxW (θ : AddCircle (1 : ℝ)) : x θ ∈ U := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact hT.mem t
  have hball {θ : AddCircle (1 : ℝ)} {q : EuclideanSpace ℝ (Fin n)}
      (hq : dist q (Φ (x θ)) < δ) : q ∈ V := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact hT.mem_of_dist_lt t q hq
  have htube (s : ℝ) (hs : s ≤ b₀) (θ : AddCircle (1 : ℝ)) :
      y s θ ∈ U ∧ dist (Φ (y s θ)) (Φ (x θ)) < δ := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hy]
    exact hT.close s hs t
  -- The segments from the loops below `b₀` to `x` stay `δ`-close to `x`.
  have hseg (s : ℝ) (hs : s ≤ b₀) (θ : AddCircle (1 : ℝ)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      dist (AffineMap.lineMap (Φ (y s θ)) (Φ (x θ)) r) (Φ (x θ)) < δ := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hy]
    exact hT.dist_lineMap_lt hs t hr.1 hr.2
  have hst (r : ℝ) : smoothTransition r ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg r, smoothTransition.le_one r⟩
  -- The straight cylinders from the loops of `w` to `x`, retracted by `R`.
  set S : ℝ → ℝ × ℝ → M := fun b z ↦
    R (AffineMap.lineMap (Φ (w (b, z.2))) (Φ (x z.2)) (smoothTransition z.1)) with hS_def
  -- Their integrals tend to `0`.
  have hlim : Tendsto (fun b ↦ rectangleIntegral σ.val.val (S b) (0, 0) (1, 1)) atBot (𝓝 0) := by
    rw [hS_def]
    refine tendsto_rectangleIntegral_comp_lineMap (φ := σ.val.val) (l := atBot)
      (σ.val.isSmoothForm.of_le (by simp)) (hΦ.of_le (by simp)) (hR.of_le (by simp)) hT.isOpen
      (γ := fun b t ↦ w (b, t)) (x := fun t : ℝ ↦ x t) (hx.of_le (by simp))
      (fun t ↦ hball (θ := t) (by rw [dist_self]; exact hδ)) ?_
      fun t _ ↦ (hvel t).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
    filter_upwards [eventually_le_atBot b₀] with b hb
    refine ⟨(hw.comp (contDiff_const.prodMk contDiff_id).contMDiff).of_le (by simp),
      fun z ↦ hball (θ := (z.2 : AddCircle (1 : ℝ))) ?_⟩
    rw [← hy]
    exact hseg b hb _ (hst _)
  -- Below `b₀`, the area of the class is minus the integral over the straight cylinder.
  have harea (b : ℝ) (hb : b ≤ b₀) : area σ (ofAsymptotic (hv b) (hloop b) (h₀ b) (h₁ b)) =
      -rectangleIntegral σ.val.val (S b) (0, 0) (1, 1) := by
    have hmem (θ : AddCircle (1 : ℝ)) (r : ℝ) :
        AffineMap.lineMap (Φ (y b θ)) (Φ (x θ)) (smoothTransition r) ∈ V :=
      hball (hseg b hb θ (hst r))
    let w' : ContinuousMap.Homotopy (y b) x :=
      { toFun q := R (AffineMap.lineMap (Φ (y b q.2)) (Φ (x q.2)) (smoothTransition q.1))
        continuous_toFun := hR.continuousOn.comp_continuous (by fun_prop) fun q ↦ hmem _ _
        map_zero_left θ := by
          simp [smoothTransition.zero_of_nonpos le_rfl, hRΦ _ (htube b hb θ).1]
        map_one_left θ := by simp [smoothTransition.one_of_one_le le_rfl, hRΦ _ (hxW θ)] }
    -- The values of `w'`, by its definition.
    have hw'_apply (q : unitInterval × AddCircle (1 : ℝ)) :
        w' q = R (AffineMap.lineMap (Φ (y b q.2)) (Φ (x q.2)) (smoothTransition q.1)) :=
      rfl
    have hw' (s : unitInterval) (t : ℝ) : w' (s, t) = S b (s, t) := by
      rw [hw'_apply, hS_def, hy]
    have hSc : IsSmoothCylinder I (fun t : ℝ ↦ y b t) (fun t : ℝ ↦ x t) (S b) := by
      refine IsSmoothCylinder.mk ?_ (fun t ↦ ?_) (fun t _ ↦ ?_) (fun s _ ↦ ?_)
      · exact hT.contMDiff_comp_lineMap hΦ hR hw hx hb
      · simp [S, smoothTransition.zero_of_nonpos le_rfl, ← hy, hRΦ _ (htube b hb _).1]
      · simp [S, smoothTransition.one_of_one_le le_rfl, hRΦ _ (hxW _)]
      · simp [S, ← hy, AddCircle.coe_period]
    -- The clamped cylinder stays in the tube.
    set A := ((asymptoticLoopHomotopy (hv b) (hloop b) (h₀ b) (h₁ b)).toAddCircleHomotopy 1).cast
      x.toAddCircle_toLoop (y b).toAddCircle_toLoop
    have hA (q : unitInterval × AddCircle (1 : ℝ)) : A q ∈ U ∧ dist (Φ (A q)) (Φ (x q.2)) < δ := by
      obtain ⟨r, θ⟩ := q
      obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
      simp only [A, ContinuousMap.Homotopy.cast_apply, AddCircle.ofUnitInterval_apply,
        ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul]
      simp only [mul_one]
      by_cases hr₀ : r = 0
      · subst hr₀
        simp only [ContinuousMap.HomotopyWith.apply_zero, Path.coe_toContinuousMap,
          ContinuousMap.toLoop_apply, mul_one, dist_self]
        exact ⟨hxW _, hδ⟩
      by_cases hr₁ : r = 1
      · subst hr₁
        simp only [ContinuousMap.HomotopyWith.apply_one, Path.coe_toContinuousMap,
          ContinuousMap.toLoop_apply, mul_one]
        exact htube b hb _
      have hr : (r : ℝ) ∈ Ioo 0 1 :=
        ⟨lt_of_le_of_ne r.property.1 fun h ↦ hr₀ (Subtype.ext h.symm),
          lt_of_le_of_ne r.property.2 fun h ↦ hr₁ (Subtype.ext h)⟩
      rw [asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr, ← hy]
      exact htube _ ((min_le_right _ _).trans hb) _
    -- The straight cylinder is homotopic to the reversed clamped cylinder relative to its ends.
    have hhom : w'.Homotopic A.symm := by
      refine ContinuousMap.Homotopy.Homotopic.of_continuous
        (fun q ↦ R (AffineMap.lineMap
          (AffineMap.lineMap (Φ (y b q.2.2)) (Φ (x q.2.2)) (smoothTransition q.1))
          (Φ (A.symm (q.1, q.2.2))) (q.2.1 : ℝ)))
        (hR.continuousOn.comp_continuous (by fun_prop) fun q ↦ ?_) (fun s θ ↦ ?_) (fun s θ ↦ ?_)
        (fun r θ ↦ ?_) (fun r θ ↦ ?_)
      · refine hball (θ := q.2.2) ((convex_ball (Φ (x q.2.2)) δ).lineMap_mem ?_ ?_
          q.2.1.property)
        · exact hseg b hb _ (hst _)
        · simpa using (hA (unitInterval.symm q.1, q.2.2)).2
      · simp [smoothTransition.zero_of_nonpos le_rfl, hRΦ _ (htube b hb θ).1]
      · simp [smoothTransition.one_of_one_le le_rfl, hRΦ _ (hxW θ)]
      · rw [hw'_apply]
        simp
      · simpa using hRΦ _ (hA (unitInterval.symm r, θ)).1
    rw [← neg_neg (area σ _), ← area_symm, ofAsymptotic_def, ← mk_symm,
      area_eq σ hSc hw' (mk_eq_mk_of_homotopic hhom)]
  rw [← neg_zero]
  exact hlim.neg.congr' (by
    filter_upwards [eventually_le_atBot b₀] with b hb
    exact (harea b hb).symm)

end SymplecticGeometry.CylinderClass

end
