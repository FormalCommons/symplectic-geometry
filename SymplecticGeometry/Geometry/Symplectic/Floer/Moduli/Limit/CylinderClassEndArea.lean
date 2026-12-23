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
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.EndArea
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops

/-!
# The areas of the ends of an asymptotic cylinder

Let `w : ℝ × ℝ → M` be a smooth cylinder into a σ-compact manifold whose loops converge in `C¹`,
in local charts, to a smooth loop `x` as `s → -∞` (`SymplecticGeometry.Floer.TendstoLoopC1`). For
a height `b`, the cylinder clamped below `b`, `(s, t) ↦ w (min s b, t)`, runs from `x` to the
loop of `w` at the height `b`, and has a class of cylinders
`SymplecticGeometry.CylinderClass.ofAsymptotic`. This file proves that the area of that class for
a closed two-form tends to `0` as `b → -∞`
(`SymplecticGeometry.CylinderClass.tendsto_area_ofAsymptotic_min_atBot`).

At the other end, if the loops of `w` converge to `y` as `s → +∞`, the area of the class from the
loop at the height `b` to `y` of the cylinder clamped above `b`, `(s, t) ↦ w (max s b, t)`, tends
to `0` as `b → +∞` (`SymplecticGeometry.CylinderClass.tendsto_area_ofAsymptotic_max_atTop`). The
reflected cylinder `(s, t) ↦ w (-s, t)` converges to `y` as `s → -∞`
(`SymplecticGeometry.Floer.TendstoLoopC1.comp_neg_fst`); clamped below `-b`, it is the reflection
of the cylinder clamped above `b`, so its class is the reverse one
(`SymplecticGeometry.CylinderClass.ofAsymptotic_comp_neg`), whose area is the opposite
(`SymplecticGeometry.CylinderClass.area_symm`), and the end at `-∞` applies.

## Proof

Below some height `b₀` the cylinder lies in a tube around `x` (`TauCeti.Floer.exists_isTube`, a
public copy of a private lemma of Tau Ceti): a smooth map `Φ` of `M` into a Euclidean space and a
smooth retraction `R`, defined on an open set `V`, of a neighbourhood `U` of the image of `x`,
such that the segments from `Φ (w (b, t))` to `Φ (x t)` lie in `V` for `b ≤ b₀`. Retracted by
`R`, with the parameter `smoothTransition r` on the segments, they form a smooth cylinder from the
loop at the height `b` to `x` (`TauCeti.Floer.IsTube.contMDiff_comp_lineMap`). That cylinder is
homotopic relative to its ends to the reversed clamped cylinder, by the straight homotopy between
the two read through `Φ` and retracted by `R`; so it represents the reversed class
(`SymplecticGeometry.CylinderClass.exists_mk_eq_symm_ofAsymptotic_min`, which needs no
smoothness), and the area of the class is minus its rectangle integral
(`SymplecticGeometry.CylinderClass.area_eq`, `SymplecticGeometry.CylinderClass.area_symm`).
These integrals tend to `0` by `TauCeti.tendsto_rectangleIntegral_comp_lineMap`, since the loops
converge with their velocities in the tangent bundle
(`SymplecticGeometry.Floer.tendsto_curveVelocity_of_tendstoUniformlyOn_loopC1Dist`).

The proof adapts that of Tau Ceti's
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`,
which takes the same tube. Where that proof deforms the tail of the cylinder and lifts caps along
it, a class of cylinders needs only the straight cylinder, since the deformation to it stays inside
the tube.

The lemmas `TauCeti.Floer.IsTube.mem_addCircle`, `TauCeti.Floer.IsTube.mem_of_dist_lt_addCircle`,
`TauCeti.Floer.IsTube.close_addCircle`, `TauCeti.Floer.IsTube.dist_lineMap_lt_addCircle` and
`TauCeti.Floer.IsTube.lineMap_mem_addCircle` read the fields of a tube around a loop of the circle
`AddCircle 1` at the points of the circle.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open Filter Real Set Topology TauCeti TauCeti.Floer SymplecticGeometry.Floer
open scoped Manifold ContDiff

namespace TauCeti.Floer.IsTube

/-! ### Tubes around a loop of the circle -/

variable {M : Type*} [TopologicalSpace M] {E' : Type*} [NormedAddCommGroup E']
  {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M}
  {x y : C(AddCircle (1 : ℝ), M)} {b δ : ℝ}

/-- The points of a loop `x` of the circle around which a tube lies are in `U`. -/
theorem mem_addCircle (h : IsTube Φ R V U w (fun t ↦ x t) b δ) (θ : AddCircle (1 : ℝ)) :
    x θ ∈ U := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact h.mem t

/-- The points `δ`-close to `Φ (x θ)`, for a tube around a loop `x` of the circle, are in `V`. -/
theorem mem_of_dist_lt_addCircle (h : IsTube Φ R V U w (fun t ↦ x t) b δ)
    (θ : AddCircle (1 : ℝ)) {q : E'} (hq : dist q (Φ (x θ)) < δ) : q ∈ V := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact h.mem_of_dist_lt t q hq

/-- For a tube around a loop `x` of the circle, below the height `b`, the loop `y` of the circle
that `w` traces at a height `s ≤ b` lies in `U` and is `δ`-close to `x` after `Φ`. -/
theorem close_addCircle (h : IsTube Φ R V U w (fun t ↦ x t) b δ) {s : ℝ} (hs : s ≤ b)
    (hy : ∀ t : ℝ, y t = w (s, t)) (θ : AddCircle (1 : ℝ)) :
    y θ ∈ U ∧ dist (Φ (y θ)) (Φ (x θ)) < δ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [hy]
  exact h.close s hs t

variable [NormedSpace ℝ E']

/-- For a tube around a loop `x` of the circle, below the height `b`, the points of the segments
from `Φ (y θ)` to `Φ (x θ)` are `δ`-close to `Φ (x θ)`, where `y` is the loop of the circle that
`w` traces at a height `s ≤ b`. -/
theorem dist_lineMap_lt_addCircle (h : IsTube Φ R V U w (fun t ↦ x t) b δ) {s : ℝ}
    (hs : s ≤ b) (hy : ∀ t : ℝ, y t = w (s, t)) (θ : AddCircle (1 : ℝ)) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) : dist (AffineMap.lineMap (Φ (y θ)) (Φ (x θ)) c) (Φ (x θ)) < δ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [hy]
  exact h.dist_lineMap_lt hs t hc₀ hc₁

/-- For a tube around a loop `x` of the circle, below the height `b`, the points of the segments
from `Φ (y θ)` to `Φ (x θ)` are in `V`, where `y` is the loop of the circle that `w` traces at a
height `s ≤ b`. -/
theorem lineMap_mem_addCircle (h : IsTube Φ R V U w (fun t ↦ x t) b δ) {s : ℝ} (hs : s ≤ b)
    (hy : ∀ t : ℝ, y t = w (s, t)) (θ : AddCircle (1 : ℝ)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    AffineMap.lineMap (Φ (y θ)) (Φ (x θ)) c ∈ V :=
  h.mem_of_dist_lt_addCircle θ (h.dist_lineMap_lt_addCircle hs hy θ hc₀ hc₁)

end TauCeti.Floer.IsTube

namespace SymplecticGeometry.CylinderClass

/-! ### The class of the clamped cylinder in a tube -/

section Tube

variable {M : Type} [TopologicalSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M}
  {x y : C(AddCircle (1 : ℝ), M)} {b δ : ℝ}

/-- **The clamped cylinder in a tube.** Let a cylinder `w` lie in a tube `(Φ, R)` around the loop
`x` below the height `b`, and let `y` be the loop `t ↦ w (b, t)`. Then the reverse of the class
`ofAsymptotic` from `x` to `y` of the clamped cylinder `(s, t) ↦ w (min s b, t)` is the class of
a homotopy from `y` to `x` along the straight segments of the tube: its value at `(s, t)` is `R`
of the point of the segment from `Φ (w (b, t))` to `Φ (x t)` at the parameter
`smoothTransition s`. -/
theorem exists_mk_eq_symm_ofAsymptotic_min (hT : IsTube Φ R V U w (fun t ↦ x t) b δ)
    (hy : ∀ t : ℝ, y t = w (b, t)) {hv : Continuous fun z : ℝ × ℝ ↦ w (min z.1 b, z.2)}
    {hloop : ∀ s, w (min s b, 0) = w (min s b, 1)}
    {h₀ : ∀ t : unitInterval, Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 b, z.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.toLoop t))}
    {h₁ : ∀ t : unitInterval, Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 b, z.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (y.toLoop t))} :
    ∃ w' : ContinuousMap.Homotopy y x, (∀ (s : unitInterval) (t : ℝ),
        w' (s, t) = R (AffineMap.lineMap (Φ (w (b, t))) (Φ (x t)) (smoothTransition s))) ∧
      mk w' = (ofAsymptotic hv hloop h₀ h₁).symm := by
  have hRΦ := hT.apply_apply
  have hst₀ (r : ℝ) := smoothTransition.nonneg r
  have hst₁ (r : ℝ) := smoothTransition.le_one r
  let w' : ContinuousMap.Homotopy y x :=
    { toFun q := R (AffineMap.lineMap (Φ (y q.2)) (Φ (x q.2)) (smoothTransition q.1))
      continuous_toFun := hT.continuousOn.comp_continuous
        (by have := hT.continuous; fun_prop) fun q ↦
          hT.lineMap_mem_addCircle le_rfl hy q.2 (hst₀ _) (hst₁ _)
      map_zero_left θ := by
        simp [smoothTransition.zero_of_nonpos le_rfl, hRΦ _ (hT.close_addCircle le_rfl hy θ).1]
      map_one_left θ := by
        simp [smoothTransition.one_of_one_le le_rfl, hRΦ _ (hT.mem_addCircle θ)] }
  -- The values of `w'`, by its definition.
  have hw'_apply (q : unitInterval × AddCircle (1 : ℝ)) :
      w' q = R (AffineMap.lineMap (Φ (y q.2)) (Φ (x q.2)) (smoothTransition q.1)) :=
    rfl
  refine ⟨w', fun s t ↦ by rw [hw'_apply, hy], ?_⟩
  -- The clamped cylinder stays in the tube.
  set A := ((asymptoticLoopHomotopy hv hloop h₀ h₁).toAddCircleHomotopy 1).cast
    x.toAddCircle_toLoop y.toAddCircle_toLoop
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
      exact ⟨hT.mem_addCircle _, hT.pos⟩
    by_cases hr₁ : r = 1
    · subst hr₁
      simp only [ContinuousMap.HomotopyWith.apply_one, Path.coe_toContinuousMap,
        ContinuousMap.toLoop_apply, mul_one]
      exact hT.close_addCircle le_rfl hy _
    have hr : (r : ℝ) ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne r.property.1 fun h ↦ hr₀ (Subtype.ext h.symm),
        lt_of_le_of_ne r.property.2 fun h ↦ hr₁ (Subtype.ext h)⟩
    rw [asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr]
    exact hT.close _ (min_le_right _ _) _
  -- The straight cylinder is homotopic to the reversed clamped cylinder relative to its ends.
  have hhom : w'.Homotopic A.symm := by
    refine ContinuousMap.Homotopy.Homotopic.of_continuous
      (fun q ↦ R (AffineMap.lineMap
        (AffineMap.lineMap (Φ (y q.2.2)) (Φ (x q.2.2)) (smoothTransition q.1))
        (Φ (A.symm (q.1, q.2.2))) (q.2.1 : ℝ)))
      (hT.continuousOn.comp_continuous (by have := hT.continuous; fun_prop) fun q ↦ ?_)
      (fun s θ ↦ ?_) (fun s θ ↦ ?_) (fun r θ ↦ ?_) (fun r θ ↦ ?_)
    · refine hT.mem_of_dist_lt_addCircle q.2.2 ((convex_ball (Φ (x q.2.2)) δ).lineMap_mem ?_ ?_
        q.2.1.property)
      · exact hT.dist_lineMap_lt_addCircle le_rfl hy _ (hst₀ _) (hst₁ _)
      · simpa using (hA (unitInterval.symm q.1, q.2.2)).2
    · simp [smoothTransition.zero_of_nonpos le_rfl, hRΦ _ (hT.close_addCircle le_rfl hy θ).1]
    · simp [smoothTransition.one_of_one_le le_rfl, hRΦ _ (hT.mem_addCircle θ)]
    · rw [hw'_apply]
      simp
    · simpa using hRΦ _ (hA (unitInterval.symm r, θ)).1
  rw [mk_eq_mk_of_homotopic hhom, mk_symm, ofAsymptotic_def]

end Tube

/-! ### The area of the end -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- **The area of the end of an asymptotic cylinder at `-∞` tends to `0`.** Let `w` be a smooth
cylinder into a σ-compact manifold whose loops converge in `C¹`, in local charts, to the smooth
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
  -- The straight cylinders from the loops of `w` to `x`, retracted by `R`.
  set S : ℝ → ℝ × ℝ → M := fun b z ↦
    R (AffineMap.lineMap (Φ (w (b, z.2))) (Φ (x z.2)) (smoothTransition z.1)) with hS_def
  -- Their integrals tend to `0`.
  have hlim : Tendsto (fun b ↦ rectangleIntegral σ.val.val (S b) (0, 0) (1, 1)) atBot (𝓝 0) := by
    rw [hS_def]
    refine tendsto_rectangleIntegral_comp_lineMap (φ := σ.val.val) (l := atBot)
      (σ.val.isSmoothForm.of_le (by simp)) (hΦ.of_le (by simp)) (hR.of_le (by simp)) hT.isOpen
      (γ := fun b t ↦ w (b, t)) (x := fun t : ℝ ↦ x t) (hx.of_le (by simp))
      (fun t ↦ hT.mem_of_dist_lt t _ (by rw [dist_self]; exact hT.pos)) ?_
      fun t _ ↦ (hvel t).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
    filter_upwards [eventually_le_atBot b₀] with b hb
    exact ⟨(hw.comp (contDiff_const.prodMk contDiff_id).contMDiff).of_le (by simp),
      fun z ↦ hT.lineMap_mem hb z.2 (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
  -- Below `b₀`, the area of the class is minus the integral over the straight cylinder.
  have harea (b : ℝ) (hb : b ≤ b₀) : area σ (ofAsymptotic (hv b) (hloop b) (h₀ b) (h₁ b)) =
      -rectangleIntegral σ.val.val (S b) (0, 0) (1, 1) := by
    have hTb := hb₀ b hb
    obtain ⟨w', hw', hmk⟩ := exists_mk_eq_symm_ofAsymptotic_min hTb (hy b)
      (hv := hv b) (hloop := hloop b) (h₀ := h₀ b) (h₁ := h₁ b)
    have hSc : IsSmoothCylinder I (fun t : ℝ ↦ y b t) (fun t : ℝ ↦ x t) (S b) := by
      refine IsSmoothCylinder.mk ?_ (fun t ↦ ?_) (fun t _ ↦ ?_) (fun s _ ↦ ?_)
      · exact hTb.contMDiff_comp_lineMap hΦ hR hw hx le_rfl
      · simp [S, smoothTransition.zero_of_nonpos le_rfl, hy,
          hT.apply_apply _ (hTb.close b le_rfl t).1]
      · simp [S, smoothTransition.one_of_one_le le_rfl, hT.apply_apply _ (hT.mem t)]
      · simp [S, ← hy, AddCircle.coe_period]
    rw [← neg_neg (area σ _), ← area_symm, area_eq σ hSc hw' hmk]
  rw [← neg_zero]
  exact hlim.neg.congr' (by
    filter_upwards [eventually_le_atBot b₀] with b hb
    exact (harea b hb).symm)

/-- **The area of the end of an asymptotic cylinder at `+∞` tends to `0`.** Let `w` be a smooth
cylinder into a σ-compact manifold whose loops converge in `C¹`, in local charts, to the smooth
loop `y` as `s → +∞`, and let `x b` be the loop `t ↦ w (b, t)` of `w` at the height `b`. For a
closed two-form `σ`, the area of the class `ofAsymptotic` from `x b` to `y` of the clamped cylinder
`(s, t) ↦ w (max s b, t)` tends to `0` as `b → +∞`. -/
theorem tendsto_area_ofAsymptotic_max_atTop (σ : closedForms I M 2) {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) {y : C(AddCircle (1 : ℝ), M)}
    (hy : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ y t) (hconv : TendstoLoopC1 I w (fun t ↦ y t) atTop)
    {x : ℝ → C(AddCircle (1 : ℝ), M)} (hx : ∀ b (t : ℝ), x b t = w (b, t))
    {hv : ∀ b, Continuous fun z : ℝ × ℝ ↦ w (max z.1 b, z.2)}
    {hloop : ∀ b s, w (max s b, 0) = w (max s b, 1)}
    {h₀ : ∀ b (t : unitInterval), Tendsto (fun z : ℝ × ℝ ↦ w (max z.1 b, z.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((x b).toLoop t))}
    {h₁ : ∀ b (t : unitInterval), Tendsto (fun z : ℝ × ℝ ↦ w (max z.1 b, z.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (y.toLoop t))} :
    Tendsto (fun b ↦ area σ (ofAsymptotic (hv b) (hloop b) (h₀ b) (h₁ b))) atTop (𝓝 0) := by
  -- The reflected cylinder, whose loops converge to `y` as `s → -∞`.
  have hw' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun z : ℝ × ℝ ↦ w (-z.1, z.2) :=
    hw.comp (contDiff_fst.neg.prodMk contDiff_snd).contMDiff
  -- Clamped below `b`, it is the cylinder clamped above `-b`, reflected.
  have hclamp (a b t : ℝ) : w (-min a b, t) = w (max (-a) (-b), t) := by
    rw [max_neg_neg]
  have hrefl (b : ℝ) {f : ℝ × ℝ → M} {l l' : Filter ℝ} {p : M} (t : ℝ)
      (hl : Tendsto Neg.neg l l')
      (h : Tendsto (fun z : ℝ × ℝ ↦ w (max z.1 b, z.2)) (l' ×ˢ 𝓝 t) (𝓝 p))
      (hf : ∀ z, f z = w (max (-z.1) b, z.2)) : Tendsto f (l ×ˢ 𝓝 t) (𝓝 p) :=
    (h.comp (hl.prodMap tendsto_id)).congr fun z ↦ (hf z).symm
  have key := tendsto_area_ofAsymptotic_min_atBot σ hw' hy
    (hconv.comp_neg_fst tendsto_neg_atBot_atTop) (y := fun b ↦ x (-b))
    (fun b t ↦ by rw [hx])
    (hv := fun b ↦ hw'.continuous.comp (by fun_prop))
    (hloop := fun b s ↦ by simpa only [hclamp] using hloop (-b) (-s))
    (h₀ := fun b t ↦ hrefl (-b) t tendsto_neg_atBot_atTop (h₁ (-b) t) fun _ ↦ hclamp _ _ _)
    (h₁ := fun b t ↦ hrefl (-b) t tendsto_neg_atTop_atBot (h₀ (-b) t) fun _ ↦ hclamp _ _ _)
  -- Reflected, the cylinder clamped above `-c` is the reflected cylinder clamped below `c`.
  set g : ℝ → ℝ := fun b ↦ area σ (ofAsymptotic (hv b) (hloop b) (h₀ b) (h₁ b))
  refine ((key.neg.comp tendsto_neg_atTop_atBot).congr fun b ↦ ?_).trans (by rw [neg_zero])
  rw [Function.comp_apply, ofAsymptotic_congr (w' := fun q : ℝ × ℝ ↦ w (-min q.1 (-b), q.2))
      (w := fun q : ℝ × ℝ ↦ w (max (-q.1) (-(-b)), q.2)) (fun _ ↦ hclamp _ _ _)
      (hw := hw.continuous.comp (by fun_prop)) (hloop := fun s ↦ hloop (-(-b)) (-s))
      (h₀ := fun t ↦ hrefl _ t tendsto_neg_atBot_atTop (h₁ _ t) fun _ ↦ rfl)
      (h₁ := fun t ↦ hrefl _ t tendsto_neg_atTop_atBot (h₀ _ t) fun _ ↦ rfl),
    ofAsymptotic_comp_neg (hv _) (hloop _) (h₀ _) (h₁ _), area_symm, neg_neg]
  exact congrArg g (neg_neg b)

end SymplecticGeometry.CylinderClass

end
