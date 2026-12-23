/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.SmoothSingular.CylinderClass
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Dist
public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderClassEndArea

/-!
# The area of the class of an asymptotic cylinder as a limit of integrals

Let `w : ℝ × ℝ → M` be a smooth cylinder of period one in `t` into a σ-compact manifold, whose
loops converge in `C¹`, in local charts, to smooth loops `x` as `s → -∞` and `y` as `s → +∞`
(`SymplecticGeometry.Floer.TendstoLoopC1`). For a closed two-form `σ`, the integrals
`∫_{[-T, T] × [0, 1]} w^* σ` tend to the area `SymplecticGeometry.CylinderClass.area` of the class
`SymplecticGeometry.CylinderClass.ofAsymptotic` of `w` as `T → ∞`
(`SymplecticGeometry.CylinderClass.tendsto_rectangleIntegral_ofAsymptotic`).

## Proof

For `T > 0`, cut the class at the heights `-T` and `T`
(`SymplecticGeometry.CylinderClass.ofAsymptotic_eq_trans`): it is the concatenation of the class
of the cylinder clamped below `-T`, of the cylinder clamped to `[-T, T]`, and of the cylinder
clamped above `T`, and its area is the sum of their areas
(`SymplecticGeometry.CylinderClass.area_trans`). The middle class is that of
`SymplecticGeometry.cylinderSegmentHomotopy`
(`SymplecticGeometry.CylinderClass.ofAsymptotic_clamp_eq_mk`),
represented by `w` composed with the affine map from `[0, 1]` onto `[-T, T]` in `s`; so its area is
the rectangle integral of `w` over `[-T, T] × [0, 1]`
(`SymplecticGeometry.CylinderClass.area_ofAsymptotic_clamp`, by Tau Ceti's
`TauCeti.rectangleIntegral_comp_prodMap_affine`). The areas of the two ends tend to `0`
(`SymplecticGeometry.CylinderClass.tendsto_area_ofAsymptotic_min_atBot` and
`SymplecticGeometry.CylinderClass.tendsto_area_ofAsymptotic_max_atTop`).

The loops at which the classes are cut are those that the cut gives, `cylinderLoopAt`, read on
cylinders that agree with `w` only after clamping. Since the loops at the ends of a class
`ofAsymptotic` are the limits of its cylinder, the area of that class depends only on the values
of the cylinder (`SymplecticGeometry.CylinderClass.area_ofAsymptotic_congr`), which moves between
these readings.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open Filter Set Topology TauCeti SymplecticGeometry.Floer
open scoped Manifold ContDiff

namespace SymplecticGeometry.CylinderClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] {w w' : ℝ × ℝ → M}

omit [SigmaCompactSpace M] in
/-- **The area of the class of an asymptotic cylinder depends only on the cylinder.** If two
cylinders `w` and `w'` have the same values, the classes `ofAsymptotic` of `w` from `x` to `y` and
of `w'` from `x'` to `y'` have the same area for every closed two-form `σ`: the loops at the ends
are the limits of the cylinder, so `x' = x` and `y' = y`. -/
theorem area_ofAsymptotic_congr (σ : closedForms I M 2) (h : ∀ q, w' q = w q)
    {x y x' y' : C(AddCircle (1 : ℝ), M)} {hw : Continuous w} {hloop : ∀ s, w (s, 0) = w (s, 1)}
    {h₀ : ∀ t : unitInterval, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
    {h₁ : ∀ t : unitInterval, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))} {hw' : Continuous w'}
    {hloop' : ∀ s, w' (s, 0) = w' (s, 1)}
    {h₀' : ∀ t : unitInterval, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x'.toLoop t))}
    {h₁' : ∀ t : unitInterval, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y'.toLoop t))} :
    area σ (ofAsymptotic hw' hloop' h₀' h₁') = area σ (ofAsymptotic hw hloop h₀ h₁) := by
  obtain rfl : w' = w := funext h
  -- Two loops that are limits of the same cylinder agree.
  have hlim {l : Filter ℝ} [l.NeBot] {z z' : C(AddCircle (1 : ℝ), M)}
      (hz : ∀ t : unitInterval, Tendsto w' (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (z.toLoop t)))
      (hz' : ∀ t : unitInterval, Tendsto w' (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (z'.toLoop t))) : z' = z := by
    ext θ
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
    have := tendsto_nhds_unique (hz' t) (hz t)
    simpa [AddCircle.ofUnitInterval_apply] using this
  obtain rfl := hlim h₀ h₀'
  obtain rfl := hlim h₁ h₁'
  rfl

variable {hw : Continuous w} {hloop : ∀ s, w (s, 0) = w (s, 1)}

/-- **The area of the class of a cylinder clamped to `[a, b]`.** Let `w` be a smooth cylinder of
period one in `t`, and `a < b`. For a closed two-form `σ`, the area of the class `ofAsymptotic` of
the cylinder `(s, t) ↦ w (max (min s b) a, t)`, from the loop of `w` at the height `a` to its loop
at the height `b`, is the rectangle integral `∫_{[a, b] × [0, 1]} w^* σ`. -/
theorem area_ofAsymptotic_clamp (σ : closedForms I M 2) (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w)
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) {a b : ℝ} (hab : a < b) {x y : C(AddCircle (1 : ℝ), M)}
    {hv : Continuous fun q : ℝ × ℝ ↦ w (max (min q.1 b) a, q.2)}
    {hloop' : ∀ s, w (max (min s b) a, 0) = w (max (min s b) a, 1)}
    {h₀ : ∀ t : unitInterval, Tendsto (fun q : ℝ × ℝ ↦ w (max (min q.1 b) a, q.2))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
    {h₁ : ∀ t : unitInterval, Tendsto (fun q : ℝ × ℝ ↦ w (max (min q.1 b) a, q.2))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))} :
    area σ (ofAsymptotic hv hloop' h₀ h₁) = rectangleIntegral σ.val.val w (a, 0) (b, 1) := by
  have hloop : ∀ s, w (s, 0) = w (s, 1) := fun s ↦ by simpa using (hper s 0).symm
  have hloopAt := cylinderLoopAt_apply_coe_of_periodic hws.continuous hloop hper
  -- `w` read on `[a, b]` through the affine map from `[0, 1]` is a smooth cylinder.
  set u : ℝ × ℝ → M := w ∘ Prod.map (fun s ↦ a + (b - a) * s) id with hu_def
  have hu : IsSmoothCylinder I (fun t : ℝ ↦ cylinderLoopAt hws.continuous hloop a t)
      (fun t : ℝ ↦ cylinderLoopAt hws.continuous hloop b t) u := by
    refine IsSmoothCylinder.mk (hws.comp (contMDiff_prodMap_affine a b)) (fun t ↦ ?_)
      (fun t _ ↦ ?_) (fun s _ ↦ ?_)
    · simp [u, hloopAt]
    · simp [u, hloopAt]
    · simpa [u] using hper _ 0
  -- Read the class between the loops of `w` at the heights `a` and `b`.
  rw [area_ofAsymptotic_congr σ (fun _ ↦ rfl) (hw := hv) (hloop := hloop')
      (h₀ := tendsto_toLoop_cylinderLoopAt hws.continuous hloop (g := fun s ↦ max (min s b) a)
        ((eventually_le_atBot a).mono fun _ hs ↦ by
          rw [min_eq_left (hs.trans hab.le), max_eq_right hs]))
      (h₁ := tendsto_toLoop_cylinderLoopAt hws.continuous hloop (g := fun s ↦ max (min s b) a)
        ((eventually_ge_atTop b).mono fun _ hs ↦ by rw [min_eq_right hs, max_eq_left hab.le])),
    ofAsymptotic_clamp_eq_mk hws.continuous hloop hab,
    area_eq σ hu (fun s t ↦ ?_) rfl, hu_def,
    rectangleIntegral_comp_prodMap_affine (σ.val.isSmoothForm.of_le (by simp))
      (hws.of_le (by simp))]
  rw [cylinderSegmentHomotopy_apply_coe_of_periodic hws.continuous hloop hper]
  simp only [u, Function.comp_apply, Prod.map_apply, id, mul_comm]

/-- **The area of the class of an asymptotic cylinder as a limit of integrals.** Let `w` be a
smooth cylinder of period one in `t` into a σ-compact manifold, whose loops converge in `C¹`, in
local charts, to the smooth loop `x` as `s → -∞` and to the smooth loop `y` as `s → +∞`. For a
closed two-form `σ`, the rectangle integrals `∫_{[-T, T] × [0, 1]} w^* σ` tend, as `T → ∞`, to
the area of the class `ofAsymptotic` of `w` from `x` to `y`. -/
theorem tendsto_rectangleIntegral_ofAsymptotic [I.Boundaryless] (σ : closedForms I M 2)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hper : ∀ s t, w (s, t + 1) = w (s, t))
    {x y : C(AddCircle (1 : ℝ), M)} (hx : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ x t)
    (hy : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ y t) (hconv₀ : TendstoLoopC1 I w (fun t ↦ x t) atBot)
    (hconv₁ : TendstoLoopC1 I w (fun t ↦ y t) atTop)
    {h₀ : ∀ t : unitInterval, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
    {h₁ : ∀ t : unitInterval, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))} :
    Tendsto (fun T ↦ rectangleIntegral σ.val.val w (-T, 0) (T, 1)) atTop
      (𝓝 (area σ (ofAsymptotic hw hloop h₀ h₁))) := by
  have hloopAt := cylinderLoopAt_apply_coe_of_periodic hw hloop hper
  -- The loops of `w` at every height are smooth.
  have hsmooth (b : ℝ) : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ ↦ cylinderLoopAt hw hloop b t := by
    rw [show (fun t : ℝ ↦ cylinderLoopAt hw hloop b t) = fun t ↦ w (b, t) from
      funext (hloopAt b)]
    exact hws.comp (contDiff_const.prodMk contDiff_id).contMDiff
  -- The areas of the two ends tend to `0`.
  have hend₀ := tendsto_area_ofAsymptotic_min_atBot σ hws hx hconv₀ (fun b t ↦ hloopAt b t)
    (hv := fun b ↦ by fun_prop) (hloop := fun b s ↦ hloop (min s b))
    (h₀ := fun b t ↦ (h₀ t).comp ((tendsto_id.congr'
      ((eventually_le_atBot b).mono fun _ h ↦ (min_eq_left h).symm)).prodMap tendsto_id))
    (h₁ := fun b ↦ tendsto_toLoop_cylinderLoopAt hw hloop
      ((eventually_ge_atTop b).mono fun _ ↦ min_eq_right))
  have hend₁ := tendsto_area_ofAsymptotic_max_atTop σ hws hy hconv₁ (fun b t ↦ hloopAt b t)
    (hv := fun b ↦ by fun_prop) (hloop := fun b s ↦ hloop (max s b))
    (h₀ := fun b ↦ tendsto_toLoop_cylinderLoopAt hw hloop
      ((eventually_le_atBot b).mono fun _ ↦ max_eq_right))
    (h₁ := fun b t ↦ (h₁ t).comp ((tendsto_id.congr'
      ((eventually_ge_atTop b).mono fun _ h ↦ (max_eq_left h).symm)).prodMap tendsto_id))
  have h := (tendsto_const_nhds (x := area σ (ofAsymptotic hw hloop h₀ h₁))).sub
    ((hend₀.comp tendsto_neg_atTop_atBot).add hend₁)
  rw [add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hTT : -T < T := by linarith
  simp only [Function.comp_apply]
  rw [sub_eq_iff_eq_add']
  -- Cut the class at `-T`, then the upper part at `T`.
  conv_lhs => rw [ofAsymptotic_eq_trans hw hloop h₀ h₁ (-T)]
  rw [area_trans σ hx (hsmooth _) hy,
    ofAsymptotic_eq_trans (w := fun q : ℝ × ℝ ↦ w (max q.1 (-T), q.2)) _ _ _ _ T,
    area_trans σ (hsmooth _) ?_ hy]
  · dsimp only
    rw [area_ofAsymptotic_clamp σ hws hper hTT,
      area_ofAsymptotic_congr σ (w' := fun q : ℝ × ℝ ↦ w (max (max q.1 T) (-T), q.2))
        (w := fun q : ℝ × ℝ ↦ w (max q.1 T, q.2)) (x := cylinderLoopAt hw hloop T) (y := y)
        (fun q ↦ by rw [max_eq_left (hTT.le.trans (le_max_right _ _))])
        (hw := by fun_prop) (hloop := fun s ↦ hloop (max s T))
        (h₀ := tendsto_toLoop_cylinderLoopAt hw hloop
          ((eventually_le_atBot T).mono fun _ ↦ max_eq_right))
        (h₁ := fun t ↦ (h₁ t).comp ((tendsto_id.congr'
          ((eventually_ge_atTop T).mono fun _ h ↦ (max_eq_left h).symm)).prodMap tendsto_id))]
    ring
  · -- The loop of the upper part at the height `T` is the loop of `w` there.
    convert hsmooth T using 3
    exact cylinderLoopAt_congr _ _ _ _ fun t ↦ by rw [max_eq_left hTT.le]

end SymplecticGeometry.CylinderClass

end
