/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass
public import SymplecticGeometry.Topology.Homotopy.AddCircle
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
import TauCeti.Topology.Homotopy.Homotopic.Homotopy

/-!
# The class of cylinders of a cylinder with asymptotic loops

Tau Ceti reads a cylinder `w : ℝ × ℝ → X` whose loops `t ↦ w (s, t)` converge to loops `γ₀` and
`γ₁` as `s → ∓∞` as a free homotopy of loops on the unit interval,
`TauCeti.asymptoticLoopHomotopy`, a `ContinuousMap.HomotopyWith` through maps `g : C(I, X)` with
`g 0 = g 1`. This file reads that free homotopy as a cylinder between maps from the circle
`AddCircle 1`, and so as a class in `SymplecticGeometry.CylinderClass`.

* `ContinuousMap.HomotopyWith.toAddCircleHomotopy p F`: a free homotopy `F` of loops on `I`, from
  `γ₀ : Path a a` to `γ₁ : Path b b`, read as a homotopy from `γ₀.toAddCircle p` to
  `γ₁.toAddCircle p`; at the time `s` and the point `t * p` of the circle it is `F (s, t)`
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul`). It descends along the quotient
  map `AddCircle.isQuotientMap_prodMap_ofUnitInterval_id`, as
  `ContinuousMap.Homotopy.exists_apply_ofUnitInterval_eq` does for a homotopy from a map to
  itself. The constant free homotopy gives the constant homotopy
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_refl`), and the reversed one the reversed one
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_symm`).
* `SymplecticGeometry.CylinderClass.ofAsymptotic`: for loops `x y : C(AddCircle 1, X)` and a
  cylinder `w` whose loops converge, jointly with the angle, to the loop `x.toLoop` as `s → -∞`
  and to `y.toLoop` as `s → +∞` (the hypotheses of `TauCeti.asymptoticLoopHomotopy`), the class
  of the cylinder `toAddCircleHomotopy 1` of the free homotopy it traces, moved from
  `x.toLoop.toAddCircle 1` to `x` and from `y.toLoop.toAddCircle 1` to `y` by
  `ContinuousMap.toAddCircle_toLoop`. A stationary cylinder gives `CylinderClass.refl x`
  (`SymplecticGeometry.CylinderClass.ofAsymptotic_of_forall_eq`), by Tau Ceti's
  `TauCeti.asymptoticLoopHomotopy_eq_refl`, and translating a cylinder in `s` does not change its
  class (`SymplecticGeometry.CylinderClass.ofAsymptotic_comp_add`): the two free homotopies
  differ by the reparametrization `r ↦ r eᵃ / (1 - r + r eᵃ)` of the time, which shifts the
  logit coordinate `log (r / (1 - r))` by `a`, so the two cylinders are homotopic relative to
  their ends by Tau Ceti's `ContinuousMap.Homotopy.Homotopic.of_reparam`, and
  `SymplecticGeometry.CylinderClass.mk_eq_mk_of_homotopic` applies.

## Main definitions

* `ContinuousMap.HomotopyWith.toAddCircleHomotopy`: a free homotopy of loops as a homotopy of
  circle maps.
* `SymplecticGeometry.CylinderClass.ofAsymptotic`: the class of cylinders of a cylinder with
  asymptotic loops.

## Main results

* `SymplecticGeometry.CylinderClass.ofAsymptotic_of_forall_eq`: a stationary cylinder has the
  class of the constant cylinder.
* `SymplecticGeometry.CylinderClass.ofAsymptotic_comp_add`: the class does not change under a
  translation of the cylinder.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.1
* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

noncomputable section

open Filter Topology
open scoped unitInterval

namespace ContinuousMap.HomotopyWith

variable {p : ℝ} [Fact (0 < p)] {X : Type*} [TopologicalSpace X] {a b : X}
  {γ₀ : Path a a} {γ₁ : Path b b}

/-- A free homotopy of loops takes the same value at the two ends of each loop, so it factors
through the quotient map `ofUnitInterval p × id` once its coordinates are exchanged. -/
private theorem factorsThrough_ofUnitInterval
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) :
    Function.FactorsThrough (F.toContinuousMap.comp ContinuousMap.prodSwap)
      ((AddCircle.ofUnitInterval p).prodMap (ContinuousMap.id I)) := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ h
  simp only [ContinuousMap.prodMap_apply, Prod.map, Prod.mk.injEq, ContinuousMap.id_apply] at h
  obtain ⟨h1, rfl⟩ := h
  have hF : F (s, 0) = F (s, 1) := F.prop s
  rcases AddCircle.ofUnitInterval_eq_ofUnitInterval_iff.1 h1 with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simpa using hF
  · simpa using hF.symm

variable (p) in
/-- The map `(s, t * p) ↦ F (s, t)` out of `I × AddCircle p`, before its ends are checked. -/
private def toAddCircleMap
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) :
    C(I × AddCircle p, X) :=
  ((AddCircle.isQuotientMap_prodMap_ofUnitInterval_id p I).lift _
    (factorsThrough_ofUnitInterval F)).comp ContinuousMap.prodSwap

private theorem toAddCircleMap_apply_mul
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) (s t : I) :
    toAddCircleMap p F (s, ((t * p : ℝ) : AddCircle p)) = F (s, t) := by
  have h := DFunLike.congr_fun ((AddCircle.isQuotientMap_prodMap_ofUnitInterval_id p I).lift_comp
    _ (factorsThrough_ofUnitInterval F)) (t, s)
  rw [toAddCircleMap, ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply,
    ← AddCircle.ofUnitInterval_apply]
  exact h

variable (p) in
/-- **A free homotopy of loops as a homotopy of circle maps.** A homotopy `F` from the loop
`γ₀ : Path a a` to the loop `γ₁ : Path b b` through maps `g : C(I, X)` with `g 0 = g 1`, read as
a homotopy from `γ₀.toAddCircle p` to `γ₁.toAddCircle p`: at the time `s` it sends the point
`t * p` of the circle to `F (s, t)`. -/
def toAddCircleHomotopy
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) :
    Homotopy (γ₀.toAddCircle p) (γ₁.toAddCircle p) where
  toContinuousMap := toAddCircleMap p F
  map_zero_left θ := by
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
    rw [AddCircle.ofUnitInterval_apply]
    exact (toAddCircleMap_apply_mul (p := p) F 0 t).trans
      ((F.apply_zero t).trans (γ₀.toAddCircle_apply_mul (p := p) t).symm)
  map_one_left θ := by
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
    rw [AddCircle.ofUnitInterval_apply]
    exact (toAddCircleMap_apply_mul (p := p) F 1 t).trans
      ((F.apply_one t).trans (γ₁.toAddCircle_apply_mul (p := p) t).symm)

/-- At the time `s`, the homotopy `F.toAddCircleHomotopy p` sends the point `t * p` of the circle
to `F (s, t)`. -/
@[simp]
theorem toAddCircleHomotopy_apply_mul
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) (s t : I) :
    F.toAddCircleHomotopy p (s, ((t * p : ℝ) : AddCircle p)) = F (s, t) :=
  toAddCircleMap_apply_mul F s t

/-- The constant free homotopy of a loop gives the constant homotopy of its circle map. -/
@[simp]
theorem toAddCircleHomotopy_refl (γ : Path a a) (h : γ.toContinuousMap 0 = γ.toContinuousMap 1) :
    (HomotopyWith.refl (P := fun g : C(I, X) ↦ g 0 = g 1) γ.toContinuousMap h).toAddCircleHomotopy
      p = Homotopy.refl (γ.toAddCircle p) := by
  ext ⟨s, θ⟩
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  simp

/-- The reversed free homotopy gives the reversed homotopy of circle maps. -/
@[simp]
theorem toAddCircleHomotopy_symm
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) :
    F.symm.toAddCircleHomotopy p = (F.toAddCircleHomotopy p).symm := by
  ext ⟨s, θ⟩
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  simp

end ContinuousMap.HomotopyWith

namespace SymplecticGeometry.CylinderClass

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)} {w : ℝ × ℝ → X}
  (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
  (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
  (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t)))

/-- **The class of cylinders of a cylinder with asymptotic loops.** Let `w : ℝ × ℝ → X` be a
continuous cylinder, `w (s, 0) = w (s, 1)`, whose loops `t ↦ w (s, t)` converge, jointly with
`t`, to the loop of `x` as `s → -∞` and to the loop of `y` as `s → +∞`. Its class from `x` to `y`
is the class of the free homotopy of loops that it traces, `TauCeti.asymptoticLoopHomotopy`, read
as a homotopy of maps from the circle `AddCircle 1`. -/
def ofAsymptotic : CylinderClass x y :=
  mk (((TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁).toAddCircleHomotopy 1).cast
    x.toAddCircle_toLoop y.toAddCircle_toLoop)

theorem ofAsymptotic_def :
    ofAsymptotic hw hloop h₀ h₁ =
      mk (((TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁).toAddCircleHomotopy 1).cast
        x.toAddCircle_toLoop y.toAddCircle_toLoop) :=
  (rfl)

/-- **A stationary cylinder has the class of the constant cylinder**: if `w (s, t) = x.toLoop t`
for all `s` and all `t ∈ [0, 1]`, the class of `w` from `x` to itself is `CylinderClass.refl x`. -/
theorem ofAsymptotic_of_forall_eq
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
    (hx : ∀ s (t : I), w (s, t) = x.toLoop t) :
    ofAsymptotic hw hloop h₀ h₁ = refl x := by
  rw [ofAsymptotic_def, TauCeti.asymptoticLoopHomotopy_eq_refl hw hloop h₀ h₁ hx,
    ContinuousMap.HomotopyWith.toAddCircleHomotopy_refl, ← mk_refl]
  congr 1
  ext q
  rw [ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.refl_apply,
    ContinuousMap.Homotopy.refl_apply, x.toAddCircle_toLoop]

/-- The denominator `1 - r + r eᵃ` of `shiftTime` is positive on `[0, 1]`: it lies between `1`
and `eᵃ`. -/
private theorem shiftTime_denom_pos (a : ℝ) (r : I) : 0 < 1 - (r : ℝ) + r * Real.exp a := by
  have he := Real.exp_pos a
  rcases eq_or_lt_of_le r.property.2 with h | h
  · rw [h]
    linarith
  · nlinarith [r.property.1]

/-- The time `r eᵃ / (1 - r + r eᵃ)` of the unit interval, whose logit coordinate
`log (r / (1 - r))` is that of `r` plus `a`. -/
private def shiftTime (a : ℝ) (r : I) : I :=
  ⟨r * Real.exp a / (1 - r + r * Real.exp a), by
    have hd := shiftTime_denom_pos a r
    exact ⟨div_nonneg (mul_nonneg r.property.1 (Real.exp_pos a).le) hd.le,
      (div_le_one hd).2 (by linarith [r.property.2])⟩⟩

private theorem coe_shiftTime (a : ℝ) (r : I) :
    (shiftTime a r : ℝ) = r * Real.exp a / (1 - r + r * Real.exp a) :=
  (rfl)

private theorem continuous_shiftTime (a : ℝ) : Continuous (shiftTime a) :=
  Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun r ↦
    (shiftTime_denom_pos a r).ne') _

/-- The time `shiftTime a r`, for `r ∈ (0, 1)`, lies in `(0, 1)`, and its logit coordinate is
that of `r` plus `a`. -/
private theorem shiftTime_mem_Ioo_and_log {a : ℝ} {r : I} (hr : (r : ℝ) ∈ Set.Ioo 0 1) :
    (shiftTime a r : ℝ) ∈ Set.Ioo 0 1 ∧
      Real.log (shiftTime a r / (1 - shiftTime a r)) = Real.log (r / (1 - r)) + a := by
  obtain ⟨h1, h2⟩ := hr
  have he := Real.exp_pos a
  have hd := shiftTime_denom_pos a r
  have h4 : 1 - (shiftTime a r : ℝ) = (1 - r) / (1 - r + r * Real.exp a) := by
    rw [coe_shiftTime, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have hq : (shiftTime a r : ℝ) / (1 - shiftTime a r) = r / (1 - r) * Real.exp a := by
    rw [h4, coe_shiftTime, div_div_div_cancel_right₀ hd.ne']
    ring
  refine ⟨⟨by rw [coe_shiftTime]; positivity, by rw [coe_shiftTime, div_lt_one hd]; nlinarith⟩, ?_⟩
  rw [hq, Real.log_mul (div_pos h1 (by linarith)).ne' he.ne', Real.log_exp]

/-- **Translating a cylinder does not change its class.** The cylinder `(s, t) ↦ w (s + a, t)`
has the same class as `w`. -/
theorem ofAsymptotic_comp_add (a : ℝ) {hw' : Continuous fun q : ℝ × ℝ ↦ w (q.1 + a, q.2)}
    {hloop' : ∀ s, w (s + a, 0) = w (s + a, 1)}
    {h₀' : ∀ t : I, Tendsto (fun q : ℝ × ℝ ↦ w (q.1 + a, q.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.toLoop t))}
    {h₁' : ∀ t : I, Tendsto (fun q : ℝ × ℝ ↦ w (q.1 + a, q.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (y.toLoop t))} :
    ofAsymptotic hw' hloop' h₀' h₁' = ofAsymptotic hw hloop h₀ h₁ := by
  have hρ₀ : shiftTime a 0 = 0 := Subtype.ext (by simp [coe_shiftTime])
  have hρ₁ : shiftTime a 1 = 1 := Subtype.ext (by simp [coe_shiftTime])
  set F := TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁
  have hF : F.reparamTime (shiftTime a) (continuous_shiftTime a) hρ₀ hρ₁ =
      TauCeti.asymptoticLoopHomotopy hw' hloop' h₀' h₁' :=
    TauCeti.eq_asymptoticLoopHomotopy hw' hloop' h₀' h₁' fun r t hr ↦ by
      obtain ⟨hmem, hlog⟩ := shiftTime_mem_Ioo_and_log (a := a) hr
      rw [ContinuousMap.HomotopyWith.reparamTime_apply,
        TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo hw hloop h₀ h₁ hmem, hlog]
  rw [ofAsymptotic_def, ofAsymptotic_def, ← hF]
  refine (mk_eq_mk_of_homotopic ?_).symm
  exact ContinuousMap.Homotopy.Homotopic.of_reparam (shiftTime a) (continuous_shiftTime a) hρ₀ hρ₁
    fun s θ ↦ by
      obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
      rw [ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.cast_apply,
        AddCircle.ofUnitInterval_apply, ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul,
        ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul,
        ContinuousMap.HomotopyWith.reparamTime_apply]

end SymplecticGeometry.CylinderClass
