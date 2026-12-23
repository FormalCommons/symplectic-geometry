/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.Topology.Homotopy.AddCircle
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
import SymplecticGeometry.Topology.Homotopy.CylinderLoopHomotopy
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
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul`). It is the descent
  `ContinuousMap.liftAddCircle` of `F` with its coordinates exchanged, whose ends agree since each
  map that `F` passes through is a loop. The constant free homotopy gives the constant homotopy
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
  class (`SymplecticGeometry.CylinderClass.ofAsymptotic_comp_add`). For the latter, Tau Ceti's
  `TauCeti.exists_cylinderLoopHomotopy_comp_add_eq_reparamTime` says that translating a cylinder
  reparametrizes the time of `TauCeti.cylinderLoopHomotopy`, which is the reverse of
  `TauCeti.asymptoticLoopHomotopy` by the library's
  `TauCeti.cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy`, whose hypotheses
  `TauCeti.tendsto_cylinderLoops_of_forall_tendsto` gives. So the two cylinders
  are homotopic relative to their ends by Tau Ceti's
  `ContinuousMap.Homotopy.Homotopic.of_reparam`, and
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
* `SymplecticGeometry.CylinderClass.ofAsymptotic_comp_neg`: reflecting the cylinder in `s` reverses
  its class, since the reflected cylinder traces the reversed free homotopy
  (`TauCeti.eq_asymptoticLoopHomotopy`).
* `SymplecticGeometry.CylinderClass.ofAsymptotic_congr`: the class depends only on the values of
  the cylinder.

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

variable (p) in
/-- **A free homotopy of loops as a homotopy of circle maps.** A homotopy `F` from the loop
`γ₀ : Path a a` to the loop `γ₁ : Path b b` through maps `g : C(I, X)` with `g 0 = g 1`, read as
a homotopy from `γ₀.toAddCircle p` to `γ₁.toAddCircle p`: at the time `s` it sends the point
`t * p` of the circle to `F (s, t)`. -/
def toAddCircleHomotopy
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) :
    Homotopy (γ₀.toAddCircle p) (γ₁.toAddCircle p) where
  toContinuousMap :=
    ((F.toContinuousMap.comp prodSwap).liftAddCircle p fun s ↦ by simpa using F.prop s).comp
      prodSwap
  map_zero_left θ := by
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
    simp
  map_one_left θ := by
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
    simp

/-- At the time `s`, the homotopy `F.toAddCircleHomotopy p` sends the point `t * p` of the circle
to `F (s, t)`. -/
@[simp]
theorem toAddCircleHomotopy_apply_mul
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) (s t : I) :
    F.toAddCircleHomotopy p (s, ((t * p : ℝ) : AddCircle p)) = F (s, t) := by
  rw [← Homotopy.coe_toContinuousMap, toAddCircleHomotopy]
  simp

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

/-- **The class depends only on the cylinder**: two cylinders with the same values have the same
class. -/
theorem ofAsymptotic_congr {w' : ℝ × ℝ → X} (h : ∀ q, w' q = w q) {hw' : Continuous w'}
    {hloop' : ∀ s, w' (s, 0) = w' (s, 1)}
    {h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
    {h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))} :
    ofAsymptotic hw' hloop' h₀' h₁' = ofAsymptotic hw hloop h₀ h₁ := by
  obtain rfl : w' = w := funext h
  rfl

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

/-- **Reflecting a cylinder reverses its class.** The cylinder `(s, t) ↦ w (-s, t)`, whose loops
converge to the loop of `y` as `s → -∞` and to that of `x` as `s → +∞`, has the reverse of the
class of `w`. -/
theorem ofAsymptotic_comp_neg {hw' : Continuous fun q : ℝ × ℝ ↦ w (-q.1, q.2)}
    {hloop' : ∀ s, w (-s, 0) = w (-s, 1)}
    {h₀' : ∀ t : I, Tendsto (fun q : ℝ × ℝ ↦ w (-q.1, q.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (y.toLoop t))}
    {h₁' : ∀ t : I, Tendsto (fun q : ℝ × ℝ ↦ w (-q.1, q.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.toLoop t))} :
    ofAsymptotic hw' hloop' h₀' h₁' = (ofAsymptotic hw hloop h₀ h₁).symm := by
  -- The reflected cylinder traces the reversed free homotopy, since `log` of `(1 - r) / r` is
  -- minus `log` of `r / (1 - r)`.
  have hG : (TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁).symm =
      TauCeti.asymptoticLoopHomotopy hw' hloop' h₀' h₁' := by
    refine TauCeti.eq_asymptoticLoopHomotopy hw' hloop' h₀' h₁' fun r t hr ↦ ?_
    have hr' : ((σ r : I) : ℝ) ∈ Set.Ioo 0 1 := by
      rw [unitInterval.coe_symm_eq]
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [ContinuousMap.HomotopyWith.symm_apply,
      TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo hw hloop h₀ h₁ hr', unitInterval.coe_symm_eq,
      sub_sub_cancel, ← Real.log_inv, inv_div]
  rw [ofAsymptotic_def, ofAsymptotic_def, ← hG,
    ContinuousMap.HomotopyWith.toAddCircleHomotopy_symm, ← mk_symm]
  refine congrArg mk (ContinuousMap.Homotopy.ext fun q ↦ ?_)
  simp only [ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.symm_apply]

/-- **Translating a cylinder does not change its class.** The cylinder `(s, t) ↦ w (s + a, t)`
has the same class as `w`. -/
theorem ofAsymptotic_comp_add (a : ℝ) {hw' : Continuous fun q : ℝ × ℝ ↦ w (q.1 + a, q.2)}
    {hloop' : ∀ s, w (s + a, 0) = w (s + a, 1)}
    {h₀' : ∀ t : I, Tendsto (fun q : ℝ × ℝ ↦ w (q.1 + a, q.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (x.toLoop t))}
    {h₁' : ∀ t : I, Tendsto (fun q : ℝ × ℝ ↦ w (q.1 + a, q.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (y.toLoop t))} :
    ofAsymptotic hw' hloop' h₀' h₁' = ofAsymptotic hw hloop h₀ h₁ := by
  -- Translating `w` reparametrizes the time of the reversed free homotopy by some `r`.
  obtain ⟨r, hr, hr₀, hr₁, h⟩ := TauCeti.exists_cylinderLoopHomotopy_comp_add_eq_reparamTime hw
    hloop (TauCeti.tendsto_cylinderLoops_of_forall_tendsto hw h₀)
    (TauCeti.tendsto_cylinderLoops_of_forall_tendsto hw h₁) a
  rw [TauCeti.cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy _ _ _ _ h₀' h₁',
    TauCeti.cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy _ _ _ _ h₀ h₁] at h
  rw [ofAsymptotic_def, ofAsymptotic_def]
  refine (mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.of_reparam
    (fun s ↦ σ (r (σ s))) (by fun_prop) (by simp [hr₁]) (by simp [hr₀]) fun s θ ↦ ?_)).symm
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  have hst := DFunLike.congr_fun h (σ s, t)
  simp only [ContinuousMap.HomotopyWith.symm_apply, ContinuousMap.HomotopyWith.reparamTime_apply,
    unitInterval.symm_symm] at hst
  rw [ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.cast_apply,
    AddCircle.ofUnitInterval_apply, ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul,
    ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul, hst]

end SymplecticGeometry.CylinderClass
