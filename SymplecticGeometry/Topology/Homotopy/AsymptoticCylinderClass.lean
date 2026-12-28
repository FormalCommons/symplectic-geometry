/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Chain
public import SymplecticGeometry.Order.Filter.AtTopBot.Prod
public import SymplecticGeometry.Topology.Homotopy.AddCircle
public import SymplecticGeometry.Topology.Homotopy.AsymptoticLoopMap
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
public import TauCeti.Topology.Homotopy.CylinderLoops
import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.EndArea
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
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul`), and for `p = 1` it is `g (s, t)`
  at every `t : ℝ` when `F` agrees on the unit square with a map `g` of period one in `t`
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_one_apply_coe_of_periodic`). It is the descent
  `ContinuousMap.liftAddCircle` of `F` with its coordinates exchanged, whose ends agree since each
  map that `F` passes through is a loop. The constant free homotopy gives the constant homotopy
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_refl`), the reversed one the reversed one
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_symm`), and a concatenation the concatenation
  (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_trans`), also with its ends replaced by equal
  maps (`ContinuousMap.HomotopyWith.toAddCircleHomotopy_trans_cast`). Conversely,
  `ContinuousMap.Homotopy.toLoopHomotopy` reads a homotopy of circle maps as a free homotopy of
  loops between any two loops whose circle maps are its ends; the two constructions are inverse
  (`ContinuousMap.Homotopy.toAddCircleHomotopy_toLoopHomotopy`,
  `ContinuousMap.Homotopy.toLoopHomotopy_toAddCircleHomotopy`).
* `SymplecticGeometry.CylinderClass.asymptoticHomotopy`: for loops `x y : C(AddCircle 1, X)` and
  a cylinder `w` whose loops converge, jointly with the angle, to the loop `x.toLoop` as `s → -∞`
  and to `y.toLoop` as `s → +∞` (the hypotheses of `TauCeti.asymptoticLoopHomotopy`), the
  cylinder `toAddCircleHomotopy 1` of the free homotopy it traces, moved from
  `x.toLoop.toAddCircle 1` to `x` and from `y.toLoop.toAddCircle 1` to `y` by
  `ContinuousMap.toAddCircle_toLoop`. At the time `r` and the point `t ∈ [0, 1]` of the circle it
  is the map of the square `SymplecticGeometry.asymptoticLoopMap w x.toLoop y.toLoop`
  (`SymplecticGeometry.CylinderClass.asymptoticHomotopy_apply_coe`).
* `SymplecticGeometry.CylinderClass.ofAsymptotic`: the class of that homotopy. A stationary
  cylinder gives `CylinderClass.refl x`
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
* `SymplecticGeometry.cylinderLoopAt hw hloop b`: the loop `t ↦ w (b, t)` of a cylinder at the
  height `b`, as a map from `AddCircle 1` (`SymplecticGeometry.toLoop_cylinderLoopAt_apply`), and
  `SymplecticGeometry.cylinderSegmentHomotopy hw hloop a b`: the homotopy from the loop at the
  height `a` to the loop at the height `b` that runs through the loop at the height
  `a + r (b - a)` at the time `r` (`SymplecticGeometry.cylinderSegmentHomotopy_curry`). For a
  cylinder of period one in `t`, its value at the point `t : ℝ` of the circle is
  `w (a + r (b - a), t)` (`SymplecticGeometry.cylinderSegmentHomotopy_apply_coe_of_periodic`), the
  form that `SymplecticGeometry.CylinderClass.area_eq` asks for, and that of
  `cylinderLoopAt hw hloop b` is `w (b, t)`
  (`SymplecticGeometry.cylinderLoopAt_apply_coe_of_periodic`).
* Cutting the class at finite heights. The class of `w` is the concatenation of the classes of its
  halves `(s, t) ↦ w (min s b, t)` and `(s, t) ↦ w (max s b, t)`
  (`SymplecticGeometry.CylinderClass.ofAsymptotic_eq_trans`): Tau Ceti's
  `TauCeti.exists_trans_eq_reparamTime_of_cut` says that the concatenation of their free homotopies
  is the free homotopy of `w` with its time reparametrized, and `of_reparam` applies as above. The
  class of the cylinder `(s, t) ↦ w (max (min s b) a, t)` clamped to the heights `[a, b]`, for
  `a < b`, is the class of `cylinderSegmentHomotopy hw hloop a b`
  (`SymplecticGeometry.CylinderClass.ofAsymptotic_clamp_eq_mk`): its free homotopy runs through
  the loop at the height `max (min (log (r / (1 - r))) b) a` at the time `r`, which is that of
  `cylinderSegmentHomotopy` at the time `ρ r` for a continuous self-map `ρ` of `[0, 1]` fixing
  `0` and `1`: Tau Ceti's `TauCeti.Floer.logitClamp`, which clamps `r` to
  `[sigmoid a, sigmoid b]`, takes the logit and moves `[a, b]` affinely onto `[0, 1]`
  (`TauCeti.Floer.add_mul_logitClamp`).
* Cutting the class at finitely many heights. Heights `b 0 ≤ ⋯ ≤ b (K - 1)` cut the line into
  `K + 1` pieces, and `SymplecticGeometry.cutHeight b i` clamps `s` to the `i`-th of them. The
  class of `w` is the concatenation `CylinderClass.chain` of the classes of the pieces
  `(s, t) ↦ w (cutHeight b i s, t)`, along the loops `SymplecticGeometry.cutLoops`: `x`, the
  loops of `w` at the heights, and `y`
  (`SymplecticGeometry.CylinderClass.ofAsymptotic_eq_cast_chain`).
  The proof is an induction on `K` that cuts off the last piece by `ofAsymptotic_eq_trans`.
* The statements of these theorems build the hypotheses on the translated and clamped cylinders
  from those on `w`, so that a caller gives only the latter. Near an end where a clamped cylinder
  agrees with `w` its limit is that of `w` (`Filter.Tendsto.comp_min_fst_atBot` and
  `Filter.Tendsto.comp_max_fst_atTop`), and near an end where it is constant
  in `s` it is a loop of `w` (`SymplecticGeometry.tendsto_toLoop_cylinderLoopAt`, and for the
  clamped cylinders `SymplecticGeometry.tendsto_toLoop_cylinderLoopAt_min_atTop`,
  `SymplecticGeometry.tendsto_toLoop_cylinderLoopAt_max_atBot`,
  `SymplecticGeometry.tendsto_toLoop_cylinderLoopAt_clamp_atBot` and
  `SymplecticGeometry.tendsto_toLoop_cylinderLoopAt_clamp_atTop`).
  In a Hausdorff space these limit loops are unique
  (`SymplecticGeometry.eq_of_tendsto_toLoop`).

## Main definitions

* `ContinuousMap.HomotopyWith.toAddCircleHomotopy`: a free homotopy of loops as a homotopy of
  circle maps.
* `ContinuousMap.Homotopy.toLoopHomotopy`: a homotopy of circle maps as a free homotopy of
  loops.
* `SymplecticGeometry.CylinderClass.asymptoticHomotopy`: the homotopy of circle maps traced by a
  cylinder with asymptotic loops.
* `SymplecticGeometry.CylinderClass.ofAsymptotic`: the class of cylinders of a cylinder with
  asymptotic loops.
* `SymplecticGeometry.cylinderLoopAt`: the loop of a cylinder at a height.
* `SymplecticGeometry.cylinderSegmentHomotopy`: the part of a cylinder between two heights, as a
  homotopy of circle maps.
* `SymplecticGeometry.cutHeight`: the clamp to a piece of the line cut at finitely many heights.
* `SymplecticGeometry.cutLoops`: the loops of a cylinder cut at finitely many heights.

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
* `SymplecticGeometry.CylinderClass.ofAsymptotic_eq_cast`: the same for cylinders whose end loops
  are equal but not the same term, with the class transported along those equalities.
* `SymplecticGeometry.CylinderClass.ofAsymptotic_eq_trans`: the class is the concatenation of
  the classes of the two halves of the cylinder below and above a height.
* `SymplecticGeometry.CylinderClass.ofAsymptotic_clamp_eq_mk`: the class of the cylinder clamped
  to the heights `[a, b]` is the class of `cylinderSegmentHomotopy`.
* `SymplecticGeometry.CylinderClass.ofAsymptotic_eq_cast_chain`: the class is the concatenation of
  the classes of the pieces of the cylinder between finitely many heights.
* `SymplecticGeometry.exists_monotone_forall_eventually_mem_Icc_of_tendsto_sub`: cut heights
  that stay far from points drifting apart.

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

/-- The underlying continuous map of `F.toAddCircleHomotopy p`: the lift of `F`, with its
arguments swapped, to a map on `AddCircle p × I`, with its arguments swapped back. -/
theorem toAddCircleHomotopy_def
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) :
    (F.toAddCircleHomotopy p).toContinuousMap =
      ((F.toContinuousMap.comp prodSwap).liftAddCircle p fun s ↦ by simpa using F.prop s).comp
        prodSwap :=
  (rfl)

/-- At the time `s`, the homotopy `F.toAddCircleHomotopy p` sends the point `t * p` of the circle
to `F (s, t)`. -/
@[simp]
theorem toAddCircleHomotopy_apply_mul
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) (s t : I) :
    F.toAddCircleHomotopy p (s, ((t * p : ℝ) : AddCircle p)) = F (s, t) := by
  rw [← Homotopy.coe_toContinuousMap, toAddCircleHomotopy_def]
  simp

/-- At the time `s`, the homotopy `F.toAddCircleHomotopy p` sends the point
`AddCircle.ofUnitInterval p t` of the circle to `F (s, t)`. -/
theorem toAddCircleHomotopy_apply_ofUnitInterval
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) (s t : I) :
    F.toAddCircleHomotopy p (s, AddCircle.ofUnitInterval p t) = F (s, t) := by
  rw [AddCircle.ofUnitInterval_apply, toAddCircleHomotopy_apply_mul]

/-- If `F` agrees on the unit square with a map `g` of period one in its second variable, then
`F.toAddCircleHomotopy 1` sends the time `s` and the point `t` of the circle to `g (s, t)`, for
every `t : ℝ`. -/
theorem toAddCircleHomotopy_one_apply_coe_of_periodic
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1) {g : ℝ × ℝ → X}
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) (hF : ∀ s t : I, F (s, t) = g (s, t)) (s : I)
    (t : ℝ) : F.toAddCircleHomotopy 1 (s, (t : AddCircle (1 : ℝ))) = g (s, t) := by
  rw [← Homotopy.coe_toContinuousMap, toAddCircleHomotopy_def]
  exact liftAddCircle_one_apply_coe_of_periodic (F.toContinuousMap.comp prodSwap)
    (fun s ↦ by simpa using F.prop s) (g := fun t (s : I) ↦ g (s, t)) (fun t s ↦ hg s t)
    (fun t s ↦ hF s t) t s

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

/-- The concatenation of two free homotopies gives the concatenation of their homotopies of circle
maps. -/
@[simp]
theorem toAddCircleHomotopy_trans {c : X} {γ₂ : Path c c}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (G : HomotopyWith γ₁.toContinuousMap γ₂.toContinuousMap fun g ↦ g 0 = g 1) :
    (F.trans G).toAddCircleHomotopy p =
      (F.toAddCircleHomotopy p).trans (G.toAddCircleHomotopy p) := by
  ext ⟨s, θ⟩
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  simp only [toAddCircleHomotopy_apply_ofUnitInterval, trans_apply, Homotopy.trans_apply]

/-- The concatenation of two free homotopies gives the concatenation of their homotopies of circle
maps, with the ends of the circle maps replaced by equal maps `f₀`, `f₁` and `f₂`. For the
constant loop at `m`, take `Path.toAddCircle_refl m` for each of the three equalities. -/
theorem toAddCircleHomotopy_trans_cast {c : X} {γ₂ : Path c c} {f₀ f₁ f₂ : C(AddCircle p, X)}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (G : HomotopyWith γ₁.toContinuousMap γ₂.toContinuousMap fun g ↦ g 0 = g 1)
    (h₀ : γ₀.toAddCircle p = f₀) (h₁ : γ₁.toAddCircle p = f₁) (h₂ : γ₂.toAddCircle p = f₂) :
    ((F.trans G).toAddCircleHomotopy p).cast h₀ h₂ =
      ((F.toAddCircleHomotopy p).cast h₀ h₁).trans ((G.toAddCircleHomotopy p).cast h₁ h₂) := by
  rw [toAddCircleHomotopy_trans, Homotopy.cast_trans _ _ _ h₁]

end ContinuousMap.HomotopyWith

namespace ContinuousMap.Homotopy

variable {p : ℝ} [Fact (0 < p)] {X : Type*} [TopologicalSpace X] {a b : X}
  {γ₀ : Path a a} {γ₁ : Path b b} {f₀ f₁ : C(AddCircle p, X)}

/-- **A homotopy of circle maps as a free homotopy of loops.** For a homotopy `w` from `f₀` to
`f₁`, maps from the circle `AddCircle p`, and loops `γ₀ : Path a a` and `γ₁ : Path b b` whose
circle maps are `f₀` and `f₁`, the free homotopy of loops from `γ₀` to `γ₁` that at the time `s`
sends `t ∈ [0, 1]` to `w (s, t * p)`. It is inverse to
`ContinuousMap.HomotopyWith.toAddCircleHomotopy` (`toAddCircleHomotopy_toLoopHomotopy`,
`toLoopHomotopy_toAddCircleHomotopy`). -/
def toLoopHomotopy (w : Homotopy f₀ f₁) (h₀ : γ₀.toAddCircle p = f₀)
    (h₁ : γ₁.toAddCircle p = f₁) :
    HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1 where
  toFun q := w (q.1, AddCircle.ofUnitInterval p q.2)
  continuous_toFun := by fun_prop
  map_zero_left t := by
    simp [← h₀, AddCircle.ofUnitInterval_apply]
  map_one_left t := by
    simp [← h₁, AddCircle.ofUnitInterval_apply]
  prop' s := by
    simp [AddCircle.coe_period]

/-- At the time `s`, the free homotopy `w.toLoopHomotopy h₀ h₁` sends `t` to `w (s, t * p)`. -/
@[simp]
theorem toLoopHomotopy_apply (w : Homotopy f₀ f₁) (h₀ : γ₀.toAddCircle p = f₀)
    (h₁ : γ₁.toAddCircle p = f₁) (q : I × I) :
    w.toLoopHomotopy h₀ h₁ q = w (q.1, AddCircle.ofUnitInterval p q.2) :=
  (rfl)

/-- **Reading a free homotopy of loops back on the circle** recovers the homotopy of circle maps
that it was made from, with its ends moved back to `f₀` and `f₁`. -/
@[simp]
theorem toAddCircleHomotopy_toLoopHomotopy (w : Homotopy f₀ f₁) (h₀ : γ₀.toAddCircle p = f₀)
    (h₁ : γ₁.toAddCircle p = f₁) :
    ((w.toLoopHomotopy h₀ h₁).toAddCircleHomotopy p).cast h₀ h₁ = w := by
  ext ⟨s, θ⟩
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  rw [cast_apply, HomotopyWith.toAddCircleHomotopy_apply_ofUnitInterval, toLoopHomotopy_apply]

/-- **A free homotopy of loops is recovered from its homotopy of circle maps**, with the ends of
those moved to any equal maps `f₀` and `f₁`. -/
@[simp]
theorem toLoopHomotopy_toAddCircleHomotopy
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (h₀ : γ₀.toAddCircle p = f₀) (h₁ : γ₁.toAddCircle p = f₁) :
    ((F.toAddCircleHomotopy p).cast h₀ h₁).toLoopHomotopy h₀ h₁ = F := by
  ext q
  rw [toLoopHomotopy_apply, cast_apply, HomotopyWith.toAddCircleHomotopy_apply_ofUnitInterval]

end ContinuousMap.Homotopy

namespace SymplecticGeometry

variable {X : Type*} [TopologicalSpace X] {w : ℝ × ℝ → X}

/-- **The loop of a cylinder at a height.** For a continuous cylinder `w : ℝ × ℝ → X` with
`w (s, 0) = w (s, 1)`, the loop `t ↦ w (b, t)` on `[0, 1]` at the height `b`, read as a map from
the circle `AddCircle 1`. -/
def cylinderLoopAt (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1)) (b : ℝ) :
    C(AddCircle (1 : ℝ), X) :=
  Path.toAddCircle 1
    (⟨TauCeti.cylinderLoops w hw b, by simp, by simpa using (hloop b).symm⟩ :
      Path (w (b, 0)) (w (b, 0)))

theorem cylinderLoopAt_def (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1)) (b : ℝ) :
    cylinderLoopAt hw hloop b = Path.toAddCircle 1
      (⟨TauCeti.cylinderLoops w hw b, by simp, by simpa using (hloop b).symm⟩ :
        Path (w (b, 0)) (w (b, 0))) :=
  (rfl)

/-- The loop of `cylinderLoopAt hw hloop b` at `t ∈ [0, 1]` is `w (b, t)`. -/
theorem toLoop_cylinderLoopAt_apply (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (b : ℝ) (t : I) : (cylinderLoopAt hw hloop b).toLoop t = w (b, t) := by
  rw [ContinuousMap.toLoop_apply, cylinderLoopAt_def, Path.toAddCircle_apply_mul]
  simp

/-- At the point `t` of the circle, for `t ∈ [0, 1]`, the loop `cylinderLoopAt hw hloop b` is
`w (b, t)`. -/
@[simp]
theorem cylinderLoopAt_apply_coe (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (b : ℝ) (t : I) : cylinderLoopAt hw hloop b ((t : ℝ) : AddCircle (1 : ℝ)) = w (b, t) := by
  simpa using toLoop_cylinderLoopAt_apply hw hloop b t

/-- Two cylinders whose loops at the heights `b` and `b'` agree have the same loop there. -/
theorem cylinderLoopAt_congr {w' : ℝ × ℝ → X} (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (hw' : Continuous w') (hloop' : ∀ s, w' (s, 0) = w' (s, 1))
    {b b' : ℝ} (h : ∀ t : I, w (b, t) = w' (b', t)) :
    cylinderLoopAt hw hloop b = cylinderLoopAt hw' hloop' b' := by
  ext θ
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  simpa [AddCircle.ofUnitInterval_apply] using h t

/-- If `g s = c` eventually along `l`, the cylinder `(s, t) ↦ w (g s, t)` tends to the loop of
`w` at the height `c`: to `w (c, t)` as `s` tends along `l` and the angle to `t ∈ [0, 1]`. -/
theorem tendsto_toLoop_cylinderLoopAt (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    {g : ℝ → ℝ} {l : Filter ℝ} {c : ℝ} (hg : ∀ᶠ s in l, g s = c) (t : I) :
    Tendsto (fun q : ℝ × ℝ ↦ w (g q.1, q.2)) (l ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((cylinderLoopAt hw hloop c).toLoop t)) := by
  rw [toLoop_cylinderLoopAt_apply]
  refine ((hw.tendsto (c, t)).comp (tendsto_const_nhds.prodMk_nhds tendsto_snd)).congr' ?_
  filter_upwards [tendsto_fst.eventually hg] with q hq
  simp [hq]

/-- The cylinder `(s, t) ↦ w (min s b, t)`, stopped at the height `b`, tends to the loop of `w` at
the height `b` as `s → +∞`. -/
theorem tendsto_toLoop_cylinderLoopAt_min_atTop (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (b : ℝ) (t : I) :
    Tendsto (fun q : ℝ × ℝ ↦ w (min q.1 b, q.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((cylinderLoopAt hw hloop b).toLoop t)) :=
  tendsto_toLoop_cylinderLoopAt hw hloop ((eventually_ge_atTop b).mono fun _ ↦ min_eq_right) t

/-- The cylinder `(s, t) ↦ w (max s b, t)`, started at the height `b`, tends to the loop of `w`
at the height `b` as `s → -∞`. -/
theorem tendsto_toLoop_cylinderLoopAt_max_atBot (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (b : ℝ) (t : I) :
    Tendsto (fun q : ℝ × ℝ ↦ w (max q.1 b, q.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((cylinderLoopAt hw hloop b).toLoop t)) :=
  tendsto_toLoop_cylinderLoopAt hw hloop ((eventually_le_atBot b).mono fun _ ↦ max_eq_right) t

/-- The cylinder `(s, t) ↦ w (max (min s b) a, t)`, clamped to the heights `[a, b]`, tends to the
loop of `w` at the height `a` as `s → -∞`. -/
theorem tendsto_toLoop_cylinderLoopAt_clamp_atBot (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (a b : ℝ) (t : I) :
    Tendsto (fun q : ℝ × ℝ ↦ w (max (min q.1 b) a, q.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((cylinderLoopAt hw hloop a).toLoop t)) :=
  tendsto_toLoop_cylinderLoopAt hw hloop (g := fun s ↦ max (min s b) a)
    ((eventually_le_atBot (min a b)).mono fun _ hs ↦ by
      rw [min_eq_left (hs.trans (min_le_right a b)), max_eq_right (hs.trans (min_le_left a b))]) t

/-- For `a ≤ b`, the cylinder `(s, t) ↦ w (max (min s b) a, t)`, clamped to the heights `[a, b]`,
tends to the loop of `w` at the height `b` as `s → +∞`. -/
theorem tendsto_toLoop_cylinderLoopAt_clamp_atTop (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) {a b : ℝ} (hab : a ≤ b) (t : I) :
    Tendsto (fun q : ℝ × ℝ ↦ w (max (min q.1 b) a, q.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((cylinderLoopAt hw hloop b).toLoop t)) :=
  tendsto_toLoop_cylinderLoopAt hw hloop (g := fun s ↦ max (min s b) a)
    ((eventually_ge_atTop b).mono fun _ hs ↦ by rw [min_eq_right hs, max_eq_left hab]) t

/-- **A cylinder has at most one limit loop along a filter.** If the loops `z` and `z'` are both
limits of the cylinder `w` along `l` in `s`, in the sense that `w` tends to `z.toLoop t` and to
`z'.toLoop t` as `s` tends along `l` and the angle to `t`, for every `t ∈ [0, 1]`, then
`z' = z`. -/
theorem eq_of_tendsto_toLoop [T2Space X] {l : Filter ℝ} [l.NeBot]
    {z z' : C(AddCircle (1 : ℝ), X)} (hz : ∀ t : I, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (z.toLoop t)))
    (hz' : ∀ t : I, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (z'.toLoop t))) : z' = z := by
  ext θ
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  simpa [AddCircle.ofUnitInterval_apply] using tendsto_nhds_unique (hz' t) (hz t)

/-- **The part of a cylinder between two heights, as a homotopy.** For heights `a` and `b`, the
homotopy from the loop of `w` at the height `a` to its loop at the height `b` whose map at the time
`r ∈ [0, 1]` is the loop of `w` at the height `a + r (b - a)`. -/
def cylinderSegmentHomotopy (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1)) (a b : ℝ) :
    ContinuousMap.Homotopy (cylinderLoopAt hw hloop a) (cylinderLoopAt hw hloop b) where
  toContinuousMap :=
    ((⟨fun q : I × I ↦ w (a + q.2 * (b - a), q.1), by fun_prop⟩ : C(I × I, X)).liftAddCircle 1
      fun r ↦ by simpa using hloop _).comp ContinuousMap.prodSwap
  map_zero_left θ := by
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
    simp [AddCircle.ofUnitInterval_apply]
  map_one_left θ := by
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
    simp [AddCircle.ofUnitInterval_apply]

/-- The underlying continuous map of `cylinderSegmentHomotopy hw hloop a b`: the lift of
`(t, r) ↦ w (a + r (b - a), t)` to a map on `AddCircle 1 × I`, with its arguments swapped. -/
theorem cylinderSegmentHomotopy_def (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (a b : ℝ) :
    (cylinderSegmentHomotopy hw hloop a b).toContinuousMap =
      ((⟨fun q : I × I ↦ w (a + q.2 * (b - a), q.1), by fun_prop⟩ : C(I × I, X)).liftAddCircle 1
        fun r ↦ by simpa using hloop _).comp ContinuousMap.prodSwap :=
  (rfl)

/-- At the time `r` and the point `t ∈ [0, 1]` of the circle, `cylinderSegmentHomotopy` is
`w (a + r (b - a), t)`. -/
@[simp]
theorem cylinderSegmentHomotopy_apply_coe (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (a b : ℝ) (r t : I) :
    cylinderSegmentHomotopy hw hloop a b (r, ((t : ℝ) : AddCircle (1 : ℝ))) =
      w (a + r * (b - a), t) := by
  rw [← ContinuousMap.Homotopy.coe_toContinuousMap, cylinderSegmentHomotopy_def]
  simp

/-- At the time `r`, `cylinderSegmentHomotopy hw hloop a b` is the loop of `w` at the height
`a + r (b - a)`. -/
@[simp]
theorem cylinderSegmentHomotopy_curry (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (a b : ℝ) (r : I) :
    (cylinderSegmentHomotopy hw hloop a b).curry r = cylinderLoopAt hw hloop (a + r * (b - a)) := by
  ext θ
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  simp [AddCircle.ofUnitInterval_apply]

/-- For a cylinder of period one in `t`, `cylinderSegmentHomotopy` is `w (a + r (b - a), t)` at
the time `r` and the point `t` of the circle, for every `t : ℝ`. -/
theorem cylinderSegmentHomotopy_apply_coe_of_periodic (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (hper : ∀ s t, w (s, t + 1) = w (s, t)) (a b : ℝ) (r : I)
    (t : ℝ) :
    cylinderSegmentHomotopy hw hloop a b (r, (t : AddCircle (1 : ℝ))) = w (a + r * (b - a), t) := by
  rw [← ContinuousMap.Homotopy.coe_toContinuousMap, cylinderSegmentHomotopy_def]
  exact ContinuousMap.liftAddCircle_one_apply_coe_of_periodic _ _
    (g := fun t (r : I) ↦ w (a + r * (b - a), t)) (fun t r ↦ hper _ t) (fun _ _ ↦ by simp) t r

/-- For a cylinder of period one in `t`, the loop `cylinderLoopAt hw hloop b` is `w (b, t)` at the
point `t` of the circle, for every `t : ℝ`. -/
theorem cylinderLoopAt_apply_coe_of_periodic (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (hper : ∀ s t, w (s, t + 1) = w (s, t)) (b t : ℝ) :
    cylinderLoopAt hw hloop b (t : AddCircle (1 : ℝ)) = w (b, t) := by
  simpa using cylinderSegmentHomotopy_apply_coe_of_periodic hw hloop hper b b 0 t

/-! ### Cutting the line at finitely many heights -/

/-- **The clamp to a piece of the line cut at finitely many heights.** Increasing heights
`b 0 ≤ ⋯ ≤ b (K - 1)` cut the line `ℝ` into `K + 1` pieces, the `i`-th running from `b (i - 1)`
to `b i`, where the first piece is unbounded below and the last unbounded above. The map
`cutHeight b i` clamps `s` to the `i`-th piece. For any heights it is `min s (b 0)` for the first
piece (`SymplecticGeometry.cutHeight_zero`), `max s (b (K - 1))` for the last
(`SymplecticGeometry.cutHeight_last`), `max (min s (b i)) (b (i - 1))` in between
(`SymplecticGeometry.cutHeight_castSucc_succ`), and `s` itself when there are no heights
(`SymplecticGeometry.cutHeight_of_isEmpty`). -/
def cutHeight {K : ℕ} (b : Fin K → ℝ) (i : Fin (K + 1)) (s : ℝ) : ℝ :=
  if h₀ : (i : ℕ) = 0 then
    if h₁ : (i : ℕ) < K then min s (b ⟨i, h₁⟩) else s
  else
    if h₁ : (i : ℕ) < K then max (min s (b ⟨i, h₁⟩)) (b ⟨i - 1, by omega⟩)
    else max s (b ⟨i - 1, by have := i.isLt; omega⟩)

theorem cutHeight_def {K : ℕ} (b : Fin K → ℝ) (i : Fin (K + 1)) (s : ℝ) :
    cutHeight b i s =
      if h₀ : (i : ℕ) = 0 then
        if h₁ : (i : ℕ) < K then min s (b ⟨i, h₁⟩) else s
      else
        if h₁ : (i : ℕ) < K then max (min s (b ⟨i, h₁⟩)) (b ⟨i - 1, by omega⟩)
        else max s (b ⟨i - 1, by have := i.isLt; omega⟩) :=
  (rfl)

/-- Without heights, the line is one piece and `cutHeight` is the identity. -/
@[simp]
theorem cutHeight_of_isEmpty (b : Fin 0 → ℝ) (i : Fin 1) (s : ℝ) : cutHeight b i s = s := by
  simp [cutHeight_def, Fin.fin_one_eq_zero i]

/-- On the first piece, below the height `b 0`, `cutHeight` is `min s (b 0)`. -/
@[simp]
theorem cutHeight_zero {K : ℕ} (b : Fin (K + 1) → ℝ) (s : ℝ) :
    cutHeight b 0 s = min s (b 0) := by
  simp [cutHeight_def]

/-- On the last piece, above the height `b K`, `cutHeight` is `max s (b K)`. -/
@[simp]
theorem cutHeight_last {K : ℕ} (b : Fin (K + 1) → ℝ) (s : ℝ) :
    cutHeight b (Fin.last (K + 1)) s = max s (b (Fin.last K)) := by
  simp [cutHeight_def, Fin.last]

/-- On the piece between the heights `b j` and `b (j + 1)`, `cutHeight` is
`max (min s (b (j + 1))) (b j)`. -/
@[simp]
theorem cutHeight_castSucc_succ {K : ℕ} (b : Fin (K + 1) → ℝ) (j : Fin K) (s : ℝ) :
    cutHeight b j.castSucc.succ s = max (min s (b j.succ)) (b j.castSucc) := by
  simp [cutHeight_def, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, j.isLt]

/-- The clamp to a piece of the cut is continuous. -/
@[fun_prop]
theorem continuous_cutHeight {K : ℕ} (b : Fin K → ℝ) (i : Fin (K + 1)) :
    Continuous (cutHeight b i) := by
  unfold cutHeight
  split_ifs <;> fun_prop

/-- Far below, the clamp to the first piece is the identity. -/
theorem eventually_cutHeight_zero_atBot {K : ℕ} (b : Fin K → ℝ) :
    ∀ᶠ s in atBot, cutHeight b 0 s = s := by
  cases K with
  | zero => exact .of_forall fun s ↦ cutHeight_of_isEmpty b 0 s
  | succ K => exact (eventually_le_atBot (b 0)).mono fun s hs ↦ by simp [hs]

/-- Far above, the clamp to the last piece is the identity. -/
theorem eventually_cutHeight_last_atTop {K : ℕ} (b : Fin K → ℝ) :
    ∀ᶠ s in atTop, cutHeight b (Fin.last K) s = s := by
  cases K with
  | zero => exact .of_forall fun s ↦ cutHeight_of_isEmpty b _ s
  | succ K => exact (eventually_ge_atTop (b (Fin.last K))).mono fun s hs ↦ by simp [hs]

/-- Far below, the clamp to the piece above the height `b j` is constant, equal to `b j`. -/
theorem eventually_cutHeight_succ_atBot {K : ℕ} (b : Fin K → ℝ) (j : Fin K) :
    ∀ᶠ s in atBot, cutHeight b j.succ s = b j := by
  refine (eventually_le_atBot (b j)).mono fun s hs ↦ ?_
  simp only [cutHeight_def, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  split_ifs <;> simp [hs, min_le_of_left_le hs]

/-- For increasing heights, the clamp to the piece below the height `b j` is constant far above,
equal to `b j`. -/
theorem eventually_cutHeight_castSucc_atTop {K : ℕ} {b : Fin K → ℝ} (hb : Monotone b)
    (j : Fin K) : ∀ᶠ s in atTop, cutHeight b j.castSucc s = b j := by
  refine (eventually_ge_atTop (b j)).mono fun s hs ↦ ?_
  simp only [cutHeight_def, Fin.val_castSucc, j.isLt, ↓reduceDIte, min_eq_right hs]
  split_ifs
  · rfl
  · exact max_eq_left (hb (Fin.mk_le_mk.2 (by omega)))

/-- For increasing heights `b 0 ≤ ⋯ ≤ b K`, stopping the clamp to a piece of the cut at the first
`K` heights at the last height `b K` gives the clamp to that piece of the cut at all `K + 1`
heights. -/
theorem min_cutHeight_castSucc {K : ℕ} {b : Fin (K + 1) → ℝ} (hb : Monotone b)
    (i : Fin (K + 1)) (s : ℝ) :
    min (cutHeight (fun j : Fin K ↦ b j.castSucc) i s) (b (Fin.last K)) =
      cutHeight b i.castSucc s := by
  have hle : ∀ j : Fin (K + 1), b j ≤ b (Fin.last K) := fun j ↦ hb (Fin.le_last j)
  simp only [cutHeight_def, Fin.val_castSucc, i.isLt, ↓reduceDIte]
  split_ifs with h₀ h₁ h₁
  · exact min_eq_left ((min_le_right _ _).trans (hle _))
  · obtain rfl : i = Fin.last K := Fin.ext (by simp; omega)
    rfl
  · exact min_eq_left (max_le ((min_le_right _ _).trans (hle _)) (hle _))
  · obtain rfl : i = Fin.last K := Fin.ext (by simp; omega)
    rw [min_max_distrib_right, min_eq_left (hle _)]
    rfl

/-- The clamp to the first piece of the cut lies below the height it clamps. -/
theorem cutHeight_zero_le {K : ℕ} (b : Fin K → ℝ) (s : ℝ) : cutHeight b 0 s ≤ s := by
  cases K with
  | zero => simp
  | succ K => simp

/-- The clamp to the last piece of the cut lies above the height it clamps. -/
theorem le_cutHeight_last {K : ℕ} (b : Fin K → ℝ) (s : ℝ) : s ≤ cutHeight b (Fin.last K) s := by
  cases K with
  | zero => simp
  | succ K => simp

/-- The clamp to the piece above the height `b j` lies above `b j`. -/
theorem le_cutHeight_succ {K : ℕ} (b : Fin K → ℝ) (j : Fin K) (s : ℝ) :
    b j ≤ cutHeight b j.succ s := by
  simp only [cutHeight_def, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
    Fin.eta]
  split_ifs <;> exact le_max_right _ _

/-- The clamp to the piece above the height `b j` lies below the larger of `b j` and the height
it clamps. -/
theorem cutHeight_succ_le {K : ℕ} (b : Fin K → ℝ) (j : Fin K) (s : ℝ) :
    cutHeight b j.succ s ≤ max s (b j) := by
  simp only [cutHeight_def, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
    Fin.eta]
  split_ifs
  · exact max_le_max (min_le_left _ _) le_rfl
  · exact le_rfl

/-- The clamp to the piece below the height `b j` lies above the smaller of `b j` and the height
it clamps. -/
theorem min_le_cutHeight_castSucc {K : ℕ} (b : Fin K → ℝ) (j : Fin K) (s : ℝ) :
    min s (b j) ≤ cutHeight b j.castSucc s := by
  simp only [cutHeight_def, Fin.val_castSucc, j.isLt, Fin.eta, ↓reduceDIte]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- For increasing heights, the clamp to the piece below the height `b j` lies below `b j`. -/
theorem cutHeight_castSucc_le {K : ℕ} {b : Fin K → ℝ} (hb : Monotone b) (j : Fin K) (s : ℝ) :
    cutHeight b j.castSucc s ≤ b j := by
  simp only [cutHeight_def, Fin.val_castSucc, j.isLt, Fin.eta, ↓reduceDIte]
  split_ifs
  · exact min_le_right _ _
  · exact max_le (min_le_right _ _) (hb (Fin.mk_le_mk.2 (by omega)))

/-- Between the heights that bound a piece of the cut, the clamp to that piece is the identity. -/
theorem cutHeight_eq_self {K : ℕ} {b : Fin K → ℝ} {i : Fin (K + 1)} {s : ℝ}
    (hlo : ∀ j : Fin K, (j : ℕ) < i → b j ≤ s) (hhi : ∀ j : Fin K, (i : ℕ) ≤ j → s ≤ b j) :
    cutHeight b i s = s := by
  simp only [cutHeight_def]
  split_ifs with h₀ h₁ h₁
  · exact min_eq_left (hhi _ le_rfl)
  · rfl
  · exact (max_eq_left ((hlo ⟨i - 1, by omega⟩ (by simp only; omega)).trans
      (le_min le_rfl (hhi _ le_rfl)))).trans (min_eq_left (hhi _ le_rfl))
  · exact max_eq_left (hlo ⟨i - 1, by have := i.isLt; omega⟩ (by simp only; omega))

/-- If every height `b j` lies in `[c j + A, c (j + 1) - A]`, for points
`c 0, …, c K`, then the clamp to the `i`-th piece is the identity on the band of radius `A` about
`c i`. -/
theorem cutHeight_add_eq_self {K : ℕ} {b : Fin K → ℝ} {c : Fin (K + 1) → ℝ} {A s : ℝ}
    (hb : ∀ j : Fin K, b j ∈ Set.Icc (c j.castSucc + A) (c j.succ - A)) (i : Fin (K + 1))
    (hs : |s| ≤ A) : cutHeight b i (c i + s) = c i + s := by
  have hc : Monotone c := Fin.monotone_iff_le_succ.2 fun j ↦ by
    linarith [(hb j).1, (hb j).2, abs_nonneg s]
  rw [abs_le] at hs
  refine cutHeight_eq_self (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have : c j.succ ≤ c i := hc (Fin.le_def.2 (by simp only [Fin.val_succ]; omega))
    linarith [(hb j).2]
  · have : c i ≤ c j.castSucc := hc (Fin.le_def.2 (by simp only [Fin.val_castSucc]; omega))
    linarith [(hb j).1]

/-- If the height `b j` lies in `[lo, hi]`, then so does the clamp to the piece above it of any
height at most `hi`. -/
theorem cutHeight_succ_mem_Icc {K : ℕ} (b : Fin K → ℝ) (j : Fin K) {s lo hi : ℝ}
    (hb : b j ∈ Set.Icc lo hi) (hs : s ≤ hi) : cutHeight b j.succ s ∈ Set.Icc lo hi :=
  ⟨hb.1.trans (le_cutHeight_succ b j s), (cutHeight_succ_le b j s).trans (max_le hs hb.2)⟩

/-- For increasing heights, if the height `b j` lies in `[lo, hi]`, then so does the clamp to the
piece below it of any height at least `lo`. -/
theorem cutHeight_castSucc_mem_Icc {K : ℕ} {b : Fin K → ℝ} (hbm : Monotone b) (j : Fin K)
    {s lo hi : ℝ} (hb : b j ∈ Set.Icc lo hi) (hs : lo ≤ s) :
    cutHeight b j.castSucc s ∈ Set.Icc lo hi :=
  ⟨(le_min hs hb.1).trans (min_le_cutHeight_castSucc b j s),
    (cutHeight_castSucc_le hbm j s).trans hb.2⟩

/-- **Cut heights between drifting points.** If `c (j + 1) k - c j k` tends to `+∞` along `l`
for every `j`, then there are heights `b k j`, increasing in `j` for every `k`, such that for
every `A`, eventually along `l`, each `b k j` lies in `[c j k + A, c (j + 1) k - A]`. They are the
midpoints `(c j k + c (j + 1) k) / 2` wherever those increase in `j`. -/
theorem exists_monotone_forall_eventually_mem_Icc_of_tendsto_sub {ι : Type*} {l : Filter ι}
    {K : ℕ} {c : Fin (K + 1) → ι → ℝ}
    (hc : ∀ j : Fin K, Tendsto (fun k ↦ c j.succ k - c j.castSucc k) l atTop) :
    ∃ b : ι → Fin K → ℝ, (∀ k, Monotone (b k)) ∧ ∀ A, ∀ᶠ k in l,
      ∀ j, b k j ∈ Set.Icc (c j.castSucc k + A) (c j.succ k - A) := by
  classical
  let mid : ι → Fin K → ℝ := fun k j ↦ (c j.castSucc k + c j.succ k) / 2
  refine ⟨fun k ↦ if Monotone (mid k) then mid k else fun _ ↦ 0, fun k ↦ ?_, fun A ↦ ?_⟩
  · dsimp only
    split_ifs with hk
    exacts [hk, monotone_const]
  · filter_upwards [eventually_all.2 fun j ↦ (hc j).eventually (eventually_ge_atTop (2 * |A|))]
      with k hk
    have hcm : Monotone fun j ↦ c j k := Fin.monotone_iff_le_succ.2 fun j ↦
      show c j.castSucc k ≤ c j.succ k by linarith [hk j, abs_nonneg A]
    have hmid : Monotone (mid k) := fun j j' hjj' ↦ by
      have h₁ : c j.castSucc k ≤ c j'.castSucc k := hcm (Fin.castSucc_le_castSucc_iff.2 hjj')
      have h₂ : c j.succ k ≤ c j'.succ k := hcm (Fin.succ_le_succ_iff.2 hjj')
      simp only [mid]
      linarith
    intro j
    simp only [hmid, ↓reduceIte, mid, Set.mem_Icc]
    constructor <;> linarith [hk j, le_abs_self A, neg_abs_le A]

variable {x y : C(AddCircle (1 : ℝ), X)}

variable (x y) in
/-- **The loops of a cylinder cut at finitely many heights.** For a cylinder `w` from the loop
`x` to the loop `y` and heights `b 0, …, b (K - 1)`, the `K + 2` loops `x`, the loops
`cylinderLoopAt hw hloop (b j)` of `w` at the heights, and `y`. -/
def cutLoops (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1)) {K : ℕ} (b : Fin K → ℝ) :
    Fin (K + 2) → C(AddCircle (1 : ℝ), X) :=
  Fin.cons x (Fin.snoc (fun j ↦ cylinderLoopAt hw hloop (b j)) y)

theorem cutLoops_def (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1)) {K : ℕ}
    (b : Fin K → ℝ) :
    cutLoops x y hw hloop b = Fin.cons x (Fin.snoc (fun j ↦ cylinderLoopAt hw hloop (b j)) y) :=
  (rfl)

@[simp]
theorem cutLoops_zero (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1)) {K : ℕ}
    (b : Fin K → ℝ) : cutLoops x y hw hloop b 0 = x := by
  simp [cutLoops_def]

@[simp]
theorem cutLoops_last (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1)) {K : ℕ}
    (b : Fin K → ℝ) : cutLoops x y hw hloop b (Fin.last (K + 1)) = y := by
  rw [cutLoops_def, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

@[simp]
theorem cutLoops_castSucc_succ (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1)) {K : ℕ}
    (b : Fin K → ℝ) (j : Fin K) :
    cutLoops x y hw hloop b j.castSucc.succ = cylinderLoopAt hw hloop (b j) := by
  rw [cutLoops_def, Fin.cons_succ, Fin.snoc_castSucc]

/-- Each piece `(s, t) ↦ w (cutHeight b i s, t)` of a cylinder from `x` cut at the heights `b`
tends, as `s → -∞`, to the loop of the cut at its lower end: to `x` for the first piece, and to
the loop of `w` at the height `b (i - 1)` for the others. -/
theorem tendsto_cutHeight_atBot (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))) {K : ℕ} (b : Fin K → ℝ)
    (i : Fin (K + 1)) (t : I) :
    Tendsto (fun q : ℝ × ℝ ↦ w (cutHeight b i q.1, q.2)) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((cutLoops x y hw hloop b i.castSucc).toLoop t)) := by
  induction i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, cutLoops_zero]
    refine (h₀ t).congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_cutHeight_zero_atBot b)] with q hq
    rw [hq]
  | succ j =>
    rw [← Fin.succ_castSucc, cutLoops_castSucc_succ]
    exact tendsto_toLoop_cylinderLoopAt hw hloop (eventually_cutHeight_succ_atBot b j) t

/-- For increasing heights `b`, each piece `(s, t) ↦ w (cutHeight b i s, t)` of a cylinder to `y`
cut at the heights `b` tends, as `s → +∞`, to the loop of the cut at its upper end: to the loop
of `w` at the height `b i` for all but the last piece, and to `y` for the last. -/
theorem tendsto_cutHeight_atTop (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))) {K : ℕ} {b : Fin K → ℝ}
    (hb : Monotone b) (i : Fin (K + 1)) (t : I) :
    Tendsto (fun q : ℝ × ℝ ↦ w (cutHeight b i q.1, q.2)) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((cutLoops x y hw hloop b i.succ).toLoop t)) := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, cutLoops_last]
    refine (h₁ t).congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_cutHeight_last_atTop b)] with q hq
    rw [hq]
  | cast j =>
    rw [cutLoops_castSucc_succ]
    exact tendsto_toLoop_cylinderLoopAt hw hloop (eventually_cutHeight_castSucc_atTop hb j) t

end SymplecticGeometry

namespace SymplecticGeometry.CylinderClass

section Homotopy

variable {X : Type*} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)} {w : ℝ × ℝ → X}
  (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
  (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
  (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t)))

/-- **The homotopy traced by a cylinder with asymptotic loops.** Let `w : ℝ × ℝ → X` be a
continuous cylinder, `w (s, 0) = w (s, 1)`, whose loops `t ↦ w (s, t)` converge, jointly with
`t`, to the loop of `x` as `s → -∞` and to the loop of `y` as `s → +∞`. The free homotopy of loops
that it traces, `TauCeti.asymptoticLoopHomotopy`, read as a homotopy of maps from the circle
`AddCircle 1` from `x` to `y`: at the time `r` and the point `t ∈ [0, 1]` of the circle it is
`x t` for `r = 0`, `y t` for `r = 1`, and `w (log (r / (1 - r)), t)` otherwise
(`SymplecticGeometry.CylinderClass.asymptoticHomotopy_apply_coe`). -/
def asymptoticHomotopy : ContinuousMap.Homotopy x y :=
  ((TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁).toAddCircleHomotopy 1).cast
    x.toAddCircle_toLoop y.toAddCircle_toLoop

theorem asymptoticHomotopy_def :
    asymptoticHomotopy hw hloop h₀ h₁ =
      ((TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁).toAddCircleHomotopy 1).cast
        x.toAddCircle_toLoop y.toAddCircle_toLoop :=
  (rfl)

/-- At the time `r` and the point `t ∈ [0, 1]` of the circle, the homotopy traced by `w` is the
map of the square `SymplecticGeometry.asymptoticLoopMap` of `w` and of the loops of `x` and `y`:
`x.toLoop t` for `r = 0`, `y.toLoop t` for `r = 1`, and `w (log (r / (1 - r)), t)` otherwise. -/
@[simp]
theorem asymptoticHomotopy_apply_coe (r t : I) :
    asymptoticHomotopy hw hloop h₀ h₁ (r, ((t : ℝ) : AddCircle (1 : ℝ))) =
      asymptoticLoopMap w x.toLoop y.toLoop (r, t) := by
  rw [asymptoticHomotopy_def, ContinuousMap.Homotopy.cast_apply, ← mul_one (t : ℝ),
    ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_mul,
    asymptoticLoopHomotopy_eq_asymptoticLoopMap]

/-- At the time `r` and the point `t ∈ [0, 1]` of the circle, the homotopy traced by `w` is the
value of Tau Ceti's free homotopy of loops `TauCeti.asymptoticLoopHomotopy` at `(r, t)`. -/
theorem asymptoticHomotopy_apply_ofUnitInterval (r t : I) :
    asymptoticHomotopy hw hloop h₀ h₁ (r, AddCircle.ofUnitInterval (p := 1) t) =
      TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁ (r, t) := by
  rw [asymptoticHomotopy_def, ContinuousMap.Homotopy.cast_apply,
    ContinuousMap.HomotopyWith.toAddCircleHomotopy_apply_ofUnitInterval]

end Homotopy

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)} {w : ℝ × ℝ → X}
  (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
  (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
  (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t)))

/-- **The class of cylinders of a cylinder with asymptotic loops.** Let `w : ℝ × ℝ → X` be a
continuous cylinder, `w (s, 0) = w (s, 1)`, whose loops `t ↦ w (s, t)` converge, jointly with
`t`, to the loop of `x` as `s → -∞` and to the loop of `y` as `s → +∞`. Its class from `x` to `y`
is the class of the free homotopy of loops that it traces, `TauCeti.asymptoticLoopHomotopy`, read
as a homotopy of maps from the circle `AddCircle 1` (`asymptoticHomotopy`). -/
def ofAsymptotic : CylinderClass x y :=
  mk (asymptoticHomotopy hw hloop h₀ h₁)

theorem ofAsymptotic_def : ofAsymptotic hw hloop h₀ h₁ = mk (asymptoticHomotopy hw hloop h₀ h₁) :=
  (rfl)

/-- **The class depends only on the values of the cylinder**, with its end loops: if `w'` has the
values of `w`, and its loops converge to loops `x'` and `y'` equal to `x` and `y`, then its class
from `x'` to `y'` is the class of `w` transported along these equalities. -/
theorem ofAsymptotic_eq_cast {w' : ℝ × ℝ → X} (h : ∀ q, w' q = w q)
    {x' y' : C(AddCircle (1 : ℝ), X)} (hx : x = x') (hy : y = y') {hw' : Continuous w'}
    {hloop' : ∀ s, w' (s, 0) = w' (s, 1)}
    {h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x'.toLoop t))}
    {h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y'.toLoop t))} :
    ofAsymptotic hw' hloop' h₀' h₁' = (ofAsymptotic hw hloop h₀ h₁).cast hx hy := by
  subst hx hy
  obtain rfl : w' = w := funext h
  exact (cast_rfl _).symm

/-- **The class depends only on the cylinder**: two cylinders with the same values have the same
class. -/
theorem ofAsymptotic_congr {w' : ℝ × ℝ → X} (h : ∀ q, w' q = w q) {hw' : Continuous w'}
    {hloop' : ∀ s, w' (s, 0) = w' (s, 1)}
    {h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))}
    {h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))} :
    ofAsymptotic hw' hloop' h₀' h₁' = ofAsymptotic hw hloop h₀ h₁ :=
  (ofAsymptotic_eq_cast hw hloop h₀ h₁ h rfl rfl).trans (cast_rfl _)

/-- **A stationary cylinder has the class of the constant cylinder**: if `w (s, t) = x.toLoop t`
for all `s` and all `t ∈ [0, 1]`, the class of `w` from `x` to itself is `CylinderClass.refl x`. -/
theorem ofAsymptotic_of_forall_eq
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
    (hx : ∀ s (t : I), w (s, t) = x.toLoop t) :
    ofAsymptotic hw hloop h₀ h₁ = refl x := by
  rw [ofAsymptotic_def, ← mk_refl]
  refine congrArg mk (ContinuousMap.Homotopy.ext fun ⟨r, θ⟩ ↦ ?_)
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  rw [asymptoticHomotopy_apply_ofUnitInterval,
    TauCeti.asymptoticLoopHomotopy_eq_refl hw hloop h₀ h₁ hx, ContinuousMap.HomotopyWith.refl_apply,
    ContinuousMap.Homotopy.refl_apply, Path.coe_toContinuousMap, ContinuousMap.toLoop_apply,
    AddCircle.ofUnitInterval_apply]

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
  rw [ofAsymptotic_def, ofAsymptotic_def, ← mk_symm]
  refine congrArg mk (ContinuousMap.Homotopy.ext fun ⟨r, θ⟩ ↦ ?_)
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  rw [ContinuousMap.Homotopy.symm_apply, asymptoticHomotopy_apply_ofUnitInterval,
    asymptoticHomotopy_apply_ofUnitInterval, ← hG, ContinuousMap.HomotopyWith.symm_apply]

/-- **Translating a cylinder does not change its class.** The cylinder `(s, t) ↦ w (s + a, t)`
has the same class as `w`. Its hypotheses are those of `w` composed with the translation. -/
theorem ofAsymptotic_comp_add (a : ℝ) :
    ofAsymptotic (w := fun q : ℝ × ℝ ↦ w (q.1 + a, q.2)) (by fun_prop) (fun s ↦ hloop (s + a))
      (fun t ↦ (h₀ t).comp ((tendsto_atBot_add_const_right _ a tendsto_id).prodMap tendsto_id))
      (fun t ↦ (h₁ t).comp ((tendsto_atTop_add_const_right _ a tendsto_id).prodMap tendsto_id)) =
      ofAsymptotic hw hloop h₀ h₁ := by
  generalize_proofs hw' hloop' h₀' h₁'
  -- Translating `w` reparametrizes the time of the reversed free homotopy by some `r`.
  obtain ⟨r, hr, hr₀, hr₁, h⟩ := TauCeti.exists_cylinderLoopHomotopy_comp_add_eq_reparamTime hw
    hloop
    (TauCeti.tendsto_cylinderLoops_of_forall_tendsto hw fun t ↦
      (h₀ t).comp (tendsto_id.prodMap continuous_subtypeVal.continuousAt.tendsto))
    (TauCeti.tendsto_cylinderLoops_of_forall_tendsto hw fun t ↦
      (h₁ t).comp (tendsto_id.prodMap continuous_subtypeVal.continuousAt.tendsto)) a
  rw [TauCeti.cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy _ _ _ _ h₀' h₁',
    TauCeti.cylinderLoopHomotopy_eq_symm_asymptoticLoopHomotopy _ _ _ _ h₀ h₁] at h
  rw [ofAsymptotic_def, ofAsymptotic_def]
  refine (mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.of_reparam
    (fun s ↦ σ (r (σ s))) (by fun_prop) (by simp [hr₁]) (by simp [hr₀]) fun s θ ↦ ?_)).symm
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  have hst := DFunLike.congr_fun h (σ s, t)
  simp only [ContinuousMap.HomotopyWith.symm_apply, ContinuousMap.HomotopyWith.reparamTime_apply,
    unitInterval.symm_symm] at hst
  rw [asymptoticHomotopy_apply_ofUnitInterval, asymptoticHomotopy_apply_ofUnitInterval, hst]

/-- **Cutting a cylinder at a height.** The class of a cylinder `w` from `x` to `y` is the
concatenation of the classes of its two halves below and above the height `b`: the cylinder
`(s, t) ↦ w (min s b, t)` from `x` to the loop `cylinderLoopAt hw hloop b` of `w` at the height
`b`, and the cylinder `(s, t) ↦ w (max s b, t)` from that loop to `y`. The hypotheses on the two
halves are built from those on `w`: near the end where a half agrees with `w`, by
`Filter.Tendsto.comp_min_fst_atBot` and `Filter.Tendsto.comp_max_fst_atTop`, and near the other
end by `SymplecticGeometry.tendsto_toLoop_cylinderLoopAt_min_atTop` and
`SymplecticGeometry.tendsto_toLoop_cylinderLoopAt_max_atBot`. -/
theorem ofAsymptotic_eq_trans (b : ℝ) :
    ofAsymptotic hw hloop h₀ h₁ =
      (ofAsymptotic (w := fun q : ℝ × ℝ ↦ w (min q.1 b, q.2)) (by fun_prop)
        (fun s ↦ hloop (min s b))
        (fun t ↦ (h₀ t).comp_min_fst_atBot b)
        (tendsto_toLoop_cylinderLoopAt_min_atTop hw hloop b)).trans
      (ofAsymptotic (w := fun q : ℝ × ℝ ↦ w (max q.1 b, q.2)) (by fun_prop)
        (fun s ↦ hloop (max s b))
        (tendsto_toLoop_cylinderLoopAt_max_atBot hw hloop b)
        (fun t ↦ (h₁ t).comp_max_fst_atTop b)) := by
  generalize_proofs hw₀ hloop₀ h₀₀ h₀₁ hw₁ hloop₁ h₁₀ h₁₁
  -- The two halves, concatenated, trace the free homotopy of `w` with its time reparametrized.
  obtain ⟨ρ, hρ, hρ₀, hρ₁, h⟩ := TauCeti.exists_trans_eq_reparamTime_of_cut b
    (toLoop_cylinderLoopAt_apply hw hloop b)
    (fun r t hr ↦ TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo hw hloop h₀ h₁ hr t)
    (fun r t hr ↦ TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo hw₀ hloop₀ h₀₀ h₀₁ hr t)
    (fun r t hr ↦ TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo hw₁ hloop₁ h₁₀ h₁₁ hr t)
  rw [ofAsymptotic_def, ofAsymptotic_def, ofAsymptotic_def, ← mk_trans]
  refine mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.of_reparam ρ hρ hρ₀ hρ₁
    fun s θ ↦ ?_)
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  have hst := DFunLike.congr_fun h (s, t)
  rw [ContinuousMap.HomotopyWith.reparamTime_apply, ContinuousMap.HomotopyWith.trans_apply] at hst
  rw [ContinuousMap.Homotopy.trans_apply, asymptoticHomotopy_apply_ofUnitInterval, ← hst]
  split_ifs <;> rw [asymptoticHomotopy_apply_ofUnitInterval]

/-- **The class of the part of a cylinder between two heights.** For heights `a < b`, the class of
the cylinder `(s, t) ↦ w (max (min s b) a, t)`, which runs from the loop of `w` at the height `a`
to its loop at the height `b`, is the class of `cylinderSegmentHomotopy hw hloop a b`, whose map at
the time `r` is the loop of `w` at the height `a + r (b - a)`. The hypotheses on the clamped
cylinder are built from the continuity of `w` and `hloop`, its limits by
`SymplecticGeometry.tendsto_toLoop_cylinderLoopAt_clamp_atBot` and
`SymplecticGeometry.tendsto_toLoop_cylinderLoopAt_clamp_atTop`. -/
theorem ofAsymptotic_clamp_eq_mk {a b : ℝ} (hab : a < b) :
    ofAsymptotic (w := fun q : ℝ × ℝ ↦ w (max (min q.1 b) a, q.2)) (by fun_prop)
      (fun s ↦ hloop (max (min s b) a))
      (tendsto_toLoop_cylinderLoopAt_clamp_atBot hw hloop a b)
      (tendsto_toLoop_cylinderLoopAt_clamp_atTop hw hloop hab.le) =
      mk (cylinderSegmentHomotopy hw hloop a b) := by
  -- The free homotopy of the clamped cylinder runs through the loop of `w` at the logit of `r`
  -- clamped to `[a, b]` at the time `r`; so it is `cylinderSegmentHomotopy` with its time
  -- reparametrized.
  set ρ := TauCeti.Floer.logitClamp hab
  have hρ₀ : ρ 0 = 0 := TauCeti.Floer.logitClamp_zero hab
  have hρ₁ : ρ 1 = 1 := TauCeti.Floer.logitClamp_one hab
  rw [ofAsymptotic_def]
  refine (mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.of_reparam ρ
    (TauCeti.Floer.continuous_logitClamp hab) hρ₀ hρ₁ fun s θ ↦ ?_)).symm
  rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s)
      ⟨unitInterval.nonneg', unitInterval.le_one'⟩ with rfl | rfl | hsI
  · rw [hρ₀, ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_zero]
  · rw [hρ₁, ContinuousMap.Homotopy.apply_one, ContinuousMap.Homotopy.apply_one]
  have hρs : a + ρ s * (b - a) = max (min (Real.log (s / (1 - s))) b) a := by
    rw [mul_comm, TauCeti.Floer.add_mul_logitClamp hab hsI.1 hsI.2, max_comm]
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  rw [AddCircle.ofUnitInterval_apply, mul_one, asymptoticHomotopy_apply_coe,
    asymptoticLoopMap_of_mem_Ioo hsI, cylinderSegmentHomotopy_apply_coe, hρs]

/-- **Cutting a cylinder at finitely many heights.** For increasing heights
`b 0 ≤ ⋯ ≤ b (K - 1)`, the class of a cylinder `w` from `x` to `y` is the concatenation
`CylinderClass.chain` of the classes of its `K + 1` pieces `(s, t) ↦ w (cutHeight b i s, t)`,
read from `x` to `y`. The chain runs through the loops `cutLoops x y hw hloop b`: `x`, the loops
of `w` at the heights `b j`, and `y`. The first piece is `(s, t) ↦ w (min s (b 0), t)`, the last
is `(s, t) ↦ w (max s (b (K - 1)), t)`, and the others are the clamped cylinders
`(s, t) ↦ w (max (min s (b j)) (b (j - 1)), t)` of `ofAsymptotic_clamp_eq_mk`; without heights
the one piece is `w` itself. The hypotheses on the pieces are built from those on `w` by
`SymplecticGeometry.tendsto_cutHeight_atBot` and `SymplecticGeometry.tendsto_cutHeight_atTop`. -/
theorem ofAsymptotic_eq_cast_chain {K : ℕ} {b : Fin K → ℝ} (hb : Monotone b) :
    ofAsymptotic hw hloop h₀ h₁ =
      (chain (cutLoops x y hw hloop b) fun i ↦
        ofAsymptotic (w := fun q : ℝ × ℝ ↦ w (cutHeight b i q.1, q.2)) (by fun_prop)
          (fun s ↦ hloop (cutHeight b i s)) (tendsto_cutHeight_atBot hw hloop h₀ b i)
          (tendsto_cutHeight_atTop hw hloop h₁ hb i)).cast
        (cutLoops_zero hw hloop b) (cutLoops_last hw hloop b) := by
  induction K generalizing w y with
  | zero =>
    rw [chain_one, ofAsymptotic_eq_cast hw hloop h₀ h₁ (fun q ↦ by rw [cutHeight_of_isEmpty])
      (cutLoops_zero hw hloop b).symm (cutLoops_last hw hloop b).symm, cast_cast, cast_rfl]
  | succ K ih =>
    have hm : cutLoops x y hw hloop b (Fin.last (K + 1)).castSucc =
        cylinderLoopAt hw hloop (b (Fin.last K)) := by
      rw [← Fin.succ_last, ← Fin.succ_castSucc, cutLoops_castSucc_succ]
    rw [ofAsymptotic_eq_trans hw hloop h₀ h₁ (b (Fin.last K))]
    refine Eq.trans ?_ (congrArg (cast _ _) (chain_succ (k := K + 1) _ _).symm)
    refine Eq.trans ?_ (cast_trans _ hm _ _ _).symm
    refine congrArg₂ trans ?_ ?_
    · -- The part below `b K` is cut at the first `K` heights by the induction hypothesis.
      rw [ih (b := fun j ↦ b j.castSucc) _ _ _ _ (hb.comp Fin.strictMono_castSucc.monotone)]
      refine cast_chain_eq_of_finCast (k := K + 1) (m := K + 1)
        (f := fun i ↦ cutLoops x y hw hloop b i.castSucc) rfl (fun j ↦ ?_) (fun i ↦ ?_) _ _ _ _
      · induction j using Fin.cases with
        | zero => simp
        | succ j =>
          induction j using Fin.lastCases with
          | last => rw [Fin.succ_last, cutLoops_last, Fin.cast_eq_self, hm]
          | cast j =>
            rw [cutLoops_castSucc_succ, Fin.cast_eq_self, ← Fin.succ_castSucc,
              cutLoops_castSucc_succ]
            exact cylinderLoopAt_congr _ _ _ _ fun t ↦ by
              dsimp only
              rw [min_eq_left (hb (Fin.le_last _))]
      · exact ofAsymptotic_eq_cast _ _ _ _ (fun q ↦ by
          simp only [Fin.cast_eq_self, min_cutHeight_castSucc hb]) _ _
    · -- The part above `b K` is the last piece.
      exact ofAsymptotic_eq_cast _ _ _ _ (fun q ↦ by rw [cutHeight_last]) hm _

end SymplecticGeometry.CylinderClass
