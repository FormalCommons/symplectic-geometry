/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.Homotopy.AddCircle
import SymplecticGeometry.Topology.Homotopy.Path
import TauCeti.Algebra.Order.Floor.Ring

/-!
# Loops and maps from `AddCircle p`

Tau Ceti reads a map `f : C(AddCircle p, X)` as the loop `f.toLoop`, `t ↦ f (t * p)`, at `f 0`.
This file adds the inverse construction and the behaviour of `toLoop` under composition.

* `ContinuousMap.toLoop_comp`: the loop of `f ∘ g` is the image under `f` of the loop of `g`.
* `Path.toAddCircle p γ`, for `0 < p`: a loop `γ` at `x` read as a map from `AddCircle p`, sending
  `t * p` to `γ t`. It is Tau Ceti's `Path.toCircle` composed with Mathlib's
  `AddCircle.homeomorphCircle`, and `ContinuousMap.toLoop_toAddCircle` and
  `ContinuousMap.toAddCircle_toLoop` show that it is inverse to `toLoop`. The lemmas follow
  Tau Ceti's `Path.toCircle_refl` and `ContinuousMap.toBasedLoop_toCircle`, which do the same
  for `Circle`.
* `Path.Homotopic.toAddCircle`: loops homotopic relative to their ends give freely homotopic
  circle maps, by `Path.Homotopic.toCircle` composed with `AddCircle.homeomorphCircle`. Hence
  circle maps whose loops, read at a common point, are homotopic are themselves homotopic
  (`ContinuousMap.homotopic_of_homotopic_toLoop`).
* `AddCircle.isQuotientMap_prodMap_ofUnitInterval_id`: for every space `Y`, the map
  `ofUnitInterval p × id` from `I × Y` onto `AddCircle p × Y` is a quotient map, as a proper
  surjection. Tau Ceti's `TauCeti.isQuotientMap_prodMap_id_circleLoop` proves the same for the
  parametrization `circleLoop` of the circle in `ℝ²`, and its proof is adapted here. Through it a
  map out of `I × Y` that agrees at `(0, y)` and `(1, y)` descends to `AddCircle p × Y`
  (`ContinuousMap.liftAddCircle`); applied to a homotopy from a map `f₀ : C(Y, X)` to itself,
  this closes it up to a single map out of `AddCircle p × Y`, as Tau Ceti's
  `GenLoop.exists_unitAddCircle_apply_eq` does for generalized loops. The descent adapts the
  descent along `AddCircle.ofUnitInterval` in the proof of Tau Ceti's
  `ContinuousMap.nullhomotopic_iff_homotopic_refl`. At period `1`, when `G` agrees on `I × Y`
  with a map of period one in `t`, the descent is that map at every real `t`
  (`ContinuousMap.liftAddCircle_one_apply_coe_of_periodic`).
* `AddCircle.homotopic_id_of_apply_coe_eq`: for a continuous `ρ : ℝ → ℝ` fixing `0` and
  `1`, a circle map `[t] ↦ [ρ (fract t)]` of `AddCircle 1` is homotopic to the identity, by the
  straight-line homotopy from `s` to `ρ s` on `[0, 1]`, closed up to the circle.
* `Function.Periodic.toAddCircle`: a continuous `p`-periodic map `γ : ℝ → X` read as a map from
  `AddCircle p`; its loop under `toLoop` is Tau Ceti's `Function.Periodic.loop` of `γ` at `0`
  (`Function.Periodic.toLoop_toAddCircle_apply`).

## Main definitions

* `Path.toAddCircle`: a loop at `x`, read as a map from `AddCircle p`.
* `ContinuousMap.liftAddCircle`: a map out of `I × Y` that agrees at the two ends of `I`, descended
  to `AddCircle p × Y`.
* `Function.Periodic.toAddCircle`: a continuous periodic map, read as a map from `AddCircle p`.

## Main results

* `ContinuousMap.toLoop_comp`: `(f.comp g).toLoop = g.toLoop.map f.continuous`.
* `ContinuousMap.toLoop_toAddCircle`: the loop of `γ.toAddCircle p` is `γ`.
* `ContinuousMap.toAddCircle_toLoop`: a map `f : C(AddCircle p, X)` is recovered from its loop.
* `Path.Homotopic.toAddCircle`, `ContinuousMap.homotopic_of_homotopic_toLoop`: a homotopy of
  loops relative to their ends gives a free homotopy of circle maps.
* `AddCircle.isQuotientMap_prodMap_ofUnitInterval_id`: `ofUnitInterval p × id` is a quotient map.
* `AddCircle.homotopic_id_of_apply_coe_eq`: a circle map `[t] ↦ [ρ (fract t)]` is homotopic to the
  identity.
-/

public section

noncomputable section

open scoped unitInterval

variable {p : ℝ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace AddCircle

variable [Fact (0 < p)]

variable (p Y) in
/-- For a positive period, `ofUnitInterval p × id : I × Y → AddCircle p × Y` is a quotient map,
for every space `Y`: it is onto, and proper as a product of proper maps. So a map out of `I × Y`
that takes the same value at `(0, y)` and `(1, y)`, for every `y`, descends to
`AddCircle p × Y`. -/
theorem isQuotientMap_prodMap_ofUnitInterval_id :
    Topology.IsQuotientMap ((ofUnitInterval p).prodMap (ContinuousMap.id Y)) :=
  ((ofUnitInterval p).continuous.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
    (by fun_prop) (surjective_ofUnitInterval.prodMap Function.surjective_id)

omit [TopologicalSpace X] in
/-- A map out of `I × Y` that takes the same value at `(0, y)` and `(1, y)`, for every `y`,
factors through `ofUnitInterval p × id : I × Y → AddCircle p × Y`. -/
theorem factorsThrough_prodMap_ofUnitInterval_id {G : I × Y → X}
    (hG : ∀ y, G (0, y) = G (1, y)) :
    Function.FactorsThrough G ((ofUnitInterval p).prodMap (ContinuousMap.id Y)) := by
  rintro ⟨s, y⟩ ⟨s', y'⟩ h
  simp only [ContinuousMap.prodMap_apply, Prod.map, Prod.mk.injEq, ContinuousMap.id_apply] at h
  obtain ⟨h1, rfl⟩ := h
  rcases ofUnitInterval_eq_ofUnitInterval_iff.1 h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hG y
  · exact (hG y).symm

end AddCircle

namespace ContinuousMap

variable [Fact (0 < p)]

variable (p) in
/-- A map `G : C(I × Y, X)` with `G (0, y) = G (1, y)` for every `y`, descended to
`AddCircle p × Y`: it sends `(t * p, y)` to `G (t, y)`. -/
def liftAddCircle (G : C(I × Y, X)) (hG : ∀ y, G (0, y) = G (1, y)) :
    C(AddCircle p × Y, X) :=
  (AddCircle.isQuotientMap_prodMap_ofUnitInterval_id p Y).lift G
    (AddCircle.factorsThrough_prodMap_ofUnitInterval_id hG)

theorem liftAddCircle_def (G : C(I × Y, X)) (hG : ∀ y, G (0, y) = G (1, y)) :
    G.liftAddCircle p hG = (AddCircle.isQuotientMap_prodMap_ofUnitInterval_id p Y).lift G
      (AddCircle.factorsThrough_prodMap_ofUnitInterval_id hG) :=
  (rfl)

/-- The map `G.liftAddCircle p hG` sends `(t * p, y)` to `G (t, y)`. -/
@[simp]
theorem liftAddCircle_apply_mul (G : C(I × Y, X)) (hG : ∀ y, G (0, y) = G (1, y)) (t : I)
    (y : Y) : G.liftAddCircle p hG (((t * p : ℝ) : AddCircle p), y) = G (t, y) := by
  rw [liftAddCircle_def, ← AddCircle.ofUnitInterval_apply]
  exact DFunLike.congr_fun ((AddCircle.isQuotientMap_prodMap_ofUnitInterval_id p Y).lift_comp G
    (AddCircle.factorsThrough_prodMap_ofUnitInterval_id hG)) (t, y)

/-- The map `G.liftAddCircle p hG` sends `(ofUnitInterval p t, y)` to `G (t, y)`. -/
theorem liftAddCircle_apply_ofUnitInterval (G : C(I × Y, X)) (hG : ∀ y, G (0, y) = G (1, y))
    (t : I) (y : Y) : G.liftAddCircle p hG (AddCircle.ofUnitInterval p t, y) = G (t, y) := by
  rw [AddCircle.ofUnitInterval_apply, liftAddCircle_apply_mul]

/-- At period `1`, the map `G.liftAddCircle 1 hG` sends `(t, y)` to `G (t, y)`. -/
@[simp]
theorem liftAddCircle_one_apply_coe (G : C(I × Y, X)) (hG : ∀ y, G (0, y) = G (1, y)) (t : I)
    (y : Y) : G.liftAddCircle 1 hG (((t : ℝ) : AddCircle (1 : ℝ)), y) = G (t, y) := by
  simpa using G.liftAddCircle_apply_mul (p := 1) hG t y

/-- At period `1`, if `G` agrees on `I × Y` with a map `g` of period one in its first variable,
then `G.liftAddCircle 1 hG` sends `(t, y)` to `g t y` for every `t : ℝ`, not only for
`t ∈ [0, 1]`. -/
theorem liftAddCircle_one_apply_coe_of_periodic (G : C(I × Y, X))
    (hG : ∀ y, G (0, y) = G (1, y)) {g : ℝ → Y → X} (hg : ∀ t y, g (t + 1) y = g t y)
    (hGg : ∀ (t : I) y, G (t, y) = g t y) (t : ℝ) (y : Y) :
    G.liftAddCircle 1 hG ((t : AddCircle (1 : ℝ)), y) = g t y := by
  have h := G.liftAddCircle_one_apply_coe hG
    ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ y
  rw [AddCircle.coe_fract] at h
  rw [h, hGg]
  exact Function.Periodic.apply_fract (f := fun t ↦ g t y) (fun t ↦ hg t y) t

end ContinuousMap

namespace ContinuousMap

/-- The loop of `f ∘ g` is the image under `f` of the loop of `g`. -/
theorem toLoop_comp (f : C(X, Y)) (g : C(AddCircle p, X)) :
    (f.comp g).toLoop = g.toLoop.map f.continuous := by
  ext t
  exact (toLoop_apply _ t).trans (by simp)

end ContinuousMap

namespace Path

variable [Fact (0 < p)] {x : X}

variable (p) in
/-- A loop `γ` at `x`, read as a map from the circle `AddCircle p`: the point `t * p`, for
`t ∈ [0, 1]`, goes to `γ t`. -/
def toAddCircle (γ : Path x x) : C(AddCircle p, X) :=
  γ.toCircle.comp (AddCircle.homeomorphCircle (Fact.out : 0 < p).ne').toContinuousMap

theorem toAddCircle_def (γ : Path x x) :
    γ.toAddCircle p =
      γ.toCircle.comp (AddCircle.homeomorphCircle (Fact.out : 0 < p).ne').toContinuousMap :=
  (rfl)

/-- The point `t * p` of the circle goes to `γ t`. -/
@[simp]
theorem toAddCircle_apply_mul (γ : Path x x) (t : I) :
    γ.toAddCircle p ((t * p : ℝ) : AddCircle p) = γ t := by
  have hp : (p : ℝ) ≠ 0 := (Fact.out : 0 < p).ne'
  rw [toAddCircle_def, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    show 2 * Real.pi / p * (t * p) = 2 * Real.pi * t by field_simp, γ.toCircle_exp]

/-- The point `s ∈ [0, p)` of the circle goes to `γ (s / p)`. -/
theorem toAddCircle_coe_of_mem_Ico (γ : Path x x) {s : ℝ} (hs : s ∈ Set.Ico 0 p) :
    γ.toAddCircle p (s : AddCircle p) = γ.extend (s / p) := by
  have hp : 0 < p := Fact.out
  have ht : s / p ∈ I := ⟨div_nonneg hs.1 hp.le, (div_le_one hp).2 hs.2.le⟩
  have h := γ.toAddCircle_apply_mul (p := p) ⟨s / p, ht⟩
  rw [← γ.extend_extends', div_mul_cancel₀ _ hp.ne'] at h
  exact h

/-- On the circle, `γ.toAddCircle p` is `s ↦ γ (s / p)` on `[0, p)`, descended to `AddCircle p`. -/
theorem coe_toAddCircle (γ : Path x x) :
    ⇑(γ.toAddCircle p) = AddCircle.liftIco p 0 fun s ↦ γ.extend (s / p) := by
  funext θ
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Set.Ico 0 p, (s : AddCircle p) = θ :=
    ⟨_, by simpa using (AddCircle.equivIco p 0 θ).property, AddCircle.coe_equivIco⟩
  rw [toAddCircle_coe_of_mem_Ico _ hs, AddCircle.liftIco_zero_coe_apply hs]

/-- The base point `0` of the circle goes to the base point of the loop. -/
@[simp]
theorem toAddCircle_zero (γ : Path x x) : γ.toAddCircle p 0 = x := by
  simpa using γ.toAddCircle_apply_mul (p := p) 0

/-- The constant loop at `x` is the constant map from the circle. -/
@[simp]
theorem toAddCircle_refl (x : X) :
    (Path.refl x).toAddCircle p = ContinuousMap.const (AddCircle p) x := by
  ext θ
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  simp

/-- Changing the base point of a loop by an equality does not change its circle map. -/
@[simp]
theorem toAddCircle_cast (γ : Path x x) {y : X} (h₀ h₁ : y = x) :
    (γ.cast h₀ h₁).toAddCircle p = γ.toAddCircle p := by
  ext θ
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  rw [AddCircle.ofUnitInterval_apply, toAddCircle_apply_mul, toAddCircle_apply_mul, cast_coe]

/-- **Homotopic loops give homotopic circle maps.** If two loops at `x` are homotopic relative to
their endpoints, their circle maps are freely homotopic. -/
theorem Homotopic.toAddCircle {γ γ' : Path x x} (h : γ.Homotopic γ') :
    (γ.toAddCircle p).Homotopic (γ'.toAddCircle p) := by
  rw [toAddCircle_def, toAddCircle_def]
  exact h.toCircle.comp (.refl _)

end Path

namespace ContinuousMap

variable [Fact (0 < p)] {x : X}

/-- **Every loop is the loop of a circle map.** The loop of `γ.toAddCircle p` is `γ`, read at `x`
through `γ.toAddCircle p 0 = x`. -/
theorem toLoop_toAddCircle (γ : Path x x) :
    (γ.toAddCircle p).toLoop = γ.cast γ.toAddCircle_zero γ.toAddCircle_zero := by
  ext t
  simp

/-- A map from the circle is recovered from its loop by `Path.toAddCircle`. -/
@[simp]
theorem toAddCircle_toLoop (f : C(AddCircle p, X)) : f.toLoop.toAddCircle p = f := by
  ext θ
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  simp

/-- **Circle maps with homotopic loops are homotopic.** If `f` and `g` both send `0` to `x`, and
their loops, read at `x`, are homotopic relative to their endpoints, then `f` and `g` are freely
homotopic. -/
theorem homotopic_of_homotopic_toLoop {f g : C(AddCircle p, X)} (hf : f 0 = x) (hg : g 0 = x)
    (h : (f.toLoop.cast hf.symm hf.symm).Homotopic (g.toLoop.cast hg.symm hg.symm)) :
    f.Homotopic g := by
  simpa using h.toAddCircle (p := p)

end ContinuousMap

namespace AddCircle

/-- **Reading the circle through an endpoint-fixing map of `[0, 1]` is homotopic to the
identity.** Let `ρ : ℝ → ℝ` be continuous with `ρ 0 = 0` and `ρ 1 = 1`. Then a circle map `g` of
`AddCircle 1` with `g [t] = [ρ (fract t)]` for every `t : ℝ` is homotopic to the identity. -/
theorem homotopic_id_of_apply_coe_eq {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ₀ : ρ 0 = 0)
    (hρ₁ : ρ 1 = 1) {g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))}
    (hg : ∀ t : ℝ, g t = (ρ (Int.fract t) : AddCircle (1 : ℝ))) :
    (ContinuousMap.id _).Homotopic g := by
  -- The straight-line homotopy from `s` to `ρ s` on `[0, 1]`, which fixes both ends, read
  -- in the circle, with the coordinate `s` of the circle as the parameter of `w`.
  let w : ContinuousMap.Homotopy (ContinuousMap.const I (0 : AddCircle (1 : ℝ)))
      (ContinuousMap.const I 0) :=
    { toFun := fun p ↦ (((1 - p.2 : ℝ) * p.1 + p.2 * ρ p.1 : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := by fun_prop
      map_zero_left := fun r ↦ by simp [hρ₀]
      map_one_left := fun r ↦ by simp [hρ₁, AddCircle.coe_period] }
  have hw (p : I × I) :
      w p = (((1 - p.2 : ℝ) * p.1 + p.2 * ρ p.1 : ℝ) : AddCircle (1 : ℝ)) := rfl
  -- `F` traces `w` with the circle coordinate first; the homotopy swaps the two coordinates.
  let F := w.toContinuousMap.liftAddCircle 1 (by simp)
  refine ⟨{ toFun := fun p ↦ F (p.2, p.1)
            continuous_toFun := by fun_prop
            map_zero_left := fun a ↦ ?_
            map_one_left := fun a ↦ ?_ }⟩
  · obtain ⟨s, rfl⟩ := surjective_ofUnitInterval (p := 1) a
    simp [F, ofUnitInterval_apply, hw]
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    have ht : (t : AddCircle (1 : ℝ)) =
        ofUnitInterval 1 ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ := by
      simp [ofUnitInterval_apply]
    dsimp only
    rw [hg, ht]
    simp only [F]
    rw [ContinuousMap.liftAddCircle_apply_ofUnitInterval,
      ContinuousMap.Homotopy.coe_toContinuousMap, hw]
    simp

end AddCircle

namespace Function.Periodic

variable {γ : ℝ → X}

/-- A continuous `p`-periodic map `γ : ℝ → X`, read as a map from the circle `AddCircle p`: the
class of `t` goes to `γ t`. -/
def toAddCircle (hp : Periodic γ p) (hγ : Continuous γ) : C(AddCircle p, X) :=
  ⟨hp.lift, hγ.quotient_liftOn' _⟩

theorem toAddCircle_def (hp : Periodic γ p) (hγ : Continuous γ) :
    hp.toAddCircle hγ = ⟨hp.lift, hγ.quotient_liftOn' _⟩ :=
  (rfl)

/-- The class of `t` goes to `γ t`. -/
@[simp]
theorem toAddCircle_coe (hp : Periodic γ p) (hγ : Continuous γ) (t : ℝ) :
    hp.toAddCircle hγ t = γ t :=
  hp.lift_coe t

/-- The loop of `hp.toAddCircle hγ`, read on the unit interval by `ContinuousMap.toLoop`, is the
loop `hp.loop hγ 0` that `γ` traces over the period `[0, p]`. -/
theorem toLoop_toAddCircle_apply (hp : Periodic γ p) (hγ : Continuous γ) (t : I) :
    (hp.toAddCircle hγ).toLoop t = hp.loop hγ 0 t := by
  rw [ContinuousMap.toLoop_apply, toAddCircle_coe, loop_apply, zero_add]

end Function.Periodic
