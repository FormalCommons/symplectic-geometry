/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.Homotopy.AddCircle
import SymplecticGeometry.Topology.Homotopy.Path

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
  homotopy from a map `f₀ : C(Y, X)` to itself closes up to a single map out of `AddCircle p × Y`
  (`ContinuousMap.Homotopy.exists_apply_ofUnitInterval_eq`), as Tau Ceti's
  `GenLoop.exists_unitAddCircle_apply_eq` does for generalized loops. The rest of that proof, the
  descent of the homotopy along `ofUnitInterval p × id`, adapts the descent along
  `AddCircle.ofUnitInterval` in the proof of Tau Ceti's
  `ContinuousMap.nullhomotopic_iff_homotopic_refl`.
* `AddCircle.homotopic_id_of_apply_coe_eq`: for a continuous `ρ : ℝ → ℝ` fixing `0` and
  `1`, a circle map `[t] ↦ [ρ (fract t)]` of `AddCircle 1` is homotopic to the identity, by the
  straight-line homotopy from `s` to `ρ s` on `[0, 1]`, closed up to the circle.

## Main definitions

* `Path.toAddCircle`: a loop at `x`, read as a map from `AddCircle p`.

## Main results

* `ContinuousMap.toLoop_comp`: `(f.comp g).toLoop = g.toLoop.map f.continuous`.
* `ContinuousMap.toLoop_toAddCircle`: the loop of `γ.toAddCircle p` is `γ`.
* `ContinuousMap.toAddCircle_toLoop`: a map `f : C(AddCircle p, X)` is recovered from its loop.
* `Path.Homotopic.toAddCircle`, `ContinuousMap.homotopic_of_homotopic_toLoop`: a homotopy of
  loops relative to their ends gives a free homotopy of circle maps.
* `AddCircle.isQuotientMap_prodMap_ofUnitInterval_id`: `ofUnitInterval p × id` is a quotient map.
* `ContinuousMap.Homotopy.exists_apply_ofUnitInterval_eq`: a homotopy from a map to itself is
  traced by a map out of `AddCircle p × Y`.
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

end AddCircle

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

namespace ContinuousMap.Homotopy

/-- **A homotopy from a map to itself closes up to a map out of a circle.** For a homotopy `w`
from `f₀ : C(Y, X)` to itself, there is a map `f : AddCircle p × Y → X` with
`f ([s], t) = w (s, t)`, the homotopy parameter as first coordinate. -/
theorem exists_apply_ofUnitInterval_eq [Fact (0 < p)] {f₀ : C(Y, X)} (w : Homotopy f₀ f₀) :
    ∃ f : C(AddCircle p × Y, X),
      ∀ (s : I) (t : Y), f (AddCircle.ofUnitInterval p s, t) = w (s, t) := by
  have hQ := AddCircle.isQuotientMap_prodMap_ofUnitInterval_id p Y
  have hF : Function.FactorsThrough w.toContinuousMap
      ((AddCircle.ofUnitInterval p).prodMap (ContinuousMap.id Y)) := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [ContinuousMap.prodMap_apply, Prod.map, Prod.mk.injEq, ContinuousMap.id_apply] at h
    obtain ⟨h1, rfl⟩ := h
    rcases AddCircle.ofUnitInterval_eq_ofUnitInterval_iff.1 h1 with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact ⟨hQ.lift _ hF, fun s t ↦ DFunLike.congr_fun (hQ.lift_comp _ hF) (s, t)⟩

end ContinuousMap.Homotopy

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
  obtain ⟨F, hF⟩ := w.exists_apply_ofUnitInterval_eq (p := 1)
  refine ⟨{ toFun := fun p ↦ F (p.2, p.1)
            continuous_toFun := by fun_prop
            map_zero_left := fun a ↦ ?_
            map_one_left := fun a ↦ ?_ }⟩
  · obtain ⟨s, rfl⟩ := surjective_ofUnitInterval (p := 1) a
    rw [hF, hw]
    simp [ofUnitInterval_apply]
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    have ht : (t : AddCircle (1 : ℝ)) =
        ofUnitInterval 1 ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ := by
      simp [ofUnitInterval_apply]
    dsimp only
    rw [hg, ht, hF, hw]
    simp

end AddCircle
