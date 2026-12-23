/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Topology.Homotopy.Homotopic.With
public import TauCeti.Topology.Instances.AddCircle.UnitInterval
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Homotopies as paths of maps

When `Y` and `X` form a locally compact pair (for instance, when `Y` is locally compact), a
homotopy `F` from `f₀` to `f₁ : C(Y, X)` is the same as a path from `f₀` to `f₁` in `C(Y, X)`,
with the compact-open topology: one way is Mathlib's `ContinuousMap.Homotopy.curry`, the other
Tau Ceti's `Path.toHomotopyWith`. A homotopy from a map to itself is then a loop of maps, that is,
a generalized loop of dimension one in `C(Y, X)` through Mathlib's `genLoopEquivOfUnique`, and so
gives an element of the fundamental group of `C(Y, X)` at `f`. For any `Y`, such a homotopy
closes up to a single map out of `AddCircle p × Y`
(`ContinuousMap.Homotopy.exists_apply_ofUnitInterval_eq`), as Tau Ceti's
`GenLoop.exists_unitAddCircle_apply_eq` does for generalized loops.

## Main declarations

* `ContinuousMap.Homotopy.equivPath`: `Homotopy f₀ f₁ ≃ Path f₀ f₁`, `F ↦ (t ↦ F (t, ·))`.
* `ContinuousMap.Homotopy.equivGenLoop`: `Homotopy f f ≃ Ω^ (Fin 1) C(Y, X) f`.
* `ContinuousMap.Homotopy.toHomotopyGroup`: the class in `HomotopyGroup (Fin 1) C(Y, X) f` of a
  homotopy from `f` to itself; every element of that group arises so
  (`ContinuousMap.Homotopy.toHomotopyGroup_surjective`).
* `ContinuousMap.Homotopy.exists_apply_ofUnitInterval_eq`: a homotopy from a map to itself is traced
  by a map out of `AddCircle p × Y`.
-/

public section

noncomputable section

open scoped unitInterval Topology.Homotopy

namespace ContinuousMap.Homotopy

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] [LocallyCompactPair Y X]

/-- **Homotopies are paths of maps.** When `Y` and `X` form a locally compact pair, a homotopy `F`
from `f₀` to `f₁ : C(Y, X)` is the same as the path `t ↦ F (t, ·)` from `f₀` to `f₁` in
`C(Y, X)`. -/
def equivPath {f₀ f₁ : C(Y, X)} : Homotopy f₀ f₁ ≃ Path f₀ f₁ where
  toFun F := ⟨F.curry, F.curry_zero, F.curry_one⟩
  invFun p := (p.toHomotopyWith (P := fun _ ↦ True) fun _ ↦ trivial).toHomotopy
  left_inv F := by ext; simp [curry_apply]
  right_inv p := by ext; simp [curry_apply]

@[simp]
theorem equivPath_apply {f₀ f₁ : C(Y, X)} (F : Homotopy f₀ f₁) (t : I) (y : Y) :
    equivPath F t y = F (t, y) :=
  (rfl)

@[simp]
theorem equivPath_symm_apply {f₀ f₁ : C(Y, X)} (p : Path f₀ f₁) (q : I × Y) :
    equivPath.symm p q = p q.1 q.2 :=
  Path.toHomotopyWith_apply p _ q

variable {f : C(Y, X)}

/-- **Homotopies from a map to itself are loops of maps.** When `Y` and `X` form a locally compact
pair, a homotopy `F` from `f : C(Y, X)` to itself is the same as the generalized loop
`v ↦ F (v 0, ·)` of dimension one in `C(Y, X)` at `f`. -/
def equivGenLoop : Homotopy f f ≃ Ω^ (Fin 1) C(Y, X) f :=
  equivPath.trans (genLoopEquivOfUnique (Fin 1)).symm

@[simp]
theorem equivGenLoop_apply (F : Homotopy f f) (v : Fin 1 → I) (y : Y) :
    equivGenLoop F v y = F (v 0, y) :=
  (rfl)

@[simp]
theorem equivGenLoop_symm_apply (p : Ω^ (Fin 1) C(Y, X) f) (q : I × Y) :
    equivGenLoop.symm p q = p (fun _ ↦ q.1) q.2 :=
  equivPath_symm_apply _ q

/-- The element of the fundamental group of `C(Y, X)` at `f` given by a homotopy `F` from `f` to
itself: the class of the loop of maps `t ↦ F (t, ·)`. -/
def toHomotopyGroup (F : Homotopy f f) : HomotopyGroup (Fin 1) C(Y, X) f :=
  ⟦equivGenLoop F⟧

theorem toHomotopyGroup_def (F : Homotopy f f) : F.toHomotopyGroup = ⟦equivGenLoop F⟧ :=
  (rfl)

/-- Every element of the fundamental group of `C(Y, X)` at `f`, when `Y` and `X` form a locally
compact pair, is the class of a homotopy from `f` to itself. -/
theorem toHomotopyGroup_surjective :
    Function.Surjective (toHomotopyGroup : Homotopy f f → HomotopyGroup (Fin 1) C(Y, X) f) := by
  intro a
  induction a using Quotient.inductionOn with | h p =>
  exact ⟨equivGenLoop.symm p, by rw [toHomotopyGroup_def, Equiv.apply_symm_apply]⟩

omit [LocallyCompactPair Y X] in
/-- **A homotopy from a map to itself closes up to a map out of a circle.** For a homotopy `w`
from `f₀ : C(Y, X)` to itself, there is a map `f : AddCircle p × Y → X` with
`f ([s], t) = w (s, t)`, the homotopy parameter as first coordinate. -/
theorem exists_apply_ofUnitInterval_eq {p : ℝ} [Fact (0 < p)]
    {f₀ : C(Y, X)} (w : Homotopy f₀ f₀) :
    ∃ f : C(AddCircle p × Y, X),
      ∀ (s : I) (t : Y), f (AddCircle.ofUnitInterval p s, t) = w (s, t) := by
  -- `ofUnitInterval p × id` is proper and onto, so a quotient map, and `w` is constant on its
  -- fibres because `w (0, t) = w (1, t)`.
  have hq : IsProperMap (AddCircle.ofUnitInterval p) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨(AddCircle.ofUnitInterval p).continuous, (AddCircle.ofUnitInterval p).continuous.isClosedMap,
        fun _ ↦ (isClosed_singleton.preimage (AddCircle.ofUnitInterval p).continuous).isCompact⟩
  have hQ : Topology.IsQuotientMap ((AddCircle.ofUnitInterval p).prodMap (ContinuousMap.id Y)) :=
    (hq.prodMap (isProperMap_id (X := Y))).isClosedMap.isQuotientMap
      (by fun_prop) ((AddCircle.surjective_ofUnitInterval (p := p)).prodMap Function.surjective_id)
  have hF : Function.FactorsThrough w.toContinuousMap
      ((AddCircle.ofUnitInterval p).prodMap (ContinuousMap.id Y)) := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [ContinuousMap.prodMap_apply, Prod.map, Prod.mk.injEq, ContinuousMap.id_apply] at h
    obtain ⟨h1, rfl⟩ := h
    rcases AddCircle.ofUnitInterval_eq_ofUnitInterval_iff.1 h1 with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact ⟨hQ.lift _ hF, fun s t ↦ DFunLike.congr_fun (hQ.lift_comp _ hF) (s, t)⟩

end ContinuousMap.Homotopy

end
