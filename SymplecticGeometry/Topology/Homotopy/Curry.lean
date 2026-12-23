/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Topology.Homotopy.Homotopic.With

/-!
# Homotopies as paths of maps

When `Y` and `X` form a locally compact pair (for instance, when `Y` is locally compact), a
homotopy `F` from `f₀` to `f₁ : C(Y, X)` is the same as a path from `f₀` to `f₁` in `C(Y, X)`,
with the compact-open topology: one way is Mathlib's `ContinuousMap.Homotopy.curry`, the other
Tau Ceti's `Path.toHomotopyWith`. A homotopy from a map to itself is then a loop of maps, that is,
a generalized loop of dimension one in `C(Y, X)` through Mathlib's `genLoopEquivOfUnique`, and so
gives an element of the fundamental group of `C(Y, X)` at `f`.

## Main declarations

* `ContinuousMap.Homotopy.equivPath`: `Homotopy f₀ f₁ ≃ Path f₀ f₁`, `F ↦ (t ↦ F (t, ·))`.
* `ContinuousMap.Homotopy.equivGenLoop`: `Homotopy f f ≃ Ω^ (Fin 1) C(Y, X) f`.
* `ContinuousMap.Homotopy.toHomotopyGroup`: the class in `HomotopyGroup (Fin 1) C(Y, X) f` of a
  homotopy from `f` to itself; every element of that group arises so
  (`ContinuousMap.Homotopy.toHomotopyGroup_surjective`), and concatenation of homotopies is the
  product of the group, in Mathlib's order (`ContinuousMap.Homotopy.toHomotopyGroup_trans`).
-/

public section

noncomputable section

open scoped unitInterval Topology.Homotopy

namespace ContinuousMap.Homotopy

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- Casting the ends of a concatenation of homotopies casts the ends of each piece. -/
@[simp]
theorem cast_trans {f₀ f₁ f₂ g₀ g₁ g₂ : C(Y, X)} (F : Homotopy f₀ f₁) (G : Homotopy f₁ f₂)
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) (h₂ : f₂ = g₂) :
    (F.trans G).cast h₀ h₂ = (F.cast h₀ h₁).trans (G.cast h₁ h₂) := by
  ext
  simp [trans_apply]

/-- Casting the ends of a reversed homotopy reverses the homotopy with its ends cast. -/
@[simp]
theorem cast_symm {f₀ f₁ g₀ g₁ : C(Y, X)} (F : Homotopy f₀ f₁) (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) :
    F.symm.cast h₁ h₀ = (F.cast h₀ h₁).symm := by
  ext
  simp

variable [LocallyCompactPair Y X]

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

/-- The path of maps of a concatenation of homotopies is the concatenation of their paths. -/
@[simp]
theorem equivPath_trans {f₀ f₁ f₂ : C(Y, X)} (F : Homotopy f₀ f₁) (G : Homotopy f₁ f₂) :
    equivPath (F.trans G) = (equivPath F).trans (equivPath G) := by
  ext t y
  simp only [equivPath_apply, trans_apply, Path.trans_apply]
  split_ifs <;> simp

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

/-- Reading the generalized loop of a homotopy as a loop gives back its path of maps. -/
@[simp]
theorem genLoopEquivOfUnique_equivGenLoop (F : Homotopy f f) :
    genLoopEquivOfUnique (Fin 1) (equivGenLoop F) = equivPath F := by
  rw [equivGenLoop, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The element of the fundamental group of `C(Y, X)` at `f` given by a homotopy `F` from `f` to
itself: the class of the loop of maps `t ↦ F (t, ·)`. -/
def toHomotopyGroup (F : Homotopy f f) : HomotopyGroup (Fin 1) C(Y, X) f :=
  ⟦equivGenLoop F⟧

theorem toHomotopyGroup_def (F : Homotopy f f) : F.toHomotopyGroup = ⟦equivGenLoop F⟧ :=
  (rfl)

/-- **The class of a concatenation is the product of the classes.** In Mathlib's product on
`HomotopyGroup (Fin 1) C(Y, X) f`, `a * b` runs a representative of `b` first
(`HomotopyGroup.mul_spec`), so the class of `F.trans G` is `G.toHomotopyGroup * F.toHomotopyGroup`.
-/
@[simp]
theorem toHomotopyGroup_trans (F G : Homotopy f f) :
    (F.trans G).toHomotopyGroup = G.toHomotopyGroup * F.toHomotopyGroup := by
  rw [toHomotopyGroup_def, toHomotopyGroup_def, toHomotopyGroup_def]
  -- `mul_spec` is stated on the quotient of generalized loops that `HomotopyGroup` unfolds to.
  refine Eq.trans (congrArg _ ?_) (HomotopyGroup.mul_spec (i := 0)).symm
  apply (genLoopEquivOfUnique (Fin 1)).injective
  rw [Unique.eq_default (0 : Fin 1), HomotopyGroup.genLoopEquivOfUnique_transAt,
    genLoopEquivOfUnique_equivGenLoop, genLoopEquivOfUnique_equivGenLoop,
    genLoopEquivOfUnique_equivGenLoop, equivPath_trans]

/-- Every element of the fundamental group of `C(Y, X)` at `f`, when `Y` and `X` form a locally
compact pair, is the class of a homotopy from `f` to itself. -/
theorem toHomotopyGroup_surjective :
    Function.Surjective (toHomotopyGroup : Homotopy f f → HomotopyGroup (Fin 1) C(Y, X) f) := by
  intro a
  induction a using Quotient.inductionOn with | h p =>
  exact ⟨equivGenLoop.symm p, by rw [toHomotopyGroup_def, Equiv.apply_symm_apply]⟩

end ContinuousMap.Homotopy

end
