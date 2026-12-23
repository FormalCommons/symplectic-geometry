/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
public import SymplecticGeometry.Topology.Homotopy.Curry
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport

/-!
# Transport of raw caps along self-cylinders depends only on their class

Let `γ` be a loop in `X` and `F` a free homotopy of loops from `γ` to itself. Tau Ceti carries a
raw cap `D` of `γ` along `F` (`TauCeti.Floer.RawCap.transportAlong`). Read on the circle
(`ContinuousMap.HomotopyWith.toAddCircleHomotopy`), `F` is a loop in the space
`C(AddCircle 1, X)` of free loops, so it has a class in the fundamental group of that space
(`ContinuousMap.Homotopy.toHomotopyGroup`). This file shows that the transport depends only on
this class.

## Main results

* `TauCeti.Floer.RawCap.transportAlong_eq_of_toHomotopyGroup_eq`: for free homotopies `F` and
  `F'` of a loop `γ` to itself whose loops of circle maps have the same class in `π₁` of the free
  loop space, `transportAlong F D = transportAlong F' D` for every raw cap `D` of `γ`. The case
  of the constant loop at `m` is `hf := Path.toAddCircle_refl m`.

## Proof

Equal classes give a homotopy, rel the boundary, between the two loops of circle maps. For each
value `μ` of its homotopy parameter, it gives a free homotopy of loops from `γ` to itself, with
the circle as the loop coordinate. These free homotopies form a continuous family that runs from
`F` to `F'`, along which Tau Ceti's `TauCeti.Floer.RawCap.transportAlong_eq_of_continuous` keeps
the transport constant.
-/

public section

open ContinuousMap
open scoped Topology.Homotopy unitInterval

namespace TauCeti.Floer.RawCap

variable {X : Type*} [TopologicalSpace X]

/-- **Transport depends only on the class of the cylinder in the fundamental group of the free
loop space.** Let `F` and `F'` be free homotopies of a loop `γ` at `x` to itself. Read on the
circle, each is a loop at `γ.toAddCircle 1` in `C(AddCircle 1, X)`, written here at a map `f`
equal to it. If these two loops have the same class in `π₁(C(AddCircle 1, X), f)`, then carrying
any raw cap of `γ` along `F` gives the same raw cap as carrying it along `F'`. For `γ` the
constant loop at `m`, take for `f` the constant map at `m` and for `hf` `Path.toAddCircle_refl m`.
-/
theorem transportAlong_eq_of_toHomotopyGroup_eq {x : X} {γ : Ω X x}
    {f : C(AddCircle (1 : ℝ), X)} (hf : γ.toAddCircle 1 = f)
    {F F' : HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1}
    (h : ((F.toAddCircleHomotopy 1).cast hf hf).toHomotopyGroup =
      ((F'.toAddCircleHomotopy 1).cast hf hf).toHomotopyGroup)
    (D : RawCap γ) : transportAlong F D = transportAlong F' D := by
  rw [Homotopy.toHomotopyGroup_def, Homotopy.toHomotopyGroup_def] at h
  obtain ⟨H⟩ := Quotient.exact h
  -- `H` is a homotopy rel boundary from the loop of circle maps of `F` to that of `F'`. For each
  -- value `μ` of its parameter, with the time `s` of the loop and the point `t` of the circle as
  -- loop coordinate, it is a free homotopy of loops from `γ` to itself.
  have hH₀ (s t : I) : H (0, fun _ ↦ s) ((t : ℝ) : AddCircle (1 : ℝ)) = F (s, t) := by
    simpa using F.toAddCircleHomotopy_apply_mul (p := 1) s t
  have hH₁ (s t : I) : H (1, fun _ ↦ s) ((t : ℝ) : AddCircle (1 : ℝ)) = F' (s, t) := by
    simpa using F'.toAddCircleHomotopy_apply_mul (p := 1) s t
  have hHb (μ : I) {s : I} (hs : s = 0 ∨ s = 1) (t : I) :
      H (μ, fun _ ↦ s) ((t : ℝ) : AddCircle (1 : ℝ)) = γ t := by
    rw [H.eq_fst μ ⟨0, hs⟩]
    rcases hs with rfl | rfl <;> simpa [← hf] using γ.toAddCircle_apply_mul (p := 1) t
  let Φ : I → HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1 := fun μ ↦
    { toFun := fun q ↦ H (μ, fun _ ↦ q.1) ((q.2 : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := by fun_prop
      map_zero_left := hHb μ (.inl rfl)
      map_one_left := hHb μ (.inr rfl)
      prop' := fun s ↦ by simp [AddCircle.coe_period (p := (1 : ℝ))] }
  have hΦ (μ : I) (q : I × I) : Φ μ q = H (μ, fun _ ↦ q.1) ((q.2 : ℝ) : AddCircle (1 : ℝ)) :=
    (rfl)
  have h₀ : Φ 0 = F := HomotopyWith.ext fun q ↦ by rw [hΦ, hH₀]
  have h₁ : Φ 1 = F' := HomotopyWith.ext fun q ↦ by rw [hΦ, hH₁]
  rw [← h₀, ← h₁]
  exact transportAlong_eq_of_continuous Φ (by simp only [hΦ]; fun_prop) D

end TauCeti.Floer.RawCap

end
