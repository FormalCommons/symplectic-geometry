/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.AsymptoticCylinder
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# The loop at height `0` of a free homotopy traced along an end

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Symplectic/Floer/Cap/Asymptotic/Area.lean`, as of the commit `ee9a02b7a0`, the
version of Tau Ceti that the library is pinned to. It contains two lemmas of that file:
`TauCeti.Floer.ConvergentEnd.apply_sigmoid`, which reads a free homotopy of loops traced by a
cylinder `u` along `[0, ∞)` at the sigmoid of a height, and
`TauCeti.Floer.ConvergentEnd.apply_zero_eq`, which says that the loop at which such a homotopy
starts is the loop of `u` at height `0`.

They are stated under their Tau Ceti names and namespace, with Tau Ceti's variables, statements,
proofs and docstrings; of Tau Ceti's imports, only those these lemmas need are kept, and of its
variables, only those they use, and of its `open` lines, only the namespaces they use. The one
other change is that the lemmas are public, where Tau Ceti's are `private`, since
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/EndArea.lean` uses the second. Tau Ceti's
file adds no docstring to the first. A move of Tau Ceti keeps this file while Tau Ceti keeps the
lemmas `private`; once Tau Ceti makes them public, the move deletes this file and moves their use
to Tau Ceti's lemmas.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the energy of cylinders.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the exponential convergence of Floer trajectories at their
  ends.
-/

public section

noncomputable section

namespace TauCeti.Floer

open Set Filter Function Real
open scoped Topology

variable {M : Type*} [TopologicalSpace M]

namespace ConvergentEnd

variable {u : ℝ × ℝ → M} {x y : M}
  {γ₀ : Path x x} {γ₁ : Path y y}
  {F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1}

theorem apply_sigmoid
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t)) (s : ℝ) (t : unitInterval) :
    F (unitInterval.sigmoid s, t) = u (max s 0, t) := by
  rw [hF _ t ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩, unitInterval.coe_sigmoid,
    Real.log_sigmoid_div_one_sub]

/-- The loop `γ₀` at which the free homotopy starts is the loop of `u` at height `0`. -/
theorem apply_zero_eq [T2Space M]
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t)) (t : unitInterval) :
    u (0, t) = γ₀ t := by
  have h := (F.continuous.tendsto (0, t)).comp
    (unitInterval.tendsto_sigmoid_atBot.prodMk_nhds (tendsto_const_nhds (x := t)))
  rw [F.apply_zero] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [eventually_le_atBot 0] with s hs
  simp [apply_sigmoid hF, max_eq_right hs]

end ConvergentEnd

end TauCeti.Floer

end
