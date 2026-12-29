/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
import SymplecticGeometry.Geometry.RealAlgebraic.Semialgebraic.OMinimal
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.ModelTheory.OMinimal.Monotonicity
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import SymplecticGeometry.Topology.Constructions.FinOne

/-!
# Semialgebraic sets and functions of one variable

Two facts about semialgebraic data on the line, near the points to the right of a point `a : ℝ`.
Points of the line are written `![t] : Fin 1 → ℝ`, the coordinate space of Tau Ceti's
semialgebraic geometry.

* `TauCeti.IsSemialgebraic.eventually_nhdsGT_mem_or_notMem`: a semialgebraic subset of the line
  contains, or misses, every point `![t]` with `t > a` close enough to `a`.
* `TauCeti.IsSemialgebraicOn.eventually_continuousAt_nhdsGT`: a function of one variable that is
  semialgebraic on a set containing the points `![t]`, `t > a` close to `a`, is continuous at
  these points.

Both are Tau Ceti's theorems on the o-minimal structure of semialgebraic sets,
`TauCeti.OMinimalStructure.semialgebraic ℝ`: the first is
`TauCeti.OMinimalStructure.Definable.eventually_nhdsGT_or`, and the second follows, coordinate by
coordinate, from `TauCeti.OMinimalStructure.DefinableFunOn.finite_setOf_not_continuousAt`, a part
of the monotonicity theorem.

## References

* L. van den Dries, *Tame Topology and o-minimal Structures*, Cambridge University Press, 1998,
  Chapter 3.
-/

public section

open Filter Set Topology TauCeti.OMinimalStructure

namespace TauCeti

/-- A set of points of the line, read as a subset of `ℝ`, is definable in the semialgebraic
o-minimal structure if it is semialgebraic. -/
private theorem IsSemialgebraic.definable_setOf_vecCons_mem {s : Set (Fin 1 → ℝ)}
    (hs : IsSemialgebraic s) :
    (semialgebraic ℝ).Definable 1 {x | x 0 ∈ {t : ℝ | ![t] ∈ s}} := by
  rw [definable_semialgebraic_iff]
  convert hs using 1
  ext x
  simp only [mem_ofPred_eq, show ![x 0] = x from FinVec.etaExpand_eq x]

/-- A semialgebraic subset of the line contains every point `![t]` with `t > a` close enough to
`a`, or contains none of them. -/
theorem IsSemialgebraic.eventually_nhdsGT_mem_or_notMem {s : Set (Fin 1 → ℝ)}
    (hs : IsSemialgebraic s) (a : ℝ) :
    (∀ᶠ t in 𝓝[>] a, ![t] ∈ s) ∨ ∀ᶠ t in 𝓝[>] a, ![t] ∉ s :=
  hs.definable_setOf_vecCons_mem.eventually_nhdsGT_or a

/-- A function of one variable that is semialgebraic on a set containing the points `![t]`,
`t > a` close to `a`, is continuous at these points. -/
theorem IsSemialgebraicOn.eventually_continuousAt_nhdsGT {τ : Type*} [Finite τ]
    {f : (Fin 1 → ℝ) → (τ → ℝ)} {s : Set (Fin 1 → ℝ)} (hf : IsSemialgebraicOn f s) {a : ℝ}
    (hs : ∀ᶠ t in 𝓝[>] a, ![t] ∈ s) : ∀ᶠ t in 𝓝[>] a, ContinuousAt f ![t] := by
  -- Each coordinate of `t ↦ f ![t]` is continuous at all but finitely many points of `s`.
  have hA : {x : Fin 1 → ℝ | x 0 ∈ {t : ℝ | ![t] ∈ s}} = s := by
    ext x
    simp only [mem_ofPred_eq, show ![x 0] = x from FinVec.etaExpand_eq x]
  have hfin (i : τ) : {t ∈ {t : ℝ | ![t] ∈ s} | ¬ ContinuousAt (fun t ↦ f ![t] i) t}.Finite := by
    refine DefinableFunOn.finite_setOf_not_continuousAt (S := semialgebraic ℝ) ?_
    rw [definableFunOn_semialgebraic_iff, hA]
    refine ((isSemialgebraicOn_comp_equiv_iff (Equiv.ofUnique (Fin 1) Unit)).2
      ((isSemialgebraicOn_pi_iff.1 hf).2 i)).congr fun x _ ↦ ?_
    simp only [Function.comp_def, show ![x 0] = x from FinVec.etaExpand_eq x]
  filter_upwards [hs, eventually_all.2 fun i ↦ ((hfin i).eventually_cofinite_notMem).filter_mono
    ((nhdsGT_le_nhdsNE a).trans (nhdsNE_le_cofinite a))] with t ht hc
  exact continuousAt_iff_continuousAt_vecCons_fin_one.2 (continuousAt_pi.2 fun i ↦ by
    simpa [ht] using hc i)

end TauCeti

end
