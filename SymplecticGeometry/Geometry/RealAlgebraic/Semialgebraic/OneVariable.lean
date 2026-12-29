/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import Mathlib.Topology.Order.Basic
import SymplecticGeometry.Geometry.RealAlgebraic.Semialgebraic.OMinimal
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.ModelTheory.OMinimal.Monotonicity
import TauCeti.ModelTheory.OMinimal.OneVariable
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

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

open Filter Set Topology MvPolynomial TauCeti.OMinimalStructure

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
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  have hI : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Ioo a b} := by
    have h : {x : Fin 1 → ℝ | x 0 ∈ Ioo a b} =
        {x | eval x (C a) < eval x (X 0)} ∩ {x | eval x (X 0) < eval x (C b)} := by
      ext x; simp
    exact h ▸ (isSemialgebraic_eval_lt _ _).inter (isSemialgebraic_eval_lt _ _)
  have hIs : {x : Fin 1 → ℝ | x 0 ∈ Ioo a b} ⊆ s := fun x hx ↦ FinVec.etaExpand_eq x ▸ hb hx
  -- Each coordinate of `t ↦ f ![t]` is continuous at all but finitely many points of `(a, b)`.
  have hfin (i : τ) : {t ∈ Ioo a b | ¬ ContinuousAt (fun t ↦ f ![t] i) t}.Finite := by
    refine DefinableFunOn.finite_setOf_not_continuousAt (S := semialgebraic ℝ) ?_
    refine definableFunOn_semialgebraic_iff.2 ((isSemialgebraicOn_comp_equiv_iff
      (f := fun x (_ : Unit) ↦ f ![x 0] i) (Equiv.ofUnique (Fin 1) Unit)).2
      ((((isSemialgebraicOn_pi_iff.1 hf).2 i).mono hI hIs).congr fun x _ ↦ ?_))
    simp only [show ![x 0] = x from FinVec.etaExpand_eq x]
  have hev : ∀ᶠ t in 𝓝[>] a, ∀ i, ContinuousAt (fun t ↦ f ![t] i) t := by
    refine eventually_all.2 fun i ↦ ?_
    have h : ∀ᶠ t in cofinite, t ∈ Ioo a b → ContinuousAt (fun t ↦ f ![t] i) t :=
      eventually_cofinite.2 ((hfin i).subset fun t ht ↦ not_imp.1 ht)
    filter_upwards [h.filter_mono ((nhdsGT_le_nhdsNE a).trans (nhdsNE_le_cofinite a)),
      Ioo_mem_nhdsGT hab] with t h ht using h ht
  filter_upwards [hev] with t ht
  refine continuousAt_pi.2 fun i ↦ ?_
  have hc := ContinuousAt.comp (x := ![t]) (g := fun t ↦ f ![t] i) (f := fun x ↦ x 0)
    (by simpa using ht i) (continuous_apply 0).continuousAt
  refine hc.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, show ![x 0] = x from FinVec.etaExpand_eq x]

end TauCeti

end
