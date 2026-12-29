/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
import SymplecticGeometry.Geometry.RealAlgebraic.Semialgebraic.OMinimal
import TauCeti.ModelTheory.OMinimal.CurveSelection

/-!
# The curve selection lemma

Let `R` be a real closed field with its order topology (and semialgebraic projections, as Tau
Ceti asks). A point `x` in the closure of a semialgebraic set `A ⊆ σ → R`, `σ` finite, is reached
by a semialgebraic curve through `A`: there are `ε > 0` and `γ : R → (σ → R)` with `γ 0 = x`, `γ`
continuous on `[0, ε)`, `γ t ∈ A` for `0 < t < ε`, and `γ` semialgebraic on `(0, ε)`
(`TauCeti.IsSemialgebraic.exists_curve_of_mem_closure`). Semialgebraicity of `γ` is meant in Tau
Ceti's sense, for the function `s ↦ γ (s 0)` of the line `Fin 1 → R`.

## Proof

This is Tau Ceti's curve selection for o-minimal structures,
`TauCeti.OMinimalStructure.exists_tendsto_of_mem_closure`, applied to the o-minimal structure of
semialgebraic sets, after numbering the coordinates `σ`. Tau Ceti's curve is defined on `(0, ε)`
and tends to `x` at `0⁺`; setting `γ 0 = x` extends it continuously to `[0, ε)`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 2.5.5.
* L. van den Dries, *Tame Topology and o-minimal Structures*, Cambridge University Press, 1998,
  Chapter 6, Section 1.
-/

public section

open Filter Set Topology TauCeti.OMinimalStructure

namespace TauCeti

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [HasSemialgebraicProjections R] [TopologicalSpace R] [OrderTopology R] {σ : Type*}

/-- **Curve selection**: over a real closed field `R` with its order topology, a point `x` in the
closure of a semialgebraic set `A ⊆ σ → R` is the starting point of a curve `γ`, continuous on
`[0, ε)` for some `ε > 0`, which lies in `A` on `(0, ε)` and is semialgebraic there, as the
function `s ↦ γ (s 0)` of the line `Fin 1 → R`. -/
theorem IsSemialgebraic.exists_curve_of_mem_closure [Finite σ] {A : Set (σ → R)}
    (hA : IsSemialgebraic A) {x : σ → R} (hx : x ∈ _root_.closure A) :
    ∃ ε > 0, ∃ γ : R → σ → R, γ 0 = x ∧ ContinuousOn γ (Ico 0 ε) ∧ (∀ t ∈ Ioo 0 ε, γ t ∈ A) ∧
      IsSemialgebraicOn (fun s : Fin 1 → R ↦ γ (s 0)) {s | s 0 ∈ Ioo 0 ε} := by
  -- Number the coordinates, and select a curve in `Fin n → R`.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  set A' : Set (Fin n → R) := (fun y ↦ y ∘ e) ⁻¹' A
  have hx' : x ∘ e.symm ∈ _root_.closure A' :=
    map_mem_closure (f := fun y : σ → R ↦ y ∘ e.symm)
      (continuous_pi fun i ↦ continuous_apply (e.symm i)) hx
      fun y hy ↦ by simpa [A', Function.comp_assoc] using hy
  obtain ⟨ε, hε, γ', hγ'd, hγ'c, hγ'A, hγ'x⟩ := exists_tendsto_of_mem_closure
    (definable_semialgebraic_setOf_eq_add R)
    (definable_semialgebraic_iff.2 (hA.preimage_comp e) : (semialgebraic R).Definable n A') hx'
  have hΦ : Continuous fun y : Fin n → R ↦ y ∘ e := continuous_pi fun i ↦ continuous_apply (e i)
  set γ : R → σ → R := Function.update (fun t ↦ γ' t ∘ e) 0 x
  have hγ {t : R} (ht : t ≠ 0) : γ t = γ' t ∘ e := Function.update_of_ne ht _ _
  refine ⟨ε, hε, γ, Function.update_self .., fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rcases ht.1.eq_or_lt with rfl | ht₀
    · -- At `0`, the curve tends to `x` from the right.
      refine continuousWithinAt_update_same.2 ?_
      have h := (hΦ.tendsto _).comp hγ'x
      rw [show (x ∘ e.symm) ∘ e = x by ext; simp] at h
      refine h.mono_left (nhdsWithin_mono _ fun s hs ↦ ?_)
      exact lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
    · have hc : ContinuousAt (fun t ↦ γ' t ∘ e) t :=
        hΦ.continuousAt.comp ((hγ'c t ⟨ht₀, ht.2⟩).continuousAt (Ioo_mem_nhds ht₀ ht.2))
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [lt_mem_nhds ht₀] with s hs
      exact (hγ hs.ne').symm
  · rw [hγ ht.1.ne']
    exact hγ'A ht
  · refine ((isSemialgebraicOn_comp_equiv_iff e).2
      (definableMapOn_semialgebraic_iff.1 hγ'd)).congr fun s hs ↦ ?_
    exact (hγ hs.1.ne').symm

end TauCeti

end
