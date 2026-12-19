/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus

/-!
# Finite automorphisms and stable dual graphs

For a marked nodal curve in Tau Ceti's presentation by flag pairs whose components are all
biholomorphic to the Riemann sphere, the group of automorphisms fixing every mark is finite
exactly when the dual graph, labelled by the component genera `TauCeti.surfaceGenus`, is stable in
the sense of `TauCeti.DualGraph.IsStable`. The file has the name of Tau Ceti's file on the same
subject, so that the two can merge.

## Main results

* `TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_isStable_dualGraph`: for curves with
  components biholomorphic to the Riemann sphere, finitely many ordered automorphisms is the
  stability of the dual graph. It combines Tau Ceti's
  `TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard` and
  `TauCeti.NodalGluing.isStable_dualGraph_iff` with the genus `0` of the Riemann sphere
  (`TauCeti.surfaceGenus_onePoint_complex`).

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §3.
-/

public section

open scoped Manifold ContDiff

universe u

namespace TauCeti.NodalGluing.AuxiliaryAut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {n : ℕ∞ω} {ι Flag : Type u} {X : ι → Type}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)] {d : FlagPairData ι Flag X}
  {N R : Type*} {m : Marking d (N ⊕ R)}

/-- **Stability in genus zero.** If every component of a marked nodal curve with finitely many
components, flag pairs and marks is biholomorphic to the Riemann sphere, the curve has finitely
many automorphisms fixing every mark exactly when its dual graph, with the component genera
`TauCeti.surfaceGenus`, all `0`, is stable: every component carries at least three special
points. -/
theorem finite_ordered_iff_isStable_dualGraph [Fintype ι] [DecidableEq ι] [Fintype Flag]
    [DecidableEq Flag] [Fintype N] [Fintype R] [∀ i, ConnectedSpace (X i)]
    [ConnectedSpace (GluedCurve d)] (hn : n ≠ 0) (e : ∀ i, X i ≃ₘ^n⟮I, 𝓘(ℂ)⟯ OnePoint ℂ) :
    Finite (ordered I n m) ↔ (dualGraph (fun i ↦ surfaceGenus (X i)) m).IsStable := by
  rw [finite_ordered_iff_forall_two_lt_encard hn e, isStable_dualGraph_iff]
  refine forall_congr' fun i ↦ ?_
  have hsp : m.specialPoints i = Sigma.mk i ⁻¹' (flagPointSet d ∪ Set.range m.point) :=
    Set.ext fun _ ↦ Marking.mem_specialPoints_iff
  have hfin : (m.specialPoints i).Finite := hsp ▸
    ((flagPointSet_finite d).union (Set.finite_range m.point)).preimage sigma_mk_injective.injOn
  rw [(e i).toHomeomorph.toHomotopyEquiv.surfaceGenus_eq, surfaceGenus_onePoint_complex,
    ← hfin.cast_ncard_eq, ← hsp, Nat.ofNat_lt_cast]
  push_cast
  omega

end TauCeti.NodalGluing.AuxiliaryAut

end
