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
# Finite and trivial automorphism groups of marked nodal curves

For a marked nodal curve in Tau Ceti's presentation by flag pairs whose components are all
biholomorphic to the Riemann sphere, the group of automorphisms fixing every mark is finite
exactly when the dual graph, labelled by the component genera `TauCeti.surfaceGenus`, is stable in
the sense of `TauCeti.DualGraph.IsStable`. The file has the name of Tau Ceti's file on the same
subject, so that the two can merge.

The file also gives the analogue for trivial groups of Tau Ceti's
`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_of_finite_fixingSubgroup`: if on each component
the identity is the only automorphism fixing the special points, then the identity is the only
ordered automorphism that fixes every component and every node branch. The proof adapts Tau Ceti's,
which goes through the injectivity of the restriction to the components
(`TauCeti.NodalGluing.AuxiliaryAut.kernelComponent_injective`), with subsingletons in place of
finite types.

## Main results

* `TauCeti.NodalGluing.AuxiliaryAut.subsingleton_ker_combinatorialAction`: if every component has
  the identity as its only automorphism fixing its special points, the kernel of the action on
  components and branches is trivial.
* `TauCeti.NodalGluing.AuxiliaryAut.subsingleton_ordered_of_combinatorialAction_eq_one`: if
  moreover that action is trivial, the ordered automorphism group is trivial.
* `TauCeti.NodalGluing.AuxiliaryAut.subsingleton_ordered_of_forall_two_lt_encard`: a curve with one
  component, biholomorphic to the Riemann sphere, no node and at least three special points has no
  ordered automorphism but the identity.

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

section Trivial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {d : FlagPairData ι Flag X} {N R : Type*} {m : Marking d (N ⊕ R)} [∀ i, ConnectedSpace (X i)]

/-- If on every component the identity is the only automorphism fixing all its special points,
then the identity is the only ordered automorphism of the marked curve that fixes every component
and every node branch. -/
theorem subsingleton_ker_combinatorialAction
    [∀ i, Subsingleton (Diffeomorph.fixingSubgroup (I := I) (n := n) (m.specialPoints i))] :
    Subsingleton (combinatorialAction I n m).ker :=
  kernelComponent_injective.subsingleton

/-- If on every component the identity is the only automorphism fixing all its special points,
and every ordered automorphism fixes every component and every node branch, then the identity is
the only ordered automorphism of the marked curve. -/
theorem subsingleton_ordered_of_combinatorialAction_eq_one
    [∀ i, Subsingleton (Diffeomorph.fixingSubgroup (I := I) (n := n) (m.specialPoints i))]
    (h : combinatorialAction I n m = 1) : Subsingleton (ordered I n m) := by
  have := subsingleton_ker_combinatorialAction (I := I) (n := n) (m := m)
  have hker (e : ordered I n m) : e ∈ (combinatorialAction I n m).ker := by
    rw [MonoidHom.mem_ker, h, MonoidHom.one_apply]
  exact ⟨fun e f ↦ congrArg Subtype.val
    (Subsingleton.elim (⟨e, hker e⟩ : (combinatorialAction I n m).ker) ⟨f, hker f⟩)⟩

end Trivial

section RiemannSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {n : ℕ∞ω} {ι Flag : Type*} {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)] {d : FlagPairData ι Flag X}
  {N R : Type*} {m : Marking d (N ⊕ R)}

/-- **A smooth rational curve with three special points is rigid.** If a marked curve has at most
one component, biholomorphic to the Riemann sphere, and no node, and every component carries at
least three special points, then the identity is its only automorphism fixing every mark. -/
theorem subsingleton_ordered_of_forall_two_lt_encard [Subsingleton ι] [IsEmpty Flag]
    (hn : n ≠ 0) (e : ∀ i, X i ≃ₘ^n⟮I, 𝓘(ℂ)⟯ OnePoint ℂ)
    (h : ∀ i, 2 < (m.specialPoints i).encard) :
    Subsingleton (ordered I n m) := by
  have (i : ι) : ConnectedSpace (X i) :=
    (e i).symm.surjective.connectedSpace (e i).symm.continuous
  have (i : ι) :
      Subsingleton (Diffeomorph.fixingSubgroup (I := I) (n := n) (m.specialPoints i)) := by
    rw [(e i).fixingSubgroup_eq_bot_of_two_lt_encard hn (h i)]
    infer_instance
  exact subsingleton_ordered_of_combinatorialAction_eq_one
    (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)

end RiemannSphere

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
