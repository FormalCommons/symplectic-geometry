/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.Analysis.Complex.RiemannSurface.Genus

/-!
# Finite and trivial automorphism groups of marked nodal curves

For a marked nodal curve in Tau Ceti's presentation by flag pairs whose components are each
biholomorphic to the Riemann sphere or to a torus `ℂ / L`, the group of automorphisms fixing every
mark is finite exactly when the dual graph, labelled by the component genera
`TauCeti.surfaceGenus`, is stable in the sense of `TauCeti.DualGraph.IsStable`. The file has the
name of Tau Ceti's file on the same subject, so that the two can merge.

The file also gives the analogue for trivial groups of Tau Ceti's
`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_of_finite_fixingSubgroup`: if on each component
the identity is the only automorphism fixing the special points, then the identity is the only
ordered automorphism that fixes every component and every node branch. The proof adapts Tau Ceti's,
which goes through the injectivity of the restriction to the components
(`TauCeti.NodalGluing.AuxiliaryAut.kernelComponent_injective`), with subsingletons in place of
finite types. Likewise the instance `TauCeti.NodalGluing.AuxiliaryIso.subsingleton` is the
analogue for trivial groups of Tau Ceti's instance `TauCeti.NodalGluing.AuxiliaryIso.finite`, and
its proof follows Tau Ceti's through `TauCeti.NodalGluing.AuxiliaryIso.permFiberEquiv`.

On a curve whose Serre graph is a tree, with at least one mark and at least three special points
on every component, every ordered automorphism fixes every component and every node branch. The
component of a mark is fixed, a moved component carries no mark and so has at least three
branches, and an automorphism of a finite tree that fixes a vertex and moves only vertices of
degree at least three is the identity (`TauCeti.SerreGraph.IsTree.eq_one_of_three_le_degree`). The
proof adapts the private lemma `mem_ker_combinatorialAction` of Tau Ceti's file
`TauCeti/AlgebraicGeometry/Curves/NodalGluing/TreeIsotropy.lean`, with the component of a mark in
place of the component that Tau Ceti's lemma assumes fixed. For components biholomorphic to
the Riemann sphere, the ordered automorphism group is then trivial.

## Main results

* `TauCeti.NodalGluing.AuxiliaryAut.subsingleton_ker_combinatorialAction`: if every component has
  the identity as its only automorphism fixing its special points, the kernel of the action on
  components and branches is trivial.
* `TauCeti.NodalGluing.AuxiliaryAut.subsingleton_ordered_of_combinatorialAction_eq_one`: if
  moreover that action is trivial, the ordered automorphism group is trivial.
* `TauCeti.NodalGluing.AuxiliaryIso.subsingleton`: if the auxiliary labels admit only one
  permutation and the source has no ordered automorphism but the identity, then there is at most
  one arrow between two curves with unordered auxiliary marks.
* `TauCeti.NodalGluing.AuxiliaryAut.combinatorialAction_eq_one_of_isTree`: on a marked tree with
  at least three special points on every component, ordered automorphisms fix every component and
  every branch.
* `TauCeti.NodalGluing.AuxiliaryAut.subsingleton_ordered_of_isTree`: such a tree of components
  biholomorphic to the Riemann sphere has no ordered automorphism but the identity.

* `TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_isStable_dualGraph`: for curves whose
  components are biholomorphic to the Riemann sphere or to tori `ℂ / L`, finitely many ordered
  automorphisms is the stability of the dual graph. It reduces to the components by Tau Ceti's
  `TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff`, and there combines Tau Ceti's
  `Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard` and
  `Diffeomorph.finite_fixingSubgroup_iff_nonempty`, and
  `TauCeti.NodalGluing.isStable_dualGraph_iff`, with the genus `0` of the Riemann sphere
  (`TauCeti.surfaceGenus_onePoint_complex`) and the genus `1` of a torus
  (`Submodule.surfaceGenus_orbitRelQuotient`).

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

/-- **On a marked tree with three special points on each component, automorphisms fixing the marks
fix every component and branch.** If the Serre graph of a marked curve with finitely many
components is a tree, there is at least one mark, and every component carries at least three
special points, then every ordered automorphism fixes every component and every node branch. -/
theorem combinatorialAction_eq_one_of_isTree [Finite ι] [Nonempty (N ⊕ R)]
    (hT : (serreGraph d).IsTree) (hstab : ∀ i, 2 < (m.specialPoints i).encard) :
    combinatorialAction I n m = 1 := by
  obtain ⟨l₀⟩ := ‹Nonempty (N ⊕ R)›
  refine MonoidHom.ext fun ⟨e, he⟩ ↦ ?_
  -- The components carrying a mark are fixed.
  have hmark (l : N ⊕ R) : e.toIso.vertexEquiv (m.point l).1 = (m.point l).1 := by
    rw [← Iso.fst_apply, AuxiliaryIso.coe_toIso, (mem_ordered_iff_forall e).mp he l]
  -- A moved component carries no mark, so it has at least three branches.
  have hφ : Aut.toSerreGraphAut I n d e.toIso = 1 := by
    refine hT.eq_one_of_three_le_degree _ (a := (m.point l₀).1)
      ((Aut.toSerreGraphAut_smul_vertex _ _).trans (hmark l₀)) fun i hi ↦ ?_
    rw [Aut.toSerreGraphAut_smul_vertex] at hi
    have hm (l : N ⊕ R) : (m.point l).1 ≠ i := by
      rintro rfl
      exact hi (hmark l)
    exact (Order.add_one_le_of_lt (hstab i)).trans (Marking.encard_specialPoints_le_degree hm)
  -- The vertices and darts of `serreGraph d` are the components and branches, by definition; the
  -- binders name them as vertices and darts so that the action of `(serreGraph d).Aut` applies.
  have hV : e.toIso.vertexEquiv = 1 := Equiv.ext fun (i : (serreGraph d).V) ↦
    ((Aut.toSerreGraphAut_smul_vertex _ i).symm.trans ((congrArg (· • i) hφ).trans
      (one_smul _ i))).trans (Equiv.Perm.one_apply i).symm
  have hB : e.toIso.branchEquiv = 1 := Equiv.ext fun (p : (serreGraph d).E) ↦
    ((Aut.toSerreGraphAut_smul_dart _ p).symm.trans ((congrArg (· • p) hφ).trans
      (one_smul _ p))).trans (Equiv.Perm.one_apply p).symm
  rw [combinatorialAction_apply, MonoidHom.one_apply, hV, hB, Prod.mk_one_one]

end Trivial

end TauCeti.NodalGluing.AuxiliaryAut

namespace TauCeti.NodalGluing.AuxiliaryIso

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
  {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- **Uniqueness of the arrows.** If the auxiliary labels admit only one permutation and the
identity is the only ordered automorphism of the source, then there is at most one arrow between
two curves with unordered auxiliary marks. -/
instance subsingleton [Subsingleton R] [Subsingleton (AuxiliaryAut.ordered I n m)] :
    Subsingleton (AuxiliaryIso I n m m') :=
  ⟨fun e e' ↦ congrArg Subtype.val <| e.permFiberEquiv.injective <|
    Subsingleton.elim (e.permFiberEquiv ⟨e, rfl⟩) (e.permFiberEquiv ⟨e', Subsingleton.elim _ _⟩)⟩

end TauCeti.NodalGluing.AuxiliaryIso

namespace TauCeti.NodalGluing.AuxiliaryAut

section RiemannSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {n : ℕ∞ω} {ι Flag : Type*} {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)] {d : FlagPairData ι Flag X}
  {N R : Type*} {m : Marking d (N ⊕ R)}

/-- **A tree of smooth rational curves with three special points on each component is rigid.** If
a marked curve has finitely many components, each biholomorphic to the Riemann sphere, a tree as
Serre graph, at least one mark, and at least three special points on every component, then the
identity is its only automorphism fixing every mark. -/
theorem subsingleton_ordered_of_isTree [Finite ι] [Nonempty (N ⊕ R)] (hn : n ≠ 0)
    (e : ∀ i, X i ≃ₘ^n⟮I, 𝓘(ℂ)⟯ OnePoint ℂ) (hT : (serreGraph d).IsTree)
    (h : ∀ i, 2 < (m.specialPoints i).encard) :
    Subsingleton (ordered I n m) := by
  have (i : ι) : ConnectedSpace (X i) :=
    (e i).symm.surjective.connectedSpace (e i).symm.continuous
  have (i : ι) :
      Subsingleton (Diffeomorph.fixingSubgroup (I := I) (n := n) (m.specialPoints i)) := by
    rw [(e i).fixingSubgroup_eq_bot_of_two_lt_encard hn (h i)]
    infer_instance
  exact subsingleton_ordered_of_combinatorialAction_eq_one
    (combinatorialAction_eq_one_of_isTree hT h)

end RiemannSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {n : ℕ∞ω} {ι Flag : Type u} {X : ι → Type}
  [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)] {d : FlagPairData ι Flag X}
  {N R : Type*} {m : Marking d (N ⊕ R)}

/-- **Stability in genus zero and one.** If every component of a marked nodal curve with finitely
many components, flag pairs and marks is biholomorphic to the Riemann sphere or to a torus `ℂ / L`
for a lattice `L` in `ℂ`, the curve has finitely many automorphisms fixing every mark exactly when
its dual graph, with the component genera `TauCeti.surfaceGenus`, is stable: every sphere carries
at least three special points and every torus at least one. -/
theorem finite_ordered_iff_isStable_dualGraph [Fintype ι] [DecidableEq ι] [Fintype Flag]
    [DecidableEq Flag] [Fintype N] [Fintype R] [∀ i, ConnectedSpace (X i)]
    [ConnectedSpace (GluedCurve d)] (hn : n ≠ 0)
    (h : ∀ i, Nonempty (X i ≃ₘ^n⟮I, 𝓘(ℂ)⟯ OnePoint ℂ) ∨
      ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
        Nonempty (X i ≃ₘ^n⟮I, 𝓘(ℂ)⟯ AddAction.orbitRel.Quotient L ℂ)) :
    Finite (ordered I n m) ↔ (dualGraph (fun i ↦ surfaceGenus (X i)) m).IsStable := by
  rw [finite_ordered_iff, isStable_dualGraph_iff]
  refine forall_congr' fun i ↦ ?_
  have hsp : m.specialPoints i = Sigma.mk i ⁻¹' (flagPointSet d ∪ Set.range m.point) :=
    Set.ext fun _ ↦ Marking.mem_specialPoints_iff
  have hfin : (m.specialPoints i).Finite := hsp ▸
    ((flagPointSet_finite d).union (Set.finite_range m.point)).preimage sigma_mk_injective.injOn
  rcases h i with ⟨⟨e⟩⟩ | ⟨L, _, _, ⟨e⟩⟩
  · rw [e.finite_fixingSubgroup_iff_two_lt_encard hn,
      e.toHomeomorph.toHomotopyEquiv.surfaceGenus_eq, surfaceGenus_onePoint_complex,
      ← hfin.cast_ncard_eq, ← hsp, Nat.ofNat_lt_cast]
    push_cast
    omega
  · rw [e.finite_fixingSubgroup_iff_nonempty hn, e.toHomeomorph.toHomotopyEquiv.surfaceGenus_eq,
      L.surfaceGenus_orbitRelQuotient, ← hsp, ← Set.ncard_pos hfin]
    push_cast
    omega

end TauCeti.NodalGluing.AuxiliaryAut

end
