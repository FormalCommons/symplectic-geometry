/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.LabelAction
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
public import TauCeti.Topology.FiberBundle.MapFiber
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The orbit bundle of Milnor's total space of a principal orbit bundle

Let a commutative group `G`, with a topology in which inversion is continuous, act continuously
on a space `X`, and so on Tau Ceti's `TauCeti.MilnorTotalSpace X` through the vertex labels
(`TauCeti.MilnorTotalSpace.instMulActionLabel`). If the orbit projection `X → X ⧸ G` is a
principal `G`-bundle, given in Tau Ceti's terms by an atlas for which the orbit fibres
(`SymplecticGeometry.OrbitFiber`) form a `TauCeti.PrincipalBundle`, then so is the orbit
projection of `MilnorTotalSpace X`.

A chart `t` of the orbit projection of `X`, over an open set `U` of orbits, sends `x` to
`(⟦x⟧, u x)` with `u (g • x) = u x * g` (`SymplecticGeometry.OrbitFiber.trivialization_apply_smul`).
Fix an index `i`. The points `p` of `MilnorTotalSpace X` with positive `i`-th weight whose
`i`-th label lies over `U` form an open invariant set, and on it `p ↦ u (label i p)` is
continuous and equivariant, since the action moves the `i`-th label there
(`TauCeti.MilnorTotalSpace.label_smul_of_mem_coordSet`). So Tau Ceti's
`TauCeti.orbitTrivialization` makes it a chart of the orbit projection of `MilnorTotalSpace X`
(`SymplecticGeometry.milnorLabelTrivialization`). At an orbit, the atlas
`SymplecticGeometry.milnorLabelAtlas` takes the least index of positive weight of a
representative and the chart of the given atlas at the orbit of its label. These charts are
equivariant, so the orbit fibres form a principal bundle by
`SymplecticGeometry.OrbitFiber.principalBundle_iff`.

The chart and the atlas, with their lemmas, follow `SymplecticGeometry.orbitTrivializationComap`
and `SymplecticGeometry.orbitAtlasComap` step for step: the chart is their construction along
`label i`, which is equivariant only on the open invariant set `coordSet X i`. The charts read the
fibre coordinate off a vertex label, as the charts `TauCeti.milnorTrivialization` of Milnor's
universal bundle and `SymplecticGeometry.milnorOrbitTrivialization` do, composed here with a
chart of `X`; the atlas is built as `SymplecticGeometry.milnorOrbitAtlas` and
`SymplecticGeometry.orbitAtlasSum` are.

## Main definitions

* `SymplecticGeometry.milnorLabelBaseSet`: the set of orbits of points with positive `i`-th
  weight whose `i`-th label lies over a given set of orbits of `X`.
* `SymplecticGeometry.milnorLabelTrivialization`: the chart over it given by a chart of `X`.
* `SymplecticGeometry.milnorLabelAtlas`: the atlas of these charts.

## Main results

* `SymplecticGeometry.principalBundle_milnorLabelAtlas`: the orbit fibres of `MilnorTotalSpace X`
  form a principal `G`-bundle for the atlas `milnorLabelAtlas`.
* `SymplecticGeometry.exists_principalBundle_milnorTotalSpace`: the existence statement.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436,
  §§2–3.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

noncomputable section

open Bundle MulAction Set TauCeti

namespace SymplecticGeometry

variable {G X : Type*} [CommGroup G] [MulAction G X]

/-- The set of orbits of `MilnorTotalSpace X` of points `p` with positive `i`-th weight whose
`i`-th label lies over the set `U` of orbits of `X`. -/
def milnorLabelBaseSet (U : Set (Quotient (orbitRel G X))) (i : ℕ) :
    Set (Quotient (orbitRel G (MilnorTotalSpace X))) :=
  Quotient.mk _ '' (MilnorTotalSpace.coordSet X i ∩
    MilnorTotalSpace.label i ⁻¹' (Quotient.mk _ ⁻¹' U))

theorem milnorLabelBaseSet_def (U : Set (Quotient (orbitRel G X))) (i : ℕ) :
    milnorLabelBaseSet U i = Quotient.mk _ '' (MilnorTotalSpace.coordSet X i ∩
      MilnorTotalSpace.label i ⁻¹' (Quotient.mk _ ⁻¹' U)) :=
  (rfl)

/-- The orbit of `p` lies in `milnorLabelBaseSet U i` if and only if `p` has positive `i`-th
weight and its `i`-th label lies over `U`. -/
@[simp]
theorem mk_mem_milnorLabelBaseSet_iff {U : Set (Quotient (orbitRel G X))} {i : ℕ}
    {p : MilnorTotalSpace X} :
    Quotient.mk (orbitRel G (MilnorTotalSpace X)) p ∈ milnorLabelBaseSet U i ↔
      p ∈ MilnorTotalSpace.coordSet X i ∧
        Quotient.mk (orbitRel G X) (MilnorTotalSpace.label i p) ∈ U := by
  rw [milnorLabelBaseSet_def]
  refine ⟨?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
  rintro ⟨q, ⟨hq, hqU⟩, hqp⟩
  obtain ⟨g, rfl⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hqp
  refine ⟨MilnorTotalSpace.smul_mem_coordSet g hq, ?_⟩
  rwa [MilnorTotalSpace.label_smul_of_mem_coordSet g hq, orbitRel.Quotient.quotient_smul_eq]

/-- The preimage of `milnorLabelBaseSet U i` in `MilnorTotalSpace X` is the set of points with
positive `i`-th weight whose `i`-th label lies over `U`. -/
@[simp]
theorem preimage_milnorLabelBaseSet (U : Set (Quotient (orbitRel G X))) (i : ℕ) :
    Quotient.mk (orbitRel G (MilnorTotalSpace X)) ⁻¹' milnorLabelBaseSet U i =
      MilnorTotalSpace.coordSet X i ∩ MilnorTotalSpace.label i ⁻¹' (Quotient.mk _ ⁻¹' U) :=
  ext fun _ ↦ mk_mem_milnorLabelBaseSet_iff

variable [TopologicalSpace X]

/-- For an open set `U` of orbits of `X`, the set `milnorLabelBaseSet U i` is open. -/
theorem isOpen_milnorLabelBaseSet {U : Set (Quotient (orbitRel G X))} (hU : IsOpen U) (i : ℕ) :
    IsOpen (milnorLabelBaseSet U i) := by
  have h : IsOpen (Quotient.mk (orbitRel G (MilnorTotalSpace X)) ⁻¹' milnorLabelBaseSet U i) := by
    rw [preimage_milnorLabelBaseSet]
    exact (MilnorTotalSpace.continuousOn_label i).isOpen_inter_preimage
      (MilnorTotalSpace.isOpen_coordSet i) (hU.preimage continuous_quot_mk)
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1 h

variable [TopologicalSpace G] [ContinuousInv G] [ContinuousSMul G X]

/-- The chart of the orbit projection of `MilnorTotalSpace X` given by a chart `t` of the orbit
projection of `X` that turns the action into multiplication on the fibre coordinate, and an
index `i`: over the orbits of points with positive `i`-th weight whose `i`-th label lies over the
base set of `t`, it sends `p` to its orbit together with the fibre coordinate of its `i`-th label
in `t`. -/
def milnorLabelTrivialization (t : Trivialization G (Quotient.mk (orbitRel G X)))
    (ht : ∀ x, Quotient.mk _ x ∈ t.baseSet → ∀ g : G, (t (g • x)).2 = (t x).2 * g) (i : ℕ) :
    Trivialization G (Quotient.mk (orbitRel G (MilnorTotalSpace X))) :=
  orbitTrivialization (milnorLabelBaseSet t.baseSet i) (isOpen_milnorLabelBaseSet t.open_baseSet i)
    (fun p ↦ (t (MilnorTotalSpace.label i p)).2)
    (by
      rw [preimage_milnorLabelBaseSet]
      exact continuous_snd.comp_continuousOn <| t.continuousOn_toFun.comp
        ((MilnorTotalSpace.continuousOn_label i).mono inter_subset_left)
        fun _ hp ↦ t.mem_source.2 hp.2)
    (fun g p hp ↦ by
      rw [preimage_milnorLabelBaseSet] at hp
      rw [MilnorTotalSpace.label_smul_of_mem_coordSet g hp.1, ht _ hp.2, mul_comm])

section Apply

variable {t : Trivialization G (Quotient.mk (orbitRel G X))}
  {ht : ∀ x, Quotient.mk _ x ∈ t.baseSet → ∀ g : G, (t (g • x)).2 = (t x).2 * g}

/-- The chart `milnorLabelTrivialization t ht i` sends `p` to its orbit together with the fibre
coordinate of its `i`-th label in `t`. -/
@[simp]
theorem milnorLabelTrivialization_apply (i : ℕ) (p : MilnorTotalSpace X) :
    milnorLabelTrivialization t ht i p =
      (Quotient.mk (orbitRel G (MilnorTotalSpace X)) p, (t (MilnorTotalSpace.label i p)).2) :=
  orbitTrivialization_apply p

/-- The base set of `milnorLabelTrivialization t ht i` is `milnorLabelBaseSet t.baseSet i`. -/
@[simp]
theorem milnorLabelTrivialization_baseSet (i : ℕ) :
    (milnorLabelTrivialization t ht i).baseSet = milnorLabelBaseSet t.baseSet i :=
  orbitTrivialization_baseSet

/-- The chart `milnorLabelTrivialization t ht i` turns the action of `G` on
`MilnorTotalSpace X` into multiplication on the fibre coordinate. -/
theorem milnorLabelTrivialization_apply_smul (i : ℕ) (g : G) {p : MilnorTotalSpace X}
    (hp : Quotient.mk _ p ∈ (milnorLabelTrivialization t ht i).baseSet) :
    (milnorLabelTrivialization t ht i (g • p)).2 =
      (milnorLabelTrivialization t ht i p).2 * g := by
  rw [milnorLabelTrivialization_baseSet, mk_mem_milnorLabelBaseSet_iff] at hp
  rw [milnorLabelTrivialization_apply, milnorLabelTrivialization_apply,
    MilnorTotalSpace.label_smul_of_mem_coordSet g hp.1, ht _ hp.2]

end Apply

variable (A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)))
  (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X))

open scoped Classical in
/-- The atlas of the orbit projection of `MilnorTotalSpace X` given by an atlas `A` of the orbit
projection of `X` for which the orbit fibres of `X` form a principal bundle: at an orbit `b` it
takes, for the least index `i` at which `b.out` has positive weight, the chart
`milnorLabelTrivialization` of index `i` of the chart of `A` at the orbit of the `i`-th label of
`b.out`. -/
def milnorLabelAtlas : MapFiber.Atlas G (Quotient.mk (orbitRel G (MilnorTotalSpace X))) :=
  MapFiber.Atlas.ofTrivAt
    (fun b ↦ milnorLabelTrivialization
      (A.trivAt (Quotient.mk _ (MilnorTotalSpace.label
        (Nat.find (MilnorTotalSpace.exists_weight_pos b.out)) b.out)))
      (fun _ hx ↦ OrbitFiber.trivialization_apply_smul A hA (A.trivAt_mem_charts _) hx)
      (Nat.find (MilnorTotalSpace.exists_weight_pos b.out)))
    fun b ↦ by
      rw [milnorLabelTrivialization_baseSet]
      have h := mk_mem_milnorLabelBaseSet_iff.2
        ⟨MilnorTotalSpace.mem_coordSet_iff.2
          (Nat.find_spec (MilnorTotalSpace.exists_weight_pos b.out)), A.mem_baseSet_trivAt _⟩
      rwa [Quotient.out_eq] at h

open scoped Classical in
/-- At an orbit `b`, the atlas `milnorLabelAtlas A hA` takes, for the least index `i` at which
`b.out` has positive weight, the chart `milnorLabelTrivialization` of index `i` of the chart of
`A` at the orbit of the `i`-th label of `b.out`. -/
theorem trivAt_milnorLabelAtlas (b : Quotient (orbitRel G (MilnorTotalSpace X))) :
    (milnorLabelAtlas A hA).trivAt b =
      milnorLabelTrivialization
        (A.trivAt (Quotient.mk _ (MilnorTotalSpace.label
          (Nat.find (MilnorTotalSpace.exists_weight_pos b.out)) b.out)))
        (fun _ hx ↦ OrbitFiber.trivialization_apply_smul A hA (A.trivAt_mem_charts _) hx)
        (Nat.find (MilnorTotalSpace.exists_weight_pos b.out)) := by
  rw [milnorLabelAtlas, MapFiber.Atlas.trivAt_ofTrivAt]

/-- Every chart of `milnorLabelAtlas A hA` is a chart `milnorLabelTrivialization`. -/
theorem mem_charts_milnorLabelAtlas
    {s : Trivialization G (Quotient.mk (orbitRel G (MilnorTotalSpace X)))}
    (hs : s ∈ (milnorLabelAtlas A hA).charts) :
    ∃ (t : Trivialization G (Quotient.mk (orbitRel G X)))
      (ht : ∀ x, Quotient.mk _ x ∈ t.baseSet → ∀ g : G, (t (g • x)).2 = (t x).2 * g) (i : ℕ),
      milnorLabelTrivialization t ht i = s := by
  rw [milnorLabelAtlas, MapFiber.Atlas.charts_ofTrivAt] at hs
  obtain ⟨b, rfl⟩ := hs
  exact ⟨_, _, _, rfl⟩

/-- **The orbit bundle of Milnor's total space.** Let `A` be an atlas of the orbit projection
`X → X ⧸ G` for which the orbit fibres of `X` form a principal `G`-bundle. Then the orbit fibres
of `MilnorTotalSpace X`, on which `G` acts through the labels, form a principal `G`-bundle with
the atlas `milnorLabelAtlas A hA`. -/
theorem principalBundle_milnorLabelAtlas :
    letI := (milnorLabelAtlas A hA).fiberBundle
    PrincipalBundle G (OrbitFiber G (MilnorTotalSpace X)) :=
  (OrbitFiber.principalBundle_iff _).2 fun s hs _ hp g ↦ by
    obtain ⟨t, ht, i, rfl⟩ := mem_charts_milnorLabelAtlas A hA hs
    exact milnorLabelTrivialization_apply_smul i g hp

/-- If the orbit projection of `X` is a principal `G`-bundle, so is the orbit projection of
`MilnorTotalSpace X`, on which `G` acts through the labels. -/
theorem exists_principalBundle_milnorTotalSpace
    (h : ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X)) :
    ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G (MilnorTotalSpace X))),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G (MilnorTotalSpace X)) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨milnorLabelAtlas A hA, principalBundle_milnorLabelAtlas A hA⟩

end SymplecticGeometry

end
