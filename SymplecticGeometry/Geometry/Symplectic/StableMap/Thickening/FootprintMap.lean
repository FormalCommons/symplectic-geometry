/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Restrict
public import TauCeti.Topology.ImplicitAtlas.Basic

/-!
# The footprint maps of the thickened spaces

For finite sets `A ⊆ B` of thickening data, the footprint map
`SymplecticGeometry.StableMap.footprintMap h` ([Pardon2016], Definition 9.2.4) goes from the
points of the thickened space of `B` at which the Kuranishi maps of the data of `B \ A` vanish,
the set `TauCeti.kuranishiZeroSet` of Tau Ceti's implicit atlases, to the thickened space of `A`:
it sends the class of a `B`-thickened map `x` to the class of its restriction to `A`
(`SymplecticGeometry.StableMap.ThickenedMap.restrict`), which has finite automorphism group by
`SymplecticGeometry.StableMap.ThickenedMap.finite_aut_restrict` (`footprintMap_mk`).

The compatibilities are stated as the fields of `TauCeti.ImplicitAtlas.Core` of the same names,
with the action of the groups of the data on the thickened spaces in place of the action `act`
of the atlas:

* `kuranishi_footprintMap`: the Kuranishi maps of the data of `A` commute with the footprint map;
* `footprintMap_self`: the footprint map of `A ⊆ A` is the identity;
* `footprintMap_footprintMap`: the cocycle condition for `A ⊆ B ⊆ C`;
* `footprintMap_act`: the footprint map is equivariant, the groups of the data of `B` acting on
  the thickened space of `A` through their restriction to `A`;
* `footprintMap_eq_footprintMap_iff`: two points of the zero set have the same image exactly when
  a family of elements of the groups of the data of `B`, trivial on `A`, carries one to the
  other (`ThickenedMap.exists_isIsomorphic_smul_of_isIsomorphic_restrict`).

`range_footprintMap` describes the image of the footprint map of `A ⊆ B`: the classes of the
restrictions of the `B`-thickened maps with finite automorphism group whose vectors vanish at
the data of `B \ A`; equivalently (`mk_mem_range_footprintMap_iff`), the classes of the
`A`-thickened maps that are isomorphic to such a restriction.

Through the graph maps, the footprint map of `A ⊆ B` forgets the charts and the vectors of the
data of `B \ A` (`graph_footprintMap`); the topological spaces use this to show that it is
continuous.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti Set

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {A B C : Finset (Datum I M g n)}

/-- A point of the thickened space of `B` lies in the zero set of the Kuranishi maps of the data
of `B \ A` exactly when the vectors at those data vanish. -/
theorem mk_mem_kuranishiZeroSet_iff {x : ThickenedMap Jfam β B} {hx : Finite (Aut x)} :
    ObjectProperty.IsoClasses.mk x hx ∈
        kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B ↔
      ∀ α : B, α.val ∉ A → x.e α = 0 := by
  simp only [mem_kuranishiZeroSet, kuranishi_mk]

open Classical in
/-- The class of the restriction to `A` of a `B`-thickened map whose vectors vanish at the data
of `B \ A`, and nothing for the others; it depends only on the class of the map. -/
-- `ObjectProperty.IsoClasses.lift` takes values in a fixed type, while the footprint map needs
-- the vanishing of the vectors of the representative; so the class goes to an `Option`, which is
-- `some` on the zero set (`isSome_restrictOption`).
private def restrictOption (h : A ⊆ B) :
    thickened Jfam g n β B → Option (thickened Jfam g n β A) :=
  ObjectProperty.IsoClasses.lift (fun x hx ↦ if hz : ∀ α : B, α.val ∉ A → x.e α = 0 then
      some (ObjectProperty.IsoClasses.mk (x.restrict h hz)
        (ThickenedMap.finite_aut_restrict h hz hx))
    else none)
    fun x y _ _ f ↦ by
      have he := ThickenedMap.e_eq_of_hom f
      by_cases hz : ∀ α : B, α.val ∉ A → x.e α = 0
      · have hz' : ∀ α : B, α.val ∉ A → y.e α = 0 := he ▸ hz
        rw [dite_eq_left_of_eq_true (eq_true hz), dite_eq_left_of_eq_true (eq_true hz'),
          (ObjectProperty.IsoClasses.mk_eq_mk_iff _ _).mpr
            (Groupoid.isIsomorphic_iff_nonempty_hom.mp (ThickenedMap.isIsomorphic_restrict
              (Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨f⟩)))]
      · have hz' : ¬∀ α : B, α.val ∉ A → y.e α = 0 := he ▸ hz
        rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_right_of_eq_false (eq_false hz')]

private theorem restrictOption_mk (h : A ⊆ B) (x : ThickenedMap Jfam β B) (hx : Finite (Aut x))
    (hz : ∀ α : B, α.val ∉ A → x.e α = 0) :
    restrictOption h (ObjectProperty.IsoClasses.mk x hx) =
      some (ObjectProperty.IsoClasses.mk (x.restrict h hz)
        (ThickenedMap.finite_aut_restrict h hz hx)) := by
  rw [restrictOption, ObjectProperty.IsoClasses.lift_mk, dite_eq_left_of_eq_true (eq_true hz)]

private theorem isSome_restrictOption (h : A ⊆ B) (c : thickened Jfam g n β B)
    (hc : c ∈ kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    (restrictOption h c).isSome := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [restrictOption_mk h x hx (mk_mem_kuranishiZeroSet_iff.mp hc), Option.isSome_some]

/-- **The footprint map** of finite sets `A ⊆ B` of thickening data ([Pardon2016],
Definition 9.2.4): on the points of the thickened space of `B` at which the Kuranishi maps of the
data of `B \ A` vanish, the class of a `B`-thickened map goes to the class of its restriction to
`A` (`footprintMap_mk`). -/
def footprintMap (h : A ⊆ B) :
    kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B →
      thickened Jfam g n β A :=
  fun c ↦ (restrictOption h c.val).get (isSome_restrictOption h c.val c.property)

/-- The footprint map sends the class of a thickened map to the class of its restriction. -/
@[simp]
theorem footprintMap_mk (h : A ⊆ B) (x : ThickenedMap Jfam β B) (hx : Finite (Aut x))
    (hc : ObjectProperty.IsoClasses.mk x hx ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    footprintMap h ⟨ObjectProperty.IsoClasses.mk x hx, hc⟩ =
      ObjectProperty.IsoClasses.mk (x.restrict h (mk_mem_kuranishiZeroSet_iff.mp hc))
        (ThickenedMap.finite_aut_restrict h _ hx) :=
  Option.get_of_mem _ (restrictOption_mk h x hx _)

/-- **The Kuranishi maps commute with the footprint maps**: the Kuranishi map of a datum of `A`
at the image of a point under the footprint map of `A ⊆ B` is the Kuranishi map of the same datum
at that point. -/
@[simp]
theorem kuranishi_footprintMap (h : A ⊆ B)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) (α : A) :
    kuranishi A α (footprintMap h c) = kuranishi B ⟨α, h α.property⟩ c.val := by
  obtain ⟨c, hc⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [footprintMap_mk, kuranishi_mk, kuranishi_mk, ThickenedMap.restrict_e]

/-- **The graph map of the image of the footprint map** of `A ⊆ B`: the parameter, the image in
the charts and the vectors of the graph of a point of the zero set, with the charts and vectors
of the data of `B \ A` forgotten. -/
theorem graph_footprintMap (h : A ⊆ B)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    graph Jfam β A (footprintMap h c) =
      ((graph Jfam β B c.val).1,
        (graph Jfam β B c.val).2.1.map
          (Prod.map id (Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.chart.X) h))
          (continuous_id.prodMap (Finset.continuous_restrict₂ h)),
        Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.E) h
          (graph Jfam β B c.val).2.2) := by
  obtain ⟨c, hc⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [footprintMap_mk, graph_mk, graph_mk, ThickenedMap.chartImage_restrict,
    ThickenedMap.restrict_p]
  exact congrArg (fun e ↦ (x.p, _, e)) (funext fun α ↦ ThickenedMap.restrict_e h x _ α)

/-- **The footprint map of `A ⊆ A` is the identity.** -/
@[simp]
theorem footprintMap_self (A : Finset (Datum I M g n)) (c : thickened Jfam g n β A) :
    footprintMap (subset_refl A) ⟨c, mem_kuranishiZeroSet_self _ c⟩ = c := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [footprintMap_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff, ThickenedMap.restrict_self]
  exact ⟨𝟙 x⟩

/-- **The cocycle condition**: for `A ⊆ B ⊆ C`, the footprint map of `A ⊆ B` after that of
`B ⊆ C` is the footprint map of `A ⊆ C`, where both are defined. -/
theorem footprintMap_footprintMap (hAB : A ⊆ B) (hBC : B ⊆ C)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) B C)
    (hc : footprintMap hBC c ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B)
    (hc' : c.val ∈ kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A C) :
    footprintMap hAB ⟨footprintMap hBC c, hc⟩ = footprintMap (hAB.trans hBC) ⟨c, hc'⟩ := by
  obtain ⟨c, hcC⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  simp only [footprintMap_mk, ThickenedMap.restrict_restrict]

/-- **The footprint map is equivariant**: for `γ` in the groups of the data of `B`, the footprint
map of `A ⊆ B` sends `γ • c` to the restriction of `γ` to `A` acting on the image of `c`. -/
theorem footprintMap_act (h : A ⊆ B) (γ : (α : B) → α.val.Γ)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B)
    (hc : γ • c.val ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    footprintMap h ⟨γ • c.val, hc⟩ =
      Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.Γ) h γ • footprintMap h c := by
  obtain ⟨c, hcB⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  simp only [thickened.smul_mk, footprintMap_mk]
  exact ObjectProperty.IsoClasses.mk_eq_mk_of_iso _ _ (eqToHom (ThickenedMap.restrict_smul h γ x _))

/-- **The fibres of the footprint map are the orbits of the groups of the forgotten data**: two
points of the zero set over `B` have the same image under the footprint map of `A ⊆ B` exactly
when a family `γ` of elements of the groups of the data of `B`, trivial at the data of `A`, sends
the first to the second. This is the form of the field
`TauCeti.ImplicitAtlas.Core.footprintMap_eq_footprintMap_iff`. -/
theorem footprintMap_eq_footprintMap_iff (h : A ⊆ B)
    (c c' : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    footprintMap h c = footprintMap h c' ↔
      ∃ γ : (α : B) → α.val.Γ, Finset.restrict₂ (π := fun α : Datum I M g n ↦ α.Γ) h γ = 1 ∧
        γ • c.val = c'.val := by
  refine ⟨fun hcc' ↦ ?_, fun ⟨γ, hγ, hcc'⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := c
    obtain ⟨c', hc'⟩ := c'
    induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
    induction c' using ObjectProperty.IsoClasses.ind with | h y hy => ?_
    rw [footprintMap_mk, footprintMap_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff,
      ← Groupoid.isIsomorphic_iff_nonempty_hom] at hcc'
    obtain ⟨γ, hγ, hxy⟩ := ThickenedMap.exists_isIsomorphic_smul_of_isIsomorphic_restrict _ _ hcc'
    exact ⟨γ, hγ, by
      rwa [thickened.smul_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff,
        ← Groupoid.isIsomorphic_iff_nonempty_hom]⟩
  · have := footprintMap_act h γ c (hcc' ▸ c'.property)
    rw [hγ, one_smul] at this
    rw [← this]
    exact congrArg (footprintMap h) (Subtype.ext hcc')

/-- **The image of the footprint map** of `A ⊆ B`: the classes of the restrictions to `A` of the
`B`-thickened maps with finite automorphism group whose vectors vanish at the data of `B \ A`. -/
theorem range_footprintMap (h : A ⊆ B) :
    range (footprintMap (Jfam := Jfam) (β := β) h) =
      {c | ∃ (y : ThickenedMap Jfam β B) (hy : Finite (Aut y))
        (hz : ∀ α : B, α.val ∉ A → y.e α = 0),
        ObjectProperty.IsoClasses.mk (y.restrict h hz) (ThickenedMap.finite_aut_restrict h hz hy) =
          c} := by
  ext c
  constructor
  · rintro ⟨⟨c', hc'⟩, rfl⟩
    induction c' using ObjectProperty.IsoClasses.ind with | h y hy => ?_
    exact ⟨y, hy, mk_mem_kuranishiZeroSet_iff.mp hc', (footprintMap_mk h y hy hc').symm⟩
  · rintro ⟨y, hy, hz, rfl⟩
    exact ⟨⟨ObjectProperty.IsoClasses.mk y hy, mk_mem_kuranishiZeroSet_iff.mpr hz⟩,
      footprintMap_mk h y hy _⟩

/-- **The class of an `A`-thickened map is in the image of the footprint map** of `A ⊆ B` exactly
when the map extends, with vanishing vectors at the data of `B \ A`, to a `B`-thickened map with
finite automorphism group: one whose restriction to `A` is isomorphic to it. -/
theorem mk_mem_range_footprintMap_iff (h : A ⊆ B) {x : ThickenedMap Jfam β A}
    {hx : Finite (Aut x)} :
    ObjectProperty.IsoClasses.mk x hx ∈ range (footprintMap h) ↔
      ∃ (y : ThickenedMap Jfam β B) (_ : Finite (Aut y))
        (hz : ∀ α : B, α.val ∉ A → y.e α = 0),
        IsIsomorphic (y.restrict h hz) x := by
  simp only [range_footprintMap, mem_ofPred_eq, ObjectProperty.IsoClasses.mk_eq_mk_iff,
    ← Groupoid.isIsomorphic_iff_nonempty_hom]

end StableMap

end SymplecticGeometry

end
