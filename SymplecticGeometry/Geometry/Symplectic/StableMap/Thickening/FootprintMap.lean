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
  other (`ThickenedMap.exists_nonempty_hom_smul_of_hom_restrict`).

`range_footprintMap` describes the image of the footprint map of `A ⊆ B`: the classes of the
restrictions of the `B`-thickened maps with finite automorphism group whose vectors vanish at
the data of `B \ A`; equivalently (`mk_mem_range_footprintMap_iff`), the classes of the
`A`-thickened maps that are isomorphic to such a restriction.

`mem_kuranishiZeroSet_iff_footprintMap_mem` matches the domains of the cocycle condition: for
`C ⊆ B`, a point of the zero set of the data of `B \ C` lies in that of the data of `B \ A`
exactly when its footprint over `C` lies in the zero set of the data of `C \ A`. Its proof
follows that of Tau Ceti's `TauCeti.ImplicitAtlas.Core.mem_kuranishiZeroSet_iff_footprintMap_mem`,
for an implicit atlas, with `kuranishi_footprintMap` in place of the atlas's field. So for
`A ⊆ C ⊆ B` the footprint map of `C ⊆ B` restricts to a map `footprintMapZeroSet` from the zero
set of the data of `B \ A` to that of the data of `C \ A`, after which the footprint map of
`A ⊆ C` is that of `A ⊆ B` (`footprintMap_footprintMapZeroSet`).

For the case `A = ∅` of the homeomorphism axiom ([Pardon2016], proof of Theorem 9.2.10),
`mem_range_footprintMap_of_footprintMap_mem_range`: a point of the zero set over one datum `α`
whose footprint over no data is that of a point over `B` is the footprint of a point over
`insert α B`, by `ThickenedMap.exists_restrict_eq_of_isIsomorphic`.

Two more fields of `TauCeti.ImplicitAtlas.Core` are stated for the images of the footprint maps:

* `range_footprintMap_inter`: for `A ⊆ B₁` and `A ⊆ B₂`, the intersection of the images of the
  footprint maps is the image of the footprint map of `A ⊆ B₁ ∪ B₂`; representatives over `B₁`
  and `B₂` glue by `ThickenedMap.exists_restrict_eq_of_hom_restrict`;
* `footprintMap_mem_range_iff`: for `A ⊆ B ⊆ C`, a point of the zero set over `B` lies in the
  image of the footprint map of `B ⊆ C` exactly when its footprint over `A` lies in the image of
  that of `A ⊆ C`.

`range_footprintMap_eq_of_eq` identifies the images of footprint maps with equal targets, as
Tau Ceti's `TauCeti.ImplicitAtlas.Core.range_footprintMap_eq_of_eq` does for an implicit atlas.

Through the graph maps, the footprint map of `A ⊆ B` forgets the charts and the vectors of the
data of `B \ A` (`graph_footprintMap`); the topological spaces use this to show that it is
continuous.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4 and the proof of Theorem 9.2.10.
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

/-- **The footprint map** of finite sets `A ⊆ B` of thickening data ([Pardon2016],
Definition 9.2.4): on the points of the thickened space of `B` at which the Kuranishi maps of the
data of `B \ A` vanish, the class of a `B`-thickened map goes to the class of its restriction to
`A` (`footprintMap_mk`). -/
def footprintMap (h : A ⊆ B) :
    kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B →
      thickened Jfam g n β A :=
  ObjectProperty.IsoClasses.liftSubtype
    (fun x hx hc ↦ ObjectProperty.IsoClasses.mk
      (x.restrict h (mk_mem_kuranishiZeroSet_iff.mp hc))
      (ThickenedMap.finite_aut_restrict h _ hx))
    fun _ _ _ _ _ _ f ↦
      ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ (ThickenedMap.restrictHom h _ _ f)

/-- The footprint map sends the class of a thickened map to the class of its restriction. -/
@[simp]
theorem footprintMap_mk (h : A ⊆ B) (x : ThickenedMap Jfam β B) (hx : Finite (Aut x))
    (hc : ObjectProperty.IsoClasses.mk x hx ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    footprintMap h ⟨ObjectProperty.IsoClasses.mk x hx, hc⟩ =
      ObjectProperty.IsoClasses.mk (x.restrict h (mk_mem_kuranishiZeroSet_iff.mp hc))
        (ThickenedMap.finite_aut_restrict h _ hx) :=
  ObjectProperty.IsoClasses.liftSubtype_mk _ _ x hx hc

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
  rw [footprintMap_mk, graph_mk, graph_mk, PresentedMap.graph_def, PresentedMap.graph_def,
    ThickenedMap.chartImage_restrict, ThickenedMap.restrict_p]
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
  exact ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ (eqToHom (ThickenedMap.restrict_smul h γ x _))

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
    rw [footprintMap_mk, footprintMap_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff] at hcc'
    obtain ⟨f⟩ := hcc'
    obtain ⟨γ, hγ, hxy⟩ := ThickenedMap.exists_nonempty_hom_smul_of_hom_restrict _ _ f
    exact ⟨γ, hγ, by rwa [thickened.smul_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff]⟩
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
finite automorphism group: one whose restriction to `A` has an arrow to it. -/
theorem mk_mem_range_footprintMap_iff (h : A ⊆ B) {x : ThickenedMap Jfam β A}
    {hx : Finite (Aut x)} :
    ObjectProperty.IsoClasses.mk x hx ∈ range (footprintMap h) ↔
      ∃ (y : ThickenedMap Jfam β B) (_ : Finite (Aut y))
        (hz : ∀ α : B, α.val ∉ A → y.e α = 0),
        Nonempty (y.restrict h hz ⟶ x) := by
  simp only [range_footprintMap, mem_ofPred_eq, ObjectProperty.IsoClasses.mk_eq_mk_iff]

/-! ### Extending points of zero sets -/

/-- **The domains of the cocycle condition match**: for `C ⊆ B` and any `A`, a point `w` of the
zero set of the Kuranishi maps of the data of `B \ C` lies in the zero set of those of `B \ A`
exactly when its image under the footprint map of `C ⊆ B` lies in the zero set of those of
`C \ A`. -/
theorem mem_kuranishiZeroSet_iff_footprintMap_mem {C B : Finset (Datum I M g n)}
    (hCB : C ⊆ B) (w : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) C B) :
    w.val ∈ kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B ↔
      footprintMap hCB w ∈
        kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A C := by
  simp only [mem_kuranishiZeroSet]
  refine ⟨fun hw γ hγ ↦ ?_, fun hw γ hγ ↦ ?_⟩
  · rw [kuranishi_footprintMap]
    exact hw _ hγ
  · by_cases hγC : γ.val ∈ C
    · rw [← hw ⟨γ, hγC⟩ hγ, kuranishi_footprintMap]
    · exact mem_kuranishiZeroSet.mp w.property γ hγC

/-- **The footprint map between zero sets.** For `A ⊆ C ⊆ B`, the footprint map of `C ⊆ B` sends
a point of the zero set of the Kuranishi maps of the data of `B \ A` to a point of the zero set
of those of `C \ A` (`mem_kuranishiZeroSet_iff_footprintMap_mem`). -/
def footprintMapZeroSet (hAC : A ⊆ C) (hCB : C ⊆ B) :
    kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B →
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A C := fun w ↦
  ⟨footprintMap hCB ⟨w.val, kuranishiZeroSet_mono _ hAC B w.property⟩,
    (mem_kuranishiZeroSet_iff_footprintMap_mem hCB _).mp w.property⟩

theorem footprintMapZeroSet_def (hAC : A ⊆ C) (hCB : C ⊆ B) :
    footprintMapZeroSet (Jfam := Jfam) (β := β) hAC hCB = fun w ↦
      ⟨footprintMap hCB ⟨w.val, kuranishiZeroSet_mono _ hAC B w.property⟩,
        (mem_kuranishiZeroSet_iff_footprintMap_mem hCB _).mp w.property⟩ :=
  (rfl)

@[simp]
theorem coe_footprintMapZeroSet (hAC : A ⊆ C) (hCB : C ⊆ B)
    (w : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    (footprintMapZeroSet hAC hCB w : thickened Jfam g n β C) =
      footprintMap hCB ⟨w.val, kuranishiZeroSet_mono _ hAC B w.property⟩ := by
  rw [footprintMapZeroSet_def]

/-- **The cocycle condition through the footprint map between zero sets**: for `A ⊆ C ⊆ B`, the
footprint map of `A ⊆ C` after `footprintMapZeroSet` is the footprint map of `A ⊆ B`. -/
@[simp]
theorem footprintMap_footprintMapZeroSet (hAC : A ⊆ C) (hCB : C ⊆ B)
    (w : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    footprintMap hAC (footprintMapZeroSet hAC hCB w) = footprintMap (hAC.trans hCB) w := by
  rw [footprintMapZeroSet_def]
  exact footprintMap_footprintMap hAC hCB _ _ w.property

/-- **A point over one datum whose footprint is that of a point over `B` extends.** Let `α` be a
datum and `B` a finite set of data. A point of the zero set of the Kuranishi map of `α` whose
image in the thickened space of no data lies in the image of the footprint map of `∅ ⊆ B` lies
in the image of the footprint map of `{α} ⊆ insert α B`. Representatives combine by
`ThickenedMap.exists_restrict_eq_of_isIsomorphic`, applied to `{α}` and `B.erase α`, which are
disjoint and have union `insert α B`. -/
theorem mem_range_footprintMap_of_footprintMap_mem_range [DecidableEq (Datum I M g n)]
    (α : Datum I M g n) (B : Finset (Datum I M g n))
    (z : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) ∅ {α})
    (hz : footprintMap (Finset.empty_subset {α}) z ∈
      Set.range (footprintMap (Jfam := Jfam) (β := β) (Finset.empty_subset B))) :
    z.val ∈ Set.range (footprintMap (Jfam := Jfam) (β := β)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self α B))) := by
  -- The footprint map of `{α} ⊆ insert α B` is that of `{α} ⊆ {α} ∪ B.erase α`.
  suffices ∀ {C : Finset (Datum I M g n)} (hC : {α} ⊆ C), {α} ∪ B.erase α = C →
      z.val ∈ Set.range (footprintMap (Jfam := Jfam) (β := β) hC) from
    this _ (by rw [← Finset.insert_eq, Finset.insert_erase_eq_insert])
  rintro _ - rfl
  obtain ⟨⟨v, hv⟩, hvz⟩ := hz
  obtain ⟨z, hz⟩ := z
  induction z using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  induction v using ObjectProperty.IsoClasses.ind with | h y hy => ?_
  rw [footprintMap_mk, footprintMap_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff] at hvz
  obtain ⟨f⟩ := hvz
  have hx₀ : x.e = 0 :=
    funext fun γ ↦ mk_mem_kuranishiZeroSet_iff.mp hz γ (Finset.notMem_empty _)
  have hy₀ : y.e = 0 :=
    funext fun γ ↦ mk_mem_kuranishiZeroSet_iff.mp hv γ (Finset.notMem_empty _)
  set y' := y.restrict (Finset.erase_subset α B) (fun γ _ ↦ congrFun hy₀ γ) with hy'
  have hy'₀ : y'.e = 0 := funext fun γ ↦ by
    rw [hy', ThickenedMap.restrict_e]
    exact congrFun hy₀ _
  obtain ⟨z', hz'A, -, hz'x, -⟩ := ThickenedMap.exists_restrict_eq_of_isIsomorphic
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase α B)) hx₀ hy'₀
    (Groupoid.inv f ≫ eqToHom (ThickenedMap.restrict_restrict _ _ y _ _).symm)
  refine ⟨⟨ObjectProperty.IsoClasses.mk z' (ThickenedMap.finite_aut z' ⟨α, by simp⟩),
    mk_mem_kuranishiZeroSet_iff.mpr hz'A⟩, ?_⟩
  rw [footprintMap_mk]
  exact ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ (eqToHom hz'x)

/-! ### Intersections and preimages of the images -/

/-- The images of footprint maps of `A ⊆ B` and `A ⊆ B'` with `B = B'` agree. -/
theorem range_footprintMap_eq_of_eq {B' : Finset (Datum I M g n)} (h : A ⊆ B) (h' : A ⊆ B')
    (hB : B = B') :
    range (footprintMap (Jfam := Jfam) (β := β) h) = range (footprintMap h') := by
  subst hB
  rfl

/-- **The intersection of the images of two footprint maps** of `A ⊆ B₁` and `A ⊆ B₂` is the
image of the footprint map of `A ⊆ B₁ ∪ B₂`. Representatives over `B₁` and `B₂` of a point of
the intersection glue to one over `B₁ ∪ B₂` (`ThickenedMap.exists_restrict_eq_of_hom_restrict`).
This is the form of the field `TauCeti.ImplicitAtlas.Core.range_footprintMap_inter`. -/
theorem range_footprintMap_inter [DecidableEq (Datum I M g n)] {B₁ B₂ : Finset (Datum I M g n)}
    (h₁ : A ⊆ B₁) (h₂ : A ⊆ B₂) :
    range (footprintMap (Jfam := Jfam) (β := β) h₁) ∩ range (footprintMap h₂) =
      range (footprintMap (h₁.trans (Finset.subset_union_left (s₂ := B₂)))) := by
  refine Subset.antisymm ?_ fun _ ⟨w, hw⟩ ↦ ⟨⟨footprintMapZeroSet h₁ Finset.subset_union_left w,
    (footprintMap_footprintMapZeroSet _ _ w).trans hw⟩,
      ⟨footprintMapZeroSet h₂ Finset.subset_union_right w,
        (footprintMap_footprintMapZeroSet _ _ w).trans hw⟩⟩
  rintro _ ⟨⟨⟨c₁, hc₁⟩, rfl⟩, ⟨c₂, hc₂⟩, h⟩
  induction c₁ using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  induction c₂ using ObjectProperty.IsoClasses.ind with | h y hy => ?_
  rw [footprintMap_mk, footprintMap_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff] at h
  obtain ⟨f⟩ := h
  obtain ⟨z, hzA, rfl⟩ := ThickenedMap.exists_restrict_eq_of_hom_restrict h₁ h₂
    (mk_mem_kuranishiZeroSet_iff.mp hc₁) _ (Groupoid.inv f)
  refine ⟨⟨ObjectProperty.IsoClasses.mk z ((ThickenedMap.finite_aut_restrict_iff _ _).mp hx),
    mk_mem_kuranishiZeroSet_iff.mpr hzA⟩, ?_⟩
  -- Restricting `z` to `B₁` and then to `A` is restricting it to `A` (`restrict_restrict`).
  rw [footprintMap_mk, footprintMap_mk]
  exact ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _
    (eqToHom (ThickenedMap.restrict_restrict _ _ _ _ _).symm)

/-- **The preimage of the image of a footprint map**: for `A ⊆ B ⊆ C` and a point `c` of the zero
set of the Kuranishi maps of the data of `B \ A`, the image of `c` under the footprint map of
`A ⊆ B` lies in the image of that of `A ⊆ C` exactly when `c` lies in the image of the footprint
map of `B ⊆ C`. This is the form of the field
`TauCeti.ImplicitAtlas.Core.footprintMap_mem_range_iff`. -/
theorem footprintMap_mem_range_iff (hAB : A ⊆ B) (hBC : B ⊆ C)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B) :
    footprintMap hAB c ∈ range (footprintMap (hAB.trans hBC)) ↔
      c.val ∈ range (footprintMap hBC) := by
  classical
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := c
    obtain ⟨w, hw'⟩ := w
    induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
    induction w using ObjectProperty.IsoClasses.ind with | h y hy => ?_
    rw [footprintMap_mk, footprintMap_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff] at hw
    obtain ⟨f⟩ := hw
    -- Glue `x` over `B` and `y` over `C` to a thickened map over `B ∪ C`, which is `C`.
    obtain ⟨z, hzA, hz⟩ := ThickenedMap.exists_restrict_eq_of_hom_restrict hAB (hAB.trans hBC)
      (mk_mem_kuranishiZeroSet_iff.mp hc) _ (Groupoid.inv f)
    rw [← range_footprintMap_eq_of_eq Finset.subset_union_left hBC (Finset.union_eq_right.mpr hBC),
      mk_mem_range_footprintMap_iff]
    exact ⟨z, (ThickenedMap.finite_aut_restrict_iff _ _).mp (hz ▸ hx),
      fun γ hγ ↦ hzA γ fun hγA ↦ hγ (hAB hγA), ⟨eqToHom hz⟩⟩
  · have hc : footprintMap hBC w ∈
        kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B :=
      hw ▸ c.property
    have hw' := (mem_kuranishiZeroSet_iff_footprintMap_mem hBC w).mpr hc
    exact ⟨⟨w.val, hw'⟩, (footprintMap_footprintMap hAB hBC w hc hw').symm.trans
      (congrArg (footprintMap hAB) (Subtype.ext hw))⟩

end StableMap

end SymplecticGeometry

end
