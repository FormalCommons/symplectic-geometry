/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Topology
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.RegLocus
public import TauCeti.RepresentationTheory.Intertwining.Transport
public import TauCeti.Topology.ImplicitAtlas.Subatlas
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.FootprintMap
import SymplecticGeometry.Algebra.Group.Pi.Finset

/-!
# The index type of the Gromov–Witten atlas

The library's implicit atlas on the moduli space of stable maps ([Pardon2016], §9.2) is indexed,
for a family `𝒰 : ∀ r, Set (CurveChart g n r)` of charts of stable curves, by the thickening
data whose charts lie in `𝒰` and have unfoldings at every point of their base. For data whose
charts have unfoldings the regular locus does not depend on a choice of unfoldings
(`SymplecticGeometry.StableMap.mem_regLocus_iff_forall`). The family restricts the charts
further: nothing ties together the unfoldings of a chart at different points of its base, while
the gluing hypothesis needs them to vary smoothly with the point, as they do on the orbifold
charts of the Deligne–Mumford spaces, the intended family. This
file sets up that index type and the data of the atlas on it, in the form that Tau Ceti's
`TauCeti.ImplicitAtlas` asks for:

* `SymplecticGeometry.StableMap.UnfoldableDatum I M 𝒰`, the subtype of the thickening data
  `SymplecticGeometry.StableMap.Datum I M g n` whose charts lie in
  `SymplecticGeometry.StableMap.unfoldableCharts 𝒰`, the charts of `𝒰` that have unfoldings
  (`SymplecticGeometry.CurveChart.HasUnfoldings`). It embeds in the data by
  `Function.Embedding.subtype _`, and a finite set `S` of it gives the finite set of data
  `S.map (Function.Embedding.subtype _)`, whose thickened space and regular locus are those of
  the atlas.
* `SymplecticGeometry.StableMap.UnfoldableDatum.E α`, the obstruction space of the datum lifted to
  `Type 1` by `ULift`, with the representation `SymplecticGeometry.StableMap.UnfoldableDatum.ρ α`
  of the group of the datum carried across `ULift.moduleEquiv` by Tau Ceti's
  `Representation.transport`. The orientation sheaves of an implicit atlas ask for the obstruction
  spaces in the universe of the thickened spaces, which is `Type 1`.
* `SymplecticGeometry.StableMap.liftKuranishi`, the Kuranishi maps with values in the lifted
  obstruction spaces; they have the zero sets of `SymplecticGeometry.StableMap.kuranishi`
  (`SymplecticGeometry.StableMap.kuranishiZeroSet_liftKuranishi`).
* The Kuranishi maps and the actions of the atlas are Tau Ceti's relabellings
  `TauCeti.ImplicitAtlas.relabelKuranishi (Function.Embedding.subtype _) liftKuranishi` and
  `TauCeti.ImplicitAtlas.relabelAct (Function.Embedding.subtype _) (act Jfam β)`, which get no new
  name here. The notations `𝒦[Jfam, β]` and `𝒵[Jfam, β]`, scoped in
  `SymplecticGeometry.StableMap.UnfoldableDatum`, stand for these Kuranishi maps and their zero
  sets, in this file and in `Gromov.lean`.
* `SymplecticGeometry.StableMap.unfoldableFootprintMap h`, for finite sets `S ⊆ T` of the index
  type, the footprint map `SymplecticGeometry.StableMap.footprintMap` of their images, read on the
  zero set of the relabelled Kuranishi maps through the equality of zero sets
  `SymplecticGeometry.StableMap.kuranishiZeroSet_relabelKuranishi_liftKuranishi`. It is built as
  Tau Ceti's private `TauCeti.ImplicitAtlas.relabelFootprintMap`
  (`TauCeti/Topology/ImplicitAtlas/Subatlas.lean`), which does the same for the footprint maps of
  an implicit atlas, and its lemmas follow the proofs of the fields of
  `TauCeti.ImplicitAtlas.relabel` there.

The lemmas of `Thickening/Basic.lean`, `Thickening/Topology.lean`, `Thickening/FootprintMap.lean`,
`Thickening/Regular/RegLocus.lean` and `Thickening/Regular/FootprintMap.lean` that state the
fields of `TauCeti.ImplicitAtlas.Core` are transferred to these data: the continuity and
equivariance of the Kuranishi maps, the invariance of the regular loci under the actions, the
freeness of the actions of the forgotten groups over the regular loci, the continuity of the
footprint maps, their compatibilities with the Kuranishi maps, with the identities, with each other
and with the actions, their fibres, their images, the intersections and preimages of those images,
and the regularity of the points whose footprint is regular.
The relabelled actions are the actions of the images through Tau Ceti's
`MulEquiv.piFinsetMap` (`SymplecticGeometry.StableMap.relabelAct_act_apply`). The footprint maps
and the relabelled actions keep the parameter of the thickened spaces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.2, Definitions 9.2.3–9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff
open TauCeti TauCeti.ImplicitAtlas Set

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {𝒰 : ∀ r, Set (CurveChart g n r)}

variable (I M) in
/-- **The index type of the Gromov–Witten atlas** for a family `𝒰` of charts of stable curves:
the thickening data whose chart lies in the family and has an unfolding at every point of its
base (`unfoldableCharts`). -/
abbrev UnfoldableDatum (𝒰 : ∀ r, Set (CurveChart g n r)) : Type 1 :=
  {α : Datum I M g n // α.chart ∈ unfoldableCharts 𝒰 α.r}

namespace UnfoldableDatum

/-- The chart of a datum of the index type lies in the family. -/
theorem chart_mem (α : UnfoldableDatum I M 𝒰) : α.val.chart ∈ 𝒰 α.val.r :=
  (mem_unfoldableCharts_iff.mp α.property).1

/-- The chart of a datum of the index type has unfoldings. -/
theorem hasUnfoldings (α : UnfoldableDatum I M 𝒰) : α.val.chart.HasUnfoldings :=
  (mem_unfoldableCharts_iff.mp α.property).2

/-- The chart of a datum in the image of a finite set of the index type lies in the family. -/
theorem chart_mem_of_mem_map {T : Finset (UnfoldableDatum I M 𝒰)} {α : Datum I M g n}
    (hα : α ∈ T.map (Function.Embedding.subtype _)) : α.chart ∈ 𝒰 α.r := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hα
  exact chart_mem a

/-- The obstruction space of a datum of the index type, lifted from `Type` to `Type 1`. -/
abbrev E (α : UnfoldableDatum I M 𝒰) : Type 1 :=
  ULift.{1} α.val.E

/-- The representation of the group of a datum of the index type on its lifted obstruction space
`UnfoldableDatum.E α`: the representation `α.val.ρ` carried across `ULift.moduleEquiv`. -/
def ρ (α : UnfoldableDatum I M 𝒰) : Representation ℝ α.val.Γ (E α) :=
  α.val.ρ.transport ULift.moduleEquiv.symm

theorem ρ_def (α : UnfoldableDatum I M 𝒰) :
    ρ α = α.val.ρ.transport ULift.moduleEquiv.symm :=
  (rfl)

@[simp]
theorem ρ_apply (α : UnfoldableDatum I M 𝒰) (γ : α.val.Γ) (e : E α) :
    ρ α γ e = ULift.up (α.val.ρ γ e.down) := by
  rw [ρ_def, Representation.transport_apply, ULift.moduleEquiv_symm_apply,
    LinearEquiv.symm_symm, ULift.moduleEquiv_apply]

end UnfoldableDatum

variable (Jfam β) in
/-- The Kuranishi map of a datum `α` of a finite set `A` of data, with values in the obstruction
space of `α` lifted to `Type 1`. -/
def liftKuranishi (A : Finset (Datum I M g n)) (α : A) :
    thickened Jfam g n β A → ULift.{1} α.val.E :=
  ULift.up ∘ kuranishi A α

theorem liftKuranishi_def (A : Finset (Datum I M g n)) (α : A) :
    liftKuranishi Jfam β A α = ULift.up ∘ kuranishi A α :=
  (rfl)

@[simp]
theorem liftKuranishi_apply (A : Finset (Datum I M g n)) (α : A) (c : thickened Jfam g n β A) :
    liftKuranishi Jfam β A α c = ULift.up (kuranishi A α c) :=
  (rfl)

/-- The lifted Kuranishi maps have the zero sets of the Kuranishi maps. -/
@[simp]
theorem kuranishiZeroSet_liftKuranishi (A B : Finset (Datum I M g n)) :
    kuranishiZeroSet (E := fun α : Datum I M g n ↦ ULift.{1} α.E) (liftKuranishi Jfam β) A B =
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B := by
  ext c
  simp only [mem_kuranishiZeroSet, liftKuranishi_apply, ULift.ext_iff, ULift.zero_down]

/-! ### The relabelled data -/

namespace UnfoldableDatum

/-- The Kuranishi maps of the atlas: Tau Ceti's relabelling of the lifted Kuranishi maps along the
embedding of the index type in the data. -/
scoped notation "𝒦[" Jfam ", " β "]" =>
  relabelKuranishi (T := fun A ↦ thickened Jfam _ _ β A)
    (E := fun α : Datum _ _ _ _ ↦ ULift (Datum.E α)) (Function.Embedding.subtype _)
    (liftKuranishi Jfam β)

/-- The zero sets of the Kuranishi maps of the atlas. -/
scoped notation "𝒵[" Jfam ", " β "]" =>
  kuranishiZeroSet (T := fun S ↦ thickened Jfam _ _ β (Finset.map (Function.Embedding.subtype _) S))
    (E := fun α ↦ ULift (Datum.E (Function.Embedding.subtype _ α))) 𝒦[Jfam, β]

end UnfoldableDatum

open scoped UnfoldableDatum

variable {S T U : Finset (UnfoldableDatum I M 𝒰)}

variable (Jfam β) in
/-- The zero sets of the relabelled lifted Kuranishi maps are those of the Kuranishi maps of the
images of the finite sets in the data. -/
theorem kuranishiZeroSet_relabelKuranishi_liftKuranishi (S T : Finset (UnfoldableDatum I M 𝒰)) :
    𝒵[Jfam, β] S T =
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α)
        (S.map (Function.Embedding.subtype _)) (T.map (Function.Embedding.subtype _)) :=
  (kuranishiZeroSet_relabelKuranishi _ _ S T).trans (kuranishiZeroSet_liftKuranishi _ _)

/-- The Kuranishi map of `T \ S` of the atlas, at a datum `α`, is the Kuranishi map of the image
of `T` in the data at the underlying datum of `α`, lifted to `Type 1`. -/
theorem kuranishiSdiff_relabelKuranishi_liftKuranishi [DecidableEq (UnfoldableDatum I M 𝒰)]
    (S T : Finset (UnfoldableDatum I M 𝒰))
    (y : thickened Jfam g n β (T.map (Function.Embedding.subtype _))) (α : ↥(T \ S)) :
    kuranishiSdiff (E := fun α ↦ ULift (Datum.E (Function.Embedding.subtype _ α))) 𝒦[Jfam, β]
      S T y α =
      ULift.up (kuranishi _
        ⟨α.val.val, Finset.mem_map_of_mem _ (Finset.mem_sdiff.1 α.property).1⟩ y) := by
  rw [kuranishiSdiff_apply, relabelKuranishi_apply, liftKuranishi_apply]
  simp only [Function.Embedding.coe_subtype]

variable [TopologicalSpace P]

/-- The lifted Kuranishi maps are continuous. -/
@[fun_prop]
theorem continuous_liftKuranishi (A : Finset (Datum I M g n)) (α : A) :
    Continuous (liftKuranishi Jfam β A α) :=
  continuous_uliftUp.comp (continuous_kuranishi α)

/-- The relabelled lifted Kuranishi maps are continuous. This is the form of the field
`TauCeti.ImplicitAtlas.Core.continuous_kuranishi`. -/
@[fun_prop]
theorem continuous_relabelKuranishi_liftKuranishi (T : Finset (UnfoldableDatum I M 𝒰))
    (α : T) :
    Continuous (𝒦[Jfam, β] T α) :=
  (continuous_liftKuranishi _ _).congr fun c ↦ (relabelKuranishi_apply
    (T := fun A ↦ thickened Jfam g n β A) (E := fun α : Datum I M g n ↦ ULift α.E) _
    (liftKuranishi Jfam β) T α c).symm

/-- The relabelled action of the groups of the data of a finite set of the index type is the action
of the groups of the data of its image, through the relabelling isomorphism
`MulEquiv.piFinsetMap`. -/
theorem relabelAct_act_apply (S : Finset (UnfoldableDatum I M 𝒰)) (γ : (α : S) → α.val.val.Γ)
    (c : thickened Jfam g n β (S.map (Function.Embedding.subtype _))) :
    relabelAct (Function.Embedding.subtype _) (act Jfam β) S γ c =
      MulEquiv.piFinsetMap (fun α : Datum I M g n ↦ α.Γ) (Function.Embedding.subtype _) S γ • c :=
  (congrArg (⇑· c) (relabelAct_apply _ _ _ _)).trans (act_apply _ _)

/-- **The relabelled lifted Kuranishi maps are equivariant** for the relabelled actions and the
lifted representations. This is the form of the field `TauCeti.ImplicitAtlas.Core.kuranishi_act`.
-/
theorem relabelKuranishi_liftKuranishi_relabelAct (T : Finset (UnfoldableDatum I M 𝒰))
    (α : T) (γ : (α : T) → α.val.val.Γ)
    (c : thickened Jfam g n β (T.map (Function.Embedding.subtype _))) :
    𝒦[Jfam, β] T α (relabelAct (Function.Embedding.subtype _) (act Jfam β) T γ c) =
      UnfoldableDatum.ρ α.val (γ α) (𝒦[Jfam, β] T α c) := by
  rw [relabelKuranishi_apply, relabelKuranishi_apply, liftKuranishi_apply, liftKuranishi_apply,
    relabelAct_act_apply, kuranishi_act]
  exact (congrArg (fun γ' ↦ ULift.up (α.val.val.ρ γ' _))
    (MulEquiv.piFinsetMap_apply_mk (fun α : Datum I M g n ↦ α.Γ) (Function.Embedding.subtype _)
      T γ α)).trans
    (UnfoldableDatum.ρ_apply _ _ _).symm

/-- **The regular loci are invariant under the relabelled actions.** This is the form of the
field `TauCeti.ImplicitAtlas.Core.act_mem_regLocus`. -/
theorem relabelAct_mem_regLocus [FiniteDimensional ℝ F] [T2Space M]
    (γ : (α : S) → α.val.val.Γ) {c : thickened Jfam g n β (S.map (Function.Embedding.subtype _))}
    (hc : c ∈ regLocus Jfam β (S.map (Function.Embedding.subtype _))) :
    relabelAct (Function.Embedding.subtype _) (act Jfam β) S γ c ∈
      regLocus Jfam β (S.map (Function.Embedding.subtype _)) := by
  rw [relabelAct_act_apply]
  exact act_mem_regLocus _ hc

/-! ### The footprint maps -/

/-- **The footprint map of the atlas** for finite sets `S ⊆ T` of the index type: the footprint
map of their images in the data, on the zero set of the relabelled lifted Kuranishi maps, which
is that of the Kuranishi maps of the images
(`kuranishiZeroSet_relabelKuranishi_liftKuranishi`). -/
def unfoldableFootprintMap (h : S ⊆ T) :
    𝒵[Jfam, β] S T → thickened Jfam g n β (S.map (Function.Embedding.subtype _)) :=
  footprintMap (Finset.map_subset_map.2 h) ∘
    Homeomorph.setCongr (kuranishiZeroSet_relabelKuranishi_liftKuranishi Jfam β S T)

theorem unfoldableFootprintMap_def (h : S ⊆ T) :
    unfoldableFootprintMap (Jfam := Jfam) (β := β) h =
      footprintMap (Finset.map_subset_map.2 h) ∘
        Homeomorph.setCongr (kuranishiZeroSet_relabelKuranishi_liftKuranishi Jfam β S T) :=
  (rfl)

/-- The footprint map of the atlas at a point is the footprint map of the images in the data at
the same point. -/
theorem unfoldableFootprintMap_apply (h : S ⊆ T) (c : 𝒵[Jfam, β] S T) :
    unfoldableFootprintMap h c = footprintMap (Finset.map_subset_map.2 h)
      ⟨c.val, kuranishiZeroSet_relabelKuranishi_liftKuranishi Jfam β S T ▸ c.property⟩ := by
  rw [unfoldableFootprintMap_def, Function.comp_apply, Homeomorph.setCongr_apply]

/-- The footprint maps of the atlas are continuous (`continuous_footprintMap`). This is the form
of the field `TauCeti.ImplicitAtlas.Core.continuous_footprintMap`. -/
@[fun_prop]
theorem continuous_unfoldableFootprintMap (h : S ⊆ T) :
    Continuous (unfoldableFootprintMap (Jfam := Jfam) (β := β) h) := by
  rw [unfoldableFootprintMap_def]
  exact (continuous_footprintMap _).comp (Homeomorph.continuous _)

/-- **The relabelled lifted Kuranishi maps commute with the footprint maps of the atlas.** This
is the form of the field `TauCeti.ImplicitAtlas.Core.kuranishi_footprintMap`. -/
theorem relabelKuranishi_liftKuranishi_unfoldableFootprintMap (h : S ⊆ T)
    (c : 𝒵[Jfam, β] S T) (α : S) :
    𝒦[Jfam, β] S α (unfoldableFootprintMap h c) =
      𝒦[Jfam, β] T ⟨α, h α.property⟩ c.val := by
  rw [relabelKuranishi_apply, relabelKuranishi_apply, liftKuranishi_apply, liftKuranishi_apply,
    unfoldableFootprintMap_apply, kuranishi_footprintMap]

/-- **The footprint map of the atlas for `S ⊆ S` is the identity.** This is the form of the
field `TauCeti.ImplicitAtlas.Core.footprintMap_self`. -/
@[simp]
theorem unfoldableFootprintMap_self (S : Finset (UnfoldableDatum I M 𝒰))
    (c : thickened Jfam g n β (S.map (Function.Embedding.subtype _))) :
    unfoldableFootprintMap (subset_refl S) ⟨c, mem_kuranishiZeroSet_self
      (T := fun S ↦ thickened Jfam g n β (S.map (Function.Embedding.subtype _))) _ c⟩ = c := by
  rw [unfoldableFootprintMap_apply]
  exact footprintMap_self _ c

/-- **The cocycle condition** for the footprint maps of the atlas. This is the form of the field
`TauCeti.ImplicitAtlas.Core.footprintMap_footprintMap`. -/
theorem unfoldableFootprintMap_unfoldableFootprintMap (hST : S ⊆ T) (hTU : T ⊆ U)
    (c : 𝒵[Jfam, β] T U)
    (hc : unfoldableFootprintMap hTU c ∈ 𝒵[Jfam, β] S T) (hc' : c.val ∈ 𝒵[Jfam, β] S U) :
    unfoldableFootprintMap hST ⟨unfoldableFootprintMap hTU c, hc⟩ =
      unfoldableFootprintMap (hST.trans hTU) ⟨c, hc'⟩ := by
  simp only [unfoldableFootprintMap_apply]
  exact footprintMap_footprintMap _ _ ⟨c.val, _⟩ _ _

/-- **The footprint maps of the atlas are equivariant** for the relabelled actions, the groups of
the data of `T` acting on the thickened space of `S` through their restriction to `S`. This is the
form of the field `TauCeti.ImplicitAtlas.Core.footprintMap_act`. -/
theorem unfoldableFootprintMap_relabelAct (h : S ⊆ T) (γ : (α : T) → α.val.val.Γ)
    (c : 𝒵[Jfam, β] S T)
    (hc : relabelAct (Function.Embedding.subtype _) (act Jfam β) T γ c.val ∈ 𝒵[Jfam, β] S T) :
    unfoldableFootprintMap h ⟨relabelAct (Function.Embedding.subtype _) (act Jfam β) T γ c.val,
        hc⟩ =
      relabelAct (Function.Embedding.subtype _) (act Jfam β) S
        (Finset.restrict₂ (π := fun α : UnfoldableDatum I M 𝒰 ↦ α.val.Γ) h γ)
        (unfoldableFootprintMap h c) := by
  simp only [unfoldableFootprintMap_apply, relabelAct_act_apply]
  exact (footprintMap_act (Finset.map_subset_map.2 h) _ ⟨c.val, _⟩ _).trans
    (congrArg (· • _) (MulEquiv.restrict₂_piFinsetMap (fun α : Datum I M g n ↦ α.Γ)
      (Function.Embedding.subtype _) h γ))

/-- **The footprint maps of the atlas keep the parameter** (`thickened.param_footprintMap`). -/
@[simp]
theorem thickened.param_unfoldableFootprintMap (h : S ⊆ T) (c : 𝒵[Jfam, β] S T) :
    thickened.param (S.map (Function.Embedding.subtype _)) (unfoldableFootprintMap h c) =
      thickened.param (T.map (Function.Embedding.subtype _)) c.val := by
  rw [unfoldableFootprintMap_apply, thickened.param_footprintMap]

/-- **The relabelled actions keep the parameter** (`thickened.param_smul`). -/
theorem thickened.param_relabelAct (S : Finset (UnfoldableDatum I M 𝒰))
    (γ : (α : S) → α.val.val.Γ)
    (c : thickened Jfam g n β (S.map (Function.Embedding.subtype _))) :
    thickened.param (S.map (Function.Embedding.subtype _))
        (relabelAct (Function.Embedding.subtype _) (act Jfam β) S γ c) =
      thickened.param (S.map (Function.Embedding.subtype _)) c := by
  rw [relabelAct_act_apply, thickened.param_smul]

/-- **The fibres of a footprint map of the atlas are the orbits of the groups of the forgotten
data** for the relabelled actions (`footprintMap_eq_footprintMap_iff`), through the relabelling
isomorphism `MulEquiv.piFinsetMap`. This is the form of the field
`TauCeti.ImplicitAtlas.Core.footprintMap_eq_footprintMap_iff`. -/
theorem unfoldableFootprintMap_eq_unfoldableFootprintMap_iff (h : S ⊆ T)
    (c c' : 𝒵[Jfam, β] S T) :
    unfoldableFootprintMap h c = unfoldableFootprintMap h c' ↔
      ∃ γ : (α : T) → α.val.val.Γ,
        Finset.restrict₂ (π := fun α : UnfoldableDatum I M 𝒰 ↦ α.val.Γ) h γ = 1 ∧
          relabelAct (Function.Embedding.subtype _) (act Jfam β) T γ c.val = c'.val := by
  rw [unfoldableFootprintMap_apply, unfoldableFootprintMap_apply,
    footprintMap_eq_footprintMap_iff]
  simp only [relabelAct_act_apply]
  constructor
  · rintro ⟨γ, hγ, hcc'⟩
    let Φ := MulEquiv.piFinsetMap (fun α : Datum I M g n ↦ α.Γ) (Function.Embedding.subtype _) T
    refine ⟨Φ.symm γ, ?_, by rwa [MulEquiv.apply_symm_apply]⟩
    exact (MulEquiv.restrict₂_piFinsetMap_eq_one_iff (fun α : Datum I M g n ↦ α.Γ) _ h
      (Φ.symm γ)).1 (by rwa [MulEquiv.apply_symm_apply])
  · rintro ⟨γ, hγ, hcc'⟩
    exact ⟨_, (MulEquiv.restrict₂_piFinsetMap_eq_one_iff (fun α : Datum I M g n ↦ α.Γ)
      (Function.Embedding.subtype _) h γ).2 hγ, hcc'⟩

/-- **The groups of the forgotten data act freely over the regular loci** for the relabelled
actions: a family `γ` of elements of the groups of the data of `T`, trivial at the data of `S`,
that fixes a point of the zero set whose footprint over `S` is regular, is trivial. It is
`eq_one_of_act_eq` for the images in the data, through the relabelling isomorphism
`MulEquiv.piFinsetMap`. This is the form of the field
`TauCeti.ImplicitAtlas.Core.eq_one_of_act_eq`. -/
theorem eq_one_of_relabelAct_eq [FiniteDimensional ℝ F] [T2Space M] (h : S ⊆ T)
    (c : 𝒵[Jfam, β] S T)
    (hc : unfoldableFootprintMap h c ∈ regLocus Jfam β (S.map (Function.Embedding.subtype _)))
    (γ : (α : T) → α.val.val.Γ)
    (hγ : Finset.restrict₂ (π := fun α : UnfoldableDatum I M 𝒰 ↦ α.val.Γ) h γ = 1)
    (hγc : relabelAct (Function.Embedding.subtype _) (act Jfam β) T γ c.val = c.val) :
    γ = 1 := by
  rw [relabelAct_act_apply] at hγc
  rw [unfoldableFootprintMap_apply] at hc
  exact (MulEquiv.piFinsetMap (fun α : Datum I M g n ↦ α.Γ) (Function.Embedding.subtype _)
    T).map_eq_one_iff.1 (eq_one_of_act_eq _ _ hc _
      ((MulEquiv.restrict₂_piFinsetMap_eq_one_iff (fun α : Datum I M g n ↦ α.Γ)
        (Function.Embedding.subtype _) h γ).2 hγ)
      hγc)

/-- The image of the footprint map of the atlas for `S ⊆ T` is that of the footprint map of the
images in the data, which `range_footprintMap` describes. -/
theorem range_unfoldableFootprintMap (h : S ⊆ T) :
    range (unfoldableFootprintMap (Jfam := Jfam) (β := β) h) =
      range (footprintMap (Jfam := Jfam) (β := β) (Finset.map_subset_map.2 h)) := by
  rw [unfoldableFootprintMap_def]
  exact (Homeomorph.setCongr _).surjective.range_comp _

/-- **The intersection of the images of two footprint maps of the atlas** for `S ⊆ T₁` and
`S ⊆ T₂` is the image of the footprint map of the atlas for `S ⊆ T₁ ∪ T₂`
(`range_footprintMap_inter`, with `Finset.map_union`). This is the form of the field
`TauCeti.ImplicitAtlas.Core.range_footprintMap_inter`. -/
theorem range_unfoldableFootprintMap_inter [DecidableEq (UnfoldableDatum I M 𝒰)]
    {T₁ T₂ : Finset (UnfoldableDatum I M 𝒰)} (h₁ : S ⊆ T₁) (h₂ : S ⊆ T₂) :
    range (unfoldableFootprintMap (Jfam := Jfam) (β := β) h₁) ∩
        range (unfoldableFootprintMap h₂) =
      range (unfoldableFootprintMap (h₁.trans (Finset.subset_union_left (s₂ := T₂)))) := by
  classical
  simp only [range_unfoldableFootprintMap]
  rw [range_footprintMap_inter]
  exact range_footprintMap_eq_of_eq _ _ (Finset.map_union T₁ T₂).symm

/-- **The preimage of the image of a footprint map of the atlas**: for `S ⊆ T ⊆ U` and a point
`c` of the zero set of the Kuranishi maps of the atlas of the data of `T \ S`, the image of `c`
under the footprint map of the atlas for `S ⊆ T` lies in the image of that for `S ⊆ U` exactly
when `c` lies in the image of that for `T ⊆ U` (`footprintMap_mem_range_iff`). This is the form
of the field `TauCeti.ImplicitAtlas.Core.footprintMap_mem_range_iff`. -/
theorem unfoldableFootprintMap_mem_range_iff (hST : S ⊆ T) (hTU : T ⊆ U) (c : 𝒵[Jfam, β] S T) :
    unfoldableFootprintMap hST c ∈ range (unfoldableFootprintMap (hST.trans hTU)) ↔
      c.val ∈ range (unfoldableFootprintMap hTU) := by
  simp only [range_unfoldableFootprintMap, unfoldableFootprintMap_apply]
  exact footprintMap_mem_range_iff _ _ ⟨c.val, _⟩

/-- **Regularity pulls back along the footprint maps of the atlas**: a point of the zero set of the
Kuranishi maps of the data of `T \ S` whose image under the footprint map of the atlas is in the
regular locus of the image of `S` is in the regular locus of the image of `T`. The charts of the
data of the index type have unfoldings, as `mem_regLocus_of_footprintMap_mem` asks. This is the
form of the field `TauCeti.ImplicitAtlas.Core.mem_regLocus_of_footprintMap_mem`. -/
theorem mem_regLocus_of_unfoldableFootprintMap_mem [FiniteDimensional ℝ F] [T2Space M]
    (h : S ⊆ T) (c : 𝒵[Jfam, β] S T)
    (hc : unfoldableFootprintMap h c ∈ regLocus Jfam β (S.map (Function.Embedding.subtype _))) :
    c.val ∈ regLocus Jfam β (T.map (Function.Embedding.subtype _)) := by
  rw [unfoldableFootprintMap_apply] at hc
  refine mem_regLocus_of_footprintMap_mem _ (fun α _ ↦ ?_) _ hc
  obtain ⟨a, -, ha⟩ := Finset.mem_map.1 α.property
  exact ha ▸ a.hasUnfoldings

end StableMap

end SymplecticGeometry

end
