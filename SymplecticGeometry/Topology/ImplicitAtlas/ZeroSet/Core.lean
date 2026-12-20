/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Atlas

/-!
# The data and axioms of the atlas of a section

Let `B` be a manifold over a model `IB`, `V → B` a vector bundle with model fibre `F`, and `s` a
section of `V`. This file assembles the thickenings, Kuranishi maps and footprint maps of the
atlas of `s` (`SymplecticGeometry.SectionThickeningIndex`), together with a family `R` of regular
loci, into a `TauCeti.ImplicitAtlas.Core` on the zero set `{b | s b = 0}`, indexed by
`SectionThickeningIndex IB F V`, with trivial isotropy groups
(`SymplecticGeometry.sectionZeroSetAtlasCore`). With the regular loci that
`ZeroSet/SectionAtlas.lean` passes in, it holds the data and axioms of Pardon's implicit atlas on
the zero set of a section (Definition 5.3.1) other than its boundaries and its local product
model, up to the changes listed in the docstrings of `SymplecticGeometry.sectionZeroSetAtlas` and
`SymplecticGeometry.sectionZeroSetAtlasOfBoundaryless`; for other loci it is only these data and
axioms.

The regular loci are a parameter, subject to the axioms of `TauCeti.ImplicitAtlas.Core` that
concern them and not the groups: they are open, they are compatible with the footprint maps, and
their footprints cover the zero set, which is asked here of the points `(b, 0)` of the
thickenings `X_{α}`. Over the half-space `𝓡∂ (m + 1)`, `ZeroSet/SectionAtlas.lean` takes the loci
`SectionThickeningIndex.regLocus`, and over a boundaryless model the loci
`SectionThickeningIndex.transverseLocus`, so that the data and axioms of both atlases are
assembled here once.

The equivariance and freeness axioms hold because the groups are trivial. The lemmas
`baseHomeomorph_sectionZeroSetAtlasCore`, `kuranishi_sectionZeroSetAtlasCore`,
`regLocus_sectionZeroSetAtlasCore` and `coe_footprintMap_sectionZeroSetAtlasCore` read each
datum back as the definitions of `ZeroSet/Atlas.lean` and the given loci. Both atlases of
`ZeroSet/SectionAtlas.lean` have a `@[simp]` lemma `toCore_…` that rewrites their core to this one,
so that the `baseHomeomorph`, `kuranishi` and `regLocus` lemmas read back their data too. The
footprint maps of the atlases have their own lemmas in `ZeroSet/SectionAtlas.lean`, since the type
of a footprint map's argument depends on the atlas and `toCore_…` cannot rewrite under it.

The assembly adapts Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.toCore`, the same
construction for a map on an open subset of a vector space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 5.3.1.
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

open SectionThickeningIndex

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (Bundle.TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V]
  [DecidableEq (SectionThickeningIndex IB F V)]
  {s : (b : B) → V b}

-- Exposed so that `sectionZeroSetAtlas` and `sectionZeroSetAtlasOfBoundaryless`
-- (`ZeroSet/SectionAtlas.lean`) can pass the fields of this structure to the chart theorems, which
-- are stated for the definitions of `ZeroSet/Atlas.lean`.
variable (s) in
/-- **The data and axioms of the atlas of a section** `s` of `V`, other than its boundaries and its
local product model (Pardon, Definition 5.3.1): the `TauCeti.ImplicitAtlas.Core` on the zero set
`{b | s b = 0}` indexed by `SectionThickeningIndex IB F V`, with trivial isotropy groups,
obstruction spaces `ℝ^{n_α}`, thickenings `X_I` (`SectionThickeningIndex.thickening`), Kuranishi
maps the coordinates `e_α`, footprint maps forgetting the coordinates outside `I`, and regular loci
the sets `R I`. These must be open (`hR`); a point of `Z_IJ` whose footprint lies in `R I` must lie
in `R J` (`hRf`); and for every zero `b` of `s` there must be an index `α` such that `(b, 0)` is a
point of `X_{α}` in `R {α}` (`hRc`). -/
@[expose] noncomputable def sectionZeroSetAtlasCore
    (R : (I : Finset (SectionThickeningIndex IB F V)) → Set (thickening s I))
    (hR : ∀ I, IsOpen (R I))
    (hRf : ∀ {I J} (h : I ⊆ J) (x : TauCeti.kuranishiZeroSet (kuranishi s) I J),
      footprintMap s h x ∈ R I → x.val ∈ R J)
    (hRc : ∀ b, s b = 0 → ∃ α : SectionThickeningIndex IB F V,
      ∃ hx : ((b, 0) : B × ((β : ({α} : Finset _)) → Obstruction β.val)) ∈ thickening s {α},
        (⟨(b, 0), hx⟩ : thickening s {α}) ∈ R {α}) :
    TauCeti.ImplicitAtlas.Core (fun _ : SectionThickeningIndex IB F V ↦ Unit)
      Obstruction (fun _ ↦ 1) (fun I ↦ thickening s I) (fun _ ↦ 1) {b | s b = 0} where
  baseHomeomorph := baseHomeomorph s
  kuranishi := kuranishi s
  continuous_kuranishi := continuous_kuranishi s
  kuranishi_act _ _ _ _ := rfl
  regLocus := R
  isOpen_regLocus := hR
  act_mem_regLocus _ _ _ hx := hx
  footprintMap _ _ h := footprintMap s h
  continuous_footprintMap _ _ := continuous_footprintMap
  footprintMap_act _ _ _ _ _ _ := rfl
  footprintMap_self := footprintMap_self
  footprintMap_footprintMap _ _ _ := footprintMap_footprintMap
  kuranishi_footprintMap _ _ := kuranishi_footprintMap
  isOpen_range_footprintMap _ _ := isOpen_range_footprintMap
  range_footprintMap_inter _ _ _ := range_footprintMap_inter
  footprintMap_mem_range_iff _ _ _ := footprintMap_mem_range_iff
  isQuotientMap_footprintMap _ _ := isQuotientMap_footprintMap
  footprintMap_eq_footprintMap_iff _ _ h x y :=
    ⟨fun hxy ↦ ⟨1, rfl, by simpa using congrArg Subtype.val (footprintMap_injective h hxy)⟩,
      fun ⟨_, _, hxy⟩ ↦ congrArg _ (Subtype.ext (by simpa using hxy))⟩
  mem_regLocus_of_footprintMap_mem _ _ h := hRf h
  eq_one_of_act_eq _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  exists_footprintMap_eq y := by
    obtain ⟨α, hx, hreg⟩ := hRc y.val y.property
    exact ⟨{α}, ⟨⟨(y.val, 0), hx⟩, TauCeti.mem_kuranishiZeroSet.2 fun _ _ ↦ by simp⟩, hreg,
      Subtype.ext (by simp)⟩

variable {R : (I : Finset (SectionThickeningIndex IB F V)) → Set (thickening s I)}
  {hR : ∀ I, IsOpen (R I)}
  {hRf : ∀ {I J} (h : I ⊆ J) (x : TauCeti.kuranishiZeroSet (kuranishi s) I J),
    footprintMap s h x ∈ R I → x.val ∈ R J}
  {hRc : ∀ b, s b = 0 → ∃ α : SectionThickeningIndex IB F V,
    ∃ hx : ((b, 0) : B × ((β : ({α} : Finset _)) → Obstruction β.val)) ∈ thickening s {α},
      (⟨(b, 0), hx⟩ : thickening s {α}) ∈ R {α}}

/-- The identification of `X_∅` with the zero set in the atlas of a section is
`SectionThickeningIndex.baseHomeomorph`. -/
@[simp]
theorem baseHomeomorph_sectionZeroSetAtlasCore :
    (sectionZeroSetAtlasCore s R hR hRf hRc).baseHomeomorph = baseHomeomorph s :=
  (rfl)

/-- The Kuranishi map `s_α` of the atlas of a section is `SectionThickeningIndex.kuranishi`, the
coordinate `e_α`. -/
@[simp]
theorem kuranishi_sectionZeroSetAtlasCore (J : Finset (SectionThickeningIndex IB F V))
    (α : J) (x : thickening s J) :
    (sectionZeroSetAtlasCore s R hR hRf hRc).kuranishi J α x = kuranishi s J α x :=
  (rfl)

/-- The regular locus of `X_I` in the atlas of a section is the given locus `R I`. -/
@[simp]
theorem regLocus_sectionZeroSetAtlasCore (I : Finset (SectionThickeningIndex IB F V)) :
    (sectionZeroSetAtlasCore s R hR hRf hRc).regLocus I = R I :=
  (rfl)

/-- The footprint map `ψ_IJ` of the atlas of a section keeps the base point and the coordinates
`e_I`, as `SectionThickeningIndex.footprintMap` does. -/
@[simp]
theorem coe_footprintMap_sectionZeroSetAtlasCore
    {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (sectionZeroSetAtlasCore s R hR hRf hRc).kuranishi I J) :
    ((sectionZeroSetAtlasCore s R hR hRf hRc).footprintMap h x :
        B × ((α : I) → Obstruction α.val)) =
      (x.val.val.1, Finset.restrict₂ (π := Obstruction) h x.val.val.2) :=
  coe_footprintMap h x

end SymplecticGeometry

end
