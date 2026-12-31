/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.Proper
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Iterate
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Reindex
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Diagram
public import SymplecticGeometry.Topology.ImplicitAtlas.Transport
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Iso
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.RestrictPushforward
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Transport
public import SymplecticGeometry.Topology.Sheaves.KPresheaf.Pushforward
public import TauCeti.Topology.ImplicitAtlas.Boundary.PartialComplex
public import TauCeti.Topology.ImplicitAtlas.CellLike.Basic
import all TauCeti.Topology.ImplicitAtlas.Boundary.Basic
import all TauCeti.Topology.ImplicitAtlas.CellLike.Basic
import all TauCeti.Topology.ImplicitAtlas.Shrinking
import SymplecticGeometry.Topology.ImplicitAtlas.Iso
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The closed stratum of `s` in the closed stratum of `t` and in its boundary

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S`, and `s < t` two strata. Tau Ceti's `σ.restrictAtlas t` is the implicit atlas on the closed
stratum `(X^≤t, X^<t)`, with thickenings the closed strata `X_I^≤t`, and its boundary atlas
`(σ.restrictAtlas t).boundaryAtlas` is the implicit atlas on `X^<t` with thickenings the open
boundary strata `X_I^<t`. Since `s < t`, the closed strata `X_I^≤s` lie in `X_I^<t`. Following
Pardon (§6.1–6.2), this file cuts them out of the boundary atlas, so that the maps of virtual
complexes along subthickenings (Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplexInclusion` and
the library's pushforward form `TauCeti.ImplicitAtlas.Core.virtualComplexPushforwardInclusion`)
apply to them. No new subthickening is needed: the boundary atlas carries the cell-like
stratification `τ = (σ.restrictCellLikeStratification t).boundaryStratification` by the strata
below `t`, and Tau Ceti's restriction of `τ` to its closed stratum of `s` is the cut.

* `restrictAtlasBoundaryIic hst`: that restriction `τ.restrictAtlas s`, an implicit atlas with
  boundary whose thickenings and base are the points of `X_I^<t` and of `X^<t` of stratum at
  most `s` (`mem_stratum_boundaryStratification_restrictCellLikeStratification_iff`,
  `mem_baseStratum_boundaryStratification_restrictCellLikeStratification_iff`). Its regular loci
  are the points of `𝒜.regLocus I` of stratum at most `s`, by `simp`; they are the shrinking of
  regular loci that these maps take, by
  `TauCeti.ImplicitAtlas.Core.isRegLocusShrinking_regLocus`, and shrinking to them gives the
  atlas back (`TauCeti.ImplicitAtlas.Core.restrictRegLocus_regLocus`).
* `boundaryBaseIicHomeomorph hst`: for `s < t`, the base `X^≤s` of `σ.restrictAtlas s` is
  homeomorphic to the base of `restrictAtlasBoundaryIic hst`. Both are the points of `X` of
  stratum at most `s`, seen in two subspaces, and the homeomorphism is the identity on them
  (`coe_coe_coe_boundaryBaseIicHomeomorph_apply`, `coe_boundaryBaseIicHomeomorph_symm_apply`).
  `boundaryStratumIicHomeomorph hst I` does the same for the thickenings at `I`. Both are built
  from Mathlib's `Homeomorph.setCongr` and Tau Ceti's `Homeomorph.Set.preimageVal`, through
  `preimage_baseStratum_boundaryStratification_restrictCellLikeStratification_Iic` and
  `preimage_stratum_boundaryStratification_restrictCellLikeStratification_Iic`, which describe
  the base and the thickenings of `restrictAtlasBoundaryIic hst` as sets of points of stratum
  at most `s`.
* `restrictAtlasBoundaryIicIso hst`: the isomorphism of atlases
  (`TauCeti.ImplicitAtlas.Core.Iso`) from the transport of `σ.restrictAtlas s` along
  `boundaryBaseIicHomeomorph hst` (`TauCeti.ImplicitAtlas.Core.transport`) to
  `restrictAtlasBoundaryIic hst`, given by the homeomorphisms `boundaryStratumIicHomeomorph hst I`
  of the thickenings. Its isomorphisms of isotropy groups and of obstruction spaces are
  identities (`restrictAtlasBoundaryIicIso_groupEquiv`,
  `restrictAtlasBoundaryIicIso_obstructionEquiv`), as
  `TauCeti.ImplicitAtlas.Core.virtualComplexIso` asks. An isomorphism of atlases does not see
  their virtual dimensions, so none is compared here.
* `stratum_restrictCellLikeStratification_le_iff` and
  `baseStratum_restrictCellLikeStratification_le_iff` compare the strata of Tau Ceti's
  restriction to `X^≤t` with a stratum below `t`; the second goes through
  `coe_baseStratum_restrictCellLikeStratification` (`CellLike/Restrict/Iterate.lean`).
  With their counterparts for the boundary stratification, they let `simp` reduce membership in
  the thickenings and the base of `restrictAtlasBoundaryIic hst` to an inequality in `S`.
* `virtualComplexBoundaryIicInclusion hst k hΓ n B`: the map of K-presheaves on `X` from the
  pushforward along `X^≤s → X` of the virtual complex `C_vir(−; B)` of `σ.restrictAtlas s` to the
  pushforward along `X^<t → X^≤t → X` of that of the boundary atlas of `σ.restrictAtlas t`, both
  of virtual dimension `n`. The inclusion `X^≤s → X` factors as the base homeomorphism followed
  by the inclusions of the base of the cut in `X^<t`, of `X^<t` in `X^≤t` and of `X^≤t` in `X`,
  and pushforward along the homeomorphism is pullback along its inverse; the natural isomorphism
  `pushforwardBoundaryIicIso hst` says so for the pushforward functors
  (`TopCat.KPresheaf.pushforwardEq`, `TopCat.KPresheaf.pushforwardComp`,
  `TopCat.KPresheaf.pushforwardIsoPullbackSymm`), and `pushforwardBaseBoundaryIso t` splits the
  pushforward along `X^<t → X^≤t → X` into its two steps. The properness of the composite
  inclusions is `isProperMap_ofHom_subtypeVal_comp_baseBoundary` and
  `isProperMap_ofHom_subtypeVal_comp_boundaryBaseIic`. The pullback along the inverse of the
  homeomorphism is identified with the virtual complex of the transport by
  `TauCeti.ImplicitAtlas.Core.virtualComplexTransportIso`;
  `TauCeti.ImplicitAtlas.Core.virtualComplexIso` of `restrictAtlasBoundaryIicIso hst` takes this
  to the virtual complex of the cut, and the pushforward of
  `TauCeti.ImplicitAtlas.Core.virtualComplexPushforwardInclusion` maps it to the boundary atlas.
  `partialVirtualComplexBoundaryIicInclusion` is the same composite for the partial virtual
  complexes `R_IJ`, and on the top summand `R_BB` the first map is the second
  followed by the summand `R_BB` of the boundary atlas
  (`pushforward_map_virtualComplexTopι_comp_virtualComplexBoundaryIicInclusion`). This is the
  pushforward form of the map that Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplexInclusion`
  gives in pullback form: the stratum maps need the value at a compact set `K ⊆ X`, not at
  `K ∩ X^<t`.
* `partialVirtualDiagramBoundaryIicInclusion hst k hΓ n B`: the maps
  `partialVirtualComplexBoundaryIicInclusion` on the intervals `I ⊆ J ⊆ B`, as one map from the
  pushforward along `X^≤s → X` of the interval diagram of partial virtual complexes of
  `σ.restrictAtlas s` to the pushforward along `X^<t → X^≤t` and `X^≤t → X` of that of the
  boundary atlas. It is the same composite, of whiskered natural transformations, with the maps of
  diagrams `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramTransportIso`,
  `TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualDiagramHom` and
  `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion` in place of the maps of
  partial complexes, so that it commutes with the weighted interval arrows by construction; its
  component at an interval is `partialVirtualComplexBoundaryIicInclusion`
  (`partialVirtualDiagramBoundaryIicInclusion_app`).
  `virtualComplexBoundaryIicInclusion_eq_intervalDiagramTotalMap` writes
  `virtualComplexBoundaryIicInclusion` as the map of flag totals of this map of diagrams, between
  the identifications of flag totals with pushforwards
  (`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`). Its proof
  uses `pushforwardBoundaryIicIso_hom_app_intervalDiagramTotal`, the same statement for
  `pushforwardBoundaryIicIso hst` at the flag total of any interval diagram on `X^≤s`.

The three maps are composites through the cut, which is Tau Ceti's restriction of the boundary
atlas to a subthickening, with the same regular loci, only by definition. This file therefore
imports with `import all` the modules of Tau Ceti that define `restrictAtlas`, `boundaryAtlas`,
`ImplicitAtlas.toImplicitAtlasWithBoundary` and `ImplicitAtlas.Core.restrictRegLocus`. For the same
reason the composites cannot be stated in a public `_def` lemma; the top-summand lemma, the flag
total form and the component lemma `partialVirtualDiagramBoundaryIicInclusion_app` are how other
files use them.

For `s ≤ t` the closed stratum `X^≤s` is also a closed stratum of `σ.restrictAtlas t` itself, the
one of `⟨s, h⟩` for `σ.restrictCellLikeStratification t`, and the same pattern gives the inclusion
of the closed stratum of `s` in that of `t`:

* `restrictAtlasIicIso h`: the isomorphism of atlases from the transport of `σ.restrictAtlas s`
  along the inverse of `restrictRestrictBaseHomeomorph h` (`CellLike/Restrict/Iterate.lean`) to
  the restriction of `σ.restrictCellLikeStratification t` to its closed stratum of `⟨s, h⟩`. It is
  the identity on isotropy groups, obstruction spaces and points, so the isomorphism of
  `restrictRestrictIso h`, which runs the other way and also matches the posets of strata, is not
  needed here.
* `deformationIicInclusion h I hJB`: the continuous map from the deformation spaces
  `D_(I,J,B)` of `σ.restrictAtlas s` to those of `σ.restrictAtlas t`, the identification of the
  transport (`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph`), then the embedding
  of the shrinking `TauCeti.ImplicitAtlas.Core.Shrinking.ofIso` of `restrictAtlasIicIso h`, then
  Tau Ceti's `TauCeti.ImplicitAtlas.Core.deformationInclusion` of the restriction. On points it is
  `(e, t, x) ↦ (e, t, x)` (`val_deformationIicInclusion_apply`), so it is equivariant
  (`deformationIicInclusion_deformationAction`) and maps the complement of the support of
  `K' ⊆ X^≤s` into that of `K ⊆ X^≤t` once `K ∩ X^≤s ⊆ K'`
  (`mapsTo_deformationIicInclusion_compl_deformationSupport`).
* `partialVirtualComplexIicInclusion h k n I hJB`: the map of K-presheaves on `X` from the
  pushforward along `X^≤s → X` of the partial virtual complex `R_IJ` of `σ.restrictAtlas s` to the
  pushforward along `X^≤t → X` of that of `σ.restrictAtlas t`, in a common virtual dimension `n`:
  the invariant chains of the map of pairs along supports
  (`TauCeti.ImplicitAtlas.supportPairPresheafHom`) that `deformationIicInclusion h` induces from
  the deformation pairs of `K ∩ X^≤s` to those of `K ∩ X^≤t`. Its components at compact sets
  `K ⊆ X` are stated by `partialVirtualComplexIicInclusion_app`, which other files use in place of
  a `_def` lemma.
* `partialVirtualComplexBoundaryIicInclusion_comp_pushforward_map_boundaryPartialVirtualComplexι`:
  for `s < t`, going from `X^≤s` to the boundary of `X^≤t` by
  `partialVirtualComplexBoundaryIicInclusion hst` and then into `X^≤t` by the pushforward of Tau
  Ceti's boundary chain map `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexι` of
  `σ.restrictAtlas t` is `partialVirtualComplexIicInclusion hst.le`, all in the virtual dimension
  `dim t - 1`. On each compact set both sides are invariant chains of maps of deformation pairs,
  and each of these maps sends a point `(e, t, x)` to the same triple.
* `partialVirtualDiagramIicInclusion h k hΓ n B`: the maps `partialVirtualComplexIicInclusion` on
  the intervals `I ⊆ J ⊆ B`, as one map of pushed-forward interval diagrams of partial virtual
  complexes, with components `partialVirtualDiagramIicInclusion_app`. The pushforward along
  `X^≤s → X` is the precomposition with the map of compact sets `K ↦ K ∩ X^≤s`, so the map is
  the map of partial virtual diagrams along supports
  `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramSupportHom` of the maps
  `deformationIicInclusion h`, for the maps `K ↦ K ∩ X^≤s` and `K ↦ K ∩ X^≤t`
  (`partialVirtualDiagramIicInclusion_def`). Its naturality comes from there:
  `deformationIicInclusion h` commutes with Tau Ceti's comparison maps of deformation spaces
  (`deformationIicInclusion_deformationMap`, following Tau Ceti's
  `TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationMap`). The same shared lemmas for
  maps along supports give that the maps of partial complexes commute with the comparisons
  (`partialVirtualComplexIicInclusion_comp_partialVirtualComplexMap`) and with the weighted
  interval arrows (`partialVirtualComplexIicInclusion_comp_partialVirtualComplexArrow`).
* Both maps commute with the reindexing along the virtual dimension
  (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexReindexIso`,
  `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`), by the same statements for maps
  along supports:
  `partialVirtualComplexIicInclusion_comp_pushforward_map_partialVirtualComplexReindexIso_hom` and
  `partialVirtualDiagramIicInclusion_comp_whiskerRight_partialVirtualDiagramReindexIso_hom`.
* `partialVirtualDiagramBoundaryIicInclusion_comp_whiskerRight_boundaryPartialVirtualDiagramι`:
  for `s < t`, the map of interval diagrams to the boundary atlas followed by Tau Ceti's boundary
  chain maps `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagramι` of
  `σ.restrictAtlas t` is `partialVirtualDiagramIicInclusion hst.le`, by
  `partialVirtualComplexBoundaryIicInclusion_comp_pushforward_map_boundaryPartialVirtualComplexι`
  on each interval.
* For `s ≤ t ≤ w`, the inclusions for `s ≤ t` and for `t ≤ w` compose to the one for `s ≤ w`,
  both for deformation spaces (`deformationIicInclusion_deformationIicInclusion` and
  `deformationIicInclusion_comp_deformationIicInclusion`, since all three are
  `(e, t, x) ↦ (e, t, x)`), for partial virtual complexes
  (`partialVirtualComplexIicInclusion_comp_partialVirtualComplexIicInclusion`, by
  `TauCeti.ImplicitAtlas.supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq`
  whiskered by the invariant chains functor) and, interval by interval, for their maps of
  interval diagrams (`partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramIicInclusion`).

Nothing here needs `dim t = dim s + 1`; that hypothesis enters when the virtual dimension
`dim t - 1` of the boundary atlas is compared with the virtual dimension `dim s` of
`σ.restrictAtlas s`, so the maps above take any common virtual dimension `n`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1–6.2.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe u v

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS) {s t : S}

/-- A point of `X_I^≤t` has restricted stratum at most `u ∈ S^≤t` exactly when its stratum for
`σ` is at most `u`. -/
@[simp]
theorem stratum_restrictCellLikeStratification_le_iff {I : Finset A}
    {x : σ.stratum I ⁻¹' Iic t} {u : Iic t} :
    (σ.restrictCellLikeStratification t).stratum I x ≤ u ↔ σ.stratum I x ≤ u := by
  rw [← Subtype.coe_le_coe, coe_stratum_restrictCellLikeStratification]

/-- A point of `X^≤t` has restricted stratum at most `u ∈ S^≤t` exactly when its stratum for `σ`
is at most `u`. -/
@[simp]
theorem baseStratum_restrictCellLikeStratification_le_iff {y : σ.baseStratum ⁻¹' Iic t}
    {u : Iic t} :
    (σ.restrictCellLikeStratification t).baseStratum y ≤ u ↔ σ.baseStratum y ≤ u := by
  rw [← Subtype.coe_le_coe, coe_baseStratum_restrictCellLikeStratification]

/-- **The closed stratum of `s` in the boundary of the closed stratum of `t`.** For `s < t`, the
restriction, to the closed strata of `s`, of the boundary atlas of `σ.restrictAtlas t` with its
cell-like stratification by the strata below `t`: an implicit atlas with boundary whose
thickenings are the points of `X_I^<t` of stratum at most `s`, that is the closed strata
`X_I^≤s`, and whose base is the set of points of `X^<t` of stratum at most `s`. -/
abbrev restrictAtlasBoundaryIic (hst : s < t) :=
  (σ.restrictCellLikeStratification t).boundaryStratification.restrictAtlas ⟨⟨s, hst.le⟩, hst⟩

/-- A point of `X_I^<t` lies in the closed stratum of `s` of the boundary stratification of
`σ.restrictCellLikeStratification t`, the thickening of `σ.restrictAtlasBoundaryIic hst` at `I`,
exactly when its stratum for `σ` is at most `s`. -/
theorem mem_stratum_boundaryStratification_restrictCellLikeStratification_iff
    (hst : s < t) {I : Finset A} {x : (σ.restrictAtlas t).boundary I} :
    x ∈ (σ.restrictCellLikeStratification t).boundaryStratification.stratum I ⁻¹'
        Iic ⟨⟨s, hst.le⟩, hst⟩ ↔ σ.stratum I x.val.val ≤ s := by
  simp

/-- A point of `X^<t` lies in the closed stratum of `s` of the boundary stratification of
`σ.restrictCellLikeStratification t`, the base of `σ.restrictAtlasBoundaryIic hst`, exactly when
its stratum for `σ` is at most `s`. -/
theorem mem_baseStratum_boundaryStratification_restrictCellLikeStratification_iff
    (hst : s < t)
    {y : (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))} :
    y ∈ (σ.restrictCellLikeStratification t).boundaryStratification.baseStratum ⁻¹'
        Iic ⟨⟨s, hst.le⟩, hst⟩ ↔ σ.baseStratum y.val.val ≤ s := by
  simp

/-- The base of `σ.restrictAtlasBoundaryIic hst`, a subspace of a subspace of `X^≤t`, consists of
the points of `X` of stratum at most `s`. -/
theorem preimage_baseStratum_boundaryStratification_restrictCellLikeStratification_Iic
    (hst : s < t) :
    (σ.restrictCellLikeStratification t).boundaryStratification.baseStratum ⁻¹'
        Iic ⟨⟨s, hst.le⟩, hst⟩ =
      Subtype.val ⁻¹' (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iic s)) := by
  ext y
  simp

/-- **The base homeomorphism.** For `s < t`, the closed stratum `X^≤s`, the base of
`σ.restrictAtlas s`, is homeomorphic to the base of `σ.restrictAtlasBoundaryIic hst`: both
consist of the points of `X` of stratum at most `s`, and the homeomorphism is the identity on
them. -/
def boundaryBaseIicHomeomorph (hst : s < t) :
    (σ.baseStratum ⁻¹' Iic s) ≃ₜ
      ((σ.restrictCellLikeStratification t).boundaryStratification.baseStratum ⁻¹'
        Iic ⟨⟨s, hst.le⟩, hst⟩) :=
  ((Homeomorph.setCongr
      (σ.preimage_baseStratum_boundaryStratification_restrictCellLikeStratification_Iic hst)).trans
    ((Homeomorph.Set.preimageVal (preimage_mono (preimage_mono (Iic_subset_Iio.2 hst)))).trans
      (Homeomorph.Set.preimageVal (preimage_mono (Iic_subset_Iic.2 hst.le))))).symm

/-- The homeomorphism `boundaryBaseIicHomeomorph` is the identity on the points of `X`. -/
@[simp]
theorem coe_coe_coe_boundaryBaseIicHomeomorph_apply (hst : s < t)
    (x : σ.baseStratum ⁻¹' Iic s) :
    ((σ.boundaryBaseIicHomeomorph hst x).val.val : X) = x := by
  simp [boundaryBaseIicHomeomorph]

/-- The inverse of `boundaryBaseIicHomeomorph` is the identity on the points of `X`. -/
@[simp]
theorem coe_boundaryBaseIicHomeomorph_symm_apply (hst : s < t)
    (y : (σ.restrictCellLikeStratification t).boundaryStratification.baseStratum ⁻¹'
      Iic ⟨⟨s, hst.le⟩, hst⟩) :
    ((σ.boundaryBaseIicHomeomorph hst).symm y : X) = y.val.val.val := by
  simp [boundaryBaseIicHomeomorph]

/-- The thickening at `I` of `σ.restrictAtlasBoundaryIic hst`, a subspace of a subspace of
`X_I^≤t`, consists of the points of `T I` of stratum at most `s`. -/
theorem preimage_stratum_boundaryStratification_restrictCellLikeStratification_Iic
    (hst : s < t) (I : Finset A) :
    (σ.restrictCellLikeStratification t).boundaryStratification.stratum I ⁻¹'
        Iic ⟨⟨s, hst.le⟩, hst⟩ =
      Subtype.val ⁻¹' (Subtype.val ⁻¹' (σ.stratum I ⁻¹' Iic s)) := by
  ext x
  simp

/-- **The thickening homeomorphisms.** For `s < t`, the closed stratum `X_I^≤s`, the thickening of
`σ.restrictAtlas s` at `I`, is homeomorphic to the thickening of `σ.restrictAtlasBoundaryIic hst`
at `I`: both consist of the points of `T I` of stratum at most `s`, and the homeomorphism is the
identity on them. -/
def boundaryStratumIicHomeomorph (hst : s < t) (I : Finset A) :
    (σ.stratum I ⁻¹' Iic s) ≃ₜ
      ((σ.restrictCellLikeStratification t).boundaryStratification.stratum I ⁻¹'
        Iic ⟨⟨s, hst.le⟩, hst⟩) :=
  ((Homeomorph.setCongr
      (σ.preimage_stratum_boundaryStratification_restrictCellLikeStratification_Iic hst I)).trans
    ((Homeomorph.Set.preimageVal ((preimage_mono (preimage_mono (Iic_subset_Iio.2 hst))).trans
        (σ.boundary_restrictAtlas t I).superset)).trans
      (Homeomorph.Set.preimageVal (preimage_mono (Iic_subset_Iic.2 hst.le))))).symm

/-- The homeomorphism `boundaryStratumIicHomeomorph` is the identity on the points of `T I`. -/
@[simp]
theorem coe_coe_coe_boundaryStratumIicHomeomorph_apply (hst : s < t) (I : Finset A)
    (x : σ.stratum I ⁻¹' Iic s) :
    ((σ.boundaryStratumIicHomeomorph hst I x).val.val : T I) = x := by
  simp [boundaryStratumIicHomeomorph]

/-- The inverse of `boundaryStratumIicHomeomorph` is the identity on the points of `T I`. -/
@[simp]
theorem coe_boundaryStratumIicHomeomorph_symm_apply (hst : s < t) (I : Finset A)
    (y : (σ.restrictCellLikeStratification t).boundaryStratification.stratum I ⁻¹'
      Iic ⟨⟨s, hst.le⟩, hst⟩) :
    ((σ.boundaryStratumIicHomeomorph hst I).symm y : T I) = y.val.val.val := by
  simp [boundaryStratumIicHomeomorph]

/-- **The closed stratum of `s` as a cut of the boundary atlas of the closed stratum of `t`.**
For `s < t`, the isomorphism of atlases from the transport of `σ.restrictAtlas s` along
`boundaryBaseIicHomeomorph hst` to `σ.restrictAtlasBoundaryIic hst`. Both atlases have the
isotropy groups and obstruction spaces of `𝒜`, and the isomorphism is the identity on them
(`restrictAtlasBoundaryIicIso_groupEquiv`, `restrictAtlasBoundaryIicIso_obstructionEquiv`); on
the thickening at `I` it is `boundaryStratumIicHomeomorph hst I`. -/
def restrictAtlasBoundaryIicIso (hst : s < t) :
    ((σ.restrictAtlas s).toCore.transport (σ.boundaryBaseIicHomeomorph hst)).Iso
      (σ.restrictAtlasBoundaryIic hst).toCore :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph (σ.boundaryStratumIicHomeomorph hst)
    (fun I g x ↦ by ext; simp) (fun x ↦ by ext; simp) (fun I α x ↦ by simp) (fun I x ↦ by simp)
    fun I J h x hx ↦ by
      ext
      simp only [coe_footprintMap_restrictAtlas,
        ImplicitAtlas.footprintMap_toImplicitAtlasWithBoundary, coe_footprintMap_boundaryAtlas,
        coe_coe_coe_boundaryStratumIicHomeomorph_apply]
      -- the zero sets of the transport are those of `σ.restrictAtlas s` by definition
      -- (`kuranishi_transport` is `rfl`), so `x` is a point of the latter, where `rw` cannot
      -- move it
      exact (σ.coe_footprintMap_restrictAtlas s h x).symm

/-- The isomorphisms of isotropy groups of `restrictAtlasBoundaryIicIso` are identities. -/
@[simp]
theorem restrictAtlasBoundaryIicIso_groupEquiv (hst : s < t) (α : A) :
    (σ.restrictAtlasBoundaryIicIso hst).groupEquiv α = MulEquiv.refl _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_groupEquiv ..

/-- The isomorphisms of obstruction spaces of `restrictAtlasBoundaryIicIso` are identities. -/
@[simp]
theorem restrictAtlasBoundaryIicIso_obstructionEquiv (hst : s < t) (α : A) :
    (σ.restrictAtlasBoundaryIicIso hst).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_obstructionEquiv ..

/-- On the thickening at `I`, `restrictAtlasBoundaryIicIso` is `boundaryStratumIicHomeomorph`, the
identity on the points of `T I`. -/
@[simp]
theorem restrictAtlasBoundaryIicIso_thickeningHomeomorph (hst : s < t) (I : Finset A) :
    (σ.restrictAtlasBoundaryIicIso hst).thickeningHomeomorph I =
      σ.boundaryStratumIicHomeomorph hst I :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_thickeningHomeomorph ..

/-- **The closed stratum of `s` as a closed stratum of the restriction to `t`.** For `s ≤ t`, the
isomorphism of atlases from the transport of `σ.restrictAtlas s` along the inverse of
`restrictRestrictBaseHomeomorph h` to the restriction of `σ.restrictCellLikeStratification t` to
its closed stratum of `⟨s, h⟩`. Both atlases have the isotropy groups and obstruction spaces of
`𝒜`, and the isomorphism is the identity on them (`restrictAtlasIicIso_groupEquiv`,
`restrictAtlasIicIso_obstructionEquiv`); on the thickening at `I` it is the inverse of
`restrictRestrictThickeningHomeomorph h I`, the identity on the points of `T I`. -/
def restrictAtlasIicIso (h : s ≤ t) :
    ((σ.restrictAtlas s).toCore.transport (σ.restrictRestrictBaseHomeomorph h).symm).Iso
      ((σ.restrictCellLikeStratification t).restrictAtlas ⟨s, h⟩).toCore :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph
    (fun I ↦ (σ.restrictRestrictThickeningHomeomorph h I).symm)
    (fun I g x ↦ by ext; simp) (fun x ↦ by ext; simp) (fun I α x ↦ by simp) (fun I x ↦ by simp)
    fun I J hIJ x hx ↦ by
      ext
      simp only [coe_footprintMap_restrictAtlas,
        coe_coe_restrictRestrictThickeningHomeomorph_symm_apply]
      -- the zero sets of the transport are those of `σ.restrictAtlas s` by definition
      -- (`kuranishi_transport` is `rfl`), so `x` is a point of the latter, where `rw` cannot
      -- move it
      exact (σ.coe_footprintMap_restrictAtlas s hIJ x).symm

/-- The isomorphisms of isotropy groups of `restrictAtlasIicIso` are identities. -/
@[simp]
theorem restrictAtlasIicIso_groupEquiv (h : s ≤ t) (α : A) :
    (σ.restrictAtlasIicIso h).groupEquiv α = MulEquiv.refl _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_groupEquiv ..

/-- The isomorphisms of obstruction spaces of `restrictAtlasIicIso` are identities. -/
@[simp]
theorem restrictAtlasIicIso_obstructionEquiv (h : s ≤ t) (α : A) :
    (σ.restrictAtlasIicIso h).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_obstructionEquiv ..

/-- On the thickening at `I`, `restrictAtlasIicIso` is the inverse of
`restrictRestrictThickeningHomeomorph`, the identity on the points of `T I`. -/
@[simp]
theorem restrictAtlasIicIso_thickeningHomeomorph (h : s ≤ t) (I : Finset A) :
    (σ.restrictAtlasIicIso h).thickeningHomeomorph I =
      (σ.restrictRestrictThickeningHomeomorph h I).symm :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_thickeningHomeomorph ..

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

/-! ### The map of virtual cochain complexes -/

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS) {s t : S}
  (hst : s < t) {C : Type*} [Category C] (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ) (B : Finset A)

/-- The inclusion `X^<t → X^≤t → X` of the boundary of the closed stratum of `t` is proper. -/
theorem isProperMap_ofHom_subtypeVal_comp_baseBoundary (t : S) :
    IsProperMap ⇑(TopCat.ofHom (ContinuousMap.subtypeVal
        (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t))) :=
  (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal.comp
    (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal

/-- For `s < t`, the inclusion in `X` of the base of `σ.restrictAtlasBoundaryIic hst`, through
`X^<t` and `X^≤t`, is proper. -/
theorem isProperMap_ofHom_subtypeVal_comp_boundaryBaseIic :
    IsProperMap ⇑(TopCat.ofHom (ContinuousMap.subtypeVal
        ((σ.restrictCellLikeStratification t).boundaryStratification.baseStratum ⁻¹'
          Iic ⟨⟨s, hst.le⟩, hst⟩)) ≫
      (TopCat.ofHom (ContinuousMap.subtypeVal
          (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))) :=
  (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t).comp
    (isStratification_iff.1
      (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
      _).isProperMap_ofHom_subtypeVal

/-- **Pushforward from the closed stratum of `s` through the boundary of that of `t`.** For
`s < t`, pushing a K-presheaf on `X^≤s` forward to `X` is, naturally, pulling it back along the
inverse of `boundaryBaseIicHomeomorph hst`, pushing it forward to `X^<t`, and pushing that forward
along `X^<t → X^≤t → X`: the inclusion `X^≤s → X` factors through these maps
(`TopCat.KPresheaf.pushforwardEq`, `TopCat.KPresheaf.pushforwardComp`), and pushforward along a
homeomorphism is pullback along its inverse
(`TopCat.KPresheaf.pushforwardIsoPullbackSymm`). -/
def pushforwardBoundaryIicIso :
    TopCat.KPresheaf.pushforward (A := C)
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal ≅
      TopCat.KPresheaf.pullback (X := TopCat.of _) (Y := TopCat.of _)
          (TopCat.ofHom (σ.boundaryBaseIicHomeomorph hst).symm.toContinuousMap) ⋙
        TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification t).boundaryStratification.baseStratum ⁻¹'
              Iic ⟨⟨s, hst.le⟩, hst⟩)))
          (isStratification_iff.1
            (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
            _).isProperMap_ofHom_subtypeVal ⋙
        TopCat.KPresheaf.pushforward _ (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t) :=
  TopCat.KPresheaf.pushforwardEq
      (f' := TopCat.ofHom (σ.boundaryBaseIicHomeomorph hst).toContinuousMap ≫
        (TopCat.ofHom (ContinuousMap.subtypeVal _) ≫ (TopCat.ofHom (ContinuousMap.subtypeVal _) ≫
          TopCat.ofHom (ContinuousMap.subtypeVal _))))
      (by ext x; simp) _
      -- the proof of properness is typed through the functions underlying the composites
      (by exact (σ.isProperMap_ofHom_subtypeVal_comp_boundaryBaseIic hst).comp
            (σ.boundaryBaseIicHomeomorph hst).isProperMap) ≪≫
    (TopCat.KPresheaf.pushforwardComp (σ.boundaryBaseIicHomeomorph hst).isProperMap
      (σ.isProperMap_ofHom_subtypeVal_comp_boundaryBaseIic hst)).symm ≪≫
    Functor.isoWhiskerRight (TopCat.KPresheaf.pushforwardIsoPullbackSymm (X := TopCat.of _)
      (Y := TopCat.of _) (σ.boundaryBaseIicHomeomorph hst)) _ ≪≫
    Functor.isoWhiskerLeft _ (TopCat.KPresheaf.pushforwardComp _
      (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t)).symm

/-- `pushforwardBoundaryIicIso` is `TopCat.KPresheaf.pushforwardEq`, then the inverse of
`TopCat.KPresheaf.pushforwardComp` for the base homeomorphism, then
`TopCat.KPresheaf.pushforwardIsoPullbackSymm`, then the inverse of
`TopCat.KPresheaf.pushforwardComp` for the inclusion of the base of the cut in `X^<t`. -/
theorem pushforwardBoundaryIicIso_def :
    σ.pushforwardBoundaryIicIso hst (C := C) =
      TopCat.KPresheaf.pushforwardEq
          (f' := TopCat.ofHom (σ.boundaryBaseIicHomeomorph hst).toContinuousMap ≫
            (TopCat.ofHom (ContinuousMap.subtypeVal _) ≫
              (TopCat.ofHom (ContinuousMap.subtypeVal _) ≫
                TopCat.ofHom (ContinuousMap.subtypeVal _))))
          (by ext x; simp) _
          -- the proof of properness is typed through the functions underlying the composites
          (by exact (σ.isProperMap_ofHom_subtypeVal_comp_boundaryBaseIic hst).comp
                (σ.boundaryBaseIicHomeomorph hst).isProperMap) ≪≫
        (TopCat.KPresheaf.pushforwardComp (σ.boundaryBaseIicHomeomorph hst).isProperMap
          (σ.isProperMap_ofHom_subtypeVal_comp_boundaryBaseIic hst)).symm ≪≫
        Functor.isoWhiskerRight (TopCat.KPresheaf.pushforwardIsoPullbackSymm (X := TopCat.of _)
          (Y := TopCat.of _) (σ.boundaryBaseIicHomeomorph hst)) _ ≪≫
        Functor.isoWhiskerLeft _ (TopCat.KPresheaf.pushforwardComp _
          (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t)).symm :=
  (rfl)

/-- **Pushforward from the boundary of the closed stratum of `t`.** Pushing a K-presheaf on
`X^<t` forward to `X^≤t` and then to `X` is pushing it forward along `X^<t → X^≤t → X`
(`TopCat.KPresheaf.pushforwardComp`). -/
def pushforwardBaseBoundaryIso (t : S) :
    TopCat.KPresheaf.pushforward (A := C) (TopCat.ofHom (ContinuousMap.subtypeVal
          (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))))
        (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal ⋙
      TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal ≅
      TopCat.KPresheaf.pushforward _ (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t) :=
  TopCat.KPresheaf.pushforwardComp _ _

/-- `pushforwardBaseBoundaryIso` is `TopCat.KPresheaf.pushforwardComp`. -/
theorem pushforwardBaseBoundaryIso_def (t : S) :
    σ.pushforwardBaseBoundaryIso t (C := C) = TopCat.KPresheaf.pushforwardComp _ _ :=
  (rfl)

open TopCat.KPresheaf in
/-- **`pushforwardBoundaryIicIso` on flag totals.** At the flag total of an interval diagram `D`
on `X^≤s`, the natural isomorphism `pushforwardBoundaryIicIso hst` is, through the identifications
of the pushforwards and the pullback of a flag total with the flag totals of the pushed-forward and
pulled-back diagrams, the map of flag totals of `D` whiskered by it. -/
theorem pushforwardBoundaryIicIso_hom_app_intervalDiagramTotal {C' : Type*} [Category C']
    [Preadditive C'] [HasZeroObject C'] [HasFiniteCoproducts C'] {S' : Type v} [PartialOrder S']
    [HasCoproducts.{v} C']
    (D : IntervalDiagram S' (TopCat.KPresheaf (CochainComplex C' ℤ)
      (TopCat.of (σ.baseStratum ⁻¹' Iic s)))) (N : ℤ) :
    (σ.pushforwardBoundaryIicIso hst).hom.app (TopCat.KPresheaf.intervalDiagramTotal D N) =
      (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal
          D N).inv ≫
        TopCat.KPresheaf.intervalDiagramTotalMap N
          (Functor.whiskerLeft D (σ.pushforwardBoundaryIicIso hst).hom) ≫
        (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _
          (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t)
          (D ⋙ TopCat.KPresheaf.pullback (X := TopCat.of _) (Y := TopCat.of _)
              (TopCat.ofHom (σ.boundaryBaseIicHomeomorph hst).symm.toContinuousMap) ⋙
            TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
                ((σ.restrictCellLikeStratification t).boundaryStratification.baseStratum ⁻¹'
                  Iic ⟨⟨s, hst.le⟩, hst⟩)))
              (isStratification_iff.1
            (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
                _).isProperMap_ofHom_subtypeVal) N).hom ≫
        (TopCat.KPresheaf.pushforward _ (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t)).map
          ((TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _
              (isStratification_iff.1
            (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
                _).isProperMap_ofHom_subtypeVal
              (D ⋙ TopCat.KPresheaf.pullback (X := TopCat.of _) (Y := TopCat.of _)
                (TopCat.ofHom (σ.boundaryBaseIicHomeomorph hst).symm.toContinuousMap)) N).hom ≫
            (TopCat.KPresheaf.pushforward _
              (isStratification_iff.1
            (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
                _).isProperMap_ofHom_subtypeVal).map
              (TopCat.KPresheaf.intervalDiagramTotalPullbackIso (X := TopCat.of _)
                (Y := TopCat.of _)
                (TopCat.ofHom (σ.boundaryBaseIicHomeomorph hst).symm.toContinuousMap)
                D N).hom) := by
  rw [pushforwardBoundaryIicIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.whiskerLeft_comp, TopCat.KPresheaf.intervalDiagramTotalMap_comp, Category.assoc]
  rw [TopCat.KPresheaf.pushforwardEq_hom_app_intervalDiagramTotal]
  simp only [Category.assoc]
  erw [TopCat.KPresheaf.pushforwardComp_inv_app_intervalDiagramTotal]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [TopCat.KPresheaf.pushforwardIsoPullbackSymm_hom_app_intervalDiagramTotal]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  rw [← intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom_assoc]
  refine congrArg (_ ≫ ·) ?_
  erw [NatTrans.naturality, TopCat.KPresheaf.pushforwardComp_inv_app_intervalDiagramTotal]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.comp_map]
  -- the two sides differ only in how the whiskerings by `D` and by the pullback, and the composites
  -- of functors, are grouped
  rfl

/-- **The map of partial virtual complexes from a closed stratum to the boundary of a larger
one.** For `s < t`, intervals `I ⊆ J ⊆ B` and a virtual dimension `n`, a map of K-presheaves on
`X` from the pushforward along `X^≤s → X` of the partial virtual complex `R_IJ` of
`σ.restrictAtlas s` to the pushforward along `X^<t → X^≤t → X` of that of the boundary atlas of
`σ.restrictAtlas t`. It identifies the first, by `pushforwardBoundaryIicIso hst`, with a
pushforward of the pullback along the inverse of `boundaryBaseIicHomeomorph hst`, which is the
partial complex of the transport of `σ.restrictAtlas s`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexTransportIso`), maps this to that of
`σ.restrictAtlasBoundaryIic hst` by `restrictAtlasBoundaryIicIso hst`, then includes it in the
boundary atlas (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion`), and ends
with `pushforwardBaseBoundaryIso t`. -/
noncomputable def partialVirtualComplexBoundaryIicInclusion (I : Finset A) {J : Finset A}
    (hJB : J ⊆ B) :
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas s).partialVirtualComplex k n I hJB) ⟶
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
          (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))))
          (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal).obj
        ((σ.restrictAtlas t).boundaryAtlas.partialVirtualComplex k n I hJB)) :=
  (σ.pushforwardBoundaryIicIso hst).hom.app _ ≫
    (TopCat.KPresheaf.pushforward _ _).map
      ((TopCat.KPresheaf.pushforward _ _).map
          (((σ.restrictAtlas s).toCore.partialVirtualComplexTransportIso
              (σ.boundaryBaseIicHomeomorph hst) k n I hJB).inv ≫
            (ImplicitAtlas.Core.Shrinking.ofIso (σ.restrictAtlasBoundaryIicIso hst)
              (σ.restrictAtlasBoundaryIicIso_groupEquiv hst)
              (σ.restrictAtlasBoundaryIicIso_obstructionEquiv hst)).partialVirtualComplexHom
              k n I hJB) ≫
        -- `σ.restrictAtlasBoundaryIic hst` is, by definition, Tau Ceti's restriction of the
        -- boundary atlas to a subthickening, and shrinking it to its own regular loci gives it
        -- back
        ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion
          (𝒜 := (σ.restrictAtlas t).boundaryAtlas.toImplicitAtlasWithBoundary.toCore)
          (hC := (σ.restrictCellLikeStratification t).boundaryStratification
            |>.isSubthickening_preimage_Iic _)
          (hY := (σ.restrictCellLikeStratification t).boundaryStratification
            |>.preimage_stratum_empty_Iic _)
          (σ.restrictAtlasBoundaryIic hst).toCore.isRegLocusShrinking_regLocus
          (isStratification_iff.1
            (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
            _)
          k n I hJB) ≫
    (σ.pushforwardBaseBoundaryIso t).inv.app _

/-- **The map of interval diagrams of partial virtual complexes from a closed stratum to the
boundary of a larger one.** For `s < t`, a finite set `B` of indices and a virtual dimension `n`,
a map from the pushforward along `X^≤s → X` of the interval diagram of partial virtual complexes
of `σ.restrictAtlas s` to the pushforward along `X^<t → X^≤t` and then `X^≤t → X` of that of the
boundary atlas of `σ.restrictAtlas t`. It is the composite of whiskered natural transformations in
the order of `partialVirtualComplexBoundaryIicInclusion`: `pushforwardBoundaryIicIso hst`, the
inverse of the isomorphism of diagrams of the transport
(`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramTransportIso`), the map of diagrams of the
isomorphism of atlases `restrictAtlasBoundaryIicIso hst`
(`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualDiagramHom`), the inclusion of the cut in the
boundary atlas (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion`), and the
inverse of `pushforwardBaseBoundaryIso t`. Its component at an interval `I ⊆ J ⊆ B` is
`partialVirtualComplexBoundaryIicInclusion hst k n I hJB`
(`partialVirtualDiagramBoundaryIicInclusion_app`). -/
noncomputable def partialVirtualDiagramBoundaryIicInclusion :
    (σ.restrictAtlas s).partialVirtualDiagram k hΓ n B ⋙
        TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal ⟶
      (σ.restrictAtlas t).boundaryAtlas.partialVirtualDiagram k hΓ n B ⋙
        TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
            (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))))
          (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal ⋙
        TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal :=
  Functor.whiskerLeft _ (σ.pushforwardBoundaryIicIso hst).hom ≫
    Functor.whiskerRight
      (Functor.whiskerRight
          (((σ.restrictAtlas s).toCore.partialVirtualDiagramTransportIso
              (σ.boundaryBaseIicHomeomorph hst) k hΓ n B).inv ≫
            (ImplicitAtlas.Core.Shrinking.ofIso (σ.restrictAtlasBoundaryIicIso hst)
              (σ.restrictAtlasBoundaryIicIso_groupEquiv hst)
              (σ.restrictAtlasBoundaryIicIso_obstructionEquiv hst)).partialVirtualDiagramHom
              k hΓ n B) _ ≫
        -- as in `partialVirtualComplexBoundaryIicInclusion`
        ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion
          (𝒜 := (σ.restrictAtlas t).boundaryAtlas.toImplicitAtlasWithBoundary.toCore)
          (hC := (σ.restrictCellLikeStratification t).boundaryStratification
            |>.isSubthickening_preimage_Iic _)
          (hY := (σ.restrictCellLikeStratification t).boundaryStratification
            |>.preimage_stratum_empty_Iic _)
          (σ.restrictAtlasBoundaryIic hst).toCore.isRegLocusShrinking_regLocus
          (isStratification_iff.1
            (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
            _)
          k hΓ n B)
      (TopCat.KPresheaf.pushforward _ (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t)) ≫
    Functor.whiskerLeft _ (σ.pushforwardBaseBoundaryIso t).inv

-- Not `@[simp]`, for the reason given at `TauCeti.ImplicitAtlas.Core.Shrinking.
-- partialVirtualDiagramHom_app`.
/-- The component at an interval `I ⊆ J` of the map of interval diagrams from a closed stratum to
the boundary of a larger one is the map of partial virtual complexes
`partialVirtualComplexBoundaryIicInclusion`. -/
theorem partialVirtualDiagramBoundaryIicInclusion_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s
            |>.isProperMap_ofHom_subtypeVal)).obj
        ((σ.restrictAtlas s).partialVirtualComplex k n x.unop.fst.val x.unop.snd.property) ⟶
      (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).obj
        ((TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
            (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))))
            (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal).obj
          ((σ.restrictAtlas t).boundaryAtlas.partialVirtualComplex k n x.unop.fst.val
            x.unop.snd.property)))
      ((σ.partialVirtualDiagramBoundaryIicInclusion hst k hΓ n B).app x)
      (σ.partialVirtualComplexBoundaryIicInclusion hst k n B x.unop.fst.val
        x.unop.snd.property) := by
  -- `partialVirtualComplexBoundaryIicInclusion` has no public `_def` lemma (see the module
  -- docstring), so it is unfolded here
  unfold partialVirtualComplexBoundaryIicInclusion
  rw [← ImplicitAtlas.Core.partialVirtualDiagramTransportIso_inv_app
      (𝒜 := (σ.restrictAtlas s).toCore) (e := σ.boundaryBaseIicHomeomorph hst) (k := k) (hΓ := hΓ)
      (d := n) B x,
    ← ImplicitAtlas.Core.Shrinking.partialVirtualDiagramHom_app (hΓ := hΓ),
    ← ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion_app
      (𝒜 := (σ.restrictAtlas t).boundaryAtlas.toImplicitAtlasWithBoundary.toCore)
      (hC := (σ.restrictCellLikeStratification t).boundaryStratification
        |>.isSubthickening_preimage_Iic _)
      (hY := (σ.restrictCellLikeStratification t).boundaryStratification
        |>.preimage_stratum_empty_Iic _)
      (σ.restrictAtlasBoundaryIic hst).toCore.isRegLocusShrinking_regLocus
      (hYc := isStratification_iff.1
        (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum _)
      (k := k) (hΓ := hΓ) (d := n) B x]
  -- what is left are the components of whiskered and composed natural transformations
  rfl

/-- **The map of virtual cochain complexes from a closed stratum to the boundary of a larger
one.** For `s < t`, a finite set `B` of indices and a virtual dimension `n`, a map of K-presheaves
on `X` from the pushforward along `X^≤s → X` of `C_vir(−; B)` of `σ.restrictAtlas s` to the
pushforward along `X^<t → X^≤t → X` of that of the boundary atlas of `σ.restrictAtlas t`, both
formed with the virtual dimension `n`. It identifies the first, by `pushforwardBoundaryIicIso hst`,
with a pushforward of the pullback along the inverse of `boundaryBaseIicHomeomorph hst`, which is
the virtual complex of the transport of `σ.restrictAtlas s`
(`TauCeti.ImplicitAtlas.Core.virtualComplexTransportIso`), maps this to that of
`σ.restrictAtlasBoundaryIic hst` by the isomorphism of atlases `restrictAtlasBoundaryIicIso hst`
(`TauCeti.ImplicitAtlas.Core.virtualComplexIso`), then includes it in the boundary atlas
(`TauCeti.ImplicitAtlas.Core.virtualComplexPushforwardInclusion`), and ends with
`pushforwardBaseBoundaryIso t`. -/
noncomputable def virtualComplexBoundaryIicInclusion :
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas s).virtualComplex k hΓ n B) ⟶
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
          (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))))
          (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal).obj
        ((σ.restrictAtlas t).boundaryAtlas.virtualComplex k hΓ n B)) :=
  (σ.pushforwardBoundaryIicIso hst).hom.app _ ≫
    (TopCat.KPresheaf.pushforward _ _).map
      ((TopCat.KPresheaf.pushforward _ _).map
          (((σ.restrictAtlas s).toCore.virtualComplexTransportIso
              (σ.boundaryBaseIicHomeomorph hst) k hΓ n B).inv ≫
            (ImplicitAtlas.Core.virtualComplexIso (σ.restrictAtlasBoundaryIicIso hst)
              (σ.restrictAtlasBoundaryIicIso_groupEquiv hst)
              (σ.restrictAtlasBoundaryIicIso_obstructionEquiv hst) k hΓ n B).hom) ≫
        -- as in `partialVirtualComplexBoundaryIicInclusion`
        ImplicitAtlas.Core.virtualComplexPushforwardInclusion
          (𝒜 := (σ.restrictAtlas t).boundaryAtlas.toImplicitAtlasWithBoundary.toCore)
          (hC := (σ.restrictCellLikeStratification t).boundaryStratification
            |>.isSubthickening_preimage_Iic _)
          (hY := (σ.restrictCellLikeStratification t).boundaryStratification
            |>.preimage_stratum_empty_Iic _)
          (σ.restrictAtlasBoundaryIic hst).toCore.isRegLocusShrinking_regLocus
          (isStratification_iff.1
            (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
            _)
          k hΓ n B) ≫
    (σ.pushforwardBaseBoundaryIso t).inv.app _

/-- **The map from a closed stratum to the boundary of a larger one restricts to the map of the
top partial complexes**: on the pushforward of the summand `R_BB` of the virtual complex of
`σ.restrictAtlas s` (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), the map
`virtualComplexBoundaryIicInclusion` is the map of partial virtual complexes
`partialVirtualComplexBoundaryIicInclusion` at `B ⊆ B ⊆ B`, followed by the pushforward of the
summand `R_BB` of the virtual complex of the boundary atlas of `σ.restrictAtlas t`. -/
@[reassoc]
theorem pushforward_map_virtualComplexTopι_comp_virtualComplexBoundaryIicInclusion :
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).map
      ((σ.restrictAtlas s).virtualComplexTopι k hΓ n B) ≫
      σ.virtualComplexBoundaryIicInclusion hst k hΓ n B =
    σ.partialVirtualComplexBoundaryIicInclusion hst k n B B (subset_refl B) ≫
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).map
      ((TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
          (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))))
          (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal).map
        ((σ.restrictAtlas t).boundaryAtlas.virtualComplexTopι k hΓ n B)) := by
  have tail := (σ.pushforwardBaseBoundaryIso t).inv.naturality
    ((σ.restrictAtlas t).boundaryAtlas.virtualComplexTopι k hΓ n B)
  rw [Functor.comp_map] at tail
  unfold virtualComplexBoundaryIicInclusion partialVirtualComplexBoundaryIicInclusion
  rw [NatTrans.naturality_assoc]
  -- the maps of the right side are typed through objects that are equal to those of `tail` only
  -- by definition, so they are reassociated and rewritten by unification
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) tail)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  rw [Functor.comp_map, Functor.comp_map, ← Functor.map_comp]
  -- the two maps are typed through objects that agree only after unfolding, so `rw` does not see
  -- their composite
  erw [← Functor.map_comp_assoc]
  rw [ImplicitAtlas.Core.pullback_map_virtualComplexTopι_comp_virtualComplexTransportIso_inv_assoc,
    ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexIso_hom, ← Category.assoc]
  -- the top-summand lemma of `virtualComplexPushforwardInclusion`, stated for the cut
  -- `σ.restrictAtlasBoundaryIic hst`, which is its atlas only by definition, so that it applies
  -- by unification
  have key :=
    ImplicitAtlas.Core.pushforward_map_virtualComplexTopι_comp_virtualComplexPushforwardInclusion
      (𝒜 := (σ.restrictAtlas t).boundaryAtlas.toImplicitAtlasWithBoundary.toCore)
      (hC := (σ.restrictCellLikeStratification t).boundaryStratification
        |>.isSubthickening_preimage_Iic _)
      (hY := (σ.restrictCellLikeStratification t).boundaryStratification
        |>.preimage_stratum_empty_Iic _)
      (σ.restrictAtlasBoundaryIic hst).toCore.isRegLocusShrinking_regLocus
      (hYc := isStratification_iff.1
        (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum _)
      (k := k) (hΓ := hΓ) (d := n) B
  exact (congrArg (TopCat.KPresheaf.pushforward _ _).map ((Functor.map_comp_assoc _ _ _ _).trans
    ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm))).trans (Functor.map_comp _ _ _)

open TopCat.KPresheaf in
/-- **The map from a closed stratum to the boundary of a larger one as a map of flag totals.**
For `s < t`, the map `virtualComplexBoundaryIicInclusion hst k hΓ n B` is the inverse of the
identification of the flag total of the diagram of partial virtual complexes of
`σ.restrictAtlas s` pushed forward along `X^≤s → X` with the pushforward of its flag total, then
the map of flag totals of the map of interval diagrams
`partialVirtualDiagramBoundaryIicInclusion hst k hΓ n B`, then the identifications of the flag
totals pushed forward along `X^≤t → X` and, inside it, along `X^<t → X^≤t`. -/
theorem virtualComplexBoundaryIicInclusion_eq_intervalDiagramTotalMap :
    σ.virtualComplexBoundaryIicInclusion hst k hΓ n B =
      (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas s).partialVirtualDiagram k hΓ n B)
          (n + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ))).inv ≫
        TopCat.KPresheaf.intervalDiagramTotalMap _
          (σ.partialVirtualDiagramBoundaryIicInclusion hst k hΓ n B) ≫
        (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas t).boundaryAtlas.partialVirtualDiagram k hΓ n B ⋙
            TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal
                (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))))
              (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal)
          (n + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ))).hom ≫
        (TopCat.KPresheaf.pushforward
            (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
            (isStratification_iff.1 σ.isStratification_baseStratum t
              |>.isProperMap_ofHom_subtypeVal)).map
          (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _
            (σ.restrictAtlas t).isClosed_baseBoundary.isProperMap_ofHom_subtypeVal
            ((σ.restrictAtlas t).boundaryAtlas.partialVirtualDiagram k hΓ n B)
            (n + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ))).hom := by
  -- the middle of the composite, for arbitrary spaces and diagrams
  have middle : ∀ {Y₀ Y₁ Y₂ Z : TopCat.{u}} (h : Y₁ ⟶ Y₀) (c : Y₁ ⟶ Y₂) (pc : IsProperMap c)
      (b : Y₂ ⟶ Z) (pb : IsProperMap b)
      {D₀ : IntervalDiagram (Iic B) (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y₀)}
      {D₁ D₁' : IntervalDiagram (Iic B) (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y₁)}
      {D₂ : IntervalDiagram (Iic B) (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y₂)}
      (ψ₁ : D₀ ⋙ TopCat.KPresheaf.pullback h ⟶ D₁') (ψ₂ : D₁' ⟶ D₁)
      (χ : D₁ ⋙ TopCat.KPresheaf.pushforward c pc ⟶ D₂),
      ((TopCat.KPresheaf.intervalDiagramTotalPushforwardIso b pb
          (D₀ ⋙ TopCat.KPresheaf.pullback h ⋙ TopCat.KPresheaf.pushforward c pc)
          (n + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ))).hom ≫
        (TopCat.KPresheaf.pushforward b pb).map
          ((TopCat.KPresheaf.intervalDiagramTotalPushforwardIso c pc
              (D₀ ⋙ TopCat.KPresheaf.pullback h) _).hom ≫
            (TopCat.KPresheaf.pushforward c pc).map
              (TopCat.KPresheaf.intervalDiagramTotalPullbackIso h D₀ _).hom)) ≫
        (TopCat.KPresheaf.pushforward b pb).map
          ((TopCat.KPresheaf.pushforward c pc).map
              (((TopCat.KPresheaf.intervalDiagramTotalPullbackIso h D₀ _).inv ≫
                TopCat.KPresheaf.intervalDiagramTotalMap _ ψ₁) ≫
                TopCat.KPresheaf.intervalDiagramTotalMap _ ψ₂) ≫
            (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso c pc D₁ _).inv ≫
            TopCat.KPresheaf.intervalDiagramTotalMap _ χ) ≫
        (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso b pb D₂ _).inv =
      TopCat.KPresheaf.intervalDiagramTotalMap _
        (Functor.whiskerRight (Functor.whiskerRight (ψ₁ ≫ ψ₂) _ ≫ χ) _) := by
    intro _ _ _ _ h c pc b pb _ _ _ _ ψ₁ ψ₂ χ
    rw [Category.assoc, ← Functor.map_comp_assoc, Category.assoc, ← Functor.map_comp_assoc,
      Category.assoc, Iso.hom_inv_id_assoc, ← TopCat.KPresheaf.intervalDiagramTotalMap_comp,
      TopCat.KPresheaf.pushforward_map_intervalDiagramTotalMap_assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc, ← TopCat.KPresheaf.intervalDiagramTotalMap_comp,
      TopCat.KPresheaf.pushforward_map_intervalDiagramTotalMap_assoc,
      Iso.hom_inv_id, Category.comp_id]
    -- the two identifications are for the same diagram, grouped differently
    exact Iso.hom_inv_id_assoc _ _
  have reassoc : ∀ {a b c d e f g h : TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
      (TopCat.of X)} (x : a ⟶ b) (y : b ⟶ c) (m₁ : c ⟶ d) (m₂ : d ⟶ e) (i : e ⟶ f) (w : c ⟶ f)
      (z : f ⟶ g) (r : g ⟶ h), m₁ ≫ m₂ ≫ i = w → (x ≫ y ≫ m₁) ≫ m₂ ≫ i ≫ z ≫ r =
        x ≫ (y ≫ w ≫ z) ≫ r := by
    intro _ _ _ _ _ _ _ _ x y m₁ m₂ i w z r hw
    rw [← hw]
    simp only [Category.assoc]
  unfold virtualComplexBoundaryIicInclusion partialVirtualDiagramBoundaryIicInclusion
  rw [pushforwardBaseBoundaryIso_def, TopCat.KPresheaf.intervalDiagramTotalMap_comp]
  erw [TopCat.KPresheaf.intervalDiagramTotalMap_comp,
    ImplicitAtlas.Core.virtualComplexTransportIso_inv, ImplicitAtlas.Core.virtualComplexIso_hom,
    ImplicitAtlas.Core.virtualComplexShrinking_def,
    ImplicitAtlas.Core.virtualComplexPushforwardInclusion_def,
    σ.pushforwardBoundaryIicIso_hom_app_intervalDiagramTotal hst,
    TopCat.KPresheaf.pushforwardComp_inv_app_intervalDiagramTotal]
  refine reassoc _ _ _ _ _ _ _ _ ?_
  exact middle (TopCat.ofHom (σ.boundaryBaseIicHomeomorph hst).symm.toContinuousMap) _
    (isStratification_iff.1
      (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
      _).isProperMap_ofHom_subtypeVal _ (σ.isProperMap_ofHom_subtypeVal_comp_baseBoundary t)
    ((σ.restrictAtlas s).toCore.partialVirtualDiagramTransportIso
      (σ.boundaryBaseIicHomeomorph hst) k hΓ n B).inv
    ((ImplicitAtlas.Core.Shrinking.ofIso (σ.restrictAtlasBoundaryIicIso hst)
      (σ.restrictAtlasBoundaryIicIso_groupEquiv hst)
      (σ.restrictAtlasBoundaryIicIso_obstructionEquiv hst)).partialVirtualDiagramHom k hΓ n B)
    (ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion
      (𝒜 := (σ.restrictAtlas t).boundaryAtlas.toImplicitAtlasWithBoundary.toCore)
      (hC := (σ.restrictCellLikeStratification t).boundaryStratification
        |>.isSubthickening_preimage_Iic _)
      (hY := (σ.restrictCellLikeStratification t).boundaryStratification
        |>.preimage_stratum_empty_Iic _)
      (σ.restrictAtlasBoundaryIic hst).toCore.isRegLocusShrinking_regLocus
      (isStratification_iff.1
        (σ.restrictCellLikeStratification t).boundaryStratification.isStratification_baseStratum
        _)
      k hΓ n B)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

/-! ### The inclusion of the closed stratum of `s` in that of `t` -/

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS) {s t : S}
  (h : s ≤ t)

/-- **The inclusion of deformation spaces of nested closed strata.** For `s ≤ t`, the continuous
map `D^s_(I,J,B) → D^t_(I,J,B)` from the deformation spaces of `σ.restrictAtlas s` to those of
`σ.restrictAtlas t`. It is the identification of `σ.restrictAtlas s` with the restriction of
`σ.restrictCellLikeStratification t` to its closed stratum of `⟨s, h⟩`
(`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph`,
`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding` of `restrictAtlasIicIso h`) followed by
the inclusion of the deformation spaces of that restriction
(`TauCeti.ImplicitAtlas.Core.deformationInclusion`). -/
def deformationIicInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    C((σ.restrictAtlas s).deformationSpace I hJB, (σ.restrictAtlas t).deformationSpace I hJB) :=
  -- the restriction of `σ.restrictCellLikeStratification t` to its closed stratum of `⟨s, h⟩` is,
  -- by definition, Tau Ceti's restriction of `σ.restrictAtlas t` to a subthickening, and
  -- shrinking it to its own regular loci gives it back
  (ImplicitAtlas.Core.deformationInclusion (𝒜 := (σ.restrictAtlas t).toCore)
      (hC := (σ.restrictCellLikeStratification t).isSubthickening_preimage_Iic _)
      (hY := (σ.restrictCellLikeStratification t).preimage_stratum_empty_Iic _)
      ((σ.restrictCellLikeStratification t).restrictAtlas
        ⟨s, h⟩).toCore.isRegLocusShrinking_regLocus
      I hJB).comp
    (((ImplicitAtlas.Core.Shrinking.ofIso (σ.restrictAtlasIicIso h)
        (σ.restrictAtlasIicIso_groupEquiv h)
        (σ.restrictAtlasIicIso_obstructionEquiv h)).deformationEmbedding I hJB).comp
      ((σ.restrictAtlas s).toCore.deformationSpaceTransportHomeomorph
        (σ.restrictRestrictBaseHomeomorph h).symm I hJB).symm.toContinuousMap)

/-- The inclusion of deformation spaces of nested closed strata is `(e, t, x) ↦ (e, t, x)`: it
sends a point `x` of the thickening of `σ.restrictAtlas s` at `J` to the same point of the
thickening of `σ.restrictAtlas t`. -/
@[simp]
theorem val_deformationIicInclusion_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (p : (σ.restrictAtlas s).deformationSpace I hJB) :
    (σ.deformationIicInclusion h I hJB p).val =
      (p.val.1, p.val.2.1, Set.inclusion (preimage_mono (Iic_subset_Iic.2 h)) p.val.2.2) := by
  -- each of the three maps of the composite keeps the point, by its own `val` lemma
  refine (ImplicitAtlas.Core.val_deformationInclusion_apply (𝒜 := (σ.restrictAtlas t).toCore)
    (hC := (σ.restrictCellLikeStratification t).isSubthickening_preimage_Iic _)
    (hY := (σ.restrictCellLikeStratification t).preimage_stratum_empty_Iic _)
    (hR := ((σ.restrictCellLikeStratification t).restrictAtlas
      ⟨s, h⟩).toCore.isRegLocusShrinking_regLocus) _).trans ?_
  refine (congrArg (fun r ↦ (r.1, r.2.1, Subtype.val r.2.2))
    ((ImplicitAtlas.Core.Shrinking.ofIso (σ.restrictAtlasIicIso h)
      (σ.restrictAtlasIicIso_groupEquiv h)
      (σ.restrictAtlasIicIso_obstructionEquiv h)).val_deformationEmbedding_apply
      (((σ.restrictAtlas s).toCore.deformationSpaceTransportHomeomorph
        (σ.restrictRestrictBaseHomeomorph h).symm I hJB).symm p))).trans ?_
  simp only [ImplicitAtlas.Core.Shrinking.ofIso_thickeningMap,
    restrictAtlasIicIso_thickeningHomeomorph,
    ImplicitAtlas.Core.coe_deformationSpaceTransportHomeomorph_symm_apply]
  ext <;> simp

/-- The inclusion of deformation spaces of nested closed strata is equivariant for `Γ_B`. -/
theorem deformationIicInclusion_deformationAction (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) (p : (σ.restrictAtlas s).deformationSpace I hJB) :
    σ.deformationIicInclusion h I hJB ((σ.restrictAtlas s).deformationAction I hJB g p) =
      (σ.restrictAtlas t).deformationAction I hJB g (σ.deformationIicInclusion h I hJB p) := by
  refine Subtype.ext ?_
  simp only [val_deformationIicInclusion_apply, ImplicitAtlas.Core.val_deformationAction_apply,
    Prod.mk.injEq, true_and]
  ext
  simp [ImplicitAtlas.coe_restrictAct_apply]

/-- The inclusion of deformation spaces of nested closed strata maps the complement of the support
of `K' ⊆ X^≤s` into the complement of the support of `K ⊆ X^≤t`, when every point of `X^≤s` in `K`
lies in `K'`. -/
theorem mapsTo_deformationIicInclusion_compl_deformationSupport (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) {K' : Set (σ.baseStratum ⁻¹' Iic s)} {K : Set (σ.baseStratum ⁻¹' Iic t)}
    (hK : Set.inclusion (preimage_mono (Iic_subset_Iic.2 h)) ⁻¹' K ⊆ K') :
    MapsTo (σ.deformationIicInclusion h I hJB) ((σ.restrictAtlas s).deformationSupport I hJB K')ᶜ
      ((σ.restrictAtlas t).deformationSupport I hJB K)ᶜ := by
  intro p hp hpK
  obtain ⟨he, hx, hxK⟩ := ImplicitAtlas.Core.mem_deformationSupport.1 hpK
  rw [val_deformationIicInclusion_apply] at he
  refine hp (ImplicitAtlas.Core.mem_deformationSupport.2
    ⟨he, (σ.mem_kuranishiZeroSet_restrictAtlas s).2 ?_, hK ?_⟩)
  · simpa using (σ.mem_kuranishiZeroSet_restrictAtlas t).1 hx
  · refine (congrArg (· ∈ K) (Subtype.ext ?_)).mp hxK
    simp [coe_footprintMap_restrictAtlas]

/-- The inclusion of deformation spaces of nested closed strata commutes with the comparison maps
`D_(I,J,B) × E_(B' \ B) → D_(I',J',B')`
(`TauCeti.ImplicitAtlas.Core.deformationMap`): both composites send `(e, t, x)` and `e'` to
`(e ⊕ e', t ⊕ 0, ψ_J'J(x))`. -/
theorem deformationIicInclusion_deformationMap {I I' J J' B B' : Finset A} (hII' : I ⊆ I')
    (hIJ' : I ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (hBB' : B ⊆ B')
    (p : (σ.restrictAtlas s).deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    σ.deformationIicInclusion h I' (hJ'J.trans (hJB.trans hBB'))
        ((σ.restrictAtlas s).deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      (σ.restrictAtlas t).deformationMap hII' hIJ' hJ'J hJB hBB'
        (σ.deformationIicInclusion h I hJB p) e' := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · ext
    simp [coe_footprintMap_restrictAtlas]

variable (k : Type u) [CommRing k] (n : ℤ)

/-- **The inclusion of partial virtual complexes of nested closed strata.** For `s ≤ t`, intervals
`I ⊆ J ⊆ B` and a virtual dimension `n`, the map of K-presheaves on `X` from the pushforward along
`X^≤s → X` of the partial virtual complex `R_IJ` of `σ.restrictAtlas s` to the pushforward along
`X^≤t → X` of that of `σ.restrictAtlas t`. On a compact set `K ⊆ X` it is the map of invariant
relative chains `C_(n + m_B - q)(D^s, D^s ∖ Z_(K ∩ X^≤s); o_(E_B)^∨)^(Γ_B) →
C_(n + m_B - q)(D^t, D^t ∖ Z_(K ∩ X^≤t); o_(E_B)^∨)^(Γ_B)` induced by the inclusion of deformation
spaces `deformationIicInclusion h`, through the map of pairs along supports
`TauCeti.ImplicitAtlas.supportPairPresheafHom`. Both complexes are formed with the same virtual
dimension `n`. -/
def partialVirtualComplexIicInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas s).partialVirtualComplex k n I hJB) ⟶
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas t).partialVirtualComplex k n I hJB) :=
  Functor.whiskerRight
    (ImplicitAtlas.supportPairPresheafHom
      -- the supports are given explicitly: unification does not find them in reasonable time
      (Z := ((σ.restrictAtlas s).deformationSupportHom I hJB).comp
        ⟨TopologicalSpace.Compacts.properPreimage
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal,
          TopologicalSpace.Compacts.properPreimage_mono _⟩)
      (Z' := ((σ.restrictAtlas t).deformationSupportHom I hJB).comp
        ⟨TopologicalSpace.Compacts.properPreimage
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal,
          TopologicalSpace.Compacts.properPreimage_mono _⟩)
      (hZ := fun g _ ↦ (σ.restrictAtlas s).mapsTo_smul_compl_deformationSupportHom I hJB g _)
      (hZ' := fun g _ ↦ (σ.restrictAtlas t).mapsTo_smul_compl_deformationSupportHom I hJB g _)
      (σ.deformationIicInclusion h I hJB) (σ.deformationIicInclusion_deformationAction h I hJB)
      fun _ ↦ σ.mapsTo_deformationIicInclusion_compl_deformationSupport h I hJB
        fun _ hx ↦ by simpa using hx)
    (ImplicitAtlas.invariantChainsFunctor ρ k B _)

variable {k n}

/-- The component at `K` of the inclusion of partial virtual complexes of nested closed strata is
the map of invariant relative chains induced by the map of pairs along supports of the inclusion
of deformation spaces, from the deformation pair of `K ∩ X^≤s` for `σ.restrictAtlas s` to that of
`K ∩ X^≤t` for `σ.restrictAtlas t`. -/
theorem partialVirtualComplexIicInclusion_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    (σ.partialVirtualComplexIicInclusion h k n I hJB).app K =
      (ImplicitAtlas.invariantChainsFunctor ρ k B _).map
        ((ImplicitAtlas.supportPairPresheafHom
          (Z := ((σ.restrictAtlas s).deformationSupportHom I hJB).comp
            ⟨TopologicalSpace.Compacts.properPreimage
              (isStratification_iff.1
                σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal,
              TopologicalSpace.Compacts.properPreimage_mono _⟩)
          (Z' := ((σ.restrictAtlas t).deformationSupportHom I hJB).comp
            ⟨TopologicalSpace.Compacts.properPreimage
              (isStratification_iff.1
                σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal,
              TopologicalSpace.Compacts.properPreimage_mono _⟩)
          (hZ := fun g _ ↦ (σ.restrictAtlas s).mapsTo_smul_compl_deformationSupportHom I hJB g _)
          (hZ' := fun g _ ↦ (σ.restrictAtlas t).mapsTo_smul_compl_deformationSupportHom I hJB g _)
          (σ.deformationIicInclusion h I hJB) (σ.deformationIicInclusion_deformationAction h I hJB)
          fun _ ↦ σ.mapsTo_deformationIicInclusion_compl_deformationSupport h I hJB
            fun _ hx ↦ by simpa using hx).app K) :=
  (rfl)

/-- **The composite `s → ∂t → t` is the inclusion of nested closed strata.** For `s < t` and
intervals `I ⊆ J ⊆ B`, the map `partialVirtualComplexBoundaryIicInclusion hst` of partial virtual
complexes, in the virtual dimension `dim t - 1` of the boundary atlas of `σ.restrictAtlas t`,
followed by the pushforward along `X^≤t → X` of the boundary chain map of `σ.restrictAtlas t`
(`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualComplexι`), is the inclusion
`partialVirtualComplexIicInclusion` for `s ≤ t` in the same virtual dimension. -/
@[reassoc]
theorem
    partialVirtualComplexBoundaryIicInclusion_comp_pushforward_map_boundaryPartialVirtualComplexι
    (hst : s < t) (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    σ.partialVirtualComplexBoundaryIicInclusion hst k (dim t - 1) B I hJB ≫
      (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).map
        ((σ.restrictAtlas t).boundaryPartialVirtualComplexι k I hJB) =
      σ.partialVirtualComplexIicInclusion hst.le k (dim t - 1) I hJB := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  -- the source of the boundary chain map is the pushforward of the boundary atlas only after
  -- unfolding `boundaryPartialVirtualComplex`, so its component is put in by unification
  refine (NatTrans.comp_app _ _ _).trans (Eq.trans (congrArg (_ ≫ ·)
    ((σ.restrictAtlas t).boundaryPartialVirtualComplexι_app k I hJB (Opposite.op
      (TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal
        K.unop)))) ?_)
  rw [partialVirtualComplexIicInclusion_app]
  -- `partialVirtualComplexBoundaryIicInclusion` has no public `_def` lemma (see the module
  -- docstring), so it is unfolded here
  unfold partialVirtualComplexBoundaryIicInclusion
  simp only [NatTrans.comp_app, pushforwardBoundaryIicIso_def, pushforwardBaseBoundaryIso_def,
    Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.map_comp,
    ImplicitAtlas.Core.partialVirtualComplex_map, TopCat.KPresheaf.pushforwardEq_hom_app_app,
    TopCat.KPresheaf.pushforwardComp_inv_app_app,
    TopCat.KPresheaf.pushforwardIsoPullbackSymm_hom_app_app, TopCat.KPresheaf.pushforward_map_app,
    Category.assoc]
  -- the remaining maps are typed through pushforwards along composites, which are the iterated
  -- pushforwards only by definition, so their components are rewritten up to unfolding
  erw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app,
    TopCat.KPresheaf.pushforwardComp_inv_app_app, TopCat.KPresheaf.pushforwardComp_inv_app_app,
    NatTrans.comp_app, Category.id_comp, Category.comp_id, TopCat.KPresheaf.pushforward_map_app,
    TopCat.KPresheaf.pushforward_map_app,
    ImplicitAtlas.Core.partialVirtualComplexTransportIso_inv_app,
    TopCat.KPresheaf.pushforward_map_app, ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom_app,
    ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion_app, Category.id_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp]
  -- both sides are the invariant chains of a map of deformation pairs; on points both maps are
  -- `(e, t, x) ↦ (e, t, x)`
  refine congrArg (ImplicitAtlas.invariantChainsFunctor ρ k B _).map ?_
  refine NatTrans.ext (funext fun W ↦ TopPair.hom_ext_of_fst _
    (ConcreteCategory.ext_apply fun p ↦ ?_))
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app]
  simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  erw [ImplicitAtlasWithBoundary.deformationBoundaryPairInclusion_app_fst_apply,
    ImplicitAtlas.Core.deformationPairInclusion_app_fst_apply,
    ImplicitAtlas.Core.Shrinking.deformationPairHom_app_app_fst_apply,
    ImplicitAtlas.Core.deformationPairTransportIso_inv_app_fst_apply,
    ImplicitAtlas.Core.deformationPairRestriction_app_fst_apply,
    ImplicitAtlas.Core.deformationPairRestriction_app_fst_apply,
    ImplicitAtlas.supportPairPresheafHom_app_app_fst_apply]
  refine Subtype.ext ((ImplicitAtlasWithBoundary.val_deformationBoundaryInclusion _).trans
    (Eq.trans ?_ (σ.val_deformationIicInclusion_apply hst.le I hJB p).symm))
  erw [ImplicitAtlas.Core.val_deformationInclusion_apply,
    ImplicitAtlas.Core.Shrinking.val_deformationEmbedding_apply]
  simp only [ImplicitAtlas.Core.Shrinking.ofIso_thickeningMap,
    restrictAtlasBoundaryIicIso_thickeningHomeomorph]
  erw [ImplicitAtlas.Core.coe_deformationSpaceTransportHomeomorph_symm_apply]
  ext <;> simp

/-- **The inclusion of partial virtual complexes of nested closed strata commutes with their
comparisons** `R_IJ ⟶ R_I'J'` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`), for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`, those of `σ.restrictAtlas s` and of `σ.restrictAtlas t` being pushed
forward to `X`. -/
@[reassoc]
theorem partialVirtualComplexIicInclusion_comp_partialVirtualComplexMap {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    σ.partialVirtualComplexIicInclusion h k n I hJB ≫
        (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas t).partialVirtualComplexMap k n hII' hI'J' hJ'J hJB) =
      (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas s).partialVirtualComplexMap k n hII' hI'J' hJ'J hJB) ≫
        σ.partialVirtualComplexIicInclusion h k n I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app,
    TopCat.KPresheaf.pushforward_map_app, partialVirtualComplexIicInclusion_app,
    partialVirtualComplexIicInclusion_app]
  -- the inclusion is the map of invariant chains along the supports `K ↦ Z_(K ∩ X^≤s)` and
  -- `K ↦ Z_(K ∩ X^≤t)`, whose maps of compact sets are the proper preimages
  rw [← Functor.whiskerRight_app, ← Functor.whiskerRight_app]
  exact
    ImplicitAtlas.Core.whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexMap_app
      (φ₁ := ⟨TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal,
        TopologicalSpace.Compacts.properPreimage_mono _⟩)
      (φ₂ := ⟨TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal,
        TopologicalSpace.Compacts.properPreimage_mono _⟩)
      k n hII' hI'J' hJ'J hJB _ _ _ _ _ _
      (fun p ↦ σ.deformationIicInclusion_deformationMap h hII' (hII'.trans hI'J') hJ'J hJB
        subset_rfl p 0) K

/-- **The inclusion of partial virtual complexes of nested closed strata commutes with the
interval arrows** (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`), those of
`σ.restrictAtlas s` and of `σ.restrictAtlas t` being pushed forward to `X`: the comparisons
commute with it, and the weights `|Γ_(J ∖ J')|⁻¹` are the same, since both atlases have the
isotropy groups of `𝒜`. -/
@[reassoc]
theorem partialVirtualComplexIicInclusion_comp_partialVirtualComplexArrow
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    σ.partialVirtualComplexIicInclusion h k n I hJB ≫
        (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas t).partialVirtualComplexArrow k hΓ n hII' hI'J' hJ'J hJB) =
      (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas s).partialVirtualComplexArrow k hΓ n hII' hI'J' hJ'J hJB) ≫
        σ.partialVirtualComplexIicInclusion h k n I' (hJ'J.trans hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app,
    TopCat.KPresheaf.pushforward_map_app, partialVirtualComplexIicInclusion_app,
    partialVirtualComplexIicInclusion_app, ← Functor.whiskerRight_app, ← Functor.whiskerRight_app]
  exact
    ImplicitAtlas.Core.whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexArrow_app
      (φ₁ := ⟨TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal,
        TopologicalSpace.Compacts.properPreimage_mono _⟩)
      (φ₂ := ⟨TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal,
        TopologicalSpace.Compacts.properPreimage_mono _⟩)
      k n hΓ hII' hI'J' hJ'J hJB _ _ _ _ _ _
      (fun p ↦ σ.deformationIicInclusion_deformationMap h hII' (hII'.trans hI'J') hJ'J hJB
        subset_rfl p 0) K

/-- **The inclusion of partial virtual complexes of nested closed strata commutes with the
reindexing along the virtual dimension**: for `d + m = d'`, the reindexings
`R_IJ^(d') ≅ R_IJ^d[-m]` of `σ.restrictAtlas s` and of `σ.restrictAtlas t`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexReindexIso`), pushed forward to `X`, carry the
inclusion formed in dimension `d'` to the shift by `-m` of the one formed in dimension `d`. -/
@[reassoc]
theorem partialVirtualComplexIicInclusion_comp_pushforward_map_partialVirtualComplexReindexIso_hom
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {d d' : ℤ} (m : ℤ) (hd : d + m = d') :
    σ.partialVirtualComplexIicInclusion h k d' I hJB ≫
        (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas t).partialVirtualComplexReindexIso k I hJB m hd).hom =
      (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas s).partialVirtualComplexReindexIso k I hJB m hd).hom ≫
        Functor.whiskerRight (σ.partialVirtualComplexIicInclusion h k d I hJB)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-m)) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app,
    TopCat.KPresheaf.pushforward_map_app, Functor.whiskerRight_app,
    partialVirtualComplexIicInclusion_app, partialVirtualComplexIicInclusion_app,
    ← Functor.whiskerRight_app, ← Functor.whiskerRight_app]
  open ImplicitAtlas.Core in
  exact
    whiskerRight_supportPairPresheafHom_app_comp_partialVirtualComplexReindexIso_hom_app
      (φ₁ := ⟨TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal,
        TopologicalSpace.Compacts.properPreimage_mono _⟩)
      (φ₂ := ⟨TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal,
        TopologicalSpace.Compacts.properPreimage_mono _⟩)
      k I hJB _ _ _ m hd K

variable (k) in
/-- **The map of interval diagrams of partial virtual complexes of nested closed strata.** For
`s ≤ t`, a finite set `B` of indices and a virtual dimension `n`, the maps
`partialVirtualComplexIicInclusion h k n I hJB` on the intervals `I ⊆ J ⊆ B`, as one map from the
pushforward along `X^≤s → X` of the interval diagram of partial virtual complexes of
`σ.restrictAtlas s` to the pushforward along `X^≤t → X` of that of `σ.restrictAtlas t`. It is the
map of partial virtual diagrams along supports
(`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramSupportHom`) of the inclusions of deformation
spaces `deformationIicInclusion h`, for the maps of compact sets `K ↦ K ∩ X^≤s` and
`K ↦ K ∩ X^≤t`, along which the pushforwards are read. -/
def partialVirtualDiagramIicInclusion (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ)
    (B : Finset A) :
    (σ.restrictAtlas s).partialVirtualDiagram k hΓ n B ⋙
        TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal ⟶
      (σ.restrictAtlas t).partialVirtualDiagram k hΓ n B ⋙
        TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal :=
  -- the pushforward along `X^≤s → X` is, by definition, the precomposition with `K ↦ K ∩ X^≤s`
  ImplicitAtlas.Core.partialVirtualDiagramSupportHom
    (φ₁ := ⟨TopologicalSpace.Compacts.properPreimage
      (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal,
      TopologicalSpace.Compacts.properPreimage_mono _⟩)
    (φ₂ := ⟨TopologicalSpace.Compacts.properPreimage
      (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal,
      TopologicalSpace.Compacts.properPreimage_mono _⟩) k
    (fun I {_} hJB ↦ σ.deformationIicInclusion h I hJB)
    (fun I {_} hJB ↦ σ.deformationIicInclusion_deformationAction h I hJB)
    (fun I {_} hJB _ ↦ σ.mapsTo_deformationIicInclusion_compl_deformationSupport h I hJB
      fun _ hx ↦ by simpa using hx)
    (fun hII' hI'J' hJ'J hJB p ↦
      σ.deformationIicInclusion_deformationMap h hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0)
    hΓ n

/-- The map of interval diagrams of nested closed strata is the map of partial virtual diagrams
along supports of the inclusions of deformation spaces, for the maps of compact sets
`K ↦ K ∩ X^≤s` and `K ↦ K ∩ X^≤t`. -/
theorem partialVirtualDiagramIicInclusion_def (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ)
    (B : Finset A) :
    σ.partialVirtualDiagramIicInclusion h k hΓ n B =
      ImplicitAtlas.Core.partialVirtualDiagramSupportHom
        (φ₁ := ⟨TopologicalSpace.Compacts.properPreimage
          (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal,
          TopologicalSpace.Compacts.properPreimage_mono _⟩)
        (φ₂ := ⟨TopologicalSpace.Compacts.properPreimage
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal,
          TopologicalSpace.Compacts.properPreimage_mono _⟩) k
        (fun I {_} hJB ↦ σ.deformationIicInclusion h I hJB)
        (fun I {_} hJB ↦ σ.deformationIicInclusion_deformationAction h I hJB)
        (fun I {_} hJB _ ↦ σ.mapsTo_deformationIicInclusion_compl_deformationSupport h I hJB
          fun _ hx ↦ by simpa using hx)
        (fun hII' hI'J' hJ'J hJB p ↦
          σ.deformationIicInclusion_deformationMap h hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p
            0)
        hΓ n :=
  (rfl)

-- Not `@[simp]`, for the reason given at `TauCeti.ImplicitAtlas.Core.Shrinking.
-- partialVirtualDiagramHom_app`.
/-- The component at an interval `I ⊆ J` of the map of interval diagrams of nested closed strata
is the inclusion of partial virtual complexes `partialVirtualComplexIicInclusion`. -/
theorem partialVirtualDiagramIicInclusion_app (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (B : Finset A) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s
            |>.isProperMap_ofHom_subtypeVal)).obj
        ((σ.restrictAtlas s).partialVirtualComplex k n x.unop.fst.val x.unop.snd.property) ⟶
      (TopCat.KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).obj
        ((σ.restrictAtlas t).partialVirtualComplex k n x.unop.fst.val x.unop.snd.property))
      ((σ.partialVirtualDiagramIicInclusion h k hΓ n B).app x)
      (σ.partialVirtualComplexIicInclusion h k n x.unop.fst.val x.unop.snd.property) :=
  -- on each compact set, both are the invariant chains of the map of pairs along supports induced
  -- by `deformationIicInclusion h`
  NatTrans.ext (funext fun K ↦ by
    rw [partialVirtualDiagramIicInclusion_def, partialVirtualComplexIicInclusion_app,
      ← Functor.whiskerRight_app]
    exact ImplicitAtlas.Core.partialVirtualDiagramSupportHom_app_app _ _ _ _ hΓ n x K)

/-- **The map of interval diagrams of nested closed strata commutes with the reindexing along the
virtual dimension**: for `d + m = d'`, the reindexings of the interval diagrams of
`σ.restrictAtlas s` and of `σ.restrictAtlas t`
(`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`), pushed forward to `X`, carry the
map formed in dimension `d'` to the shift by `-m` of the one formed in dimension `d`. -/
@[reassoc]
theorem partialVirtualDiagramIicInclusion_comp_whiskerRight_partialVirtualDiagramReindexIso_hom
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A) {d d' : ℤ} (m : ℤ)
    (hd : d + m = d') :
    σ.partialVirtualDiagramIicInclusion h k hΓ d' B ≫
        Functor.whiskerRight ((σ.restrictAtlas t).partialVirtualDiagramReindexIso k hΓ B m hd).hom
          (TopCat.KPresheaf.pushforward
            (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
            (isStratification_iff.1 σ.isStratification_baseStratum t
              |>.isProperMap_ofHom_subtypeVal)) =
      Functor.whiskerRight ((σ.restrictAtlas s).partialVirtualDiagramReindexIso k hΓ B m hd).hom
          (TopCat.KPresheaf.pushforward
            (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
            (isStratification_iff.1 σ.isStratification_baseStratum s
              |>.isProperMap_ofHom_subtypeVal)) ≫
        Functor.whiskerRight (σ.partialVirtualDiagramIicInclusion h k hΓ d B)
          ((Functor.whiskeringRight _ _ _).obj
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-m))) := by
  refine NatTrans.ext (funext fun x ↦ NatTrans.ext (funext fun K ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerRight_app, Functor.whiskerRight_app,
    Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
    TopCat.KPresheaf.pushforward_map_app, TopCat.KPresheaf.pushforward_map_app,
    partialVirtualDiagramIicInclusion_def, partialVirtualDiagramIicInclusion_def]
  open ImplicitAtlas.Core in
  exact partialVirtualDiagramSupportHom_comp_partialVirtualDiagramReindexIso_hom_app_app _ _ _ _
    hΓ m hd x K

/-- **From a closed stratum through the boundary of a larger one, as maps of interval diagrams.**
For `s < t` and a finite set `B` of indices, the map of interval diagrams
`partialVirtualDiagramBoundaryIicInclusion hst`, in the virtual dimension `dim t - 1` of the
boundary atlas of `σ.restrictAtlas t`, followed by Tau Ceti's boundary chain maps
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagramι` of `σ.restrictAtlas t` pushed
forward along `X^≤t → X`, is the map of interval diagrams `partialVirtualDiagramIicInclusion` for
`s ≤ t` in the same virtual dimension. -/
@[reassoc]
theorem partialVirtualDiagramBoundaryIicInclusion_comp_whiskerRight_boundaryPartialVirtualDiagramι
    (hst : s < t) (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A) :
    σ.partialVirtualDiagramBoundaryIicInclusion hst k hΓ (dim t - 1) B ≫
        Functor.whiskerRight ((σ.restrictAtlas t).boundaryPartialVirtualDiagramι k hΓ B)
          (TopCat.KPresheaf.pushforward
            (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
            (isStratification_iff.1 σ.isStratification_baseStratum t
              |>.isProperMap_ofHom_subtypeVal)) =
      σ.partialVirtualDiagramIicInclusion hst.le k hΓ (dim t - 1) B := by
  -- the target of `partialVirtualDiagramBoundaryIicInclusion` is the source of the whiskered
  -- boundary chain maps only after unfolding `boundaryPartialVirtualDiagram`, so `rw` sees an
  -- ill-typed motive at the composite, and its two components are taken apart by unification
  refine NatTrans.ext (funext fun x ↦ (NatTrans.comp_app _ _ _).trans ?_)
  rw [Functor.whiskerRight_app, ImplicitAtlasWithBoundary.boundaryPartialVirtualDiagramι_app,
    partialVirtualDiagramIicInclusion_app]
  exact (congrArg (· ≫ _) (σ.partialVirtualDiagramBoundaryIicInclusion_app hst k hΓ _ B x)).trans
    (σ.partialVirtualComplexBoundaryIicInclusion_comp_pushforward_map_boundaryPartialVirtualComplexι
      hst _ _)

variable {w : S} (htw : t ≤ w)

/-- For `s ≤ t ≤ w`, applying the inclusion of deformation spaces for `s ≤ t` and then the one
for `t ≤ w` to a point gives its image under the one for `s ≤ w`. -/
@[simp]
theorem deformationIicInclusion_deformationIicInclusion (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (p) :
    σ.deformationIicInclusion htw I hJB (σ.deformationIicInclusion h I hJB p) =
      σ.deformationIicInclusion (h.trans htw) I hJB p :=
  Subtype.ext (by simp)

/-- For `s ≤ t ≤ w`, the inclusion of deformation spaces for `s ≤ t` followed by the one for
`t ≤ w` is the one for `s ≤ w`. -/
theorem deformationIicInclusion_comp_deformationIicInclusion (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    (σ.deformationIicInclusion htw I hJB).comp (σ.deformationIicInclusion h I hJB) =
      σ.deformationIicInclusion (h.trans htw) I hJB :=
  ContinuousMap.ext (σ.deformationIicInclusion_deformationIicInclusion h htw I hJB)

/-- **The inclusions of partial virtual complexes of nested closed strata compose.** For
`s ≤ t ≤ w`, intervals `I ⊆ J ⊆ B` and a virtual dimension `n`, the inclusion of partial virtual
complexes for `s ≤ t` followed by the one for `t ≤ w` is the one for `s ≤ w`. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexIicInclusion_comp_partialVirtualComplexIicInclusion (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    σ.partialVirtualComplexIicInclusion h k n I hJB ≫
        σ.partialVirtualComplexIicInclusion htw k n I hJB =
      σ.partialVirtualComplexIicInclusion (h.trans htw) k n I hJB :=
  (Functor.whiskerRight_comp _ _ _).symm.trans
    (congrArg (Functor.whiskerRight · (ImplicitAtlas.invariantChainsFunctor ρ k B _))
      (ImplicitAtlas.supportPairPresheafHom_comp_supportPairPresheafHom_of_comp_eq
        (σ.deformationIicInclusion_comp_deformationIicInclusion h htw I hJB)))

/-- **The maps of interval diagrams of nested closed strata compose.** For `s ≤ t ≤ w`, a finite
set `B` of indices and a virtual dimension `n`, the map of pushed-forward interval diagrams for
`s ≤ t` followed by the one for `t ≤ w` is the one for `s ≤ w`. -/
@[reassoc (attr := simp)]
theorem partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramIicInclusion
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (B : Finset A) :
    σ.partialVirtualDiagramIicInclusion h k hΓ n B ≫
        σ.partialVirtualDiagramIicInclusion htw k hΓ n B =
      σ.partialVirtualDiagramIicInclusion (h.trans htw) k hΓ n B := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [NatTrans.comp_app, partialVirtualDiagramIicInclusion_app,
    partialVirtualDiagramIicInclusion_app, partialVirtualDiagramIicInclusion_app]
  exact σ.partialVirtualComplexIicInclusion_comp_partialVirtualComplexIicInclusion h htw _ _

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
