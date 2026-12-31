/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.Proper
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Iterate
public import SymplecticGeometry.Topology.ImplicitAtlas.Transport
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Iso
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.RestrictPushforward
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Transport
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pushforward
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

The two maps are composites through the cut, which is Tau Ceti's restriction of the boundary
atlas to a subthickening, with the same regular loci, only by definition. This file therefore
imports with `import all` the modules of Tau Ceti that define `restrictAtlas`, `boundaryAtlas`,
`ImplicitAtlas.toImplicitAtlasWithBoundary` and `ImplicitAtlas.Core.restrictRegLocus`. For the same
reason the composites cannot be stated in a public `_def` lemma; the top-summand lemma is how
other files use them.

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
  Tau Ceti's `TauCeti.ImplicitAtlas.Core.deformationInclusion` of the restriction. It is
  equivariant (`deformationIicInclusion_deformationAction`) and maps the complement of the support
  of `K' ⊆ X^≤s` into that of `K ⊆ X^≤t` once `K ∩ X^≤s ⊆ K'`
  (`mapsTo_deformationIicInclusion_compl_deformationSupport`), so it is a map of deformation pairs
  `deformationPairIicInclusion h I hJB hK`, which commutes with their restrictions
  (`deformationPairRestriction_comp_deformationPairIicInclusion`).
* `partialVirtualComplexIicInclusion h k n I hJB`: the map of K-presheaves on `X` from the
  pushforward along `X^≤s → X` of the partial virtual complex `R_IJ` of `σ.restrictAtlas s` to the
  pushforward along `X^≤t → X` of that of `σ.restrictAtlas t`, in a common virtual dimension `n`,
  whose component at a compact `K ⊆ X` is the invariant chains functor applied to the map of
  deformation pairs of `K ∩ X^≤s` and `K ∩ X^≤t`
  (`partialVirtualComplexIicInclusion_app`). It is defined by these components, as Tau Ceti's
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplexInclusion` and the library's
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion` are, rather than as a
  composite of natural transformations, so that its components are stated by
  `partialVirtualComplexIicInclusion_app`, which other files use in place of a `_def` lemma.
  Its definition and proofs adapt those of `partialVirtualComplexPushforwardInclusion` and of Tau
  Ceti's `deformationPairInclusion` and
  `deformationPairRestriction_comp_deformationPairInclusion`.

Nothing here needs `dim t = dim s + 1`; that hypothesis enters when the virtual dimension
`dim t - 1` of the boundary atlas is compared with the virtual dimension `dim s` of
`σ.restrictAtlas s`, so the maps above take any common virtual dimension `n`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1–6.2.
-/

public section

noncomputable section

open CategoryTheory Set Topology

universe u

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

/-- The inclusion of deformation spaces of nested closed strata is equivariant for `Γ_B`. -/
theorem deformationIicInclusion_deformationAction (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) (p : (σ.restrictAtlas s).deformationSpace I hJB) :
    σ.deformationIicInclusion h I hJB ((σ.restrictAtlas s).deformationAction I hJB g p) =
      (σ.restrictAtlas t).deformationAction I hJB g (σ.deformationIicInclusion h I hJB p) := by
  let H := (σ.restrictAtlas s).toCore.deformationSpaceTransportHomeomorph
    (σ.restrictRestrictBaseHomeomorph h).symm I hJB
  let Φ := ImplicitAtlas.Core.Shrinking.ofIso (σ.restrictAtlasIicIso h)
    (σ.restrictAtlasIicIso_groupEquiv h) (σ.restrictAtlasIicIso_obstructionEquiv h)
  have hH : H.symm ((σ.restrictAtlas s).deformationAction I hJB g p) =
      ((σ.restrictAtlas s).toCore.transport (σ.restrictRestrictBaseHomeomorph h).symm
        ).deformationAction I hJB g (H.symm p) := by
    rw [Homeomorph.symm_apply_eq,
      ImplicitAtlas.Core.deformationSpaceTransportHomeomorph_deformationAction,
      Homeomorph.apply_symm_apply]
  -- the composite is applied by unfolding: the deformation spaces of the closed stratum of
  -- `⟨s, h⟩` are those of Tau Ceti's restriction only by definition, so `rw` cannot split it
  exact (congrArg (fun q ↦ ImplicitAtlas.Core.deformationInclusion
      (𝒜 := (σ.restrictAtlas t).toCore)
      (hC := (σ.restrictCellLikeStratification t).isSubthickening_preimage_Iic _)
      (hY := (σ.restrictCellLikeStratification t).preimage_stratum_empty_Iic _)
      ((σ.restrictCellLikeStratification t).restrictAtlas
        ⟨s, h⟩).toCore.isRegLocusShrinking_regLocus
      I hJB (Φ.deformationEmbedding I hJB q)) hH).trans
    ((congrArg _ (Φ.deformationEmbedding_deformationAction g (H.symm p))).trans
      (ImplicitAtlas.Core.deformationInclusion_deformationAction _ g _))

/-- The inclusion of deformation spaces of nested closed strata maps the complement of the support
of `K' ⊆ X^≤s` into the complement of the support of `K ⊆ X^≤t`, when every point of `X^≤s` in `K`
lies in `K'`. -/
theorem mapsTo_deformationIicInclusion_compl_deformationSupport (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) {K' : Set (σ.baseStratum ⁻¹' Iic s)} {K : Set (σ.baseStratum ⁻¹' Iic t)}
    (hK : Set.inclusion (preimage_mono (Iic_subset_Iic.2 h)) ⁻¹' K ⊆ K') :
    MapsTo (σ.deformationIicInclusion h I hJB) ((σ.restrictAtlas s).deformationSupport I hJB K')ᶜ
      ((σ.restrictAtlas t).deformationSupport I hJB K)ᶜ := by
  intro p hp hpK
  let H := (σ.restrictAtlas s).toCore.deformationSpaceTransportHomeomorph
    (σ.restrictRestrictBaseHomeomorph h).symm I hJB
  let Φ := ImplicitAtlas.Core.Shrinking.ofIso (σ.restrictAtlasIicIso h)
    (σ.restrictAtlasIicIso_groupEquiv h) (σ.restrictAtlasIicIso_obstructionEquiv h)
  -- the composite is applied by unfolding, as in `deformationIicInclusion_deformationAction`
  have h₁ := (Φ.deformationEmbedding_mem_deformationSupport_iff (H.symm p)).1
    ((ImplicitAtlas.Core.deformationInclusion_mem_deformationSupport_iff
      ((σ.restrictCellLikeStratification t).restrictAtlas
        ⟨s, h⟩).toCore.isRegLocusShrinking_regLocus
      (Φ.deformationEmbedding I hJB (H.symm p))).1 hpK)
  have := not_not.1
    (((σ.restrictAtlas s).toCore.mem_compl_deformationSupport_transport_iff _ I hJB _
    (H.symm p)).not.1 (not_not.2 h₁))
  rw [Homeomorph.apply_symm_apply] at this
  refine hp (ImplicitAtlas.Core.deformationSupport_mono ?_ this)
  rintro _ ⟨y, hy, rfl⟩
  refine hK ?_
  rw [mem_preimage, show inclusion _ ((σ.restrictRestrictBaseHomeomorph h).symm.symm y) = y.val from
    Subtype.ext (by simp)]
  exact hy

/-- **The inclusion of deformation pairs of nested closed strata.** For `s ≤ t`, subsets
`K' ⊆ X^≤s` and `K ⊆ X^≤t` such that every point of `X^≤s` in `K` lies in `K'`, the map of
deformation pairs `(D^s_(I,J,B), D^s_(I,J,B) ∖ Z_K') ⟶ (D^t_(I,J,B), D^t_(I,J,B) ∖ Z_K)` from those
of `σ.restrictAtlas s` to those of `σ.restrictAtlas t`, induced by the inclusion of deformation
spaces `deformationIicInclusion h`. It is equivariant for `Γ_B`
(`deformationIicInclusion_deformationAction`). -/
def deformationPairIicInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K' : Set (σ.baseStratum ⁻¹' Iic s)} {K : Set (σ.baseStratum ⁻¹' Iic t)}
    (hK : Set.inclusion (preimage_mono (Iic_subset_Iic.2 h)) ⁻¹' K ⊆ K') :
    (σ.restrictAtlas s).deformationPairFunctor I hJB K' ⟶
      (σ.restrictAtlas t).deformationPairFunctor I hJB K :=
  SingleObj.natTrans (TopPair.ofSubsetMap (TopCat.ofHom (σ.deformationIicInclusion h I hJB))
    (σ.mapsTo_deformationIicInclusion_compl_deformationSupport h I hJB hK)) fun g ↦ by
    dsimp only [ImplicitAtlas.Core.deformationPairFunctor_map]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun p ↦ σ.deformationIicInclusion_deformationAction h I hJB g p)

/-- The inclusion of deformation pairs of nested closed strata is the inclusion of deformation
spaces. -/
@[simp]
theorem deformationPairIicInclusion_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K' : Set (σ.baseStratum ⁻¹' Iic s)} {K : Set (σ.baseStratum ⁻¹' Iic t)}
    (hK : Set.inclusion (preimage_mono (Iic_subset_Iic.2 h)) ⁻¹' K ⊆ K')
    (y : SingleObj ((α : B) → Γ α)) (p : (σ.restrictAtlas s).deformationSpace I hJB) :
    Eq (α := (σ.restrictAtlas t).deformationSpace I hJB)
      (TopPair.Hom.fst ((σ.deformationPairIicInclusion h I hJB hK).app y) p)
      (σ.deformationIicInclusion h I hJB p) :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of ((σ.restrictAtlas s).deformationSpace I hJB)) _ _ p

/-- **The inclusion of deformation pairs of nested closed strata commutes with the restrictions**
of the deformation pairs along inclusions of supports `K'₁ ⊆ K'₂` in `X^≤s` and `K₁ ⊆ K₂` in
`X^≤t`: both composites are induced by the inclusion of deformation spaces. -/
@[reassoc]
theorem deformationPairRestriction_comp_deformationPairIicInclusion (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) {K'₁ K'₂ : Set (σ.baseStratum ⁻¹' Iic s)}
    {K₁ K₂ : Set (σ.baseStratum ⁻¹' Iic t)} (h' : K'₁ ⊆ K'₂) (h₁₂ : K₁ ⊆ K₂)
    (hK₁ : Set.inclusion (preimage_mono (Iic_subset_Iic.2 h)) ⁻¹' K₁ ⊆ K'₁)
    (hK₂ : Set.inclusion (preimage_mono (Iic_subset_Iic.2 h)) ⁻¹' K₂ ⊆ K'₂) :
    (σ.restrictAtlas s).deformationPairRestriction I hJB h' ≫
        σ.deformationPairIicInclusion h I hJB hK₁ =
      σ.deformationPairIicInclusion h I hJB hK₂ ≫
        (σ.restrictAtlas t).deformationPairRestriction I hJB h₁₂ := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, ImplicitAtlas.Core.deformationPairRestriction_app,
    ImplicitAtlas.Core.deformationPairRestriction_app]
  -- Both composites have ambient map `deformationIicInclusion`, since the restrictions are
  -- identities.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

variable (k : Type u) [CommRing k] (n : ℤ)

/-- **The inclusion of partial virtual complexes of nested closed strata.** For `s ≤ t`, intervals
`I ⊆ J ⊆ B` and a virtual dimension `n`, the map of K-presheaves on `X` from the pushforward along
`X^≤s → X` of the partial virtual complex `R_IJ` of `σ.restrictAtlas s` to the pushforward along
`X^≤t → X` of that of `σ.restrictAtlas t`. On a compact set `K ⊆ X` it is the map of invariant
relative chains `C_(n + m_B - q)(D^s, D^s ∖ Z_(K ∩ X^≤s); o_(E_B)^∨)^(Γ_B) →
C_(n + m_B - q)(D^t, D^t ∖ Z_(K ∩ X^≤t); o_(E_B)^∨)^(Γ_B)` induced by the inclusion of deformation
pairs `deformationPairIicInclusion h`. Both complexes are formed with the same virtual dimension
`n`. -/
def partialVirtualComplexIicInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas s).partialVirtualComplex k n I hJB) ⟶
    (TopCat.KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas t).partialVirtualComplex k n I hJB) where
  app K := (ImplicitAtlas.invariantChainsFunctor ρ k B _).map
    (σ.deformationPairIicInclusion h I hJB
      (K' := TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal
        K.unop)
      (K := TopologicalSpace.Compacts.properPreimage
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal
        K.unop)
      fun x hx ↦ by simpa using hx)
  naturality K L f := by
    let F := ImplicitAtlas.invariantChainsFunctor ρ k B (n + ∑ α ∈ B, (Module.finrank ℝ (E α) : ℤ))
    refine (F.map_comp _ _).symm.trans (Eq.trans (F.congr_map ?_) (F.map_comp _ _))
    rw [ImplicitAtlas.Core.deformationPairPresheaf_map,
      ImplicitAtlas.Core.deformationPairPresheaf_map]
    exact σ.deformationPairRestriction_comp_deformationPairIicInclusion h I hJB _ _ _ _

variable {k n}

/-- The component at `K` of the inclusion of partial virtual complexes of nested closed strata is
the map of invariant relative chains induced by the inclusion of the deformation pair of
`K ∩ X^≤s` for `σ.restrictAtlas s` into that of `K ∩ X^≤t` for `σ.restrictAtlas t`. -/
theorem partialVirtualComplexIicInclusion_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    (σ.partialVirtualComplexIicInclusion h k n I hJB).app K =
      (ImplicitAtlas.invariantChainsFunctor ρ k B _).map
        (σ.deformationPairIicInclusion h I hJB
          (K' := TopologicalSpace.Compacts.properPreimage
            (isStratification_iff.1 σ.isStratification_baseStratum s).isProperMap_ofHom_subtypeVal
            K.unop)
          (K := TopologicalSpace.Compacts.properPreimage
            (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal
            K.unop)
          fun x hx ↦ by simpa using hx) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
