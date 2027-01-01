/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Equivariant
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.BoundaryMapNaturality

/-!
# The closed strata of a relabelled cell-like stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`,
`f : A' ↪ A` an embedding whose footprints cover `X`, and `σ.relabel f hf` the relabelled
stratification of `𝒜.relabel f hf` (`CellLike/Relabel/Basic.lean`). For a finite `I ⊆ A'`, its
regular locus at `I` is `X_(f I)^reg` (`TauCeti.ImplicitAtlasWithBoundary.regLocus_relabel`) and
its strata map is that of `σ` at `f I`, so its closed strata `Y_I^s` are those of `σ` at `f I`.
This file states this, and compares their orientation sheaves, equivariantly:

* `relabelRegStratumIicHomeomorph f hf I s`: the closed stratum of `s` of `σ.relabel f hf` at `I`
  is homeomorphic to the closed stratum `Y_(f I)^s` of `σ`, by the restriction of
  `Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)`, the identity on the points of `X_(f I)`;
  `relabelRegStratumIioHomeomorph f hf I s` does the same for the boundaries `∂Y^s`. Both commute
  with the inclusions `Y^s ⊆ Y^t` for `s ≤ t` and `∂Y^s ⊆ Y^s`
  (`inclusion_relabelRegStratumIicHomeomorph_inclusion`,
  `ofHom_inclusion_comp_relabelRegStratumIicHomeomorph`,
  `inclusion_relabelRegStratumIioHomeomorph`). The first is
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSubtypeRelabelHomeomorph` for the closed strata
  (`relabelRegStratumIicHomeomorph_def`), and the second for their boundaries
  (`relabelRegStratumIioHomeomorph_def`).
* `relabelRegStratumIicHomeomorph_restrictAction`: it intertwines the action of
  `g ∈ ∏_(α ∈ I) Γ_(f α)` with that of `MulEquiv.piFinsetMap Γ f I g`.
* `relabelRegStratumIicOrientationSheafIso k f hf I s`: the pullback along it of the orientation
  sheaf of the manifold with boundary `Y_(f I)^s` (`isManifoldBoundaryPair_regStratumIic`) is the
  orientation sheaf of the closed stratum of the relabelling. The two have the dimensions
  `dim s + ∑ α ∈ I, dim E_(f α)` and `dim s + ∑ α ∈ f I, dim E_α`, equal only up to
  `Finset.sum_map`, so this is the transport
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`,
  which takes the equality of the dimensions as a hypothesis.
* `isHom_relabelRegStratumIicOrientationSheafIso_hom`: it is equivariant for the structures
  `TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure` of the two closed strata,
  from the pullback of that of `Y_(f I)^s`, restricted along `MulEquiv.piFinsetMap Γ f I`, to that
  of the closed stratum of the relabelling. This is
  `isHom_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`, in the namespace
  `TauCeti.IsManifoldBoundaryPair`, for the two closed strata.
* `pullback_map_regStratumBoundaryMap_comp_relabelRegStratumIicOrientationSheafIso_hom`: the
  boundary maps `regStratumBoundaryMap` of the closed strata of `σ.relabel f hf` at `I` and of `σ`
  at `f I` agree under `relabelRegStratumIicOrientationSheafIso`, up to the identification of the
  inverse images along the square `ofHom_inclusion_comp_relabelRegStratumIicHomeomorph`. It is
  `pushforward_map_regStratumBoundaryMap_of_homeomorph` (`CellLike/BoundaryMapNaturality.lean`)
  for these homeomorphisms, whose dimensions agree by `Finset.sum_map`, turned into this inverse
  image form by adjunction (`relabelRegStratumIicOrientationSheafIso_hom_eq_homEquiv_symm`,
  `TopCat.Sheaf.homEquiv_symm_pullback_map_comp_pullbackPushforwardBaseChange_app`).

The statements follow those of `CellLike/Restrict/Basic.lean` for the restricted stratification
(`restrictRegStratumIicHomeomorph`, `isHom_restrictRegStratumIicOrientationSheafIso_hom`), with a
pullback in place of a pushforward, as in `RegZeroSetRelabel/Orientation.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory Set SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

section Homeomorph

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) (I : Finset A') (s : S)

/-- The identity `X_I^reg → X_(f I)^reg` of the regular loci sends a point into the closed
stratum `Y_(f I)^s` of `σ` exactly when it lies in the closed stratum of `s` of the relabelled
stratification at `I`. -/
theorem setCongr_regLocus_relabel_mem_regStratumIic_iff (y : (𝒜.relabel f hf).regLocus I) :
    Homeomorph.setCongr (𝒜.regLocus_relabel f hf I) y ∈ σ.regStratumIic (I.map f) s ↔
      y ∈ (σ.relabel f hf).regStratumIic I s := by
  rw [mem_regStratumIic_iff, mem_regStratumIic_iff, stratum_relabel, Homeomorph.setCongr_apply]

/-- **The closed strata of the relabelled stratification.** The closed stratum of `s` of the
regular locus at `I` of `σ.relabel f hf` is homeomorphic to the closed stratum `Y_(f I)^s` of
`σ`: both consist of the points of `𝒜.regLocus (I.map f)` whose stratum for `σ` at `f I` is at
most `s`, and the homeomorphism, the restriction of `Homeomorph.setCongr` of `regLocus_relabel`,
is the identity on them. -/
def relabelRegStratumIicHomeomorph :
    (σ.relabel f hf).regStratumIic I s ≃ₜ σ.regStratumIic (I.map f) s :=
  𝒜.regLocusSubtypeRelabelHomeomorph f hf I
    (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf I s)

/-- `relabelRegStratumIicHomeomorph` is `regLocusSubtypeRelabelHomeomorph` for the closed strata
of `s` of `σ.relabel f hf` at `I` and of `σ` at `f I`. -/
theorem relabelRegStratumIicHomeomorph_def :
    σ.relabelRegStratumIicHomeomorph f hf I s =
      𝒜.regLocusSubtypeRelabelHomeomorph f hf I
        (σ.setCongr_regLocus_relabel_mem_regStratumIic_iff f hf I s) :=
  (rfl)

/-- The homeomorphism `relabelRegStratumIicHomeomorph` is the identity on the points of
`X_(f I)`. -/
@[simp]
theorem coe_coe_relabelRegStratumIicHomeomorph_apply (y : (σ.relabel f hf).regStratumIic I s) :
    ((σ.relabelRegStratumIicHomeomorph f hf I s y : 𝒜.regLocus (I.map f)) : T (I.map f)) =
      ((y : (𝒜.relabel f hf).regLocus I) : T (I.map f)) := by
  rw [relabelRegStratumIicHomeomorph_def, coe_coe_regLocusSubtypeRelabelHomeomorph_apply]

/-- The inverse of `relabelRegStratumIicHomeomorph` is the identity on the points of
`X_(f I)`. -/
@[simp]
theorem coe_coe_relabelRegStratumIicHomeomorph_symm_apply (z : σ.regStratumIic (I.map f) s) :
    (((σ.relabelRegStratumIicHomeomorph f hf I s).symm z : (𝒜.relabel f hf).regLocus I) :
        T (I.map f)) =
      ((z : 𝒜.regLocus (I.map f)) : T (I.map f)) := by
  rw [relabelRegStratumIicHomeomorph_def, coe_coe_regLocusSubtypeRelabelHomeomorph_symm_apply]

/-- The identity `X_I^reg → X_(f I)^reg` of the regular loci sends a point into the boundary
`∂Y_(f I)^s` of the closed stratum of `σ` exactly when it lies in the boundary of the closed
stratum of `s` of the relabelled stratification at `I`. -/
theorem setCongr_regLocus_relabel_mem_regStratumIio_iff (y : (𝒜.relabel f hf).regLocus I) :
    Homeomorph.setCongr (𝒜.regLocus_relabel f hf I) y ∈ σ.regStratumIio (I.map f) s ↔
      y ∈ (σ.relabel f hf).regStratumIio I s := by
  rw [mem_regStratumIio_iff, mem_regStratumIio_iff, stratum_relabel, Homeomorph.setCongr_apply]

/-- **The boundaries of the closed strata of the relabelled stratification.** The boundary of the
closed stratum of `s` of the regular locus at `I` of `σ.relabel f hf` is homeomorphic to the
boundary `∂Y_(f I)^s` of the closed stratum of `σ`, by the identity on the points of
`X_(f I)`. -/
def relabelRegStratumIioHomeomorph :
    (σ.relabel f hf).regStratumIio I s ≃ₜ σ.regStratumIio (I.map f) s :=
  𝒜.regLocusSubtypeRelabelHomeomorph f hf I
    (σ.setCongr_regLocus_relabel_mem_regStratumIio_iff f hf I s)

/-- `relabelRegStratumIioHomeomorph` is `regLocusSubtypeRelabelHomeomorph` for the boundaries of
the closed strata of `s` of `σ.relabel f hf` at `I` and of `σ` at `f I`. -/
theorem relabelRegStratumIioHomeomorph_def :
    σ.relabelRegStratumIioHomeomorph f hf I s =
      𝒜.regLocusSubtypeRelabelHomeomorph f hf I
        (σ.setCongr_regLocus_relabel_mem_regStratumIio_iff f hf I s) :=
  (rfl)

/-- The homeomorphism `relabelRegStratumIioHomeomorph` is the identity on the points of
`X_(f I)`. -/
@[simp]
theorem coe_coe_relabelRegStratumIioHomeomorph_apply (y : (σ.relabel f hf).regStratumIio I s) :
    ((σ.relabelRegStratumIioHomeomorph f hf I s y : 𝒜.regLocus (I.map f)) : T (I.map f)) =
      ((y : (𝒜.relabel f hf).regLocus I) : T (I.map f)) := by
  rw [relabelRegStratumIioHomeomorph_def, coe_coe_regLocusSubtypeRelabelHomeomorph_apply]

/-- The inverse of `relabelRegStratumIioHomeomorph` is the identity on the points of
`X_(f I)`. -/
@[simp]
theorem coe_coe_relabelRegStratumIioHomeomorph_symm_apply (z : σ.regStratumIio (I.map f) s) :
    (((σ.relabelRegStratumIioHomeomorph f hf I s).symm z : (𝒜.relabel f hf).regLocus I) :
        T (I.map f)) =
      ((z : 𝒜.regLocus (I.map f)) : T (I.map f)) := by
  rw [relabelRegStratumIioHomeomorph_def, coe_coe_regLocusSubtypeRelabelHomeomorph_symm_apply]

/-- `relabelRegStratumIioHomeomorph` and `relabelRegStratumIicHomeomorph` commute with the
inclusions `∂Y^s ⊆ Y^s` of the boundaries of the closed strata of `s`, for the relabelled
stratification and for `σ`. -/
theorem inclusion_relabelRegStratumIioHomeomorph (z : (σ.relabel f hf).regStratumIio I s) :
    inclusion regStratumIio_subset_regStratumIic (σ.relabelRegStratumIioHomeomorph f hf I s z) =
      σ.relabelRegStratumIicHomeomorph f hf I s (inclusion regStratumIio_subset_regStratumIic z) :=
  Subtype.ext <| Subtype.ext <| by
    simp only [coe_coe_relabelRegStratumIicHomeomorph_apply,
      coe_coe_relabelRegStratumIioHomeomorph_apply]

/-- `relabelRegStratumIicHomeomorph` commutes with the inclusions of closed strata: for `s ≤ t`,
with the inclusions of the closed strata of `s` in those of `t`, for the relabelled
stratification and for `σ`. -/
theorem inclusion_relabelRegStratumIicHomeomorph_inclusion {s t : S} (hst : s ≤ t)
    (y : (σ.relabel f hf).regStratumIic I s) :
    inclusion (regStratumIic_subset_regStratumIic hst)
        (σ.relabelRegStratumIicHomeomorph f hf I s y) =
      σ.relabelRegStratumIicHomeomorph f hf I t
        (inclusion (regStratumIic_subset_regStratumIic hst) y) :=
  Subtype.ext <| Subtype.ext <| by
    simp only [coe_coe_relabelRegStratumIicHomeomorph_apply]

/-- `relabelRegStratumIicHomeomorph` commutes with the inclusions of closed strata, as a
commutative square in `TopCat`: for `s ≤ t`, the inclusion of the closed strata of the relabelled
stratification followed by `relabelRegStratumIicHomeomorph f hf I t` is
`relabelRegStratumIicHomeomorph f hf I s` followed by the inclusion `Y_(f I)^s ⊆ Y_(f I)^t`. -/
theorem ofHom_inclusion_comp_relabelRegStratumIicHomeomorph {s t : S} (hst : s ≤ t) :
    TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hst)) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.relabelRegStratumIicHomeomorph f hf I t)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.relabelRegStratumIicHomeomorph f hf I s)).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hst)) := by
  ext y : 1
  exact (σ.inclusion_relabelRegStratumIicHomeomorph_inclusion f hf I hst y).symm

/-- The square of the inclusions of the closed strata in the regular loci, the identity
`X_I^reg → X_(f I)^reg` and `relabelRegStratumIicHomeomorph` commutes, with the homeomorphism as
an isomorphism of `TopCat` (`TopCat.isoOfHomeo`). -/
theorem ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel :
    TopCat.ofHom (ContinuousMap.subtypeVal ((σ.relabel f hf).regStratumIic I s)) ≫
        TopCat.ofHom (Homeomorph.setCongr (𝒜.regLocus_relabel f hf I)).toContinuousMap =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.relabelRegStratumIicHomeomorph f hf I s)).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic (I.map f) s)) := by
  rw [TopCat.isoOfHomeo_hom, relabelRegStratumIicHomeomorph_def]
  exact 𝒜.ofHom_subtypeVal_comp_setCongr_regLocus_relabel_of_iff f hf I _

/-- **`relabelRegStratumIicHomeomorph` is equivariant.** It intertwines the action of
`g ∈ ∏_(α ∈ I) Γ_(f α)` on the closed stratum of the relabelled stratification, restricted from
the regular locus of `𝒜.relabel f hf` at `I`, with the action of `MulEquiv.piFinsetMap Γ f I g`
on `Y_(f I)^s`, restricted from `X_(f I)^reg`. -/
theorem relabelRegStratumIicHomeomorph_restrictAction (g : (α : I) → Γ (f α))
    (y : (σ.relabel f hf).regStratumIic I s) :
    σ.relabelRegStratumIicHomeomorph f hf I s
        (TopCat.restrictAction (Y := TopCat.of ((𝒜.relabel f hf).regLocus I))
          ((𝒜.relabel f hf).regLocusAct I) ((σ.relabel f hf).regStratumIic I s)
          ((σ.relabel f hf).mapsTo_regLocusAct_regStratumIic I s) g y) =
      TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus (I.map f))) (𝒜.regLocusAct (I.map f))
        (σ.regStratumIic (I.map f) s) (σ.mapsTo_regLocusAct_regStratumIic (I.map f) s)
        (MulEquiv.piFinsetMap Γ f I g) (σ.relabelRegStratumIicHomeomorph f hf I s y) :=
  TopCat.restrictAction_comp_apply_of_comm (π := (MulEquiv.piFinsetMap Γ f I).toMonoidHom)
    (𝒜.setCongr_regLocus_relabel_regLocusAct f hf I) _ _
    (σ.ofHom_subtypeVal_regStratumIic_comp_setCongr_regLocus_relabel f hf I s) g y

end Homeomorph

section OrientationSheaf

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [Ring k] {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) (I : Finset A') (s : S)

/-- **The orientation sheaves of the closed strata of the relabelled stratification.** The
pullback, along `relabelRegStratumIicHomeomorph f hf I s`, of the orientation sheaf of the
manifold with boundary `Y_(f I)^s` of `σ` is isomorphic to the orientation sheaf of the closed
stratum of `s` of `σ.relabel f hf` at `I`, both for the charts of
`isManifoldBoundaryPair_regStratumIic`. It is the transport
`TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
between these manifolds with boundary, whose dimensions agree by `Finset.sum_map`. -/
def relabelRegStratumIicOrientationSheafIso :
    (TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.relabelRegStratumIicHomeomorph f hf I s)).hom).obj
        ((σ.isManifoldBoundaryPair_regStratumIic (I.map f) s).orientationSheaf k) ≅
      ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  (σ.isManifoldBoundaryPair_regStratumIic (I.map f)
    s).orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
    ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s) (by rw [Finset.sum_map])
    (σ.relabelRegStratumIicHomeomorph f hf I s)

theorem relabelRegStratumIicOrientationSheafIso_def :
    σ.relabelRegStratumIicOrientationSheafIso k f hf I s =
      (σ.isManifoldBoundaryPair_regStratumIic (I.map f)
        s).orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
        ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s) (by rw [Finset.sum_map])
        (σ.relabelRegStratumIicHomeomorph f hf I s) :=
  (rfl)

end OrientationSheaf

section Equivariant

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [Ring k] {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) (I : Finset A') (s : S)

/-- **`relabelRegStratumIicOrientationSheafIso` is equivariant.** The comparison
`relabelRegStratumIicOrientationSheafIso k f hf I s` is a morphism of equivariant sheaves for the
structures `TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure` of the two closed
strata: from the pullback along `relabelRegStratumIicHomeomorph f hf I s` of that of `Y_(f I)^s`,
for the action restricted from `X_(f I)^reg` and then along `MulEquiv.piFinsetMap Γ f I`, to that
of the closed stratum of the relabelled stratification, for the action of `∏_(α ∈ I) Γ_(f α)`
restricted from the regular locus of `𝒜.relabel f hf` at `I`. -/
theorem isHom_relabelRegStratumIicOrientationSheafIso_hom :
    EquivariantStructure.IsHom
      ((((σ.isManifoldBoundaryPair_regStratumIic (I.map f) s).orientationSheafEquivariantStructure k
        (TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus (I.map f))) (𝒜.regLocusAct (I.map f))
          (σ.regStratumIic (I.map f) s) (σ.mapsTo_regLocusAct_regStratumIic (I.map f) s))).comap
          (MulEquiv.piFinsetMap Γ f I).toMonoidHom).pullback
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.relabelRegStratumIicHomeomorph f hf I s)).hom
        (σ.relabelRegStratumIicHomeomorph_restrictAction f hf I s))
      (((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I
          s).orientationSheafEquivariantStructure k
        (TopCat.restrictAction (Y := TopCat.of ((𝒜.relabel f hf).regLocus I))
          ((𝒜.relabel f hf).regLocusAct I) ((σ.relabel f hf).regStratumIic I s)
          ((σ.relabel f hf).mapsTo_regLocusAct_regStratumIic I s)))
      (σ.relabelRegStratumIicOrientationSheafIso k f hf I s).hom := by
  rw [relabelRegStratumIicOrientationSheafIso_def]
  exact (σ.isManifoldBoundaryPair_regStratumIic (I.map f)
    s).isHom_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom k
    ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s) (by rw [Finset.sum_map]) _ _ _ _
    (σ.relabelRegStratumIicHomeomorph_restrictAction f hf I s)

end Equivariant

section BoundaryMap

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [Ring k] {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) (I : Finset A')

open _root_.TopCat

open IsManifoldBoundaryPair in
/-- `relabelRegStratumIicOrientationSheafIso k f hf I s` is the adjoint transpose, under
`φ^* ⊣ φ_*` for `φ = relabelRegStratumIicHomeomorph f hf I s`, of the inverse of the transport
`orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair` along `φ` of the
orientation sheaf of the closed stratum of `s` of `σ.relabel f hf` at `I`. -/
theorem relabelRegStratumIicOrientationSheafIso_hom_eq_homEquiv_symm (s : S) :
    (σ.relabelRegStratumIicOrientationSheafIso k f hf I s).hom =
      ((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _)
            (σ.relabelRegStratumIicHomeomorph f hf I s)).hom).homEquiv _ _).symm
        ((σ.isManifoldBoundaryPair_regStratumIic (I.map f)
          s).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
          ((σ.relabel f hf).isManifoldBoundaryPair_regStratumIic I s) (by rw [Finset.sum_map])
          (σ.relabelRegStratumIicHomeomorph f hf I s)).inv := by
  rw [relabelRegStratumIicOrientationSheafIso_def,
    ← homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom,
    Equiv.symm_apply_apply]

/-- **The boundary maps of the relabelled stratification.** For `s < t` with
`dim t = dim s + 1`, write `φ_s`, `φ_t` for the homeomorphisms `relabelRegStratumIicHomeomorph`
of the closed strata of `s` and `t` of `σ.relabel f hf` at `I` with those of `σ` at `f I`,
`i'`, `i` for the inclusions of the closed strata of `s` in those of `t`, for the relabelled
stratification and for `σ`, and `C_s`, `C_t` for the comparisons
`relabelRegStratumIicOrientationSheafIso k f hf I s` and `… t` of the orientation sheaves.

Then the inverse image along `φ_s` of the boundary map `σ.regStratumBoundaryMap (I.map f) k`,
followed by `C_s`, is the identification `φ_s^* i^* ≅ i'^* φ_t^*` of the square
`ofHom_inclusion_comp_relabelRegStratumIicHomeomorph`, followed by `i'^*` of `C_t` and by the
boundary map `(σ.relabel f hf).regStratumBoundaryMap I k`. -/
theorem pullback_map_regStratumBoundaryMap_comp_relabelRegStratumIicOrientationSheafIso_hom
    {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.relabelRegStratumIicHomeomorph f hf I s)).hom).map
        (σ.regStratumBoundaryMap (I.map f) k hst hdim) ≫
      (σ.relabelRegStratumIicOrientationSheafIso k f hf I s).hom =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_inclusion_comp_relabelRegStratumIicHomeomorph f hf I hst.le).symm).hom.app
        ((σ.isManifoldBoundaryPair_regStratumIic (I.map f) t).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hst.le)))).map
        (σ.relabelRegStratumIicOrientationSheafIso k f hf I t).hom ≫
      (σ.relabel f hf).regStratumBoundaryMap I k hst hdim := by
  have key := pushforward_map_regStratumBoundaryMap_of_homeomorph (σ.relabel f hf) σ I (I.map f)
    k hst hst hdim hdim (by rw [Finset.sum_map]) _ _
    (σ.relabelRegStratumIioHomeomorph f hf I t)
    (σ.ofHom_inclusion_comp_relabelRegStratumIicHomeomorph f hf I hst.le)
    fun z ↦ congrArg Subtype.val (σ.inclusion_relabelRegStratumIioHomeomorph f hf I t z)
  -- solve the pushforward form for `σ.regStratumBoundaryMap (I.map f) k` followed by the inverse
  -- of the pushforward transport at `s`
  rw [← Iso.eq_comp_inv, Category.assoc, Category.assoc, eq_comm, ← Iso.app_inv, Iso.inv_comp_eq,
    ← Functor.mapIso_hom, ← Iso.eq_inv_comp, Functor.mapIso_inv, Iso.app_hom] at key
  -- both comparisons are adjoint transposes of pushforward transports; transpose the claim under
  -- `φ_s^* ⊣ (φ_s)_*` and move the base change morphism to the inverse image side
  rw [relabelRegStratumIicOrientationSheafIso_hom_eq_homEquiv_symm,
    relabelRegStratumIicOrientationSheafIso_hom_eq_homEquiv_symm,
    ← Adjunction.homEquiv_naturality_left_symm, key,
    Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm,
    Sheaf.homEquiv_symm_pullback_map_comp_pullbackPushforwardBaseChange_app, Category.assoc]

end BoundaryMap

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
