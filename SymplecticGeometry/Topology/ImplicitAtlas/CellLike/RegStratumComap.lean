/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Comap
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Equivariant
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.BoundaryMapNaturality

/-!
# The closed strata of a cell-like stratification with its poset changed

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a poset `S`, let
`e : S' ≃o S` be an order isomorphism, and let `σ.comap e hdim hbdS` be the stratification of the
same atlas by `S'`, with strata `e⁻¹ ∘ σ_I` (`CellLike/Comap.lean`). Its closed stratum of `s'` in
the regular locus `X_I^reg` consists of the points whose stratum for `σ` is at most `e s'`, so it
is the closed stratum `Y_I^(e s')` of `σ`; but only as an equality of subsets of `X_I^reg`, not by
definition, and its dimension `dim' s' + ∑ α ∈ I, dim E_α` is that of `Y_I^(e s')` only by `hdim`.
This file states this, and compares the orientation sheaves, equivariantly:

* `regStratumIic_comap`, `regStratumIio_comap`: the closed strata of `σ.comap e hdim hbdS` and
  their boundaries are those of `σ` at `e s'`.
* `comapRegStratumIicHomeomorph e hdim hbdS I s'`: the homeomorphism of the closed strata given by
  this equality (`Homeomorph.setCongr`), the identity on the points of `X_I^reg`;
  `comapRegStratumIioHomeomorph e hdim hbdS I s'` does the same for their boundaries. Both commute
  with the inclusions `Y^s ⊆ Y^t` and `∂Y^s ⊆ Y^s`
  (`inclusion_comapRegStratumIicHomeomorph_inclusion`,
  `ofHom_inclusion_comp_comapRegStratumIicHomeomorph`, `inclusion_comapRegStratumIioHomeomorph`).
* `comapRegStratumIicHomeomorph_restrictAction`: it intertwines the actions of `∏_(α ∈ I) Γ_α`
  restricted from `X_I^reg` (`TopCat.setCongr_restrictAction`).
* `comapRegStratumIicOrientationSheafIso k e hdim hbdS I s'`: the pullback along it of the
  orientation sheaf of the manifold with boundary `Y_I^(e s')` is the orientation sheaf of the
  closed stratum of `s'` of `σ.comap e hdim hbdS`. This is the transport
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`,
  with the equality of the dimensions given by `hdim`.
* `isHom_comapRegStratumIicOrientationSheafIso_hom`: it is equivariant for the structures
  `TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure` of the two closed strata.
* `pullback_map_regStratumBoundaryMap_comp_comapRegStratumIicOrientationSheafIso_hom`: the
  boundary maps `regStratumBoundaryMap` of the closed strata of `σ.comap e hdim hbdS` at `s' < t'`
  and of `σ` at `e s' < e t'` agree under `comapRegStratumIicOrientationSheafIso`, up to the
  identification of the inverse images along the square
  `ofHom_inclusion_comp_comapRegStratumIicHomeomorph`. It is
  `pushforward_map_regStratumBoundaryMap_of_homeomorph` (`CellLike/BoundaryMapNaturality.lean`)
  for these homeomorphisms, turned into this inverse image form by adjunction.

The statements and proofs follow those of `CellLike/RegStratumRelabel.lean` for the relabelled
stratification (`relabelRegStratumIicHomeomorph`, `relabelRegStratumIicOrientationSheafIso`,
`pullback_map_regStratumBoundaryMap_comp_relabelRegStratumIicOrientationSheafIso_hom`), with the
order isomorphism `e` in place of the relabelling of the atlas.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory Set SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {S S' : Type*} [Preorder S] [Preorder S'] {dim : S → ℤ} {dim' : S' → ℤ}
  {bdS : LowerSet S} {bdS' : LowerSet S'} (σ : 𝒜.CellLikeStratification S dim bdS)
  (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')
  (I : Finset A)

section Homeomorph

/-- The closed stratum of `s'` of the change of poset `σ.comap e hdim hbdS` at `I` is the closed
stratum `Y_I^(e s')` of `σ`. -/
theorem regStratumIic_comap (s' : S') :
    (σ.comap e hdim hbdS).regStratumIic I s' = σ.regStratumIic I (e s') := by
  ext x
  rw [mem_regStratumIic_iff, mem_regStratumIic_iff, stratum_comap, OrderIso.symm_apply_le]

/-- The boundary of the closed stratum of `s'` of the change of poset `σ.comap e hdim hbdS` at `I`
is the boundary `∂Y_I^(e s')` of the closed stratum of `σ`. -/
theorem regStratumIio_comap (s' : S') :
    (σ.comap e hdim hbdS).regStratumIio I s' = σ.regStratumIio I (e s') := by
  ext x
  rw [mem_regStratumIio_iff, mem_regStratumIio_iff, stratum_comap, OrderIso.symm_apply_lt]

/-- **The closed strata of the change of poset.** The closed stratum of `s'` of the regular locus
at `I` of `σ.comap e hdim hbdS` is homeomorphic to the closed stratum `Y_I^(e s')` of `σ`, by the
identity of `𝒜.regLocus I` (`Homeomorph.setCongr` of `regStratumIic_comap`). -/
def comapRegStratumIicHomeomorph (s' : S') :
    (σ.comap e hdim hbdS).regStratumIic I s' ≃ₜ σ.regStratumIic I (e s') :=
  Homeomorph.setCongr (σ.regStratumIic_comap e hdim hbdS I s')

/-- `comapRegStratumIicHomeomorph` is `Homeomorph.setCongr` of `regStratumIic_comap`. -/
theorem comapRegStratumIicHomeomorph_def (s' : S') :
    σ.comapRegStratumIicHomeomorph e hdim hbdS I s' =
      Homeomorph.setCongr (σ.regStratumIic_comap e hdim hbdS I s') :=
  (rfl)

/-- The homeomorphism `comapRegStratumIicHomeomorph` is the identity on the points of
`X_I^reg`. -/
@[simp]
theorem coe_comapRegStratumIicHomeomorph_apply (s' : S')
    (y : (σ.comap e hdim hbdS).regStratumIic I s') :
    (σ.comapRegStratumIicHomeomorph e hdim hbdS I s' y : 𝒜.regLocus I) = y :=
  (rfl)

/-- The inverse of `comapRegStratumIicHomeomorph` is the identity on the points of `X_I^reg`. -/
@[simp]
theorem coe_comapRegStratumIicHomeomorph_symm_apply (s' : S')
    (z : σ.regStratumIic I (e s')) :
    ((σ.comapRegStratumIicHomeomorph e hdim hbdS I s').symm z : 𝒜.regLocus I) = z :=
  (rfl)

/-- **The boundaries of the closed strata of the change of poset.** The boundary of the closed
stratum of `s'` of the regular locus at `I` of `σ.comap e hdim hbdS` is homeomorphic to the
boundary `∂Y_I^(e s')` of the closed stratum of `σ`, by the identity of `𝒜.regLocus I`. -/
def comapRegStratumIioHomeomorph (s' : S') :
    (σ.comap e hdim hbdS).regStratumIio I s' ≃ₜ σ.regStratumIio I (e s') :=
  Homeomorph.setCongr (σ.regStratumIio_comap e hdim hbdS I s')

/-- `comapRegStratumIioHomeomorph` is `Homeomorph.setCongr` of `regStratumIio_comap`. -/
theorem comapRegStratumIioHomeomorph_def (s' : S') :
    σ.comapRegStratumIioHomeomorph e hdim hbdS I s' =
      Homeomorph.setCongr (σ.regStratumIio_comap e hdim hbdS I s') :=
  (rfl)

/-- The homeomorphism `comapRegStratumIioHomeomorph` is the identity on the points of
`X_I^reg`. -/
@[simp]
theorem coe_comapRegStratumIioHomeomorph_apply (s' : S')
    (y : (σ.comap e hdim hbdS).regStratumIio I s') :
    (σ.comapRegStratumIioHomeomorph e hdim hbdS I s' y : 𝒜.regLocus I) = y :=
  (rfl)

/-- The inverse of `comapRegStratumIioHomeomorph` is the identity on the points of `X_I^reg`. -/
@[simp]
theorem coe_comapRegStratumIioHomeomorph_symm_apply (s' : S')
    (z : σ.regStratumIio I (e s')) :
    ((σ.comapRegStratumIioHomeomorph e hdim hbdS I s').symm z : 𝒜.regLocus I) = z :=
  (rfl)

/-- `comapRegStratumIioHomeomorph` and `comapRegStratumIicHomeomorph` commute with the inclusions
`∂Y^s ⊆ Y^s` of the boundaries of the closed strata, for the change of poset at `s'` and for `σ`
at `e s'`. -/
theorem inclusion_comapRegStratumIioHomeomorph (s' : S')
    (z : (σ.comap e hdim hbdS).regStratumIio I s') :
    inclusion regStratumIio_subset_regStratumIic
        (σ.comapRegStratumIioHomeomorph e hdim hbdS I s' z) =
      σ.comapRegStratumIicHomeomorph e hdim hbdS I s'
        (inclusion regStratumIio_subset_regStratumIic z) :=
  Subtype.ext <| by
    simp only [coe_comapRegStratumIicHomeomorph_apply,
      coe_comapRegStratumIioHomeomorph_apply]

/-- `comapRegStratumIicHomeomorph` commutes with the inclusions of closed strata: for `s' ≤ t'`,
with the inclusions of the closed strata of `s'` in those of `t'` for the change of poset, and of
`e s'` in those of `e t'` for `σ`. -/
theorem inclusion_comapRegStratumIicHomeomorph_inclusion {s' t' : S'} (hst : s' ≤ t')
    (y : (σ.comap e hdim hbdS).regStratumIic I s') :
    inclusion (regStratumIic_subset_regStratumIic (e.monotone hst))
        (σ.comapRegStratumIicHomeomorph e hdim hbdS I s' y) =
      σ.comapRegStratumIicHomeomorph e hdim hbdS I t'
        (inclusion (regStratumIic_subset_regStratumIic hst) y) :=
  Subtype.ext <| by
    simp only [coe_comapRegStratumIicHomeomorph_apply]

/-- `comapRegStratumIicHomeomorph` commutes with the inclusions of closed strata, as a commutative
square in `TopCat`: for `s' ≤ t'`, the inclusion of the closed strata of the change of poset
followed by `comapRegStratumIicHomeomorph e hdim hbdS I t'` is
`comapRegStratumIicHomeomorph e hdim hbdS I s'` followed by the inclusion
`Y_I^(e s') ⊆ Y_I^(e t')`. -/
theorem ofHom_inclusion_comp_comapRegStratumIicHomeomorph {s' t' : S'} (hst : s' ≤ t') :
    TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hst)) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.comapRegStratumIicHomeomorph e hdim hbdS I t')).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion
          (regStratumIic_subset_regStratumIic (e.monotone hst))) := by
  ext y : 1
  exact (σ.inclusion_comapRegStratumIicHomeomorph_inclusion e hdim hbdS I hst y).symm

/-- **`comapRegStratumIicHomeomorph` is equivariant.** It intertwines the actions of
`∏_(α ∈ I) Γ_α` on the closed strata of `s'` of the change of poset and of `e s'` of `σ`, both
restricted from the regular locus `X_I^reg`. -/
theorem comapRegStratumIicHomeomorph_restrictAction (s' : S') (g : (α : I) → Γ α)
    (y : (σ.comap e hdim hbdS).regStratumIic I s') :
    σ.comapRegStratumIicHomeomorph e hdim hbdS I s'
        (TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
          ((σ.comap e hdim hbdS).regStratumIic I s')
          ((σ.comap e hdim hbdS).mapsTo_regLocusAct_regStratumIic I s') g y) =
      TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
        (σ.regStratumIic I (e s')) (σ.mapsTo_regLocusAct_regStratumIic I (e s')) g
        (σ.comapRegStratumIicHomeomorph e hdim hbdS I s' y) := by
  rw [comapRegStratumIicHomeomorph_def]
  exact TopCat.setCongr_restrictAction (Y := TopCat.of (𝒜.regLocus I))
    (σ.regStratumIic_comap e hdim hbdS I s') _ _ g y

end Homeomorph

section OrientationSheaf

variable (k : Type u) [Ring k]

/-- **The orientation sheaves of the closed strata of the change of poset.** The pullback, along
`comapRegStratumIicHomeomorph e hdim hbdS I s'`, of the orientation sheaf of the manifold with
boundary `Y_I^(e s')` of `σ` is isomorphic to the orientation sheaf of the closed stratum of `s'`
of `σ.comap e hdim hbdS` at `I`, both for the charts of `isManifoldBoundaryPair_regStratumIic`. It
is the transport
`TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
between these manifolds with boundary, whose dimensions agree by `hdim`. -/
def comapRegStratumIicOrientationSheafIso (s' : S') :
    (TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I (e s')).orientationSheaf k) ≅
      ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s').orientationSheaf k :=
  (σ.isManifoldBoundaryPair_regStratumIic I
    (e s')).orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
    ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s')
    (by rw [hdim]) (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')

theorem comapRegStratumIicOrientationSheafIso_def (s' : S') :
    σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s' =
      (σ.isManifoldBoundaryPair_regStratumIic I
        (e s')).orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
        ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s')
        (by rw [hdim]) (σ.comapRegStratumIicHomeomorph e hdim hbdS I s') :=
  (rfl)

/-- **`comapRegStratumIicOrientationSheafIso` is equivariant.** The comparison
`comapRegStratumIicOrientationSheafIso e hdim hbdS I k s'` is a morphism of equivariant sheaves
for the structures `TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure` of the two
closed strata: from the pullback along `comapRegStratumIicHomeomorph e hdim hbdS I s'` of that of
`Y_I^(e s')`, to that of the closed stratum of `s'` of the change of poset, both for the actions of
`∏_(α ∈ I) Γ_α` restricted from `X_I^reg`. -/
theorem isHom_comapRegStratumIicOrientationSheafIso_hom (s' : S') :
    EquivariantStructure.IsHom
      (((σ.isManifoldBoundaryPair_regStratumIic I (e s')).orientationSheafEquivariantStructure k
        (TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
          (σ.regStratumIic I (e s')) (σ.mapsTo_regLocusAct_regStratumIic I (e s')))).pullback
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom
        (σ.comapRegStratumIicHomeomorph_restrictAction e hdim hbdS I s'))
      (((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I
          s').orientationSheafEquivariantStructure k
        (TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
          ((σ.comap e hdim hbdS).regStratumIic I s')
          ((σ.comap e hdim hbdS).mapsTo_regLocusAct_regStratumIic I s')))
      (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s').hom := by
  have h := (σ.isManifoldBoundaryPair_regStratumIic I
    (e s')).isHom_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom k
    ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s')
    (by rw [hdim]) _ _ (MonoidHom.id _) _
    (σ.comapRegStratumIicHomeomorph_restrictAction e hdim hbdS I s')
  rwa [EquivariantStructure.comap_id] at h

end OrientationSheaf

section BoundaryMap

variable (k : Type u) [Ring k]

open _root_.TopCat

open IsManifoldBoundaryPair in
/-- `comapRegStratumIicOrientationSheafIso e hdim hbdS I k s'` is the adjoint transpose, under
`φ^* ⊣ φ_*` for `φ = comapRegStratumIicHomeomorph e hdim hbdS I s'`, of the inverse of the
transport `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair` along `φ` of the
orientation sheaf of the closed stratum of `s'` of `σ.comap e hdim hbdS` at `I`. -/
theorem comapRegStratumIicOrientationSheafIso_hom_eq_homEquiv_symm (s' : S') :
    (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s').hom =
      ((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _)
            (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom).homEquiv _ _).symm
        ((σ.isManifoldBoundaryPair_regStratumIic I
          (e s')).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
          ((σ.comap e hdim hbdS).isManifoldBoundaryPair_regStratumIic I s')
          (by rw [hdim])
          (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).inv := by
  rw [comapRegStratumIicOrientationSheafIso_def,
    ← homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom,
    Equiv.symm_apply_apply]

/-- **The boundary maps of the change of poset.** For `s' < t'` with `dim' t' = dim' s' + 1`,
write `φ_s'`, `φ_t'` for the homeomorphisms `comapRegStratumIicHomeomorph` of the closed strata of
`s'` and `t'` of `σ.comap e hdim hbdS` at `I` with those of `e s'` and `e t'` of `σ`, `i'`, `i`
for the inclusions of the closed strata of `s'` in those of `t'` for the change of poset, and of
`e s'` in those of `e t'` for `σ`, and `C_s'`, `C_t'` for the comparisons
`comapRegStratumIicOrientationSheafIso e hdim hbdS I k s'` and `… t'` of the orientation sheaves.

Then the inverse image along `φ_s'` of the boundary map `σ.regStratumBoundaryMap I k` at
`e s' < e t'`, followed by `C_s'`, is the identification `φ_s'^* i^* ≅ i'^* φ_t'^*` of the square
`ofHom_inclusion_comp_comapRegStratumIicHomeomorph`, followed by `i'^*` of `C_t'` and by the
boundary map `(σ.comap e hdim hbdS).regStratumBoundaryMap I k` at `s' < t'`. -/
theorem pullback_map_regStratumBoundaryMap_comp_comapRegStratumIicOrientationSheafIso_hom
    {s' t' : S'} (hst : s' < t') (hst1 : dim' t' = dim' s' + 1) :
    (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.comapRegStratumIicHomeomorph e hdim hbdS I s')).hom).map
        (σ.regStratumBoundaryMap I k (e.strictMono hst)
          (by rw [hdim, hdim, hst1])) ≫
      (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k s').hom =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_inclusion_comp_comapRegStratumIicHomeomorph e hdim hbdS I hst.le).symm).hom.app
        ((σ.isManifoldBoundaryPair_regStratumIic I (e t')).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.inclusion (regStratumIic_subset_regStratumIic hst.le)))).map
        (σ.comapRegStratumIicOrientationSheafIso e hdim hbdS I k t').hom ≫
      (σ.comap e hdim hbdS).regStratumBoundaryMap I k hst hst1 := by
  have key := pushforward_map_regStratumBoundaryMap_of_homeomorph (σ.comap e hdim hbdS) σ I I
    k hst (e.strictMono hst) hst1 (by rw [hdim, hdim, hst1])
    (by rw [hdim]) _ _
    (σ.comapRegStratumIioHomeomorph e hdim hbdS I t')
    (σ.ofHom_inclusion_comp_comapRegStratumIicHomeomorph e hdim hbdS I hst.le)
    fun z ↦ congrArg Subtype.val (σ.inclusion_comapRegStratumIioHomeomorph e hdim hbdS I t' z)
  -- solve the pushforward form for the boundary map of `σ` followed by the inverse of the
  -- pushforward transport at `s'`
  rw [← Iso.eq_comp_inv, Category.assoc, Category.assoc, eq_comm, ← Iso.app_inv, Iso.inv_comp_eq,
    ← Functor.mapIso_hom, ← Iso.eq_inv_comp, Functor.mapIso_inv, Iso.app_hom] at key
  -- both comparisons are adjoint transposes of pushforward transports; transpose the claim under
  -- `φ_s'^* ⊣ (φ_s')_*` and move the base change morphism to the inverse image side
  rw [comapRegStratumIicOrientationSheafIso_hom_eq_homEquiv_symm,
    comapRegStratumIicOrientationSheafIso_hom_eq_homEquiv_symm,
    ← Adjunction.homEquiv_naturality_left_symm, key,
    Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm,
    Sheaf.homEquiv_symm_pullback_map_comp_pullbackPushforwardBaseChange_app, Category.assoc]

end BoundaryMap

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
