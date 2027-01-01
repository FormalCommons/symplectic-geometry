/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CastDim
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic
public import SymplecticGeometry.Topology.Stratification.CornerChart

/-!
# Change of the dimension of a cell-like stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon, Definition 6.1.6). For
an equality `h : d = d'`, the atlas `𝒜.castDim h` of virtual dimension `d'`
(`SymplecticGeometry.Topology.ImplicitAtlas.CastDim`) has the same thickenings and data as `𝒜`,
so the same strata maps `σ_I` form a cell-like stratification of it:
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.castDim`. The fields of a cell-like
stratification mention `d` only through the atlas, whose data `castDim` keeps by definition, so
each field of `σ` serves as it is.

The construction follows `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.transport`.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.castDim`: the cell-like
  stratification of `𝒜.castDim h` with the strata maps of `σ`.
* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.castDimIso`: the isomorphism
  `σ.castDim h ≅ σ` whose atlas isomorphism and order isomorphism are identities.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.castDim_rfl`,
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.castDim_castDim`: the change along
  `rfl` gives the same stratification, and two changes compose.
* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.isCornerChartedOn_regLocus_castDim_iff`:
  the regular loci of `𝒜.castDim h` have corner charts for the strata of `σ.castDim h`, in their
  dimensions, exactly when those of `𝒜` have them for the strata of `σ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 6.1.6.
-/

public section

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d d' d'' : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- The cell-like stratification of the atlas `𝒜.castDim h` of virtual dimension `d'`, for
`h : d = d'`, with the same strata maps `σ_I` as `σ`. -/
@[expose] def castDim (h : d = d') : (𝒜.castDim h).CellLikeStratification S dim bdS where
  stratum := σ.stratum
  isStratification_stratum := σ.isStratification_stratum
  stratum_act := σ.stratum_act
  boundary_eq_preimage := σ.boundary_eq_preimage
  stratum_footprintMap := σ.stratum_footprintMap
  isCellLikeOn_regLocus := σ.isCellLikeOn_regLocus
  exists_openPartialHomeomorph_stratum := σ.exists_openPartialHomeomorph_stratum

variable (h : d = d')

@[simp]
theorem stratum_castDim : (σ.castDim h).stratum = σ.stratum :=
  (rfl)

/-- The base stratification of `σ.castDim h` is that of `σ`. -/
@[simp]
theorem baseStratum_castDim : (σ.castDim h).baseStratum = σ.baseStratum := by
  ext y
  rw [baseStratum_apply, baseStratum_apply, stratum_castDim, toCore_castDim]

/-- The change of dimension along `rfl` gives the same stratification. -/
@[simp]
theorem castDim_rfl : σ.castDim rfl = σ :=
  (rfl)

/-- Changing the dimension along `h : d = d'` and then along `h' : d' = d''` is changing it along
`h.trans h'`. -/
@[simp]
theorem castDim_castDim (h' : d' = d'') : (σ.castDim h).castDim h' = σ.castDim (h.trans h') :=
  (rfl)

/-- The isomorphism `σ.castDim h ≅ σ` of cell-like stratified atlases given by the identity of the
underlying data: its atlas isomorphism is the identity of `𝒜.toCore` and its order isomorphism is
the identity of `S`. -/
def castDimIso : (σ.castDim h).Iso σ :=
  Iso.ofToIso (ImplicitAtlas.Core.Iso.refl 𝒜.toCore) fun I x => by
    rw [ImplicitAtlas.Core.Iso.refl_thickeningHomeomorph, Homeomorph.refl_apply, id_eq,
      stratum_castDim]

@[simp]
theorem castDimIso_toIso : (σ.castDimIso h).toIso = ImplicitAtlas.Core.Iso.refl 𝒜.toCore :=
  Iso.ofToIso_toIso ..

@[simp]
theorem castDimIso_orderIso : (σ.castDimIso h).orderIso = OrderIso.refl S :=
  Iso.ofToIso_orderIso ..

/-- Along `rfl`, the isomorphism `σ.castDim rfl ≅ σ` is the identity of `σ`. -/
@[simp]
theorem castDimIso_rfl : σ.castDimIso rfl = Iso.refl σ :=
  Iso.ext (by rw [castDimIso_toIso, Iso.refl_toIso])
    (by rw [castDimIso_orderIso, Iso.refl_orderIso])

/-- The regular locus `X_I^reg` of `𝒜.castDim h` has corner charts for the strata of
`σ.castDim h`, in its dimension, exactly when that of `𝒜` has them for the strata of `σ`. -/
theorem isCornerChartedOn_regLocus_castDim_iff (I : Finset A) :
    SymplecticGeometry.IsCornerChartedOn ((σ.castDim h).stratum I) ((𝒜.castDim h).regLocus I)
        ((𝒜.castDim h).regLocusDim I) ↔
      SymplecticGeometry.IsCornerChartedOn (σ.stratum I) (𝒜.regLocus I) (𝒜.regLocusDim I) := by
  rw [stratum_castDim, regLocus_castDim, regLocusDim_castDim]

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
