/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback

/-!
# The orientation sheaves of the regular zero sets of a union of atlases with boundary

Let `𝒜₁` and `𝒜₂` be implicit atlases with boundary indexed by the same set `A`, and
`𝒜₁.union 𝒜₂` their union, whose thickening at a finite `I ⊆ A` is `X₁_I ⊕ X₂_I`. The regular
locus `X₁_I^reg` of `𝒜₁` is an open subspace of the regular locus `X_I^reg` of the union, through
`Sum.inl` (`TauCeti.ImplicitAtlasWithBoundary.regLocusInl`), and the same holds for the regular
zero sets (`TauCeti.ImplicitAtlasWithBoundary.regZeroSetInl`, written `j_I : Z₁_I → Z_I`). The
charts `regLocusChartedSpace` of the two regular loci are chosen independently, on models of the
same dimension (`TauCeti.ImplicitAtlasWithBoundary.regLocusDim_union_eq_left`). This file compares
the orientation sheaves of the two regular loci, of the two regular zero sets, and the twisted
sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero sets, equivariantly for `Γ_I`:

* `TauCeti.ImplicitAtlasWithBoundary.regLocusInlOrientationIso`: the pullback along
  `X₁_I^reg → X_I^reg` of the orientation sheaf of `X_I^reg` is the orientation sheaf of
  `X₁_I^reg`. As `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` does for a
  homeomorphism, it gives `X₁_I^reg` its charts read on the model of the union, along
  `regLocusDim_union_eq_left`, applies
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` to these charts, and
  identifies the two orientation sheaves of `X₁_I^reg` by
  `SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`; the two charted
  structures have the same interior by
  `SymplecticGeometry.modelWithCornersHalfSpaceOrSelf_interior_eq_of_eq`. It is equivariant
  (`isHom_regLocusInlOrientationIso_hom`), as both steps are;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetInlOrientationIso`: the pullback along `j_I` of the
  restriction `regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of `X_I^reg` is the
  restriction to `Z₁_I` of that of `X₁_I^reg`: the identification
  `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square
  `ofHom_subtypeVal_comp_regLocusInl`, followed by the restriction to `Z₁_I` of the isomorphism
  above; with its equivariance (`isHom_regZeroSetInlOrientationIso_hom`);
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetInlTwistedOrientationIso`: the same for the twisted
  sheaves of `regZeroSetOrientationEquivariantStructure`: the twist moved past the pullback along
  `j_I` (`TopCat.Sheaf.pullbackSheafComposeIso`), followed by the isomorphism above inside the
  twist. The twisting line `k ⊗ o(E_I)` and its action of `Γ_I` are the same for the union and
  for `𝒜₁`, so nothing happens on it. Its equivariance is
  `isHom_regZeroSetInlTwistedOrientationIso_hom`.

The same holds for `Sum.inr` and `𝒜₂`, with names containing `Inr`. The file follows
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabelOrientation`, which does the same for
a relabelling of the index set along a homeomorphism of the regular loci.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zeros of `s_I`), §5.2
  (the disjoint union property) and Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

universe w

namespace SymplecticGeometry

/-- Charts on `HalfSpaceOrSelf n`, read as charts on `HalfSpaceOrSelf m` along `n = m`, have the
same manifold interior for the models `modelWithCornersHalfSpaceOrSelf` of the two dimensions. -/
theorem modelWithCornersHalfSpaceOrSelf_interior_eq_of_eq {M : Type*} [TopologicalSpace M]
    {n m : ℕ} (h : n = m) (c : ChartedSpace (HalfSpaceOrSelf.{w} n) M) :
    (letI : ChartedSpace (HalfSpaceOrSelf.{w} m) M := h ▸ c;
      (modelWithCornersHalfSpaceOrSelf.{w} m).interior M) =
      (letI := c; (modelWithCornersHalfSpaceOrSelf.{w} n).interior M) := by
  subst h
  rfl

end SymplecticGeometry

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type w} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d : ℤ} (𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d) (k : Type w)

section Ring

variable [Ring k]

/-! ### The regular loci -/

/-- **The orientation sheaves of the regular loci of a union, on the first summand.** The pullback,
along the open embedding `X₁_I^reg → X_I^reg` of `regLocusInl`, of the orientation sheaf of the
regular locus of the union at `I`, for its charts `regLocusChartedSpace`, is isomorphic to the
orientation sheaf of the regular locus of `𝒜₁` at `I`, for its own charts. The two models have
the same dimension (`regLocusDim_union_eq_left`): the isomorphism is
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the charts of `𝒜₁` read on
the model of the union, followed by the equality of the orientation sheaves of `X₁_I^reg` for
these charts and for its own. -/
def regLocusInlOrientationIso (I : Finset A) :
    letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
    letI := 𝒜₁.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regLocusInl 𝒜₂ I))).obj
        (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≅
      orientationSheaf k (𝒜₁.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜₁.regLocusDim I)) :=
  letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
  letI c := 𝒜₁.regLocusChartedSpace I
  letI : ChartedSpace (HalfSpaceOrSelf.{w} ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₁.regLocus I) :=
    (regLocusDim_union_eq_left 𝒜₁ 𝒜₂ I).symm ▸ c
  orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₁.regLocusInl 𝒜₂ I)
      (𝒜₁.isOpenEmbedding_regLocusInl 𝒜₂ I).isLocalHomeomorph ≪≫
    eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k _ _
      (by rw [regLocusDim_union_eq_left])
      (modelWithCornersHalfSpaceOrSelf_interior_eq_of_eq _ c))

theorem regLocusInlOrientationIso_def (I : Finset A) :
    𝒜₁.regLocusInlOrientationIso 𝒜₂ k I =
      letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
      letI c := 𝒜₁.regLocusChartedSpace I
      letI : ChartedSpace (HalfSpaceOrSelf.{w} ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₁.regLocus I) :=
        (regLocusDim_union_eq_left 𝒜₁ 𝒜₂ I).symm ▸ c
      orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₁.regLocusInl 𝒜₂ I)
          (𝒜₁.isOpenEmbedding_regLocusInl 𝒜₂ I).isLocalHomeomorph ≪≫
        eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k _ _
          (by rw [regLocusDim_union_eq_left])
          (modelWithCornersHalfSpaceOrSelf_interior_eq_of_eq _ c)) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular loci on the first summand is
equivariant**: from the pullback along `X₁_I^reg → X_I^reg` of the equivariant structure
`regLocusOrientationSheafEquivariantStructure` of the union at `I` to that of `𝒜₁` at `I`. -/
theorem isHom_regLocusInlOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      (((𝒜₁.union 𝒜₂).regLocusOrientationSheafEquivariantStructure k I).pullback
        (ofHom (𝒜₁.regLocusInl 𝒜₂ I)) (𝒜₁.regLocusInl_regLocusAct 𝒜₂ I))
      (𝒜₁.regLocusOrientationSheafEquivariantStructure k I)
      (𝒜₁.regLocusInlOrientationIso 𝒜₂ k I).hom := by
  let := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
  let c := 𝒜₁.regLocusChartedSpace I
  let : ChartedSpace (HalfSpaceOrSelf.{w} ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₁.regLocus I) :=
    (regLocusDim_union_eq_left 𝒜₁ 𝒜₂ I).symm ▸ c
  have h := isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k
    (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))
    (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₁.regLocusAct I)
    ((𝒜₁.union 𝒜₂).regLocusAct I) (MonoidHom.id _) (𝒜₁.regLocusInl 𝒜₂ I)
    (𝒜₁.isOpenEmbedding_regLocusInl 𝒜₂ I).isLocalHomeomorph (𝒜₁.regLocusInl_regLocusAct 𝒜₂ I)
  rw [EquivariantStructure.comap_id] at h
  rw [regLocusOrientationSheafEquivariantStructure_def,
    regLocusOrientationSheafEquivariantStructure_def, regLocusInlOrientationIso_def,
    Iso.trans_hom, eqToIso.hom]
  exact h.comp (isHom_eqToHom_orientationSheafEquivariantStructure k _ _
    (by rw [regLocusDim_union_eq_left]) (modelWithCornersHalfSpaceOrSelf_interior_eq_of_eq _ c)
    (𝒜₁.regLocusAct I))

/-- **The orientation sheaves of the regular loci of a union, on the second summand.** The
pullback, along the open embedding `X₂_I^reg → X_I^reg` of `regLocusInr`, of the orientation
sheaf of the regular locus of the union at `I`, for its charts `regLocusChartedSpace`, is
isomorphic to the orientation sheaf of the regular locus of `𝒜₂` at `I`, for its own charts. The
two models have the same dimension (`regLocusDim_union_eq_right`): the isomorphism is
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the charts of `𝒜₂` read on
the model of the union, followed by the equality of the orientation sheaves of `X₂_I^reg` for
these charts and for its own. -/
def regLocusInrOrientationIso (I : Finset A) :
    letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
    letI := 𝒜₂.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regLocusInr 𝒜₂ I))).obj
        (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≅
      orientationSheaf k (𝒜₂.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜₂.regLocusDim I)) :=
  letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
  letI c := 𝒜₂.regLocusChartedSpace I
  letI : ChartedSpace (HalfSpaceOrSelf.{w} ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₂.regLocus I) :=
    (regLocusDim_union_eq_right 𝒜₁ 𝒜₂ I).symm ▸ c
  orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₁.regLocusInr 𝒜₂ I)
      (𝒜₁.isOpenEmbedding_regLocusInr 𝒜₂ I).isLocalHomeomorph ≪≫
    eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k _ _
      (by rw [regLocusDim_union_eq_right])
      (modelWithCornersHalfSpaceOrSelf_interior_eq_of_eq _ c))

theorem regLocusInrOrientationIso_def (I : Finset A) :
    𝒜₁.regLocusInrOrientationIso 𝒜₂ k I =
      letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
      letI c := 𝒜₂.regLocusChartedSpace I
      letI : ChartedSpace (HalfSpaceOrSelf.{w} ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₂.regLocus I) :=
        (regLocusDim_union_eq_right 𝒜₁ 𝒜₂ I).symm ▸ c
      orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₁.regLocusInr 𝒜₂ I)
          (𝒜₁.isOpenEmbedding_regLocusInr 𝒜₂ I).isLocalHomeomorph ≪≫
        eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k _ _
          (by rw [regLocusDim_union_eq_right])
          (modelWithCornersHalfSpaceOrSelf_interior_eq_of_eq _ c)) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular loci on the second summand is
equivariant**: from the pullback along `X₂_I^reg → X_I^reg` of the equivariant structure
`regLocusOrientationSheafEquivariantStructure` of the union at `I` to that of `𝒜₂` at `I`. -/
theorem isHom_regLocusInrOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      (((𝒜₁.union 𝒜₂).regLocusOrientationSheafEquivariantStructure k I).pullback
        (ofHom (𝒜₁.regLocusInr 𝒜₂ I)) (𝒜₁.regLocusInr_regLocusAct 𝒜₂ I))
      (𝒜₂.regLocusOrientationSheafEquivariantStructure k I)
      (𝒜₁.regLocusInrOrientationIso 𝒜₂ k I).hom := by
  let := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
  let c := 𝒜₂.regLocusChartedSpace I
  let : ChartedSpace (HalfSpaceOrSelf.{w} ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₂.regLocus I) :=
    (regLocusDim_union_eq_right 𝒜₁ 𝒜₂ I).symm ▸ c
  have h := isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k
    (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))
    (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I)) (𝒜₂.regLocusAct I)
    ((𝒜₁.union 𝒜₂).regLocusAct I) (MonoidHom.id _) (𝒜₁.regLocusInr 𝒜₂ I)
    (𝒜₁.isOpenEmbedding_regLocusInr 𝒜₂ I).isLocalHomeomorph (𝒜₁.regLocusInr_regLocusAct 𝒜₂ I)
  rw [EquivariantStructure.comap_id] at h
  rw [regLocusOrientationSheafEquivariantStructure_def,
    regLocusOrientationSheafEquivariantStructure_def, regLocusInrOrientationIso_def,
    Iso.trans_hom, eqToIso.hom]
  exact h.comp (isHom_eqToHom_orientationSheafEquivariantStructure k _ _
    (by rw [regLocusDim_union_eq_right]) (modelWithCornersHalfSpaceOrSelf_interior_eq_of_eq _ c)
    (𝒜₂.regLocusAct I))

end Ring

section CommRing

variable [CommRing k]

/-! ### The regular zero sets -/

/-- **The orientation sheaves of the regular zero sets of a union, on the first summand.** The
pullback, along the open embedding `j_I : Z₁_I → Z_I` of `regZeroSetInl`, of the restriction
`regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of the regular locus of the union
at `I` is isomorphic to the restriction to `Z₁_I` of that of `𝒜₁` at `I`: the identification
`TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square
`ofHom_subtypeVal_comp_regLocusInl`, followed by the restriction to `Z₁_I` of
`regLocusInlOrientationIso`. -/
def regZeroSetInlOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I))).obj
        ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≅
      𝒜₁.regZeroSetOrientationSheaf k I :=
  letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
  (Sheaf.pullbackCompIsoOfComm _ (𝒜₁.ofHom_subtypeVal_comp_regLocusInl 𝒜₂ I)).symm.app
      (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
        (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≪≫
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜₁.regZeroSet I)))).mapIso
      (𝒜₁.regLocusInlOrientationIso 𝒜₂ k I)

theorem regZeroSetInlOrientationIso_def (I : Finset A) :
    𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k I =
      letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
      (Sheaf.pullbackCompIsoOfComm _ (𝒜₁.ofHom_subtypeVal_comp_regLocusInl 𝒜₂ I)).symm.app
          (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≪≫
        (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜₁.regZeroSet I)))).mapIso
          (𝒜₁.regLocusInlOrientationIso 𝒜₂ k I) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets on the first summand is
equivariant**: from the pullback along `j_I : Z₁_I → Z_I` of the restriction to `Z_I` of
`regLocusOrientationSheafEquivariantStructure` of the union at `I` to the restriction to `Z₁_I`
of that of `𝒜₁` at `I`. -/
theorem isHom_regZeroSetInlOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      ((((𝒜₁.union 𝒜₂).regLocusOrientationSheafEquivariantStructure k I).restrict
          ((𝒜₁.union 𝒜₂).regZeroSet I) ((𝒜₁.union 𝒜₂).mapsTo_regLocusAct_regZeroSet I)).pullback
        (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I)) (𝒜₁.regZeroSetInl_restrictAction 𝒜₂ I))
      ((𝒜₁.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜₁.regZeroSet I)
        (𝒜₁.mapsTo_regLocusAct_regZeroSet I))
      (𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k I).hom := by
  have h1 := (𝒜₁.isHom_regLocusInlOrientationIso_hom 𝒜₂ k I).restrict (𝒜₁.regZeroSet I)
    (𝒜₁.mapsTo_regLocusAct_regZeroSet I)
  have h2 := EquivariantStructure.IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm
    (π := MonoidHom.id _) (𝒜₁.regLocusInl_regLocusAct 𝒜₂ I)
    ((𝒜₁.union 𝒜₂).regLocusOrientationSheafEquivariantStructure k I)
    (𝒜₁.mapsTo_regLocusAct_regZeroSet I) ((𝒜₁.union 𝒜₂).mapsTo_regLocusAct_regZeroSet I)
    (𝒜₁.regZeroSetInl_restrictAction 𝒜₂ I) (𝒜₁.ofHom_subtypeVal_comp_regLocusInl 𝒜₂ I)
  rw [EquivariantStructure.comap_id, EquivariantStructure.comap_id] at h2
  rw [regZeroSetInlOrientationIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom]
  exact (EquivariantStructure.IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm _
    (𝒜₁.ofHom_subtypeVal_comp_regLocusInl 𝒜₂ I)).app _) h2).comp h1

/-- **The orientation sheaves of the regular zero sets of a union, on the second summand.** The
pullback, along the open embedding `Z₂_I → Z_I` of `regZeroSetInr`, of the restriction
`regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of the regular locus of the union
at `I` is isomorphic to the restriction to `Z₂_I` of that of `𝒜₂` at `I`: the identification
`TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square
`ofHom_subtypeVal_comp_regLocusInr`, followed by the restriction to `Z₂_I` of
`regLocusInrOrientationIso`. -/
def regZeroSetInrOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I))).obj
        ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≅
      𝒜₂.regZeroSetOrientationSheaf k I :=
  letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
  (Sheaf.pullbackCompIsoOfComm _ (𝒜₁.ofHom_subtypeVal_comp_regLocusInr 𝒜₂ I)).symm.app
      (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
        (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≪≫
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜₂.regZeroSet I)))).mapIso
      (𝒜₁.regLocusInrOrientationIso 𝒜₂ k I)

theorem regZeroSetInrOrientationIso_def (I : Finset A) :
    𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k I =
      letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
      (Sheaf.pullbackCompIsoOfComm _ (𝒜₁.ofHom_subtypeVal_comp_regLocusInr 𝒜₂ I)).symm.app
          (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≪≫
        (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜₂.regZeroSet I)))).mapIso
          (𝒜₁.regLocusInrOrientationIso 𝒜₂ k I) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets on the second summand is
equivariant**: from the pullback along `Z₂_I → Z_I` of the restriction to `Z_I` of
`regLocusOrientationSheafEquivariantStructure` of the union at `I` to the restriction to `Z₂_I`
of that of `𝒜₂` at `I`. -/
theorem isHom_regZeroSetInrOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      ((((𝒜₁.union 𝒜₂).regLocusOrientationSheafEquivariantStructure k I).restrict
          ((𝒜₁.union 𝒜₂).regZeroSet I) ((𝒜₁.union 𝒜₂).mapsTo_regLocusAct_regZeroSet I)).pullback
        (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I)) (𝒜₁.regZeroSetInr_restrictAction 𝒜₂ I))
      ((𝒜₂.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜₂.regZeroSet I)
        (𝒜₂.mapsTo_regLocusAct_regZeroSet I))
      (𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k I).hom := by
  have h1 := (𝒜₁.isHom_regLocusInrOrientationIso_hom 𝒜₂ k I).restrict (𝒜₂.regZeroSet I)
    (𝒜₂.mapsTo_regLocusAct_regZeroSet I)
  have h2 := EquivariantStructure.IsHom.restrict_pullbackCompIsoOfComm_hom_app_of_comm
    (π := MonoidHom.id _) (𝒜₁.regLocusInr_regLocusAct 𝒜₂ I)
    ((𝒜₁.union 𝒜₂).regLocusOrientationSheafEquivariantStructure k I)
    (𝒜₂.mapsTo_regLocusAct_regZeroSet I) ((𝒜₁.union 𝒜₂).mapsTo_regLocusAct_regZeroSet I)
    (𝒜₁.regZeroSetInr_restrictAction 𝒜₂ I) (𝒜₁.ofHom_subtypeVal_comp_regLocusInr 𝒜₂ I)
  rw [EquivariantStructure.comap_id, EquivariantStructure.comap_id] at h2
  rw [regZeroSetInrOrientationIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom]
  exact (EquivariantStructure.IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm _
    (𝒜₁.ofHom_subtypeVal_comp_regLocusInr 𝒜₂ I)).app _) h2).comp h1

/-! ### The twisted sheaves on the regular zero sets -/

/-- **The twisted orientation sheaves of the regular zero sets of a union, on the first
summand.** The pullback along `j_I : Z₁_I → Z_I` of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of the
union, the twist of `regZeroSetOrientationSheaf` by `k ⊗ o(E_I)`, is isomorphic to the sheaf
`o_(X₁_I^reg) ⊗ o_(E_I)^∨` of `𝒜₁`: the twist moved past the pullback along `j_I`
(`TopCat.Sheaf.pullbackSheafComposeIso`), followed by `regZeroSetInlOrientationIso` inside the
twist. The twisting line is the same for both atlases. -/
def regZeroSetInlTwistedOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I)) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜₁.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
      (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I))).app ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
      (𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k I)

theorem regZeroSetInlTwistedOrientationIso_def (I : Finset A) :
    𝒜₁.regZeroSetInlTwistedOrientationIso 𝒜₂ k I =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I))).app ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≪≫
        (sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          (𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k I) :=
  (rfl)

/-- **The comparison of the twisted orientation sheaves of the regular zero sets on the first
summand is equivariant**: from the pullback along `j_I : Z₁_I → Z_I` of
`regZeroSetOrientationEquivariantStructure` of the union at `I` to that of `𝒜₁` at `I`. -/
theorem isHom_regZeroSetInlTwistedOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      (((𝒜₁.union 𝒜₂).regZeroSetOrientationEquivariantStructure k I).pullback
        (ofHom (𝒜₁.regZeroSetInl 𝒜₂ I)) (𝒜₁.regZeroSetInl_restrictAction 𝒜₂ I))
      (𝒜₁.regZeroSetOrientationEquivariantStructure k I)
      (𝒜₁.regZeroSetInlTwistedOrientationIso 𝒜₂ k I).hom := by
  have hT := EquivariantStructure.IsHom.pullbackSheafComposeIso_hom_app_twist
    (((𝒜₁.union 𝒜₂).regLocusOrientationSheafEquivariantStructure k I).restrict
      ((𝒜₁.union 𝒜₂).regZeroSet I) ((𝒜₁.union 𝒜₂).mapsTo_regLocusAct_regZeroSet I))
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)
    (𝒜₁.regZeroSetInl_restrictAction 𝒜₂ I)
  have hR := (𝒜₁.isHom_regZeroSetInlOrientationIso_hom 𝒜₂ k I).twist
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    regZeroSetInlTwistedOrientationIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  exact hT.comp hR

/-- **The twisted orientation sheaves of the regular zero sets of a union, on the second
summand.** The pullback along `Z₂_I → Z_I` of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of the union,
the twist of `regZeroSetOrientationSheaf` by `k ⊗ o(E_I)`, is isomorphic to the sheaf
`o_(X₂_I^reg) ⊗ o_(E_I)^∨` of `𝒜₂`: the twist moved past the pullback along `Z₂_I → Z_I`
(`TopCat.Sheaf.pullbackSheafComposeIso`), followed by `regZeroSetInrOrientationIso` inside the
twist. The twisting line is the same for both atlases. -/
def regZeroSetInrTwistedOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I)) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜₂.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
      (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I))).app ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
      (𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k I)

theorem regZeroSetInrTwistedOrientationIso_def (I : Finset A) :
    𝒜₁.regZeroSetInrTwistedOrientationIso 𝒜₂ k I =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I))).app ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≪≫
        (sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          (𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k I) :=
  (rfl)

/-- **The comparison of the twisted orientation sheaves of the regular zero sets on the second
summand is equivariant**: from the pullback along `Z₂_I → Z_I` of
`regZeroSetOrientationEquivariantStructure` of the union at `I` to that of `𝒜₂` at `I`. -/
theorem isHom_regZeroSetInrTwistedOrientationIso_hom (I : Finset A) :
    EquivariantStructure.IsHom
      (((𝒜₁.union 𝒜₂).regZeroSetOrientationEquivariantStructure k I).pullback
        (ofHom (𝒜₁.regZeroSetInr 𝒜₂ I)) (𝒜₁.regZeroSetInr_restrictAction 𝒜₂ I))
      (𝒜₂.regZeroSetOrientationEquivariantStructure k I)
      (𝒜₁.regZeroSetInrTwistedOrientationIso 𝒜₂ k I).hom := by
  have hT := EquivariantStructure.IsHom.pullbackSheafComposeIso_hom_app_twist
    (((𝒜₁.union 𝒜₂).regLocusOrientationSheafEquivariantStructure k I).restrict
      ((𝒜₁.union 𝒜₂).regZeroSet I) ((𝒜₁.union 𝒜₂).mapsTo_regLocusAct_regZeroSet I))
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)
    (𝒜₁.regZeroSetInr_restrictAction 𝒜₂ I)
  have hR := (𝒜₁.isHom_regZeroSetInrOrientationIso_hom 𝒜₂ k I).twist
    ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k)
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    regZeroSetInrTwistedOrientationIso_def, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  exact hT.comp hR

end CommRing

end TauCeti.ImplicitAtlasWithBoundary
