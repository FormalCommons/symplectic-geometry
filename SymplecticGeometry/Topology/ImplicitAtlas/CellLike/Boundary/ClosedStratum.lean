/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientationBoundaryMap
public import SymplecticGeometry.Topology.Homeomorph.RestrictAction

/-!
# The closed strata of the boundary stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by `(S, ∂S)`, and
`σ' = σ.boundaryStratification` its restriction to the boundary atlas `𝒜.boundaryAtlas` on `∂X`,
stratified by the lower set `∂S`. For a boundary face `s ∈ ∂S`, the closed stratum `σ'.regStratumIic
I s` of the regular locus of the boundary atlas and the closed stratum `σ.regStratumIic I s` of the
regular locus `X_I^reg` of `𝒜` consist of the same points of `T I`: a point of stratum at most
`s` lies in `∂X_I = σ_I⁻¹(∂S)`, since `∂S` is a lower set. This file identifies them:

* `boundaryRegStratumIicHomeomorph I s`: the homeomorphism `σ'.regStratumIic I s ≃ₜ
  σ.regStratumIic I s`, which is the inclusion `regLocusBoundaryAtlasInclusion I` of the regular
  locus of the boundary atlas into `X_I^reg` on points
  (`coe_boundaryRegStratumIicHomeomorph_apply`);
* `boundaryRegStratumIioHomeomorph I s`: the same for the boundaries `σ'.regStratumIio I s` and
  `σ.regStratumIio I s` of the closed strata, the restriction of `boundaryRegStratumIicHomeomorph`
  (`inclusion_boundaryRegStratumIioHomeomorph`);
* `inclusion_boundaryRegStratumIicHomeomorph`: for `s ≤ t` in `∂S`, the homeomorphisms commute
  with the inclusions of the closed strata of `s` in those of `t`;
* `boundaryRegStratumIicHomeomorph_restrictAction`: the homeomorphism intertwines the actions of
  `Γ_I`, restricted to the closed strata from the regular loci.

These follow `restrictRegStratumIicHomeomorph` and `restrictRegStratumIioHomeomorph`
(`CellLike/Restrict/Basic.lean`), which do the same for the restricted stratification
`σ.restrictCellLikeStratification s`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

open _root_.TopCat (restrictAction restrictAction_apply_coe)

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (I : Finset A)

variable {σ I} in
/-- A point of the regular locus of the boundary atlas lies in the closed stratum of a boundary
face `s` for the boundary stratification if and only if its image in `X_I^reg` lies in the closed
stratum `Y_I^s` of `σ`. -/
theorem mem_regStratumIic_boundaryStratification_iff {s : bdS}
    {y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I} :
    y ∈ σ.boundaryStratification.regStratumIic I s ↔
      𝒜.regLocusBoundaryAtlasInclusion I y ∈ σ.regStratumIic I s := by
  simp [← Subtype.coe_le_coe]

variable {σ I} in
/-- A point of the regular locus of the boundary atlas lies in the boundary of the closed stratum
of a boundary face `s` for the boundary stratification if and only if its image in `X_I^reg` lies
in the boundary `∂Y_I^s` of the closed stratum of `σ`. -/
theorem mem_regStratumIio_boundaryStratification_iff {s : bdS}
    {y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I} :
    y ∈ σ.boundaryStratification.regStratumIio I s ↔
      𝒜.regLocusBoundaryAtlasInclusion I y ∈ σ.regStratumIio I s := by
  simp [← Subtype.coe_lt_coe]

variable {σ I} in
/-- A point of `X_I^reg` whose stratum lies below a boundary face lies in the regular locus of
the boundary atlas, since the boundary faces `∂S` form a lower set. -/
theorem mem_regLocus_boundaryAtlas_of_mem_regStratumIic {s : bdS} {z : 𝒜.regLocus I}
    (hz : z ∈ σ.regStratumIic I s) :
    (⟨z, σ.mem_boundary_iff.2 (bdS.lower (mem_regStratumIic_iff.1 hz) s.property)⟩ : 𝒜.boundary I) ∈
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I := by
  rw [regLocus_toImplicitAtlasWithBoundary_boundaryAtlas]
  exact z.property

/-- The point of the regular locus of the boundary atlas given by a point of the closed stratum
`Y_I^s` of `σ`, for a boundary face `s`. -/
private def regLocusBoundaryAtlasOfRegStratumIic {s : bdS} (z : σ.regStratumIic I s) :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I :=
  ⟨_, mem_regLocus_boundaryAtlas_of_mem_regStratumIic z.property⟩

private theorem regLocusBoundaryAtlasInclusion_regLocusBoundaryAtlasOfRegStratumIic {s : bdS}
    (z : σ.regStratumIic I s) :
    𝒜.regLocusBoundaryAtlasInclusion I (σ.regLocusBoundaryAtlasOfRegStratumIic I z) = z := by
  ext
  simp [regLocusBoundaryAtlasOfRegStratumIic]

private theorem continuous_regLocusBoundaryAtlasOfRegStratumIic (s : bdS) :
    Continuous (σ.regLocusBoundaryAtlasOfRegStratumIic I (s := s)) := by
  unfold regLocusBoundaryAtlasOfRegStratumIic
  fun_prop

/-- **The closed strata of the boundary stratification.** For a boundary face `s ∈ ∂S`, the closed
stratum of `s` of the regular locus at `I` of the boundary stratification `σ.boundaryStratification`
is homeomorphic to the closed stratum `Y_I^s` of the regular locus of `σ`: both consist of the
points of `𝒜.regLocus I` whose stratum is at most `s`, and the homeomorphism is the identity on
them. -/
def boundaryRegStratumIicHomeomorph (s : bdS) :
    σ.boundaryStratification.regStratumIic I s ≃ₜ σ.regStratumIic I s where
  toFun y := ⟨𝒜.regLocusBoundaryAtlasInclusion I y,
    mem_regStratumIic_boundaryStratification_iff.1 y.property⟩
  invFun z := ⟨σ.regLocusBoundaryAtlasOfRegStratumIic I z,
    mem_regStratumIic_boundaryStratification_iff.2 <| by
      rw [regLocusBoundaryAtlasInclusion_regLocusBoundaryAtlasOfRegStratumIic]
      exact z.property⟩
  left_inv y := Subtype.ext <| Subtype.ext <| Subtype.ext <| by
    simp [regLocusBoundaryAtlasOfRegStratumIic]
  right_inv z :=
    Subtype.ext <| σ.regLocusBoundaryAtlasInclusion_regLocusBoundaryAtlasOfRegStratumIic I z
  continuous_toFun :=
    ((𝒜.regLocusBoundaryAtlasInclusion I).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (σ.continuous_regLocusBoundaryAtlasOfRegStratumIic I s).subtype_mk _

/-- `boundaryRegStratumIicHomeomorph` commutes with the inclusions into `X_I^reg`: followed by the
inclusion of `Y_I^s`, it is the inclusion `regLocusBoundaryAtlasInclusion I` of the regular locus
of the boundary atlas, restricted to the closed stratum of `s`. -/
@[simp]
theorem coe_boundaryRegStratumIicHomeomorph_apply (s : bdS)
    (y : σ.boundaryStratification.regStratumIic I s) :
    (σ.boundaryRegStratumIicHomeomorph I s y : 𝒜.regLocus I) =
      𝒜.regLocusBoundaryAtlasInclusion I y :=
  (rfl)

/-- The inverse of `boundaryRegStratumIicHomeomorph`, followed by the inclusion
`regLocusBoundaryAtlasInclusion I`, is the inclusion of `Y_I^s` into `X_I^reg`. -/
@[simp]
theorem regLocusBoundaryAtlasInclusion_boundaryRegStratumIicHomeomorph_symm_apply (s : bdS)
    (z : σ.regStratumIic I s) :
    𝒜.regLocusBoundaryAtlasInclusion I ((σ.boundaryRegStratumIicHomeomorph I s).symm z) = z :=
  σ.regLocusBoundaryAtlasInclusion_regLocusBoundaryAtlasOfRegStratumIic I z

/-- The inverse of `boundaryRegStratumIicHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_coe_boundaryRegStratumIicHomeomorph_symm_apply (s : bdS)
    (z : σ.regStratumIic I s) :
    ((((σ.boundaryRegStratumIicHomeomorph I s).symm z :
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) : 𝒜.boundary I) : T I) = z := by
  rw [← coe_regLocusBoundaryAtlasInclusion_apply,
    regLocusBoundaryAtlasInclusion_boundaryRegStratumIicHomeomorph_symm_apply]

/-- `boundaryRegStratumIicHomeomorph` is compatible with the inclusions of closed strata: for
`s ≤ t` in `∂S`, it commutes with the inclusions of the closed strata of `s` in those of `t`, for
the boundary stratification and for `σ`. -/
theorem inclusion_boundaryRegStratumIicHomeomorph {s t : bdS} (hst : s ≤ t)
    (y : σ.boundaryStratification.regStratumIic I s) :
    inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I) (Subtype.coe_le_coe.2 hst))
        (σ.boundaryRegStratumIicHomeomorph I s y) =
      σ.boundaryRegStratumIicHomeomorph I t
        (inclusion (regStratumIic_subset_regStratumIic hst) y) :=
  (rfl)

/-- **The boundaries of the closed strata of the boundary stratification.** For a boundary face
`s ∈ ∂S`, the boundary of the closed stratum of `s` of the regular locus at `I` of the boundary
stratification is homeomorphic to the boundary `∂Y_I^s` of the closed stratum of `σ`: both
consist of the points of `𝒜.regLocus I` whose stratum lies strictly below `s`, and the
homeomorphism is the identity on them. -/
def boundaryRegStratumIioHomeomorph (s : bdS) :
    σ.boundaryStratification.regStratumIio I s ≃ₜ σ.regStratumIio I s where
  toFun y := ⟨𝒜.regLocusBoundaryAtlasInclusion I y,
    mem_regStratumIio_boundaryStratification_iff.1 y.property⟩
  invFun z := ⟨(σ.boundaryRegStratumIicHomeomorph I s).symm
      (inclusion regStratumIio_subset_regStratumIic z),
    mem_regStratumIio_boundaryStratification_iff.2 <| by
      rw [regLocusBoundaryAtlasInclusion_boundaryRegStratumIicHomeomorph_symm_apply]
      exact z.property⟩
  left_inv y := Subtype.ext <| by
    have := congrArg Subtype.val <| (σ.boundaryRegStratumIicHomeomorph I s).symm_apply_apply
      (inclusion regStratumIio_subset_regStratumIic y)
    exact this
  right_inv z := Subtype.ext <|
    σ.regLocusBoundaryAtlasInclusion_boundaryRegStratumIicHomeomorph_symm_apply I s _
  continuous_toFun :=
    ((𝒜.regLocusBoundaryAtlasInclusion I).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_subtypeVal.comp ((σ.boundaryRegStratumIicHomeomorph I s).symm.continuous.comp
      (continuous_inclusion regStratumIio_subset_regStratumIic))).subtype_mk _

/-- `boundaryRegStratumIioHomeomorph` commutes with the inclusions into `X_I^reg`: followed by the
inclusion of `∂Y_I^s`, it is the inclusion `regLocusBoundaryAtlasInclusion I`, restricted to the
boundary of the closed stratum of `s`. -/
@[simp]
theorem coe_boundaryRegStratumIioHomeomorph_apply (s : bdS)
    (y : σ.boundaryStratification.regStratumIio I s) :
    (σ.boundaryRegStratumIioHomeomorph I s y : 𝒜.regLocus I) =
      𝒜.regLocusBoundaryAtlasInclusion I y :=
  (rfl)

/-- The inverse of `boundaryRegStratumIioHomeomorph`, followed by the inclusion
`regLocusBoundaryAtlasInclusion I`, is the inclusion of `∂Y_I^s` into `X_I^reg`. -/
@[simp]
theorem regLocusBoundaryAtlasInclusion_boundaryRegStratumIioHomeomorph_symm_apply (s : bdS)
    (z : σ.regStratumIio I s) :
    𝒜.regLocusBoundaryAtlasInclusion I ((σ.boundaryRegStratumIioHomeomorph I s).symm z) = z :=
  σ.regLocusBoundaryAtlasInclusion_boundaryRegStratumIicHomeomorph_symm_apply I s _

/-- `boundaryRegStratumIicHomeomorph` carries the boundary of the closed stratum of `s` of the
boundary stratification onto `∂Y_I^s`: on it, it is `boundaryRegStratumIioHomeomorph`. -/
theorem inclusion_boundaryRegStratumIioHomeomorph (s : bdS)
    (y : σ.boundaryStratification.regStratumIio I s) :
    inclusion regStratumIio_subset_regStratumIic (σ.boundaryRegStratumIioHomeomorph I s y) =
      σ.boundaryRegStratumIicHomeomorph I s (inclusion regStratumIio_subset_regStratumIic y) :=
  (rfl)

/-- **`boundaryRegStratumIicHomeomorph` is `Γ_I`-equivariant.** For a boundary face `s`, it
intertwines the action of `Γ_I` on the closed stratum of `s` of the boundary stratification,
restricted from the regular locus of the boundary atlas, with the action on `Y_I^s` restricted from
that on `X_I^reg`. -/
theorem boundaryRegStratumIicHomeomorph_restrictAction (s : bdS) (g : (α : I) → Γ α)
    (y : σ.boundaryStratification.regStratumIic I s) :
    σ.boundaryRegStratumIicHomeomorph I s
        (restrictAction (Y := TopCat.of (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I))
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusAct I)
          (σ.boundaryStratification.regStratumIic I s)
          (σ.boundaryStratification.mapsTo_regLocusAct_regStratumIic I s) g y) =
      restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (σ.regStratumIic I s)
        (σ.mapsTo_regLocusAct_regStratumIic I s) g (σ.boundaryRegStratumIicHomeomorph I s y) := by
  refine Subtype.ext ?_
  rw [coe_boundaryRegStratumIicHomeomorph_apply, restrictAction_apply_coe,
    restrictAction_apply_coe, coe_boundaryRegStratumIicHomeomorph_apply,
    regLocusBoundaryAtlasInclusion_act]

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
