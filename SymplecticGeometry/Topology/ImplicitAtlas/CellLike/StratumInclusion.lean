/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Transport
public import TauCeti.Topology.ImplicitAtlas.CellLike.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Iso
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The closed stratum of `s` in the boundary of the closed stratum of `t`

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S`, and `s < t` two strata. Tau Ceti's `σ.restrictAtlas t` is the implicit atlas on the closed
stratum `(X^≤t, X^<t)`, with thickenings the closed strata `X_I^≤t`, and its boundary atlas
`(σ.restrictAtlas t).boundaryAtlas` is the implicit atlas on `X^<t` with thickenings the open
boundary strata `X_I^<t`. Since `s < t`, the closed strata `X_I^≤s` lie in `X_I^<t`. Following
Pardon (§6.1–6.2), this file cuts them out of the boundary atlas, so that Tau Ceti's maps of
virtual complexes along subthickenings (`TauCeti.ImplicitAtlas.Core.virtualComplexInclusion`)
apply to them. No new subthickening is needed: the boundary atlas carries the cell-like
stratification `τ = (σ.restrictCellLikeStratification t).boundaryStratification` by the strata
below `t`, and Tau Ceti's restriction of `τ` to its closed stratum of `s` is the cut.

* `restrictAtlasBoundaryIic hst`: that restriction `τ.restrictAtlas s`, an implicit atlas with
  boundary whose thickenings and base are the points of `X_I^<t` and of `X^<t` of stratum at
  most `s` (`mem_stratum_boundaryStratification_restrictCellLikeStratification_iff`,
  `mem_baseStratum_boundaryStratification_restrictCellLikeStratification_iff`). Its regular loci
  are the points of `𝒜.regLocus I` of stratum at most `s`, by `simp`; they are the shrinking of
  regular loci that `virtualComplexInclusion` takes, by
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
* `coe_baseHomeomorph_symm_restrictAtlas` and `coe_baseStratum_restrictCellLikeStratification`:
  the base identification and the base stratification of Tau Ceti's restriction to `X^≤t`, on
  points; `stratum_restrictCellLikeStratification_le_iff` and
  `baseStratum_restrictCellLikeStratification_le_iff` compare its strata with a stratum below `t`.
  With their counterparts for the boundary stratification, they let `simp` reduce membership in
  the thickenings and the base of `restrictAtlasBoundaryIic hst` to an inequality in `S`.

Nothing here needs `dim t = dim s + 1`; that hypothesis enters when the virtual dimension
`dim t - 1` of the boundary atlas is compared with the virtual dimension `dim s` of
`σ.restrictAtlas s`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1–6.2.
-/

public section

noncomputable section

open Set Topology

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

/-- The inverse of the base homeomorphism of `σ.restrictAtlas t`, at a point `y` of `X^≤t`, is the
inverse of the base homeomorphism of `𝒜` at `y`, as points of `T ∅`. -/
@[simp]
theorem coe_baseHomeomorph_symm_restrictAtlas (y : σ.baseStratum ⁻¹' Iic t) :
    ((σ.restrictAtlas t).baseHomeomorph.symm y : T ∅) = 𝒜.baseHomeomorph.symm y := by
  rw [Homeomorph.eq_symm_apply, ← coe_baseHomeomorph_restrictAtlas, Homeomorph.apply_symm_apply]

/-- The restricted stratification of the base `X^≤t` is the stratification of `X`. -/
@[simp]
theorem coe_baseStratum_restrictCellLikeStratification (y : σ.baseStratum ⁻¹' Iic t) :
    ((σ.restrictCellLikeStratification t).baseStratum y : S) = σ.baseStratum y := by
  simp [baseStratum_apply]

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

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
