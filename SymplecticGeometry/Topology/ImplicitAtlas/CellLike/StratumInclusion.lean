/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.CellLike.Basic

/-!
# The closed stratum of `s` in the boundary of the closed stratum of `t`

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S`, and `s < t` two strata. Tau Ceti's `σ.restrictAtlas t` is the implicit atlas on the closed
stratum `(X^≤t, X^<t)`, with thickenings the closed strata `X_I^≤t`, and its boundary atlas
`(σ.restrictAtlas t).boundaryAtlas` is the implicit atlas on `X^<t` with thickenings the open
boundary strata `X_I^<t`. Since `s < t`, the closed strata `X_I^≤s` lie in `X_I^<t`. Following
Pardon (§6.1–6.2), this file cuts them out of the boundary atlas, so that Tau Ceti's maps of
virtual complexes along subthickenings (`TauCeti.ImplicitAtlas.Core.virtualComplexInclusion`)
apply to them:

* `boundaryStratumIic s t I`: the points of the thickening `X_I^<t` of the boundary atlas whose
  stratum is at most `s` (`mem_boundaryStratumIic_iff`). These sets form a subthickening of the
  boundary atlas (`isSubthickening_boundaryStratumIic`), whose base is the set
  `boundaryBaseIic s t` of points of `X^<t` of stratum at most `s` (`mem_boundaryBaseIic_iff`,
  `boundaryStratumIic_empty`).
* The regular loci of the restriction of the boundary atlas to that subthickening
  (`TauCeti.ImplicitAtlas.Core.restrictThickening`) are the points of `𝒜.regLocus I` of stratum
  at most `s` (`mem_regLocus_restrictThickening_boundaryStratumIic_iff`). They are the shrinking of
  regular loci that `virtualComplexInclusion` takes, by
  `TauCeti.ImplicitAtlas.Core.isRegLocusShrinking_regLocus`, and shrinking to them gives the
  restriction back (`TauCeti.ImplicitAtlas.Core.restrictRegLocus_regLocus`).
* `boundaryBaseIicHomeomorph hst`: for `s < t`, the base `X^≤s` of `σ.restrictAtlas s` is
  homeomorphic to `boundaryBaseIic s t`, the base of that restriction. Both are the points of `X`
  of stratum at most `s`, seen in two subspaces, and the homeomorphism is the identity on them
  (`coe_coe_coe_boundaryBaseIicHomeomorph_apply`,
  `coe_boundaryBaseIicHomeomorph_symm_apply`).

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
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-! ### The base -/

/-- **The base of the subthickening.** The points of the boundary `X^<t` of the closed stratum
`X^≤t` whose stratum is at most `s`. -/
def boundaryBaseIic (s t : S) :
    Set ((Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))) :=
  {y | σ.baseStratum y.val.val ≤ s}

variable {σ} in
@[simp]
theorem mem_boundaryBaseIic_iff {s t : S}
    {y : (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio t) : Set (σ.baseStratum ⁻¹' Iic t))} :
    y ∈ σ.boundaryBaseIic s t ↔ σ.baseStratum y.val.val ≤ s :=
  Iff.rfl

section Homeomorph

variable {s t : S}

/-- **The base homeomorphism.** For `s < t`, the closed stratum `X^≤s`, the base of
`σ.restrictAtlas s`, is homeomorphic to `boundaryBaseIic s t`, the base of the restriction of the
boundary atlas of `σ.restrictAtlas t` to the subthickening `boundaryStratumIic s t`: both consist
of the points of `X` of stratum at most `s`, and the homeomorphism is the identity on them. -/
def boundaryBaseIicHomeomorph (hst : s < t) :
    (σ.baseStratum ⁻¹' Iic s) ≃ₜ σ.boundaryBaseIic s t where
  toFun x := ⟨⟨⟨x.val, le_trans x.property hst.le⟩, lt_of_le_of_lt x.property hst⟩,
    mem_boundaryBaseIic_iff.2 x.property⟩
  invFun y := ⟨y.val.val.val, mem_boundaryBaseIic_iff.1 y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtypeVal.subtype_mk _).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).comp continuous_subtypeVal).subtype_mk _

/-- The homeomorphism `boundaryBaseIicHomeomorph` is the identity on the points of `X`. -/
@[simp]
theorem coe_coe_coe_boundaryBaseIicHomeomorph_apply (hst : s < t)
    (x : σ.baseStratum ⁻¹' Iic s) :
    ((σ.boundaryBaseIicHomeomorph hst x).val.val : X) = x :=
  (rfl)

/-- The inverse of `boundaryBaseIicHomeomorph` is the identity on the points of `X`. -/
@[simp]
theorem coe_boundaryBaseIicHomeomorph_symm_apply (hst : s < t) (y : σ.boundaryBaseIic s t) :
    ((σ.boundaryBaseIicHomeomorph hst).symm y : X) = y.val.val.val :=
  (rfl)

end Homeomorph

/-! ### The subthickening -/

variable [Finite S]

/-- **The closed stratum of `s` in the boundary of the closed stratum of `t`.** The points of the
thickening `X_I^<t` of the boundary atlas of `σ.restrictAtlas t` whose stratum is at most `s`. For
`s < t`, these are the points of the closed stratum `X_I^≤s`. -/
def boundaryStratumIic (s t : S) (I : Finset A) : Set ((σ.restrictAtlas t).boundary I) :=
  {x | σ.stratum I x.val.val ≤ s}

variable {σ} in
@[simp]
theorem mem_boundaryStratumIic_iff {s t : S} {I : Finset A} {x : (σ.restrictAtlas t).boundary I} :
    x ∈ σ.boundaryStratumIic s t I ↔ σ.stratum I x.val.val ≤ s :=
  Iff.rfl

/-- The sets `boundaryStratumIic s t I` form a subthickening of the boundary atlas of
`σ.restrictAtlas t`: they are invariant, since the strata are, and compatible with the footprint
maps by the zero-fibre compatibility of `σ`. -/
theorem isSubthickening_boundaryStratumIic (s t : S) :
    (σ.restrictAtlas t).boundaryAtlas.toCore.IsSubthickening (σ.boundaryStratumIic s t) where
  act_mem I g x hx := by
    rwa [mem_boundaryStratumIic_iff, ImplicitAtlas.coe_restrictAct_apply,
      ImplicitAtlas.coe_restrictAct_apply, σ.stratum_act]
  footprintMap_mem_iff I J h x := by
    rw [mem_boundaryStratumIic_iff, mem_boundaryStratumIic_iff,
      coe_footprintMap_boundaryAtlas, coe_footprintMap_restrictAtlas, σ.stratum_footprintMap]

/-- The thickening at `∅` of the subthickening `boundaryStratumIic s t` is the preimage of
`boundaryBaseIic s t` under the base identification of the boundary atlas. -/
theorem boundaryStratumIic_empty (s t : S) :
    σ.boundaryStratumIic s t ∅ =
      (σ.restrictAtlas t).boundaryAtlas.baseHomeomorph ⁻¹' σ.boundaryBaseIic s t := by
  ext x
  rw [mem_preimage, mem_boundaryStratumIic_iff, mem_boundaryBaseIic_iff,
    coe_baseHomeomorph_boundaryAtlas, coe_baseHomeomorph_restrictAtlas, baseStratum_apply,
    Homeomorph.symm_apply_apply]

/-- The regular locus at `I` of the restriction of the boundary atlas of `σ.restrictAtlas t` to
the subthickening `boundaryStratumIic s t` consists of the points of `𝒜.regLocus I`. -/
theorem mem_regLocus_restrictThickening_boundaryStratumIic_iff {s t : S} {I : Finset A}
    {x : σ.boundaryStratumIic s t I} :
    x ∈ ((σ.restrictAtlas t).boundaryAtlas.toCore.restrictThickening
        (σ.isSubthickening_boundaryStratumIic s t) _ (σ.boundaryStratumIic_empty s t)).regLocus I ↔
      (x.val.val.val : T I) ∈ 𝒜.regLocus I := by
  rw [ImplicitAtlas.Core.regLocus_restrictThickening, mem_preimage, regLocus_boundaryAtlas,
    mem_preimage, regLocus_restrictAtlas, mem_preimage]

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
