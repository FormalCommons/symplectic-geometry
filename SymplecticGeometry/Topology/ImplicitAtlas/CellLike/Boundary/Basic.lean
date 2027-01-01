/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.CellLike.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Basic
import SymplecticGeometry.Logic.Equiv.Basic

/-!
# The boundary of an implicit atlas with cell-like stratification

Let `𝒜` be an implicit atlas with boundary on `(X, ∂X)`, with a cell-like stratification `σ` by a
poset `S` with dimension function `dim` and boundary faces `∂S`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`). The boundaries `∂X_I = σ_I⁻¹(∂S)`
of the thickenings form Tau Ceti's boundary atlas `𝒜.boundaryAtlas`, an implicit atlas of virtual
dimension `d - 1` on `∂X`. This file shows that `σ` restricts to a cell-like stratification of the
boundary atlas, viewed as an atlas with empty boundary, by the boundary faces `∂S`, with the
dimensions of `S` and no boundary faces of its own
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.boundaryStratification`, Pardon,
§6.1, after Definition 6.1.6).

Each stratification `σ_I` restricts to `∂X_I → ∂S`. The closed strata of a boundary face `s` lie
in `∂X_I`, since `∂S` is a lower set, so the regular closed strata of the boundary atlas are those
of `𝒜`, and they are manifolds with boundary of the same dimensions `dim s + m_I`. The product
models of the boundary atlas are those of `𝒜`, restricted to the preimage of `∂S` under the
stratification of their first factor, as Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.restrictCellLikeStratification` restricts
them to the preimage of `S^≤s`; the construction follows that one, with the lower set `∂S` in place
of `S^≤s`.

The orientation data of the boundary stratification are `Orientation.boundary`, in
`CellLike/Boundary/Orientation.lean`.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.boundaryStratification`: the cell-like
  stratification of `𝒜.boundaryAtlas` by `(∂S, ∅)`.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.coe_baseHomeomorph_symm_boundaryAtlas`: the inverse of the
  base homeomorphism of a boundary atlas.

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.coe_stratum_boundaryStratification`
  and `coe_baseStratum_boundaryStratification`: the strata of the boundary stratification are
  those of `σ`; `stratum_boundaryStratification_le_iff` and
  `baseStratum_boundaryStratification_le_iff` compare them with a boundary face.
* `preimage_baseStratum_Iic_subset_boundary` and `preimage_stratum_Iic_subset_boundary`: the
  closed strata of a boundary face lie in `∂X` and `∂X_I`;
  `preimage_baseStratum_boundaryStratification_Iic` and
  `preimage_stratum_boundaryStratification_Iic`: the closed strata of the boundary stratification
  are those of `σ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1.
-/

public section

open Set

universe u

namespace TauCeti

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}

/-- The inverse of the base homeomorphism of the boundary atlas, at a point `y` of `∂X`, is the
inverse of the base homeomorphism of `𝒜` at `y`, as points of `T ∅`. -/
@[simp]
theorem ImplicitAtlasWithBoundary.coe_baseHomeomorph_symm_boundaryAtlas
    (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (y : bd) :
    (𝒜.boundaryAtlas.baseHomeomorph.symm y : T ∅) = 𝒜.baseHomeomorph.symm y :=
  Equiv.symm_apply_comm_of_apply_comm _ _ 𝒜.coe_baseHomeomorph_boundaryAtlas y

namespace ImplicitAtlasWithBoundary.CellLikeStratification

variable {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- The closed stratum `X^≤t` of a boundary face `t` lies in `∂X`. -/
theorem preimage_baseStratum_Iic_subset_boundary {t : S} (ht : t ∈ bdS) :
    σ.baseStratum ⁻¹' Iic t ⊆ bd := fun _ hy ↦
  σ.preimage_baseStratum_boundary ▸ bdS.lower hy ht

/-- The closed stratum `X_I^≤t` of a boundary face `t` lies in `∂X_I`. -/
theorem preimage_stratum_Iic_subset_boundary {t : S} (ht : t ∈ bdS) (I : Finset A) :
    σ.stratum I ⁻¹' Iic t ⊆ 𝒜.boundary I := fun _ hx ↦
  σ.mem_boundary_iff.2 (bdS.lower hx ht)

/-- **The boundary stratification.** A cell-like stratification `σ` of an implicit atlas with
boundary `𝒜` by `(S, ∂S)` restricts to a cell-like stratification of the boundary atlas
`𝒜.boundaryAtlas` on `∂X`, viewed as an atlas with empty boundary, by the boundary faces `∂S`,
with the dimensions of `S` and no boundary faces: the stratification of `∂X_I = σ_I⁻¹(∂S)` is
`σ_I`. Its product models are those of `σ`, restricted to the preimage of `∂S` in their first
factor.

Milestone: *Implicit atlas with cell-like stratification* (`M6EWJ`, `6DN98@1`), the restriction
of the atlas to `∂X`, without its orientation lines. -/
noncomputable def boundaryStratification :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.CellLikeStratification bdS (fun t ↦ dim t) ⊥ where
  stratum I x := ⟨σ.stratum I x, σ.mem_boundary_iff.1 x.property⟩
  isStratification_stratum I := ((σ.isStratification_stratum I).restrictPreimage _).comp
    (continuous_inclusion (σ.boundary_eq_preimage I).subset)
  stratum_act I g x := Subtype.ext <| by
    simp [σ.stratum_act]
  boundary_eq_preimage I := by
    simp
  stratum_footprintMap I J h x := Subtype.ext <| by
    simp [ImplicitAtlas.footprintMap_toImplicitAtlasWithBoundary, σ.stratum_footprintMap]
  isCellLikeOn_regLocus I := by
    rw [regLocus_toImplicitAtlasWithBoundary_boundaryAtlas]
    refine isCellLikeOn_iff.2 fun t ↦ ?_
    have hY : 𝒜.regLocus I ∩ σ.stratum I ⁻¹' Iic t ⊆ 𝒜.boundary I := fun _ hx ↦
      σ.preimage_stratum_Iic_subset_boundary t.property I hx.2
    convert (isCellLikeOn_iff.1 (σ.isCellLikeOn_regLocus I) t).preimage_subtypeVal hY
      using 1 <;>
    · ext x
      simp [← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
  exists_openPartialHomeomorph_stratum I J h x hx := by
    simp only [ImplicitAtlas.footprintMap_toImplicitAtlasWithBoundary,
      regLocus_toImplicitAtlasWithBoundary_boundaryAtlas, mem_preimage,
      coe_footprintMap_boundaryAtlas] at hx
    simp only [ImplicitAtlas.kuranishi_toImplicitAtlasWithBoundary]
    obtain ⟨F, _, τ, hτ, e, hxe, he, hστ⟩ := σ.exists_openPartialHomeomorph_stratum h _ hx
    have hP : ∀ y ∈ e.source, y ∈ 𝒜.boundary J ↔ (e y).1 ∈ τ ⁻¹' (bdS : Set S) :=
      fun y hy ↦ by rw [σ.mem_boundary_iff, hστ y hy]; rfl
    have : Nonempty (𝒜.boundary J) := ⟨x.val⟩
    have : Nonempty (τ ⁻¹' (bdS : Set S)) := ⟨⟨_, (hP _ hxe).1 x.val.property⟩⟩
    refine ⟨τ ⁻¹' (bdS : Set S), inferInstance, (bdS : Set S).restrictPreimage τ,
      hτ.restrictPreimage bdS.lower, e.subtypeFst hP, by simpa using hxe,
      fun y hy ↦ ?_, fun y hy ↦ Subtype.ext ?_⟩ <;>
    replace hy : (y : T J) ∈ e.source := by simpa using hy
    · rw [OpenPartialHomeomorph.snd_subtypeFst_apply, he y hy]
      ext α
      simp
    · rw [OpenPartialHomeomorph.subtypeFst_apply _ _ hy]
      exact hστ y hy

/-- The boundary stratification of `∂X_I` is the stratification `σ_I`. -/
@[simp]
theorem coe_stratum_boundaryStratification (I : Finset A) (x : 𝒜.boundary I) :
    (σ.boundaryStratification.stratum I x : S) = σ.stratum I x :=
  (rfl)

/-- The boundary stratification of the base `∂X` is the stratification of `X`. -/
@[simp]
theorem coe_baseStratum_boundaryStratification (y : bd) :
    (σ.boundaryStratification.baseStratum y : S) = σ.baseStratum y := by
  simp [baseStratum_apply]

/-- A point of `∂X_I` has boundary stratum at most a boundary face `u` exactly when its stratum
for `σ` is at most `u`. -/
@[simp]
theorem stratum_boundaryStratification_le_iff {I : Finset A} {x : 𝒜.boundary I} {u : bdS} :
    σ.boundaryStratification.stratum I x ≤ u ↔ σ.stratum I x ≤ u := by
  rw [← Subtype.coe_le_coe, coe_stratum_boundaryStratification]

/-- A point of `∂X` has boundary stratum at most a boundary face `u` exactly when its stratum
for `σ` is at most `u`. -/
@[simp]
theorem baseStratum_boundaryStratification_le_iff {y : bd} {u : bdS} :
    σ.boundaryStratification.baseStratum y ≤ u ↔ σ.baseStratum y ≤ u := by
  rw [← Subtype.coe_le_coe, coe_baseStratum_boundaryStratification]

/-- The base of `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`, a set of points of `∂X`,
consists of the points of `X` of stratum at most `t`. -/
theorem preimage_baseStratum_boundaryStratification_Iic {t : S} (ht : t ∈ bdS) :
    σ.boundaryStratification.baseStratum ⁻¹' Iic ⟨t, ht⟩ =
      Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iic t) := by
  ext y
  simp

/-- The thickening at `I` of `σ.boundaryStratification.restrictAtlas ⟨t, ht⟩`, a set of points of
`∂X_I`, consists of the points of `T I` of stratum at most `t`. -/
theorem preimage_stratum_boundaryStratification_Iic {t : S} (ht : t ∈ bdS) (I : Finset A) :
    σ.boundaryStratification.stratum I ⁻¹' Iic ⟨t, ht⟩ =
      Subtype.val ⁻¹' (σ.stratum I ⁻¹' Iic t) := by
  ext x
  simp

end ImplicitAtlasWithBoundary.CellLikeStratification

end TauCeti

end
