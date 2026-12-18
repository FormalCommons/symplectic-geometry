/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.CellLike.Basic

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

The orientation data of the boundary stratification are not part of this file yet.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.boundaryStratification`: the cell-like
  stratification of `𝒜.boundaryAtlas` by `(∂S, ∅)`.

## Main results

* `TauCeti.ImplicitAtlas.baseHomeomorph_toImplicitAtlasWithBoundary` and
  `TauCeti.ImplicitAtlasWithBoundary.coe_baseHomeomorph_symm_boundaryAtlas`: the base
  homeomorphisms of an implicit atlas viewed as one with boundary, and of a boundary atlas.

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.coe_stratum_boundaryStratification`
  and `coe_baseStratum_boundaryStratification`: the strata of the boundary stratification are
  those of `σ`.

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

/-- An implicit atlas, viewed as an atlas with boundary, has the same homeomorphism from its zero
set over the empty index set onto the base. -/
theorem ImplicitAtlas.baseHomeomorph_toImplicitAtlasWithBoundary
    (𝒜 : ImplicitAtlas Γ E ρ T act X d) :
    𝒜.toImplicitAtlasWithBoundary.baseHomeomorph = 𝒜.baseHomeomorph :=
  congrArg ImplicitAtlas.Core.baseHomeomorph (ImplicitAtlas.toCore_toImplicitAtlasWithBoundary _)

/-- The inverse of the base homeomorphism of the boundary atlas, at a point `y` of `∂X`, is the
inverse of the base homeomorphism of `𝒜` at `y`, as points of `T ∅`. -/
theorem ImplicitAtlasWithBoundary.coe_baseHomeomorph_symm_boundaryAtlas
    (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (y : bd) :
    (𝒜.boundaryAtlas.baseHomeomorph.symm y : T ∅) = 𝒜.baseHomeomorph.symm y := by
  rw [Homeomorph.eq_symm_apply, ← ImplicitAtlasWithBoundary.coe_baseHomeomorph_boundaryAtlas,
    Homeomorph.apply_symm_apply]

namespace ImplicitAtlasWithBoundary.CellLikeStratification

variable {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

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
  -- The core of `𝒜.boundaryAtlas.toImplicitAtlasWithBoundary` is that of `𝒜.boundaryAtlas`
  -- (`ImplicitAtlas.toCore_toImplicitAtlasWithBoundary`), but its body is not exposed here.
  -- The zero sets depend on the core, so it is generalized and substituted.
  stratum_footprintMap := by
    generalize hC : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.toCore = C
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] at hC
    subst hC
    intro I J h x
    exact Subtype.ext <| by simp [σ.stratum_footprintMap]
  isCellLikeOn_regLocus := by
    generalize hC : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.toCore = C
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] at hC
    subst hC
    refine fun I ↦ isCellLikeOn_iff.2 fun t ↦ ?_
    have hY : 𝒜.regLocus I ∩ σ.stratum I ⁻¹' Iic t ⊆ 𝒜.boundary I := fun x hx ↦
      σ.mem_boundary_iff.2 (bdS.lower hx.2 t.property)
    convert (isCellLikeOn_iff.1 (σ.isCellLikeOn_regLocus I) t).preimage_subtypeVal hY
      using 1 <;>
    · ext x
      simp [← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
  exists_openPartialHomeomorph_stratum := by
    generalize hC : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.toCore = C
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] at hC
    subst hC
    intro I J h x hx
    simp only [regLocus_boundaryAtlas, mem_preimage, coe_footprintMap_boundaryAtlas] at hx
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
  simp [baseStratum_apply, coe_baseHomeomorph_symm_boundaryAtlas]

end ImplicitAtlasWithBoundary.CellLikeStratification

end TauCeti

end
