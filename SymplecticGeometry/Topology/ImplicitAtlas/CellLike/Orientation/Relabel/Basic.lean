/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.Coboundary
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Relabel.Footprint

/-!
# Orientation data of a relabelled cell-like stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`, `o`
orientation data of `σ` over `k`, `f : A' ↪ A` an embedding whose footprints cover `X`, and
`σ.relabel f hf` the relabelled stratification of `𝒜.relabel f hf`. The strata, their
dimensions and their lines do not change under the relabelling, so `o` gives orientation data of
`σ.relabel f hf` with the same lines and coboundaries:

* `CellLikeStratification.Orientation.relabel o f hf`: the orientation data of `σ.relabel f hf`
  whose line of `s` is `o.line s`, whose coboundaries are those of `o`, and whose isomorphism of
  condition 3 at `I ⊆ A'` and `s` is `o.relabelNormalIso f hf I s`, built from
  `o.normalIso (I.map f) s` (`CellLike/Orientation/Relabel/NormalIso.lean`). Its fields are
  `isHom_relabelNormalIso_hom`, `normalIso_footprintMap_relabelNormalIso`
  (`CellLike/Orientation/Relabel/Footprint.lean`) and `normalIso_coboundary_relabelNormalIso`
  (`CellLike/Orientation/Relabel/Coboundary.lean`).
* `relabel_line`, `relabel_coboundary` and `relabel_normalIso` say what its data are.

The definition and its lemmas follow those of `Orientation.restrict` for the restriction to a
closed stratum (`CellLike/Restrict/NormalIsoFootprint.lean`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §5.2 (subatlases)
  and §6.1 (Definition 6.1.6).
-/

public section

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k] {A' : Type u} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = Set.univ)

namespace Orientation

variable (o : σ.Orientation k)

/-- **The orientation data of a relabelled stratification.** Orientation data `o` of `σ` over `k`
give orientation data over `k` of the relabelled stratification `σ.relabel f hf` of
`𝒜.relabel f hf`: the lines and coboundaries are those of `o`, and condition 3 at a finite
`I ⊆ A'` and a stratum `s` is `o.relabelNormalIso f hf I s`, that is `o.normalIso (I.map f) s`
carried over to the regular locus and the closed stratum of the relabelled atlas at `I`. -/
@[expose]
noncomputable def relabel : (σ.relabel f hf).Orientation k where
  line := o.line
  coboundary := o.coboundary
  normalIso I s := o.relabelNormalIso f hf I s
  normalIso_isHom I s := o.isHom_relabelNormalIso_hom f hf I s
  normalIso_footprintMap h s := o.normalIso_footprintMap_relabelNormalIso f hf h s
  normalIso_coboundary I _ _ hst hdim := o.normalIso_coboundary_relabelNormalIso f hf I hst hdim

/-- The line of a stratum `s` in the relabelled orientation data is the line `o_s` of `o`. -/
@[simp]
theorem relabel_line (s : S) : (o.relabel f hf).line s = o.line s :=
  (rfl)

/-- The coboundaries of the relabelled orientation data are those of `o`. -/
@[simp]
theorem relabel_coboundary {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    (o.relabel f hf).coboundary hst hdim = o.coboundary hst hdim :=
  (rfl)

/-- Condition 3 of the relabelled orientation data at `I` and `s` is
`o.relabelNormalIso f hf I s`. -/
-- Stated at the type of the right side: the type of the left side is written with
-- `(o.relabel f hf).line s`, which is `o.line s` only up to unfolding `Orientation.relabel`, and
-- `simp` needs the two types to agree reducibly to close the goal.
@[simp]
theorem relabel_normalIso (I : Finset A') (s : S) :
    Eq (α := type_of% (o.relabelNormalIso f hf I s))
      ((o.relabel f hf).normalIso I s) (o.relabelNormalIso f hf I s) :=
  (rfl)

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
