/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso.Coboundary
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Footprint.Compatibility
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Equivariant

/-!
# The orientation data of the boundary stratification

Let `o` be orientation data over `k` of a cell-like stratification `σ` of an implicit atlas with
boundary `𝒜` by `(S, ∂S)`, and `σ.boundaryStratification` the stratification of the boundary
atlas `𝒜.boundaryAtlas` by the boundary faces `∂S` (`CellLike/Boundary/Basic.lean`). This file
puts together the orientation data `Orientation.boundary o` of `σ.boundaryStratification`: the
line of a boundary face `s` is the line `o_s` of `o`, the coboundaries are those of `o`, and
condition 3 at `I` and `s` is `o.boundaryNormalIso I s` (`CellLike/Boundary/NormalIso/Basic.lean`).
The fields are proved in the files that build these isomorphisms: `isHom_boundaryNormalIso_hom`,
`boundaryNormalIso_footprintMap` (`CellLike/Boundary/Footprint/Compatibility.lean`) and
`boundaryNormalIso_coboundary` (`CellLike/Boundary/NormalIso/Coboundary.lean`).

Pardon's boundary data tensor each line with `o_ℝ` (Definition 6.1.6). The lines of the library
carry no parity, and the normal direction of `∂X` in `X` is accounted for inside
`boundaryNormalIso`, so the lines here are the `o_s` themselves; `ERRATA.md` compares the two
conventions, sign included.

The assembly follows `Orientation.restrict` (`CellLike/Restrict/NormalIsoFootprint.lean`), with
its lemmas `restrict_line`, `restrict_coboundary` and `restrict_normalIso`.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation.boundary`: the
  orientation data of `σ.boundaryStratification`.

## Main results

* `Orientation.boundary_line`, `Orientation.boundary_coboundary` and
  `Orientation.boundary_normalIso`: the lines, coboundaries and isomorphisms of condition 3 of
  `o.boundary`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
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
  {k : Type u} [CommRing k]

namespace Orientation

variable (o : σ.Orientation k)

/-- **The orientation data of the boundary.** Orientation data `o` of `σ` over `k` give
orientation data over `k` of the stratification `σ.boundaryStratification` of the boundary atlas
by the boundary faces: the line of a boundary face `s` is the line `o_s` of `o`, the coboundaries
are those of `o`, and condition 3 at `I` and `s` is `o.boundaryNormalIso I s`, which carries
`o.normalIso I s` to the regular locus of the boundary atlas through the boundary map of the
orientation sheaf of `X_I^reg`, with the sign `(-1)^(∑ α ∈ I, dim E_α)`. Pardon's boundary lines
are `o_s ⊗ o_ℝ` (Definition 6.1.6); here they are `o_s`, as the lines of the library carry no
parity and the normal direction is accounted for in `boundaryNormalIso`.

Milestone: *Implicit atlas with cell-like stratification* (`M6EWJ`, `6DN98@1`), the orientation
lines of the restriction of the atlas to `∂X`. -/
@[expose]
noncomputable def boundary : σ.boundaryStratification.Orientation k where
  line s := o.line s
  coboundary hst hdim := o.coboundary (Subtype.coe_lt_coe.2 hst) hdim
  normalIso I s := o.boundaryNormalIso I s
  normalIso_isHom I s :=
    (IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff _ _ _).2
      (o.isHom_boundaryNormalIso_hom I s)
  normalIso_footprintMap h s := o.boundaryNormalIso_footprintMap h s
  normalIso_coboundary I _ _ hst hdim := o.boundaryNormalIso_coboundary I hst hdim

/-- The line of a boundary face `s` in the boundary data of `o` is the line `o_s` of `o`. -/
@[simp]
theorem boundary_line (s : bdS) : o.boundary.line s = o.line s :=
  (rfl)

/-- The coboundaries of the boundary data of `o` are those of `o`. -/
@[simp]
theorem boundary_coboundary {s t : bdS} (hst : s < t) (hdim : dim t = dim s + 1) :
    o.boundary.coboundary hst hdim = o.coboundary (Subtype.coe_lt_coe.2 hst) hdim :=
  (rfl)

/-- Condition 3 of the boundary data of `o` at `I` and a boundary face `s` is
`o.boundaryNormalIso I s`. -/
-- Stated at the type of the right side: the type of the left side is written with
-- `o.boundary.line s`, which is `o.line s` only up to unfolding `Orientation.boundary`, and
-- `simp` needs the two types to agree reducibly to close the goal.
@[simp]
theorem boundary_normalIso (I : Finset A) (s : bdS) :
    Eq (α := type_of% (o.boundaryNormalIso I s)) (o.boundary.normalIso I s)
      (o.boundaryNormalIso I s) :=
  (rfl)

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
