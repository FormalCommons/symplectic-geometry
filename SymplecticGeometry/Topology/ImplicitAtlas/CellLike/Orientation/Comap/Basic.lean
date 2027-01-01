/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.Coboundary
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Comap.Footprint

/-!
# Orientation data of a cell-like stratification along a change of poset

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a poset `S`, `o`
orientation data of `σ` over `k`, `e : S' ≃o S` an order isomorphism with `dim ∘ e = dim'` and
`e ⁻¹' bdS = bdS'`, and `σ.comap e hdim hbdS` the stratification of the same atlas by `S'`
(`CellLike/Comap.lean`). Then `o` gives orientation data of `σ.comap e hdim hbdS`:

* `CellLikeStratification.Orientation.comap o e hdim hbdS`: the orientation data of
  `σ.comap e hdim hbdS` whose line of `s'` is `o.line (e s')`, whose coboundary at `s' < t'` is
  the coboundary of `o` at `e s' < e t'`, and whose isomorphism of condition 3 at `I` and `s'` is
  `o.comapNormalIso e hdim hbdS I s'` (`CellLike/Orientation/Comap/NormalIso.lean`). Its fields
  are `isHom_comapNormalIso_hom`, `normalIso_footprintMap_comapNormalIso`
  (`CellLike/Orientation/Comap/Footprint.lean`) and `normalIso_coboundary_comapNormalIso`
  (`CellLike/Orientation/Comap/Coboundary.lean`).
* `comap_line`, `comap_coboundary` and `comap_normalIso` say what its data are.

The definition and its lemmas follow `Orientation.relabel`
(`CellLike/Orientation/Relabel/Basic.lean`) for the relabelled stratification.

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
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S S' : Type*} [Preorder S] [Preorder S']
  {dim : S → ℤ} {dim' : S' → ℤ} {bdS : LowerSet S} {bdS' : LowerSet S'}
  {σ : 𝒜.CellLikeStratification S dim bdS} {k : Type u} [CommRing k]
  (e : S' ≃o S) (hdim : ∀ s', dim (e s') = dim' s') (hbdS : e ⁻¹' (bdS : Set S) = bdS')

namespace Orientation

variable (o : σ.Orientation k)

/-- **The orientation data of a stratification with its poset changed.** Orientation data `o` of
`σ` over `k` give orientation data over `k` of the stratification `σ.comap e hdim hbdS` by `S'`:
the line of `s'` is `o.line (e s')`, the coboundary at `s' < t'` is that of `o` at `e s' < e t'`,
and condition 3 at a finite `I ⊆ A` and `s'` is `o.comapNormalIso e hdim hbdS I s'`, that is
`o.normalIso I (e s')` carried over to the closed stratum of `s'` of `σ.comap e hdim hbdS`. -/
@[expose]
noncomputable def comap : (σ.comap e hdim hbdS).Orientation k where
  line s' := o.line (e s')
  invertible_line s' := o.invertible_line (e s')
  coboundary hst hst1 := o.coboundary (e.strictMono hst) (by rw [hdim, hdim, hst1])
  normalIso I s' := o.comapNormalIso e hdim hbdS I s'
  normalIso_isHom I s' := o.isHom_comapNormalIso_hom e hdim hbdS I s'
  normalIso_footprintMap h s' := o.normalIso_footprintMap_comapNormalIso e hdim hbdS h s'
  normalIso_coboundary I _ _ hst hst1 :=
    o.normalIso_coboundary_comapNormalIso e hdim hbdS I hst hst1

/-- The line of a stratum `s'` in the orientation data along `e` is the line `o_(e s')` of
`o`. -/
@[simp]
theorem comap_line (s' : S') : (o.comap e hdim hbdS).line s' = o.line (e s') :=
  (rfl)

/-- The coboundary at `s' < t'` of the orientation data along `e` is the coboundary of `o` at
`e s' < e t'`. -/
@[simp]
theorem comap_coboundary {s' t' : S'} (hst : s' < t') (hst1 : dim' t' = dim' s' + 1) :
    (o.comap e hdim hbdS).coboundary hst hst1 =
      o.coboundary (e.strictMono hst) (by rw [hdim, hdim, hst1]) :=
  (rfl)

/-- Condition 3 of the orientation data along `e` at `I` and `s'` is
`o.comapNormalIso e hdim hbdS I s'`. -/
-- Stated at the type of the right side: the type of the left side is written with
-- `(o.comap e hdim hbdS).line s'`, which is `o.line (e s')` only up to unfolding
-- `Orientation.comap`, and `simp` needs the two types to agree reducibly to close the goal.
@[simp]
theorem comap_normalIso (I : Finset A) (s' : S') :
    Eq (α := type_of% (o.comapNormalIso e hdim hbdS I s'))
      ((o.comap e hdim hbdS).normalIso I s') (o.comapNormalIso e hdim hbdS I s') :=
  (rfl)

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
