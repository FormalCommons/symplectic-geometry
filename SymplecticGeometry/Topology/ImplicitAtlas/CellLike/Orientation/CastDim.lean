/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.CastDim
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
public import SymplecticGeometry.Algebra.Category.ModuleCat.Basis
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic

/-!
# Orientation data under a change of the dimension

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d`, `o` orientation data of `σ` over `k` (`CellLikeStratification.Orientation`, Pardon,
Definition 6.1.6), and `h : d = d'`. The stratification `σ.castDim h` of `𝒜.castDim h`
(`CellLike/CastDim.lean`) has the strata maps of `σ`, but the dimensions `regLocusDim` of its
regular loci, which fix the models of their orientation sheaves, agree with those of `𝒜` only
up to a propositional equality (`regLocusDim_castDim`). So, unlike `Orientation.transport`, the
isomorphisms `normalIso I s` of `o` are not by definition those of the new data: they are moved
along `h` by `subst`.

## Main definitions

* `Orientation.castDim o h`: the orientation data of `σ.castDim h`, with the lines and
  coboundaries of `o`.

## Main results

* `Orientation.line_castDim`, `Orientation.coboundary_castDim`: the lines and coboundaries are
  those of `o`.
* `Orientation.normalIso_castDim`: `normalIso I s` of the new data is that of `o`, between the
  identifications `eqToIso` of the sheaves that the equality `h` gives.
* `Orientation.castDim_rfl`, `Orientation.castDim_castDim`: the change along `rfl` gives `o`, and
  two changes compose.
* `Orientation.castDim_normalIso_eq_of_normalIso_eq`, `Orientation.exists_castDim_normalIso_eq`:
  the model condition at a stratum `t` with `dim t = d` carries over to the new data, at `t` with
  `dim t = d'`, in the forms of `Orientation.relabel_normalIso_eq_of_normalIso_map_eq` and
  `Orientation.exists_relabel_normalIso_eq`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed TopCat SymplecticGeometry TensorProduct

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d d' d'' : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k] (o : σ.Orientation k)

/-- The **change of the dimension of orientation data** along `h : d = d'`: the orientation data
of `σ.castDim h` with the lines and coboundaries of `o`, and with the isomorphisms
`normalIso I s` and the three conditions of `o` moved along `h`. -/
@[expose] def castDim (h : d = d') : (σ.castDim h).Orientation k where
  line := o.line
  coboundary := o.coboundary
  normalIso I s := by
    subst h
    exact o.normalIso I s
  normalIso_isHom I s := by
    subst h
    exact o.normalIso_isHom I s
  normalIso_footprintMap hIJ s := by
    subst h
    exact o.normalIso_footprintMap hIJ s
  normalIso_coboundary I s t hst hdim := by
    subst h
    exact o.normalIso_coboundary I hst hdim

variable (h : d = d')

/-- The lines of `o.castDim h` are those of `o`. -/
@[simp]
theorem line_castDim : (o.castDim h).line = o.line :=
  (rfl)

/-- The coboundaries of `o.castDim h` are those of `o`. -/
@[simp]
theorem coboundary_castDim {s t : S} (hst : s < t) (hdim : dim t = dim s + 1) :
    (o.castDim h).coboundary hst hdim = o.coboundary hst hdim :=
  (rfl)

/-- The isomorphism `normalIso I s` of `o.castDim h` is that of `o`, preceded and followed by the
identifications `eqToIso` of the sheaves of the two atlases that `h` gives: those of the
orientation sheaves of the regular loci, whose models `regLocusDim` agree only through `h`, and of
the orientation sheaves of the closed strata. -/
theorem normalIso_castDim (I : Finset A) (s : S) :
    (o.castDim h).normalIso I s =
      eqToIso (by subst h; rfl) ≪≫ o.normalIso I s ≪≫ eqToIso (by subst h; rfl) := by
  subst h
  -- Along `rfl`, the two sides have the same type and the two `eqToIso`s are identities only
  -- after unfolding `castDim`, which no rewrite does; `exact` checks the statement up to that.
  exact ((CategoryTheory.Iso.refl_trans _).trans (CategoryTheory.Iso.trans_refl _)).symm

/-- The change of dimension along `rfl` gives the same orientation data. -/
@[simp]
theorem castDim_rfl : o.castDim rfl = o :=
  (rfl)

/-- Changing the dimension along `h : d = d'` and then along `h' : d' = d''` is changing it along
`h.trans h'`. -/
@[simp]
theorem castDim_castDim (h' : d' = d'') : (o.castDim h).castDim h' = o.castDim (h.trans h') := by
  subst h h'
  rfl

/-- **The model condition at a stratum of full dimension, for one generator.** Let `t` be a
stratum with `dim t = d`, `b` a generator of its line and `I` a finite index set. If
`o.normalIso I t` is the evaluation at `1 ⊗ b ()` followed by `regStratumIicOrientationIso` of
`σ`, then `(o.castDim h).normalIso I t` is the evaluation at `1 ⊗ b ()` followed by
`regStratumIicOrientationIso` of `σ.castDim h`, for the stratum `t` with `dim t = d'`. -/
theorem castDim_normalIso_eq_of_normalIso_eq {t : S} (hdim : dim t = d)
    (b : Module.Basis Unit ℤ (o.line t)) (I : Finset A)
    (hb : o.normalIso I t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (b.baseChangeIsoSelf k)).app _ ≪≫
        σ.regStratumIicOrientationIso I k hdim) :
    (o.castDim h).normalIso I t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (b.baseChangeIsoSelf k)).app _ ≪≫
        (σ.castDim h).regStratumIicOrientationIso I k (hdim.trans h) := by
  subst h
  exact hb

/-- **The model condition at a stratum of full dimension carries over to the new dimension.** If
some generator `b` of the line of a stratum `t` with `dim t = d` makes `o.normalIso I t` the model
isomorphism for every finite `I`, then the same generator does so for `o.castDim h`, at the
stratum `t` with `dim t = d'`. -/
theorem exists_castDim_normalIso_eq {t : S} (hdim : dim t = d)
    (hex : ∃ b : Module.Basis Unit ℤ (o.line t), ∀ I, o.normalIso I t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (b.baseChangeIsoSelf k)).app _ ≪≫
        σ.regStratumIicOrientationIso I k hdim) :
    ∃ b : Module.Basis Unit ℤ ((o.castDim h).line t), ∀ I,
      (o.castDim h).normalIso I t =
        (Sheaf.sheafComposeIhomIsoOfIsoUnit (b.baseChangeIsoSelf k)).app _ ≪≫
          (σ.castDim h).regStratumIicOrientationIso I k (hdim.trans h) :=
  hex.imp fun b hb I ↦ o.castDim_normalIso_eq_of_normalIso_eq h hdim b I (hb I)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

end
