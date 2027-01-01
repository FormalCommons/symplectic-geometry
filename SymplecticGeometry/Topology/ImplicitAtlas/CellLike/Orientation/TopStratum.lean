/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
public import SymplecticGeometry.Algebra.Category.ModuleCat.Basis
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Basic

/-!
# Orientation data that are the model at a stratum of full dimension

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d`, `o` orientation data of `σ` over `k` (`CellLikeStratification.Orientation`, Pardon,
Definition 6.1.6), and `t` a stratum with `dim t = d`. Then the closed stratum `Y_I^t` of each
regular locus `X_I^reg` has full dimension, and `regStratumIicOrientationIso` identifies the
inverse image `j^* o_(X_I^reg)` of the orientation sheaf of the regular locus with the
orientation sheaf `o_(Y_I^t)`. A generator `b` of the rank-one line `o_t` identifies `k ⊗ o_t`
with `k` (`Module.Basis.baseChangeIsoSelf`), hence the twist `Hom(k ⊗ o_t, j^* o_(X_I^reg))` with
`j^* o_(X_I^reg)`, by evaluation at `1 ⊗ b ()`.

## Main definitions

* `Orientation.IsModelAt o hdim`: for some generator `b` of `o_t`, every isomorphism
  `o.normalIso I t` is the evaluation at `1 ⊗ b ()` followed by `regStratumIicOrientationIso`.
  The atlases of a flow category diagram ask this at the top stratum (the field
  `FlowCategoryDiagram.ImplicitAtlas.orientation_model`); it passes to relabelled data
  (`Orientation.IsModelAt.relabel`), along a change of poset (`Orientation.IsModelAt.comap`) and
  along a change of the dimension (`Orientation.IsModelAt.castDim`), and it holds for transported
  data exactly when it holds for the original ones (`Orientation.isModelAt_transport_iff`).

## Main results

* `Orientation.isModelAt_iff`: the predicate, written out.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6.
-/

public section

open CategoryTheory TopCat

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]

/-- **Orientation data that are the model at a stratum of full dimension.** For a stratum `t` with
`dim t = d`, the line `o.line t` has a generator `b` such that, for every finite `I`, the
isomorphism `o.normalIso I t` is the identification of `Hom(k ⊗ o_t, j^* o_(X_I^reg))` with
`j^* o_(X_I^reg)` by evaluation at `1 ⊗ b ()`, followed by `regStratumIicOrientationIso`. -/
def IsModelAt (o : σ.Orientation k) {t : S} (hdim : dim t = d) : Prop :=
  ∃ b : Module.Basis Unit ℤ (o.line t), ∀ I, o.normalIso I t =
    (Sheaf.sheafComposeIhomIsoOfIsoUnit (b.baseChangeIsoSelf k)).app _ ≪≫
      σ.regStratumIicOrientationIso I k hdim

/-- `IsModelAt`, written out: a generator `b` of `o.line t` for which every `o.normalIso I t` is
the evaluation at `1 ⊗ b ()` followed by `regStratumIicOrientationIso`. -/
theorem isModelAt_iff (o : σ.Orientation k) {t : S} (hdim : dim t = d) :
    o.IsModelAt hdim ↔ ∃ b : Module.Basis Unit ℤ (o.line t), ∀ I, o.normalIso I t =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit (b.baseChangeIsoSelf k)).app _ ≪≫
        σ.regStratumIicOrientationIso I k hdim :=
  Iff.rfl

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

end
