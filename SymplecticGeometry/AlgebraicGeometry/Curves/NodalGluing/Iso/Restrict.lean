/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Restrict
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Sigma
import SymplecticGeometry.Data.Sigma.Basic

/-!
# The restriction of an isomorphism of nodal curves to a set of components

Let `e` be an isomorphism of nodal curves presented by flag-pair data `d` and `d'`, with
connected components, and let `S` and `S'` be sets of components of `d` and `d'` such that the
component map `e.vertexEquiv` carries `S` onto `S'`. Then `e` restricts to an isomorphism
`e.restrict S S' hS` of the restricted curves `d.restrict S` and `d'.restrict S'`
(`TauCeti.NodalGluing.FlagPairData.restrict`): it acts on each component of `S` as `e` does
(`TauCeti.NodalGluing.Iso.componentDiffeomorph`), and two points of components of `S` are glued
by the restriction exactly when they are glued in `d`, as their images are in `d'`. The
restriction of the identity is the identity, and the restriction of an inverse or of a composite
is the inverse or the composite of the restrictions.

The construction and the first lemmas follow those of `TauCeti.NodalGluing.Iso.deleteComponent`
(`SymplecticGeometry/AlgebraicGeometry/Curves/NodalGluing/ContractionStep.lean`), with a set of
components carried onto a set of components in place of the complement of one component.

## Main definitions

* `TauCeti.NodalGluing.Iso.restrict`: the restriction of an isomorphism to a set of components
  that it carries onto a set of components.

## Main results

* `TauCeti.NodalGluing.Iso.sigmaMap_restrict_apply`: the restriction acts as the isomorphism on
  the points of the components of `S`.
* `TauCeti.NodalGluing.Iso.coe_vertexEquiv_restrict_apply`: it carries a component of `S` to its
  image under `e`.
* `TauCeti.NodalGluing.Iso.restrict_refl`, `TauCeti.NodalGluing.Iso.restrict_symm` and
  `TauCeti.NodalGluing.Iso.restrict_trans`: restriction respects identities, inverses and
  composites.

## References

* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for isomorphisms of nodal curves.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.NodalGluing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, ConnectedSpace (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)] [∀ i, ConnectedSpace (X' i)]
  {ι'' Flag'' : Type*} {X'' : ι'' → Type*} [∀ i, TopologicalSpace (X'' i)]
  [∀ i, ChartedSpace H (X'' i)] [∀ i, ConnectedSpace (X'' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'} {d'' : FlagPairData ι'' Flag'' X''}

namespace Iso

variable (e : Iso I n d d') (S : Set ι) (S' : Set ι') (hS : ∀ i, i ∈ S ↔ e.vertexEquiv i ∈ S')

/-- The diffeomorphism of the disjoint unions of the components of `S` and of those of `S'`, along
the restricted component map, acting on each component by `Iso.componentDiffeomorph`. A step of
`Iso.restrict`. -/
private def restrictDiffeomorph :
    (Σ i : S, X i) ≃ₘ^n⟮I, I⟯ Σ j : S', X' j :=
  Diffeomorph.sigmaCongr (e.vertexEquiv.subtypeEquiv hS) fun i ↦ e.componentDiffeomorph i

/-- The diffeomorphism `restrictDiffeomorph` acts as the isomorphism, on the points of the
components of `S`. -/
private theorem sigmaMap_restrictDiffeomorph_apply (x : Σ i : S, X i) :
    Sigma.map Subtype.val (fun _ ↦ id) (restrictDiffeomorph e S S' hS x) =
      e (Sigma.map Subtype.val (fun _ ↦ id) x) := by
  obtain ⟨i, y⟩ := x
  rw [restrictDiffeomorph, Diffeomorph.sigmaMap_sigmaCongr_subtypeEquiv_apply,
    mk_componentDiffeomorph_apply, Sigma.map_mk, id_eq]

/-- **The restriction of an isomorphism to a set of components.** An isomorphism `e` whose
component map carries `S` onto `S'` restricts to an isomorphism of the curves made of the
components of `S` and of `S'` and the nodes between them, `FlagPairData.restrict`. -/
def restrict : Iso I n (d.restrict S) (d'.restrict S') where
  toDiffeomorph := restrictDiffeomorph e S S' hS
  flagRel_apply_iff' x y := by
    rw [flagRel_restrict_iff, flagRel_restrict_iff, ← e.flagRel_apply_iff,
      sigmaMap_restrictDiffeomorph_apply, sigmaMap_restrictDiffeomorph_apply]

/-- **The restriction acts as the isomorphism**, on the points of the components of `S`. -/
@[simp]
theorem sigmaMap_restrict_apply (x : Σ i : S, X i) :
    Sigma.map Subtype.val (fun _ ↦ id) (e.restrict S S' hS x) =
      e (Sigma.map Subtype.val (fun _ ↦ id) x) :=
  sigmaMap_restrictDiffeomorph_apply e S S' hS x

/-- The restriction sends the point `z` of the component `i` of `S` to the point
`e.componentDiffeomorph i z` of the component `e.vertexEquiv i` of `S'`. -/
theorem restrict_apply_mk (i : S) (z : X i) :
    e.restrict S S' hS ⟨i, z⟩ =
      ⟨⟨e.vertexEquiv i, (hS i).1 i.property⟩, e.componentDiffeomorph i z⟩ :=
  Diffeomorph.sigmaCongr_apply _ _ _

/-- The restriction sends `x` to `y` exactly when the isomorphism sends `x` to `y`, as points of
the whole normalizations. -/
theorem restrict_apply_eq_iff (x : Σ i : S, X i) (y : Σ j : S', X' j) :
    e.restrict S S' hS x = y ↔
      e (Sigma.map Subtype.val (fun _ ↦ id) x) = Sigma.map Subtype.val (fun _ ↦ id) y := by
  rw [← e.sigmaMap_restrict_apply S S' hS, Sigma.map_val_injective.eq_iff]

/-- The restriction carries a component of `S` to its image under the isomorphism. -/
@[simp]
theorem coe_vertexEquiv_restrict_apply (i : S) :
    ((e.restrict S S' hS).vertexEquiv i : ι') = e.vertexEquiv i := by
  have h :=
    congrArg Sigma.fst (e.sigmaMap_restrict_apply S S' hS ⟨i, Classical.arbitrary (X i)⟩)
  simp only [Sigma.map, fst_apply] at h
  exact h

variable (I n d) in
/-- **The restriction of the identity is the identity.** -/
@[simp]
theorem restrict_refl (S : Set ι) :
    (Iso.refl I n d).restrict S S (fun _ ↦ by rw [vertexEquiv_refl, Equiv.refl_apply]) =
      Iso.refl I n (d.restrict S) :=
  ext fun x ↦ by rw [restrict_apply_eq_iff, refl_apply, refl_apply]

/-- **The restriction of an inverse is the inverse of the restriction.** -/
@[simp]
theorem restrict_symm (hS : ∀ j, j ∈ S' ↔ e.symm.vertexEquiv j ∈ S) :
    e.symm.restrict S' S hS =
      (e.restrict S S' fun i ↦ by rw [hS, vertexEquiv_symm, Equiv.symm_apply_apply]).symm :=
  ext fun y ↦ by
    rw [eq_comm, symm_apply_eq, eq_comm, restrict_apply_eq_iff, sigmaMap_restrict_apply,
      apply_symm_apply]

/-- **The restriction of a composite is the composite of the restrictions.** -/
theorem restrict_trans (e' : Iso I n d' d'') (S'' : Set ι'')
    (hS' : ∀ j, j ∈ S' ↔ e'.vertexEquiv j ∈ S'') :
    (e.trans e').restrict S S'' (fun i ↦ by rw [hS, hS', vertexEquiv_trans, Equiv.trans_apply]) =
      (e.restrict S S' hS).trans (e'.restrict S' S'' hS') :=
  ext fun x ↦ by
    rw [restrict_apply_eq_iff, trans_apply, trans_apply, sigmaMap_restrict_apply,
      sigmaMap_restrict_apply]

end Iso

end TauCeti.NodalGluing

end
