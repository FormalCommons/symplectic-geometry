/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Topology.Algebra.GroupAction.Transitive
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Manifold.GroupAction.HomogeneousOrbit
import TauCeti.Geometry.Manifold.Immersion.Diffeomorph

/-!
# Homogeneous spaces of transitive smooth actions

Let a finite-dimensional real Lie group `G` act smoothly on a Hausdorff manifold `M` without
boundary, and let `K` be a closed subgroup of `G` equal to the stabilizer of a point `x : M`. Give
`G ⧸ K` Tau Ceti's charts for the quotient by a closed subgroup
(`Subgroup.quotientChartedSpaceOfIsClosed`). Tau Ceti's `TauCeti.isImmersion_ofQuotientStabilizer`
makes the orbit map `[g] ↦ g • x` an immersion of `G ⧸ G_x`; this file shows that every
homeomorphism `G ⧸ K ≃ₜ M` of this form is a diffeomorphism, by comparing that immersion with the
identity of `M` (`Homeomorph.diffeomorphOfImmersions`). Allowing any `K` with `G_x = K`, rather
than `G_x` itself, lets a homogeneous space whose subgroup is given in another form, such as the
real orthogonal group in the unitary group, use the result without rewriting along `G_x = K`.

For a σ-compact group acting transitively, Tau Ceti's homeomorphism
`TauCeti.quotientStabilizerHomeomorphOfSigmaCompact G x : G ⧸ G_x ≃ₜ M` is of this form, so it is a
diffeomorphism.

## Main definitions and results

* `TauCeti.isImmersion_of_stabilizer_eq`: a map `G ⧸ K → M` sending `[g]` to `g • x`, where
  `G_x = K`, is an immersion.
* `Homeomorph.diffeomorphOfStabilizerEq`: a homeomorphism `G ⧸ K ≃ₜ M` sending `[g]` to `g • x`,
  where `G_x = K`, as a diffeomorphism.
* `TauCeti.quotientStabilizerDiffeomorphOfSigmaCompact`: for a transitive smooth action of a
  σ-compact Lie group, the diffeomorphism `G ⧸ G_x ≃ M` whose homeomorphism is
  `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact G x`
  (`TauCeti.quotientStabilizerDiffeomorphOfSigmaCompact_toHomeomorph`) and which sends `[g]` to
  `g • x` (`TauCeti.quotientStabilizerDiffeomorphOfSigmaCompact_mk`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Theorem 21.18 (homogeneous space characterization).
-/

public section

open Manifold MulAction
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

namespace TauCeti

/-- Let `K` be a closed subgroup of a finite-dimensional Lie group `G` acting smoothly on a
finite-dimensional Hausdorff manifold `M` without boundary,
equal to the stabilizer of `x : M`. Then a map `G ⧸ K → M` sending the coset of `g` to `g • x` is
an immersion, for the charts of `Subgroup.quotientChartedSpaceOfIsClosed` on `G ⧸ K`. -/
theorem isImmersion_of_stabilizer_eq {K : Subgroup G} (hK : IsClosed (K : Set G)) {x : M}
    (hKx : stabilizer G x = K) {f : G ⧸ K → M} (hf : ∀ g : G, f g = g • x) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    IsImmersion 𝓘(ℝ, Subgroup.QuotientModelSpace I K) I' ∞ f := by
  subst hKx
  have hf' : f = ofQuotientStabilizer G x := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H g => rw [hf, ofQuotientStabilizer_mk]
  exact hf' ▸ isImmersion_ofQuotientStabilizer hK

end TauCeti

namespace Homeomorph

variable {K : Subgroup G} (e : G ⧸ K ≃ₜ M) (hK : IsClosed (K : Set G)) {x : M}
  (hKx : stabilizer G x = K) (he : ∀ g : G, e g = g • x)

variable (I I') in
/-- Let `K` be a closed subgroup of a finite-dimensional Lie group `G` acting smoothly on a
finite-dimensional Hausdorff manifold `M` without boundary,
equal to the stabilizer of `x : M`. A homeomorphism `G ⧸ K ≃ₜ M` sending the coset of `g` to
`g • x` is a smooth diffeomorphism, for the charts of `Subgroup.quotientChartedSpaceOfIsClosed` on
`G ⧸ K`. -/
noncomputable def diffeomorphOfStabilizerEq :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I K) I' (G ⧸ K) M ∞ :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  e.diffeomorphOfImmersions (TauCeti.isImmersion_of_stabilizer_eq hK hKx he) IsImmersion.id
    (Function.id_comp _)

/-- The homeomorphism underlying `e.diffeomorphOfStabilizerEq I I' hK hKx he` is `e`. -/
theorem diffeomorphOfStabilizerEq_toHomeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    (e.diffeomorphOfStabilizerEq I I' hK hKx he).toHomeomorph = e :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  diffeomorphOfImmersions_toHomeomorph _ _ _ _

/-- The diffeomorphism `e.diffeomorphOfStabilizerEq I I' hK hKx he` acts as `e`. -/
@[simp]
theorem diffeomorphOfStabilizerEq_apply (q : G ⧸ K) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    e.diffeomorphOfStabilizerEq I I' hK hKx he q = e q :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  diffeomorphOfImmersions_apply _ _ _ _ _

/-- The inverse of `e.diffeomorphOfStabilizerEq I I' hK hKx he` acts as `e.symm`. -/
@[simp]
theorem diffeomorphOfStabilizerEq_symm_apply (y : M) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    (e.diffeomorphOfStabilizerEq I I' hK hKx he).symm y = e.symm y :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
  diffeomorphOfImmersions_symm_apply _ _ _ _ _

end Homeomorph

namespace TauCeti

variable [SigmaCompactSpace G] [IsPretransitive G M] {x : M}

variable (I I') in
/-- **A transitive smooth action identifies `G ⧸ G_x` with `M`.** For a smooth transitive action
of a σ-compact finite-dimensional Lie group `G` on a Hausdorff manifold `M` without boundary, the
map `[g] ↦ g • x` is a diffeomorphism from the homogeneous space `G ⧸ G_x`, with the charts of
`Subgroup.quotientChartedSpaceOfIsClosed`, onto `M`. The stabilizer of a point of a Hausdorff
manifold is always closed (`TauCeti.isClosed_stabilizer`); the closedness proof `hx` only selects
the charts. -/
noncomputable def quotientStabilizerDiffeomorphOfSigmaCompact
    (hx : IsClosed (stabilizer G x : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hx
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I (stabilizer G x)) I'
      (G ⧸ stabilizer G x) M ∞ :=
  letI := topologicalGroup_of_lieGroup I ∞ (G := G)
  letI : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  letI : LocallyCompactSpace M := locallyCompact_of_finiteDimensional I'
  (quotientStabilizerHomeomorphOfSigmaCompact G x).diffeomorphOfStabilizerEq I I' hx rfl
    (quotientStabilizerHomeomorphOfSigmaCompact_mk G x)

/-- The homeomorphism underlying `quotientStabilizerDiffeomorphOfSigmaCompact I I' hx` is
`TauCeti.quotientStabilizerHomeomorphOfSigmaCompact G x`. -/
theorem quotientStabilizerDiffeomorphOfSigmaCompact_toHomeomorph [IsTopologicalGroup G]
    [ContinuousSMul G M] [BaireSpace M] (hx : IsClosed (stabilizer G x : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hx
    (quotientStabilizerDiffeomorphOfSigmaCompact I I' hx).toHomeomorph =
      quotientStabilizerHomeomorphOfSigmaCompact G x :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I hx
  Homeomorph.diffeomorphOfStabilizerEq_toHomeomorph _ _ _ _

/-- The diffeomorphism `quotientStabilizerDiffeomorphOfSigmaCompact I I' hx` sends the coset of
`g` to `g • x`. -/
@[simp]
theorem quotientStabilizerDiffeomorphOfSigmaCompact_mk (hx : IsClosed (stabilizer G x : Set G))
    (g : G) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hx
    quotientStabilizerDiffeomorphOfSigmaCompact I I' hx g = g • x := by
  let := Subgroup.quotientChartedSpaceOfIsClosed I hx
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : LocallyCompactSpace M := locallyCompact_of_finiteDimensional I'
  rw [← Diffeomorph.coe_toHomeomorph, quotientStabilizerDiffeomorphOfSigmaCompact_toHomeomorph,
    quotientStabilizerHomeomorphOfSigmaCompact_mk]

end TauCeti

end
