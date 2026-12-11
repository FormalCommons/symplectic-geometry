/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChangeOfModel
public import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Local orientations of a smooth orientation

Tau Ceti's `TauCeti.Manifold.Orientation.toHomologicalOrientation` turns an orientation `o` of a
`C¹` manifold `M` with a boundaryless model `I` into a homological orientation, whose local
orientation at `x` is read in the preferred chart at `x`. This file reads it in an arbitrary chart
`χ` at `x` with values in a real inner product space `F`: if `D` is the derivative at `x` of `χ`
read in the extended preferred chart, then the local orientation of `o` at `x` is the one that `χ`
selects for the image of the tangent orientation of `o` at `x` under `D`. For a constant
orientation of an inner product space, the preferred chart is the identity.

It also shows that a continuous map `f : M → N` that preserves orientation at `x`, the only point
of its fibre, carries the local orientation of `o` at `x` to that of `o'` at `f x`, through the
map that `f` itself induces on local homology.

## Main results

* `TauCeti.Manifold.Orientation.toHomologicalOrientation_apply_eq_localOrientationOfOrientedChart`.
* `TauCeti.Manifold.Orientation.toHomologicalOrientation_model_apply`: the local orientations of
  a constant orientation of an inner product space are those of the identity chart.
* `TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation_eq_orientationSign_smul`
  says that a map with invertible derivative carries a local orientation to its orientation sign
  times a local orientation.
* `TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation`: orientation-preserving
  maps carry local orientations to local orientations.
* `TauCeti.Manifold.Orientation.comap_changeModel_toHomologicalOrientation`,
  `TauCeti.Manifold.Orientation.comap_toHomologicalOrientation`: along an orientation-preserving
  open embedding, the homological orientation of a smooth orientation pulls back to that of the
  source; in the first, the target may be modelled on another space, through
  `TauCeti.HomologicalOrientation.changeModel`.

## Implementation notes

The proof of the first result is the change of chart of Tau Ceti's
`TauCeti.complexHomologicalOrientation_apply_of_mem_maximalAtlas`: it compares `χ` with the
preferred chart followed by `D`
(`TauCeti.localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph`)
by `OpenPartialHomeomorph.coe_localOrientationOfOrientedChart_eq_sign_det_smul`, for a transition
map whose derivative is the identity.

The proof of
`TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation_eq_orientationSign_smul`
reads Tau Ceti's `TauCeti.Manifold.Orientation.localIndex_toHomologicalOrientation`, the local
index as the orientation sign, on the whole source by
`TauCeti.HomologicalOrientation.localIndex_eq_iff_of_preimage_subset`,
from Tau Ceti's `TauCeti/AlgebraicTopology/Singular/LocalHomology/LocalIndex.lean`.

The proof of `TauCeti.Manifold.Orientation.comap_changeModel_toHomologicalOrientation` opens as Tau
Ceti's `TauCeti.comap_complexHomologicalOrientation` does, reducing to local orientations
through `Topology.IsOpenEmbedding.localOrientationEquiv`.
-/

public section

universe w v

open Module
open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {M E F : Type w} {H : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [ChartedSpace E M]
  {n : ℕ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The local orientations of a smooth orientation, read in any chart.** Let `χ` be a chart of
`M` at `x` with values in an inner product space `F`, and `D` the derivative at `x` of `χ` read
in the extended preferred chart at `x`. Then the local orientation of `o` at `x` is the one
selected in `χ` by the image of the tangent orientation `o.orientationAt x` under `D`. -/
theorem toHomologicalOrientation_apply_eq_localOrientationOfOrientedChart
    (hE : finrank ℝ E = n + 1) (o : Manifold.Orientation I M (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1) (χ : OpenPartialHomeomorph M F) {x : M} (hx : x ∈ χ.source)
    (D : E ≃L[ℝ] F)
    (hD : HasFDerivAt (χ ∘ (extChartAt I x).symm) (D : E →L[ℝ] F) (extChartAt I x x))
    {ω : _root_.Orientation ℝ F (Fin (n + 1))}
    (hω : (o.orientationAt x).map (Fin (n + 1)) D.toLinearEquiv = ω) :
    o.toHomologicalOrientation hE x = χ.localOrientationOfOrientedChart hx ω hF := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  -- The preferred chart at `x` followed by `D`, in which `o` selects its local orientation.
  let φ := (chartAt H x).transHomeomorph (I.toHomeomorph.trans D.toHomeomorph)
  have hxφ : x ∈ φ.source := by simp [φ]
  -- The transition from `φ` to `χ` has derivative the identity at `φ x`.
  have hd : HasFDerivAt (χ ∘ φ.symm) (ContinuousLinearMap.id ℝ F) (φ x) := by
    have h1 : D.symm (φ x) = extChartAt I x x := by simp [φ]
    convert HasFDerivAt.comp (φ x) (h1.symm ▸ hD) D.symm.hasFDerivAt using 1
    · ext y
      simp [φ, extChartAt]
    · ext y
      simp
  rw [toHomologicalOrientation_apply,
    localOrientationOfManifoldOrientation_eq_localOrientationOfOrientedChart_transHomeomorph
      o hE x rfl D hF hxφ, hω]
  apply Subtype.ext
  rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart_eq_sign_det_smul _ _ φ χ hxφ hx
    hd (by simp), ContinuousLinearMap.det_id, sign_one, SignType.coe_one, one_smul]

section Model

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

/-- **The local orientations of a constant orientation of a model space.** The local orientation
at `x` of the constant orientation `model o _` of the inner product space `E` is the one that the
identity chart of `E` selects for `o`. -/
theorem toHomologicalOrientation_model_apply (o : _root_.Orientation ℝ E (Fin (n + 1)))
    (hι : Fintype.card (Fin (n + 1)) = finrank ℝ E) (hE : finrank ℝ E = n + 1) (x : E) :
    (model (I := 𝓘(ℝ, E)) o hι).toHomologicalOrientation hE x =
      (OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source x) o hE := by
  rw [toHomologicalOrientation_apply, localOrientationOfManifoldOrientation_eq,
    orientationAt_model]
  simp only [chartAt_self_eq]

end Model

section LocalHomologyMap

variable {M N E F : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [ChartedSpace E M] [T2Space M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace H' N] [ChartedSpace F N] [T2Space N] [IsManifold J 1 N]
  {n : ℕ} (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n + 1)
  {o : Manifold.Orientation I M (Fin (n + 1))} {o' : Manifold.Orientation J N (Fin (n + 1))}

/-- **Local orientations under a map with invertible derivative.** Let `f : M → N` be continuous,
with invertible manifold derivative at `x`, the only point of its fibre through `x`. Then the map
of local homology `Hₙ₊₁(M, M ∖ {x}) ⟶ Hₙ₊₁(N, N ∖ {f x})` induced by `f` carries the local
orientation of `o` at `x` to the orientation sign of `f` at `x` times that of `o'` at `f x`. -/
theorem localHomologyMap_toHomologicalOrientation_eq_orientationSign_smul (f : C(M, N)) {x : M}
    (hfx : f ⁻¹' {f x} ⊆ {x}) (hf : (mfderiv I J f x).IsInvertible) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hfx (n + 1)
        (o.toHomologicalOrientation hE x).val =
      orientationSign o o' f x • (o'.toHomologicalOrientation hF (f x)).val :=
  (HomologicalOrientation.localIndex_eq_iff_of_preimage_subset _ _ hF f rfl hfx).1
    (localIndex_toHomologicalOrientation hE hF o o' f hf)

/-- **Orientation-preserving maps carry local orientations to local orientations.** Let
`f : M → N` be continuous and preserve the orientations `o` and `o'` at `x`, the only point of
its fibre through `x`. Then the map of local homology `Hₙ₊₁(M, M ∖ {x}) ⟶ Hₙ₊₁(N, N ∖ {f x})`
induced by `f` carries the local orientation of `o` at `x` to that of `o'` at `f x`. -/
theorem localHomologyMap_toHomologicalOrientation (f : C(M, N)) {x : M}
    (hfx : f ⁻¹' {f x} ⊆ {x}) (hf : IsOrientationPreservingAt o o' f x) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hfx (n + 1)
        (o.toHomologicalOrientation hE x).val =
      (o'.toHomologicalOrientation hF (f x)).val := by
  rw [localHomologyMap_toHomologicalOrientation_eq_orientationSign_smul hE hF f hfx
    hf.isInvertible_mfderiv, orientationSign_of_isOrientationPreservingAt hf, one_smul]

end LocalHomologyMap

section ComapChangeModel

variable {M N E F : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [ChartedSpace E M] [T2Space M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace H' N] [ChartedSpace F N] [ChartedSpace E N] [T2Space N]
  [IsManifold J 1 N] {n : ℕ} (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n + 1)

/-- **Pulling back the homological orientation of a smooth orientation, across models.** Let
`j : M → N` be an open embedding that preserves the orientations `o` of `M`, for a model on `E`,
and `o'` of `N`, for a model on `F`, at every point. If `N` is also charted on `E`, then the
pull-back along `j` of the homological orientation of `o'`, read on the model `E`
(`TauCeti.HomologicalOrientation.changeModel`), is the homological orientation of `o`. -/
theorem comap_changeModel_toHomologicalOrientation {o : Manifold.Orientation I M (Fin (n + 1))}
    {o' : Manifold.Orientation J N (Fin (n + 1))} {j : M → N} (hj : Topology.IsOpenEmbedding j)
    (hjo : ∀ x, IsOrientationPreservingAt o o' j x) (h : finrank ℝ F = finrank ℝ E) :
    ((o'.toHomologicalOrientation hF).changeModel E h).comap hj =
      o.toHomologicalOrientation hE := by
  ext x : 1
  apply (hj.localOrientationEquiv x (n + 1)).injective
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply,
    HomologicalOrientation.changeModel_apply]
  apply Subtype.ext
  rw [Topology.IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  exact (localHomologyMap_toHomologicalOrientation hE hF ⟨j, hj.continuous⟩ _ (hjo x)).symm

end ComapChangeModel

section Comap

variable {M N E : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [ChartedSpace E M] [T2Space M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace H' N] [ChartedSpace E N] [T2Space N] [IsManifold J 1 N]
  {n : ℕ} (hE : finrank ℝ E = n + 1)

/-- **Pulling back the homological orientation of a smooth orientation.** Let `j : M → N` be an
open embedding that preserves the orientations `o` and `o'` at every point. Then the pull-back
along `j` of the homological orientation of `o'` is the homological orientation of `o`. -/
theorem comap_toHomologicalOrientation {o : Manifold.Orientation I M (Fin (n + 1))}
    {o' : Manifold.Orientation J N (Fin (n + 1))} {j : M → N} (hj : Topology.IsOpenEmbedding j)
    (hjo : ∀ x, IsOrientationPreservingAt o o' j x) :
    (o'.toHomologicalOrientation hE).comap hj = o.toHomologicalOrientation hE := by
  simpa using comap_changeModel_toHomologicalOrientation hE hE hj hjo rfl

end Comap

end TauCeti.Manifold.Orientation

end
