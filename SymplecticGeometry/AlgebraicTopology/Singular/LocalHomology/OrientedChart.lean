/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Path
import SymplecticGeometry.Algebra.Group.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import SymplecticGeometry.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Trivialization

/-!
# Local orientations of a manifold in its charts

This file reads the local orientations of an oriented `C¹` manifold `M`, modelled on a real normed
space `E` that need not carry an inner product, in a chart `ψ` at `z` with values in a real normed
space `F`, translated so that `z` goes to the origin. If `ψ`, read in the preferred chart of `M` at
`z`, has as derivative a linear identification `D` of `E` with `F`, the local orientation at `z`
becomes the local orientation of `F` at the origin selected by the image under `D` of the tangent
orientation at `z`. The preferred chart at `z` followed by `D` is such a chart; for `D` the
identity, the result is the local orientation of `E` selected by the orientation of the fibre at
`z`, read in the trivialization of the tangent bundle at `z`.

It also states, for a continuous map `f : M → N` defined on all of `M` and a point `a` alone in
its fibre, how the map that `f` induces on local homology acts on the local orientations that
oriented charts select: by the sign of the Jacobian determinant of `f` read in the charts.

In dimension one it reads such local orientations on paths: a chart into `ℝ` at `x`, oriented so
that `1` is positive, selects minus the class of a path that crosses `x` upwards, where "upwards"
is measured by a map into `ℝ` that agrees with the chart near `x` and takes the value it has at
`x` nowhere else. More generally, a map into `ℝ` that is an open embedding near `x` and alone at
`x` in its fibre identifies the local homology at `x` with that of `ℝ`, so a class that it sends
to the positive local orientation of `ℝ` is minus the class of an upward crossing path.

## Main results

* `TauCeti.Manifold.Orientation.localHomologyMap_sub_toHomologicalOrientation_of_hasFDerivAt`: a
  chart `ψ` of `M` at `z` whose derivative in the preferred chart at `z` is `D` carries the local
  orientation of `o.toHomologicalOrientation` at `z` to the local orientation of `F` at the origin
  selected by the image of `o` at `z` under `D`.
* `TauCeti.Manifold.Orientation.localHomologyMap_sub_toHomologicalOrientation_transHomeomorph`:
  the centered chart of `M` at `z` followed by `D` carries the local orientation of
  `o.toHomologicalOrientation` at `z` to the local orientation of `F` at the origin selected by
  the image of `o` at `z` under `D`.
* `TauCeti.Manifold.Orientation.localHomologyMap_sub_toHomologicalOrientation`: the case of the
  identity of `E`, with the orientation at `z` read in the trivialization of the tangent bundle.
* `TauCeti.Manifold.Orientation.localHomologyMap_centeredExtChartAt_toHomologicalOrientation`:
  in the centred extended chart `SymplecticGeometry.centeredExtChartAt I z`, whose derivative in
  the preferred chart is the identity, the local orientation at `z` becomes the local orientation
  of `E` at the origin selected by `o.orientationAt z`. The chart is read on its source, through
  `TauCeti.localHomologyIsoOfIsOpenEmbedding`, as in the local cap computation of
  `SymplecticGeometry.Topology.VectorBundle.Thom.LocalCap`.
* `OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart_eq_sign_det_smul`: a map
  `f`, alone at `a` in its fibre, whose expression in charts `φ` at `a` and `χ` at `f a` has a
  derivative `f'` of nonzero determinant, carries the local orientation selected by `φ` to
  `sign (det f')` times the one selected by `χ`.
* `OpenPartialHomeomorph.localHomologyMap_sub_localOrientationOfOrientedChart`: the centred chart
  `x ↦ φ x - φ z` carries the local orientation selected by an orientation `ω` in `φ` to the local
  orientation of the model at the origin selected by `ω`.
* `TauCeti.eq_neg_pathPairHom_of_localHomologyMap_eq_localOrientationOfOrientedChart_refl`: a
  class sent to the positive local orientation of `ℝ` by a map `j` that is an open embedding near
  `x` is minus the class of a path crossing `x` upwards in `j`.
* `OpenPartialHomeomorph.coe_localOrientationOfOrientedChart_eq_neg_pathPairHom`: the local
  orientation selected by a chart into `ℝ` is minus the class of a path crossing `x` upwards.

## Implementation notes

For `TauCeti.Manifold.Orientation.localHomologyMap_sub_toHomologicalOrientation_of_hasFDerivAt`,
`ψ` is followed by a linear identification `L` of `F` with a Euclidean space;
`TauCeti.Manifold.Orientation.toHomologicalOrientation_apply_eq_localOrientationOfOrientedChart`
reads the local orientation of `M` in the resulting chart, whose derivative is `D` followed by `L`,
and `OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart`, from Tau Ceti's
`TauCeti/AlgebraicTopology/Singular/LocalHomology/Orientation/Linear/Basic.lean`, applied to
that chart and `L⁻¹`, carries it to `F`. The case of the preferred chart followed by `D` follows,
since there the derivative is `D`.

`OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart_eq_sign_det_smul` is the
case `U = univ` of Tau Ceti's
`OpenPartialHomeomorph.localHomologyMap_restrict_localOrientationOfOrientedChart`; its proof
adapts that of Tau Ceti's `OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart`,
the case of a map that reads as the identity in the two charts, from
`TauCeti/AlgebraicTopology/Singular/LocalHomology/Orientation/Smooth.lean`.

`OpenPartialHomeomorph.localHomologyMap_sub_localOrientationOfOrientedChart` is the case of the
identity of the model in
`OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart`; its proof follows
the step of Tau Ceti's
`TauCeti.localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas` that does the same
inside that proof.

The path classes come from Tau Ceti's
`TauCeti.coe_realLocalOrientation_eq_neg_pathPairHom`, the case of the identity
chart of `ℝ`, carried to `X` through the isomorphism of local homology of
`TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations).
-/

public section

noncomputable section

open TauCeti Module SymplecticGeometry

namespace TauCeti.Manifold.Orientation

open Bundle

variable {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [ChartedSpace E M]
  [IsManifold I 1 M] {m : ℕ} (hE : finrank ℝ E = m + 1)
  (o : Manifold.Orientation I M (Fin (m + 1)))

/-- Let `ψ` be a chart of `M` at `z` with values in a real normed space `F`, and suppose that `ψ`,
read in the extended preferred chart of `M` at `z`, has at the image of `z` the derivative of a
linear equivalence `D : E ≃L[ℝ] F`. Then the map `x ↦ ψ x - ψ z` carries the local orientation
of `M` at `z` given by `o` to the local orientation of `F` at the origin selected by the image of
`o.orientationAt z` under `D`. -/
theorem localHomologyMap_sub_toHomologicalOrientation_of_hasFDerivAt {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : finrank ℝ F = m + 1)
    (ψ : OpenPartialHomeomorph M F) {z : M} (hz : z ∈ ψ.source) {D : E ≃L[ℝ] F}
    (hD : HasFDerivAt (ψ ∘ (extChartAt I z).symm) (D : E →L[ℝ] F) (extChartAt I z z)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ψ.centeredSourceRestrict z) (S := {⟨z, hz⟩}) (T := {0})
        (ψ.centeredSourceRestrict_preimage_zero hz).subset (m + 1)
        ((ψ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (m + 1)).symm
          (o.toHomologicalOrientation hE z)).val =
      (((o.orientationAt z).map (Fin (m + 1)) D.toLinearEquiv).localOrientation hF).val := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  set ν : _root_.Orientation ℝ E (Fin (m + 1)) := o.orientationAt z
  -- A linear identification `L` of `F` with a Euclidean space, and the chart it gives.
  have hF' : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  let L : F ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (hF.trans hF'.symm)
  set ω := ν.map (Fin (m + 1)) (D.trans L).toLinearEquiv
  set χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))) :=
    ψ.transHomeomorph L.toHomeomorph
  have hzχ : z ∈ χ.source := by simpa [χ] using hz
  -- In the chart `χ`, whose derivative is `D` followed by `L`, `o` selects `ω`.
  have h₁ : o.toHomologicalOrientation hE z = χ.localOrientationOfOrientedChart hzχ ω hF' :=
    toHomologicalOrientation_apply_eq_localOrientationOfOrientedChart hE o hF' χ hzχ (D.trans L)
      (L.hasFDerivAt.comp _ hD) rfl
  -- The chart `χ`, centred and followed by `L⁻¹`, carries this local orientation to `D ν`.
  have h₂ := χ.localHomologyMap_chart_localOrientationOfOrientedChart hzχ L.symm ω hF' hF (by
      intro x hx
      refine (χ.centeredSourceRestrict_preimage_zero hzχ).subset (Set.mem_singleton_iff.2 ?_)
      simpa using L.symm.map_eq_zero_iff.1 (by simpa using hx))
  have hν : ω.map (Fin (m + 1)) L.symm.toLinearEquiv = ν.map (Fin (m + 1)) D.toLinearEquiv := by
    simp only [ω, ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans]
    exact Orientation.map_symm_map L.toLinearEquiv _
  rw [← h₁, hν] at h₂
  rw [← h₂]
  congr 3
  ext x
  -- The sources of `ψ` and `χ` are the same set only after unfolding `transHomeomorph`, so
  -- `rw` does not match the application lemmas.
  erw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, χ.sourceRestrict_apply,
    ContinuousMap.coe_mk]
  simp [χ]

/-- In the chart `φ` of `M` at `z` followed by a linear identification `D` of the model `E` with a
real normed space `F`, the map `x ↦ φ x - φ z` carries the local orientation of `M` at `z` given by
`o` to the local orientation of `F` at the origin selected by the image of `o.orientationAt z`
under `D`. -/
theorem localHomologyMap_sub_toHomologicalOrientation_transHomeomorph {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : finrank ℝ F = m + 1) (D : E ≃L[ℝ] F) (z : M) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (((chartAt H z).transHomeomorph
          (I.toHomeomorph.trans D.toHomeomorph)).centeredSourceRestrict z)
        (S := {⟨z, by simp⟩}) (T := {0})
        (((chartAt H z).transHomeomorph
          (I.toHomeomorph.trans D.toHomeomorph)).centeredSourceRestrict_preimage_zero
          (by simp)).subset (m + 1)
        ((((chartAt H z).transHomeomorph
          (I.toHomeomorph.trans D.toHomeomorph)).open_source.isOpenEmbedding_subtypeVal
          |>.localOrientationEquiv ⟨z, by simp⟩ (m + 1)).symm
          (o.toHomologicalOrientation hE z)).val =
      (((o.orientationAt z).map (Fin (m + 1)) D.toLinearEquiv).localOrientation hF).val := by
  refine localHomologyMap_sub_toHomologicalOrientation_of_hasFDerivAt hE o hF _ (by simp) ?_
  -- Read in the preferred chart, the chart followed by `D` is `D` near the point.
  refine D.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_target_mem_nhds (I := I) z] with y hy
  simpa using congrArg D ((extChartAt I z).right_inv hy)

/-- In the chart `φ` of `M` at `z` with values in the model `E`, the map `x ↦ φ x - φ z` carries
the local orientation of `M` at `z` given by `o` to the local orientation of `E` at the origin
given by `o` at `z`, read in the trivialization of the tangent bundle at `z`. -/
theorem localHomologyMap_sub_toHomologicalOrientation (z : M) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (((chartAt H z).transHomeomorph I.toHomeomorph).centeredSourceRestrict z)
        (S := {⟨z, by simp⟩}) (T := {0})
        (((chartAt H z).transHomeomorph I.toHomeomorph).centeredSourceRestrict_preimage_zero
          (by simp)).subset (m + 1)
        ((((chartAt H z).transHomeomorph I.toHomeomorph).open_source.isOpenEmbedding_subtypeVal
          |>.localOrientationEquiv ⟨z, by simp⟩ (m + 1)).symm
          (o.toHomologicalOrientation hE z)).val =
      (((trivializationAt E (TangentSpace I) z).mapOrientation (Fin (m + 1))
        (FiberBundle.mem_baseSet_trivializationAt' z)
        (o.toVectorBundleOrientation z)).localOrientation hE).val := by
  -- The trivialization at `z` is the identity on the fibre at `z`.
  have hν : (o.orientationAt z).map (Fin (m + 1)) (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv =
      (trivializationAt E (TangentSpace I) z).mapOrientation (Fin (m + 1))
        (FiberBundle.mem_baseSet_trivializationAt' z) (o.toVectorBundleOrientation z) := by
    simp only [Trivialization.mapOrientation_apply, toVectorBundleOrientation_apply]
    have hid : (trivializationAt E (TangentSpace I) z).linearEquivAt ℝ z
        (FiberBundle.mem_baseSet_trivializationAt' z) = LinearEquiv.refl ℝ E :=
      LinearEquiv.ext fun v ↦ by
        rw [Trivialization.linearEquivAt_apply]
        exact TangentBundle.trivializationAt_apply_self_snd z v
    rw [hid, ContinuousLinearEquiv.toLinearEquiv_refl]
    -- The two sides differ only in reading the tangent space at `z` as `E`.
    rfl
  rw [← hν, ← localHomologyMap_sub_toHomologicalOrientation_transHomeomorph hE o hE
    (ContinuousLinearEquiv.refl ℝ E) z]
  -- The chart followed by the identity of `E` is the chart, by definition of `Homeomorph.trans`;
  -- the proofs in the statement depend on the chart, so `rw` cannot replace it.
  congr 3

/-- In the extended chart of `M` at `z` translated so that `z` goes to the origin
(`SymplecticGeometry.centeredExtChartAt I z`), the local orientation of `M` at `z` given by `o`,
carried back to the source of the chart and then forward by the chart, is the local orientation
of `E` at the origin selected by `o.orientationAt z`. -/
theorem localHomologyMap_centeredExtChartAt_toHomologicalOrientation (z : M) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (centeredExtChartAt I z).sourceRestrict
        (sourceRestrict_centeredExtChartAt_preimage_zero I z).subset (m + 1)
        ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          (centeredExtChartAt I z).open_source.isOpenEmbedding_subtypeVal
          ⟨z, mem_centeredExtChartAt_source I z⟩ (m + 1)).inv
          (o.toHomologicalOrientation hE z).val) =
      (Orientation.localOrientation (F := E) (o.orientationAt z) hE).val := by
  -- Read in the preferred chart, the centred chart is a translation near the point.
  have hD : HasFDerivAt (centeredExtChartAt I z ∘ (extChartAt I z).symm)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (extChartAt I z z) := by
    refine ((hasFDerivAt_id _).sub_const (extChartAt I z z)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_target_mem_nhds (I := I) z] with y hy
    simp only [Function.comp_apply, centeredExtChartAt_apply, (extChartAt I z).right_inv hy, id]
  have h := localHomologyMap_sub_toHomologicalOrientation_of_hasFDerivAt hE o hE
    (centeredExtChartAt I z) (mem_centeredExtChartAt_source I z) hD
  rw [Topology.IsOpenEmbedding.coe_localOrientationEquiv_symm] at h
  refine Eq.trans ?_ (h.trans ?_)
  · -- The centred chart vanishes at `z`, so subtracting its value there changes nothing.
    congr 3
    ext x
    simp
  · rw [ContinuousLinearEquiv.toLinearEquiv_refl, Orientation.map_refl]
    -- The orientation at `z` is one of `TangentSpace I z`, which is `E` only by definition.
    rfl

end TauCeti.Manifold.Orientation

namespace OpenPartialHomeomorph

open CategoryTheory

universe w

variable {M N : Type w} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  (ω : _root_.Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1)

/-- Let `f : M → N` be continuous with `f ⁻¹' {f a} ⊆ {a}`, so that `a` is the only point of `M`
sent to `f a`, and let `φ` and `χ` be charts of `M` at `a` and of `N` at `f a` such that `f` read
in them, `χ ∘ f ∘ φ.symm`, has at `φ a` a derivative `f'` of nonzero determinant. Then the map of
local homology induced by `f` carries the local orientation of `M` at `a` selected by an
orientation `ω` of the model in `φ` to `sign (det f')` times the local orientation of `N` at `f a`
selected by `ω` in `χ`. -/
theorem localHomologyMap_localOrientationOfOrientedChart_eq_sign_det_smul
    (φ : OpenPartialHomeomorph M E) (χ : OpenPartialHomeomorph N E) (f : C(M, N)) {a : M}
    (haφ : a ∈ φ.source) (haχ : f a ∈ χ.source) (h : f ⁻¹' {f a} ⊆ {a}) {f' : E →L[ℝ] E}
    (hf : HasFDerivAt (χ ∘ f ∘ φ.symm) f' (φ a)) (hdet : f'.det ≠ 0) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) f h (n + 1)
        (φ.localOrientationOfOrientedChart haφ ω hE).val =
      (SignType.sign f'.det : ℤ) • (χ.localOrientationOfOrientedChart haχ ω hE).val := by
  -- This is `OpenPartialHomeomorph.localHomologyMap_restrict_localOrientationOfOrientedChart`
  -- on `U = univ`, where the restriction of `f` is `f` after the inclusion of `univ`.
  have key := φ.localHomologyMap_restrict_localOrientationOfOrientedChart ω hE χ f haφ haχ
    isOpen_univ (Set.mem_univ a) (fun _ _ hz ↦ h hz) hf hdet
  have h' := isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
    ⟨a, Set.mem_univ a⟩ (φ.localOrientationOfOrientedChart haφ ω hE) fun _ hz ↦ Subtype.ext hz
  rw [← h', ← ConcreteCategory.comp_apply]
  exact (ConcreteCategory.congr_hom (localHomologyMap_comp _ _ f _ h (n + 1)) _).trans key

/-- Let `φ` be a chart of `M` at `z` with values in `E`, and `ω` an orientation of `E`. The
centred chart `x ↦ φ x - φ z` on the source of `φ` carries the local orientation of `M` at `z`
selected by `ω` in `φ`, read in the source through excision, to the local orientation of `E` at
the origin selected by `ω`. -/
theorem localHomologyMap_sub_localOrientationOfOrientedChart (φ : OpenPartialHomeomorph M E)
    {z : M} (hz : z ∈ φ.source) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, E)) (φ.preimage_sub_zero_subset hz) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
          (φ.localOrientationOfOrientedChart hz ω hE)).val =
      (ω.localOrientation hE).val := by
  -- This is `OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart` for the
  -- identity of `E`, whose composite with the centred chart is the centred chart.
  have hσ : (ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)).comp
      ((⟨fun y ↦ y - φ z, by fun_prop⟩ : C(E, E)).comp φ.sourceRestrict) =
      (⟨fun y : φ.source ↦ φ y - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
        C(φ.source, E)) :=
    ContinuousMap.ext fun y ↦ congrArg (fun v ↦ v - φ z) (φ.sourceRestrict_apply y)
  have h := φ.localHomologyMap_chart_localOrientationOfOrientedChart hz
    (ContinuousLinearEquiv.refl ℝ E) ω hE hE (by rw [hσ]; exact φ.preimage_sub_zero_subset hz)
  simp only [hσ] at h
  simpa only [ContinuousLinearEquiv.toLinearEquiv_refl, Orientation.map_refl, Equiv.refl_apply]
    using h

end OpenPartialHomeomorph

namespace TauCeti

open CategoryTheory Topology unitInterval

variable {X : Type} [TopologicalSpace X] [T1Space X]

/-- **A local orientation read in `ℝ` is minus the class of an upward crossing.** Let
`j : X → ℝ` be continuous, with `x` the only point of `X` sent to `j x`, and an open embedding
on an open neighbourhood `U` of `x`. Let `τ` be a path of `X` with `j (τ 0) < j x < j (τ 1)`. If
the map that `j` induces on local homology at `x` sends a class `c` of `H₁(X, X ∖ {x}; ℤ)` to the
local orientation of `ℝ` at `j x` in which `1` is positive, then `c` is minus the class of `τ`. -/
theorem eq_neg_pathPairHom_of_localHomologyMap_eq_localOrientationOfOrientedChart_refl
    (j : C(X, ℝ)) {x : X} (hj : j ⁻¹' {j x} ⊆ {x}) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U)
    (hjU : IsOpenEmbedding (U.domRestrict j)) (τ : C(I, X)) (h₀ : j (τ 0) < j x)
    (h₁ : j x < j (τ 1)) {c : (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {x} 1 : ModuleCat ℤ)}
    (hc : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hj 1 c =
      ((OpenPartialHomeomorph.refl ℝ).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source (j x)) (Basis.singleton (Fin 1) ℝ).orientation
        (finrank_self ℝ)).val) :
    c = -TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of X) (B := {x}ᶜ) τ
          (fun h ↦ h₀.ne (congrArg j (Set.mem_singleton_iff.1 h)))
          (fun h ↦ h₁.ne' (congrArg j (Set.mem_singleton_iff.1 h))))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1) := by
  -- Near `x`, `j` is an open embedding, so it induces an isomorphism of local homology at `x`.
  have : IsIso (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hj 1) :=
    isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp _
      (ContinuousMap.subtypeVal _) hU.isOpenEmbedding_subtypeVal j hjU ⟨x, hxU⟩ hj 1
  apply (ConcreteCategory.bijective_of_isIso (localHomologyMap _ j hj 1)).1
  rw [hc, map_neg, ← ConcreteCategory.comp_apply, singularHomologyMap_pathPairHom_localHomologyMap]
  -- Tau Ceti states the path class as `(cubeRelClass _ ≫ _).hom (ULift.up 1)`.
  have h := coe_realLocalOrientation_eq_neg_pathPairHom (j.comp τ) h₀ h₁
  rw [realLocalOrientation_eq_localOrientationOfOrientedChart, ConcreteCategory.comp_apply,
    ULift.up_one] at h
  exact h

end TauCeti

namespace OpenPartialHomeomorph

open CategoryTheory Topology unitInterval

variable {X : Type} [TopologicalSpace X] [T1Space X]

/-- **The local orientation of a chart into `ℝ` is minus the class of an upward crossing.** Let
`φ` be a chart of `X` into `ℝ` at `x`, and `j : X → ℝ` a continuous map that agrees with `φ` near
`x` and sends no other point of `X` to `j x`. Let `τ` be a path of `X` with
`j (τ 0) < j x < j (τ 1)`. Then the local orientation of `X` at `x` selected by `φ` and the
orientation of `ℝ` in which `1` is positive is minus the class of `τ` in
`H₁(X, X ∖ {x}; ℤ)`. -/
theorem coe_localOrientationOfOrientedChart_eq_neg_pathPairHom (φ : OpenPartialHomeomorph X ℝ)
    {x : X} (hx : x ∈ φ.source) (j : C(X, ℝ)) (hj : j ⁻¹' {j x} ⊆ {x}) (hjφ : j =ᶠ[𝓝 x] φ)
    (τ : C(I, X)) (h₀ : j (τ 0) < j x) (h₁ : j x < j (τ 1)) :
    (φ.localOrientationOfOrientedChart hx (Basis.singleton (Fin 1) ℝ).orientation
        (finrank_self ℝ)).val =
      -TopPair.singularHomologyMap
        (pathPairHom (X := TopCat.of X) (B := {x}ᶜ) τ
          (fun h ↦ h₀.ne (congrArg j (Set.mem_singleton_iff.1 h)))
          (fun h ↦ h₁.ne' (congrArg j (Set.mem_singleton_iff.1 h))))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1) := by
  -- On the part of the source of `φ` where `j` agrees with `φ` near every point, `j` is an open
  -- embedding.
  set ψ := φ.restrOpen _ (isOpen_interior (s := {y | j y = φ y}))
  have hxψ : x ∈ ψ.source := ⟨hx, mem_interior_iff_mem_nhds.2 hjφ⟩
  have hjψ : IsOpenEmbedding (ψ.source.domRestrict j) := by
    convert ψ.isOpenEmbedding_restrict using 1
    funext y
    exact interior_subset y.property.2
  refine eq_neg_pathPairHom_of_localHomologyMap_eq_localOrientationOfOrientedChart_refl j hj
    ψ.open_source hxψ hjψ τ h₀ h₁ ?_
  exact φ.localHomologyMap_localOrientationOfOrientedChart _ _ j (OpenPartialHomeomorph.refl ℝ)
    hx (OpenPartialHomeomorph.mem_refl_source _) hjφ hj

end OpenPartialHomeomorph
