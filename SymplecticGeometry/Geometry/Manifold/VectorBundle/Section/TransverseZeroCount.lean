/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree
public import TauCeti.Topology.VectorBundle.Complex.Structure
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.ComplexStructure
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientedChart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Topology.VectorBundle.Orientation.SectionIndex.Derivative
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The Euler number as a signed count of transverse zeros, for a boundaryless model

Let `M` be a `C¹` manifold of dimension `n + 1` charted on a finite-dimensional real normed space
`E`, with a boundaryless model `I : ModelWithCorners ℝ E E` and a smooth orientation `oM`, and
let `o` orient a real vector bundle `V` over `M`, of rank `n + 1`. At a zero `z` of a
section `s` that is differentiable at `z` with invertible linearization `T_z M → V_z`
(`TauCeti.sectionLinearization`, taken with respect to `I`), the local index of `s`
(`TauCeti.VectorBundleOrientation.sectionIndex`, for the homological orientation of `oM`) is `1`
if the linearization carries the orientation of `T_z M` to that of `V_z`, and `-1` otherwise. On
a compact `M`, the zeros of a section that are all transverse are finitely many, and the Euler
class of `V` evaluated on the fundamental class is their signed count.

Tau Ceti proves these statements for manifolds charted on `𝓘(ℝ, X)`, `X` a real inner product
space; here the model is any boundaryless `I` on a finite-dimensional normed space.

## Main results

In the namespace `TauCeti.VectorBundleOrientation`:

* `sectionIndex_toHomologicalOrientation_eq_one_of_boundaryless`,
  `sectionIndex_toHomologicalOrientation_eq_neg_one_of_boundaryless` and
  `sectionIndex_toHomologicalOrientation_eq_ite_of_boundaryless`: the local index at a transverse
  zero is the orientation sign of the linearization;
* `evalFundamentalClass_eulerClass_eq_sum_sign_of_boundaryless`: the Euler number is the signed
  count of transverse zeros.

In the namespace `TauCeti.Bundle.ContinuousComplexStructure`:

* `sectionIndex_toHomologicalOrientation_fiberEquiv_symm_eq_ite`: for a continuous complex
  structure `J` on `V`, the local index at a transverse zero of a section `s` of `V`, read as
  the section `x ↦ (J.fiberEquiv x).symm (s x)` of `J.Fiber` and for any orientation of
  `J.Fiber`, is the orientation sign of the linearization of `s` followed by
  `(J.fiberEquiv z).symm`. The trivializations of `J.Fiber` vary only continuously, but since
  `s` vanishes at `z`, differentiability of `s` at `z` suffices
  (`TauCeti.Bundle.ContinuousComplexStructure.mdifferentiableAt_trivializationAt_fiberEquiv_symm`
  and `TauCeti.Bundle.ContinuousComplexStructure.sectionLinearization_fiberEquiv_symm`, in the
  library's `Section/ComplexStructure.lean`).

## Implementation notes

The proofs follow those of Tau Ceti's `sectionIndex_toHomologicalOrientation_eq_one`,
`sectionIndex_toHomologicalOrientation_eq_neg_one`, `sectionIndex_toHomologicalOrientation_eq_ite`
and `evalFundamentalClass_eulerClass_eq_sum_sign` (namespace `TauCeti.VectorBundleOrientation`,
in `TauCeti/Geometry/Manifold/VectorBundle/Section/EulerNumber.lean`). The section is read in the
chart `φ` given by the chart of `M` at `z`, then `I`, then the linear equivalence `Λ : E ≃ F` that
is the linearization followed by the preferred trivialization at `z`; there its derivative at
`φ z` is the identity
(`Bundle.Trivialization.hasFDerivAt_comp_extChartAt_transHomeomorph_symm_sectionLinearization_id`,
in the library's `Section/Linearization.lean`). The local orientation of `M` at `z` is read
in `φ` by the library's
`TauCeti.Manifold.Orientation.localHomologyMap_sub_toHomologicalOrientation_transHomeomorph`,
which allows any boundaryless model, and the index by
`TauCeti.VectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt_of_eventually`.

## References

* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §11.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11.
-/

public section

open Bundle CategoryTheory Module Set Topology
open scoped Manifold

namespace TauCeti

namespace VectorBundleOrientation

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold I 1 M] {n : ℕ}
  (hE : finrank ℝ E = n + 1)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (o : VectorBundleOrientation F V (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (oM : Manifold.Orientation I M (Fin (n + 1))) {s : ∀ x, V x}
  (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))

/-- **The local index at an orientation-preserving transverse zero is `1`.** Let `M` have a
boundaryless model `I` and an orientation `oM`, and let `z` be a zero of a section `s` of an
oriented bundle `V` of rank `n + 1`, at which `s` is differentiable with invertible linearization
`D : T_z M ≃ V_z`. If `D` carries the orientation of `T_z M` to that of `V_z`, then the local
index of `s` at `z`, for the homological orientation of `oM`, is `1`. -/
theorem sectionIndex_toHomologicalOrientation_eq_one_of_boundaryless {z : M} (hz : s z = 0)
    (hsd : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (D : TangentSpace I z ≃L[ℝ] V z)
    (hD : (D : TangentSpace I z →L[ℝ] V z) = sectionLinearization (F := F) I id s z)
    (ho : (oM.orientationAt z).map _ D.toLinearEquiv = o z) :
    o.sectionIndex hF (oM.toHomologicalOrientation hE) hs z = 1 := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  set e := trivializationAt F V z
  have hze : z ∈ e.baseSet := mem_baseSet_trivializationAt F V z
  -- The fibre coordinate of `s` in the preferred trivialization is differentiable at `z`.
  have hg : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (e ⟨y, s y⟩).2) z :=
    ((mdifferentiableAt_totalSpace_iff I (fun x ↦ TotalSpace.mk' F x (s x))).1 hsd).2
  -- The chart `φ`: the extended chart at `z` followed by `Λ = e_z ∘ D`.
  let Λ : E ≃L[ℝ] F := D.trans (e.continuousLinearEquivAt ℝ z hze)
  set φ : OpenPartialHomeomorph M F :=
    (chartAt E z).transHomeomorph (I.toHomeomorph.trans Λ.toHomeomorph)
  have hzφ : z ∈ φ.source := by simp [φ]
  -- `Λ` carries the orientation of `T_z M` to the orientation of `F` read in `e`.
  have hmap : (oM.orientationAt z).map _ Λ.toLinearEquiv =
      e.mapOrientation (Fin (n + 1)) hze (o z) := by
    have hΛ : Λ.toLinearEquiv = D.toLinearEquiv.trans (e.linearEquivAt ℝ z hze) :=
      LinearEquiv.ext fun v ↦ rfl
    rw [hΛ]
    refine (Orientation.map_trans D.toLinearEquiv (e.linearEquivAt ℝ z hze)
      (oM.orientationAt z)).trans ?_
    rw [ho, Trivialization.mapOrientation_apply]
  have hφ := Manifold.Orientation.localHomologyMap_sub_toHomologicalOrientation_transHomeomorph
    hE oM hF Λ z
  rw [hmap] at hφ
  -- In `φ` and `e`, the section has derivative the identity at `φ z`.
  have hA := e.hasFDerivAt_comp_extChartAt_transHomeomorph_symm_sectionLinearization_id hze hz hg Λ
    fun v ↦ by
      rw [← hD, ← e.coe_continuousLinearEquivAt_eq hze, ContinuousLinearEquiv.coe_coe]
      exact D.trans_apply _ v
  rw [sectionIndex_eq_sign_det_of_hasFDerivAt_of_eventually o hF _ hs e φ hz hze hzφ
    (o.eventually_mapOrientation_eq (by simp [hF]) e hze) hφ hA
    (by simp [ContinuousLinearMap.det_id]), ContinuousLinearMap.det_id, sign_one, SignType.coe_one]

/-- **The local index at an orientation-reversing transverse zero is `-1`.** Let `M` have a
boundaryless model `I` and an orientation `oM`, and let `z` be a zero of a section `s` of an
oriented bundle `V` of rank `n + 1`, at which `s` is differentiable with invertible linearization
`D : T_z M ≃ V_z`. If `D` carries the orientation of `T_z M` to the opposite of that of `V_z`,
then the local index of `s` at `z`, for the homological orientation of `oM`, is `-1`. -/
theorem sectionIndex_toHomologicalOrientation_eq_neg_one_of_boundaryless {z : M} (hz : s z = 0)
    (hsd : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (D : TangentSpace I z ≃L[ℝ] V z)
    (hD : (D : TangentSpace I z →L[ℝ] V z) = sectionLinearization (F := F) I id s z)
    (ho : (oM.orientationAt z).map _ D.toLinearEquiv = -o z) :
    o.sectionIndex hF (oM.toHomologicalOrientation hE) hs z = -1 := by
  -- For the opposite orientation of the bundle, `D` preserves the orientations.
  have h := sectionIndex_toHomologicalOrientation_eq_one_of_boundaryless hE (-o) hF oM hs hz hsd
    D hD (by rw [ho, neg_apply])
  rw [sectionIndex_neg] at h
  omega

open Classical in
/-- **The local index at a transverse zero is the orientation sign of the linearization.** Let
`M` have a boundaryless model `I` and an orientation `oM`, and let `z` be a zero of a section `s`
of an oriented bundle `V` of rank `n + 1`, at which `s` is differentiable with surjective
linearization `T_z M → V_z` (hence an isomorphism, the dimensions being equal). Then the local
index of `s` at `z`, for the homological orientation of `oM`, is `1` if the linearization carries
the orientation of `T_z M` to that of `V_z`, and `-1` otherwise. -/
theorem sectionIndex_toHomologicalOrientation_eq_ite_of_boundaryless {z : M} (hz : s z = 0)
    (hsd : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (hreg : Function.Surjective (sectionLinearization (F := F) I id s z)) :
    o.sectionIndex hF (oM.toHomologicalOrientation hE) hs z =
      if ∃ D : TangentSpace I z ≃L[ℝ] V z,
          (D : TangentSpace I z →L[ℝ] V z) = sectionLinearization (F := F) I id s z ∧
            (oM.orientationAt z).map _ D.toLinearEquiv = o z
        then 1 else -1 := by
  split_ifs with h
  · obtain ⟨D, hD, ho⟩ := h
    exact sectionIndex_toHomologicalOrientation_eq_one_of_boundaryless hE o hF oM hs hz hsd D hD ho
  -- The linearization is a surjection between spaces of the same dimension, hence an
  -- isomorphism, and it reverses the orientations since it does not preserve them.
  have := FiniteDimensional.of_finrank_eq_succ hF
  have := VectorBundle.finiteDimensional ℝ F V z
  obtain ⟨D, hD⟩ : ∃ D : TangentSpace I z ≃L[ℝ] V z,
      (D : TangentSpace I z →L[ℝ] V z) = sectionLinearization (F := F) I id s z :=
    exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective (hE.trans hF.symm) hreg
  rcases Orientation.eq_or_eq_neg ((oM.orientationAt z).map _ D.toLinearEquiv) (o z)
    (by rw [Nat.card_fin, VectorBundle.finrank_eq ℝ F V z, hF]) with ho | ho
  · exact absurd ⟨D, hD, ho⟩ h
  · exact sectionIndex_toHomologicalOrientation_eq_neg_one_of_boundaryless hE o hF oM hs hz hsd D
      hD ho

include hs in
open Classical in
/-- **The Euler number is the signed count of transverse zeros.** Let `M` be a compact `C¹`
manifold of dimension `n + 1` with a boundaryless model `I` and an orientation `oM`, and let
`o` orient a real vector bundle `V` over `M`, of rank `n + 1`. For a continuous section
`s`, differentiable at each of its zeros with surjective linearization, the zeros are finitely
many (`TauCeti.finite_setOfPred_eq_zero_of_surjective_sectionLinearization`), and the Euler class of
`V` evaluated on the fundamental class of the homological orientation of `oM` is the number of
zeros at which the linearization `T_z M → V_z` preserves the orientations minus the number at
which it reverses them. -/
theorem evalFundamentalClass_eulerClass_eq_sum_sign_of_boundaryless [CompactSpace M]
    (hsd : ∀ z, s z = 0 →
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (hreg : ∀ z, s z = 0 → Function.Surjective (sectionLinearization (F := F) I id s z)) :
    ((oM.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id M) (o.eulerClass hF)).down =
      ∑ᶠ z ∈ {x | s x = 0}, if ∃ D : TangentSpace I z ≃L[ℝ] V z,
          (D : TangentSpace I z →L[ℝ] V z) = sectionLinearization (F := F) I id s z ∧
            (oM.orientationAt z).map _ D.toLinearEquiv = o z
        then 1 else -1 := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  have hZ : {x | s x = 0}.Finite :=
    finite_setOfPred_eq_zero_of_surjective_sectionLinearization (hE.trans hF.symm) hs
      (fun z hz ↦ ((mdifferentiableAt_totalSpace_iff I _).1 (hsd z hz)).2) hreg
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ,
    evalFundamentalClass_eulerClass_eq_sum_sectionIndex o hF _ hs hE hZ]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz0 : s z = 0 := hZ.mem_toFinset.1 hz
  exact sectionIndex_toHomologicalOrientation_eq_ite_of_boundaryless hE o hF oM hs hz0 (hsd z hz0)
    (hreg z hz0)

end VectorBundleOrientation

namespace Bundle.ContinuousComplexStructure

open scoped VectorBundle.ComplexToReal

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold I 1 M] {n : ℕ}
  (hE : finrank ℝ E = n + 1)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J : ContinuousComplexStructure F V)
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]
  (o : VectorBundleOrientation G J.Fiber (Fin (n + 1))) (hG : finrank ℝ G = n + 1)
  (oM : Manifold.Orientation I M (Fin (n + 1)))

open Classical in
/-- **The local index at a transverse zero, for a bundle with a complex structure.** Let `M` have
a boundaryless model `I` and an orientation `oM`, let `J` be a continuous complex structure on a
real vector bundle `V` over `M`, and let `o` orient `J.Fiber`, of real rank `n + 1`. Let `z` be a
zero of a section `s` of `V` whose fibre coordinate in the trivialization at `z` is
differentiable at `z`, with surjective linearization `T_z M → V_z`. Then the local index at `z`
of the section `x ↦ (J.fiberEquiv x).symm (s x)` of `J.Fiber`, for the homological orientation
of `oM`, is `1` if the linearization of `s` followed by `(J.fiberEquiv z).symm` carries the
orientation of `T_z M` to that of `J.Fiber z`, and `-1` otherwise. -/
theorem sectionIndex_toHomologicalOrientation_fiberEquiv_symm_eq_ite {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' G x ((J.fiberEquiv x).symm (s x))) {z : M}
    (hz : s z = 0)
    (hsd : MDifferentiableAt I 𝓘(ℝ, F) (fun x ↦ (trivializationAt F V z ⟨x, s x⟩).2) z)
    (hreg : Function.Surjective (sectionLinearization (F := F) I id s z)) :
    o.sectionIndex hG (oM.toHomologicalOrientation hE) hs z =
      if ∃ D : TangentSpace I z ≃L[ℝ] J.Fiber z,
          (D : TangentSpace I z →L[ℝ] J.Fiber z) =
            ((J.fiberEquiv z).symm : V z →L[ℝ] J.Fiber z).comp
              (sectionLinearization (F := F) I id s z) ∧
          (oM.orientationAt z).map _ D.toLinearEquiv = o z
        then 1 else -1 := by
  -- Seen as a section of `J.Fiber`, `s` is differentiable at `z`, with linearization that of `s`
  -- followed by `(J.fiberEquiv z).symm`.
  have hlin : sectionLinearization (F := G) I id (fun x ↦ (J.fiberEquiv x).symm (s x)) z =
      ((J.fiberEquiv z).symm : V z →L[ℝ] J.Fiber z).comp
        (sectionLinearization (F := F) I id s z) :=
    J.sectionLinearization_fiberEquiv_symm G (b := id) continuousAt_id hsd hz
  have hsd' : MDifferentiableAt I (I.prod 𝓘(ℝ, G))
      (fun x ↦ TotalSpace.mk' G x ((J.fiberEquiv x).symm (s x))) z :=
    (mdifferentiableAt_totalSpace_iff _ _).2 ⟨mdifferentiableAt_id,
      J.mdifferentiableAt_trivializationAt_fiberEquiv_symm G (b := id) continuousAt_id hsd hz⟩
  have hreg' : Function.Surjective (sectionLinearization (F := G) I id
      (fun x ↦ (J.fiberEquiv x).symm (s x)) z) := by
    rw [hlin]
    exact (J.fiberEquiv z).symm.surjective.comp hreg
  rw [VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_ite_of_boundaryless hE o
    hG oM hs (by rw [hz, map_zero]) hsd' hreg', hlin]

end Bundle.ContinuousComplexStructure

end TauCeti
