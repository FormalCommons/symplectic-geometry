/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientedChart
import SymplecticGeometry.Topology.VectorBundle.Orientation.SectionIndex.Derivative
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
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
a compact `M`, the Euler class of `V` evaluated on the fundamental class is therefore the signed
count of the zeros of a section with finitely many zeros, all transverse.

Tau Ceti proves these statements for manifolds charted on `𝓘(ℝ, X)`, `X` a real inner product
space; here the model is any boundaryless `I` on a finite-dimensional normed space.

## Main results

* `TauCeti.hasFDerivAt_comp_extChartAt_symm_sectionLinearization`: at a zero, the fibre
  coordinate of a section read in the extended chart of a boundaryless model has derivative the
  linearization read in the trivialization.

In the namespace `TauCeti.VectorBundleOrientation`:

* `sectionIndex_toHomologicalOrientation_eq_one_of_boundaryless`,
  `sectionIndex_toHomologicalOrientation_eq_neg_one_of_boundaryless` and
  `sectionIndex_toHomologicalOrientation_eq_ite_of_boundaryless`: the local index at a transverse
  zero is the orientation sign of the linearization;
* `evalFundamentalClass_eulerClass_eq_sum_sign_of_boundaryless`: the Euler number is the signed
  count of transverse zeros.

## Implementation notes

The proofs follow those of Tau Ceti's `sectionIndex_toHomologicalOrientation_eq_one`,
`sectionIndex_toHomologicalOrientation_eq_neg_one`, `sectionIndex_toHomologicalOrientation_eq_ite`
and `evalFundamentalClass_eulerClass_eq_sum_sign` (namespace `TauCeti.VectorBundleOrientation`,
in `TauCeti/Geometry/Manifold/VectorBundle/Section/EulerNumber.lean`), and
`TauCeti.hasFDerivAt_comp_extChartAt_symm_sectionLinearization` follows Tau Ceti's
`TauCeti.hasFDerivAt_comp_chartAt_symm_sectionLinearization`. The section is read in the chart
`φ` given by the chart of `M` at `z`, then `I`, then the linear equivalence `Λ : E ≃ F` that is
the linearization followed by the preferred trivialization at `z`; there its derivative at `φ z`
is the identity. The local orientation of `M` at `z` is read in `φ` by the library's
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

section Derivative

variable {𝕜 EM HM M B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace B]
  [∀ a, TopologicalSpace (E a)] [TopologicalSpace (TotalSpace F E)]
  [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {e : Trivialization F (π F E)} [MemTrivializationAtlas e]

/-- On a manifold with a boundaryless model `I`, the fibre coordinates of a section along `b` at a
zero `x`, read in the extended chart of `I` at `x`, have Fréchet derivative the linearization of
the section read in the trivialization. -/
theorem hasFDerivAt_comp_extChartAt_symm_sectionLinearization {b : M → B} {s : ∀ y, E (b y)}
    {x : M} (hb : ContinuousAt b x) (he : b x ∈ e.baseSet)
    (hs : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (e ⟨b y, s y⟩).2) x) (hzero : s x = 0) :
    HasFDerivAt ((fun y ↦ (e ⟨b y, s y⟩).2) ∘ (extChartAt I x).symm)
      ((e.continuousLinearMapAt 𝕜 (b x)).comp (sectionLinearization (F := F) I b s x))
      (extChartAt I x x) := by
  have h := hs.differentiableAt_comp_extChartAt_symm.hasFDerivAt
  rwa [← mvfderiv_eq_fderiv_comp_extChartAt_symm,
    ← continuousLinearMapAt_comp_sectionLinearization hb he hs hzero] at h

end Derivative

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
    ((mdifferentiableAt_totalSpace I (fun x ↦ TotalSpace.mk' F x (s x))).1 hsd).2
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
  have hA : HasFDerivAt (fun y ↦ (e (TotalSpace.mk' F (φ.symm y) (s (φ.symm y)))).2)
      (ContinuousLinearMap.id ℝ F) (φ z) := by
    -- The linearization read in `e` is `Λ`.
    have hL (v : TangentSpace I z) :
        e.continuousLinearMapAt ℝ z (sectionLinearization (F := F) I id s z v) = Λ v := by
      rw [← hD, ← e.coe_continuousLinearEquivAt_eq hze, ContinuousLinearEquiv.coe_coe]
      exact (D.trans_apply _ v).symm
    have h1 : Λ.symm (φ z) = extChartAt I z z := by simp [φ]
    have h := (hasFDerivAt_comp_extChartAt_symm_sectionLinearization (I := I) (b := id)
      continuousAt_id hze hg hz).congr_fderiv (g' := (Λ : E →L[ℝ] F))
      (ContinuousLinearMap.ext hL)
    rw [← h1] at h
    have hfun : (fun y ↦ (e (TotalSpace.mk' F (φ.symm y) (s (φ.symm y)))).2) =
        ((fun y ↦ (e ⟨id y, s y⟩).2) ∘ (extChartAt I z).symm) ∘ Λ.symm := by
      funext y
      have hy : φ.symm y = (extChartAt I z).symm (Λ.symm y) := by
        simp [φ, OpenPartialHomeomorph.transHomeomorph_symm_apply]
      -- The point is the base of a dependent pair, so `hy` is used by `rw`; what is left unfolds
      -- `Function.comp` and `id`.
      rw [hy]
      rfl
    rw [hfun, ← ContinuousLinearEquiv.coe_comp_coe_symm Λ]
    exact h.comp (φ z) Λ.symm.hasFDerivAt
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
`s` with finitely many zeros, differentiable at each of them with surjective linearization, the
Euler class of `V` evaluated on the fundamental class of the homological orientation of `oM` is
the number of zeros at which the linearization `T_z M → V_z` preserves the orientations minus the
number at which it reverses them. -/
theorem evalFundamentalClass_eulerClass_eq_sum_sign_of_boundaryless [CompactSpace M]
    (hsd : ∀ z, s z = 0 →
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) z)
    (hreg : ∀ z, s z = 0 → Function.Surjective (sectionLinearization (F := F) I id s z))
    (hZ : {x | s x = 0}.Finite) :
    ((oM.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id M) (o.eulerClass hF)).down =
      ∑ z ∈ hZ.toFinset, if ∃ D : TangentSpace I z ≃L[ℝ] V z,
          (D : TangentSpace I z →L[ℝ] V z) = sectionLinearization (F := F) I id s z ∧
            (oM.orientationAt z).map _ D.toLinearEquiv = o z
        then 1 else -1 := by
  rw [evalFundamentalClass_eulerClass_eq_sum_sectionIndex o hF _ hs hE hZ]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz0 : s z = 0 := hZ.mem_toFinset.1 hz
  exact sectionIndex_toHomologicalOrientation_eq_ite_of_boundaryless hE o hF oM hs hz0 (hsd z hz0)
    (hreg z hz0)

end VectorBundleOrientation

end TauCeti
