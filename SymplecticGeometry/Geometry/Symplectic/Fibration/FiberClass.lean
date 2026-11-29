/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import TauCeti.Geometry.Manifold.DeRham.Map
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Stabilizer

/-!
# Flat families of fibre classes

Let `D` be a symplectic connection on a proper map `proj : M → B` with a smooth atlas `A` whose
model fibre `F` carries a two-form `σ`, and assume that every smooth `1`-periodic loop in `B` has
a symplectic trivialization along it. This file is about transporting de Rham classes of `F` from
one fibre to another along paths in `B`.

The basic fact is that the result does not depend on the path: if `γ₁` and `γ₂` are smooth curves
with `γ₁ 0 = γ₂ 0` and `γ₁ 1 = γ₂ 1`, then transport along `γ₁` and along `γ₂` from time `0` to
time `1`, both read in a chart of `A` at the start and in a chart of `A` at the end, induce the
same map on `H^k_dR(F)` in every degree
(`IsSymplectic.deRhamCohomology_map_parallelTransportInDiffeomorph_eq`, in the namespace
`TauCeti.IsEhresmannConnection`).

The proof goes through a smooth `1`-periodic loop `δ` at `γ₁ 0` whose transport from `0` to `1`
is transport along `γ₁` followed by transport back along `γ₂`
(`TauCeti.IsEhresmannConnection.exists_periodic_parallelTransport_eq`). Read in the chart at the
start, the holonomy of `δ` is the composite of the transport along `γ₁` with the inverse of the
transport along `γ₂`, and it lies in the isotopy stabilizer of `σ`
(`IsSymplectic.parallelTransportInDiffeomorph_mem_isotopyStabilizer`, in the same namespace),
so it acts trivially on cohomology
(`TauCeti.SmoothForm.deRhamCohomology_map_eq_id_of_mem_isotopyStabilizer`).

## Main results

* `IsSymplectic.deRhamCohomology_map_parallelTransportInDiffeomorph_eq`, in the namespace
  `TauCeti.IsEhresmannConnection`: transport along two smooth paths with the same ends, read in
  the same charts, induces the same map on the de Rham cohomology of the fibre.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5.
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

namespace IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [CompleteSpace EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [BoundarylessManifold IF F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {A : MapFiber.Atlas F proj}
  {σ : SmoothTwoForm IF F}

/-- **Transport on the cohomology of the fibre does not depend on the path.** Let `D` be a
symplectic smooth Ehresmann connection on a proper map with a smooth atlas `A`, such that every
smooth `1`-periodic loop has a symplectic trivialization along it. Let `γ₁` and `γ₂` be smooth
curves in `B` with `γ₁ 0 = γ₂ 0` and `γ₁ 1 = γ₂ 1`, and `A.trivAt b₀` and `A.trivAt b` charts of
`A` whose base sets contain the common start and the common end. Then transport along `γ₁` and
transport along `γ₂` from `0` to `1`, each read in `A.trivAt b₀` at the start and in `A.trivAt b`
at the end, induce the same map on `H^k_dR(F)`, for every degree `k`. -/
theorem IsSymplectic.deRhamCohomology_map_parallelTransportInDiffeomorph_eq
    {hD : IsEhresmannConnection IM IB ∞ proj D} (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ)
    {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂)
    (h₀ : γ₁ 0 = γ₂ 0) (h₁ : γ₁ 1 = γ₂ 1) {b₀ b : B} (hs₁ : γ₁ 0 ∈ (A.trivAt b₀).baseSet)
    (hs₂ : γ₂ 0 ∈ (A.trivAt b₀).baseSet) (ht₁ : γ₁ 1 ∈ (A.trivAt b).baseSet)
    (ht₂ : γ₂ 1 ∈ (A.trivAt b).baseSet) (k : ℕ) :
    deRhamCohomology.map
        (hD.parallelTransportInDiffeomorph (A.trivAt b₀) (A.trivAt b) γ₁ 0 1 le_top
          (hA.contMDiff_proj.of_le (by simp)) hfp (hγ₁.of_le (by simp))
          (hA.contMDiffOn_trivAt b₀) (hA.contMDiffOn_trivAt_symm b₀) (hA.contMDiffOn_trivAt b)
          (hA.contMDiffOn_trivAt_symm b) hs₁ ht₁)
        (Diffeomorph.contMDiff _) k =
      deRhamCohomology.map
        (hD.parallelTransportInDiffeomorph (A.trivAt b₀) (A.trivAt b) γ₂ 0 1 le_top
          (hA.contMDiff_proj.of_le (by simp)) hfp (hγ₂.of_le (by simp))
          (hA.contMDiffOn_trivAt b₀) (hA.contMDiffOn_trivAt_symm b₀) (hA.contMDiffOn_trivAt b)
          (hA.contMDiffOn_trivAt_symm b) hs₂ ht₂)
        (Diffeomorph.contMDiff _) k := by
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj := hA.contMDiff_proj.of_le (by simp)
  set e₀ := A.trivAt b₀
  set e := A.trivAt b
  set T₁ := hD.parallelTransportInDiffeomorph e₀ e γ₁ 0 1 le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp (hγ₁.of_le (by simp)) (hA.contMDiffOn_trivAt b₀)
    (hA.contMDiffOn_trivAt_symm b₀) (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b)
    hs₁ ht₁
  set T₂ := hD.parallelTransportInDiffeomorph e₀ e γ₂ 0 1 le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp (hγ₂.of_le (by simp)) (hA.contMDiffOn_trivAt b₀)
    (hA.contMDiffOn_trivAt_symm b₀) (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b)
    hs₂ ht₂
  -- The loop of the two paths, and its holonomy read in `e₀`.
  obtain ⟨δ, hδ, hδp, hδ0, hδT⟩ := hD.exists_periodic_parallelTransport_eq le_top hf hfp le_rfl
    hγ₁ hγ₂ h₀ h₁
  have hδs : δ 0 ∈ e₀.baseSet := hδ0 ▸ hs₁
  have hH := h.parallelTransportInDiffeomorph_mem_isotopyStabilizer hfp hA hL hδ hδp hδs
  -- The holonomy is transport along `γ₁` followed by the inverse of transport along `γ₂`.
  have hcomp : T₂.symm ∘ T₁ = hD.parallelTransportIn e₀ e₀ δ 0 1 := by
    funext v
    have hx : proj (e₀.toOpenPartialHomeomorph.symm (γ₁ 0, v)) = γ₁ 0 := e₀.proj_symm_apply' hs₁
    rw [comp_apply, symm_parallelTransportInDiffeomorph, coe_parallelTransportInDiffeomorph,
      coe_parallelTransportInDiffeomorph, parallelTransportIn_def _ e, ← h₁,
      ← e.fiberInclusionMap_apply ht₁,
      hD.fiberInclusionMap_parallelTransportIn le_top hf hfp (hγ₁.of_le (by simp)) hs₁ ht₁,
      e₀.fiberInclusionMap_apply hs₁, ← hδT _ hx, parallelTransportIn_def, hδ0]
  have hid : deRhamCohomology.map (T₂.symm ∘ T₁) (T₂.symm.contMDiff.comp T₁.contMDiff) k =
      LinearMap.id := by
    rw [deRhamCohomology.map_congr _ (Diffeomorph.contMDiff _)
      (hcomp.trans (coe_parallelTransportInDiffeomorph ..).symm)]
    exact SmoothForm.deRhamCohomology_map_eq_id_of_mem_isotopyStabilizer hH k
  have hT : (⇑T₁ : F → F) = T₂ ∘ (T₂.symm ∘ T₁) := by
    funext v
    exact (T₂.apply_symm_apply _).symm
  rw [deRhamCohomology.map_congr _ (T₂.contMDiff.comp (T₂.symm.contMDiff.comp T₁.contMDiff)) hT,
    deRhamCohomology.map_comp _ _ (T₂.symm.contMDiff.comp T₁.contMDiff) T₂.contMDiff, hid,
    LinearMap.id_comp]

end IsEhresmannConnection

end TauCeti

end
