/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import TauCeti.Geometry.Manifold.DeRham.Map
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve
import SymplecticGeometry.Geometry.Manifold.DeRham.Map
import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.DeRham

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

Fixing a base point `b₀` and a class `c` of `H^k_dR(F)` read in the chart `A.trivAt b₀`, this
gives a class at every point `b` joined to `b₀` by a smooth curve, read in any chart whose base
set contains `b`: the image of `c` under transport from `b₀` to `b`
(`IsSymplectic.fiberClass`). It is computed by any such curve (`IsSymplectic.fiberClass_eq`),
it is `c` at `b₀` in the chart `A.trivAt b₀` (`IsSymplectic.fiberClass_self`), and its values in
two charts over the same point differ by the coordinate change
(`IsSymplectic.fiberClass_coordChange`).

In a fixed chart it is locally constant on the base set
(`IsSymplectic.isLocallyConstant_fiberClass`). A point `b'` near `b` is joined to `b` by a smooth
curve inside the base set (`TauCeti.eventually_exists_contMDiff_curve`), transport along which,
read in the chart, acts trivially on cohomology
(`TauCeti.IsEhresmannConnection.deRhamCohomology_map_parallelTransportInDiffeomorph_eq_id`).
Flattening that curve and one from `b` to `b₀` with `Real.smoothTransition` and concatenating
them gives a curve from `b'` to `b₀` whose transport is the composite
(`TauCeti.IsEhresmannConnection.parallelTransportIn_curveConcat_comp_smoothTransition`), so the
two classes agree (`TauCeti.deRhamCohomology.map_eq_of_eq_comp_of_map_eq_id`). If `b` is not
joined to `b₀`, neither is `b'` (`TauCeti.exists_contMDiff_curve_trans`), and both classes are `0`.

## Main results

* `IsSymplectic.deRhamCohomology_map_parallelTransportInDiffeomorph_eq`, in the namespace
  `TauCeti.IsEhresmannConnection`: transport along two smooth paths with the same ends, read in
  the same charts, induces the same map on the de Rham cohomology of the fibre.
* `IsSymplectic.fiberClass`, in the same namespace: the class at `b` that transport from `b₀`
  carries `c` to, with `IsSymplectic.fiberClass_eq`, `IsSymplectic.fiberClass_self` and
  `IsSymplectic.fiberClass_coordChange`.
* `IsSymplectic.isLocallyConstant_fiberClass`, in the same namespace: in a chart, the class is a
  locally constant function on the base set.
* `TauCeti.IsEhresmannConnection.parallelTransportIn_curveConcat`: transport along a
  concatenation of two curves, read in trivializations, is the composite of the transports.
* `TauCeti.IsEhresmannConnection.parallelTransportIn_curveConcat_comp_smoothTransition`: the
  same for two smooth curves that meet, flattened at their ends before they are concatenated.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5.
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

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

omit [CompleteSpace EF] [BoundarylessManifold IF F] in
/-- **Transport along a concatenation, read in trivializations.** Let `γ₁` and `γ₂` be smooth
curves in `B`, the first equal to `y` on `[1, ∞)` and the second equal to `y` on `(-∞, 0]`, and
let `e` and `e'` be trivializations of `proj` whose base sets contain `γ₁ 0` and `y`. For every
trivialization `e''`, transport along the concatenation `TauCeti.curveConcat γ₁ γ₂` from `0` to
`1`, read in `e` and `e''`, is transport along `γ₁` from `0` to `1` read in `e` and `e'`, followed
by transport along `γ₂` from `0` to `1` read in `e'` and `e''`. -/
theorem parallelTransportIn_curveConcat (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj) {γ₁ γ₂ : ℝ → B}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂) {y : B}
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂ : ∀ t ≤ 0, γ₂ t = y) {e e' : Bundle.Trivialization F proj}
    (e'' : Bundle.Trivialization F proj) (hs : γ₁ 0 ∈ e.baseSet) (hy : y ∈ e'.baseSet) :
    hD.parallelTransportIn e e'' (curveConcat γ₁ γ₂) 0 1 =
      hD.parallelTransportIn e' e'' γ₂ 0 1 ∘ hD.parallelTransportIn e e' γ₁ 0 1 := by
  have hf' : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj := hf.of_le (by simp)
  have h0 : curveConcat γ₁ γ₂ 0 = γ₁ 0 := by rw [curveConcat_of_le (by norm_num), mul_zero]
  have ht : γ₁ 1 ∈ e'.baseSet := (h₁ 1 le_rfl).symm ▸ hy
  funext v
  rw [comp_apply, hD.parallelTransportIn_def e' e'' γ₂, h₂ 0 le_rfl, ← h₁ 1 le_rfl,
    ← e'.fiberInclusionMap_apply ht,
    hD.fiberInclusionMap_parallelTransportIn le_top hf' hfp (hγ₁.of_le (by simp)) hs ht,
    e.fiberInclusionMap_apply hs, parallelTransportIn_def, h0,
    hD.parallelTransport_curveConcat le_top hf' hfp (hγ₁.of_le (by simp)) (hγ₂.of_le (by simp))
      h₁ h₂ (e.proj_symm_apply' hs)]

omit [CompleteSpace EF] [BoundarylessManifold IF F] in
/-- **Transport along two joined curves, read in trivializations.** Let `γ₁` and `γ₂` be smooth
curves in `B` with `γ₁ 1 = γ₂ 0`, and let `e` and `e'` be trivializations of `proj` whose base
sets contain `γ₁ 0` and `γ₂ 0`. For every trivialization `e''`, transport from `0` to `1` along
the concatenation of `γ₁ ∘ Real.smoothTransition` and `γ₂ ∘ Real.smoothTransition`, read in `e`
and `e''`, is transport along `γ₁` from `0` to `1` read in `e` and `e'`, followed by transport
along `γ₂` from `0` to `1` read in `e'` and `e''`. -/
theorem parallelTransportIn_curveConcat_comp_smoothTransition
    (hD : IsEhresmannConnection IM IB ∞ proj D) (hf : ContMDiff IM IB ∞ proj)
    (hfp : IsProperMap proj) {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂) (h : γ₁ 1 = γ₂ 0) {e e' : Bundle.Trivialization F proj}
    (e'' : Bundle.Trivialization F proj) (hs : γ₁ 0 ∈ e.baseSet) (hy : γ₂ 0 ∈ e'.baseSet) :
    hD.parallelTransportIn e e''
        (curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition)) 0 1 =
      hD.parallelTransportIn e' e'' γ₂ 0 1 ∘ hD.parallelTransportIn e e' γ₁ 0 1 := by
  have hf' : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj := hf.of_le (by simp)
  rw [parallelTransportIn_curveConcat hD hf hfp
      (hγ₁.comp Real.smoothTransition.contDiff.contMDiff)
      (hγ₂.comp Real.smoothTransition.contDiff.contMDiff)
      (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.one_of_one_le ht, h])
      (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.zero_of_nonpos ht]) e''
      (by rwa [comp_apply, Real.smoothTransition.zero]) hy,
    hD.parallelTransportIn_comp le_top hf' hfp (hγ₁.of_le (by simp))
      Real.smoothTransition.contDiff,
    hD.parallelTransportIn_comp le_top hf' hfp (hγ₂.of_le (by simp))
      Real.smoothTransition.contDiff, Real.smoothTransition.zero, Real.smoothTransition.one]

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
  exact deRhamCohomology.map_eq_of_eq_comp_of_map_eq_id _ _ _
    (funext fun v ↦ (T₂.apply_symm_apply _).symm) hid

open Classical in
/-- **The flat family of fibre classes.** Let `D` be a symplectic smooth Ehresmann connection on
a proper map with a smooth atlas `A`, and let `c` be a class in `H^k_dR(F)`, read in the chart
`A.trivAt b₀` over `b₀`. For a chart `A.trivAt p` and a point `b` of its base set,
`h.fiberClass hfp hA b₀ c p b hb` is the class that transport along a smooth curve from `b₀`
to `b` carries `c` to, read in `A.trivAt p`. It is defined as the pull-back of `c` along
transport from `b` to `b₀`, read in `A.trivAt p` at the start and in `A.trivAt b₀` at the end,
along some smooth curve `γ` with `γ 0 = b` and `γ 1 = b₀`; it does not depend on the curve
(`IsSymplectic.fiberClass_eq`, under `A.HasSymplecticTrivializationsAlongLoops IB IM σ`). If
no smooth curve joins `b` to `b₀`, it is `0` by convention. The proof that `D` is symplectic is
an argument only so that the definition sits in its namespace. -/
def IsSymplectic.fiberClass {hD : IsEhresmannConnection IM IB ∞ proj D}
    (_h : hD.IsSymplectic A σ) (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (b₀ : B)
    {k : ℕ} (c : deRhamCohomology IF F k) (p b : B) (hb : b ∈ (A.trivAt p).baseSet) :
    deRhamCohomology IF F k :=
  if hγ : ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ γ 0 = b ∧ γ 1 = b₀ then
    deRhamCohomology.map
      (hD.parallelTransportInDiffeomorph (A.trivAt p) (A.trivAt b₀) hγ.choose 0 1 le_top
        (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.choose_spec.1.of_le (by simp))
        (hA.contMDiffOn_trivAt p) (hA.contMDiffOn_trivAt_symm p) (hA.contMDiffOn_trivAt b₀)
        (hA.contMDiffOn_trivAt_symm b₀) (by rw [hγ.choose_spec.2.1]; exact hb)
        (by rw [hγ.choose_spec.2.2]; exact A.mem_baseSet_trivAt b₀))
      (Diffeomorph.contMDiff _) k c
  else 0

omit [CompleteSpace EF] [BoundarylessManifold IF F] in
open Classical in
theorem IsSymplectic.fiberClass_def {hD : IsEhresmannConnection IM IB ∞ proj D}
    (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (b₀ : B)
    {k : ℕ} (c : deRhamCohomology IF F k) (p b : B) (hb : b ∈ (A.trivAt p).baseSet) :
    h.fiberClass hfp hA b₀ c p b hb =
      if hγ : ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ γ 0 = b ∧ γ 1 = b₀ then
        deRhamCohomology.map
          (hD.parallelTransportInDiffeomorph (A.trivAt p) (A.trivAt b₀) hγ.choose 0 1 le_top
            (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.choose_spec.1.of_le (by simp))
            (hA.contMDiffOn_trivAt p) (hA.contMDiffOn_trivAt_symm p) (hA.contMDiffOn_trivAt b₀)
            (hA.contMDiffOn_trivAt_symm b₀) (by rw [hγ.choose_spec.2.1]; exact hb)
            (by rw [hγ.choose_spec.2.2]; exact A.mem_baseSet_trivAt b₀))
          (Diffeomorph.contMDiff _) k c
      else 0 :=
  (rfl)

variable {hD : IsEhresmannConnection IM IB ∞ proj D}

/-- **The fibre class along a given curve.** If every smooth `1`-periodic loop has a symplectic
trivialization along it, then for every smooth curve `γ` with `γ 0 = b` and
`γ 1 = b₀`, the fibre class at `b`, read in `A.trivAt p`, is the pull-back of `c` along
transport along `γ` from `0` to `1`, read in `A.trivAt p` at the start and in `A.trivAt b₀` at
the end. -/
theorem IsSymplectic.fiberClass_eq (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ)
    {b₀ : B} {k : ℕ} (c : deRhamCohomology IF F k) {p b : B} (hb : b ∈ (A.trivAt p).baseSet)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (h₀ : γ 0 = b) (h₁ : γ 1 = b₀) :
    h.fiberClass hfp hA b₀ c p b hb =
      deRhamCohomology.map
        (hD.parallelTransportInDiffeomorph (A.trivAt p) (A.trivAt b₀) γ 0 1 le_top
          (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp))
          (hA.contMDiffOn_trivAt p) (hA.contMDiffOn_trivAt_symm p) (hA.contMDiffOn_trivAt b₀)
          (hA.contMDiffOn_trivAt_symm b₀) (h₀ ▸ hb) (h₁ ▸ A.mem_baseSet_trivAt b₀))
        (Diffeomorph.contMDiff _) k c := by
  have hex : ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ γ 0 = b ∧ γ 1 = b₀ := ⟨γ, hγ, h₀, h₁⟩
  simp only [fiberClass_def, hex, ↓reduceDIte]
  exact LinearMap.congr_fun (h.deRhamCohomology_map_parallelTransportInDiffeomorph_eq hfp hA hL
    hex.choose_spec.1 hγ (hex.choose_spec.2.1.trans h₀.symm)
    (hex.choose_spec.2.2.trans h₁.symm) _ _ _ _ k) c

omit [CompleteSpace EF] [BoundarylessManifold IF F] in
/-- If no smooth curve joins `b` to `b₀`, the fibre class at `b` is `0`. -/
theorem IsSymplectic.fiberClass_of_not_exists (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM)
    {b₀ : B} {k : ℕ} (c : deRhamCohomology IF F k) {p b : B} (hb : b ∈ (A.trivAt p).baseSet)
    (hγ : ¬∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ γ 0 = b ∧ γ 1 = b₀) :
    h.fiberClass hfp hA b₀ c p b hb = 0 := by
  simp only [fiberClass_def, hγ, ↓reduceDIte]

/-- **The fibre class at the base point.** If every smooth `1`-periodic loop has a symplectic
trivialization along it, then, read in the chart `A.trivAt b₀`, the fibre class at `b₀` is `c`:
transport along the constant curve is the identity. -/
theorem IsSymplectic.fiberClass_self (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ)
    (b₀ : B) {k : ℕ} (c : deRhamCohomology IF F k) :
    h.fiberClass hfp hA b₀ c b₀ b₀ (A.mem_baseSet_trivAt b₀) = c := by
  rw [h.fiberClass_eq hfp hA hL c _ contMDiff_const rfl rfl]
  refine (LinearMap.congr_fun
    (deRhamCohomology.map_congr _ contMDiff_id (funext fun v ↦ ?_) k) c).trans ?_
  · rw [coe_parallelTransportInDiffeomorph, id,
      hD.parallelTransportIn_const (by simp) (hA.contMDiff_proj.of_le (by simp))
        (A.mem_baseSet_trivAt b₀)]
  · rw [deRhamCohomology.map_id, LinearMap.id_apply]

omit [CompleteSpace EF] [BoundarylessManifold IF F] in
/-- **The fibre class in two charts.** If `b` lies in the base sets of `A.trivAt p` and
`A.trivAt p'`, the fibre class at `b` read in `A.trivAt p` is the pull-back of the fibre class at
`b` read in `A.trivAt p'` along the coordinate change from `A.trivAt p` to `A.trivAt p'` over
`b`. -/
theorem IsSymplectic.fiberClass_coordChange (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (b₀ : B) {k : ℕ} (c : deRhamCohomology IF F k) {p p' b : B}
    (hb : b ∈ (A.trivAt p).baseSet) (hb' : b ∈ (A.trivAt p').baseSet) :
    h.fiberClass hfp hA b₀ c p b hb =
      deRhamCohomology.map
        ((A.trivAt p).coordChangeDiffeomorph (A.trivAt p') (hA.contMDiffOn_trivAt p)
          (hA.contMDiffOn_trivAt_symm p) (hA.contMDiffOn_trivAt p')
          (hA.contMDiffOn_trivAt_symm p') hb hb')
        (Diffeomorph.contMDiff _) k (h.fiberClass hfp hA b₀ c p' b hb') := by
  by_cases hex : ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ γ 0 = b ∧ γ 1 = b₀
  · set γ := hex.choose
    have h₀ : γ 0 = b := hex.choose_spec.2.1
    simp only [h.fiberClass_def, hex, ↓reduceDIte]
    rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
    refine LinearMap.congr_fun (deRhamCohomology.map_congr _ _ (funext fun v ↦ ?_) k) c
    rw [comp_apply, coe_parallelTransportInDiffeomorph, coe_parallelTransportInDiffeomorph,
      Bundle.Trivialization.coe_coordChangeDiffeomorph,
      hD.parallelTransportIn_coordChange_left (γ := γ) (h₀ ▸ hb') (h₀ ▸ hb), h₀]
  · rw [h.fiberClass_of_not_exists hfp hA c hb hex,
      h.fiberClass_of_not_exists hfp hA c hb' hex, map_zero]

/-- **The fibre class near a point.** If every smooth `1`-periodic loop has a symplectic
trivialization along it, then every `b'` close enough to a point `b` of the base set of
`A.trivAt p` lies in that base set, and the fibre classes at `b'` and at `b`, both read in
`A.trivAt p`, are equal. -/
theorem IsSymplectic.eventually_fiberClass_eq (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ)
    (b₀ : B) {k : ℕ} (c : deRhamCohomology IF F k) {p b : B} (hb : b ∈ (A.trivAt p).baseSet) :
    ∀ᶠ b' in 𝓝 b, ∃ hb' : b' ∈ (A.trivAt p).baseSet,
      h.fiberClass hfp hA b₀ c p b' hb' = h.fiberClass hfp hA b₀ c p b hb := by
  filter_upwards [eventually_exists_contMDiff_curve (I := IB) (n := ⊤)
    ((A.trivAt p).open_baseSet.mem_nhds hb)] with b' ⟨γ, hγ, h₀, h₁, hγe⟩
  have hb' : b' ∈ (A.trivAt p).baseSet := h₁ 1 le_rfl ▸ hγe 1
  refine ⟨hb', ?_⟩
  by_cases hex : ∃ δ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ δ ∧ δ 0 = b ∧ δ 1 = b₀
  swap
  · -- If `b` is not joined to `b₀`, neither is `b'`, since `γ` joins `b` to `b'`.
    exact (h.fiberClass_of_not_exists hfp hA c hb' fun h' ↦
      hex (exists_contMDiff_curve_trans ⟨γ, hγ, h₀ 0 le_rfl, h₁ 1 le_rfl⟩ h')).trans
      (h.fiberClass_of_not_exists hfp hA c hb hex).symm
  -- The curve `η` runs back along `γ` from `b'` to `b`, inside the base set of `A.trivAt p`, so
  -- transport along it, read in `A.trivAt p`, acts trivially on cohomology.
  have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ ↦ 1 - s :=
    (by fun_prop : ContDiff ℝ ∞ fun s : ℝ ↦ 1 - s).contMDiff
  set η := γ ∘ fun s ↦ 1 - s
  have hη : ContMDiff 𝓘(ℝ, ℝ) IB ∞ η := hγ.comp hr
  have hη₀ : η 0 = b' := h₁ _ (by norm_num)
  have hη₁ : η 1 = b := h₀ _ (by norm_num)
  have hηe : MapsTo η (uIcc 0 1) (A.trivAt p).baseSet := fun t _ ↦ hγe _
  set Tη := hD.parallelTransportInDiffeomorph (A.trivAt p) (A.trivAt p) η 0 1 le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp (hη.of_le (by simp)) (hA.contMDiffOn_trivAt p)
    (hA.contMDiffOn_trivAt_symm p) (hA.contMDiffOn_trivAt p) (hA.contMDiffOn_trivAt_symm p)
    (hηe left_mem_uIcc) (hηe right_mem_uIcc) with hTη
  have hid : deRhamCohomology.map Tη Tη.contMDiff k = LinearMap.id :=
    hD.deRhamCohomology_map_parallelTransportInDiffeomorph_eq_id _ η 0 1 hA.contMDiff_proj hfp
      hη (hA.contMDiffOn_trivAt p) (hA.contMDiffOn_trivAt_symm p) hηe k
  -- Join `η` to a curve `δ` from `b` to `b₀`: transport along the result is the composite.
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := hex
  rw [h.fiberClass_eq hfp hA hL c hb'
      (hη.curveConcat_comp_smoothTransition hδ (hη₁.trans hδ0.symm))
      ((curveConcat_comp_smoothTransition_zero η δ).trans hη₀)
      ((curveConcat_comp_smoothTransition_one η δ).trans hδ1),
    h.fiberClass_eq hfp hA hL c hb hδ hδ0 hδ1]
  refine LinearMap.congr_fun (deRhamCohomology.map_eq_of_eq_comp_of_map_eq_id Tη.contMDiff _ _
    (funext fun v ↦ ?_) hid) c
  rw [comp_apply, hTη, coe_parallelTransportInDiffeomorph, coe_parallelTransportInDiffeomorph,
    coe_parallelTransportInDiffeomorph,
    parallelTransportIn_curveConcat_comp_smoothTransition hD hA.contMDiff_proj hfp hη hδ
      (hη₁.trans hδ0.symm) _ (hηe left_mem_uIcc) (hδ0 ▸ hb), comp_apply]

/-- **The fibre class is locally constant.** If every smooth `1`-periodic loop has a symplectic
trivialization along it, then on the base set of a chart `A.trivAt p`, the fibre class read in
`A.trivAt p` is a locally constant function of the point. -/
theorem IsSymplectic.isLocallyConstant_fiberClass (h : hD.IsSymplectic A σ)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ) (b₀ : B) {k : ℕ}
    (c : deRhamCohomology IF F k) (p : B) :
    IsLocallyConstant fun b : (A.trivAt p).baseSet ↦ h.fiberClass hfp hA b₀ c p b b.property :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun b ↦
    ((continuous_subtypeVal.tendsto b).eventually
      (h.eventually_fiberClass_eq hfp hA hL b₀ c b.property)).mono fun _ ⟨_, hb'⟩ ↦ hb'

end IsEhresmannConnection

end TauCeti

end
