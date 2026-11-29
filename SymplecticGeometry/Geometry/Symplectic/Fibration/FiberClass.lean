/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import TauCeti.Geometry.Manifold.DeRham.Map
import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Truncate
import SymplecticGeometry.Geometry.Manifold.DeRham.Map
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.DeRham
import TauCeti.Geometry.Manifold.DeRham.Diffeotopy
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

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
Concatenating that curve with one from `b` to `b₀` gives a curve from `b'` to `b₀` whose
transport is the composite (`TauCeti.IsEhresmannConnection.parallelTransportIn_curveConcat`), and
the same concatenation, as in the proof of `TauCeti.exists_contMDiff_curve`, shows that `b'` is
joined to `b₀` exactly when `b` is.

For a class `c` of degree one, over a σ-compact base, a single smooth one-form `α` on `M`
represents all these classes at once: its pull-back along each fibre inclusion of a chart of `A`
is closed, with the fibre class as its class (`IsSymplectic.exists_oneForm_fiberClass`). Each
point `q` has an open neighbourhood `U q` in the base set of `A.trivAt q` on which the fibre class
read in `A.trivAt q` is its value at `q`. Pull a closed representative of that value back along
the fibre coordinate of `A.trivAt q`, and glue these forms with the weights `ρ q ∘ proj` of a
smooth partition of unity `ρ` of `B` subordinate to `U`
(`SmoothPartitionOfUnity.isSmoothForm_sum_finsupport_smul`). The weights are constant on a fibre,
so there `α` pulls back to a combination, with weights summing to one, of pull-backs of the
representatives along coordinate changes (`TauCeti.mpullback_sum_smul`,
`TauCeti.mpullback_comp_at`), each closed and in the fibre class by
`IsSymplectic.fiberClass_coordChange`.

Such a form also sees the class `c` itself on every slice of a symplectic trivialization `Φ`
along a smooth curve `γ` from `b₀` that starts at the chart `A.trivAt b₀`
(`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.mk_mpullback_eq`). For a time
`s ∈ [0, 1]`, the slice at `s` is the fibre inclusion of the chart at `γ s` after the slice read
in that chart, so the pull-back has the class that this slice pulls the fibre class at `γ s` back
to. Computing the fibre class along `u ↦ γ (s - s u)` (`IsSymplectic.fiberClass_eq`,
`TauCeti.IsEhresmannConnection.parallelTransportIn_comp`), that class is the image of `c` under
transport back from `s` to `0` read in `Φ`. This is a time slice of the diffeotopy that
these transports form, the final map of its truncation at `s`
(`TauCeti.Diffeotopy.final_truncate`), so it acts trivially on cohomology
(`TauCeti.deRhamCohomology.map_final`). Other times reduce to `[0, 1)` by periodicity.

## Main results

* `IsSymplectic.deRhamCohomology_map_parallelTransportInDiffeomorph_eq`, in the namespace
  `TauCeti.IsEhresmannConnection`: transport along two smooth paths with the same ends, read in
  the same charts, induces the same map on the de Rham cohomology of the fibre.
* `IsSymplectic.fiberClass`, in the same namespace: the class at `b` that transport from `b₀`
  carries `c` to, with `IsSymplectic.fiberClass_eq`, `IsSymplectic.fiberClass_self` and
  `IsSymplectic.fiberClass_coordChange`.
* `IsSymplectic.isLocallyConstant_fiberClass`, in the same namespace: in a chart, the class is a
  locally constant function on the base set.
* `IsSymplectic.exists_oneForm_fiberClass`, in the same namespace: for a class of degree one, a
  smooth one-form on `M` whose pull-back along every fibre inclusion of the atlas is closed and
  represents the fibre class.
* `TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.mk_mpullback_eq`: such a form pulls back
  along every slice of a symplectic trivialization that starts at the chart at `b₀` to a closed
  form in the class `c`.
* `TauCeti.IsEhresmannConnection.parallelTransportIn_curveConcat`: transport along a
  concatenation of two curves, read in trivializations, is the composite of the transports.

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
trivialization along it, then for every `b'` close enough to a point `b` of the base set of
`A.trivAt p`, if `b'` lies in that base set too, the fibre classes at `b'` and at `b`, both read
in `A.trivAt p`, are equal. -/
theorem IsSymplectic.eventually_fiberClass_eq (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ)
    (b₀ : B) {k : ℕ} (c : deRhamCohomology IF F k) {p b : B} (hb : b ∈ (A.trivAt p).baseSet) :
    ∀ᶠ b' in 𝓝 b, ∀ hb' : b' ∈ (A.trivAt p).baseSet,
      h.fiberClass hfp hA b₀ c p b' hb' = h.fiberClass hfp hA b₀ c p b hb := by
  filter_upwards [eventually_exists_contMDiff_curve (I := IB) (n := ⊤)
    ((A.trivAt p).open_baseSet.mem_nhds hb)] with b' ⟨γ, hγ, h₀, h₁, hγe⟩ hb'
  -- Smooth curves that start at a point, flattened at their ends, and concatenations with them.
  have hflat {δ : ℝ → B} (hδ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ δ) {x : B} (hδ0 : δ 0 = x) :
      ContMDiff 𝓘(ℝ, ℝ) IB ∞ (δ ∘ Real.smoothTransition) ∧
        ∀ t ≤ 0, (δ ∘ Real.smoothTransition) t = x :=
    ⟨hδ.comp Real.smoothTransition.contDiff.contMDiff, fun t ht ↦ by
      rw [comp_apply, Real.smoothTransition.zero_of_nonpos ht, hδ0]⟩
  have hend {δ : ℝ → B} {x : B} (hδ1 : δ 1 = x) {γ' : ℝ → B} :
      curveConcat γ' (δ ∘ Real.smoothTransition) 1 = x := by
    rw [curveConcat_of_lt (by norm_num), comp_apply, show (3 * 1 - 2 : ℝ) = 1 by norm_num,
      Real.smoothTransition.one, hδ1]
  by_cases hex : ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ γ 0 = b ∧ γ 1 = b₀
  swap
  · -- If `b` is not joined to `b₀`, neither is `b'`, since `γ` joins `b` to `b'`.
    refine (h.fiberClass_of_not_exists hfp hA c hb' fun ⟨δ, hδ, hδ0, hδ1⟩ ↦ hex ?_).trans
      (h.fiberClass_of_not_exists hfp hA c hb hex).symm
    obtain ⟨hc₂, hc₂₀⟩ := hflat hδ hδ0
    exact ⟨curveConcat γ (δ ∘ Real.smoothTransition), hγ.curveConcat hc₂ h₁ hc₂₀,
      by rw [curveConcat_of_le (by norm_num), mul_zero, h₀ 0 le_rfl], hend hδ1⟩
  -- The curve `η` runs back along `γ` from `b'` to `b`, inside the base set of `A.trivAt p`, so
  -- transport along it, read in `A.trivAt p`, acts trivially on cohomology.
  have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ ↦ 1 - s :=
    (by fun_prop : ContDiff ℝ ∞ fun s : ℝ ↦ 1 - s).contMDiff
  set η := γ ∘ fun s ↦ 1 - s
  have hη : ContMDiff 𝓘(ℝ, ℝ) IB ∞ η := hγ.comp hr
  have hη₀ : ∀ t ≤ 0, η t = b' := fun t ht ↦ h₁ _ (by linarith)
  have hη₁ : ∀ t, 1 ≤ t → η t = b := fun t ht ↦ h₀ _ (by linarith)
  have hηe : MapsTo η (uIcc 0 1) (A.trivAt p).baseSet := fun t _ ↦ hγe _
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj := hA.contMDiff_proj.of_le (by simp)
  set Tη := hD.parallelTransportInDiffeomorph (A.trivAt p) (A.trivAt p) η 0 1 le_top hf hfp
    (hη.of_le (by simp)) (hA.contMDiffOn_trivAt p) (hA.contMDiffOn_trivAt_symm p)
    (hA.contMDiffOn_trivAt p) (hA.contMDiffOn_trivAt_symm p) (hηe left_mem_uIcc)
    (hηe right_mem_uIcc) with hTη
  have hid : deRhamCohomology.map Tη Tη.contMDiff k = LinearMap.id :=
    hD.deRhamCohomology_map_parallelTransportInDiffeomorph_eq_id _ η 0 1 hA.contMDiff_proj hfp
      hη (hA.contMDiffOn_trivAt p) (hA.contMDiffOn_trivAt_symm p) hηe k
  have key (T₁ T₂ : F ≃ₘ⟮IF, IF⟯ F) (hT : ⇑T₁ = T₂ ∘ Tη) :
      deRhamCohomology.map T₁ T₁.contMDiff k = deRhamCohomology.map T₂ T₂.contMDiff k := by
    rw [deRhamCohomology.map_congr _ (T₂.contMDiff.comp Tη.contMDiff) hT,
      deRhamCohomology.map_comp _ _ Tη.contMDiff T₂.contMDiff, hid, LinearMap.id_comp]
  -- Join `η` to a curve `δ` from `b` to `b₀`: transport along the result is the composite.
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := hex
  obtain ⟨hc₂, hc₂₀⟩ := hflat hδ hδ0
  have hc0 : curveConcat η (δ ∘ Real.smoothTransition) 0 = b' := by
    rw [curveConcat_of_le (by norm_num), mul_zero, hη₀ 0 le_rfl]
  rw [h.fiberClass_eq hfp hA hL c hb' (hη.curveConcat hc₂ hη₁ hc₂₀) hc0 (hend hδ1),
    h.fiberClass_eq hfp hA hL c hb hδ hδ0 hδ1]
  refine LinearMap.congr_fun (key _ _ (funext fun v ↦ ?_)) c
  rw [comp_apply, hTη, coe_parallelTransportInDiffeomorph, coe_parallelTransportInDiffeomorph,
    coe_parallelTransportInDiffeomorph,
    parallelTransportIn_curveConcat hD hA.contMDiff_proj hfp hη hc₂ hη₁ hc₂₀ _
      (hηe left_mem_uIcc) hb, comp_apply,
    hD.parallelTransportIn_comp le_top hf hfp (hδ.of_le (by simp))
      Real.smoothTransition.contDiff, Real.smoothTransition.zero, Real.smoothTransition.one]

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
      (h.eventually_fiberClass_eq hfp hA hL b₀ c b.property)).mono fun b' hb' ↦ hb' b'.property

/-- **A one-form representing the fibre classes.** Let `D` be a symplectic smooth Ehresmann
connection on a proper map with a smooth atlas `A`, over a σ-compact base, such that every smooth
`1`-periodic loop has a symplectic trivialization along it, and let `c` be a class in `H¹_dR(F)`,
read in the chart `A.trivAt b₀`. Then some smooth one-form `α` on `M` pulls back, along the fibre
inclusion `v ↦ (A.trivAt p)⁻¹ (b, v)` of every chart `A.trivAt p` over every point `b` of its base
set, to a closed form whose class is the fibre class `h.fiberClass hfp hA b₀ c p b hb`. -/
theorem IsSymplectic.exists_oneForm_fiberClass [SigmaCompactSpace B] (h : hD.IsSymplectic A σ)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ) (b₀ : B)
    (c : deRhamCohomology IF F 1) :
    ∃ α : SmoothForm IM M ℝ 1, ∀ (p b : B) (hb : b ∈ (A.trivAt p).baseSet),
      ∃ hα : SmoothForm.mpullback ((A.trivAt p).fiberInclusionMap hb)
          ((A.trivAt p).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm p) hb) α ∈
          closedForms IF F 1,
        deRhamCohomology.mk IF 1 ⟨_, hα⟩ = h.fiberClass hfp hA b₀ c p b hb := by
  classical
  have hproj := hA.contMDiff_proj
  -- Around each `q`, an open set `U q` of the base set of `A.trivAt q` on which the fibre class,
  -- read in `A.trivAt q`, is its value at `q`.
  have hU (q : B) : ∃ U : Set B, IsOpen U ∧ q ∈ U ∧ U ⊆ (A.trivAt q).baseSet ∧
      ∀ b (hb : b ∈ (A.trivAt q).baseSet), b ∈ U →
        h.fiberClass hfp hA b₀ c q b hb =
          h.fiberClass hfp hA b₀ c q q (A.mem_baseSet_trivAt q) := by
    obtain ⟨t, ht, hto, hqt⟩ := eventually_nhds_iff.1
      (h.eventually_fiberClass_eq hfp hA hL b₀ c (A.mem_baseSet_trivAt q))
    exact ⟨t ∩ (A.trivAt q).baseSet, hto.inter (A.trivAt q).open_baseSet,
      ⟨hqt, A.mem_baseSet_trivAt q⟩, inter_subset_right, fun b hb hbU ↦ ht b hbU.1 hb⟩
  choose U hUo hqU hUe hUc using hU
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ U hUo
    fun q _ ↦ mem_iUnion.2 ⟨q, hqU q⟩
  -- A closed representative `β q` of the fibre class at `q`, read in `A.trivAt q`, and its
  -- pull-back `θ q` along the fibre coordinate of `A.trivAt q`.
  choose β hβ using fun q ↦ deRhamCohomology.mk_surjective IF 1
    (h.fiberClass hfp hA b₀ c q q (A.mem_baseSet_trivAt q))
  set θ : B → RoughForm IM M ℝ 1 := fun q ↦
    TauCeti.mpullback IM IF (fun y ↦ (A.trivAt q y).2) (β q).val.val
  -- The glued form `α = ∑ q, (ρ q ∘ proj) • θ q`.
  have hsmooth : IsSmoothForm IM ∞ fun x ↦ ∑ q ∈ ρ.finsupport (proj x), ρ q (proj x) • θ q x :=
    SmoothPartitionOfUnity.isSmoothForm_sum_finsupport_smul hproj.continuous fun q ↦
      isSmoothForm_fun_smul_mpullback ((ρ q).contMDiff.comp hproj)
        ((hUo q).preimage hproj.continuous)
        ((tsupport_comp_subset_preimage _ hproj.continuous).trans (preimage_mono (hρ q)))
        (fun x hx ↦ hA.contMDiffAt_snd_trivAt (hUe q hx)) (by simp) (β q).val.isSmoothForm
  refine ⟨⟨_, hsmooth.mem_smoothBundleForms⟩, fun p b hb ↦ ?_⟩
  set e := A.trivAt p
  set j := e.fiberInclusionMap hb
  have hj : ContMDiff IF IM ∞ j := e.contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm p) hb
  -- The indices whose weight does not vanish at `b` are charts over `b`.
  have hmemU (q : B) (hq : q ∈ ρ.finsupport b) : b ∈ U q := hρ.mem_of_mem_finsupport hq
  have hmem (q : B) (hq : q ∈ ρ.finsupport b) : b ∈ (A.trivAt q).baseSet := hUe q (hmemU q hq)
  -- The coordinate change from `e` to `A.trivAt q` over `b`, and the pull-back of `β q` along it.
  let φ (q : B) (hq : b ∈ (A.trivAt q).baseSet) : F ≃ₘ⟮IF, IF⟯ F :=
    e.coordChangeDiffeomorph (A.trivAt q) (hA.contMDiffOn_trivAt p)
      (hA.contMDiffOn_trivAt_symm p) (hA.contMDiffOn_trivAt q) (hA.contMDiffOn_trivAt_symm q) hb hq
  let Ψ (q : B) : closedForms IF F 1 := if hq : b ∈ (A.trivAt q).baseSet then
    closedForms.mpullback (φ q hq) (φ q hq).contMDiff 1 (β q) else 0
  have hΨ (q : B) (hq : b ∈ (A.trivAt q).baseSet) :
      Ψ q = closedForms.mpullback (φ q hq) (φ q hq).contMDiff 1 (β q) := by
    simp only [Ψ, hq, ↓reduceDIte]
  -- On the fibre over `b`, the pull-back of `α` is the sum of the `Ψ q` with the weights `ρ q b`.
  have key : (SmoothForm.mpullback j hj ⟨_, hsmooth.mem_smoothBundleForms⟩).val =
      ((∑ q ∈ ρ.finsupport b, ρ q b • Ψ q : closedForms IF F 1) : SmoothForm IF F ℝ 1).val := by
    rw [SmoothForm.coe_mpullback]
    refine (mpullback_sum_smul (I := IF) (I' := IM) j (fun y ↦ ρ.finsupport (proj y))
      (fun q y ↦ ρ q (proj y)) θ).trans (funext fun v ↦ ?_)
    simp only [j, e.proj_fiberInclusionMap hb v, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hΨ q (hmem q hq), closedForms.coe_mpullback, SmoothForm.coe_mpullback]
    congr 1
    -- The coordinate change is the fibre coordinate of `A.trivAt q` along the fibre inclusion.
    have hcomp : (fun y ↦ (A.trivAt q y).2) ∘ j = ⇑(φ q (hmem q hq)) := funext fun w ↦ by
      rw [comp_apply, e.fiberInclusionMap_apply hb,
        Bundle.Trivialization.coe_coordChangeDiffeomorph,
        ← e.mk_coordChange (A.trivAt q) hb (hmem q hq) w]
    rw [← hcomp, mpullback_comp_at (hj.mdifferentiableAt (by simp))
      ((hA.contMDiffAt_snd_trivAt
        (by rw [e.proj_fiberInclusionMap hb v]; exact hmem q hq)).mdifferentiableAt
        (by simp))]
  have hα : SmoothForm.mpullback j hj ⟨_, hsmooth.mem_smoothBundleForms⟩ ∈ closedForms IF F 1 := by
    rw [Subtype.ext key]
    exact Submodule.coe_mem _
  refine ⟨hα, ?_⟩
  rw [show (⟨_, hα⟩ : closedForms IF F 1) = ∑ q ∈ ρ.finsupport b, ρ q b • Ψ q from
    Subtype.ext (Subtype.ext key), map_sum]
  -- Each `Ψ q` has the class of the fibre class at `b`, read in `e`, and the weights sum to `1`.
  rw [Finset.sum_congr rfl fun q hq ↦ show deRhamCohomology.mk IF 1 (ρ q b • Ψ q) =
      ρ q b • h.fiberClass hfp hA b₀ c p b hb by
    rw [map_smul, hΨ q (hmem q hq), ← deRhamCohomology.map_mk, hβ,
      ← hUc q b (hmem q hq) (hmemU q hq), ← h.fiberClass_coordChange hfp hA b₀ c hb (hmem q hq)],
    ← Finset.sum_smul, ρ.sum_finsupport b (mem_univ b), one_smul]

end IsEhresmannConnection

namespace MapFiber.Atlas.IsSymplecticTrivializationAlong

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
  {σ : SmoothTwoForm IF F} {hD : IsEhresmannConnection IM IB ∞ proj D}

/-- **Slices of a normalized trivialization see the class `c`.** Let `D` be a symplectic smooth
Ehresmann connection on a proper map with a smooth atlas `A`, such that every smooth `1`-periodic
loop has a symplectic trivialization along it, and let `c` be a class in `H^k_dR(F)`, read in the
chart `A.trivAt b₀`. Let `α` be a smooth `k`-form on `M` whose pull-back along the fibre inclusion
of every chart `A.trivAt p` over every point `b` of its base set is closed, with class the fibre
class `h.fiberClass hfp hA b₀ c p b hb` (as `IsSymplectic.exists_oneForm_fiberClass` gives for
`k = 1`). Let `Φ` be a symplectic trivialization along a smooth curve `γ` with `γ 0 = b₀` that
starts at the chart `A.trivAt b₀`: `Φ (0, v)` is the point with coordinates `(γ 0, v)`. Then for
every time `t`, the pull-back of `α` along the slice `v ↦ Φ (t, v)` is closed, with class `c`. -/
theorem mk_mpullback_eq {γ : ℝ → B} {Φ : ℝ × F → M}
    (hΦ : A.IsSymplecticTrivializationAlong IM σ γ Φ) (h : hD.IsSymplectic A σ)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    {b₀ : B} (hγ₀ : γ 0 = b₀)
    (h₀ : ∀ v, Φ (0, v) = (A.trivAt b₀).toOpenPartialHomeomorph.symm (γ 0, v)) {k : ℕ}
    {c : deRhamCohomology IF F k} {α : SmoothForm IM M ℝ k}
    (hα : ∀ (p b : B) (hb : b ∈ (A.trivAt p).baseSet),
      ∃ hα : SmoothForm.mpullback ((A.trivAt p).fiberInclusionMap hb)
          ((A.trivAt p).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm p) hb) α ∈
          closedForms IF F k,
        deRhamCohomology.mk IF k ⟨_, hα⟩ = h.fiberClass hfp hA b₀ c p b hb)
    (t : ℝ) :
    ∃ hαt : SmoothForm.mpullback (fun v ↦ Φ (t, v))
        (hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) α ∈ closedForms IF F k,
      deRhamCohomology.mk IF k ⟨_, hαt⟩ = c := by
  subst hγ₀
  have hsl (s : ℝ) : ContMDiff IF IM ∞ fun v ↦ Φ (s, v) :=
    hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- The slices only depend on the time modulo `1`, so it suffices to treat `s ∈ [0, 1]`.
  suffices H : ∀ s ∈ Icc (0 : ℝ) 1, ∃ hαs : SmoothForm.mpullback _ (hsl s) α ∈ closedForms IF F k,
      deRhamCohomology.mk IF k ⟨_, hαs⟩ = c by
    have hper : (fun v ↦ Φ (Int.fract t, v)) = fun v ↦ Φ (t, v) := funext fun v ↦ by
      rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ)]
      exact
        (show Periodic (fun s ↦ Φ (s, v)) 1 from fun s ↦ hΦ.periodic s v).sub_int_mul_eq ⌊t⌋
    obtain ⟨hαs, hcs⟩ := H _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [SmoothForm.mpullback_congr _ (hsl t) hper] at hαs
    refine ⟨hαs, ?_⟩
    rw [← hcs]
    congr 2
    exact (SmoothForm.mpullback_congr _ _ hper α).symm
  intro s hs
  set b := γ s
  have hb : γ s ∈ (A.trivAt b).baseSet := A.mem_baseSet_trivAt b
  set j := (A.trivAt b).fiberInclusionMap hb
  have hj := (A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb
  set g := hΦ.diffeomorph s b hb
  obtain ⟨hαb, hcb⟩ := hα b b hb
  -- The slice at `s` is the fibre inclusion of the chart at `γ s` after the slice read in it.
  have hc : j ∘ g = fun v ↦ Φ (s, v) := funext fun v ↦ by
    rw [comp_apply, Bundle.Trivialization.fiberInclusionMap_apply, hΦ.symm_apply_diffeomorph]
  have hpb : SmoothForm.mpullback _ (hsl s) α =
      SmoothForm.mpullback g g.contMDiff (SmoothForm.mpullback j hj α) := by
    rw [← SmoothForm.mpullback_congr (hj.comp g.contMDiff) (hsl s) hc,
      SmoothForm.mpullback_comp _ _ g.contMDiff hj, LinearMap.comp_apply]
  have hαs : SmoothForm.mpullback _ (hsl s) α ∈ closedForms IF F k :=
    hpb ▸ SmoothForm.mpullback_mem_closedForms g g.contMDiff hαb
  refine ⟨hαs, ?_⟩
  rw [← deRhamCohomology.map_mk_eq_mk_of_mpullback_eq g.contMDiff (α := ⟨_, hαb⟩) hpb.symm, hcb]
  -- The fibre class at `γ s` is computed along the curve `u ↦ γ (s - s u)` back to `γ 0`.
  set φ : ℝ → ℝ := fun u ↦ s - s * u
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hγφ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ (γ ∘ φ) := hγ.comp hφ.contMDiff
  rw [h.fiberClass_eq hfp hA hL c hb hγφ (by simp [φ]) (by simp [φ]),
    ← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
  -- Transport back along `γ ∘ φ`, after `g`, is transport back from `s` to `0` read in `Φ`.
  set ψ := hΦ.transportBack hD hfp hA hγ
  have hψ : (⇑(hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt (γ 0)) (γ ∘ φ) 0 1
      le_top (hA.contMDiff_proj.of_le (by simp)) hfp (hγφ.of_le (by simp))
      (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt (γ 0))
      (hA.contMDiffOn_trivAt_symm (γ 0)) (by simpa [φ] using hb)
      (by simpa [φ] using A.mem_baseSet_trivAt (γ 0))) ∘ ⇑g) = ⇑(ψ s) := funext fun w ↦ by
    have hg0 (x : F) : (hΦ.diffeomorph 0 (γ 0) (A.mem_baseSet_trivAt _)).symm x = x := by
      have hd : hΦ.diffeomorph 0 (γ 0) (A.mem_baseSet_trivAt _) x = x := by
        rw [diffeomorph_apply, h₀, (A.trivAt (γ 0)).apply_symm_apply' (A.mem_baseSet_trivAt _)]
      conv_lhs => rw [← hd]
      exact Diffeomorph.symm_apply_apply _ _
    rw [comp_apply, IsEhresmannConnection.coe_parallelTransportInDiffeomorph,
      hD.parallelTransportIn_comp le_top (hA.contMDiff_proj.of_le (by simp)) hfp
        (hγ.of_le (by simp)) (hφ.of_le (by simp)),
      IsEhresmannConnection.parallelTransportIn_def, transportBack_apply, hg0]
    simp only [φ, mul_zero, sub_zero, mul_one, sub_self, b, g, hΦ.symm_apply_diffeomorph]
  rw [deRhamCohomology.map_congr _ (ψ s).contMDiff hψ]
  -- Transport back from `s` is a time slice of a diffeotopy, so it acts trivially.
  have hψs : ψ s = (Diffeotopy.ofReal ψ (hΦ.contMDiff_transportBack hD hfp hA hγ)
      (hΦ.transportBack_zero hD hfp hA hγ)).timeSlice ⟨s, hs⟩ := by
    rw [Diffeotopy.timeSlice_ofReal]
  rw [deRhamCohomology.map_congr _ (Diffeomorph.contMDiff _) (congrArg DFunLike.coe hψs),
    ← Diffeotopy.final_truncate, deRhamCohomology.map_final, LinearMap.id_apply]

end MapFiber.Atlas.IsSymplecticTrivializationAlong

end TauCeti

end
