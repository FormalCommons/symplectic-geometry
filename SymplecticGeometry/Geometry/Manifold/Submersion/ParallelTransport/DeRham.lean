/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Smooth
public import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Parallel transport inside one trivialization acts trivially on de Rham cohomology

Let `D` be a smooth Ehresmann connection on a proper smooth map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `e` a trivialization of `f` with fibre `Z`, smooth with a smooth
inverse, and `γ` a smooth curve in `B` that stays in the base set of `e` between the times `s`
and `t`. Then transport along `γ` from `s` to `t`, read in `e` at both ends
(`TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph`), induces the identity on the de
Rham cohomology of `Z` in every degree
(`TauCeti.IsEhresmannConnection.deRhamCohomology_map_parallelTransportInDiffeomorph_eq_id`).

The reason is that the transports read in `e` from `s` to the intermediate times
`s + u * (t - s)`, `u ∈ [0, 1]`, form a smooth homotopy from the identity of `Z` to the transport
from `s` to `t`, so homotopy invariance (`TauCeti.deRhamCohomology.map_eq_of_homotopy`) applies.
That homotopy is smooth because transport read in trivializations is smooth in a family of curves
(`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_param`), applied to the curves
`u ↦ γ (s + u * (a * (t - s)))` with parameter `a`, and these are reparametrizations of `γ`
(`TauCeti.IsEhresmannConnection.parallelTransportIn_comp`).

## Main results

* `TauCeti.IsEhresmannConnection.deRhamCohomology_map_parallelTransportInDiffeomorph_eq_id`:
  transport inside the base set of one trivialization, read in it, acts trivially on the de Rham
  cohomology of the fibre.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3.
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], Corollary 4.1.2.
-/

public section

noncomputable section

open Function Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [I.Boundaryless]
  [T2Space P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B] [J.Boundaryless]
  [T2Space B]
  {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J (⊤ : ℕ∞) f D)
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]

/-- **Transport inside one trivialization acts trivially on de Rham cohomology.** Let `D` be a
smooth Ehresmann connection on a proper smooth map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, `e` a trivialization of `f` with fibre `Z`, smooth on its source with a
smooth inverse on its target, and `γ` a smooth curve in `B` that maps `[[s, t]]` into the base
set of `e`. Then transport along `γ` from `s` to `t`, read in `e` at both ends, induces the
identity on `H^k_dR(Z)`, for every degree `k`. -/
theorem deRhamCohomology_map_parallelTransportInDiffeomorph_eq_id (e : Trivialization Z f)
    (γ : ℝ → B) (s t : ℝ) (hf : ContMDiff I J ∞ f) (hfp : IsProperMap f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (hγe : MapsTo γ (uIcc s t) e.baseSet) (k : ℕ) :
    deRhamCohomology.map
      (hD.parallelTransportInDiffeomorph e e γ s t le_top (hf.of_le (by simp)) hfp
        (hγ.of_le (by simp)) he he_symm he he_symm (hγe left_mem_uIcc) (hγe right_mem_uIcc))
      (Diffeomorph.contMDiff _) k = LinearMap.id := by
  have hf' : ContMDiff I J ((⊤ : ℕ∞) + 1) f := hf.of_le (by simp)
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) J ((⊤ : ℕ∞) + 1) γ := hγ.of_le (by simp)
  -- The intermediate times `s + a * (t - s)`, for `a ∈ [0, 1]`, lie in `[[s, t]]`.
  have hmem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : s + a * (t - s) ∈ uIcc s t :=
    (convex_uIcc s t).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ha
  -- The curves `u ↦ γ (s + u * (a * (t - s)))`, with parameter `a`.
  set Γ : ℝ × ℝ → B := fun p ↦ γ (s + p.2 * (p.1 * (t - s)))
  have hΓ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J ((⊤ : ℕ∞) + 1) Γ (univ ×ˢ univ) :=
    (hγ'.comp (contMDiff_const.add (contMDiff_snd.smul
      (contMDiff_fst.smul contMDiff_const)))).contMDiffOn
  have hT := hD.contMDiffOn_parallelTransportIn_param le_top hf' hfp isOpen_univ hΓ
    (he_symm.of_le (by simp)) (he.of_le (by simp)) 0 1
  -- Transport along the curve at `a` from `0` to `1` is transport along `γ` from `s` to
  -- `s + a * (t - s)`.
  have hcomp (a : ℝ) : hD.parallelTransportIn e e (fun u ↦ Γ (a, u)) 0 1 =
      hD.parallelTransportIn e e γ s (s + a * (t - s)) := by
    have h := hD.parallelTransportIn_comp le_top hf' hfp hγ'
      (φ := fun u ↦ s + u * (a * (t - s))) (by fun_prop) e e 0 1
    simp only [zero_mul, add_zero, one_mul] at h
    -- `γ ∘ φ` is the curve `u ↦ Γ (a, u)` by the definition of `Γ`.
    exact h
  have hH : ContMDiff (IZ.prod (𝓡∂ 1)) IZ ∞
      fun p : Z × Icc (0 : ℝ) 1 ↦ hD.parallelTransportIn e e γ s (s + p.2 * (t - s)) p.1 := by
    refine (hT.comp_contMDiff (((contMDiff_subtypeVal_Icc).comp contMDiff_snd).prodMk
      contMDiff_fst) fun p ↦ ⟨mem_univ _, ?_, ?_⟩).congr fun p ↦ ?_
    · simpa [Γ] using hγe left_mem_uIcc
    · simpa [Γ] using hγe (hmem p.2.property)
    · simp only [comp_apply, hcomp]
  rw [← deRhamCohomology.map_id (I := IZ) (M := Z) k]
  refine (deRhamCohomology.map_eq_of_homotopy contMDiff_id (Diffeomorph.contMDiff _) hH
    (fun v ↦ ?_) (fun v ↦ ?_) k).symm
  · simp [hD.parallelTransportIn_self (hγe left_mem_uIcc)]
  · simp

end IsEhresmannConnection

end TauCeti

end
