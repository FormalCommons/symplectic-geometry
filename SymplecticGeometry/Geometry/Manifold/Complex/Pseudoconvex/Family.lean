/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Pseudoconvex.Strong
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.Curry
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Pseudoconvexity of families on a compact set

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, and
regard a real `C^r` map `F : ℝ × M → ℝ`, `r ≥ 2`, as the family of its slices
`F t = fun x ↦ F (t, x)`. For a compact set `K ⊆ ℝ × M`, the families whose slice `F t` is
strongly `q`-pseudoconvex at `x` for every `(t, x) ∈ K` form an open set in the weak Whitney
topology (`isOpen_setOf_forall_mem_isManifoldStronglyPseudoconvexAt`). The case `q = 0` is
strict plurisubharmonicity (`isOpen_setOf_forall_mem_isManifoldStrictlyPlurisubharmonicAt`).

In a chart of `ℝ × M`, the second chart jet of a slice is the second chart jet of the family
restricted to directions along `M` (`ContMDiffMap.chartIteratedFDeriv_manifoldWeakWhitneyCurry`).
So, by Tau Ceti's
`TauCeti.exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt`, the
condition at a point says that the family's second chart jet lies in a fixed open set
(`exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt_slice`). Chart jets
depend continuously on the map, in the weak Whitney topology, and on the point jointly (Tau Ceti's
`ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt`), so near each point of `K` the condition
holds for all nearby families at all nearby points, and compactness of `K` gives one
neighbourhood for all of `K`. The proof adapts Tau Ceti's
`TauCeti.isOpen_setOf_forall_isManifoldStrictlyPlurisubharmonicAt`, which treats one function,
strictly plurisubharmonic at every point, in the strong Whitney topology.

## References

* [M. W. Hirsch, *Differential topology*][Hirsch1976], Chapter 2, Section 1.
-/

public section

open Set Filter Topology ContMDiffMap TauCeti
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

universe u

namespace SymplecticGeometry

variable {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  {r : ℕ∞ω} [IsManifold 𝓘(ℂ, E) r M]

local instance : IsManifold 𝓘(ℝ, E) r M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) r M)

/-- Strong `q`-pseudoconvexity of the slices of a family `F : ℝ × M → ℝ` is detected by the
second chart jet of the family: there is an open set `V` of second-order jets on `ℝ × E` such
that, in every chart of `ℝ × M`, the second jet of `F` at a point `z` of the chart target lies in
`V` exactly when the slice `F t` is strongly `q`-pseudoconvex at `x`, where `(t, x)` is the point
of `ℝ × M` with coordinates `z`. -/
theorem exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt_slice
    (hr : 2 ≤ r) (q : ℕ) :
    ∃ V : Set ((ℝ × E) [×2]→L[ℝ] ℝ), IsOpen V ∧
      ∀ (F : C^r⟮𝓘(ℝ).prod 𝓘(ℝ, E), ℝ × M; 𝓘(ℝ), ℝ⟯) (a : ℝ × M)
        (z : (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) a).target),
        chartIteratedFDeriv F a 2 hr z ∈ V ↔
          IsManifoldStronglyPseudoconvexAt E q
            (fun x ↦ F (((extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) a).symm z).1, x))
            ((extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) a).symm z).2 := by
  obtain ⟨V, hV, htest⟩ :=
    exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt
      (E := E) (M := M) hr q
  refine ⟨(fun B ↦ B.compContinuousLinearMap fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) ⁻¹' V,
    hV.preimage (ContinuousMultilinearMap.continuous_precomp _), fun F a z ↦ ?_⟩
  obtain ⟨⟨s, w⟩, hz⟩ := z
  have hw : w ∈ (extChartAt 𝓘(ℝ, E) a.2).target := by
    rw [extChartAt_prod_target] at hz
    exact hz.2
  rw [mem_preimage, ← chartIteratedFDeriv_manifoldWeakWhitneyCurry F a 2 hr hw hz,
    htest _ a.2 ⟨w, hw⟩, extChartAt_prod_symm_apply]
  have hslice : ⇑(manifoldWeakWhitneyCurry F s) = fun x ↦ F (s, x) :=
    funext (manifoldWeakWhitneyCurry_apply F s)
  rw [hslice]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]

/-- In the weak Whitney topology on real `C^r` maps `F : ℝ × M → ℝ`, `r ≥ 2`, for a compact
set `K ⊆ ℝ × M`, the maps whose slice `F t` is strongly `q`-pseudoconvex at `x` for every
`(t, x) ∈ K` form an open set. -/
theorem isOpen_setOf_forall_mem_isManifoldStronglyPseudoconvexAt (hr : 2 ≤ r) (q : ℕ)
    {K : Set (ℝ × M)} (hK : IsCompact K) :
    IsOpen {F : C^r⟮𝓘(ℝ).prod 𝓘(ℝ, E), ℝ × M; 𝓘(ℝ), ℝ⟯ |
      ∀ p ∈ K, IsManifoldStronglyPseudoconvexAt E q (fun x ↦ F (p.1, x)) p.2} := by
  obtain ⟨V, hV, htest⟩ :=
    exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt_slice
      (E := E) (M := M) hr q
  refine isOpen_iff_mem_nhds.mpr fun F hF ↦ hK.eventually_forall_of_forall_eventually
    fun p hp ↦ ?_
  -- Work in the chart of `ℝ × M` at `p`, where the condition is a test on the jet of `F`.
  set e := extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) p
  have htestAt (G : C^r⟮𝓘(ℝ).prod 𝓘(ℝ, E), ℝ × M; 𝓘(ℝ), ℝ⟯) {y : ℝ × M} (hy : y ∈ e.source) :
      iteratedFDerivWithin ℝ 2 (G ∘ e.symm) e.target (e y) ∈ V ↔
        IsManifoldStronglyPseudoconvexAt E q (fun x ↦ G (y.1, x)) y.2 := by
    have h := chartIteratedFDeriv_self_target_apply G p 2 hr ⟨e y, e.map_source hy⟩
    rw [Subtype.coe_mk] at h
    rw [← h, htest G p ⟨e y, e.map_source hy⟩, e.left_inv hy]
  -- The chart jets of nearby maps at nearby points stay in `V`.
  have hjet := tendsto_iteratedFDerivWithin_extChartAt (f₀ := F) (y := F p)
    (mem_extChartAt_target p) (by simp) (m := 2) hr
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at hjet
  have hs : e.source ∈ 𝓝 p := extChartAt_source_mem_nhds p
  have he : Tendsto e (𝓝 p) (𝓝[e.target] (e p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_extChartAt p, by
      filter_upwards [hs] with y hy using e.map_source hy⟩
  rw [nhds_prod_eq]
  filter_upwards [hjet.comp (tendsto_id.prodMap he)
      (hV.mem_nhds ((htestAt F (mem_extChartAt_source p)).mpr (hF p hp))),
    prod_mem_prod univ_mem hs] with ⟨G, y⟩ hG ⟨_, hy⟩
  exact (htestAt G hy).mp hG

/-- In the weak Whitney topology on real `C^r` maps `F : ℝ × M → ℝ`, `r ≥ 2`, for a compact
set `K ⊆ ℝ × M`, the maps whose slice `F t` is strictly plurisubharmonic at `x` for every
`(t, x) ∈ K` form an open set. -/
theorem isOpen_setOf_forall_mem_isManifoldStrictlyPlurisubharmonicAt (hr : 2 ≤ r)
    {K : Set (ℝ × M)} (hK : IsCompact K) :
    IsOpen {F : C^r⟮𝓘(ℝ).prod 𝓘(ℝ, E), ℝ × M; 𝓘(ℝ), ℝ⟯ |
      ∀ p ∈ K, IsManifoldStrictlyPlurisubharmonicAt E (fun x ↦ F (p.1, x)) p.2} := by
  simpa only [isManifoldStronglyPseudoconvexAt_zero_iff] using
    isOpen_setOf_forall_mem_isManifoldStronglyPseudoconvexAt (E := E) (M := M) hr 0 hK

end SymplecticGeometry

end
