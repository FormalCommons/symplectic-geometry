/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Pseudoconvex.Strong
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Pseudoconvexity of families on a compact set

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, and
regard a real `C^r` map `F : ℝ × M → ℝ`, `r ≥ 2`, as the family of its slices
`F t = fun x ↦ F (t, x)`. For a compact set `K ⊆ ℝ × M`, the families whose slice `F t` is
strongly `q`-pseudoconvex at `x` for every `(t, x) ∈ K` form an open set in the weak Whitney
topology (`isOpen_setOf_forall_mem_isManifoldStronglyPseudoconvexAt`). The case `q = 0` is
strict plurisubharmonicity (`isOpen_setOf_forall_mem_isManifoldStrictlyPlurisubharmonicAt`).

In a chart of `ℝ × M`, the second chart jet of a slice is the second chart jet of the family
restricted to directions along `M` (Tau Ceti's `ContDiffOn.iteratedFDerivWithin_prod_right`).
So, by Tau Ceti's
`TauCeti.exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt`, the
condition at a point says that the family's second chart jet lies in a fixed open set
(`exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt_slice`). Near each
point of `K` this is a weak Whitney test on a compact neighbourhood, and compactness of `K` makes
finitely many of them suffice. The proof adapts Tau Ceti's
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
  let R : ((ℝ × E) [×2]→L[ℝ] ℝ) → E [×2]→L[ℝ] ℝ :=
    fun B ↦ B.compContinuousLinearMap fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E
  refine ⟨R ⁻¹' V, hV.preimage (ContinuousMultilinearMap.continuous_precomp _),
    fun F a z ↦ ?_⟩
  obtain ⟨⟨s, w⟩, hz⟩ := z
  have htarget : (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) a).target =
      univ ×ˢ (extChartAt 𝓘(ℝ, E) a.2).target := by
    simp only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target]
  have hsymm (y : E) : (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) a).symm (s, y) =
      (s, (extChartAt 𝓘(ℝ, E) a.2).symm y) := by
    simp only [extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  have hw : w ∈ (extChartAt 𝓘(ℝ, E) a.2).target := by
    rw [htarget] at hz
    exact hz.2
  -- The slice of `F` at time `s`, as a `C^r` map on `M`.
  let g : C^r⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x ↦ F (s, x), F.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩
  -- The chart jet of the slice is the chart jet of `F` along the directions of `M`.
  have hjet : chartIteratedFDeriv g a.2 2 hr ⟨w, hw⟩ =
      R (chartIteratedFDeriv F a 2 hr ⟨(s, w), hz⟩) := by
    have hF : ContDiffOn ℝ r (F ∘ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) a).symm)
        (univ ×ˢ (extChartAt 𝓘(ℝ, E) a.2).target) := by
      rw [← htarget]
      exact (F.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
    have hU : UniqueDiffOn ℝ (univ ×ˢ (extChartAt 𝓘(ℝ, E) a.2).target : Set (ℝ × E)) := by
      rw [← htarget]
      exact uniqueDiffOn_extChartAt_target a
    have hslice : (fun y ↦ (F ∘ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) a).symm) (s, y)) =
        g ∘ (extChartAt 𝓘(ℝ, E) a.2).symm := by
      ext y
      simp only [Function.comp_apply, hsymm, g, ContMDiffMap.coeFn_mk]
    have h := hF.iteratedFDerivWithin_prod_right hU 2 hr (mem_univ s) hw
    rw [hslice, ← htarget] at h
    rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply, h]
  rw [mem_preimage, ← hjet, htest g a.2 ⟨w, hw⟩, hsymm w]
  simp only [g, ContMDiffMap.coeFn_mk]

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
  have hpe : e p ∈ e.target := e.map_source (mem_extChartAt_source p)
  have htestAt (G : C^r⟮𝓘(ℝ).prod 𝓘(ℝ, E), ℝ × M; 𝓘(ℝ), ℝ⟯) {y : ℝ × M} (hy : y ∈ e.source) :
      chartIteratedFDeriv G p 2 hr ⟨e y, e.map_source hy⟩ ∈ V ↔
        IsManifoldStronglyPseudoconvexAt E q (fun x ↦ G (y.1, x)) y.2 := by
    rw [htest G p ⟨e y, e.map_source hy⟩,
      show (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, E)) p).symm (e y) = y from e.left_inv hy]
  -- A compact neighbourhood of `e p` in the chart target on which the jet of `F` passes the test.
  have hA : (chartIteratedFDeriv F p 2 hr) ⁻¹' V ∈ 𝓝 (⟨e p, hpe⟩ : e.target) :=
    (hV.preimage (chartIteratedFDeriv F p 2 hr).continuous).mem_nhds
      ((htestAt F (mem_extChartAt_source p)).mpr (hF p hp))
  have : LocallyCompactSpace e.target := (isOpen_extChartAt_target p).locallyCompactSpace
  obtain ⟨C, hC, hCA, hCc⟩ := local_compact_nhds hA
  obtain ⟨U, hU, hUC⟩ := mem_nhds_subtype _ _ _ |>.mp hC
  have hO : chartJetSet (J := 𝓘(ℝ)) p (0 : ℝ) 2 C V ∈ 𝓝 F := by
    refine (isOpen_chartJetSet p (0 : ℝ) 2 hr hCc hV).mem_nhds ?_
    rw [chartJetSet_self_target p (0 : ℝ) 2 hr]
    exact hCA
  have hN : e.source ∩ e ⁻¹' U ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p) ((continuousAt_extChartAt p).preimage_mem_nhds hU)
  filter_upwards [prod_mem_nhds hO hN] with ⟨G, y⟩ ⟨hG, hy, hyU⟩
  rw [chartJetSet_self_target p (0 : ℝ) 2 hr] at hG
  exact (htestAt G hy).mp (hG (hUC hyU))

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
