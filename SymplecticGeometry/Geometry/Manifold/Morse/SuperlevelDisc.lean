/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoordinateDisc.Existence
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Ball
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Superlevel discs around the local maxima of a Morse function

Let `f` be a Morse function on a compact Hausdorff manifold `M` with a boundaryless model. Its
critical points of full Morse index, which are strict local maxima, are finitely many. This
file cuts out small open discs `D p` around them (`TauCeti.IsMorse.exists_superlevel_discs`):
each is the image of an open ball `‖v‖ < r p` under the inverse of a normalized Morse chart
`ψ p` centred at `p`, in which `f = f p - ‖ψ p‖²`, so that `D p` is the superlevel piece
`f > f p - r p ²` of the chart and its frontier lies on the level `f p - r p ²`. The closures of the
discs are pairwise disjoint, each lies in a prescribed neighbourhood `U p` of `p`, and `p` is
the only critical point of `f` in the closure of `D p`.

These are the discs that the handle induction for sphere bundles over surfaces removes from the
base: the band step `SymplecticGeometry.exists_trivialization_sublevel_diff` asks for open sets
with `c p < f` on `D p` and `f ≤ c p` on the frontier of `D p`, which hold here with
`c p = f p - r p ²`.

The charts are those of Tau Ceti's `TauCeti.exists_pairwise_disjoint_normalized_morseCharts`,
taken inside neighbourhoods of the maxima that contain no other critical point
(`TauCeti.IsMorse.eventually_eq_of_mem_criticalPoints`). The closure and the frontier of
the image of a ball under the inverse of a chart come from the library's
`OpenPartialHomeomorph.closure_symm_image_ball` and
`OpenPartialHomeomorph.frontier_symm_image_ball`.

The target of each chart contains the closed ball of radius `2 * r p`, so on a surface with a
homological orientation the chart, rescaled by `r p`, is a coordinate disc
(`SymplecticGeometry.CoordinateDisc.exists_apply_eq_symm_add_smul`) whose open disc is `D p`
and whose closed disc is the closure of `D p`
(`TauCeti.IsMorse.exists_superlevel_coordinateDiscs`). This is the form in which the gluing
lemma `SymplecticGeometry.exists_diffeomorph_of_homotopic_clutching` takes discs.

## Main declarations

* `TauCeti.IsMorse.exists_superlevel_discs`: superlevel discs around the local maxima of a Morse
  function.
* `TauCeti.IsMorse.exists_superlevel_coordinateDiscs`: on a homologically oriented surface, the
  same discs as the open discs of coordinate discs `SymplecticGeometry.CoordinateDisc` with
  smooth coordinates.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 2.2 and §3.
-/

public section

open Function Set Metric Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ}

/-- **Superlevel discs around the local maxima of a Morse function.** Let `f` be a Morse function
on a compact Hausdorff manifold `M` with a boundaryless model of dimension `m`, and let `U x` be a
neighbourhood of `x` for each `x`. Index by the critical points `p` of full Morse index `m`. Then
there are partial diffeomorphisms `ψ p` from `M` to `EuclideanSpace ℝ (Fin m)`, radii `r p > 0`
and open sets `D p`, the images under the inverse of `ψ p` of the open balls of radius `r p`
about `0`, such that:

* the closures of the `D p` are pairwise disjoint;
* `ψ p p = 0`, the closed ball of radius `2 * r p` lies in the target of `ψ p`, and
  `f = f p - ‖ψ p‖²` on the source of `ψ p`;
* the closure of `D p` is the image of the closed ball of radius `r p` under the inverse of
  `ψ p`, and lies in `U p`;
* `p ∈ D p`, `f p - r p ^ 2 < f` on `D p`, and `f = f p - r p ^ 2` on the frontier of `D p`;
* `p` is the only critical point of `f` in the closure of `D p`. -/
theorem IsMorse.exists_superlevel_discs [T2Space M] [CompactSpace M] (hf : IsMorse I f)
    {U : M → Set M} (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (ψ : ↥(criticalPoints I f ∩ {p | manifoldMorseIndex I f p = Module.finrank ℝ E}) →
        PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞)
      (r : ↥(criticalPoints I f ∩ {p | manifoldMorseIndex I f p = Module.finrank ℝ E}) → ℝ)
      (D : ↥(criticalPoints I f ∩ {p | manifoldMorseIndex I f p = Module.finrank ℝ E}) → Set M),
      (∀ p, D p = (ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p)) ∧
      Pairwise (Disjoint on fun p ↦ closure (D p)) ∧ ∀ p,
        0 < r p ∧ ψ p p = 0 ∧ closedBall 0 (2 * r p) ⊆ (ψ p).target ∧
        (∀ y ∈ (ψ p).source, f y = f p - ‖ψ p y‖ ^ 2) ∧
        closure (D p) = (ψ p).toOpenPartialHomeomorph.symm '' closedBall 0 (r p) ∧
        closure (D p) ⊆ U p ∧ IsOpen (D p) ∧ ↑p ∈ D p ∧
        (∀ y ∈ D p, f p - r p ^ 2 < f y) ∧ (∀ y ∈ frontier (D p), f y = f p - r p ^ 2) ∧
        ∀ y ∈ closure (D p), y ∈ criticalPoints I f → y = p := by
  set P := criticalPoints I f ∩ {p | manifoldMorseIndex I f p = Module.finrank ℝ E}
  -- Charts inside `U p`, away from the other critical points.
  obtain ⟨ψ, hdisj, hψ⟩ := exists_pairwise_disjoint_normalized_morseCharts
    (hf.finite_criticalPoints.subset inter_subset_left) (S := P)
    (fun _ _ ↦ Filter.Eventually.of_forall fun y ↦ hf.contMDiff y)
    (fun _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx.1)
    (U := fun x ↦ U x ∩ {y | y ∈ criticalPoints I f → y = x})
    fun x _ ↦ Filter.inter_mem (hU x) (hf.eventually_eq_of_mem_criticalPoints x)
  have hball (p : P) : ∃ r > 0, closedBall 0 (2 * r) ⊆ (ψ p).target := by
    have h0 : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈ (ψ p).target := by
      rw [← (hψ p).2.2.1]
      exact (ψ p).map_source (hψ p).1
    obtain ⟨ρ, hρ, hρt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((ψ p).open_target.mem_nhds h0)
    exact ⟨ρ / 2, half_pos hρ, by rwa [mul_div_cancel₀ ρ two_ne_zero]⟩
  choose r hr hrt₂ using hball
  have hrt (p : P) : closedBall 0 (r p) ⊆ (ψ p).target :=
    (closedBall_subset_closedBall (by linarith [hr p])).trans (hrt₂ p)
  -- With full index every sign of the normalized Morse lemma is `-1`.
  have hform (p : P) (y : M) (hy : y ∈ (ψ p).source) : f y = f p - ‖ψ p y‖ ^ 2 := by
    rw [(hψ p).2.2.2 y hy, EuclideanSpace.norm_sq_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < manifoldMorseIndex I f p := by rw [p.property.2]; exact i.isLt
    simp only [hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    ring
  -- In the coordinates of `ψ p`, `f` is `f p - ‖v‖²` on the closed ball.
  have hformv (p : P) {v} (hv : v ∈ closedBall 0 (r p)) :
      f ((ψ p).toOpenPartialHomeomorph.symm v) = f p - ‖v‖ ^ 2 := by
    have h := (ψ p).toOpenPartialHomeomorph.right_inv (hrt p hv)
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at h
    rw [hform p _ ((ψ p).toOpenPartialHomeomorph.map_target (hrt p hv)), h]
  have hcl (p : P) : closure ((ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p)) =
      (ψ p).toOpenPartialHomeomorph.symm '' closedBall 0 (r p) :=
    (ψ p).toOpenPartialHomeomorph.closure_symm_image_ball (hr p).ne' (hrt p)
  have hcls (p : P) :
      closure ((ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p)) ⊆ (ψ p).source := by
    rw [hcl p]
    exact (ψ p).toOpenPartialHomeomorph.mapsTo_symm.image_subset.trans' (image_mono (hrt p))
  refine ⟨ψ, r, fun p ↦ (ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p), fun _ ↦ rfl,
    fun p q hpq ↦ (hdisj hpq).mono (hcls p) (hcls q), fun p ↦
    ⟨hr p, (hψ p).2.2.1, hrt₂ p, hform p, hcl p,
      (hcls p).trans ((hψ p).2.1.trans inter_subset_left),
      (ψ p).toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans (hrt p)),
      ⟨0, mem_ball_self (hr p), ?_⟩, ?_, ?_,
      fun y hy hyc ↦ ((hψ p).2.1 (hcls p hy)).2 hyc⟩⟩
  · have h := (ψ p).toOpenPartialHomeomorph.left_inv (hψ p).1
    rwa [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, (hψ p).2.2.1] at h
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : ‖v‖ < r p := mem_ball_zero_iff.1 hv
    rw [hformv p (ball_subset_closedBall hv)]
    nlinarith [norm_nonneg v]
  · rw [(ψ p).toOpenPartialHomeomorph.frontier_symm_image_ball (hr p).ne' (hrt p)]
    rintro _ ⟨v, hv, rfl⟩
    rw [hformv p (sphere_subset_closedBall hv), mem_sphere_zero_iff_norm.1 hv]

section CoordinateDisc

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {f : M → ℝ}

open SymplecticGeometry in
/-- **Superlevel coordinate discs around the local maxima of a Morse function.** Let `f` be a
Morse function on a compact Hausdorff surface `M`, modelled on a real normed space `E` of
dimension `2`, with a homological orientation `o`, and let `U x` be a neighbourhood of `x` for
each `x`. Index by the critical points `p` of Morse index `2`. Then there are coordinate discs
`φ p` for `o` and radii `r p > 0` such that:

* the closed discs `(φ p).disc` are pairwise disjoint;
* `φ p` is centred at `p`, it is smooth, and its coordinate is smooth on its image;
* `f (φ p z) = f p - r p ^ 2 * ‖z‖ ^ 2` on the ball of radius `2`;
* the closure of the open disc `(φ p).openDisc` is the closed disc, which lies in `U p`;
* `f p - r p ^ 2 < f` on the open disc, and `f = f p - r p ^ 2` on its frontier;
* `p` is the only critical point of `f` in the closed disc.

The open discs are the superlevel discs of `TauCeti.IsMorse.exists_superlevel_discs`. -/
theorem IsMorse.exists_superlevel_coordinateDiscs [CompactSpace M] (hE : Module.finrank ℝ E = 2)
    (o : HomologicalOrientation M E 2) (hf : IsMorse 𝓘(ℝ, E) f) {U : M → Set M}
    (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (φ : ↥(criticalPoints 𝓘(ℝ, E) f ∩
        {p | manifoldMorseIndex 𝓘(ℝ, E) f p = Module.finrank ℝ E}) → CoordinateDisc o)
      (r : ↥(criticalPoints 𝓘(ℝ, E) f ∩
        {p | manifoldMorseIndex 𝓘(ℝ, E) f p = Module.finrank ℝ E}) → ℝ),
      Pairwise (Disjoint on fun p ↦ (φ p).disc) ∧ ∀ p,
        0 < r p ∧ φ p 0 = p ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (φ p).coord (range (φ p)) ∧
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (φ p) ∧ (∀ z, f (φ p z) = f p - r p ^ 2 * ‖(z : ℂ)‖ ^ 2) ∧
        closure (φ p).openDisc = (φ p).disc ∧ (φ p).disc ⊆ U p ∧
        (∀ y ∈ (φ p).openDisc, f p - r p ^ 2 < f y) ∧
        (∀ y ∈ frontier (φ p).openDisc, f y = f p - r p ^ 2) ∧
        ∀ y ∈ (φ p).disc, y ∈ criticalPoints 𝓘(ℝ, E) f → y = p := by
  obtain ⟨ψ, r, D, hD, hdisj, h⟩ := hf.exists_superlevel_discs hU
  choose hr hψ0 htgt hform hcl hDU _ hpD hgt hfr hcrit using h
  have hF : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 2 := by simp [hE]
  have hc (p) : ball 0 (2 * r p) ⊆ (ψ p).target := ball_subset_closedBall.trans (htgt p)
  -- Rescale the Morse chart `ψ p` by `r p`, through a linear isometry `ℂ ≃ₗᵢ[ℝ] ℝ²`.
  choose φ L hφ using fun p ↦ CoordinateDisc.exists_apply_eq_symm_add_smul hE o hF
    (ψ p).toOpenPartialHomeomorph (hr p) (hc p)
  have hopen (p) : (φ p).openDisc = D p := by
    rw [CoordinateDisc.openDisc_def, CoordinateDisc.image_norm_lt_of_apply_eq (hφ p) (hr p)
      one_le_two, one_mul, hD]
  have hdisc (p) : (φ p).disc = closure (D p) := by
    rw [CoordinateDisc.disc_def, CoordinateDisc.image_norm_le_of_apply_eq (hφ p) (hr p)
      one_lt_two, one_mul, hcl]
  refine ⟨φ, r, fun p q hpq ↦ by simpa [hdisc] using hdisj hpq, fun p ↦ ?_⟩
  refine ⟨hr p, ?_, CoordinateDisc.contMDiffOn_coord_of_apply_eq (hφ p) (hr p) (hc p)
    (by rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]; exact (ψ p).contMDiffOn), ?_,
    fun z ↦ ?_, by rw [hopen, hdisc], by rw [hdisc]; exact hDU p,
    by rw [hopen]; exact hgt p, by rw [hopen]; exact hfr p, by rw [hdisc]; exact hcrit p⟩
  · -- `p` is `ψ⁻¹ v` for a `v` of the ball, and `v = ψ p = 0`.
    obtain ⟨v, hv, hpv⟩ : ↑p ∈ (ψ p).toOpenPartialHomeomorph.symm '' ball 0 (r p) := hD p ▸ hpD p
    have hv0 : v = 0 := by
      have hv :=
        (ψ p).toOpenPartialHomeomorph.right_inv (hc p (ball_subset_ball (by linarith [hr p]) hv))
      rwa [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, hpv, hψ0 p, eq_comm] at hv
    rw [hφ, ← hpv, hv0]
    simp
  · -- `φ p` is the inverse of `ψ p` after the affine map `w ↦ r p • L p w`.
    have hL : ContDiff ℝ ∞ fun w : ℂ ↦ (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) +
        r p • L p w :=
      contDiff_const.add ((L p).toContinuousLinearEquiv.contDiff.const_smul _)
    refine ((ψ p).symm.contMDiffOn.comp_contMDiff (hL.contMDiff.comp contMDiff_subtypeVal)
      fun z ↦ hc p (CoordinateDisc.add_smul_mem_ball_two_mul (L p) 0 (hr p) z)).congr fun z ↦ ?_
    rw [hφ, PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm, Function.comp_apply,
      Function.comp_apply]
  · have hz : r p • L p z ∈ (ψ p).toOpenPartialHomeomorph.target := hc p <| by
      simpa using CoordinateDisc.add_smul_mem_ball_two_mul (L p) 0 (hr p) z
    have hψz := (ψ p).toOpenPartialHomeomorph.right_inv hz
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hψz
    rw [hφ, zero_add, hform p _ ((ψ p).toOpenPartialHomeomorph.map_target hz), hψz, norm_smul,
      (L p).norm_map, Real.norm_of_nonneg (hr p).le, mul_pow]

end CoordinateDisc

end TauCeti

end
