/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import SymplecticGeometry.Geometry.Manifold.FiberBundle.TrivializationExtension
public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Flow
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Dynamics.Flow.Lyapunov
import SymplecticGeometry.Geometry.Manifold.Morse.BandFlow
import SymplecticGeometry.Geometry.Manifold.Morse.DescendingCell
import SymplecticGeometry.Topology.FiberBundle.Basic
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Trivializations of bundles across bands of a function

Let `p : M → B` be a map with a smooth atlas `A` whose fibre `Z` is compact and whose structure
group `K` is open for the weak Whitney topology, such as `SymplecticGeometry.diffPlus` for an
oriented $S^2$-bundle (`SymplecticGeometry.isClopen_diffPlus`). This file proves the band step of
Milnor's handle induction for such bundles: a trivialization over a neighbourhood of the part
`{f ≤ a} \ ⋃ i, D i` of a sublevel set of a function `f` on a compact base gives one over a
neighbourhood of `{f ≤ b} \ ⋃ i, D i`, as long as `f` has no critical point in
`f⁻¹[a, b] \ ⋃ i, D i`. The sets `D i`, such as small discs around the local maxima of a Morse
function, are open, `f` exceeds a value `c i` on `D i` and is at most `c i` on its frontier. A
band that reaches the level of a local maximum has a critical value, inside the disc around that
maximum, so the hypothesis asks for no critical point outside the discs rather than for no
critical value.

The trivializations live on open subsets of `B` with the smooth structure of `B`: each is smooth
on its source with a smooth inverse on its target, and its coordinate changes with the charts of
`A` lie in `K`.

The proof takes the flow `φ` of `SymplecticGeometry.exists_flow_mapsTo_sublevel_diff`, whose
time-`(b - a)` map pushes `{f ≤ b} \ ⋃ i, D i` into `{f ≤ a} \ ⋃ i, D i`, and the sets `D i`
satisfy its hypothesis by `SymplecticGeometry.forall_exists_subset_frontier_lt_iUnion`. The
trivialization over the lower piece, moved along `φ` by
`SymplecticGeometry.exists_trivialization_flow_preimage` (the pullback along a lift of `φ` to the
total space by parallel transport), is the one over the upper piece.

The step of the handle induction at the local minima (Milnor's cell of index `0`) is
`SymplecticGeometry.exists_trivialization_union_of_finite`, applied to the closed sublevel set
`{f ≤ c - ε} \ ⋃ i, D i`, which does not contain the minima of `f` at level `c`.

On a surface, the step at a critical point of index `1` adds a descending arc, which meets
`{f ≤ c - ε}` in its two ends. In a Morse chart `ψ` where `f = c - y₀² + y₁²`, the rectangle
`[-√ε, √ε] × [-δ, δ]` of the coordinates of `ψ` meets `{f ≤ c - ε}` only at the ends
`(±√ε, 0)` of the arc, and its short sides lie in the base set of the old trivialization when `δ`
is small. Rescaled to `[-1, 1]²`, it is the square of
`SymplecticGeometry.exists_trivialization_union_square`. The arcs
of finitely many charts are added one after another. They are the cells of index `1` in
dimension `2` of `TauCeti.exists_inter_sublevel_union_cells_deformation`.

Across one critical level `a` whose critical points off `⋃ i, D i` have index `0` or `1`, the
descending flow of `SymplecticGeometry.exists_morseChart_flow_mapsTo_sublevel_union_cells`
carries `{f ≤ a + ε} \ ⋃ i, D i` into any open set containing `{f ≤ a - δ} \ ⋃ i, D i` and the
descending cells, for small `δ`. The band step reaches `a - δ`, the index-`1` step adds the
arcs of saddle charts chosen inside the charts of `A` and away from the closure of `⋃ i, D i`
(`TauCeti.MorseChart.exists_saddleChart_subset_image_closedBall_negativeExtend`), the index-`0`
step adds the minima, whose cells are points, and the flow pulls the result back
(`SymplecticGeometry.exists_trivialization_sublevel_diff_of_critical`).

For a Morse function on a compact surface whose critical points off `⋃ i, D i` avoid the closure
of `⋃ i, D i` and have index `0` or `1`, as when the `D i` are discs around the local maxima,
these steps give a trivialization over a neighbourhood of the complement of `⋃ i, D i`
(`SymplecticGeometry.exists_trivialization_compl_discs`). The proof is an induction on the
number of critical values off `⋃ i, D i` up to a level `b`: with none, the band step starts from
a level below the minimum of `f`, where the sublevel set is empty; otherwise the highest such
value `v` is isolated among them, the induction covers the level just below `v`, the step
across one critical level covers the level just above it, and the band step reaches `b`.

## Main results

* `SymplecticGeometry.exists_trivialization_sublevel_diff`: the band step.
* `SymplecticGeometry.exists_trivialization_union_descendingArcs`: the index-`1` step on a
  surface, adding the descending arcs of finitely many Morse charts.
* `SymplecticGeometry.exists_trivialization_sublevel_diff_of_critical`: the step across one
  critical level whose critical points off the sets `D i` have index `0` or `1`.
* `SymplecticGeometry.exists_trivialization_compl_discs`: triviality over a neighbourhood of the
  complement of the sets `D i`, for a Morse function on a compact surface.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3 (Theorems 3.1 and 3.2).
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2, where sphere bundles over surfaces are classified.
-/

public section

open Function Set Bundle
open scoped ContDiff Manifold TauCeti.DiffeomorphWeakWhitney

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {p : M → B} {A : TauCeti.MapFiber.Atlas Z p} {K : Subgroup (Z ≃ₘ⟮IZ, IZ⟯ Z)}

section Band

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ B] [J.Boundaryless] [T2Space B]
  [CompactSpace Z] [IsManifold IZ ∞ Z]

/-- **The band step.** Let `p : M → B` have a smooth atlas `A` with compact fibre `Z` and a
structure group `K` that is open for the weak Whitney topology, over a compact base `B`. Let
`f : B → ℝ` be smooth and `D i` open sets with `c i < f` on `D i` and `f ≤ c i` on the frontier of
`D i`, and suppose that `f` has no critical point in `f⁻¹[a, b] \ ⋃ i, D i`, for `a ≤ b`. Then
a trivialization of `p` over a set containing `{f ≤ a} \ ⋃ i, D i`, smooth with a smooth
inverse and with coordinate changes with the charts of `A` in `K`, gives one with the same
properties over a set containing `{f ≤ b} \ ⋃ i, D i`. -/
theorem exists_trivialization_sublevel_diff [CompactSpace B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) (hK : IsOpen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) {f : B → ℝ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) {ι : Type*} {D : ι → Set B} {c : ι → ℝ}
    (hD : ∀ i, IsOpen (D i)) (hDc : ∀ i, ∀ y ∈ D i, c i < f y)
    (hDfr : ∀ i, ∀ z ∈ frontier (D i), f z ≤ c i) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x ∉ ⋃ i, D i, a ≤ f x → f x ≤ b → mfderiv J 𝓘(ℝ) f x ≠ 0)
    (e : Trivialization Z p) (hae : f ⁻¹' Iic a \ ⋃ i, D i ⊆ e.baseSet)
    (he : e.IsContMDiffCoordChangeMem I J A K) :
    ∃ e' : Trivialization Z p, f ⁻¹' Iic b \ ⋃ i, D i ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem I J A K := by
  have hfp : IsProperMap p := A.isProperMap_proj
  have := hfp.compactSpace
  have hW := forall_exists_subset_frontier_lt_iUnion (f := f) hDc hDfr
  have hcompact : IsCompact (f ⁻¹' Icc a b \ ⋃ i, D i) :=
    ((isClosed_Icc.preimage hf.continuous).sdiff (isOpen_iUnion hD)).isCompact
  obtain ⟨φ, hφ, -, -, hmaps⟩ := exists_flow_mapsTo_sublevel_diff hf hab hW hcompact hreg
  obtain ⟨e', he'base, he'⟩ := exists_trivialization_flow_preimage hA hAK hK φ hφ (b - a) e he
  exact ⟨e', fun x hx ↦ he'base ▸ hae (hmaps hx), he'⟩

end Band

section Arc

variable [FiniteDimensional ℝ EZ] [IZ.Boundaryless] [T2Space Z] [CompactSpace Z]
  [IsManifold IZ ∞ Z]

/-- A chart `ψ` of `B` to the plane, followed by the rescaling `y ↦ (y 0 / a, y 1 / δ)` onto
`ℝ × ℝ`, is a chart with the same source, smooth with a smooth inverse when `ψ` is. -/
private theorem exists_rescaled_chart (ψ : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin 2)))
    (hψ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ ψ.source)
    (hψ_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ ψ.symm ψ.target) {a δ : ℝ}
    (ha : a ≠ 0) (hδ : δ ≠ 0) :
    ∃ φ : OpenPartialHomeomorph B (ℝ × ℝ), φ.source = ψ.source ∧
      (∀ q, q ∈ φ.target ↔ !₂[a * q.1, δ * q.2] ∈ ψ.target) ∧
      (∀ x, φ x = (ψ x 0 / a, ψ x 1 / δ)) ∧ (∀ q, φ.symm q = ψ.symm !₂[a * q.1, δ * q.2]) ∧
      ContMDiffOn J 𝓘(ℝ, ℝ × ℝ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ φ.symm φ.target := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a⁻¹ (inv_ne_zero ha))).prodCongr
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 δ⁻¹ (inv_ne_zero hδ))))
  have hL (y : EuclideanSpace ℝ (Fin 2)) : L y = (y 0 / a, y 1 / δ) := by
    simp [L, div_eq_mul_inv]
  have hLs (q : ℝ × ℝ) : L.symm q = !₂[a * q.1, δ * q.2] := by
    ext i
    fin_cases i <;> simp [L, mul_comm]
  let φ := ψ.transHomeomorph L.toHomeomorph
  have hφ_apply (x : B) : φ x = L (ψ x) := by simp [φ]
  have hφ_symm_apply (q : ℝ × ℝ) : φ.symm q = ψ.symm (L.symm q) := by simp [φ]
  have hφ_source : φ.source = ψ.source := by simp [φ]
  have hφ_target : φ.target = L.symm ⁻¹' ψ.target := by simp [φ]
  refine ⟨φ, hφ_source, fun q ↦ by rw [hφ_target, mem_preimage, hLs], fun x ↦ by rw [hφ_apply, hL],
    fun q ↦ by rw [hφ_symm_apply, hLs], ?_, ?_⟩
  · exact (((L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).contMDiff.comp_contMDiffOn hψ).congr
      fun x _ ↦ hφ_apply x).mono hφ_source.le
  · exact (hψ_symm.comp (L.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).contMDiff.contMDiffOn
      fun q hq ↦ by rwa [hφ_target] at hq).congr fun q _ ↦ hφ_symm_apply q

/-- One descending arc: the step `exists_trivialization_union_descendingArcs` for a single chart,
with a set `S` that need not be closed. The square of `exists_trivialization_union_square` is the
rectangle `[-√ε, √ε] × [-δ, δ]` in the coordinates of `ψ`, for a small `δ`. -/
private theorem exists_trivialization_union_descendingArc [T2Space B]
    (hA : A.IsContMDiff ∞ J IZ I) (hAK : A.HasStructureGroup K)
    (hKc : IsClopen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) (hKp : IsPathConnected (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)))
    {S : Set B} (ψ : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin 2)))
    (hψ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ ψ.source)
    (hψ_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ ψ.symm ψ.target)
    {f : B → ℝ} {c ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hερ : ε < ρ ^ 2)
    (hρt : Metric.closedBall 0 ρ ⊆ ψ.target)
    (hfψ : ∀ x ∈ ψ.source, f x = c - ψ x 0 ^ 2 + ψ x 1 ^ 2)
    (hSf : ∀ x ∈ S, x ∈ ψ.source → f x ≤ c - ε) {b₀ : B}
    (hψA : ψ.source ⊆ (A.trivAt b₀).baseSet) (e : Trivialization Z p) (hSe : S ⊆ e.baseSet)
    (hends : ∀ x ∈ ψ.source, ‖ψ x‖ ^ 2 ≤ ε → ψ x 1 = 0 → f x ≤ c - ε → x ∈ e.baseSet)
    (he : e.IsContMDiffCoordChangeMem I J A K) :
    ∃ e' : Trivialization Z p,
      S ∪ (ψ.source ∩ ψ ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ y 1 = 0}) ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem I J A K := by
  have hnorm (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hball {y : EuclideanSpace ℝ (Fin 2)} (hy : y 0 ^ 2 + y 1 ^ 2 ≤ ρ ^ 2) : y ∈ ψ.target :=
    hρt <| mem_closedBall_zero_iff.2 <|
      (pow_le_pow_iff_left₀ (norm_nonneg y) hρ.le two_ne_zero).1 (by rw [hnorm]; exact hy)
  set a := √ε
  have ha : 0 < a := Real.sqrt_pos.2 hε
  have ha2 : a ^ 2 = ε := Real.sq_sqrt hε.le
  -- The chart points over `e.baseSet` form an open set `O` containing the ends `(±a, 0)` of the
  -- arc, so a ball of radius `r` around each end lies in `O`.
  set O := ψ.target ∩ ψ.symm ⁻¹' e.baseSet
  have hO : IsOpen O := ψ.isOpen_inter_preimage_symm e.open_baseSet
  have hwO (s : ℝ) (hs : s ^ 2 = 1) : !₂[s * a, 0] ∈ O := by
    have hw : !₂[s * a, 0] ∈ ψ.target := hball (by simp [mul_pow, hs, ha2, hερ.le])
    refine ⟨hw, hends _ (ψ.map_target hw) ?_ ?_ ?_⟩ <;>
      simp only [ψ.right_inv hw, hnorm, hfψ _ (ψ.map_target hw)] <;>
      simp [mul_pow, hs, ha2]
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.1 hO _ (hwO (-1) (by norm_num))
  obtain ⟨r₂, hr₂, hr₂O⟩ := Metric.isOpen_iff.1 hO _ (hwO 1 (by norm_num))
  -- The half-height `δ` of the rectangle.
  set δ := min (min r₁ r₂ / 2) √(ρ ^ 2 - ε)
  have hδ : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.2 (sub_pos.2 hερ))
  have hδr₁ : δ < r₁ := (min_le_left _ _).trans_lt (by linarith [min_le_left r₁ r₂])
  have hδr₂ : δ < r₂ := (min_le_left _ _).trans_lt (by linarith [min_le_right r₁ r₂])
  have hδ2 : δ ^ 2 ≤ ρ ^ 2 - ε := by
    calc δ ^ 2 ≤ √(ρ ^ 2 - ε) ^ 2 := pow_le_pow_left₀ hδ.le (min_le_right _ _) 2
      _ = ρ ^ 2 - ε := Real.sq_sqrt (sub_pos.2 hερ).le
  -- The chart `ψ` followed by the rescaling `y ↦ (y 0 / a, y 1 / δ)` onto `ℝ × ℝ`.
  obtain ⟨φ, hφ_source, hφ_target, hφ_apply, hφ_symm_apply, hφ, hφ_symm⟩ :=
    exists_rescaled_chart ψ hψ hψ_symm ha.ne' hδ.ne'
  have hLsq {q : ℝ × ℝ} (hq : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
      !₂[a * q.1, δ * q.2] ∈ ψ.target := by
    refine hball ?_
    have h1 : q.1 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hq.1)
    have h2 : q.2 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hq.2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_pow, ha2]
    nlinarith
  -- A point of the rectangle in `S` has `f ≤ c - ε`, so it lies on one of the ends.
  have hSQ : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, φ.symm q ∈ S → q.1 = -1 ∨ q.1 = 1 := by
    intro q hq hqS
    rw [hφ_symm_apply] at hqS
    have hqt := hLsq hq
    have hf := hSf _ hqS (ψ.map_target hqt)
    rw [hfψ _ (ψ.map_target hqt), ψ.right_inv hqt] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_pow, ha2] at hf
    have h1 : q.1 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hq.1)
    have h : (q.1 + 1) * (q.1 - 1) = 0 := by nlinarith [sq_nonneg (δ * q.2)]
    rcases mul_eq_zero.1 h with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  -- The image of an end lies in a ball of radius `r₁` or `r₂` around an end of the arc.
  have hends' : ∀ q ∈ ({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, φ.symm q ∈ e.baseSet := by
    intro q hq
    have hd : dist !₂[a * q.1, δ * q.2] !₂[q.1 * a, 0] ≤ δ := by
      rw [dist_eq_norm, ← abs_norm, ← Real.sqrt_sq_eq_abs, hnorm]
      refine Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩
      have h2 : q.2 ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 hq.2)
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg δ]
    rw [hφ_symm_apply]
    rcases (hq.1 : q.1 = -1 ∨ q.1 = 1) with h | h <;> rw [h] at hd ⊢
    exacts [(hr₁O (Metric.mem_ball.2 (hd.trans_lt hδr₁))).2,
      (hr₂O (Metric.mem_ball.2 (hd.trans_lt hδr₂))).2]
  obtain ⟨e', he'S, he'⟩ := exists_trivialization_union_square hA hAK hKc hKp φ
    hφ hφ_symm (fun q hq ↦ (hφ_target q).2 (hLsq hq)) (hφ_source ▸ hψA) hSQ e hSe hends' he
  refine ⟨e', fun x hx ↦ he'S ?_, he'⟩
  rcases hx with hx | ⟨hxs, hx0, hx1⟩
  · exact Or.inl hx
  · refine Or.inr ⟨φ x, ⟨?_, ?_⟩, φ.left_inv (hφ_source ▸ hxs)⟩
    · rw [hφ_apply, mem_Icc, ← abs_le, abs_div, abs_of_pos ha, div_le_one ha]
      exact Real.abs_le_sqrt (by rw [hnorm] at hx0; nlinarith)
    · simp [hφ_apply, hx1]

/-- **The index-`1` step.** Let `p` have a smooth atlas `A` with compact fibre `Z` and structure
group `K`, a path-connected clopen set of diffeomorphisms of `Z` for the weak Whitney topology,
such as `SymplecticGeometry.diffPlus` for an oriented $S^2$-bundle. Let `f : B → ℝ` be a
function, `D k` sets, and `ψ i`, for finitely many `i`, charts of `B` onto open sets of
the plane, smooth with smooth inverses, with disjoint sources each disjoint from every `D k`
and inside the base set of a chart of `A`. Suppose that `f = c - y₀² + y₁²` in each chart
`ψ i`, whose target contains the closed ball of radius `ρ`, with `0 < ρ` and `0 < ε < ρ²`.
Then a trivialization of `p` over a set containing `{f ≤ c - ε} \ ⋃ k, D k`, smooth with a
smooth inverse and with coordinate changes with the charts of `A` in `K`, gives one with the same
properties over a set that also contains each descending arc `{‖y‖² ≤ ε, y₁ = 0}` of the
charts `ψ i`, the cell of `TauCeti.exists_inter_sublevel_union_cells_deformation` of index
`1` in dimension `2`. -/
theorem exists_trivialization_union_descendingArcs [T2Space B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) (hKc : IsClopen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)))
    (hKp : IsPathConnected (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) {f : B → ℝ} {ι' : Type*}
    {D : ι' → Set B} {ι : Type*} [Finite ι]
    (ψ : ι → OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin 2)))
    (hψ : ∀ i, ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (ψ i) (ψ i).source)
    (hψ_symm : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ (ψ i).symm (ψ i).target)
    (hψd : Pairwise (Disjoint on fun i ↦ (ψ i).source))
    (hDψ : ∀ k i, Disjoint (D k) (ψ i).source) {c ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hερ : ε < ρ ^ 2) (hρt : ∀ i, Metric.closedBall 0 ρ ⊆ (ψ i).target)
    (hfψ : ∀ i, ∀ x ∈ (ψ i).source, f x = c - ψ i x 0 ^ 2 + ψ i x 1 ^ 2) {b : ι → B}
    (hψA : ∀ i, (ψ i).source ⊆ (A.trivAt (b i)).baseSet) (e : Trivialization Z p)
    (hSe : f ⁻¹' Iic (c - ε) \ ⋃ k, D k ⊆ e.baseSet)
    (he : e.IsContMDiffCoordChangeMem I J A K) :
    ∃ e' : Trivialization Z p, (f ⁻¹' Iic (c - ε) \ ⋃ k, D k) ∪
        ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ y 1 = 0} ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem I J A K := by
  classical
  have := Fintype.ofFinite ι
  set S := f ⁻¹' Iic (c - ε) \ ⋃ k, D k
  set arc : ι → Set B := fun i ↦ (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ y 1 = 0}
  -- Add the arcs one at a time.
  suffices h : ∀ s : Finset ι, ∃ e' : Trivialization Z p, S ∪ ⋃ i ∈ s, arc i ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem I J A K by
    obtain ⟨e', h₁, h₂⟩ := h Finset.univ
    exact ⟨e', fun x hx ↦ h₁ (by simpa using hx), h₂⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simpa using hSe, he⟩
  | @insert j s hj ih =>
    obtain ⟨e₁, h₁, he₁⟩ := ih
    -- A point of `S` or of an earlier arc in the source of `ψ j` lies in `S`.
    have hSf : ∀ x ∈ S ∪ ⋃ i ∈ s, arc i, x ∈ (ψ j).source → f x ≤ c - ε := by
      rintro x (hx | hx) hxj
      · exact hx.1
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        exact ((hψd fun h : i = j ↦ hj (h ▸ hi)).ne_of_mem hxi.1 hxj rfl).elim
    have hends : ∀ x ∈ (ψ j).source, ‖ψ j x‖ ^ 2 ≤ ε → ψ j x 1 = 0 → f x ≤ c - ε →
        x ∈ e₁.baseSet := fun x hxj _ _ hfx ↦
      h₁ (Or.inl ⟨hfx, by simpa using fun k hk ↦ (hDψ k j).ne_of_mem hk hxj rfl⟩)
    obtain ⟨e₂, h₂, he₂⟩ := exists_trivialization_union_descendingArc hA hAK hKc hKp (ψ j)
      (hψ j) (hψ_symm j) hε hρ hερ (hρt j) (hfψ j) hSf (hψA j) e₁ h₁ hends he₁
    refine ⟨e₂, fun x hx ↦ h₂ ?_, he₂⟩
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hx ⊢
    tauto

end Arc

section CriticalLevel

open TauCeti

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ EZ] [IZ.Boundaryless] [T2Space Z] [CompactSpace Z] [IsManifold IZ ∞ Z]

variable {EB : Type*} [NormedAddCommGroup EB] [InnerProductSpace ℝ EB]
  [ChartedSpace EB B] {f : B → ℝ}

/-- **The step across one critical level.** Let `p : M → B` have a smooth atlas `A` with compact
fibre `Z` and structure group `K`, a path-connected clopen set of diffeomorphisms of `Z` for the
weak Whitney topology, such as `SymplecticGeometry.diffPlus` for an oriented $S^2$-bundle, over a
compact surface `B`. Let `f : B → ℝ` be smooth and `D i` open sets with `c i < f` on `D i` and
`f ≤ c i` on the frontier of `D i`, and let `ε > 0`. Suppose that each critical point of `f` in
`f⁻¹[a - ε, a + ε] \ ⋃ i, D i` lies on the level `a`, outside the closure of `⋃ i, D i`, and is
nondegenerate of Morse index `0` or `1`. Then a trivialization of `p` over a set containing
`{f ≤ a - ε} \ ⋃ i, D i`, smooth with a smooth inverse and with coordinate changes with the
charts of `A` in `K`, gives one with the same properties over a set containing
`{f ≤ a + ε} \ ⋃ i, D i`. -/
theorem exists_trivialization_sublevel_diff_of_critical [CompactSpace B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    [T2Space B] (hdim : Module.finrank ℝ EB = 2)
    (hA : A.IsContMDiff ∞ 𝓘(ℝ, EB) IZ I) (hAK : A.HasStructureGroup K)
    (hKc : IsClopen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) (hKp : IsPathConnected (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)))
    (hf : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ) ∞ f) {ι : Type*} {D : ι → Set B} {c : ι → ℝ}
    (hD : ∀ i, IsOpen (D i)) (hDc : ∀ i, ∀ y ∈ D i, c i < f y)
    (hDfr : ∀ i, ∀ z ∈ frontier (D i), f z ≤ c i) {a ε : ℝ} (hε : 0 < ε)
    (hcrit : ∀ x ∉ ⋃ i, D i, a - ε ≤ f x → f x ≤ a + ε → mfderiv 𝓘(ℝ, EB) 𝓘(ℝ) f x = 0 →
      f x = a ∧ x ∉ closure (⋃ i, D i) ∧ IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, EB) f x ∧
        (manifoldMorseIndex 𝓘(ℝ, EB) f x = 0 ∨ manifoldMorseIndex 𝓘(ℝ, EB) f x = 1))
    (e : Trivialization Z p) (hae : f ⁻¹' Iic (a - ε) \ ⋃ i, D i ⊆ e.baseSet)
    (he : e.IsContMDiffCoordChangeMem I 𝓘(ℝ, EB) A K) :
    ∃ e' : Trivialization Z p, f ⁻¹' Iic (a + ε) \ ⋃ i, D i ⊆ e'.baseSet ∧
      e'.IsContMDiffCoordChangeMem I 𝓘(ℝ, EB) A K := by
  classical
  have : FiniteDimensional ℝ EB := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have := A.isProperMap_proj.compactSpace
  have hK : IsOpen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)) := hKc.isOpen
  set W := ⋃ i, D i
  have hWo : IsOpen W := isOpen_iUnion hD
  -- Morse charts at the critical points of level `a` off `W`, and a descending flow.
  obtain ⟨φ, hdisj, Φ, hΦ, -, -, δ₀, ⟨hδ₀, hδ₀ε⟩, hδ₀'⟩ :=
    exists_morseChart_flow_mapsTo_sublevel_union_cells hf hWo
      (forall_exists_subset_frontier_lt_iUnion hDc hDfr) hε
      (fun x hx h₁ h₂ hd ↦ (hcrit x hx h₁ h₂ hd).1)
      (fun x hx hfx hd ↦ (hcrit x hx (by linarith) (by linarith) hd).2.2.1)
  set P := ↥(criticalPoints 𝓘(ℝ, EB) f ∩ (f ⁻¹' {a} \ W))
  have hP (q : P) := hcrit q q.prop.2.2 (by rw [mem_singleton_iff.1 q.prop.2.1]; linarith)
    (by rw [mem_singleton_iff.1 q.prop.2.1]; linarith)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.prop.1)
  have : Finite P := Set.Finite.to_subtype <|
    finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
      (hf.of_le (by simp)) ((isClosed_singleton.preimage hf.continuous).sdiff hWo).isCompact
      fun x hx ↦ (hP ⟨x, hx⟩).2.2.1
  -- Saddle charts at the points of index `1`, inside a chart of `A` and off the closure of `W`.
  set Q := {q : P // manifoldMorseIndex 𝓘(ℝ, EB) f q = 1}
  have hs (q : P) : IsOpen ((A.trivAt q).baseSet ∩ (closure W)ᶜ) :=
    (A.trivAt q).open_baseSet.inter isClosed_closure.isOpen_compl
  choose ψ hψs _ _ hψ hψ_symm hfψ ρ hρ hρt hcell using fun q : Q ↦
    (φ q.val).exists_saddleChart_subset_image_closedBall_negativeExtend hdim q.prop (hs q.val)
      ⟨A.mem_baseSet_trivAt q.val, (hP q.val).2.1⟩
  obtain ⟨ρ₀, hρ₀, hρ₀ρ⟩ : ∃ ρ₀ > 0, ∀ q, ρ₀ ≤ ρ q := by
    rcases isEmpty_or_nonempty Q with h | h
    · exact ⟨1, one_pos, fun q ↦ isEmptyElim q⟩
    obtain ⟨q₀, hq₀⟩ := Finite.exists_min ρ
    exact ⟨ρ q₀, hρ q₀, hq₀⟩
  -- The depth `δ` of the band below the level.
  set δ := min δ₀ (ρ₀ ^ 2 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδρ₀ : δ < ρ₀ ^ 2 := (min_le_right _ _).trans_lt (by linarith [sq_pos_of_pos hρ₀])
  have hδρ (q : Q) : δ ≤ ρ q ^ 2 := hδρ₀.le.trans (pow_le_pow_left₀ hρ₀.le (hρ₀ρ q) 2)
  obtain ⟨hT, hO⟩ := hδ₀' δ hδ (min_le_left _ _)
  -- The band step from `a - ε` to `a - δ`.
  obtain ⟨e₁, he₁b, he₁⟩ := exists_trivialization_sublevel_diff hA hAK hK hf hD
    hDc hDfr (a := a - ε) (b := a - δ) (by linarith [min_le_left δ₀ (ρ₀ ^ 2 / 2)])
    (fun x hx h₁ h₂ hd ↦ by linarith [(hcrit x hx h₁ (by linarith) hd).1]) e hae he
  -- The index-`1` step, adding the descending arcs.
  set arc : Q → Set B := fun q ↦ (ψ q).source ∩ ψ q ⁻¹' {u | ‖u‖ ^ 2 ≤ δ ∧ u 1 = 0}
  obtain ⟨e₂, he₂b, he₂⟩ := exists_trivialization_union_descendingArcs hA hAK
    hKc hKp ψ hψ hψ_symm
    (fun q q' hqq' ↦ (hdisj fun h ↦ hqq' (Subtype.ext h)).mono
      (((hψs q).trans inter_subset_left).trans subset_closure)
      (((hψs q').trans inter_subset_left).trans subset_closure))
    (fun k q ↦ disjoint_left.2 fun y hyk hyq ↦
      (hψs q hyq).2.2 (subset_closure (mem_iUnion.2 ⟨k, hyk⟩)))
    hδ hρ₀ hδρ₀ (fun q ↦ (Metric.closedBall_subset_closedBall (hρ₀ρ q)).trans (hρt q))
    (fun q y hy ↦ by rw [hfψ q y hy, mem_singleton_iff.1 q.val.prop.2.1])
    (b := fun q ↦ q.val.val) (fun q ↦ (hψs q).trans (inter_subset_right.trans inter_subset_left))
    e₁ he₁b he₁
  -- The index-`0` step, adding the minima; the set it extends from is closed.
  have harc (q : Q) : IsClosed (arc q) := by
    have hsub : {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 ≤ δ ∧ u 1 = 0} ⊆
        Metric.closedBall 0 (ρ q) := fun u hu ↦ mem_closedBall_zero_iff.2 <|
      (pow_le_pow_iff_left₀ (norm_nonneg _) (hρ q).le two_ne_zero).1 (hu.1.trans (hδρ q))
    have hcl : IsClosed {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ^ 2 ≤ δ ∧ u 1 = 0} :=
      (isClosed_le (continuous_norm.pow 2) continuous_const).inter
        (isClosed_eq ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)) continuous_const)
    rw [show arc q = _ from ((ψ q).symm_image_eq_source_inter_preimage
      (hsub.trans (hρt q))).symm]
    exact ((isCompact_closedBall 0 (ρ q)).of_isClosed_subset hcl hsub).image_of_continuousOn
      ((ψ q).continuousOn_symm.mono (hsub.trans (hρt q))) |>.isClosed
  obtain ⟨e₃, he₃b, he₃⟩ := exists_trivialization_union_of_finite hA hAK
    (((isClosed_Iic.preimage hf.continuous).sdiff hWo).union (isClosed_iUnion_of_finite harc))
    (finite_range fun q : {q : P // manifoldMorseIndex 𝓘(ℝ, EB) f q = 0} ↦ (q.val : B))
    e₂ he₂b he₂
  -- The flow carries `{f ≤ a + ε} \ W` into the new base set, which contains every cell.
  obtain ⟨T₀, -, hT₀⟩ := hO e₃.baseSet e₃.open_baseSet (fun y hy ↦ he₃b (Or.inl (Or.inl hy)))
    fun q ↦ by
      rcases (hP q).2.2.2 with h0 | h1
      · rw [(φ q).image_closedBall_negativeExtend_of_manifoldMorseIndex_eq_zero h0
          (Real.sqrt_nonneg _), singleton_subset_iff]
        exact he₃b (Or.inr ⟨⟨q, h0⟩, rfl⟩)
      · exact (hcell ⟨q, h1⟩ δ hδ.le (hδρ _) (hT q)).trans_subset fun y hy ↦
          he₃b (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨q, h1⟩, hy⟩)))
  obtain ⟨e', he'b, he'⟩ := exists_trivialization_flow_preimage hA hAK hK Φ hΦ T₀ e₃ he₃
  exact ⟨e', fun x hx ↦ he'b ▸ hT₀ hx, he'⟩

/-- **Triviality away from the maxima.** Let `p : M → B` have a smooth atlas `A` with compact
fibre `Z` and structure group `K`, a path-connected clopen set of diffeomorphisms of `Z` for the
weak Whitney topology, such as `SymplecticGeometry.diffPlus` for an oriented $S^2$-bundle, over a
nonempty compact surface `B`. Let `f : B → ℝ` be a Morse function and `D i` open sets with
`c i < f` on `D i` and `f ≤ c i` on the frontier of `D i`, such that every critical point of `f`
outside `⋃ i, D i` lies outside its closure and does not have Morse index `2`; for instance the
discs of `TauCeti.IsMorse.exists_superlevel_discs` around the local maxima. Then `p` has a
trivialization over a set containing the complement of `⋃ i, D i`, smooth with a smooth inverse
for the smooth structure of `B`, and with coordinate changes with the charts of `A` in `K`. -/
theorem exists_trivialization_compl_discs [CompactSpace B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    [T2Space B] [Nonempty B] (hdim : Module.finrank ℝ EB = 2)
    (hA : A.IsContMDiff ∞ 𝓘(ℝ, EB) IZ I) (hAK : A.HasStructureGroup K)
    (hKc : IsClopen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) (hKp : IsPathConnected (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)))
    (hf : IsMorse 𝓘(ℝ, EB) f) {ι : Type*} {D : ι → Set B} {c : ι → ℝ}
    (hD : ∀ i, IsOpen (D i)) (hDc : ∀ i, ∀ y ∈ D i, c i < f y)
    (hDfr : ∀ i, ∀ z ∈ frontier (D i), f z ≤ c i)
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, EB) f, x ∉ ⋃ i, D i →
      x ∉ closure (⋃ i, D i) ∧ manifoldMorseIndex 𝓘(ℝ, EB) f x ≠ 2) :
    ∃ e : Trivialization Z p, (⋃ i, D i)ᶜ ⊆ e.baseSet ∧
      e.IsContMDiffCoordChangeMem I 𝓘(ℝ, EB) A K := by
  classical
  have : FiniteDimensional ℝ EB := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hK : IsOpen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)) := hKc.isOpen
  have hfs : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ) ∞ f := hf.contMDiff
  set W := ⋃ i, D i
  -- The critical values of `f` off `W`.
  have hV : (f '' (criticalPoints 𝓘(ℝ, EB) f \ W)).Finite :=
    (hf.finite_criticalPoints.subset sdiff_subset).image f
  set T := hV.toFinset
  have hT {x : B} (hx : x ∉ W) (hd : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ) f x = 0) : f x ∈ T :=
    hV.mem_toFinset.2 ⟨x, ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hd, hx⟩, rfl⟩
  -- Induction on the number of critical values off `W` up to the level `b`.
  have key (n : ℕ) : ∀ b : ℝ, (T.filter (· ≤ b)).card = n → ∃ e : Trivialization Z p,
      f ⁻¹' Iic b \ W ⊆ e.baseSet ∧ e.IsContMDiffCoordChangeMem I 𝓘(ℝ, EB) A K := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro b hn
    rcases (T.filter (· ≤ b)).eq_empty_or_nonempty with h | hne
    · -- No critical value off `W` up to `b`: the band step from below the minimum of `f`.
      obtain ⟨m, hm⟩ := (isCompact_range hfs.continuous).bddBelow
      have hempty : f ⁻¹' Iic (min b (m - 1)) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
        linarith [hm (mem_range_self x), min_le_right b (m - 1), mem_Iic.1 hx]
      exact exists_trivialization_sublevel_diff hA hAK hK hfs hD hDc hDfr (min_le_left b (m - 1))
        (fun x hx _ hxb hd ↦ (Finset.eq_empty_iff_forall_notMem.1 h) (f x)
          (Finset.mem_filter.2 ⟨hT hx hd, hxb⟩))
        (A.trivAt (Classical.arbitrary B)) (by simp [hempty])
        (hA.isContMDiffCoordChangeMem_trivAt hAK _)
    -- The highest critical value `v` off `W` up to `b`, and a gap `ε` around it.
    set v := (T.filter (· ≤ b)).max' hne
    have hvT : v ∈ T.filter (· ≤ b) := Finset.max'_mem _ hne
    have hvb : v ≤ b := (Finset.mem_filter.1 hvT).2
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1
      ((T.erase v).finite_toSet.isClosed.isOpen_compl) v (by simp)
    have hgap {w : ℝ} (hw : w ∈ T) (h₁ : v - ε / 2 ≤ w) (h₂ : w ≤ v + ε / 2) : w = v := by
      by_contra hne'
      refine hεO (Metric.mem_ball.2 ?_) (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne', hw⟩))
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    -- The trivialization below the gap, by induction.
    have hlt : (T.filter (· ≤ v - ε / 2)).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun w hw ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1,
        by linarith [(Finset.mem_filter.1 hw).2]⟩, fun hsub ↦ ?_⟩
      have := (Finset.mem_filter.1 (hsub hvT)).2
      linarith
    obtain ⟨e₁, he₁b, he₁⟩ := ih _ hlt _ rfl
    -- The step across the level `v`.
    obtain ⟨e₂, he₂b, he₂⟩ := exists_trivialization_sublevel_diff_of_critical hdim hA hAK hKc
      hKp hfs hD hDc hDfr (half_pos hε)
      (fun x hx h₁ h₂ hd ↦ by
        have hc := mem_criticalPoints_iff_mfderiv_eq_zero.2 hd
        have hidx := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, EB)) (f := f) (x := x)
        refine ⟨hgap (hT hx hd) h₁ h₂, (hcrit x hc hx).1,
          hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hd, ?_⟩
        have := (hcrit x hc hx).2
        omega)
      e₁ he₁b he₁
    rcases le_or_gt b (v + ε / 2) with hb | hb
    · exact ⟨e₂, fun x hx ↦ he₂b ⟨(mem_Iic.1 hx.1).trans hb, hx.2⟩, he₂⟩
    -- The band step from `v + ε / 2` up to `b`, which has no critical value off `W`.
    exact exists_trivialization_sublevel_diff hA hAK hK hfs hD hDc hDfr hb.le
      (fun x hx h₁ h₂ hd ↦ by
        have := (T.filter (· ≤ b)).le_max' (f x) (Finset.mem_filter.2 ⟨hT hx hd, h₂⟩)
        linarith)
      e₂ he₂b he₂
  obtain ⟨b, hb⟩ := (isCompact_range hfs.continuous).bddAbove
  obtain ⟨e, heb, he⟩ := key _ b rfl
  exact ⟨e, fun x hx ↦ heb ⟨mem_Iic.2 (hb (mem_range_self x)), hx⟩, he⟩

end CriticalLevel

end SymplecticGeometry

end
