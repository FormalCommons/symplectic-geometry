/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import SymplecticGeometry.Geometry.Manifold.FiberBundle.TrivializationExtension
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.ComplexStructure
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.SmoothLoop
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Gluing
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoordinateDisc
public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Flow
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Dynamics.Flow.Lyapunov
import SymplecticGeometry.Geometry.Manifold.Morse.BandFlow
import SymplecticGeometry.Geometry.Manifold.Morse.DescendingCell
import SymplecticGeometry.Geometry.Manifold.Morse.SuperlevelDisc
import SymplecticGeometry.Topology.FiberBundle.Basic
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Curve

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
(`TauCeti.MorseChart.exists_saddleChart_subset_descendingCell`), the index-`0`
step adds the minima, whose cells are points, and the flow pulls the result back
(`SymplecticGeometry.exists_trivialization_sublevel_diff_of_critical`).

For a Morse function on a compact surface whose critical points off `⋃ i, D i` avoid the closure
of `⋃ i, D i` and have index `0` or `1`, as when the `D i` are discs around the local maxima,
these steps give a trivialization over a neighbourhood of the complement of `⋃ i, D i`
(`SymplecticGeometry.exists_trivialization_compl_discs`). Its proof runs
`TauCeti.IsMorse.band_induction` from a level below the minimum of `f`, where the sublevel set is
empty, to a level above its maximum: the band step crosses the bands without critical points, and
the step across one critical level crosses a thin band around each critical value, isolated by
`TauCeti.IsMorse.exists_criticalPoints_inter_preimage_Icc_subset`.

On a compact surface with a homological orientation, the sets `D i` can be coordinate discs
(`SymplecticGeometry.CoordinateDisc`), the form in which `SphereBundle/Gluing.lean` glues
bundles: those of `TauCeti.IsMorse.exists_superlevel_coordinateDiscs`, one around each local
maximum of a Morse function given by `TauCeti.exists_isMorse`, with each closed disc inside the
base set of a chart of `A` (`SymplecticGeometry.exists_coordinateDiscs_trivialization_compl`).

Over the collar of such a disc, a `diffPlus`-valued coordinate change is smoothly homotopic to a
constant times the rotation loop `SymplecticGeometry.rotationLoop ε`, `ε = 0` or `1`, read
through the angle of the disc
(`SymplecticGeometry.CoordinateDisc.exists_contMDiffOn_homotopy_mul_rotationLoop`). The radial
homotopy `SymplecticGeometry.CoordinateDisc.exists_contMDiffOn_radial_homotopy` brings it to a
loop read on one circle of the collar, Smale's theorem in the form
`SymplecticGeometry.exists_contMDiff_homotopy_mul_rotationLoop` brings that loop to a rotation
loop, and Tau Ceti's `TauCeti.curveConcat` joins the two homotopies. Both rest at their common
end near the junction, so the concatenation stays smooth.

## Main results

* `SymplecticGeometry.exists_trivialization_sublevel_diff`: the band step.
* `SymplecticGeometry.exists_trivialization_union_descendingArcs`: the index-`1` step on a
  surface, adding the descending arcs of finitely many Morse charts.
* `SymplecticGeometry.exists_trivialization_sublevel_diff_of_critical`: the step across one
  critical level whose critical points off the sets `D i` have index `0` or `1`.
* `SymplecticGeometry.exists_trivialization_compl_discs`: triviality over a neighbourhood of the
  complement of the sets `D i`, for a Morse function on a compact surface.
* `SymplecticGeometry.exists_coordinateDiscs_trivialization_compl`: finitely many disjoint
  coordinate discs, each inside a chart of `A`, with a trivialization over the complement of
  their open discs.
* `SymplecticGeometry.CoordinateDisc.exists_contMDiffOn_homotopy_mul_rotationLoop`: a clutching
  map on a collar is smoothly homotopic to a translated rotation loop.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3 (Theorems 3.1 and 3.2).
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2, where sphere bundles over surfaces are classified.
* [S. Smale, *Diffeomorphisms of the 2-sphere*][Smale1959].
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
    (φ q.val).exists_saddleChart_subset_descendingCell hdim q.prop (hs q.val)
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
      · rw [(φ q).descendingCell_eq_singleton_of_manifoldMorseIndex_eq_zero h0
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
  have : FiniteDimensional ℝ EB := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hK : IsOpen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)) := hKc.isOpen
  have hfs : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ) ∞ f := hf.contMDiff
  -- `Q s`: some trivialization covers the part of `{f ≤ s}` off the sets `D i`.
  let Q (s : ℝ) : Prop := ∃ e : Trivialization Z p,
    f ⁻¹' Iic s \ ⋃ i, D i ⊆ e.baseSet ∧ e.IsContMDiffCoordChangeMem I 𝓘(ℝ, EB) A K
  obtain ⟨m, hm⟩ := (isCompact_range hfs.continuous).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range hfs.continuous).bddAbove
  have hmb : m - 1 ≤ b + 1 := by
    linarith [hm (mem_range_self (Classical.arbitrary B)),
      hb (mem_range_self (Classical.arbitrary B))]
  -- Induction over the critical levels of `f` in `[m - 1, b + 1]`.
  have hQ : Q (m - 1) → Q (b + 1) := by
    refine hf.band_induction (P := fun s t _ ↦ Q s → Q t) hmb
      (isClosed_Icc.preimage hfs.continuous).isCompact
      (isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ by linarith [hm (mem_range_self x)])
      (isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ by linarith [hb (mem_range_self x)]) ?_ ?_
      (fun _ _ _ _ _ _ h₁ h₂ h ↦ h₂ (h₁ h))
    · -- A band without critical points: the band step.
      rintro s t hst - hnc ⟨e, heb, he⟩
      exact exists_trivialization_sublevel_diff hA hAK hK hfs hD hDc hDfr hst
        (fun x _ h₁ h₂ hd ↦ hnc x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hd) ⟨h₁, h₂⟩)
        e heb he
    · -- A thin band around one critical level: the step across it.
      rintro q - - - δ hδ hcpt
      obtain ⟨ε, hε, hεδ, hsub⟩ := hf.exists_criticalPoints_inter_preimage_Icc_subset hδ hcpt
      refine ⟨ε, hε, hεδ, fun ⟨e, heb, he⟩ ↦ ?_⟩
      exact exists_trivialization_sublevel_diff_of_critical hdim hA hAK hKc hKp hfs hD hDc hDfr
        hε (fun x hx h₁ h₂ hd ↦ by
          have hc := mem_criticalPoints_iff_mfderiv_eq_zero.2 hd
          have hidx := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, EB)) (f := f) (x := x)
          refine ⟨hsub ⟨hc, h₁, h₂⟩, (hcrit x hc hx).1,
            hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hd, ?_⟩
          have := (hcrit x hc hx).2
          omega)
        e heb he
  -- Below `m - 1` the sublevel set is empty, so any chart of `A` starts the induction.
  obtain ⟨e, heb, he⟩ := hQ ⟨A.trivAt (Classical.arbitrary B),
    fun x hx ↦ absurd (mem_Iic.1 hx.1) (by linarith [hm (mem_range_self x)]),
    hA.isContMDiffCoordChangeMem_trivAt hAK _⟩
  exact ⟨e, fun x hx ↦ heb ⟨mem_Iic.2 ((hb (mem_range_self x)).trans (by linarith)), hx⟩, he⟩

end CriticalLevel

section CoordinateDiscs

open TauCeti

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ EZ] [IZ.Boundaryless] [T2Space Z] [CompactSpace Z] [IsManifold IZ ∞ Z]

/-- **Coordinate discs with a trivialization over their complement.** Let `p : M → B` have a
smooth atlas `A` with compact fibre `Z` and structure group `K`, a path-connected clopen set of
diffeomorphisms of `Z` for the weak Whitney topology, such as `SymplecticGeometry.diffPlus` for
an oriented $S^2$-bundle, over a nonempty compact surface `B` with a homological orientation `o`.
Then there are finitely many coordinate discs `φ i` for `o`, whose coordinates are smooth on
their images and whose closed discs are pairwise disjoint, points `b i` such that the closed disc
of `φ i` lies in the base set of the chart `A.trivAt (b i)`, and a trivialization of `p` over a
set containing the complement of the open discs, smooth with a smooth inverse for the smooth
structure of `B`, and with coordinate changes with the charts of `A` in `K`. -/
theorem exists_coordinateDiscs_trivialization_compl {EB B : Type} [NormedAddCommGroup EB]
    [InnerProductSpace ℝ EB] [FiniteDimensional ℝ EB] [TopologicalSpace B] [ChartedSpace EB B]
    [CompactSpace B] [IsManifold 𝓘(ℝ, EB) ∞ B] [T2Space B] [Nonempty B]
    (hdim : Module.finrank ℝ EB = 2) (o : HomologicalOrientation B EB 2) {p : M → B}
    {A : TauCeti.MapFiber.Atlas Z p} (hA : A.IsContMDiff ∞ 𝓘(ℝ, EB) IZ I)
    (hAK : A.HasStructureGroup K) (hKc : IsClopen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z)))
    (hKp : IsPathConnected (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) :
    ∃ (ι : Type) (_ : Finite ι) (φ : ι → CoordinateDisc o) (b : ι → B),
      (∀ i, ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, ℂ) ∞ (φ i).coord (range (φ i))) ∧
      Pairwise (Disjoint on fun i ↦ (φ i).disc) ∧ (∀ i, (φ i).disc ⊆ (A.trivAt (b i)).baseSet) ∧
      ∃ e₀ : Trivialization Z p, (⋃ i, (φ i).openDisc)ᶜ ⊆ e₀.baseSet ∧
        e₀.IsContMDiffCoordChangeMem I 𝓘(ℝ, EB) A K := by
  obtain ⟨f, hf⟩ := exists_isMorse (I := 𝓘(ℝ, EB)) (M := B)
  obtain ⟨φ, r, hdisj, hφ⟩ := hf.exists_superlevel_coordinateDiscs hdim o
    (U := fun x ↦ (A.trivAt x).baseSet)
    fun x ↦ (A.trivAt x).open_baseSet.mem_nhds (A.mem_baseSet_trivAt x)
  choose _ hφ0 hcoord _ hcl hU hgt hfr hcrit using hφ
  have : Finite ↥(criticalPoints 𝓘(ℝ, EB) f ∩
      {q | manifoldMorseIndex 𝓘(ℝ, EB) f q = Module.finrank ℝ EB}) :=
    (hf.finite_criticalPoints.subset inter_subset_left).to_subtype
  -- The centre of each disc lies in its open disc.
  have hmem i : (i : B) ∈ (φ i).openDisc := hφ0 i ▸ (φ i).apply_zero_mem_openDisc
  have hcrit' : ∀ x ∈ criticalPoints 𝓘(ℝ, EB) f, x ∉ ⋃ i, (φ i).openDisc →
      x ∉ closure (⋃ i, (φ i).openDisc) ∧ manifoldMorseIndex 𝓘(ℝ, EB) f x ≠ 2 := by
    refine fun x hx hxD ↦ ⟨fun hxc ↦ ?_, fun h2 ↦ ?_⟩
    · -- A critical point in a closed disc is its centre, which lies in the open disc.
      rw [closure_iUnion_of_finite, mem_iUnion] at hxc
      obtain ⟨i, hi⟩ := hxc
      rw [hcl i] at hi
      exact hxD (mem_iUnion.2 ⟨i, hcrit i x hi hx ▸ hmem i⟩)
    · -- A critical point of index `2` is the centre of a disc.
      exact hxD (mem_iUnion.2 ⟨⟨x, hx, hdim ▸ h2⟩, hmem _⟩)
  obtain ⟨e₀, he₀b, he₀⟩ := exists_trivialization_compl_discs hdim hA hAK hKc hKp hf
    (D := fun i ↦ (φ i).openDisc) (fun i ↦ (φ i).isOpen_openDisc) hgt
    (fun i z hz ↦ (hfr i z hz).le) hcrit'
  exact ⟨_, inferInstance, φ, fun i ↦ i, hcoord, hdisj, hU, e₀, he₀b, he₀⟩

end CoordinateDiscs

section RotationLoop

/-- **A clutching map on a collar is homotopic to a translated rotation loop.** Let `φ` be a
smooth coordinate disc of a surface `S`, with a smooth coordinate on its range, let
`0 ≤ a < b ≤ 2`, and let `g : S → diffPlus` have smooth uncurried maps `(x, v) ↦ g x v` and
`(x, v) ↦ (g x)⁻¹ v` on `A × OnePoint ℂ`, for the image `A` of the annulus `a < ‖z‖ < b`. Then
for `ε = 0` or `ε = 1` and some `g₀ : diffPlus` there is a family `h : ℝ → S → diffPlus`
whose uncurried maps `(t, x, v) ↦ h t x v` and `(t, x, v) ↦ (h t x)⁻¹ v` are smooth on
`ℝ × A × OnePoint ℂ`, with `h 0 x = g x` for `x ∈ A` and
`h 1 x = g₀ * rotationLoop ε (φ.angle x)` for every `x`. -/
theorem CoordinateDisc.exists_contMDiffOn_homotopy_mul_rotationLoop {S : Type}
    [TopologicalSpace S] [T2Space S] {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
    [FiniteDimensional ℝ ES] [ChartedSpace ES S] {o : TauCeti.HomologicalOrientation S ES 2}
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM S] (φ : CoordinateDisc o)
    (hφ : ContMDiffOn IM 𝓘(ℝ, ℂ) ∞ φ.coord (range φ)) (hφ' : ContMDiff 𝓘(ℝ, ℂ) IM ∞ φ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) {g : S → diffPlus}
    (hg : ContMDiffOn (IM.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : S × OnePoint ℂ ↦ (g p.1 : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2)
      ((φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}) ×ˢ univ))
    (hg' : ContMDiffOn (IM.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : S × OnePoint ℂ ↦ ((g p.1)⁻¹ : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2)
      ((φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}) ×ˢ univ)) :
    ∃ (ε : ℤ) (g₀ : diffPlus) (h : ℝ → S → diffPlus), (ε = 0 ∨ ε = 1) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × S) × OnePoint ℂ ↦
          (h p.1.1 p.1.2 : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2)
        ((univ ×ˢ (φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b})) ×ˢ univ) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × S) × OnePoint ℂ ↦
          ((h p.1.1 p.1.2)⁻¹ : TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) p.2)
        ((univ ×ˢ (φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b})) ×ˢ univ) ∧
      (∀ x ∈ φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}, h 0 x = g x) ∧
      ∀ x, h 1 x = g₀ * rotationLoop ε (φ.angle x) := by
  set A := φ '' {z : ball | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}
  obtain ⟨r₀, har, hrb⟩ : ∃ r : ℝ, a < r ∧ r < b := ⟨(a + b) / 2, by linarith, by linarith⟩
  have hr₀ : 0 ≤ r₀ := by linarith
  -- The radial homotopy from `g` to `g` read on the circle of radius `r₀`.
  obtain ⟨h₁, h₁s, h₁s', -, h₁hi, h₁0, h₁1⟩ := φ.exists_contMDiffOn_radial_homotopy (n := ⊤) hφ
    hφ' ha (show a < r₀ by linarith) (show r₀ < b by linarith) (show r₀ < 2 by linarith) hg hg'
  -- That circle, as a loop in `diffPlus`, is smooth.
  have hnorm (θ : AddCircle (1 : ℝ)) : ‖r₀ • (AddCircle.toCircle θ : ℂ)‖ = r₀ := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr₀]
  set c : AddCircle (1 : ℝ) → ball := fun θ ↦
    ⟨r₀ • (AddCircle.toCircle θ : ℂ), mem_ball_iff.2 ((hnorm θ).trans_lt (by linarith))⟩
  set γ : AddCircle (1 : ℝ) → diffPlus := fun θ ↦ g (φ (c θ))
  have hCA : (φ '' {z : ball | ‖(z : ℂ)‖ = r₀}) ×ˢ (univ : Set (OnePoint ℂ)) ⊆ A ×ˢ univ :=
    prod_mono (image_mono fun z (hz : ‖(z : ℂ)‖ = r₀) ↦
      ⟨by rw [hz]; linarith, by rw [hz]; linarith⟩) subset_rfl
  obtain ⟨hγ, -⟩ := φ.contMDiff_loop_of_eq_smul_toCircle hφ' hr₀ (by linarith) (hg.mono hCA)
    (hg'.mono hCA) (γ := γ) fun θ w hw ↦
      congrArg (fun z ↦ g (φ z)) (Subtype.ext hw.symm)
  -- Smale's theorem: a smooth homotopy from `γ` to a translated rotation loop.
  obtain ⟨ε, h₂, hε, h₂0, h₂1, h₂s, h₂s'⟩ := exists_contMDiff_homotopy_mul_rotationLoop hγ
  have hγA (x : S) (hx : x ∈ A) : h₁ 1 x = γ (φ.angle x) :=
    h₁1 x hx (c (φ.angle x)) (by simp only [c, toCircle_angle])
  -- The concatenation, with the second homotopy slowed down near its ends.
  set s : ℝ → ℝ := TauCeti.collaredSmoothTransition
  have hs : ContDiff ℝ ∞ s := TauCeti.contDiff_collaredSmoothTransition le_rfl
  have hs0 {t : ℝ} (ht : t ≤ 1 / 4) : s t = 0 := TauCeti.collaredSmoothTransition_eq_zero_of_le ht
  have hs1 : s 1 = 1 := TauCeti.collaredSmoothTransition_eq_one_of_ge (by norm_num)
  obtain ⟨h, hh⟩ : ∃ h : ℝ → S → diffPlus, ∀ t x,
      h t x = TauCeti.curveConcat (fun t ↦ h₁ t x) (fun t ↦ h₂ (s t) (φ.angle x)) t :=
    ⟨_, fun _ _ ↦ rfl⟩
  -- On `A`, both homotopies rest at their common end, `h₁ 1 x`, beyond `[0, 1]`.
  have hend₁ (x : S) (t : ℝ) (ht : 1 ≤ t) : h₁ t x = h₁ 1 x := congrFun (h₁hi t (by linarith)) x
  have hend₂ {x : S} (hx : x ∈ A) (t : ℝ) (ht : t ≤ 0) : h₂ (s t) (φ.angle x) = h₁ 1 x := by
    rw [hs0 (by linarith), h₂0, hγA x hx]
  have hAo : IsOpen A := φ.isOpenEmbedding.isOpenMap _
    ((isOpen_lt continuous_const continuous_subtypeVal.norm).inter
      (isOpen_lt continuous_subtypeVal.norm continuous_const))
  have hAθ : A ⊆ {x ∈ range φ | φ.coord x ≠ 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_range_self z, by
      rw [CoordinateDisc.coord_apply]; exact norm_pos_iff.1 (ha.trans_lt hz.1)⟩
  have hθ := (φ.contMDiffOn_angle hφ).mono hAθ
  -- Smoothness of the concatenation, for `h` and for its inverse alike.
  have key (j : diffPlus → TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞)
      (hj₁ : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × S) × OnePoint ℂ ↦ j (h₁ p.1.1 p.1.2) p.2) ((univ ×ˢ A) ×ˢ univ))
      (hj₂ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × AddCircle (1 : ℝ)) × OnePoint ℂ ↦ j (h₂ p.1.1 p.1.2) p.2)) :
      ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × S) × OnePoint ℂ ↦ j (h p.1.1 p.1.2) p.2) ((univ ×ˢ A) ×ˢ univ) := by
    have hF₁ : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × S) × OnePoint ℂ ↦ j (h₁ (3 * p.1.1) p.1.2) p.2) ((univ ×ˢ A) ×ˢ univ) :=
      hj₁.comp ((((contDiff_const.mul contDiff_id).contMDiff.comp
        (contMDiff_fst.comp contMDiff_fst)).prodMk (contMDiff_snd.comp contMDiff_fst)).prodMk
          contMDiff_snd).contMDiffOn fun p hp ↦ ⟨⟨trivial, hp.1.2⟩, trivial⟩
    have hF₂ : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × S) × OnePoint ℂ ↦ j (h₂ (s (3 * p.1.1 - 2)) (φ.angle p.1.2)) p.2)
        ((univ ×ˢ A) ×ˢ univ) :=
      hj₂.comp_contMDiffOn (((((hs.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).contMDiffOn).prodMk
          (hθ.comp (contMDiff_snd.comp contMDiff_fst).contMDiffOn
            fun p (hp : p ∈ (univ ×ˢ A) ×ˢ univ) ↦ hp.1.2)).prodMk contMDiffOn_snd)
    have hV₁ : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × S) × OnePoint ℂ ↦ j (h p.1.1 p.1.2) p.2) ((Iio (2 / 3) ×ˢ A) ×ˢ univ) :=
      (hF₁.mono (prod_mono (prod_mono (subset_univ _) subset_rfl) subset_rfl)).congr
        fun p hp ↦ by
          rw [hh, TauCeti.eqOn_curveConcat_left (hend₁ p.1.2) (hend₂ hp.1.2) hp.1.1]
    have hV₂ : ContMDiffOn ((𝓘(ℝ, ℝ).prod IM).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : (ℝ × S) × OnePoint ℂ ↦ j (h p.1.1 p.1.2) p.2) ((Ioi (1 / 3) ×ˢ A) ×ˢ univ) :=
      (hF₂.mono (prod_mono (prod_mono (subset_univ _) subset_rfl) subset_rfl)).congr
        fun p hp ↦ by
          rw [hh, TauCeti.eqOn_curveConcat_right (hend₁ p.1.2) (hend₂ hp.1.2) hp.1.1]
    refine (hV₁.union_of_isOpen hV₂ ((isOpen_Iio.prod hAo).prod isOpen_univ)
      ((isOpen_Ioi.prod hAo).prod isOpen_univ)).mono ?_
    rintro p ⟨⟨-, hx⟩, -⟩
    by_cases ht : p.1.1 < 2 / 3
    · exact Or.inl ⟨⟨ht, hx⟩, trivial⟩
    · exact Or.inr ⟨⟨show 1 / 3 < p.1.1 by linarith [not_lt.1 ht], hx⟩, trivial⟩
  refine ⟨ε, γ 0, h, hε, key (fun k ↦ k) h₁s h₂s, key (fun k ↦ (k⁻¹ : diffPlus)) ?_ ?_,
    fun x hx ↦ ?_, fun x ↦ ?_⟩
  · simpa only [Subgroup.coe_inv] using h₁s'
  · simpa only [Subgroup.coe_inv] using h₂s'
  · rw [hh, TauCeti.curveConcat_of_le (by norm_num), mul_zero, h₁0 x hx]
  · rw [hh, TauCeti.curveConcat_of_lt (by norm_num), show (3 : ℝ) * 1 - 2 = 1 by norm_num, hs1,
      h₂1]

end RotationLoop

end SymplecticGeometry

end
