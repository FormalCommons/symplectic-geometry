/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.RegPerturbationDeriv

/-!
# Regularity for the perturbation term of the regular locus does not depend on the unfoldings
The perturbation term `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w` of a thickened
map `x` is built from a family `w` of unfoldings of the charts at the points `(x.presentation α).b`.
This file shows that whether `(x.u, x.e)` is a regular point for it does not depend on that choice:

* `SymplecticGeometry.StableMap.ThickenedMap.eventually_movingPullback_eq`: along a smooth family
  `u` with `u 0 = x.u`, the moving terms of two families of unfoldings agree for `t` near `0`.
* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_regPerturbation_eq`: the derivatives of
  the perturbation terms of two families agree along such a family, and so do their vertical
  linearizations (`SymplecticGeometry.StableMap.linearization_eq_of_sectionDeriv_eq`).
* `SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_regPerturbation_iff`: `(x.u, x.e)` is
  regular for the perturbation term of one family exactly when it is for that of another.

Near `t = 0`, the map `u t` follows the extra marks for both families
(`ThickenedMap.eventually_followsMarks`), and its followed marks for the first family tend to
the extra marks (`ThickenedMap.exists_continuousAt_followedMarks_eq`). So the moving terms,
which are moving pullbacks along the unfoldings, agree near `t = 0`, by the change of unfolding
for the moving pullback (`SymplecticGeometry.CurveChart.Unfolding.eventually_movingPullback_eq`).
The derivative of their antilinear parts at `0`, which is that of the perturbation term
(`ThickenedMap.sectionDeriv_movingPullback_eq`), is then the same for both families
(`SymplecticGeometry.StableMap.sectionDeriv_congr_of_eventuallyEq`). This is the independence
of the choice that Pardon's definition of the regular locus leaves implicit.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1 and Definition 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

open CategoryTheory

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x : ThickenedMap Jfam β A}
  (w w' : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b) [FiniteDimensional ℝ F] [T2Space M]
  {u : ℝ → (Σ i, x.curve.X i) → M}

/-- **The moving terms of two families of unfoldings agree near the map of a thickened map.**
Along a smooth family `u` of maps from the normalization (`StableMap.IsSmoothFamily`) with
`u 0 = x.u`, for `t` near `0`, the moving terms (`ThickenedMap.movingPullback`) of every datum
and every vector at `u t` are the same for the families of unfoldings `w` and `w'`. -/
theorem eventually_movingPullback_eq (hu : IsSmoothFamily I u) (h0 : u 0 = x.u) :
    ∀ᶠ t in 𝓝 0, ∀ (α : A) (e : α.val.E),
      x.movingPullback w α e (u t) = x.movingPullback w' α e (u t) := by
  refine Filter.eventually_all.2 fun α ↦ ?_
  obtain ⟨ζ, hζ0, hζc, hζ⟩ := exists_continuousAt_followedMarks_eq (w := w) (α := α) hu h0
  filter_upwards [(w α).eventually_movingPullback_eq (I := I) (M := M) (w' α) hζ0 hζc hζ
    (eventually_followsMarks (w := w') (α := α) hu h0)] with t ht e
  exact ht _ _

/-- **The perturbation terms of two families of unfoldings have the same derivative** along a
smooth family through the map of a thickened map: for a smooth family `u` of maps from the
normalization (`StableMap.IsSmoothFamily`) with `u 0 = x.u` and a smooth family `e` of
parameters, at every point `z`, the derivatives at `t = 0` of the perturbation terms of the
regular locus (`ThickenedMap.regPerturbation`) for `w` and for `w'` at `u t`, `z` and `e t` are
equal. Both are derivatives of the moving terms (`ThickenedMap.sectionDeriv_movingPullback_eq`),
which agree near `t = 0` (`ThickenedMap.eventually_movingPullback_eq`). -/
theorem sectionDeriv_regPerturbation_eq (hu : IsSmoothFamily I u) (h0 : u 0 = x.u)
    {e : ℝ → (α : A) → α.val.E} (he : ContDiff ℝ ∞ e) (z : Σ i, x.curve.X i) :
    sectionDeriv u (fun t z ↦ (x.regPerturbation w).toFun (u t) z (e t)) z =
      sectionDeriv u (fun t z ↦ (x.regPerturbation w').toFun (u t) z (e t)) z := by
  rw [← sectionDeriv_movingPullback_eq (w := w) hu h0 he,
    ← sectionDeriv_movingPullback_eq (w := w') hu h0 he]
  refine sectionDeriv_congr_of_eventuallyEq ?_
  filter_upwards [x.eventually_movingPullback_eq w w' hu h0] with t ht
  simp only [ht]

/-- **Regularity for the perturbation term of the regular locus does not depend on the unfoldings**:
for two families `w` and `w'` of unfoldings of the charts at the points `(x.presentation α).b`, and
any flag data `d`, the map and the vectors of a thickened map `x` are a regular point
(`StableMap.IsRegularAt`) of the perturbation term `ThickenedMap.regPerturbation x w` exactly when
they are one of `ThickenedMap.regPerturbation x w'`. -/
theorem isRegularAt_regPerturbation_iff {Flag : Type*} (d : FlagPairData _ Flag x.curve.X) :
    IsRegularAt d (x.regPerturbation w) x.u x.e ↔ IsRegularAt d (x.regPerturbation w') x.u x.e := by
  have key (w w' : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b) :
      IsRegularAt d (x.regPerturbation w) x.u x.e →
        IsRegularAt d (x.regPerturbation w') x.u x.e := by
    intro h
    obtain ⟨hs, -, hsurj⟩ := isRegularAt_iff.1 h
    refine isRegularAt_iff.2 ⟨hs, x.delbar_add_regPerturbation_eq_zero w', fun s hs₁ hs₂ ↦ ?_⟩
    obtain ⟨u, e, hu0, he0, hu, he, hnode, hlin⟩ := hsurj s hs₁ hs₂
    exact ⟨u, e, hu0, he0, hu, he, hnode, fun z ↦
      (linearization_eq_of_sectionDeriv_eq hu he
        (x.sectionDeriv_regPerturbation_eq w w' hu hu0 he z)).symm.trans (hlin z)⟩
  exact ⟨key w w', key w' w⟩

end ThickenedMap

end StableMap

end SymplecticGeometry

end
