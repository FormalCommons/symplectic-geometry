/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegPerturbationDeriv

/-!
# Regularity for the perturbation term of the regular locus does not depend on the unfoldings

The perturbation term `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation x w` of a
thickened map `x` is built from a family `w` of unfoldings of the charts at the points `x.b α`.
This file shows that whether `(x.u, x.e)` is a regular point for it does not depend on that
choice:

* `SymplecticGeometry.StableMap.ThickenedMap.eventually_movingPullback_eq`: along a smooth family
  `u` with `u 0 = x.u`, the moving terms of two families of unfoldings agree for `t` near `0`.
* `SymplecticGeometry.StableMap.ThickenedMap.sectionDeriv_regPerturbation_eq`: the derivatives of
  the perturbation terms of two families agree along such a family, and so do their vertical
  linearizations (`SymplecticGeometry.StableMap.linearization_eq_of_sectionDeriv_eq`).
* `SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_regPerturbation_iff`: `(x.u, x.e)` is
  regular for the perturbation term of one family exactly when it is for that of another.

Near `t = 0`, the map `u t` follows the extra marks for both families
(`ThickenedMap.eventually_followsMarks`), and the followed marks are the same points for both:
the followed marks for the first family tend to the extra marks
(`ThickenedMap.exists_continuousAt_followedMarks_eq`), so they lie in the neighbourhoods of the
second family, where each is the only point sent into the divisor. Carried to the fibre, they
tend to the present position of the auxiliary marks, near which the two unfoldings have the same
base point and the same arrow (`SymplecticGeometry.CurveChart.unfolding_eventuallyEq`). So the
moving terms agree near `t = 0`, and the derivative of their antilinear parts at `0`, which is
that of the perturbation term (`ThickenedMap.sectionDeriv_movingPullback_eq`), is the same for
both families (`SymplecticGeometry.StableMap.sectionDeriv_congr_of_eventuallyEq`). This is the
independence of the choice that Pardon's definition of the regular locus leaves implicit.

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
  (w w' : ∀ α : A, α.val.chart.Unfolding (x.b α)) [FiniteDimensional ℝ F] [T2Space M]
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
  -- The neighbourhoods of the extra marks for `w'` form a neighbourhood of the tuple of marks.
  have hN : Set.univ.pi (x.markNbhd w' α) ∈ 𝓝 (ζ 0) := by
    rw [hζ0]
    exact set_pi_mem_nhds Set.finite_univ fun k _ ↦
      (x.isOpen_markNbhd w' α k).mem_nhds (x.point_inr_mem_markNbhd w' α k)
  -- Carried to the fibre, the tuple `ζ 0` is the present position of the auxiliary marks.
  have hcen : (x.φ α).mapPosition (ζ 0) =
      (α.val.chart.fibre (x.b α)).marking.point ∘ Sum.inr := by
    rw [hζ0]
    exact AuxiliaryIso.mapPosition_point_comp_inr _
  have hpos : ContinuousAt (fun t ↦ (x.φ α).mapPosition (ζ t)) 0 :=
    (x.φ α).continuous_mapPosition.continuousAt.comp hζc
  filter_upwards [hζ, eventually_followsMarks (w := w') (α := α) hu h0,
    hζc.preimage_mem_nhds hN, hpos.preimage_mem_nhds (by
      rw [hcen]; exact α.val.chart.unfolding_eventuallyEq (w α) (w' α))]
    with t ⟨h, hζt⟩ h' hN' ⟨hy, hy', hb, hiso⟩ e
  -- The followed marks for `w'` are those for `w`: the only points of the neighbourhoods for `w'`
  -- that `u t` sends into the divisor.
  have hζ' : followedMarks h' = ζ t := funext fun k ↦
    (eq_followedMarks h' (hN' k trivial) (hζt ▸ followedMarks_mem_transversePoints h k)).symm
  rw [x.movingPullback_of_followsMarks w α e h, x.movingPullback_of_followsMarks w' α e h']
  funext z
  ext v
  rw [pullback_movingIso_apply, pullback_movingIso_apply]
  -- Move both positions to `(x.φ α).mapPosition (ζ t)`, where the arrows agree up to the
  -- `eqToHom` of the equality `hb` of base points, which is generalized away.
  have key : ∀ (y : (w α).U) (y' : (w' α).U), y = ⟨_, hy⟩ → y' = ⟨_, hy'⟩ →
      α.val.pullback e ((w α).iso y) (fun _ ↦ u t z) (x.φ α z) =
        α.val.pullback e ((w' α).iso y') (fun _ ↦ u t z) (x.φ α z) := by
    rintro _ _ rfl rfl
    have hgen : ∀ (b' : α.val.chart.B) (hb' : (w α).base ⟨_, hy⟩ = b')
        (f : (α.val.chart.fibre (x.b α)).withAuxiliary _ ((w α).subset_auxiliaryPositions hy) ⟶
          α.val.chart.fibre b'),
        (w α).iso ⟨_, hy⟩ ≫ eqToHom (congrArg α.val.chart.fibre hb') = f →
        α.val.pullback e ((w α).iso ⟨_, hy⟩) (fun _ ↦ u t z) (x.φ α z) =
          α.val.pullback e f (fun _ ↦ u t z) (x.φ α z) := by
      rintro _ rfl _ rfl
      rw [eqToHom_refl, Category.comp_id]
    exact hgen _ hb _ hiso
  have h₁ : (⟨_, mapPosition_followedMarks_mem h⟩ : (w α).U) = ⟨_, hy⟩ :=
    Subtype.ext (congrArg (x.φ α).mapPosition hζt)
  have h₂ : (⟨_, mapPosition_followedMarks_mem h'⟩ : (w' α).U) = ⟨_, hy'⟩ :=
    Subtype.ext (congrArg (x.φ α).mapPosition hζ')
  exact LinearMap.congr_fun (key _ _ h₁ h₂) _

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

/-- **Regularity for the perturbation term of the regular locus does not depend on the
unfoldings**: for two families `w` and `w'` of unfoldings of the charts at the points `x.b α`,
and any flag data `d`, the map and the vectors of a thickened map `x` are a regular point
(`StableMap.IsRegularAt`) of the perturbation term `ThickenedMap.regPerturbation x w` exactly
when they are one of `ThickenedMap.regPerturbation x w'`. -/
theorem isRegularAt_regPerturbation_iff {Flag : Type*} (d : FlagPairData _ Flag x.curve.X) :
    IsRegularAt d (x.regPerturbation w) x.u x.e ↔ IsRegularAt d (x.regPerturbation w') x.u x.e := by
  have key (w w' : ∀ α : A, α.val.chart.Unfolding (x.b α)) :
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
