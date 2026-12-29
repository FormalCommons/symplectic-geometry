/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FootprintMap
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.RegLocus
import SymplecticGeometry.Algebra.BigOperators.Subset
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.ChangeOfUnfolding

/-!
# Regularity along the footprint maps

For finite sets `A ⊆ B` of thickening data, a point of the zero set of the Kuranishi maps of the
data of `B \ A` in the thickened space of `B` is in the regular locus of `B` when its image under
the footprint map `SymplecticGeometry.StableMap.footprintMap` is in the regular locus of `A`,
provided the charts of the data of `B \ A` have unfoldings. This is the form, for the thickened
spaces of stable maps, of the field `TauCeti.ImplicitAtlas.Core.mem_regLocus_of_footprintMap_mem`
of Tau Ceti's implicit atlases.

* `SymplecticGeometry.StableMap.ThickenedMap.restrict_markCorrection`,
  `SymplecticGeometry.StableMap.ThickenedMap.restrict_markDirection` and
  `SymplecticGeometry.StableMap.ThickenedMap.restrict_markTerm`: the pieces of the mark term of the
  restriction of `x` to `A` at a datum of `A` are those of `x`, since they depend only on the map,
  the markings and the presentations, which the restriction keeps.
* `SymplecticGeometry.StableMap.ThickenedMap.restrict_regPerturbation_toFun`: at vectors that
  vanish at the data of `B \ A`, the perturbation term of the regular locus of the restriction is
  that of `x`, for the same unfoldings at the data of `A`. The frozen term and the mark term of a
  datum are linear in its vector, so the terms of the data of `B \ A` vanish there, at every map.
* `SymplecticGeometry.StableMap.mem_regLocus_of_footprintMap_mem`: the statement above. The
  automorphism group of `x` is trivial since that of its restriction is and arrows of thickened
  maps are determined by their restrictions (`ThickenedMap.restrictHom_injective`). For
  regularity, the unfoldings of the restriction are extended by any unfoldings at the data of
  `B \ A`, which changes nothing (`ThickenedMap.isRegularAt_regPerturbation_iff`); the vectors at
  the data of `A` are extended by zero, and a family of maps and vectors that reaches a section for
  the restriction reaches it for `x` (`StableMap.IsRegularAt.of_comp`). Since the perturbation term
  is linear in each vector at every map, no derivative is computed.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.5 and the proof of Theorem 9.2.10.
-/

public noncomputable section

open scoped Manifold ContDiff

open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} [FiniteDimensional ℝ F] [T2Space M] {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A B : Finset (Datum I M g n)}

namespace ThickenedMap

variable (h : A ⊆ B) (x : ThickenedMap Jfam β B) (hx : ∀ α : B, α.val ∉ A → x.e α = 0)

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- The mark corrections of the restriction of `x` to `A` are those of `x`: they depend only on
the map and the markings, which the restriction keeps. -/
@[simp]
theorem restrict_markCorrection (α : A) (k : Fin α.val.r) :
    (x.restrict h hx).markCorrection α k = x.markCorrection ⟨α, h α.property⟩ k :=
  -- The two sides of the definition differ only by fields of the restriction that are those of
  -- `x`.
  LinearMap.ext fun v ↦
    (markCorrection_apply (x.restrict h hx) α k v).trans
      (markCorrection_apply x ⟨α, h α.property⟩ k v).symm

omit [T2Space M] in
/-- The motion of the extra marks of a datum of `A` for the restriction of `x` is that for `x`. -/
@[simp]
theorem restrict_markDirection (α : A) (ys : Fin α.val.r → M) :
    (x.restrict h hx).markDirection α ys = x.markDirection ⟨α, h α.property⟩ ys := by
  funext k
  rw [markDirection_apply, markDirection_apply, restrict_markCorrection]
  -- The marking, the isomorphism to the fibre and the map of the restriction are those of `x` by
  -- definition (`restrict_presentation`, `restrict_u`); they occur in the types of the
  -- derivative and of the vector, so they are matched by unfolding `restrict`.
  rfl

omit [T2Space M] in
/-- The mark terms of a datum of `A` for the restriction of `x` are those for `x`, for the same
unfoldings. -/
theorem restrict_markTerm (w : ∀ α : B, α.val.chart.Unfolding (x.presentation α).b) (α : A)
    (z : Σ i, (x.restrict h hx).curve.X i) (y : M) (ys : Fin α.val.r → M) (e : α.val.E) :
    (x.restrict h hx).markTerm (fun α ↦ w ⟨α, h α.property⟩) α z y ys e =
      x.markTerm w ⟨α, h α.property⟩ z y ys e := by
  refine (markTerm_apply (x.restrict h hx) (fun α ↦ w ⟨α, h α.property⟩) α z y ys e).trans
    (Eq.trans ?_ (markTerm_apply x w ⟨α, h α.property⟩ z y ys e).symm)
  simp only [restrict_markDirection]
  -- The curve, the parameter and the presentations of the restriction are those of `x` by
  -- definition (`restrict_curve`, `restrict_p`, `restrict_presentation`); the curve occurs in the
  -- type of `z`, so they are matched by unfolding `restrict`.
  rfl

/-- **The perturbation term of the regular locus at vectors vanishing off `A`** is that of the
restriction: for a `B`-thickened map `x` whose vectors vanish at the data of `B \ A`, unfoldings
`w` at the points of the data of `B`, and vectors `e` that vanish at the data of `B \ A`, the
value at any map `u` and point `z` of the perturbation term of the restriction of `x` to `A`, for
the unfoldings `w` at the data of `A`, at the vectors `e` at the data of `A`, is that of
`ThickenedMap.regPerturbation x w` at `e`. -/
theorem restrict_regPerturbation_toFun (w : ∀ α : B, α.val.chart.Unfolding (x.presentation α).b)
    (u : (Σ i, (x.restrict h hx).curve.X i) → M) (z : Σ i, (x.restrict h hx).curve.X i)
    {e : (α : B) → α.val.E} (he : ∀ α : B, α.val ∉ A → e α = 0) :
    ((x.restrict h hx).regPerturbation fun α ↦ w ⟨α, h α.property⟩).toFun u z
        (fun α ↦ e ⟨α, h α.property⟩) =
      (x.regPerturbation w).toFun u z e := by
  -- The restriction's family of unfoldings is typed over the presentations of `x`, which are
  -- those of the restriction only by unfolding `restrict`; so the value lemmas are applied as
  -- terms, where that unfolding is allowed, rather than by `rw` or `simp`.
  refine (congrArg (fun T ↦ T fun α ↦ e ⟨α, h α.property⟩)
    (regPerturbation_toFun_apply (x.restrict h hx) (fun α ↦ w ⟨α, h α.property⟩) u z)).trans
    (Eq.trans ?_ (congrArg (fun T ↦ T e) (regPerturbation_toFun_apply x w u z)).symm)
  refine ((add_apply _ _ _).trans (congrArg₂ (· + ·)
    (frozenPerturbation_toFun_apply (x.restrict h hx) u z _)
    (markPerturbation_toFun_apply (x.restrict h hx) (fun α ↦ w ⟨α, h α.property⟩) u z _))).trans
    (Eq.trans ?_ ((add_apply _ _ _).trans (congrArg₂ (· + ·)
      (frozenPerturbation_toFun_apply x u z e) (markPerturbation_toFun_apply x w u z e))).symm)
  refine Finset.sum_add_distrib.symm.trans (Eq.trans ?_ Finset.sum_add_distrib)
  refine Eq.trans (Finset.sum_congr rfl fun α _ ↦ ?_)
    (Finset.sum_coe_sort_of_subset h fun α hα ↦ ?_)
  · -- The frozen terms agree by unfolding `restrict` (`restrict_curve`, `restrict_p`,
    -- `restrict_presentation`), and the mark terms by `restrict_markTerm`.
    exact congrArg₂ (· + ·) rfl (restrict_markTerm h x hx w α z _ _ _)
  · rw [he α hα, map_zero, ZeroMemClass.coe_zero]
    -- `z` is typed over the curve of the restriction, which `rw` does not unfold to that of `x`.
    erw [CurveChart.pullback_zero]
    rw [map_zero, map_zero, map_zero]
    exact add_zero 0

end ThickenedMap

/-- **Regularity pulls back along the footprint maps.** For finite sets `A ⊆ B` of thickening data
such that the charts of the data of `B \ A` have unfoldings (`CurveChart.HasUnfoldings`), a point
of the thickened space of `B` at which the Kuranishi maps of the data of `B \ A` vanish is in the
regular locus of `B` when its image under the footprint map is in the regular locus of `A`. This
is the form of the field `TauCeti.ImplicitAtlas.Core.mem_regLocus_of_footprintMap_mem`. Without the
hypothesis on unfoldings it can fail, since a class with a datum whose chart has no unfolding at
its point is never in the regular locus (`regLocus`). -/
theorem mem_regLocus_of_footprintMap_mem (h : A ⊆ B)
    (hB : ∀ α : B, α.val ∉ A → α.val.chart.HasUnfoldings)
    (c : kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B)
    (hc : footprintMap h c ∈ regLocus Jfam β A) : c.val ∈ regLocus Jfam β B := by
  classical
  obtain ⟨c, hcK⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  have hxe := mk_mem_kuranishiZeroSet_iff.mp hcK
  rw [footprintMap_mk, mk_mem_regLocus_iff] at hc
  obtain ⟨hs, w, hw⟩ := hc
  -- Unfoldings at the data of `B`: those of `w` at the data of `A`, any at the others.
  let w' : ∀ α : B, α.val.chart.Unfolding (x.presentation α).b := fun α ↦
    if hα : α.val ∈ A then w ⟨α, hα⟩ else (hB α hα).unfolding _
  refine (mk_mem_regLocus_iff x hx).2 ⟨?_, w', ?_⟩
  · -- The arrows `x ⟶ x` inject into those of the restriction (`restrictHom_injective`).
    have := (Aut.isoEquiv.trans (Groupoid.isoEquivHom _ _)).subsingleton_congr.1 hs
    exact (Aut.isoEquiv.trans (Groupoid.isoEquivHom x x)).subsingleton_congr.2
      (ThickenedMap.restrictHom_injective (h := h) (hx := hxe) (hy := hxe)).subsingleton
  · -- The extension by zero of the vectors at the data of `A`.
    let L : ((α : A) → α.val.E) →L[ℝ] (α : B) → α.val.E :=
      ContinuousLinearMap.pi fun α ↦ if hα : α.val ∈ A then
        ContinuousLinearMap.proj (φ := fun a : A ↦ a.val.E) ⟨α, hα⟩ else 0
    have hL (e : (α : A) → α.val.E) (α : B) (hα : α.val ∉ A) : L e α = 0 := by
      simp [L, hα]
    have hLA (e : (α : A) → α.val.E) : (fun α : A ↦ L e ⟨α, h α.property⟩) = e := by
      funext α
      simp [L, α.property]
    -- Regularity of the restriction does not depend on its unfoldings.
    have hw' := (ThickenedMap.isRegularAt_regPerturbation_iff (x := x.restrict h hxe) w
      (fun α ↦ w' ⟨α, h α.property⟩) _).1 hw
    have hη : (x.regPerturbation w').comp L =
        (x.restrict h hxe).regPerturbation fun α ↦ w' ⟨α, h α.property⟩ := by
      refine Perturbation.ext (funext fun u ↦ funext fun z ↦ ContinuousLinearMap.ext fun e ↦ ?_)
      exact (DFunLike.congr_fun (Perturbation.toFun_comp (x.regPerturbation w') L u z) e).trans
        ((ContinuousLinearMap.comp_apply _ _ _).trans
          ((ThickenedMap.restrict_regPerturbation_toFun h x hxe w' u z (hL e)).symm.trans
            (congrArg _ (hLA e))))
    have hxL : L (x.restrict h hxe).e = x.e := by
      funext α
      by_cases hα : α.val ∈ A
      · exact congrFun (hLA _) ⟨α, hα⟩
      · rw [hL _ α hα, hxe α hα]
    -- The curve, the map and the parameter of the restriction are those of `x` by definition
    -- (`restrict_curve`, `restrict_u`, `restrict_p`); the curve occurs in the types of the other
    -- arguments, so it is matched by unfolding `restrict`.
    exact hxL ▸ (hη ▸ hw' :).of_comp

end StableMap

end SymplecticGeometry

end
