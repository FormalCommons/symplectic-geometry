/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Thick

/-!
# The homeomorphism from the plumbed curve to the fibre given by a regluing

Let `c` be a chart of genus `0`, `ζ : c.BranchCoordinates b₀` Möbius coordinates at the branches
of the nodes of the curve over `b₀`, and `R : c.Regluing ζ` a regluing. For a parameter
`p = (σ, τ, x)` of `R.U` that is also a parameter of the plumbed curve, the map `R.glue p` of the
plumbed domain onto the fibre over `R.base p` and the map `ζ.plumbedProj p hp` of the plumbed
domain onto the glued curve of the plumbed tree identify the same pairs of points: the pairs
related by `ζ.PlumbingRel σ τ` (the field `glue_eq_glue_iff` of `CurveChart.Regluing`, and
`CurveChart.BranchCoordinates.plumbedProj_eq_plumbedProj_iff`). Both maps are onto. So `R.glue p`
induces a bijection from the glued curve of the plumbed tree to the glued curve of the curve over
`R.base p`.

This bijection is a homeomorphism. Read through `ζ.plumbedProj p hp` on the thick domain, it is
`R.glue p`, which is continuous there (the field `continuousOn_glue`). The thick domain is
compact and covers the plumbed curve
(`CurveChart.BranchCoordinates.plumbedProj_image_thickDomain`), so the restriction of
`ζ.plumbedProj p hp` to it is a quotient map onto the Hausdorff glued curve, and the bijection is
continuous. As the glued curve of the plumbed tree is compact, being the image of the thick
domain, and the fibre is Hausdorff, the bijection is closed, hence a homeomorphism.
No derivative in `(σ, τ)` is used: a regluing gives `glue` only continuously in them.

## Main definitions

* `SymplecticGeometry.CurveChart.Regluing.plumbedHomeomorph`: the homeomorphism from the glued
  curve of the plumbed tree to the glued curve of the curve over `R.base p`.

## Main results

* `SymplecticGeometry.CurveChart.Regluing.fibreHomeomorph_plumbedHomeomorph_plumbedProj`: read
  through `ζ.plumbedProj p hp` and `c.fibreHomeomorph`, the homeomorphism is `R.glue p`.
* `SymplecticGeometry.CurveChart.Regluing.plumbedHomeomorph_mk_point`: it carries each mark of
  the plumbed curve to the mark with the same label.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open TauCeti.NodalGluing

namespace SymplecticGeometry

namespace CurveChart

namespace Regluing

variable {n r : ℕ} {c : CurveChart 0 n r} {b₀ : c.B} {ζ : c.BranchCoordinates b₀}
  (R : c.Regluing ζ) {p : ReglueParam c b₀} (hU : p ∈ R.U) (hp : p ∈ ζ.plumbingParameters)

/-- A point of the thick domain chosen over a point of the glued curve of the plumbed tree. -/
private def thickLift (y : GluedCurve (ζ.plumbedTree p hp).data) :
    ζ.thickDomain p.1 p.2.1 :=
  (ζ.surjective_domRestrict_plumbedProj_thickDomain p hp y).choose

private theorem plumbedProj_thickLift (y : GluedCurve (ζ.plumbedTree p hp).data) :
    ζ.plumbedProj p hp (thickLift hp y) = y :=
  (ζ.surjective_domRestrict_plumbedProj_thickDomain p hp y).choose_spec

private theorem thickLift_mem_plumbedDomain (y : GluedCurve (ζ.plumbedTree p hp).data) :
    (thickLift hp y : Σ i, (c.fibre b₀).X i) ∈ ζ.plumbedDomain p.1 p.2.1 :=
  ζ.thickDomain_subset_plumbedDomain
    (ζ.mem_parameters_iff.1 (ζ.plumbingParameters_subset_parameters hp)).2.1
    (thickLift hp y).property

/-- Two points of the plumbed domain with the same image under `ζ.plumbedProj p hp` have the same
image under `R.glue p`. -/
private theorem glue_eq_glue_of_plumbedProj_eq (hU : p ∈ R.U) {z z' : Σ i, (c.fibre b₀).X i}
    (hz : z ∈ ζ.plumbedDomain p.1 p.2.1) (hz' : z' ∈ ζ.plumbedDomain p.1 p.2.1)
    (h : ζ.plumbedProj p hp z = ζ.plumbedProj p hp z') : R.glue p z = R.glue p z' := by
  by_cases hne : z = z'
  · rw [hne]
  · exact (R.glue_eq_glue_iff p hU z hz z' hz' hne).2
      ((ζ.plumbedProj_eq_plumbedProj_iff p hp hz hz' hne).1 h)

/-- The map of the glued curve of the plumbed tree to the fibre over `R.base p` that `R.glue p`
induces. -/
private def toFibre (y : GluedCurve (ζ.plumbedTree p hp).data) : c.family.fibre (R.base p) :=
  ⟨R.glue p (thickLift hp y),
    c.family.mem_fibre_iff.2 (R.proj_glue p hU _ (thickLift_mem_plumbedDomain hp y))⟩

private theorem coe_toFibre_plumbedProj {z : Σ i, (c.fibre b₀).X i}
    (hz : z ∈ ζ.plumbedDomain p.1 p.2.1) :
    (toFibre R hU hp (ζ.plumbedProj p hp z) : c.X) = R.glue p z :=
  glue_eq_glue_of_plumbedProj_eq R hp hU (thickLift_mem_plumbedDomain hp _) hz
    (plumbedProj_thickLift hp _)

private theorem bijective_toFibre : Function.Bijective (toFibre R hU hp) := by
  refine ⟨fun y y' h ↦ ?_, fun w ↦ ?_⟩
  · rw [← plumbedProj_thickLift hp y, ← plumbedProj_thickLift hp y']
    have hy := thickLift_mem_plumbedDomain hp y
    have hy' := thickLift_mem_plumbedDomain hp y'
    by_cases hne : (thickLift hp y : Σ i, (c.fibre b₀).X i) = thickLift hp y'
    · rw [hne]
    · refine (ζ.plumbedProj_eq_plumbedProj_iff p hp hy hy' hne).2
        ((R.glue_eq_glue_iff p hU _ hy _ hy' hne).1 ?_)
      rw [← coe_toFibre_plumbedProj R hU hp hy, ← coe_toFibre_plumbedProj R hU hp hy',
        plumbedProj_thickLift, plumbedProj_thickLift, h]
  · obtain ⟨z, hz, hzw⟩ :=
      R.exists_glue_eq p hU w (c.family.mem_fibre_iff.1 w.property)
    exact ⟨ζ.plumbedProj p hp z, Subtype.ext ((coe_toFibre_plumbedProj R hU hp hz).trans hzw)⟩

private theorem continuous_toFibre : Continuous (toFibre R hU hp) := by
  have : CompactSpace (ζ.thickDomain p.1 p.2.1) :=
    isCompact_iff_compactSpace.1 (ζ.isCompact_thickDomain _ _)
  have hq := Topology.IsQuotientMap.of_surjective_continuous
    (ζ.surjective_domRestrict_plumbedProj_thickDomain p hp)
    ((ζ.continuous_plumbedProj p hp).comp continuous_subtypeVal)
  refine hq.continuous_iff.2 (Continuous.subtype_mk ?_ _)
  have hglue : Continuous fun z : ζ.thickDomain p.1 p.2.1 ↦ R.glue p z :=
    R.continuousOn_glue.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
      fun z ↦ ⟨hU, z.property⟩
  refine hglue.congr fun z ↦ ?_
  exact (coe_toFibre_plumbedProj R hU hp
    (ζ.thickDomain_subset_plumbedDomain
      (ζ.mem_parameters_iff.1 (ζ.plumbingParameters_subset_parameters hp)).2.1 z.property)).symm

/-- **The homeomorphism from the plumbed curve to the fibre given by a regluing.** For a
parameter `p` of the open set of the regluing `R` that is also a parameter of the plumbed curve,
the homeomorphism from the glued curve of the plumbed tree `ζ.plumbedTree p hp` to the glued
curve of the curve over `R.base p` that sends the image under `ζ.plumbedProj p hp` of a point `z`
of the plumbed domain to the point that `c.fibreHomeomorph (R.base p)` sends to `R.glue p z`
(`CurveChart.Regluing.fibreHomeomorph_plumbedHomeomorph_plumbedProj`). -/
def plumbedHomeomorph :
    GluedCurve (ζ.plumbedTree p hp).data ≃ₜ GluedCurve (c.fibre (R.base p)).data :=
  have : CompactSpace (GluedCurve (ζ.plumbedTree p hp).data) :=
    ⟨by
      rw [← ζ.plumbedProj_image_thickDomain p hp]
      exact (ζ.isCompact_thickDomain _ _).image (ζ.continuous_plumbedProj p hp)⟩
  ((Equiv.ofBijective _ (bijective_toFibre R hU hp)).toHomeomorphOfContinuousClosed
    (continuous_toFibre R hU hp) (continuous_toFibre R hU hp).isClosedMap).trans
    (c.fibreHomeomorph (R.base p)).symm

/-- **The homeomorphism given by a regluing is the regluing.** For a point `z` of the plumbed
domain, `c.fibreHomeomorph (R.base p)` sends the image under `R.plumbedHomeomorph hU hp` of
`ζ.plumbedProj p hp z` to `R.glue p z`. -/
theorem fibreHomeomorph_plumbedHomeomorph_plumbedProj {z : Σ i, (c.fibre b₀).X i}
    (hz : z ∈ ζ.plumbedDomain p.1 p.2.1) :
    (c.fibreHomeomorph (R.base p) (R.plumbedHomeomorph hU hp (ζ.plumbedProj p hp z)) : c.X) =
      R.glue p z := by
  rw [plumbedHomeomorph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    Equiv.toHomeomorphOfContinuousClosed_apply, Equiv.ofBijective_apply]
  exact coe_toFibre_plumbedProj R hU hp hz

/-- **The homeomorphism given by a regluing keeps the marks.** It sends the class of the mark `k`
of the plumbed tree to the class of the mark `k` of the curve over `R.base p`. -/
theorem plumbedHomeomorph_mk_point (k : Fin n ⊕ Fin r) :
    R.plumbedHomeomorph hU hp (Quotient.mk _ ((ζ.plumbedTree p hp).marking.point k)) =
      Quotient.mk _ ((c.fibre (R.base p)).marking.point k) := by
  obtain ⟨hσ, hτ, -, hx⟩ := ζ.mem_parameters_iff.1 (ζ.plumbingParameters_subset_parameters hp)
  refine (c.fibreHomeomorph (R.base p)).injective (Subtype.ext ?_)
  rw [← c.incl_markSection]
  rcases k with a | j
  · rw [← ζ.plumbedProj_point_inl p hp a, R.fibreHomeomorph_plumbedHomeomorph_plumbedProj hU hp
      (ζ.mem_plumbedDomain_of_forall_notMem_disc hσ hτ (ζ.point_notMem_disc _)),
      R.glue_point_inl p hU]
  · rw [← ζ.plumbedProj_auxiliary p hp j, R.fibreHomeomorph_plumbedHomeomorph_plumbedProj hU hp
      (ζ.mem_plumbedDomain_of_forall_notMem_disc hσ hτ (hx j)), R.glue_inr p hU]

end Regluing

end CurveChart

end SymplecticGeometry

end
