/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinatePlumbing
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Cover

/-!
# The map from the normalization onto the plumbed curve

Let `ζ : c.BranchCoordinates b₀` be Möbius coordinates at the branches of the nodes of the curve
over `b₀` of a chart `c` of genus `0`, and `p = (σ, τ, x)` a parameter of the plumbed curve
(`CurveChart.BranchCoordinates.plumbingParameters`). The plumbed tree `ζ.plumbedTree p hp` is the
smoothing of the tree of spheres `c.fibreTree b₀` (`StableMap/PlumbedCurve.lean`). This file
defines the map `ζ.plumbedProj p hp` from the normalization of the curve over `b₀` to the glued
curve of the plumbed tree: the arrow `c.fibreTreeIso b₀` to the tree of spheres, followed by the
map `TreeCurve.smoothingIncl` of the normalization of the tree into its smoothing.

The map `ζ.plumbedProj p hp` sends the ordered mark `a` of the curve over `b₀` to the ordered mark
`a` of the plumbed curve, and the point `x j` to its auxiliary mark `j`, since the vectors of the
plumbed tree at these marks give the images of these points (`TreeCurve.smoothingIncl_mark`). It
is continuous. On the component `i` it is the arrow, the Möbius transformation
`TreeCurve.smoothingMoebius` at the component of the tree that the arrow sends `i` to, and the
projection to the glued curve. The points of the component `i` that lie in the plumbed domain
and are not nodes that stay form an open set, and on it the map is an open embedding, by
`TreeCurve.NeckDiscs.isOpenEmbedding_domRestrict_smoothingIncl_mk` and the readings of these
two sets through the arrow, `CurveChart.BranchCoordinates.apply_mem_offNecks_iff` and
`CurveChart.BranchCoordinates.apply_mem_zeroFlagPoints_iff`
(`StableMap/BranchCoordinatePlumbing.lean`). The arrow is a
diffeomorphism of the normalizations as complex manifolds, so on each component the map is
holomorphic in this sense: a holomorphic map to a component of the tree, followed by a Möbius
transformation and the projection.

Every point of the glued curve of the plumbed tree is the image of a point of the plumbed domain:
the points of the tree off the necks of radius `1` cover the smoothed tree
(`TreeCurve.NeckDiscs.smoothingIncl_image_offNecks`, `Smoothing/Cover.lean`), and the arrow
reads these points as the plumbed domain (`CurveChart.BranchCoordinates.apply_mem_offNecks_iff`).

## Main definitions

* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj`: the map from the normalization
  of the curve over `b₀` to the glued curve of the plumbed tree.

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_point_inl`,
  `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_auxiliary`: the marks.
* `SymplecticGeometry.CurveChart.BranchCoordinates.continuous_plumbedProj`: continuity.
* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_image_plumbedDomain`,
  `SymplecticGeometry.CurveChart.BranchCoordinates.surjective_domRestrict_plumbedProj`: the
  plumbed domain covers the plumbed curve.
* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_mk`: the Möbius form on a
  component.
* `CurveChart.BranchCoordinates.isOpen_preimage_sigmaMk_plumbedDomain_diff_remainingNodes`:
  the points of a component in the plumbed domain that are not nodes that stay form an open set.
* `SymplecticGeometry.CurveChart.BranchCoordinates.isOpenEmbedding_domRestrict_plumbedProj_mk`:
  on these points, the map is an open embedding.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous ofHomogeneous_toHomogeneous)

namespace SymplecticGeometry

namespace CurveChart

namespace BranchCoordinates

/-! ### The map onto the plumbed curve -/

variable {n r : ℕ} {c : CurveChart 0 n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters)

/-- **The map from the normalization onto the plumbed curve.** For a parameter `p = (σ, τ, x)`
of the plumbed curve, the map from the normalization of the curve over `b₀` to the glued curve
of the plumbed tree `ζ.plumbedTree p hp`: the arrow `c.fibreTreeIso b₀` to the tree of spheres
`c.fibreTree b₀`, followed by the map `TreeCurve.smoothingIncl` of its normalization into its
smoothing at `τ`, which is the plumbed tree. -/
def plumbedProj (z : Σ i, (c.fibre b₀).X i) : GluedCurve (ζ.plumbedTree p hp).data :=
  (c.fibreTree b₀).smoothingIncl (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm)
    ⟨_, neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1
      (ζ.mem_plumbingParameters_iff.1 hp).2⟩
    (eq_of_det_reglueVector_fibreTree_eq_zero (ζ.mem_plumbingParameters_iff.1 hp).1
      (ζ.mem_plumbingParameters_iff.1 hp).2)
    ((c.fibreTreeIso b₀).toIso z)

theorem plumbedProj_def (z : Σ i, (c.fibre b₀).X i) :
    ζ.plumbedProj p hp z =
      (c.fibreTree b₀).smoothingIncl (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm)
        ⟨_, neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1
          (ζ.mem_plumbingParameters_iff.1 hp).2⟩
        (eq_of_det_reglueVector_fibreTree_eq_zero (ζ.mem_plumbingParameters_iff.1 hp).1
          (ζ.mem_plumbingParameters_iff.1 hp).2)
        ((c.fibreTreeIso b₀).toIso z) :=
  (rfl)

/-- **The ordered marks go to the ordered marks.** The map onto the plumbed curve sends the
ordered mark `a` of the curve over `b₀` to the class of the ordered mark `a` of the plumbed
tree. -/
theorem plumbedProj_point_inl (a : Fin n) :
    ζ.plumbedProj p hp ((c.fibre b₀).marking.point (.inl a)) =
      Quotient.mk _ ((ζ.plumbedTree p hp).marking.point (.inl a)) := by
  have h : (c.fibreTreeIso b₀).toIso ((c.fibre b₀).marking.point (.inl a)) =
      ⟨((c.fibreTree b₀).marking.specialPoint (.inr (.inl a))).1,
        ofHomogeneous (ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2 (.inr (.inl a)))⟩ := by
    rw [reglueVector_inr_inl, specialVector_inr, ofHomogeneous_toHomogeneous,
      Marking.specialPoint_inr, AuxiliaryIso.coe_toIso, fibreTreeIso_point]
  rw [plumbedProj_def, h]
  exact StableCurve.TreeCurve.smoothingIncl_mark _ _ _ _ _ (ζ.reglueVector_ne_zero _ _ _ _)

/-- **The points `x j` go to the auxiliary marks.** For a parameter `p = (σ, τ, x)` of the
plumbed curve, the map onto the plumbed curve sends the point `x j` to the class of the
auxiliary mark `j` of the plumbed tree. -/
theorem plumbedProj_auxiliary (j : Fin r) :
    ζ.plumbedProj p hp (p.2.2 j) =
      Quotient.mk _ ((ζ.plumbedTree p hp).marking.point (.inr j)) := by
  have h : (c.fibreTreeIso b₀).toIso (p.2.2 j) =
      ⟨((c.fibreTree b₀).marking.specialPoint (.inr (.inr j))).1,
        ofHomogeneous (ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2 (.inr (.inr j)))⟩ := by
    rw [reglueVector_inr_inr, ofHomogeneous_toHomogeneous, Marking.specialPoint_inr]
    exact Sigma.ext (c.fst_fibreTreeIso_apply b₀ ((ζ.mem_plumbingParameters_iff.1 hp).2 j))
      HEq.rfl
  rw [plumbedProj_def, h]
  exact StableCurve.TreeCurve.smoothingIncl_mark _ _ _ _ _ (ζ.reglueVector_ne_zero _ _ _ _)

/-- **The map onto the plumbed curve is continuous**: the arrow `c.fibreTreeIso b₀` is a
diffeomorphism of the normalizations and `TreeCurve.smoothingIncl` is continuous. In particular
it is continuous on the thick domain `ζ.thickDomain σ τ`. -/
theorem continuous_plumbedProj : Continuous (ζ.plumbedProj p hp) :=
  (StableCurve.TreeCurve.continuous_smoothingIncl _ _ _ _).comp (c.fibreTreeIso b₀).toIso.continuous

/-- **The plumbed domain covers the plumbed curve.** For a parameter `p = (σ, τ, x)` of the
plumbed curve, every point of the glued curve of the plumbed tree is the image under
`ζ.plumbedProj p hp` of a point of the plumbed domain `ζ.plumbedDomain σ τ`. -/
theorem plumbedProj_image_plumbedDomain :
    ζ.plumbedProj p hp '' ζ.plumbedDomain p.1 p.2.1 = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hN := neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1
    (ζ.mem_plumbingParameters_iff.1 hp).2
  obtain ⟨⟨q, hq⟩, rfl⟩ := hN.surjective_domRestrict_smoothingIncl (h := ⟨_, hN⟩)
    (hy := eq_of_det_reglueVector_fibreTree_eq_zero (ζ.mem_plumbingParameters_iff.1 hp).1
      (ζ.mem_plumbingParameters_iff.1 hp).2) x
  refine ⟨(c.fibreTreeIso b₀).toIso.symm q, ?_, ?_⟩
  · rw [← ζ.apply_mem_offNecks_iff (c.fibreTreeIso b₀) p.1 p.2.1, Iso.apply_symm_apply]
    exact hq
  · rw [plumbedProj_def, Iso.apply_symm_apply, Set.domRestrict_apply]

/-- **The map from the plumbed domain onto the plumbed curve.** For a parameter `p = (σ, τ, x)`
of the plumbed curve, the restriction of `ζ.plumbedProj p hp` to the plumbed domain
`ζ.plumbedDomain σ τ` is surjective onto the glued curve of the plumbed tree. -/
theorem surjective_domRestrict_plumbedProj :
    Function.Surjective ((ζ.plumbedDomain p.1 p.2.1).domRestrict (ζ.plumbedProj p hp)) := by
  rw [← Set.range_eq_univ, Set.range_domRestrict]
  exact ζ.plumbedProj_image_plumbedDomain p hp

/-- **The Möbius form of the map onto the plumbed curve on a component.** On the component `i`
of the normalization of the curve over `b₀`, the map onto the plumbed curve is the arrow
`c.fibreTreeIso b₀` to the component `u` of the tree that it sends `i` to, followed by the Möbius
transformation `TreeCurve.smoothingMoebius` of `u` onto the component of the plumbed tree that
contains it, and the projection to the glued curve. -/
theorem plumbedProj_mk (i : (c.fibre b₀).ι) (w : (c.fibre b₀).X i) :
    ζ.plumbedProj p hp ⟨i, w⟩ =
      Quotient.mk _ ⟨((c.fibreTree b₀).smoothingComponentEquiv
          (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm)
          ⟨_, neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1
            (ζ.mem_plumbingParameters_iff.1 hp).2⟩
          (eq_of_det_reglueVector_fibreTree_eq_zero (ζ.mem_plumbingParameters_iff.1 hp).1
            (ζ.mem_plumbingParameters_iff.1 hp).2)).symm
          ((c.fibreTree b₀).data.contractClass _ ((c.fibreTreeIso b₀).toIso.vertexEquiv i)),
        (c.fibreTree b₀).smoothingMoebius
            (fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ) *
              !![1, p.1 ((c.fibreTreeIso b₀).toIso.branchEquiv.symm e); 0, 1])
            (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm)
            ((c.fibreTreeIso b₀).toIso.vertexEquiv i) •
          ((c.fibreTreeIso b₀).toIso ⟨i, w⟩).2⟩ := by
  rw [plumbedProj_def, StableCurve.TreeCurve.smoothingIncl_def, Iso.fst_apply]
  -- The component of `⟨i, w⟩` is `i` by the projection of a pair.
  rfl

/-- On the component `i`, the points in the plumbed domain that are not nodes that stay are the
preimage, under the arrow on that component, of the points of the tree off the necks of radius
`1` that are not surviving flag points. -/
private theorem preimage_sigmaMk_plumbedDomain_diff_remainingNodes_eq (i : (c.fibre b₀).ι) :
    Sigma.mk i ⁻¹' (ζ.plumbedDomain p.1 p.2.1 \ ζ.remainingNodes p.1 p.2.1) =
      (c.fibreTreeIso b₀).toIso.componentDiffeomorph i ⁻¹'
        ((fun y ↦ (⟨(c.fibreTreeIso b₀).toIso.vertexEquiv i, y⟩ :
            Σ _ : (c.fibreTree b₀).V, OnePoint ℂ)) ⁻¹'
          ((c.fibreTree b₀).offNecks
            (fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ) *
              !![1, p.1 ((c.fibreTreeIso b₀).toIso.branchEquiv.symm e); 0, 1])
            (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm) (fun _ ↦ 1) \
          (c.fibreTree b₀).zeroFlagPoints (ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2)
            (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm))) := by
  ext w
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
    (c.fibreTreeIso b₀).toIso.mk_componentDiffeomorph_apply i, Set.mem_sdiff, Set.mem_sdiff,
    ζ.apply_mem_offNecks_iff (c.fibreTreeIso b₀) p.1 p.2.1,
    ζ.apply_mem_zeroFlagPoints_iff (c.fibreTreeIso b₀) p.1 p.2.1 p.2.2]

include hp in
/-- **The points of a component in the plumbed domain that are not nodes that stay form an open
set.** For a parameter `p = (σ, τ, x)` of the plumbed curve and a component `i` of the
normalization of the curve over `b₀`, the points of `i` that lie in `ζ.plumbedDomain σ τ` and not
in `ζ.remainingNodes σ τ` form an open set of `i`. -/
theorem isOpen_preimage_sigmaMk_plumbedDomain_diff_remainingNodes (i : (c.fibre b₀).ι) :
    IsOpen (Sigma.mk i ⁻¹' (ζ.plumbedDomain p.1 p.2.1 \ ζ.remainingNodes p.1 p.2.1)) := by
  have hN := neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1
    (ζ.mem_plumbingParameters_iff.1 hp).2
  rw [ζ.preimage_sigmaMk_plumbedDomain_diff_remainingNodes_eq p i]
  exact (((c.fibreTree b₀).isOpen_offNecks_diff_zeroFlagPoints _ _ _ hN.det_ne_zero
    hN.pos).preimage continuous_sigmaMk).preimage
      ((c.fibreTreeIso b₀).toIso.componentDiffeomorph i).continuous

/-- **The map onto the plumbed curve is an open embedding on a component, off the nodes that
stay.** For a parameter `p = (σ, τ, x)` of the plumbed curve and a component `i` of the
normalization of the curve over `b₀`, the map onto the plumbed curve, restricted to the points of
`i` that lie in `ζ.plumbedDomain σ τ` and not in `ζ.remainingNodes σ τ`, is an open embedding
into the glued curve of the plumbed tree. These points form an open set of `i`
(`isOpen_preimage_sigmaMk_plumbedDomain_diff_remainingNodes`). -/
theorem isOpenEmbedding_domRestrict_plumbedProj_mk (i : (c.fibre b₀).ι) :
    Topology.IsOpenEmbedding ((Sigma.mk i ⁻¹'
      (ζ.plumbedDomain p.1 p.2.1 \ ζ.remainingNodes p.1 p.2.1)).domRestrict
        fun w ↦ ζ.plumbedProj p hp ⟨i, w⟩) := by
  have hy := eq_of_det_reglueVector_fibreTree_eq_zero (ζ.mem_plumbingParameters_iff.1 hp).1
    (ζ.mem_plumbingParameters_iff.1 hp).2
  have hN := neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1
    (ζ.mem_plumbingParameters_iff.1 hp).2
  -- On the component `i`, the arrow is a diffeomorphism `ψ` onto the component `v` of the tree.
  set v := (c.fibreTreeIso b₀).toIso.vertexEquiv i
  set ψ := (c.fibreTreeIso b₀).toIso.componentDiffeomorph i
  have hψφ := (c.fibreTreeIso b₀).toIso.mk_componentDiffeomorph_apply i
  -- The points of the component `v` of the tree off the necks and not at a surviving flag point.
  set S := (fun y ↦ (⟨v, y⟩ : Σ _ : (c.fibreTree b₀).V, OnePoint ℂ)) ⁻¹'
    ((c.fibreTree b₀).offNecks
      (fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, p.1 ((c.fibreTreeIso b₀).toIso.branchEquiv.symm e); 0, 1])
      (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm) (fun _ ↦ 1) \
    (c.fibreTree b₀).zeroFlagPoints (ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2)
      (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm))
  have hfac : (ψ ⁻¹' S).domRestrict (fun w ↦ ζ.plumbedProj p hp ⟨i, w⟩) =
      S.domRestrict (fun y ↦ (c.fibreTree b₀).smoothingIncl _ ⟨_, hN⟩ hy ⟨v, y⟩) ∘
        S.restrictPreimage ψ := by
    funext w
    rw [Function.comp_apply, Set.domRestrict_apply, Set.domRestrict_apply,
      Set.restrictPreimage_coe, plumbedProj_def, hψφ]
  rw [ζ.preimage_sigmaMk_plumbedDomain_diff_remainingNodes_eq p i, hfac]
  exact (hN.isOpenEmbedding_domRestrict_smoothingIncl_mk (ζ.reglueVector_ne_zero _ _ _)
    v).comp (ψ.toHomeomorph.isOpenEmbedding.restrictPreimage _)

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
