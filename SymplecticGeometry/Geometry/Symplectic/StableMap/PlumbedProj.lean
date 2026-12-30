/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinatePlumbing
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Class

/-!
# The map from the normalization onto the plumbed curve

Let `ζ : c.BranchCoordinates b₀` be Möbius coordinates at the branches of the nodes of the curve
over `b₀` of a chart `c` of genus `0`, and `p = (σ, τ, x)` a parameter of the plumbed curve
(`CurveChart.BranchCoordinates.plumbingParameters`). The plumbed tree `ζ.plumbedTree p hp` is the
smoothing of the tree of spheres `c.fibreTree b₀` (`StableMap/PlumbedCurve.lean`). This file
defines the map `ζ.plumbedProj p hp` from the normalization of the curve over `b₀` to the glued
curve of the plumbed tree: the arrow `c.fibreTreeIso b₀` to the tree of spheres, followed by the
map `TreeCurve.smoothingIncl` of the normalization of the tree into its smoothing.

On a point `z`, write `φ z = ⟨v, ofHomogeneous w⟩` for the image under an arrow `φ` to a tree of
spheres. Through `φ`:

* `φ z` lies off the necks of radius `1` (`TreeCurve.offNecks`) exactly when `z` lies in the
  plumbed domain `ζ.plumbedDomain σ τ`, by `TreeCurve.mk_ofHomogeneous_mem_offNecks_iff` and
  `CurveChart.BranchCoordinates.mem_plumbedDomain_iff_mem_regluePlumbedDomain`;
* `φ z` is a flag point that survives the smoothing (`TreeCurve.zeroFlagPoints`) exactly when
  `z` is one of the nodes that stay, `ζ.remainingNodes σ τ`, by
  `CurveChart.BranchCoordinates.mem_remainingNodes_iff_isAtStayingNode`.

The map `ζ.plumbedProj p hp` sends the ordered mark `a` of the curve over `b₀` to the ordered mark
`a` of the plumbed curve, and the point `x j` to its auxiliary mark `j`, since the vectors of the
plumbed tree at these marks give the images of these points (`TreeCurve.smoothingIncl_mark`). It
is continuous. On the component `i` it is the arrow, the Möbius transformation
`TreeCurve.smoothingMoebius` at the component of the tree that the arrow sends `i` to, and the
projection to the glued curve; near each point of the plumbed domain that is not a node that
stays, it is an open embedding of a neighbourhood in that component
(`TreeCurve.NeckDiscs.isOpenEmbedding_domRestrict_smoothingIncl_mk`). The arrow is a
diffeomorphism of the normalizations as complex manifolds, so on each component the map is
holomorphic in this sense: a holomorphic map to a component of the tree, followed by a Möbius
transformation and the projection.

## Main definitions

* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj`: the map from the normalization
  of the curve over `b₀` to the glued curve of the plumbed tree.

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.apply_mem_offNecks_iff`: the points off the
  necks are the points of the plumbed domain.
* `SymplecticGeometry.CurveChart.BranchCoordinates.apply_mem_zeroFlagPoints_iff`: the flag points
  that survive the smoothing are the nodes that stay.
* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_point_inl`,
  `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_auxiliary`: the marks.
* `SymplecticGeometry.CurveChart.BranchCoordinates.continuous_plumbedProj`: continuity.
* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_mk`: the Möbius form on a
  component.
* `SymplecticGeometry.CurveChart.BranchCoordinates.exists_isOpenEmbedding_domRestrict_plumbedProj`:
  near a point of the plumbed domain that is not a node that stays, the map on its component is
  an open embedding.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous toHomogeneous toHomogeneous_ne_zero ofHomogeneous_toHomogeneous
  ofHomogeneous_eq_ofHomogeneous_iff)

namespace SymplecticGeometry

namespace CurveChart

namespace BranchCoordinates

/-! ### The sets of the smoothing through an arrow to a tree of spheres -/

section Arrow

variable {g n r : ℕ} {c : CurveChart g n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  {T : StableCurve.TreeCurve (Fin n ⊕ Fin r)} (φ : c.fibre b₀ ⟶ T.toAuxiliaryMarkedCurve)
  (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ)

/-- **The points off the necks are the points of the plumbed domain.** The image of `z` under
`φ` lies off the necks of radius `1` of `T` for the coordinates `Z e * !![1, σ' e; 0, 1]`, where
`Z = ζ.mobiusMatrix φ`, exactly when `z` lies in the plumbed domain `ζ.plumbedDomain σ τ`. Here
`σ' = σ ∘ φ.toIso.branchEquiv.symm` and `τ ∘ φ.toIso.edgeEquiv.symm` are the parameters carried
to `T` by `φ`. -/
theorem apply_mem_offNecks_iff (z : Σ i, (c.fibre b₀).X i) :
    φ.toIso z ∈ T.offNecks
        (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *
          !![1, σ (φ.toIso.branchEquiv.symm e); 0, 1])
        (τ ∘ φ.toIso.edgeEquiv.symm) (fun _ ↦ 1) ↔
      z ∈ ζ.plumbedDomain σ τ := by
  have hz : φ.toIso z = ⟨_, ofHomogeneous (toHomogeneous (φ.toIso z).2)⟩ :=
    Sigma.ext rfl (heq_of_eq (ofHomogeneous_toHomogeneous _).symm)
  rw [hz, ζ.mem_plumbedDomain_iff_mem_regluePlumbedDomain φ σ τ (toHomogeneous_ne_zero _) hz]
  exact StableCurve.TreeCurve.mk_ofHomogeneous_mem_offNecks_iff (toHomogeneous_ne_zero _)

/-- **The flag points that survive the smoothing are the nodes that stay.** The image of `z`
under `φ` is the point of the vector `ζ.reglueVector φ σ x` at a flag point of `T` whose gluing
parameter vanishes exactly when `z` is one of the nodes that stay, `ζ.remainingNodes σ τ`. Here
`τ ∘ φ.toIso.edgeEquiv.symm` are the gluing parameters carried to `T` by `φ`. -/
theorem apply_mem_zeroFlagPoints_iff (x : Fin r → Σ i, (c.fibre b₀).X i)
    (z : Σ i, (c.fibre b₀).X i) :
    φ.toIso z ∈ T.zeroFlagPoints (ζ.reglueVector φ σ x) (τ ∘ φ.toIso.edgeEquiv.symm) ↔
      z ∈ ζ.remainingNodes σ τ := by
  have hw : toHomogeneous (φ.toIso z).2 ≠ 0 := toHomogeneous_ne_zero _
  have hz : φ.toIso z = ⟨_, ofHomogeneous (toHomogeneous (φ.toIso z).2)⟩ :=
    Sigma.ext rfl (heq_of_eq (ofHomogeneous_toHomogeneous _).symm)
  rw [ζ.mem_remainingNodes_iff_isAtStayingNode φ σ τ hw hz,
    StableCurve.TreeCurve.isAtStayingNode_def, StableCurve.TreeCurve.mem_zeroFlagPoints_iff]
  refine exists_congr fun e ↦ ?_
  rw [← ofHomogeneous_eq_ofHomogeneous_iff (ζ.mobiusMatrix_mulVec_ne_zero φ _ _) hw]
  conv_lhs => rw [hz]
  rw [Sigma.mk.inj_iff, heq_iff_eq, Marking.specialPoint_inl, reglueVector_inl,
    ofHomogeneous_toHomogeneous]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂.symm, h₁, h₃.symm⟩, fun ⟨h₂, h₁, h₃⟩ ↦ ⟨h₁, h₂.symm, h₃.symm⟩⟩

end Arrow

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
theorem continuous_plumbedProj : Continuous (ζ.plumbedProj p hp) := by
  have h : ζ.plumbedProj p hp = (c.fibreTree b₀).smoothingIncl _ _ _ ∘
      (c.fibreTreeIso b₀).toIso.toDiffeomorph := by
    funext z
    rw [Function.comp_apply, Iso.coe_toDiffeomorph, plumbedProj_def]
  rw [h]
  exact (StableCurve.TreeCurve.continuous_smoothingIncl _ _ _ _).comp
    (c.fibreTreeIso b₀).toIso.toDiffeomorph.continuous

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

/-- **Near a point of the plumbed domain that is not a node that stays, the map onto the plumbed
curve is an open embedding on its component.** For a parameter `p = (σ, τ, x)` of the plumbed
curve and a point `z` of `ζ.plumbedDomain σ τ` outside `ζ.remainingNodes σ τ`, there is an open
neighbourhood `U` of `z` in its component on which the map onto the plumbed curve is an open
embedding into the glued curve of the plumbed tree. -/
theorem exists_isOpenEmbedding_domRestrict_plumbedProj {z : Σ i, (c.fibre b₀).X i}
    (hz : z ∈ ζ.plumbedDomain p.1 p.2.1) (hz' : z ∉ ζ.remainingNodes p.1 p.2.1) :
    ∃ U : Set ((c.fibre b₀).X z.1), IsOpen U ∧ z.2 ∈ U ∧
      Topology.IsOpenEmbedding (U.domRestrict fun w ↦ ζ.plumbedProj p hp ⟨z.1, w⟩) := by
  have hy := eq_of_det_reglueVector_fibreTree_eq_zero (ζ.mem_plumbingParameters_iff.1 hp).1
    (ζ.mem_plumbingParameters_iff.1 hp).2
  have hN := neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1
    (ζ.mem_plumbingParameters_iff.1 hp).2
  obtain ⟨v, hv⟩ : ∃ v : (c.fibreTree b₀).V, (c.fibreTreeIso b₀).toIso.vertexEquiv z.1 = v :=
    ⟨_, rfl⟩
  -- The points of the component `v` of the tree off the necks.
  set S := (fun y ↦ (⟨v, y⟩ : Σ _ : (c.fibreTree b₀).V, OnePoint ℂ)) ⁻¹'
    ((c.fibreTree b₀).offNecks
      (fun e ↦ (ζ.mobiusMatrix (c.fibreTreeIso b₀) e : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, p.1 ((c.fibreTreeIso b₀).toIso.branchEquiv.symm e); 0, 1])
      (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm) (fun _ ↦ 1) \
    (c.fibreTree b₀).zeroFlagPoints (ζ.reglueVector (c.fibreTreeIso b₀) p.1 p.2.2)
      (p.2.1 ∘ (c.fibreTreeIso b₀).toIso.edgeEquiv.symm))
  -- On the component of `z`, the arrow is a map `ψ` to the component `v` of the tree.
  set ψ : (c.fibre b₀).X z.1 → OnePoint ℂ := fun w ↦ ((c.fibreTreeIso b₀).toIso ⟨z.1, w⟩).2
  have hψφ (w) : (⟨v, ψ w⟩ : Σ _ : (c.fibreTree b₀).V, OnePoint ℂ) =
      (c.fibreTreeIso b₀).toIso ⟨z.1, w⟩ :=
    Sigma.ext ((Iso.fst_apply _ ⟨z.1, w⟩).trans hv).symm HEq.rfl
  have hψ : Topology.IsOpenEmbedding ψ := by
    refine ((Topology.IsOpenEmbedding.sigmaMk (σ := fun _ : (c.fibreTree b₀).V ↦ OnePoint ℂ)
      (i := v)).of_comp_iff ψ).1 ?_
    have : Sigma.mk v ∘ ψ = (c.fibreTreeIso b₀).toIso.toDiffeomorph ∘ Sigma.mk z.1 := by
      funext w
      rw [Function.comp_apply, Function.comp_apply, Iso.coe_toDiffeomorph]
      exact hψφ w
    rw [this]
    exact (c.fibreTreeIso b₀).toIso.toDiffeomorph.toHomeomorph.isOpenEmbedding.comp
      Topology.IsOpenEmbedding.sigmaMk
  have hS : IsOpen S :=
    ((c.fibreTree b₀).isOpen_offNecks_diff_zeroFlagPoints _ _ _ hN.det_ne_zero
      hN.pos).preimage continuous_sigmaMk
  refine ⟨ψ ⁻¹' S, hS.preimage hψ.continuous, ?_, ?_⟩
  · rw [Set.mem_preimage, Set.mem_preimage, hψφ]
    exact ⟨(ζ.apply_mem_offNecks_iff (c.fibreTreeIso b₀) p.1 p.2.1 z).2 hz,
      fun h ↦ hz' ((ζ.apply_mem_zeroFlagPoints_iff (c.fibreTreeIso b₀) p.1 p.2.1 p.2.2 z).1 h)⟩
  · have hfac : (ψ ⁻¹' S).domRestrict (fun w ↦ ζ.plumbedProj p hp ⟨z.1, w⟩) =
        S.domRestrict (fun y ↦ (c.fibreTree b₀).smoothingIncl _ ⟨_, hN⟩ hy ⟨v, y⟩) ∘
          S.restrictPreimage ψ := by
      funext w
      rw [Function.comp_apply, Set.domRestrict_apply, Set.domRestrict_apply,
        Set.restrictPreimage_coe, plumbedProj_def, hψφ]
    rw [hfac]
    exact (hN.isOpenEmbedding_domRestrict_smoothingIncl_mk (ζ.reglueVector_ne_zero _ _ _)
      v).comp (hψ.restrictPreimage _)

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
