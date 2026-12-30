/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinateTree
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Class
import SymplecticGeometry.Analysis.Matrix.FinTwoDisc

/-!
# The sets of a chart's plumbing in the homogeneous coordinates of a tree of spheres

Let `c : CurveChart g n r` be a chart, `ζ : c.BranchCoordinates b₀` Möbius coordinates at the
branches of the nodes of the curve over `b₀`, and `φ` an arrow from that curve to the curve of a
tree of spheres `T`, such as `c.fibreTreeIso b₀`. Through `φ`, the point with coordinate `u` at a
branch `e` is the point `ofHomogeneous (Z e' *ᵥ ![u, 1])` of the component of the branch
`e' = φ.toIso.branchEquiv e` of `T`, where `Z = ζ.mobiusMatrix φ`
(`CurveChart.BranchCoordinates.apply_pt`).

This file reads the four sets of `StableMap/GluingChart.lean` that the plumbed curve is built
from in the homogeneous coordinates of `Smooth/Reglue/`. The parameters `σ` and `τ` of the chart
are indexed by the branches and nodes of the curve over `b₀`; on the side of `T` they are carried
over by `φ`, as `σ ∘ φ.toIso.branchEquiv.symm` and `τ ∘ φ.toIso.edgeEquiv.symm`. For a point `z`
of the normalization whose image under `φ` is the point `⟨v, ofHomogeneous w⟩` with `w ≠ 0`:

* `z` lies in the plumbed domain `ζ.plumbedDomain σ τ` exactly when `w` lies in
  `T.regluePlumbedDomain Z _ _ v`, and in the thick domain exactly when `w` lies in
  `T.reglueThickDomain Z _ _ v`;
* `z` is one of the nodes that stay exactly when `T.IsAtStayingNode Z _ _ v w`;
* `ζ.PlumbingRel σ τ` relates `z` to a second such point `z'` exactly when
  `T.RegluePlumbingRel Z _ _ e w w'` holds at a branch `e` of `T` from the component of `z` to
  that of `z'`.

Through `φ`, two sets of the smoothing of `T` (`Smooth/Plumbing/Smoothing/Incl.lean`) are then
sets of the chart: the image of `z` lies off the necks of radius `1` (`TreeCurve.offNecks`)
exactly when `z` lies in the plumbed domain, and it is a flag point that survives the smoothing
(`TreeCurve.zeroFlagPoints`), for the vectors `ζ.reglueVector φ σ x` of
`StableMap/PlumbedCurve.lean`, exactly when `z` is one of the nodes that stay.

The arrow `φ` matches the two branches of a node of the curve over `b₀` with the two branches of
a node of `T` (`TauCeti.NodalGluing.Iso.branchEquiv_swap`), which is what the plumbing relation
needs.

`GenusZeroChart/ReglueDomain.lean` and `GenusZeroChart/MobiusPlumbing.lean` derive the
genus-zero readings from these statements, as the case of the chart `genusZeroChart r` and the
identity arrow `𝟙 _` to the curve of `genusZeroTree b₀`.

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.mem_plumbedDomain_iff_mem_regluePlumbedDomain`:
  the plumbed domain in tree coordinates.
* `SymplecticGeometry.CurveChart.BranchCoordinates.mem_thickDomain_iff_mem_reglueThickDomain`:
  the thick domain in tree coordinates.
* `SymplecticGeometry.CurveChart.BranchCoordinates.mem_remainingNodes_iff_isAtStayingNode`: the
  nodes that stay in tree coordinates.
* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbingRel_iff_regluePlumbingRel`: the
  plumbing relation in tree coordinates.
* `SymplecticGeometry.CurveChart.BranchCoordinates.apply_mem_offNecks_iff`: the points off the
  necks are the points of the plumbed domain.
* `SymplecticGeometry.CurveChart.BranchCoordinates.apply_mem_zeroFlagPoints_iff`: the flag points
  that survive the smoothing are the nodes that stay.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous toHomogeneous toHomogeneous_ne_zero ofHomogeneous_toHomogeneous
  ofHomogeneous_eq_ofHomogeneous_iff)

namespace SymplecticGeometry

namespace CurveChart

namespace BranchCoordinates

variable {g n r : ℕ} {c : CurveChart g n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  {T : StableCurve.TreeCurve (Fin n ⊕ Fin r)} (φ : c.fibre b₀ ⟶ T.toAuxiliaryMarkedCurve)

/-- The arrow `φ` carries the point with coordinate `u` at the branch `e` to the point `y` of the
component `v` exactly when `v` is the component of the branch `e' = φ.toIso.branchEquiv e` of the
tree and `y = ofHomogeneous (Z e' *ᵥ ![u, 1])`, where `Z = ζ.mobiusMatrix φ`. -/
theorem apply_pt_eq_mk_iff (e : (c.fibre b₀).Flag × Bool) (u : ℂ) (v : T.V) (y : OnePoint ℂ) :
    φ.toIso (ζ.pt e u) = (⟨v, y⟩ : Σ _ : T.V, OnePoint ℂ) ↔
      (flagPoint T.data (φ.toIso.branchEquiv e)).1 = v ∧
        ofHomogeneous ((ζ.mobiusMatrix φ (φ.toIso.branchEquiv e) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ![u, 1]) = y := by
  rw [apply_pt]
  exact Sigma.mk.inj_iff.trans (and_congr_right fun _ ↦ heq_iff_eq)

/-- **Images of the branch coordinates in tree coordinates.** If `φ` carries `z` to the point
`⟨v, ofHomogeneous w⟩` with `w ≠ 0`, then `z` lies in the image of a set `s` under the coordinate
`ζ.pt e` exactly when `v` is the component of the branch `e' = φ.toIso.branchEquiv e` and `w` is
dependent on `Z e' *ᵥ ![u, 1]` for some `u ∈ s`, where `Z = ζ.mobiusMatrix φ`. -/
theorem mem_image_pt_iff (e : (c.fibre b₀).Flag × Bool) (s : Set ℂ)
    {z : Σ i, (c.fibre b₀).X i} {v : T.V} {w : Fin 2 → ℂ} (hw : w ≠ 0)
    (hz : φ.toIso z = (⟨v, ofHomogeneous w⟩ : Σ _ : T.V, OnePoint ℂ)) :
    z ∈ ζ.pt e '' s ↔ (flagPoint T.data (φ.toIso.branchEquiv e)).1 = v ∧
      ∃ u ∈ s, (of ![(ζ.mobiusMatrix φ (φ.toIso.branchEquiv e) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        ![u, 1], w]).det = 0 := by
  have key (u : ℂ) : ζ.pt e u = z ↔ (flagPoint T.data (φ.toIso.branchEquiv e)).1 = v ∧
      (of ![(ζ.mobiusMatrix φ (φ.toIso.branchEquiv e) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1],
        w]).det = 0 := by
    rw [← (EquivLike.injective φ.toIso).eq_iff, hz, apply_pt_eq_mk_iff,
      ofHomogeneous_eq_ofHomogeneous_iff (ζ.mobiusMatrix_mulVec_ne_zero φ _ u) hw]
  refine (Set.mem_image _ _ _).trans <|
    (exists_congr fun u ↦ and_congr_right fun _ ↦ key u).trans ?_
  exact ⟨fun ⟨u, hu, hv, h⟩ ↦ ⟨hv, u, hu, h⟩, fun ⟨hv, u, hu, h⟩ ↦ ⟨u, hu, hv, h⟩⟩

/-- The coordinates `TreeCurve.branchCoord` at the image `φ.toIso.branchEquiv e` of a branch, for
the moves `σ` carried over by `φ`: the vector `adjugate (Z e' * !![1, σ e; 0, 1]) *ᵥ w`, where
`e' = φ.toIso.branchEquiv e` and `Z = ζ.mobiusMatrix φ`. -/
theorem branchCoord_mobiusMatrix_branchEquiv (σ : (c.fibre b₀).Flag × Bool → ℂ)
    (e : (c.fibre b₀).Flag × Bool) (w : Fin 2 → ℂ) :
    T.branchCoord (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ))
        (σ ∘ φ.toIso.branchEquiv.symm) (φ.toIso.branchEquiv e) w =
      adjugate ((ζ.mobiusMatrix φ (φ.toIso.branchEquiv e) : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, σ e; 0, 1]) *ᵥ w := by
  rw [StableCurve.TreeCurve.branchCoord_def, Function.comp_apply, Equiv.symm_apply_apply]

/-- **The plumbed domain in tree coordinates.** If `φ` carries `z` to the point
`⟨v, ofHomogeneous w⟩` with `w ≠ 0`, then `z` lies in the plumbed domain `ζ.plumbedDomain σ τ`
exactly when `w` lies in `T.regluePlumbedDomain Z σ' τ' v`, for the matrices
`Z = ζ.mobiusMatrix φ` and the parameters `σ' = σ ∘ φ.toIso.branchEquiv.symm` and
`τ' = τ ∘ φ.toIso.edgeEquiv.symm` carried over by `φ`. -/
theorem mem_plumbedDomain_iff_mem_regluePlumbedDomain (σ : (c.fibre b₀).Flag × Bool → ℂ)
    (τ : (c.fibre b₀).Flag → ℂ) {z : Σ i, (c.fibre b₀).X i} {v : T.V} {w : Fin 2 → ℂ}
    (hw : w ≠ 0) (hz : φ.toIso z = (⟨v, ofHomogeneous w⟩ : Σ _ : T.V, OnePoint ℂ)) :
    z ∈ ζ.plumbedDomain σ τ ↔ w ∈ T.regluePlumbedDomain
      (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ))
      (σ ∘ φ.toIso.branchEquiv.symm) (τ ∘ φ.toIso.edgeEquiv.symm) v := by
  refine ζ.mem_plumbedDomain_iff.trans <| (Iff.trans (forall_congr' fun e ↦ ?_)
    φ.toIso.branchEquiv.forall_congr_right).trans T.mem_regluePlumbedDomain_iff.symm
  have h := ζ.mem_image_pt_iff φ e (Metric.closedBall (σ e) ‖τ e.1‖) hw hz
  simp only [Metric.mem_closedBall, dist_eq_norm,
    exists_norm_sub_le_det_eq_zero_iff (ζ.mobiusMatrix φ _).det_ne_zero _ _ hw,
    ← ζ.branchCoord_mobiusMatrix_branchEquiv φ σ e w] at h
  rw [Function.comp_apply, Iso.fst_branchEquiv, Equiv.symm_apply_apply]
  refine (imp_congr_right fun _ ↦ h.not).trans ?_
  simp only [not_and, not_le]
  exact imp.swap

/-- **The thick domain in tree coordinates.** If `φ` carries `z` to the point
`⟨v, ofHomogeneous w⟩` with `w ≠ 0`, then `z` lies in the thick domain `ζ.thickDomain σ τ`
exactly when `w` lies in `T.reglueThickDomain Z σ' τ' v`, for the matrices
`Z = ζ.mobiusMatrix φ` and the parameters `σ' = σ ∘ φ.toIso.branchEquiv.symm` and
`τ' = τ ∘ φ.toIso.edgeEquiv.symm` carried over by `φ`. -/
theorem mem_thickDomain_iff_mem_reglueThickDomain (σ : (c.fibre b₀).Flag × Bool → ℂ)
    (τ : (c.fibre b₀).Flag → ℂ) {z : Σ i, (c.fibre b₀).X i} {v : T.V} {w : Fin 2 → ℂ}
    (hw : w ≠ 0) (hz : φ.toIso z = (⟨v, ofHomogeneous w⟩ : Σ _ : T.V, OnePoint ℂ)) :
    z ∈ ζ.thickDomain σ τ ↔ w ∈ T.reglueThickDomain
      (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ))
      (σ ∘ φ.toIso.branchEquiv.symm) (τ ∘ φ.toIso.edgeEquiv.symm) v := by
  refine ζ.mem_thickDomain_iff.trans <| (Iff.trans (forall_congr' fun e ↦ ?_)
    φ.toIso.branchEquiv.forall_congr_right).trans T.mem_reglueThickDomain_iff.symm
  have h := ζ.mem_image_pt_iff φ e (Metric.ball (σ e) √‖τ e.1‖) hw hz
  simp only [Metric.mem_ball, dist_eq_norm,
    exists_norm_sub_lt_det_eq_zero_iff (ζ.mobiusMatrix φ _).det_ne_zero _ _ hw,
    ← ζ.branchCoord_mobiusMatrix_branchEquiv φ σ e w] at h
  rw [Function.comp_apply, Iso.fst_branchEquiv, Equiv.symm_apply_apply]
  refine (imp_congr_right fun _ ↦ h.not).trans ?_
  simp only [not_and, not_lt]
  refine imp.swap.trans (imp_congr_right fun _ ↦ ?_)
  rcases eq_or_ne (τ e.1) 0 with hτ | hτ
  · simp [hτ]
  · rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact ⟨fun h ↦ h hτ, fun h _ ↦ h⟩

/-- **The nodes that stay, in tree coordinates.** If `φ` carries `z` to the point
`⟨v, ofHomogeneous w⟩` with `w ≠ 0`, then `z` is one of the nodes that stay,
`ζ.remainingNodes σ τ`, exactly when `T.IsAtStayingNode Z σ' τ' v w`, for the matrices
`Z = ζ.mobiusMatrix φ` and the parameters `σ' = σ ∘ φ.toIso.branchEquiv.symm` and
`τ' = τ ∘ φ.toIso.edgeEquiv.symm` carried over by `φ`. -/
theorem mem_remainingNodes_iff_isAtStayingNode (σ : (c.fibre b₀).Flag × Bool → ℂ)
    (τ : (c.fibre b₀).Flag → ℂ) {z : Σ i, (c.fibre b₀).X i} {v : T.V} {w : Fin 2 → ℂ}
    (hw : w ≠ 0) (hz : φ.toIso z = (⟨v, ofHomogeneous w⟩ : Σ _ : T.V, OnePoint ℂ)) :
    z ∈ ζ.remainingNodes σ τ ↔ T.IsAtStayingNode
      (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ))
      (σ ∘ φ.toIso.branchEquiv.symm) (τ ∘ φ.toIso.edgeEquiv.symm) v w := by
  refine ζ.mem_remainingNodes_iff.trans <| (Iff.trans (exists_congr fun e ↦ ?_)
    φ.toIso.branchEquiv.exists_congr_right).trans
      (StableCurve.TreeCurve.isAtStayingNode_def _ _ _ _ _ _).symm
  have h := ζ.mem_image_pt_iff φ e {σ e} hw hz
  simp only [Set.image_singleton, Set.mem_singleton_iff, exists_eq_left] at h
  rw [Function.comp_apply, Iso.fst_branchEquiv, Equiv.symm_apply_apply, Function.comp_apply,
    Equiv.symm_apply_apply, h]
  exact ⟨fun ⟨hτ, hv, hd⟩ ↦ ⟨hv, hτ, hd⟩, fun ⟨hv, hτ, hd⟩ ↦ ⟨hτ, hv, hd⟩⟩

/-- **The points off the necks are the points of the plumbed domain.** The image of `z` under
`φ` lies off the necks of radius `1` of `T` for the coordinates `Z e * !![1, σ' e; 0, 1]`, where
`Z = ζ.mobiusMatrix φ`, exactly when `z` lies in the plumbed domain `ζ.plumbedDomain σ τ`. Here
`σ' = σ ∘ φ.toIso.branchEquiv.symm` and `τ ∘ φ.toIso.edgeEquiv.symm` are the parameters carried
to `T` by `φ`. -/
theorem apply_mem_offNecks_iff (σ : (c.fibre b₀).Flag × Bool → ℂ) (τ : (c.fibre b₀).Flag → ℂ)
    (z : Σ i, (c.fibre b₀).X i) :
    φ.toIso z ∈ T.offNecks
        (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *
          !![1, σ (φ.toIso.branchEquiv.symm e); 0, 1])
        (τ ∘ φ.toIso.edgeEquiv.symm) (fun _ ↦ 1) ↔
      z ∈ ζ.plumbedDomain σ τ := by
  have hz := (OnePoint.sigma_mk_ofHomogeneous_toHomogeneous (φ.toIso z)).symm
  rw [hz, ζ.mem_plumbedDomain_iff_mem_regluePlumbedDomain φ σ τ (toHomogeneous_ne_zero _) hz]
  exact StableCurve.TreeCurve.mk_ofHomogeneous_mem_offNecks_iff (toHomogeneous_ne_zero _)

/-- **The flag points that survive the smoothing are the nodes that stay.** The image of `z`
under `φ` is the point of the vector `ζ.reglueVector φ σ x` at a flag point of `T` whose gluing
parameter vanishes exactly when `z` is one of the nodes that stay, `ζ.remainingNodes σ τ`. Here
`τ ∘ φ.toIso.edgeEquiv.symm` are the gluing parameters carried to `T` by `φ`. -/
theorem apply_mem_zeroFlagPoints_iff (σ : (c.fibre b₀).Flag × Bool → ℂ)
    (τ : (c.fibre b₀).Flag → ℂ) (x : Fin r → Σ i, (c.fibre b₀).X i)
    (z : Σ i, (c.fibre b₀).X i) :
    φ.toIso z ∈ T.zeroFlagPoints (ζ.reglueVector φ σ x) (τ ∘ φ.toIso.edgeEquiv.symm) ↔
      z ∈ ζ.remainingNodes σ τ := by
  have hw : toHomogeneous (φ.toIso z).2 ≠ 0 := toHomogeneous_ne_zero _
  have hz := (OnePoint.sigma_mk_ofHomogeneous_toHomogeneous (φ.toIso z)).symm
  rw [ζ.mem_remainingNodes_iff_isAtStayingNode φ σ τ hw hz,
    StableCurve.TreeCurve.isAtStayingNode_def, StableCurve.TreeCurve.mem_zeroFlagPoints_iff]
  refine exists_congr fun e ↦ ?_
  rw [← ofHomogeneous_eq_ofHomogeneous_iff (ζ.mobiusMatrix_mulVec_ne_zero φ _ _) hw]
  conv_lhs => rw [hz]
  rw [Sigma.mk.inj_iff, heq_iff_eq, Marking.specialPoint_inl, reglueVector_inl,
    ofHomogeneous_toHomogeneous]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂.symm, h₁, h₃.symm⟩, fun ⟨h₂, h₁, h₃⟩ ↦ ⟨h₁, h₂.symm, h₃.symm⟩⟩

/-- If `φ` carries `z` to the point `⟨v, ofHomogeneous w⟩` with `w ≠ 0`, then `z` is the point
with coordinate `σ e + u` at the branch `e` exactly when `v` is the component of the branch
`e' = φ.toIso.branchEquiv e` and, in the matrices `Z = ζ.mobiusMatrix φ` and the moves
`σ ∘ φ.toIso.branchEquiv.symm`, the affine coordinate of `w` at `e'`
(`TreeCurve.branchAffineCoord`) is defined and equal to `u`. -/
theorem pt_add_eq_iff_branchAffineCoord (σ : (c.fibre b₀).Flag × Bool → ℂ)
    (e : (c.fibre b₀).Flag × Bool) (u : ℂ) {z : Σ i, (c.fibre b₀).X i} {v : T.V}
    {w : Fin 2 → ℂ} (hw : w ≠ 0)
    (hz : φ.toIso z = (⟨v, ofHomogeneous w⟩ : Σ _ : T.V, OnePoint ℂ)) :
    ζ.pt e (σ e + u) = z ↔ (flagPoint T.data (φ.toIso.branchEquiv e)).1 = v ∧
      T.branchCoord (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ))
        (σ ∘ φ.toIso.branchEquiv.symm) (φ.toIso.branchEquiv e) w 1 ≠ 0 ∧
      T.branchAffineCoord (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ))
        (σ ∘ φ.toIso.branchEquiv.symm) (φ.toIso.branchEquiv e) w = u := by
  have hσ : (σ ∘ φ.toIso.branchEquiv.symm) (φ.toIso.branchEquiv e) = σ e := by
    rw [Function.comp_apply, Equiv.symm_apply_apply]
  rw [← (EquivLike.injective φ.toIso).eq_iff, hz, apply_pt_eq_mk_iff,
    eq_comm (b := ofHomogeneous w), ← hσ]
  exact and_congr_right' (StableCurve.TreeCurve.ofHomogeneous_eq_ofHomogeneous_mulVec_iff T
    (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ)) _ _
    (ζ.mobiusMatrix φ _).det_ne_zero hw u)

/-- **The plumbing relation in tree coordinates.** If `φ` carries `z` to the point
`⟨v, ofHomogeneous w⟩` and `z'` to the point `⟨v', ofHomogeneous w'⟩`, with `w, w' ≠ 0`, then
`ζ.PlumbingRel σ τ` relates `z` and `z'` exactly when, at some branch `e` of `T` from `v` to `v'`
(whose reverse `(serreGraph _).rev e` lies on `v'`), `T.RegluePlumbingRel Z σ' τ' e w w'` holds,
for the matrices `Z = ζ.mobiusMatrix φ` and the parameters `σ' = σ ∘ φ.toIso.branchEquiv.symm`
and `τ' = τ ∘ φ.toIso.edgeEquiv.symm` carried over by `φ`. -/
theorem plumbingRel_iff_regluePlumbingRel (σ : (c.fibre b₀).Flag × Bool → ℂ)
    (τ : (c.fibre b₀).Flag → ℂ) {z z' : Σ i, (c.fibre b₀).X i} {v v' : T.V}
    {w w' : Fin 2 → ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (hz : φ.toIso z = (⟨v, ofHomogeneous w⟩ : Σ _ : T.V, OnePoint ℂ))
    (hz' : φ.toIso z' = (⟨v', ofHomogeneous w'⟩ : Σ _ : T.V, OnePoint ℂ)) :
    ζ.PlumbingRel σ τ z z' ↔ ∃ e : (serreGraph T.data).E,
      (serreGraph T.data).src e = v ∧ (serreGraph T.data).src ((serreGraph T.data).rev e) = v' ∧
      T.RegluePlumbingRel (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ))
        (σ ∘ φ.toIso.branchEquiv.symm) (τ ∘ φ.toIso.edgeEquiv.symm) e w w' := by
  refine (ζ.plumbingRel_def σ τ _ _).trans <|
    Iff.trans (exists_congr fun e ↦ ?_) φ.toIso.branchEquiv.exists_congr_right
  -- The other branch `(e.1, !e.2)` of the node of `e` is carried to the reverse of the image of
  -- `e` (`Iso.branchEquiv_swap`).
  have hrev : φ.toIso.branchEquiv (e.1, !e.2) =
      (serreGraph T.data).rev (φ.toIso.branchEquiv e) := by
    rw [Iso.branchEquiv_swap, serreGraph_rev]
  have hpt (u : ℂ) := ζ.pt_add_eq_iff_branchAffineCoord φ σ e u hw hz
  have hpt' (u' : ℂ) := ζ.pt_add_eq_iff_branchAffineCoord φ σ (e.1, !e.2) u' hw' hz'
  rw [hrev] at hpt'
  rw [StableCurve.TreeCurve.regluePlumbingRel_iff, serreGraph_src, serreGraph_src,
    Function.comp_apply, Iso.fst_branchEquiv, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨u, u', hu, hu', huu', h0, rfl, rfl⟩
    obtain ⟨hv, h1, rfl⟩ := (hpt u).1 rfl
    obtain ⟨hv', h1', rfl⟩ := (hpt' u').1 rfl
    exact ⟨hv, hv', h1, h1', hu, hu', huu', h0⟩
  · rintro ⟨hv, hv', h1, h1', hu, hu', huu', h0⟩
    exact ⟨_, _, hu, hu', huu', h0, ((hpt _).2 ⟨hv, h1, rfl⟩).symm,
      ((hpt' _).2 ⟨hv', h1', rfl⟩).symm⟩

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
