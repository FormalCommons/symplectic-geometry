/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.MobiusMatrix
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.Analysis.Matrix.FinTwoDisc
import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.MobiusPlumbing

/-!
# The plumbed and thick domains of the genus-zero chart in tree coordinates

For Möbius coordinates `ζ : (genusZeroChart r).BranchCoordinates b₀`, the plumbed domain
`ζ.plumbedDomain σ τ` and the thick domain `ζ.thickDomain σ τ` of `StableMap/GluingChart.lean`
are subsets of the normalization of the curve over `b₀`, cut out by discs in the coordinates
`ζ.pt e`. In the matrices `Z e = genusZeroMobiusMatrix ζ e` of these coordinates, the sets
`TreeCurve.regluePlumbedDomain Z σ τ v` and `TreeCurve.reglueThickDomain Z σ τ v` of
`Smooth/Reglue/` cut out the same sets in homogeneous coordinates `w` on each component `v`,
through the coordinates `TreeCurve.branchCoord Z σ e w` in the moved matrix
`Z e * !![1, σ e; 0, 1]`. This file shows that the two descriptions agree.

* A point `⟨v, ofHomogeneous w⟩` of the normalization lies in the image under `ζ.pt e` of a set
  `s` exactly when `v` is the component of the branch `e` and `w` is dependent on
  `Z e *ᵥ ![u, 1]` for some `u ∈ s` (`StableCurve.mk_ofHomogeneous_mem_image_pt_iff`).
* With `Matrix.exists_norm_sub_le_det_eq_zero_iff` and
  `Matrix.exists_norm_sub_lt_det_eq_zero_iff`, which read the closed and the open discs about
  `Z e • σ e` in the coordinates `branchCoord` (`StableCurve.branchCoord_genusZeroMobiusMatrix`),
  this gives
  `StableCurve.mk_ofHomogeneous_mem_plumbedDomain_iff` and
  `StableCurve.mk_ofHomogeneous_mem_thickDomain_iff`.

## Main results

* `SymplecticGeometry.StableCurve.mk_ofHomogeneous_mem_plumbedDomain_iff`: the point with
  homogeneous coordinates `w ≠ 0` on the component `v` lies in `ζ.plumbedDomain σ τ` exactly when
  `w ∈ (genusZeroTree b₀).regluePlumbedDomain Z σ τ v`; `StableCurve.mk_mem_plumbedDomain_iff`
  is the same for any point `⟨v, a⟩`, with `w = toHomogeneous a`.
* `SymplecticGeometry.StableCurve.mk_ofHomogeneous_mem_thickDomain_iff`: the same for
  `ζ.thickDomain σ τ` and `(genusZeroTree b₀).reglueThickDomain Z σ τ v`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
-/

public section

noncomputable section

open TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous ofHomogeneous_eq_ofHomogeneous_iff)

namespace SymplecticGeometry

namespace StableCurve

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}
  (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- **Images of the branch coordinates in homogeneous coordinates.** The point with homogeneous
coordinates `w ≠ 0` on the component `v` lies in the image of a set `s` under the coordinate
`ζ.pt e` exactly when `v` is the component of the branch `e` and `w` is dependent on
`Z e *ᵥ ![u, 1]` for some `u ∈ s`, where `Z e = genusZeroMobiusMatrix ζ e`. -/
theorem mk_ofHomogeneous_mem_image_pt_iff (e : (genusZeroTree b₀).Flag × Bool) (s : Set ℂ)
    (v : (genusZeroTree b₀).V) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    (⟨v, ofHomogeneous w⟩ : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ) ∈ ζ.pt e '' s ↔
      (serreGraph (genusZeroTree b₀).data).src e = v ∧
        ∃ u ∈ s, (of ![(genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1], w]).det =
          0 := by
  have key (u : ℂ) : ζ.pt e u = ⟨v, ofHomogeneous w⟩ ↔
      (serreGraph (genusZeroTree b₀).data).src e = v ∧
      (of ![(genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1], w]).det = 0 :=
    (genusZeroChart_pt_eq_mk_iff ζ e u v _).trans (and_congr_right fun _ ↦
      ofHomogeneous_eq_ofHomogeneous_iff (genusZeroMobiusMatrix_mulVec_ne_zero ζ e _) hw)
  refine (Set.mem_image _ _ _).trans <|
    (exists_congr fun u ↦ and_congr_right fun _ ↦ key u).trans ?_
  exact ⟨fun ⟨u, hu, hv, h⟩ ↦ ⟨hv, u, hu, h⟩, fun ⟨hv, u, hu, h⟩ ↦ ⟨u, hu, hv, h⟩⟩

-- This is `TreeCurve.branchCoord_def` for `genusZeroTree b₀`, stated for
-- `b₀ : (genusZeroChart r).B`: `rw` and `simp` cannot apply `TreeCurve.branchCoord_def` to it
-- directly, since they see `b₀` as a point of `GenusZeroBase r` only after unfolding
-- `genusZeroChart`.
/-- The coordinates `TreeCurve.branchCoord` of `w` at a branch `e` in the matrices
`Z = genusZeroMobiusMatrix ζ`: the vector `adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w`. -/
theorem branchCoord_genusZeroMobiusMatrix (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (e : (genusZeroTree b₀).Flag × Bool) (w : Fin 2 → ℂ) :
    (genusZeroTree b₀).branchCoord
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ e w =
        adjugate ((genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) * !![1, σ e; 0, 1]) *ᵥ w :=
  TreeCurve.branchCoord_def _ _ _ _ _

/-- **The plumbed domain in tree coordinates.** The point with homogeneous coordinates `w ≠ 0`
on the component `v` lies in the plumbed domain `ζ.plumbedDomain σ τ` exactly when `w` lies in
`(genusZeroTree b₀).regluePlumbedDomain Z σ τ v`, for the matrices
`Z e = genusZeroMobiusMatrix ζ e` of the coordinates of `ζ`. -/
theorem mk_ofHomogeneous_mem_plumbedDomain_iff (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) (v : (genusZeroTree b₀).V) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    (⟨v, ofHomogeneous w⟩ : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ) ∈ ζ.plumbedDomain σ τ ↔
      w ∈ (genusZeroTree b₀).regluePlumbedDomain
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ v := by
  refine ζ.mem_plumbedDomain_iff.trans <|
    (forall_congr' fun e ↦ ?_).trans ((genusZeroTree b₀).mem_regluePlumbedDomain_iff).symm
  have h := mk_ofHomogeneous_mem_image_pt_iff ζ e (Metric.closedBall (σ e) ‖τ e.1‖) v hw
  simp only [Metric.mem_closedBall, dist_eq_norm,
    exists_norm_sub_le_det_eq_zero_iff (genusZeroMobiusMatrix ζ e).det_ne_zero _ _ hw,
    ← branchCoord_genusZeroMobiusMatrix ζ σ e w] at h
  refine (imp_congr_right fun _ ↦ h.not).trans ?_
  simp only [not_and, not_le]
  exact imp.swap

/-- **The plumbed domain in tree coordinates, at any point.** A point `⟨v, a⟩` lies in the
plumbed domain `ζ.plumbedDomain σ τ` exactly when its homogeneous coordinates `toHomogeneous a`
lie in `(genusZeroTree b₀).regluePlumbedDomain Z σ τ v`, for the matrices
`Z e = genusZeroMobiusMatrix ζ e` of the coordinates of `ζ`. -/
theorem mk_mem_plumbedDomain_iff (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) (v : (genusZeroTree b₀).V) (a : OnePoint ℂ) :
    (⟨v, a⟩ : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ) ∈ ζ.plumbedDomain σ τ ↔
      OnePoint.toHomogeneous a ∈ (genusZeroTree b₀).regluePlumbedDomain
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ v := by
  conv_lhs => rw [← OnePoint.ofHomogeneous_toHomogeneous a]
  exact mk_ofHomogeneous_mem_plumbedDomain_iff ζ σ τ v (OnePoint.toHomogeneous_ne_zero a)

/-- **The thick domain in tree coordinates.** The point with homogeneous coordinates `w ≠ 0` on
the component `v` lies in the thick domain `ζ.thickDomain σ τ` exactly when `w` lies in
`(genusZeroTree b₀).reglueThickDomain Z σ τ v`, for the matrices
`Z e = genusZeroMobiusMatrix ζ e` of the coordinates of `ζ`. -/
theorem mk_ofHomogeneous_mem_thickDomain_iff (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) (v : (genusZeroTree b₀).V) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    (⟨v, ofHomogeneous w⟩ : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ) ∈ ζ.thickDomain σ τ ↔
      w ∈ (genusZeroTree b₀).reglueThickDomain
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ v := by
  refine ζ.mem_thickDomain_iff.trans <|
    (forall_congr' fun e ↦ ?_).trans ((genusZeroTree b₀).mem_reglueThickDomain_iff).symm
  have h := mk_ofHomogeneous_mem_image_pt_iff ζ e (Metric.ball (σ e) √‖τ e.1‖) v hw
  simp only [Metric.mem_ball, dist_eq_norm,
    exists_norm_sub_lt_det_eq_zero_iff (genusZeroMobiusMatrix ζ e).det_ne_zero _ _ hw,
    ← branchCoord_genusZeroMobiusMatrix ζ σ e w] at h
  refine (imp_congr_right fun _ ↦ h.not).trans ?_
  simp only [not_and, not_lt]
  refine imp.swap.trans (imp_congr_right fun _ ↦ ?_)
  rcases eq_or_ne (τ e.1) 0 with hτ | hτ
  · simp [hτ]
  · rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact ⟨fun h ↦ h hτ, fun h _ ↦ h⟩

end StableCurve

end SymplecticGeometry

end
