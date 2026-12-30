/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# Rescaled centred coordinates with disjoint discs of radius `2`

For a tree of spheres `C` with finitely many marks, the coordinates `TreeCurve.centeredCoord C e`
are centred at the flag points: the coordinate of `z` at a branch `e` is `z - a` when the flag
point is `a ∈ ℂ`, and `1 / z` when it is `∞`. Rescale them all by one `ε > 0`, taking the
coordinates `C.centeredCoord e * !![ε, 0; 0, 1]`: these send `![w, 1]` to
`C.centeredCoord e *ᵥ ![ε * w, 1]` (`Matrix.mul_dilation_mulVec_vecCons_one`), the point whose
centred coordinate at `e` is `ε * w`, and have determinant `ε * (C.centeredCoord e).det`
(`Matrix.det_mul_fin_two_of_zero_zero_one`), so they are invertible for `ε ≠ 0`
(`TreeCurve.det_centeredCoord_mul_dilation_ne_zero`). They send the coordinate `0` at `e` to the
flag point of `e` (`TreeCurve.ofHomogeneous_centeredCoord_mul_dilation_mulVec_zero_one`).

For every small enough `ε > 0`, the closed discs of radius `2` in these coordinates are pairwise
disjoint on each component and contain no mark (`TreeCurve.RadiusTwoDiscs`), with the special
points at `TreeCurve.specialVector C`: this is
`TreeCurve.eventually_radiusTwoDiscs_centeredCoord_mul_dilation`. Such coordinates are those that
a gluing chart starts from, as in Pardon's §C.1.

The proof takes radii `r` that fit the centred coordinates at the gluing parameters `0`
(`TreeCurve.exists_eventually_neckDiscs_centeredCoord`). Rescaling by `ε` divides the radii by
`ε` (`TreeCurve.NeckDiscs.mul_dilation`), so radii `2` fit once `2 * ε ≤ r f` for every node `f`,
and these are `TreeCurve.RadiusTwoDiscs` (`TreeCurve.NeckDiscs.radiusTwoDiscs`).

The moved special points `TreeCurve.stratumPoint s p` depend continuously on `s`
(`TreeCurve.continuous_stratumPoint`). As the flag point of a branch is not the pole of the
centred coordinate there, the affine coordinate of the moved flag point tends to `0` with `s`
(`TreeCurve.tendsto_branchAffineCoord_centeredCoord_stratumPoint_inl`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_radiusTwoDiscs_centeredCoord_mul_dilation`:
  for small `ε > 0`, the rescaled centred coordinates have disjoint discs of radius `2` free of
  marks.
* `TreeCurve.tendsto_branchAffineCoord_centeredCoord_stratumPoint_inl`: the moved flag point of
  a branch has centred affine coordinate tending to `0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

/-- The rescaled centred coordinates are invertible for `c ≠ 0`. -/
theorem det_centeredCoord_mul_dilation_ne_zero {L : Type*} (C : TreeCurve L) {c : ℂ} (hc : c ≠ 0)
    (e : (serreGraph C.data).E) : (C.centeredCoord e * !![c, 0; 0, 1]).det ≠ 0 := by
  rw [Matrix.det_mul_fin_two_of_zero_zero_one]
  exact mul_ne_zero hc (C.det_centeredCoord_ne_zero e)

/-- The rescaled centred coordinate at a branch `e` sends the coordinate `0` to the flag point of
`e`. -/
theorem ofHomogeneous_centeredCoord_mul_dilation_mulVec_zero_one {L : Type*} (C : TreeCurve L)
    (c : ℂ) (e : (serreGraph C.data).E) :
    OnePoint.ofHomogeneous ((C.centeredCoord e * !![c, 0; 0, 1]) *ᵥ ![0, 1]) =
      (flagPoint C.data e).2 := by
  rw [Matrix.mul_dilation_mulVec_vecCons_one, mul_zero, ← C.specialVector_inl,
    C.ofHomogeneous_specialVector, Marking.specialPoint_inl]

/-- The flag point of a branch `e` is the point with coordinate `0` of the centred coordinate at
`e`, so with node positions `0` its second coordinate at `e` is nonzero. -/
theorem branchCoord_centeredCoord_specialVector_inl_apply_one_ne_zero {L : Type*}
    (C : TreeCurve L) (e : (serreGraph C.data).E) :
    C.branchCoord C.centeredCoord 0 e (C.specialVector (.inl e)) 1 ≠ 0 :=
  ((C.ofHomogeneous_eq_ofHomogeneous_mulVec_iff C.centeredCoord 0 e
    (C.det_centeredCoord_ne_zero e) (C.specialVector_ne_zero _) 0).1
    (by rw [Pi.zero_apply, add_zero, C.specialVector_inl])).1

/-- The flag point of a branch `e` is the point with coordinate `0` of the centred coordinate at
`e`, so with node positions `0` its affine coordinate at `e` is `0`. -/
@[simp]
theorem branchAffineCoord_centeredCoord_specialVector_inl {L : Type*} (C : TreeCurve L)
    (e : (serreGraph C.data).E) :
    C.branchAffineCoord C.centeredCoord 0 e (C.specialVector (.inl e)) = 0 :=
  ((C.ofHomogeneous_eq_ofHomogeneous_mulVec_iff C.centeredCoord 0 e
    (C.det_centeredCoord_ne_zero e) (C.specialVector_ne_zero _) 0).1
    (by rw [Pi.zero_apply, add_zero, C.specialVector_inl])).2

/-- Each moved special point depends continuously on the parameters. -/
theorem continuous_stratumPoint {L : Type*} [Finite L] (C : TreeCurve L)
    (p : C.Flag × Bool ⊕ L) :
    Continuous fun s : C.Flag × Bool ⊕ L → ℂ ↦ C.stratumPoint s p := by
  simp only [stratumPoint_def]
  exact (continuous_const_smul _).comp
    (OnePoint.continuous_coe.comp (continuous_const.add (continuous_apply _)))

/-- As the special points move to their present positions, the affine coordinate of the moved
flag point of a branch `e`, in the centred coordinate at `e` with node positions `0`, tends
to `0`. -/
theorem tendsto_branchAffineCoord_centeredCoord_stratumPoint_inl {L : Type*} [Finite L]
    (C : TreeCurve L) (e : C.Flag × Bool) :
    Tendsto (fun s ↦ C.branchAffineCoord C.centeredCoord 0 e
      (OnePoint.toHomogeneous (C.stratumPoint s (.inl e)))) (𝓝 0) (𝓝 0) := by
  have h₁ := C.branchCoord_centeredCoord_specialVector_inl_apply_one_ne_zero e
  rw [specialVector_def, ← stratumPoint_zero] at h₁
  have hc := (C.continuousAt_branchAffineCoord_toHomogeneous C.centeredCoord 0 e h₁).comp_of_eq
    ((C.continuous_stratumPoint (.inl e)).continuousAt (x := 0)) rfl
  have h₀ := C.branchAffineCoord_centeredCoord_specialVector_inl e
  rw [specialVector_def, ← stratumPoint_zero] at h₀
  exact h₀ ▸ hc.tendsto

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **Rescaled centred coordinates have disjoint discs of radius `2` free of marks.** For a tree
of spheres with finitely many marks and every small enough `ε > 0`, the closed discs of radius `2`
in the coordinates `C.centeredCoord e * !![ε, 0; 0, 1]`, which give the point of centred
coordinate `ε * w` at the branch `e` the coordinate `w`, are pairwise disjoint on each component
and miss the marks `C.specialVector (inr k)` of their components. -/
theorem eventually_radiusTwoDiscs_centeredCoord_mul_dilation [Finite (K ⊕ M)] :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      C.RadiusTwoDiscs (fun e ↦ C.centeredCoord e * !![(ε : ℂ), 0; 0, 1]) C.specialVector := by
  obtain ⟨r, hr⟩ := C.exists_eventually_neckDiscs_centeredCoord
  have h0 := hr.self_of_nhds
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ f, 2 * ε ≤ r f := eventually_all.2 fun f ↦
    (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (half_pos (h0.pos f)))).mono fun ε hε ↦ by linarith
  filter_upwards [hε, self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
  have hy : Sum.elim (fun e ↦ (C.centeredCoord e * !![(ε : ℂ), 0; 0, 1]) *ᵥ ![0, 1])
      (fun k ↦ C.specialVector (.inr k)) = C.specialVector := by
    ext (e | k) : 1
    · rw [Sum.elim_inl, Matrix.mul_dilation_mulVec_vecCons_one, mul_zero, C.specialVector_inl]
    · rfl
  refine NeckDiscs.radiusTwoDiscs ?_
  rw [hy]
  refine h0.mul_dilation (Complex.ofReal_ne_zero.2 hpos.ne') (fun _ ↦ two_pos) (fun f ↦ ?_)
    (fun _ ↦ by simp)
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact hε f

end TreeCurve

end SymplecticGeometry.StableCurve

end
