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

The deformation `TreeCurve.stratumDeform C s hs` along the stratum has its own centred
coordinates and special vectors, read off the moved points
(`TreeCurve.centeredCoord_stratumDeform`, `TreeCurve.specialVector_stratumDeform`), while the
conditions of `TreeCurve.NeckDiscs` do not see where the special points are
(`TreeCurve.neckDiscs_moveSpecialPoints_iff`). If `s q = 0` at each special point `q` at `∞`,
that point does not move, and the finite ones move continuously and stay finite; so the
coordinates and vectors of the deformation tend to those of `C` as `s → 0`
(`TreeCurve.tendsto_comp_stratumPoint_nhdsWithin`). Halving radii that fit `C` at the gluing
parameter `0` then gives one family of radii that fits the deformation for all small `s` and
gluing parameters (`TreeCurve.exists_eventually_neckDiscs_stratumDeform`, by
`TreeCurve.NeckDiscs.eventually_neckDiscs_half`). The proof needs the condition at `∞`, since
`OnePoint.centeredMatrix` jumps where a point leaves `∞`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_radiusTwoDiscs_centeredCoord_mul_dilation`:
  for small `ε > 0`, the rescaled centred coordinates have disjoint discs of radius `2` free of
  marks.
* `TreeCurve.tendsto_branchAffineCoord_centeredCoord_stratumPoint_inl`: the moved flag point of
  a branch has centred affine coordinate tending to `0`.
* `TreeCurve.exists_eventually_neckDiscs_stratumDeform`: one family of radii fits the necks of
  the deformation along the stratum for small parameters that fix the special points at `∞`.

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

/-! ### Neck discs of the deformation along the stratum -/

section Stratum

variable {L : Type*} {C : TreeCurve L}

/-- The centred coordinates of the tree with moved special points are centred at the moved flag
points. -/
theorem centeredCoord_moveSpecialPoints {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q) :
    (C.moveSpecialPoints x hx).centeredCoord = fun e ↦ OnePoint.centeredMatrix (x (.inl e)) :=
  funext fun e ↦ ((C.moveSpecialPoints x hx).centeredCoord_def e).trans <|
    congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ OnePoint.centeredMatrix z.2)
      (flagPoint_data_moveSpecialPoints hx e)

/-- The special vectors of the tree with moved special points are the homogeneous coordinates of
the moved special points. -/
theorem specialVector_moveSpecialPoints {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q) :
    (C.moveSpecialPoints x hx).specialVector = fun p ↦ OnePoint.toHomogeneous (x p) :=
  funext fun p ↦ ((C.moveSpecialPoints x hx).specialVector_def p).trans <|
    congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ OnePoint.toHomogeneous z.2)
      (specialPoint_moveSpecialPoints hx p)

/-- **Neck discs do not see where the special points are.** Radii fit coordinates `Z`, vectors
`y` and gluing parameters `τ` for the tree with moved special points exactly when they fit them
for `C`: both trees have the same components, nodes and incidences, and the conditions read the
positions of the special points only through `Z` and `y`. -/
theorem neckDiscs_moveSpecialPoints_iff {x : C.Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q)
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ}
    {τ : C.Flag → ℂ} {r : C.Flag → ℝ} :
    (C.moveSpecialPoints x hx).NeckDiscs Z y τ r ↔ C.NeckDiscs Z y τ r := by
  have h₁ (p : C.Flag × Bool ⊕ L) : ((C.moveSpecialPoints x hx).marking.specialPoint p).1 =
      (C.marking.specialPoint p).1 := by
    rw [specialPoint_moveSpecialPoints]
  refine ⟨fun h ↦ ⟨h.det_ne_zero, h.pos, h.norm_lt_sq, fun e q hq ↦ ?_, fun e e' hf he ↦ ?_⟩,
    fun h ↦ ⟨h.det_ne_zero, h.pos, h.norm_lt_sq, fun e q hq ↦ ?_, fun e e' hf he ↦ ?_⟩⟩
  · exact h.lt_norm e q ((h₁ q).trans (hq.trans (h₁ (.inl e)).symm))
  · exact h.lt_norm_of_norm_le e e' hf ((h₁ (.inl e)).trans (he.trans (h₁ (.inl e')).symm))
  · exact h.lt_norm e q ((h₁ q).symm.trans (hq.trans (h₁ (.inl e))))
  · exact h.lt_norm_of_norm_le e e' hf ((h₁ (.inl e)).symm.trans (he.trans (h₁ (.inl e'))))

variable [Finite L]

open OnePoint

/-- The centred coordinates of the deformation along the stratum are centred at the moved flag
points. -/
theorem centeredCoord_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams) :
    (C.stratumDeform s hs).centeredCoord =
      fun e ↦ OnePoint.centeredMatrix (C.stratumPoint s (.inl e)) :=
  centeredCoord_moveSpecialPoints _

/-- The special vectors of the deformation along the stratum are the homogeneous coordinates of
the moved special points. -/
theorem specialVector_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams) :
    (C.stratumDeform s hs).specialVector =
      fun p ↦ OnePoint.toHomogeneous (C.stratumPoint s p) :=
  specialVector_moveSpecialPoints _

/-- **Moved special points along parameters that fix the points at `∞`.** Let `G` be a map on
the projective line that is continuous on `ℂ`. As the parameters `s` tend to `0` among those
with `s q = 0` for every special point `q` at `∞`, the values `G (stratumPoint C s p)` tend to
`G` of the position of `p`. A point at `∞` does not move for such `s`, and a finite point moves
continuously and stays finite, where `G` is continuous. -/
theorem tendsto_comp_stratumPoint_nhdsWithin {X : Type*} [TopologicalSpace X]
    {G : OnePoint ℂ → X} (hG : Continuous fun a : ℂ ↦ G a) (p : C.Flag × Bool ⊕ L) :
    Tendsto (fun s ↦ G (C.stratumPoint s p))
      (𝓝[{s | ∀ q, (C.marking.specialPoint q).2 = ∞ → s q = 0}] 0)
      (𝓝 (G (C.marking.specialPoint p).2)) := by
  rcases eq_or_ne (C.marking.specialPoint p).2 ∞ with h | h
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    exact congrArg G (C.stratumPoint_of_eq_zero (hs p h)).symm
  · obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 h
    have hc : ContinuousAt G (C.marking.specialPoint p).2 :=
      ha ▸ OnePoint.continuousAt_coe.2 hG.continuousAt
    have ht := (C.continuous_stratumPoint p).tendsto 0
    rw [stratumPoint_zero] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto.comp ht)

/-- **One family of radii fits the necks along the stratum.** For a tree of spheres with finitely
many marks, some radii `r` fit the necks of the deformation `C.stratumDeform s hs` along the
stratum, in its own centred coordinates and with its own special vectors, at the gluing
parameter `τ`, for all `(s, τ)` near `0` such that `s q = 0` at every special point `q` at `∞`.

The proof needs the condition at `∞`, since `OnePoint.centeredMatrix` jumps where a point
leaves `∞`. The radii are half of radii that fit the centred coordinates of `C` near the
gluing parameter `0` (`TreeCurve.exists_eventually_neckDiscs_centeredCoord`), as the
coordinates and special vectors of the deformation tend to those of `C`
(`TreeCurve.NeckDiscs.eventually_neckDiscs_half`). -/
theorem exists_eventually_neckDiscs_stratumDeform :
    ∃ r : C.Flag → ℝ, ∀ᶠ p : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      ∀ hs : p.1 ∈ C.stratumParams,
        (∀ q, (C.marking.specialPoint q).2 = ∞ → p.1 q = 0) →
          (C.stratumDeform p.1 hs).NeckDiscs (C.stratumDeform p.1 hs).centeredCoord
            (C.stratumDeform p.1 hs).specialVector p.2 r := by
  obtain ⟨r, hr⟩ := C.exists_eventually_neckDiscs_centeredCoord
  have h₀ := hr.self_of_nhds
  refine ⟨fun f ↦ r f / 2, ?_⟩
  have hT : Tendsto (fun s ↦ ((fun e ↦ OnePoint.centeredMatrix (C.stratumPoint s (.inl e))),
      fun q ↦ OnePoint.toHomogeneous (C.stratumPoint s q)))
      (𝓝[{s | ∀ q, (C.marking.specialPoint q).2 = ∞ → s q = 0}] 0)
      (𝓝 (C.centeredCoord, C.specialVector)) := by
    refine .prodMk_nhds (tendsto_pi_nhds.2 fun e ↦ ?_) (tendsto_pi_nhds.2 fun q ↦ ?_)
    · rw [centeredCoord_def, ← Marking.specialPoint_inl]
      exact tendsto_comp_stratumPoint_nhdsWithin (G := centeredMatrix)
        (by simp only [OnePoint.centeredMatrix_coe]; fun_prop) (.inl e)
    · rw [specialVector_def]
      exact tendsto_comp_stratumPoint_nhdsWithin (G := toHomogeneous)
        (by simp only [OnePoint.toHomogeneous_coe]; fun_prop) q
  have hs := eventually_nhdsWithin_iff.1 (hT.eventually h₀.eventually_neckDiscs_half)
  have hτ : ∀ᶠ τ : C.Flag → ℂ in 𝓝 0, ∀ f, ‖τ f‖ < (r f / 2) ^ 2 :=
    eventually_all.2 fun f ↦ ((continuous_apply f).norm.tendsto' 0 0 (by simp)).eventually
      (eventually_lt_nhds (pow_pos (half_pos (h₀.pos f)) 2))
  rw [← Prod.mk_zero_zero]
  filter_upwards [hs.prod_nhds hτ] with p ⟨hp, hpτ⟩ hps hp₀
  rw [centeredCoord_stratumDeform, specialVector_stratumDeform]
  exact (neckDiscs_moveSpecialPoints_iff _).2 (hp hp₀ p.2 hpτ)

end Stratum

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
