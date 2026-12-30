/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The plumbed domain of the regluing parameters, in tree coordinates

Let `C` be a tree of spheres with matrices `Z e` of Möbius coordinates at the branches `e` of its
nodes, node positions `σ` and gluing parameters `τ`. At a branch `e` on a component `v`, write
`a = C.branchCoord Z σ e w` for homogeneous coordinates `w` on `v`. When `Z e`
is invertible and `a 1 ≠ 0`, the point of `w` is the point `σ e + a 0 / a 1` of the coordinate
`u ↦ Z e *ᵥ ![u, 1]` of `e`.

The plumbed domain `TreeCurve.regluePlumbedDomain Z σ τ v` is the set of `w` that, at each branch
`e` on `v` whose node is glued (`τ e.1 ≠ 0`), satisfy `‖τ e.1‖ * ‖a 1‖ < ‖a 0‖`. Where `Z e` is
invertible and `w ≠ 0`, this says that the point of `w` lies outside the closed disc of radius
`‖τ e.1‖` around the moved flag point `Z e *ᵥ ![σ e, 1]` of `e`, where `a 1 ≠ 0`
(`TreeCurve.lt_norm_branchAffineCoord_of_mem_regluePlumbedDomain`), or is the point at infinity
of that coordinate, where `a 1 = 0`. At a point at no node that stays, the bound
`‖τ e.1‖ * ‖a 1‖ < ‖a 0‖` holds at every branch `e` on `v`, glued or not, since at a node that
stays it only says `a 0 ≠ 0` (`TreeCurve.lt_norm_branchCoord_of_mem_regluePlumbedDomain`).
It is the form, in the coordinates of
`Smooth/Reglue/Basic.lean`, of `CurveChart.BranchCoordinates.plumbedDomain` of
`StableMap/GluingChart.lean`. Like the thick domain `TreeCurve.reglueThickDomain` it needs no
inverse of `Z e`, and it is homogeneous in `w`, here under nonzero scalars
(`TreeCurve.smul_mem_regluePlumbedDomain`).

Unlike the thick domain, it contains neither `w = 0` nor any `w` with `a = 0` at a branch whose
node is glued. So the thick domain lies in it, for gluing parameters of norm less than `1`, only
at the `w` whose vectors `a` at those branches are nonzero
(`TreeCurve.mem_regluePlumbedDomain_of_mem_reglueThickDomain`); for `w ≠ 0` this holds where the
matrices `Z e` of those branches are invertible
(`TreeCurve.mem_regluePlumbedDomain_of_mem_reglueThickDomain_of_ne_zero`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.regluePlumbedDomain`: the coordinates on a component
  that lie outside the closed discs of radius `‖τ f‖` around its moved flag points of glued
  nodes.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.mem_regluePlumbedDomain_of_mem_reglueThickDomain`:
  for gluing parameters of norm less than `1`, a point of the thick domain whose vectors `a` at
  the glued branches are nonzero lies in the plumbed domain.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **The plumbed domain** of the node positions `σ` and gluing parameters `τ` on the component
`v`: the homogeneous coordinates `w` such that, at every branch `e` on `v` whose node is glued,
`τ e.1 ≠ 0`, the vector `a = C.branchCoord Z σ e w` satisfies
`‖τ e.1‖ * ‖a 1‖ < ‖a 0‖`. Where `Z e` is invertible and `a 1 ≠ 0`, the point of `w` is the
point `σ e + a 0 / a 1` of the coordinate `u ↦ Z e *ᵥ ![u, 1]` of `e`, so the condition says
that it lies outside the closed disc of radius `‖τ e.1‖` around the moved flag point
`Z e *ᵥ ![σ e, 1]` of `e`. -/
def regluePlumbedDomain (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (v : C.V) : Set (Fin 2 → ℂ) :=
  {w | ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → τ e.1 ≠ 0 →
    ‖τ e.1‖ * ‖C.branchCoord Z σ e w 1‖ <
      ‖C.branchCoord Z σ e w 0‖}

/-- The definition of the plumbed domain. -/
theorem regluePlumbedDomain_def (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (v : C.V) :
    C.regluePlumbedDomain Z σ τ v = {w | ∀ e : (serreGraph C.data).E,
      (flagPoint C.data e).1 = v → τ e.1 ≠ 0 →
        ‖τ e.1‖ * ‖C.branchCoord Z σ e w 1‖ <
          ‖C.branchCoord Z σ e w 0‖} :=
  (rfl)

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
  {τ : C.Flag → ℂ} {v : C.V} {w : Fin 2 → ℂ}

/-- Membership in the plumbed domain. -/
theorem mem_regluePlumbedDomain_iff :
    w ∈ C.regluePlumbedDomain Z σ τ v ↔ ∀ e : (serreGraph C.data).E,
      (flagPoint C.data e).1 = v → τ e.1 ≠ 0 →
        ‖τ e.1‖ * ‖C.branchCoord Z σ e w 1‖ <
          ‖C.branchCoord Z σ e w 0‖ :=
  Iff.rfl

/-- If the nodes of all the branches on `v` stay, the plumbed domain is everything. -/
theorem regluePlumbedDomain_eq_univ (hτ : ∀ e : (serreGraph C.data).E,
    (flagPoint C.data e).1 = v → τ e.1 = 0) : C.regluePlumbedDomain Z σ τ v = univ :=
  eq_univ_of_forall fun _ e he h ↦ (h (hτ e he)).elim

variable (Z σ v) in
/-- Without gluing, the plumbed domain is everything. -/
@[simp]
theorem regluePlumbedDomain_zero : C.regluePlumbedDomain Z σ 0 v = univ :=
  C.regluePlumbedDomain_eq_univ fun _ _ ↦ rfl

/-- The plumbed domain is closed under scaling by a nonzero number. -/
theorem smul_mem_regluePlumbedDomain {c : ℂ} (hc : c ≠ 0)
    (hw : w ∈ C.regluePlumbedDomain Z σ τ v) : c • w ∈ C.regluePlumbedDomain Z σ τ v :=
  C.mem_regluePlumbedDomain_iff.2 fun e he hτ ↦ by
    have := mul_lt_mul_of_pos_left (hw e he hτ) (norm_pos_iff.2 hc)
    simp only [branchCoord_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    linarith

/-- At a point `w` of the plumbed domain and a branch `e` on `v` whose node is glued, the entry
`a 0` of `a = C.branchCoord Z σ e w` is nonzero. -/
theorem ne_zero_of_mem_regluePlumbedDomain (hw : w ∈ C.regluePlumbedDomain Z σ τ v)
    {e : (serreGraph C.data).E} (he : (flagPoint C.data e).1 = v) (hτ : τ e.1 ≠ 0) :
    C.branchCoord Z σ e w 0 ≠ 0 :=
  norm_pos_iff.1 <| (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans_lt (hw e he hτ)

/-- The plumbed domain contains no point `w` that is `0`, as soon as some branch on `v` has a
glued node. -/
theorem zero_notMem_regluePlumbedDomain {e : (serreGraph C.data).E}
    (he : (flagPoint C.data e).1 = v) (hτ : τ e.1 ≠ 0) :
    (0 : Fin 2 → ℂ) ∉ C.regluePlumbedDomain Z σ τ v := fun hw ↦
  C.ne_zero_of_mem_regluePlumbedDomain hw he hτ (by simp)

/-- In the plumbed domain, at a branch `e` on `v` whose node is glued and where `a 1 ≠ 0`, for
`a = C.branchCoord Z σ e w`, the point `σ e + u`, for the affine coordinate `u = a 0 / a 1`
(`TreeCurve.branchAffineCoord`), of `w` in the coordinate of `e` satisfies `‖τ e.1‖ < ‖u‖`. -/
theorem lt_norm_branchAffineCoord_of_mem_regluePlumbedDomain
    (hw : w ∈ C.regluePlumbedDomain Z σ τ v)
    {e : (serreGraph C.data).E} (he : (flagPoint C.data e).1 = v) (hτ : τ e.1 ≠ 0)
    (h₁ : C.branchCoord Z σ e w 1 ≠ 0) :
    ‖τ e.1‖ < ‖C.branchAffineCoord Z σ e w‖ := by
  rw [norm_branchAffineCoord, lt_div_iff₀ (norm_pos_iff.2 h₁)]
  exact hw e he hτ

/-- **A plumbed point at no node that stays lies outside every core of its component.** If `w`
lies in the plumbed domain of `v` and is at no node that stays, then at every branch `e` on `v`
the vector `a = C.branchCoord Z σ e w` satisfies `‖τ e.1‖ * ‖a 1‖ < ‖a 0‖`,
whether the node of `e` is glued or stays. -/
theorem lt_norm_branchCoord_of_mem_regluePlumbedDomain
    (hw : w ∈ C.regluePlumbedDomain Z σ τ v) (hn : ¬ C.IsAtStayingNode Z σ τ v w)
    {e : (serreGraph C.data).E} (he : (flagPoint C.data e).1 = v) :
    ‖τ e.1‖ * ‖C.branchCoord Z σ e w 1‖ < ‖C.branchCoord Z σ e w 0‖ := by
  by_cases hτ : τ e.1 = 0
  · rw [hτ, norm_zero, zero_mul, norm_pos_iff]
    exact fun h₀ ↦ hn <| (C.isAtStayingNode_def Z σ τ v w).2
      ⟨e, he, hτ, (C.branchCoord_apply_zero_eq_zero_iff Z σ e w).1 h₀⟩
  · exact C.mem_regluePlumbedDomain_iff.1 hw e he hτ

/-- **The thick domain in the plumbed domain.** For gluing parameters of norm less than `1`, a
point `w` of the thick domain lies in the plumbed domain when, at every branch `e` on `v` whose
node is glued, the vector `C.branchCoord Z σ e w` is nonzero. The closed disc of
radius `‖τ e.1‖` lies in the open disc of radius `‖τ e.1‖ ^ (1 / 2)`. Without the condition on
the vector the inclusion fails: the thick domain contains `w = 0`. -/
theorem mem_regluePlumbedDomain_of_mem_reglueThickDomain (hτ : ∀ f, ‖τ f‖ < 1)
    (hw : w ∈ C.reglueThickDomain Z σ τ v)
    (ha : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → τ e.1 ≠ 0 →
      C.branchCoord Z σ e w ≠ 0) :
    w ∈ C.regluePlumbedDomain Z σ τ v := fun e he hτ₀ ↦ by
  have hthick := C.mem_reglueThickDomain_iff.1 hw e he
  have ha := ha e he hτ₀
  generalize C.branchCoord Z σ e w = a at hthick ha ⊢
  have ht₀ : 0 < ‖τ e.1‖ := norm_pos_iff.2 hτ₀
  have ht₁ := hτ e.1
  by_cases h₁ : a 1 = 0
  · have h₀ : a 0 ≠ 0 := fun h₀ ↦ ha <| funext fun i ↦ by fin_cases i; exacts [h₀, h₁]
    simpa [h₁] using h₀
  · have hn : 0 < ‖a 1‖ := norm_pos_iff.2 h₁
    by_contra hle
    have hsq : ‖a 0‖ ^ 2 ≤ (‖τ e.1‖ * ‖a 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hle) 2
    nlinarith [mul_pos (mul_pos ht₀ (sub_pos.2 ht₁)) (mul_pos hn hn)]

/-- **The thick domain in the plumbed domain**, for `w ≠ 0`: for gluing parameters of norm less
than `1`, a nonzero point of the thick domain lies in the plumbed domain when the matrices `Z e`
of the branches on `v` whose node is glued are invertible. -/
theorem mem_regluePlumbedDomain_of_mem_reglueThickDomain_of_ne_zero (hτ : ∀ f, ‖τ f‖ < 1)
    (hdet : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → τ e.1 ≠ 0 →
      (Z e).det ≠ 0)
    (hw : w ∈ C.reglueThickDomain Z σ τ v) (hw₀ : w ≠ 0) :
    w ∈ C.regluePlumbedDomain Z σ τ v :=
  C.mem_regluePlumbedDomain_of_mem_reglueThickDomain hτ hw fun e he hτ₀ ↦
    C.branchCoord_ne_zero Z σ e (hdet e he hτ₀) hw₀

variable (Z σ τ v) in
/-- The plumbed domain is open: it is cut out by finitely many strict inequalities between
continuous functions of `w`. -/
theorem isOpen_regluePlumbedDomain : IsOpen (C.regluePlumbedDomain Z σ τ v) := by
  simp only [regluePlumbedDomain_def, ofPred_forall]
  refine isOpen_iInter_of_finite fun e ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt ?_ ?_ <;>
  fun_prop

open Filter Topology in
/-- **The coordinates of a point that is not special lie in the plumbed domain.** Let every
`Z e` be invertible, and let `y` be homogeneous coordinates of the actual special points of `C`
(`hyC`) with `y (inl e) = Z e *ᵥ ![0, 1]`. For a point `z` of the component `v` that is not
special, the homogeneous coordinates of `z` lie in the plumbed domain of `(σ, τ)` on `v` for all
`(σ, τ)` near `(0, 0)`. -/
theorem eventually_toHomogeneous_mem_regluePlumbedDomain
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2) {v : C.V}
    {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v) :
    ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
      OnePoint.toHomogeneous z ∈ C.regluePlumbedDomain Z p.1 p.2 v := by
  set w₀ := OnePoint.toHomogeneous z
  have hev (e : (serreGraph C.data).E) : ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) ×
      (C.Flag → ℂ)), (flagPoint C.data e).1 = v →
        ‖p.2 e.1‖ * ‖C.branchCoord Z p.1 e w₀ 1‖ < ‖C.branchCoord Z p.1 e w₀ 0‖ := by
    by_cases he : (flagPoint C.data e).1 = v
    · -- At `σ = 0`, the coordinates of `z` are independent of those of the flag point of `e`.
      have h0 : C.branchCoord Z 0 e w₀ 0 ≠ 0 := fun h ↦ hz <| by
        have hd := (C.branchCoord_apply_zero_eq_zero_iff Z 0 e w₀).1 h
        rw [Pi.zero_apply, ← hZ] at hd
        have hy0 : y (.inl e) ≠ 0 := by
          rw [hZ]; exact mulVec_vecCons_one_ne_zero (hdet e) 0
        have hzy := (OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hy0
          (OnePoint.toHomogeneous_ne_zero z)).2 hd
        rw [OnePoint.ofHomogeneous_toHomogeneous, hyC] at hzy
        exact C.marking.mem_specialPoints_iff_exists_specialPoint.2
          ⟨.inl e, by rw [C.marking.specialPoint_inl, he], hzy⟩
      have hc₁ : Continuous fun p : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) ↦
          ‖p.2 e.1‖ * ‖C.branchCoord Z p.1 e w₀ 1‖ := by
        fun_prop
      have hc₀ : Continuous fun p : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) ↦
          ‖C.branchCoord Z p.1 e w₀ 0‖ := by
        fun_prop
      refine (hc₁.continuousAt.eventually_lt hc₀.continuousAt ?_).mono fun _ h _ ↦ h
      simpa only [Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, norm_zero, zero_mul] using
        norm_pos_iff.2 h0
    · exact Eventually.of_forall fun _ h ↦ absurd h he
  filter_upwards [eventually_all.2 hev] with p hp
  exact C.mem_regluePlumbedDomain_iff.2 fun e he _ ↦ hp e he

end TreeCurve

end SymplecticGeometry.StableCurve

end
