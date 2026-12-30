/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.Analysis.Matrix.FinTwoDisc
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Discs of radius `1` around the moved nodes

Let `C` be a tree of spheres with invertible matrices `Z e` of Möbius coordinates at the branches
`e` of its nodes, and with homogeneous coordinates `y` of its special points. The regluing of
`Smooth/Reglue/Basic.lean` moves the flag point of each branch `e` to `Z e *ᵥ ![σ e, 1]`, takes
the coordinate `Ẑ e = Z e * !![1, σ e; 0, 1]` at `e`, centred at the moved point, moves the marks
`inr j` to `x j` (`TreeCurve.reglueMarks`) and plumbs with the gluing parameters `τ`, in the
plumbed domain of radius `1` (`TreeCurve.regluePlumbedDomain`).

Suppose that, in the coordinates `Z e`, the closed discs of radius `2` about the flag points are
pairwise disjoint on each component, and contain no mark of their component: this is the
condition that the coordinates of a gluing chart meet in `design/stable-curves.md`
(`CurveChart.BranchCoordinates`), as in Pardon's §C.1, here named `TreeCurve.RadiusTwoDiscs`.
For invertible `Z e` it is `TreeCurve.NeckDiscs` of `Smooth/Plumbing/Smoothing/Neck.lean` at the
gluing parameters `τ = 0` and the radii `2`, with the flag points at `Z e *ᵥ ![0, 1]`
(`TreeCurve.RadiusTwoDiscs.neckDiscs`, `TreeCurve.NeckDiscs.radiusTwoDiscs`).
Then near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the closed discs of radius `1` in the
moved coordinates `Ẑ e` fit the necks in the sense of `Smooth/Plumbing/Smoothing/Neck.lean`
(`TreeCurve.eventually_neckDiscs_reglue`). For `‖σ e‖ ≤ 1`,
the closed disc of radius `1` about `σ e` lies in the closed disc of radius `2` about `0`; and
the condition on the marks, which holds at `x₀`, holds for nearby `x` because the closed
disc of radius `2` is compact. Both statements are cases of
`TreeCurve.RadiusTwoDiscs.neckDiscs_mul`, which moves the flag points by `σ` with
`‖σ e‖ + ρ ≤ 2` and fits discs of radius `ρ` to necks with `‖τ f‖ < ρ ^ 2`. This differs from
`TreeCurve.exists_eventually_neckDiscs`, which picks small radii for fixed coordinates: here the
radius is `1`, the radius of the plumbed domain, and the coordinates and the marks move.

## Main definition

* `SymplecticGeometry.StableCurve.TreeCurve.RadiusTwoDiscs`: the closed discs of radius `2` in
  the coordinates `Z e` are pairwise disjoint on each component and miss its marks.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.RadiusTwoDiscs.neckDiscs_mul`: under
  `TreeCurve.RadiusTwoDiscs`, the discs of radius `ρ` in the moved coordinates
  `Z e * !![1, σ e; 0, 1]` fit the necks when `‖σ e‖ + ρ ≤ 2` and `‖τ f‖ < ρ ^ 2`.
* `SymplecticGeometry.StableCurve.TreeCurve.RadiusTwoDiscs.neckDiscs`,
  `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.radiusTwoDiscs`: for invertible `Z e`,
  `TreeCurve.RadiusTwoDiscs` is `TreeCurve.NeckDiscs` at `τ = 0` and radii `2`.
* `SymplecticGeometry.StableCurve.TreeCurve.RadiusTwoDiscs.neckDiscs_reglue`: for `‖σ e‖ < 1`,
  `‖τ f‖ < 1` and marks `x j` off the discs of radius `2`, the discs of radius `1` in the moved
  coordinates fit the necks.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_neckDiscs_reglue`: near `((0, 0), x₀)`,
  the discs of radius `1` in the moved coordinates fit the necks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Filter Topology Metric Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **Disjoint discs of radius `2` free of marks**, in the Möbius coordinates `Z e` at the
branches of the nodes and the homogeneous coordinates `y` of the special points. The closed
discs `{Z e *ᵥ ![u, 1] | ‖u‖ ≤ 2}` at different branches of one component are disjoint as sets
of points of the projective line, and the disc at a branch contains no mark of its component.
Both are said with determinants: two nonzero vectors of `ℂ²` give the same point exactly when
the matrix with these rows has determinant `0`.

This is the condition on the discs of radius `2` of `CurveChart.BranchCoordinates`
(`StableMap/GluingChart.lean`), its fields `pairwise_disjoint` and `point_notMem`, written in
the coordinates of a tree of spheres; there the coordinates are maps to the components rather
than matrices.

For invertible matrices `Z e`, this is `TreeCurve.NeckDiscs` at the gluing parameters `τ = 0`
and the radii `2`, with the flag point of each branch `e` at `Z e *ᵥ ![0, 1]` and the marks at
`y (inr k)` (`TreeCurve.RadiusTwoDiscs.neckDiscs`, `TreeCurve.NeckDiscs.radiusTwoDiscs`). -/
structure RadiusTwoDiscs (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ) : Prop where
  /-- The closed discs of radius `2` at different branches of one component are disjoint:
  `Z e *ᵥ ![u, 1]` and `Z e' *ᵥ ![u', 1]` are independent for `‖u‖, ‖u'‖ ≤ 2`. -/
  pairwise_disjoint : ∀ e e' : (serreGraph C.data).E, e ≠ e' →
    (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1 →
      ∀ u u' : ℂ, ‖u‖ ≤ 2 → ‖u'‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], Z e' *ᵥ ![u', 1]]).det ≠ 0
  /-- The closed disc of radius `2` at a branch misses each mark `k` of its component:
  `Z e *ᵥ ![u, 1]` and `y (inr k)` are independent for `‖u‖ ≤ 2`. -/
  mark_notMem : ∀ (e : (serreGraph C.data).E) (k : K ⊕ M),
    (C.marking.specialPoint (.inr k)).1 = (C.marking.specialPoint (.inl e)).1 →
      ∀ u : ℂ, ‖u‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], y (.inr k)]).det ≠ 0

variable {C} in
/-- **Disjoint discs of radius `2` give discs of radius `ρ` about moved points that fit the
necks.** Let the matrices `Z e` be invertible and satisfy `TreeCurve.RadiusTwoDiscs`. Move the
flag point of each branch `e` to `Z e *ᵥ ![σ e, 1]` and take the coordinate
`Z e * !![1, σ e; 0, 1]` there. If `‖σ e‖ + ρ ≤ 2` for every branch and `‖τ f‖ < ρ ^ 2` for every
node, then the closed discs of radius `ρ` in these coordinates fit the necks with the gluing
parameters `τ`, the marks staying at `y (inr k)`. -/
theorem RadiusTwoDiscs.neckDiscs_mul {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ} (hZ : C.RadiusTwoDiscs Z y)
    (hdet : ∀ e, (Z e).det ≠ 0) {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hσ : ∀ e, ‖σ e‖ + ρ ≤ 2) (hτ : ∀ f, ‖τ f‖ < ρ ^ 2) :
    C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1])
      (Sum.elim (fun e ↦ Z e *ᵥ ![σ e, 1]) fun k ↦ y (.inr k)) τ fun _ ↦ ρ := by
  refine ⟨fun e ↦ by rw [det_mul_fin_two_of_one_zero_one]; exact hdet e, fun _ ↦ hρ, hτ,
    fun e q hq hne ↦ ?_, fun e e' hee he v hv hle ↦ ?_⟩
  · refine (Z e).lt_norm_adjugate_mul_mulVec_of_det_ne_zero hρ.le (hσ e) fun u hu ↦ ?_
    rcases q with e' | k
    · exact hZ.pairwise_disjoint e e' (fun h ↦ hne (by rw [h])) hq.symm u _ hu
        (by linarith [hσ e'])
    · exact hZ.mark_notMem e k hq u hu
  · refine (Z e').lt_norm_adjugate_mul_mulVec_of_det_ne_zero hρ.le (hσ e') fun u' hu' h0 ↦ hv ?_
    obtain ⟨w, hw, hw0⟩ := (Z e).exists_det_of_mulVec_eq_zero_of_norm_le hρ.le hle
    have hw2 : ‖w‖ ≤ 2 := (norm_le_norm_add_norm_sub' w (σ e)).trans (by linarith [hσ e])
    exact eq_zero_of_det_ne_zero_of_det_eq_zero
      (hZ.pairwise_disjoint e' e (fun h ↦ hee (by rw [h])) he.symm u' w hu' hw2) h0 hw0

variable {C} in
/-- **Disjoint discs of radius `2` fit the necks at `τ = 0`.** For invertible matrices `Z e`,
`TreeCurve.RadiusTwoDiscs` gives `TreeCurve.NeckDiscs` with gluing parameters `0` and radii `2`,
the flag point of each branch `e` being `Z e *ᵥ ![0, 1]` and the marks `y (inr k)`. -/
theorem RadiusTwoDiscs.neckDiscs {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ} (hZ : C.RadiusTwoDiscs Z y)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    C.NeckDiscs Z (Sum.elim (fun e ↦ Z e *ᵥ ![0, 1]) fun k ↦ y (.inr k)) 0 fun _ ↦ 2 := by
  simpa [← one_fin_two] using
    hZ.neckDiscs_mul hdet (σ := 0) (τ := 0) two_pos (by simp) (by simp)

variable {C} in
/-- **Discs of radius `2` that fit the necks at `τ = 0` are disjoint and free of marks.**
`TreeCurve.NeckDiscs` with gluing parameters `0` and radii `2`, the flag point of each branch `e`
being `Z e *ᵥ ![0, 1]` and the marks `y (inr k)`, gives `TreeCurve.RadiusTwoDiscs`. Two
different branches with the same source lie over different nodes, since the tree has no loops. -/
theorem NeckDiscs.radiusTwoDiscs {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    (h : C.NeckDiscs Z (Sum.elim (fun e ↦ Z e *ᵥ ![0, 1]) fun k ↦ y (.inr k)) 0 fun _ ↦ 2) :
    C.RadiusTwoDiscs Z y := by
  refine ⟨fun e e' hne he u u' hu hu' ↦ ?_, fun e k hk u hu ↦ ?_⟩
  · have hf : e.1 ≠ e'.1 := fst_ne_fst_of_src_eq C.isTree.isAcyclic hne <|
      (Marking.fst_specialPoint_inl C.marking e).symm.trans
        (he.trans (Marking.fst_specialPoint_inl C.marking e'))
    have hd := norm_pos_iff.2 (h.det_ne_zero e)
    have hd' := h.det_ne_zero e'
    have hv : 2 * ‖((Z e').adjugate *ᵥ (Z e *ᵥ ![u, 1])) 1‖ <
        1 * ‖((Z e').adjugate *ᵥ (Z e *ᵥ ![u, 1])) 0‖ := by
      rw [one_mul]
      refine h.lt_norm_of_norm_le e e' hf he _ (fun h0 ↦ ?_) ?_
      · have := congrArg (fun v ↦ ((Z e).adjugate *ᵥ v) 1) h0
        simp only [adjugate_mulVec_mulVec, Pi.smul_apply, smul_eq_mul, cons_val_one,
          cons_val_zero, mulVec_zero, Pi.zero_apply, mul_one] at this
        exact h.det_ne_zero e this
      · simp only [adjugate_mulVec_mulVec, Pi.smul_apply, smul_eq_mul, cons_val_zero,
          cons_val_one, norm_mul, mul_one]
        nlinarith
    refine det_ne_zero_of_norm_mulVec_lt_of_le (A := (Z e').adjugate) (c := 2) (d := 1) hv ?_ ?_
    · simp only [adjugate_mulVec_mulVec, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
        norm_mul, mul_one, one_mul]
      nlinarith [norm_pos_iff.2 hd']
    · rw [adjugate_mulVec_mulVec]
      simpa using hd'
  · have hne : (.inr k : C.Flag × Bool ⊕ (K ⊕ M)) ≠ .inl e := Sum.inr_ne_inl
    have hd := h.det_ne_zero e
    have h' := det_ne_zero_of_norm_mulVec_lt_of_le (A := (Z e).adjugate) (c := 2) (d := 1)
      (v := y (.inr k)) (w := Z e *ᵥ ![u, 1]) (by simpa using h.lt_norm e (.inr k) hk hne)
      (by simp only [adjugate_mulVec_mulVec, Pi.smul_apply, smul_eq_mul, cons_val_zero,
        cons_val_one, norm_mul, mul_one, one_mul]; nlinarith [norm_pos_iff.2 hd])
      (by rw [adjugate_mulVec_mulVec]; simpa using hd)
    rwa [det_of_swap, neg_ne_zero] at h'

variable {C} in
/-- **Discs of radius `1` around the moved nodes, at one regluing parameter.** Let the matrices
`Z e` be invertible and satisfy `TreeCurve.RadiusTwoDiscs` with the coordinates `y`, let
`‖σ e‖ < 1` and `‖τ f‖ < 1`, and let the closed disc of radius `2` at each branch miss the point
`x j` of each mark `inr j` of its component. Then the closed discs of radius `1` in the moved
coordinates `Z e * !![1, σ e; 0, 1]` fit the necks with the gluing parameters `τ`, the flag
points at `Z e *ᵥ ![σ e, 1]` and the marks at `TreeCurve.reglueMarks y x`. -/
theorem RadiusTwoDiscs.neckDiscs_reglue {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ} (hZ : C.RadiusTwoDiscs Z y)
    (hdet : ∀ e, (Z e).det ≠ 0) {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ}
    {x : M → Fin 2 → ℂ} (hσ : ∀ e, ‖σ e‖ < 1) (hτ : ∀ f, ‖τ f‖ < 1)
    (hx : ∀ (e : (serreGraph C.data).E) (j : M),
      (C.marking.specialPoint (.inr (.inr j))).1 = (C.marking.specialPoint (.inl e)).1 →
        ∀ u : ℂ, ‖u‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], x j]).det ≠ 0) :
    C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1])
      (Sum.elim (fun e ↦ Z e *ᵥ ![σ e, 1]) (C.reglueMarks y x)) τ fun _ ↦ 1 := by
  have hZ' : C.RadiusTwoDiscs Z (Sum.elim (fun f ↦ y (.inl f)) (C.reglueMarks y x)) :=
    ⟨hZ.pairwise_disjoint, fun e k hk u hu ↦ by
      rcases k with k | j
      · simpa using hZ.mark_notMem e (.inl k) hk u hu
      · simpa using hx e j hk u hu⟩
  exact hZ'.neckDiscs_mul hdet one_pos (fun e ↦ by linarith [hσ e]) (by simpa using hτ)

/-- The condition on the marks `inr j`: the closed disc of radius `2` at each branch misses the
mark `inr j` of its component. It holds near `x₀` if it holds at `x₀`. -/
private theorem eventually_det_ne_zero_marks [Finite M]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (x₀ : M → Fin 2 → ℂ)
    (h : ∀ (e : (serreGraph C.data).E) (j : M),
      (C.marking.specialPoint (.inr (.inr j))).1 = (C.marking.specialPoint (.inl e)).1 →
        ∀ u : ℂ, ‖u‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], x₀ j]).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, ∀ (e : (serreGraph C.data).E) (j : M),
      (C.marking.specialPoint (.inr (.inr j))).1 = (C.marking.specialPoint (.inl e)).1 →
        ∀ u : ℂ, ‖u‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], x j]).det ≠ 0 := by
  refine eventually_all.2 fun e ↦ eventually_all.2 fun j ↦ ?_
  by_cases hj : (C.marking.specialPoint (.inr (.inr j))).1 = (C.marking.specialPoint (.inl e)).1
  · have hK : IsCompact (closedBall (0 : ℂ) 2) := isCompact_closedBall 0 2
    have hdet : ∀ a b : Fin 2 → ℂ, (of ![a, b]).det = a 0 * b 1 - a 1 * b 0 := fun a b ↦ by
      simp [det_fin_two]
    have hc : Continuous fun z : (M → Fin 2 → ℂ) × ℂ ↦ (of ![Z e *ᵥ ![z.2, 1], z.1 j]).det := by
      simp only [hdet]
      fun_prop
    have hP : ∀ u ∈ closedBall (0 : ℂ) 2, ∀ᶠ z : (M → Fin 2 → ℂ) × ℂ in 𝓝 (x₀, u),
        (of ![Z e *ᵥ ![z.2, 1], z.1 j]).det ≠ 0 := fun u hu ↦
      (isOpen_ne_fun hc continuous_const).mem_nhds (h e j hj u (mem_closedBall_zero_iff.1 hu))
    filter_upwards [hK.eventually_forall_of_forall_eventually
      (P := fun (x : M → Fin 2 → ℂ) (u : ℂ) ↦ (of ![Z e *ᵥ ![u, 1], x j]).det ≠ 0) hP]
      with x hx _ u hu
    exact hx u (mem_closedBall_zero_iff.2 hu)
  · exact Eventually.of_forall fun _ h ↦ absurd h hj

/-- **Discs of radius `1` around the moved nodes.** Let the matrices `Z e` be invertible, and let
the closed discs of radius `2` in the coordinates `Z e` be pairwise disjoint on each component
and miss the marks of their components (`TreeCurve.RadiusTwoDiscs`). Then for
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, the discs of radius `1` fit the
necks in the moved coordinates `Z e * !![1, σ e; 0, 1]`, with the flag points at
`Z e *ᵥ ![σ e, 1]` and the marks at `TreeCurve.reglueMarks y x`. -/
theorem eventually_neckDiscs_reglue [Finite M]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (hdet : ∀ e, (Z e).det ≠ 0)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (hZ : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      C.NeckDiscs (fun e ↦ Z e * !![1, p.1.1 e; 0, 1])
        (Sum.elim (fun e ↦ Z e *ᵥ ![p.1.1 e, 1]) (C.reglueMarks y p.2)) p.1.2 (fun _ ↦ 1) := by
  set p₀ : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) :=
    (0, fun j ↦ y (.inr (.inr j)))
  have hσ : ∀ᶠ p in 𝓝 p₀, ∀ e, ‖p.1.1 e‖ < 1 :=
    ((continuous_fst.comp continuous_fst).tendsto p₀).eventually
      (Pi.eventually_forall_norm_lt one_pos)
  have hτ : ∀ᶠ p in 𝓝 p₀, ∀ f, ‖p.1.2 f‖ < 1 :=
    ((continuous_snd.comp continuous_fst).tendsto p₀).eventually
      (Pi.eventually_forall_norm_lt one_pos)
  have hx : ∀ᶠ p in 𝓝 p₀, ∀ (e : (serreGraph C.data).E) (j : M),
      (C.marking.specialPoint (.inr (.inr j))).1 = (C.marking.specialPoint (.inl e)).1 →
        ∀ u : ℂ, ‖u‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], p.2 j]).det ≠ 0 :=
    (continuous_snd.tendsto' p₀ _ rfl).eventually
      (C.eventually_det_ne_zero_marks (Z := Z) _ fun e j ↦ hZ.mark_notMem e (.inr j))
  filter_upwards [hσ, hτ, hx] with p hσ hτ hx
  exact hZ.neckDiscs_reglue hdet hσ hτ hx

end TreeCurve

end SymplecticGeometry.StableCurve

end
