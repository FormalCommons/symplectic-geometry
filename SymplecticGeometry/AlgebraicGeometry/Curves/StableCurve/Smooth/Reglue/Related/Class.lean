/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl

/-!
# Points of one class with the same image are related by the plumbing

Let `C` be a tree of spheres with matrices `Z e` of Möbius coordinates at the branches `e` of its
nodes, node positions `σ` and gluing parameters `τ`, and write `Ẑ e = Z e * !![1, σ e; 0, 1]` and
`T v v'` for the transition matrix of the branch matrices of the `Ẑ e` from the component `v'` to
the component `v`. Suppose that the radii `1` fit the necks of these coordinates
(`TreeCurve.NeckDiscs`). The condition of the plumbed domain
`TreeCurve.regluePlumbedDomain Z σ τ v` is that of the points off the necks `TreeCurve.offNecks`
of radius `1`, so a nonzero vector of the plumbed domain gives a point off the necks
(`TreeCurve.mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain`), and conversely
(`TreeCurve.mk_ofHomogeneous_mem_offNecks_iff`).

Let `v` and `v'` lie in one class of the curve smoothed at the nodes with `τ f ≠ 0`, that is, let
every node that the path from `v` to `v'` crosses be glued (`FlagPairData.contractClass_eq_iff`).
If two different points, `w` in the plumbed domain of `v` and `w'` in that of `v'`, have the same
image `T v v' *ᵥ w'` and `w` on `v`, then they lie on the two ends of a branch `e` over a glued
node and are related by the plumbing at `e`
(`TreeCurve.NeckDiscs.exists_regluePlumbingRel_of_det_eq_zero`). The branch comes from
`TreeCurve.NeckDiscs.eq_or_exists_mul_eq_of_ofHomogeneous_eq` of
`Smooth/Plumbing/Smoothing/Incl.lean`, which gives the equation `a 0 * a' 0 = τ e.1 * a 1 * a' 1`
for the coordinates `a`, `a'` of the two points at `e` and at its reverse. The plumbed domain
makes `a 0` and `a' 0` nonzero, hence `a 1` and `a' 1` too, and the ratios `u = a 0 / a 1`,
`u' = a' 0 / a' 1` have `u * u' = τ e.1` and norms greater than `‖τ e.1‖`, so both have norm less
than `1`. So at a glued node, for points of the plumbed domains, the plumbing relation is that
equation (`TreeCurve.regluePlumbingRel_iff_mul_eq`). No condition on the nodes that stay is
needed.

The same reading identifies the fibres of the map `TreeCurve.smoothingIncl` into the smoothed
tree on the plumbed domains, when the vectors of the flag points are `Z e *ᵥ ![σ e, 1]`: two
different points have the same image exactly when they are related by the plumbing at a branch
from the component of one to that of the other
(`TreeCurve.NeckDiscs.smoothingIncl_mk_eq_smoothingIncl_mk_iff`). This translates the three cases
of `TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`: equal points are excluded; the two
flag points of a node that stays, at their vectors, are the points related at that node
(`TreeCurve.regluePlumbingRel_iff_of_eq_zero`); and the equation across a glued node is the
relation there.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.regluePlumbingRel_iff_mul_eq`: at a glued node, the
  plumbing relation of two points of the plumbed domains is the equation
  `a 0 * a' 0 = τ e.1 * a 1 * a' 1` of their coordinates.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.exists_regluePlumbingRel_of_det_eq_zero`:
  within one class, two different points of the plumbed domains with the same image are related
  by the plumbing at a branch over a glued node.
* `TreeCurve.NeckDiscs.smoothingIncl_mk_eq_smoothingIncl_mk_iff`: two different points of the
  plumbed domains have the same image in the smoothed tree exactly when they are related by the
  plumbing.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} {C : TreeCurve (K ⊕ M)}
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
  {τ : C.Flag → ℂ}

/-- A nonzero point `w` of the plumbed domain of `v` gives a point off the necks of radius `1`
for the coordinates `Z e * !![1, σ e; 0, 1]`. -/
theorem mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain {v : C.V} {w : Fin 2 → ℂ}
    (hw : w ∈ C.regluePlumbedDomain Z σ τ v) (hw₀ : w ≠ 0) :
    (⟨v, OnePoint.ofHomogeneous w⟩ : Σ _ : C.V, OnePoint ℂ) ∈
      C.offNecks (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (fun _ ↦ 1) := by
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀
  rw [mem_offNecks_iff]
  intro e he hev
  rw [one_mul, hcw, ← branchCoord_def]
  exact C.mem_regluePlumbedDomain_iff.1 (C.smul_mem_regluePlumbedDomain hc hw) e
    ((serreGraph_src e).symm.trans ((Marking.fst_specialPoint_inl _ e).symm.trans hev)) he

/-- **The plumbed domain is the set of points off the necks.** A nonzero vector `w` lies in the
plumbed domain of `v` exactly when the point `⟨v, ofHomogeneous w⟩` lies off the necks of
radius `1` for the coordinates `Z e * !![1, σ e; 0, 1]`. -/
theorem mk_ofHomogeneous_mem_offNecks_iff {v : C.V} {w : Fin 2 → ℂ} (hw₀ : w ≠ 0) :
    (⟨v, OnePoint.ofHomogeneous w⟩ : Σ _ : C.V, OnePoint ℂ) ∈
        C.offNecks (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (fun _ ↦ 1) ↔
      w ∈ C.regluePlumbedDomain Z σ τ v := by
  refine ⟨fun h ↦ ?_, fun h ↦ C.mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain h hw₀⟩
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀
  have hcw' : c • w ∈ C.regluePlumbedDomain Z σ τ v := by
    refine C.mem_regluePlumbedDomain_iff.2 fun e he hτ ↦ ?_
    have := mem_offNecks_iff.1 h e hτ
      (((Marking.fst_specialPoint_inl _ e).trans (serreGraph_src e)).trans he)
    rwa [one_mul, hcw, ← branchCoord_def] at this
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
    C.smul_mem_regluePlumbedDomain (inv_ne_zero hc) hcw'

/-- **The plumbing relation across a glued node.** Let `e` be a branch over a node with
`τ e.1 ≠ 0`, and `w`, `w'` points of the plumbed domains of its source and of its target.
Then `w` and `w'` are related by the plumbing at `e` exactly when their coordinates `a` at `e`
and `a'` at its reverse satisfy `a 0 * a' 0 = τ e.1 * a 1 * a' 1`: the plumbed domains make
`a 0` and `a' 0` nonzero, and the affine coordinates `a 0 / a 1` and `a' 0 / a' 1`, of norms
greater than `‖τ e.1‖` and with product `τ e.1`, both have norm less than `1`. -/
theorem regluePlumbingRel_iff_mul_eq {e : (serreGraph C.data).E} (hτ : τ e.1 ≠ 0)
    {w w' : Fin 2 → ℂ} (hw : w ∈ C.regluePlumbedDomain Z σ τ ((serreGraph C.data).src e))
    (hw' : w' ∈ C.regluePlumbedDomain Z σ τ ((serreGraph C.data).tgt e)) :
    C.RegluePlumbingRel Z σ τ e w w' ↔
      C.branchCoord Z σ e w 0 * C.branchCoord Z σ ((serreGraph C.data).rev e) w' 0 =
        τ e.1 * C.branchCoord Z σ e w 1 * C.branchCoord Z σ ((serreGraph C.data).rev e) w' 1 := by
  have hev : (flagPoint C.data e).1 = (serreGraph C.data).src e := (serreGraph_src e).symm
  have hev' : (flagPoint C.data ((serreGraph C.data).rev e)).1 = (serreGraph C.data).tgt e :=
    (serreGraph_src _).symm.trans (SerreGraph.src_rev _ e)
  have hτ' : τ ((serreGraph C.data).rev e).1 ≠ 0 := by rwa [serreGraph_rev_fst]
  have ha0 := C.ne_zero_of_mem_regluePlumbedDomain hw hev hτ
  have ha0' := C.ne_zero_of_mem_regluePlumbedDomain hw' hev' hτ'
  have hu := fun h₁ ↦ C.lt_norm_branchAffineCoord_of_mem_regluePlumbedDomain hw hev hτ h₁
  have hu' := fun h₁ ↦ C.lt_norm_branchAffineCoord_of_mem_regluePlumbedDomain hw' hev' hτ' h₁
  rw [serreGraph_rev_fst] at hu'
  simp only [regluePlumbingRel_iff, branchAffineCoord_def] at hu hu' ⊢
  -- Write `a`, `a'` for the coordinates of `w`, `w'` at `e` and at its reverse.
  generalize C.branchCoord Z σ e w = a at *
  generalize C.branchCoord Z σ ((serreGraph C.data).rev e) w' = a' at *
  refine ⟨fun ⟨ha1, ha1', _, _, hmul, _⟩ ↦ ?_, fun hrel ↦ ?_⟩
  · field_simp at hmul
    linear_combination hmul
  have hprod : τ e.1 * a 1 * a' 1 ≠ 0 := hrel ▸ mul_ne_zero ha0 ha0'
  have ha1 : a 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have ha1' : a' 1 ≠ 0 := right_ne_zero_of_mul hprod
  have hmul : a 0 / a 1 * (a' 0 / a' 1) = τ e.1 := by
    field_simp
    linear_combination hrel
  have hn : ‖a 0 / a 1‖ * ‖a' 0 / a' 1‖ = ‖τ e.1‖ := by rw [← norm_mul, hmul]
  have ht0 : 0 < ‖τ e.1‖ := norm_pos_iff.2 hτ
  have h₀ := hu ha1
  have h₀' := hu' ha1'
  refine ⟨ha1, ha1', ?_, ?_, hmul, fun h0 ↦ (hτ h0).elim⟩ <;> nlinarith

/-- **Points of one class with the same image are related by the plumbing.** Let the radii `1`
fit the coordinates `Z e * !![1, σ e; 0, 1]`, vectors `y` of the special points and the gluing
parameters `τ`. Let every node crossed by the path from `v` to `v'` be glued, and let `w` in the
plumbed domain of `v` and `w'` in that of `v'` be nonzero, and different points: `v ≠ v'`, or
`w` and `w'` not proportional. If the transition matrix `T v v'` of the branch matrices sends
`w'` to a multiple of `w`, then there is a branch `e` from `v` to `v'` over a glued node at which
`w` and `w'` are related by the plumbing. -/
theorem NeckDiscs.exists_regluePlumbingRel_of_det_eq_zero
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    (h : C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1]) y τ (fun _ ↦ 1)) {v v' : C.V}
    (hvv' : ∀ e, (serreGraph C.data).Crosses v v' e → τ e.1 ≠ 0) {w w' : Fin 2 → ℂ}
    (hw : w ∈ C.regluePlumbedDomain Z σ τ v) (hw' : w' ∈ C.regluePlumbedDomain Z σ τ v')
    (hw₀ : w ≠ 0) (hw₀' : w' ≠ 0) (hne : v ≠ v' ∨ (Matrix.of ![w, w']).det ≠ 0)
    (hdet : (Matrix.of ![C.transitionMatrix
      (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) v v' *ᵥ w', w]).det = 0) :
    ∃ e : (serreGraph C.data).E, (serreGraph C.data).src e = v ∧
      (serreGraph C.data).tgt e = v' ∧ τ e.1 ≠ 0 ∧ C.RegluePlumbingRel Z σ τ e w w' := by
  set Z' : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ := fun e ↦ Z e * !![1, σ e; 0, 1]
  have hcl : C.data.contractClass {f | τ f ≠ 0} v = C.data.contractClass {f | τ f ≠ 0} v' :=
    (FlagPairData.contractClass_eq_iff C.isTree).2 hvv'
  have hT := C.det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq h.det_ne_zero
    (fun _ hf ↦ hf) hcl
  have hTw' : C.transitionMatrix (C.branchMatrix Z' τ) v v' *ᵥ w' ≠ 0 :=
    fun h0 ↦ hw₀' (eq_zero_of_mulVec_eq_zero hT h0)
  -- The two points have the same image on `v`.
  have heq : OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z' τ) v v *ᵥ
        OnePoint.toHomogeneous (OnePoint.ofHomogeneous w)) =
      OnePoint.ofHomogeneous (C.transitionMatrix (C.branchMatrix Z' τ) v v' *ᵥ
        OnePoint.toHomogeneous (OnePoint.ofHomogeneous w')) := by
    rw [OnePoint.ofHomogeneous_mulVec_toHomogeneous_ofHomogeneous _ hw₀,
      OnePoint.ofHomogeneous_mulVec_toHomogeneous_ofHomogeneous _ hw₀', C.transitionMatrix_self,
      one_mulVec]
    exact ((OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hTw' hw₀).2 hdet).symm
  rcases h.eq_or_exists_mul_eq_of_ofHomogeneous_eq
      (C.mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain hw hw₀)
      (C.mk_ofHomogeneous_mem_offNecks_of_mem_regluePlumbedDomain hw' hw₀') rfl hcl heq with
    hpq | ⟨e, hτ, hs, ht, hrel⟩
  · -- Equal points are excluded.
    obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.1 hpq
    refine ((hne.resolve_left (not_not.2 rfl)) ?_).elim
    exact (OnePoint.ofHomogeneous_eq_ofHomogeneous_iff hw₀ hw₀').1 (eq_of_heq hz)
  dsimp only at hs ht hrel
  subst hs ht
  refine ⟨e, rfl, rfl, hτ, (C.regluePlumbingRel_iff_mul_eq hτ hw hw').2 ?_⟩
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀
  obtain ⟨c', hc', hcw'⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀'
  rw [hcw, hcw'] at hrel
  simp only [Z', ← branchCoord_def, branchCoord_smul, Pi.smul_apply, smul_eq_mul] at hrel
  apply mul_left_cancel₀ (mul_ne_zero hc hc')
  linear_combination hrel

/-- **The fibres of the map into the smoothed tree on the plumbed domains.** Let the radii `1`
fit the coordinates `Z e * !![1, σ e; 0, 1]`, nonzero vectors `y` of the special points and the
gluing parameters `τ`, with the vector `Z e *ᵥ ![σ e, 1]` at the flag point of each branch `e`.
Let `w` in the plumbed domain of `v` and `w'` in that of `v'` be nonzero and give different points.
They have the same image under the map `TreeCurve.smoothingIncl` into the smoothed tree exactly
when, at some branch `e` from `v` to `v'`, they are related by the plumbing. -/
theorem NeckDiscs.smoothingIncl_mk_eq_smoothingIncl_mk_iff
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    (hr : C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1]) y τ (fun _ ↦ 1))
    {h : ∃ r, C.NeckDiscs (fun e ↦ Z e * !![1, σ e; 0, 1]) y τ r}
    {hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q}
    (hy0 : ∀ p, y p ≠ 0) (hyZ : ∀ e, y (.inl e) = Z e *ᵥ ![σ e, 1]) {v v' : C.V}
    {w w' : Fin 2 → ℂ} (hw : w ∈ C.regluePlumbedDomain Z σ τ v)
    (hw' : w' ∈ C.regluePlumbedDomain Z σ τ v') (hw₀ : w ≠ 0) (hw₀' : w' ≠ 0)
    (hne : (⟨v, OnePoint.ofHomogeneous w⟩ : Σ _ : C.V, OnePoint ℂ) ≠
      ⟨v', OnePoint.ofHomogeneous w'⟩) :
    C.smoothingIncl τ h hy ⟨v, OnePoint.ofHomogeneous w⟩ =
        C.smoothingIncl τ h hy ⟨v', OnePoint.ofHomogeneous w'⟩ ↔
      ∃ e : (serreGraph C.data).E, (serreGraph C.data).src e = v ∧
        (serreGraph C.data).src ((serreGraph C.data).rev e) = v' ∧
          C.RegluePlumbingRel Z σ τ e w w' := by
  have hZ (e : (serreGraph C.data).E) : (Z e).det ≠ 0 := by
    simpa [Matrix.det_mul, Matrix.det_fin_two_of] using hr.det_ne_zero e
  -- The flag point of `e` at its vector is the point `⟨u, ofHomogeneous x⟩` exactly when `u` is
  -- the source of `e` and `x` is proportional to `Z e *ᵥ ![σ e, 1]`.
  have hflag (e : (serreGraph C.data).E) {u : C.V} {x : Fin 2 → ℂ} (hx : x ≠ 0) :
      (⟨u, OnePoint.ofHomogeneous x⟩ : Σ _ : C.V, OnePoint ℂ) =
          ⟨(C.marking.specialPoint (.inl e)).1, OnePoint.ofHomogeneous (y (.inl e))⟩ ↔
        (serreGraph C.data).src e = u ∧ (Matrix.of ![Z e *ᵥ ![σ e, 1], x]).det = 0 := by
    rw [Sigma.mk.inj_iff, heq_iff_eq, Marking.fst_specialPoint_inl, eq_comm (a := u),
      eq_comm (a := OnePoint.ofHomogeneous x),
      OnePoint.ofHomogeneous_eq_ofHomogeneous_iff (hy0 _) hx, hyZ]
  have hp := (C.mk_ofHomogeneous_mem_offNecks_iff hw₀).2 hw
  have hq := (C.mk_ofHomogeneous_mem_offNecks_iff hw₀').2 hw'
  obtain ⟨c, hc, hcw⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀
  obtain ⟨c', hc', hcw'⟩ := OnePoint.exists_toHomogeneous_ofHomogeneous_eq_smul hw₀'
  rw [hr.smoothingIncl_eq_smoothingIncl_iff hy0 hp hq, hcw, hcw']
  simp only [← branchCoord_def, branchCoord_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, fun ⟨e, hs, hs', hrel⟩ ↦ ?_⟩
  · rintro (heq | ⟨f, s, hf, hpf, hqf⟩ | ⟨e, hτ, hs, ht, hrel⟩)
    · exact (hne heq).elim
    · -- The two flag points of a node that stays are related there.
      obtain ⟨hs, hd⟩ := (hflag (f, s) hw₀).1 hpf
      obtain ⟨hs', hd'⟩ := (hflag (f, !s) hw₀').1 hqf
      refine ⟨(f, s), hs, hs', (C.regluePlumbingRel_iff_of_eq_zero hf (hZ _) (hZ _)).2
        ⟨⟨hw₀, hd⟩, hw₀', hd'⟩⟩
    · -- Across a glued node, the equation of the coordinates is the plumbing relation.
      subst hs ht
      refine ⟨e, rfl, SerreGraph.src_rev _ e, (C.regluePlumbingRel_iff_mul_eq hτ hw hw').2 ?_⟩
      apply mul_left_cancel₀ (mul_ne_zero hc hc')
      linear_combination hrel
  rcases eq_or_ne (τ e.1) 0 with hτ | hτ
  · -- At a node that stays, the two points are its flag points at their vectors.
    obtain ⟨⟨-, hd⟩, -, hd'⟩ := (C.regluePlumbingRel_iff_of_eq_zero hτ (hZ _) (hZ _)).1 hrel
    exact .inr (.inl ⟨e.1, e.2, hτ, (hflag e hw₀).2 ⟨hs, hd⟩,
      (hflag ((serreGraph C.data).rev e) hw₀').2 ⟨hs', hd'⟩⟩)
  · -- Across a glued node, the plumbing relation gives the equation of the coordinates.
    subst hs hs'
    rw [SerreGraph.src_rev] at hw'
    have := (C.regluePlumbingRel_iff_mul_eq hτ hw hw').1 hrel
    refine .inr (.inr ⟨e, hτ, rfl, SerreGraph.src_rev _ e, ?_⟩)
    linear_combination c * c' * this

end TreeCurve

end SymplecticGeometry.StableCurve

end
