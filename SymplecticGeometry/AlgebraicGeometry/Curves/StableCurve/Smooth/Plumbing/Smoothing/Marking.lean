/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl

/-!
# Smoothing a tree of spheres with other marks

Let `C` be a tree of spheres, `τ` gluing parameters that radii fit in the centred coordinates
`C.centeredCoord` and with the vectors `C.specialVector`, and `m` a marking of `C.data` by labels
`L'` whose points lie off the square-root cores (`TreeCurve.offSqrtCores`). This file compares
the two ways of carrying `m` to the smoothing, after Pardon's §C.1 [Pardon2016] and
McDuff–Salamon's Appendix D [McDuffSalamon2012].

* The images of the points of `m` under `TreeCurve.smoothingNormalizationMap` form a marking of
  `C.smoothing τ h hy` (`TreeCurve.smoothingMarking`): off the square-root cores the map into the
  smoothed tree is injective (`TreeCurve.injOn_smoothingIncl`) and misses the flag points
  (`TreeCurve.NeckDiscs.smoothingNormalizationMap_notMem_flagPointSet`), and the points of a
  marking are not flag points of `C`, so none of them is a flag point of a node that the smoothing
  keeps.
* Radii fit the necks of the marked tree `C.withMarking m` at `τ`
  (`TreeCurve.exists_neckDiscs_withMarking`): at a node `f`, any radius strictly between
  `√‖τ f‖` and the radius of `C` that is close enough to `√‖τ f‖` keeps the discs off the points
  of `m`, since these lie outside the disc of radius `√‖τ f‖`, and, when `τ f = 0`, are not the
  flag points.
* Smoothing `C.withMarking m` at `τ` gives `C.smoothing τ h hy` with the marking
  `TreeCurve.smoothingMarking`, by the identity on each class
  (`TreeCurve.smoothingWithMarkingIso`, `TreeCurve.smoothingWithMarkingIso_mk`). The two smoothings
  have the same classes, nodes and positions of the flag points, and a mark of the first sits at
  the image of its point under the Möbius transformation of its component
  (`TreeCurve.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint`).
  It sends the image of a point under `TreeCurve.smoothingNormalizationMap` of the marked tree to
  its image under that of `C` (`TreeCurve.smoothingWithMarkingIso_smoothingNormalizationMap`).

The marks of `C` itself lie off the square-root cores as soon as radii fit the necks
(`TreeCurve.NeckDiscs.marking_point_mem_offSqrtCores`), and `TreeCurve.smoothingNormalizationMap`
sends them to the marks of the smoothed tree (`TreeCurve.smoothingNormalizationMap_marking_point`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMarking`: the marking of the smoothed tree
  by the images of the points of `m`.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingWithMarkingIso`: the isomorphism from the
  smoothing of the marked tree onto the smoothed tree with that marking.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_neckDiscs_withMarking`: radii that fit the
  necks of the marked tree.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingWithMarkingIso_mk`: the isomorphism is the
  identity on each class.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingWithMarkingIso_smoothingNormalizationMap`:
  it commutes with the maps from the normalization of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.marking_point_mem_offSqrtCores`: the marks
  lie off the square-root cores.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Filter Topology TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L L' : Type*} (C : TreeCurve L) (m : Marking C.data L')

/-- The special vectors of the marked tree at the flag points are those of `C`. -/
@[simp]
theorem specialVector_withMarking_inl (e : C.Flag × Bool) :
    (C.withMarking m).specialVector (.inl e) = C.specialVector (.inl e) := by
  rw [specialVector_def, specialVector_def, Marking.specialPoint_inl, Marking.specialPoint_inl]

/-- The special vectors of the marked tree at the marks are the homogeneous coordinates of the
points of `m`. -/
@[simp]
theorem specialVector_withMarking_inr (l : L') :
    (C.withMarking m).specialVector (.inr l) = OnePoint.toHomogeneous (m.point l).2 := by
  rw [specialVector_def, Marking.specialPoint_inr]

variable {C m}

/-- A point of a marking is not a flag point of a node that the smoothing keeps. -/
theorem marking_point_notMem_zeroFlagPoints (τ : C.Flag → ℂ) (l : L') :
    m.point l ∉ C.zeroFlagPoints C.specialVector τ := by
  intro hl
  obtain ⟨e, -, he⟩ := mem_zeroFlagPoints_iff.1 hl
  refine m.point_notMem_flagPointSet l ?_
  rw [he, ofHomogeneous_specialVector, Marking.specialPoint_inl, flagPointSet_eq_range]
  exact ⟨e, rfl⟩

/-- The Möbius transformation of a component onto its class does not see the marks. -/
@[simp]
theorem smoothingMoebius_withMarking (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (τ : C.Flag → ℂ) (u : C.V) :
    (C.withMarking m).smoothingMoebius Z τ u = C.smoothingMoebius Z τ u := by
  simp only [smoothingMoebius_def, transitionMatrix_def, branchMatrix_withMarking]

/-- The positions of the flag points on their classes do not see the marks. -/
@[simp]
theorem smoothingPoint_withMarking_inl (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (τ : C.Flag → ℂ) (e : C.Flag × Bool) :
    (C.withMarking m).smoothingPoint Z (C.withMarking m).specialVector τ (.inl e) =
      C.smoothingPoint Z C.specialVector τ (.inl e) := by
  simp only [smoothingPoint_def, Marking.specialPoint_inl, transitionMatrix_def,
    branchMatrix_withMarking]
  rw [specialVector_withMarking_inl]

/-! ### The marks of the tree -/

variable (C) in
/-- **The marks lie off the square-root cores.** If radii fit the necks of `C` with its vectors
`C.specialVector`, then each mark of `C` lies off the square-root cores of `τ` in the coordinates
`Z`: at a branch over a node `f` of its component it lies outside the closed disc of radius
`r f`, which contains the disc of radius `√‖τ f‖`. -/
theorem NeckDiscs.marking_point_mem_offSqrtCores
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {τ : C.Flag → ℂ} {r : C.Flag → ℝ}
    (h : C.NeckDiscs Z C.specialVector τ r) (l : L) :
    C.marking.point l ∈ C.offSqrtCores Z τ := by
  rw [mem_offSqrtCores_iff]
  intro e _ hu
  have hlt := h.lt_norm e (.inr l) (by rw [Marking.specialPoint_inr]; exact hu.symm)
    Sum.inr_ne_inl
  rw [specialVector_def, Marking.specialPoint_inr] at hlt
  have hr := h.pos e.1
  have hτ := h.norm_lt_sq e.1
  set a := ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous (C.marking.point l).2) 0‖
  set b := ‖((Z e).adjugate *ᵥ OnePoint.toHomogeneous (C.marking.point l).2) 1‖
  calc ‖τ e.1‖ * b ^ 2 ≤ r e.1 ^ 2 * b ^ 2 := by gcongr
    _ = (r e.1 * b) ^ 2 := by ring
    _ < a ^ 2 := by gcongr

variable (C) in
/-- **The marks of the smoothed tree are the images of the marks.** The map
`TreeCurve.smoothingNormalizationMap` sends the mark of a label of `C` to the mark of the same
label of the smoothed tree, for gluing data with the vectors `C.specialVector`. -/
theorem smoothingNormalizationMap_marking_point
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (τ : C.Flag → ℂ)
    (h : ∃ r, C.NeckDiscs Z C.specialVector τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![C.specialVector p, C.specialVector q]).det = 0 → p = q) (l : L) :
    C.smoothingNormalizationMap τ h hy (C.marking.point l) =
      (C.smoothing τ h hy).marking.point l := by
  refine Sigma.ext (by rw [fst_smoothingNormalizationMap, fst_marking_point_smoothing])
    (heq_of_eq ?_)
  rw [snd_smoothingNormalizationMap, snd_marking_point_smoothing,
    ← C.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ h.choose_spec.det_ne_zero
      (C.specialVector_ne_zero (.inr l)), ofHomogeneous_specialVector, Marking.specialPoint_inr]

/-! ### The marking of the smoothed tree -/

section Marking

variable (τ : C.Flag → ℂ) (h : ∃ r, C.NeckDiscs C.centeredCoord C.specialVector τ r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![C.specialVector p, C.specialVector q]).det = 0 → p = q)

/-- **The marking of the smoothed tree by the images of the points of `m`.** For a marking `m`
of `C.data` off the square-root cores of `τ` in the centred coordinates, the mark `l` of the
smoothed tree `C.smoothing τ h hy` is the image of `m.point l` under
`TreeCurve.smoothingNormalizationMap`. -/
def smoothingMarking (hm : ∀ l, m.point l ∈ C.offSqrtCores C.centeredCoord τ) :
    Marking (C.smoothing τ h hy).data L' where
  point l := C.smoothingNormalizationMap τ h hy (m.point l)
  point_injective l l' hl := m.point_injective <|
    injOn_smoothingIncl (h := h) (hy := hy) C.specialVector_ne_zero
      ⟨hm l, marking_point_notMem_zeroFlagPoints τ l⟩
      ⟨hm l', marking_point_notMem_zeroFlagPoints τ l'⟩
      (by rw [smoothingIncl_def, smoothingIncl_def]; exact congrArg _ hl)
  point_notMem_flagPointSet l :=
    h.choose_spec.smoothingNormalizationMap_notMem_flagPointSet C.specialVector_ne_zero
      ⟨h.choose_spec.offSqrtCores_subset_offNecks (hm l),
        marking_point_notMem_zeroFlagPoints τ l⟩

/-- The mark `l` of `TreeCurve.smoothingMarking` is the image of `m.point l`. -/
@[simp]
theorem smoothingMarking_point (hm : ∀ l, m.point l ∈ C.offSqrtCores C.centeredCoord τ)
    (l : L') :
    (smoothingMarking τ h hy hm).point l = C.smoothingNormalizationMap τ h hy (m.point l) := by
  rw [smoothingMarking]

end Marking

/-! ### Radii that fit the necks of the marked tree -/

/-- Off the square-root core of a node, a point that is not the flag point lies outside the disc
of radius `√‖τ e.1‖` at its branch `e`, in the centred coordinate. -/
private theorem sqrt_mul_lt_of_mem_offSqrtCores {τ : C.Flag → ℂ} {p : Σ _ : C.V, OnePoint ℂ}
    (hp : p ∈ C.offSqrtCores C.centeredCoord τ) (hpf : p ∉ flagPointSet C.data)
    {e : C.Flag × Bool} (he : (flagPoint C.data e).1 = p.1) :
    √‖τ e.1‖ * ‖((C.centeredCoord e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 1‖ <
      ‖((C.centeredCoord e).adjugate *ᵥ OnePoint.toHomogeneous p.2) 0‖ := by
  by_cases hτ : τ e.1 = 0
  · rw [hτ, norm_zero, Real.sqrt_zero, zero_mul, norm_pos_iff, centeredCoord_def]
    intro h0
    refine hpf ?_
    have hz := OnePoint.adjugate_centeredMatrix_mulVec_toHomogeneous_zero_eq_zero_iff.1 h0
    rw [show p = flagPoint C.data e from Sigma.ext he.symm (heq_of_eq hz),
      flagPointSet_eq_range]
    exact ⟨e, rfl⟩
  · have hlt := (mem_offSqrtCores_iff.1 hp) e hτ (by rw [Marking.specialPoint_inl, he])
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rwa [mul_pow, Real.sq_sqrt (norm_nonneg _)]

variable (m) in
/-- **Radii that fit the necks of the marked tree.** If radii fit the necks of `C` at `τ` in the
centred coordinates and the points of a finite marking `m` lie off the square-root cores, then
radii fit the necks of `C.withMarking m` at `τ`, in its centred coordinates and with its
vectors. At each node, take a radius above `√‖τ f‖`, at most the radius of `C`, and close enough
to `√‖τ f‖` that the discs miss the points of `m`. -/
theorem exists_neckDiscs_withMarking [Finite L'] {τ : C.Flag → ℂ}
    (h : ∃ r, C.NeckDiscs C.centeredCoord C.specialVector τ r)
    (hm : ∀ l, m.point l ∈ C.offSqrtCores C.centeredCoord τ) :
    ∃ r, (C.withMarking m).NeckDiscs (C.withMarking m).centeredCoord
      (C.withMarking m).specialVector τ r := by
  rw [centeredCoord_withMarking]
  obtain ⟨r, hr⟩ := h
  have key (f : C.Flag) : ∀ᶠ s in 𝓝[>] √‖τ f‖, √‖τ f‖ < s ∧ s < r f ∧
      ∀ (b : Bool) (l : L'), (flagPoint C.data (f, b)).1 = (m.point l).1 →
        s * ‖((C.centeredCoord (f, b)).adjugate *ᵥ OnePoint.toHomogeneous (m.point l).2) 1‖ <
          ‖((C.centeredCoord (f, b)).adjugate *ᵥ OnePoint.toHomogeneous (m.point l).2) 0‖ := by
    refine (eventually_mem_nhdsWithin (s := Set.Ioi _)).and ((eventually_of_mem
      (Ioo_mem_nhdsGT ((Real.sqrt_lt' (hr.pos f)).2 (hr.norm_lt_sq f))) fun s hs ↦ hs.2).and ?_)
    refine eventually_all.2 fun b ↦ eventually_all.2 fun l ↦ ?_
    by_cases hb : (flagPoint C.data (f, b)).1 = (m.point l).1
    · have hlt := sqrt_mul_lt_of_mem_offSqrtCores (hm l) (m.point_notMem_flagPointSet l) hb
      exact nhdsWithin_le_nhds (((continuous_id.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const hlt).mono fun s hs _ ↦ hs)
    · exact Eventually.of_forall fun s h' ↦ (hb h').elim
  choose r' hr' using fun f ↦ (key f).exists
  have hpos (f : C.Flag) : 0 < r' f := (Real.sqrt_nonneg _).trans_lt (hr' f).1
  have hle (f : C.Flag) : r' f ≤ r f := (hr' f).2.1.le
  refine ⟨r', ⟨C.det_centeredCoord_ne_zero, hpos, fun f ↦ ?_, fun e q hq hne ↦ ?_,
    fun e e' hf he v hv hv' ↦ ?_⟩⟩
  · exact (Real.sqrt_lt' (hpos f)).1 (hr' f).1
  · rw [Marking.specialPoint_inl] at hq
    obtain e' | l := q
    · rw [specialVector_withMarking_inl]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hle e.1) (norm_nonneg _))
        (hr.lt_norm e (.inl e') ?_ fun h' ↦ hne (congrArg Sum.inl (Sum.inl_injective h')))
      rw [Marking.specialPoint_inl, Marking.specialPoint_inl]
      exact (congrArg Sigma.fst (Marking.specialPoint_inl _ e')).symm.trans hq
    · rw [specialVector_withMarking_inr]
      rw [Marking.specialPoint_inr] at hq
      exact (hr' e.1).2.2 e.2 l hq.symm
  · rw [Marking.specialPoint_inl, Marking.specialPoint_inl] at he
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hle e'.1) (norm_nonneg _))
      (hr.lt_norm_of_norm_le e e' hf (by rw [Marking.specialPoint_inl,
        Marking.specialPoint_inl, he]) v hv
        (hv'.trans (mul_le_mul_of_nonneg_right (hle e.1) (norm_nonneg _))))

/-! ### Smoothing the marked tree -/

section Iso

variable (τ : C.Flag → ℂ) (h : ∃ r, C.NeckDiscs C.centeredCoord C.specialVector τ r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![C.specialVector p, C.specialVector q]).det = 0 → p = q)
  (h' : ∃ r, (C.withMarking m).NeckDiscs (C.withMarking m).centeredCoord
    (C.withMarking m).specialVector τ r)
  (hy' : ∀ p q, (m.specialPoint p).1 = (m.specialPoint q).1 →
    (Matrix.of ![(C.withMarking m).specialVector p, (C.withMarking m).specialVector q]).det = 0 →
      p = q)
  (hm : ∀ l, m.point l ∈ C.offSqrtCores C.centeredCoord τ)

/-- **Smoothing the marked tree is marking the smoothed tree.** For a marking `m` of `C.data` off
the square-root cores of `τ`, the smoothing of the marked tree `C.withMarking m` at `τ`, in its
centred coordinates and with its vectors, is isomorphic to the smoothed tree `C.smoothing τ h hy`
with the marking `TreeCurve.smoothingMarking` by the images of the points of `m`, by the identity
on each class (`TreeCurve.smoothingWithMarkingIso_mk`). -/
def smoothingWithMarkingIso :
    ((C.withMarking m).smoothing τ h' hy').Iso
      ((C.smoothing τ h hy).withMarking (smoothingMarking τ h hy hm)) :=
  Iso.ofComponentEquiv
    (((C.withMarking m).smoothingComponentEquiv τ h' hy').trans
      (C.smoothingComponentEquiv τ h hy).symm)
    (((C.withMarking m).smoothingNodeEquiv τ h' hy').trans (C.smoothingNodeEquiv τ h hy).symm)
    fun p ↦ by
      obtain ⟨f, b⟩ | l := p
      · rw [specialPoint_smoothing, Sum.map_inl, Marking.specialPoint_inl,
          ← Marking.specialPoint_inl (C.smoothing τ h hy).marking, specialPoint_smoothing]
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, smoothingSpecialPointIndex_inl,
          Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
          Marking.specialPoint_inl, centeredCoord_withMarking]
        rw [smoothingPoint_withMarking_inl]
      · rw [specialPoint_smoothing, Sum.map_inr, Marking.specialPoint_inr, smoothingMarking_point,
          smoothingNormalizationMap_def, smoothingSpecialPointIndex_inr,
          ← (C.withMarking m).smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ
            (C.withMarking m).det_centeredCoord_ne_zero ((C.withMarking m).specialVector_ne_zero _),
          ofHomogeneous_specialVector, smoothingMoebius_withMarking]
        simp

/-- `TreeCurve.smoothingWithMarkingIso` sends the point `z` of the class of a component `v` to
the point `z` of the class of `v`. -/
@[simp]
theorem smoothingWithMarkingIso_mk (v : C.V) (z : OnePoint ℂ) :
    smoothingWithMarkingIso τ h hy h' hy' hm
        ⟨((C.withMarking m).smoothingComponentEquiv τ h' hy').symm
          (C.data.contractClass _ v), z⟩ =
      ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v), z⟩ := by
  rw [smoothingWithMarkingIso, Iso.ofComponentEquiv_apply]
  simp

/-- `TreeCurve.smoothingWithMarkingIso` sends the image of a point under the map
`TreeCurve.smoothingNormalizationMap` of the marked tree to its image under that of `C`. -/
@[simp]
theorem smoothingWithMarkingIso_smoothingNormalizationMap (p : Σ _ : C.V, OnePoint ℂ) :
    smoothingWithMarkingIso τ h hy h' hy' hm
        ((C.withMarking m).smoothingNormalizationMap τ h' hy' p) =
      C.smoothingNormalizationMap τ h hy p := by
  rw [smoothingNormalizationMap_def, smoothingNormalizationMap_def, smoothingMoebius_withMarking]
  -- The Möbius transformations of the two sides are taken in the coordinates of the marked tree
  -- and of `C`, which agree (`centeredCoord_withMarking`).
  convert smoothingWithMarkingIso_mk τ h hy h' hy' hm p.1 _ using 4
  exact (C.centeredCoord_withMarking m).symm

end Iso

end TreeCurve

end SymplecticGeometry.StableCurve

end
