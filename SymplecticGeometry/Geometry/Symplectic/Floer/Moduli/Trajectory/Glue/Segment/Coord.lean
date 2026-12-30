/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Coord
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Segment.Param
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Restrict

/-!
# The coordinate of a class of the segment of a trajectory domain

Let `D` be a trajectory domain with break parameters `a` and node parameters `t`, and let
`E = D.segment k k' hk` be its segment between the punctures `k < k'`, with the break parameters
`D.segmentParam k k' hk a` and the node parameters `t` (`Glue/Segment/Param.lean`). The gluing
parameters of `E` are those of `D` at the same nodes (`TrajectoryDomain.glueParam_segment`), so the
classes of `E` are the classes of `D` of the components of `E`
(`TrajectoryDomain.segmentContractClassEquiv`, from
`TauCeti.NodalGluing.FlagPairData.restrictContractClassEquiv`). This file compares the data of
`Glue/Coord.lean` on a class `c` of `E` with those on the corresponding class of `D`.

**The runs.** The cylinder `j` of `E` is the cylinder `k + j` of `D`, so it lies in `c` exactly
when the cylinder `k + j` of `D` lies in the class of `c`
(`TrajectoryDomain.mem_glueRun_segmentContractClassEquiv_iff`). When `k` and `k'` survive the
gluing, the segment is a union of classes, so every cylinder of that class of `D` is a cylinder
`k + j` of `E` (`TrajectoryDomain.exists_mem_glueRun_segment_of_mem_glueRun`): the run of the
class in `D` is the run of `c` shifted up by `k`, with first and last indices
`TrajectoryDomain.val_glueRunStart_segmentContractClassEquiv` and
`TrajectoryDomain.val_glueRunEnd_segmentContractClassEquiv`.

**The shifts.** The shifts of `Glue/Coord.lean` depend only on the parameters `a l` of the breaks
inside the run, and the break `j` of `E` has the parameter `a (k + j)`. So the shift of the
cylinder `j` of `E` is that of the cylinder `k + j` of `D` (`TrajectoryDomain.glueShift_segment`);
on a class with no cylinder both shifts are `0`.

**The coordinates.** The two smoothings read a class in the coordinates of two base components:
that of `c` in `E` and that of the class in `D`. The Möbius transformation of `D` at the base
component of `c` carries the first coordinate to the second
(`TreeCurve.smoothingRestrictMoebius_smul_smoothingMoebius_smul`, in
`Smooth/Plumbing/Smoothing/Restrict.lean`). On a class with cylinders, the change of coordinate
`TrajectoryDomain.glueCoord` of `c` in `E` is this Möbius transformation followed by the change of
coordinate of the class in `D` (`TrajectoryDomain.glueCoord_segment_smul`): both end in the
coordinate of the glued cylinder, with the same shift of its first cylinder. On a class with no
cylinder both changes of coordinate are the identity
(`TrajectoryDomain.glueCoord_of_glueRun_eq_empty`),
and the class of `D` has no cylinder either
(`TrajectoryDomain.nonempty_glueRun_segmentContractClassEquiv_iff`), so the two coordinates of
such a class differ by that Möbius transformation.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.segmentContractClassEquiv`: the classes of the
  segment, as classes of `D` of the components of the segment.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.mem_glueRun_segmentContractClassEquiv_iff` and
  `SymplecticGeometry.Floer.TrajectoryDomain.exists_mem_glueRun_segment_of_mem_glueRun`: the run of
  the class of `D` is the run of the class of the segment shifted by `k`.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueShift_segment`: the shifts of the segment are
  those of `D` at the shifted indices.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueCoord_segment_smul`: the change of coordinate of a
  class of the segment is the change of base component followed by that of the class of `D`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Finset TauCeti NodalGluing SymplecticGeometry.StableCurve

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {k k' : Fin (D.length + 2)}

/-! ### The classes of the segment -/

/-- The classes of the segment at node parameters `τ'` equal to those of `D`, as classes of `D`;
stated for a variable `τ'` so that the equation can be substituted. -/
private def segmentContractClassEquivAux (hk : k < k') {τ : D.Flag → ℂ}
    (τ' : (D.segment k k' hk).Flag → ℂ) (hτ : τ' = τ ∘ Subtype.val) :
    (D.segment k k' hk).data.ContractClass {f | τ' f ≠ 0} ≃
      D.data.contractClass {f | τ f ≠ 0} '' D.segmentSet k k' := by
  subst hτ
  exact FlagPairData.restrictContractClassEquiv D.data {f | τ f ≠ 0} _ (D.isConvex_segmentSet hk)

private theorem segmentContractClassEquivAux_contractClass (hk : k < k') {τ : D.Flag → ℂ}
    (τ' : (D.segment k k' hk).Flag → ℂ) (hτ : τ' = τ ∘ Subtype.val) (u : (D.segment k k' hk).V) :
    segmentContractClassEquivAux hk τ' hτ ((D.segment k k' hk).data.contractClass _ u) =
      ⟨D.data.contractClass _ u.val, mem_image_of_mem _ u.property⟩ := by
  subst hτ
  exact FlagPairData.restrictContractClassEquiv_contractClass _ u

variable (hk : k < k') (a : Fin D.length → ℝ) (t : D.Flag → ℂ)

/-- **The classes of the segment.** The classes of the segment between `k` and `k'`, smoothed at
its gluing parameters for the break parameters `segmentParam` and the node parameters `t`, are the
classes of `D`, smoothed at its gluing parameters, of the components of the segment: the class of
a component in the segment corresponds to its class in `D`. -/
def segmentContractClassEquiv :
    (D.segment k k' hk).data.ContractClass
        {f | (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) f ≠ 0} ≃
      D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k' :=
  segmentContractClassEquivAux hk _ (glueParam_segment hk a t)

/-- The equivalence `segmentContractClassEquiv` sends the class of a component in the segment to
its class in `D`. -/
@[simp]
theorem segmentContractClassEquiv_contractClass (u : (D.segment k k' hk).V) :
    D.segmentContractClassEquiv hk a t ((D.segment k k' hk).data.contractClass _ u) =
      ⟨D.data.contractClass _ u.val, mem_image_of_mem _ u.property⟩ :=
  segmentContractClassEquivAux_contractClass hk _ _ u

/-! ### The runs -/

variable {hk a t}

/-- **The runs of the segment and of `D`.** The cylinder `k + j` of `D` lies in the class of `D`
corresponding to a class `c` of the segment exactly when the cylinder `j` of the segment lies
in `c`. -/
theorem mem_glueRun_segmentContractClassEquiv_iff
    {c : (D.segment k k' hk).data.ContractClass
      {f | (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) f ≠ 0}}
    {j : Fin ((D.segment k k' hk).length + 1)} :
    ⟨k + j, D.val_add_lt_of_lt_length_segment hk j.isLt⟩ ∈
        D.glueRun a t (D.segmentContractClassEquiv hk a t c).val ↔
      j ∈ (D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c := by
  obtain ⟨u, rfl⟩ := FlagPairData.contractClass_surjective _ _ c
  rw [mem_glueRun_iff, mem_glueRun_iff, ← (D.segmentContractClassEquiv hk a t).injective.eq_iff,
    segmentContractClassEquiv_contractClass, segmentContractClassEquiv_contractClass,
    Subtype.mk.injEq, cylinders_segment]

/-- **The run of the class of `D` lies in the segment.** If the punctures `k` and `k'` survive the
gluing, every cylinder `i` of `D` in the class corresponding to a class `c` of the segment is the
cylinder `k + j` of `D` for a cylinder `j` of the segment in `c`. -/
theorem exists_mem_glueRun_segment_of_mem_glueRun (hks : PunctureSurvives a k)
    (hks' : PunctureSurvives a k')
    {c : (D.segment k k' hk).data.ContractClass
      {f | (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) f ≠ 0}}
    {i : Fin (D.length + 1)} (hi : i ∈ D.glueRun a t (D.segmentContractClassEquiv hk a t c).val) :
    ∃ j ∈ (D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c,
      (k : ℕ) + j = i := by
  have hmem : D.cylinders i ∈
      D.data.contractClass {f | D.glueParam a t f ≠ 0} ⁻¹'
        (D.data.contractClass {f | D.glueParam a t f ≠ 0} '' D.segmentSet k k') := by
    rw [Set.mem_preimage,mem_glueRun_iff.1 hi]
    exact (D.segmentContractClassEquiv hk a t c).property
  rw [FlagPairData.contractClass_preimage_image fun f hf ↦
    fst_mem_segmentSet_iff_of_glueParam_ne_zero hks hks' hf, cylinders_mem_segmentSet_iff] at hmem
  have hj : (i : ℕ) - k < (D.segment k k' hk).length + 1 := by
    have := Fin.lt_def.1 hk
    rw [length_segment]
    lia
  refine ⟨⟨i - k, hj⟩, mem_glueRun_segmentContractClassEquiv_iff.1 ?_, by simp only; lia⟩
  convert hi using 1
  ext
  simp only
  lia

/-- A class of the segment has a cylinder exactly when the corresponding class of `D` has one,
if the punctures `k` and `k'` survive the gluing. -/
theorem nonempty_glueRun_segmentContractClassEquiv_iff (hks : PunctureSurvives a k)
    (hks' : PunctureSurvives a k')
    {c : (D.segment k k' hk).data.ContractClass
      {f | (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) f ≠ 0}} :
    (D.glueRun a t (D.segmentContractClassEquiv hk a t c).val).Nonempty ↔
      ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c).Nonempty := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨_, mem_glueRun_segmentContractClassEquiv_iff.2 hj⟩⟩
  obtain ⟨j, hj, -⟩ := exists_mem_glueRun_segment_of_mem_glueRun hks hks' hi
  exact ⟨j, hj⟩

/-- **The first index of the run.** If the punctures `k` and `k'` survive the gluing, the first
index of the run of the class of `D` corresponding to a class `c` of the segment with a cylinder is
`k` plus the first index of the run of `c`. -/
theorem val_glueRunStart_segmentContractClassEquiv (hks : PunctureSurvives a k)
    (hks' : PunctureSurvives a k')
    {c : (D.segment k k' hk).data.ContractClass
      {f | (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) f ≠ 0}}
    (h : ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c).Nonempty) :
    (D.glueRunStart a t (D.segmentContractClassEquiv hk a t c).val : ℕ) =
      k + (D.segment k k' hk).glueRunStart (D.segmentParam k k' hk a) (t ∘ Subtype.val) c := by
  have hD := mem_glueRun_segmentContractClassEquiv_iff.2 (glueRunStart_mem h)
  obtain ⟨j, hj, hji⟩ := exists_mem_glueRun_segment_of_mem_glueRun hks hks'
    (glueRunStart_mem ⟨_, hD⟩)
  have h₁ := Fin.le_def.1 (glueRunStart_le hD)
  have h₂ := Fin.le_def.1 (glueRunStart_le hj)
  simp only at h₁
  lia

/-- **The last index of the run.** If the punctures `k` and `k'` survive the gluing, the last
index of the run of the class of `D` corresponding to a class `c` of the segment with a cylinder is
`k` plus the last index of the run of `c`. -/
theorem val_glueRunEnd_segmentContractClassEquiv (hks : PunctureSurvives a k)
    (hks' : PunctureSurvives a k')
    {c : (D.segment k k' hk).data.ContractClass
      {f | (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) f ≠ 0}}
    (h : ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c).Nonempty) :
    (D.glueRunEnd a t (D.segmentContractClassEquiv hk a t c).val : ℕ) =
      k + (D.segment k k' hk).glueRunEnd (D.segmentParam k k' hk a) (t ∘ Subtype.val) c := by
  have hD := mem_glueRun_segmentContractClassEquiv_iff.2 (glueRunEnd_mem h)
  obtain ⟨j, hj, hji⟩ := exists_mem_glueRun_segment_of_mem_glueRun hks hks'
    (glueRunEnd_mem ⟨_, hD⟩)
  have h₁ := Fin.le_def.1 (le_glueRunEnd hD)
  have h₂ := Fin.le_def.1 (le_glueRunEnd hj)
  simp only at h₁
  lia

/-! ### The shifts -/

/-- The sum of `-log` of the parameters of the breaks `l` of the segment with `m ≤ l < m'` is the
sum over the breaks `l` of `D` with `k + m ≤ l < k + m'`. -/
private theorem sum_log_segmentParam {m m' : Fin ((D.segment k k' hk).length + 1)}
    {i i' : Fin (D.length + 1)} (hi : (i : ℕ) = k + m) (hi' : (i' : ℕ) = k + m') :
    ∑ l : Fin (D.segment k k' hk).length with m ≤ l.castSucc ∧ l.castSucc < m',
        Real.log (D.segmentParam k k' hk a l) =
      ∑ l : Fin D.length with i ≤ l.castSucc ∧ l.castSucc < i', Real.log (a l) := by
  refine Finset.sum_nbij (fun l ↦ ⟨k + l, D.val_add_lt_length_of_lt_length_segment hk l.isLt⟩)
    (fun l hl ↦ ?_) (fun l _ l' _ h ↦ ?_) (fun l hl ↦ ?_) fun l _ ↦ by rw [segmentParam_apply]
  · simp only [Finset.mem_univ, true_and, Finset.mem_filter, Fin.le_def, Fin.lt_def,
      Fin.val_castSucc] at hl ⊢
    lia
  · simp only [Fin.mk.injEq] at h
    exact Fin.ext (by lia)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.lt_def, Fin.val_castSucc] at hl
    refine ⟨⟨l - k, by lia⟩, ?_, Fin.ext (by simp only; lia)⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.lt_def, Fin.val_castSucc]
    lia

/-- **The shifts of the segment.** If the punctures `k` and `k'` survive the gluing, on a class
`c` of the segment the shift of the cylinder `j` of the segment is the shift of the cylinder
`k + j` of `D` in the corresponding class of `D`. -/
theorem glueShift_segment (hks : PunctureSurvives a k) (hks' : PunctureSurvives a k')
    {c : (D.segment k k' hk).data.ContractClass
      {f | (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) f ≠ 0}}
    (j : Fin ((D.segment k k' hk).length + 1)) :
    (D.segment k k' hk).glueShift (D.segmentParam k k' hk a) (t ∘ Subtype.val) c j =
      D.glueShift a t (D.segmentContractClassEquiv hk a t c).val
        ⟨k + j, D.val_add_lt_of_lt_length_segment hk j.isLt⟩ := by
  obtain h | h := Finset.eq_empty_or_nonempty
    ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c)
  · -- With no cylinder in either class, both shifts are `0`.
    have h' : D.glueRun a t (D.segmentContractClassEquiv hk a t c).val = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty,
        nonempty_glueRun_segmentContractClassEquiv_iff hks hks', Finset.not_nonempty_iff_eq_empty]
      exact h
    rw [glueShift_of_glueRun_eq_empty h, glueShift_of_glueRun_eq_empty h']
  have hend := val_glueRunEnd_segmentContractClassEquiv hks hks' h
  have hd (m : Fin ((D.segment k k' hk).length + 1)) := sum_log_segmentParam (a := a)
    (i := ⟨k + m, D.val_add_lt_of_lt_length_segment hk m.isLt⟩) rfl hend
  -- The runs correspond under `j ↦ k + j`.
  have hinj : ∀ m ∈ ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c),
      ∀ m' ∈ ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c),
        (⟨k + m, D.val_add_lt_of_lt_length_segment hk m.isLt⟩ : Fin (D.length + 1)) =
          ⟨k + m', D.val_add_lt_of_lt_length_segment hk m'.isLt⟩ → m = m' := fun m _ m' _ h' ↦ by
    simp only [Fin.mk.injEq] at h'
    exact Fin.ext (by lia)
  have hsurj : ∀ i ∈ D.glueRun a t (D.segmentContractClassEquiv hk a t c).val, ∃ m ∈
      ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c),
        (⟨k + m, D.val_add_lt_of_lt_length_segment hk m.isLt⟩ : Fin (D.length + 1)) = i :=
    fun i hi ↦ by
      obtain ⟨m, hm, hmi⟩ := exists_mem_glueRun_segment_of_mem_glueRun hks hks' hi
      exact ⟨m, hm, Fin.ext hmi⟩
  have hi : ∀ m ∈ ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c),
      (⟨k + m, D.val_add_lt_of_lt_length_segment hk m.isLt⟩ : Fin (D.length + 1)) ∈
        D.glueRun a t (D.segmentContractClassEquiv hk a t c).val :=
    fun m hm ↦ mem_glueRun_segmentContractClassEquiv_iff.2 hm
  rw [glueShift_def, glueShift_def, hd j, Finset.card_nbij _ hi hinj hsurj]
  congr 2
  exact Finset.sum_nbij _ hi hinj hsurj fun m _ ↦ congrArg Neg.neg (hd m)

/-! ### The change of coordinate -/

/-- The Möbius transformation of `D` at the base component of the class of `u` in the segment,
after the Möbius transformation of `u` in the segment, is the Möbius transformation of `u` in `D`;
stated for node parameters `τ'` of the segment equal to those of `D`, so that the equation can be
substituted. -/
private theorem smoothingMoebius_contractBase_smul_smoothingMoebius_smul (hk : k < k')
    {τ : D.Flag → ℂ} (τ' : (D.segment k k' hk).Flag → ℂ) (hτ : τ' = τ ∘ Subtype.val)
    (u : (D.segment k k' hk).V) (z : OnePoint ℂ) :
    D.smoothingMoebius D.centeredCoord τ
        ((D.segment k k' hk).data.contractBase {f | τ' f ≠ 0}
          ((D.segment k k' hk).data.contractClass _ u)).val •
        ((D.segment k k' hk).smoothingMoebius (D.segment k k' hk).centeredCoord τ' u • z) =
      D.smoothingMoebius D.centeredCoord τ u.val • z := by
  subst hτ
  have := TreeCurve.smoothingRestrictMoebius_smul_smoothingMoebius_smul (C := D.toTreeCurve)
    (Z := D.centeredCoord) (τ := τ) (D.isConvex_segmentSet hk)
    ⟨_, D.cylinders_castPred_mem_segmentSet hk⟩ (D.segmentMarking hk) D.det_centeredCoord_ne_zero
    u z
  rw [← TreeCurve.centeredCoord_restrict, TreeCurve.smoothingRestrictMoebius_def] at this
  exact this

/-- **The change of coordinate of a class of the segment.** If the punctures `k` and `k'` survive
the gluing, on a class `c` of the segment with a cylinder, the change of coordinate
`TrajectoryDomain.glueCoord` of `c` in the segment is the Möbius transformation of `D` at the base
component of `c` in the segment, from the coordinate of that base component to that of the base
component of the corresponding class of `D`, followed by the change of coordinate of that class in
`D`. -/
theorem glueCoord_segment_smul (hks : PunctureSurvives a k) (hks' : PunctureSurvives a k')
    {c : (D.segment k k' hk).data.ContractClass
      {f | (D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val) f ≠ 0}}
    (h : ((D.segment k k' hk).glueRun (D.segmentParam k k' hk a) (t ∘ Subtype.val) c).Nonempty)
    (z : OnePoint ℂ) :
    (D.segment k k' hk).glueCoord (D.segmentParam k k' hk a) (t ∘ Subtype.val) c • z =
      D.glueCoord a t (D.segmentContractClassEquiv hk a t c).val •
        (D.smoothingMoebius D.centeredCoord (D.glueParam a t)
          ((D.segment k k' hk).data.contractBase _ c).val • z) := by
  set j := (D.segment k k' hk).glueRunStart (D.segmentParam k k' hk a) (t ∘ Subtype.val) c
  have hj := glueRunStart_mem h
  have hD := mem_glueRun_segmentContractClassEquiv_iff.2 hj
  have hstart : D.glueRunStart a t (D.segmentContractClassEquiv hk a t c).val =
      ⟨k + j, D.val_add_lt_of_lt_length_segment hk j.isLt⟩ :=
    Fin.ext (val_glueRunStart_segmentContractClassEquiv hks hks' h)
  have key := smoothingMoebius_contractBase_smul_smoothingMoebius_smul hk _
    (glueParam_segment hk a t) ((D.segment k k' hk).cylinders j)
    (((D.segment k k' hk).smoothingMoebius (D.segment k k' hk).centeredCoord
      ((D.segment k k' hk).glueParam (D.segmentParam k k' hk a) (t ∘ Subtype.val))
      ((D.segment k k' hk).cylinders j))⁻¹ • z)
  rw [mem_glueRun_iff.1 hj, smul_inv_smul, cylinders_segment] at key
  rw [glueCoord_of_nonempty h, glueCoord_of_nonempty ⟨_, hD⟩, hstart, glueShift_segment hks hks',
    mul_smul, mul_smul, key, inv_smul_smul]

end TrajectoryDomain

end SymplecticGeometry.Floer

end
