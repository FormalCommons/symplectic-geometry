/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Incl
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Punctures

/-!
# The punctures of the glued trajectory domain that come from punctures of `D`

Let `D` be a trajectory domain and `D.glue a t h ha` the glued trajectory domain of
`Glue/Basic.lean`, for parameters `a ≥ 0` at the breaks and `t` at the nodes. The punctures of `D`
are indexed by `Fin (D.length + 2)` (`Trajectory/Punctures.lean`): the ends `0` and
`Fin.last _`, and in between the puncture `l + 1` at the break `l`. Gluing the break `l` with
`a l ≠ 0` replaces its puncture by a neck, so the punctures of `D` that survive the gluing are the
ends and the breaks with `a l = 0` (`TrajectoryDomain.PunctureSurvives`).

A surviving puncture `k ≤ D.length` of `D` is the point `0` of the cylinder `k`, so it becomes
the puncture at the start of the glued cylinder `TrajectoryDomain.glueCylinderIndex h ha k`, the
number of breaks `l < k` with `a l = 0`; the last puncture becomes the last puncture of the glued
domain. This is `TrajectoryDomain.gluePunctureIndex`. On surviving punctures it is strictly
monotone, and `TrajectoryDomain.glueIncl` sends each point of the normalization that represents a
surviving puncture to the puncture that it names. The representatives of the puncture of a glued
break are the flag points of its node, which lie in the necks
(`TrajectoryDomain.flagPoint_notMem_offNecks`), so a point off the necks whose image lies in the
punctured glued domain has its class in the punctured domain of `D`
(`TrajectoryDomain.mk_mem_punctured_of_glueIncl_mem_punctured`), the converse of
`TrajectoryDomain.glueIncl_mem_punctured`.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.PunctureSurvives`: the punctures of `D` that survive
  the gluing at the break parameters `a`.
* `SymplecticGeometry.Floer.TrajectoryDomain.gluePunctureIndex`: the puncture of the glued domain
  that a puncture of `D` becomes.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.val_gluePunctureIndex_of_ne_last` and
  `SymplecticGeometry.Floer.TrajectoryDomain.val_gluePunctureIndex_last`: the index as a number of
  unglued breaks.
* `SymplecticGeometry.Floer.TrajectoryDomain.strictMonoOn_gluePunctureIndex`: the map is strictly
  monotone on the surviving punctures.
* `SymplecticGeometry.Floer.TrajectoryDomain.val_gluePunctureIndex_le_glueCylinderIndex_iff` and
  `SymplecticGeometry.Floer.TrajectoryDomain.glueCylinderIndex_lt_val_gluePunctureIndex_iff`: a
  cylinder of `D` lies after or before a surviving puncture of `D` exactly when its glued
  cylinder lies after or before the image of that puncture.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_eq_puncture_gluePunctureIndex`: the map
  `glueIncl` sends the representatives of a surviving puncture of `D` to its puncture in the glued
  domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.mk_mem_punctured_of_glueIncl_mem_punctured`: a
  point off the necks that goes to the punctured glued domain lies in the punctured domain of `D`;
  so two points off the necks with the same image both lie in it or neither does
  (`SymplecticGeometry.Floer.TrajectoryDomain.mk_mem_punctured_iff_of_glueIncl_eq`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Finset TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

/-! ### The surviving punctures -/

section Survives

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ}

/-- **The punctures that survive the gluing.** The puncture `k` of `D` survives the gluing at the
break parameters `a` when it is not the puncture `l + 1` of a break `l` with `a l ≠ 0`: it is an
end of `D`, or the puncture of a break `l` with `a l = 0` (`punctureSurvives_iff`). -/
def PunctureSurvives (a : Fin D.length → ℝ) (k : Fin (D.length + 2)) : Prop :=
  ∀ l : Fin D.length, l.castSucc.succ = k → a l = 0

theorem punctureSurvives_def (k : Fin (D.length + 2)) :
    PunctureSurvives a k ↔ ∀ l : Fin D.length, l.castSucc.succ = k → a l = 0 :=
  Iff.rfl

/-- The first puncture survives the gluing. -/
@[simp]
theorem punctureSurvives_zero : PunctureSurvives a 0 := fun _ hl ↦
  (Fin.succ_ne_zero _ hl).elim

/-- The last puncture survives the gluing. -/
@[simp]
theorem punctureSurvives_last : PunctureSurvives a (Fin.last _) := fun _ hl ↦
  (Fin.castSucc_ne_last _ ((Fin.succ_castSucc _).symm.trans hl)).elim

/-- The puncture of the break `l` survives the gluing exactly when `a l = 0`. -/
@[simp]
theorem punctureSurvives_castSucc_succ_iff (l : Fin D.length) :
    PunctureSurvives a l.castSucc.succ ↔ a l = 0 :=
  ⟨fun h ↦ h l rfl, fun h _ hl' ↦ by rwa [Fin.castSucc_inj.1 (Fin.succ_inj.1 hl')]⟩

/-- **The surviving punctures** are the ends of `D` and the punctures of the breaks `l` with
`a l = 0`. -/
theorem punctureSurvives_iff (k : Fin (D.length + 2)) :
    PunctureSurvives a k ↔
      k = 0 ∨ k = Fin.last _ ∨ ∃ l : Fin D.length, l.castSucc.succ = k ∧ a l = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction k using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast i =>
      induction i using Fin.cases with
      | zero => exact .inl rfl
      | succ l => exact .inr (.inr ⟨l, Fin.succ_castSucc l, h l (Fin.succ_castSucc l)⟩)
  · rintro (rfl | rfl | ⟨l, rfl, hl⟩)
    exacts [punctureSurvives_zero, punctureSurvives_last,
      (punctureSurvives_castSucc_succ_iff l).2 hl]

end Survives

/-! ### The map of punctures -/

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (ha : 0 ≤ a)

/-- **The map of punctures of the glued domain.** The puncture of the glued domain that a puncture
`k` of `D` becomes, when it survives the gluing (`PunctureSurvives`): for `k ≤ D.length`, the
puncture at the start of the cylinder `glueCylinderIndex h ha k` of the glued domain that contains
the cylinder `k` of `D`, and the last puncture for the last puncture. -/
def gluePunctureIndex (k : Fin (D.length + 2)) : Fin ((D.glue a t h ha).length + 2) :=
  Fin.lastCases (Fin.last _) (fun i ↦ (glueCylinderIndex h ha i).castSucc) k

/-- The puncture `k ≤ D.length` goes to the puncture at the start of the glued cylinder that
contains the cylinder `k`. -/
@[simp]
theorem gluePunctureIndex_castSucc (i : Fin (D.length + 1)) :
    gluePunctureIndex h ha i.castSucc = (glueCylinderIndex h ha i).castSucc := by
  rw [gluePunctureIndex, Fin.lastCases_castSucc]

/-- The last puncture goes to the last puncture. -/
@[simp]
theorem gluePunctureIndex_last : gluePunctureIndex h ha (Fin.last _) = Fin.last _ := by
  rw [gluePunctureIndex, Fin.lastCases_last]

/-- The first puncture goes to the first puncture. -/
@[simp]
theorem gluePunctureIndex_zero : gluePunctureIndex h ha 0 = 0 := by
  rw [← Fin.castSucc_zero, gluePunctureIndex_castSucc, glueCylinderIndex_zero, Fin.castSucc_zero]

/-- **A surviving puncture at the end of a cylinder.** When the puncture `i + 1` survives the
gluing, it goes to the puncture at the end of the glued cylinder that contains the cylinder `i`. -/
theorem gluePunctureIndex_succ {i : Fin (D.length + 1)} (hi : PunctureSurvives a i.succ) :
    gluePunctureIndex h ha i.succ = (glueCylinderIndex h ha i).succ := by
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last, gluePunctureIndex_last, glueCylinderIndex_last, Fin.succ_last]
  | cast l =>
    rw [Fin.succ_castSucc]
    rw [gluePunctureIndex_castSucc, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      val_glueCylinderIndex_succ]
    simp [(punctureSurvives_castSucc_succ_iff l).1 hi]

/-- **The index of a surviving puncture**, for `k ≤ D.length`: the number of breaks `l < k`
with `a l = 0`. -/
theorem val_gluePunctureIndex_of_ne_last {k : Fin (D.length + 2)} (hk : k ≠ Fin.last _) :
    (gluePunctureIndex h ha k : ℕ) =
      #{l : Fin D.length | l.castSucc.castSucc < k ∧ a l = 0} := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hk
  rw [gluePunctureIndex_castSucc, Fin.val_castSucc, val_glueCylinderIndex]
  simp only [Fin.castSucc_lt_castSucc_iff]

/-- The index of the last puncture is one more than the number of breaks with `a l = 0`, the
length of the glued domain. -/
theorem val_gluePunctureIndex_last :
    (gluePunctureIndex h ha (Fin.last _) : ℕ) = #{l | a l = 0} + 1 := by
  rw [gluePunctureIndex_last, Fin.val_last, length_glue_eq_card]

/-- **The map of cylinders at a surviving puncture.** If the puncture `j` of `D`, at the start of
the cylinder `j`, survives the gluing, the cylinder `i` of `D` lies in a glued cylinder at or after
the one that contains the cylinder `j` exactly when `j ≤ i`. -/
theorem glueCylinderIndex_le_glueCylinderIndex_iff {j : Fin (D.length + 1)}
    (hj : PunctureSurvives a j.castSucc) (i : Fin (D.length + 1)) :
    glueCylinderIndex h ha j ≤ glueCylinderIndex h ha i ↔ j ≤ i := by
  refine ⟨fun hji ↦ ?_, fun hji ↦ monotone_glueCylinderIndex h ha hji⟩
  by_contra hij
  rw [not_le] at hij
  -- The cylinder `j` follows the break `l = j - 1`, which is not glued.
  induction j using Fin.cases with
  | zero => exact Fin.not_lt_zero _ hij
  | succ l =>
    rw [← Fin.succ_castSucc, punctureSurvives_castSucc_succ_iff] at hj
    have hmono := monotone_glueCylinderIndex h ha (Fin.le_castSucc_iff.2 hij)
    rw [Fin.le_def] at hji hmono
    rw [val_glueCylinderIndex_succ] at hji
    simp only [hj, ↓reduceIte] at hji
    omega

/-- **The map of punctures is strictly monotone on the surviving punctures**: the images of two
surviving punctures `k < k'` of `D` are in the same order. -/
theorem strictMonoOn_gluePunctureIndex :
    StrictMonoOn (gluePunctureIndex h ha) {k | PunctureSurvives a k} := by
  intro k _ k' hk' hkk'
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hkk')
  induction k' using Fin.lastCases with
  | last =>
    rw [gluePunctureIndex_castSucc, gluePunctureIndex_last]
    exact Fin.castSucc_lt_last _
  | cast i' =>
    rw [gluePunctureIndex_castSucc, gluePunctureIndex_castSucc, Fin.castSucc_lt_castSucc_iff,
      lt_iff_not_ge, glueCylinderIndex_le_glueCylinderIndex_iff h ha hk', not_le]
    exact Fin.castSucc_lt_castSucc_iff.1 hkk'

/-- The map of punctures is strictly monotone on the surviving punctures: for surviving punctures
`k < k'` of `D`, the image of `k` is below that of `k'`. -/
theorem gluePunctureIndex_lt_gluePunctureIndex {k k' : Fin (D.length + 2)}
    (hk : PunctureSurvives a k) (hk' : PunctureSurvives a k') (hkk' : k < k') :
    gluePunctureIndex h ha k < gluePunctureIndex h ha k' :=
  strictMonoOn_gluePunctureIndex h ha hk hk' hkk'

/-- A cylinder of `D` lies in a glued cylinder at or after the puncture that a surviving puncture
`k` of `D` becomes exactly when it lies at or after `k`. -/
theorem val_gluePunctureIndex_le_glueCylinderIndex_iff {k : Fin (D.length + 2)}
    (hk : PunctureSurvives a k) (i : Fin (D.length + 1)) :
    (gluePunctureIndex h ha k : ℕ) ≤ glueCylinderIndex h ha i ↔ (k : ℕ) ≤ i := by
  induction k using Fin.lastCases with
  | last =>
    rw [gluePunctureIndex_last, Fin.val_last, Fin.val_last]
    exact iff_of_false (by lia) (by lia)
  | cast j =>
    rw [gluePunctureIndex_castSucc, Fin.val_castSucc, Fin.val_castSucc, ← Fin.le_def,
      ← Fin.le_def, glueCylinderIndex_le_glueCylinderIndex_iff h ha hk]

/-- A cylinder of `D` lies in a glued cylinder before the puncture that a surviving puncture `k`
of `D` becomes exactly when it lies before `k`. -/
theorem glueCylinderIndex_lt_val_gluePunctureIndex_iff {k : Fin (D.length + 2)}
    (hk : PunctureSurvives a k) (i : Fin (D.length + 1)) :
    (glueCylinderIndex h ha i : ℕ) < gluePunctureIndex h ha k ↔ (i : ℕ) < k := by
  rw [← not_le, ← not_le, val_gluePunctureIndex_le_glueCylinderIndex_iff h ha hk]

/-! ### The map `glueIncl` at the punctures -/

/-- **The point `0` of a cylinder goes to a puncture.** The point `0` of the cylinder `i` of `D`
goes to the puncture of the glued domain that the puncture `i` of `D` names, the puncture at the
start of the glued cylinder that contains the cylinder `i`. -/
theorem glueIncl_cylinders_zero_eq_puncture (i : Fin (D.length + 1)) :
    glueIncl h ha ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ =
      (D.glue a t h ha).puncture (gluePunctureIndex h ha i.castSucc) := by
  rw [glueIncl_cylinders_coe, mul_zero, gluePunctureIndex_castSucc, puncture_castSucc]

/-- **The point `∞` of a cylinder goes to a puncture.** When the puncture `i + 1` of `D` survives
the gluing, the point `∞` of the cylinder `i` of `D` goes to the puncture of the glued domain that
it names, the puncture at the end of the glued cylinder that contains the cylinder `i`. -/
theorem glueIncl_cylinders_infty_eq_puncture {i : Fin (D.length + 1)}
    (hi : PunctureSurvives a i.succ) :
    glueIncl h ha ⟨D.cylinders i, ∞⟩ =
      (D.glue a t h ha).puncture (gluePunctureIndex h ha i.succ) := by
  rw [glueIncl_cylinders_infty, gluePunctureIndex_succ h ha hi, puncture_succ]

/-- **The representatives of a surviving puncture go to its image.** A point of the normalization
of `D` that represents a surviving puncture `k` of `D` goes to the puncture
`gluePunctureIndex h ha k` of the glued domain. -/
theorem glueIncl_eq_puncture_gluePunctureIndex {k : Fin (D.length + 2)}
    (hk : PunctureSurvives a k) {x : Σ _ : D.V, OnePoint ℂ}
    (hx : Quotient.mk (gluedRelSetoid D.data) x = D.puncture k) :
    glueIncl h ha x = (D.glue a t h ha).puncture (gluePunctureIndex h ha k) := by
  obtain ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ := D.mk_eq_puncture_iff.1 hx
  exacts [glueIncl_cylinders_zero_eq_puncture h ha i, glueIncl_cylinders_infty_eq_puncture h ha hk]

variable {h}

/-- **The flag points of a glued node lie in the necks.** If the radii `r` fit the necks, the flag
point of a branch over a node with nonzero gluing parameter is not off the necks. -/
theorem flagPoint_notMem_offNecks {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
    {e : (serreGraph D.data).E} (he : D.glueParam a t e.1 ≠ 0) :
    flagPoint D.data e ∉ D.offNecks D.centeredCoord (D.glueParam a t) r := by
  have := hr.mk_specialPoint_inl_notMem_offNecks (D.specialVector_inl e) he
  rwa [TreeCurve.ofHomogeneous_specialVector, Sigma.eta, Marking.specialPoint_inl] at this

/-- **A point off the necks that goes to the punctured glued domain lies in the punctured domain
of `D`.** If the radii `r` fit the necks and a point off the necks goes to a point of the
punctured domain of the glued domain, its class lies in the punctured domain of `D`. A puncture of
`D` that survives the gluing goes to a puncture (`glueIncl_eq_puncture_gluePunctureIndex`), and
the representatives of the puncture of a glued break are flag points of a node with nonzero
gluing parameter, which lie in the necks. This is the converse of
`TrajectoryDomain.glueIncl_mem_punctured`. -/
theorem mk_mem_punctured_of_glueIncl_mem_punctured {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
    {p : Σ _ : D.V, OnePoint ℂ} (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (hpg : glueIncl h ha p ∈ (D.glue a t h ha).punctured) :
    Quotient.mk _ p ∈ D.punctured := by
  rw [mem_punctured_iff_forall_ne]
  intro k hk
  by_cases hks : PunctureSurvives a k
  · rw [glueIncl_eq_puncture_gluePunctureIndex h ha hks hk.symm] at hpg
    exact puncture_notMem_punctured _ _ hpg
  · -- The puncture `k` is that of a break `l` with `a l ≠ 0`, whose node has a nonzero gluing
    -- parameter, and `p` is one of the two flag points of that node.
    obtain ⟨l, hlk, hl⟩ : ∃ l : Fin D.length, l.castSucc.succ = k ∧ a l ≠ 0 := by
      simpa only [punctureSurvives_def, not_forall, exists_prop] using hks
    have hτ : D.glueParam a t (D.breakNode l) ≠ 0 :=
      fun h0 ↦ hl ((D.glueParam_breakNode_eq_zero_iff t (ha l)).1 h0)
    obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := D.mk_eq_puncture_iff.1 hk.symm
    · obtain rfl : i = l.succ := by
        rw [← hlk, Fin.succ_castSucc] at hi
        exact Fin.castSucc_injective _ hi
      refine flagPoint_notMem_offNecks hr (e := (serreGraph D.data).rev (D.breakBranch l)) ?_ ?_
      · rwa [serreGraph_rev_fst, ← breakNode_def]
      · rwa [flagPoint_rev_breakBranch]
    · obtain rfl : i = l.castSucc := Fin.succ_injective _ (hi.trans hlk.symm)
      refine flagPoint_notMem_offNecks hr (e := D.breakBranch l) ?_ ?_
      · rwa [← breakNode_def]
      · rwa [flagPoint_breakBranch]

/-- If the radii `r` fit the necks, of two points off the necks with the same image in the glued
domain, both have their class in the punctured domain of `D` or neither has. -/
theorem mk_mem_punctured_iff_of_glueIncl_eq {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
    {p q : Σ _ : D.V, OnePoint ℂ} (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (hq : q ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (e : glueIncl h ha p = glueIncl h ha q) :
    Quotient.mk _ p ∈ D.punctured ↔ Quotient.mk _ q ∈ D.punctured :=
  ⟨fun hpD ↦ mk_mem_punctured_of_glueIncl_mem_punctured ha hr hq
      (e ▸ glueIncl_mem_punctured ha hr hp hpD),
    fun hqD ↦ mk_mem_punctured_of_glueIncl_mem_punctured ha hr hp
      (e.symm ▸ glueIncl_mem_punctured ha hr hq hqD)⟩

/-- If the radii `r` fit the necks, the points off the necks whose class lies in the punctured
domain of `D` form an open set of the normalization. -/
theorem isOpen_offNecks_inter_preimage_punctured {τ : D.Flag → ℂ} {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector τ r) :
    IsOpen (D.offNecks D.centeredCoord τ r ∩
      Quotient.mk _ ⁻¹' (D.punctured : Set (GluedCurve D.data))) :=
  (D.isOpen_offNecks _ _ hr.det_ne_zero hr.pos).inter
    (D.punctured.isOpen.preimage continuous_quot_mk)

end TrajectoryDomain

end SymplecticGeometry.Floer

end
