/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Marked
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.CategoryTheory.InducedCategory
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.SegmentSymmetry

/-!
# Marked thickened Floer trajectories

The Gromov topology on a thickened space `Floer.thickenedModuli σ p q h 𝔰 A` is defined, as on
the moduli space of trajectories, through trajectories with extra marks whose domains are stable
curves. This file introduces these marked thickened trajectories, their isomorphisms and their
isomorphism classes.

A marked thickened trajectory `SymplecticGeometry.Floer.MarkedThickenedTrajectory σ p q h 𝔰 A r'`
is a stable thickened trajectory (`Floer.ThickenedTrajectory`) together with a marking `marks`
of its whole domain by `Fin 2 ⊕ Fin r'`, whose labels `inl` are the marks `x⁻` and `x⁺` and which
makes the domain a stable tree of spheres: through it the thickened trajectory is a marked
pre-trajectory (`MarkedThickenedTrajectory.toMarkedPreTrajectory`), with the marked domain,
`toCurve` and the graph of `Floer.MarkedPreTrajectory`. Each extra mark of each datum is one of
these extra marks: the map `pos` sends the label `k` of the datum `α` to the label of the extra
mark of the domain at the image of `(marking α).point (.inr k)` under the inclusion of the
segment of `α` (`TrajectoryDomain.segmentIncl`). The extra marks of two data may coincide, so
`pos` need not be injective; it is determined by the rest (`MarkedThickenedTrajectory.ext`).

An isomorphism of marked thickened trajectories is an isomorphism of the thickened trajectories
that carries each extra mark of the domain to the extra mark of the same label. Since the marked
domain is a stable tree of spheres, there is at most one
(`MarkedThickenedTrajectory.Iso.instSubsingleton`), and the classes
`Floer.markedThickenedModuli σ p q h 𝔰 A r'` map to the thickened space by forgetting the marks
(`Floer.thickenedModuli.forgetMarks`).

The construction follows that of `Floer.MarkedTrajectory`, `Floer.MarkedTrajectory.Iso`,
`Floer.MarkedTrajectory.Iso.instSubsingleton`, `Floer.markedModuli` and `Floer.forgetMarks` in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.GromovTopology`, with the groupoid of
thickened trajectories in place of that of trajectories.

## Main definitions

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory`: the marked thickened trajectories with
  `r'` extra marks, and `MarkedThickenedTrajectory.toMarkedPreTrajectory`, the marked
  pre-trajectory that they are.
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso`: their isomorphisms, the arrows of a
  groupoid: the isomorphisms of thickened trajectories whose isomorphisms of pre-trajectories keep
  the extra marks (`MarkedPreTrajectory.KeepsExtraMarks`).
* `SymplecticGeometry.Floer.markedThickenedModuli`: their isomorphism classes, an abbreviation
  for `CategoryTheory.Groupoid.IsoClasses`.
* `SymplecticGeometry.Floer.thickenedModuli.forgetMarks`: the map from these classes to the
  thickened space that forgets the marks.

## Main results

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.Iso.instSubsingleton`: there is at most one
  isomorphism between two marked thickened trajectories
  (`StableCurve.TreeCurve.Iso.subsingleton_of_isStable`).
* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.start_le_and_lt_stop_iff`: the cylinders
  of the segment of a datum are those to which one of its extra marks is attached. Since the
  marked segment is stable (`ThickenedTrajectory.isStable_markedSegment`), each of its cylinders
  carries a special point other than `0` and `∞`, the projection of a mark
  (`StableCurve.TreeCurve.exists_pointToward_eq`); the two marks of the segment, and the
  components attached to other cylinders, project to `0` or `∞`
  (`TrajectoryDomain.flagPointToward_cylinders_of_attachedIndex_lt`,
  `TrajectoryDomain.flagPointToward_cylinders_of_lt_attachedIndex`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 10.2.3 and 10.3.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set
open scoped OnePoint

namespace SymplecticGeometry.Floer

open StableCurve SemiSSet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

/-- **A marked thickened Floer trajectory** of type `(σ, p, q)` over the stratum `𝔰`, for the
finite set `A` of data, with `r'` extra marks: a stable thickened trajectory together with marks
`marks` on its domain labelled by `Fin 2 ⊕ Fin r'`, such that

* the mark of `inl l` is the mark `l` of the domain (`x⁻` for `l = 0`, `x⁺` for `l = 1`);
* the domain with all these marks is a stable tree of spheres;
* for each datum `α` and each label `k` of its extra marks, the extra mark `inr (pos ⟨α, k⟩)` of
  the domain is the extra mark `inr k` of `marking α`, carried into the domain by the inclusion of
  the segment of `α`.

Two data may have a common extra mark, so `pos` need not be injective. -/
structure MarkedThickenedTrajectory (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
    (h : TrajectoryActionLT hω harea σ p q)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h))
    (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)) (r' : ℕ) : Type 1
    extends ThickenedTrajectory σ p q h 𝔰 A where
  /-- The thickened trajectory is stable. -/
  isStable : toThickenedTrajectory.IsStable
  /-- The marks of the domain: its two marks `x⁻` and `x⁺`, and the extra ones. -/
  marks : Marking domain.data (Fin 2 ⊕ Fin r')
  /-- The marks of the labels `inl l` are those of the domain. -/
  marks_point_inl : ∀ l, marks.point (.inl l) = domain.marking.point l
  /-- The domain with all the marks is stable. -/
  isStable_markedDomain : (domain.toTreeCurve.withMarking marks).IsStable
  /-- The label of the extra mark of the domain that is a given extra mark of a datum. -/
  pos : (Σ α : A, Fin α.val.2.r) → Fin r'
  /-- The extra mark `inr (pos ⟨α, k⟩)` of the domain is the extra mark `inr k` of the datum `α`,
  carried into the domain by the inclusion of its segment. -/
  marks_point_inr_pos (α : A) (k : Fin α.val.2.r) :
    marks.point (.inr (pos ⟨α, k⟩)) =
      domain.segmentIncl (start α) (stop α) (start_lt_stop α) ((marking α).point (.inr k))

namespace MarkedThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)} {r' : ℕ}
  (x : MarkedThickenedTrajectory σ p q h 𝔰 A r')

/-- **The marked pre-trajectory** of a marked thickened trajectory: its pre-trajectory with the
marks `marks`. It gives the marked domain, `toCurve` and the graph. It is reducible so that its
domain is seen to be that of the thickened trajectory. -/
abbrev toMarkedPreTrajectory : MarkedPreTrajectory σ p q r' where
  toPreTrajectory := x.toPreTrajectory
  marking := x.marks
  marking_point_inl := x.marks_point_inl
  isStable_markedDomain := x.isStable_markedDomain

/-- **The extra marks of the data in the glued curve.** In the glued curve of the domain, the
extra mark `inr (pos ⟨α, k⟩)` is the point of the extra mark `inr k` of `marking α`. -/
theorem mk_marks_point_inr_pos (α : A) (k : Fin α.val.2.r) :
    (Quotient.mk (gluedRelSetoid x.domain.data) (x.marks.point (.inr (x.pos ⟨α, k⟩)))) =
      Quotient.mk (gluedRelSetoid x.domain.data)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))) := by
  rw [x.marks_point_inr_pos]

/-- **Extensionality of marked thickened trajectories.** Two marked thickened trajectories with
the same thickened trajectory and the same marks are equal: the labels `pos` are determined by the
marks, which are pairwise distinct. The marks lie on the domains, so their equality is
heterogeneous. -/
theorem ext {x y : MarkedThickenedTrajectory σ p q h 𝔰 A r'}
    (hxy : x.toThickenedTrajectory = y.toThickenedTrajectory) (hm : HEq x.marks y.marks) :
    x = y := by
  obtain ⟨x, _, P, _, _, f, hf⟩ := x
  obtain ⟨y, _, Q, _, _, g, hg⟩ := y
  cases hxy
  cases hm
  obtain rfl : f = g := funext fun ⟨α, k⟩ ↦
    Sum.inr_injective (P.point_injective ((hf α k).trans (hg α k).symm))
  rfl

/-! ### The cylinders of the segment of a datum -/

/-- **The extra marks of a datum see every cylinder of its segment.** The cylinder `i` lies in the
segment of the datum `α`, `start α ≤ i < stop α`, exactly when some extra mark
`inr (pos ⟨α, k⟩)` of the domain lies on a component attached to the cylinder `i`. -/
theorem start_le_and_lt_stop_iff (α : A) (i : Fin (x.domain.length + 1)) :
    ((x.start α : ℕ) ≤ i ∧ (i : ℕ) < x.stop α) ↔
      ∃ k, x.domain.attachedIndex (x.marks.point (.inr (x.pos ⟨α, k⟩))).1 = i := by
  refine ⟨fun hi ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  swap
  · have hs := TrajectoryDomain.fst_segmentIncl_mem_segmentSet (x.start_lt_stop α)
      ((x.marking α).point (.inr k))
    rwa [← x.marks_point_inr_pos, TrajectoryDomain.mem_segmentSet_iff, hk] at hs
  have hw := TrajectoryDomain.cylinders_mem_segmentSet_iff.2 hi
  set w : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V := ⟨_, hw⟩
  -- The cylinder `i` carries a special point other than `0` and `∞`.
  obtain ⟨z, hz, hz0, hzi⟩ : ∃ z ∈ (x.marking α).specialPoints w,
      z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ z ≠ ∞ := by
    by_contra! H
    have h2 := (x.two_lt_encard_specialPoints_marking α w).trans_le
      ((encard_le_encard (fun z hz ↦ ?_)).trans_eq (encard_pair (OnePoint.coe_ne_infty 0)))
    · exact absurd h2 (lt_irrefl _)
    · by_cases h0 : z = ((0 : ℂ) : OnePoint ℂ)
      · exact .inl h0
      · exact .inr (H z hz h0)
  obtain ⟨l, hl⟩ := StableCurve.TreeCurve.exists_pointToward_eq (x.isStable_markedSegment α) hz
  rw [StableCurve.TreeCurve.pointToward_def] at hl
  rcases l with m | k
  · -- The marks `inl` lie on the end cylinders, at `0` and `∞`.
    exfalso
    simp only [x.marking_point_inl] at hl
    have hs := Fin.lt_def.1 (x.start_lt_stop α)
    fin_cases m
    · rw [Fin.zero_eta, TrajectoryDomain.marking_point_segment_zero] at hl
      split_ifs at hl with h
      · exact hz0 hl.symm
      · rw [ThickenedTrajectory.flagPointToward_markedSegment] at hl
        refine hz0 (hl.symm.trans
          (x.domain.flagPointToward_cylinders_of_attachedIndex_lt ?_))
        rw [TrajectoryDomain.attachedIndex_cylinders, Fin.lt_def, Fin.coe_castPred]
        refine lt_of_le_of_ne hi.1 fun e ↦ h ?_
        exact Subtype.ext (congrArg x.domain.cylinders
          (Fin.ext (by rw [Fin.coe_castPred]; exact e)))
    · rw [Fin.mk_one, TrajectoryDomain.marking_point_segment_one] at hl
      split_ifs at hl with h
      · exact hzi hl.symm
      · rw [ThickenedTrajectory.flagPointToward_markedSegment] at hl
        refine hzi (hl.symm.trans
          (x.domain.flagPointToward_cylinders_of_lt_attachedIndex ?_))
        rw [TrajectoryDomain.attachedIndex_cylinders, Fin.lt_def, Fin.val_pred]
        refine lt_of_le_of_ne (by lia) fun e ↦ h ?_
        exact Subtype.ext (congrArg x.domain.cylinders (Fin.ext (by rw [Fin.val_pred]; lia)))
  · -- An extra mark that projects onto the cylinder `i` away from `0` and `∞` is attached to it.
    refine ⟨k, ?_⟩
    rw [x.marks_point_inr_pos]
    generalize (x.marking α).point (.inr k) = q at hl ⊢
    obtain ⟨⟨u, hu⟩, z'⟩ := q
    rw [TrajectoryDomain.segmentIncl_mk]
    by_contra hne
    split_ifs at hl with huw
    · exact hne ((congrArg x.domain.attachedIndex (congrArg Subtype.val huw)).trans
        (x.domain.attachedIndex_cylinders i))
    rw [ThickenedTrajectory.flagPointToward_markedSegment] at hl
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hz0 (hl.symm.trans (x.domain.flagPointToward_cylinders_of_attachedIndex_lt h'))
    · exact hzi (hl.symm.trans (x.domain.flagPointToward_cylinders_of_lt_attachedIndex h'))

/-- There are no marked thickened trajectories without extra marks
(`MarkedPreTrajectory.one_le`). -/
instance : IsEmpty (MarkedThickenedTrajectory σ p q h 𝔰 A 0) :=
  ⟨fun x ↦ isEmptyElim x.toMarkedPreTrajectory⟩

/-! ### Isomorphisms -/

/-- **The subgroupoid of the isomorphisms of marked thickened trajectories**: the subgroupoid of
the groupoid of thickened trajectories, induced on marked thickened trajectories by
`toThickenedTrajectory`, of the arrows whose arrows of pre-trajectories keep the extra marks
(`MarkedPreTrajectory.KeepsExtraMarks`). It is wide (`isWide_isoSubgroupoid`). -/
def isoSubgroupoid : Subgroupoid
    (InducedCategory (ThickenedTrajectory σ p q h 𝔰 A) (toThickenedTrajectory (r' := r'))) where
  arrows x y := {f | MarkedPreTrajectory.KeepsExtraMarks (toMarkedPreTrajectory x)
    (toMarkedPreTrajectory y) f.hom.val.hom}
  inv {_ _ f} hf := by
    rw [Set.mem_ofPred_eq, Groupoid.inv_eq_inv, InducedCategory.hom_inv,
      InducedWideGroupoid.val_hom_inv]
    exact hf.inv
  mul {_ _ _ f} hf g hg := by
    rw [Set.mem_ofPred_eq, InducedCategory.comp_hom, InducedWideGroupoid.val_hom_comp]
    exact hf.comp hg

/-- An arrow of thickened trajectories lies in `isoSubgroupoid` when its arrow of
pre-trajectories keeps the extra marks. -/
@[simp]
theorem mem_isoSubgroupoid_arrows_iff
    {x y : InducedCategory (ThickenedTrajectory σ p q h 𝔰 A) (toThickenedTrajectory (r' := r'))}
    {f : x ⟶ y} : f ∈ isoSubgroupoid.arrows x y ↔ MarkedPreTrajectory.KeepsExtraMarks
      (toMarkedPreTrajectory x) (toMarkedPreTrajectory y) f.hom.val.hom :=
  Iff.rfl

/-- The identities keep the extra marks, so `isoSubgroupoid` is wide. -/
theorem isWide_isoSubgroupoid :
    (isoSubgroupoid (σ := σ) (p := p) (q := q) (h := h) (𝔰 := 𝔰) (A := A) (r' := r')).IsWide :=
  ⟨fun x ↦ mem_isoSubgroupoid_arrows_iff.2 (by
    rw [InducedCategory.id_hom, InducedWideGroupoid.val_hom_id]
    exact .id (toMarkedPreTrajectory x))⟩

/-- **An isomorphism of marked thickened trajectories** from `x` to `y`: an isomorphism of the
underlying thickened trajectories whose isomorphism of pre-trajectories keeps the extra marks
(`MarkedPreTrajectory.KeepsExtraMarks`), an element of `isoSubgroupoid.arrows x y`. -/
abbrev Iso (x y : MarkedThickenedTrajectory σ p q h 𝔰 A r') : Type :=
  isoSubgroupoid.arrows x y

namespace Iso

variable {x} {y : MarkedThickenedTrajectory σ p q h 𝔰 A r'}

/-- The isomorphism of pre-trajectories of an isomorphism of marked thickened trajectories keeps
the extra marks; its isomorphism of marked domains is `(keepsExtraMarks e).markedDomainIso`
(`MarkedPreTrajectory.KeepsExtraMarks.markedDomainIso`). -/
theorem keepsExtraMarks (e : x.Iso y) :
    MarkedPreTrajectory.KeepsExtraMarks x.toMarkedPreTrajectory y.toMarkedPreTrajectory
      e.val.hom.val.hom :=
  mem_isoSubgroupoid_arrows_iff.1 e.property

/-- An isomorphism of marked thickened trajectories carries the mark of each label to the mark of
the same label (`MarkedPreTrajectory.KeepsExtraMarks.apply_marking_point`, with the marks of `x`
and `y`). -/
@[simp]
theorem apply_marks_point (e : x.Iso y) (l : Fin 2 ⊕ Fin r') :
    PreTrajectory.Iso.domainIso e.val.hom.val.hom (x.marks.point l) = y.marks.point l :=
  e.keepsExtraMarks.apply_marking_point l

/-- **Isomorphisms of marked thickened trajectories are unique.** There is at most one isomorphism
between two marked thickened trajectories, since their isomorphisms of marked domains are
isomorphisms of stable trees of spheres (`MarkedPreTrajectory.hom_ext_of_keepsExtraMarks`). -/
instance instSubsingleton : Subsingleton (x.Iso y) where
  allEq e e' := Subtype.ext (InducedCategory.hom_ext (InducedWideGroupoid.hom_ext
    (MarkedPreTrajectory.hom_ext_of_keepsExtraMarks e.keepsExtraMarks e'.keepsExtraMarks)))

end Iso

section Groupoid

variable {x} {y : MarkedThickenedTrajectory σ p q h 𝔰 A r'}

/-- **The groupoid of marked thickened trajectories**: its arrows `x ⟶ y` are the isomorphisms of
marked thickened trajectories `MarkedThickenedTrajectory.Iso x y`, with the identities, composites
and inverses of the groupoid of thickened trajectories
(`CategoryTheory.InducedWideGroupoid.val_hom_id`,
`CategoryTheory.InducedWideGroupoid.val_hom_comp`,
`CategoryTheory.InducedWideGroupoid.val_hom_inv`). There is at most one arrow between two marked
thickened trajectories (`instSubsingletonHom`). -/
instance : Groupoid.{0} (MarkedThickenedTrajectory σ p q h 𝔰 A r') :=
  InducedWideGroupoid.groupoid isoSubgroupoid isWide_isoSubgroupoid

/-- There is at most one arrow between two marked thickened trajectories. -/
instance instSubsingletonHom : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (x.Iso y))

end Groupoid

end MarkedThickenedTrajectory

/-! ### The classes of marked thickened trajectories -/

/-- **The classes of marked thickened trajectories** of type `(σ, p, q)` over the stratum `𝔰`, for
the finite set `A` of data, with `r'` extra marks: the quotient by isomorphism in their groupoid
(`CategoryTheory.Groupoid.IsoClasses`), with the API of that construction, as `markedModuli` is
for marked trajectories. -/
abbrev markedThickenedModuli (σ : JHSimplex ω n) (p : DiscCappedOrbit ω (σ.vertexH 0))
    (q : DiscCappedOrbit ω (σ.vertexH (Fin.last n)))
    (h : TrajectoryActionLT hω harea σ p q)
    (𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h))
    (A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)) (r' : ℕ) : Type 1 :=
  Groupoid.IsoClasses (MarkedThickenedTrajectory σ p q h 𝔰 A r')

namespace thickenedModuli

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

/-- **Forgetting the marks**: the map from the classes of marked thickened trajectories with `r'`
extra marks to the thickened space that sends the class of a marked thickened trajectory to the
class of its thickened trajectory, which is stable. It is well defined since an isomorphism of
marked thickened trajectories is an isomorphism of their thickened trajectories. -/
def forgetMarks (r' : ℕ) : markedThickenedModuli σ p q h 𝔰 A r' → thickenedModuli σ p q h 𝔰 A :=
  Groupoid.IsoClasses.lift
    (fun x ↦ ObjectProperty.IsoClasses.mk x.toThickenedTrajectory x.isStable)
    fun _ _ e ↦ ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ e.val.hom

/-- Forgetting the marks of the class of a marked thickened trajectory gives the class of its
thickened trajectory. -/
@[simp]
theorem forgetMarks_mk {r' : ℕ} (x : MarkedThickenedTrajectory σ p q h 𝔰 A r') :
    forgetMarks r' (Groupoid.IsoClasses.mk x) =
      ObjectProperty.IsoClasses.mk x.toThickenedTrajectory x.isStable :=
  Groupoid.IsoClasses.lift_mk ..

end thickenedModuli

end SymplecticGeometry.Floer

end
