/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching

/-!
# The smoothed tree of spheres at zero gluing parameters

Let `C : TreeCurve L` be a tree of spheres and `x p ∈ ℂ` positions of its special points,
pairwise distinct on each component. With every gluing parameter zero, the plumbing of
`Smoothing/Basic.lean` smooths no node: each class of components is a single component, its own
base component (`TauCeti.NodalGluing.FlagPairData.contractBase_contractClass_empty`), and the
transition matrix from a component to itself is the identity
(`TreeCurve.transitionMatrix_self`). So the Möbius transformation of each component onto its
class is the identity (`TreeCurve.smoothingMoebius_zero`), every special point stays at its
position (`TreeCurve.smoothingPoint_zero`), and no point lies in a neck
(`TreeCurve.offNecks_zero`).

The smoothed tree `C.smoothing x 0 h hx` is then the tree `C` with its special points moved to
the positions `x` (`TreeCurve.moveSpecialPoints` of `Smooth/Plumbing/Stratum.lean`): the
isomorphism `TreeCurve.smoothingZeroIso` sends the class of each component to that component by
the identity of the sphere, and each node to itself. Followed by the homeomorphism of glued
curves that it gives, the map `TreeCurve.smoothingIncl C x 0 h hx` of `Smoothing/Incl.lean` is
the quotient map onto the glued curve of `C.moveSpecialPoints`
(`TreeCurve.gluedCurveHomeomorph_smoothingIncl_zero`). By the plumbing relation
(`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`), the map is injective off the flag
points (`TreeCurve.injOn_smoothingIncl_zero`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingZeroComponentEquiv`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingZeroNodeEquiv`: at zero gluing parameters,
  the components and the nodes of the smoothed tree are those of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingZeroIso`: the isomorphism from the smoothed
  tree at zero gluing parameters to `C` with its special points moved.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMoebius_zero`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingPoint_zero`: nothing moves.
* `SymplecticGeometry.StableCurve.TreeCurve.offNecks_zero`: every point is off the necks.
* `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_smoothingIncl_zero`: the map
  into the smoothed tree is the quotient map.
* `SymplecticGeometry.StableCurve.TreeCurve.injOn_smoothingIncl_zero`: it is injective off the
  flag points.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set TauCeti NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L} (x : C.Flag × Bool ⊕ L → ℂ)

/-- **With every gluing parameter zero, the Möbius transformation of a component is the
identity**, since the class of a component is that component alone, and the transition matrix
from a component to itself is the identity matrix. -/
@[simp]
theorem smoothingMoebius_zero (u : C.V) : C.smoothingMoebius x 0 u = 1 := by
  refine Units.ext ?_
  rw [coe_smoothingMoebius, Units.val_one,
    show {f : C.Flag | (0 : C.Flag → ℂ) f ≠ 0} = ∅ from Function.support_zero,
    FlagPairData.contractBase_contractClass_empty, transitionMatrix_self]

/-- With every gluing parameter zero, each special point stays at its position. -/
@[simp]
theorem smoothingPoint_zero (p : C.Flag × Bool ⊕ L) : C.smoothingPoint x 0 p = x p := by
  rw [smoothingPoint_def, smoothingMoebius_zero, one_smul]

/-- With every gluing parameter zero, no point of the normalization is in a neck. -/
@[simp]
theorem offNecks_zero (r : C.Flag → ℝ) : C.offNecks x 0 r = univ :=
  eq_univ_of_forall fun _ ↦ mem_offNecks_iff.2 fun _ he ↦ (he rfl).elim

variable (h : ∃ r, C.NeckDiscs x 0 r)
  (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)

/-- **The components of the smoothed tree at zero gluing parameters are those of `C`**: the class
of a component contains that component alone. -/
noncomputable def smoothingZeroComponentEquiv : (C.smoothing x 0 h hx).V ≃ C.V :=
  (C.smoothingComponentEquiv x 0 h hx).trans
    (Equiv.ofBijective (C.data.contractClass {f | (0 : C.Flag → ℂ) f ≠ 0})
      ⟨(FlagPairData.contractClass_injective_iff C.isTree.isAcyclic).2 Function.support_zero,
        FlagPairData.contractClass_surjective _ _⟩).symm

/-- The component of `C` of the class of a component `u` at zero gluing parameters is `u`. -/
theorem smoothingZeroComponentEquiv_symm_smoothingComponentEquiv (u : C.V) :
    C.smoothingZeroComponentEquiv x h hx
        ((C.smoothingComponentEquiv x 0 h hx).symm (C.data.contractClass _ u)) = u := by
  rw [smoothingZeroComponentEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_eq]
  exact (Equiv.ofBijective_apply _ _ _).symm

/-- The nodes of the smoothed tree at zero gluing parameters are those of `C`. -/
noncomputable def smoothingZeroNodeEquiv : (C.smoothing x 0 h hx).Flag ≃ C.Flag :=
  (C.smoothingNodeEquiv x 0 h hx).trans (Equiv.subtypeUnivEquiv fun _ ↦ rfl)

/-- At zero gluing parameters, the node of `C` that `TreeCurve.smoothingNodeEquiv` gives for a
node of the smoothed tree is the one that `TreeCurve.smoothingZeroNodeEquiv` gives. -/
@[simp]
theorem coe_smoothingNodeEquiv_zero (f : (C.smoothing x 0 h hx).Flag) :
    (C.smoothingNodeEquiv x 0 h hx f : C.Flag) = C.smoothingZeroNodeEquiv x h hx f :=
  (rfl)

/-- **At zero gluing parameters the smoothed tree is `C` with its special points moved.** The
isomorphism from `C.smoothing x 0 h hx` to `C.moveSpecialPoints` at the positions `x` that sends
the class of each component to that component, by the identity of the sphere, and each node to
itself. -/
noncomputable def smoothingZeroIso :
    (C.smoothing x 0 h hx).Iso (C.moveSpecialPoints (fun p ↦ (x p : OnePoint ℂ))
      fun p q hpq h' ↦ hx p q hpq (OnePoint.coe_eq_coe.1 h')) :=
  Iso.mk' (NodalGluing.Iso.ofBranchEquiv (C.smoothingZeroComponentEquiv x h hx)
      (fun _ ↦ Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞)
      ((C.smoothingZeroNodeEquiv x h hx).prodCongr (Equiv.refl Bool)) (fun _ ↦ rfl)
      fun ⟨f, b⟩ ↦ by
        have hs := C.specialPoint_smoothing x 0 h hx (.inl (f, b))
        rw [Marking.specialPoint_inl, smoothingSpecialPointIndex_inl, smoothingPoint_zero] at hs
        refine (Diffeomorph.sigmaCongr_apply _ _ _).trans
          (Eq.trans ?_ (flagPoint_data_moveSpecialPoints _ _).symm)
        rw [hs, coe_smoothingNodeEquiv_zero]
        exact Sigma.ext ((smoothingZeroComponentEquiv_symm_smoothingComponentEquiv x h hx _).trans
          (Marking.fst_specialPoint_inl _ _)) HEq.rfl)
    fun l ↦ by
      refine (NodalGluing.Iso.ofBranchEquiv_apply _ _ _).trans
        (Eq.trans ?_ (marking_point_moveSpecialPoints _ l).symm)
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · rw [← (C.smoothingComponentEquiv x 0 h hx).symm_apply_apply
          ((C.smoothing x 0 h hx).marking.point l).1,
          smoothingComponentEquiv_fst_marking_point_smoothing]
        exact smoothingZeroComponentEquiv_symm_smoothingComponentEquiv x h hx _
      · rw [Diffeomorph.coe_refl, id, snd_marking_point_smoothing, smoothingPoint_zero]

/-- The isomorphism `C.smoothingZeroIso` sends the point `z` of the class of a component `u` to
the point `z` of `u`. -/
theorem smoothingZeroIso_mk (u : C.V) (z : OnePoint ℂ) :
    C.smoothingZeroIso x h hx
        ⟨(C.smoothingComponentEquiv x 0 h hx).symm (C.data.contractClass _ u), z⟩ =
      (⟨u, z⟩ : Σ _ : C.V, OnePoint ℂ) := by
  rw [smoothingZeroIso, Iso.coe_mk']
  exact (NodalGluing.Iso.ofBranchEquiv_apply _ _ _).trans <|
    Sigma.ext (smoothingZeroComponentEquiv_symm_smoothingComponentEquiv x h hx u) HEq.rfl

/-- **At zero gluing parameters the map into the smoothed tree is the quotient map.** Followed by
the homeomorphism of glued curves of `C.smoothingZeroIso`, the map `C.smoothingIncl x 0` sends
each point of the normalization of `C` to its class in the glued curve of `C` with its special
points at the positions `x`. -/
theorem gluedCurveHomeomorph_smoothingIncl_zero (p : Σ _ : C.V, OnePoint ℂ) :
    (C.smoothingZeroIso x h hx).toIso.gluedCurveHomeomorph (C.smoothingIncl x 0 h hx p) =
      Quotient.mk _ p := by
  obtain ⟨u, z⟩ := p
  rw [smoothingIncl_def, NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso,
    smoothingMoebius_zero, one_smul, smoothingZeroIso_mk]
  rfl

/-- **At zero gluing parameters the map into the smoothed tree is injective off the flag
points**: distinct points of the normalization of `C`, neither of them a flag point, go to
distinct points of the glued curve, since no node is smoothed
(`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`). -/
theorem injOn_smoothingIncl_zero :
    InjOn (C.smoothingIncl x 0 h hx) (C.zeroFlagPoints x 0)ᶜ := by
  obtain ⟨r, hr⟩ := h
  intro p hp q _ hpq
  rcases (hr.smoothingIncl_eq_smoothingIncl_iff (offNecks_zero x r ▸ mem_univ p)
    (offNecks_zero x r ▸ mem_univ q)).1 hpq with hpq | ⟨f, s, -, rfl, -⟩ | ⟨e, he, -⟩
  · exact hpq
  · exact (hp (mem_zeroFlagPoints_iff.2 ⟨(f, s), rfl, rfl⟩)).elim
  · exact (he rfl).elim


end TreeCurve

end SymplecticGeometry.StableCurve

end
