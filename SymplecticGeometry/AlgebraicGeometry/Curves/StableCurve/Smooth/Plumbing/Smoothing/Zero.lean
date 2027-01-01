/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Iso

/-!
# The smoothed tree of spheres at zero gluing parameters

Let `C : TreeCurve L` be a tree of spheres, `Z e` invertible coordinate matrices at its branches,
and `y p ∈ ℂ²` homogeneous coordinates of its special points, two special points of one component
with dependent vectors being equal. With every gluing parameter zero, the plumbing of
`Smoothing/Basic.lean` smooths no node: each class of components is a single component, its own
base component (`TauCeti.NodalGluing.FlagPairData.contractBase_contractClass_empty`), and the
transition matrix from a component to itself is the identity
(`TreeCurve.transitionMatrix_self`). So the Möbius transformation of each component onto its
class is the identity (`TreeCurve.smoothingMoebius_zero`), every special point stays at the
point of its vector (`TreeCurve.smoothingPoint_zero`), no point lies in a neck
(`TreeCurve.offNecks_zero`), and every flag point, at the point of its vector, survives the
smoothing (`TreeCurve.zeroFlagPoints_zero`).

The smoothed tree `C.smoothing 0 h hy` is then the tree `C` with its special points moved to
the points of their vectors (`TreeCurve.moveSpecialPoints` of `Smooth/Plumbing/Stratum.lean`): the
isomorphism `TreeCurve.smoothingZeroIso` sends the class of each component to that component by
the identity of the sphere, and each node to itself (`TreeCurve.branchEquiv_smoothingZeroIso`).
Followed by the homeomorphism of glued curves that it gives, the map
`TreeCurve.smoothingIncl C 0 h hy` of `Smoothing/Incl.lean` is the quotient map onto
the glued curve of `C.moveSpecialPoints` (`TreeCurve.gluedCurveHomeomorph_smoothingIncl_zero`).
Since the flag points of `C.moveSpecialPoints` are the flag points of `C` at the points of their
vectors, the map is injective off these points (`TreeCurve.injOn_smoothingIncl_zero`), as the
quotient map is off the flag points (`TauCeti.NodalGluing.isOpenEmbedding_domRestrict_quotient_mk`).

If the special points of the smoothed tree are moved instead to the positions, in `C`, of the
special points of `C` that they name, the result is isomorphic to `C` itself, in the same way
(`TreeCurve.smoothingMoveSpecialPointsIsoOfEqZero`). That statement takes gluing parameters `τ`
equal to `0`, rather than `0` itself, for parameters such as those of a trajectory domain that
vanish only up to a lemma.

Both isomorphisms are `TreeCurve.Iso.ofComponentEquiv` for
the bijections `TreeCurve.smoothingZeroComponentEquiv` and `TreeCurve.smoothingZeroNodeEquiv`,
since the first carries the component of each special point of the smoothed tree to the
component of the special point of `C` that it names
(`TreeCurve.smoothingZeroComponentEquiv_fst_specialPoint_smoothing`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingZeroComponentEquiv`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingZeroNodeEquiv`: at zero gluing parameters,
  the components and the nodes of the smoothed tree are those of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingZeroIso`: the isomorphism from the smoothed
  tree at zero gluing parameters to `C` with its special points moved.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMoveSpecialPointsIsoOfEqZero`: the
  isomorphism from the smoothed tree at zero gluing parameters, with its special points moved to
  their positions in `C`, to `C`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMoebius_zero`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingPoint_zero`: nothing moves.
* `SymplecticGeometry.StableCurve.TreeCurve.offNecks_zero`: every point is off the necks.
* `SymplecticGeometry.StableCurve.TreeCurve.gluedCurveHomeomorph_smoothingIncl_zero`: the map
  into the smoothed tree is the quotient map.
* `SymplecticGeometry.StableCurve.TreeCurve.injOn_smoothingIncl_zero`: it is injective off the
  flag points at the points of their vectors.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/


public section

open Set TauCeti NodalGluing

/-- No point is in the support of the zero function: `Function.support_zero`, written with the
set-builder notation that the smoothing uses for the nodes it smooths. -/
theorem Set.setOf_zero_apply_ne_zero {α M : Type*} [Zero M] :
    {a : α | (0 : α → M) a ≠ 0} = ∅ := by
  simp

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L}

/-- **With every gluing parameter zero, the Möbius transformation of a component is the
identity**, since the class of a component is that component alone, and the transition matrix
from a component to itself is the identity matrix. -/
@[simp]
theorem smoothingMoebius_zero (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (u : C.V) :
    C.smoothingMoebius Z 0 u = 1 := by
  have h1 : C.transitionMatrix (C.branchMatrix Z 0)
      (C.data.contractBase {f | (0 : C.Flag → ℂ) f ≠ 0}
        (C.data.contractClass {f | (0 : C.Flag → ℂ) f ≠ 0} u)) u = 1 := by
    rw [Set.setOf_zero_apply_ne_zero, FlagPairData.contractBase_contractClass_empty,
      transitionMatrix_self]
  refine Units.ext ?_
  rw [C.coe_smoothingMoebius_of_det_ne_zero Z 0 (by rw [h1, Matrix.det_one]; exact one_ne_zero),
    h1, Units.val_one]

/-- With every gluing parameter zero, each special point stays at the point of its vector. -/
@[simp]
theorem smoothingPoint_zero (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ) (p : C.Flag × Bool ⊕ L) :
    C.smoothingPoint Z y 0 p = OnePoint.ofHomogeneous (y p) := by
  rw [smoothingPoint_def, Set.setOf_zero_apply_ne_zero,
    FlagPairData.contractBase_contractClass_empty, transitionMatrix_self, Matrix.one_mulVec]

/-- With every gluing parameter zero, no point of the normalization is in a neck. -/
@[simp]
theorem offNecks_zero (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (r : C.Flag → ℝ) :
    C.offNecks Z 0 r = univ :=
  eq_univ_of_forall fun _ ↦ mem_offNecks_iff.2 fun _ he ↦ (he rfl).elim

/-- With every gluing parameter zero, the flag points that survive the smoothing are all the flag
points `⟨u, z⟩`, at the points `z` of their vectors `y (.inl e)`, on the components `u` of the
flags `e`. -/
@[simp]
theorem zeroFlagPoints_zero (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ) :
    C.zeroFlagPoints y 0 =
      {p | ∃ e : C.Flag × Bool,
        p = ⟨(C.marking.specialPoint (.inl e)).1, OnePoint.ofHomogeneous (y (.inl e))⟩} := by
  ext p
  simp [mem_zeroFlagPoints_iff]

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} (h : ∃ r, C.NeckDiscs Z y 0 r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)

/-- **The components of the smoothed tree at zero gluing parameters are those of `C`**: the class
of a component contains that component alone
(`TauCeti.NodalGluing.FlagPairData.contractClassEquivOfEmpty`). -/
noncomputable def smoothingZeroComponentEquiv : (C.smoothing 0 h hy).V ≃ C.V :=
  (C.smoothingComponentEquiv 0 h hy).trans
    (C.data.contractClassEquivOfEmpty Set.setOf_zero_apply_ne_zero).symm

/-- The component of the smoothed tree at zero gluing parameters that corresponds to a component
`u` of `C` is the class of `u`. It is not a `simp` lemma: its right side is not in `simp` normal
form, and it would rewrite the left side of `TreeCurve.smoothingZeroIso_mk`. -/
theorem smoothingZeroComponentEquiv_symm_apply (u : C.V) :
    (C.smoothingZeroComponentEquiv h hy).symm u =
      (C.smoothingComponentEquiv 0 h hy).symm (C.data.contractClass _ u) := by
  rw [smoothingZeroComponentEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    FlagPairData.contractClassEquivOfEmpty_apply]

/-- The component of `C` that corresponds to the class of a component `u` at zero gluing
parameters is `u`. -/
theorem smoothingZeroComponentEquiv_smoothingComponentEquiv_symm_contractClass (u : C.V) :
    C.smoothingZeroComponentEquiv h hy
        ((C.smoothingComponentEquiv 0 h hy).symm (C.data.contractClass _ u)) = u := by
  rw [← smoothingZeroComponentEquiv_symm_apply, Equiv.apply_symm_apply]

/-- The nodes of the smoothed tree at zero gluing parameters are those of `C`. -/
noncomputable def smoothingZeroNodeEquiv : (C.smoothing 0 h hy).Flag ≃ C.Flag :=
  (C.smoothingNodeEquiv 0 h hy).trans (Equiv.subtypeUnivEquiv fun _ ↦ rfl)

/-- At zero gluing parameters, the node of `C` that `TreeCurve.smoothingNodeEquiv` gives for a
node of the smoothed tree is the one that `TreeCurve.smoothingZeroNodeEquiv` gives. -/
@[simp]
theorem coe_smoothingNodeEquiv_zero (f : (C.smoothing 0 h hy).Flag) :
    (C.smoothingNodeEquiv 0 h hy f : C.Flag) = C.smoothingZeroNodeEquiv h hy f :=
  (rfl)

/-- At zero gluing parameters, the special point of `C` that a branch `(f, b)` of the smoothed
tree names is the branch `(C.smoothingZeroNodeEquiv h hy f, b)`, and the one that a label names
is that label. -/
theorem smoothingSpecialPointIndex_zero :
    C.smoothingSpecialPointIndex 0 h hy =
      Sum.map ((C.smoothingZeroNodeEquiv h hy).prodCongr (Equiv.refl Bool)) id :=
  funext fun p ↦ by cases p <;> simp [Prod.map]

/-- At zero gluing parameters, the component of `C` that corresponds to the component of a
special point `p` of the smoothed tree is the component of the special point of `C` that `p`
names. -/
theorem smoothingZeroComponentEquiv_fst_specialPoint_smoothing
    (p : (C.smoothing 0 h hy).Flag × Bool ⊕ L) :
    C.smoothingZeroComponentEquiv h hy ((C.smoothing 0 h hy).marking.specialPoint p).1 =
      (C.marking.specialPoint (C.smoothingSpecialPointIndex 0 h hy p)).1 := by
  rw [specialPoint_smoothing]
  exact smoothingZeroComponentEquiv_smoothingComponentEquiv_symm_contractClass h hy _

/-- **At zero gluing parameters the smoothed tree is `C` with its special points moved.** The
isomorphism from `C.smoothing 0 h hy` to `C.moveSpecialPoints` at the points
`OnePoint.ofHomogeneous (y p)` that sends the class of each component to that component, by the
identity of the sphere, and each node to itself (`TreeCurve.branchEquiv_smoothingZeroIso`). -/
noncomputable def smoothingZeroIso :
    (C.smoothing 0 h hy).Iso (C.moveSpecialPoints (fun p ↦ OnePoint.ofHomogeneous (y p))
      fun p q hpq h' ↦ hy p q hpq (OnePoint.det_eq_zero_of_ofHomogeneous_eq h')) :=
  Iso.ofComponentEquiv (C.smoothingZeroComponentEquiv h hy) (C.smoothingZeroNodeEquiv h hy)
    fun p ↦ by
      have hp : (⟨C.smoothingZeroComponentEquiv h hy
          ((C.smoothing 0 h hy).marking.specialPoint p).1,
          ((C.smoothing 0 h hy).marking.specialPoint p).2⟩ : Σ _ : C.V, OnePoint ℂ) =
          ⟨(C.marking.specialPoint (C.smoothingSpecialPointIndex 0 h hy p)).1,
            OnePoint.ofHomogeneous (y (C.smoothingSpecialPointIndex 0 h hy p))⟩ := by
        rw [smoothingZeroComponentEquiv_fst_specialPoint_smoothing, specialPoint_smoothing,
          smoothingPoint_zero]
      rw [smoothingSpecialPointIndex_zero] at hp
      -- The nodes of `C.moveSpecialPoints` are those of `C` only up to unfolding.
      exact hp.trans (specialPoint_moveSpecialPoints (C := C)
        (x := fun p ↦ OnePoint.ofHomogeneous (y p)) _ _).symm

/-- The isomorphism `C.smoothingZeroIso` sends the point `z` of the component of the smoothed tree
that corresponds to a component `u` of `C` to the point `z` of `u`. -/
@[simp]
theorem smoothingZeroIso_mk (u : C.V) (z : OnePoint ℂ) :
    C.smoothingZeroIso h hy ⟨(C.smoothingZeroComponentEquiv h hy).symm u, z⟩ =
      (⟨u, z⟩ : Σ _ : C.V, OnePoint ℂ) := by
  rw [smoothingZeroIso]
  -- `rw` cannot use `Iso.ofComponentEquiv_apply`: the components of `C.moveSpecialPoints` are
  -- those of `C` only up to unfolding, so its pattern is not type-correct here.
  exact (Iso.ofComponentEquiv_apply _ _ _ _).trans (Sigma.ext (Equiv.apply_symm_apply _ u) HEq.rfl)

/-- At zero gluing parameters, the isomorphism `C.smoothingZeroIso` undoes the map
`C.smoothingNormalizationMap` from the normalization of `C` onto the smoothed tree. -/
theorem smoothingZeroIso_smoothingNormalizationMap (p : Σ _ : C.V, OnePoint ℂ) :
    C.smoothingZeroIso h hy (C.smoothingNormalizationMap 0 h hy p) = p := by
  obtain ⟨u, z⟩ := p
  rw [smoothingNormalizationMap_def, ← smoothingZeroComponentEquiv_symm_apply,
    smoothingMoebius_zero, one_smul, smoothingZeroIso_mk]

/-- The isomorphism `C.smoothingZeroIso` sends each branch of a node of the smoothed tree to the
same branch of the corresponding node of `C`. -/
@[simp]
theorem branchEquiv_smoothingZeroIso :
    (C.smoothingZeroIso h hy).toIso.branchEquiv =
      (C.smoothingZeroNodeEquiv h hy).prodCongr (Equiv.refl Bool) := by
  rw [smoothingZeroIso]
  -- As for `TreeCurve.smoothingZeroIso_mk`, `rw` cannot use the lemma.
  exact Iso.branchEquiv_ofComponentEquiv ..

/-- **At zero gluing parameters the map into the smoothed tree is the quotient map.** Followed by
the homeomorphism of glued curves of `C.smoothingZeroIso`, the map `C.smoothingIncl 0 h hy` sends
each point of the normalization of `C` to its class in the glued curve of `C` with its special
points at the points of their vectors. -/
theorem gluedCurveHomeomorph_smoothingIncl_zero (p : Σ _ : C.V, OnePoint ℂ) :
    (C.smoothingZeroIso h hy).toIso.gluedCurveHomeomorph (C.smoothingIncl 0 h hy p) =
      Quotient.mk _ p := by
  rw [smoothingIncl_def, NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso,
    smoothingZeroIso_smoothingNormalizationMap]

/-- **At zero gluing parameters the map into the smoothed tree is injective off the flag
points**: distinct points of the normalization of `C`, neither of them a flag point
`⟨u, OnePoint.ofHomogeneous (y (.inl e))⟩` (`TreeCurve.zeroFlagPoints_zero`), go to distinct
points of the glued curve. These flag points are those of `C.moveSpecialPoints`, off which its
quotient map is injective (`TreeCurve.gluedCurveHomeomorph_smoothingIncl_zero`). -/
theorem injOn_smoothingIncl_zero :
    InjOn (C.smoothingIncl 0 h hy) (C.zeroFlagPoints y 0)ᶜ := by
  -- Off the flag points of `C` at the points of their vectors, a point is no flag point of
  -- `C.moveSpecialPoints`.
  have hfl : ∀ s ∈ (C.zeroFlagPoints y 0)ᶜ, s ∈ (flagPointSet (C.moveSpecialPoints
      (fun p ↦ OnePoint.ofHomogeneous (y p))
      fun p q hpq h' ↦ hy p q hpq (OnePoint.det_eq_zero_of_ofHomogeneous_eq h')).data)ᶜ := by
    intro s hs hmem
    rw [flagPointSet_eq_range] at hmem
    obtain ⟨e, rfl⟩ := hmem
    refine hs ?_
    rw [zeroFlagPoints_zero]
    exact ⟨e, (Marking.specialPoint_inl _ e).symm.trans
      (specialPoint_moveSpecialPoints (C := C) _ (.inl e))⟩
  intro p hp q hq hpq
  have hmk := congrArg (C.smoothingZeroIso h hy).toIso.gluedCurveHomeomorph hpq
  rw [gluedCurveHomeomorph_smoothingIncl_zero, gluedCurveHomeomorph_smoothingIncl_zero] at hmk
  exact congrArg Subtype.val ((isOpenEmbedding_domRestrict_quotient_mk _).injective
    (a₁ := ⟨p, hfl p hp⟩) (a₂ := ⟨q, hfl q hq⟩) hmk)

/-- **At zero gluing parameters, the smoothed tree with its special points moved back is `C`.**
For gluing parameters `τ = 0`, and positions `x` of the special points of the smoothed tree that
put each of them at the position, in `C`, of the special point of `C` that it names
(`TreeCurve.smoothingSpecialPointIndex`), the isomorphism from the smoothed tree with its special
points moved to `x` (`TreeCurve.moveSpecialPoints`) to `C` that sends the class of each
component to that component, by the identity of the sphere, and each node to itself. -/
noncomputable def smoothingMoveSpecialPointsIsoOfEqZero {τ : C.Flag → ℂ} (hτ : τ = 0)
    (h' : ∃ r, C.NeckDiscs Z y τ r) {x : (C.smoothing τ h' hy).Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, ((C.smoothing τ h' hy).marking.specialPoint p).1 =
      ((C.smoothing τ h' hy).marking.specialPoint q).1 → x p = x q → p = q)
    (hxC : ∀ p, x p = (C.marking.specialPoint (C.smoothingSpecialPointIndex τ h' hy p)).2) :
    ((C.smoothing τ h' hy).moveSpecialPoints x hx).Iso C := by
  subst hτ
  exact Iso.ofComponentEquiv (C.smoothingZeroComponentEquiv h' hy) (C.smoothingZeroNodeEquiv h' hy)
    fun (p : (C.smoothing 0 h' hy).Flag × Bool ⊕ L) ↦ by
      have hp : (⟨C.smoothingZeroComponentEquiv h' hy
          (((C.smoothing 0 h' hy).moveSpecialPoints x hx).marking.specialPoint p).1,
          (((C.smoothing 0 h' hy).moveSpecialPoints x hx).marking.specialPoint p).2⟩ :
          Σ _ : C.V, OnePoint ℂ) =
          C.marking.specialPoint (C.smoothingSpecialPointIndex 0 h' hy p) := by
        rw [specialPoint_moveSpecialPoints, smoothingZeroComponentEquiv_fst_specialPoint_smoothing,
          hxC]
      rw [smoothingSpecialPointIndex_zero] at hp
      exact hp

/-- The isomorphism `C.smoothingMoveSpecialPointsIsoOfEqZero` is the identity on each sphere: it
keeps the point `z` of every component. -/
@[simp]
theorem snd_smoothingMoveSpecialPointsIsoOfEqZero {τ : C.Flag → ℂ} (hτ : τ = 0)
    (h' : ∃ r, C.NeckDiscs Z y τ r) {x : (C.smoothing τ h' hy).Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, ((C.smoothing τ h' hy).marking.specialPoint p).1 =
      ((C.smoothing τ h' hy).marking.specialPoint q).1 → x p = x q → p = q)
    (hxC : ∀ p, x p = (C.marking.specialPoint (C.smoothingSpecialPointIndex τ h' hy p)).2)
    (p : Σ _ : ((C.smoothing τ h' hy).moveSpecialPoints x hx).V, OnePoint ℂ) :
    (C.smoothingMoveSpecialPointsIsoOfEqZero hy hτ h' hx hxC p).2 = p.2 := by
  subst hτ
  rw [smoothingMoveSpecialPointsIsoOfEqZero]
  exact congrArg Sigma.snd (Iso.ofComponentEquiv_apply _ _ _ p)

/-- The isomorphism `C.smoothingMoveSpecialPointsIsoOfEqZero` sends the point `z` of the class of
a component `u` of `C` to the point `z` of `u`. -/
@[simp]
theorem smoothingMoveSpecialPointsIsoOfEqZero_mk {τ : C.Flag → ℂ} (hτ : τ = 0)
    (h' : ∃ r, C.NeckDiscs Z y τ r) {x : (C.smoothing τ h' hy).Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, ((C.smoothing τ h' hy).marking.specialPoint p).1 =
      ((C.smoothing τ h' hy).marking.specialPoint q).1 → x p = x q → p = q)
    (hxC : ∀ p, x p = (C.marking.specialPoint (C.smoothingSpecialPointIndex τ h' hy p)).2)
    (u : C.V) (z : OnePoint ℂ) :
    C.smoothingMoveSpecialPointsIsoOfEqZero hy hτ h' hx hxC
        ⟨(C.smoothingComponentEquiv τ h' hy).symm (C.data.contractClass _ u), z⟩ =
      (⟨u, z⟩ : Σ _ : C.V, OnePoint ℂ) := by
  subst hτ
  rw [smoothingMoveSpecialPointsIsoOfEqZero]
  exact (Iso.ofComponentEquiv_apply _ _ _ _).trans <|
    Sigma.ext (smoothingZeroComponentEquiv_smoothingComponentEquiv_symm_contractClass h' hy u)
      HEq.rfl

/-- The isomorphism `C.smoothingMoveSpecialPointsIsoOfEqZero` sends each branch of a node of the
smoothed tree to the same branch of the node of `C` that it names. -/
@[simp]
theorem branchEquiv_smoothingMoveSpecialPointsIsoOfEqZero {τ : C.Flag → ℂ} (hτ : τ = 0)
    (h' : ∃ r, C.NeckDiscs Z y τ r) {x : (C.smoothing τ h' hy).Flag × Bool ⊕ L → OnePoint ℂ}
    (hx : ∀ p q, ((C.smoothing τ h' hy).marking.specialPoint p).1 =
      ((C.smoothing τ h' hy).marking.specialPoint q).1 → x p = x q → p = q)
    (hxC : ∀ p, x p = (C.marking.specialPoint (C.smoothingSpecialPointIndex τ h' hy p)).2)
    (fb : ((C.smoothing τ h' hy).moveSpecialPoints x hx).Flag × Bool) :
    (C.smoothingMoveSpecialPointsIsoOfEqZero hy hτ h' hx hxC).toIso.branchEquiv fb =
      ((C.smoothingNodeEquiv τ h' hy fb.1 : C.Flag), fb.2) := by
  subst hτ
  rw [smoothingMoveSpecialPointsIsoOfEqZero]
  exact congrFun (congrArg DFunLike.coe (Iso.branchEquiv_ofComponentEquiv ..)) fb

end TreeCurve

end SymplecticGeometry.StableCurve

end
