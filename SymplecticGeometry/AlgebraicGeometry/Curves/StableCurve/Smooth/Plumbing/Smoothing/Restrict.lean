/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Restrict
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Restrict
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Iso
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Matching
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.PointToward
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Smoothing a tree of spheres commutes with restricting it to a union of classes

Let `C : TreeCurve L` be a tree of spheres, with coordinate matrices `Z`, nonzero vectors `y` of
its special points and gluing parameters `τ` that radii fit (`TreeCurve.NeckDiscs`), and let `S`
be a convex nonempty set of components such that each node with `τ f ≠ 0` has both ends in `S` or
both outside `S`. So `S` is a union of classes of the components joined by these nodes
(`TauCeti.NodalGluing.FlagPairData.contractClass_preimage_image`).

The classes of the components of `S` form a convex set of the dual tree of the smoothed tree
`C.smoothing τ h hy` (`TreeCurve.isConvex_serreGraph_smoothing_image`), so that tree can be
restricted to them, with any marks `m'`. On the other side, the restriction `C.restrict S hS hne m`
of `C`, with marks `m`, can be smoothed at the gluing parameters of its nodes, in the coordinates
`Z` and with vectors `y'` of its special points that agree with `y` at the flag points of the nodes
kept and at the special points of `C` where the marks of `m` sit: the radii pass to the
restriction (`TreeCurve.NeckDiscs.restrict`), and so does the hypothesis on dependent vectors
(`TreeCurve.eq_of_det_eq_zero_restrict`).

The two trees are isomorphic (`TreeCurve.smoothingRestrictIso`), provided the marks `m'` sit where
the smoothing puts those of `m` (the hypothesis `hm'` below). The classes of the restriction are
the classes of `C` of the components of `S`
(`TauCeti.NodalGluing.FlagPairData.restrictContractClassEquiv`), and its remaining nodes are the
nodes of `C` with `τ f = 0` between components of `S`. The two smoothings use the coordinate of
a base component on each class, and these may differ: on the class of a component of `S`, the
isomorphism is the Möbius transformation `TreeCurve.smoothingRestrictMoebius` that carries the
coordinate of the base component of the restriction to that of `C`, the transition matrix of the
branch matrices between the two base components. Since the transition matrices of the
restriction are those of `C` (`TreeCurve.transitionMatrix_restrict`), and transition matrices
within a class compose up to a scalar
(`TreeCurve.ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq`), this Möbius
transformation after that of a component `u` in the restriction is that of `u` in `C`
(`TreeCurve.smoothingRestrictMoebius_smul_smoothingMoebius_smul`).

So under the isomorphism the map `TreeCurve.smoothingIncl` of the restriction into its smoothing
is the map `TreeCurve.smoothingIncl` of `C` on the points of components of `S`, followed by the
inclusion `TauCeti.NodalGluing.FlagPairData.restrictGluedIncl` of the glued curve of the restricted
smoothed tree into that of the smoothed tree
(`TreeCurve.restrictGluedIncl_smoothingRestrictIso_smoothingIncl`).

A tree given as a restriction only up to unfolding, such as the segment of a trajectory domain,
may have coordinates and gluing parameters that agree only propositionally with those that the
isomorphism takes. Smoothings of one tree at equal coordinates and equal gluing parameters are
isomorphic by the identity on each class (`TreeCurve.smoothingIsoOfEq`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingRestrictIso`: the isomorphism from the
  smoothing of the restriction to the restriction of the smoothing.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIsoOfEq`: the isomorphism between smoothings
  of one tree at equal coordinate matrices and equal gluing parameters.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.isConvex_serreGraph_smoothing_image`: the classes of
  the components of `S` are convex in the dual tree of the smoothed tree.
* `SymplecticGeometry.StableCurve.TreeCurve.restrictIncl_smoothingRestrictIso_mk`: the isomorphism
  acts on each class by the Möbius transformation `TreeCurve.smoothingRestrictMoebius`.
* `SymplecticGeometry.StableCurve.TreeCurve.restrictIncl_smoothingRestrictIso_smoothingIncl`,
  `SymplecticGeometry.StableCurve.TreeCurve.restrictGluedIncl_smoothingRestrictIso_smoothingIncl`:
  the isomorphism carries the map `TreeCurve.smoothingIncl` of the restriction to that of `C`
  composed with `TreeCurve.restrictIncl`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing
open scoped Matrix Manifold ContDiff

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L L' : Type*} {C : TreeCurve L} {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ} {S : Set C.V}

/-! ### The classes of a convex set in the smoothed tree -/

section Convex

variable (τ) (h : ∃ r, C.NeckDiscs Z y τ r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)

/-- **The classes of a convex set are convex in the smoothed tree.** For a convex set `S` of
components of `C`, the classes of the components of `S` form a convex set of the dual tree of the
tree smoothed at the nodes with nonzero gluing parameter. -/
theorem isConvex_serreGraph_smoothing_image (hS : (serreGraph C.data).IsConvex S) :
    (serreGraph (C.smoothing τ h hy).data).IsConvex
      ((C.smoothingComponentEquiv τ h hy).symm '' (C.data.contractClass {f | τ f ≠ 0} '' S)) := by
  rw [(C.smoothing τ h hy).isTree.isAcyclic.isConvex_iff_forall_isBetween]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩ x hx
  obtain ⟨v, rfl⟩ : ∃ v, (C.smoothingComponentEquiv τ h hy).symm
      (C.data.contractClass {f | τ f ≠ 0} v) = x := by
    obtain ⟨v, hv⟩ := C.data.contractClass_surjective {f | τ f ≠ 0}
      (C.smoothingComponentEquiv τ h hy x)
    exact ⟨v, by rw [hv, Equiv.symm_apply_apply]⟩
  obtain ⟨v', hv', hbet⟩ := isBetween_serreGraph_smoothing_iff.1 hx
  rw [← hv']
  exact mem_image_of_mem _ (mem_image_of_mem _ (hS.mem_of_isBetween ha hb hbet))

end Convex

/-! ### The Möbius transformations of the classes -/

section Moebius

variable [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty)
  (m : Marking (C.data.restrict S) L')

variable (Z τ) in
/-- **The change of coordinate on a class of the restriction.** For a class `c` of the
restriction of the gluing data of `C` to `S`, contracted at the nodes with nonzero gluing
parameter, the Möbius transformation `TreeCurve.smoothingMoebius` of `C` at the base component
of `c`: it carries the coordinate of the base component of `c` in the restriction to that of the
base component of its class in `C`. -/
def smoothingRestrictMoebius
    (c : (C.data.restrict S).ContractClass {f | (τ ∘ Subtype.val) f ≠ 0}) : GL (Fin 2) ℂ :=
  C.smoothingMoebius Z τ ((C.data.restrict S).contractBase _ c).val

omit [DecidablePred (· ∈ S)] in
variable (Z τ) in
theorem smoothingRestrictMoebius_def
    (c : (C.data.restrict S).ContractClass {f | (τ ∘ Subtype.val) f ≠ 0}) :
    smoothingRestrictMoebius Z τ c =
      C.smoothingMoebius Z τ ((C.data.restrict S).contractBase _ c).val :=
  (rfl)

/-- **The Möbius transformations of the restriction and of `C` agree up to the change of
coordinate on the class.** For invertible coordinate matrices and a component `u` of `S`, the
Möbius transformation of `u` in the restriction, followed by the change of coordinate
`TreeCurve.smoothingRestrictMoebius` on its class, is the Möbius transformation of `u` in `C`. -/
theorem smoothingRestrictMoebius_smul_smoothingMoebius_smul (hZ : ∀ e, (Z e).det ≠ 0) (u : S)
    (z : OnePoint ℂ) :
    smoothingRestrictMoebius Z τ ((C.data.restrict S).contractClass _ u) •
        ((C.restrict S hS hne m).smoothingMoebius (Z ∘ (serreGraphRestrictHom C.data S).mapE)
          (τ ∘ Subtype.val) u • z) =
      C.smoothingMoebius Z τ u.val • z := by
  set b := (C.data.restrict S).contractBase {f | (τ ∘ Subtype.val) f ≠ 0}
    ((C.data.restrict S).contractClass _ u)
  have hZ' : ∀ e, ((Z ∘ (serreGraphRestrictHom C.data S).mapE) e).det ≠ 0 := fun e ↦ hZ _
  have hb : (C.data.restrict S).contractClass {f | (τ ∘ Subtype.val) f ≠ 0} b =
      (C.data.restrict S).contractClass _ u :=
    FlagPairData.contractClass_contractBase _ _ _
  have hbu : C.data.contractClass {f | τ f ≠ 0} b.val = C.data.contractClass _ u.val := by
    have h₁ := congrArg Subtype.val
      (FlagPairData.restrictContractClassEquiv_contractClass (N := {f | τ f ≠ 0}) hS b)
    have h₂ := congrArg Subtype.val
      (FlagPairData.restrictContractClassEquiv_contractClass (N := {f | τ f ≠ 0}) hS u)
    exact h₁.symm.trans ((congrArg (fun x ↦
      (FlagPairData.restrictContractClassEquiv C.data {f | τ f ≠ 0} S hS x).val) hb).trans h₂)
  have hv : (C.restrict S hS hne m).transitionMatrix
      ((C.restrict S hS hne m).branchMatrix (Z ∘ (serreGraphRestrictHom C.data S).mapE)
        (τ ∘ Subtype.val)) b u *ᵥ OnePoint.toHomogeneous z ≠ 0 := fun h0 ↦
    OnePoint.toHomogeneous_ne_zero z (Matrix.eq_zero_of_mulVec_eq_zero
      (det_transitionMatrix_branchMatrix_ne_zero_of_contractClass_eq hZ' (fun _ hf ↦ hf) hb) h0)
  rw [smoothingRestrictMoebius_def, (C.restrict S hS hne m).smoothingMoebius_smul _ hZ',
    C.smoothingMoebius_smul_ofHomogeneous τ hZ _ hv, C.smoothingMoebius_smul τ hZ,
    branchMatrix_restrict, transitionMatrix_restrict, hbu]
  exact ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq hZ (fun _ hf ↦ hf)
    ((FlagPairData.contractClass_contractBase _ _ _).trans hbu.symm) _ _

end Moebius

/-! ### The isomorphism -/

section Iso

variable [DecidablePred (· ∈ S)] (hS : (serreGraph C.data).IsConvex S) (hne : S.Nonempty)
  {m : Marking (C.data.restrict S) L'} (h : ∃ r, C.NeckDiscs Z y τ r)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hN : ∀ f, τ f ≠ 0 → (C.data.fst f ∈ S ↔ C.data.snd f ∈ S))
  {y' : (C.restrict S hS hne m).Flag × Bool ⊕ L' → Fin 2 → ℂ}
  (hinl : ∀ e, y' (.inl e) = y (.inl ((serreGraphRestrictHom C.data S).mapE e)))
  (hinr : ∀ l, ∃ q, C.restrictIncl S (m.point l) = C.marking.specialPoint q ∧
    y' (.inr l) = y q)

/-- The classes of the restriction, as classes of components of `S` in the smoothed tree. -/
private def smoothingRestrictComponentEquiv :
    ((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
        (exists_neckDiscs_restrict h hinl hinr)
        (eq_of_det_eq_zero_restrict hy hinl hinr)).V ≃
      ((C.smoothingComponentEquiv τ h hy).symm '' (C.data.contractClass {f | τ f ≠ 0} '' S)) :=
  ((C.restrict S hS hne m).smoothingComponentEquiv _ _ _).trans
    ((FlagPairData.restrictContractClassEquiv C.data {f | τ f ≠ 0} S hS).trans
      ((C.smoothingComponentEquiv τ h hy).symm.image _))

include hN in
/-- The remaining nodes of the restriction, as nodes of the smoothed tree between classes of
components of `S` (`TauCeti.NodalGluing.FlagPairData.restrictContractNodesEquiv`). -/
private def smoothingRestrictNodeEquiv :
    ((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
        (exists_neckDiscs_restrict h hinl hinr)
        (eq_of_det_eq_zero_restrict hy hinl hinr)).Flag ≃
      {g : (C.smoothing τ h hy).Flag // (C.smoothing τ h hy).data.fst g ∈
          (C.smoothingComponentEquiv τ h hy).symm '' (C.data.contractClass {f | τ f ≠ 0} '' S) ∧
        (C.smoothing τ h hy).data.snd g ∈
          (C.smoothingComponentEquiv τ h hy).symm '' (C.data.contractClass {f | τ f ≠ 0} '' S)} :=
  ((C.restrict S hS hne m).smoothingNodeEquiv _ _ _).trans <|
    (Equiv.subtypeEquivRight fun _ ↦ not_not.symm).trans <|
    (FlagPairData.restrictContractNodesEquiv {f | τ f ≠ 0} S hN).trans <|
    ((Equiv.subtypeEquivRight fun _ ↦ not_not).trans
      (C.smoothingNodeEquiv τ h hy).symm).subtypeEquiv fun g ↦ by
        rw [mem_image_equiv, mem_image_equiv, Equiv.symm_symm, smoothingComponentEquiv_fst,
          smoothingComponentEquiv_snd, Equiv.trans_apply, Equiv.apply_symm_apply,
          Equiv.subtypeEquivRight_apply_coe, FlagPairData.fst_contractNodes,
          FlagPairData.snd_contractNodes]

private theorem coe_smoothingNodeEquiv_smoothingRestrictNodeEquiv
    (f : ((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
        (exists_neckDiscs_restrict h hinl hinr)
        (eq_of_det_eq_zero_restrict hy hinl hinr)).Flag) :
    (C.smoothingNodeEquiv τ h hy (smoothingRestrictNodeEquiv hS hne h hy hN hinl hinr f).val :
        C.Flag) =
      ((C.restrict S hS hne m).smoothingNodeEquiv _ _ _ f : (C.restrict S hS hne m).Flag).val := by
  simp only [smoothingRestrictNodeEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.apply_symm_apply, Equiv.subtypeEquivRight_apply_coe,
    FlagPairData.coe_restrictContractNodesEquiv]

private theorem coe_smoothingRestrictComponentEquiv_symm (u : S) :
    (smoothingRestrictComponentEquiv hS hne h hy hinl hinr
        (((C.restrict S hS hne m).smoothingComponentEquiv _ _ _).symm
          ((C.data.restrict S).contractClass _ u)) : (C.smoothing τ h hy).V) =
      (C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ u.val) := by
  simp only [smoothingRestrictComponentEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.image_apply_coe]
  exact congrArg _ (congrArg Subtype.val
    (FlagPairData.restrictContractClassEquiv_contractClass (N := {f | τ f ≠ 0}) hS u))

/-- The point of the class of `u` in the smoothing of the restriction, at the image of `z` under
the Möbius transformation of `u`, goes to the point of the class of `u` in the smoothing of `C`
at the image of `z` under the Möbius transformation of `u` in `C`. -/
private theorem restrictIncl_smoothingRestrict_mk (u : S) (z : OnePoint ℂ) :
    (C.smoothing τ h hy).restrictIncl _
        (⟨smoothingRestrictComponentEquiv hS hne h hy hinl hinr
            (((C.restrict S hS hne m).smoothingComponentEquiv _ _ _).symm
              ((C.data.restrict S).contractClass _ u)),
          smoothingRestrictMoebius Z τ ((C.data.restrict S).contractClass _ u) •
            ((C.restrict S hS hne m).smoothingMoebius (Z ∘ (serreGraphRestrictHom C.data S).mapE)
              (τ ∘ Subtype.val) u • z)⟩ :
          Σ _ : ((C.smoothingComponentEquiv τ h hy).symm ''
            (C.data.contractClass {f | τ f ≠ 0} '' S)), OnePoint ℂ) =
      ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ u.val),
        C.smoothingMoebius Z τ u.val • z⟩ := by
  rw [restrictIncl_mk, coe_smoothingRestrictComponentEquiv_symm,
    smoothingRestrictMoebius_smul_smoothingMoebius_smul hS hne m
      (Classical.choose_spec h).det_ne_zero]

variable (hy₀ : ∀ p, y p ≠ 0)
  (m' : Marking ((C.smoothing τ h hy).data.restrict
    ((C.smoothingComponentEquiv τ h hy).symm '' (C.data.contractClass {f | τ f ≠ 0} '' S))) L')
  (hm' : ∀ l, (C.smoothing τ h hy).restrictIncl _ (m'.point l) =
    ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ (m.point l).1.val),
      C.smoothingMoebius Z τ (m.point l).1.val • OnePoint.ofHomogeneous (y' (.inr l))⟩)

include hy₀ in
/-- A special point of the smoothing of the restriction, moved by the change of coordinate of its
class, sits in the smoothing of `C` on the class of its component, at the image of the point of
its vector under the Möbius transformation of its component in `C`. -/
private theorem restrictIncl_smoothingRestrict_specialPoint
    (p : ((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
        (exists_neckDiscs_restrict h hinl hinr)
        (eq_of_det_eq_zero_restrict hy hinl hinr)).Flag × Bool ⊕ L') :
    (C.smoothing τ h hy).restrictIncl _
        (⟨smoothingRestrictComponentEquiv hS hne h hy hinl hinr
            (((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
              (exists_neckDiscs_restrict h hinl hinr)
              (eq_of_det_eq_zero_restrict hy hinl hinr)).marking.specialPoint p).1,
          smoothingRestrictMoebius Z τ ((C.restrict S hS hne m).smoothingComponentEquiv _ _ _
            (((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
              (exists_neckDiscs_restrict h hinl hinr)
              (eq_of_det_eq_zero_restrict hy hinl hinr)).marking.specialPoint p).1) •
            (((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
              (exists_neckDiscs_restrict h hinl hinr)
              (eq_of_det_eq_zero_restrict hy hinl hinr)).marking.specialPoint p).2⟩ :
          Σ _ : ((C.smoothingComponentEquiv τ h hy).symm ''
            (C.data.contractClass {f | τ f ≠ 0} '' S)), OnePoint ℂ) =
      ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _
          ((C.restrict S hS hne m).marking.specialPoint
            ((C.restrict S hS hne m).smoothingSpecialPointIndex _ _ _ p)).1.val),
        C.smoothingMoebius Z τ ((C.restrict S hS hne m).marking.specialPoint
            ((C.restrict S hS hne m).smoothingSpecialPointIndex _ _ _ p)).1.val •
          OnePoint.ofHomogeneous
            (y' ((C.restrict S hS hne m).smoothingSpecialPointIndex _ _ _ p))⟩ := by
  have hZ := (Classical.choose_spec h).det_ne_zero
  have hy'₀ : ∀ q, y' q ≠ 0 := by
    rintro (e | l)
    · rw [hinl]
      exact hy₀ _
    · obtain ⟨q, -, hq⟩ := hinr l
      rw [hq]
      exact hy₀ q
  rw [specialPoint_smoothing]
  simp only [Equiv.apply_symm_apply]
  rw [← smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint (C := C.restrict S hS hne m)
    (Z := Z ∘ (serreGraphRestrictHom C.data S).mapE) _ (fun e ↦ hZ _) (hy'₀ _)]
  exact restrictIncl_smoothingRestrict_mk hS hne h hy hinl hinr _ _


include hy₀ in
/-- The change of coordinate of the classes carries the flag points of the smoothing of the
restriction to the flag points of the restriction of the smoothing. -/
private theorem sigmaCongr_flagPoint_smoothingRestrict
    (e : ((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
        (exists_neckDiscs_restrict h hinl hinr)
        (eq_of_det_eq_zero_restrict hy hinl hinr)).Flag × Bool) :
    Diffeomorph.sigmaCongr (smoothingRestrictComponentEquiv hS hne h hy hinl hinr)
        (fun c ↦ Diffeomorph.constSmul 𝓘(ℂ) ∞ (smoothingRestrictMoebius Z τ
          ((C.restrict S hS hne m).smoothingComponentEquiv _ _ _ c)))
        (flagPoint ((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
          (exists_neckDiscs_restrict h hinl hinr)
          (eq_of_det_eq_zero_restrict hy hinl hinr)).data e) =
      flagPoint ((C.smoothing τ h hy).data.restrict
          ((C.smoothingComponentEquiv τ h hy).symm '' (C.data.contractClass {f | τ f ≠ 0} '' S)))
        ((smoothingRestrictNodeEquiv hS hne h hy hN hinl hinr).prodCongr (Equiv.refl Bool) e) := by
  have hZ := (Classical.choose_spec h).det_ne_zero
  apply (C.smoothing τ h hy).injective_restrictIncl
  rw [Diffeomorph.sigmaCongr_apply, Diffeomorph.constSmul_apply, restrictIncl_flagPoint,
    ← Marking.specialPoint_inl, ← Marking.specialPoint_inl,
    restrictIncl_smoothingRestrict_specialPoint hS hne h hy hinl hinr hy₀, specialPoint_smoothing]
  obtain ⟨f, b⟩ := e
  simp only [smoothingSpecialPointIndex_inl, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply]
  have hX := congrArg Sigma.fst (C.restrictIncl_specialPoint_restrict_inl hS hne m
    ((((C.restrict S hS hne m).smoothingNodeEquiv _ _ _ f : (C.restrict S hS hne m).Flag)), b))
  rw [fst_restrictIncl, serreGraphRestrictHom_mapE] at hX
  rw [hX, hinl, serreGraphRestrictHom_mapE,
    C.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ hZ (hy₀ _),
    coe_smoothingNodeEquiv_smoothingRestrictNodeEquiv]

include hy₀ hm' in
/-- The change of coordinate of the classes carries the marks of the smoothing of the restriction
to the marks `m'`. -/
private theorem sigmaCongr_point_smoothingRestrict (l : L') :
    Diffeomorph.sigmaCongr (smoothingRestrictComponentEquiv hS hne h hy hinl hinr)
        (fun c ↦ Diffeomorph.constSmul 𝓘(ℂ) ∞ (smoothingRestrictMoebius Z τ
          ((C.restrict S hS hne m).smoothingComponentEquiv _ _ _ c)))
        (((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
          (exists_neckDiscs_restrict h hinl hinr)
          (eq_of_det_eq_zero_restrict hy hinl hinr)).marking.point l) = m'.point l := by
  apply (C.smoothing τ h hy).injective_restrictIncl
  rw [Diffeomorph.sigmaCongr_apply, Diffeomorph.constSmul_apply, ← Marking.specialPoint_inr,
    restrictIncl_smoothingRestrict_specialPoint hS hne h hy hinl hinr hy₀, hm',
    smoothingSpecialPointIndex_inr, Marking.specialPoint_inr, marking_restrict]

variable [DecidablePred (· ∈ (C.smoothingComponentEquiv τ h hy).symm ''
    (C.data.contractClass {f | τ f ≠ 0} '' S))]

/-- **Smoothing commutes with restricting to a union of classes.** Let `S` be a convex nonempty set
of components of `C` such that each node with `τ f ≠ 0` has both ends in `S` or both outside `S`,
let `y` be nonzero, and let the vectors `y'` of the special points of the restriction
`C.restrict S hS hne m` agree with `y` at the flag points of the nodes kept and at the special
points of `C` where the marks of `m` sit. Let `m'` be marks on the restriction of the smoothed tree
`C.smoothing τ h hy` to the classes of the components of `S`, each at the image under the Möbius
transformation of `C` of the point of the vector of the mark of the same label of `m`. Then the
restriction smoothed at the gluing parameters of its nodes is isomorphic to the restriction of the
smoothed tree with the marks `m'`. On each class, the isomorphism is the change of coordinate
`TreeCurve.smoothingRestrictMoebius` (`TreeCurve.restrictIncl_smoothingRestrictIso_mk`). -/
def smoothingRestrictIso :
    ((C.restrict S hS hne m).smoothing (τ ∘ Subtype.val)
        (exists_neckDiscs_restrict h hinl hinr)
        (eq_of_det_eq_zero_restrict hy hinl hinr)).Iso
      ((C.smoothing τ h hy).restrict _ (isConvex_serreGraph_smoothing_image τ h hy hS)
        ((hne.image _).image _) m') :=
  Iso.mk' (NodalGluing.Iso.ofBranchEquiv (smoothingRestrictComponentEquiv hS hne h hy hinl hinr)
      (fun c ↦ Diffeomorph.constSmul 𝓘(ℂ) ∞ (smoothingRestrictMoebius Z τ
        ((C.restrict S hS hne m).smoothingComponentEquiv _ _ _ c)))
      ((smoothingRestrictNodeEquiv hS hne h hy hN hinl hinr).prodCongr (Equiv.refl Bool))
      (fun _ ↦ rfl) (sigmaCongr_flagPoint_smoothingRestrict hS hne h hy hN hinl hinr hy₀))
    fun l ↦ (NodalGluing.Iso.ofBranchEquiv_apply _ _ _).trans
      ((Diffeomorph.sigmaCongr_apply _ _ _).symm.trans
        (sigmaCongr_point_smoothingRestrict hS hne h hy hinl hinr hy₀ m' hm' l))

/-- **The isomorphism on each class.** `TreeCurve.smoothingRestrictIso` sends the point `z` of the
class of a component `u` of `S` in the smoothing of the restriction to the point of the class of
`u` in the smoothing of `C` (read there by `TreeCurve.restrictIncl`), at the image of `z` under
the change of coordinate `TreeCurve.smoothingRestrictMoebius` of the class. -/
theorem restrictIncl_smoothingRestrictIso_mk (u : S) (z : OnePoint ℂ) :
    (C.smoothing τ h hy).restrictIncl _ (smoothingRestrictIso hS hne h hy hN hinl hinr hy₀ m' hm'
        ⟨((C.restrict S hS hne m).smoothingComponentEquiv _ _ _).symm
          ((C.data.restrict S).contractClass _ u), z⟩) =
      ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ u.val),
        smoothingRestrictMoebius Z τ ((C.data.restrict S).contractClass _ u) • z⟩ := by
  rw [smoothingRestrictIso, Iso.coe_mk']
  -- `rw` cannot use `ofBranchEquiv_apply` here: the proof that the bijection of branches commutes
  -- with exchanging the branches has its type only up to unfolding.
  refine (congrArg _ (NodalGluing.Iso.ofBranchEquiv_apply _ _ _)).trans ?_
  rw [Diffeomorph.constSmul_apply, restrictIncl_mk, coe_smoothingRestrictComponentEquiv_symm,
    Equiv.apply_symm_apply]

/-- **`TreeCurve.smoothingIncl` of the restriction and of `C`.** On the normalization, the
isomorphism `TreeCurve.smoothingRestrictIso` carries the point by which
`TreeCurve.smoothingIncl` of the restriction represents a point `p` of a component of `S` to the
point by which `TreeCurve.smoothingIncl` of `C` represents `C.restrictIncl S p`. -/
theorem restrictIncl_smoothingRestrictIso_smoothingIncl (p : Σ _ : S, OnePoint ℂ) :
    (C.smoothing τ h hy).restrictIncl _ (smoothingRestrictIso hS hne h hy hN hinl hinr hy₀ m' hm'
        ⟨((C.restrict S hS hne m).smoothingComponentEquiv _ _ _).symm
          ((C.data.restrict S).contractClass _ p.1),
        (C.restrict S hS hne m).smoothingMoebius (Z ∘ (serreGraphRestrictHom C.data S).mapE)
          (τ ∘ Subtype.val) p.1 • p.2⟩) =
      ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ (C.restrictIncl S p).1),
        C.smoothingMoebius Z τ (C.restrictIncl S p).1 • (C.restrictIncl S p).2⟩ := by
  rw [restrictIncl_smoothingRestrictIso_mk, fst_restrictIncl, snd_restrictIncl,
    smoothingRestrictMoebius_smul_smoothingMoebius_smul hS hne m
      (Classical.choose_spec h).det_ne_zero]

/-- **The isomorphism carries `TreeCurve.smoothingIncl` of the restriction to that of `C`.** For a
point `p` of a component of `S`, the image under `TreeCurve.smoothingRestrictIso` of
`TreeCurve.smoothingIncl` of the restriction at `p`, read in the glued curve of the smoothed tree
by `TauCeti.NodalGluing.FlagPairData.restrictGluedIncl`, is `TreeCurve.smoothingIncl` of `C` at
`C.restrictIncl S p`. -/
theorem restrictGluedIncl_smoothingRestrictIso_smoothingIncl (p : Σ _ : S, OnePoint ℂ) :
    (C.smoothing τ h hy).data.restrictGluedIncl
        ((C.smoothingComponentEquiv τ h hy).symm '' (C.data.contractClass {f | τ f ≠ 0} '' S))
        ((smoothingRestrictIso hS hne h hy hN hinl hinr hy₀ m' hm').toIso.gluedCurveHomeomorph
          ((C.restrict S hS hne m).smoothingIncl (τ ∘ Subtype.val)
            (exists_neckDiscs_restrict h hinl hinr)
            (eq_of_det_eq_zero_restrict hy hinl hinr) p)) =
      C.smoothingIncl τ h hy (C.restrictIncl S p) := by
  rw [smoothingIncl_def, NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso,
    FlagPairData.restrictGluedIncl_mk, ← restrictIncl_def,
    restrictIncl_smoothingRestrictIso_smoothingIncl, smoothingIncl_def]

end Iso

/-! ### Smoothings at equal data -/

section OfEq

variable {Z' : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {τ' : C.Flag → ℂ}

/-- **Smoothings at equal data are isomorphic.** If the coordinate matrices `Z` and `Z'` agree,
and so do the gluing parameters `τ` and `τ'`, the smoothings of `C` at `τ` in the coordinates `Z`
and at `τ'` in the coordinates `Z'` are isomorphic, by the identity on each class
(`TreeCurve.smoothingIsoOfEq_mk`). -/
def smoothingIsoOfEq (hZ : Z = Z') (hτ : τ = τ') (h : ∃ r, C.NeckDiscs Z y τ r)
    (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) :
    (C.smoothing τ h hy).Iso (C.smoothing τ' h' hy) := by
  subst hZ hτ
  exact AuxiliaryIso.refl _ _ _

/-- At the same coordinates and gluing parameters, `TreeCurve.smoothingIsoOfEq` is the
identity. -/
theorem smoothingIsoOfEq_rfl (h h' : ∃ r, C.NeckDiscs Z y τ r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) :
    smoothingIsoOfEq rfl rfl h h' hy = AuxiliaryIso.refl _ _ _ :=
  (rfl)

/-- `TreeCurve.smoothingIsoOfEq` sends the point `z` of the class of a component `v` to the point
`z` of the class of `v`. -/
theorem smoothingIsoOfEq_mk (hZ : Z = Z') (hτ : τ = τ') (h : ∃ r, C.NeckDiscs Z y τ r)
    (h' : ∃ r, C.NeckDiscs Z' y τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q) (v : C.V) (z : OnePoint ℂ) :
    smoothingIsoOfEq hZ hτ h h' hy
        ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v), z⟩ =
      ⟨(C.smoothingComponentEquiv τ' h' hy).symm (C.data.contractClass _ v), z⟩ := by
  subst hZ hτ
  rw [smoothingIsoOfEq_rfl, AuxiliaryIso.refl_apply]

end OfEq

end TreeCurve

end SymplecticGeometry.StableCurve

end
