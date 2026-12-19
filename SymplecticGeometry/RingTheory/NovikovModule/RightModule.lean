/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.RingTheory.NovikovModule.Convolution
public import SymplecticGeometry.RingTheory.NovikovModule.FinitelyGraded
public import SymplecticGeometry.RingTheory.NovikovSeries.FinitelyGraded
public import TauCeti.Algebra.Homology.DG.Module.Right.Defs
public import TauCeti.Algebra.Module.GradedModule.Opposite

/-!
# The Novikov completion as a right module over the Novikov ring

Let an additive group `H` act on a type `T` with a grading `gr : T → ℤ` and an action
`a : T → ℝ`, compatibly with a degree `G : Hᵃᵒᵖ →+ ℤ` and a period `N : H →+ ℝ`:
`gr (h +ᵥ p) = G (op h) + gr p` and `a (h +ᵥ p) = a p + N h`. Let `N' : Hᵃᵒᵖ →+ ℝ` be the period
read on the opposite group, `N' (op h) = N h`.

The finitely graded Novikov ring `novikovRing R G N'` of `Hᵃᵒᵖ` acts on the right on the Novikov
completion `novikovCompletion R gr a`: an element `b` acts through the series on `H` with the same
coefficients (`SymplecticGeometry.novikovRing.opToNovikovSeries`, through
`TauCeti.NovikovSeries.opAlgEquiv`) by Tau Ceti's convolution action
`TauCeti.NovikovModule.convolutionModule`,

`(op b • x) p = ∑ᶠ h, b.coeff (op h) * x (-h +ᵥ p)`.

Right modules over the ring of `Hᵃᵒᵖ` are left modules over the ring of `H`, so this is the
action of formal sums of elements of `H` on formal sums of generators. The action needs no
assumption on the orbits: there may be infinitely many, and the action need not be free.

The action is graded for the grading of the completion by the degree `gr`, and so, with zero
differentials, the completion is a differential graded right module over the Novikov ring.

## Main definitions

* `SymplecticGeometry.novikovCompletion.rightModule`: the right module structure of the
  completion over the finitely graded Novikov ring of `Hᵃᵒᵖ`.
* `SymplecticGeometry.novikovCompletion.grading`: the elements of the completion of degree `k`.

## Main results

* `SymplecticGeometry.smul_mem_novikovCompletion`: the convolution with a Novikov series that
  meets finitely many degrees preserves the completion.
* `SymplecticGeometry.novikovCompletion.coe_smul`,
  `SymplecticGeometry.novikovCompletion.op_smul_val`: the action, and its coefficients.
* `SymplecticGeometry.novikovCompletion.isScalarTower`: the action is `R`-linear.
* `SymplecticGeometry.novikovCompletion.decomposition`: the completion is the direct sum of its
  pieces of each degree, with `SymplecticGeometry.novikovCompletion.coe_decompose_apply`.
* `SymplecticGeometry.novikovCompletion.gradedSMul`: the action adds degrees.
* `SymplecticGeometry.novikovCompletion.isDGRightModule`: with zero differentials, the completion
  is a differential graded right module over the Novikov ring, by Tau Ceti's
  `TauCeti.isDGRightModule_zero`.
* `SymplecticGeometry.novikovCompletion.smul_eq_module_smul`: on a finite union of torsors the
  action is Tau Ceti's `TauCeti.NovikovModule.module`, read through `opToNovikovSeries`.

The grading and the results that use it are stated over a commutative ring, where the internal
direct sum follows from Tau Ceti's `DirectSum.isInternal_submodule_comap_subtype`; the
differential graded structure needs a ring in any case.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], the Novikov rings and modules of §7.
-/

public section

noncomputable section

open TauCeti AddOpposite
open scoped DirectSum

namespace SymplecticGeometry

variable {R H T : Type*} [AddGroup H] [AddAction H T]
  {gr : T → ℤ} {a : T → ℝ} {N : H →+ ℝ}

section CommSemiring

variable [CommSemiring R]

/-- If the action of `H` raises the action `a` by the period `N`, then the potential `-a` of the
completion is lowered by `N`, as Tau Ceti's convolution action asks. -/
theorem neg_vadd_eq_of_vadd_eq (ha : ∀ (h : H) (p : T), a (h +ᵥ p) = a p + N h) (h : H) (p : T) :
    (-a) (h +ᵥ p) = (-a) p - N h := by
  simp only [Pi.neg_apply, ha]
  ring

/-- The convolution with a Novikov series whose support meets finitely many degrees of `g`
preserves the Novikov completion, when `H` shifts the degree `gr` by `g`. -/
theorem smul_mem_novikovCompletion (ha : ∀ (h : H) (p : T), a (h +ᵥ p) = a p + N h)
    {g : H → ℤ} (hgr : ∀ h p, gr (h +ᵥ p) = g h + gr p) {c : NovikovSeries R H N}
    (hc : (g '' c.support).Finite) {x : NovikovModule R (-a)}
    (hx : x ∈ novikovCompletion R gr a) :
    (letI := NovikovModule.convolutionModule (R := R) (neg_vadd_eq_of_vadd_eq ha); c • x) ∈
      novikovCompletion R gr a := by
  rw [mem_novikovCompletion_iff] at hx ⊢
  refine (hc.image2 (· + ·) hx).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h, hh, hxh⟩ :=
    NovikovModule.exists_of_convolutionModule_smul_val_ne_zero (neg_vadd_eq_of_vadd_eq ha) hp
  refine ⟨g h, ⟨h, NovikovSeries.mem_support.2 hh, rfl⟩, gr (-h +ᵥ p), ⟨_, hxh, rfl⟩, ?_⟩
  exact (hgr h (-h +ᵥ p)).symm.trans (congrArg gr (vadd_neg_vadd h p))

namespace novikovCompletion

variable {G : Hᵃᵒᵖ →+ ℤ} {N' : Hᵃᵒᵖ →+ ℝ}

section Module

variable (hN : ∀ h, N' (op h) = N h) (ha : ∀ (h : H) (p : T), a (h +ᵥ p) = a p + N h)
  (hgr : ∀ (h : H) (p : T), gr (h +ᵥ p) = G (op h) + gr p)

/-- The right action of the Novikov ring of `Hᵃᵒᵖ` on the completion: the `smul` field of
`rightModule`. -/
@[instance_reducible]
private def rightSMul : SMul (novikovRing R G N')ᵐᵒᵖ (novikovCompletion R gr a) :=
  letI := NovikovModule.convolutionModule (R := R) (neg_vadd_eq_of_vadd_eq ha)
  ⟨fun b x => ⟨novikovRing.opToNovikovSeries hN b • (x : NovikovModule R (-a)),
    smul_mem_novikovCompletion ha hgr (novikovRing.finite_image_support_opToNovikovSeries hN b)
      x.property⟩⟩

/-- **The Novikov completion is a right module over the Novikov ring.** For an action of `H` on
`T` that shifts the degree `gr` by `G ∘ op` and the action `a` by the period `N`, the finitely
graded Novikov ring of `Hᵃᵒᵖ` acts on the right on the Novikov completion: `b` acts by
convolution with the series on `H` with the same coefficients (`coe_smul`, `op_smul_val`).
The orbits may be infinitely many. Install it with
`letI := novikovCompletion.rightModule (R := R) hN ha hgr`.

Milestone: *Homology groups of a flow category diagram* (`N2992`, `HMKGQ@1`), the module
structure of the Novikov completion over the Novikov ring of the group. -/
@[instance_reducible]
def rightModule : Module (novikovRing R G N')ᵐᵒᵖ (novikovCompletion R gr a) :=
  letI := NovikovModule.convolutionModule (R := R) (neg_vadd_eq_of_vadd_eq ha)
  letI := Module.compHom (NovikovModule R (-a))
    (novikovRing.opToNovikovSeries (R := R) (G := G) hN).toRingHom
  letI := rightSMul (R := R) (G := G) hN ha hgr
  Function.Injective.module _ (novikovCompletion R gr a).subtype.toAddMonoidHom
    Subtype.val_injective fun _ _ => rfl

/-- The right action of `b` is the convolution with the series on `H` with the same
coefficients. -/
theorem coe_smul (b : (novikovRing R G N')ᵐᵒᵖ) (x : novikovCompletion R gr a) :
    ((letI := rightModule (R := R) hN ha hgr; b • x : novikovCompletion R gr a) :
        NovikovModule R (-a)) =
      (letI := NovikovModule.convolutionModule (R := R) (neg_vadd_eq_of_vadd_eq ha);
        novikovRing.opToNovikovSeries hN b • (x : NovikovModule R (-a))) :=
  (rfl)

/-- The coefficients of the right action:
`(op b • x) p = ∑ᶠ h, b.coeff (op h) * x (-h +ᵥ p)`. -/
theorem op_smul_val (b : novikovRing R G N') (x : novikovCompletion R gr a) (p : T) :
    ((letI := rightModule (R := R) hN ha hgr; MulOpposite.op b • x : novikovCompletion R gr a) :
        NovikovModule R (-a)).val p =
      ∑ᶠ h, (b : NovikovSeries R Hᵃᵒᵖ N').coeff (op h) *
        (x : NovikovModule R (-a)).val (-h +ᵥ p) := by
  rw [coe_smul, NovikovModule.convolutionModule_smul_val]
  simp only [novikovRing.coeff_opToNovikovSeries, MulOpposite.unop_op]

/-- The right action of the Novikov ring is `R`-linear. -/
theorem isScalarTower :
    letI := rightModule (R := R) hN ha hgr
    IsScalarTower R (novikovRing R G N')ᵐᵒᵖ (novikovCompletion R gr a) := by
  let := rightModule (R := R) hN ha hgr
  let := NovikovModule.convolutionModule (R := R) (neg_vadd_eq_of_vadd_eq ha)
  have := NovikovModule.isScalarTower_convolutionModule (R := R) (neg_vadd_eq_of_vadd_eq ha)
  refine ⟨fun r b x => Subtype.ext ?_⟩
  rw [coe_smul, Submodule.coe_smul, coe_smul, map_smul, smul_assoc]

end Module

section Torsor

variable {ι : Type*} [Finite ι] {P : ι → Type*} [∀ i, AddTorsor H (P i)]
  {gr : (Σ i, P i) → ℤ} {a : (Σ i, P i) → ℝ} {G : Hᵃᵒᵖ →+ ℤ} {N' : Hᵃᵒᵖ →+ ℝ}
  (hN : ∀ h, N' (op h) = N h) (ha : ∀ (h : H) (p : Σ i, P i), a (h +ᵥ p) = a p + N h)
  (hgr : ∀ (h : H) (p : Σ i, P i), gr (h +ᵥ p) = G (op h) + gr p)

/-- **Comparison with Tau Ceti's Novikov action.** On a finite disjoint union of torsors, the
right action of an element `b` of the Novikov ring of `Hᵃᵒᵖ` on the completion is Tau Ceti's
action `TauCeti.NovikovModule.module` of the series on `H` that `b` corresponds to under
`TauCeti.NovikovSeries.opAlgEquiv`. -/
theorem smul_eq_module_smul (b : (novikovRing R G N')ᵐᵒᵖ) (x : novikovCompletion R gr a) :
    ((letI := rightModule (R := R) hN ha hgr; b • x : novikovCompletion R gr a) :
        NovikovModule R (-a)) =
      (letI := NovikovModule.module (R := R)
          (fun i h (p : P i) => neg_vadd_eq_of_vadd_eq ha h ⟨i, p⟩);
        novikovRing.opToNovikovSeries hN b • (x : NovikovModule R (-a))) := by
  rw [coe_smul]
  exact congrArg (fun M : Module (NovikovSeries R H N) (NovikovModule R (-a)) =>
      (letI := M; novikovRing.opToNovikovSeries hN b • (x : NovikovModule R (-a))))
    (NovikovModule.convolutionModule_eq_module (R := R)
      (fun i h (p : P i) => neg_vadd_eq_of_vadd_eq ha h ⟨i, p⟩))

end Torsor

end novikovCompletion

end CommSemiring

namespace novikovCompletion

variable [CommRing R] {G : Hᵃᵒᵖ →+ ℤ} {N' : Hᵃᵒᵖ →+ ℝ}

section Grading


variable (R gr a) in
/-- The elements of the Novikov completion of degree `k`: those whose nonzero coefficients sit at
generators of degree `k`. -/
def grading (k : ℤ) : Submodule R (novikovCompletion R gr a) :=
  (NovikovModule.gradeBy R (-a) gr k).comap (novikovCompletion R gr a).subtype

/-- An element of the completion has degree `k` exactly when it lies in Tau Ceti's homogeneous piece
of degree `k`. -/
theorem mem_grading_iff {k : ℤ} {x : novikovCompletion R gr a} :
    x ∈ grading R gr a k ↔ (x : NovikovModule R (-a)) ∈ NovikovModule.gradeBy R (-a) gr k :=
  Iff.rfl

/-- The Novikov completion is the internal direct sum of its elements of each degree. -/
theorem isInternal_grading : DirectSum.IsInternal (grading R gr a) :=
  DirectSum.isInternal_submodule_comap_subtype (NovikovModule.iSupIndep_gradeBy gr)
    novikovCompletion_def.symm

/-- The decomposition of the Novikov completion into its elements of each degree. -/
instance decomposition : DirectSum.Decomposition (grading R gr a) :=
  isInternal_grading.chooseDecomposition

/-- The component of degree `k` of an element of the completion is its homogeneous component
`TauCeti.NovikovModule.homogeneousComponent` of degree `k`. -/
@[simp]
theorem coe_decompose_apply (x : novikovCompletion R gr a) (k : ℤ) :
    ((DirectSum.decompose (grading R gr a) x k : novikovCompletion R gr a) :
        NovikovModule R (-a)) =
      NovikovModule.homogeneousComponent R (-a) gr k x := by
  have h := (InternalGrading.ofDecomposition (grading R gr a)).map_eq_map_decompose
    ((NovikovModule.homogeneousComponent R (-a) gr k).comp
      (novikovCompletion R gr a).subtype).toAddMonoidHom
    (fun j y hy hjk => by
      rw [InternalGrading.ofDecomposition_piece, mem_grading_iff] at hy
      exact NovikovModule.homogeneousComponent_eq_zero_of_mem_gradeBy hy hjk) x
  simp only [InternalGrading.coe_decompose_ofDecomposition_piece_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype] at h
  rw [h, NovikovModule.homogeneousComponent_of_mem_gradeBy
    (mem_grading_iff.1 (DirectSum.decompose (grading R gr a) x k).property)]

variable (hN : ∀ h, N' (op h) = N h) (ha : ∀ (h : H) (p : T), a (h +ᵥ p) = a p + N h)
  (hgr : ∀ (h : H) (p : T), gr (h +ᵥ p) = G (op h) + gr p)

/-- The right action of the Novikov ring adds degrees: an element of degree `i` of the ring sends
the elements of degree `j` of the completion to elements of degree `i + j`. -/
theorem gradedSMul :
    letI := rightModule (R := R) hN ha hgr
    SetLike.GradedSMul
      (InternalGrading.ofDecomposition
        ((novikovRing R G N').grading (NovikovSeries.gradeBy R N' G))).opposite.piece
      (grading R gr a) := by
  let := rightModule (R := R) hN ha hgr
  refine ⟨fun {i j b x} hb hx => ?_⟩
  rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece,
    Subalgebra.mem_grading_iff, NovikovSeries.mem_gradeBy_iff] at hb
  rw [mem_grading_iff, NovikovModule.mem_gradeBy_iff] at hx ⊢
  intro p hp
  rw [coe_smul] at hp
  obtain ⟨h, hh, hxh⟩ :=
    NovikovModule.exists_of_convolutionModule_smul_val_ne_zero (neg_vadd_eq_of_vadd_eq ha) hp
  rw [novikovRing.coeff_opToNovikovSeries] at hh
  have hi : G (op h) = i := hb (NovikovSeries.mem_support.2 hh)
  rw [vadd_eq_add, ← hi, ← hx _ hxh, ← hgr, vadd_neg_vadd]

/-- **The Novikov completion is a DG right module over the Novikov ring.** With zero
differentials on both, the Novikov completion, graded by `gr`, is a differential graded right
module over the finitely graded Novikov ring of `Hᵃᵒᵖ`, graded by `G`.

Milestone: *Homology groups of a flow category diagram* (`N2992`, `HMKGQ@1`), the differential
graded module structure of the Novikov completion over the Novikov ring, with zero
differential. -/
theorem isDGRightModule :
    letI := rightModule (R := R) hN ha hgr
    haveI := isScalarTower (R := R) hN ha hgr
    haveI := gradedSMul (R := R) hN ha hgr
    IsDGRightModule (A := novikovRing R G N') (M := novikovCompletion R gr a)
      (isDGAlgebra_zero ((novikovRing R G N').grading (NovikovSeries.gradeBy R N' G)))
      (grading R gr a) 0 :=
  letI := rightModule (R := R) hN ha hgr
  haveI := isScalarTower (R := R) hN ha hgr
  haveI := gradedSMul (R := R) hN ha hgr
  isDGRightModule_zero _

end Grading

end novikovCompletion

end SymplecticGeometry

end
