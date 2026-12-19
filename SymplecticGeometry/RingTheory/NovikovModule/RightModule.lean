/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.RingTheory.NovikovModule.Convolution
public import SymplecticGeometry.RingTheory.NovikovModule.FinitelyGraded
public import SymplecticGeometry.RingTheory.NovikovSeries.FinitelyGraded
public import SymplecticGeometry.RingTheory.NovikovSeries.Opposite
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
coefficients (`TauCeti.NovikovSeries.opAlgEquiv`) by Tau Ceti's convolution action
`TauCeti.NovikovModule.convolutionModule`,

`(op b • x) p = ∑ᶠ h, b.coeff (op h) * x (-h +ᵥ p)`.

Right modules over the ring of `Hᵃᵒᵖ` are left modules over the ring of `H`, so this is the
action of formal sums of elements of `H` on formal sums of generators. The action needs no
assumption on the orbits: there may be infinitely many, and the action need not be free.

The action is graded for the grading of the completion by the degree `gr`, and so, with zero
differentials, the completion is a differential graded right module over the Novikov ring.

## Main definitions

* `SymplecticGeometry.novikovRing.opToNovikovSeries`: an element of the opposite of the Novikov
  ring of `Hᵃᵒᵖ` read as a Novikov series on `H`, a ring homomorphism.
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

The proof of `SymplecticGeometry.novikovCompletion.isInternal_grading` follows that of
`SymplecticGeometry.novikovRing.isInternal_grading`, for the pieces of the completion.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], the Novikov rings and modules of §7.
-/

public section

noncomputable section

open TauCeti AddOpposite
open scoped DirectSum

namespace SymplecticGeometry

variable {R H T : Type*} [CommSemiring R] [AddGroup H] [AddAction H T]
  {gr : T → ℤ} {a : T → ℝ} {N : H →+ ℝ}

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

namespace novikovRing

variable {G : Hᵃᵒᵖ →+ ℤ} {N' : Hᵃᵒᵖ →+ ℝ} (hN : ∀ h, N' (op h) = N h)

/-- An element of the opposite of the finitely graded Novikov ring of `Hᵃᵒᵖ`, read as the Novikov
series on `H` with the same coefficients, through `TauCeti.NovikovSeries.opAlgEquiv`: a ring
homomorphism to the Novikov series on `H`. -/
def opToNovikovSeries : (novikovRing R G N')ᵐᵒᵖ →+* NovikovSeries R H N :=
  (RingEquiv.opOp (NovikovSeries R H N)).symm.toRingHom.comp
    (RingHom.op ((NovikovSeries.opAlgEquiv hN).symm.toRingHom.comp
      (novikovRing R G N').val.toRingHom))

/-- The coefficient at `h` of the series that `b` gives is the coefficient of `b` at `op h`. -/
@[simp]
theorem coeff_opToNovikovSeries (b : (novikovRing R G N')ᵐᵒᵖ) (h : H) :
    (opToNovikovSeries hN b).coeff h = (b.unop : NovikovSeries R Hᵃᵒᵖ N').coeff (op h) :=
  NovikovSeries.coeff_unop_opAlgEquiv_symm hN (b.unop : NovikovSeries R Hᵃᵒᵖ N') h

/-- The ring homomorphism `opToNovikovSeries` is `R`-linear. -/
@[simp]
theorem opToNovikovSeries_smul (r : R) (b : (novikovRing R G N')ᵐᵒᵖ) :
    opToNovikovSeries hN (r • b) = r • opToNovikovSeries hN b := by
  ext h
  simp only [coeff_opToNovikovSeries, NovikovSeries.coeff_smul, MulOpposite.unop_smul,
    Subalgebra.coe_smul]

/-- The series that an element of the Novikov ring gives meets finitely many degrees of
`G ∘ op`. -/
theorem finite_image_support_opToNovikovSeries (b : (novikovRing R G N')ᵐᵒᵖ) :
    ((fun h => G (op h)) '' (opToNovikovSeries hN b).support).Finite := by
  refine (mem_novikovRing_iff.1 b.unop.property).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨op h, ?_, rfl⟩
  rw [NovikovSeries.mem_support] at hh ⊢
  rwa [coeff_opToNovikovSeries] at hh

end novikovRing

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
    (novikovRing.opToNovikovSeries (R := R) (G := G) hN)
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
  rw [coe_smul, Submodule.coe_smul, coe_smul, novikovRing.opToNovikovSeries_smul, smul_assoc]

end Module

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

/-- Taking Tau Ceti's homogeneous component of degree `k` of a sum of elements of the completion,
one of each degree, gives the summand of degree `k`. -/
theorem homogeneousComponent_coe_coeAddMonoidHom (x : ⨁ k, grading R gr a k) (k : ℤ) :
    NovikovModule.homogeneousComponent R (-a) gr k
        (DirectSum.coeAddMonoidHom (grading R gr a) x : NovikovModule R (-a)) =
      ((x k : novikovCompletion R gr a) : NovikovModule R (-a)) := by
  let φ : ∀ k, grading R gr a k →+ NovikovModule.gradeBy R (-a) gr k := fun k =>
    { toFun := fun y => ⟨y, mem_grading_iff.1 y.property⟩,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h : (novikovCompletion R gr a).subtype.toAddMonoidHom.comp
      (DirectSum.coeAddMonoidHom _) =
      (DirectSum.coeAddMonoidHom (NovikovModule.gradeBy R (-a) gr)).comp (DirectSum.map φ) :=
    DirectSum.addHom_ext fun _ _ => by simp [φ]
  have hx : ((DirectSum.coeAddMonoidHom _ x : novikovCompletion R gr a) : NovikovModule R (-a)) =
      DirectSum.coeAddMonoidHom (NovikovModule.gradeBy R (-a) gr) (DirectSum.map φ x) := by
    simpa using DFunLike.congr_fun h x
  rw [hx, NovikovModule.homogeneousComponent_coeAddMonoidHom fun _ _ => Iff.rfl,
    DirectSum.map_apply]
  simp [φ]

/-- The Novikov completion is the internal direct sum of its elements of each degree. -/
theorem isInternal_grading : DirectSum.IsInternal (grading R gr a) := by
  refine ⟨fun x y hxy => DirectSum.ext fun k => Subtype.ext (Subtype.ext ?_), fun x => ?_⟩
  · rw [← homogeneousComponent_coe_coeAddMonoidHom, ← homogeneousComponent_coe_coeAddMonoidHom]
    exact congrArg (fun z : novikovCompletion R gr a =>
      NovikovModule.homogeneousComponent R (-a) gr k (z : NovikovModule R (-a))) hxy
  · have hfin := mem_novikovCompletion_iff.1 x.property
    refine ⟨∑ k ∈ hfin.toFinset, DirectSum.of (fun k => grading R gr a k) k
        ⟨⟨_, homogeneousComponent_mem_novikovCompletion k (x : NovikovModule R (-a))⟩,
          mem_grading_iff.2 (NovikovModule.homogeneousComponent_mem_gradeBy gr k _)⟩, ?_⟩
    rw [map_sum]
    refine Subtype.ext ?_
    simp only [DirectSum.coeAddMonoidHom_of, AddSubmonoidClass.coe_finsetSum]
    exact sum_homogeneousComponent x.property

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
  have hx := DirectSum.Decomposition.left_inv (ℳ := grading R gr a) x
  rw [DirectSum.Decomposition.decompose'_eq] at hx
  rw [← homogeneousComponent_coe_coeAddMonoidHom, hx]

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

end Grading

section DG

variable {R : Type*} [CommRing R] {G : Hᵃᵒᵖ →+ ℤ} {N' : Hᵃᵒᵖ →+ ℝ}
  (hN : ∀ h, N' (op h) = N h) (ha : ∀ (h : H) (p : T), a (h +ᵥ p) = a p + N h)
  (hgr : ∀ (h : H) (p : T), gr (h +ᵥ p) = G (op h) + gr p)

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

end DG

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

end SymplecticGeometry

end
