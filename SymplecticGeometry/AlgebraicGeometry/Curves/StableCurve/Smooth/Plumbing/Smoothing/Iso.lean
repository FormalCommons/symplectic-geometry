/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Iso
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Iso

/-!
# Smoothing two trees of spheres along an isomorphism of their Serre graphs

Let `φ : (serreGraph C.data).Iso (serreGraph C'.data)` be an isomorphism of the Serre graphs of
two trees of spheres that sends the component of each mark of `C` to the component of the mark of
`C'` with the same label, and let `M v ∈ GL(2, ℂ)` be one matrix for each component `v` of `C`.
Suppose that the smoothing data of `C'` are those of `C` carried by `φ` and changed by `M`:

* the gluing parameters agree, `τ' (φ p).1 = τ p.1` for each branch `p`;
* the coordinate matrix of `C'` at the image of a branch `p` is `c p • (M (src p) * Z p)` for a
  nonzero scalar `c p`;
* the vector of `C'` at the image of a special point `p` is a nonzero multiple of `M v *ᵥ y p`,
  where `v` is the component of `p`, and the vectors `y p` do not vanish.

A smoothing sees a tree of spheres only through its components, nodes and branches, the
components of its marks and its smoothing data: where the special points sit on their
components does not enter. So no isomorphism of trees of spheres is needed, and `φ` need not
come from one. A scalar multiple of a whole coordinate matrix rescales both homogeneous
coordinates alike, so it changes neither the affine coordinate at the flag point of the branch
nor the relation `u * u' = τ` between the coordinates at the two ends of a node, and a scalar
multiple of a vector gives the same point. Hence the smoothings `C.smoothing τ h hy` and
`C'.smoothing τ' h' hy'` of `Smoothing/Basic.lean` are isomorphic
(`TreeCurve.smoothingIsoOfSerreGraphIso`).

The classes of components correspond by the collapse of `φ`
(`TauCeti.SerreGraph.Iso.contractClassEquiv`), the nodes by the node map of `φ`
(`TauCeti.NodalGluing.edgeEquivOfSerreGraphIso`), and the sides of the branches by the branch
map `φ.equivE`. On the class of a component `v` the isomorphism acts by `M v`, read in the
coordinates of the two classes: it sends the point `C.smoothingMoebius Z τ v • z` of the class of
`v` to the point `C'.smoothingMoebius Z' τ' (φ v) • (M v • z)` of the class of `φ v`
(`TreeCurve.smoothingIsoOfSerreGraphIso_mk`). In the coordinate of the base component `b` of a
class it is the Möbius transformation `C'.smoothingMoebius Z' τ' (φ b) * M b`; that this agrees
with `M v` on the other components `v` of the class
(`TreeCurve.smoothingMoebius_mul_smul_smoothingMoebius_smul`) is the naturality of the transition
matrices of the branch matrices along `φ`,
`TreeCurve.exists_transitionMatrix_branchMatrix_equivV_mul_eq_smul` of `Smooth/Plumbing/Iso.lean`,
together with the change of base component within a class,
`TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq`.

An isomorphism `e : C.Iso C'` of trees of spheres enters through `e.toIso.toSerreGraphIso`, whose
condition on the marks is `TreeCurve.Iso.vertexEquiv_fst_point`; the matrices `M v` need not be
those of `e`. With `φ` the identity, every `M v` equal to `1` and every scalar equal to `1`, the
hypotheses say that the data agree, a special case of the equal branch matrices of
`TreeCurve.smoothingIsoOfEq`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso`: the isomorphism of the
  smoothings of two trees of spheres along an isomorphism of their Serre graphs.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingMoebius_mul_smul_smoothingMoebius_smul`:
  the Möbius transformations onto the classes commute with `M` along `φ`.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso_mk`: the isomorphism acts
  by `M v` on the class of a component `v`, and
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingIsoOfSerreGraphIso_smoothingNormalizationMap`
  says the same of the images of the points of the normalization.
* `SymplecticGeometry.StableCurve.TreeCurve.vertexEquiv_smoothingIsoOfSerreGraphIso`,
  `SymplecticGeometry.StableCurve.TreeCurve.edgeEquiv_smoothingIsoOfSerreGraphIso`,
  `SymplecticGeometry.StableCurve.TreeCurve.branchEquiv_smoothingIsoOfSerreGraphIso`: the
  isomorphism sends the class of `v` to the class of `φ v`, the node of `f` to the node of the
  image of `f` under the node map of `φ`, and each branch of a node to the branch on the side
  that `φ` gives.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing
open scoped Matrix Manifold ContDiff

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C C' : TreeCurve L} (φ : (serreGraph C.data).Iso (serreGraph C'.data))
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {Z' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) ℂ} {τ : C.Flag → ℂ} {τ' : C'.Flag → ℂ}
  (M : C.V → GL (Fin 2) ℂ)

/-- If the gluing parameters of `C` and `C'` agree along `φ`, then `φ` sends a branch to a branch
over a node with nonzero gluing parameter exactly when the branch lies over a node with a nonzero
one. -/
private theorem fst_equivE_mem_setOf_ne_zero_iff (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1)
    (p : (serreGraph C.data).E) :
    (φ.equivE p).1 ∈ {f | τ' f ≠ 0} ↔ p.1 ∈ {f | τ f ≠ 0} := by
  simp only [Set.mem_ofPred_eq, hτ]

/-- If the gluing parameters of `C` and `C'` agree along `φ`, the node map of `φ` sends a node
with vanishing gluing parameter to a node with vanishing gluing parameter, and conversely. -/
private theorem eq_zero_iff_edgeEquivOfSerreGraphIso_eq_zero
    (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1) (f : C.Flag) :
    τ f = 0 ↔ τ' (edgeEquivOfSerreGraphIso φ f) = 0 := by
  rw [edgeEquivOfSerreGraphIso_apply φ f false, hτ]

/-- If the coordinate matrices `Z` are invertible and the coordinate matrix of `C'` at the image
under `φ` of each branch `p` is a nonzero multiple of `M (src p) * Z p`, then the coordinate
matrices `Z'` are invertible. -/
theorem det_ne_zero_of_equivE_eq_smul (hZ0 : ∀ p, (Z p).det ≠ 0)
    (hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (φ.equivE p) =
      c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p))
    (q : (serreGraph C'.data).E) : (Z' q).det ≠ 0 := by
  obtain ⟨p, rfl⟩ := φ.equivE.surjective q
  obtain ⟨c, hc, hZc⟩ := hZ p
  rw [hZc, Matrix.det_smul, Matrix.det_mul]
  exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero (M _).det_ne_zero (hZ0 p))

/-- **The Möbius transformations onto the classes along an isomorphism of Serre graphs.** Let
`φ` be an isomorphism of the Serre graphs of `C` and `C'`, `M v` invertible matrices on the
components of `C`, the coordinate matrices `Z` invertible, the gluing parameters agree along `φ`,
and the coordinate matrix of `C'` at the image of each branch `p` be a nonzero multiple of
`M (src p) * Z p`. If `b` is the base component of the class of a component `v` of `C`, then the
Möbius transformation of `C` from `v` onto its class, followed by `M b` and the Möbius
transformation of `C'` from `φ b` onto its class, is `M v` followed by the Möbius transformation
of `C'` from `φ v` onto its class. -/
theorem smoothingMoebius_mul_smul_smoothingMoebius_smul (hZ0 : ∀ p, (Z p).det ≠ 0)
    (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1)
    (hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (φ.equivE p) =
      c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p))
    (v : C.V) (z : OnePoint ℂ) :
    (C'.smoothingMoebius Z' τ'
        (φ.equivV (C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} v))) *
      M (C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} v))) •
        (C.smoothingMoebius Z τ v • z) =
      C'.smoothingMoebius Z' τ' (φ.equivV v) • (M v • z) := by
  have hZ0' := det_ne_zero_of_equivE_eq_smul φ M hZ0 hZ
  choose c hc hZc using hZ
  set b := C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} v)
  -- The images of `b` and `v` lie in one class of `C'`.
  have hcl : C'.data.contractClass {f | τ' f ≠ 0} (φ.equivV b) =
      C'.data.contractClass {f | τ' f ≠ 0} (φ.equivV v) := by
    rw [← SerreGraph.Iso.contractClassEquiv_contractClass _
        (fst_equivE_mem_setOf_ne_zero_iff φ hτ),
      ← SerreGraph.Iso.contractClassEquiv_contractClass _ (fst_equivE_mem_setOf_ne_zero_iff φ hτ),
      FlagPairData.contractClass_contractBase]
  obtain ⟨a₁, ha₁, h₁⟩ := exists_transitionMatrix_branchMatrix_equivV_mul_eq_smul φ
    (N := fun w ↦ (M w : Matrix (Fin 2) (Fin 2) ℂ)) hτ hZc hc (fun w ↦ (M w).det_ne_zero) b v
  obtain ⟨a₂, ha₂, h₂⟩ := exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq
    (C := C') hZ0' (fun _ hf ↦ hf)
    ((FlagPairData.contractClass_contractBase _ _ _).trans hcl.symm) (φ.equivV v)
  have hmat : ((C'.smoothingMoebius Z' τ' (φ.equivV b) * M b *
      C.smoothingMoebius Z τ v : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (a₁⁻¹ * a₂) • ((C'.smoothingMoebius Z' τ' (φ.equivV v) * M v :
          GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h₁' : (M b : Matrix (Fin 2) (Fin 2) ℂ) * C.transitionMatrix (C.branchMatrix Z τ) b v =
        a₁⁻¹ • (C'.transitionMatrix (C'.branchMatrix Z' τ') (φ.equivV b) (φ.equivV v) * M v) := by
      rw [h₁, smul_smul, inv_mul_cancel₀ ha₁, one_smul]
    simp only [Units.val_mul]
    rw [C'.coe_smoothingMoebius τ' hZ0', C'.coe_smoothingMoebius τ' hZ0',
      C.coe_smoothingMoebius τ hZ0, hcl, Matrix.mul_assoc, h₁', Matrix.mul_smul,
      ← Matrix.mul_assoc, h₂, Matrix.smul_mul, smul_smul]
  rw [← mul_smul, ← mul_smul, ← OnePoint.ofHomogeneous_mulVec_toHomogeneous,
    ← OnePoint.ofHomogeneous_mulVec_toHomogeneous, hmat, Matrix.smul_mulVec,
    OnePoint.ofHomogeneous_smul_of_ne_zero (mul_ne_zero (inv_ne_zero ha₁) ha₂)]

variable {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {y' : C'.Flag × Bool ⊕ L → Fin 2 → ℂ}

/-- The Möbius transformation of the class of a special point of `C` carries its position to the
position of its image under `φ`. -/
private theorem smul_smoothingPoint (hL : ∀ l, φ.equivV (C.marking.point l).1 =
      (C'.marking.point l).1) (hZ0 : ∀ p, (Z p).det ≠ 0)
    (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1)
    (hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (φ.equivE p) =
      c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p))
    (hyM : ∀ p, ∃ a : ℂ, a ≠ 0 ∧ y' (Sum.map φ.equivE id p) =
      a • ((M (C.marking.specialPoint p).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y p))
    (hy0 : ∀ p, y p ≠ 0) (q : C.Flag × Bool ⊕ L) :
    (C'.smoothingMoebius Z' τ' (φ.equivV
        (C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} (C.marking.specialPoint q).1))) *
      M (C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} (C.marking.specialPoint q).1))) •
        C.smoothingPoint Z y τ q =
      C'.smoothingPoint Z' y' τ' (Sum.map φ.equivE id q) := by
  obtain ⟨a, ha, hya⟩ := hyM q
  have hy' : y' (Sum.map φ.equivE id q) ≠ 0 := by
    rw [hya]
    exact smul_ne_zero ha fun h0 ↦ hy0 q (Matrix.eq_zero_of_mulVec_eq_zero (M _).det_ne_zero h0)
  rw [← C.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ hZ0 (hy0 q),
    smoothingMoebius_mul_smul_smoothingMoebius_smul φ M hZ0 hτ hZ,
    ← OnePoint.ofHomogeneous_gl_smul _ (hy0 q), Units.smul_def, Matrix.smul_eq_mulVec,
    ← OnePoint.ofHomogeneous_smul_of_ne_zero ha, ← hya, Marking.equivV_fst_specialPoint _ _ φ hL,
    C'.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ'
      (det_ne_zero_of_equivE_eq_smul φ M hZ0 hZ) hy']

/-- The map that defines `TreeCurve.smoothingIsoOfSerreGraphIso`, sending the point `z` of a
component `c` of the smoothing of `C` to the point `smoothingMoebius'(φ b) * M b • z` of the
corresponding component of the smoothing of `C'`, `b` being the base component of the class `c`,
carries the special point of an index `q` of the smoothing of `C` to the special point of each
index `q'` of the smoothing of `C'` that names the image under `φ` of the special point of `C`
named by `q`. -/
private theorem sigma_mk_specialPoint_smoothing
    (hL : ∀ l, φ.equivV (C.marking.point l).1 = (C'.marking.point l).1)
    (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1)
    (hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (φ.equivE p) =
      c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p))
    (hyM : ∀ p, ∃ a : ℂ, a ≠ 0 ∧ y' (Sum.map φ.equivE id p) =
      a • ((M (C.marking.specialPoint p).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y p))
    (hy0 : ∀ p, y p ≠ 0) (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C'.NeckDiscs Z' y' τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hy' : ∀ p q, (C'.marking.specialPoint p).1 = (C'.marking.specialPoint q).1 →
      (Matrix.of ![y' p, y' q]).det = 0 → p = q)
    (q : (C.smoothing τ h hy).Flag × Bool ⊕ L) (q' : (C'.smoothing τ' h' hy').Flag × Bool ⊕ L)
    (hq : C'.smoothingSpecialPointIndex τ' h' hy' q' =
      Sum.map φ.equivE id (C.smoothingSpecialPointIndex τ h hy q)) :
    (⟨(C'.smoothingComponentEquiv τ' h' hy').symm
        (φ.contractClassEquiv (fst_equivE_mem_setOf_ne_zero_iff φ hτ)
          (C.smoothingComponentEquiv τ h hy ((C.smoothing τ h hy).marking.specialPoint q).1)),
      (C'.smoothingMoebius Z' τ' (φ.equivV (C.data.contractBase _
          (C.smoothingComponentEquiv τ h hy ((C.smoothing τ h hy).marking.specialPoint q).1))) *
        M (C.data.contractBase _
          (C.smoothingComponentEquiv τ h hy ((C.smoothing τ h hy).marking.specialPoint q).1))) •
        ((C.smoothing τ h hy).marking.specialPoint q).2⟩ :
      Σ _ : (C'.smoothing τ' h' hy').V, OnePoint ℂ) =
      (C'.smoothing τ' h' hy').marking.specialPoint q' := by
  rw [specialPoint_smoothing, specialPoint_smoothing, hq]
  refine Sigma.ext ?_ (heq_of_eq ?_)
  · simp only [Equiv.apply_symm_apply, SerreGraph.Iso.contractClassEquiv_contractClass,
      Marking.equivV_fst_specialPoint _ _ φ hL]
  · simp only [Equiv.apply_symm_apply]
    exact smul_smoothingPoint φ M hL h.choose_spec.det_ne_zero hτ hZ hyM hy0 _

/-- Take a branch `p` of a node of the smoothing of `C`, the node of the smoothing of `C'` matched
with its node, and on that node the side to which `φ` sends the branch of `C` that `p` names. That
branch of the smoothing of `C'` names the image under `φ` of the branch of `C` that `p` names. -/
private theorem smoothingSpecialPointIndex_inl_equivE (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1)
    (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C'.NeckDiscs Z' y' τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hy' : ∀ p q, (C'.marking.specialPoint p).1 = (C'.marking.specialPoint q).1 →
      (Matrix.of ![y' p, y' q]).det = 0 → p = q)
    (p : (C.smoothing τ h hy).Flag × Bool) :
    C'.smoothingSpecialPointIndex τ' h' hy' (.inl
        ((C'.smoothingNodeEquiv τ' h' hy').symm
          ((edgeEquivOfSerreGraphIso φ).subtypeEquiv
            (eq_zero_iff_edgeEquivOfSerreGraphIso_eq_zero φ hτ) (C.smoothingNodeEquiv τ h hy p.1)),
        (φ.equivE ((C.smoothingNodeEquiv τ h hy p.1 : C.Flag), p.2)).2)) =
      Sum.map φ.equivE id (C.smoothingSpecialPointIndex τ h hy (.inl p)) := by
  rw [smoothingSpecialPointIndex_inl, smoothingSpecialPointIndex_inl, Sum.map_inl,
    Equiv.apply_symm_apply, Equiv.subtypeEquiv_apply]
  exact congrArg Sum.inl (Prod.ext (edgeEquivOfSerreGraphIso_apply φ _ _) rfl)

/-- **Smoothing two trees of spheres along an isomorphism of their Serre graphs.** Let `φ` be an
isomorphism of the Serre graphs of `C` and `C'` that sends the component of each mark of `C` to
the component of the mark of `C'` with the same label, and `M v` invertible matrices on the
components of `C`. Suppose that the gluing parameters agree along `φ`, that the coordinate matrix
of `C'` at the image of each branch `p` is a nonzero multiple of `M (src p) * Z p`, and that the
vector of `C'` at the image of each special point `p`, on the component `v`, is a nonzero
multiple of `M v *ᵥ y p`, the vectors `y p` being nonzero. Then the smoothings
`C.smoothing τ h hy` and `C'.smoothing τ' h' hy'` are isomorphic. The isomorphism sends the class
of a component `v` to the class of `φ v`, the node of a node `f` with `τ f = 0` to the node of
`f` under the node map of `φ`, and each branch of a node to the branch on the side that `φ`
gives; on the class of `v` it acts by `M v` in the coordinates of the two classes
(`TreeCurve.smoothingIsoOfSerreGraphIso_mk`).

The scalars do not change the smoothings: a multiple of a whole coordinate matrix leaves the
affine coordinate at its flag point, and so the plumbing relation `u * u' = τ`, unchanged, and a
multiple of a vector has the same point. -/
noncomputable def smoothingIsoOfSerreGraphIso
    (hL : ∀ l, φ.equivV (C.marking.point l).1 = (C'.marking.point l).1)
    (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1)
    (hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (φ.equivE p) =
      c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p))
    (hyM : ∀ p, ∃ a : ℂ, a ≠ 0 ∧ y' (Sum.map φ.equivE id p) =
      a • ((M (C.marking.specialPoint p).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y p))
    (hy0 : ∀ p, y p ≠ 0) (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C'.NeckDiscs Z' y' τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hy' : ∀ p q, (C'.marking.specialPoint p).1 = (C'.marking.specialPoint q).1 →
      (Matrix.of ![y' p, y' q]).det = 0 → p = q) :
    (C.smoothing τ h hy).Iso (C'.smoothing τ' h' hy') :=
  TreeCurve.Iso.ofMatching
    ((C.smoothingComponentEquiv τ h hy).trans
      ((φ.contractClassEquiv (fst_equivE_mem_setOf_ne_zero_iff φ hτ)).trans
        (C'.smoothingComponentEquiv τ' h' hy').symm))
    (fun c ↦ Diffeomorph.constSmul 𝓘(ℂ) ∞
      (C'.smoothingMoebius Z' τ' (φ.equivV
          (C.data.contractBase _ (C.smoothingComponentEquiv τ h hy c))) *
        M (C.data.contractBase _ (C.smoothingComponentEquiv τ h hy c))))
    ((C.smoothingNodeEquiv τ h hy).trans
      (((edgeEquivOfSerreGraphIso φ).subtypeEquiv
          (eq_zero_iff_edgeEquivOfSerreGraphIso_eq_zero φ hτ)).trans
        (C'.smoothingNodeEquiv τ' h' hy').symm))
    (fun p ↦ ⟨(φ.equivE ((C.smoothingNodeEquiv τ h hy p.1 : C.Flag), p.2)).2, by
      rw [← Marking.specialPoint_inl (C.smoothing τ h hy).marking,
        ← Marking.specialPoint_inl (C'.smoothing τ' h' hy').marking]
      simp only [Equiv.trans_apply]
      exact sigma_mk_specialPoint_smoothing φ M hL hτ hZ hyM hy0 h h' hy hy' (.inl p) _
        (smoothingSpecialPointIndex_inl_equivE φ hτ h h' hy hy' p)⟩)
    (fun l ↦ by
      rw [← Marking.specialPoint_inr (C.smoothing τ h hy).marking,
        ← Marking.specialPoint_inr (C'.smoothing τ' h' hy').marking]
      simp only [Equiv.trans_apply]
      exact sigma_mk_specialPoint_smoothing φ M hL hτ hZ hyM hy0 h h' hy hy' (.inr l) (.inr l) (by
        rw [smoothingSpecialPointIndex_inr, smoothingSpecialPointIndex_inr, Sum.map_inr, id_eq]))

section Smoothing

variable {hL : ∀ l, φ.equivV (C.marking.point l).1 = (C'.marking.point l).1}
  {hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1}
  {hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (φ.equivE p) =
    c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p)}
  {hyM : ∀ p, ∃ a : ℂ, a ≠ 0 ∧ y' (Sum.map φ.equivE id p) =
    a • ((M (C.marking.specialPoint p).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y p)}
  {hy0 : ∀ p, y p ≠ 0} {h : ∃ r, C.NeckDiscs Z y τ r} {h' : ∃ r, C'.NeckDiscs Z' y' τ' r}
  {hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q}
  {hy' : ∀ p q, (C'.marking.specialPoint p).1 = (C'.marking.specialPoint q).1 →
    (Matrix.of ![y' p, y' q]).det = 0 → p = q}

/-- **The isomorphism of smoothings acts by `M v` on the class of `v`.**
`TreeCurve.smoothingIsoOfSerreGraphIso` sends the point `C.smoothingMoebius Z τ v • z` of the
class of a component `v` of `C` to the point `C'.smoothingMoebius Z' τ' (φ v) • (M v • z)` of the
class of `φ v`. -/
theorem smoothingIsoOfSerreGraphIso_mk (v : C.V) (z : OnePoint ℂ) :
    smoothingIsoOfSerreGraphIso φ M hL hτ hZ hyM hy0 h h' hy hy'
        ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v),
          C.smoothingMoebius Z τ v • z⟩ =
      ⟨(C'.smoothingComponentEquiv τ' h' hy').symm (C'.data.contractClass _ (φ.equivV v)),
        C'.smoothingMoebius Z' τ' (φ.equivV v) • (M v • z)⟩ := by
  rw [smoothingIsoOfSerreGraphIso, TreeCurve.Iso.ofMatching_apply]
  refine Sigma.ext ?_ (heq_of_eq ?_)
  · simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
      SerreGraph.Iso.contractClassEquiv_contractClass]
  · simp only [Equiv.apply_symm_apply, Diffeomorph.constSmul_apply]
    exact smoothingMoebius_mul_smul_smoothingMoebius_smul φ M h.choose_spec.det_ne_zero hτ hZ v z

/-- `TreeCurve.smoothingIsoOfSerreGraphIso` sends the image under
`TreeCurve.smoothingNormalizationMap` of a point `⟨v, z⟩` of the normalization of `C` to the image
under `TreeCurve.smoothingNormalizationMap` of the point `⟨φ v, M v • z⟩` of the normalization of
`C'`. -/
@[simp]
theorem smoothingIsoOfSerreGraphIso_smoothingNormalizationMap (p : Σ _ : C.V, OnePoint ℂ) :
    smoothingIsoOfSerreGraphIso φ M hL hτ hZ hyM hy0 h h' hy hy'
        (C.smoothingNormalizationMap τ h hy p) =
      C'.smoothingNormalizationMap τ' h' hy' ⟨φ.equivV p.1, M p.1 • p.2⟩ := by
  rw [smoothingNormalizationMap_def, smoothingNormalizationMap_def]
  exact smoothingIsoOfSerreGraphIso_mk φ M p.1 p.2

/-- The isomorphism of smoothings sends the class of a component `v` of `C` to the class of
`φ v`. -/
theorem vertexEquiv_smoothingIsoOfSerreGraphIso (v : C.V) :
    (smoothingIsoOfSerreGraphIso φ M hL hτ hZ hyM hy0 h h' hy hy').toIso.vertexEquiv
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v)) =
      (C'.smoothingComponentEquiv τ' h' hy').symm (C'.data.contractClass _ (φ.equivV v)) := by
  rw [smoothingIsoOfSerreGraphIso, TreeCurve.Iso.vertexEquiv_ofMatching]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
    SerreGraph.Iso.contractClassEquiv_contractClass]

/-- The isomorphism of smoothings sends the node of a node `f` of `C` with `τ f = 0` to the node
of the image of `f` under the node map of `φ`. -/
theorem edgeEquiv_smoothingIsoOfSerreGraphIso (f : (C.smoothing τ h hy).Flag) :
    (C'.smoothingNodeEquiv τ' h' hy'
        ((smoothingIsoOfSerreGraphIso φ M hL hτ hZ hyM hy0 h h' hy hy').toIso.edgeEquiv f) :
        C'.Flag) =
      edgeEquivOfSerreGraphIso φ (C.smoothingNodeEquiv τ h hy f) := by
  rw [smoothingIsoOfSerreGraphIso, TreeCurve.Iso.edgeEquiv_ofMatching]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.subtypeEquiv_apply]

/-- The isomorphism of smoothings sends a branch `(f, b)` of a node of the smoothing of `C` to the
branch of the image node on the side to which `φ` sends the branch `(f, b)` of `C`. -/
theorem branchEquiv_smoothingIsoOfSerreGraphIso (p : (C.smoothing τ h hy).Flag × Bool) :
    (smoothingIsoOfSerreGraphIso φ M hL hτ hZ hyM hy0 h h' hy hy').toIso.branchEquiv p =
      ((smoothingIsoOfSerreGraphIso φ M hL hτ hZ hyM hy0 h h' hy hy').toIso.edgeEquiv p.1,
        (φ.equivE ((C.smoothingNodeEquiv τ h hy p.1 : C.Flag), p.2)).2) := by
  have h₁ := (smoothingIsoOfSerreGraphIso φ M hL hτ hZ hyM hy0 h h' hy hy').apply_specialPoint
    (.inl p)
  rw [Sum.map_inl] at h₁
  refine Sum.inl_injective ((C'.smoothing τ' h' hy').marking.specialPoint_injective ?_)
  rw [← h₁, ← sigma_mk_specialPoint_smoothing φ M hL hτ hZ hyM hy0 h h' hy hy' (.inl p) _ ?_]
  · rw [smoothingIsoOfSerreGraphIso, TreeCurve.Iso.ofMatching_apply]
    simp only [Equiv.trans_apply, Diffeomorph.constSmul_apply]
  · rw [smoothingSpecialPointIndex_inl, smoothingSpecialPointIndex_inl, Sum.map_inl,
      edgeEquiv_smoothingIsoOfSerreGraphIso]
    exact congrArg Sum.inl (Prod.ext (edgeEquivOfSerreGraphIso_apply φ _ _) rfl)

end Smoothing
end TreeCurve

end SymplecticGeometry.StableCurve

end
