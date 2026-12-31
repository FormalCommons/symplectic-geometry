/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractNodes.Iso
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Iso

/-!
# Smoothing two trees of spheres along an isomorphism of their trees

Let `e : C.Iso C'` be an isomorphism of trees of spheres and `M v ∈ GL(2, ℂ)` one matrix for each
component `v` of `C`, such as a matrix of the Möbius transformation by which `e` acts on `v`.
Suppose that the smoothing data of `C'` are those of `C` carried by `e` and changed by `M`:

* the gluing parameters agree, `τ' (e f) = τ f` for each node `f`;
* the coordinate matrix of `C'` at the image of a branch `p` is `c p • (M (src p) * Z p)` for a
  nonzero scalar `c p`;
* the vector of `C'` at the image of a special point `p` is a nonzero multiple of `M v *ᵥ y p`,
  where `v` is the component of `p`, and the vectors `y p` do not vanish.

A scalar multiple of a whole coordinate matrix rescales both homogeneous coordinates alike, so it
does not change the affine coordinate at the flag point of the branch, nor the relation
`u * u' = τ` between the coordinates at the two ends of a node; and a scalar multiple of a vector
has the same point. So the two smoothings `C.smoothing τ h hy` and `C'.smoothing τ' h' hy'` of
`Smoothing/Basic.lean` are isomorphic (`TreeCurve.Iso.smoothing`). The classes of components
correspond along `e` (`TauCeti.NodalGluing.Iso.contractClassEquiv`), and on the class of a
component `v` the isomorphism acts by `M v`, read in the coordinates of the two classes: it sends
the point `C.smoothingMoebius Z τ v • z` of the class of `v` to the point
`C'.smoothingMoebius Z' τ' (e v) • (M v • z)` of the class of `e v`
(`TreeCurve.Iso.smoothing_mk`). In the coordinate of the base component `b` of a class it is the
Möbius transformation `C'.smoothingMoebius Z' τ' (e b) * M b`; that this agrees with `M v` on the
other components `v` of the class (`TreeCurve.Iso.smoothingMoebius_mul_smul_smoothingMoebius_smul`)
is the naturality of the transition matrices of the branch matrices along `e`,
`TreeCurve.exists_transitionMatrix_branchMatrix_equivV_mul_eq_smul` of
`Smooth/Plumbing/Iso.lean`, together with the change of base component within a class,
`TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq`.

Only the combinatorics of `e`, its maps on components, nodes and branches, enter: the matrices
`M v` need not be those of `e`. With `e` the identity, every `M v` equal to `1` and every scalar
equal to `1`, the hypotheses say that the data agree, as for `TreeCurve.smoothingIsoOfEq`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.Iso.smoothing`: the isomorphism of the smoothings of
  two trees of spheres along an isomorphism of the trees.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.Iso.smoothingMoebius_mul_smul_smoothingMoebius_smul`:
  the Möbius transformations onto the classes commute with `M` along `e`.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.smoothing_mk`: the isomorphism acts by `M v` on
  the class of a component `v`.
* `SymplecticGeometry.StableCurve.TreeCurve.Iso.vertexEquiv_smoothing`,
  `SymplecticGeometry.StableCurve.TreeCurve.Iso.edgeEquiv_smoothing`: the isomorphism sends the
  class of `v` to the class of `e v`, and the node of `f` to the node of `e f`.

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

variable {L : Type*} {C C' : TreeCurve L} (e : C.Iso C')
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {Z' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) ℂ} {τ : C.Flag → ℂ} {τ' : C'.Flag → ℂ}
  (M : C.V → GL (Fin 2) ℂ)

/-- If the gluing parameters of `C` and `C'` agree along `e`, the node map of `e` sends a node
to a node with nonzero gluing parameter exactly when the node has a nonzero one. -/
theorem Iso.edgeEquiv_mem_setOf_ne_zero_iff (hτ : ∀ f, τ' (e.toIso.edgeEquiv f) = τ f)
    (f : C.Flag) : e.toIso.edgeEquiv f ∈ {f | τ' f ≠ 0} ↔ f ∈ {f | τ f ≠ 0} := by
  simp only [Set.mem_ofPred_eq, hτ]

/-- **The Möbius transformations onto the classes along an isomorphism.** Let `e : C.Iso C'`,
`M v` invertible matrices on the components of `C`, the coordinate matrices `Z` invertible, the
gluing parameters agree along `e`, and the coordinate matrix of `C'` at the image of each branch
`p` be a nonzero multiple of `M (src p) * Z p`. If `b` is the base component of the class of a
component `v` of `C`, then the Möbius transformation of `C` from `v` onto its class, followed by
`M b` and the Möbius transformation of `C'` from `e b` onto its class, is `M v` followed by the
Möbius transformation of `C'` from `e v` onto its class. -/
theorem Iso.smoothingMoebius_mul_smul_smoothingMoebius_smul (hZ0 : ∀ p, (Z p).det ≠ 0)
    (hτ : ∀ f, τ' (e.toIso.edgeEquiv f) = τ f)
    (hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (e.toIso.branchEquiv p) =
      c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p))
    (v : C.V) (z : OnePoint ℂ) :
    (C'.smoothingMoebius Z' τ'
        (e.toIso.vertexEquiv (C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} v))) *
      M (C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} v))) •
        (C.smoothingMoebius Z τ v • z) =
      C'.smoothingMoebius Z' τ' (e.toIso.vertexEquiv v) • (M v • z) := by
  choose c hc hZc using hZ
  set b := C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} v)
  have hN (w : C.V) : (M w : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  have hZ0' (q : (serreGraph C'.data).E) : (Z' q).det ≠ 0 := by
    obtain ⟨p, rfl⟩ := e.toIso.branchEquiv.surjective q
    rw [hZc, Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ (hc p)) (mul_ne_zero (hN _) (hZ0 p))
  -- The images of `b` and `v` lie in one class of `C'`.
  have hcl : C'.data.contractClass {f | τ' f ≠ 0} (e.toIso.vertexEquiv b) =
      C'.data.contractClass {f | τ' f ≠ 0} (e.toIso.vertexEquiv v) := by
    rw [← e.toIso.contractClassEquiv_contractClass (e.edgeEquiv_mem_setOf_ne_zero_iff hτ),
      ← e.toIso.contractClassEquiv_contractClass (e.edgeEquiv_mem_setOf_ne_zero_iff hτ),
      FlagPairData.contractClass_contractBase]
  obtain ⟨a₁, ha₁, h₁⟩ := exists_transitionMatrix_branchMatrix_equivV_mul_eq_smul
    e.toIso.toSerreGraphIso (Z := Z) (Z' := Z') (τ := τ) (τ' := τ')
    (N := fun w ↦ (M w : Matrix (Fin 2) (Fin 2) ℂ))
    (fun p ↦ by rw [NodalGluing.Iso.toSerreGraphIso_equivE, NodalGluing.Iso.fst_branchEquiv, hτ])
    (fun p ↦ by rw [NodalGluing.Iso.toSerreGraphIso_equivE, hZc]) hc hN b v
  rw [NodalGluing.Iso.toSerreGraphIso_equivV] at h₁
  obtain ⟨a₂, ha₂, h₂⟩ := exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq
    (C := C') hZ0' (fun _ hf ↦ hf)
    ((FlagPairData.contractClass_contractBase _ _ _).trans hcl.symm) (e.toIso.vertexEquiv v)
  have hmat : ((C'.smoothingMoebius Z' τ' (e.toIso.vertexEquiv b) * M b *
      C.smoothingMoebius Z τ v : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (a₁⁻¹ * a₂) • ((C'.smoothingMoebius Z' τ' (e.toIso.vertexEquiv v) * M v :
          GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h₁' : (M b : Matrix (Fin 2) (Fin 2) ℂ) * C.transitionMatrix (C.branchMatrix Z τ) b v =
        a₁⁻¹ • (C'.transitionMatrix (C'.branchMatrix Z' τ') (e.toIso.vertexEquiv b)
          (e.toIso.vertexEquiv v) * M v) := by
      rw [h₁, smul_smul, inv_mul_cancel₀ ha₁, one_smul]
    simp only [Units.val_mul]
    rw [C'.coe_smoothingMoebius τ' hZ0', C'.coe_smoothingMoebius τ' hZ0',
      C.coe_smoothingMoebius τ hZ0, hcl, Matrix.mul_assoc, h₁', Matrix.mul_smul,
      ← Matrix.mul_assoc, h₂, Matrix.smul_mul, smul_smul]
  rw [← mul_smul, ← mul_smul, ← OnePoint.ofHomogeneous_mulVec_toHomogeneous,
    ← OnePoint.ofHomogeneous_mulVec_toHomogeneous, hmat, Matrix.smul_mulVec,
    OnePoint.ofHomogeneous_smul_of_ne_zero (mul_ne_zero (inv_ne_zero ha₁) ha₂)]

variable {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {y' : C'.Flag × Bool ⊕ L → Fin 2 → ℂ}

/-- The class of the component of a special point of `C`, carried along `e`, is the class of the
component of its image. -/
private theorem Iso.contractClassEquiv_contractClass_specialPoint
    (hτ : ∀ f, τ' (e.toIso.edgeEquiv f) = τ f) (q : C.Flag × Bool ⊕ L) :
    e.toIso.contractClassEquiv (e.edgeEquiv_mem_setOf_ne_zero_iff hτ)
        (C.data.contractClass _ (C.marking.specialPoint q).1) =
      C'.data.contractClass _ (C'.marking.specialPoint (Sum.map e.toIso.branchEquiv id q)).1 := by
  rw [NodalGluing.Iso.contractClassEquiv_contractClass, e.vertexEquiv_fst_specialPoint]

/-- The Möbius transformation of the class of a special point of `C` carries its position to the
position of its image under `e`. -/
private theorem Iso.smul_smoothingPoint (hZ0 : ∀ p, (Z p).det ≠ 0)
    (hZ0' : ∀ p, (Z' p).det ≠ 0) (hτ : ∀ f, τ' (e.toIso.edgeEquiv f) = τ f)
    (hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (e.toIso.branchEquiv p) =
      c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p))
    (hyM : ∀ p, ∃ a : ℂ, a ≠ 0 ∧ y' (Sum.map e.toIso.branchEquiv id p) =
      a • ((M (C.marking.specialPoint p).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y p))
    (hy0 : ∀ p, y p ≠ 0) (q : C.Flag × Bool ⊕ L) :
    (C'.smoothingMoebius Z' τ' (e.toIso.vertexEquiv
        (C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} (C.marking.specialPoint q).1))) *
      M (C.data.contractBase _ (C.data.contractClass {f | τ f ≠ 0} (C.marking.specialPoint q).1))) •
        C.smoothingPoint Z y τ q =
      C'.smoothingPoint Z' y' τ' (Sum.map e.toIso.branchEquiv id q) := by
  obtain ⟨a, ha, hya⟩ := hyM q
  have hN : (M (C.marking.specialPoint q).1 : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  have hy' : y' (Sum.map e.toIso.branchEquiv id q) ≠ 0 := by
    rw [hya]
    exact smul_ne_zero ha fun h0 ↦ hy0 q (Matrix.eq_zero_of_mulVec_eq_zero hN h0)
  rw [← C.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ hZ0 (hy0 q),
    e.smoothingMoebius_mul_smul_smoothingMoebius_smul M hZ0 hτ hZ,
    ← OnePoint.ofHomogeneous_gl_smul _ (hy0 q), Units.smul_def, Matrix.smul_eq_mulVec,
    ← OnePoint.ofHomogeneous_smul_of_ne_zero ha, ← hya, e.vertexEquiv_fst_specialPoint,
    C'.smoothingMoebius_smul_ofHomogeneous_eq_smoothingPoint τ' hZ0' hy']

/-- **Smoothing two trees of spheres along an isomorphism of their trees.** Let `e : C.Iso C'`
and `M v` invertible matrices on the components of `C`. Suppose that the gluing parameters agree
along `e`, that the coordinate matrix of `C'` at the image of each branch `p` is a nonzero multiple
of `M (src p) * Z p`, and that the vector of `C'` at the image of each special point `p`, on the
component `v`, is a nonzero multiple of `M v *ᵥ y p`, the vectors `y p` being nonzero. Then the
smoothings `C.smoothing τ h hy` and `C'.smoothing τ' h' hy'` are isomorphic. The isomorphism sends
the class of a component `v` to the class of `e v`, and the node of a node `f` with `τ f = 0` to
that of `e f`; on the class of `v` it acts by `M v` in the coordinates of the two classes
(`TreeCurve.Iso.smoothing_mk`).

The scalars do not change the smoothings: a multiple of a whole coordinate matrix leaves the
affine coordinate at its flag point, and so the plumbing relation `u * u' = τ`, unchanged, and a
multiple of a vector has the same point. -/
noncomputable def Iso.smoothing (hτ : ∀ f, τ' (e.toIso.edgeEquiv f) = τ f)
    (hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (e.toIso.branchEquiv p) =
      c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p))
    (hyM : ∀ p, ∃ a : ℂ, a ≠ 0 ∧ y' (Sum.map e.toIso.branchEquiv id p) =
      a • ((M (C.marking.specialPoint p).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y p))
    (hy0 : ∀ p, y p ≠ 0) (h : ∃ r, C.NeckDiscs Z y τ r) (h' : ∃ r, C'.NeckDiscs Z' y' τ' r)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hy' : ∀ p q, (C'.marking.specialPoint p).1 = (C'.marking.specialPoint q).1 →
      (Matrix.of ![y' p, y' q]).det = 0 → p = q) :
    (C.smoothing τ h hy).Iso (C'.smoothing τ' h' hy') :=
  TreeCurve.Iso.ofMatching
    ((C.smoothingComponentEquiv τ h hy).trans
      ((e.toIso.contractClassEquiv (e.edgeEquiv_mem_setOf_ne_zero_iff hτ)).trans
        (C'.smoothingComponentEquiv τ' h' hy').symm))
    (fun c ↦ Diffeomorph.constSmul 𝓘(ℂ) ∞
      (C'.smoothingMoebius Z' τ' (e.toIso.vertexEquiv
          (C.data.contractBase _ (C.smoothingComponentEquiv τ h hy c))) *
        M (C.data.contractBase _ (C.smoothingComponentEquiv τ h hy c))))
    ((C.smoothingNodeEquiv τ h hy).trans
      ((e.toIso.edgeEquiv.subtypeEquiv fun f ↦ by rw [hτ]).trans
        (C'.smoothingNodeEquiv τ' h' hy').symm))
    (fun p ↦ ⟨(e.toIso.branchEquiv ((C.smoothingNodeEquiv τ h hy p.1 : C.Flag), p.2)).2, by
      have hψ : Sum.map e.toIso.branchEquiv (id : L → L)
          (.inl ((C.smoothingNodeEquiv τ h hy p.1 : C.Flag), p.2)) =
          (.inl (e.toIso.edgeEquiv (C.smoothingNodeEquiv τ h hy p.1),
            (e.toIso.branchEquiv ((C.smoothingNodeEquiv τ h hy p.1 : C.Flag), p.2)).2) :
              C'.Flag × Bool ⊕ L) := by
        rw [Sum.map_inl]
        exact congrArg Sum.inl (Prod.ext (NodalGluing.Iso.fst_branchEquiv _ _) rfl)
      rw [← Marking.specialPoint_inl (C.smoothing τ h hy).marking,
        ← Marking.specialPoint_inl (C'.smoothing τ' h' hy').marking, specialPoint_smoothing,
        specialPoint_smoothing]
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · simp only [Equiv.trans_apply, Equiv.apply_symm_apply, smoothingSpecialPointIndex_inl,
          e.contractClassEquiv_contractClass_specialPoint hτ, hψ]
        simp
      · simp only [Equiv.trans_apply, Equiv.apply_symm_apply, smoothingSpecialPointIndex_inl,
          Diffeomorph.constSmul_apply]
        rw [e.smul_smoothingPoint M h.choose_spec.det_ne_zero h'.choose_spec.det_ne_zero hτ hZ
          hyM hy0, hψ]
        simp⟩)
    (fun l ↦ by
      rw [← Marking.specialPoint_inr (C.smoothing τ h hy).marking,
        ← Marking.specialPoint_inr (C'.smoothing τ' h' hy').marking, specialPoint_smoothing,
        specialPoint_smoothing]
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · simp only [Equiv.trans_apply, Equiv.apply_symm_apply, smoothingSpecialPointIndex_inr,
          e.contractClassEquiv_contractClass_specialPoint hτ, Sum.map_inr, id_eq]
      · simp only [Equiv.apply_symm_apply, smoothingSpecialPointIndex_inr,
          Diffeomorph.constSmul_apply]
        exact e.smul_smoothingPoint M h.choose_spec.det_ne_zero h'.choose_spec.det_ne_zero hτ hZ
          hyM hy0 (.inr l))


section Smoothing

variable {hτ : ∀ f, τ' (e.toIso.edgeEquiv f) = τ f}
  {hZ : ∀ p, ∃ c : ℂ, c ≠ 0 ∧ Z' (e.toIso.branchEquiv p) =
    c • ((M ((serreGraph C.data).src p) : Matrix (Fin 2) (Fin 2) ℂ) * Z p)}
  {hyM : ∀ p, ∃ a : ℂ, a ≠ 0 ∧ y' (Sum.map e.toIso.branchEquiv id p) =
    a • ((M (C.marking.specialPoint p).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y p)}
  {hy0 : ∀ p, y p ≠ 0} {h : ∃ r, C.NeckDiscs Z y τ r} {h' : ∃ r, C'.NeckDiscs Z' y' τ' r}
  {hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q}
  {hy' : ∀ p q, (C'.marking.specialPoint p).1 = (C'.marking.specialPoint q).1 →
    (Matrix.of ![y' p, y' q]).det = 0 → p = q}

/-- **The isomorphism of smoothings acts by `M v` on the class of `v`.** `TreeCurve.Iso.smoothing`
sends the point `C.smoothingMoebius Z τ v • z` of the class of a component `v` of `C` to the point
`C'.smoothingMoebius Z' τ' (e v) • (M v • z)` of the class of `e v`. -/
theorem Iso.smoothing_mk (v : C.V) (z : OnePoint ℂ) :
    e.smoothing M hτ hZ hyM hy0 h h' hy hy'
        ⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v),
          C.smoothingMoebius Z τ v • z⟩ =
      ⟨(C'.smoothingComponentEquiv τ' h' hy').symm
          (C'.data.contractClass _ (e.toIso.vertexEquiv v)),
        C'.smoothingMoebius Z' τ' (e.toIso.vertexEquiv v) • (M v • z)⟩ := by
  rw [Iso.smoothing, TreeCurve.Iso.ofMatching_apply]
  refine Sigma.ext ?_ (heq_of_eq ?_)
  · simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
      NodalGluing.Iso.contractClassEquiv_contractClass]
  · simp only [Equiv.apply_symm_apply, Diffeomorph.constSmul_apply]
    exact e.smoothingMoebius_mul_smul_smoothingMoebius_smul M h.choose_spec.det_ne_zero hτ hZ v z

/-- The isomorphism of smoothings sends the class of a component `v` of `C` to the class of
`e v`. -/
theorem Iso.vertexEquiv_smoothing (v : C.V) :
    (e.smoothing M hτ hZ hyM hy0 h h' hy hy').toIso.vertexEquiv
        ((C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ v)) =
      (C'.smoothingComponentEquiv τ' h' hy').symm
        (C'.data.contractClass _ (e.toIso.vertexEquiv v)) := by
  rw [Iso.smoothing, TreeCurve.Iso.vertexEquiv_ofMatching]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply,
    NodalGluing.Iso.contractClassEquiv_contractClass]

/-- The isomorphism of smoothings sends the node of a node `f` of `C` with `τ f = 0` to the node
of `e f`. -/
theorem Iso.edgeEquiv_smoothing (f : (C.smoothing τ h hy).Flag) :
    (C'.smoothingNodeEquiv τ' h' hy'
        ((e.smoothing M hτ hZ hyM hy0 h h' hy hy').toIso.edgeEquiv f) : C'.Flag) =
      e.toIso.edgeEquiv (C.smoothingNodeEquiv τ h hy f) := by
  rw [Iso.smoothing, TreeCurve.Iso.edgeEquiv_ofMatching]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.subtypeEquiv_apply]

end Smoothing
end TreeCurve

end SymplecticGeometry.StableCurve

end
