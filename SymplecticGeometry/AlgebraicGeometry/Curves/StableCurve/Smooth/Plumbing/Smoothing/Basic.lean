/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Neck
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The tree of spheres smoothed at the nodes with nonzero gluing parameter

Let `C : TreeCurve L` be a tree of spheres, `x p ∈ ℂ` positions of its special points, each in
the coordinate of its component and pairwise distinct on each component, and `t f ∈ ℂ` gluing
parameters, one for each node. Plumbing `C` at the nodes with `t f ≠ 0`, as in McDuff–Salamon's
Appendix D and Pardon's §C.1, merges the components that these nodes join into the classes
`C.data.ContractClass {f | t f ≠ 0}` of `Smoothing/Classes.lean`, and keeps the nodes with
`t f = 0`.

On a class `c`, use the coordinate of its base component `b = C.data.contractBase _ c`. A special
point `p` of a component `u` in `c` is carried there by the transition matrix of the plumbing
matrices from `u` to `b`: it sits at `TreeCurve.smoothingPoint C x t p`, the point of the
projective line with homogeneous coordinates
`C.transitionMatrix (C.plumbingMatrix x t) b u *ᵥ ![x p, 1]`, which may be `∞`. When radii fit the
necks (`TreeCurve.NeckDiscs`), the special points of one class that survive the smoothing, the
marks and the flag points of the nodes with `t f = 0`, go to pairwise distinct points
(`TreeCurve.smoothingPoint_ne`); this is
`TreeCurve.NeckDiscs.ofHomogeneous_transitionMatrix_mulVec_ne` of `Smoothing/Neck.lean`.

They make up the smoothed tree `TreeCurve.smoothing C x t h hx : TreeCurve L`. Its components are
the classes (`TreeCurve.smoothingComponentEquiv`), its nodes are the nodes with `t f = 0`
(`TreeCurve.smoothingNodeEquiv`), joining the classes of their ends, and its marks are those of
`C`, each at its point above. Its Serre graph is the collapse of that of `C` along the nodes with
`t f ≠ 0`, a tree by `TauCeti.NodalGluing.isTree_serreGraph_contractNodes`.

The choice of the base component matters only up to a Möbius transformation. If `u` and `v` lie
in one class, the transition matrix from `u` to `v` times that from `v` to any component `w` is
a nonzero multiple of that from `u` to `w`
(`TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq`), as
`TreeCurve.exists_transitionMatrix_mul_transitionMatrix` says on the whole tree when every gluing
parameter is nonzero; so the projective images agree
(`TreeCurve.ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq`). The path between
two components of a class crosses only nodes with nonzero gluing parameter, and induction along it
(`TauCeti.SerreGraph.crosses_induction`), splitting off its first branch
(`TreeCurve.transitionMatrix_eq_mul_of_crosses`) and using
`TreeCurve.plumbingMatrix_mul_plumbingMatrix_rev` there, shows that the transition matrices from
`u` to `v` and back multiply to a nonzero scalar. The general case splits the three transition
matrices at the median of `u`, `v` and `w` (`TauCeti.SerreGraph.IsTree.existsUnique_isBetween`),
which lies in the class of `v`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingPoint`: the position of a special point on
  its class.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothing`: the smoothed tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothingComponentEquiv`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothingNodeEquiv`: its components are the classes,
  and its nodes are the nodes with vanishing gluing parameter.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.smoothingPoint_ne`: the surviving special points of
  one class have distinct positions.
* `SymplecticGeometry.StableCurve.TreeCurve.smoothing_specialPoint`,
  `SymplecticGeometry.StableCurve.TreeCurve.smoothing_specialPoints`: the special points of the
  smoothed tree, and those of each of its components.
* `TreeCurve.exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq`,
  `TreeCurve.ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq`: within a class,
  the transition matrices of the plumbing matrices compose up to a nonzero scalar.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} (C : TreeCurve L)

/-! ### Transition matrices within a class -/

section Class

variable {C} {K : Type*} [Field K] {x : C.Flag × Bool ⊕ L → K} {t : C.Flag → K}
  {S : Set C.Flag}

/-- Within a class of the curve smoothed at `S`, where the gluing parameters of the nodes of `S`
do not vanish, the transition matrices of the plumbing matrices there and back multiply to a
nonzero multiple of the identity. -/
theorem exists_transitionMatrix_mul_transitionMatrix_rev_of_contractClass_eq
    (ht : ∀ f ∈ S, t f ≠ 0) {u w : C.V} (h : C.data.contractClass S u = C.data.contractClass S w) :
    ∃ a : K, a ≠ 0 ∧ C.transitionMatrix (C.plumbingMatrix x t) u w *
      C.transitionMatrix (C.plumbingMatrix x t) w u = a • 1 := by
  rw [FlagPairData.contractClass_eq_iff C.isTree] at h
  refine SerreGraph.crosses_induction (motive := fun v ↦ ∃ a : K, a ≠ 0 ∧
      C.transitionMatrix (C.plumbingMatrix x t) v w *
        C.transitionMatrix (C.plumbingMatrix x t) w v = a • 1)
    (C.isTree.nonempty_path u w) ⟨1, one_ne_zero, by simp⟩ ?_
  rintro e he ⟨a, ha, hae⟩
  have hew : (serreGraph C.data).Crosses ((serreGraph C.data).src e) w e :=
    he.crosses_src
  refine ⟨t e.1 * a, mul_ne_zero (ht _ (h e he)) ha, ?_⟩
  have hback : C.transitionMatrix (C.plumbingMatrix x t) w ((serreGraph C.data).src e) =
      C.transitionMatrix (C.plumbingMatrix x t) w ((serreGraph C.data).tgt e) *
        C.plumbingMatrix x t ((serreGraph C.data).rev e) := by
    have hrev := C.transitionMatrix_src_tgt (C.plumbingMatrix x t) ((serreGraph C.data).rev e)
    rw [SerreGraph.src_rev, SerreGraph.tgt_rev] at hrev
    rw [C.transitionMatrix_eq_mul_of_isBetween _ hew.isBetween_tgt.symm, hrev]
  rw [C.transitionMatrix_eq_mul_of_crosses _ hew, hback]
  calc _ = C.plumbingMatrix x t e * (C.transitionMatrix (C.plumbingMatrix x t)
          ((serreGraph C.data).tgt e) w * C.transitionMatrix (C.plumbingMatrix x t) w
            ((serreGraph C.data).tgt e)) * C.plumbingMatrix x t ((serreGraph C.data).rev e) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hae, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        plumbingMatrix_mul_plumbingMatrix_rev, smul_smul, mul_comm]

/-- **The transition matrices within a class compose up to a nonzero scalar.** If the gluing
parameters of the nodes of `S` do not vanish and the components `u` and `v` lie in one class of
the curve smoothed at `S`, then for every component `w` the transition matrix of the plumbing
matrices from `u` to `v` times that from `v` to `w` is a nonzero multiple of that from `u` to
`w`. -/
theorem exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq
    (ht : ∀ f ∈ S, t f ≠ 0) {u v : C.V}
    (huv : C.data.contractClass S u = C.data.contractClass S v) (w : C.V) :
    ∃ a : K, a ≠ 0 ∧ C.transitionMatrix (C.plumbingMatrix x t) u v *
      C.transitionMatrix (C.plumbingMatrix x t) v w =
        a • C.transitionMatrix (C.plumbingMatrix x t) u w := by
  -- Split all three at the median `m` of `u`, `v` and `w`, which lies in the class of `v`.
  obtain ⟨m, ⟨hum, hvm, huw⟩, -⟩ := C.isTree.existsUnique_isBetween u v w
  rw [FlagPairData.contractClass_eq_iff C.isTree] at huv
  have hm : C.data.contractClass S m = C.data.contractClass S v :=
    (FlagPairData.contractClass_eq_iff C.isTree).2 fun e he ↦
      huv e (hum.crosses_of_crosses_right he)
  obtain ⟨a, ha, hmv⟩ := exists_transitionMatrix_mul_transitionMatrix_rev_of_contractClass_eq
    (x := x) ht hm
  refine ⟨a, ha, ?_⟩
  rw [C.transitionMatrix_eq_mul_of_isBetween _ hum, C.transitionMatrix_eq_mul_of_isBetween _ hvm,
    C.transitionMatrix_eq_mul_of_isBetween _ huw, Matrix.mul_assoc, ← Matrix.mul_assoc
    (C.transitionMatrix (C.plumbingMatrix x t) m v), hmv, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul]

open scoped Matrix in
/-- **Changing the coordinate within a class.** If the gluing parameters of the nodes of `S` do
not vanish and `u` and `v` lie in one class of the curve smoothed at `S`, then carrying a point
of the projective line of a component `w` to `u` by the transition matrix of the plumbing matrices
is carrying it to `v` and then from `v` to `u`. -/
theorem ofHomogeneous_transitionMatrix_mulVec_mulVec_of_contractClass_eq
    (ht : ∀ f ∈ S, t f ≠ 0) {u v : C.V}
    (huv : C.data.contractClass S u = C.data.contractClass S v) (w : C.V) (z : Fin 2 → K) :
    OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t) u v *ᵥ
      (C.transitionMatrix (C.plumbingMatrix x t) v w *ᵥ z)) =
        OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t) u w *ᵥ z) := by
  obtain ⟨a, ha, h⟩ := exists_transitionMatrix_mul_transitionMatrix_of_contractClass_eq
    (x := x) ht huv w
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, OnePoint.ofHomogeneous_smul_of_ne_zero ha]

end Class

/-! ### The positions of the special points on their classes -/

section Point

variable (x : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ)

open scoped Matrix

/-- **The position of a special point on its class.** For the special point `p` of the component
`u` of `C`, the image of its position `x p` under the transition matrix of the plumbing matrices
from `u` to the base component of the class of `u` in the curve smoothed at the nodes with
`t f ≠ 0`: a point of the projective line of that base component, possibly `∞`. -/
noncomputable def smoothingPoint (p : C.Flag × Bool ⊕ L) : OnePoint ℂ :=
  OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t)
    (C.data.contractBase {f | t f ≠ 0}
      (C.data.contractClass {f | t f ≠ 0} (C.marking.specialPoint p).1))
    (C.marking.specialPoint p).1 *ᵥ ![x p, 1])

theorem smoothingPoint_def (p : C.Flag × Bool ⊕ L) :
    C.smoothingPoint x t p = OnePoint.ofHomogeneous (C.transitionMatrix (C.plumbingMatrix x t)
      (C.data.contractBase {f | t f ≠ 0}
        (C.data.contractClass {f | t f ≠ 0} (C.marking.specialPoint p).1))
      (C.marking.specialPoint p).1 *ᵥ ![x p, 1]) :=
  (rfl)

variable {C x t}

/-- **The surviving special points of a class have distinct positions.** If radii fit the
positions `x`, pairwise distinct on each component, and the gluing parameters `t`, then two
different special points of components in one class, each a mark or a flag point of a node with
`t f = 0`, have different positions on the class. -/
theorem smoothingPoint_ne (h : ∃ r, C.NeckDiscs x t r)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q →
      p = q)
    {p q : C.Flag × Bool ⊕ L}
    (hpq : C.data.contractClass {f | t f ≠ 0} (C.marking.specialPoint p).1 =
      C.data.contractClass {f | t f ≠ 0} (C.marking.specialPoint q).1)
    (hp : ∀ e, p = .inl e → t e.1 = 0) (hq : ∀ e, q = .inl e → t e.1 = 0) (hne : p ≠ q) :
    C.smoothingPoint x t p ≠ C.smoothingPoint x t q := by
  obtain ⟨r, hr⟩ := h
  rw [smoothingPoint_def, smoothingPoint_def, ← hpq]
  exact hr.ofHomogeneous_transitionMatrix_mulVec_ne hx (fun _ hf ↦ hf)
    (FlagPairData.contractClass_contractBase _ _ _)
    ((FlagPairData.contractClass_contractBase _ _ _).trans hpq) rfl rfl
    (fun e he h' ↦ h' (hp e he)) (fun e he h' ↦ h' (hq e he)) hne

end Point

/-! ### The smoothed tree -/

section Smoothing

variable (x : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (h : ∃ r, C.NeckDiscs x t r)
  (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)

/-- **The tree of spheres smoothed at the nodes with nonzero gluing parameter.** For positions
`x` of the special points of `C`, pairwise distinct on each component, and gluing parameters `t`
that radii fit, the tree of spheres whose components are the classes of components of `C` joined
by nodes with `t f ≠ 0`, whose nodes are the nodes of `C` with `t f = 0`, joining the classes of
their ends, and whose marks are those of `C`. Each mark and each flag point of a remaining node
sits on its class at its position `C.smoothingPoint x t`. -/
noncomputable def smoothing : TreeCurve L where
  V := C.data.ContractClass {f | t f ≠ 0}
  Flag := {f // f ∉ {f | t f ≠ 0}}
  fintypeFlag := Fintype.ofFinite _
  data :=
    { fst f := C.data.contractClass _ (C.data.fst f.val)
      snd f := C.data.contractClass _ (C.data.snd f.val)
      fstPt f := C.smoothingPoint x t (.inl (f.val, false))
      sndPt f := C.smoothingPoint x t (.inl (f.val, true))
      flagPointOf_injective' := by
        have key (e : {f // f ∉ {f | t f ≠ 0}} × Bool) :
            flagPointOf (fun f ↦ C.data.contractClass {f | t f ≠ 0} (C.data.fst f.val))
              (fun f ↦ C.data.contractClass _ (C.data.snd f.val))
              (fun f ↦ C.smoothingPoint x t (.inl (f.val, false)))
              (fun f ↦ C.smoothingPoint x t (.inl (f.val, true))) e =
            (⟨C.data.contractClass _ (C.marking.specialPoint (.inl (e.1.val, e.2))).1,
              C.smoothingPoint x t (.inl (e.1.val, e.2))⟩ :
                Σ _ : C.data.ContractClass {f | t f ≠ 0}, OnePoint ℂ) := by
          obtain ⟨f, _ | _⟩ := e <;> simp
        intro e e' he
        rw [key, key] at he
        by_contra hne
        refine smoothingPoint_ne h hx (Sigma.ext_iff.1 he).1 ?_ ?_ ?_
          (eq_of_heq (Sigma.ext_iff.1 he).2)
        · rintro _ ⟨⟩
          exact not_not.1 e.1.property
        · rintro _ ⟨⟩
          exact not_not.1 e'.1.property
        · intro h'
          obtain ⟨hf, hb⟩ := Prod.ext_iff.1 (Sum.inl_injective h')
          exact hne (Prod.ext (Subtype.ext hf) hb) }
  marking :=
    { point l := ⟨C.data.contractClass _ (C.marking.point l).1, C.smoothingPoint x t (.inr l)⟩
      point_injective l l' hl := by
        by_contra hne
        refine smoothingPoint_ne (p := .inr l) (q := .inr l') h hx
          (by simpa only [Marking.specialPoint_inr] using (Sigma.ext_iff.1 hl).1)
          (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) (fun h' ↦ hne (Sum.inr_injective h'))
          (eq_of_heq (Sigma.ext_iff.1 hl).2)
      point_notMem_flagPointSet l hl := by
        rw [flagPointSet_eq_range] at hl
        obtain ⟨⟨f, b⟩, hf⟩ := hl
        have hf' : (⟨C.data.contractClass _ (C.marking.specialPoint (.inl (f.val, b))).1,
            C.smoothingPoint x t (.inl (f.val, b))⟩ :
              Σ _ : C.data.ContractClass {f | t f ≠ 0}, OnePoint ℂ) =
            ⟨C.data.contractClass _ (C.marking.specialPoint (.inr l)).1,
              C.smoothingPoint x t (.inr l)⟩ := by
          rw [Marking.specialPoint_inr, ← hf]
          cases b <;> simp [fstPoint_def, sndPoint_def]
        exact smoothingPoint_ne h hx (Sigma.ext_iff.1 hf').1
          (by rintro _ ⟨⟩; exact not_not.1 f.property) (by rintro _ ⟨⟩) Sum.inl_ne_inr
          (eq_of_heq (Sigma.ext_iff.1 hf').2) }
  isTree := by
    convert isTree_serreGraph_contractNodes (S := {f | t f ≠ 0}) C.isTree using 1
    simp only [serreGraph]
    congr 1
    funext e
    obtain ⟨f, _ | _⟩ := e <;> simp [fstPoint_def, sndPoint_def]

/-- **The components of the smoothed tree are the classes** of components of `C` joined by
nodes with nonzero gluing parameter. -/
noncomputable def smoothingComponentEquiv :
    (C.smoothing x t h hx).V ≃ C.data.ContractClass {f | t f ≠ 0} :=
  Equiv.refl _

/-- **The nodes of the smoothed tree are the nodes of `C` with vanishing gluing parameter.** -/
noncomputable def smoothingNodeEquiv : (C.smoothing x t h hx).Flag ≃ {f // t f = 0} :=
  Equiv.subtypeEquivRight fun _ ↦ not_not

/-- The first end of a node of the smoothed tree is the class of its first end in `C`. -/
@[simp]
theorem smoothingComponentEquiv_fst (f : (C.smoothing x t h hx).Flag) :
    C.smoothingComponentEquiv x t h hx ((C.smoothing x t h hx).data.fst f) =
      C.data.contractClass _ (C.data.fst (C.smoothingNodeEquiv x t h hx f)) :=
  (rfl)

/-- The second end of a node of the smoothed tree is the class of its second end in `C`. -/
@[simp]
theorem smoothingComponentEquiv_snd (f : (C.smoothing x t h hx).Flag) :
    C.smoothingComponentEquiv x t h hx ((C.smoothing x t h hx).data.snd f) =
      C.data.contractClass _ (C.data.snd (C.smoothingNodeEquiv x t h hx f)) :=
  (rfl)

/-- The first flag point of a node of the smoothed tree sits at the position of its first flag
point in `C` on the class. -/
@[simp]
theorem smoothing_fstPt (f : (C.smoothing x t h hx).Flag) :
    (C.smoothing x t h hx).data.fstPt f =
      C.smoothingPoint x t (.inl ((C.smoothingNodeEquiv x t h hx f : C.Flag), false)) :=
  (rfl)

/-- The second flag point of a node of the smoothed tree sits at the position of its second flag
point in `C` on the class. -/
@[simp]
theorem smoothing_sndPt (f : (C.smoothing x t h hx).Flag) :
    (C.smoothing x t h hx).data.sndPt f =
      C.smoothingPoint x t (.inl ((C.smoothingNodeEquiv x t h hx f : C.Flag), true)) :=
  (rfl)

/-- The mark of a label on the smoothed tree lies on the class of its component in `C`. -/
@[simp]
theorem smoothingComponentEquiv_point_fst (l : L) :
    C.smoothingComponentEquiv x t h hx ((C.smoothing x t h hx).marking.point l).1 =
      C.data.contractClass _ (C.marking.point l).1 :=
  (rfl)

/-- The mark of a label on the smoothed tree sits at its position on the class. -/
@[simp]
theorem smoothing_point_snd (l : L) :
    ((C.smoothing x t h hx).marking.point l).2 = C.smoothingPoint x t (.inr l) :=
  (rfl)

/-- The special point of `C` that a branch or a label of the smoothed tree names: the same branch
of the corresponding node of `C`, or the same label. -/
noncomputable def smoothingSpecialPointIndex :
    (C.smoothing x t h hx).Flag × Bool ⊕ L → C.Flag × Bool ⊕ L :=
  Sum.map (fun e ↦ ((C.smoothingNodeEquiv x t h hx e.1 : C.Flag), e.2)) id

@[simp]
theorem smoothingSpecialPointIndex_inl (e : (C.smoothing x t h hx).Flag × Bool) :
    C.smoothingSpecialPointIndex x t h hx (.inl e) =
      .inl ((C.smoothingNodeEquiv x t h hx e.1 : C.Flag), e.2) :=
  (rfl)

@[simp]
theorem smoothingSpecialPointIndex_inr (l : L) :
    C.smoothingSpecialPointIndex x t h hx (.inr l) = .inr l :=
  (rfl)

/-- **The special points of the smoothed tree.** The special point of a branch or a label of the
smoothed tree lies on the class of the component of the corresponding special point of `C`, at
the position of that special point on the class. -/
theorem smoothing_specialPoint (p : (C.smoothing x t h hx).Flag × Bool ⊕ L) :
    (C.smoothing x t h hx).marking.specialPoint p =
      ⟨(C.smoothingComponentEquiv x t h hx).symm (C.data.contractClass _
          (C.marking.specialPoint (C.smoothingSpecialPointIndex x t h hx p)).1),
        C.smoothingPoint x t (C.smoothingSpecialPointIndex x t h hx p)⟩ := by
  obtain ⟨⟨f, _ | _⟩⟩ | l := p
  · simp [fstPoint_def, Equiv.eq_symm_apply]
  · simp [sndPoint_def, Equiv.eq_symm_apply]
  · rw [Marking.specialPoint_inr]
    exact Sigma.ext (by simp [Equiv.eq_symm_apply]) (heq_of_eq (C.smoothing_point_snd x t h hx l))

/-- **The special points of a class of the smoothed tree** are the positions of the special points
of `C` on components of the class, other than the flag points of the nodes with nonzero gluing
parameter. -/
theorem smoothing_specialPoints (c : (C.smoothing x t h hx).V) :
    (C.smoothing x t h hx).marking.specialPoints c = C.smoothingPoint x t ''
      {p | C.data.contractClass _ (C.marking.specialPoint p).1 =
        C.smoothingComponentEquiv x t h hx c ∧ ∀ e, p = .inl e → t e.1 = 0} := by
  ext z
  simp only [Marking.mem_specialPoints_iff_exists_specialPoint, smoothing_specialPoint,
    Set.mem_image, Set.mem_ofPred_eq, Equiv.symm_apply_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, ⟨hp, ?_⟩, rfl⟩
    obtain e | l := p
    · rintro _ ⟨⟩
      exact (C.smoothingNodeEquiv x t h hx e.1).property
    · rintro _ ⟨⟩
  · rintro ⟨p, ⟨hc, hp⟩, rfl⟩
    obtain ⟨f, b⟩ | l := p
    · exact ⟨.inl ((C.smoothingNodeEquiv x t h hx).symm ⟨f, hp _ rfl⟩, b), by simpa using hc,
        by simp⟩
    · exact ⟨.inr l, by simpa using hc, rfl⟩

end Smoothing

end TreeCurve

end SymplecticGeometry.StableCurve

end
