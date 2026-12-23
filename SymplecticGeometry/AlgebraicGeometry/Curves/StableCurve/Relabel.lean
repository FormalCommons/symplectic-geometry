/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Relabelling the marks of stable genus-zero curves

A permutation `γ` of the labels `L` acts on the space `Moduli L` of stable genus-zero curves by
relabelling the marks: `γ • w` is `forgetHomeomorph γ⁻¹ _ w`, so that its cross ratio at a
quadruple `q` of labels is that of `w` at `q` followed by `γ⁻¹` (`coe_smul_apply`). The mark
labelled `i` of `w` is the mark labelled `γ i` of `γ • w`; on the curve of a configuration `p` the
action is `p ↦ p ∘ γ⁻¹` (`smul_crossRatios`).

The same group acts on the universal curve `Moduli (Option L)` through `Equiv.optionCongr`, which
fixes the moving point `none`. The projection `proj` is equivariant (`proj_smul`), the section of
the mark `i` goes to that of `γ i` (`smul_markSection`), and the node locus is invariant
(`smul_mem_nodeLocus_iff`).

For labels `N ⊕ M`, such as the ordered marks `Fin 2` and the auxiliary marks `Fin r` of a domain
curve, a permutation `γ` of `M` acts on `Moduli (N ⊕ M)` and on `Moduli (Option (N ⊕ M))` as the
permutation `Equiv.sumCongr (Equiv.refl N) γ` of `N ⊕ M`, through Mathlib's
`Equiv.Perm.sumCongrHom` (`smul_eq_sumCongr_smul`, `smul_option_eq_sumCongr_smul`).

On a stable tree of spheres `C`, the action is relabelling the marks of the tree: the tree
`C.reindex γ⁻¹.toEmbedding`, whose mark labelled `γ i` is the mark labelled `i` of `C`, has the
point `γ • C.toModuli hC` (`TreeCurve.toModuli_reindex_perm`). It has the glued curve of `C`, and
its `fiberHomeomorph` is that of `C` followed by the action on the universal curve
(`TreeCurve.coe_fiberHomeomorph_reindex_perm`), since forgetting no mark of a stable tree
contracts nothing (`TreeCurve.forget_fiberHomeomorph_of_isStable_reindex`).

These are the only actions on `Moduli` given here. A single action of every group that acts on the
labels would act a second time, for instance by `Equiv.Perm (Fin 2)` on `Moduli (Fin 2 ⊕ Fin 2)`,
where Mathlib lets that group act on both summands.

## Main definitions

* `SymplecticGeometry.StableCurve.instMulActionPermModuli`: the action of `Equiv.Perm L` on
  `Moduli L`.
* `SymplecticGeometry.StableCurve.instMulActionPermModuliOption`: its action on
  `Moduli (Option L)`.
* `SymplecticGeometry.StableCurve.instMulActionPermModuliSum`,
  `SymplecticGeometry.StableCurve.instMulActionPermModuliOptionSum`: the actions of
  `Equiv.Perm M` on `Moduli (N ⊕ M)` and on `Moduli (Option (N ⊕ M))`.

## Main results

* `SymplecticGeometry.StableCurve.coe_smul_apply`: the cross ratios of a relabelled curve.
* `SymplecticGeometry.StableCurve.proj_smul`, `SymplecticGeometry.StableCurve.smul_markSection`,
  `SymplecticGeometry.StableCurve.smul_mem_nodeLocus_iff`: the relabelling of the universal curve
  is compatible with its projection, its sections and its node locus; `proj_smul_sum` is the
  first for a permutation of a summand of the labels.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_reindex_perm`,
  `SymplecticGeometry.StableCurve.TreeCurve.coe_fiberHomeomorph_reindex_perm`: the point and the
  `fiberHomeomorph` of a relabelled stable tree.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_reindex_sumCongr`,
  `SymplecticGeometry.StableCurve.TreeCurve.coe_fiberHomeomorph_reindex_sumCongr`: the same for a
  permutation of the summand `M` of the labels `N ⊕ M`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Function

namespace SymplecticGeometry.StableCurve

variable {L : Type*} [Fintype L]

/-! ### The action on `Moduli L` -/

/-- **Relabelling the marks.** A permutation `γ` of the labels acts on `Moduli L` by
`forgetHomeomorph γ⁻¹`: the cross ratio of `γ • w` at a quadruple `q` is that of `w` at
`q.trans γ⁻¹.toEmbedding` (`coe_smul_apply`), so the mark labelled `i` of `w` becomes the mark
labelled `γ i`. -/
instance : SMul (Equiv.Perm L) (Moduli L) where
  smul γ w := forgetHomeomorph γ⁻¹ (Moduli.nonempty_iff.1 ⟨w⟩) w

theorem smul_def (γ : Equiv.Perm L) (w : Moduli L) :
    γ • w = forgetHomeomorph γ⁻¹ (Moduli.nonempty_iff.1 ⟨w⟩) w :=
  (rfl)

/-- The cross ratio of the relabelled curve `γ • w` at a quadruple `q` of labels is that of `w`
at the quadruple `q` followed by `γ⁻¹`. -/
@[simp]
theorem coe_smul_apply (γ : Equiv.Perm L) (w : Moduli L) (q : Fin 4 ↪ L) :
    ((γ • w : Moduli L) : (Fin 4 ↪ L) → OnePoint ℂ) q =
      (w : (Fin 4 ↪ L) → OnePoint ℂ) (q.trans (γ⁻¹ : Equiv.Perm L).toEmbedding) := by
  rw [smul_def, forgetHomeomorph_apply, forget_apply]

/-- Relabelling the marks is an action of the permutations of the labels. -/
instance instMulActionPermModuli : MulAction (Equiv.Perm L) (Moduli L) where
  one_smul w := by
    ext q
    rw [coe_smul_apply]
    exact congrArg _ (Embedding.ext fun k ↦ by simp)
  mul_smul γ δ w := by
    ext q
    simp only [coe_smul_apply]
    exact congrArg _ (Embedding.ext fun k ↦ by simp [Equiv.Perm.mul_apply])

/-- On the curve of a configuration `p`, relabelling by `γ` gives the curve of the configuration
`p ∘ γ⁻¹`, which puts at the label `γ i` the point that `p` puts at `i`. -/
theorem smul_crossRatios (γ : Equiv.Perm L) (h : 3 ≤ Fintype.card L) (p : L ↪ OnePoint ℂ) :
    γ • (⟨crossRatios p, crossRatios_mem_moduliSet h p⟩ : Moduli L) =
      ⟨crossRatios ((γ⁻¹ : Equiv.Perm L).toEmbedding.trans p), crossRatios_mem_moduliSet h _⟩ := by
  rw [smul_def, forgetHomeomorph_apply, forget_crossRatios]

instance : ContinuousConstSMul (Equiv.Perm L) (Moduli L) where
  continuous_const_smul γ := by
    refine continuous_iff_continuousAt.2 fun w ↦ ?_
    simpa only [smul_def, forgetHomeomorph_apply] using
      (continuous_forget (γ⁻¹ : Equiv.Perm L).toEmbedding (Moduli.nonempty_iff.1 ⟨w⟩)).continuousAt

/-! ### The action on the universal curve -/

/-- **Relabelling the universal curve.** A permutation `γ` of the labels `L` acts on the universal
curve `Moduli (Option L)` as the permutation `Equiv.optionCongr γ` of `Option L`, which fixes the
moving point `none`. -/
instance instMulActionPermModuliOption : MulAction (Equiv.Perm L) (Moduli (Option L)) :=
  MulAction.compHom _
    { toFun := fun γ ↦ (Equiv.optionCongr γ : Equiv.Perm (Option L))
      map_one' := Equiv.optionCongr_one
      map_mul' := fun γ δ ↦ Equiv.ext fun o ↦ by cases o <;> simp [Equiv.Perm.mul_apply] }

theorem smul_eq_optionCongr_smul (γ : Equiv.Perm L) (x : Moduli (Option L)) :
    γ • x = (Equiv.optionCongr γ : Equiv.Perm (Option L)) • x :=
  (rfl)

/-- The cross ratio of `γ • x` on the universal curve at a quadruple `q` is that of `x` at `q`
followed by `Equiv.optionCongr γ⁻¹`. -/
@[simp]
theorem coe_smul_option_apply (γ : Equiv.Perm L) (x : Moduli (Option L))
    (q : Fin 4 ↪ Option L) :
    ((γ • x : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ) q =
      (x : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (q.trans (Equiv.optionCongr (γ⁻¹ : Equiv.Perm L)).toEmbedding) := by
  rw [smul_eq_optionCongr_smul, coe_smul_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def,
    Equiv.optionCongr_symm]

instance : ContinuousConstSMul (Equiv.Perm L) (Moduli (Option L)) where
  continuous_const_smul γ := by
    simpa only [smul_eq_optionCongr_smul] using
      continuous_const_smul (Equiv.optionCongr γ : Equiv.Perm (Option L))

/-- **The projection of the universal curve is equivariant.** -/
theorem proj_smul (h : 3 ≤ Fintype.card L) (γ : Equiv.Perm L) (x : Moduli (Option L)) :
    proj h (γ • x) = γ • proj h x := by
  ext q
  simp only [proj_apply, coe_smul_option_apply, coe_smul_apply]
  exact congrArg _ (Embedding.ext fun k ↦ by simp)

/-- **Relabelling moves the sections of the marks.** The relabelling by `γ` takes the section of
the mark `i` over `w` to the section of the mark `γ i` over `γ • w`. -/
theorem smul_markSection (γ : Equiv.Perm L) (i : L) (w : Moduli L) :
    γ • markSection i w = markSection (γ i) (γ • w) := by
  have h := forget_optionMap_markSection (γ⁻¹ : Equiv.Perm L).toEmbedding
    (Moduli.nonempty_iff.1 ⟨w⟩) (γ i) w
  simp only [Equiv.toEmbedding_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
  ext q
  rw [coe_smul_option_apply, smul_def, forgetHomeomorph_apply, Equiv.Perm.inv_def, ← h,
    forget_apply]
  exact congrArg _ (Embedding.ext fun k ↦ by simp [-Equiv.optionCongr_symm])

/-- Relabelling by `γ` keeps the node locus: the split `A` of the labels of a point of the node
locus becomes the split `γ '' A` of the labels of its relabelling. -/
private theorem smul_mem_nodeLocus {γ : Equiv.Perm L} {x : Moduli (Option L)}
    (hx : x ∈ nodeLocus L) :
    γ • x ∈ nodeLocus L := by
  obtain ⟨A, ⟨a, ha, a', ha', haa'⟩, ⟨b, hb, b', hb', hbb'⟩, hA⟩ := mem_nodeLocus_iff.1 hx
  refine mem_nodeLocus_iff.2 ⟨(γ⁻¹ : Equiv.Perm L) ⁻¹' A,
    ⟨γ a, by simpa using ha, γ a', by simpa using ha', γ.injective.ne haa'⟩,
    ⟨γ b, by simpa using hb, γ b', by simpa using hb', γ.injective.ne hbb'⟩,
    fun b a a' hba hba' haa' ha' hb ↦ ?_⟩
  rw [coe_smul_option_apply]
  convert hA _ _ _ ((γ⁻¹ : Equiv.Perm L).injective.ne hba)
    ((γ⁻¹ : Equiv.Perm L).injective.ne hba') ((γ⁻¹ : Equiv.Perm L).injective.ne haa') ha' hb
    using 2
  ext k : 1
  fin_cases k <;> simp

/-- **Relabelling keeps the node locus.** -/
@[simp]
theorem smul_mem_nodeLocus_iff {γ : Equiv.Perm L} {x : Moduli (Option L)} :
    γ • x ∈ nodeLocus L ↔ x ∈ nodeLocus L :=
  ⟨fun h ↦ inv_smul_smul γ x ▸ smul_mem_nodeLocus h, smul_mem_nodeLocus⟩

/-! ### Relabelling stable trees -/

namespace TreeCurve

variable {C : TreeCurve L}

/-- **The point of a relabelled stable tree.** For a stable tree of spheres `C` and a permutation
`γ` of the labels, the tree `C.reindex γ⁻¹.toEmbedding`, whose mark labelled `γ i` is the mark
labelled `i` of `C`, is stable (`isStable_reindex_equiv_iff`), and its point of `Moduli L` is
`γ • C.toModuli hC`. -/
theorem toModuli_reindex_perm (hC : C.IsStable) (γ : Equiv.Perm L) :
    (C.reindex (γ⁻¹ : Equiv.Perm L).toEmbedding).toModuli ((isStable_reindex_equiv_iff C _).2 hC) =
      γ • C.toModuli hC := by
  rw [smul_def, forgetHomeomorph_apply, toModuli_reindex]

/-- **`fiberHomeomorph` of a relabelled stable tree.** For a stable tree of spheres `C` and a
permutation `γ` of the labels, the relabelled tree `C.reindex γ⁻¹.toEmbedding` has the glued curve
of `C`, and its `fiberHomeomorph` at a point `x` of that curve is the relabelling by `γ` of
`fiberHomeomorph hC x` on the universal curve. -/
theorem coe_fiberHomeomorph_reindex_perm [DecidableEq L] (hC : C.IsStable) (γ : Equiv.Perm L)
    (x : TauCeti.NodalGluing.GluedCurve C.data) :
    (fiberHomeomorph ((isStable_reindex_equiv_iff C (γ⁻¹ : Equiv.Perm L)).2 hC) x :
        Moduli (Option L)) =
      γ • (fiberHomeomorph hC x : Moduli (Option L)) := by
  ext q
  rw [← forget_fiberHomeomorph_of_isStable_reindex _ hC, forget_apply, coe_smul_option_apply]
  exact congrArg _ (Embedding.ext fun k ↦ by cases h : q k <;> simp [h])

end TreeCurve

/-! ### Relabelling a summand of the labels -/

variable {N M : Type*} [Fintype N] [Fintype M]

/-- A permutation `γ` of `M` acts on `Moduli (N ⊕ M)` as the permutation
`Equiv.sumCongr (Equiv.refl N) γ` of the labels, which fixes those of `N`
(`smul_eq_sumCongr_smul`). -/
instance instMulActionPermModuliSum : MulAction (Equiv.Perm M) (Moduli (N ⊕ M)) :=
  MulAction.compHom _ ((Equiv.Perm.sumCongrHom N M).comp (MonoidHom.inr _ _))

theorem smul_eq_sumCongr_smul (γ : Equiv.Perm M) (w : Moduli (N ⊕ M)) :
    γ • w = (Equiv.sumCongr (Equiv.refl N) γ : Equiv.Perm (N ⊕ M)) • w :=
  (rfl)

instance : ContinuousConstSMul (Equiv.Perm M) (Moduli (N ⊕ M)) where
  continuous_const_smul γ := by
    simpa only [smul_eq_sumCongr_smul] using
      continuous_const_smul (Equiv.sumCongr (Equiv.refl N) γ : Equiv.Perm (N ⊕ M))

/-- A permutation `γ` of `M` acts on the universal curve `Moduli (Option (N ⊕ M))` as the
permutation `Equiv.sumCongr (Equiv.refl N) γ` of `N ⊕ M` (`smul_option_eq_sumCongr_smul`). -/
instance instMulActionPermModuliOptionSum : MulAction (Equiv.Perm M) (Moduli (Option (N ⊕ M))) :=
  MulAction.compHom _ ((Equiv.Perm.sumCongrHom N M).comp (MonoidHom.inr _ _))

theorem smul_option_eq_sumCongr_smul (γ : Equiv.Perm M) (x : Moduli (Option (N ⊕ M))) :
    γ • x = (Equiv.sumCongr (Equiv.refl N) γ : Equiv.Perm (N ⊕ M)) • x :=
  (rfl)

instance : ContinuousConstSMul (Equiv.Perm M) (Moduli (Option (N ⊕ M))) where
  continuous_const_smul γ := by
    simpa only [smul_option_eq_sumCongr_smul] using
      continuous_const_smul (Equiv.sumCongr (Equiv.refl N) γ : Equiv.Perm (N ⊕ M))

/-- **The projection of the universal curve is equivariant for a permutation of a summand of the
labels.** -/
theorem proj_smul_sum (h : 3 ≤ Fintype.card (N ⊕ M)) (γ : Equiv.Perm M)
    (x : Moduli (Option (N ⊕ M))) :
    proj h (γ • x) = γ • proj h x := by
  rw [smul_option_eq_sumCongr_smul, proj_smul, ← smul_eq_sumCongr_smul]

namespace TreeCurve

variable {C : TreeCurve (N ⊕ M)}

/-- **The point of a stable tree with a summand of its labels relabelled.** For a stable tree of
spheres `C` with labels `N ⊕ M` and a permutation `γ` of `M`, the tree whose mark labelled `γ i`
is the mark labelled `i` of `C`, for `i` in `M`, and whose marks of `N` are those of `C`, is
stable, and its point of `Moduli (N ⊕ M)` is `γ • C.toModuli hC`. -/
theorem toModuli_reindex_sumCongr (hC : C.IsStable) (γ : Equiv.Perm M) :
    (C.reindex (Equiv.sumCongr (Equiv.refl N) γ⁻¹).toEmbedding).toModuli
        ((isStable_reindex_equiv_iff C _).2 hC) =
      γ • C.toModuli hC := by
  rw [smul_eq_sumCongr_smul, ← toModuli_reindex_perm hC, Equiv.Perm.sumCongr_inv,
    ← Equiv.Perm.one_def, inv_one]

/-- **`fiberHomeomorph` of a stable tree with a summand of its labels relabelled.** For a stable
tree of spheres `C` with labels `N ⊕ M` and a permutation `γ` of `M`, `fiberHomeomorph` of the tree
relabelled as in `toModuli_reindex_sumCongr` at a point `x` of the glued curve of `C` is the
relabelling by `γ` of `fiberHomeomorph hC x` on the universal curve. -/
theorem coe_fiberHomeomorph_reindex_sumCongr [DecidableEq N] [DecidableEq M] (hC : C.IsStable)
    (γ : Equiv.Perm M) (x : TauCeti.NodalGluing.GluedCurve C.data) :
    (fiberHomeomorph
        ((isStable_reindex_equiv_iff C (Equiv.sumCongr (Equiv.refl N) γ⁻¹)).2 hC) x :
        Moduli (Option (N ⊕ M))) =
      γ • (fiberHomeomorph hC x : Moduli (Option (N ⊕ M))) := by
  rw [smul_option_eq_sumCongr_smul, ← coe_fiberHomeomorph_reindex_perm hC,
    Equiv.Perm.sumCongr_inv, ← Equiv.Perm.one_def, inv_one]

end TreeCurve

end StableCurve

end SymplecticGeometry
