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
import SymplecticGeometry.Logic.Embedding.Option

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
* `SymplecticGeometry.StableCurve.forget_optionMap_markSection`: forgetting marks along
  `e.optionMap` takes the section of the mark `e i` to that of `i`.
* `SymplecticGeometry.StableCurve.proj_smul`, `SymplecticGeometry.StableCurve.smul_markSection`,
  `SymplecticGeometry.StableCurve.smul_mem_nodeLocus_iff`: the relabelling of the universal curve
  is compatible with its projection, its sections and its node locus.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Function

namespace SymplecticGeometry.StableCurve

variable {L L' : Type*} [Fintype L] [Fintype L']

/-! ### Forgetting marks and the sections of the universal curve -/

/-- **Forgetting marks takes sections to sections.** Forgetting the marks outside the range of an
embedding `e : L' ↪ L`, while keeping the moving point `none` (`e.optionMap`), takes the section of
the mark `e i` over `w` to the section of the mark `i` over the forgotten curve. -/
theorem forget_optionMap_markSection (e : L' ↪ L) (h : 3 ≤ Fintype.card L') (i : L')
    (w : Moduli L) :
    forget e.optionMap (Fintype.le_card_option_of_le_card h) (markSection (e i) w) =
      markSection i (forget e h w) := by
  ext q
  rw [forget_apply]
  by_cases hq : Injective fun k ↦ (q k).getD i
  · have hq' : Injective fun k ↦ ((q.trans e.optionMap) k).getD (e i) := by
      convert e.injective.comp hq using 2 with k
      simp only [Embedding.trans_apply, comp_apply]
      cases q k <;> simp
    rw [markSection_apply_of_injective _ _ hq', markSection_apply_of_injective _ _ hq,
      forget_apply]
    refine congrArg _ (Embedding.ext fun k ↦ ?_)
    simp only [Embedding.trans_apply, Embedding.coeFn_mk]
    cases q k <;> simp
  · obtain ⟨a, b, ha, hb⟩ := q.exists_eq_none_eq_some_of_not_injective_getD hq
    rw [markSection_apply_of_eq_none_of_eq_some _ _ ha hb,
      markSection_apply_of_eq_none_of_eq_some (a := a) (b := b) _ _ (by simp [ha])
        (by simp [hb])]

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

end StableCurve

end SymplecticGeometry
