/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreIso

/-!
# Presentations of a marked curve in a chart of curves

A curve with `n` ordered marks meets a chart of curves `c : CurveChart g n ℓ` through a choice of
`ℓ` further points, a point `b` of the base of `c`, and an isomorphism from the curve with all
these marks to the fibre of `c` over `b`; the isomorphism may permute the `ℓ` further marks. This
is the data that Pardon's neighbourhoods of a stable map ([Pardon2016], Definition 9.1.3) and
the thickened maps of a chart attach to a curve. This file gives it one structure, whose curve is
any `TauCeti.NodalGluing.AuxiliaryMarkedCurve` with `n` ordered marks, such as the curve of a
`SymplecticGeometry.StableMap.SmoothNodalMap` or of a `SymplecticGeometry.StableMap`.

## Main definitions

* `SymplecticGeometry.CurveChart.Presentation c C`: a presentation of the curve `C` in the chart
  `c`: a marking of `C` by `Fin n ⊕ Fin ℓ` that extends its ordered marks, a point `b` of the
  base of `c`, and an arrow `φ` from `C` so marked to the fibre of `c` over `b`.
* `SymplecticGeometry.CurveChart.Presentation.chartPoint`: the point of the total space of `c`
  that a presentation assigns to a point of the normalization of `C`, the point given by `φ`
  (`SymplecticGeometry.CurveChart.pointOf`).
* `SymplecticGeometry.CurveChart.Presentation.IsRigid`: the curve marked by the presentation has
  no automorphism but the identity that fixes each mark, the extra marks one by one.
* `SymplecticGeometry.CurveChart.Presentation.relabel`: the presentation whose extra marks are
  relabelled along the permutation of `φ`, so that its arrow fixes every label.
* `SymplecticGeometry.CurveChart.Presentation.map`: a presentation of `C` carried to a presentation
  of `C'` along an isomorphism of marked curves `C ≅ C'`.
* The action of the group `c.Γ` of the chart on presentations (a `MulAction` instance): `γ`
  moves `b` to `γ • b` and follows `φ` by the isomorphism of fibres `c.fibreIso γ b`. The action
  laws hold because these isomorphisms are the identity for `1` and multiplicative, up to the
  transport along the laws on the base (`CurveChart.fibreIso_one_comp_eqToHom`,
  `CurveChart.fibreIso_mul_comp_eqToHom`).

## Main results

* `SymplecticGeometry.CurveChart.Presentation.proj_chartPoint`: these points lie over `b`.
* `SymplecticGeometry.CurveChart.Presentation.continuous_chartPoint`: they depend continuously on
  the point of the normalization.
* `SymplecticGeometry.CurveChart.Presentation.exists_chartPoint_eq`: every point of the fibre over
  `b` is one of them, and `SymplecticGeometry.CurveChart.Presentation.chartPoint_eq_chartPoint_iff`:
  two points of the normalization have the same point exactly when they are glued.
* `SymplecticGeometry.CurveChart.Presentation.eq_of_chartPoint_eq`: off the flag points, the point
  in the chart determines the point of the normalization, and
  `SymplecticGeometry.CurveChart.Presentation.chartPoint_mem_smoothLocus_iff`: the point in the
  chart lies in the smooth locus exactly off the flag points.
* `SymplecticGeometry.CurveChart.Presentation.chartPoint_marking_point_inl`: the point of an ordered
  mark is the value at `b` of the section of that mark of the chart.
* `SymplecticGeometry.CurveChart.Presentation.mfderiv_smul_φ`: the real derivative of `(γ • d).φ`
  is that of `d.φ` followed by that of `c.fibreIso γ d.b`.
* `SymplecticGeometry.CurveChart.Presentation.chartPoint_smul`: the points of `γ • d` are the
  images under `γ` of those of `d`.
* `SymplecticGeometry.CurveChart.Presentation.chartPoint_relabel`: relabelling does not change the
  points in the chart, and `SymplecticGeometry.CurveChart.Presentation.chartPoint_map_apply`:
  carrying a presentation along `e : C ≅ C'` moves them along `e`.
* `SymplecticGeometry.CurveChart.Presentation.isRigid_relabel_iff` and
  `SymplecticGeometry.CurveChart.Presentation.isRigid_map_iff`: neither relabelling nor carrying
  a presentation along an isomorphism of curves changes whether it is rigid.

`SymplecticGeometry.StableMap.GraphDatum x c` (`StableMap/GraphNeighbourhood.lean`) is
`c.Presentation x.curve`, and a `SymplecticGeometry.StableMap.PresentedMap`
(`StableMap/Thickening.lean`) holds one presentation of its curve in the chart of each of its
data.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.1.3.
-/

public section

open scoped Manifold ContDiff
open TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace CurveChart

variable {g n ℓ : ℕ}

/-- **A presentation of a marked curve in a chart of curves.** For a chart `c` of curves of genus
`g` with `n` ordered and `ℓ` extra marks, and a curve `C` with `n` ordered marks: a marking of
`C` by `Fin n ⊕ Fin ℓ` whose first `n` marks are those of `C`, a point `b` of the base of `c`, and
an arrow `φ` from `C` with this marking to the fibre of `c` over `b`. The arrow may permute the
`ℓ` extra marks. -/
@[ext]
structure Presentation (c : CurveChart g n ℓ) (C : AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) Empty)
    where
  /-- The marking by the ordered marks of the curve and `ℓ` extra points. -/
  marking : Marking C.data (Fin n ⊕ Fin ℓ)
  /-- The marking extends the ordered marks of the curve. -/
  marking_point_inl (i : Fin n) : marking.point (.inl i) = C.marking.point (.inl i)
  /-- The point of the base of the chart. -/
  b : c.B
  /-- The arrow from the curve, marked by `marking`, to the fibre of the chart over `b`. -/
  φ : AuxiliaryIso 𝓘(ℂ) ∞ marking (c.fibre b).marking

namespace Presentation

variable {c : CurveChart g n ℓ} {C : AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) Empty}
  (d : c.Presentation C)

/-- The point of the total space of the chart that a presentation assigns to a point `w` of the
normalization of the curve: the image of `φ w` in the fibre over `b`
(`SymplecticGeometry.CurveChart.pointOf`). -/
noncomputable def chartPoint : (Σ i, C.X i) → c.X :=
  c.pointOf d.φ

theorem chartPoint_def : d.chartPoint = c.pointOf d.φ :=
  (rfl)

/-- The point that a presentation assigns to `w` is the image of `φ w` in the fibre over `b`. -/
theorem chartPoint_apply (w : Σ i, C.X i) :
    d.chartPoint w = c.fibreHomeomorph d.b (Quotient.mk _ (d.φ w)) := by
  rw [chartPoint_def, pointOf_def]

/-- The points that a presentation assigns lie over its point of the base. -/
@[simp]
theorem proj_chartPoint (w : Σ i, C.X i) : c.family.proj (d.chartPoint w) = d.b := by
  rw [chartPoint_def, proj_pointOf]

/-- The point that a presentation assigns to a point of the normalization depends continuously on
it. -/
@[fun_prop]
theorem continuous_chartPoint : Continuous d.chartPoint :=
  d.chartPoint_def ▸ c.continuous_pointOf d.φ

/-- Every point of the fibre of the chart over `b` is the point that the presentation assigns to
some point of the normalization: the converse of `proj_chartPoint`. -/
theorem exists_chartPoint_eq {p : c.X} (hp : c.family.proj p = d.b) : ∃ w, d.chartPoint w = p :=
  d.chartPoint_def ▸ c.exists_pointOf_eq d.φ hp

/-- Two points of the normalization have the same point in the chart exactly when they have the
same image in the glued curve. -/
theorem chartPoint_eq_chartPoint_iff {w w' : Σ i, C.X i} :
    d.chartPoint w = d.chartPoint w' ↔ (Quotient.mk _ w : GluedCurve C.data) = Quotient.mk _ w' :=
  d.chartPoint_def ▸ c.pointOf_eq_pointOf_iff d.φ

/-- **Off the nodes, the point in the chart determines the point of the normalization.** If two
points of the normalization have the same point in the chart and the first is not a flag point,
they are equal. -/
theorem eq_of_chartPoint_eq {w w' : Σ i, C.X i} (hw : w ∉ flagPointSet C.data)
    (h : d.chartPoint w = d.chartPoint w') : w = w' :=
  eq_of_mk_eq_of_notMem_flagPointSet hw (d.chartPoint_eq_chartPoint_iff.mp h)

/-- **An ordered mark in the chart.** The point that a presentation assigns to the `i`-th ordered
mark of the curve is the value at `b` of the section of the `i`-th ordered mark of the chart. -/
theorem chartPoint_marking_point_inl (i : Fin n) :
    d.chartPoint (C.marking.point (.inl i)) = c.family.incl (c.markSection (.inl i) d.b) := by
  rw [c.incl_markSection, chartPoint_def, pointOf_def, ← d.marking_point_inl i,
    AuxiliaryIso.apply_inl]

/-- The point that a presentation assigns to `w` lies in the smooth locus of the family of the
chart exactly when `w` is not a flag point of the curve: `φ` and the homeomorphism of the glued
curve with the fibre both match the nodes. -/
theorem chartPoint_mem_smoothLocus_iff (w : Σ i, C.X i) :
    d.chartPoint w ∈ c.family.smoothLocus ↔ w ∉ flagPointSet C.data := by
  rw [chartPoint_def, pointOf_def, c.fibreHomeomorph_mk_mem_smoothLocus_iff,
    AuxiliaryIso.apply_mem_flagPointSet_iff]

/-! ### Rigidity -/

/-- **A rigid presentation**: the curve, marked by the presentation, has no automorphism other
than the identity that fixes each of its marks, the extra marks one by one. -/
def IsRigid : Prop :=
  Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ d.marking)

theorem isRigid_def : d.IsRigid ↔ Subsingleton (AuxiliaryAut.ordered 𝓘(ℂ) ∞ d.marking) :=
  Iff.rfl

/-! ### Relabelling the extra marks -/

/-- **A presentation relabelled along the permutation of its arrow**: the extra mark `j` gets the
label `d.φ.perm j`, the point of the base stays, and the arrow to the fibre is the same
isomorphism of curves, which now fixes every label (`perm_φ_relabel`). The points in the chart do
not change (`chartPoint_relabel`). -/
@[expose] noncomputable def relabel : c.Presentation C where
  marking := d.marking.reindex (Equiv.sumCongr (Equiv.refl _) d.φ.perm.symm).toEmbedding
  marking_point_inl i := by simp [d.marking_point_inl]
  b := d.b
  φ := (AuxiliaryIso.reindexPerm 𝓘(ℂ) ∞ d.marking d.φ.perm).symm.trans d.φ

@[simp]
theorem marking_relabel :
    d.relabel.marking =
      d.marking.reindex (Equiv.sumCongr (Equiv.refl _) d.φ.perm.symm).toEmbedding :=
  (rfl)

@[simp]
theorem b_relabel : d.relabel.b = d.b :=
  (rfl)

@[simp]
theorem φ_relabel :
    d.relabel.φ = (AuxiliaryIso.reindexPerm 𝓘(ℂ) ∞ d.marking d.φ.perm).symm.trans d.φ :=
  (rfl)

/-- The arrow of a relabelled presentation fixes every extra mark. -/
theorem perm_φ_relabel : d.relabel.φ.perm = Equiv.refl _ := by
  simp

/-- Relabelling a presentation does not change its points in the chart. -/
@[simp]
theorem chartPoint_relabel : d.relabel.chartPoint = d.chartPoint := by
  funext w
  rw [chartPoint_def, chartPoint_def]
  -- `φ_relabel` does not rewrite `c.pointOf d.relabel.φ`, whose implicit marking and point of the
  -- base are those of `d.relabel`, on which the type of `φ` depends; `pointOf_trans` applies to
  -- it up to unfolding `relabel`.
  exact (c.pointOf_trans _ d.φ w).trans
    (congrArg (c.pointOf d.φ) (AuxiliaryIso.reindexPerm_symm_apply d.marking d.φ.perm w))

/-- **Relabelling a presentation does not change whether it is rigid**: the relabelling arrow
identifies the automorphisms that fix every mark. -/
@[simp]
theorem isRigid_relabel_iff : d.relabel.IsRigid ↔ d.IsRigid := by
  rw [isRigid_def, isRigid_def, marking_relabel]
  exact (AuxiliaryIso.reindexPerm 𝓘(ℂ) ∞ d.marking d.φ.perm).subsingleton_ordered_congr.symm

/-! ### The action of the group of the chart -/

/-- **The group of a chart acts on presentations**: `γ` moves the point of the base to `γ • b`
and follows the arrow to the fibre by the isomorphism `c.fibreIso γ b` of fibres; the marking
stays. -/
noncomputable instance : SMul c.Γ (c.Presentation C) where
  smul γ d :=
    { d with
      b := γ • d.b
      φ := d.φ.trans (c.fibreIso γ d.b) }

@[simp]
theorem marking_smul (γ : c.Γ) : (γ • d).marking = d.marking :=
  (rfl)

@[simp]
theorem b_smul (γ : c.Γ) : (γ • d).b = γ • d.b :=
  (rfl)

@[simp]
theorem φ_smul (γ : c.Γ) : (γ • d).φ = d.φ.trans (c.fibreIso γ d.b) :=
  (rfl)

/-- **The differential of the arrow of `γ • d`.** For a presentation `d` of a curve in a chart and
an element `γ` of the group of the chart, the real derivative of `(γ • d).φ` at `z` is that of
`d.φ` at `z` followed by the real derivative of `c.fibreIso γ d.b` at `d.φ z`; this is the chain
rule for `d.φ.trans (c.fibreIso γ d.b)`. -/
theorem mfderiv_smul_φ (γ : c.Γ) (z : Σ i, C.X i) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (γ • d).φ z =
      ((c.fibreIso γ d.b).toIso.realMFDeriv (d.φ z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) d.φ z) := by
  rw [φ_smul, AuxiliaryIso.mfderiv_trans, Iso.realMFDeriv_def]
  -- `rfl`: `Iso.realMFDeriv` types its codomain as the tangent space at the component point
  -- `(e z).2`, while `mfderiv` on the sigma type uses the tangent space at `e z`. Both are `ℂ`,
  -- so the two sides agree only once `TangentSpace` is unfolded.
  rfl

/-- The point that `γ • d` assigns to `w` is the image under `γ` of the point that `d` assigns
to it. -/
@[simp]
theorem chartPoint_smul (γ : c.Γ) (w : Σ i, C.X i) : (γ • d).chartPoint w = γ • d.chartPoint w := by
  -- Generalize the point of the base and the arrow, which the dependent types fix.
  have key : ∀ q : Σ b', AuxiliaryIso 𝓘(ℂ) ∞ d.marking (c.fibre b').marking,
      q = ⟨γ • d.b, d.φ.trans (c.fibreIso γ d.b)⟩ →
      (c.fibreHomeomorph q.1 (Quotient.mk _ (q.2 w)) : c.X) = γ • d.chartPoint w := by
    rintro _ rfl
    rw [chartPoint_apply, c.smul_fibreHomeomorph, Iso.gluedCurveHomeomorph_mk,
      AuxiliaryIso.trans_apply, AuxiliaryIso.coe_toIso]
  rw [chartPoint_apply]
  -- The marking of `γ • d` is that of `d` by definition (`marking_smul`), so its point of the
  -- base and its arrow form such a pair.
  exact key ⟨(γ • d).b, (γ • d).φ⟩ (Sigma.ext (d.b_smul γ) (heq_of_eq (d.φ_smul γ)))

/-- **The action of the group of a chart on presentations is a `MulAction`**: the arrows
`c.fibreIso γ b` are the identity for `γ = 1` and multiplicative, up to the transport along the
action laws on the base (`CurveChart.fibreIso_one_comp_eqToHom` and
`CurveChart.fibreIso_mul_comp_eqToHom`). -/
noncomputable instance : MulAction c.Γ (c.Presentation C) where
  one_smul d := by
    refine Presentation.ext (d.marking_smul 1) ((d.b_smul 1).trans (one_smul _ _)) ?_
    rw [φ_smul]
    refine HEq.trans (AuxiliaryMarkedCurve.trans_eqToHom_heq
      (congrArg c.fibre (one_smul c.Γ d.b)) _).symm (heq_of_eq ?_)
    rw [AuxiliaryIso.trans_assoc, ← AuxiliaryMarkedCurve.comp_def, c.fibreIso_one_comp_eqToHom,
      AuxiliaryMarkedCurve.id_def, AuxiliaryIso.trans_refl]
  mul_smul γ δ d := by
    refine Presentation.ext rfl ((d.b_smul _).trans (mul_smul _ _ _)) ?_
    rw [φ_smul, φ_smul, φ_smul]
    refine HEq.trans (AuxiliaryMarkedCurve.trans_eqToHom_heq
      (congrArg c.fibre (mul_smul γ δ d.b)) _).symm (heq_of_eq ?_)
    rw [AuxiliaryIso.trans_assoc, ← AuxiliaryMarkedCurve.comp_def, c.fibreIso_mul_comp_eqToHom,
      AuxiliaryMarkedCurve.comp_def, AuxiliaryIso.trans_assoc]
    -- `(δ • d).b` is `δ • d.b` (`b_smul`), which cannot be rewritten under `fibreIso γ`, whose
    -- type depends on it.
    rfl

/-! ### Carrying a presentation along an isomorphism of curves -/

variable {C' : AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) Empty}
  (e : AuxiliaryIso 𝓘(ℂ) ∞ C.marking C'.marking)

/-- **A presentation carried along an isomorphism of marked curves** `e : C ≅ C'`: the marking
carried to `C'` along `e`, the same point of the base, and the arrow to the fibre preceded by the
inverse of `e` (`TauCeti.NodalGluing.AuxiliaryIso.ofMap`). -/
@[expose] noncomputable def map : c.Presentation C' where
  marking := d.marking.map e.toIso
  marking_point_inl i := by
    rw [Marking.point_map, d.marking_point_inl, AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inl]
  b := d.b
  φ := (AuxiliaryIso.ofMap _ d.marking).symm.trans d.φ

@[simp]
theorem marking_map : (d.map e).marking = d.marking.map e.toIso :=
  (rfl)

@[simp]
theorem b_map : (d.map e).b = d.b :=
  (rfl)

@[simp]
theorem φ_map : (d.map e).φ = (AuxiliaryIso.ofMap e.toIso d.marking).symm.trans d.φ :=
  (rfl)

/-- The arrow of a carried presentation permutes the extra marks as that of the presentation
does. -/
theorem perm_φ_map : (d.map e).φ.perm = d.φ.perm := by
  simp

/-- Carrying a presentation along `e : C ≅ C'` moves its points in the chart along `e`. -/
@[simp]
theorem chartPoint_map_apply (w : Σ i, C.X i) : (d.map e).chartPoint (e w) = d.chartPoint w := by
  rw [chartPoint_def, chartPoint_def]
  -- `φ_map` does not rewrite `c.pointOf (d.map e).φ`, whose implicit marking and point of the
  -- base are those of `d.map e`, on which the type of `φ` depends; `pointOf_trans` applies to it
  -- up to unfolding `map`.
  refine (c.pointOf_trans (AuxiliaryIso.ofMap _ d.marking).symm d.φ _).trans
    (congrArg (c.pointOf d.φ) ?_)
  rw [← AuxiliaryIso.coe_toIso e, ← AuxiliaryIso.coe_ofMap _ d.marking,
    AuxiliaryIso.symm_apply_apply]

/-- **Carrying a presentation along an isomorphism of curves does not change whether it is
rigid**: conjugation by the isomorphism identifies the automorphisms that fix every mark. -/
@[simp]
theorem isRigid_map_iff : (d.map e).IsRigid ↔ d.IsRigid := by
  rw [isRigid_def, isRigid_def, marking_map]
  exact (AuxiliaryIso.ofMap _ d.marking).subsingleton_ordered_congr.symm

end Presentation

end CurveChart

end SymplecticGeometry

end
