/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget

/-!
# Components of a forgotten tree and the labels beyond its nodes

Let `C` be a tree of spheres with marks labelled by `L`, and `e : L' ↪ L` an embedding of labels.
The contraction map `C.contraction e` of `TreeCurve.forget` collapses some components of `C` to
points and keeps the others in coordinates as components of `C.forget e`
(`TreeCurve.not_isContractedBy_iff`). This file shows that every component of `C.forget e` arises
in this way (`TreeCurve.exists_contraction_mk_eq`): the contraction map is surjective, the sphere
of a component of `C.forget e` is infinite, and the collapsed components and the other kept
components meet it in finitely many points.

It then compares two ways of forgetting marks, along `e : L₁ ↪ L` and `e' : L₂ ↪ L`. Let `v` be a
component of `C` kept along `e'` as a component `w` of `C.forget e'`, and look at a node of `w`,
the one toward a component `w₂`. If at least three labels of `L₁` remain, and the components of
`C` that are collapsed along `e` but kept along `e'` each carry, on the forgotten tree, a special
point besides their node toward `w` (a further node, or a mark of a label of `L₂` that `e` also
keeps), then some label of `L₁` has its mark beyond that node, as seen from `v`
(`TreeCurve.exists_pointToward_eq_flagPointToward_forget`). Otherwise every component of `C`
beyond the node would be collapsed along `e` (`TreeCurve.isContractedBy_of_forall_pointToward_ne`),
and the component of `C` kept as a leaf of `C.forget e'` beyond `w₂` would contradict the
assumption, since its mark would project onto `v` at the node.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_contraction_mk_eq`: every component of the
  forgotten tree is the image, in coordinates, of a component of `C`.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_pointToward_eq_flagPointToward_forget`: under
  the assumption above, a remaining label of `L₁` lies beyond each node of a component kept along
  `e'`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

open TauCeti NodalGluing

variable {L : Type*} {L' : Type*} {C : TreeCurve L} (e : L' ↪ L)

/-- **Every component of the forgotten tree comes from a component of `C`.** For each component
`w'` of `C.forget e` there is a component `u` of `C` that the contraction map keeps in coordinates
as `w'`: it sends the point `z` of the sphere of `u` to the point `z` of the sphere of `w'`, for
every `z`. -/
theorem exists_contraction_mk_eq (w' : (C.forget e).V) :
    ∃ u : C.V, ∀ z : OnePoint ℂ,
      C.contraction e (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w', z⟩ := by
  by_contra! h
  -- Every point of the sphere of `w'` would be a flag point, or the image of a collapsed
  -- component, and there are finitely many of each.
  let g : C.V → GluedCurve (C.forget e).data :=
    fun u ↦ C.contraction e (Quotient.mk _ ⟨u, OnePoint.infty⟩)
  refine Set.infinite_univ (α := OnePoint ℂ) ((((flagPointSet_finite (C.forget e).data).preimage
    (sigma_mk_injective (i := w')).injOn).union ((Set.finite_range g).preimage
      ((C.forget e).isClosedEmbedding_mk_sigmaMk w').injective.injOn)).subset fun z _ ↦ ?_)
  obtain ⟨y, hy⟩ := C.contraction_surjective e (Quotient.mk _ ⟨w', z⟩)
  obtain ⟨⟨u, z'⟩, rfl⟩ := Quotient.exists_rep y
  by_cases hu : C.IsContractedBy e u
  · obtain ⟨x, hx⟩ := (isContractedBy_iff e).1 hu
    exact .inr ⟨u, (hx _).trans ((hx z').symm.trans hy)⟩
  obtain ⟨w'', hw''⟩ := (not_isContractedBy_iff e).1 hu
  rcases eq_or_mem_flagPointSet_of_gluedRel (C.forget e).data
    ((gluedRelSetoid_r _ _ _).1 (Quotient.exact ((hw'' z').symm.trans hy))) with h' | h'
  · -- Then `u` is kept as `w'`.
    obtain ⟨rfl, -⟩ := Sigma.mk.inj h'
    obtain ⟨z₀, hz₀⟩ := h u
    exact absurd (hw'' z₀) hz₀
  · exact .inl h'.2

variable {L₁ L₂ : Type*} [Fintype L₁] {e : L₁ ↪ L} {e' : L₂ ↪ L}

/-- **A remaining label beyond each node of a kept component.** Let at least three labels of `L₁`
remain, let the contraction map of `C.forget e'` keep a component `v` of `C` in coordinates as a
component `w`, and let `w₂ ≠ w` be another component of `C.forget e'`. Assume that every
component `u` of `C` collapsed by forgetting the marks outside the range of `e`, and kept along
`e'` as a component `w' ≠ w`, has on `C.forget e'` a special point other than its node toward
`w`: a flag point on `w'` toward some component that differs from the flag point toward `w`, or
the projection onto `w'` of a mark of a label `l₂ : L₂` with `e' l₂` in the range of `e`. Then
the mark of some label `e l` projects onto `v` at the point that corresponds to the node of `w`
toward `w₂`. -/
theorem exists_pointToward_eq_flagPointToward_forget (h : 3 ≤ Fintype.card L₁) {v : C.V}
    {w : (C.forget e').V}
    (hv : ∀ z : OnePoint ℂ, C.contraction e' (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    {w₂ : (C.forget e').V} (hw₂ : w₂ ≠ w)
    (hspecial : ∀ (u : C.V) (w' : (C.forget e').V), C.IsContractedBy e u →
      (∀ z : OnePoint ℂ, C.contraction e' (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w', z⟩) →
      w' ≠ w →
      (∃ x, x ≠ w' ∧ (C.forget e').flagPointToward w' x ≠ (C.forget e').flagPointToward w' w) ∨
        ∃ l₂, e' l₂ ∈ Set.range e ∧
          (C.forget e').pointToward w' l₂ ≠ (C.forget e').flagPointToward w' w) :
    ∃ l : L₁, C.pointToward v (e l) = (C.forget e').flagPointToward w w₂ := by
  by_contra! hl
  -- A leaf `w'` of the part of `C.forget e'` beyond `w₂`, as seen from `w`, and a component `u`
  -- of `C` kept as `w'`.
  obtain ⟨w', hw'w, hw'flag, hleaf⟩ := exists_flagPointToward_eq_and_forall_flagPointToward_eq hw₂
  obtain ⟨u, hu⟩ := exists_contraction_mk_eq e' w'
  have huv : u ≠ v := by
    rintro rfl
    exact hw'w (eq_of_forall_mk_sigmaMk_eq fun z ↦ (hu z).symm.trans (hv z))
  -- The component `u` lies beyond the node, as seen from `v`, so it is collapsed along `e`.
  have hflag : C.flagPointToward v u = (C.forget e').flagPointToward w w₂ := by
    have := pointTowardPoint_forget_of_contraction_mk_eq e' hv (Quotient.mk _ ⟨u, OnePoint.infty⟩)
    rw [hu, pointTowardPoint_mk_of_ne _ hw'w, pointTowardPoint_mk_of_ne _ huv, hw'flag] at this
    exact this.symm
  have hcon : C.IsContractedBy e u :=
    isContractedBy_of_forall_pointToward_ne e h huv fun l ↦ hflag ▸ hl l
  -- Since `w'` is a leaf, a label of `L₂` kept by `e` has its mark beyond the node of `w`.
  obtain ⟨x, hxw', hx⟩ | ⟨l₂, ⟨l, hl₂⟩, hne⟩ := hspecial u w' hcon hu hw'w
  · exact hx (hleaf x hxw')
  · refine hl l ?_
    rw [← hw'flag, hl₂, ← pointToward_forget_of_contraction_mk_eq e' hv]
    exact pointToward_eq_flagPointToward_of_pointToward_ne hw'w hne

end TreeCurve

end SymplecticGeometry.StableCurve

end
