/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic

/-!
# A remaining label beyond each node of a forgotten tree, and collapsed components

Let `C` be a tree of spheres with marks labelled by `L`. This file compares two ways of forgetting
marks, along `e : L₁ ↪ L` and `e' : L₂ ↪ L`. Let `v` be a component of `C` kept along `e'` as a
component `w` of `C.forget e'`, and look at a node of `w`, the one toward a component `w₂`. If at
least three labels of `L₁` remain, and the components of `C` that are collapsed along `e` but kept
along `e'` each carry, on the forgotten tree, a special point besides their node toward `w` (a
further node, or a mark of a label of `L₂` that `e` also keeps), then some label of `L₁` has its
mark beyond that node, as seen from `v` (`TreeCurve.exists_pointToward_eq_flagPointToward_forget`).
Otherwise every component of `C` beyond the node would be collapsed along `e`
(`TreeCurve.isContractedBy_of_forall_pointToward_ne`), and the component of `C` kept as a leaf of
`C.forget e'` beyond `w₂`, which exists by `TreeCurve.exists_contraction_mk_eq`, would contradict
the assumption, since its mark would project onto `v` at the node.

As a consequence, if each component of `C` collapsed along `e` and kept along `e'` has three
distinct such special points on the forgotten tree, then every component collapsed along `e` is
collapsed along `e'` as well
(`TreeCurve.isContractedBy_of_isContractedBy_of_three_special`). For if `v` were kept along `e'`
as `w`, each of the three special points of `w` would be the projection onto `v` of the mark of a
label of `L₁`: for a node by the result above, for a mark of `e' l₂ = e l` because a kept
component keeps the projections. Three labels of `L₁` with distinct projections onto `v` cannot
exist when `v` is collapsed along `e`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_pointToward_eq_flagPointToward_forget`: under
  the assumption above, a remaining label of `L₁` lies beyond each node of a component kept along
  `e'`.
* `SymplecticGeometry.StableCurve.TreeCurve.isContractedBy_of_isContractedBy_of_three_special`:
  under the assumption with three special points, a component collapsed along `e` is collapsed
  along `e'`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

open TauCeti NodalGluing

variable {L L₁ L₂ : Type*} {C : TreeCurve L} [Fintype L₁] {e : L₁ ↪ L} {e' : L₂ ↪ L}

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

/-- **A component collapsed along `e` is collapsed along `e'`.** Let at least three labels of
`L₁` remain. Assume that every component `u` of `C` collapsed by forgetting the marks outside the
range of `e`, and kept along `e'` as a component `w'` of `C.forget e'`, has three pairwise
distinct special points on `w'`, each a flag point on `w'` toward another component, or the
projection onto `w'` of the mark of a label `l₂ : L₂` with `e' l₂` in the range of `e`. Then every
component of `C` collapsed along `e` is also collapsed along `e'`. -/
theorem isContractedBy_of_isContractedBy_of_three_special (h : 3 ≤ Fintype.card L₁)
    (hspecial : ∀ (u : C.V) (w' : (C.forget e').V), C.IsContractedBy e u →
      (∀ z : OnePoint ℂ, C.contraction e' (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w', z⟩) →
      ∃ p : Fin 3 ↪ OnePoint ℂ, ∀ k,
        (∃ x, x ≠ w' ∧ (C.forget e').flagPointToward w' x = p k) ∨
          ∃ l₂, e' l₂ ∈ Set.range e ∧ (C.forget e').pointToward w' l₂ = p k)
    {v : C.V} (hv : C.IsContractedBy e v) : C.IsContractedBy e' v := by
  by_contra hv'
  obtain ⟨w, hw⟩ := (not_isContractedBy_iff e').1 hv'
  -- Of three distinct special points of `w'`, one differs from the node of `w'` toward `w`.
  have hnode (u : C.V) (w' : (C.forget e').V) (hu : C.IsContractedBy e u)
      (huw : ∀ z : OnePoint ℂ,
        C.contraction e' (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w', z⟩) (_ : w' ≠ w) :
      (∃ x, x ≠ w' ∧ (C.forget e').flagPointToward w' x ≠ (C.forget e').flagPointToward w' w) ∨
        ∃ l₂, e' l₂ ∈ Set.range e ∧
          (C.forget e').pointToward w' l₂ ≠ (C.forget e').flagPointToward w' w := by
    obtain ⟨p, hp⟩ := hspecial u w' hu huw
    obtain ⟨k, hk⟩ : ∃ k, p k ≠ (C.forget e').flagPointToward w' w := by
      by_contra! hk
      exact absurd (p.injective ((hk 0).trans (hk 1).symm)) (by decide)
    rcases hp k with ⟨x, hx, hxk⟩ | ⟨l₂, hl₂, hl₂k⟩
    · exact .inl ⟨x, hx, by rwa [hxk]⟩
    · exact .inr ⟨l₂, hl₂, by rwa [hl₂k]⟩
  -- Each special point of `w` is the projection onto `v` of the mark of a label of `L₁`.
  obtain ⟨p, hp⟩ := hspecial v w hv hw
  have hlabel (k : Fin 3) : ∃ l : L₁, C.pointToward v (e l) = p k := by
    rcases hp k with ⟨x, hx, hxk⟩ | ⟨l₂, ⟨l, hl⟩, hl₂k⟩
    · obtain ⟨l, hl'⟩ := exists_pointToward_eq_flagPointToward_forget h hw hx hnode
      exact ⟨l, hl'.trans hxk⟩
    · exact ⟨l, by rw [hl, ← pointToward_forget_of_contraction_mk_eq e' hw, hl₂k]⟩
  choose q hq using hlabel
  have hinj : Function.Injective fun k ↦ C.pointToward v (e (q k)) := by
    simpa only [hq] using p.injective
  exact not_exists_injective_pointToward_of_isContractedBy e hv
    ⟨⟨q, Function.Injective.of_comp (f := fun l ↦ C.pointToward v (e l)) hinj⟩, hinj⟩

end TreeCurve

end SymplecticGeometry.StableCurve

end
