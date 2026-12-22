/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic

/-!
# Plumbing a tree of spheres: the deformations along the stratum

The plumbing of a tree of spheres `C : TreeCurve L` near its point of the space of stable
curves has two kinds of parameters, as in McDuff–Salamon's Appendix D: parameters that move the
special points of each component, keeping the combinatorics of the tree, and one gluing
parameter for each node. This file builds the first kind.

The special points of `C` are indexed by `C.Flag × Bool ⊕ L`, the branches of its nodes and its
labels; `TreeCurve.specialPoint C p` is the point of the disjoint union of the components that
`p` names. Distinct indices name distinct points (`TreeCurve.specialPoint_injective`), and the
special points of a component, in the sense of Tau Ceti's
`TauCeti.NodalGluing.Marking.specialPoints`, are the points named by the indices on it
(`TreeCurve.specialPoints_eq_image`).

Moving every special point within its component to new positions that stay pairwise distinct on
each component gives a tree of spheres `TreeCurve.moveSpecialPoints C x hx` with the same
components, nodes, and incidences of marks and nodes. It is stable exactly when `C` is
(`TreeCurve.isStable_moveSpecialPoints_iff`), since each component carries as many special points
as before.

For each component `v`, `TreeCurve.stratumChart C v` is a Möbius transformation that sends no
special point of `v` to `∞`, and `TreeCurve.stratumCoord C p` is the position of the special
point `p` in the coordinate of its component that it defines. For `s : C.Flag × Bool ⊕ L → ℂ`,
the point `TreeCurve.stratumPoint C s p` is the point at position `stratumCoord C p + s p` in that
coordinate, affine in `s` (`TreeCurve.stratumChart_smul_stratumPoint`). The parameters `s` for
which these points stay pairwise distinct on each component form an open neighbourhood
`TreeCurve.stratumParams C` of `0` (`TreeCurve.stratumParams_mem_nhds`), and on it the moved tree
is `TreeCurve.stratumDeform C s hs`. At `s = 0` it is `C` (`TreeCurve.stratumDeform_zero`), and
it is stable when `C` is (`TreeCurve.isStable_stratumDeform_iff`). Taking `s p = 0` for some
special points keeps them in place, so a chart can fix three special points on each component
and use the positions of the others as coordinates along the stratum.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.specialPoint`: the special points of a tree of
  spheres, indexed by branches and labels.
* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPoints`: the tree of spheres with the
  special points moved to given distinct positions.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumParams`: the parameters along the stratum.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform`: the deformation of a tree of spheres
  along its stratum.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.stratumParams_mem_nhds`: the parameters along the
  stratum form a neighbourhood of `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform_zero`: the deformation at `0` is the
  tree itself.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_stratumDeform_iff`: the deformation is
  stable exactly when the tree is.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped MatrixGroups

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### The special points of a tree of spheres -/

/-- The special points of a tree of spheres, as points of the disjoint union of its components:
the index `.inl e` names the flag point of the branch `e`, and `.inr l` the mark of `l`. -/
def specialPoint : C.Flag × Bool ⊕ L → Σ _ : C.V, OnePoint ℂ :=
  Sum.elim (flagPoint C.data) C.marking.point

/-- The special point of a branch is its flag point. -/
@[simp]
theorem specialPoint_inl (e : C.Flag × Bool) : C.specialPoint (.inl e) = flagPoint C.data e :=
  (rfl)

/-- The special point of a label is its mark. -/
@[simp]
theorem specialPoint_inr (l : L) : C.specialPoint (.inr l) = C.marking.point l :=
  (rfl)

/-- Distinct branches and labels name distinct special points. -/
theorem specialPoint_injective : Function.Injective C.specialPoint :=
  (flagPoint_injective C.data).sumElim C.marking.point_injective fun e l ↦
    (C.marking.point_ne_flagPoint l e).symm

/-- Two indices of special points on the same component that name the same point are equal. -/
theorem eq_of_specialPoint_snd_eq {p q : C.Flag × Bool ⊕ L}
    (h₁ : (C.specialPoint p).1 = (C.specialPoint q).1)
    (h₂ : (C.specialPoint p).2 = (C.specialPoint q).2) : p = q :=
  C.specialPoint_injective (Sigma.ext h₁ (heq_of_eq h₂))

/-- On each component, the special points are those named by the indices lying on it. -/
theorem specialPoints_eq_image (v : C.V) :
    C.marking.specialPoints v =
      (fun p ↦ (C.specialPoint p).2) '' {p | (C.specialPoint p).1 = v} := by
  ext z
  simp only [Marking.mem_specialPoints_iff, flagPointSet_eq_range, mem_range, mem_image,
    mem_ofPred_eq, Sum.exists, specialPoint_inl, specialPoint_inr]
  refine or_congr ?_ ?_ <;> refine exists_congr fun a ↦ ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩ <;>
    exact Sigma.ext h.1 (heq_of_eq h.2)

/-! ### Moving the special points -/

section Move

variable {C} {x : C.Flag × Bool ⊕ L → OnePoint ℂ}

variable (C x) in
/-- **Moving the special points of a tree of spheres.** For positions `x p` of the special points
that are pairwise distinct on each component, the tree of spheres with the same components, nodes,
and incidences of marks and nodes, in which the special point `p` lies at `x p` on its
component.

Its body is exposed, so that other files see that its components and nodes are those of `C`. -/
@[expose]
def moveSpecialPoints
    (hx : ∀ p q, (C.specialPoint p).1 = (C.specialPoint q).1 → x p = x q → p = q) :
    TreeCurve L where
  V := C.V
  Flag := C.Flag
  data :=
    { fst := C.data.fst
      snd := C.data.snd
      fstPt f := x (.inl (f, false))
      sndPt f := x (.inl (f, true))
      flagPointOf_injective' p q h := by
        have key (p : C.Flag × Bool) : flagPointOf C.data.fst C.data.snd
            (fun f ↦ x (.inl (f, false))) (fun f ↦ x (.inl (f, true))) p =
            (⟨(C.specialPoint (.inl p)).1, x (.inl p)⟩ : Σ _ : C.V, OnePoint ℂ) := by
          obtain ⟨f, _ | _⟩ := p <;> simp [fstPoint_def, sndPoint_def]
        rw [key, key] at h
        exact Sum.inl_injective (hx _ _ (Sigma.ext_iff.1 h).1 (eq_of_heq (Sigma.ext_iff.1 h).2)) }
  marking :=
    { point l := ⟨(C.marking.point l).1, x (.inr l)⟩
      point_injective l l' h := by
        refine Sum.inr_injective (hx _ _ ?_ (eq_of_heq (Sigma.ext_iff.1 h).2))
        simpa only [specialPoint_inr] using congrArg Sigma.fst h
      point_notMem_flagPointSet l h := by
        rw [flagPointSet_eq_range] at h
        obtain ⟨⟨f, b⟩, hp⟩ := h
        refine Sum.inl_ne_inr (hx (.inl (f, b)) (.inr l) ?_ ?_) <;> cases b <;>
          simp only [flagPoint_false, flagPoint_true, fstPoint_def, sndPoint_def,
            Sigma.mk.injEq] at hp <;>
          simp [fstPoint_def, sndPoint_def, hp.1, eq_of_heq hp.2] }
  isTree := by
    convert C.isTree using 1
    simp only [serreGraph]
    congr 1
    funext p
    obtain ⟨f, _ | _⟩ := p <;> simp [fstPoint_def, sndPoint_def]

variable (hx : ∀ p q, (C.specialPoint p).1 = (C.specialPoint q).1 → x p = x q → p = q)

/-- The flag points of the tree with moved special points. -/
@[simp]
theorem flagPoint_data_moveSpecialPoints (e : C.Flag × Bool) :
    flagPoint (C.moveSpecialPoints x hx).data e = ⟨(flagPoint C.data e).1, x (.inl e)⟩ := by
  obtain ⟨f, _ | _⟩ := e <;> simp [fstPoint_def, sndPoint_def, moveSpecialPoints]

/-- The marks of the tree with moved special points. -/
@[simp]
theorem marking_point_moveSpecialPoints (l : L) :
    (C.moveSpecialPoints x hx).marking.point l = ⟨(C.marking.point l).1, x (.inr l)⟩ :=
  (rfl)

/-- **The special points of the tree with moved special points**: each lies on the same
component as before, at its new position. -/
theorem specialPoint_moveSpecialPoints (p : C.Flag × Bool ⊕ L) :
    (C.moveSpecialPoints x hx).specialPoint p = ⟨(C.specialPoint p).1, x p⟩ := by
  cases p
  · exact (specialPoint_inl _ _).trans (flagPoint_data_moveSpecialPoints hx _)
  · exact specialPoint_inr _ _

/-- Leaving every special point in place gives the tree back. -/
theorem moveSpecialPoints_self :
    C.moveSpecialPoints (fun p ↦ (C.specialPoint p).2) (fun _ _ ↦ C.eq_of_specialPoint_snd_eq) =
      C := by
  have hd : (C.moveSpecialPoints _ fun _ _ ↦ C.eq_of_specialPoint_snd_eq).data = C.data :=
    FlagPairData.ext fun e ↦
      (flagPoint_data_moveSpecialPoints (C := C) (fun _ _ ↦ C.eq_of_specialPoint_snd_eq) e).trans
        (congrArg (Sigma.mk _) (congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ z.2)
          (C.specialPoint_inl e)))
  have hm {d d' : FlagPairData C.V C.Flag fun _ ↦ OnePoint ℂ} (hd : d = d') (m : Marking d L)
      (m' : Marking d' L) (h : ∀ l, m.point l = m'.point l) : m ≍ m' := by
    subst hd
    exact heq_of_eq (Marking.ext h)
  cases C
  dsimp only [moveSpecialPoints] at hd hm ⊢
  congr 1
  · exact hm hd _ _ fun l ↦ rfl
  · exact proof_irrel_heq _ _

/-- The special points of a component of the tree with moved special points are the new
positions of the special points on it. -/
theorem specialPoints_moveSpecialPoints (v : C.V) :
    (C.moveSpecialPoints x hx).marking.specialPoints v = x '' {p | (C.specialPoint p).1 = v} := by
  rw [specialPoints_eq_image (C.moveSpecialPoints x hx) v]
  ext z
  simp only [mem_image, mem_ofPred_eq]
  refine exists_congr fun p ↦ ?_
  rw [specialPoint_moveSpecialPoints hx p]
  exact Iff.rfl

/-- **Moving the special points keeps stability**: every component carries as many special
points as before. -/
theorem isStable_moveSpecialPoints_iff [Fintype L] :
    (C.moveSpecialPoints x hx).IsStable ↔ C.IsStable := by
  rw [isStable_iff_forall_two_lt_encard, isStable_iff_forall_two_lt_encard]
  refine forall_congr' fun (v : C.V) ↦ ?_
  rw [specialPoints_moveSpecialPoints, specialPoints_eq_image, InjOn.encard_image,
    InjOn.encard_image]
  · exact fun p hp q hq h ↦ C.eq_of_specialPoint_snd_eq (hp.trans hq.symm) h
  · exact fun p hp q hq h ↦ hx p q (hp.trans hq.symm) h

end Move

/-! ### The deformation along the stratum -/

section Stratum

variable [Finite L]

/-- A Möbius transformation of the sphere of the component `v` that sends none of its special
points to `∞`: the coordinate on `v` in which the special points are moved. -/
def stratumChart (v : C.V) : PSL(2, ℂ) :=
  (exists_psl_smul_ne_infty (C.marking.finite_specialPoints v).toFinset).choose

/-- The coordinate of a component sends none of its special points to `∞`. -/
theorem stratumChart_smul_ne_infty (p : C.Flag × Bool ⊕ L) :
    C.stratumChart (C.specialPoint p).1 • (C.specialPoint p).2 ≠ ∞ :=
  (exists_psl_smul_ne_infty _).choose_spec _ <| by
    rw [Finite.mem_toFinset, specialPoints_eq_image]
    exact ⟨p, rfl, rfl⟩

/-- The position of the special point `p` in the coordinate `stratumChart` of its component. -/
def stratumCoord (p : C.Flag × Bool ⊕ L) : ℂ :=
  (ne_infty_iff_exists.1 (C.stratumChart_smul_ne_infty p)).choose

/-- The position of a special point is its image under the coordinate of its component. -/
theorem coe_stratumCoord (p : C.Flag × Bool ⊕ L) :
    (C.stratumCoord p : OnePoint ℂ) = C.stratumChart (C.specialPoint p).1 • (C.specialPoint p).2 :=
  (ne_infty_iff_exists.1 (C.stratumChart_smul_ne_infty p)).choose_spec

/-- **The moved special points.** For `s : C.Flag × Bool ⊕ L → ℂ`, the point of the component of
the special point `p` at position `stratumCoord C p + s p` in the coordinate `stratumChart` of
that component. -/
def stratumPoint (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) : OnePoint ℂ :=
  (C.stratumChart (C.specialPoint p).1)⁻¹ • ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ)

/-- The definition of the moved special points. -/
theorem stratumPoint_def (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) :
    C.stratumPoint s p =
      (C.stratumChart (C.specialPoint p).1)⁻¹ • ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ) :=
  (rfl)

/-- **The positions of the moved special points are affine in the parameters**: in the
coordinate of its component, the moved special point `p` is at `stratumCoord C p + s p`. -/
theorem stratumChart_smul_stratumPoint (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) :
    C.stratumChart (C.specialPoint p).1 • C.stratumPoint s p =
      ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ) := by
  rw [stratumPoint_def, smul_inv_smul]

/-- A special point whose parameter vanishes stays in place. -/
theorem stratumPoint_of_eq_zero {s : C.Flag × Bool ⊕ L → ℂ} {p : C.Flag × Bool ⊕ L}
    (hp : s p = 0) : C.stratumPoint s p = (C.specialPoint p).2 := by
  rw [stratumPoint_def, hp, add_zero, coe_stratumCoord, inv_smul_smul]

/-- At the parameter `0` no special point moves. -/
@[simp]
theorem stratumPoint_zero (p : C.Flag × Bool ⊕ L) : C.stratumPoint 0 p = (C.specialPoint p).2 :=
  C.stratumPoint_of_eq_zero (Pi.zero_apply p)

/-- **The parameters along the stratum**: those `s` for which the moved special points
`stratumCoord C p + s p` of each component are pairwise distinct. -/
def stratumParams : Set (C.Flag × Bool ⊕ L → ℂ) :=
  {s | ∀ p q, (C.specialPoint p).1 = (C.specialPoint q).1 →
    C.stratumCoord p + s p = C.stratumCoord q + s q → p = q}

/-- A parameter lies along the stratum when the moved positions on each component are
pairwise distinct. -/
theorem mem_stratumParams_iff {s : C.Flag × Bool ⊕ L → ℂ} :
    s ∈ C.stratumParams ↔ ∀ p q, (C.specialPoint p).1 = (C.specialPoint q).1 →
      C.stratumCoord p + s p = C.stratumCoord q + s q → p = q :=
  Iff.rfl

/-- On the parameters along the stratum, the moved special points of each component are
pairwise distinct. -/
theorem eq_of_stratumPoint_eq {s : C.Flag × Bool ⊕ L → ℂ} (hs : s ∈ C.stratumParams)
    {p q : C.Flag × Bool ⊕ L} (h₁ : (C.specialPoint p).1 = (C.specialPoint q).1)
    (h₂ : C.stratumPoint s p = C.stratumPoint s q) : p = q := by
  refine hs p q h₁ (OnePoint.coe_injective ?_)
  rw [← stratumChart_smul_stratumPoint, ← stratumChart_smul_stratumPoint, h₁, h₂]

/-- The parameter `0` lies along the stratum. -/
theorem zero_mem_stratumParams : 0 ∈ C.stratumParams := fun p q h₁ h₂ ↦ by
  refine C.eq_of_specialPoint_snd_eq h₁ ?_
  rw [Pi.zero_apply, Pi.zero_apply, add_zero, add_zero] at h₂
  have h := congrArg (fun z : ℂ ↦ (C.stratumChart (C.specialPoint p).1)⁻¹ • (z : OnePoint ℂ)) h₂
  simpa only [coe_stratumCoord, h₁, inv_smul_smul] using h

/-- The parameters along the stratum form an open set. -/
theorem isOpen_stratumParams : IsOpen C.stratumParams := by
  have : C.stratumParams = ⋂ p, ⋂ q, {s | (C.specialPoint p).1 = (C.specialPoint q).1 →
      C.stratumCoord p + s p = C.stratumCoord q + s q → p = q} := by
    ext s
    simp [mem_stratumParams_iff]
  rw [this]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦ ?_
  by_cases h : (C.specialPoint p).1 = (C.specialPoint q).1 ∧ p ≠ q
  · simpa [h.1, h.2] using
      isOpen_ne_fun (f := fun s : C.Flag × Bool ⊕ L → ℂ ↦ C.stratumCoord p + s p)
        (g := fun s ↦ C.stratumCoord q + s q) (by fun_prop) (by fun_prop)
  · rw [not_and_or, not_not] at h
    rcases h with h | h <;> simp [h]

/-- **The parameters along the stratum form a neighbourhood of `0`**: for small parameters the
moved special points of each component stay pairwise distinct. -/
theorem stratumParams_mem_nhds : C.stratumParams ∈ 𝓝 0 :=
  C.isOpen_stratumParams.mem_nhds C.zero_mem_stratumParams

/-- **The deformation of a tree of spheres along its stratum.** For a parameter `s` along the
stratum, the tree of spheres with the same components, nodes, and incidences of marks and nodes
as `C`, in which each special point `p` is moved to `stratumPoint C s p`, at position
`stratumCoord C p + s p` in the coordinate `stratumChart` of its component.

Its body is exposed, so that other files see that its components and nodes are those of `C`. -/
@[expose]
def stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams) : TreeCurve L :=
  C.moveSpecialPoints (C.stratumPoint s) fun _ _ h₁ h₂ ↦ C.eq_of_stratumPoint_eq hs h₁ h₂

variable {C}

/-- The definition of the deformation along the stratum. -/
theorem stratumDeform_def (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams) :
    C.stratumDeform s hs = C.moveSpecialPoints (C.stratumPoint s)
      (fun _ _ h₁ h₂ ↦ C.eq_of_stratumPoint_eq hs h₁ h₂) :=
  (rfl)

/-- **The special points of the deformation along the stratum**: the special point `p` lies on
the same component as before, at `stratumPoint C s p`. -/
theorem specialPoint_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (p : C.Flag × Bool ⊕ L) :
    (C.stratumDeform s hs).specialPoint p = ⟨(C.specialPoint p).1, C.stratumPoint s p⟩ :=
  specialPoint_moveSpecialPoints _ p

/-- The flag points of the deformation along the stratum. -/
theorem flagPoint_data_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (e : C.Flag × Bool) :
    flagPoint (C.stratumDeform s hs).data e = ⟨(flagPoint C.data e).1, C.stratumPoint s (.inl e)⟩ :=
  flagPoint_data_moveSpecialPoints _ e

/-- The marks of the deformation along the stratum. -/
theorem marking_point_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (l : L) :
    (C.stratumDeform s hs).marking.point l =
      ⟨(C.marking.point l).1, C.stratumPoint s (.inr l)⟩ :=
  (rfl)

variable (C) in
/-- **The deformation along the stratum at `0` is the tree itself.** -/
theorem stratumDeform_zero : C.stratumDeform 0 C.zero_mem_stratumParams = C := by
  rw [stratumDeform_def]
  convert moveSpecialPoints_self (C := C) using 2
  exact funext C.stratumPoint_zero

/-- **The deformation along the stratum keeps stability**: it is stable exactly when the tree
is. -/
theorem isStable_stratumDeform_iff [Fintype L] (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) : (C.stratumDeform s hs).IsStable ↔ C.IsStable :=
  isStable_moveSpecialPoints_iff _

end Stratum

end TreeCurve

end SymplecticGeometry.StableCurve

end
