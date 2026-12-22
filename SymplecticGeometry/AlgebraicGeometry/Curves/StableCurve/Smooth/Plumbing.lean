/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.MvPolynomial
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Combinatorics.Quiver.Path.Weight
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Combinatorics.Quiver.Path.Weight
import TauCeti.Topology.Constructions.Pi

/-!
# Plumbing a tree of spheres: the deformations along the stratum, and the plumbing matrices

The plumbing of a tree of spheres `C : TreeCurve L` near its point of the space of stable
curves has two kinds of parameters, as in McDuff–Salamon's Appendix D: parameters that move the
special points of each component, keeping the combinatorics of the tree, and one gluing
parameter for each node. This file builds the first kind, and the matrices of the gluing in the
coordinates that it gives.

The special points of `C` are indexed by `C.Flag × Bool ⊕ L`, the branches of its nodes and its
labels, through `TauCeti.NodalGluing.Marking.specialPoint C.marking`. Since every component is
the same sphere, each component carries as special points the positions of the indices on it
(`TreeCurve.specialPoints_eq_image`), and two indices on one component at the same position are
equal (`TreeCurve.eq_of_specialPoint_snd_eq`).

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

The gluing is written in these coordinates by 2×2 matrices, over any commutative ring, for
positions `x p` of the special points and gluing parameters `t f`, one for each node. The
plumbing matrix `TreeCurve.plumbingMatrix C x t e` of a branch `e` over the node `f` is
`!![a, t f - a * b; 1, -b]`, with `a` the position of the flag point of `e` and `b` that of its
reverse: the matrix of `z ↦ a + t f / (z - b)`, of determinant `-t f`
(`TreeCurve.det_plumbingMatrix`), whose product with the matrix of the reverse branch is
`t f • 1` (`TreeCurve.plumbingMatrix_mul_plumbingMatrix_rev`). The transition matrix
`TreeCurve.transitionMatrix C x t v w` is the weight of the path in the tree from `v` to `w` for
these matrices, as `TreeCurve.transition` of `Smoothing.lean` is for the plumbing maps, and the
vector `TreeCurve.markVector C x t v i` of the mark of `i` on `v` is the transition matrix from
the component of the mark applied to `![x i, 1]`. All three commute with ring homomorphisms
(`TreeCurve.map_transitionMatrix` and its siblings). So for the positions
`stratumCoord C p + s p` they are polynomial in `(s, t)`: the evaluations at `(s, t)` of the same
matrices over `MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ` with the parameters as variables
(`TreeCurve.transitionMatrix_eq_map_eval`), at every `t`, `t f = 0` included.

Over a field, where every `t f` is nonzero, the transition matrices are invertible
(`TreeCurve.det_transitionMatrix_ne_zero`). They compose along the tree only up to a nonzero
scalar (`TreeCurve.exists_transitionMatrix_mul_transitionMatrix`), since a branch and its reverse
give `t f • 1`: rescaling the matrices of the branches `(f, true)` by `(t f)⁻¹` makes them
invertible matrices inverse on reversed branches, to which Tau Ceti's
`TauCeti.SerreGraph.SpanningTree.weight_path_mul_weight_path` applies. The vectors of one mark on
two components differ by the transition matrix between them, up to a nonzero scalar
(`TreeCurve.exists_markVector_eq_smul_mulVec`).

At gluing parameters `0` the plumbing matrix of a branch has rank one: it sends `![y, 1]` to
`(y - b) • ![a, 1]` (`TreeCurve.plumbingMatrix_zero_mulVec`). When the positions are distinct on
each component, induction along the path in the tree from `v` to the component of a mark, as in
`TreeCurve.tendsto_plumbingCoord` of `Smoothing.lean`, shows that the vector of the mark on `v` is
then a nonzero multiple of `![x q, 1]`, for the special point `q` of `v` at the projection
`C.pointToward v i` of the mark (`TreeCurve.exists_markVector_zero_eq_smul`): each step goes
through the first branch `e` of the path (`TreeCurve.transitionMatrix_eq_mul_of_crosses`), and
`y - b` is nonzero since the projection onto the target of `e` is not the flag point of the
reverse of `e`. So at `(s, t) = (0, 0)` the vector spans the line of
`stratumChart C v • C.pointToward v i` (`TreeCurve.mk_markVector_stratumCoord_zero`), and, its
entries being polynomial, it stays nonzero near `(0, 0)`
(`TreeCurve.eventually_markVector_ne_zero`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPoints`: the tree of spheres with the
  special points moved to given distinct positions.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumParams`: the parameters along the stratum.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform`: the deformation of a tree of spheres
  along its stratum.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbingMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.transitionMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.markVector`: the plumbing matrices, the transition
  matrices and the vectors of the marks.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumCoordPoly`: the positions of the moved special
  points as polynomials in the parameters.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.stratumParams_mem_nhds`: the parameters along the
  stratum form a neighbourhood of `0`.
* `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform_zero`: the deformation at `0` is the
  tree itself.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_stratumDeform_iff`: the deformation is
  stable exactly when the tree is.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbingMatrix_eq_map_eval`,
  `SymplecticGeometry.StableCurve.TreeCurve.transitionMatrix_eq_map_eval`,
  `SymplecticGeometry.StableCurve.TreeCurve.markVector_eq_eval_comp`: the three are polynomial
  in the parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_transitionMatrix_mul_transitionMatrix`,
  `SymplecticGeometry.StableCurve.TreeCurve.exists_markVector_eq_smul_mulVec`: for nonzero gluing
  parameters, the transition matrices compose, and the vectors of a mark on two components
  correspond, up to nonzero scalars.
* `SymplecticGeometry.StableCurve.TreeCurve.mk_markVector_stratumCoord_zero`,
  `SymplecticGeometry.StableCurve.TreeCurve.eventually_markVector_ne_zero`: at `(s, t) = (0, 0)`
  the vector of a mark spans the line of its projection, and near `(0, 0)` it does not vanish.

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

/-- Two indices of special points on the same component that name the same point are equal. -/
theorem eq_of_specialPoint_snd_eq {p q : C.Flag × Bool ⊕ L}
    (h₁ : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h₂ : (C.marking.specialPoint p).2 = (C.marking.specialPoint q).2) : p = q :=
  C.marking.specialPoint_injective (Sigma.ext h₁ (heq_of_eq h₂))

/-- On each component, the special points are the positions of the indices lying on it. -/
theorem specialPoints_eq_image (v : C.V) :
    C.marking.specialPoints v =
      (fun p ↦ (C.marking.specialPoint p).2) '' {p | (C.marking.specialPoint p).1 = v} := by
  ext z
  rw [Marking.specialPoints_eq_preimage_range]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg Sigma.fst hp, by simp [hp]⟩, fun ⟨p, hp, hz⟩ ↦ ⟨p, ?_⟩⟩
  exact Sigma.ext hp (heq_of_eq hz)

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
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      x p = x q → p = q) :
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
            (⟨(C.marking.specialPoint (.inl p)).1, x (.inl p)⟩ : Σ _ : C.V, OnePoint ℂ) := by
          obtain ⟨f, _ | _⟩ := p <;> simp [fstPoint_def, sndPoint_def]
        rw [key, key] at h
        exact Sum.inl_injective (hx _ _ (Sigma.ext_iff.1 h).1 (eq_of_heq (Sigma.ext_iff.1 h).2)) }
  marking :=
    { point l := ⟨(C.marking.point l).1, x (.inr l)⟩
      point_injective l l' h := by
        refine Sum.inr_injective (hx _ _ ?_ (eq_of_heq (Sigma.ext_iff.1 h).2))
        simpa only [Marking.specialPoint_inr] using congrArg Sigma.fst h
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

variable (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
  x p = x q → p = q)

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
@[simp]
theorem specialPoint_moveSpecialPoints (p : C.Flag × Bool ⊕ L) :
    (C.moveSpecialPoints x hx).marking.specialPoint p = ⟨(C.marking.specialPoint p).1, x p⟩ := by
  cases p with
  | inl e => exact (Marking.specialPoint_inl _ e).trans <|
      (flagPoint_data_moveSpecialPoints hx e).trans (by rw [Marking.specialPoint_inl])
  | inr l => exact (Marking.specialPoint_inr _ l).trans <|
      (marking_point_moveSpecialPoints hx l).trans (by rw [Marking.specialPoint_inr])

/-- The special point of a flag of the tree with moved special points, with the flag written
as one of the original tree, as later files write it. -/
@[simp]
theorem specialPoint_inl_moveSpecialPoints (e : C.Flag × Bool) :
    (C.moveSpecialPoints x hx).marking.specialPoint (.inl e) =
      ⟨(flagPoint C.data e).1, x (.inl e)⟩ :=
  (specialPoint_moveSpecialPoints hx (.inl e)).trans (by rw [Marking.specialPoint_inl])

/-- Leaving every special point in place gives the tree back. -/
theorem moveSpecialPoints_self :
    C.moveSpecialPoints (fun p ↦ (C.marking.specialPoint p).2)
      (fun _ _ ↦ C.eq_of_specialPoint_snd_eq) = C := by
  have hd : (C.moveSpecialPoints _ fun _ _ ↦ C.eq_of_specialPoint_snd_eq).data = C.data :=
    FlagPairData.ext fun e ↦
      (flagPoint_data_moveSpecialPoints (C := C) (fun _ _ ↦ C.eq_of_specialPoint_snd_eq) e).trans
        (congrArg (Sigma.mk _) (congrArg (fun z : Σ _ : C.V, OnePoint ℂ ↦ z.2)
          (C.marking.specialPoint_inl e)))
  have hm {d d' : FlagPairData C.V C.Flag fun _ ↦ OnePoint ℂ} (hd : d = d') (m : Marking d L)
      (m' : Marking d' L) (h : ∀ l, m.point l = m'.point l) : m ≍ m' := by
    subst hd
    exact heq_of_eq (Marking.ext h)
  cases C
  dsimp only [moveSpecialPoints] at hd hm ⊢
  congr 1
  · exact hm hd _ _ fun l ↦ by simp
  · exact proof_irrel_heq _ _

/-- The special points of a component of the tree with moved special points are the new
positions of the special points on it. -/
theorem specialPoints_moveSpecialPoints (v : C.V) :
    (C.moveSpecialPoints x hx).marking.specialPoints v =
      x '' {p | (C.marking.specialPoint p).1 = v} := by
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
    C.stratumChart (C.marking.specialPoint p).1 • (C.marking.specialPoint p).2 ≠ ∞ :=
  (exists_psl_smul_ne_infty _).choose_spec _ <| by
    rw [Finite.mem_toFinset, specialPoints_eq_image]
    exact ⟨p, rfl, rfl⟩

/-- The position of the special point `p` in the coordinate `stratumChart` of its component. -/
def stratumCoord (p : C.Flag × Bool ⊕ L) : ℂ :=
  (ne_infty_iff_exists.1 (C.stratumChart_smul_ne_infty p)).choose

/-- The position of a special point is its image under the coordinate of its component. -/
theorem coe_stratumCoord (p : C.Flag × Bool ⊕ L) :
    (C.stratumCoord p : OnePoint ℂ) =
      C.stratumChart (C.marking.specialPoint p).1 • (C.marking.specialPoint p).2 :=
  (ne_infty_iff_exists.1 (C.stratumChart_smul_ne_infty p)).choose_spec

/-- **The moved special points.** For `s : C.Flag × Bool ⊕ L → ℂ`, the point of the component of
the special point `p` at position `stratumCoord C p + s p` in the coordinate `stratumChart` of
that component. -/
def stratumPoint (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) : OnePoint ℂ :=
  (C.stratumChart (C.marking.specialPoint p).1)⁻¹ • ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ)

/-- The definition of the moved special points. -/
theorem stratumPoint_def (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) :
    C.stratumPoint s p = (C.stratumChart (C.marking.specialPoint p).1)⁻¹ •
      ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ) :=
  (rfl)

/-- **The positions of the moved special points are affine in the parameters**: in the
coordinate of its component, the moved special point `p` is at `stratumCoord C p + s p`. -/
theorem stratumChart_smul_stratumPoint (s : C.Flag × Bool ⊕ L → ℂ) (p : C.Flag × Bool ⊕ L) :
    C.stratumChart (C.marking.specialPoint p).1 • C.stratumPoint s p =
      ((C.stratumCoord p + s p : ℂ) : OnePoint ℂ) := by
  rw [stratumPoint_def, smul_inv_smul]

/-- A special point whose parameter vanishes stays in place. -/
theorem stratumPoint_of_eq_zero {s : C.Flag × Bool ⊕ L → ℂ} {p : C.Flag × Bool ⊕ L}
    (hp : s p = 0) : C.stratumPoint s p = (C.marking.specialPoint p).2 := by
  rw [stratumPoint_def, hp, add_zero, coe_stratumCoord, inv_smul_smul]

/-- At the parameter `0` no special point moves. -/
@[simp]
theorem stratumPoint_zero (p : C.Flag × Bool ⊕ L) :
    C.stratumPoint 0 p = (C.marking.specialPoint p).2 :=
  C.stratumPoint_of_eq_zero (Pi.zero_apply p)

/-- **The parameters along the stratum**: those `s` for which the moved special points
`stratumCoord C p + s p` of each component are pairwise distinct. -/
def stratumParams : Set (C.Flag × Bool ⊕ L → ℂ) :=
  {s | ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    C.stratumCoord p + s p = C.stratumCoord q + s q → p = q}

/-- A parameter lies along the stratum when the moved positions on each component are
pairwise distinct. -/
theorem mem_stratumParams_iff {s : C.Flag × Bool ⊕ L → ℂ} :
    s ∈ C.stratumParams ↔ ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      C.stratumCoord p + s p = C.stratumCoord q + s q → p = q :=
  Iff.rfl

/-- On the parameters along the stratum, the moved special points of each component are
pairwise distinct. -/
theorem eq_of_stratumPoint_eq {s : C.Flag × Bool ⊕ L → ℂ} (hs : s ∈ C.stratumParams)
    {p q : C.Flag × Bool ⊕ L} (h₁ : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h₂ : C.stratumPoint s p = C.stratumPoint s q) : p = q := by
  refine hs p q h₁ (OnePoint.coe_injective ?_)
  rw [← stratumChart_smul_stratumPoint, ← stratumChart_smul_stratumPoint, h₁, h₂]

/-- The parameter `0` lies along the stratum. -/
theorem zero_mem_stratumParams : 0 ∈ C.stratumParams := fun p q h₁ h₂ ↦ by
  refine C.eq_of_specialPoint_snd_eq h₁ ?_
  rw [Pi.zero_apply, Pi.zero_apply, add_zero, add_zero] at h₂
  have h := congrArg
    (fun z : ℂ ↦ (C.stratumChart (C.marking.specialPoint p).1)⁻¹ • (z : OnePoint ℂ)) h₂
  simpa only [coe_stratumCoord, h₁, inv_smul_smul] using h

/-- Two special points of one component at the same position `stratumCoord` are equal. -/
theorem eq_of_stratumCoord_eq {p q : C.Flag × Bool ⊕ L}
    (h₁ : (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1)
    (h₂ : C.stratumCoord p = C.stratumCoord q) : p = q :=
  C.zero_mem_stratumParams p q h₁ (by simpa using h₂)

/-- The parameters along the stratum are those for which, on each component `v`, the moved
positions of the special points on `v` form an injective family. -/
theorem stratumParams_eq_iInter_preimage :
    C.stratumParams = ⋂ v : C.V,
      (fun s (p : {p // (C.marking.specialPoint p).1 = v}) ↦ C.stratumCoord p + s p) ⁻¹'
        {t | Function.Injective t} := by
  ext s
  simp only [mem_stratumParams_iff, mem_iInter, mem_preimage, mem_ofPred_eq, Function.Injective,
    Subtype.forall, Subtype.mk.injEq]
  exact ⟨fun h _ p hp q hq ↦ h p q (hp.trans hq.symm), fun h p q hpq ↦ h _ p rfl q hpq.symm⟩

/-- The parameters along the stratum form an open set. -/
theorem isOpen_stratumParams : IsOpen C.stratumParams := by
  rw [stratumParams_eq_iInter_preimage]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_setOf_injective.preimage (by fun_prop)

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

/- The next lemmas are those of `moveSpecialPoints`, applied through `stratumDeform_def` by
unification: rewriting with `stratumDeform_def` fails, since their statements use an index or a
component of `C` as one of the deformed tree. -/

/-- **The special points of the deformation along the stratum**: the special point `p` lies on
the same component as before, at `stratumPoint C s p`. -/
@[simp]
theorem specialPoint_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (p : C.Flag × Bool ⊕ L) :
    (C.stratumDeform s hs).marking.specialPoint p =
      ⟨(C.marking.specialPoint p).1, C.stratumPoint s p⟩ :=
  specialPoint_moveSpecialPoints _ p

/-- The special point of a flag of the deformation along the stratum, with the flag written as
one of the original tree, as later files write it. -/
@[simp]
theorem specialPoint_inl_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (e : C.Flag × Bool) :
    (C.stratumDeform s hs).marking.specialPoint (.inl e) =
      ⟨(flagPoint C.data e).1, C.stratumPoint s (.inl e)⟩ :=
  (specialPoint_stratumDeform s hs (.inl e)).trans (by rw [Marking.specialPoint_inl])

/-- The flag points of the deformation along the stratum. -/
@[simp]
theorem flagPoint_data_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (e : C.Flag × Bool) :
    flagPoint (C.stratumDeform s hs).data e =
      ⟨(flagPoint C.data e).1, C.stratumPoint s (.inl e)⟩ :=
  flagPoint_data_moveSpecialPoints _ e

/-- The marks of the deformation along the stratum. -/
@[simp]
theorem marking_point_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (l : L) :
    (C.stratumDeform s hs).marking.point l =
      ⟨(C.marking.point l).1, C.stratumPoint s (.inr l)⟩ :=
  marking_point_moveSpecialPoints _ l

/-- The special points of a component of the deformation along the stratum are the moved
positions of the special points on it. -/
theorem specialPoints_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ) (hs : s ∈ C.stratumParams)
    (v : C.V) :
    (C.stratumDeform s hs).marking.specialPoints v =
      C.stratumPoint s '' {p | (C.marking.specialPoint p).1 = v} :=
  specialPoints_moveSpecialPoints _ v

variable (C) in
/-- **The deformation along the stratum at `0` is the tree itself.** -/
theorem stratumDeform_zero : C.stratumDeform 0 C.zero_mem_stratumParams = C := by
  rw [stratumDeform_def]
  convert moveSpecialPoints_self (C := C) using 2
  exact funext C.stratumPoint_zero

/-- **The deformation along the stratum keeps stability**: it is stable exactly when the tree
is. -/
theorem isStable_stratumDeform_iff [Fintype L] (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) : (C.stratumDeform s hs).IsStable ↔ C.IsStable := by
  rw [stratumDeform_def, isStable_moveSpecialPoints_iff]

end Stratum

/-! ### Plumbing matrices -/

section Matrix

open scoped Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **The plumbing matrix of a branch.** For positions `x p` of the special points, in the
coordinates of their components, and gluing parameters `t f`, one for each node, the matrix
`!![a, t f - a * b; 1, -b]` of the branch `e` over the node `f`, where `a` is the position of the
flag point of `e` and `b` that of its reverse. It is the matrix of the Möbius map
`z ↦ a + t f / (z - b)`, from the coordinate of the target of `e` to that of its source. -/
def plumbingMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (e : (serreGraph C.data).E) :
    Matrix (Fin 2) (Fin 2) R :=
  !![x (.inl e), t e.1 - x (.inl e) * x (.inl ((serreGraph C.data).rev e));
    1, -x (.inl ((serreGraph C.data).rev e))]

/-- The definition of the plumbing matrix. -/
theorem plumbingMatrix_def (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.plumbingMatrix x t e =
      !![x (.inl e), t e.1 - x (.inl e) * x (.inl ((serreGraph C.data).rev e));
        1, -x (.inl ((serreGraph C.data).rev e))] :=
  (rfl)

/-- The determinant of the plumbing matrix of a branch is minus the gluing parameter of its
node. -/
@[simp]
theorem det_plumbingMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) : (C.plumbingMatrix x t e).det = -t e.1 := by
  rw [plumbingMatrix_def, Matrix.det_fin_two_of]
  ring

/-- **The plumbing matrices of a branch and of its reverse** multiply to the gluing parameter of
their node times the identity. -/
theorem plumbingMatrix_mul_plumbingMatrix_rev (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.plumbingMatrix x t e * C.plumbingMatrix x t ((serreGraph C.data).rev e) = t e.1 • 1 := by
  rw [plumbingMatrix_def, plumbingMatrix_def, SerreGraph.rev_rev, serreGraph_rev_fst]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  ring

/-- **At gluing parameter `0` the plumbing matrix has rank one**: it sends `![y, 1]` to
`(y - b) • ![a, 1]`, with `a` the position of the flag point of the branch and `b` that of its
reverse. -/
theorem plumbingMatrix_zero_mulVec (x : C.Flag × Bool ⊕ L → R) (e : (serreGraph C.data).E)
    (y : R) : C.plumbingMatrix x 0 e *ᵥ ![y, 1] =
      (y - x (.inl ((serreGraph C.data).rev e))) • ![x (.inl e), 1] := by
  ext k
  fin_cases k <;> simp [plumbingMatrix_def] <;> ring

/-- A ring homomorphism carries the plumbing matrix to the plumbing matrix of the images of the
positions and of the gluing parameters. -/
theorem map_plumbingMatrix (φ : R →+* S) (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    φ.mapMatrix (C.plumbingMatrix x t e) = C.plumbingMatrix (φ ∘ x) (φ ∘ t) e := by
  rw [plumbingMatrix_def, plumbingMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The transition matrix between two components.** The weight of the path in the tree from
`v` to `w` for the plumbing matrices of its branches: the matrix of the composite of the plumbing
maps, from the coordinate of `w` to that of `v`. -/
def transitionMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v w : C.V) :
    Matrix (Fin 2) (Fin 2) R :=
  (C.isTree.spanningTree.path v w).weight
    fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ C.plumbingMatrix x t e.val

/-- The definition of the transition matrix. -/
theorem transitionMatrix_def (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v w : C.V) :
    C.transitionMatrix x t v w = (C.isTree.spanningTree.path v w).weight
      fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ C.plumbingMatrix x t e.val :=
  (rfl)

/-- The transition matrix from a component to itself is the identity. -/
@[simp]
theorem transitionMatrix_self (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v : C.V) :
    C.transitionMatrix x t v v = 1 := by
  rw [transitionMatrix_def]
  exact (congrArg _ (SerreGraph.SpanningTree.path_self _ _)).trans (Quiver.Path.weight_nil _ _)

/-- The transition matrix across one branch, from the coordinate of its target to that of its
source, is the plumbing matrix of that branch. -/
theorem transitionMatrix_src_tgt (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (e : (serreGraph C.data).E) :
    C.transitionMatrix x t ((serreGraph C.data).src e) ((serreGraph C.data).tgt e) =
      C.plumbingMatrix x t e := by
  refine (C.transitionMatrix_def x t _ _).trans ?_
  rw [SerreGraph.SpanningTree.path_src_tgt _ (by simp), Quiver.Path.weight_toPath,
    SerreGraph.dart_val]

/-- **The transition matrix starts with a branch on the path.** If the branch `e` is crossed from
its source to `w`, the transition matrix from the source of `e` to `w` is the plumbing matrix of
`e` times the transition matrix from the target of `e` to `w`. -/
theorem transitionMatrix_eq_mul_of_crosses (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    {w : C.V} {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) w e) :
    C.transitionMatrix x t ((serreGraph C.data).src e) w =
      C.plumbingMatrix x t e * C.transitionMatrix x t ((serreGraph C.data).tgt e) w := by
  refine (C.transitionMatrix_def x t _ _).trans ((congrArg _ (C.isTree.path_eq_comp_of_crosses
    ((serreGraph C.data).dart e) (by simpa using he))).trans ?_)
  refine (Quiver.Path.weight_comp _ _ _).trans
    (congrArg₂ (· * ·) ?_ (C.transitionMatrix_def x t _ _).symm)
  exact (Quiver.Path.weight_toPath _ _).trans (by rw [SerreGraph.dart_val])

/-- A ring homomorphism carries the transition matrix to the transition matrix of the images of
the positions and of the gluing parameters. -/
theorem map_transitionMatrix (φ : R →+* S) (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R)
    (v w : C.V) :
    φ.mapMatrix (C.transitionMatrix x t v w) = C.transitionMatrix (φ ∘ x) (φ ∘ t) v w := by
  rw [transitionMatrix_def, transitionMatrix_def]
  exact (Quiver.Path.map_weight φ.mapMatrix _ _).trans (by simp only [map_plumbingMatrix])

/-- The determinant of the transition matrix is the product, along the path in the tree, of
minus the gluing parameters of its branches. -/
theorem det_transitionMatrix (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v w : C.V) :
    (C.transitionMatrix x t v w).det = (C.isTree.spanningTree.path v w).weight
      fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ -t e.val.1 := by
  rw [transitionMatrix_def, ← Matrix.coe_detMonoidHom]
  exact (Quiver.Path.map_weight _ _ _).trans
    (by simp only [Matrix.coe_detMonoidHom, det_plumbingMatrix])

/-- **The vector of a mark on a component.** The homogeneous coordinates `![x i, 1]` of the
mark of `i` in the coordinate of its own component, carried to the coordinate of the component
`v` by the transition matrix. -/
def markVector (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v : C.V) (i : L) : Fin 2 → R :=
  C.transitionMatrix x t v (C.marking.point i).1 *ᵥ ![x (.inr i), 1]

/-- The definition of the vector of a mark. -/
theorem markVector_def (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v : C.V) (i : L) :
    C.markVector x t v i = C.transitionMatrix x t v (C.marking.point i).1 *ᵥ ![x (.inr i), 1] :=
  (rfl)

/-- On the component of the mark, its vector is `![x i, 1]`. -/
@[simp]
theorem markVector_fst (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (i : L) :
    C.markVector x t (C.marking.point i).1 i = ![x (.inr i), 1] := by
  rw [markVector_def, transitionMatrix_self, Matrix.one_mulVec]

/-- If the branch `e` is crossed from its source to the component of the mark of `i`, the vector
of the mark on the source of `e` is the plumbing matrix of `e` applied to its vector on the target
of `e`. -/
theorem markVector_eq_mulVec_of_crosses (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) {i : L}
    {e : (serreGraph C.data).E}
    (he : (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point i).1 e) :
    C.markVector x t ((serreGraph C.data).src e) i =
      C.plumbingMatrix x t e *ᵥ C.markVector x t ((serreGraph C.data).tgt e) i := by
  refine (C.markVector_def x t _ i).trans ?_
  rw [C.transitionMatrix_eq_mul_of_crosses x t he, ← Matrix.mulVec_mulVec]
  exact congrArg _ (C.markVector_def x t _ i).symm

/-- A ring homomorphism carries the vector of a mark to the vector of the mark for the images of
the positions and of the gluing parameters. -/
theorem map_markVector (φ : R →+* S) (x : C.Flag × Bool ⊕ L → R) (t : C.Flag → R) (v : C.V)
    (i : L) : φ ∘ C.markVector x t v i = C.markVector (φ ∘ x) (φ ∘ t) v i := by
  ext j
  rw [Function.comp_apply, markVector_def, RingHom.map_mulVec, markVector_def,
    ← RingHom.mapMatrix_apply, map_transitionMatrix]
  congr 2
  ext k
  fin_cases k <;> simp

end Matrix

/-! ### Nonzero gluing parameters -/

section Field

open scoped Matrix

variable {K : Type*} [Field K] {x : C.Flag × Bool ⊕ L → K} {t : C.Flag → K}

/-- For nonzero gluing parameters, the transition matrices have nonzero determinant. -/
theorem det_transitionMatrix_ne_zero (ht : ∀ f, t f ≠ 0) (v w : C.V) :
    (C.transitionMatrix x t v w).det ≠ 0 := by
  rw [det_transitionMatrix]
  exact Quiver.Path.weight_ne_zero (fun e ↦ neg_ne_zero.2 (ht _)) _

/-- The scalar by which the plumbing matrix of a branch is rescaled so that the matrices of a
branch and of its reverse are inverse: `(t f)⁻¹` on the branch `(f, true)` and `1` on
`(f, false)`. -/
private def rescale (t : C.Flag → K) (e : (serreGraph C.data).E) : K :=
  if e.2 then (t e.1)⁻¹ else 1

private theorem rescale_ne_zero (ht : ∀ f, t f ≠ 0) (e : (serreGraph C.data).E) :
    rescale C t e ≠ 0 := by
  unfold rescale
  split_ifs
  · exact inv_ne_zero (ht _)
  · exact one_ne_zero

private theorem rescale_mul_rescale_rev (ht : ∀ f, t f ≠ 0) (e : (serreGraph C.data).E) :
    rescale C t e * rescale C t ((serreGraph C.data).rev e) * t e.1 = 1 := by
  obtain ⟨f, _ | _⟩ := e <;> simp [rescale, serreGraph, ht f]

/-- The rescaled plumbing matrix, as an invertible matrix. -/
private def rescaledPlumbing (ht : ∀ f, t f ≠ 0) (e : (serreGraph C.data).E) :
    GL (Fin 2) K where
  val := rescale C t e • C.plumbingMatrix x t e
  inv := rescale C t ((serreGraph C.data).rev e) •
    C.plumbingMatrix x t ((serreGraph C.data).rev e)
  val_inv := by
    rw [smul_mul_smul_comm, plumbingMatrix_mul_plumbingMatrix_rev, smul_smul,
      rescale_mul_rescale_rev C ht, one_smul]
  inv_val := by
    have h := C.plumbingMatrix_mul_plumbingMatrix_rev x t ((serreGraph C.data).rev e)
    have h' := rescale_mul_rescale_rev C ht ((serreGraph C.data).rev e)
    rw [SerreGraph.rev_rev, serreGraph_rev_fst] at h h'
    rw [smul_mul_smul_comm, h, smul_smul, h', one_smul]

private theorem rescaledPlumbing_rev (ht : ∀ f, t f ≠ 0) (e : (serreGraph C.data).E) :
    rescaledPlumbing C (x := x) ht ((serreGraph C.data).rev e) =
      (rescaledPlumbing C (x := x) ht e)⁻¹ := by
  refine Units.ext ?_
  simp only [rescaledPlumbing, Units.inv_mk]

/-- The weight along the path from `v` to `w` of the rescaled plumbing matrices is the weight of
the scalars times the transition matrix. -/
private theorem weight_rescaledPlumbing (ht : ∀ f, t f ≠ 0) (v w : C.V) :
    (((C.isTree.spanningTree.path v w).weight fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦
      rescaledPlumbing C (x := x) ht e.val : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      ((C.isTree.spanningTree.path v w).weight fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦
        rescale C t e.val) • C.transitionMatrix x t v w := by
  rw [← Units.coeHom_apply, transitionMatrix_def]
  exact (Quiver.Path.map_weight _ _ _).trans (Quiver.Path.weight_smul _ _ _)

/-- **The transition matrices compose along the tree up to a nonzero scalar**, for nonzero
gluing parameters. The scalar cannot be dropped: the plumbing matrices of a branch and of its
reverse multiply to `t f • 1`. -/
theorem exists_transitionMatrix_mul_transitionMatrix (ht : ∀ f, t f ≠ 0) (u v w : C.V) :
    ∃ c : K, c ≠ 0 ∧
      C.transitionMatrix x t u v * C.transitionMatrix x t v w = c • C.transitionMatrix x t u w := by
  set W : C.V → C.V → K := fun a b ↦ (C.isTree.spanningTree.path a b).weight
    fun {c d : (serreGraph C.data).V} (e : c ⟶ d) ↦ rescale C t e.val
  have hW0 (a b : C.V) : W a b ≠ 0 :=
    Quiver.Path.weight_ne_zero
      (fun {c d : (serreGraph C.data).V} (e : c ⟶ d) ↦ rescale_ne_zero C ht e.val) _
  have h := congrArg (fun g : GL (Fin 2) K ↦ (g : Matrix (Fin 2) (Fin 2) K))
    (C.isTree.spanningTree.weight_path_mul_weight_path (wt := rescaledPlumbing C (x := x) ht)
      (fun e _ ↦ rescaledPlumbing_rev C ht e) u v w)
  simp only [Units.val_mul, weight_rescaledPlumbing, smul_mul_smul_comm] at h
  refine ⟨W u w / (W u v * W v w), div_ne_zero (hW0 u w) (mul_ne_zero (hW0 u v) (hW0 v w)), ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (mul_ne_zero (hW0 u v) (hW0 v w)),
    one_smul]

/-- **The vectors of a mark on two components differ by the transition matrix** between them, up
to a nonzero scalar, for nonzero gluing parameters. -/
theorem exists_markVector_eq_smul_mulVec (ht : ∀ f, t f ≠ 0) (v w : C.V) (i : L) :
    ∃ c : K, c ≠ 0 ∧
      C.markVector x t v i = c • (C.transitionMatrix x t v w *ᵥ C.markVector x t w i) := by
  obtain ⟨c, hc, h⟩ := C.exists_transitionMatrix_mul_transitionMatrix (x := x) ht v w
    (C.marking.point i).1
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [markVector_def, markVector_def, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

end Field

/-! ### Gluing parameters zero -/

section Zero

variable {K : Type*} [Field K]

/-- **The vectors of the marks at gluing parameters zero.** For positions `x` of the special
points that are pairwise distinct on each component and all gluing parameters `0`, the vector of
the mark of `i` on `v` is a nonzero multiple of `![x q, 1]`, where `q` is the special point of `v`
at the projection `C.pointToward v i` of that mark onto `v`: the mark itself when it lies on `v`,
otherwise the flag point of the first branch of the path in the tree from `v` to it. -/
theorem exists_markVector_zero_eq_smul (x : C.Flag × Bool ⊕ L → K)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
    (v : C.V) (i : L) :
    ∃ q, C.marking.specialPoint q = ⟨v, C.pointToward v i⟩ ∧
      ∃ c : K, c ≠ 0 ∧ C.markVector x 0 v i = c • ![x q, 1] := by
  induction hn : (serreGraph C.data).dist v (C.marking.point i).1
    using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hv : (C.marking.point i).1 = v
  · subst hv
    exact ⟨.inr i, by rw [Marking.specialPoint_inr, pointToward_fst], 1, one_ne_zero,
      by rw [markVector_fst, one_smul]⟩
  obtain ⟨e, rfl, he⟩ := exists_crosses_of_fst_ne hv
  -- The path from the source of `e` to the mark starts with `e`; its target is closer to the mark.
  have hdist :
      (serreGraph C.data).dist ((serreGraph C.data).tgt e) (C.marking.point i).1 < n := by
    have h1 := he.isBetween_tgt.dist_add_dist
    have h2 := he.dist_tgt
    have h3 := SerreGraph.dist_self (Γ := serreGraph C.data) ((serreGraph C.data).src e)
    omega
  obtain ⟨q, hq, c, hc, hm⟩ := ih _ hdist _ rfl
  -- The projection onto the target of `e` is not the flag point of the reverse of `e`, so their
  -- positions differ.
  have hne : x q - x (.inl ((serreGraph C.data).rev e)) ≠ 0 := by
    refine sub_ne_zero.2 fun h ↦ he.not_crosses_right
      (b := (serreGraph C.data).tgt e) (SerreGraph.crosses_rev.1 ?_)
    rw [← pointToward_eq_flagPoint_iff (SerreGraph.src_rev (serreGraph C.data) e)]
    have hq' := hx _ _ ((congrArg Sigma.fst hq).trans <|
      ((SerreGraph.src_rev _ e).symm.trans (serreGraph_src _)).trans
        (congrArg Sigma.fst (C.marking.specialPoint_inl _).symm)) h
    rw [hq'] at hq
    exact (congrArg Sigma.snd hq).symm.trans (congrArg Sigma.snd (C.marking.specialPoint_inl _))
  refine ⟨.inl e, ?_, c * (x q - x (.inl ((serreGraph C.data).rev e))), mul_ne_zero hc hne, ?_⟩
  · exact (C.marking.specialPoint_inl e).trans
      (Sigma.ext (serreGraph_src e).symm (heq_of_eq (pointToward_eq_flagPoint rfl he).symm))
  · refine (C.markVector_eq_mulVec_of_crosses x 0 he).trans ?_
    rw [hm, Matrix.mulVec_smul, plumbingMatrix_zero_mulVec, smul_smul]

/-- **The vectors of the marks do not vanish at gluing parameters zero**, for positions of the
special points that are pairwise distinct on each component. -/
theorem markVector_zero_ne_zero (x : C.Flag × Bool ⊕ L → K)
    (hx : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 → x p = x q → p = q)
    (v : C.V) (i : L) : C.markVector x 0 v i ≠ 0 := by
  obtain ⟨q, -, c, hc, h⟩ := C.exists_markVector_zero_eq_smul x hx v i
  rw [h, Ne, smul_eq_zero, not_or]
  exact ⟨hc, fun h ↦ one_ne_zero (congrFun h 1)⟩

end Zero

/-! ### Polynomial dependence on the parameters -/

section Polynomial

variable [Finite L]

open MvPolynomial

/-- The positions of the moved special points as polynomials in the parameters: the special
point `p` at `stratumCoord C p` plus the variable of `p`. The variables `Sum.inl p` are the
parameters along the stratum, the variables `Sum.inr f` the gluing parameters. -/
def stratumCoordPoly (p : C.Flag × Bool ⊕ L) : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  MvPolynomial.C (C.stratumCoord p) + X (.inl p)

/-- The definition of the polynomial positions. -/
theorem stratumCoordPoly_def (p : C.Flag × Bool ⊕ L) :
    C.stratumCoordPoly p = MvPolynomial.C (C.stratumCoord p) + X (.inl p) :=
  (rfl)

/-- Evaluated at `(s, t)`, the polynomial position of the special point `p` is
`stratumCoord C p + s p`. -/
@[simp]
theorem eval_stratumCoordPoly (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ)
    (p : C.Flag × Bool ⊕ L) :
    eval (Sum.elim s t) (C.stratumCoordPoly p) = C.stratumCoord p + s p := by
  simp [stratumCoordPoly_def]

/-- **The plumbing matrices are polynomial in the parameters**: for the positions
`stratumCoord C p + s p`, the plumbing matrix at `(s, t)` is the evaluation at `(s, t)` of the
plumbing matrix over the polynomial ring whose variables are the parameters, for every `t`,
`t f = 0` included. -/
theorem plumbingMatrix_eq_map_eval (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ)
    (e : (serreGraph C.data).E) :
    C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t e =
      (eval (Sum.elim s t)).mapMatrix
        (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)) e) := by
  rw [map_plumbingMatrix]
  congr 1 <;> ext <;> simp

/-- **The transition matrices are polynomial in the parameters**, as the plumbing matrices are
(`TreeCurve.plumbingMatrix_eq_map_eval`). -/
theorem transitionMatrix_eq_map_eval (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (v w : C.V) :
    C.transitionMatrix (fun p ↦ C.stratumCoord p + s p) t v w =
      (eval (Sum.elim s t)).mapMatrix
        (C.transitionMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)) v w) := by
  rw [map_transitionMatrix]
  congr 1 <;> ext <;> simp

/-- **The vectors of the marks are polynomial in the parameters**, as the plumbing matrices are
(`TreeCurve.plumbingMatrix_eq_map_eval`). -/
theorem markVector_eq_eval_comp (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (v : C.V) (i : L) :
    C.markVector (fun p ↦ C.stratumCoord p + s p) t v i =
      eval (Sum.elim s t) ∘ C.markVector C.stratumCoordPoly (fun f ↦ X (.inr f)) v i := by
  rw [map_markVector]
  congr 1 <;> ext <;> simp

/-- **The vectors of the marks at `(s, t) = (0, 0)` span the projections.** For the positions
`stratumCoord C p` of the special points and all gluing parameters `0`, the line spanned by the
vector of the mark of `i` on `v` is the point `stratumChart C v • C.pointToward v i` of the
projective line: the projection of the mark onto `v`, in the coordinate of `v`. -/
theorem mk_markVector_stratumCoord_zero (v : C.V) (i : L) :
    Projectivization.mk ℂ (C.markVector C.stratumCoord 0 v i)
        (C.markVector_zero_ne_zero _ (fun _ _ ↦ C.eq_of_stratumCoord_eq) v i) =
      equivProjectivization ℂ (C.stratumChart v • C.pointToward v i) := by
  obtain ⟨q, hq, c, -, h⟩ :=
    C.exists_markVector_zero_eq_smul _ (fun _ _ ↦ C.eq_of_stratumCoord_eq) v i
  have hcoe := C.coe_stratumCoord q
  rw [hq] at hcoe
  rw [← hcoe, equivProjectivization_apply_coe, Projectivization.mk_eq_mk_iff']
  exact ⟨c, h.symm⟩

/-- **The vectors of the marks do not vanish near `(s, t) = (0, 0)`**: for the positions
`stratumCoord C p + s p` and the gluing parameters `t`, the vector of the mark of `i` on `v` is
nonzero for all `(s, t)` in a neighbourhood of `0`. -/
theorem eventually_markVector_ne_zero (v : C.V) (i : L) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      C.markVector (fun p ↦ C.stratumCoord p + st.1 p) st.2 v i ≠ 0 := by
  -- The entries of the vector are polynomials in `(s, t)`.
  have hc : Continuous fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      C.markVector (fun p ↦ C.stratumCoord p + st.1 p) st.2 v i := by
    simp only [markVector_eq_eval_comp]
    have hse : Continuous fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦ Sum.elim st.1 st.2 :=
      continuous_pi fun k ↦ by cases k <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    exact continuous_pi fun j ↦ (MvPolynomial.continuous_eval _).comp hse
  refine hc.continuousAt.eventually_ne ?_
  simpa using C.markVector_zero_ne_zero _ (fun _ _ ↦ C.eq_of_stratumCoord_eq) v i

end Polynomial

end TreeCurve

end SymplecticGeometry.StableCurve

end
