/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prism
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Simplicial
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom
import SymplecticGeometry.Topology.FiberBundle.Principal.Lift
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# The generators of the prism over a generator of the equivariant chains of `simplicialPL`

Let `E` carry an action of `Circle` whose orbit projection is a principal bundle, and let `X` be
a space with a continuous action of `Circle`. Over an index `i = (k, q)` of
`SymplecticGeometry.CircleMFSet.simplicialPL hE`, the file
`SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prism` chooses indices of the prism
`SymplecticGeometry.CircleMFSet.prism hE` over the staircase simplices of `Δᵏ × [0,1]`
(`SymplecticGeometry.CircleMFSet.prismSimplex`) and over the faces between them
(`SymplecticGeometry.CircleMFSet.prismFace`). This file carries the `X` coordinate of a
generator `g` of the equivariant chains of `simplicialPL hE` on `X` over these indices, giving
generators of the equivariant chains of the prism on `X`.

Both are cases of one construction. Let `q'` be a class of maps from the standard `m`-simplex
to `E × [0,1]` and `φ` a continuous map from the standard `m`-simplex to `Δᵏ × [0,1]` such that
the chosen representative of `q'` lies, up to the action of `Circle`, over
`Prod.map i.2.out id ∘ φ`. Since the orbit projection of `E` is a principal bundle, there is a
unique continuous `θ : Δᵐ → Circle`, `SymplecticGeometry.CircleMFSet.prismShift`, with
`θ x • i.2.out (φ x).1 = (q'.out x).1` for all `x`
(`SymplecticGeometry.OrbitFiber.existsUnique_continuousMap_smul_eq`, used as in the proof of
`SymplecticGeometry.CircleMFSet.bijective_pushforward_simplicialOrbitFamilyHom`). For an
equivariant map `σ` over `i`, `SymplecticGeometry.CircleMFSet.prismCellMap` is the equivariant
map over `(m, q')` whose `X` coordinate at `x` is `θ x` times the `X` coordinate of `σ` at
`(φ x).1`: the shift `θ` turns the `X` coordinate of `σ`, which goes with `i.2.out`, into one
that goes with `q'.out`.

The generators `SymplecticGeometry.CircleMFSet.prismSimplexGenerator` and
`SymplecticGeometry.CircleMFSet.prismFaceGenerator` are this construction at
`prismSimplex hE g.idx j` over `PLCell.staircaseSimplex`, and at `prismFace hE g.idx a` over
`PLCell.staircaseFace`. Their faces and ends can be compared with other generators through the
uniqueness of `θ`, `SymplecticGeometry.CircleMFSet.eq_prismShift`, and
`SymplecticGeometry.CircleMFSet.EquivariantFamily.generator_ext`, or, without computing `θ`,
through their orbit maps: the orbit map of `prismCellMap` does not involve `θ`
(`SymplecticGeometry.CircleMFSet.orbitMap_prismCellMap_apply`), and generators with the same index
and the same orbit map are equal
(`SymplecticGeometry.CircleMFSet.EquivariantFamily.generator_ext_orbitMap`).

The second way gives the generators over the two end faces of the prism. The orbit map of the
image of an equivariant map under a morphism of circle MF-sets is computed by
`SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap_pushforward_apply`. So the generator
over the last face is the image of `g` under the end `prismι₀ hE`
(`SymplecticGeometry.CircleMFSet.prismFaceGenerator_last`), and the generator over the `0`-th face
is the image under `simplicialToSimplicialPL hE ≫ prismι₁ hE` of any generator of
`SymplecticGeometry.CircleMFSet.simplicial hE` with the same orbit map as `g`
(`SymplecticGeometry.CircleMFSet.prismFaceGenerator_zero`).

This is a step towards the prism homotopy of step 7 of the route to `CircleMFSet.homologyIso` in
`design/circle-implicit-atlases.md`. It adapts the prism argument of [Pardon2016, proof of
Lemma 8.7.10], and the prism operator of singular homology [Hatcher2002, §2.1, proof of
Theorem 2.10], whose cutting of `Δᵏ × [0,1]` into staircase simplices it follows.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prismShift`: the shift `θ` between a representative of an
  index of the prism and that of an index of `simplicialPL hE` below it.
* `SymplecticGeometry.CircleMFSet.prismCellMap`: an equivariant map over an index of
  `simplicialPL hE`, carried to an index of the prism over it.
* `SymplecticGeometry.CircleMFSet.prismSimplexGenerator`: the generators of the prism over the
  staircase simplices over a generator of `simplicialPL hE`.
* `SymplecticGeometry.CircleMFSet.prismFaceGenerator`: the generators of the prism over the
  faces between them.

## Main results

* `SymplecticGeometry.CircleMFSet.prismShift_smul`, `SymplecticGeometry.CircleMFSet.eq_prismShift`:
  the equation that characterizes the shift.
* `SymplecticGeometry.CircleMFSet.prismCellMap_map_apply`,
  `SymplecticGeometry.CircleMFSet.prismSimplexGenerator_val_map_apply`,
  `SymplecticGeometry.CircleMFSet.prismFaceGenerator_val_map_apply`: their maps at a point.
* `SymplecticGeometry.CircleMFSet.orbitMap_prismCellMap_apply`,
  `SymplecticGeometry.CircleMFSet.prismSimplexGenerator_val_orbitMap_apply`,
  `SymplecticGeometry.CircleMFSet.prismFaceGenerator_val_orbitMap_apply`: their orbit maps, in
  which the shift no longer appears.
* `SymplecticGeometry.CircleMFSet.eq_prismCellMap_of_orbitMap`: an equivariant map over an index
  of the prism with that orbit map is `prismCellMap`.
* `SymplecticGeometry.CircleMFSet.faceAt_prismFaceGenerator`: the face of a generator over a face
  between the staircase simplices over a generator of `simplicialPL hE`, opposite to a vertex, is
  the generator of the same kind over the face of that generator, at the index of
  `SymplecticGeometry.CircleMFSet.sigma_mk_plShiftFace_prismFace`.
* `SymplecticGeometry.CircleMFSet.prismFaceGenerator_last`,
  `SymplecticGeometry.CircleMFSet.prismFaceGenerator_zero`: the generators over the faces at the
  bottom and at the top of the prism are images of generators under its two ends.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, proof of Theorem 2.10
-/

public section

noncomputable section

open MulAction

namespace SymplecticGeometry.CircleMFSet

open PLCell

local instance : MulAction Circle unitInterval := .trivial _ _

local instance : ContinuousSMul Circle unitInterval := MulAction.continuousSMul_trivial

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  (hE : HasPrincipalOrbitBundle Circle E)
  {X : Type*} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

include hE in
omit [ContinuousSMul Circle E] in
/-- The `E` coordinate of the representative of `q` is `θ` times `i.2.out ∘ Prod.fst ∘ φ` for a
unique continuous `θ` to `Circle`: the two maps lie over the same map to `E/S¹`, by the image of
`hφ` under the first projection. The index `i` is typed as a pair, which is an index of
`simplicialPL hE` by definition. -/
private theorem existsUnique_prismShift (i : Σ n : ULift.{0} ℕ, Quotient (plShiftSetoid E n.down))
    {m : ℕ} (q : Quotient (plShiftSetoid (E × unitInterval) m))
    (φ : C(simplex.{0} m, simplex.{0} i.1.down × unitInterval))
    (hφ : ∀ x, (Quotient.mk _ (q.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map i.2.out id (φ x))) :
    ∃! θ : C(simplex.{0} m, Circle), ∀ x, θ x • i.2.out (φ x).1 = (q.out x).1 := by
  obtain ⟨A, hA⟩ := hasPrincipalOrbitBundle_def.1 hE
  refine OrbitFiber.existsUnique_continuousMap_smul_eq A hA
    (i.2.out.continuous.comp (continuous_fst.comp φ.continuous))
    (continuous_fst.comp q.out.continuous) fun x => ?_
  have h := congrArg (MulActionHom.fst Circle E unitInterval).orbitRelQuotientMap (hφ x)
  rw [MulActionHom.orbitRelQuotientMap_mk, MulActionHom.orbitRelQuotientMap_mk] at h
  exact h.symm

section Shift

variable (i : (simplicialPL hE).base.ι) {m : ℕ}
  (q : Quotient (plShiftSetoid (E × unitInterval) m))
  (φ : C(simplex.{0} m, simplex.{0} i.1.down × unitInterval))
  (hφ : ∀ x, (Quotient.mk _ (q.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
    Quotient.mk _ (Prod.map i.2.out id (φ x)))

include hφ

/-- The **shift** between the representative of a class `q` of maps from the standard
`m`-simplex to `E × [0,1]` and the representative of an index `i` of `simplicialPL hE`, when the
former lies, up to the action of `Circle`, over `Prod.map i.2.out id ∘ φ`: the unique continuous
`θ` to `Circle` with `θ x • i.2.out (φ x).1 = (q.out x).1`. -/
def prismShift : C(simplex.{0} m, Circle) :=
  (existsUnique_prismShift hE i q φ hφ).exists.choose

/-- The shift `θ` carries the representative of `i`, along `φ`, to the `E` coordinate of the
representative of `q`. -/
theorem prismShift_smul (x : simplex.{0} m) :
    prismShift hE i q φ hφ x • i.2.out (φ x).1 = (q.out x).1 :=
  (existsUnique_prismShift hE i q φ hφ).exists.choose_spec x

/-- The shift is the only continuous map to `Circle` that carries the representative of `i`,
along `φ`, to the `E` coordinate of the representative of `q`. -/
theorem eq_prismShift {θ : C(simplex.{0} m, Circle)}
    (h : ∀ x, θ x • i.2.out (φ x).1 = (q.out x).1) : θ = prismShift hE i q φ hφ :=
  (existsUnique_prismShift hE i q φ hφ).unique h (prismShift_smul hE i q φ hφ)

variable {i} (σ : (simplicialPL hE).EquivariantCellMap X i)

/-- An equivariant map `σ` over an index `i` of `simplicialPL hE`, **carried to an index
`(m, q)` of the prism** whose representative lies, up to the action of `Circle`, over
`Prod.map i.2.out id ∘ φ`: the equivariant map over `(m, q)` whose `X` coordinate at a point `x`
of the standard `m`-simplex is `prismShift hE i q φ hφ x` times the `X` coordinate of `σ` at
`(φ x).1`. -/
def prismCellMap : (prism hE).EquivariantCellMap X ⟨⟨m⟩, q⟩ :=
  EquivariantCellMap.ofMap (Y := prism hE) (i := ⟨⟨m⟩, q⟩)
    ⟨fun x => prismShift hE i q φ hφ x •
        (σ.map (((φ x).1, (0 : AddCircle (1 : ℝ))) : ((simplicialPL hE).circleCell i).total)).1,
      (prismShift hE i q φ hφ).continuous.smul (continuous_fst.comp (σ.map.continuous.comp
        ((continuous_fst.comp φ.continuous).prodMk continuous_const)))⟩

/-- `prismCellMap` is the equivariant map whose `X` coordinate at `x` is
`prismShift hE i q φ hφ x` times the `X` coordinate of `σ` at `(φ x).1`. -/
theorem prismCellMap_def :
    prismCellMap hE q φ hφ σ = EquivariantCellMap.ofMap (Y := prism hE) (i := ⟨⟨m⟩, q⟩)
      ⟨fun x => prismShift hE i q φ hφ x •
          (σ.map (((φ x).1, (0 : AddCircle (1 : ℝ))) : ((simplicialPL hE).circleCell i).total)).1,
        (prismShift hE i q φ hφ).continuous.smul (continuous_fst.comp (σ.map.continuous.comp
          ((continuous_fst.comp φ.continuous).prodMk continuous_const)))⟩ :=
  (rfl)

/-- The map of `prismCellMap` at `(x, a)` is `a` times the pair of `prismShift hE i q φ hφ x`
times the `X` coordinate of `σ` at `(φ x).1`, and of the representative of `q` at `x`. -/
@[simp]
theorem prismCellMap_map_apply (p : ((prism hE).circleCell ⟨⟨m⟩, q⟩).total) :
    (prismCellMap hE q φ hφ σ).map p =
      (p.2.toCircle • prismShift hE i q φ hφ p.1 •
          (σ.map (((φ p.1).1, (0 : AddCircle (1 : ℝ))) :
            ((simplicialPL hE).circleCell i).total)).1,
        p.2.toCircle • q.out p.1) := by
  rw [prismCellMap_def, EquivariantCellMap.ofMap_map_apply, CircleCell.totalMap_apply,
    circleCell_map, ContinuousMap.coe_mk, prism_map]

/-- The **orbit map of `prismCellMap`** at `x` is the orbit of the pair of the `X` coordinate of
`σ` at `(φ x).1` and of `(i.2.out (φ x).1, (φ x).2)`: the shift `prismShift hE i q φ hφ x` moves
this pair along its orbit to the value of `prismCellMap` at `(x, 0)`, so it drops out. -/
@[simp]
theorem orbitMap_prismCellMap_apply (x : simplex.{0} m) :
    (prismCellMap hE q φ hφ σ).orbitMap x =
      Quotient.mk _ ((σ.map (((φ x).1, (0 : AddCircle (1 : ℝ))) :
          ((simplicialPL hE).circleCell i).total)).1, (i.2.out (φ x).1, (φ x).2)) := by
  have h2 : (q.out x).2 = (φ x).2 := by
    have h := congrArg (MulActionHom.snd Circle E unitInterval).orbitRelQuotientMap (hφ x)
    rw [MulActionHom.orbitRelQuotientMap_mk, MulActionHom.orbitRelQuotientMap_mk] at h
    obtain ⟨c, hc⟩ := orbitRel_apply.mp (Quotient.exact h)
    exact hc.symm
  have hq : q.out x = prismShift hE i q φ hφ x • (i.2.out (φ x).1, (φ x).2) :=
    Prod.ext (prismShift_smul hE i q φ hφ x).symm h2
  rw [EquivariantCellMap.orbitMap_apply, prismCellMap_map_apply, AddCircle.toCircle_zero,
    one_smul, one_smul, hq, ← Prod.smul_mk]
  exact orbitRel.Quotient.quotient_smul_eq

/-- An equivariant map over `(m, q)` of the prism whose orbit map at each `x` is the orbit of the
pair of the `X` coordinate of `σ` at `(φ x).1` and of `(i.2.out (φ x).1, (φ x).2)` is
`prismCellMap hE q φ hφ σ`. -/
theorem eq_prismCellMap_of_orbitMap {τ : (prism hE).EquivariantCellMap X ⟨⟨m⟩, q⟩}
    (h : ∀ x, τ.orbitMap x =
      Quotient.mk _ ((σ.map (((φ x).1, (0 : AddCircle (1 : ℝ))) :
          ((simplicialPL hE).circleCell i).total)).1, (i.2.out (φ x).1, (φ x).2))) :
    τ = prismCellMap hE q φ hφ σ :=
  EquivariantCellMap.orbitMap_injective <| ContinuousMap.ext fun x =>
    (h x).trans (orbitMap_prismCellMap_apply hE q φ hφ σ x).symm

end Shift

section Generator

variable {k : ℕ} (g : ((simplicialPL hE).equivariantFamily X).Generator k)

/-- The **generator of the prism over the `j`-th staircase simplex** over a generator `g` of
degree `k` of the equivariant chains of `simplicialPL hE`: the generator of degree `k + 1` of the
equivariant chains of the prism at the index `prismSimplex hE g.idx j`, whose equivariant map is
that of `g` carried along `PLCell.staircaseSimplex` by `CircleMFSet.prismCellMap`. -/
@[expose, implicit_reducible]
def prismSimplexGenerator (j : Fin (g.idx.1.down + 1)) :
    ((prism hE).equivariantFamily X).Generator (k + 1) where
  idx := ⟨⟨g.idx.1.down + 1⟩, prismSimplex hE g.idx j⟩
  dim_top := simplex_dim_top.trans (congrArg (· + 1) (simplex_dim_top.symm.trans g.dim_top))
  val := prismCellMap hE (prismSimplex hE g.idx j) (staircaseSimplex g.idx.1.down j)
    (mk_prismSimplex_out_apply hE g.idx j) g.val

/-- The index of the generator of the prism over the `j`-th staircase simplex is
`prismSimplex hE g.idx j`. -/
@[simp]
theorem prismSimplexGenerator_idx (j : Fin (g.idx.1.down + 1)) :
    (prismSimplexGenerator hE g j).idx = ⟨⟨g.idx.1.down + 1⟩, prismSimplex hE g.idx j⟩ :=
  (rfl)

/-- The equivariant map of the generator of the prism over the `j`-th staircase simplex is that
of `g` carried along `PLCell.staircaseSimplex`. -/
@[simp]
theorem prismSimplexGenerator_val (j : Fin (g.idx.1.down + 1)) :
    (prismSimplexGenerator hE g j).val = prismCellMap hE (prismSimplex hE g.idx j)
      (staircaseSimplex g.idx.1.down j) (mk_prismSimplex_out_apply hE g.idx j) g.val :=
  (rfl)

/-- The map of the generator of the prism over the `j`-th staircase simplex at `(x, a)`: `a`
times the pair of `θ x` times the `X` coordinate of `g` at the projection of
`staircaseSimplex k j x` to the standard `k`-simplex, and of the representative of
`prismSimplex hE g.idx j` at `x`, where `θ` is the shift `CircleMFSet.prismShift`. It is a
`simp` lemma that fires before `prismSimplexGenerator_val` rewrites the element. -/
@[simp↓]
theorem prismSimplexGenerator_val_map_apply (j : Fin (g.idx.1.down + 1))
    (p : ((prism hE).circleCell ⟨⟨g.idx.1.down + 1⟩, prismSimplex hE g.idx j⟩).total) :
    EquivariantCellMap.map (X := X) (prismSimplexGenerator hE g j).val p =
      (p.2.toCircle • prismShift hE g.idx (prismSimplex hE g.idx j)
          (staircaseSimplex g.idx.1.down j) (mk_prismSimplex_out_apply hE g.idx j) p.1 •
          (EquivariantCellMap.map (X := X) g.val
            (((staircaseSimplex g.idx.1.down j p.1).1, (0 : AddCircle (1 : ℝ))) :
              ((simplicialPL hE).circleCell g.idx).total)).1,
        p.2.toCircle • (prismSimplex hE g.idx j).out p.1) := by
  rw [prismSimplexGenerator_val, prismCellMap_map_apply]

/-- The orbit map of the generator of the prism over the `j`-th staircase simplex at `x`: the
orbit of the pair of the `X` coordinate of `g` at the projection `y` of `staircaseSimplex k j x`
to the standard `k`-simplex, and of `(g.idx.2.out y, (staircaseSimplex k j x).2)`. It is a `simp`
lemma that fires before `prismSimplexGenerator_val` rewrites the element. -/
@[simp↓]
theorem prismSimplexGenerator_val_orbitMap_apply (j : Fin (g.idx.1.down + 1))
    (x : simplex.{0} (g.idx.1.down + 1)) :
    EquivariantCellMap.orbitMap (X := X) (prismSimplexGenerator hE g j).val x =
      Quotient.mk _ ((EquivariantCellMap.map (X := X) g.val
          (((staircaseSimplex g.idx.1.down j x).1, (0 : AddCircle (1 : ℝ))) :
            ((simplicialPL hE).circleCell g.idx).total)).1,
        (g.idx.2.out (staircaseSimplex g.idx.1.down j x).1,
          (staircaseSimplex g.idx.1.down j x).2)) := by
  rw [prismSimplexGenerator_val, orbitMap_prismCellMap_apply]

/-- The **generator of the prism over the `a`-th face between the staircase simplices** over a
generator `g` of degree `k` of the equivariant chains of `simplicialPL hE`: the generator of
degree `k` of the equivariant chains of the prism at the index `prismFace hE g.idx a`, whose
equivariant map is that of `g` carried along `PLCell.staircaseFace` by
`CircleMFSet.prismCellMap`. -/
@[expose, implicit_reducible]
def prismFaceGenerator (a : Fin (g.idx.1.down + 2)) :
    ((prism hE).equivariantFamily X).Generator k where
  idx := ⟨g.idx.1, prismFace hE g.idx a⟩
  dim_top := g.dim_top
  val := prismCellMap hE (prismFace hE g.idx a) (staircaseFace g.idx.1.down a)
    (mk_prismFace_out_apply hE g.idx a) g.val

/-- The index of the generator of the prism over the `a`-th face between the staircase simplices
is `prismFace hE g.idx a`. -/
@[simp]
theorem prismFaceGenerator_idx (a : Fin (g.idx.1.down + 2)) :
    (prismFaceGenerator hE g a).idx = ⟨g.idx.1, prismFace hE g.idx a⟩ :=
  (rfl)

/-- The equivariant map of the generator of the prism over the `a`-th face between the staircase
simplices is that of `g` carried along `PLCell.staircaseFace`. -/
@[simp]
theorem prismFaceGenerator_val (a : Fin (g.idx.1.down + 2)) :
    (prismFaceGenerator hE g a).val = prismCellMap hE (prismFace hE g.idx a)
      (staircaseFace g.idx.1.down a) (mk_prismFace_out_apply hE g.idx a) g.val :=
  (rfl)

/-- The map of the generator of the prism over the `a`-th face between the staircase simplices
at `(x, a')`: `a'` times the pair of `θ x` times the `X` coordinate of `g` at the projection of
`staircaseFace k a x` to the standard `k`-simplex, and of the representative of
`prismFace hE g.idx a` at `x`, where `θ` is the shift `CircleMFSet.prismShift`. It is a
`simp` lemma that fires before `prismFaceGenerator_val` rewrites the element. -/
@[simp↓]
theorem prismFaceGenerator_val_map_apply (a : Fin (g.idx.1.down + 2))
    (p : ((prism hE).circleCell ⟨g.idx.1, prismFace hE g.idx a⟩).total) :
    EquivariantCellMap.map (X := X) (prismFaceGenerator hE g a).val p =
      (p.2.toCircle • prismShift hE g.idx (prismFace hE g.idx a)
          (staircaseFace g.idx.1.down a) (mk_prismFace_out_apply hE g.idx a) p.1 •
          (EquivariantCellMap.map (X := X) g.val
            (((staircaseFace g.idx.1.down a p.1).1, (0 : AddCircle (1 : ℝ))) :
              ((simplicialPL hE).circleCell g.idx).total)).1,
        p.2.toCircle • (prismFace hE g.idx a).out p.1) := by
  rw [prismFaceGenerator_val, prismCellMap_map_apply]

/-- The orbit map of the generator of the prism over the `a`-th face between the staircase
simplices at `x`: the orbit of the pair of the `X` coordinate of `g` at the projection `y` of
`staircaseFace k a x` to the standard `k`-simplex, and of
`(g.idx.2.out y, (staircaseFace k a x).2)`. It is a `simp` lemma that fires before
`prismFaceGenerator_val` rewrites the element. -/
@[simp↓]
theorem prismFaceGenerator_val_orbitMap_apply (a : Fin (g.idx.1.down + 2))
    (x : simplex.{0} g.idx.1.down) :
    EquivariantCellMap.orbitMap (X := X) (prismFaceGenerator hE g a).val x =
      Quotient.mk _ ((EquivariantCellMap.map (X := X) g.val
          (((staircaseFace g.idx.1.down a x).1, (0 : AddCircle (1 : ℝ))) :
            ((simplicialPL hE).circleCell g.idx).total)).1,
        (g.idx.2.out (staircaseFace g.idx.1.down a x).1,
          (staircaseFace g.idx.1.down a x).2)) := by
  rw [prismFaceGenerator_val, orbitMap_prismCellMap_apply]

/-- **The faces of the generators over the faces between the staircase simplices.** For a
generator `g` of degree `k + 1` of the equivariant chains of `simplicialPL hE`, the face of
`prismFaceGenerator hE g a` at the face `t` of the standard simplex opposite to the vertex `j` is
the generator over the face of `g` at `t` (`MFSet.Family.Generator.faceAt`) at an index `b` with
the value of `Fin.predAbove j a`. On indices this is
`CircleMFSet.sigma_mk_plShiftFace_prismFace`; the face `t` and the index `b` are given with
their values, so that the statement applies to a generator whose index has its dimension only up
to an equality. -/
theorem faceAt_prismFaceGenerator {k : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator (k + 1)) (a : Fin (g.idx.1.down + 2))
    {t : (simplex.{0} g.idx.1.down).Idx} {j : Fin (g.idx.1.down + 1)}
    (ht : t.val = Finset.univ.erase ⟨j⟩) (htk : (simplex.{0} g.idx.1.down).dim t = k)
    (b : Fin (t.val.card - 1 + 2)) (hb : (b : ℕ) = j.predAbove a) :
    (prismFaceGenerator hE g a).faceAt t htk = prismFaceGenerator hE (g.faceAt t htk) b := by
  obtain ⟨⟨⟨m⟩, q⟩, hdim, σ⟩ := g
  obtain rfl : m = k + 1 := simplex_dim_top.symm.trans hdim
  obtain rfl : t = simplexFacet j := Subtype.ext (ht.trans (coe_simplexFacet j).symm)
  obtain rfl : b = Fin.cast (congrArg (· + 2) (card_simplexFacet_sub_one j).symm)
      (j.predAbove a) := Fin.ext (by rw [hb, Fin.val_cast])
  refine EquivariantFamily.generator_ext_orbitMap (sigma_mk_plShiftFace_prismFace hE q a j)
    fun x => ?_
  rw [cast_eq, MFSet.Family.Generator.faceAt_val, equivariantFamily_res,
    EquivariantCellMap.orbitMap_faceAt, MFSet.cellMapFamily_res_apply,
    prismFaceGenerator_val_orbitMap_apply, prismFaceGenerator_val_orbitMap_apply,
    fst_staircaseFace_apply, fst_staircaseFace_apply]
  have hsnd {i : (simplicialPL hE).base.ι} (τ : (simplicialPL hE).EquivariantCellMap X i) (n) :
      i.2.out n = (τ.map ((n, (0 : AddCircle (1 : ℝ))) :
        ((simplicialPL hE).circleCell i).total)).2 := by
    rw [τ.snd_map, CircleCell.totalMap_apply, AddCircle.toCircle_zero, one_smul, circleCell_map,
      simplicialPL_map]
  obtain ⟨y, rfl⟩ : ∃ y : simplex.{0} k,
      CategoryTheory.eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j).symm) y = x :=
    ⟨CategoryTheory.eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j)) x,
      CategoryTheory.eqToHom_symm_eqToHom_apply
        (congrArg simplex.{0} (card_simplexFacet_sub_one _)) x⟩
  have hσ := DFunLike.congr_fun (EquivariantCellMap.orbitMap_faceAt σ (simplexFacet j))
    (CategoryTheory.eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j).symm) y)
  rw [EquivariantCellMap.orbitMap_apply, MFSet.cellMapFamily_res_apply,
    EquivariantCellMap.orbitMap_apply] at hσ
  obtain ⟨c, hc⟩ := Quotient.exact hσ
  have hs := congrArg Prod.snd (singularFace_staircaseFace_simplexFacet a j y)
  rw [MFSet.singularFace_apply, Prod.map_snd] at hs
  symm
  refine Quotient.sound ⟨c, ?_⟩
  dsimp only at hc ⊢
  rw [Prod.smul_mk, Prod.smul_mk, trivial_smul_def]
  -- The faces of the standard simplex in the prism and in `simplicialPL hE` are identified by the
  -- same `PLCell.simplexFaceIso`, and the face of `g` has the element `σ.faceAt`, by definition:
  -- `hc` and `hs` close the goals up to these identities.
  refine Prod.ext (congrArg Prod.fst hc :) (Prod.ext ?_ ?_)
  · exact ((congrArg (c • ·) (hsnd σ _)).trans (congrArg Prod.snd hc)).trans (hsnd _ _).symm
  · exact (hs.trans (snd_staircaseFace_eqToHom_apply (card_simplexFacet_sub_one j).symm _ _
      (Fin.val_cast _ _) y).symm :)

end Generator

/-! ### The generators at the two ends of the prism -/

section Ends

open CategoryTheory

variable {k : ℕ} (g : ((simplicialPL hE).equivariantFamily X).Generator k)

/-- **The generator at the bottom of the prism.** The generator of the prism over the last face
between the staircase simplices over `g` is the image of `g` under the end
`CircleMFSet.prismι₀ hE`; their indices agree by `CircleMFSet.sigma_mk_prismFace_last`. -/
theorem prismFaceGenerator_last :
    prismFaceGenerator hE g (Fin.last _) = EquivariantFamily.pushforward (prismι₀ hE) g := by
  refine EquivariantFamily.generator_ext_orbitMap (sigma_mk_prismFace_last hE g.idx) fun x => ?_
  -- The cast of `x` along the equality of indices is `x`, since both indices have the same
  -- cell by definition; `rw` cannot use `inv_prismι₀_base_iso_apply` on the goal, since the
  -- type of the point depends on the morphism.
  have hx : inv ((Hom.base (prismι₀ hE)).iso g.idx)
      (cast (congrArg (fun i => ((prism hE).base.cell i : Type))
        (sigma_mk_prismFace_last hE g.idx)) x) = x :=
    (inv_prismι₀_base_iso_apply hE g.idx _).trans (cast_eq _ x)
  rw [prismFaceGenerator_val_orbitMap_apply, staircaseFace_last, EquivariantFamily.pushforward_val,
    EquivariantCellMap.orbitMap_pushforward_apply, hx, Prod.map_apply, prismι₀_spaceMap_apply,
    EquivariantCellMap.snd_map_mk_zero, simplicialPL_map, id_eq]

/-- **The generator at the top of the prism.** Let `x` be an equivariant map of
`CircleMFSet.simplicial hE` over the singular simplex `π ∘ h` of `E ⧸ Circle`, where `h` is the
chosen representative of the index of `g` and `π` the orbit projection, with the same orbit map as
`g`. The generator of the prism over the `0`-th face between the staircase simplices over `g` is
the image of the generator of `x` under `CircleMFSet.simplicialToSimplicialPL hE` followed by the
end `CircleMFSet.prismι₁ hE`; their indices agree by `CircleMFSet.sigma_mk_prismFace_zero`. -/
theorem prismFaceGenerator_zero
    (x : (simplicial hE).EquivariantCellMap X
      ⟨g.idx.1, (orbitRel.Quotient.mkContinuousMap Circle E).comp g.idx.2.out⟩)
    (hx : EquivariantCellMap.orbitMap (Y := simplicial hE) x =
      EquivariantCellMap.orbitMap (Y := simplicialPL hE) g.val) :
    prismFaceGenerator hE g 0 =
      EquivariantFamily.pushforward (simplicialToSimplicialPL hE ≫ prismι₁ hE)
        (⟨⟨g.idx.1, (orbitRel.Quotient.mkContinuousMap Circle E).comp g.idx.2.out⟩, g.dim_top, x⟩ :
          ((simplicial hE).equivariantFamily X).Generator k) := by
  -- The image of the generator of `x` under `simplicialToSimplicialPL hE`.
  set g₁ := EquivariantFamily.pushforward (simplicialToSimplicialPL hE)
    (⟨⟨g.idx.1, (orbitRel.Quotient.mkContinuousMap Circle E).comp g.idx.2.out⟩, g.dim_top, x⟩ :
      ((simplicial hE).equivariantFamily X).Generator k)
  -- The values of `g₁` and of `g` at a point `(z, 0)` lie in one orbit, since their orbit maps
  -- agree.
  have horb (z : (simplicialPL hE).base.cell g₁.idx) : ∃ d : Circle,
      d • EquivariantCellMap.map (X := X) g.val ((z, (0 : AddCircle (1 : ℝ))) :
        ((simplicialPL hE).circleCell g.idx).total) =
      EquivariantCellMap.map (X := X) g₁.val
        ((z, (0 : AddCircle (1 : ℝ))) : ((simplicialPL hE).circleCell g₁.idx).total) := by
    have h : (Quotient.mk _ (EquivariantCellMap.map (X := X) g₁.val ((z, (0 : AddCircle (1 : ℝ))) :
          ((simplicialPL hE).circleCell g₁.idx).total)) : orbitRel.Quotient Circle (X × E)) =
        Quotient.mk _ (EquivariantCellMap.map (X := X) g.val ((z, (0 : AddCircle (1 : ℝ))) :
          ((simplicialPL hE).circleCell g.idx).total)) := by
      exact (EquivariantCellMap.orbitMap_apply (Y := simplicialPL hE) g₁.val z).symm.trans
        ((DFunLike.congr_fun
          ((orbitMap_pushforward_simplicialToSimplicialPL hE _ x).trans hx) z).trans
          (EquivariantCellMap.orbitMap_apply (Y := simplicialPL hE) g.val z))
    exact MulAction.mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
  rw [← EquivariantFamily.pushforward_pushforward]
  refine EquivariantFamily.generator_ext_orbitMap (sigma_mk_prismFace_zero hE g.idx) fun y => ?_
  -- The cast of `y` along the equality of indices is `y`, since both indices have the same
  -- cell by definition; `rw` cannot use `inv_prismι₁_base_iso_apply` on the goal, since the
  -- type of the point depends on the morphism.
  have hy : inv ((Hom.base (prismι₁ hE)).iso g₁.idx)
      (cast (congrArg (fun i => ((prism hE).base.cell i : Type))
        (sigma_mk_prismFace_zero hE g.idx)) y) = y :=
    (inv_prismι₁_base_iso_apply hE g₁.idx _).trans (cast_eq _ y)
  obtain ⟨d, hd⟩ := horb y
  rw [prismFaceGenerator_val_orbitMap_apply, staircaseFace_zero, EquivariantFamily.pushforward_val,
    EquivariantCellMap.orbitMap_pushforward_apply, hy, ← hd, Prod.map_apply, Prod.smul_fst,
    Prod.smul_snd, prismι₁_spaceMap_apply, EquivariantCellMap.snd_map_mk_zero, simplicialPL_map]
  exact orbitRel.Quotient.quotient_smul_eq.symm

end Ends

end SymplecticGeometry.CircleMFSet

end
