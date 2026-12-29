/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prism
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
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
`SymplecticGeometry.CircleMFSet.EquivariantFamily.generator_ext`.

At the two ends of the prism this is done here. An equivariant map of the prism is
`prismCellMap` as soon as, at circle parameter `0`, it is a translate by some element of `Circle`
of the `X` coordinate of `σ` and of the representative of `i`: since the action of `Circle` on `E`
is free, that element is then `θ x` (`SymplecticGeometry.CircleMFSet.eq_prismCellMap`). The image
of an equivariant map under a morphism of circle MF-sets is of that form
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pushforward_map_mk`). So the generator over
the last face is the image of `g` under the end `prismι₀ hE`
(`SymplecticGeometry.CircleMFSet.prismFaceGenerator_last`), and the generator over the `0`-th face
is the image under `simplicialToSimplicialPL hE ≫ prismι₁ hE` of a generator of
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
* `SymplecticGeometry.CircleMFSet.eq_prismCellMap`: an equivariant map of the prism is
  `prismCellMap` when the two agree at circle parameter `0` up to the action of `Circle`.
* `SymplecticGeometry.CircleMFSet.prismFaceGenerator_last`,
  `SymplecticGeometry.CircleMFSet.prismFaceGenerator_zero`: the generators over the faces at the
  bottom and at the top of the prism are images of generators under its ends.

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

/-- **An equivariant map of the prism is `prismCellMap` when it is at circle parameter `0`.** An
equivariant map `τ` over `(m, q)` of the prism is `prismCellMap hE q φ hφ σ` when, at each point
`(x, 0)` of its total cell, its first two coordinates are `c` times those of `(σ x', g x')` for
some `c` in `Circle`, where `x'` is the projection of `φ x` to the standard `k`-simplex, `σ x'`
the `X` coordinate of `σ` at `x'`, and `g` the chosen representative of `i`: since the action of
`Circle` on `E` is free, `c` is then the shift `prismShift hE i q φ hφ x`. -/
theorem eq_prismCellMap {τ : (prism hE).EquivariantCellMap X ⟨⟨m⟩, q⟩}
    (hτ : ∀ x, ∃ c : Circle,
      (τ.map ((x, (0 : AddCircle (1 : ℝ))) : ((prism hE).circleCell ⟨⟨m⟩, q⟩).total)).1 =
          c • (σ.map (((φ x).1, (0 : AddCircle (1 : ℝ))) :
            ((simplicialPL hE).circleCell i).total)).1 ∧
        (τ.map ((x, (0 : AddCircle (1 : ℝ))) : ((prism hE).circleCell ⟨⟨m⟩, q⟩).total)).2.1 =
          c • i.2.out (φ x).1) :
    τ = prismCellMap hE q φ hφ σ := by
  have := hE.isCancelSMul
  -- The two maps agree at `(x, 0)`, hence everywhere, by equivariance.
  have h0 (x : simplex.{0} m) :
      τ.map ((x, (0 : AddCircle (1 : ℝ))) : ((prism hE).circleCell ⟨⟨m⟩, q⟩).total) =
        (prismCellMap hE q φ hφ σ).map
          ((x, (0 : AddCircle (1 : ℝ))) : ((prism hE).circleCell ⟨⟨m⟩, q⟩).total) := by
    obtain ⟨c, h1, h2⟩ := hτ x
    have hs : (τ.map ((x, (0 : AddCircle (1 : ℝ))) :
        ((prism hE).circleCell ⟨⟨m⟩, q⟩).total)).2 = q.out x := by
      rw [τ.snd_map, CircleCell.totalMap_apply, circleCell_map, prism_map,
        AddCircle.toCircle_zero, one_smul]
    have hc : c = prismShift hE i q φ hφ x :=
      IsCancelSMul.right_cancel _ _ (i.2.out (φ x).1)
        ((h2.symm.trans (congrArg Prod.fst hs)).trans (prismShift_smul hE i q φ hφ x).symm)
    rw [prismCellMap_map_apply, AddCircle.toCircle_zero, one_smul, one_smul, ← hc, ← h1, ← hs]
    exact Prod.mk.eta.symm
  refine EquivariantCellMap.ext fun ⟨x, u⟩ => ?_
  have hτu := τ.map_add x 0 u
  have hσu := (prismCellMap hE q φ hφ σ).map_add x 0 u
  rw [zero_add] at hτu hσu
  rw [hτu, hσu, h0]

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

end Generator

/-! ### The generators at the two ends of the prism -/

section Ends

open CategoryTheory

variable {k : ℕ} (g : ((simplicialPL hE).equivariantFamily X).Generator k)

/-- **A generator of the prism is the generator over a face between the staircase simplices when
it agrees with it at circle parameter `0`.** Let `τ` be an equivariant map of the prism over an
index `j` equal to `prismFace hE g.idx a`. The generator with index `j` and map `τ` is the
generator over the `a`-th face between the staircase simplices over `g` when, at each point
`(x, 0)` (read in the total cell of `j` through the cast along that equality), the first two
coordinates of the value of `τ` are `c` times those of `(σ x', h x')` for some `c` in `Circle`,
where `x'` is the projection of `staircaseFace k a x` to the standard `k`-simplex, `σ x'` the `X`
coordinate of `g` at `x'`, and `h` the chosen representative of the index of `g`
(`CircleMFSet.eq_prismCellMap`). -/
theorem prismFaceGenerator_eq_mk {a : Fin (g.idx.1.down + 2)} {j : (prism hE).base.ι}
    {hd : ((prism hE).base.cell j).dim ⊤ = k} {τ : (prism hE).EquivariantCellMap X j}
    (hidx : (⟨g.idx.1, prismFace hE g.idx a⟩ : (prism hE).base.ι) = j)
    (hτ : ∀ x, ∃ c : Circle,
      (τ.map
          (cast (congrArg (fun j => (((prism hE).circleCell j).total : Type)) hidx)
            ((x, (0 : AddCircle (1 : ℝ))) :
              ((prism hE).circleCell ⟨g.idx.1, prismFace hE g.idx a⟩).total))).1 =
          c • (EquivariantCellMap.map (X := X) g.val
            (((staircaseFace g.idx.1.down a x).1, (0 : AddCircle (1 : ℝ))) :
              ((simplicialPL hE).circleCell g.idx).total)).1 ∧
        (τ.map
          (cast (congrArg (fun j => (((prism hE).circleCell j).total : Type)) hidx)
            ((x, (0 : AddCircle (1 : ℝ))) :
              ((prism hE).circleCell ⟨g.idx.1, prismFace hE g.idx a⟩).total))).2.1 =
          c • g.idx.2.out (staircaseFace g.idx.1.down a x).1) :
    prismFaceGenerator hE g a = ⟨j, hd, τ⟩ := by
  subst hidx
  refine EquivariantFamily.generator_ext rfl fun p => ?_
  rw [prismFaceGenerator_val, ← eq_prismCellMap hE _ _ _ g.val (τ := τ) hτ]
  rfl

/-- **The generator at the bottom of the prism.** The generator of the prism over the last face
between the staircase simplices over `g` is the image of `g` under the end
`CircleMFSet.prismι₀ hE`; their indices agree by `CircleMFSet.sigma_mk_prismFace_last`. -/
theorem prismFaceGenerator_last :
    prismFaceGenerator hE g (Fin.last _) = EquivariantFamily.pushforward (prismι₀ hE) g := by
  -- The value of the image of `g` at `(y, 0)`, for `y` in the base cell of its index.
  have key (y : (prism hE).base.cell ((Hom.base (prismι₀ hE)).map g.idx)) : ∃ c : Circle,
      (EquivariantCellMap.map (X := X) (EquivariantFamily.pushforward (prismι₀ hE) g).val
          ((y, (0 : AddCircle (1 : ℝ))) :
            ((prism hE).circleCell ((Hom.base (prismι₀ hE)).map g.idx)).total)).1 =
          c • (EquivariantCellMap.map (X := X) g.val ((y, (0 : AddCircle (1 : ℝ))) :
            ((simplicialPL hE).circleCell g.idx).total)).1 ∧
        (EquivariantCellMap.map (X := X) (EquivariantFamily.pushforward (prismι₀ hE) g).val
          ((y, (0 : AddCircle (1 : ℝ))) :
            ((prism hE).circleCell ((Hom.base (prismι₀ hE)).map g.idx)).total)).2.1 =
          c • g.idx.2.out y := by
    -- The isomorphism of base cells of `prismι₀ hE` is the identity (`prismι₀_base_iso`), by
    -- definition; `rw` cannot use that lemma, since the type of `y` depends on the morphism.
    have hy : inv ((Hom.base (prismι₀ hE)).iso g.idx) y = y := PLCell.inv_id_apply _ y
    rw [EquivariantFamily.pushforward_val, EquivariantCellMap.pushforward_map_mk, hy]
    refine ⟨_, rfl, ?_⟩
    rw [Prod.map_snd, prismι₀_spaceMap_apply, Prod.smul_snd, EquivariantCellMap.snd_map,
      CircleCell.totalMap_apply, circleCell_map, simplicialPL_map, AddCircle.toCircle_zero,
      one_smul]
  refine prismFaceGenerator_eq_mk hE g (sigma_mk_prismFace_last hE g.idx) fun x => ?_
  rw [staircaseFace_last]
  -- The cast of `(x, 0)` along the equality of indices is `(x, 0)`, by definition.
  exact key x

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
  -- The generator of `x`.
  set g₀ : ((simplicial hE).equivariantFamily X).Generator k :=
    ⟨⟨g.idx.1, (orbitRel.Quotient.mkContinuousMap Circle E).comp g.idx.2.out⟩, g.dim_top, x⟩
  -- The value of the image of the generator of `x` at `(y, 0)`, for `y` in the base cell of its
  -- index.
  have key (y : (prism hE).base.cell ((Hom.base (prismι₁ hE)).map
      (EquivariantFamily.pushforward (simplicialToSimplicialPL hE) g₀).idx)) : ∃ c : Circle,
      (EquivariantCellMap.map (X := X)
          (EquivariantFamily.pushforward (prismι₁ hE)
            (EquivariantFamily.pushforward (simplicialToSimplicialPL hE) g₀)).val
          ((y, (0 : AddCircle (1 : ℝ))) :
            ((prism hE).circleCell ((Hom.base (prismι₁ hE)).map
              (EquivariantFamily.pushforward (simplicialToSimplicialPL hE) g₀).idx)).total)).1 =
          c • (EquivariantCellMap.map (X := X) g.val ((y, (0 : AddCircle (1 : ℝ))) :
            ((simplicialPL hE).circleCell g.idx).total)).1 ∧
        (EquivariantCellMap.map (X := X)
          (EquivariantFamily.pushforward (prismι₁ hE)
            (EquivariantFamily.pushforward (simplicialToSimplicialPL hE) g₀)).val
          ((y, (0 : AddCircle (1 : ℝ))) :
            ((prism hE).circleCell ((Hom.base (prismι₁ hE)).map
              (EquivariantFamily.pushforward (simplicialToSimplicialPL hE) g₀).idx)).total)).2.1 =
          c • g.idx.2.out y := by
    -- The isomorphisms of base cells of `prismι₁ hE` and `simplicialToSimplicialPL hE` are
    -- identities, by definition; `rw` cannot use the lemmas that say so, since the type of `y`
    -- depends on the morphisms.
    have hy₁ : inv ((Hom.base (prismι₁ hE)).iso
        (EquivariantFamily.pushforward (simplicialToSimplicialPL hE) g₀).idx) y = y :=
      PLCell.inv_id_apply _ y
    have hy₀ : inv ((Hom.base (simplicialToSimplicialPL hE)).iso g₀.idx) y = y :=
      PLCell.inv_id_apply _ y
    -- The values of `x` and of `g` at `(y, 0)` lie in one orbit, since their orbit maps agree.
    obtain ⟨d, hd⟩ : ∃ d : Circle,
        d • EquivariantCellMap.map (X := X) g.val ((y, (0 : AddCircle (1 : ℝ))) :
          ((simplicialPL hE).circleCell g.idx).total) =
        EquivariantCellMap.map (X := X) g₀.val
          ((y, (0 : AddCircle (1 : ℝ))) : ((simplicial hE).circleCell g₀.idx).total) := by
      have h : (Quotient.mk _ (x.map ((y, (0 : AddCircle (1 : ℝ))) :
            ((simplicial hE).circleCell g₀.idx).total)) : orbitRel.Quotient Circle (X × E)) =
          Quotient.mk _ (EquivariantCellMap.map (X := X) g.val ((y, (0 : AddCircle (1 : ℝ))) :
            ((simplicialPL hE).circleCell g.idx).total)) :=
        (EquivariantCellMap.orbitMap_apply (Y := simplicial hE) x y).symm.trans
          ((congrFun (congrArg DFunLike.coe hx) y).trans
            (EquivariantCellMap.orbitMap_apply (Y := simplicialPL hE) g.val y))
      exact MulAction.mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
    have hg : (EquivariantCellMap.map (X := X) g.val ((y, (0 : AddCircle (1 : ℝ))) :
        ((simplicialPL hE).circleCell g.idx).total)).2 = g.idx.2.out y := by
      rw [EquivariantCellMap.snd_map, CircleCell.totalMap_apply, circleCell_map,
        simplicialPL_map, AddCircle.toCircle_zero, one_smul]
    have hz : inv ((Hom.base (simplicialToSimplicialPL hE)).iso g₀.idx)
        (inv ((Hom.base (prismι₁ hE)).iso
          (EquivariantFamily.pushforward (simplicialToSimplicialPL hE) g₀).idx) y) = y := by
      rw [hy₁]
      exact hy₀
    rw [EquivariantFamily.pushforward_val, EquivariantCellMap.pushforward_map_mk,
      EquivariantFamily.pushforward_val, EquivariantCellMap.pushforward_map_mk, hz,
      ← hd]
    simp only [Prod.map_fst, Prod.map_snd, Prod.smul_fst, Prod.smul_snd, id_eq,
      prismι₁_spaceMap_apply, simplicialToSimplicialPL_spaceMap, hg, smul_smul]
    -- The map of spaces of `simplicialToSimplicialPL hE` is the identity of `E`, which `simp`
    -- cannot unfold, since its source is written `(simplicial hE).space`.
    exact ⟨_, rfl, smul_smul _ _ _⟩
  rw [← EquivariantFamily.pushforward_pushforward]
  refine prismFaceGenerator_eq_mk hE g (sigma_mk_prismFace_zero hE g.idx) fun y => ?_
  rw [staircaseFace_zero]
  -- The cast of `(y, 0)` along the equality of indices is `(y, 0)`, by definition.
  exact key y

end Ends

end SymplecticGeometry.CircleMFSet

end
