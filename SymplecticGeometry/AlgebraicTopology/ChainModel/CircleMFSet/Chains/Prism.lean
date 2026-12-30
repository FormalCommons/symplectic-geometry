/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prism
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Orbit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Desc
import SymplecticGeometry.Algebra.BigOperators.Prism
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom
import SymplecticGeometry.Topology.FiberBundle.Principal.Lift
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.Algebra.Homology.Homotopy

/-!
# The prism over a generator of the equivariant chains of `simplicialPL`, and the prism operator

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

The prism operator `SymplecticGeometry.CircleMFSet.chainsPrism`, from degree `n` of the
equivariant chains of `simplicialPL hE` to degree `n + 1` of those of the prism, sends the
standard generator in the summand of `g` to the alternating sum, with the signs `(-1) ^ j`, of the
standard generators in the summands of the generators `prismSimplexGenerator hE g j`
(`SymplecticGeometry.CircleMFSet.chainsPrism_chainsLof_tmul`). The orientation module of the
greatest stratum of a standard simplex is free of rank one on its standard generator
(`SymplecticGeometry.PLCell.stdSimplexOrientationEquiv`), so the operator is defined over `ℤ`
through that basis (`SymplecticGeometry.CircleMFSet.intChainsPrism`, an instance of
`SymplecticGeometry.MFSet.Family.intChainsDesc`) and base-changed to `R`, as
`SymplecticGeometry.MFSet.Family.chainsHom` does for maps of degree `0`; a statement about it
reduces to generators by `SymplecticGeometry.CircleMFSet.simplicialPL_chains_hom_ext`.

On the element `x`, `r` times the standard generator in the summand of a generator `g`, the
operator satisfies `d (P x) + P (d x) = P₀ - Pₗ`, the difference of `r` times the standard
generators in the summands of the generators over the faces `0` and `last` between the staircase
simplices (`SymplecticGeometry.CircleMFSet.chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul`;
in degree `0`, `SymplecticGeometry.CircleMFSet.chains_d_chainsPrism_chainsLof_tmul_of_degree_zero`).
The differential of the chains of `simplicialPL` on a generator is the alternating sum of its faces
(`SymplecticGeometry.CircleMFSet.simplicialPL_chains_d_chainsLof_tmul_stdSimplexOrientation`), the
faces of the generators over the staircase simplices are the generators above, and the signs cancel
as in the prism operator of singular homology (`Fin.sum_neg_one_pow_smul_sum_prism`).

The two terms `P₀` and `Pₗ` of the right-hand side of this formula are the values on `x` of the
maps of chains of the two ends. The map of chains of `prismι₀ hE` sends `x` to `Pₗ`
(`SymplecticGeometry.CircleMFSet.chainsPushforward_prismι₀_f_chainsLof_tmul`). With `ρ` the chain
map `SymplecticGeometry.CircleMFSet.simplicialPLToSingular` followed by the inverse of
`SymplecticGeometry.CircleMFSet.simplicialChainsIso`, `ρ` followed by the map of chains of
`simplicialToSimplicialPL hE ≫ prismι₁ hE` sends `x` to `P₀`
(`CircleMFSet.simplicialPLToSingular_comp_chainsPushforward_prismι₁_f_chainsLof_tmul`):
`ρ` sends `x` to `r` times the standard generator of the summand of the generator of an
equivariant map of `simplicial hE` with the orbit map of `g`
(`CircleMFSet.simplicialPLToSingular_comp_simplicialChainsIso_inv_f_chainsLof_tmul`).
So the prism operator is a chain homotopy between these two chain maps,
`SymplecticGeometry.CircleMFSet.chainsPrismHomotopy`, built from its components by Tau Ceti's
`Homotopy.mkChainComplex`.

For a morphism `K` from the prism to a circle MF-set `Y` with ends `G₀` and `G₁`, morphisms
`simplicialPL hE ⟶ Y`, the maps of chains of the two ends followed by that of `K` are the maps of
chains of `G₀` and `G₁` (`SymplecticGeometry.CircleMFSet.chainsPushforward_comp`). So the prism
homotopy followed by the map of chains of `K`, which Tau Ceti's `Homotopy.compLeftRightOfEq`
transports along these equalities, is a chain homotopy from `ρ` followed by the map of chains of
`simplicialToSimplicialPL hE ≫ G₁` to the map of chains of `G₀`
(`SymplecticGeometry.CircleMFSet.chainsPrismHomotopyComp`). When `Y` is saturated, every
`G : simplicialPL hE ⟶ Y` extends over the prism with both ends `G`
(`SymplecticGeometry.CircleMFSet.IsSaturated.exists_prism_extension`), which gives
`SymplecticGeometry.CircleMFSet.IsSaturated.chainsPrismHomotopy`.

This is the prism homotopy of step 7 of the route to `CircleMFSet.IsSaturated.homologyIso` in
`design/circle-implicit-atlases.md`. It
adapts the prism argument of [Pardon2016, proof of Lemma 8.7.10], and the prism operator of
singular homology [Hatcher2002, §2.1, proof of Theorem 2.10], whose cutting of `Δᵏ × [0,1]` into
staircase simplices it follows.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prismShift`: the shift `θ` between a representative of an
  index of the prism and that of an index of `simplicialPL hE` below it.
* `SymplecticGeometry.CircleMFSet.prismCellMap`: an equivariant map over an index of
  `simplicialPL hE`, carried to an index of the prism over it.
* `SymplecticGeometry.CircleMFSet.prismSimplexGenerator`: the generators of the prism over the
  staircase simplices over a generator of `simplicialPL hE`.
* `SymplecticGeometry.CircleMFSet.prismFaceGenerator`: the generators of the prism over the
  faces between them.
* `SymplecticGeometry.CircleMFSet.intChainsPrism`, `SymplecticGeometry.CircleMFSet.chainsPrism`:
  the prism operator, over `ℤ` and over a commutative ring.
* `SymplecticGeometry.CircleMFSet.chainsPrismHomotopy`: the prism operator as a chain homotopy
  between the maps of chains of the two ends of the prism.
* `SymplecticGeometry.CircleMFSet.chainsPrismHomotopyComp`: the prism homotopy followed by the
  map of chains of a morphism from the prism with ends `G₀` and `G₁`.
* `SymplecticGeometry.CircleMFSet.IsSaturated.chainsPrismHomotopy`: for a saturated `Y`, a chain
  homotopy from `ρ` followed by the map of chains of `simplicialToSimplicialPL hE ≫ G` to the map
  of chains of `G`.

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
* `SymplecticGeometry.CircleMFSet.orbitMap_prismCellMap_apply_eq`: two maps `prismCellMap` have
  the same orbit map at points `x` and `x'` when the orbit maps of the maps `σ` and `σ'` they
  carry agree at the projections of `φ x` and `φ' x'` to the base, and `φ x` and `φ' x'` have the
  same coordinate in `[0,1]`.
* `SymplecticGeometry.CircleMFSet.faceAt_prismFaceGenerator`: the face of a generator over a face
  between the staircase simplices over a generator of `simplicialPL hE`, opposite to a vertex, is
  the generator of the same kind over the face of that generator, at the index of
  `SymplecticGeometry.CircleMFSet.sigma_mk_plShiftFace_prismFace`.
* `SymplecticGeometry.CircleMFSet.face_prismSimplexGenerator_simplexFacet_castSucc_self`,
  `SymplecticGeometry.CircleMFSet.face_prismSimplexGenerator_simplexFacet_succ_self`: the faces of
  the generator over the `j`-th staircase simplex opposite to `j` and `j + 1` are generators over
  the faces between the staircase simplices.
* `SymplecticGeometry.CircleMFSet.face_prismSimplexGenerator_simplexFacet_castSucc_of_lt`,
  `SymplecticGeometry.CircleMFSet.face_prismSimplexGenerator_simplexFacet_succ_of_lt`: its other
  faces are generators over the staircase simplices over the faces of `g`, as the staircase
  simplices themselves (`PLCell.singularFace_staircaseSimplex_simplexFacet_castSucc_of_lt`,
  `PLCell.singularFace_staircaseSimplex_castSucc_simplexFacet_succ_of_castSucc_lt`).
* `SymplecticGeometry.CircleMFSet.prismFaceGenerator_last`,
  `SymplecticGeometry.CircleMFSet.prismFaceGenerator_zero`: the generators over the faces at the
  bottom and at the top of the prism are images of generators under its two ends.
* `SymplecticGeometry.CircleMFSet.intChainsPrism_intChainsLof_stdSimplexOrientation`,
  `SymplecticGeometry.CircleMFSet.chainsPrism_chainsLof_tmul`: the prism operator on a generator.
* `SymplecticGeometry.CircleMFSet.chains_d_chainsPrism_chainsLof_tmul`: its differential on a
  generator, as the alternating sum of the faces of the generators over the staircase simplices.
* `SymplecticGeometry.CircleMFSet.chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul`,
  `SymplecticGeometry.CircleMFSet.chains_d_chainsPrism_chainsLof_tmul_of_degree_zero`: the boundary
  formula of the prism operator on a generator.
* `SymplecticGeometry.CircleMFSet.chainsPushforward_prismι₀_f_chainsLof_tmul`,
  `CircleMFSet.simplicialPLToSingular_comp_chainsPushforward_prismι₁_f_chainsLof_tmul`:
  the two terms `P₀` and `Pₗ` of the right-hand side of the boundary formula on a generator.
* `SymplecticGeometry.CircleMFSet.chainsPrismHomotopy_hom`: the components of the prism homotopy
  are the prism operator.
* `SymplecticGeometry.CircleMFSet.chainsPrismHomotopyComp_hom`: the components of its composite
  with the map of chains of `K` are the prism operator followed by that map.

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

open PLCell CategoryTheory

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

/-- Two maps `prismCellMap` have the same orbit map at points `x` and `x'` when the orbit maps of
the equivariant maps `σ` and `σ'` that they carry agree at the projections of `φ x` and `φ' x'`
to the base, and `φ x` and `φ' x'` have the same coordinate in `[0,1]`. -/
theorem orbitMap_prismCellMap_apply_eq {i i' : (simplicialPL hE).base.ι} {m m' : ℕ}
    {q : Quotient (plShiftSetoid (E × unitInterval) m)}
    {q' : Quotient (plShiftSetoid (E × unitInterval) m')}
    {φ : C(simplex.{0} m, simplex.{0} i.1.down × unitInterval)}
    {φ' : C(simplex.{0} m', simplex.{0} i'.1.down × unitInterval)}
    (hφ : ∀ x, (Quotient.mk _ (q.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map i.2.out id (φ x)))
    (hφ' : ∀ x, (Quotient.mk _ (q'.out x) : orbitRel.Quotient Circle (E × unitInterval)) =
      Quotient.mk _ (Prod.map i'.2.out id (φ' x)))
    (σ : (simplicialPL hE).EquivariantCellMap X i) (σ' : (simplicialPL hE).EquivariantCellMap X i')
    {x : simplex.{0} m} {x' : simplex.{0} m'}
    (h₁ : σ.orbitMap (φ x).1 = σ'.orbitMap (φ' x').1) (h₂ : (φ x).2 = (φ' x').2) :
    (prismCellMap hE q φ hφ σ).orbitMap x = (prismCellMap hE q' φ' hφ' σ').orbitMap x' := by
  rw [orbitMap_prismCellMap_apply, orbitMap_prismCellMap_apply, ← h₂]
  rw [EquivariantCellMap.orbitMap_apply, EquivariantCellMap.orbitMap_apply] at h₁
  obtain ⟨c, hc⟩ := Quotient.exact h₁
  -- The `E` coordinates of `σ` and `σ'` at circle coordinate `0` are the representatives.
  have hs := σ.snd_map_mk_zero (φ x).1
  have hs' := σ'.snd_map_mk_zero (φ' x').1
  have hfst := congrArg Prod.fst hc
  have hsnd := congrArg Prod.snd hc
  simp only [Prod.smul_fst, Prod.smul_snd, simplicialPL_map] at hfst hsnd hs hs'
  rw [hs, hs'] at hsnd
  exact Quotient.sound ⟨c, Prod.ext hfst (Prod.ext hsnd rfl)⟩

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

/-- The face identification of the prism at a set `V` of vertices of the cell of the generator
over the `j`-th staircase simplex over `g` is `PLCell.simplexFaceIso (g.idx.1.down + 1) V`, by
definition of the index (`CircleMFSet.prismSimplexGenerator_idx`). -/
theorem prism_faceIso_prismSimplexGenerator_idx (j : Fin (g.idx.1.down + 1))
    (V : (simplex.{0} (g.idx.1.down + 1)).Idx) :
    (prism hE).base.faceIso (prismSimplexGenerator hE g j).idx V =
      simplexFaceIso (g.idx.1.down + 1) V :=
  prism_faceIso hE (prismSimplexGenerator hE g j).idx V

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

/-- The face identification of the prism at a set `V` of vertices of the cell of the generator
over the `a`-th face between the staircase simplices over `g` is
`PLCell.simplexFaceIso g.idx.1.down V`, by definition of the index
(`CircleMFSet.prismFaceGenerator_idx`). -/
theorem prism_faceIso_prismFaceGenerator_idx (a : Fin (g.idx.1.down + 2))
    (V : (simplex.{0} g.idx.1.down).Idx) :
    (prism hE).base.faceIso (prismFaceGenerator hE g a).idx V = simplexFaceIso g.idx.1.down V :=
  prism_faceIso hE (prismFaceGenerator hE g a).idx V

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
    EquivariantCellMap.orbitMap_faceAt, MFSet.cellMapFamily_res_apply, prismFaceGenerator_val,
    prismFaceGenerator_val]
  obtain ⟨y, rfl⟩ : ∃ y : simplex.{0} k,
      CategoryTheory.eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j).symm) y = x :=
    ⟨CategoryTheory.eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j)) x,
      CategoryTheory.eqToHom_symm_eqToHom_apply
        (congrArg simplex.{0} (card_simplexFacet_sub_one _)) x⟩
  have h : staircaseFace _ a ((inv ((prism hE).base.faceIso
      (prismFaceGenerator hE ⟨⟨⟨k + 1⟩, q⟩, hdim, σ⟩ a).idx (simplexFacet j)))
        (CategoryTheory.eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one j).symm) y)).val =
      Prod.map (fun y => MFSet.singularFace (ContinuousMap.id (simplex.{0} (k + 1)))
          (simplexFacet j) (CategoryTheory.eqToHom
            (congrArg simplex.{0} (card_simplexFacet_sub_one j).symm) y))
        id (staircaseFace k (j.predAbove a) y) := by
    rw [← singularFace_staircaseFace_simplexFacet a j y, MFSet.singularFace_apply,
      prism_faceIso_prismFaceGenerator_idx]
  refine orbitMap_prismCellMap_apply_eq hE _ _ _ _ ?_ ?_
  · rw [h, Prod.map_fst, fst_staircaseFace_apply, fst_staircaseFace_apply,
      MFSet.Family.Generator.faceAt_val, equivariantFamily_res, orbitMap_faceAt_simplicialPL_apply]
  · rw [h, Prod.map_snd]
    exact (snd_staircaseFace_eqToHom_apply (card_simplexFacet_sub_one j).symm _ _
      (Fin.val_cast _ _) y).symm

/-! ### The faces of the generators over the staircase simplices -/

/-- The faces of the generator over the `j`-th staircase simplex opposite to the vertices `j` and
`j + 1`, together: both are generators over the faces between the staircase simplices. -/
private theorem face_prismSimplexGenerator_simplexFacet_of_mem (j : Fin (g.idx.1.down + 1))
    {v : Fin (g.idx.1.down + 2)} (hv : v = j.castSucc ∨ v = j.succ)
    (hs : ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim ⊤ =
      ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim (simplexFacet v) + 1) :
    (prismSimplexGenerator hE g j).face (simplexFacet v) hs = prismFaceGenerator hE g v := by
  have hidx : (prism hE).base.faceIdx (prismSimplexGenerator hE g j).idx (simplexFacet v) =
      ⟨g.idx.1, prismFace hE g.idx v⟩ := by
    rcases hv with rfl | rfl
    exacts [faceIdx_prismSimplex_simplexFacet_castSucc_self hE g.idx j,
      faceIdx_prismSimplex_simplexFacet_succ_self hE g.idx j]
  have hst : ∀ x, MFSet.singularFace (staircaseSimplex _ j) (simplexFacet v)
      (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v).symm) x) =
        staircaseFace _ v x := by
    rcases hv with rfl | rfl
    exacts [singularFace_staircaseSimplex_simplexFacet_castSucc_self j,
      singularFace_staircaseSimplex_simplexFacet_succ_self j]
  refine EquivariantFamily.generator_ext_orbitMap
    ((MFSet.Family.Generator.face_idx _ _ hs).trans hidx) fun x => ?_
  rw [MFSet.Family.Generator.face_val, equivariantFamily_res, EquivariantCellMap.orbitMap_faceAt,
    MFSet.cellMapFamily_res_apply, prismSimplexGenerator_val, prismFaceGenerator_val]
  set x' := cast _ x
  have hx : x = eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v).symm) x' := by
    rw [PLCell.eqToHom_apply, cast_cast, cast_eq]
  have h : staircaseSimplex _ j
      (inv ((prism hE).base.faceIso (prismSimplexGenerator hE g j).idx (simplexFacet v)) x).val =
      staircaseFace _ v x' := by
    rw [← hst x', hx, MFSet.singularFace_apply, prism_faceIso_prismSimplexGenerator_idx]
  exact orbitMap_prismCellMap_apply_eq hE _ _ _ _ (by rw [h]) (by rw [h])

/-- **The face of the generator over the `j`-th staircase simplex opposite to `j`** is the
generator over the `j`-th face between the staircase simplices, as
`CircleMFSet.faceIdx_prismSimplex_simplexFacet_castSucc_self` says of their indices. -/
theorem face_prismSimplexGenerator_simplexFacet_castSucc_self (j : Fin (g.idx.1.down + 1))
    (hs : ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim ⊤ =
      ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim (simplexFacet j.castSucc) + 1) :
    (prismSimplexGenerator hE g j).face (simplexFacet j.castSucc) hs =
      prismFaceGenerator hE g j.castSucc :=
  face_prismSimplexGenerator_simplexFacet_of_mem hE g j (.inl rfl) hs

/-- **The face of the generator over the `j`-th staircase simplex opposite to `j + 1`** is the
generator over the `(j + 1)`-th face between the staircase simplices, as
`CircleMFSet.faceIdx_prismSimplex_simplexFacet_succ_self` says of their indices. -/
theorem face_prismSimplexGenerator_simplexFacet_succ_self (j : Fin (g.idx.1.down + 1))
    (hs : ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim ⊤ =
      ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim (simplexFacet j.succ) + 1) :
    (prismSimplexGenerator hE g j).face (simplexFacet j.succ) hs =
      prismFaceGenerator hE g j.succ :=
  face_prismSimplexGenerator_simplexFacet_of_mem hE g j (.inr rfl) hs

/-- The faces of the generator over the `j`-th staircase simplex over a generator `g` of
dimension `m + 1` opposite to the vertices other than `j` and `j + 1`, together: if the index of
the face opposite to `v` is the class of the `b`-th staircase simplex over the face of `g`
opposite to `w`, and the face of the staircase simplex opposite to `v` is the `b'`-th staircase
simplex over the face of the standard simplex opposite to `w`, with `b = b'`, then the face is
the generator over the `b`-th staircase simplex over the face of `g` opposite to `w`. -/
private theorem face_prismSimplexGenerator_simplexFacet_of_singularFace {m : ℕ}
    (q : Quotient (plShiftSetoid E (m + 1)))
    (hdim : ((simplicialPL hE).base.cell ⟨⟨m + 1⟩, q⟩).dim ⊤ = k + 1)
    (σ : (simplicialPL hE).EquivariantCellMap X ⟨⟨m + 1⟩, q⟩) (j : Fin (m + 2)) (v : Fin (m + 3))
    (hs : ((prism hE).base.cell (prismSimplexGenerator hE ⟨⟨⟨m + 1⟩, q⟩, hdim, σ⟩ j).idx).dim ⊤ =
      ((prism hE).base.cell (prismSimplexGenerator hE ⟨⟨⟨m + 1⟩, q⟩, hdim, σ⟩ j).idx).dim
        (simplexFacet v) + 1)
    (w : Fin (m + 2)) (hw : ((simplicialPL hE).base.cell ⟨⟨m + 1⟩, q⟩).dim (simplexFacet w) = k)
    (b : Fin ((simplexFacet w).val.card - 1 + 1)) (b' : Fin (m + 1)) (hb : (b : ℕ) = b')
    (hidx : (prism hE).base.faceIdx ⟨⟨m + 2⟩, prismSimplex hE ⟨⟨m + 1⟩, q⟩ j⟩ (simplexFacet v) =
      ⟨⟨_⟩, prismSimplex hE ⟨⟨_⟩, plShiftFace q (simplexFacet w)⟩ b⟩)
    (hst : ∀ z, MFSet.singularFace (staircaseSimplex (m + 1) j) (simplexFacet v)
        (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v).symm) z) =
      Prod.map (fun y => MFSet.singularFace (ContinuousMap.id (simplex.{0} (m + 1)))
          (simplexFacet w) (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one w).symm) y))
        id (staircaseSimplex m b' z)) :
    (prismSimplexGenerator hE ⟨⟨⟨m + 1⟩, q⟩, hdim, σ⟩ j).face (simplexFacet v) hs =
      prismSimplexGenerator hE (MFSet.Family.Generator.faceAt
        (⟨⟨⟨m + 1⟩, q⟩, hdim, σ⟩ : ((simplicialPL hE).equivariantFamily X).Generator (k + 1))
        (simplexFacet w) hw) b := by
  refine EquivariantFamily.generator_ext_orbitMap
    ((MFSet.Family.Generator.face_idx _ _ hs).trans hidx) fun x => ?_
  rw [MFSet.Family.Generator.face_val, equivariantFamily_res, EquivariantCellMap.orbitMap_faceAt,
    MFSet.cellMapFamily_res_apply, prismSimplexGenerator_val, prismSimplexGenerator_val]
  set x' := cast _ x
  -- The point `x`, and the point `x'` it is cast to, both come from one point `z` of the
  -- standard `(m + 1)`-simplex.
  obtain ⟨z, hz⟩ : ∃ z : simplex.{0} (m + 1),
      z = eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v)) x := ⟨_, rfl⟩
  have hx : x = eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one v).symm) z := by
    rw [hz, PLCell.eqToHom_apply, PLCell.eqToHom_apply, cast_cast, cast_eq]
  have hx' : x' = eqToHom (congrArg (fun d => simplex.{0} (d + 1))
      (card_simplexFacet_sub_one w).symm) z := by
    rw [hz, PLCell.eqToHom_apply, PLCell.eqToHom_apply, cast_cast]
  have h : staircaseSimplex (m + 1) j
      (inv ((prism hE).base.faceIso (prismSimplexGenerator hE ⟨⟨⟨m + 1⟩, q⟩, hdim, σ⟩ j).idx
        (simplexFacet v)) x).val =
      Prod.map (fun y => MFSet.singularFace (ContinuousMap.id (simplex.{0} (m + 1)))
          (simplexFacet w) (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one w).symm) y))
        id (staircaseSimplex m b' z) := by
    rw [← hst z, ← hx, MFSet.singularFace_apply, prism_faceIso_prismSimplexGenerator_idx]
  have h' : staircaseSimplex
      (MFSet.Family.Generator.faceAt
        (⟨⟨⟨m + 1⟩, q⟩, hdim, σ⟩ : ((simplicialPL hE).equivariantFamily X).Generator (k + 1))
        (simplexFacet w) hw).idx.1.down b x' =
      Prod.map (eqToHom (congrArg simplex.{0} (card_simplexFacet_sub_one w).symm)) id
        (staircaseSimplex m b' z) := by
    rw [hx']
    exact staircaseSimplex_eqToHom_apply (card_simplexFacet_sub_one w).symm b b' hb z
  refine orbitMap_prismCellMap_apply_eq hE _ _ _ _ ?_ (by rw [h, h', Prod.map_snd, Prod.map_snd])
  rw [h, h', MFSet.Family.Generator.faceAt_val, equivariantFamily_res,
    orbitMap_faceAt_simplicialPL_apply, Prod.map_fst, Prod.map_fst]

/-- **The faces of the generator over the `j`-th staircase simplex below `j`.** For a generator
`g` of degree `k + 1` and vertices `i < j`, the face of the generator over the `j`-th staircase
simplex over `g` opposite to `i` is the generator over the `(j - 1)`-th staircase simplex over
the face of `g` opposite to `i`, as
`CircleMFSet.faceIdx_prismSimplex_simplexFacet_castSucc_of_lt` says of their indices. The face of
`g` is given as its face at any stratum `V` with the vertices other than `i`, and the index
`j - 1` as any `b` with that value, so that the statement needs no cast along the dimension of
`g`. -/
theorem face_prismSimplexGenerator_simplexFacet_castSucc_of_lt
    (g : ((simplicialPL hE).equivariantFamily X).Generator (k + 1))
    {i j : Fin (g.idx.1.down + 1)} (hij : i < j)
    (hs : ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim ⊤ =
      ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim (simplexFacet i.castSucc) + 1)
    (V : ((simplicialPL hE).base.cell g.idx).Idx) (hV : V.val = Finset.univ.erase ⟨i⟩)
    (hVk : ((simplicialPL hE).base.cell g.idx).dim V = k)
    (b : Fin (V.val.card - 1 + 1)) (hb : (b : ℕ) = j - 1) :
    (prismSimplexGenerator hE g j).face (simplexFacet i.castSucc) hs =
      prismSimplexGenerator hE (g.faceAt V hVk) b := by
  obtain ⟨⟨⟨n⟩, q⟩, hdim, σ⟩ := g
  dsimp only at i j
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by have := j.isLt; have : (i : ℕ) < j := hij; omega⟩
  obtain rfl : V = simplexFacet i := Subtype.ext (hV.trans (coe_simplexFacet i).symm)
  have hjb : Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm)
      (j.pred (Fin.ne_zero_of_lt hij)) = b := Fin.ext (by simp [hb])
  exact face_prismSimplexGenerator_simplexFacet_of_singularFace hE q hdim σ j i.castSucc hs i hVk b
    (j.pred (Fin.ne_zero_of_lt hij)) (by simp [hb])
    ((faceIdx_prismSimplex_simplexFacet_castSucc_of_lt hE q hij).trans (by rw [hjb]))
    (singularFace_staircaseSimplex_simplexFacet_castSucc_of_lt hij)

/-- **The faces of the generator over the `j`-th staircase simplex above `j + 1`.** For a
generator `g` of degree `k + 1` and vertices `j < i`, the face of the generator over the `j`-th
staircase simplex over `g` opposite to `i + 1` is the generator over the `j`-th staircase simplex
over the face of `g` opposite to `i`, as
`CircleMFSet.faceIdx_prismSimplex_castSucc_simplexFacet_succ_of_castSucc_lt` says of their
indices. As in `CircleMFSet.face_prismSimplexGenerator_simplexFacet_castSucc_of_lt`, the face of
`g` is given as its face at any stratum `V` with the vertices other than `i`, and the index `j` as
any `b` with that value. -/
theorem face_prismSimplexGenerator_simplexFacet_succ_of_lt
    (g : ((simplicialPL hE).equivariantFamily X).Generator (k + 1))
    {i j : Fin (g.idx.1.down + 1)} (hji : j < i)
    (hs : ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim ⊤ =
      ((prism hE).base.cell (prismSimplexGenerator hE g j).idx).dim (simplexFacet i.succ) + 1)
    (V : ((simplicialPL hE).base.cell g.idx).Idx) (hV : V.val = Finset.univ.erase ⟨i⟩)
    (hVk : ((simplicialPL hE).base.cell g.idx).dim V = k)
    (b : Fin (V.val.card - 1 + 1)) (hb : (b : ℕ) = j) :
    (prismSimplexGenerator hE g j).face (simplexFacet i.succ) hs =
      prismSimplexGenerator hE (g.faceAt V hVk) b := by
  obtain ⟨⟨⟨n⟩, q⟩, hdim, σ⟩ := g
  dsimp only at i j
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by have := i.isLt; have : (j : ℕ) < i := hji; omega⟩
  obtain rfl : V = simplexFacet i := Subtype.ext (hV.trans (coe_simplexFacet i).symm)
  obtain ⟨j, rfl⟩ : ∃ j' : Fin (m + 1), j'.castSucc = j :=
    ⟨j.castPred (Fin.ne_last_of_lt hji), Fin.castSucc_castPred _ _⟩
  have hjb : Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i).symm) j = b :=
    Fin.ext (by simp [hb])
  exact face_prismSimplexGenerator_simplexFacet_of_singularFace hE q hdim σ j.castSucc i.succ hs i
    hVk b j (by simp [hb])
    ((faceIdx_prismSimplex_castSucc_simplexFacet_succ_of_castSucc_lt hE q hji).trans
      (by rw [hjb]))
    (singularFace_staircaseSimplex_castSucc_simplexFacet_succ_of_castSucc_lt hji)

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

/-! ### The prism operator -/

section PrismOperator

open scoped TensorProduct

variable (X)

/-- The **prism operator** over `ℤ`, from degree `n` of the equivariant chains of `simplicialPL hE`
on `X` to degree `n + 1` of those of the prism: it sends `k` times the standard generator in the
summand of a generator `g` to `k` times the alternating sum, over `j`, of the standard generators
in the summands of the generators `prismSimplexGenerator hE g j` over the staircase simplices,
with the sign `(-1) ^ j`. -/
def intChainsPrism (n : ℕ) :
    ((simplicialPL hE).equivariantFamily X).intChains n →ₗ[ℤ]
      ((prism hE).equivariantFamily X).intChains (n + 1) :=
  MFSet.Family.intChainsDesc
    (fun g => (stdSimplexOrientationEquiv (⊤ : (simplex.{0} g.idx.1.down).Idx)).symm.toLinearMap)
    fun g => ∑ j : Fin (g.idx.1.down + 1), (-1 : ℤ) ^ (j : ℕ) •
      MFSet.Family.intChainsLof (prismSimplexGenerator hE g j) (stdSimplexOrientation ⊤)

/-- `CircleMFSet.intChainsPrism` unfolded: the map `MFSet.Family.intChainsDesc` given by the
coordinate on the standard generator of every summand and the alternating sum of the standard
generators over the staircase simplices. -/
theorem intChainsPrism_def (n : ℕ) :
    intChainsPrism hE X n =
      MFSet.Family.intChainsDesc (F := (simplicialPL hE).equivariantFamily X)
        (fun g =>
          (stdSimplexOrientationEquiv (⊤ : (simplex.{0} g.idx.1.down).Idx)).symm.toLinearMap)
        fun g => ∑ j : Fin (g.idx.1.down + 1), (-1 : ℤ) ^ (j : ℕ) •
          MFSet.Family.intChainsLof (prismSimplexGenerator hE g j) (stdSimplexOrientation ⊤) :=
  (rfl)

/-- The prism operator over `ℤ` on the summand of a generator `g`: it sends `z` to the
coefficient of `z` on the standard generator times the alternating sum of the standard generators
in the summands of the generators over the staircase simplices over `g`. -/
theorem intChainsPrism_intChainsLof {n : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator n)
    (z : ((simplicialPL hE).base.cell g.idx).orientation ⊤) :
    intChainsPrism hE X n (MFSet.Family.intChainsLof g z) =
      ((stdSimplexOrientationEquiv (⊤ : (simplex.{0} g.idx.1.down).Idx)).symm z : ℤ) •
        ∑ j : Fin (g.idx.1.down + 1), (-1 : ℤ) ^ (j : ℕ) •
          MFSet.Family.intChainsLof (prismSimplexGenerator hE g j) (stdSimplexOrientation ⊤) := by
  rw [intChainsPrism_def, MFSet.Family.intChainsDesc_intChainsLof, LinearEquiv.coe_toLinearMap]

/-- **The prism operator over `ℤ` on a generator**: the standard generator in the summand of a
generator `g` of degree `n` goes to the alternating sum, over `j`, of the standard generators in
the summands of the generators over the staircase simplices, `prismSimplexGenerator hE g j`, with
the sign `(-1) ^ j`. -/
@[simp]
theorem intChainsPrism_intChainsLof_stdSimplexOrientation {n : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator n) :
    intChainsPrism hE X n (MFSet.Family.intChainsLof g (stdSimplexOrientation ⊤)) =
      ∑ j : Fin (g.idx.1.down + 1), (-1 : ℤ) ^ (j : ℕ) •
        MFSet.Family.intChainsLof (prismSimplexGenerator hE g j) (stdSimplexOrientation ⊤) := by
  rw [intChainsPrism_intChainsLof, stdSimplexOrientationEquiv_symm_stdSimplexOrientation, one_smul]

variable (R : Type*) [CommRing R]

/-- The **prism operator** with coefficients in a commutative ring `R`, from degree `n` of the
equivariant chains of `simplicialPL hE` on `X` to degree `n + 1` of those of the prism: the base
change of `CircleMFSet.intChainsPrism`. On the summand of a generator `g` it is the alternating
sum of the summands of the generators over the staircase simplices over `g`
(`CircleMFSet.chainsPrism_chainsLof_tmul`). -/
def chainsPrism (n : ℕ) :
    ((simplicialPL hE).chains X R).X n ⟶ ((prism hE).chains X R).X (n + 1) :=
  ModuleCat.ofHom ((intChainsPrism hE X n).baseChange R)

/-- The prism operator over `R` is the base change of the prism operator over `ℤ`. -/
theorem chainsPrism_def (n : ℕ) :
    chainsPrism hE X R n = ModuleCat.ofHom ((intChainsPrism hE X n).baseChange R) :=
  (rfl)

/-- **The prism operator over `R` on a generator**: `r` times the standard generator in the
summand of a generator `g` of degree `n` goes to the alternating sum, over `j`, of `r` times the
standard generators in the summands of the generators over the staircase simplices,
`prismSimplexGenerator hE g j`, with the sign `(-1) ^ j` of the prism operator of singular
homology [Hatcher2002, §2.1, proof of Theorem 2.10].

The coercion of the linear map is written out with the domain and codomain `R ⊗[ℤ]` the chains
over `ℤ`: `simp` reduces the domain and codomain of the morphism to them before it looks for
lemmas, and does not find one stated over the unreduced ones. -/
@[simp]
theorem chainsPrism_chainsLof_tmul {n : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator n) (r : R) :
    @DFunLike.coe
        (R ⊗[ℤ] ((simplicialPL hE).equivariantFamily X).intChains n →ₗ[R]
          R ⊗[ℤ] ((prism hE).equivariantFamily X).intChains (n + 1)) _ _ _
        (chainsPrism hE X R n).hom (MFSet.Family.chainsLof R g (r ⊗ₜ stdSimplexOrientation ⊤)) =
      ∑ j : Fin (g.idx.1.down + 1), (-1 : ℤ) ^ (j : ℕ) •
        MFSet.Family.chainsLof R (prismSimplexGenerator hE g j) (r ⊗ₜ stdSimplexOrientation ⊤) := by
  rw [chainsPrism_def, ModuleCat.hom_ofHom, MFSet.Family.chainsLof_tmul,
    LinearMap.baseChange_tmul, intChainsPrism_intChainsLof_stdSimplexOrientation,
    TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MFSet.Family.chainsLof_tmul, TensorProduct.tmul_smul]


/-! ### The boundary formula of the prism operator on a generator -/

/-- **The differential of the prism operator on a generator**: for a generator `g` of degree `k`
and `r : R`, the differential of the image under the prism operator of `r` times the standard
generator of the summand of `g` is the alternating sum, over `j`, of the alternating sums of `r`
times the standard generators of the summands of the faces of the generator
`prismSimplexGenerator hE g j` over the `j`-th staircase simplex. -/
theorem chains_d_chainsPrism_chainsLof_tmul {k : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator k) (r : R) :
    (((prism hE).chains X R).d (k + 1) k).hom ((chainsPrism hE X R k).hom
        (MFSet.Family.chainsLof R g (r ⊗ₜ stdSimplexOrientation ⊤))) =
      ∑ j : Fin (g.idx.1.down + 1), (-1 : ℤ) ^ (j : ℕ) •
        ∑ v : Fin (g.idx.1.down + 2), (-1 : ℤ) ^ (v : ℕ) • MFSet.Family.chainsLof R
          ((prismSimplexGenerator hE g j).face (simplexFacet v)
            (simplex_dim_top_eq_dim_simplexFacet_add_one v))
          (r ⊗ₜ stdSimplexOrientation ⊤) := by
  rw [chainsPrism_chainsLof_tmul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact congrArg _ (simplicialPL_chains_d_chainsLof_tmul_stdSimplexOrientation
    (hE.prod unitInterval) (prismSimplex hE g.idx j) (prismSimplexGenerator hE g j).dim_top
    (prismSimplexGenerator hE g j).val r)

/-- The step shared by the boundary formulas of the prism operator in positive degree and in
degree `0`: given elements `S i b` of the chains of `prism hE` that are the faces of the
generators over the staircase simplices other than those between consecutive ones, as in the
hypotheses of `Fin.sum_neg_one_pow_smul_sum_prism`, the differential of the prism operator on a
generator plus the alternating sum of the alternating sums of the `S i b` is `P₀ - Pₗ`. -/
private theorem chains_d_chainsPrism_chainsLof_tmul_add_sum {k : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator k) (r : R)
    (S : Fin (g.idx.1.down + 1) → Fin g.idx.1.down → ((prism hE).chains X R).X k)
    (h₃ : ∀ i j (h : i < j), MFSet.Family.chainsLof R ((prismSimplexGenerator hE g j).face
        (simplexFacet i.castSucc) (simplex_dim_top_eq_dim_simplexFacet_add_one _))
        (r ⊗ₜ stdSimplexOrientation ⊤) = S i (j.pred (Fin.ne_zero_of_lt h)))
    (h₄ : ∀ i j (h : j < i), MFSet.Family.chainsLof R ((prismSimplexGenerator hE g j).face
        (simplexFacet i.succ) (simplex_dim_top_eq_dim_simplexFacet_add_one _))
        (r ⊗ₜ stdSimplexOrientation ⊤) = S i (j.castPred (Fin.ne_last_of_lt h))) :
    (((prism hE).chains X R).d (k + 1) k).hom ((chainsPrism hE X R k).hom
        (MFSet.Family.chainsLof R g (r ⊗ₜ stdSimplexOrientation ⊤))) +
      ∑ i : Fin (g.idx.1.down + 1), (-1 : ℤ) ^ (i : ℕ) •
        ∑ b : Fin g.idx.1.down, (-1 : ℤ) ^ (b : ℕ) • S i b =
      MFSet.Family.chainsLof R (prismFaceGenerator hE g 0) (r ⊗ₜ stdSimplexOrientation ⊤) -
        MFSet.Family.chainsLof R (prismFaceGenerator hE g (Fin.last _))
          (r ⊗ₜ stdSimplexOrientation ⊤) := by
  rw [chains_d_chainsPrism_chainsLof_tmul]
  exact Fin.sum_neg_one_pow_smul_sum_prism _
    (fun a => MFSet.Family.chainsLof R (prismFaceGenerator hE g a)
      (r ⊗ₜ stdSimplexOrientation ⊤)) S
    (fun j => congrArg (fun G => MFSet.Family.chainsLof R G (r ⊗ₜ stdSimplexOrientation ⊤))
      (face_prismSimplexGenerator_simplexFacet_castSucc_self hE g j _))
    (fun j => congrArg (fun G => MFSet.Family.chainsLof R G (r ⊗ₜ stdSimplexOrientation ⊤))
      (face_prismSimplexGenerator_simplexFacet_succ_self hE g j _))
    h₃ h₄

/-- `CircleMFSet.chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul` for a generator written
with its index `(k + 1, q)`, so that the dimension of its cell is `k + 1` by definition. -/
private theorem chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul_mk {k : ℕ}
    (q : Quotient (plShiftSetoid E (k + 1)))
    (hdim : ((simplicialPL hE).base.cell ⟨⟨k + 1⟩, q⟩).dim ⊤ = k + 1)
    (σ : (simplicialPL hE).EquivariantCellMap X ⟨⟨k + 1⟩, q⟩) (r : R) :
    (((prism hE).chains X R).d (k + 2) (k + 1)).hom ((chainsPrism hE X R (k + 1)).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨k + 1⟩, q⟩, hdim, σ⟩ : ((simplicialPL hE).equivariantFamily X).Generator (k + 1))
          (r ⊗ₜ stdSimplexOrientation ⊤))) +
      (chainsPrism hE X R k).hom ((((simplicialPL hE).chains X R).d (k + 1) k).hom
        (MFSet.Family.chainsLof R
          (⟨⟨⟨k + 1⟩, q⟩, hdim, σ⟩ : ((simplicialPL hE).equivariantFamily X).Generator (k + 1))
          (r ⊗ₜ stdSimplexOrientation ⊤))) =
      MFSet.Family.chainsLof R (prismFaceGenerator hE ⟨⟨⟨k + 1⟩, q⟩, hdim, σ⟩ 0)
          (r ⊗ₜ stdSimplexOrientation ⊤) -
        MFSet.Family.chainsLof R (prismFaceGenerator hE ⟨⟨⟨k + 1⟩, q⟩, hdim, σ⟩ (Fin.last _))
          (r ⊗ₜ stdSimplexOrientation ⊤) := by
  rw [simplicialPL_chains_d_chainsLof_tmul_stdSimplexOrientation hE q hdim σ r, map_sum]
  set g : ((simplicialPL hE).equivariantFamily X).Generator (k + 1) := ⟨⟨⟨k + 1⟩, q⟩, hdim, σ⟩
  -- The prism operator on the faces of `g`, with its sum over `Fin (k + 1)`.
  have hc (i : Fin (k + 2)) : k + 1 = (simplexFacet.{0} i).val.card - 1 + 1 :=
    congrArg (· + 1) (card_simplexFacet_sub_one i).symm
  have hS (i : Fin (k + 2)) :
      (chainsPrism hE X R k).hom (MFSet.Family.chainsLof R
        (g.face (simplexFacet i) (simplex_dim_top_eq_dim_simplexFacet_add_one i))
        (r ⊗ₜ stdSimplexOrientation ⊤)) =
      ∑ b : Fin (k + 1), (-1 : ℤ) ^ (b : ℕ) • MFSet.Family.chainsLof R
        (prismSimplexGenerator hE
          (g.face (simplexFacet i) (simplex_dim_top_eq_dim_simplexFacet_add_one i))
          (Fin.cast (hc i) b))
        (r ⊗ₜ stdSimplexOrientation ⊤) := by
    rw [chainsPrism_chainsLof_tmul]
    exact (Fin.sum_congr' _ _).symm
  rw [Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hS i]]
  -- The faces of the generators over the staircase simplices over the faces of `g`.
  exact chains_d_chainsPrism_chainsLof_tmul_add_sum hE X R g r
    (fun i b => MFSet.Family.chainsLof R (prismSimplexGenerator hE
      (g.face (simplexFacet i) (simplex_dim_top_eq_dim_simplexFacet_add_one i)) (Fin.cast (hc i) b))
        (r ⊗ₜ stdSimplexOrientation ⊤))
    (fun i j hij => congrArg (fun G => MFSet.Family.chainsLof R G (r ⊗ₜ stdSimplexOrientation ⊤))
      (face_prismSimplexGenerator_simplexFacet_castSucc_of_lt hE g hij _ _
        (coe_simplexFacet i) _ (Fin.cast (hc i) (j.pred (Fin.ne_zero_of_lt hij))) (by simp)))
    (fun i j hji => congrArg (fun G => MFSet.Family.chainsLof R G (r ⊗ₜ stdSimplexOrientation ⊤))
      (face_prismSimplexGenerator_simplexFacet_succ_of_lt hE g hji _ _
        (coe_simplexFacet i) _ (Fin.cast (hc i) (j.castPred (Fin.ne_last_of_lt hji))) (by simp)))

/-- **The boundary formula of the prism operator on a generator of positive degree.** For a
generator `g` of degree `k + 1` of the equivariant chains of `simplicialPL hE` and `r : R`, with
`x` the element `r` times the standard generator of the summand of `g`, the prism operator `P`
satisfies `d (P x) + P (d x) = P₀ - Pₗ`, where `P₀` and `Pₗ` are `r` times the standard generators
of the summands of the generators `prismFaceGenerator hE g 0` and
`prismFaceGenerator hE g (Fin.last _)` over the faces at the two ends of the prism: the second is
the image of `g` under the end `prismι₀ hE` (`CircleMFSet.prismFaceGenerator_last`), and the first
an image under `simplicialToSimplicialPL hE ≫ prismι₁ hE` (`CircleMFSet.prismFaceGenerator_zero`).
This is the relation `∂P + P∂ = g♯ - f♯` of the prism
operator of singular homology [Hatcher2002, §2.1, proof of Theorem 2.10]: the faces between
consecutive staircase simplices cancel in pairs, and the other faces cancel against `P (d x)`
(`Fin.sum_neg_one_pow_smul_sum_prism`). -/
theorem chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul {k : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator (k + 1)) (r : R) :
    (((prism hE).chains X R).d (k + 2) (k + 1)).hom ((chainsPrism hE X R (k + 1)).hom
        (MFSet.Family.chainsLof R g (r ⊗ₜ stdSimplexOrientation ⊤))) +
      (chainsPrism hE X R k).hom ((((simplicialPL hE).chains X R).d (k + 1) k).hom
        (MFSet.Family.chainsLof R g (r ⊗ₜ stdSimplexOrientation ⊤))) =
      MFSet.Family.chainsLof R (prismFaceGenerator hE g 0) (r ⊗ₜ stdSimplexOrientation ⊤) -
        MFSet.Family.chainsLof R (prismFaceGenerator hE g (Fin.last _))
          (r ⊗ₜ stdSimplexOrientation ⊤) := by
  obtain ⟨⟨⟨m⟩, q⟩, hdim, σ⟩ := g
  obtain rfl : m = k + 1 := simplex_dim_top.symm.trans hdim
  exact chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul_mk hE X R q hdim σ r

/-- **The boundary formula of the prism operator on a generator of degree `0`.** For a generator
`g` of degree `0` of the equivariant chains of `simplicialPL hE` and `r : R`, with `x` the element
`r` times the standard generator of the summand of `g`, the prism operator `P` satisfies
`d (P x) = P₀ - Pₗ`, with `P₀` and `Pₗ` as in
`CircleMFSet.chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul`: in degree `0` there is no
term `P (d x)`. -/
theorem chains_d_chainsPrism_chainsLof_tmul_of_degree_zero
    (g : ((simplicialPL hE).equivariantFamily X).Generator 0) (r : R) :
    (((prism hE).chains X R).d 1 0).hom ((chainsPrism hE X R 0).hom
        (MFSet.Family.chainsLof R g (r ⊗ₜ stdSimplexOrientation ⊤))) =
      MFSet.Family.chainsLof R (prismFaceGenerator hE g 0) (r ⊗ₜ stdSimplexOrientation ⊤) -
        MFSet.Family.chainsLof R (prismFaceGenerator hE g (Fin.last _))
          (r ⊗ₜ stdSimplexOrientation ⊤) := by
  have hk : g.idx.1.down = 0 := simplex_dim_top.symm.trans g.dim_top
  -- In degree `0` the generators over the staircase simplices have no faces over faces of `g`.
  have h := chains_d_chainsPrism_chainsLof_tmul_add_sum hE X R g r (fun _ _ => 0)
    (fun i j hij => absurd hij (by have := j.isLt; omega))
    (fun i j hji => absurd hji (by have := i.isLt; omega))
  simp only [smul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

end PrismOperator

/-! ### The transport of orientations along the ends of the prism -/

/-- The transport of orientations along the isomorphisms of cells of the end of the prism at `0`
fixes the standard orientation of the simplex. -/
theorem orientationEquiv_prismι₀_base_iso_stdSimplexOrientation
    (i : (simplicialPL hE).base.ι) (h) :
    PLCell.Iso.orientationEquiv ((Hom.base (prismι₀ hE)).iso i) h
      (PLCell.stdSimplexOrientation ⊤) = PLCell.stdSimplexOrientation ⊤ :=
  PLCell.Iso.orientationEquiv_apply_of_eq_id
    (X := PLCell.simplex.{0} i.1.down) (prismι₀_base_iso hE i) h _

/-- The transport of orientations along the isomorphisms of cells of the end of the prism at `1`
fixes the standard orientation of the simplex. -/
theorem orientationEquiv_prismι₁_base_iso_stdSimplexOrientation
    (i : (simplicialPL hE).base.ι) (h) :
    PLCell.Iso.orientationEquiv ((Hom.base (prismι₁ hE)).iso i) h
      (PLCell.stdSimplexOrientation ⊤) = PLCell.stdSimplexOrientation ⊤ :=
  PLCell.Iso.orientationEquiv_apply_of_eq_id
    (X := PLCell.simplex.{0} i.1.down) (prismι₁_base_iso hE i) h _

/-- The transport of orientations along the isomorphisms of cells of
`simplicialToSimplicialPL hE ≫ prismι₁ hE` fixes the standard orientation of the simplex. -/
theorem orientationEquiv_simplicialToSimplicialPL_comp_prismι₁_base_iso_stdSimplexOrientation
    (i : (simplicial hE).base.ι) (h) :
    PLCell.Iso.orientationEquiv ((Hom.base (simplicialToSimplicialPL hE ≫ prismι₁ hE)).iso i) h
      (PLCell.stdSimplexOrientation ⊤) = PLCell.stdSimplexOrientation ⊤ :=
  -- The isomorphisms of cells of both morphisms are identities
  -- (`simplicialToSimplicialPLBase_iso`, `prismι₁_base_iso`), so that of their composite is
  -- `𝟙 ≫ 𝟙`.
  PLCell.Iso.orientationEquiv_apply_of_eq_id (X := PLCell.simplex.{0} i.1.down)
    ((MFSet.comp_iso _ _ i).trans (Category.comp_id _)) h _

/-! ### The prism homotopy -/

section Homotopy

open scoped TensorProduct

/-- **The end of the prism at `0` on a generator**: the map of equivariant chains of
`CircleMFSet.prismι₀ hE` sends `r` times the standard generator of the summand of a generator `g`
to `r` times the standard generator of the summand of the generator
`prismFaceGenerator hE g (Fin.last _)` over the last face between the staircase simplices
(`CircleMFSet.prismFaceGenerator_last`). -/
theorem chainsPushforward_prismι₀_f_chainsLof_tmul (R : Type*) [CommRing R] {n : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator n) (r : R) :
    ((chainsPushforward X R (prismι₀ hE)).f n).hom
        (MFSet.Family.chainsLof R g (r ⊗ₜ stdSimplexOrientation ⊤)) =
      MFSet.Family.chainsLof R (prismFaceGenerator hE g (Fin.last _))
        (r ⊗ₜ stdSimplexOrientation ⊤) := by
  rw [chainsPushforward_f_chainsLof_tmul,
    orientationEquiv_prismι₀_base_iso_stdSimplexOrientation,
    prismFaceGenerator_last]

variable (X : Type) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (R : Type) [CommRing R]

/-- **The other end of the prism on a generator.** With `ρ` the chain map
`CircleMFSet.simplicialPLToSingular hE X R` followed by the inverse of
`CircleMFSet.simplicialChainsIso hE X R`, the composite of `ρ` and the map of equivariant chains
of `simplicialToSimplicialPL hE ≫ prismι₁ hE` sends `r` times the standard generator of the
summand of a generator `g` to `r` times the standard generator of the summand of the generator
`prismFaceGenerator hE g 0` over the `0`-th face between the staircase simplices. -/
theorem simplicialPLToSingular_comp_chainsPushforward_prismι₁_f_chainsLof_tmul {n : ℕ}
    (g : ((simplicialPL hE).equivariantFamily X).Generator n) (r : R) :
    ((simplicialPLToSingular hE X R ≫ (simplicialChainsIso hE X R).inv ≫
        chainsPushforward X R (simplicialToSimplicialPL hE ≫ prismι₁ hE)).f n).hom
        (MFSet.Family.chainsLof R g (r ⊗ₜ stdSimplexOrientation ⊤)) =
      MFSet.Family.chainsLof R (prismFaceGenerator hE g 0) (r ⊗ₜ stdSimplexOrientation ⊤) := by
  obtain ⟨x, hx⟩ := exists_simplicial_orbitMap_eq hE g.val
  rw [← Category.assoc, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    simplicialPLToSingular_comp_simplicialChainsIso_inv_f_chainsLof_tmul hE X R g _ x hx,
    chainsPushforward_f_chainsLof_tmul,
    orientationEquiv_simplicialToSimplicialPL_comp_prismι₁_base_iso_stdSimplexOrientation,
    prismFaceGenerator_zero hE g x hx]

/-- **The prism homotopy.** With `ρ` the chain map `CircleMFSet.simplicialPLToSingular hE X R`
followed by the inverse of `CircleMFSet.simplicialChainsIso hE X R`, the prism operator
`CircleMFSet.chainsPrism` is a chain homotopy, on the equivariant chains of `simplicialPL hE` on
`X` over `R`, from `ρ` followed by the map of chains of
`simplicialToSimplicialPL hE ≫ prismι₁ hE` to the map of chains of the end `prismι₀ hE`
(`CircleMFSet.chainsPrismHomotopy_hom`). This is the relation `∂P + P∂ = g♯ - f♯` of the prism
operator of singular homology [Hatcher2002, §2.1, proof of Theorem 2.10]: the components
are the prism operator, which satisfies the boundary formula
(`CircleMFSet.chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul`). -/
def chainsPrismHomotopy :
    Homotopy (simplicialPLToSingular hE X R ≫ (simplicialChainsIso hE X R).inv ≫
        chainsPushforward X R (simplicialToSimplicialPL hE ≫ prismι₁ hE))
      (chainsPushforward X R (prismι₀ hE)) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _ (chainsPrism hE X R)
    (simplicialPL_chains_hom_ext hE fun g r => by
      rw [HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
        simplicialPLToSingular_comp_chainsPushforward_prismι₁_f_chainsLof_tmul,
        chainsPushforward_prismι₀_f_chainsLof_tmul, ModuleCat.hom_comp, LinearMap.comp_apply,
        chains_d_chainsPrism_chainsLof_tmul_of_degree_zero])
    fun n => simplicialPL_chains_hom_ext hE fun g r => by
      rw [HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
        simplicialPLToSingular_comp_chainsPushforward_prismι₁_f_chainsLof_tmul,
        chainsPushforward_prismι₀_f_chainsLof_tmul, ModuleCat.hom_add, LinearMap.add_apply,
        ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
      exact (chains_d_chainsPrism_add_chainsPrism_d_chainsLof_tmul hE X R g r).symm.trans
        (add_comm _ _)

/-- The prism homotopy from degree `n` to degree `n + 1` is the prism operator
`CircleMFSet.chainsPrism hE X R n`. -/
@[simp]
theorem chainsPrismHomotopy_hom (n : ℕ) :
    (chainsPrismHomotopy hE X R).hom n (n + 1) = chainsPrism hE X R n := by
  simp only [chainsPrismHomotopy, Homotopy.equivSubZero, Equiv.coe_fn_symm_mk,
    Homotopy.mkChainComplex_hom_succ]

variable {hE X R} in
/-- **The prism homotopy pushed forward along an extension over the prism.** Let
`K : prism hE ⟶ Y` have ends `G₀` and `G₁`, morphisms `simplicialPL hE ⟶ Y`. With `ρ` the
chain map `CircleMFSet.simplicialPLToSingular hE X R` followed by the inverse of
`CircleMFSet.simplicialChainsIso hE X R`, the prism homotopy `CircleMFSet.chainsPrismHomotopy`
followed by the map of chains of `K` is a chain homotopy from `ρ` followed by the map of chains of
`simplicialToSimplicialPL hE ≫ G₁` to the map of chains of `G₀`, since the two ends of the prism
followed by `K` are `G₀` and `G₁` (`CircleMFSet.chainsPushforward_comp`). Its components
are the prism operator followed by the map of chains of `K`
(`CircleMFSet.chainsPrismHomotopyComp_hom`). -/
def chainsPrismHomotopyComp {Y : CircleMFSet.{0}} {G₀ G₁ : simplicialPL hE ⟶ Y}
    {K : prism hE ⟶ Y} (h₀ : prismι₀ hE ≫ K = G₀) (h₁ : prismι₁ hE ≫ K = G₁) :
    Homotopy (simplicialPLToSingular hE X R ≫ (simplicialChainsIso hE X R).inv ≫
        chainsPushforward X R (simplicialToSimplicialPL hE ≫ G₁))
      (chainsPushforward X R G₀) :=
  (chainsPrismHomotopy hE X R).compLeftRightOfEq (𝟙 _) (chainsPushforward X R K)
    (by simp [← chainsPushforward_comp, h₁])
    (by simp [← chainsPushforward_comp, h₀])

variable {hE X R} in
/-- The components of `CircleMFSet.chainsPrismHomotopyComp` from degree `n` to degree `n + 1`
are the prism operator followed by the map of chains of the extension `K`. -/
@[simp]
theorem chainsPrismHomotopyComp_hom {Y : CircleMFSet.{0}} {G₀ G₁ : simplicialPL hE ⟶ Y}
    {K : prism hE ⟶ Y} (h₀ : prismι₀ hE ≫ K = G₀) (h₁ : prismι₁ hE ≫ K = G₁) (n : ℕ) :
    (chainsPrismHomotopyComp (X := X) (R := R) h₀ h₁).hom n (n + 1) =
      chainsPrism hE X R n ≫ (chainsPushforward X R K).f (n + 1) := by
  rw [chainsPrismHomotopyComp, Homotopy.compLeftRightOfEq_hom, chainsPrismHomotopy_hom,
    HomologicalComplex.id_f, Category.id_comp]

variable {hE} in
/-- **The homotopy between the two maps of chains of a morphism to a saturated circle MF-set.**
For a saturated circle MF-set `Y` and any morphism `G : simplicialPL hE ⟶ Y`, with `ρ` the chain
map `CircleMFSet.simplicialPLToSingular hE X R` followed by the inverse of
`CircleMFSet.simplicialChainsIso hE X R`, the chain map `ρ` followed by the map of chains of
`simplicialToSimplicialPL hE ≫ G` is chain homotopic to the map of chains of `G`. This is
`CircleMFSet.chainsPrismHomotopyComp` for the extension of `G` over the prism that
`CircleMFSet.IsSaturated.exists_prism_extension` chooses. The map of spaces of `G` is
arbitrary. -/
def IsSaturated.chainsPrismHomotopy {Y : CircleMFSet.{0}} (hY : Y.IsSaturated)
    (G : simplicialPL hE ⟶ Y) :
    Homotopy (simplicialPLToSingular hE X R ≫ (simplicialChainsIso hE X R).inv ≫
        chainsPushforward X R (simplicialToSimplicialPL hE ≫ G))
      (chainsPushforward X R G) :=
  chainsPrismHomotopyComp (hY.exists_prism_extension hE G).choose_spec.1
    (hY.exists_prism_extension hE G).choose_spec.2.1

end Homotopy

end SymplecticGeometry.CircleMFSet

end
