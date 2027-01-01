/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Algebra.GroupAction.Quotient
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
import SymplecticGeometry.Topology.FiberBundle.SerreFibration

/-!
# Orbit spaces of products over a principal orbit bundle

Let a commutative group `G`, with a topology in which inversion is continuous, act on spaces `Z`
and `F`, continuously on `F`, and suppose that the orbit projection `Z → Z ⧸ G` is a principal
`G`-bundle (`SymplecticGeometry.HasPrincipalOrbitBundle`). Let `G` act diagonally on `Z × F`.
This file shows that the map of orbit spaces `q : (Z × F) ⧸ G → Z ⧸ G` induced by `Prod.fst`
(Tau Ceti's `MulActionHom.orbitRelQuotientMap` of `MulActionHom.fst`) is a fibre bundle with
model fibre `F`. It also gives, for any group `G`, the continuous map of orbit spaces of products
`SymplecticGeometry.orbitProdMap` induced by `f × id`, for a continuous equivariant map `f`.

A chart `t` of the orbit projection of `Z` over an open set `U` of orbits that turns the action
into multiplication on the fibre coordinate, `(t (g • z)).2 = (t z).2 * g`, gives the chart
`SymplecticGeometry.orbitProdTrivialization` of `q` over `U`: it sends the orbit `[z, v]` of
`(z, v)` to `([z], (t z).2⁻¹ • v)`, which does not depend on the representative since `G` is
commutative, and its inverse sends `(b, w)` to the orbit of `(s b, w)`, where `s b` is the point
of `Z` over `b` with coordinate `1` in `t`. This construction, its API lemmas and the private lemma
`inv_smul_eq_of_mk_eq` adapt Tau Ceti's `TauCeti.AssociatedBundle.totalSpaceLiftTrivialization`
(in `TauCeti/Topology/FiberBundle/Associated/Lift.lean`), from an associated bundle to the
orbit space of a product. That the inverse of `t` sends `(b, g)` to `g • s b` is
`Bundle.Trivialization.symm_apply_eq_smul_of_apply_smul` (in
`SymplecticGeometry/Topology/FiberBundle/Principal/OrbitFiber.lean`). These charts form the atlas
`SymplecticGeometry.orbitProdAtlas`.

Hence `q` is a Serre fibration, and when `F` is contractible, every fibre of `q` being
homeomorphic to `F`, it is a weak homotopy equivalence, by
`TauCeti.MapFiber.Atlas.isWeakHomotopyEquivalence`; so it
induces isomorphisms on singular homology with coefficients in any module, by Tau Ceti's
`ContinuousMap.IsWeakHomotopyEquivalence.isIso_singularHomologyMap`.

Tau Ceti's associated bundle `TauCeti.AssociatedBundle G (OrbitFiber G Z) F` identifies `(p, v)`
with `(p • g, g⁻¹ • v)`, while the diagonal action identifies `(z, v)` with `(g • z, g • v)`; so it
is the orbit space of `Z × F` only for the inverse action on `F`, and the charts are built here
directly instead.

## Main definitions

* `SymplecticGeometry.orbitProdTrivialization`: the chart of `q` given by an equivariant chart of
  the orbit projection of `Z`.
* `SymplecticGeometry.orbitProdAtlas`: the atlas of these charts, with model fibre `F`.
* `SymplecticGeometry.orbitProdFstHom`: `q` as a morphism of `TopCat`.
* `SymplecticGeometry.orbitProdMap`: the continuous map `(Z × F) ⧸ G → (Z' × F) ⧸ G` of orbit
  spaces induced by a continuous equivariant map `f : Z → Z'`, that is, by `f × id`.

## Main results

* `SymplecticGeometry.HasPrincipalOrbitBundle.nonempty_atlas_orbitRelQuotientMap_fst`: `q` has an
  atlas of trivializations with model fibre `F`.
* `SymplecticGeometry.HasPrincipalOrbitBundle.mem_serreFibrations_orbitProdFstHom`: `q`
  is a Serre fibration.
* `SymplecticGeometry.HasPrincipalOrbitBundle.isWeakHomotopyEquivalence_orbitProdFstHom`:
  for contractible `F`, `q` is a weak homotopy equivalence.
* `SymplecticGeometry.HasPrincipalOrbitBundle.isIso_singularHomologyMap_orbitProdFstHom`:
  for contractible `F`, `q` induces isomorphisms on singular homology.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open Bundle CategoryTheory MulAction MulActionHom Set TauCeti

namespace SymplecticGeometry

universe u

/-- The map of orbit spaces induced by `MulActionHom.fst` sends the orbit of `(z, v)` to the orbit
of `z`. -/
theorem _root_.MulActionHom.orbitRelQuotientMap_fst_mk {G Z F : Type*} [Group G] [MulAction G Z]
    [MulAction G F] (z : Z) (v : F) :
    (MulActionHom.fst G Z F).orbitRelQuotientMap (Quotient.mk _ (z, v)) = Quotient.mk _ z :=
  MulActionHom.orbitRelQuotientMap_mk _ _

section Map

variable {G Z Z' F : Type*} [Group G] [MulAction G Z] [MulAction G Z'] [MulAction G F]
  [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace F]

variable (F) in
/-- The continuous map of orbit spaces `(Z × F) ⧸ G → (Z' × F) ⧸ G` induced by a continuous
equivariant map `f : Z → Z'`: the continuous map `MulActionHom.orbitRelQuotientContinuousMap` of
the equivariant map `f × id`. -/
def orbitProdMap (f : C(Z, Z')) (hf : ∀ (g : G) (z : Z), f (g • z) = g • f z) :
    C(orbitRel.Quotient G (Z × F), orbitRel.Quotient G (Z' × F)) :=
  (MulActionHom.prodMap ⟨f, hf⟩ (MulActionHom.id G)).orbitRelQuotientContinuousMap
    (f.continuous.prodMap continuous_id)

variable (F) in
/-- The map of orbit spaces induced by `f` is the continuous map of orbit spaces induced by the
equivariant map `f × id`. -/
theorem orbitProdMap_def (f : C(Z, Z')) (hf : ∀ (g : G) (z : Z), f (g • z) = g • f z) :
    orbitProdMap F f hf =
      (MulActionHom.prodMap ⟨f, hf⟩ (MulActionHom.id G)).orbitRelQuotientContinuousMap
        (f.continuous.prodMap continuous_id) :=
  (rfl)

/-- The map of orbit spaces induced by `f × id` sends the orbit of `(z, v)` to the orbit of
`(f z, v)`. -/
@[simp]
theorem orbitProdMap_mk (f : C(Z, Z')) (hf : ∀ (g : G) (z : Z), f (g • z) = g • f z)
    (p : Z × F) :
    orbitProdMap F f hf (Quotient.mk _ p) = Quotient.mk _ (f p.1, p.2) := by
  rw [orbitProdMap_def]
  exact MulActionHom.orbitRelQuotientContinuousMap_mk _ _ p

end Map

variable {G : Type*} [CommGroup G]

section Trivialization

variable {Z F : Type*} [MulAction G Z] [MulAction G F]

variable [TopologicalSpace G] [TopologicalSpace Z]

variable [TopologicalSpace F]
  (t : Trivialization G (Quotient.mk (orbitRel G Z)))
  (ht : ∀ z, Quotient.mk _ z ∈ t.baseSet → ∀ g : G, (t (g • z)).2 = (t z).2 * g)

omit [TopologicalSpace F] in
include ht in
/-- Over the base set of an equivariant chart `t`, the point `(t z).2⁻¹ • v` only depends on the
orbit of `(z, v)`. -/
private theorem inv_smul_eq_of_mk_eq {x : Z × F} {z : Z} {v : F}
    (hz : Quotient.mk _ z ∈ t.baseSet)
    (h : Quotient.mk (orbitRel G (Z × F)) x = Quotient.mk _ (z, v)) :
    (t x.1).2⁻¹ • x.2 = (t z).2⁻¹ • v := by
  obtain ⟨g, rfl⟩ : ∃ g : G, g • (z, v) = x := Quotient.exact h
  rw [Prod.smul_fst, ht z hz, Prod.smul_snd, mul_inv, mul_smul, inv_smul_smul]

variable [ContinuousInv G] [ContinuousSMul G F]

variable (F) in
/-- The chart of the projection `(Z × F) ⧸ G → Z ⧸ G` of orbit spaces given by a chart `t` of the
orbit projection of `Z` that turns the action into multiplication on the fibre coordinate: over
the base set of `t`, it sends the orbit of `(z, v)` to the orbit of `z` together with
`(t z).2⁻¹ • v` (`SymplecticGeometry.orbitProdTrivialization_apply_mk`), and its inverse sends
`(b, w)` to the orbit of `(s, w)`, where `s` is the point over `b` with coordinate `1` in `t`
(`SymplecticGeometry.orbitProdTrivialization_symm_apply`). -/
def orbitProdTrivialization :
    Trivialization F (MulActionHom.fst G Z F).orbitRelQuotientMap where
  toFun q := ((MulActionHom.fst G Z F).orbitRelQuotientMap q, (t q.out.1).2⁻¹ • q.out.2)
  invFun p := Quotient.mk _ (t.toOpenPartialHomeomorph.symm (p.1, 1), p.2)
  source := (MulActionHom.fst G Z F).orbitRelQuotientMap ⁻¹' t.baseSet
  target := t.baseSet ×ˢ univ
  map_source' _ hq := ⟨hq, mem_univ _⟩
  map_target' p hp := by
    rw [mem_preimage, orbitRelQuotientMap_fst_mk, t.proj_symm_apply' hp.1]
    exact hp.1
  left_inv' q hq := by
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨z, v⟩ := x
    rw [mem_preimage, orbitRelQuotientMap_fst_mk] at hq
    dsimp only
    rw [orbitRelQuotientMap_fst_mk, inv_smul_eq_of_mk_eq t ht hq (Quotient.out_eq _)]
    refine Quotient.sound ⟨(t z).2⁻¹, ?_⟩
    exact Prod.ext (inv_smul_eq_iff.2 ((t.symm_apply_mk_proj (t.mem_source.2 hq)).symm.trans
      (t.symm_apply_eq_smul_of_apply_smul ht hq _))) rfl
  right_inv' p hp := by
    obtain ⟨b, w⟩ := p
    have hs := t.proj_symm_apply' (x := 1) hp.1
    have hb : Quotient.mk _ (t.toOpenPartialHomeomorph.symm (b, 1)) ∈ t.baseSet := hs ▸ hp.1
    dsimp only at hs ⊢
    rw [orbitRelQuotientMap_fst_mk, inv_smul_eq_of_mk_eq t ht hb (Quotient.out_eq _),
      t.apply_symm_apply' hp.1, inv_one, one_smul, hs]
  open_source := t.open_baseSet.preimage <|
    (MulActionHom.fst G Z F).continuous_orbitRelQuotientMap MulActionHom.continuous_fst
  open_target := t.open_baseSet.prod isOpen_univ
  continuousOn_toFun := by
    have hq := (MulActionHom.fst G Z F).continuous_orbitRelQuotientMap MulActionHom.continuous_fst
    refine hq.continuousOn.prodMk ?_
    rw [isQuotientMap_quotient_mk'.continuousOn_isOpen_iff (t.open_baseSet.preimage hq)]
    have hu : ContinuousOn (fun x : Z × F ↦ (t x.1).2)
        (Quotient.mk _ ⁻¹' ((MulActionHom.fst G Z F).orbitRelQuotientMap ⁻¹' t.baseSet)) :=
      continuous_snd.comp_continuousOn <| t.continuousOn_toFun.comp continuous_fst.continuousOn
        fun x hx ↦ t.mem_source.2 (by simpa [orbitRelQuotientMap_fst_mk] using hx)
    refine (hu.inv.smul continuous_snd.continuousOn).congr fun x hx ↦ ?_
    have hx' : Quotient.mk _ x.1 ∈ t.baseSet := by simpa [orbitRelQuotientMap_fst_mk] using hx
    exact inv_smul_eq_of_mk_eq t ht hx' (Quotient.out_eq _)
  continuousOn_invFun := continuous_quot_mk.comp_continuousOn <|
    (t.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_fst.prodMk continuousOn_const)
      fun p (hp : p ∈ t.baseSet ×ˢ (univ : Set F)) ↦ t.mem_target.2 hp.1).prodMk
        continuousOn_snd
  baseSet := t.baseSet
  open_baseSet := t.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

variable {t ht}

/-- The base set of `orbitProdTrivialization F t ht` is the base set of `t`. -/
@[simp]
theorem orbitProdTrivialization_baseSet : (orbitProdTrivialization F t ht).baseSet = t.baseSet :=
  (rfl)

/-- Over the base set of `t`, the chart `orbitProdTrivialization F t ht` sends the orbit of `(z, v)`
to the orbit of `z` together with `(t z).2⁻¹ • v`. -/
@[simp]
theorem orbitProdTrivialization_apply_mk {z : Z} (hz : Quotient.mk _ z ∈ t.baseSet) (v : F) :
    orbitProdTrivialization F t ht (Quotient.mk _ (z, v)) =
      (Quotient.mk _ z, (t z).2⁻¹ • v) :=
  Prod.ext (orbitRelQuotientMap_fst_mk z v) (inv_smul_eq_of_mk_eq t ht hz (Quotient.out_eq _))

/-- The inverse of `orbitProdTrivialization F t ht` sends `(b, w)` to the orbit of `(s, w)`, where
`s` is the point over `b` with coordinate `1` in `t`. -/
@[simp]
theorem orbitProdTrivialization_symm_apply (p : Quotient (orbitRel G Z) × F) :
    (orbitProdTrivialization F t ht).toOpenPartialHomeomorph.symm p =
      Quotient.mk _ (t.toOpenPartialHomeomorph.symm (p.1, 1), p.2) :=
  (rfl)

end Trivialization

section Atlas

variable {Z F : Type*} [MulAction G Z] [MulAction G F]

variable [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace Z] [TopologicalSpace F]
  [ContinuousSMul G F]

variable (F) in
/-- The atlas of the projection `(Z × F) ⧸ G → Z ⧸ G` of orbit spaces, with model fibre `F`,
given by an atlas `A` of the orbit projection of `Z` for which the orbit fibres of `Z` form a
principal `G`-bundle: at an orbit `b` of `Z` it takes the chart `orbitProdTrivialization` of the
chart of `A` at `b`. -/
def orbitProdAtlas (A : MapFiber.Atlas G (Quotient.mk (orbitRel G Z)))
    (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G Z)) :
    MapFiber.Atlas F (MulActionHom.fst G Z F).orbitRelQuotientMap :=
  MapFiber.Atlas.ofTrivAt
    (fun b ↦ orbitProdTrivialization F (A.trivAt b)
      fun _ hz ↦ OrbitFiber.trivialization_apply_smul A hA (A.trivAt_mem_charts b) hz)
    fun b ↦ by rw [orbitProdTrivialization_baseSet]; exact A.mem_baseSet_trivAt b

/-- At an orbit `b` of `Z`, the atlas `orbitProdAtlas F A hA` takes the chart
`orbitProdTrivialization` of the chart of `A` at `b`. -/
theorem trivAt_orbitProdAtlas (A : MapFiber.Atlas G (Quotient.mk (orbitRel G Z)))
    (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G Z))
    (b : Quotient (orbitRel G Z)) :
    (orbitProdAtlas F A hA).trivAt b = orbitProdTrivialization F (A.trivAt b)
      (fun _ hz ↦ OrbitFiber.trivialization_apply_smul A hA (A.trivAt_mem_charts b) hz) := by
  rw [orbitProdAtlas, MapFiber.Atlas.trivAt_ofTrivAt]

variable (F) in
/-- **The orbit space of a product is a fibre bundle over the orbit space of the first factor.**
If the orbit projection of `Z` is a principal `G`-bundle, the projection `(Z × F) ⧸ G → Z ⧸ G`
of orbit spaces has an atlas of trivializations with model fibre `F`. -/
theorem HasPrincipalOrbitBundle.nonempty_atlas_orbitRelQuotientMap_fst
    (h : HasPrincipalOrbitBundle G Z) :
    Nonempty (MapFiber.Atlas F (MulActionHom.fst G Z F).orbitRelQuotientMap) :=
  let ⟨A, hA⟩ := hasPrincipalOrbitBundle_def.1 h
  ⟨orbitProdAtlas F A hA⟩

end Atlas

section Fibration

variable {Z F : Type u} [MulAction G Z] [MulAction G F] [TopologicalSpace G] [ContinuousInv G]
  [TopologicalSpace Z] [TopologicalSpace F] [ContinuousSMul G F]

variable (G Z F) in
/-- The projection `(Z × F) ⧸ G → Z ⧸ G` of orbit spaces, as a morphism of topological spaces. -/
abbrev orbitProdFstHom :
    TopCat.of (Quotient (orbitRel G (Z × F))) ⟶ TopCat.of (Quotient (orbitRel G Z)) :=
  TopCat.ofHom ((MulActionHom.fst G Z F).orbitRelQuotientContinuousMap MulActionHom.continuous_fst)

omit [TopologicalSpace G] [ContinuousInv G] [ContinuousSMul G F] in
variable (G Z F) in
/-- The projection of orbit spaces as a morphism of topological spaces is
`MulActionHom.orbitRelQuotientMap` of `MulActionHom.fst` with its continuity. -/
private lemma orbitProdFstHom_eq_ofHom :
    orbitProdFstHom G Z F =
      TopCat.ofHom
        ⟨_, (MulActionHom.fst G Z F).continuous_orbitRelQuotientMap MulActionHom.continuous_fst⟩ :=
  congrArg TopCat.ofHom (MulActionHom.orbitRelQuotientContinuousMap_def _ _)

/-- If the orbit projection of `Z` is a principal `G`-bundle, the projection
`(Z × F) ⧸ G → Z ⧸ G` of orbit spaces is a Serre fibration. -/
theorem HasPrincipalOrbitBundle.mem_serreFibrations_orbitProdFstHom
    (h : HasPrincipalOrbitBundle G Z) :
    TopCat.serreFibrations (orbitProdFstHom G Z F) := by
  rw [orbitProdFstHom_eq_ofHom]
  exact (h.nonempty_atlas_orbitRelQuotientMap_fst F).some.mem_serreFibrations

/-- If the orbit projection of `Z` is a principal `G`-bundle and `F` is contractible, the
projection `(Z × F) ⧸ G → Z ⧸ G` of orbit spaces is a weak homotopy equivalence: it is a Serre
fibration, and every fibre is homeomorphic to `F`. -/
theorem HasPrincipalOrbitBundle.isWeakHomotopyEquivalence_orbitProdFstHom
    [ContractibleSpace F] (h : HasPrincipalOrbitBundle G Z) :
    (orbitProdFstHom G Z F).hom.IsWeakHomotopyEquivalence := by
  rw [orbitProdFstHom_eq_ofHom]
  exact (h.nonempty_atlas_orbitRelQuotientMap_fst F).some.isWeakHomotopyEquivalence

/-- If the orbit projection of `Z` is a principal `G`-bundle and `F` is contractible, the
projection `(Z × F) ⧸ G → Z ⧸ G` of orbit spaces induces isomorphisms on singular homology with
coefficients in any module `M` over any ring `R`. -/
theorem HasPrincipalOrbitBundle.isIso_singularHomologyMap_orbitProdFstHom
    [ContractibleSpace F] (h : HasPrincipalOrbitBundle G Z) {R : Type*} [Ring R]
    (M : ModuleCat.{u} R) (n : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
      (orbitProdFstHom G Z F)) :=
  (h.isWeakHomotopyEquivalence_orbitProdFstHom (F := F)).isIso_singularHomologyMap M n

end Fibration

end SymplecticGeometry

end
