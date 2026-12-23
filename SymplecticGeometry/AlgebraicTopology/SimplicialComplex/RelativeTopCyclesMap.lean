/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopHomology
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffinePairHomology
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Functoriality of relative top cycles

Let `f : ι → κ` be a vertex map sending the faces of a precomplex `K` to faces of `K'`, and the
faces of the boundary subcomplex `K.pseudomanifoldBoundary k` to faces of
`K'.pseudomanifoldBoundary k`. The ordered chain map of the simplicial map
`PreAbstractSimplicialComplex.addSingletonsMap f _` commutes with the boundary, so it sends the
relative top cycles of `K` to those of `K'`. This file makes this a linear map
`PreAbstractSimplicialComplex.relativeTopCyclesMap` and shows that it is compatible with the two
identifications of relative top cycles used in the library:

* with top-degree relative homology (`PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology`):
  for a simplicial map `g : A → A'` of ambient complexes, the map of relative top cycles is the map
  in homology of the relative chain map of `g`;
* with a change of coefficients (`PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv`).

Putting these together with the naturality of the comparison between relative simplicial and
singular homology (`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality`),
the singular class of the image of a relative top cycle is the image of its singular class under
the map of pairs of polyhedra of `g`, both for the comparison isomorphism and for the class of
the affine singular chain (`TauCeti.relativeAffineSingularChainMap`).

No injectivity of `f` is needed. The map sends the identity to the identity and composites to
composites. When `f` is strictly increasing on each face of `K`, the map keeps the coefficient of
each simplex and moves its vertex set by `f`; the case `f = Subtype.val` is
`PreAbstractSimplicialComplex.map_addSingletonsMap_val_mem_relativeTopCycles_iff`.

## Main definitions

* `PreAbstractSimplicialComplex.relativeTopCyclesMap`: the linear map between relative top cycles
  given by the chain map of `addSingletonsMap f _`.

## Main results

* `PreAbstractSimplicialComplex.map_addSingletonsMap_mem_relativeTopCycles`: the chain map sends
  relative top cycles to relative top cycles.
* `PreAbstractSimplicialComplex.relativeTopCyclesMap_injective`: for an injective vertex map the
  map is injective.
* `PreAbstractSimplicialComplex.relativeTopCyclesMap_id`,
  `PreAbstractSimplicialComplex.relativeTopCyclesMap_comp`: the functor laws.
* `PreAbstractSimplicialComplex.toFinsetFinsupp_relativeTopCyclesMap_apply`: for `f` strictly
  increasing on each face of `K`, the map on functions on finite sets of vertices.
* `PreAbstractSimplicialComplex.relativeMap_relativeTopCyclesToRelativeChain`: the classes of
  relative top cycles as relative chains are natural.
* `PreAbstractSimplicialComplex.relativeTopCyclesEquivHomology_relativeTopCyclesMap`: the
  identification with top-degree relative homology carries `relativeTopCyclesMap` to the map in
  homology of `TauCeti.relativeOrderedSimplicialChainComplexSimplicialMap`.
* `PreAbstractSimplicialComplex.relativeTopCyclesAddEquiv_relativeTopCyclesMap`: the map commutes
  with a change of coefficients.
* `relativeOrderedSimplicialHomologyIsoSingularHomology_relativeTopCyclesMap` and
  `homologyMap_relativeAffineSingularChainMap_relativeTopCyclesMap`, in the namespace
  `PreAbstractSimplicialComplex`: the singular class, and the class of the affine singular chain,
  of the image of a relative top cycle is the image of that of the cycle under the map of pairs of
  polyhedra of `g`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2,
  where the orientation modules of the strata of a cell are relative top cycles of subcomplexes.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.OrderedSimplicialChain

universe u v

namespace PreAbstractSimplicialComplex

section Map

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {K : PreAbstractSimplicialComplex ι}
  {K' : PreAbstractSimplicialComplex κ} {f : ι → κ} {R : Type*} [Ring R] {k : ℕ}

/-- If a vertex map `f` sends the faces of `K` to faces of `K'`, and the faces of the boundary
subcomplex of `K` to faces of the boundary subcomplex of `K'`, then the chain map of
`addSingletonsMap f hK` sends relative top cycles of `K` to relative top cycles of `K'`. -/
theorem map_addSingletonsMap_mem_relativeTopCycles (hK : K.map f ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map f ≤ K'.pseudomanifoldBoundary k)
    {z : OrderedSimplicialChain (addSingletons ι K) R k} (hz : z ∈ K.relativeTopCycles R k) :
    OrderedSimplicialChain.map R (addSingletonsMap f hK) k z ∈ K'.relativeTopCycles R k := by
  have hK' : K.map (addSingletonsMap f hK) ≤ K' := by rwa [coe_addSingletonsMap]
  have hB' : (K.pseudomanifoldBoundary k).map (addSingletonsMap f hK) ≤
      K'.pseudomanifoldBoundary k := by rwa [coe_addSingletonsMap]
  cases k with
  | zero =>
    rw [relativeTopCycles_zero] at hz ⊢
    exact map_mem_supportedOn _ hK' hz
  | succ n =>
    rw [relativeTopCycles_succ, Submodule.mem_inf, Submodule.mem_comap] at hz ⊢
    refine ⟨map_mem_supportedOn _ hK' hz.1, ?_⟩
    rw [← LinearMap.comp_apply, boundary_comp_map, LinearMap.comp_apply]
    exact map_mem_supportedOn _ hB' hz.2

variable (R) in
/-- The linear map from the relative top cycles of `K` to those of `K'` given by the chain map
of `addSingletonsMap f hK`, for a vertex map `f` sending the faces of `K` to faces of `K'` and
the faces of the boundary subcomplex of `K` to faces of that of `K'`. -/
def relativeTopCyclesMap (hK : K.map f ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map f ≤ K'.pseudomanifoldBoundary k) :
    K.relativeTopCycles R k →ₗ[R] K'.relativeTopCycles R k :=
  (OrderedSimplicialChain.map R (addSingletonsMap f hK) k).restrict fun _ ↦
    map_addSingletonsMap_mem_relativeTopCycles hK hB

/-- The underlying chain of the image of a relative top cycle under `relativeTopCyclesMap` is its
image under the chain map of `addSingletonsMap f hK`. -/
@[simp]
theorem coe_relativeTopCyclesMap_apply (hK : K.map f ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map f ≤ K'.pseudomanifoldBoundary k)
    (z : K.relativeTopCycles R k) :
    (relativeTopCyclesMap R hK hB z : OrderedSimplicialChain (addSingletons κ K') R k) =
      OrderedSimplicialChain.map R (addSingletonsMap f hK) k z :=
  (rfl)

/-- For an injective vertex map `f`, `relativeTopCyclesMap` is injective. -/
theorem relativeTopCyclesMap_injective (hf : Function.Injective f) (hK : K.map f ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map f ≤ K'.pseudomanifoldBoundary k) :
    Function.Injective (relativeTopCyclesMap R hK hB) :=
  fun _ _ h ↦ Subtype.ext <| map_injective_of_injective R k (addSingletonsMap_injective hf hK) <| by
    simpa only [coe_relativeTopCyclesMap_apply] using congrArg Subtype.val h

/-- For a vertex map `f` that is strictly increasing on each face of `K`, on functions on finite
sets of vertices, `relativeTopCyclesMap` keeps the coefficient of each simplex and moves its
vertex set by `f`. -/
theorem toFinsetFinsupp_relativeTopCyclesMap_apply (hf : ∀ σ ∈ K, StrictMonoOn f (↑σ : Set ι))
    (hK : K.map f ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map f ≤ K'.pseudomanifoldBoundary k)
    (z : K.relativeTopCycles R k) :
    toFinsetFinsupp R k
        (relativeTopCyclesMap R hK hB z : OrderedSimplicialChain (addSingletons κ K') R k) =
      Finsupp.mapDomain (Finset.image f)
        (toFinsetFinsupp R k (z : OrderedSimplicialChain (addSingletons ι K) R k)) := by
  rw [coe_relativeTopCyclesMap_apply, toFinsetFinsupp_map_of_strictMonoOn R _ ?_,
    coe_addSingletonsMap]
  intro σ hσ
  rw [coe_addSingletonsMap]
  rcases (mem_addSingletons K).mp hσ with hσ | ⟨v, rfl⟩
  · exact hf σ hσ
  · simp

/-- `relativeTopCyclesMap` of the identity vertex map is the identity. -/
@[simp]
theorem relativeTopCyclesMap_id (hK : K.map id ≤ K)
    (hB : (K.pseudomanifoldBoundary k).map id ≤ K.pseudomanifoldBoundary k) :
    relativeTopCyclesMap R hK hB = LinearMap.id := by
  ext z : 2
  rw [coe_relativeTopCyclesMap_apply, addSingletonsMap_id, OrderedSimplicialChain.map_id,
    LinearMap.id_apply, LinearMap.id_apply]

/-- `relativeTopCyclesMap` of a composite of vertex maps is the composite of the maps. -/
theorem relativeTopCyclesMap_comp {τ : Type*} [LinearOrder τ]
    {K'' : PreAbstractSimplicialComplex τ} {f' : κ → τ} (hK : K.map f ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map f ≤ K'.pseudomanifoldBoundary k)
    (hK' : K'.map f' ≤ K'')
    (hB' : (K'.pseudomanifoldBoundary k).map f' ≤ K''.pseudomanifoldBoundary k)
    (hKc : K.map (f' ∘ f) ≤ K'')
    (hBc : (K.pseudomanifoldBoundary k).map (f' ∘ f) ≤ K''.pseudomanifoldBoundary k) :
    relativeTopCyclesMap R hKc hBc =
      relativeTopCyclesMap R hK' hB' ∘ₗ relativeTopCyclesMap R hK hB := by
  ext z : 2
  simp only [LinearMap.comp_apply, coe_relativeTopCyclesMap_apply]
  rw [← LinearMap.comp_apply, ← OrderedSimplicialChain.map_comp,
    addSingletonsMap_comp hK hK' hKc]

/-- `relativeTopCyclesMap` commutes with the change of coefficients along a ring isomorphism
`e : R ≃+* S`. -/
theorem relativeTopCyclesAddEquiv_relativeTopCyclesMap {S : Type*} [Ring S] (e : R ≃+* S)
    (hK : K.map f ≤ K') (hB : (K.pseudomanifoldBoundary k).map f ≤ K'.pseudomanifoldBoundary k)
    (z : K.relativeTopCycles R k) :
    K'.relativeTopCyclesAddEquiv e k (relativeTopCyclesMap R hK hB z) =
      relativeTopCyclesMap S hK hB (K.relativeTopCyclesAddEquiv e k z) :=
  Subtype.ext <| by
    rw [coe_relativeTopCyclesAddEquiv_apply, coe_relativeTopCyclesMap_apply,
      coe_relativeTopCyclesMap_apply, coe_relativeTopCyclesAddEquiv_apply]
    exact (map_mapRange _ (e : R →+* S) k _).symm

end Map

section Homology

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : PreAbstractSimplicialComplex ι}
  {K' : PreAbstractSimplicialComplex κ} {A : AbstractSimplicialComplex ι}
  {A' : AbstractSimplicialComplex κ}
  {g : SimplicialMap A.toPreAbstractSimplicialComplex A'.toPreAbstractSimplicialComplex}
  {R : Type v} [Ring R] {k : ℕ}

/-- For a simplicial map `g : A → A'` of ambient complexes, the class as a relative chain of the
image of a relative top cycle under `relativeTopCyclesMap` is the image of its class under the
induced map of relative chains. -/
theorem relativeMap_relativeTopCyclesToRelativeChain (hKA : K ≤ A.toPreAbstractSimplicialComplex)
    (hKA' : K' ≤ A'.toPreAbstractSimplicialComplex) (hK : K.map g ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map g ≤ K'.pseudomanifoldBoundary k)
    (z : K.relativeTopCycles R k) :
    relativeMap g hK hB k (relativeTopCyclesToRelativeChain hKA k z) =
      relativeTopCyclesToRelativeChain hKA' k (relativeTopCyclesMap R hK hB z) := by
  rw [relativeTopCyclesToRelativeChain_apply, relativeTopCyclesToRelativeChain_apply,
    relativeMap_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  simp only [coe_mapOn_apply, coe_relativeTopCyclesMap_apply]
  rw [← LinearMap.comp_apply, ← OrderedSimplicialChain.map_comp, ← LinearMap.comp_apply,
    ← OrderedSimplicialChain.map_comp]
  congr 2
  exact DFunLike.coe_injective (by simp)

/-- The identification of relative top cycles with top-degree relative homology is natural: for
a simplicial map `g : A → A'` of ambient complexes sending the faces of `K` to faces of `K'` and
the faces of the boundary subcomplex of `K` to faces of that of `K'`, it carries
`relativeTopCyclesMap` to the map in degree `k` of the homology of the induced chain map of
relative chains. -/
theorem relativeTopCyclesEquivHomology_relativeTopCyclesMap
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) (hKA' : K' ≤ A'.toPreAbstractSimplicialComplex)
    (hk : ∀ σ ∈ K, σ.card ≤ k + 1) (hk' : ∀ σ ∈ K', σ.card ≤ k + 1) (hK : K.map g ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map g ≤ K'.pseudomanifoldBoundary k)
    (z : K.relativeTopCycles R k) :
    relativeTopCyclesEquivHomology hKA' hk' (relativeTopCyclesMap R hK hB z) =
      HomologicalComplex.homologyMap (relativeOrderedSimplicialChainComplexSimplicialMap R g hK hB)
        k (relativeTopCyclesEquivHomology hKA hk z) := by
  have hz := d_relativeTopCyclesToRelativeChain hKA ((ComplexShape.down ℕ).next k) z
  rw [← homologyπ_eq_relativeTopCyclesEquivHomology hKA hk
    (HomologicalComplex.iCycles_moduleCatCyclesMk (hm := rfl) (hx := hz)),
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine (homologyπ_eq_relativeTopCyclesEquivHomology hKA' hk' ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk,
    ← relativeMap_relativeTopCyclesToRelativeChain hKA,
    relativeOrderedSimplicialChainComplexSimplicialMap_f, ModuleCat.ofHom_apply]

end Homology

section SingularHomology

open AbstractSimplicialComplex

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : PreAbstractSimplicialComplex ι}
  {K' : PreAbstractSimplicialComplex κ} {A : AbstractSimplicialComplex ι}
  {A' : AbstractSimplicialComplex κ}
  {g : SimplicialMap A.toPreAbstractSimplicialComplex A'.toPreAbstractSimplicialComplex}
  {R : Type*} [Ring R] {S : Type u} [Ring S] {k : ℕ}

/-- **The singular class of the image of a relative top cycle.** Read a relative top cycle in
singular homology by moving it to top-degree relative homology (`relativeTopCyclesEquivHomology`)
and then along `TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology`. Let `g : A → A'` be
a simplicial map of ambient complexes sending the faces of `K` to faces of `K'` and the faces of
the boundary subcomplex of `K` to faces of that of `K'`, and `e : R ≃+* S` a ring isomorphism.
For a relative top cycle `z` of `K` with coefficients in `R`, the singular class of
`relativeTopCyclesMap R hK hB z`, with coefficients moved to `S` by `e`, is the image of that of
`z` under the map of relative singular homology of the map of pairs of polyhedra of `g`. -/
theorem relativeOrderedSimplicialHomologyIsoSingularHomology_relativeTopCyclesMap
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) (hKA' : K' ≤ A'.toPreAbstractSimplicialComplex)
    (hk : ∀ σ ∈ K, σ.card ≤ k + 1) (hk' : ∀ σ ∈ K', σ.card ≤ k + 1) (hK : K.map g ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map g ≤ K'.pseudomanifoldBoundary k) (e : R ≃+* S)
    (z : K.relativeTopCycles R k) :
    (relativeOrderedSimplicialHomologyIsoSingularHomology A' S
        (K'.pseudomanifoldBoundary_le k) k).hom
        (relativeTopCyclesEquivHomology hKA' hk'
          (K'.relativeTopCyclesAddEquiv e k (relativeTopCyclesMap R hK hB z))) =
      TopPair.singularHomologyMap
        (realizationPolyhedronPairMap g (K.pseudomanifoldBoundary_le k)
          (K'.pseudomanifoldBoundary_le k) hK hB) (ModuleCat.of S S) k
        ((relativeOrderedSimplicialHomologyIsoSingularHomology A S
          (K.pseudomanifoldBoundary_le k) k).hom
          (relativeTopCyclesEquivHomology hKA hk (K.relativeTopCyclesAddEquiv e k z))) := by
  rw [relativeTopCyclesAddEquiv_relativeTopCyclesMap,
    relativeTopCyclesEquivHomology_relativeTopCyclesMap hKA hKA' hk hk' hK hB]
  exact ConcreteCategory.congr_hom
    (relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality S g
      (K.pseudomanifoldBoundary_le k) (K'.pseudomanifoldBoundary_le k) hK hB k) _

/-- The affine form of
`relativeOrderedSimplicialHomologyIsoSingularHomology_relativeTopCyclesMap`: the class of the
affine singular chain (`TauCeti.relativeAffineSingularChainMap`) of
`relativeTopCyclesMap R hK hB z`, with coefficients moved from `R` to `S` by `e`, is the image of
that of `z` under the map of relative singular homology of the map of pairs of polyhedra of
`g`. -/
theorem homologyMap_relativeAffineSingularChainMap_relativeTopCyclesMap
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) (hKA' : K' ≤ A'.toPreAbstractSimplicialComplex)
    (hk : ∀ σ ∈ K, σ.card ≤ k + 1) (hk' : ∀ σ ∈ K', σ.card ≤ k + 1) (hK : K.map g ≤ K')
    (hB : (K.pseudomanifoldBoundary k).map g ≤ K'.pseudomanifoldBoundary k) (e : R ≃+* S)
    (z : K.relativeTopCycles R k) :
    HomologicalComplex.homologyMap
        (relativeAffineSingularChainMap S (K'.pseudomanifoldBoundary_le k)) k
        (relativeTopCyclesEquivHomology hKA' hk'
          (K'.relativeTopCyclesAddEquiv e k (relativeTopCyclesMap R hK hB z))) =
      TopPair.singularHomologyMap
        (realizationPolyhedronPairMap g (K.pseudomanifoldBoundary_le k)
          (K'.pseudomanifoldBoundary_le k) hK hB) (ModuleCat.of S S) k
        (HomologicalComplex.homologyMap
          (relativeAffineSingularChainMap S (K.pseudomanifoldBoundary_le k)) k
          (relativeTopCyclesEquivHomology hKA hk (K.relativeTopCyclesAddEquiv e k z))) := by
  rw [← relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap,
    ← relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap]
  exact relativeOrderedSimplicialHomologyIsoSingularHomology_relativeTopCyclesMap
    hKA hKA' hk hk' hK hB e z

end SingularHomology

end PreAbstractSimplicialComplex

end
