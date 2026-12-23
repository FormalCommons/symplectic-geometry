/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumComplexChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumVertexMap
public import SymplecticGeometry.AlgebraicTopology.ChainModel.RetriangulationFundamentalChain
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumComplexClass
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.SubdivisionOrientation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.CarrierApproximation

/-!
# The fundamental chain for a compatible retriangulation is the induced chain

Let `r` be a retriangulation of the triangulation of a cell `X` that is compatible with the
strata (`hr : X.IsCompatible r`), `s` a stratum of dimension `n + 1`, `K = X.stratumComplex s`
its stratum complex and `L = r.complex.restrictConvexHull K.space` the finite subdivision of `K`
formed by the simplices of `r` in the closed stratum of `s`. For `z : X.orientation s`, the chain
`SymplecticGeometry.PLCell.stratumComplexChain s z` is a relative top cycle of the vertex scheme
of `K`, and `Geometry.SimplicialComplex.subdivisionChain K L` carries it to a chain of the vertex
scheme of `L`. This file shows that, read as functions on finite sets of vertices, the fundamental
chain of `z` for `r` (`SymplecticGeometry.PLCell.IsCompatible.fundamentalChain`) is that induced
chain with each vertex of `L` read as a vertex of `r` through
`SymplecticGeometry.PLCell.stratumVertexMap r s`. The vertices of `K` are ordered by
`SymplecticGeometry.PLCell.stratumComplexVerticesLinearOrder` and those of `L` by
`SymplecticGeometry.PLCell.stratumVerticesLinearOrder`, for which that vertex map is increasing.

The proof follows Pardon's: both chains have the orientation class of `z` in singular homology,
and the orientation module maps injectively to it. Let `w` be the induced chain, as a relative top
cycle of the vertex scheme of `L`. Its image in the orientation module of `s` in the cell
`hr.toPLCell` has the class of the affine chain of `w` pushed along the map of pairs of `L`
(`PLCell.IsCompatible.orientationEquivSingularHomology_stratumOrientationMap`). That map of pairs
factors through the subdivision (`PLCell.realizationPolyhedronPairHom_comp_subdivisionPairHom`),
which carries the class of `w` to that of the chain of `z`
(`Geometry.SimplicialComplex.IsSubdivision.singularHomologyMap_homologyMap_subdivisionChain`),
and the map of pairs of `K` sends that class to the class of `z`
(`PLCell.orientationEquivSingularHomology_stratumComplexChain`). The transport of `z` to
`hr.toPLCell` has the same class
(`IsCompatible.orientationEquivSingularHomology_isoToPLCell_orientationEquiv`), so it is the
image of `w`, and its fundamental chain is read on finite sets through
`PreAbstractSimplicialComplex.toFinsetFinsupp_relativeTopCyclesMap_apply`.

The theorem on induced chains is stated in degree `n + 1`, and the orientation module in degree
`X.dim s`. The statement below therefore takes a chain `c` of the vertex scheme of `K` in degree
`n + 1` with the same function on finite sets as the chain of `z`, and the steps that need both
degrees are proved at a variable degree `k` with `k = n + 1`.

## Main results

* `IsCompatible.toFinsetFinsupp_fundamentalChain_eq_mapDomain_subdivisionChain`: the
  fundamental chain for a compatible retriangulation, on finite sets of vertices, is the induced
  chain of the chain of `z` on the stratum complex.
* `IsCompatible.toFinsetFinsupp_fundamentalChain_apply_of_convexHull_subset`: its coefficient at
  a face of the stratum subcomplex of `r` with `X.dim s + 1` vertices is the coefficient of `z` at
  the face of the subcomplex of `s` whose convex hull contains it, times the sign
  `SymplecticGeometry.simplexSign` comparing the two lists of vertices in increasing order. It is
  read off the induced chain with `subdivisionChain_apply_of_convexHull_subset`.
* `IsCompatible.toFinsetFinsupp_fundamentalChain_apply_of_notMem`: it vanishes at every set of
  vertices that is not a face of the stratum subcomplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.4.
-/

public section

noncomputable section

universe u

open CategoryTheory AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  OrderedSimplicialChain Geometry.SimplicialComplex

namespace SymplecticGeometry

namespace PLCell

section Degree

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : Geometry.SimplicialComplex ℝ E} [LinearOrder K.vertices] [LinearOrder L.vertices] {n k : ℕ}

/-- The induced chain of a chain `c` of degree `n + 1` whose function on finite sets is that of a
relative top cycle in degree `k = n + 1` has the function of a relative top cycle in degree `k`. -/
private theorem exists_toFinsetFinsupp_eq_subdivisionChain (h : L.IsSubdivision K)
    (hL : L.faces.Finite) (hk : k = n + 1) (hK : K.IsPure k)
    (c : OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (c' : K.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ k)
    (hc' : toFinsetFinsupp ℤ k c'.val = toFinsetFinsupp ℤ (n + 1) c) :
    ∃ w : L.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ k,
      toFinsetFinsupp ℤ k w.val = toFinsetFinsupp ℤ (n + 1) (subdivisionChain K L hL c) := by
  subst hk
  obtain ⟨c', hm⟩ := c'
  obtain rfl : c' = c := toFinsetFinsupp_injective hc'
  exact ⟨⟨_, subdivisionChain_mem_relativeTopCycles h hK hL hm⟩, rfl⟩

/-- `IsSubdivision.singularHomologyMap_homologyMap_subdivisionChain` at a degree `k = n + 1`, for
relative top cycles in degree `k` given by their functions on finite sets. -/
private theorem singularHomologyMap_homologyMap_of_toFinsetFinsupp_eq {S : Type u} [Ring S]
    (e : ℤ ≃+* S) (h : L.IsSubdivision K) (hL : L.faces.Finite) (hk : k = n + 1)
    (hK : K.IsPure k) (ψ : C(Realization L.vertexScheme, Realization K.vertexScheme))
    (hψ : ∀ x, K.realizationToAmbient (ψ x) = L.realizationToAmbient x)
    (c : OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (c' : K.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ k)
    (hc' : toFinsetFinsupp ℤ k c'.val = toFinsetFinsupp ℤ (n + 1) c)
    (w : L.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ k)
    (hw : toFinsetFinsupp ℤ k w.val = toFinsetFinsupp ℤ (n + 1) (subdivisionChain K L hL c))
    (hcardL : ∀ σ ∈ L.vertexScheme.toPreAbstractSimplicialComplex, σ.card ≤ k + 1)
    (hcardK : ∀ σ ∈ K.vertexScheme.toPreAbstractSimplicialComplex, σ.card ≤ k + 1) :
    (TopPair.singularHomologyMap
        (h.realizationPolyhedronPairHom (locallyFinite_convexHull_of_finite hL) hK ψ hψ)
        (ModuleCat.of S S) k).hom
      ((HomologicalComplex.homologyMap
          (relativeAffineSingularChainMap S (pseudomanifoldBoundary_le _ k)) k).hom
        (relativeTopCyclesEquivHomology le_rfl hcardL (relativeTopCyclesAddEquiv _ e k w))) =
    (HomologicalComplex.homologyMap
        (relativeAffineSingularChainMap S (pseudomanifoldBoundary_le _ k)) k).hom
      (relativeTopCyclesEquivHomology le_rfl hcardK (relativeTopCyclesAddEquiv _ e k c')) := by
  subst hk
  obtain ⟨c', hm⟩ := c'
  obtain rfl : c' = c := toFinsetFinsupp_injective hc'
  obtain ⟨w, hwm⟩ := w
  obtain rfl : w = subdivisionChain K L hL c' := toFinsetFinsupp_injective hw
  exact h.singularHomologyMap_homologyMap_subdivisionChain e hK hL ψ hψ hm

end Degree

namespace IsCompatible

variable {X : PLCell.{u}} {r : X.triangulation.Retriangulation} (hr : X.IsCompatible r)

open OrderedTriangulation.Retriangulation in
/-- **The fundamental chain for a compatible retriangulation is the induced chain.** Let `r` be a
retriangulation compatible with the strata of a cell `X`, `s` a stratum of dimension `n + 1`,
`K` its stratum complex and `L` the complex of the simplices of `r` in the closed stratum of `s`,
with vertices ordered by `stratumComplexVerticesLinearOrder s` and `stratumVerticesLinearOrder r s`.
Let `c` be a chain of the vertex scheme of `K` in degree `n + 1` with the same function on finite
sets of vertices as `stratumComplexChain s z`. Then, on finite sets of vertices, the fundamental
chain of `z` for `r` is the induced chain `subdivisionChain K L _ c` with each vertex of `L` read
as a vertex of `r` through `stratumVertexMap r s`. The `Fintype` instance gives the coordinate
space the sup norm, for which `subdivisionChain` is stated. -/
theorem toFinsetFinsupp_fundamentalChain_eq_mapDomain_subdivisionChain
    [Fintype X.triangulation.ι] {s : X.Idx} {n : ℕ} (hn : X.dim s = n + 1) (z : X.orientation s)
    (c : OrderedSimplicialChain (addSingletons (X.stratumComplex s).vertices
      (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (hc : letI := stratumComplexVerticesLinearOrder s
      toFinsetFinsupp ℤ (n + 1) c = toFinsetFinsupp ℤ (X.dim s) (stratumComplexChain s z).val) :
    letI := stratumComplexVerticesLinearOrder s
    letI := stratumVerticesLinearOrder r s
    toFinsetFinsupp ℤ (X.dim s) (hr.fundamentalChain s z) =
      Finsupp.mapDomain (Finset.map ⟨stratumVertexMap r s, stratumVertexMap_injective r s⟩)
        (toFinsetFinsupp ℤ (n + 1) (subdivisionChain _ _
          (r.finite_faces.subset restrictConvexHull_le) c)) := by
  let := stratumComplexVerticesLinearOrder s
  let := stratumVerticesLinearOrder r s
  have h : (r.complex.restrictConvexHull (X.stratumComplex s).space).IsSubdivision
      (X.stratumComplex s) := (isCompatible_iff r).mp hr s
  have hL := r.finite_faces.subset (restrictConvexHull_le (K := r.complex)
    (B := (X.stratumComplex s).space))
  obtain ⟨w, hw⟩ := exists_toFinsetFinsupp_eq_subdivisionChain h hL hn (isPure_stratumComplex s)
    c (stratumComplexChain s z) hc.symm
  have : Finite (r.complex.restrictConvexHull (X.stratumComplex s).space).faces := hL.to_subtype
  have : Finite (X.stratumComplex s).faces := (finite_faces_stratumComplex s).to_subtype
  let ψ : C(Realization (r.complex.restrictConvexHull (X.stratumComplex s).space).vertexScheme,
      Realization (X.stratumComplex s).vertexScheme) :=
    (h.vertexSchemeRealizationHomeomorph (locallyFinite_of_finite _)
      (locallyFinite_of_finite _)).toContinuousMap
  have hψ : ∀ x, (X.stratumComplex s).realizationToAmbient (ψ x) =
      (r.complex.restrictConvexHull (X.stratumComplex s).space).realizationToAmbient x :=
    h.realizationToAmbient_vertexSchemeRealizationHomeomorph_apply _ _
  -- The image of `w` in the orientation module of `s` in `hr.toPLCell` is the transport of `z`,
  -- since both have the class of `z` in singular homology.
  have hclass : hr.toPLCell.orientationEquivSingularHomology s (hr.stratumOrientationMap s w) =
      hr.toPLCell.orientationEquivSingularHomology s
        (hr.isoToPLCell.orientationEquiv (t := s) (by simp) z) := by
    rw [hr.orientationEquivSingularHomology_stratumOrientationMap,
      hr.orientationEquivSingularHomology_isoToPLCell_orientationEquiv,
      orientationEquivSingularHomology_stratumComplexChain,
      ← realizationPolyhedronPairHom_comp_subdivisionPairHom h hL ψ hψ,
      TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      singularHomologyMap_homologyMap_of_toFinsetFinsupp_eq _ h hL hn _ ψ hψ c
        (stratumComplexChain s z) hc.symm w hw]
  have heq := (hr.toPLCell.orientationEquivSingularHomology s).injective hclass
  rw [fundamentalChain_apply, PLCell.toFinsetFinsupp_fundamentalChain (X := hr.toPLCell), ← heq,
    ← hw]
  refine (congrArg (toFinsetFinsupp ℤ (X.dim s))
    ((hr.coe_stratumOrientationMap_apply s w).trans
      (coe_relativeTopCyclesMap_apply _ _ w).symm)).trans
    ((toFinsetFinsupp_relativeTopCyclesMap_apply
      (fun _ _ _ _ _ _ hvw => strictMono_stratumVertexMap r s hvw)
      (map_stratumVertexMap_vertexScheme r s).le
      (map_stratumVertexMap_pseudomanifoldBoundary r s _).le w).trans ?_)
  congr 1
  funext σ
  rw [Finset.map_eq_image]
  -- The two images differ only in the instance `DecidableEq (Vertex r.complex)` they use.
  congr


/-- A face `σ` of the subcomplex of `s` with `n + 2` vertices, as an `(n + 1)`-cell of the vertex
scheme of the stratum complex: its vertex set is the set of points `Pi.single v 1`, `v ∈ σ`, and
for the order `stratumComplexVerticesLinearOrder s` its vertices in increasing order are these
points, listed in the increasing order of `σ`. -/
private theorem exists_realizationCell_stratumComplex {s : X.Idx} {n : ℕ}
    {σ : Finset X.triangulation.ι} (hσ : σ ∈ X.subcomplex s) (hσc : σ.card = n + 2) :
    letI := stratumComplexVerticesLinearOrder s
    ∃ S : RealizationCell (addSingletons (X.stratumComplex s).vertices
        (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      S.val.val.map (Function.Embedding.subtype (· ∈ (X.stratumComplex s).vertices)) =
          σ.map ⟨fun v => Pi.single v (1 : ℝ), Pi.single_left_injective one_ne_zero⟩ ∧
        ∀ i, (S.vertexEmbedding i : X.triangulation.ι → ℝ) =
          Pi.single (σ.orderEmbOfFin hσc i) 1 := by
  classical
  let := stratumComplexVerticesLinearOrder s
  let σ₀ : Finset (X.subcomplex s).vertices := σ.subtype (· ∈ (X.subcomplex s).vertices)
  have hσ₀ : σ₀.map (Function.Embedding.subtype _) = σ :=
    Finset.subtype_map_of_mem fun _ hv => coe_subset_vertices hσ hv
  have hσ₀c : σ₀.card = n + 2 := by
    rw [← Finset.card_map (Function.Embedding.subtype _), hσ₀, hσc]
  let σ' : Finset (X.stratumComplex s).vertices :=
    σ₀.map (stratumComplexVerticesEquiv s).toEmbedding
  have hσ' : σ' ∈ (X.stratumComplex s).vertexScheme.toPreAbstractSimplicialComplex := by
    rw [← map_stratumComplexVerticesEquiv_restrict s, mem_map_iff]
    refine ⟨σ₀, ?_, by simp only [σ', Finset.map_eq_image]; congr!⟩
    rw [mem_restrict_iff_map, hσ₀]
    exact hσ
  have hσ'c : σ'.card = n + 2 := by rw [Finset.card_map, hσ₀c]
  refine ⟨⟨⟨σ', (mem_addSingletons _).mpr (Or.inl hσ')⟩, hσ'c⟩, ?_, fun i => ?_⟩
  · rw [← hσ₀, Finset.map_map, Finset.map_map]
    exact congrArg (fun f => Finset.map f σ₀)
      (Function.Embedding.ext fun v => coe_stratumComplexVerticesEquiv_apply s v)
  · -- The bijection `stratumComplexVerticesEquiv s` and the inclusion of the vertices of the
    -- subcomplex of `s` are increasing, so they carry increasing enumerations to each other.
    have hσi : ⇑(σ.orderEmbOfFin hσc) =
        fun i => (σ₀.orderEmbOfFin hσ₀c i : X.triangulation.ι) :=
      (Finset.orderEmbOfFin_unique hσc
        (fun i => Finset.mem_subtype.mp (Finset.orderEmbOfFin_mem ..))
        fun _ _ hij => Subtype.coe_lt_coe.mpr ((σ₀.orderEmbOfFin hσ₀c).strictMono hij)).symm
    rw [hσi, RealizationCell.coe_vertexEmbedding]
    exact (congrArg Subtype.val (Finset.orderEmbOfFin_map_of_strictMonoOn
      (fun _ _ _ _ h => strictMono_stratumComplexVerticesEquiv s h) hσ'c i)).trans
      (coe_stratumComplexVerticesEquiv_apply s _)

open OrderedTriangulation.Retriangulation in
/-- **The coefficients of the fundamental chain for a compatible retriangulation.** Let `s` be a
stratum of dimension `n + 1`, `t` a face of the stratum subcomplex of `r` at `s` with `n + 2`
vertices, and `σ` a face of the subcomplex of `s` with `n + 2` vertices such that the convex hull
of the points of `t` lies in that of the points `Pi.single v 1`, `v ∈ σ`. Then the coefficient of
`t` in the fundamental chain of `z` for `r` is the coefficient of `σ` in `z` times the sign
`simplexSign` comparing the points of `t` with the points `Pi.single v 1`, `v ∈ σ`, each listed
in increasing order of the vertices. -/
theorem toFinsetFinsupp_fundamentalChain_apply_of_convexHull_subset {s : X.Idx} {n : ℕ}
    (hn : X.dim s = n + 1) (z : X.orientation s) {t : Finset (Vertex r.complex)}
    (ht : t ∈ stratumSubcomplex r s) (htc : t.card = n + 2) {σ : Finset X.triangulation.ι}
    (hσ : σ ∈ X.subcomplex s) (hσc : σ.card = n + 2)
    (hts : convexHull ℝ (t.map ⟨Vertex.val, Vertex.val_injective⟩ : Set (X.triangulation.ι → ℝ)) ⊆
      convexHull ℝ (σ.map ⟨fun v => Pi.single v (1 : ℝ), Pi.single_left_injective one_ne_zero⟩ :
        Set (X.triangulation.ι → ℝ))) :
    toFinsetFinsupp ℤ (X.dim s) (hr.fundamentalChain s z) t =
      toFinsetFinsupp ℤ (X.dim s) z.val σ *
        simplexSign ℝ (fun i => (t.orderEmbOfFin htc i).val)
          (fun i => (Pi.single (σ.orderEmbOfFin hσc i) 1 : X.triangulation.ι → ℝ)) := by
  classical
  have := Fintype.ofFinite X.triangulation.ι
  let := stratumComplexVerticesLinearOrder s
  let := stratumVerticesLinearOrder r s
  let K := X.stratumComplex s
  let L := r.complex.restrictConvexHull K.space
  let c : OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1) :=
    LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ) hn (stratumComplexChain s z).val
  have hc : toFinsetFinsupp ℤ (n + 1) c =
      toFinsetFinsupp ℤ (X.dim s) (stratumComplexChain s z).val :=
    toFinsetFinsupp_cast hn _
  rw [hr.toFinsetFinsupp_fundamentalChain_eq_mapDomain_subdivisionChain hn z c hc]
  -- Lift `t` to a face `t'` of the vertex scheme of `L`, and then to a cell `T`.
  obtain ⟨t', ht', htt'⟩ := (map_stratumVertexMap_vertexScheme r s).symm ▸ ht
  obtain rfl : t = t'.map ⟨stratumVertexMap r s, stratumVertexMap_injective r s⟩ := by
    rw [← htt', Finset.map_eq_image, Function.Embedding.coeFn_mk]
  refine (Finsupp.mapDomain_apply_of_injective (Finset.map_injective _) _ t').trans ?_
  have ht'c : t'.card = n + 2 := by rwa [Finset.card_map] at htc
  let T : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1) := ⟨⟨t', (mem_addSingletons _).mpr (Or.inl ht')⟩, ht'c⟩
  have hT : t'.map (Function.Embedding.subtype (· ∈ L.vertices)) =
      (t'.map ⟨stratumVertexMap r s, stratumVertexMap_injective r s⟩).map
        ⟨Vertex.val, Vertex.val_injective⟩ := by
    rw [Finset.map_map]
    exact congrArg (fun f => Finset.map f t')
      (Function.Embedding.ext fun v => (stratumVertexMap_apply_val r s v).symm)
  obtain ⟨S, hS, hSv⟩ := exists_realizationCell_stratumComplex (n := n) hσ hσc
  -- The coefficient of the induced chain at `T`, read off through `S`.
  refine ((toFinsetFinsupp_apply_val (subdivisionChain K L
    (r.finite_faces.subset restrictConvexHull_le) c) T).trans ?_)
  rw [subdivisionChain_apply_of_convexHull_subset _ c T S (by rw [hT, hS]; exact hts)]
  congr 1
  · -- The coefficient of the chain of `z` on the stratum complex at `S` is that of `z` at `σ`.
    rw [← toFinsetFinsupp_apply_val, hc]
    have h := congrArg (fun f => f (S.val.val.map (Function.Embedding.subtype _)))
      (toFinsetFinsupp_stratumComplexChain_apply s z)
    rwa [Finsupp.mapDomain_apply_of_injective (Finset.map_injective _), hS,
      Finsupp.mapDomain_apply_of_injective (Finset.map_injective _)] at h
  · refine congrArg Units.val <| congrArg₂ (simplexSign ℝ (ι := Fin (n + 2))
      (P := X.triangulation.ι → ℝ)) (funext fun i => ?_) (funext fun i => ?_)
    · -- `stratumVertexMap r s` is increasing, and the vertex set of `T` is `t'`.
      rw [Finset.orderEmbOfFin_map_of_strictMonoOn
        (fun _ _ _ _ h => strictMono_stratumVertexMap r s h), RealizationCell.coe_vertexEmbedding]
      exact (stratumVertexMap_apply_val r s _).symm
    · exact hSv i

/-- The fundamental chain of `z` for a compatible retriangulation `r` vanishes, as a function on
finite sets of vertices of `r`, at every set that is not a face of the stratum subcomplex of `r`
at `s`. -/
theorem toFinsetFinsupp_fundamentalChain_apply_of_notMem (s : X.Idx) (z : X.orientation s)
    {t : Finset (OrderedTriangulation.Retriangulation.Vertex r.complex)}
    (ht : t ∉ stratumSubcomplex r s) :
    toFinsetFinsupp ℤ (X.dim s) (hr.fundamentalChain s z) t = 0 :=
  toFinsetFinsupp_apply_eq_zero_of_mem_supportedOn (hr.fundamentalChain_mem_supportedOn s z) ht

end IsCompatible

end PLCell

end SymplecticGeometry

end
