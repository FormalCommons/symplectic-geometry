/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Simplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.RetriangulationFundamentalChain
public import SymplecticGeometry.LinearAlgebra.AffineSpace.SimplexSign
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.FundamentalChainSubdivision
import SymplecticGeometry.AlgebraicTopology.Singular.Subdivision.SimplexSign
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.LinearAlgebra.ExtendByZero

/-!
# The fundamental chain of a subdivided cell

This file computes the fundamental chain of a stratum `s` of the barycentric subdivision
`X.subdivision` of a cell `X`, at an orientation `z` of `s` carried along `PLCell.subdivisionIso`.
As a function on finite sets of vertices, it is the sum, over the faces `σ` with `X.dim s + 1`
vertices of the subcomplex of `s` and the permutations `π` of `Fin (X.dim s + 1)`, of `sign π`
times the coefficient of `σ` in `z` at the flag simplex `PLCell.flagSimplex _ _ π` of `(σ, π)`.
For the top stratum of the standard `n`-simplex and its standard orientation
`PLCell.stdSimplexOrientation ⊤`, this is the sum over `π` of `sign π` at the top simplex
`PLCell.simplexFlag π`.

The subdivision is the cell triangulated by the retriangulation `X.subdivisionRetriangulation`,
so its fundamental chain is the fundamental chain for that retriangulation
(`OrderedTriangulation.Retriangulation.fundamentalChain`). At a top simplex of the subdivided
stratum, which is a flag simplex (`PLCell.exists_flagSimplex_eq`), that chain has the coefficient
of `σ` in `z` times the sign `simplexSign` comparing the vertices of the flag simplex with the
standard basis vectors of the vertices of `σ`, by
`OrderedTriangulation.Retriangulation.toFinsetFinsupp_fundamentalChain_apply_of_convexHull_subset`.
The vertices of the flag simplex, in increasing order, are the images of the weights of Tau Ceti's
`TauCeti.BarycentricSubdivision.vertex π k` under extension by zero along the vertices of `σ`
(`PLCell.orderEmbOfFin_flagSimplex`, `PLCell.flagVertex_val`), an injective linear map, so the
sign is `sign π` (`TauCeti.BarycentricSubdivision.simplexSign_weights_vertex_single`, read
through that map with `SymplecticGeometry.simplexSign_map`). Elsewhere the chain vanishes. A
stratum of dimension `0` is a single vertex, and there
`OrderedTriangulation.Retriangulation.toFinsetFinsupp_fundamentalChain_of_dim_eq_zero` gives the
chain.

## Main results

* `SymplecticGeometry.PLCell.simplexSign_flagSimplex`: the sign comparing the vertices of the flag
  simplex of `(σ, π)`, in increasing order, with the standard basis vectors of the vertices of `σ`
  is `sign π`; `SymplecticGeometry.PLCell.simplexSign_simplexFlag` is the case of the standard
  simplex.
* `PLCell.toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain_flagSimplex`:
  the coefficient of the flag simplex of `(σ, π)` in the fundamental chain of `z` for
  `X.subdivisionRetriangulation` is `sign π` times the coefficient of `σ` in `z`.
* `SymplecticGeometry.PLCell.subdivision_fundamentalChain_orientationEquiv`: the fundamental chain
  of `X.subdivision` at an orientation carried along `subdivisionIso` is the fundamental chain of
  that orientation for `X.subdivisionRetriangulation`.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_subdivision_fundamentalChain_flagSimplex` and
  `SymplecticGeometry.PLCell.toFinsetFinsupp_subdivision_fundamentalChain_orientationEquiv`: the
  coefficient at the flag simplex of `(σ, π)` of the fundamental chain of `s` in `X.subdivision`,
  at `z` carried along `subdivisionIso`, is `sign π` times the coefficient of `σ` in `z`, and that
  chain is the sum of these terms;
  `SymplecticGeometry.PLCell.cast_subdivision_fundamentalChain_orientationEquiv` writes that chain,
  moved to the degree `X.dim s`, as an ordered chain: the sum over the cells `c` of the
  fundamental chain of `z` and the permutations `π` of `sign π` times the coefficient of `c`
  at the cell of the flag `(c, π)`.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain` and
  `SymplecticGeometry.PLCell.toFinsetFinsupp_subdivision_fundamentalChain`: for the top stratum of
  the standard simplex and its standard orientation, both chains are
  `∑ π, Finsupp.single (simplexFlag π) (sign π)`;
  `SymplecticGeometry.PLCell.toFinsetFinsupp_subdivision_fundamentalChain_simplexFlag` gives the
  coefficient `sign π` at `simplexFlag π`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the barycentric subdivision in the proof
  of Proposition 2.21.
-/

public section

noncomputable section

open AbstractSimplicialComplex TauCeti OrderedSimplicialChain

namespace SymplecticGeometry

namespace PLCell

universe u

/-! ### The coefficient of a flag simplex -/

section Flag

variable {X : PLCell.{u}} {d : ℕ} {σ : Finset X.triangulation.ι}

/-- **The sign of a flag simplex.** The sign comparing the vertices of the flag simplex of
`(σ, π)`, in increasing order, with the standard basis vectors `Pi.single v 1` of the vertices `v`
of `σ`, in increasing order, is the sign of `π`. -/
theorem simplexSign_flagSimplex (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) :
    simplexSign ℝ
        (fun k => ((flagSimplex hσ hσc π).orderEmbOfFin (card_flagSimplex hσ hσc π) k).val)
        (fun i => (Pi.single (σ.orderEmbOfFin hσc i) 1 : X.triangulation.ι → ℝ)) =
      Equiv.Perm.sign π := by
  classical
  -- Extension by zero along the vertices of `σ` carries the barycentric subdivision of the
  -- standard simplex of `Fin (d + 1) → ℝ` onto the flag simplices of `σ`.
  let f := (Function.ExtendByZero.linearMap ℝ ℝ (σ.orderEmbOfFin hσc)).toAffineMap
  have hv : (fun k => ((flagSimplex hσ hσc π).orderEmbOfFin (card_flagSimplex hσ hσc π) k).val) =
      f ∘ fun k => ⇑(BarycentricSubdivision.vertex π k).weights :=
    funext fun k => funext fun j => by
      rw [Function.comp_apply, LinearMap.coe_toAffineMap, Function.ExtendByZero.linearMap_apply,
        orderEmbOfFin_flagSimplex, flagVertex_val, Convexity.StdSimplex.weights_map,
        Finsupp.coe_mapDomain_eq_extend (σ.orderEmbOfFin hσc).injective]
  have hq : (fun i => (Pi.single (σ.orderEmbOfFin hσc i) 1 : X.triangulation.ι → ℝ)) =
      f ∘ fun i => (Pi.single i 1 : Fin (d + 1) → ℝ) := funext fun i => by
    rw [Function.comp_apply, LinearMap.coe_toAffineMap,
      Function.ExtendByZero.linearMap_single ℝ (σ.orderEmbOfFin hσc).injective]
  rw [hv, hq, simplexSign_map _
      (Function.ExtendByZero.linearMap_injective ℝ (M := ℝ) (σ.orderEmbOfFin hσc).injective),
    BarycentricSubdivision.simplexSign_weights_vertex_single]

open OrderedTriangulation.Retriangulation in
/-- **The coefficient of a flag simplex for the retriangulation by the barycentric
subdivision.** Let `z` be an orientation of a stratum `s` of a cell `X` of dimension `d`, `σ` a
face of the subcomplex of `s` with `d + 1` vertices, and `π` a permutation of `Fin (d + 1)`. The
coefficient of the flag simplex of `(σ, π)` in the fundamental chain of `z` for the
retriangulation `X.subdivisionRetriangulation` is `sign π` times the coefficient of `σ` in `z`.
The dimension is a number `d` equal to `X.dim s`, so that the statement applies where `X.dim s`
is a number only up to a proof, as for the standard simplex. -/
theorem toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain_flagSimplex
    {s : X.Idx} (z : X.orientation s) (hd : X.dim s = d) (hσs : σ ∈ X.subcomplex s)
    (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1))) :
    toFinsetFinsupp ℤ (X.dim s) (X.subdivisionRetriangulation.fundamentalChain s z)
        (flagSimplex (X.subcomplex_le s hσs) hσc π) =
      Equiv.Perm.sign π * toFinsetFinsupp ℤ (X.dim s) z.val σ := by
  classical
  cases d with
  | zero =>
    -- The stratum is a single vertex `v`, and the flag simplex is the vertex of `X.subdivision`
    -- at it.
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hσc
    obtain rfl : π = 1 := Subsingleton.elim (α := Equiv.Perm (Fin 1)) _ _
    have hw : Geometry.SimplicialComplex.Vertex.val (flagVertex (X.subcomplex_le s hσs) hσc 1 0) =
        Pi.single v 1 := by
      funext j
      rw [flagVertex_def, subdivisionVertexEquiv_symm_apply_val, coordFaceBarycenter_apply,
        flagFace_zero_val]
      simp [Pi.single_apply]
    have hflag : flagSimplex (X.subcomplex_le s hσs) hσc 1 =
        {flagVertex (X.subcomplex_le s hσs) hσc 1 0} :=
      Finset.ext fun w => by
        rw [mem_flagSimplex_iff, Finset.mem_singleton]
        exact ⟨fun ⟨k, hk⟩ => by rw [← hk, Fin.eq_zero k], fun h => ⟨0, h.symm⟩⟩
    rw [hflag, toFinsetFinsupp_fundamentalChain_of_dim_eq_zero _ hd hσs hw,
      Finsupp.single_eq_same, Equiv.Perm.sign_one, Units.val_one, one_mul]
  | succ m =>
    rw [toFinsetFinsupp_fundamentalChain_apply_of_convexHull_subset _ hd z
      ((flagSimplex_mem_subdivision_subcomplex_iff _ hσc π).mpr hσs) (card_flagSimplex _ hσc π)
      hσs hσc (convexHull_flagSimplex_subset _ hσc π), simplexSign_flagSimplex, mul_comm]

/-! ### The fundamental chain of a subdivided stratum -/

/-- The fundamental chain of a stratum `s` of the subdivided cell `X.subdivision`, at an orientation
`z` of `s` in `X` carried along `subdivisionIso`, is the fundamental chain of `z` for the
retriangulation `X.subdivisionRetriangulation` of `X` by its barycentric subdivision. -/
theorem subdivision_fundamentalChain_orientationEquiv (X : PLCell.{u}) (s : X.Idx)
    (z : X.orientation s) :
    X.subdivision.fundamentalChain s
        (X.subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ s) z) =
      X.subdivisionRetriangulation.fundamentalChain s z := by
  rw [OrderedTriangulation.Retriangulation.fundamentalChain_apply]
  simp only [subdivisionIso_def]
  -- `X.subdivision` is the cell triangulated by the retriangulation by definition
  -- (`PLCell.subdivision_def`); a rewrite with it would change the types of the chains.
  rfl

/-- **The coefficient of a flag simplex in the fundamental chain of a subdivided stratum.** Let
`z` be an orientation of a stratum `s` of a cell `X`, `σ` a face of the subcomplex of `s` with
`X.dim s + 1` vertices, and `π` a permutation of `Fin (X.dim s + 1)`. The coefficient of the flag
simplex of `(σ, π)` in the fundamental chain of `s` in `X.subdivision`, at `z` carried along
`subdivisionIso`, is `sign π` times the coefficient of `σ` in `z`. -/
theorem toFinsetFinsupp_subdivision_fundamentalChain_flagSimplex {s : X.Idx}
    (z : X.orientation s) (hσs : σ ∈ X.subcomplex s) (hσc : σ.card = X.dim s + 1)
    (π : Equiv.Perm (Fin (X.dim s + 1))) :
    toFinsetFinsupp ℤ (X.subdivision.dim s)
        (X.subdivision.fundamentalChain s
          (X.subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ s) z))
        (flagSimplex (X.subcomplex_le s hσs) hσc π) =
      Equiv.Perm.sign π * toFinsetFinsupp ℤ (X.dim s) z.val σ := by
  rw [subdivision_fundamentalChain_orientationEquiv]
  -- The degree `X.subdivision.dim s` is `X.dim s` by `subdivision_dim`; a rewrite with it would
  -- change the type of the chain, so the degrees are matched by `exact`.
  exact toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain_flagSimplex z rfl hσs hσc π

/-- **The fundamental chain of a subdivided stratum.** Let `z` be an orientation of a stratum `s`
of a cell `X`. As a function on finite sets of vertices, the fundamental chain of `s` in
`X.subdivision`, at `z` carried along `subdivisionIso`, is the sum, over the faces `σ` in the
support of `z` and the permutations `π` of `Fin (X.dim s + 1)`, of `sign π` times the coefficient
of `σ` in `z` at the flag simplex of `(σ, π)`. The faces in the support of `z` are the faces of the
subcomplex of `s` with `X.dim s + 1` vertices at which `z` does not vanish
(`PLCell.mem_and_card_of_mem_support_toFinsetFinsupp_orientation`). -/
theorem toFinsetFinsupp_subdivision_fundamentalChain_orientationEquiv (X : PLCell.{u})
    (s : X.Idx) (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.subdivision.dim s)
        (X.subdivision.fundamentalChain s
          (X.subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ s) z)) =
      ∑ σ ∈ (toFinsetFinsupp ℤ (X.dim s) z.val).support.attach,
        ∑ π : Equiv.Perm (Fin (X.dim s + 1)),
          Finsupp.single
            (flagSimplex
              (X.subcomplex_le s
                (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ.property).1)
              (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ.property).2 π)
            (Equiv.Perm.sign π * toFinsetFinsupp ℤ (X.dim s) z.val σ) := by
  classical
  ext t
  simp_rw [sum_apply]
  by_cases ht : t ∈ X.subdivision.subcomplex s ∧ t.card = X.dim s + 1
  · obtain ⟨σ, hσs, hσc, π, rfl⟩ := exists_flagSimplex_eq ht.1 ht.2
    rw [toFinsetFinsupp_subdivision_fundamentalChain_flagSimplex z hσs hσc π]
    -- Only the term of `(σ, π)` can be nonzero at the flag simplex of `(σ, π)`.
    have hne : ∀ σ' : (toFinsetFinsupp ℤ (X.dim s) z.val).support, σ'.val ≠ σ →
        ∑ π' : Equiv.Perm (Fin (X.dim s + 1)), Finsupp.single (flagSimplex
          (X.subcomplex_le s
            (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ'.property).1)
          (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ'.property).2 π')
          (Equiv.Perm.sign π' * toFinsetFinsupp ℤ (X.dim s) z.val σ')
          (flagSimplex (X.subcomplex_le s hσs) hσc π) = 0 := fun σ' h =>
      Finset.sum_eq_zero fun π' _ => Finsupp.single_eq_of_ne fun h' =>
        h (flagSimplex_inj.mp h').1.symm
    by_cases hσ : σ ∈ (toFinsetFinsupp ℤ (X.dim s) z.val).support
    · rw [Finset.sum_eq_single ⟨σ, hσ⟩ (fun σ' _ h => hne σ' fun h' => h (Subtype.ext h'))
          (fun h => absurd (Finset.mem_attach _ _) h),
        Finset.sum_eq_single π (fun π' _ h => Finsupp.single_eq_of_ne fun h' =>
          h (flagSimplex_inj.mp h').2.symm) (fun h => absurd (Finset.mem_univ π) h),
        Finsupp.single_eq_same]
    · rw [Finsupp.notMem_support_iff.mp hσ, mul_zero]
      exact (Finset.sum_eq_zero fun σ' _ => hne σ' fun h => hσ (h ▸ σ'.property)).symm
  · rw [Finset.sum_eq_zero fun σ' _ => Finset.sum_eq_zero fun π' _ =>
      Finsupp.single_eq_of_ne fun h => ht (by
        rw [h]
        exact ⟨(flagSimplex_mem_subdivision_subcomplex_iff _ _ π').mpr
          (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ'.property).1,
          card_flagSimplex _ _ π'⟩)]
    by_cases h1 : t ∈ X.subdivision.subcomplex s
    · exact Finsupp.notMem_support_iff.mp fun hs =>
        ht ⟨h1, card_of_mem_support_toFinsetFinsupp _ hs⟩
    · rw [subdivision_fundamentalChain_orientationEquiv]
      exact OrderedTriangulation.Retriangulation.toFinsetFinsupp_fundamentalChain_apply_of_notMem
        _ s z h1

/-- **The fundamental chain of a subdivided stratum, as an ordered chain.** The fundamental chain
of a stratum `s` of `X.subdivision`, at an orientation `z` of `s` carried along `subdivisionIso`
and moved to the degree `X.dim s`, gives the cell of each flag `(c, π)` of a
cell `c` of the fundamental chain of `z` the coefficient `sign π` times that of `c`. -/
theorem cast_subdivision_fundamentalChain_orientationEquiv (X : PLCell.{u}) (s : X.Idx)
    (z : X.orientation s) :
    LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain X.subdivision.triangulation.K ℤ)
      (subdivision_dim X s) (X.subdivision.fundamentalChain s
        (X.subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ s) z)) =
      (X.fundamentalChain s z).sum fun c a => ∑ π : Equiv.Perm (Fin (X.dim s + 1)),
        Finsupp.single (flagCell c.val.property c.property π) (Equiv.Perm.sign π * a) := by
  classical
  refine toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_cast, toFinsetFinsupp_subdivision_fundamentalChain_orientationEquiv,
    map_finsuppSum, Finsupp.sum]
  simp only [map_sum, toFinsetFinsupp_single, flagCell_val]
  -- The faces in the support of `z` are the vertex sets of the cells in the support of its
  -- fundamental chain.
  refine Finset.sum_bij' (fun σ _ => ⟨⟨σ.val, X.subcomplex_le s
      (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ.property).1⟩,
      (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z σ.property).2⟩)
    (fun c hc => ⟨c.val.val, ?_⟩) (fun σ _ => ?_) (fun c _ => Finset.mem_attach _ _)
    (fun σ _ => rfl) (fun c _ => rfl) (fun σ _ => ?_)
  · rwa [Finsupp.mem_support_iff, ← toFinsetFinsupp_apply_val, toFinsetFinsupp_fundamentalChain,
      ← Finsupp.mem_support_iff] at hc
  · rw [Finsupp.mem_support_iff, ← toFinsetFinsupp_apply_val, toFinsetFinsupp_fundamentalChain,
      ← Finsupp.mem_support_iff]
    exact σ.property
  · rw [← toFinsetFinsupp_apply_val, toFinsetFinsupp_fundamentalChain]

end Flag

/-! ### The subdivided standard simplex -/

variable {n : ℕ}

/-- **The sign of a top simplex of the subdivided standard simplex.** The sign comparing the
vertices of `simplexFlag π`, in increasing order, with the standard basis vectors
`Pi.single (ULift.up i) 1` of the coordinate space of the standard simplex is the sign of
`π`. -/
theorem simplexSign_simplexFlag (π : Equiv.Perm (Fin (n + 1))) :
    simplexSign ℝ (fun k => ((simplexFlag.{u} π).orderEmbOfFin (card_simplexFlag π) k).val)
      (fun i => (Pi.single (ULift.up.{u} i : (simplex.{u} n).triangulation.ι) 1 :
        (simplex.{u} n).triangulation.ι → ℝ)) = Equiv.Perm.sign π := by
  have hu : ⇑((Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).orderEmbOfFin
      card_univ_simplex) = ULift.up := funext (Finset.orderEmbOfFin_univ_ulift _)
  have h := simplexSign_flagSimplex univ_mem_simplex_triangulation_K card_univ_simplex.{u} π
  rw [hu] at h
  simpa only [← simplexFlag_def] using h

/-- Distinct permutations give distinct top simplices, so the sum over `π'` of `sign π'` at
`simplexFlag π'` takes the value `sign π` at `simplexFlag π`. -/
private theorem sum_single_simplexFlag_apply_simplexFlag (π : Equiv.Perm (Fin (n + 1))) :
    (∑ π' : Equiv.Perm (Fin (n + 1)),
        Finsupp.single (simplexFlag.{u} π') (Equiv.Perm.sign π' : ℤ)) (simplexFlag π) =
      Equiv.Perm.sign π := by
  rw [sum_apply, Finset.sum_eq_single π
      (fun π' _ h => Finsupp.single_eq_of_ne (simplexFlag_injective.ne h).symm)
      (fun h => absurd (Finset.mem_univ π) h),
    Finsupp.single_eq_same]

open OrderedTriangulation.Retriangulation in
/-- **The fundamental chain of the subdivided standard simplex.** For the retriangulation of the
standard `n`-simplex by its barycentric subdivision, the fundamental chain of the standard
orientation of the top stratum is, as a function on finite sets of vertices, the sum over the
permutations `π` of `Fin (n + 1)` of `sign π` at the top simplex `simplexFlag π`. -/
theorem toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain (n : ℕ) :
    toFinsetFinsupp ℤ ((simplex.{u} n).dim ⊤)
        ((simplex.{u} n).subdivisionRetriangulation.fundamentalChain ⊤
          (stdSimplexOrientation ⊤)) =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        Finsupp.single (simplexFlag.{u} π) (Equiv.Perm.sign π : ℤ) := by
  ext t
  by_cases ht : t ∈ (simplex.{u} n).subdivision.subcomplex ⊤ ∧ t.card = n + 1
  · obtain ⟨π, rfl⟩ := exists_simplexFlag_eq ht.1 ht.2
    have hσ : (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))) ∈ (simplex.{u} n).subcomplex ⊤ := by
      simp
    rw [sum_single_simplexFlag_apply_simplexFlag, simplexFlag_def,
      toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain_flagSimplex _ simplex_dim_top hσ,
      toFinsetFinsupp_stdSimplexOrientation_simplex, coe_top_simplex, Finsupp.single_eq_same,
      mul_one]
  · rw [sum_apply, Finset.sum_eq_zero fun π _ =>
      Finsupp.single_eq_of_ne fun (h : t = simplexFlag π) =>
        ht (h ▸ ⟨simplexFlag_mem_subcomplex π, card_simplexFlag π⟩)]
    by_cases h1 : t ∈ (simplex.{u} n).subdivision.subcomplex ⊤
    · refine Finsupp.notMem_support_iff.mp fun hs => ht ⟨h1, ?_⟩
      have := card_of_mem_support_toFinsetFinsupp _ hs
      rwa [simplex_dim_top] at this
    · exact toFinsetFinsupp_fundamentalChain_apply_of_notMem _ ⊤ _ h1

/-- **The fundamental chain of the subdivided standard simplex.** The fundamental chain of the top
stratum of the barycentric subdivision `(simplex n).subdivision` of the standard `n`-simplex, at
the standard orientation carried along `subdivisionIso`, is, as a function on finite sets of
vertices, the sum over the permutations `π` of `Fin (n + 1)` of `sign π` at the top simplex
`simplexFlag π`. -/
theorem toFinsetFinsupp_subdivision_fundamentalChain (n : ℕ) :
    toFinsetFinsupp ℤ ((simplex.{u} n).subdivision.dim ⊤)
        ((simplex.{u} n).subdivision.fundamentalChain ⊤
          ((simplex.{u} n).subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ ⊤)
            (stdSimplexOrientation ⊤))) =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        Finsupp.single (simplexFlag.{u} π) (Equiv.Perm.sign π : ℤ) := by
  rw [subdivision_fundamentalChain_orientationEquiv]
  -- The degree `(simplex n).subdivision.dim ⊤` is `(simplex n).dim ⊤` by `subdivision_dim`; a
  -- rewrite with it would change the type of the chain, so the degrees are matched by `exact`.
  exact toFinsetFinsupp_subdivisionRetriangulation_fundamentalChain n

/-- The coefficient of the top simplex `simplexFlag π` in the fundamental chain of the top stratum
of the subdivided standard simplex, at the standard orientation, is the sign of `π`. -/
theorem toFinsetFinsupp_subdivision_fundamentalChain_simplexFlag (π : Equiv.Perm (Fin (n + 1))) :
    toFinsetFinsupp ℤ ((simplex.{u} n).subdivision.dim ⊤)
        ((simplex.{u} n).subdivision.fundamentalChain ⊤
          ((simplex.{u} n).subdivisionIso.orientationEquiv (subdivisionIso_idxIso_apply _ ⊤)
            (stdSimplexOrientation ⊤))) (simplexFlag π) = Equiv.Perm.sign π := by
  rw [toFinsetFinsupp_subdivision_fundamentalChain, sum_single_simplexFlag_apply_simplexFlag]

end PLCell

end SymplecticGeometry

end
