/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible

/-!
# Chains on the generators of a family over the singular MF-set

Let `F` be a family over the MF-set `SymplecticGeometry.MFSet.singular B` of singular simplices
of a space `B`, and let `c` assign to every generator `(f, x)` of degree `n` of the chains of `F`
a singular `n`-chain `c f x` of the standard simplex `PLCell.simplex n`, compatible with the
faces of the generators:
`d (c f x) = ∑ i, (-1) ^ i • (dⁱ)_* c (f ∘ dⁱ) x|ᵢ`, where `dⁱ = PLCell.simplexFacetIncl i` and
`x|ᵢ` is the element of the face of `(f, x)` opposite to the vertex `i`, cast to the index
`f ∘ dⁱ` along `SymplecticGeometry.MFSet.singular_faceIdx_simplexFacet` as in
`SymplecticGeometry.MFSet.chains_d_chainsLof_singular_cast`. Suppose moreover that in degree `0`
each `c f x` is the identity simplex `SymplecticGeometry.MFSet.identitySimplex 0` with
coefficient `1`.

This file chooses singular `(n + 1)`-chains `h f x` of `PLCell.simplex n`
(`SymplecticGeometry.MFSet.Family.simplexHomotopyGen`) with
`d (h f x) = 0` in degree `0` and
`d (h f x) = c f x - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ) x|ᵢ` in degree `n + 1`, where `ι` is
the identity simplex. They are chosen by induction on the degree: `h` vanishes in degree `0`,
and in degree `n + 1` the right side is a cycle, by the boundary relation of `c`, the boundary of
the identity simplex (`SymplecticGeometry.MFSet.singularChains_d_identitySimplex`), the
boundaries of the chains `h` of degree `n` and the vanishing of the alternating double sum over
the faces of faces
(`SymplecticGeometry.MFSet.sum_map_simplexFacetIncl_sum_map_simplexFacetIncl_face_face`), hence
a boundary, since the standard simplex is contractible
(`TauCeti.singularChains_exists_d_eq_of_d_eq_zero`). This is the inductive step of the method of
acyclic models [EilenbergMacLane1953Acyclic], as in the proof of Lemma 8.7.10 of [Pardon2016].

The construction adapts that of `SymplecticGeometry.MFSet.simplexHomotopyGen`
(`SymplecticGeometry/AlgebraicTopology/ChainModel/MFSet/Chains/SimplexFamily/Basic.lean`) to
chains that depend on the generator of `F` and not only on the simplex `f` of `B`; there the
chains are the values of Tau Ceti's homotopy of acyclic models
`TauCeti.AcyclicModels.MultiModelPresentation.homotopy`
(`TauCeti/Algebra/Homology/AcyclicModels.lean`), whose inductive choice of preimages under the
differential this file makes directly on the generators of `F`. The boundary formulas are the
analogues of `SymplecticGeometry.MFSet.d_simplexHomotopyGen_zero` and
`SymplecticGeometry.MFSet.d_simplexHomotopyGen_succ`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.simplexHomotopyGen`: the chains `h f x`.

## Main results

* `SymplecticGeometry.MFSet.singularChains_d_identitySimplex`: the boundary of the identity
  simplex of the standard `(n + 1)`-simplex is the alternating sum of the inclusions of its
  faces.
* `SymplecticGeometry.MFSet.Family.d_simplexHomotopyGen_zero`,
  `SymplecticGeometry.MFSet.Family.d_simplexHomotopyGen_succ`: the boundaries of the chains
  `h f x`.

## References

* [S. Eilenberg and S. Mac Lane, *Acyclic models*, Amer. J. Math. 75 (1953),
  189–199][EilenbergMacLane1953Acyclic]
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry.MFSet

universe u v

variable (R : Type u) [CommRing R]

/-- **The boundary of the identity simplex** of the standard `(n + 1)`-simplex is the
alternating sum over the vertices `i` of the pushforwards along `dⁱ = PLCell.simplexFacetIncl i`
of the identity simplex of the standard `n`-simplex. -/
theorem singularChains_d_identitySimplex (n : ℕ) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n).hom
        (simplexChain (identitySimplex (n + 1)) 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f n).hom
          (simplexChain (identitySimplex n) 1) := by
  rw [singularChains_d_simplexChain]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singularChains_map_f_simplexChain]
  congr 2
  refine (simplicialGeneratorEquiv _ n).symm.injective ?_
  rw [simplicialGeneratorEquiv_symm_apply, simplicialGeneratorEquiv_symm_apply]
  refine CellMapFamily.generator_ext rfl fun y => ?_
  rw [simplicialGenerator_val_δ, simplicialGenerator_val_toSSet_map,
    simplicialGenerator_val_identitySimplex, simplicialGenerator_val_identitySimplex]
  simp only [ContinuousMap.comp_apply, TopCat.hom_ofHom, eqToHom_refl, ConcreteCategory.id_apply]
  exact (ContinuousMap.id_apply _).trans (congrArg _ (ContinuousMap.id_apply y)).symm

namespace Family

variable {R} {B : Type u} [TopologicalSpace B] {F : Family.{u, v} (singular B)}

/-- The right side `c f x - ι - ∑ i, (-1) ^ i • (dⁱ)_* t (f ∘ dⁱ) x|ᵢ` of the boundary formula of
`SymplecticGeometry.MFSet.Family.simplexHomotopyGen` in degree `n + 1`, for chains `t` of
degree `n + 1` on the generators of degree `n`. -/
def simplexHomotopyGenBoundary
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X n)
    {n : ℕ} (t : ∀ (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1))
    (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).X (n + 1) :=
  c f x - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)).hom
      (t (f.comp (PLCell.simplexFacetIncl i))
        (_root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
          ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
            (PLCell.simplexFacet i)
            (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one i)).val))

open Classical in
/-- The chains `h f x` of the generators of degree `n`, by recursion on `n`: `0` in degree `0`,
and in degree `n + 1` a preimage under the differential of
`SymplecticGeometry.MFSet.Family.simplexHomotopyGenBoundary` of the chains of degree `n`, or `0`
where there is none. -/
private def simplexHomotopyGenAux
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X n)
    (n : ℕ) (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1) :=
  match n, f, x with
  | 0, _, _ => 0
  | n + 1, f, x =>
    if H : ∃ b, (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d
        (n + 2) (n + 1)).hom b = simplexHomotopyGenBoundary c (simplexHomotopyGenAux c n) f x
    then H.choose else 0

/-- **Chains on the generators of a family over the singular MF-set.** For a family `F` over
`singular B` and singular `n`-chains `c f x` of the standard simplex on the generators `(f, x)` of
degree `n` of `F`, singular `(n + 1)`-chains `h f x` of the standard `n`-simplex. When `c`
satisfies the boundary relation of the faces of the generators and is the identity simplex in
degree `0`, their boundaries are given by
`SymplecticGeometry.MFSet.Family.d_simplexHomotopyGen_zero` and
`SymplecticGeometry.MFSet.Family.d_simplexHomotopyGen_succ`. -/
def simplexHomotopyGen
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X n)
    {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1) :=
  simplexHomotopyGenAux c n f x

variable (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X n)
  (hc : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩),
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n).hom
        (c f x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f n).hom
          (c (f.comp (PLCell.simplexFacetIncl i))
            (_root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
              ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
                (PLCell.simplexFacet i)
                (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one i)).val)))
  (hc₀ : ∀ (f : C(PLCell.simplex.{u} 0, B)) (x : F.obj ⟨⟨0⟩, f⟩),
    c f x = simplexChain (identitySimplex 0) 1)

/-- `SymplecticGeometry.MFSet.Family.simplexHomotopyGenBoundary` unfolded. -/
theorem simplexHomotopyGenBoundary_def {n : ℕ}
    (t : ∀ (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1))
    (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩) :
    simplexHomotopyGenBoundary c t f x =
      c f x - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)).hom
          (t (f.comp (PLCell.simplexFacetIncl i))
            (_root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
              ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
                (PLCell.simplexFacet i)
                (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one i)).val)) :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.simplexHomotopyGen` in degree `0` is `0`. -/
theorem simplexHomotopyGen_zero (f : C(PLCell.simplex.{u} 0, B)) (x : F.obj ⟨⟨0⟩, f⟩) :
    simplexHomotopyGen c f x = 0 :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.simplexHomotopyGen` in degree `n + 1`: a preimage under the
differential of the right side of its boundary formula, if there is one, and `0` otherwise. -/
theorem simplexHomotopyGen_succ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (x : F.obj ⟨⟨n + 1⟩, f⟩) :
    simplexHomotopyGen c f x =
      haveI := Classical.propDecidable
      if H : ∃ b, (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d
          (n + 2) (n + 1)).hom b =
          simplexHomotopyGenBoundary c (fun f x => simplexHomotopyGen c f x) f x
      then H.choose else 0 :=
  (rfl)

/-- The pushforwards along the inclusions of the faces commute with the differential, in the
form used to compute the boundary of an alternating sum of pushforwards. -/
private theorem d_sum_map_simplexFacetIncl {n m : ℕ}
    (y : Fin (n + 2) → ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (m + 1)) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (m + 1) m).hom
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f
            (m + 1)).hom (y i)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f m).hom
          ((((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).d (m + 1) m).hom
            (y i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, HomologicalComplex.Hom.comm_apply]

include hc hc₀ in
/-- The boundary formulas of `SymplecticGeometry.MFSet.Family.simplexHomotopyGen` in degrees `n`
and `n + 1`, proved together by induction on `n`. -/
private theorem d_simplexHomotopyGen_aux (n : ℕ) :
    (∀ (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩),
      (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n).hom
        (simplexHomotopyGenBoundary c (fun f x => simplexHomotopyGen c f x) f x) = 0) ∧
    ∀ (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩),
      (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2)
          (n + 1)).hom (simplexHomotopyGen c f x) =
        simplexHomotopyGenBoundary c (fun f x => simplexHomotopyGen c f x) f x := by
  -- the second claim follows from the first, since cycles of positive degree of the standard
  -- simplex are boundaries
  have step : ∀ n : ℕ, (∀ (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩),
      (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n).hom
        (simplexHomotopyGenBoundary c (fun f x => simplexHomotopyGen c f x) f x) = 0) →
      ∀ (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩),
        (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2)
            (n + 1)).hom (simplexHomotopyGen c f x) =
          simplexHomotopyGenBoundary c (fun f x => simplexHomotopyGen c f x) f x := by
    intro n hz f x
    have H := singularChains_exists_d_eq_of_d_eq_zero
      (TopCat.of (PLCell.simplex.{u} (n + 1))) n _ (hz f x)
    rw [simplexHomotopyGen_succ, dite_eq_left H]
    exact H.choose_spec
  induction n with
  | zero =>
    refine ⟨fun f x => ?_, step 0 (fun f x => ?_)⟩ <;>
    · rw [simplexHomotopyGenBoundary_def, map_sub, map_sub, hc, singularChains_d_identitySimplex,
        d_sum_map_simplexFacetIncl]
      simp only [simplexHomotopyGen_zero, hc₀, map_zero, smul_zero, Finset.sum_const_zero,
        sub_self]
  | succ n ih =>
    have hz : ∀ (f : C(PLCell.simplex.{u} (n + 2), B)) (x : F.obj ⟨⟨n + 2⟩, f⟩),
        (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 2)))).d (n + 2)
            (n + 1)).hom
          (simplexHomotopyGenBoundary c (fun f x => simplexHomotopyGen c f x) f x) = 0 := by
      intro f x
      rw [simplexHomotopyGenBoundary_def, map_sub, map_sub, hc, singularChains_d_identitySimplex,
        d_sum_map_simplexFacetIncl]
      simp only [ih.2, simplexHomotopyGenBoundary_def, map_sub, smul_sub, Finset.sum_sub_distrib]
      rw [sum_map_simplexFacetIncl_sum_map_simplexFacetIncl_face_face R 1
        (fun f x => simplexHomotopyGen c f x) f x]
      abel
    exact ⟨hz, step (n + 1) hz⟩

omit hc hc₀ in
/-- **The boundary of the chains `h f x` in degree `0`** vanishes. -/
theorem d_simplexHomotopyGen_zero (f : C(PLCell.simplex.{u} 0, B)) (x : F.obj ⟨⟨0⟩, f⟩) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} 0))).d 1 0).hom
      (simplexHomotopyGen c f x) = 0 := by
  rw [simplexHomotopyGen_zero, map_zero]

include hc hc₀ in
/-- **The boundary of the chains `h f x`** in degree `n + 1`: it is
`c f x - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ) x|ᵢ`, where `ι` is
`SymplecticGeometry.MFSet.identitySimplex`, `dⁱ = PLCell.simplexFacetIncl i`, and `x|ᵢ` is the
element of the face of the generator `(f, x)` opposite to the vertex `i`, cast to the index
`f ∘ dⁱ` along `SymplecticGeometry.MFSet.singular_faceIdx_simplexFacet`. -/
theorem d_simplexHomotopyGen_succ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (x : F.obj ⟨⟨n + 1⟩, f⟩) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2) (n + 1)).hom
        (simplexHomotopyGen c f x) =
      c f x - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)).hom
          (simplexHomotopyGen c (f.comp (PLCell.simplexFacetIncl i))
            (_root_.cast (congrArg F.obj (singular_faceIdx_simplexFacet f i))
              ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, x⟩ : F.Generator (n + 1)).face
                (PLCell.simplexFacet i)
                (PLCell.simplex_dim_top_eq_dim_simplexFacet_add_one i)).val)) :=
  (d_simplexHomotopyGen_aux c hc hc₀ n).2 f x

end Family

end SymplecticGeometry.MFSet

end
