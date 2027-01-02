/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular
public import SymplecticGeometry.Algebra.Homology.AcyclicModels.InductivePreimage
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible

/-!
# Chains on the generators of a family over the singular MF-set

Let `F` be a family over the MF-set `SymplecticGeometry.MFSet.singular B` of singular simplices
of a space `B`, and let `c` assign to every generator `(f, x)` of degree `n` of the chains of `F`
a singular `n`-chain `c f x` of the standard simplex `PLCell.simplex n`, compatible with the
faces of the generators:
`d (c f x) = ∑ i, (-1) ^ i • (dⁱ)_* c (f ∘ dⁱ) x|ᵢ`, where `dⁱ = PLCell.simplexFacetIncl i` and
`x|ᵢ = F.singularFacet f x i` is the element of `F` over `f ∘ dⁱ` at the face of `(f, x)` opposite
to the vertex `i` (`SymplecticGeometry.MFSet.Family.singularFacet`). Suppose moreover that in
degree `0` each `c f x` is the identity simplex `SymplecticGeometry.MFSet.identitySimplex 0` with
coefficient `1`.

This file chooses singular `(n + 1)`-chains `h f x` of `PLCell.simplex n`
(`SymplecticGeometry.MFSet.Family.simplexHomotopyGen`) with
`d (h f x) = 0` in degree `0` and
`d (h f x) = c f x - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ) x|ᵢ` in degree `n + 1`, where `ι` is
the identity simplex. They are the inductive choice of preimages
`SymplecticGeometry.inductivePreimage` on the generators of `F`: `h` vanishes in degree `0`, and
in degree `n + 1` a preimage of the right side. That right side is a cycle, by the boundary
relation of `c`, the boundary of the identity simplex
(`SymplecticGeometry.MFSet.singularChains_d_identitySimplex`), the boundaries of the chains `h`
of degree `n` and the vanishing of the alternating double sum over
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
differential this file makes on the generators of `F`, through
`SymplecticGeometry.inductivePreimage`. The boundary formulas are the
analogues of `SymplecticGeometry.MFSet.d_simplexHomotopyGen_zero` and
`SymplecticGeometry.MFSet.d_simplexHomotopyGen_succ`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.simplexHomotopyGen`: the chains `h f x`.

## Main results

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

namespace Family

variable {R : Type u} [CommRing R] {B : Type u} [TopologicalSpace B]
  {F : Family.{u, v} (singular B)}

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
        (F.singularFacet f x i))

/-- **Chains on the generators of a family over the singular MF-set.** For a family `F` over
`singular B` and singular `n`-chains `c f x` of the standard simplex on the generators `(f, x)` of
degree `n` of `F`, singular `(n + 1)`-chains `h f x` of the standard `n`-simplex: the inductive
choice of preimages `SymplecticGeometry.inductivePreimage` on the generators `(f, x)`, which is
`0` in degree `0` and in degree `n + 1` a preimage under the differential of
`SymplecticGeometry.MFSet.Family.simplexHomotopyGenBoundary` of the chains of degree `n`. When
`c` satisfies the boundary relation of the faces of the generators and is the identity simplex in
degree `0`, their boundaries are given by
`SymplecticGeometry.MFSet.Family.d_simplexHomotopyGen_zero` and
`SymplecticGeometry.MFSet.Family.d_simplexHomotopyGen_succ`. -/
def simplexHomotopyGen
    (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X n)
    {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) :
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1) :=
  inductivePreimage (ι := fun n => Σ f : C(PLCell.simplex.{u} n, B), F.obj ⟨⟨n⟩, f⟩)
    (X := fun n _ => ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1))
    (fun n _ => (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).d (n + 1) n).hom)
    (fun _ => 0) (fun _ t p => simplexHomotopyGenBoundary c (fun f x => t ⟨f, x⟩) p.1 p.2)
    n ⟨f, x⟩

variable (c : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} n, B)), F.obj ⟨⟨n⟩, f⟩ →
    ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X n)
  (hc : ∀ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B)) (x : F.obj ⟨⟨n + 1⟩, f⟩),
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 1) n).hom
        (c f x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f n).hom
          (c (f.comp (PLCell.simplexFacetIncl i))
            (F.singularFacet f x i)))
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
            (F.singularFacet f x i)) :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.simplexHomotopyGen` unfolded: the inductive choice of
preimages on the generators of `F`. -/
theorem simplexHomotopyGen_def {n : ℕ} (f : C(PLCell.simplex.{u} n, B)) (x : F.obj ⟨⟨n⟩, f⟩) :
    simplexHomotopyGen c f x =
      inductivePreimage (ι := fun n => Σ f : C(PLCell.simplex.{u} n, B), F.obj ⟨⟨n⟩, f⟩)
        (X := fun n _ => ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1))
        (fun n _ => (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).d (n + 1) n).hom)
        (fun _ => 0) (fun _ t p => simplexHomotopyGenBoundary c (fun f x => t ⟨f, x⟩) p.1 p.2)
        n ⟨f, x⟩ :=
  (rfl)

/-- `SymplecticGeometry.MFSet.Family.simplexHomotopyGen` in degree `0` is `0`. -/
theorem simplexHomotopyGen_zero (f : C(PLCell.simplex.{u} 0, B)) (x : F.obj ⟨⟨0⟩, f⟩) :
    simplexHomotopyGen c f x = 0 := by
  rw [simplexHomotopyGen_def, inductivePreimage_zero]

/-- `SymplecticGeometry.MFSet.Family.simplexHomotopyGen` in degree `n + 1`: a preimage under the
differential of the right side of its boundary formula, if there is one
(`Function.invFun`). -/
theorem simplexHomotopyGen_succ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (x : F.obj ⟨⟨n + 1⟩, f⟩) :
    simplexHomotopyGen c f x =
      Function.invFun (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d
          (n + 2) (n + 1)).hom
        (simplexHomotopyGenBoundary c (fun f x => simplexHomotopyGen c f x) f x) := by
  simp only [simplexHomotopyGen_def]
  exact inductivePreimage_succ _ _ _ n _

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
/-- In degree `1`, the right side of the boundary formula of
`SymplecticGeometry.MFSet.Family.simplexHomotopyGen` is a boundary: it is a cycle, since the
chains of degree `0` vanish and `c` is the identity simplex in degree `0`. -/
private theorem exists_d_eq_simplexHomotopyGenBoundary_zero (f : C(PLCell.simplex.{u} 1, B))
    (x : F.obj ⟨⟨1⟩, f⟩) :
    ∃ b, (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} 1))).d 2 1).hom b =
      simplexHomotopyGenBoundary c (fun _ _ => 0) f x := by
  refine singularChains_exists_d_eq_of_d_eq_zero (TopCat.of (PLCell.simplex.{u} 1)) 0 _ ?_
  rw [simplexHomotopyGenBoundary_def, map_sub, map_sub, hc, singularChains_d_identitySimplex,
    d_sum_map_simplexFacetIncl]
  simp only [hc₀, map_zero, smul_zero, Finset.sum_const_zero, sub_self]

include hc in
/-- For chains `t` on the generators of all degrees, the right side of the boundary formula of
`SymplecticGeometry.MFSet.Family.simplexHomotopyGen` in degree `n + 2`, for the chains `t` of
degree `n + 1`, is a boundary as soon as these satisfy that formula in degree `n + 1` with respect
to the chains `t` of degree `n`: it is then a cycle, by the alternating double sum over the faces
of faces. -/
private theorem exists_d_eq_simplexHomotopyGenBoundary_succ {n : ℕ}
    (t : ∀ {m : ℕ} (f : C(PLCell.simplex.{u} m, B)), F.obj ⟨⟨m⟩, f⟩ →
      ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} m))).X (m + 1))
    (ht : ∀ f x, (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2)
      (n + 1)).hom (t f x) = simplexHomotopyGenBoundary c (fun f x => t f x) f x)
    (f : C(PLCell.simplex.{u} (n + 2), B)) (x : F.obj ⟨⟨n + 2⟩, f⟩) :
    ∃ b, (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 2)))).d (n + 3)
      (n + 2)).hom b = simplexHomotopyGenBoundary c (fun f x => t f x) f x := by
  refine singularChains_exists_d_eq_of_d_eq_zero (TopCat.of (PLCell.simplex.{u} (n + 2)))
    (n + 1) _ ?_
  rw [simplexHomotopyGenBoundary_def, map_sub, map_sub, hc, singularChains_d_identitySimplex,
    d_sum_map_simplexFacetIncl]
  simp only [ht, simplexHomotopyGenBoundary_def, map_sub, smul_sub, Finset.sum_sub_distrib]
  rw [sum_map_simplexFacetIncl_sum_map_simplexFacetIncl_face_face R 1 t f x]
  abel

/-- **The boundary of the chains `h f x` in degree `0`** vanishes. -/
theorem d_simplexHomotopyGen_zero (f : C(PLCell.simplex.{u} 0, B)) (x : F.obj ⟨⟨0⟩, f⟩) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} 0))).d 1 0).hom
      (simplexHomotopyGen c f x) = 0 := by
  rw [simplexHomotopyGen_zero, map_zero]

include hc hc₀ in
/-- **The boundary of the chains `h f x`** in degree `n + 1`: it is
`c f x - ι - ∑ i, (-1) ^ i • (dⁱ)_* h (f ∘ dⁱ) x|ᵢ`, where `ι` is
`SymplecticGeometry.MFSet.identitySimplex`, `dⁱ = PLCell.simplexFacetIncl i`, and `x|ᵢ` is
`F.singularFacet f x i`, the element of `F` over `f ∘ dⁱ` at the face of the generator `(f, x)`
opposite to the vertex `i`. -/
theorem d_simplexHomotopyGen_succ {n : ℕ} (f : C(PLCell.simplex.{u} (n + 1), B))
    (x : F.obj ⟨⟨n + 1⟩, f⟩) :
    (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} (n + 1)))).d (n + 2) (n + 1)).hom
        (simplexHomotopyGen c f x) =
      c f x - simplexChain (identitySimplex (n + 1)) 1 - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{u} i))).f (n + 1)).hom
          (simplexHomotopyGen c (f.comp (PLCell.simplexFacetIncl i))
            (F.singularFacet f x i)) := by
  have h := d_inductivePreimage_succ
    (ι := fun n => Σ f : C(PLCell.simplex.{u} n, B), F.obj ⟨⟨n⟩, f⟩)
    (X := fun n _ => ((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).X (n + 1))
    (fun n _ => (((singularChains R).obj (TopCat.of (PLCell.simplex.{u} n))).d (n + 1) n).hom)
    (fun _ => 0) (fun _ t p => simplexHomotopyGenBoundary c (fun f x => t ⟨f, x⟩) p.1 p.2)
    (fun p => exists_d_eq_simplexHomotopyGenBoundary_zero c hc hc₀ p.1 p.2)
    (fun _ e he p => exists_d_eq_simplexHomotopyGenBoundary_succ c hc
      (fun f x => e _ ⟨f, x⟩) (fun f x => he ⟨f, x⟩) p.1 p.2)
    n ⟨f, x⟩
  simp only [← simplexHomotopyGen_def] at h
  rwa [simplexHomotopyGenBoundary_def] at h

end Family

end SymplecticGeometry.MFSet

end
