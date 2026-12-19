/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskBoundarySphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding

/-!
# Sphere classes in local homology as local degrees

Let `M` be a compact `n`-manifold, oriented homologically by `o`, let
`j : U → M` be an open embedding, and let `g : U → N` be a map to an `n`-manifold oriented by
`o'` whose fibre `K = g⁻¹{y}` is compact. Send the fundamental class `[M]` to
`Hₙ(M, M ∖ j(K); ℤ)`, carry it back by excision, the isomorphism
`Hₙ(U, U ∖ K; ℤ) ≅ Hₙ(M, M ∖ j(K); ℤ)` induced by `j`, and push it forward by `g` to
`Hₙ(N, N ∖ {y}; ℤ)`. The result is the local degree of `g` at `y`, for the orientation of `U`
pulled back from `M`, times the local orientation `o' y`. The reason is that the image of `[M]`
in `Hₙ(M, M ∖ j(K); ℤ)` is the fundamental class of `M` along `j(K)`
(`TauCeti.HomologicalOrientation.singularHomologyπ_fundamentalClass`), which `j` reaches from the
fundamental class of `U` along `K`
(`TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_comap`); and Tau Ceti's local
degree is defined by the image of the latter under `g`
(`TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_preimage_singleton`).

The case of interest is the boundary sphere `S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`
of a disc, oriented by the connecting map of the disc pair
(`TauCeti.diskBoundarySphereOrientation`), with its class `TauCeti.diskBoundarySphereClass m`,
an open set `W ⊆ S` and a map `g : W → F` to a real normed space of dimension `m`. When the zero set
of `g` is finite, the local degree adds up the local indices of `g` at its zeros
(`TauCeti.HomologicalOrientation.localDegree_eq_sum_localIndex`).

## Main declarations

* `TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_comap_eq_singularHomologyπ`:
  under an open embedding `j`, the fundamental class of `U` along a compact `K` goes to the image
  of `[M]` in `Hₙ(M, M ∖ j(K); ℤ)`.
* `TauCeti.HomologicalOrientation.localHomologyMap_inv_localHomologyMap_singularHomologyπ`: the
  image of `[M]`, carried by excision to `U` and pushed forward by `g`, is the local degree of `g`
  times the local orientation of the target.
* `TauCeti.localHomologyMap_inv_localHomologyMap_singularHomologyπ_diskBoundarySphereClass`: the
  same for the boundary sphere of a disc and an open subset of it, and its form for a finite zero
  set,
  `TauCeti.localHomologyMap_inv_localHomologyMap_singularHomologyπ_diskBoundarySphereClass_eq_sum`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2 (local degrees) and Section 3.3
  (fundamental classes).
-/

public section

noncomputable section

open CategoryTheory Metric Module Set Topology AlgebraicTopology

namespace TauCeti

namespace HomologicalOrientation

variable {M N U E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [TopologicalSpace U] [T2Space U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [ChartedSpace E U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (hn : finrank ℝ E = n)

/-- **Excision of the fundamental class.** For an open embedding `j : U → M` of a compact oriented
manifold and a compact `K ⊆ U`, the map `Hₙ(U, U ∖ K; ℤ) ⟶ Hₙ(M, M ∖ j(K); ℤ)` induced by `j`
sends the fundamental class of `U` along `K`, for the orientation pulled back along `j`, to the
image of the fundamental class `[M]` in `Hₙ(M, M ∖ j(K); ℤ)`. -/
theorem localHomologyMap_fundamentalClassOn_comap_eq_singularHomologyπ {j : C(U, M)}
    (hj : IsOpenEmbedding j) {K : Set U} (hK : IsCompact K) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j (hj.injective.preimage_image K).subset n
        ((o.comap hj).fundamentalClassOn hn hK) =
      ((TopPair.ofSubset ((j '' K)ᶜ : Set (TopCat.of M))).singularHomologyπ
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom (o.fundamentalClass hn) := by
  rw [o.localHomologyMap_fundamentalClassOn_comap hn hj hK,
    o.singularHomologyπ_fundamentalClass hn (hK.image j.continuous)]

/-- **The image of the fundamental class near a compact fibre is a local degree.** Let
`j : U → M` be an open embedding of a compact oriented manifold, and let `g : U → N` have compact
fibre `K = g⁻¹{y}`. The fundamental class `[M]`, sent to `Hₙ(M, M ∖ j(K); ℤ)`, carried by the
excision isomorphism to `Hₙ(U, U ∖ K; ℤ)` and pushed forward by `g` to `Hₙ(N, N ∖ {y}; ℤ)`, is the
local degree of `g` at `y`, for the orientation of `U` pulled back along `j`, times the local
orientation `o' y`. -/
theorem localHomologyMap_inv_localHomologyMap_singularHomologyπ {j : C(U, M)}
    (hj : IsOpenEmbedding j) (g : C(U, N)) {y : N} (hK : IsCompact (g ⁻¹' {y})) :
    haveI := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j hj
      (hj.injective.preimage_image (g ⁻¹' {y})) (hK.image j.continuous).isClosed
      (image_subset_range _ _) n
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (subset_refl _) n
        (inv (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) j
            (hj.injective.preimage_image (g ⁻¹' {y})).subset n)
          (((TopPair.ofSubset ((j '' (g ⁻¹' {y}))ᶜ : Set (TopCat.of M))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom
              (o.fundamentalClass hn))) =
      (o.comap hj).localDegree o' hn g y • (o' y).val := by
  rw [← o.localHomologyMap_fundamentalClassOn_comap_eq_singularHomologyπ hn hj hK]
  simp only [← ConcreteCategory.comp_apply]
  rw [IsIso.hom_inv_id, Category.id_comp]
  exact (o.comap hj).localHomologyMap_fundamentalClassOn_preimage_singleton o' hn g hK

end HomologicalOrientation

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
  (o' : HomologicalOrientation F F m)
  (W : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))

/-- **The sphere class in local homology is a local degree.** Let
`S = sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1` carry the orientation of the connecting map of
the disc pair, `TauCeti.diskBoundarySphereOrientation m`, let `W ⊆ S` be open, and let `g : W → F`
be a map to an oriented real normed space of dimension `m` whose zero set `K` is compact. The
class `TauCeti.diskBoundarySphereClass m` of `S`, sent to `Hₘ(S, S ∖ K; ℤ)`, carried by excision
to `Hₘ(W, W ∖ K; ℤ)` and pushed forward by `g` to `Hₘ(F, F ∖ {0}; ℤ)`, is the local degree of `g`
at `0`, for the orientation of `S` restricted to `W`, times `o' 0`. -/
theorem localHomologyMap_inv_localHomologyMap_singularHomologyπ_diskBoundarySphereClass
    (g : C(W, F)) (hK : IsCompact (g ⁻¹' {0})) :
    haveI := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      ⟨Subtype.val, continuous_subtypeVal⟩ W.isOpenEmbedding'
      (Subtype.val_injective.preimage_image (g ⁻¹' {0}))
      (hK.image continuous_subtypeVal).isClosed (image_subset_range _ _) m
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (subset_refl _) m
        (inv (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
            ⟨Subtype.val, continuous_subtypeVal⟩
            (Subtype.val_injective.preimage_image (g ⁻¹' {0})).subset m)
          (((TopPair.ofSubset ((Subtype.val '' (g ⁻¹' {0}))ᶜ :
              Set (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) m).hom
              (diskBoundarySphereClass m))) =
      ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localDegree o'
        finrank_euclideanSpace_fin g 0 • (o' 0).val := by
  rw [← fundamentalClass_diskBoundarySphereOrientation]
  exact (diskBoundarySphereOrientation m).localHomologyMap_inv_localHomologyMap_singularHomologyπ
    o' finrank_euclideanSpace_fin W.isOpenEmbedding' g hK

/-- **The sphere class in local homology as a sum of local indices.** In the situation of
`TauCeti.localHomologyMap_inv_localHomologyMap_singularHomologyπ_diskBoundarySphereClass`, when the
zero set of `g : W → F` is finite, the image of `TauCeti.diskBoundarySphereClass m` in
`Hₘ(F, F ∖ {0}; ℤ)` is the sum over the zeros of `g` of the local indices of `g`, for the
orientation of `S` restricted to `W`, times `o' 0`. -/
theorem localHomologyMap_inv_localHomologyMap_singularHomologyπ_diskBoundarySphereClass_eq_sum
    (hF : finrank ℝ F = m) (g : C(W, F)) (hK : (g ⁻¹' {0}).Finite) :
    haveI := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      ⟨Subtype.val, continuous_subtypeVal⟩ W.isOpenEmbedding'
      (Subtype.val_injective.preimage_image (g ⁻¹' {0}))
      (hK.isCompact.image continuous_subtypeVal).isClosed (image_subset_range _ _) m
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (subset_refl _) m
        (inv (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
            ⟨Subtype.val, continuous_subtypeVal⟩
            (Subtype.val_injective.preimage_image (g ⁻¹' {0})).subset m)
          (((TopPair.ofSubset ((Subtype.val '' (g ⁻¹' {0}))ᶜ :
              Set (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) m).hom
              (diskBoundarySphereClass m))) =
      (∑ x ∈ hK.toFinset,
        ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localIndex o' g x) •
          (o' 0).val := by
  rw [localHomologyMap_inv_localHomologyMap_singularHomologyπ_diskBoundarySphereClass o' W g
    hK.isCompact, HomologicalOrientation.localDegree_eq_sum_localIndex _ o'
    finrank_euclideanSpace_fin hF g hK]

end TauCeti

end
