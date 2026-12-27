/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.CollarExcision
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf

/-!
# Compact collar neighbourhoods of a boundary point

Let `M` be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f`
on a real vector space of dimension `n + 1`, with the half-space model
`I = f.halfSpaceModelWithCorners hf`, and let `z` be a point of `∂M = I.boundary M`. This file
shows that every neighbourhood `W` of `z` contains a compact neighbourhood `K` of `z` for which
the inclusion of pairs

`(∂M, ∂M ∖ K) ⟶ ((M ∖ K) ∪ ∂M, M ∖ K)`

induces isomorphisms on singular homology in every degree, with coefficients in any abelian
category with coproducts
(`SymplecticGeometry.exists_isCompact_isIso_singularHomologyMap_boundary`).
The pair on the left is written `(∂M, (↑⁻¹' K)ᶜ ∪ ∅)`, the form in which the boundary classes
of the sign lemma for product charts (`OrientationSheaf/Slice/Boundary/Cross/Basic.lean`) are
typed.

So, for a module `R` over a ring, every class `α ∈ H_(q'+1)(M, (M ∖ K) ∪ ∂M; R)` has a class
`γ ∈ H_q'(∂M, ∂M ∖ K; R)` whose image in `H_q'((M ∖ K) ∪ ∂M, M ∖ K; R)` is the image of `α`
under the connecting map of the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)`
(`SymplecticGeometry.exists_isCompact_forall_exists_eq_singularHomologyδOfSubset`).
This is the hypothesis on the boundary class in
`SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset` for
`P = (M ∖ K) ∪ ∂M` and `Q = M ∖ K`.

The set `K` is `c (L × [0, 1 / 2])` for a local collar `c` of a neighbourhood `D` of `z` in `∂M`
(`SymplecticGeometry.exists_isCollar_boundary_of_mem_nhds`) and a compact neighbourhood `L` of
`z` in `D`, small enough that `D` is a neighbourhood in `∂M` of each of its points and that
`K ⊆ W` (by the tube lemma, Mathlib's `generalized_tube_lemma`). The isomorphism is then
`TauCeti.IsCollar.isIso_singularHomologyMap_ofSubsetInnerPairMap_compl_image_segments`, as the
points of positive depth of the collar lie in the interior of `M`.

## Main results

* `SymplecticGeometry.exists_isCompact_isIso_singularHomologyMap_boundary`:
  a compact neighbourhood `K ⊆ W` of `z` for which `(∂M, ∂M ∖ K) ⟶ ((M ∖ K) ∪ ∂M, M ∖ K)` is an
  isomorphism on singular homology.
* `SymplecticGeometry.exists_isCompact_forall_exists_eq_singularHomologyδOfSubset`:
  for such a `K`, every connecting image of a class of `H_•(M, (M ∖ K) ∪ ∂M)` comes from
  `H_•(∂M, ∂M ∖ K)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1: excision
  (Theorem 2.20) and the long exact sequence of a triple.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.6, Definition A.6.2: the boundary map
  through the connecting map of the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)`.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti

universe w v u

namespace SymplecticGeometry

variable {n : ℕ} (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M]

/-- **A compact collar neighbourhood of a boundary point.** Let `M` be a Hausdorff space charted
on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a space of dimension `n + 1`,
and `z` a point of `∂M`. Every neighbourhood `W` of `z` contains a compact neighbourhood `K` of
`z` for which the inclusion of pairs `(∂M, ∂M ∖ K) ⟶ ((M ∖ K) ∪ ∂M, M ∖ K)` induces isomorphisms
on singular homology in every degree, with coefficients in any abelian category with
coproducts. -/
theorem exists_isCompact_isIso_singularHomologyMap_boundary
    (hn : Module.finrank ℝ E = n + 1) (z : (f.halfSpaceModelWithCorners hf).boundary M)
    {W : Set M} (hW : W ∈ 𝓝 z.val) :
    ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 z.val ∧ K ⊆ W ∧
      ∀ (A : Type u) [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (q : ℕ),
        IsIso (TopPair.singularHomologyMap
          (TopTriple.ofSubsetInnerPairMap (X := TopCat.of M)
            (subset_union_left (s := Kᶜ) (t := (f.halfSpaceModelWithCorners hf).boundary M))
            (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
            (fun y ↦ mem_union_right _ y.property)
            (S := (((↑) : (f.halfSpaceModelWithCorners hf).boundary M → M) ⁻¹' K)ᶜ ∪ ∅)
            (fun _ hy ↦ hy.elim id False.elim)) R q) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hn ▸ Nat.succ_pos n)
  have := ChartedSpace.locallyCompactSpace (LinearMap.ker (f : E →ₗ[ℝ] ℝ))
    ((f.halfSpaceModelWithCorners hf).boundary M)
  obtain ⟨D, c, hzD, hc, hDB, hD, hcI, hσW, -⟩ :=
    exists_isCollar_boundary_of_mem_nhds M hf hn z (interior_mem_nhds.2 hW)
  set z' : D := ⟨z.val, hzD⟩
  -- The points of `c` on `∂M` have depth `0`, those of positive depth lying in the interior.
  have hcB : ∀ q, c q ∈ (f.halfSpaceModelWithCorners hf).boundary M → (q.2 : ℝ) = 0 :=
    fun q hq ↦ by
      by_contra h
      exact disjoint_left.1 (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary
        (hcI q (lt_of_le_of_ne q.2.property.1 (Ne.symm h))) hq
  -- The tube lemma: the points `c (m, t)` with `m` near `z` and `t ≤ 1 / 2` lie in `W`.
  obtain ⟨u, v, hu, -, hzu, hsv, huv⟩ := generalized_tube_lemma isCompact_singleton
    ((CollarModel.isCompact_segments (isCompact_singleton (x := z'))).image continuous_snd)
    (isOpen_interior.preimage hc.isOpenEmbedding.continuous)
    (s := {z'}) (t := Prod.snd '' CollarModel.segments {z'}) (fun q ⟨hq1, p, hp, hpq⟩ ↦ by
      have hp1 : p.1 = z' := ((CollarModel.mem_segments_iff _).1 hp).1
      have hqp : q = p := Prod.ext ((mem_singleton_iff.1 hq1).trans hp1.symm) hpq.symm
      rw [hqp]
      rw [IsCollar.collarSegment_eq_image_segment, ← CollarModel.segments_singleton] at hσW
      exact hσW (mem_image_of_mem c hp))
  -- The open set of `∂M` of the points near `z` of which `D` is a neighbourhood in `∂M`.
  obtain ⟨u', hu', hu'u⟩ := (IsEmbedding.inclusion hDB).isInducing.isOpen_iff.1 hu
  have hzO : (⟨z.val, hDB hzD⟩ : (f.halfSpaceModelWithCorners hf).boundary M) ∈
      interior (Subtype.val ⁻¹' D) ∩ u' := by
    refine ⟨mem_interior_iff_mem_nhds.2 (preimage_coe_mem_nhds_subtype.2 hD), ?_⟩
    have : z' ∈ inclusion hDB ⁻¹' u' := hu'u ▸ hzu rfl
    exact this
  obtain ⟨C, hC, hzC, hCO⟩ := exists_compact_subset (isOpen_interior.inter hu') hzO
  set L : Set D := inclusion hDB ⁻¹' C
  have hCD : C ⊆ range (inclusion hDB) := fun x hx ↦
    ⟨⟨x, interior_subset (s := Subtype.val ⁻¹' D) (hCO hx).1⟩, rfl⟩
  have hL : IsCompact L := (IsEmbedding.inclusion hDB).isInducing.isCompact_preimage' hC hCD
  have hLz : L ∈ 𝓝 z' :=
    (continuous_inclusion hDB).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hzC)
  have hLB : ∀ m ∈ L, D ∈ 𝓝[(f.halfSpaceModelWithCorners hf).boundary M] (m : M) :=
    fun m hm ↦ preimage_coe_mem_nhds_subtype.1 (mem_interior_iff_mem_nhds.1 (hCO hm).1)
  have hLu : L ⊆ u := fun m hm ↦ by
    rw [← hu'u]
    exact (hCO hm).2
  refine ⟨c '' CollarModel.segments L, hc.isCompact_image_segments hL, ?_, ?_, ?_⟩
  · -- `c (L × [0, 1 / 2])` contains the open set `c (L × [0, 1 / 2))` around `c (z, 0) = z`.
    have hz0 : c (z', ⟨0, by norm_num⟩) = z.val := hc.apply_zero z'
    rw [← hz0]
    refine Filter.mem_of_superset (hc.isOpenEmbedding.isOpenMap.image_mem_nhds
      (prod_mem_nhds hLz ((isOpen_lt continuous_subtypeVal continuous_const).mem_nhds
        (show ((⟨0, by norm_num⟩ : Ico (0 : ℝ) 1) : ℝ) < 1 / 2 by norm_num)))) ?_
    exact image_mono fun q hq ↦ (CollarModel.mem_segments_iff _).2 ⟨hq.1, le_of_lt hq.2⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [CollarModel.mem_segments_iff] at hq
    exact interior_subset (huv ⟨hLu hq.1,
      hsv ⟨(z', q.2), (CollarModel.mem_segments_iff _).2 ⟨rfl, hq.2⟩, rfl⟩⟩)
  · intro A _ _ _ R q
    -- The pair `(∂M, (↑⁻¹' K)ᶜ ∪ ∅)` is `(∂M, (↑⁻¹' K)ᶜ)`.
    have key : ∀ (S : Set ((f.halfSpaceModelWithCorners hf).boundary M))
        (_ : S = (((↑) : (f.halfSpaceModelWithCorners hf).boundary M → M) ⁻¹'
          (c '' CollarModel.segments L))ᶜ)
        (hSK : MapsTo (TopCat.ofHom (ContinuousMap.subtypeVal
          ((f.halfSpaceModelWithCorners hf).boundary M))) S (c '' CollarModel.segments L)ᶜ),
        IsIso (TopPair.singularHomologyMap
          (TopTriple.ofSubsetInnerPairMap (X := TopCat.of M)
            (subset_union_left (s := (c '' CollarModel.segments L)ᶜ)
              (t := (f.halfSpaceModelWithCorners hf).boundary M))
            (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
            (fun y ↦ mem_union_right _ y.property) (S := S) hSK) R q) := by
      rintro S rfl _
      exact hc.isIso_singularHomologyMap_ofSubsetInnerPairMap_compl_image_segments hcB R hDB hL
        hLB q
    exact key _ (union_empty _) _

/-- **Boundary classes for the connecting map of the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)`.** Let `M`
be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a
space of dimension `n + 1`, and `z` a point of `∂M`. Every neighbourhood `W` of `z` contains a
compact neighbourhood `K` of `z` such that, for every ring `k`, every `k`-module `R` and all
degrees `q = q' + 1`, each class `α ∈ H_q(M, (M ∖ K) ∪ ∂M; R)` has a class
`γ ∈ H_q'(∂M, ∂M ∖ K; R)` whose image in `H_q'((M ∖ K) ∪ ∂M, M ∖ K; R)` is the image of `α`
under the connecting map of the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)`. -/
theorem exists_isCompact_forall_exists_eq_singularHomologyδOfSubset
    (hn : Module.finrank ℝ E = n + 1) (z : (f.halfSpaceModelWithCorners hf).boundary M)
    {W : Set M} (hW : W ∈ 𝓝 z.val) :
    ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 z.val ∧ K ⊆ W ∧
      ∀ (k : Type w) [Ring k] (R : ModuleCat.{w} k) {q q' : ℕ} (hq : q' + 1 = q)
        (α : ↑((TopPair.ofSubset (X := TopCat.of M)
          (Kᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary M)).singularHomology R q)),
        ∃ γ : ↑((TopPair.ofSubset (X := TopCat.of ((f.halfSpaceModelWithCorners hf).boundary M))
            ((((↑) : (f.halfSpaceModelWithCorners hf).boundary M → M) ⁻¹' K)ᶜ ∪ ∅)).singularHomology
            R q'),
          TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap (X := TopCat.of M)
            (subset_union_left (s := Kᶜ) (t := (f.halfSpaceModelWithCorners hf).boundary M))
            (TopCat.ofHom (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary M)))
            (fun y ↦ mem_union_right _ y.property)
            (fun _ (hy : _ ∈ (((↑) : (f.halfSpaceModelWithCorners hf).boundary M → M) ⁻¹' K)ᶜ ∪ ∅) ↦
              hy.elim id False.elim)) R q' γ =
          TopTriple.singularHomologyδOfSubset R (X := TopCat.of M)
            (subset_union_left (s := Kᶜ) (t := (f.halfSpaceModelWithCorners hf).boundary M))
            q q' hq α := by
  obtain ⟨K, hK, hKz, hKW, hiso⟩ :=
    exists_isCompact_isIso_singularHomologyMap_boundary M hf hn z hW
  refine ⟨K, hK, hKz, hKW, fun k _ R q q' hq α ↦ ?_⟩
  have := hiso (ModuleCat.{w} k) R q'
  exact (ConcreteCategory.bijective_of_isIso _).2 _

end SymplecticGeometry

end
