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
on an `(n + 1)`-dimensional real vector space `E`, with the half-space model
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

The set `K` is `c (L × [0, 1 / 2])` for a local collar `c`, with values in `W`, of a set `D`
open in `∂M` and containing `z` (`SymplecticGeometry.exists_isCollar_boundary_of_mem_nhds`), and
a compact neighbourhood `L` of `z` in `D`; it is a neighbourhood of `z` by
`TauCeti.IsCollar.image_segments_mem_nhds`. The isomorphism is then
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
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1: the long exact
  sequence of a triple.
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
  obtain ⟨D, c, hzD, hc, hDB, -, -, -, -, hDo, hcW, hcB⟩ :=
    exists_isCollar_boundary_of_mem_nhds M hf hn z hW
  -- `D` is open in `∂M`, so it is locally compact and a neighbourhood in `∂M` of its points.
  have hDe : IsOpenEmbedding (inclusion hDB) :=
    ⟨IsEmbedding.inclusion hDB, by rw [range_inclusion]; exact hDo⟩
  have := hDe.locallyCompactSpace
  have hLB : ∀ m : D, D ∈ 𝓝[(f.halfSpaceModelWithCorners hf).boundary M] (m : M) :=
    fun m ↦ preimage_coe_mem_nhds_subtype.1 (hDo.mem_nhds (x := ⟨m, hDB m.property⟩) m.property)
  obtain ⟨L, hL, hLz⟩ := exists_compact_mem_nhds (⟨z.val, hzD⟩ : D)
  refine ⟨c '' CollarModel.segments L, hc.isCompact_image_segments hL,
    hc.image_segments_mem_nhds hLz, (image_subset_range _ _).trans hcW, ?_⟩
  intro A _ _ _ R q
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
      (fun m _ ↦ hLB m) q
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
      ∀ (k : Type u) [Ring k] (R : ModuleCat.{w} k) {q q' : ℕ} (hq : q' + 1 = q)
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
