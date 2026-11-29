/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression

/-!
# Paths in a triangulated space compress into its skeleta

Let `K` be a simplicial complex and `f : Realization K ≃ₜ B` a homeomorphism. Write `Bₙ` for
the image under `f` of the realization of the `n`-skeleton of `K`. This file shows:

* for `n ≥ 1`, every path of `B` between two points of `Bₙ` is homotopic, relative to its
  endpoints, to a path in `Bₙ`
  (`AbstractSimplicialComplex.exists_path_homotopic_image_range_realizationMap_skeleton`);
  for `n = 1` this says that loops of `B` at a point of the `1`-skeleton are homotopic to loops
  in the `1`-skeleton;
* for `n ≥ 1`, two points of `Bₙ` are joined in `Bₙ` exactly when they are joined in `B`
  (`AbstractSimplicialComplex.joined_image_range_realizationMap_skeleton_iff`), so `Bₙ` is path
  connected when `B` is
  (`AbstractSimplicialComplex.isPathConnected_image_range_realizationMap_skeleton`);
* for every `n`, the inclusion of `Bₙ` into `B` is `n`-connected
  (`AbstractSimplicialComplex.isNConnected_subtypeVal_image_range_realizationMap_skeleton`), so
  it is surjective on singular homology in each degree `m ≤ n`, with any coefficient ring
  (`AbstractSimplicialComplex.surjective_singularHomologyMap_image_range_realizationMap_skeleton`).

These are read off the general statements for CW complexes in Tau Ceti
(`TauCeti.exists_path_homotopic_skeletonLT`, `TauCeti.exists_joined_skeletonLT`,
`TauCeti.isNConnected_inclusion_skeletonLT`, `ContinuousMap.IsNConnected.epi_singularHomologyMap`),
applied to the CW structure `AbstractSimplicialComplex.realizationCWComplex` of the realization,
whose CW `n`-skeleton is the realization of the `n`-skeleton of `K`
(`AbstractSimplicialComplex.skeleton_realizationCWComplex`). That CW structure needs a linear
order on the vertices; the statements here do not, so the proofs choose one.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 1.26 and Corollary 4.12.
-/

public section

universe u

open Set Topology

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {B : Type*} [TopologicalSpace B]

/-- **Paths compress into the `n`-skeleton of a triangulation**, for `n ≥ 1`: if
`f : Realization K ≃ₜ B`, every path of `B` between two points of the image under `f` of the
realization of the `n`-skeleton of `K` is homotopic, relative to its endpoints, to a path in that
image. -/
theorem exists_path_homotopic_image_range_realizationMap_skeleton {n : ℕ} (hn : 0 < n)
    (f : Realization K ≃ₜ B) {a b : f '' range (realizationMap (K.skeleton_le n))}
    (γ : Path (a : B) b) :
    ∃ γ' : Path a b, (γ'.map continuous_subtypeVal).Homotopic γ := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let := realizationCWComplex K
  have hA := skeleton_realizationCWComplex K n
  have hAC : range (realizationMap (K.skeleton_le n)) ⊆ univ := subset_univ _
  -- The points of the skeleton over the endpoints.
  let a' : range (realizationMap (K.skeleton_le n)) :=
    ⟨f.symm a, by simpa [f.image_eq_preimage_symm] using a.property⟩
  let b' : range (realizationMap (K.skeleton_le n)) :=
    ⟨f.symm b, by simpa [f.image_eq_preimage_symm] using b.property⟩
  -- Read `γ` in the CW complex `univ ⊆ Realization K`.
  let e : C(B, (univ : Set (Realization K))) :=
    ⟨fun y ↦ ⟨f.symm y, mem_univ _⟩, by fun_prop⟩
  let γ₁ : Path (inclusion hAC a') (inclusion hAC b') :=
    (γ.map e.continuous).cast (Subtype.ext (by simp [e, a'])) (Subtype.ext (by simp [e, b']))
  obtain ⟨γ₂, hγ₂⟩ := TauCeti.exists_path_homotopic_skeletonLT hn hA hAC γ₁
  -- Push the compressed path back to `B`.
  let r : C((univ : Set (Realization K)), B) := ⟨fun x ↦ f x, by fun_prop⟩
  refine ⟨(γ₂.map (f.image _).continuous).cast (Subtype.ext (by simp [a']))
      (Subtype.ext (by simp [b'])), ?_⟩
  have h := (hγ₂.map r).pathCast (x₂ := (a : B)) (x₃ := (b : B)) (by simp [r, a'])
    (by simp [r, b'])
  convert h using 1 <;> ext t <;> simp [r, γ₁, e]

/-- **Two points of the `n`-skeleton of a triangulation are joined in it exactly when they are
joined in the whole space**, for `n ≥ 1`: if `f : Realization K ≃ₜ B`, two points of the image
under `f` of the realization of the `n`-skeleton are joined by a path in that image if and only
if they are joined by a path in `B`. -/
theorem joined_image_range_realizationMap_skeleton_iff {n : ℕ} (hn : 0 < n)
    (f : Realization K ≃ₜ B) {a b : f '' range (realizationMap (K.skeleton_le n))} :
    Joined (a : B) b ↔ Joined a b :=
  ⟨fun ⟨γ⟩ ↦ (exists_path_homotopic_image_range_realizationMap_skeleton hn f γ).elim
    fun γ' _ ↦ ⟨γ'⟩, fun h ↦ h.map continuous_subtypeVal⟩

/-- **The `n`-skeleton of a triangulation of a path-connected space is path connected**, for
`n ≥ 1`: if `f : Realization K ≃ₜ B` and `B` is path connected, so is the image under `f` of the
realization of the `n`-skeleton of `K`. -/
theorem isPathConnected_image_range_realizationMap_skeleton [PathConnectedSpace B] {n : ℕ}
    (hn : 0 < n) (f : Realization K ≃ₜ B) :
    IsPathConnected (f '' range (realizationMap (K.skeleton_le n))) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let := realizationCWComplex K
  obtain ⟨y⟩ := ‹PathConnectedSpace B›.nonempty
  obtain ⟨⟨x, hx'⟩, -⟩ := TauCeti.exists_joined_skeletonLT (skeleton_realizationCWComplex K n)
    (subset_univ _) ⟨f.symm y, mem_univ _⟩
  refine isPathConnected_iff_pathConnectedSpace.2 ⟨⟨⟨f x, mem_image_of_mem f hx'⟩⟩, fun a b ↦ ?_⟩
  exact (joined_image_range_realizationMap_skeleton_iff hn f).1 (PathConnectedSpace.joined _ _)

/-- **The inclusion of the `n`-skeleton of a triangulation is `n`-connected**: if
`f : Realization K ≃ₜ B`, the inclusion into `B` of the image under `f` of the realization of the
`n`-skeleton of `K` is an `n`-connected map. -/
theorem isNConnected_subtypeVal_image_range_realizationMap_skeleton (n : ℕ)
    (f : Realization K ≃ₜ B) :
    (⟨((↑) : f '' range (realizationMap (K.skeleton_le n)) → B), continuous_subtypeVal⟩ :
      C(_, B)).IsNConnected n := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let := realizationCWComplex K
  have h := TauCeti.isNConnected_inclusion_skeletonLT (skeleton_realizationCWComplex K n)
    (subset_univ _)
  exact ((f.image _).isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
    ((Homeomorph.Set.univ _).trans f).isWeakHomotopyEquivalence (by ext; simp)).2 h

/-- **The `n`-skeleton of a triangulation carries the homology up to degree `n`**: if
`f : Realization K ≃ₜ B` and `m ≤ n`, the map `H_m(Bₙ; R) → H_m(B; R)` induced by the inclusion
into `B` of the image `Bₙ` under `f` of the realization of the `n`-skeleton of `K` is surjective,
for every coefficient ring `R`. -/
theorem surjective_singularHomologyMap_image_range_realizationMap_skeleton {B : Type u}
    [TopologicalSpace B] (R : Type u) [Ring R] {m n : ℕ} (hm : m ≤ n) (f : Realization K ≃ₜ B) :
    Function.Surjective (ContinuousMap.singularHomologyMap R m
      ⟨((↑) : f '' range (realizationMap (K.skeleton_le n)) → B), continuous_subtypeVal⟩) :=
  (ModuleCat.epi_iff_surjective _).1
    ((isNConnected_subtypeVal_image_range_realizationMap_skeleton n f).epi_singularHomologyMap R hm)

end AbstractSimplicialComplex
