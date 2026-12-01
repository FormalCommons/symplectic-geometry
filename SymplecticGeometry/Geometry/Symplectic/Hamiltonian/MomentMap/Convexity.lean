/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.FixedComponent

/-!
# The convexity theorem of Atiyah and Guillemin–Sternberg

Let a torus `G` act smoothly on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ : M → 𝔤*`. The theorem of Atiyah and
Guillemin–Sternberg collects the following facts about `μ` and the fixed set `M^G`:

* `M^G` has finitely many connected components, by Tau Ceti's
  `TauCeti.finite_connectedComponents_fixedPoints_of_compactSpace`;
* each of them is a symplectic submanifold, by the theorem
  `exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints_of_compactSpace` of
  `Geometry/Symplectic/Manifold/FixedComponent.lean`;
* `μ` is constant on each of them, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_isPreconnected`;
* `μ` takes finitely many values on `M^G`, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`, so the image is a polytope;
* the image of `μ` is the convex hull of these values, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`;
* every nonempty fibre of `μ` is connected, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton`.

The results of Tau Ceti are stated in Tau Ceti's sign for moment maps; the theorem
`SymplecticGeometry.atiyah_guillemin_sternberg` is stated in the opposite sign, that of the plan,
for which `fun x ↦ -μ x` is a moment map in Tau Ceti's sense. Convexity, the convex hull and the
fibres are unchanged by the sign, up to negation. Tau Ceti's global results assume `M`
connected; here `M` need only be preconnected, the empty manifold being trivial.

## Main results

* `SymplecticGeometry.atiyah_guillemin_sternberg`: the convexity theorem of Atiyah and
  Guillemin–Sternberg, with connected fibres.

## References

* [M. F. Atiyah, *Convexity and commuting Hamiltonians*][Atiyah1982], Theorem 1.
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Theorem 5.5.1.
* [A. Cannas da Silva, *Symplectic Toric Manifolds*][CannasdaSilva2001], Theorem 1.5.1.
* [C. Bjorndahl and Y. Karshon, *Revisiting Tietze–Nakajima: local and global convexity for
  maps*][BjorndahlKarshon2010], Theorems 10 and 30.
-/

public section

open Set
open scoped ContDiff Manifold Pointwise

namespace SymplecticGeometry

open MulAction TauCeti
open scoped IsMulCommutative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [IsMulCommutative G] [CompactSpace G] [PreconnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The convexity theorem of Atiyah and Guillemin–Sternberg.** Let a torus `G` act smoothly on a
compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map
`μ`, in the sign for which `-μ` is a moment map in Tau Ceti's sense. Then:

* the fixed set `M^G` has finitely many connected components;
* each of them is a symplectic submanifold of `M`, modelled on a subspace `L` of the model space;
* `μ` is constant on each of them;
* `μ` takes finitely many values on `M^G`;
* the image of `μ` is the convex hull of these values, so a convex polytope;
* every fibre `μ⁻¹(η)` over a point of the image is connected, over critical values included.

Milestone: *Convexity and connectedness of moment-map fibers*. -/
theorem atiyah_guillemin_sternberg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) (fun x ↦ -μ x))
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Finite (ConnectedComponents (fixedPoints G M)) ∧
    (∀ x ∈ fixedPoints G M, ∃ (L : Submodule ℝ E')
        (_ : ChartedSpace L (connectedComponentIn (fixedPoints G M) x)),
        IsManifold 𝓘(ℝ, L) ∞ (connectedComponentIn (fixedPoints G M) x) ∧
        hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
          (Subtype.val : connectedComponentIn (fixedPoints G M) x → M)) ∧
    (∀ x ∈ fixedPoints G M, ∀ y ∈ connectedComponentIn (fixedPoints G M) x, μ y = μ x) ∧
    (μ '' fixedPoints G M).Finite ∧
    range μ = convexHull ℝ (μ '' fixedPoints G M) ∧
    ∀ η ∈ range μ, IsConnected (μ ⁻¹' {η}) := by
  -- `μ` is the negation of the moment map `ν = -μ` in Tau Ceti's sign.
  set ν : M → Module.Dual ℝ (GroupLieAlgebra I G) := fun x ↦ -μ x
  have hμν : μ = Neg.neg ∘ ν := funext fun x ↦ (neg_neg (μ x)).symm
  have himage (s : Set M) : μ '' s = -(ν '' s) := by
    rw [hμν, image_comp, image_neg_eq_neg]
  refine ⟨finite_connectedComponents_fixedPoints_of_compactSpace 𝓘(ℝ, E') I G, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_, ?_, ?_, fun η hη ↦ ?_⟩
  · -- The fixed tangent subspace at `x` is itself a subspace of the model `E'`.
    obtain ⟨C, hC, hemb, -⟩ :=
      open SmoothTwoForm.IsNondegenerate in
      exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints_of_compactSpace
        (IG := I) hσ.isNondegenerate hG hx (L := fixedTangentSubspace 𝓘(ℝ, E') G x) rfl
    exact ⟨_, C, hC, hemb⟩
  · exact neg_inj.1 <| h.apply_eq_of_isPreconnected isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hy (mem_connectedComponentIn hx)
  · rw [himage]
    exact (h.finite_image_fixedPoints).neg
  · rcases isEmpty_or_nonempty M with hM | hM
    · simp [range_eq_empty, eq_empty_of_isEmpty]
    have : ConnectedSpace M := { toNonempty := hM }
    rw [← image_univ, himage, himage, convexHull_neg, image_univ,
      h.range_eq_convexHull_image_fixedPoints hσ hG]
  · obtain ⟨x, rfl⟩ := hη
    have : ConnectedSpace M := { toNonempty := ⟨x⟩ }
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [hμν, preimage_comp, neg_preimage, neg_singleton]
    exact h.isPreconnected_preimage_singleton hσ hG _

end SymplecticGeometry

end
