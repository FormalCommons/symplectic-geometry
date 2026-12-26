/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.AllChildren
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Energy.Surface

/-!
# The merged trees of all the sphere components, down the forest

Let `x ν` be Floer trajectories whose sphere components form one forest `Fin k`, with parent map
`p`, through equivalences `f ν`, and let every component `a`, read through a Möbius map `g ν a`
that sends `∞` to its node toward its parent, have a limit `L a` that does not bubble at `∞`,
as `Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
(`SphereComponentLimits.lean`) provides along a subsequence. This file merges, for every
component `a`, the limit of `a` with those of all its descendants into one tree of spheres.

The proof is a well-founded induction from the leaves of the forest, since the parent map of the
domain of a trajectory has no cycles (`TrajectoryDomain.wellFounded_parent`). At a component `a`,
the children that already have a tree are merged with the limit of `a` by
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_sum_eq_zero`
(`AllChildren.lean`); a child without a tree has total energy `0` over its descendants and is
left out. The trees of the children are pseudoholomorphic for the structure at the limit point of
the simplex of the child, which is that of `a`, since a component and its parent are attached at
the same point of the same cylinder (`TrajectoryDomain.attachmentPoint_of_parent_eq_some`). The
sums of energies over the descendants split child by child
(`SymplecticGeometry.sum_isAncestor_eq_add_sum_sum`).

A tree of spheres of every limit `L d`, with its trees at the bubbling points
(`Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`), is fixed once for the whole forest
and given to every merge step. The identity of `AllChildren.lean` then carries along, for any
function on maps that vanishes on constant maps, such as the energy or the spherical class: its
sum over the merged tree of `a` is its sum over the spheres of the fixed trees of `a` and of its
descendants, split child by child in the same way. The energies come from this identity at the
energy, which vanishes on constant maps (`SmoothTwoForm.energy_const`), and from
`Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`, which turns the sum over the
fixed tree of `a` into `(L a).totalEnergy`.

The trees and the energies are data of the limits, which do not change along a subsequence, so
no further subsequence is needed.

## Main results

* `Trajectory.exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero`: for every component
  `a`, either a stable tree of smooth, pseudoholomorphic, attached spheres, whose root sphere
  takes the value of the limit sphere of `a` at `∞`, and whose energies add up, over `a` and its
  descendants, to the energies of their limit spheres plus their masses; or that sum is `0`. It
  also fixes a tree of spheres of every limit, and the sum over the merged tree of any function
  vanishing on constant maps is its sum over the fixed trees of `a` and its descendants; in the
  second case, that sum is `0`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open SymplecticGeometry (complexCurveOrientation)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure IsAncestor)

namespace SymplecticGeometry.Floer.Trajectory

open TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

open Classical in
/-- **The merged trees of all the sphere components.** There is a positive function `δ₀` on the
simplex with the following property. Let `x ν` be trajectories whose sphere components form the
forest `Fin k` with parent map `p`, through equivalences `f ν`; let `g ν a` be pseudoholomorphic
Möbius maps sending `∞` to the node of `f ν a` toward its parent; and let `L a` be a limit of the
components `f ν a` read through `g ν a`, for gaps `η a < δ₀ (L a).b₀`, that does not bubble at
`∞`, such that the values of `f ν a` at that node tend to `(L a).w₀ ∞`.

Then there are, for every component `d`, a tree `T d` of `L d` with spheres `u d`, with its trees
at the bubbling points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), such that, for every
component `a`, writing `E a` for the sum, over `a` and its descendants `d` in the forest, of the
energy of `(L d).w₀` plus the masses of the bubbling points of both charts of `L d`, one of the
following holds:

* there are a tree `R` with spheres `U` that are attached, smooth and `σ.J (L a).b₀`-holomorphic,
  whose root sphere takes the value `(L a).w₀ ∞` at `∞`, on which every level with a constant
  sphere has at least two children, and whose energies add up to `E a`; moreover, for every
  function `φ` on maps `OnePoint ℂ → M`, with values in an additive commutative monoid, that
  vanishes on constant maps, the sum of `φ` over the spheres `U` is the sum, over `a` and its
  descendants `d`, of the sums of `φ` over the spheres `u d`;
* `E a = 0`, and for every such `φ`, the sum, over `a` and its descendants `d`, of the sums of
  `φ` over the spheres `u d` is `0`.

This does not say that the root sphere of the tree is `(L a).w₀`. -/
theorem exists_pos_forall_bubbleLevelTree_or_sum_isAncestor_eq_zero {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃k : ℕ⦄ ⦃p : Fin k → Option (Fin k)⦄
      ⦃f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν)) →
      ∀ ⦃g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν a, g ν a ∞ =
          (flagPoint (x ν).domain.data ((x ν).domain.parentDart (f ν a))).2 ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν a)) →
      ∀ ⦃δ : ℝ⦄ ⦃η : Fin k → ℝ⦄ (L : ∀ a, SphereBubbleTreeLimit (γx := fun _ ↦ γx)
        (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ (η a) x (fun ν ↦ f ν a) (fun ν ↦ g ν a)),
      (∀ a, η a < δ₀ (L a).b₀) → (∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z) →
      (∀ a, Tendsto (fun ν ↦ (x ν).sphereMap (f ν a).property (g ν a ∞)) atTop
        (𝓝 ((L a).w₀ ∞))) →
      ∃ (T : Fin k → BubbleLevelTree 0) (u : ∀ d, (T d).ι → OnePoint ℂ → M),
      (∀ d, (L d).IsBubbleLevelTreeOf (T d) (u d)) ∧
      ∀ a, (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          R.IsAttached U ∧ U R.root ∞ = (L a).w₀ ∞ ∧
          (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
          (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
          (∀ X, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (σ.J (L a).b₀) (U X)) ∧
          ∑ X, ω.energy (σ.J (L a).b₀)
              (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
              (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
            ∑ d with IsAncestor p a d, (L d).totalEnergy ∧
          ∀ {β : Type} [AddCommMonoid β] (φ : (OnePoint ℂ → M) → β),
            (∀ m, φ (fun _ ↦ m) = 0) →
            ∑ X, φ (U X) = ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) ∨
        (∑ d with IsAncestor p a d, (L d).totalEnergy = 0 ∧
          ∀ {β : Type} [AddCommMonoid β] (φ : (OnePoint ℂ → M) → β),
            (∀ m, φ (fun _ ↦ m) = 0) → ∑ d with IsAncestor p a d, ∑ c, φ (u d c) = 0) := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_or_sum_eq_zero σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x k p f hp g hg δ η L hη hL0 hL ↦ ?_⟩
  have hpar {ν : ℕ} {a b : Fin k} (hab : p b = Option.some a) :
      (x ν).domain.parent (f ν b) = Option.some (f ν a) := by
    rw [hp, hab, Option.map_some]
  -- The forest has no cycles, as the parent map of the domain of `x 0` has none.
  have hwf : WellFounded fun i j : Fin k ↦ p i = Option.some j :=
    Subrelation.wf (fun {i j} hij ↦ hpar (ν := 0) hij)
      (InvImage.wf (f 0) (x 0).domain.wellFounded_parent)
  -- A component and its parent have the same limit point of the simplex.
  have hb₀ {a b : Fin k} (hab : p b = Option.some a) : (L b).b₀ = (L a).b₀ := by
    refine tendsto_nhds_unique (L b).tendsto_curve ((L a).tendsto_curve.congr fun ν ↦ ?_)
    rw [(x ν).domain.attachedIndex_of_parent_eq_some (hpar hab),
      (x ν).domain.attachmentPoint_of_parent_eq_some (hpar hab)]
  -- One tree of spheres of every limit, for all the merge steps.
  choose T u hTu using fun d ↦ (L d).exists_bubbleLevelTree (hL0 d)
  refine ⟨T, u, hTu, ?_⟩
  set En : Fin k → ℝ := fun d ↦ (L d).totalEnergy
  intro a
  induction a using hwf.induction with
  | _ a ih =>
  -- The children of `a` that have a tree.
  set P : Fin k → Prop := fun b ↦ ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
    R.IsAttached U ∧ U R.root ∞ = (L b).w₀ ∞ ∧
    (∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∧
    (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
    (∀ X, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J (L b).b₀) (U X)) ∧
    ∑ X, ω.energy (σ.J (L b).b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) = ∑ d with IsAncestor p b d, En d ∧
    ∀ {β : Type} [AddCommMonoid β] (φ : (OnePoint ℂ → M) → β),
      (∀ m, φ (fun _ ↦ m) = 0) → ∑ X, φ (U X) = ∑ d with IsAncestor p b d, ∑ c, φ (u d c)
  choose S V hV hVr hVS hVs hVJ hVsum hVφ using
    fun b : {b // p b = Option.some a ∧ P b} ↦ b.property.2
  obtain ⟨-, -, hres⟩ := H (a := fun ν ↦ f ν a) (b := fun b ν ↦ f ν b.val)
    (fun ν ↦ (f ν).injective.comp Subtype.val_injective) (fun b ν ↦ hpar b.property.1)
    (g := fun ν ↦ g ν a) (fun ν ↦ (hg ν a).2) (g' := fun b ν ↦ g ν b.val)
    (fun b ν ↦ (hg ν b.val).1)
    (v := fun b ↦ (L b.val).w₀ ∞) (fun b ↦ hL b.val) (L a) (hη a) (hL0 a)
    (y := fun b ν ↦ (g ν a).symm ((x ν).domain.flagPointToward (f ν a) (f ν b.val)))
    (fun b ↦ .of_forall fun ν ↦ (g ν a).apply_symm_apply _) hV hVr hVS hVs
    (fun b j ↦ hb₀ b.property.1 ▸ hVJ b j) (hTu a)
  -- A sum over the descendants of `a`, child by child, where a child without a tree adds `0`.
  have hsplit {γ : Type} [AddCommMonoid γ] (G : Fin k → γ)
      (hG : ∀ b, p b = Option.some a → ¬P b → ∑ d with IsAncestor p b d, G d = 0) :
      ∑ d with IsAncestor p a d, G d =
        G a + ∑ b : {b // p b = Option.some a ∧ P b}, ∑ d with IsAncestor p b.val d, G d := by
    rw [SymplecticGeometry.sum_isAncestor_eq_add_sum_sum hwf a G]
    congr 1
    rw [← Finset.sum_filter_of_ne (p := P) fun b hb hne ↦ ?_, Finset.filter_filter,
      Finset.sum_subtype (p := fun b ↦ p b = Option.some a ∧ P b) _ fun b ↦ by simp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    by_contra hPb
    exact hne (hG b hb hPb)
  have hsum : ∑ d with IsAncestor p a d, En d = En a + ∑ b : {b // p b = Option.some a ∧ P b},
      ∑ j, ω.energy (σ.J (L a).b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ)) (V b j) := by
    rw [hsplit En fun b hb hPb ↦ ((ih b hb).resolve_left hPb).1]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← hVsum b, hb₀ b.property.1]
  have hsumφ {γ : Type} [AddCommMonoid γ] (φ : (OnePoint ℂ → M) → γ)
      (hφ : ∀ m, φ (fun _ ↦ m) = 0) :
      ∑ d with IsAncestor p a d, ∑ c, φ (u d c) =
        ∑ c, φ (u a c) + ∑ b : {b // p b = Option.some a ∧ P b}, ∑ j, φ (V b j) := by
    rw [hsplit (fun d ↦ ∑ c, φ (u d c)) fun b hb hPb ↦ ((ih b hb).resolve_left hPb).2 φ hφ]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ (hVφ b φ hφ).symm
  -- The energy vanishes on constant maps, and its sum over the tree of `L a` is its total energy.
  have hF (m : M) : ω.energy (σ.J (L a).b₀)
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (complexCurveOrientation ℂ (OnePoint ℂ)) (fun _ ↦ m) = 0 :=
    SmoothTwoForm.energy_const m
  rcases hres with ⟨R, U, hUA, hroot, hstab, hUs, hUJ, hUφ⟩ | hφ0
  · exact .inl ⟨R, U, hUA, hroot, hstab, hUs, hUJ,
      by rw [hUφ _ hF, (hTu a).sum_energy, hsum], fun φ hφ ↦ by rw [hUφ φ hφ, hsumφ φ hφ]⟩
  · have h0 := hφ0 _ hF
    rw [(hTu a).sum_energy] at h0
    exact .inr ⟨by rw [hsum]; exact h0, fun φ hφ ↦ by rw [hsumφ φ hφ]; exact hφ0 φ hφ⟩

end SymplecticGeometry.Floer.Trajectory

end
