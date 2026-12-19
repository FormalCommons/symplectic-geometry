/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Topology.OpenPartialHomeomorph.Ball
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.HalfBall.Point
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.StarConvex
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Chart
import SymplecticGeometry.Geometry.Manifold.IsManifold.HalfBall
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.HalfSpace
import SymplecticGeometry.Topology.Sheaves.KSheaf.Cofinal

/-!
# The relative cone sheaf from a half-ball to its trace on the interior

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and
`𝒢 = relativeConeHomologyZeroSheaf S hN` the sheaf of the cohomology in degree `0` of the
relative cone on `M`. Let `φ` be a chart of `M` to the half-space `{x | 0 ≤ x₀}` of
`ULift (EuclideanSpace ℝ (Fin (n + 1)))`, centred at a point `p` with `φ p` on the hyperplane
`x₀ = 0`, in the form that `SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens`
gives it, and `U = φ.chartBall p r` the open half-ball. This file shows that the restriction map
of `𝒢` from `U` to `U ∩ M°` is an isomorphism.

Sections of `𝒢` over an open set are those of the presheaf of the K-sheaf
`relativeConeHomologyZeroKSheaf S hN`, so `TopCat.KPresheaf.isIso_toPresheaf_map_of_cofinal`
applies, with the closed half-balls `K m = φ⁻¹ (closedBall (φ p) sₘ)`, cofinal among the compact
subsets of `U`, and their parts `L m = φ⁻¹ (closedBall (φ p) sₘ ∩ {x₀ ≥ εₘ})`, cofinal among the
compact subsets of `U ∩ M°`, for `sₘ ↑ r` and `εₘ ↓ 0`. The restriction from `K m` to `L m` is an
isomorphism since both restrict isomorphically to the point `q` that `φ` reads as
`φ p + (sₘ / 2) e`, `e` the first unit vector:
`SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_halfBall_point` for `K m`, and, as
`L m` is convex about `φ q` and lies in `M°`,
`SymplecticGeometry.isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_boundary` for
`L m`.

## Main results

* `SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_halfBall_inter_halfSpace`: the
  restriction map of `relativeConeHomologyZeroKSheaf S hN` from the closed half-ball
  `φ⁻¹ (closedBall (φ p) s)` to its part `φ⁻¹ (closedBall (φ p) s ∩ {x₀ ≥ ε})`, for `s < r` and
  `0 < ε ≤ s / 2`, is an isomorphism.
* `SymplecticGeometry.isIso_relativeConeHomologyZeroSheaf_map_chartBall_inf_interiorOpens`: the
  restriction map of `relativeConeHomologyZeroSheaf S hN` from the open half-ball `U` to
  `U ⊓ M°` is an isomorphism.
* `SymplecticGeometry.exists_isIso_relativeConeHomologyZeroSheaf_map_inf_interiorOpens`: every
  open neighbourhood of a point of `M° ∪ int N` contains an open neighbourhood `V` of it for which
  the restriction map from `V` to `V ⊓ M°` is an isomorphism, the hypothesis of
  `TopologicalSpace.Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4).
-/

public section

open CategoryTheory Opposite Set Metric TopologicalSpace Topology TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ)

/-- **The relative cone K-sheaf from a closed half-ball to its part away from the boundary.** Let
`M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset, and `φ`, `p`, `r`
as in `SymplecticGeometry.isIso_relativeConeHomologyZeroKSheaf_map_halfBall_point`. For `s < r`
and `0 < ε ≤ s / 2`, the restriction map of `relativeConeHomologyZeroKSheaf S hN` from
`B = φ⁻¹ (closedBall (φ p) s)` to `L = φ⁻¹ (closedBall (φ p) s ∩ {x | ε ≤ x₀})` is an
isomorphism. -/
theorem isIso_relativeConeHomologyZeroKSheaf_map_halfBall_inter_halfSpace
    (hN : IsTameBoundarySubset n N) {p : M}
    (φ : OpenPartialHomeomorph M {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) |
      0 ≤ euclideanHalfSpaceFunctional (n + 1) x}) {r : ℝ}
    (hp : p ∈ φ.source) (hp0 : euclideanHalfSpaceFunctional (n + 1) (φ p) = 0)
    (hr : closedBall (φ p) r ⊆ φ.target)
    (hint : ∀ y ∈ φ.source,
      y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < euclideanHalfSpaceFunctional (n + 1) (φ y))
    (hW : φ.chartBall p r ⊆ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    {s : ℝ} (hsr : s < r) {ε : ℝ} (hε0 : 0 < ε) (hεs : ε ≤ s / 2) {B L : Compacts M}
    (hLB : L ≤ B) (hB : (B : Set M) = φ.symm '' closedBall (φ p) s)
    (hL : (L : Set M) = φ.symm '' (closedBall (φ p) s ∩
      {x | ε ≤ euclideanHalfSpaceFunctional (n + 1) x})) :
    IsIso ((relativeConeHomologyZeroKSheaf S hN).obj.map (homOfLE hLB).op) := by
  let F := euclideanHalfSpaceFunctional (n + 1)
  set e : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) :=
    ULift.up (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
  have hFe : F e = 1 := by simp [F, e]
  have he : ‖e‖ = 1 := by simp [e]
  have hball : closedBall (φ p) s ⊆ φ.target := (closedBall_subset_closedBall hsr.le).trans hr
  set T : Set {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) | 0 ≤ F x} :=
    closedBall (φ p) s ∩ Subtype.val ⁻¹' {y | ε ≤ F y}
  have hTc : IsCompact T :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (F.continuous.comp continuous_subtypeVal))
  -- the point `q` that `φ` reads as `φ p + (s / 2) e` lies in `L`
  have hqF : 0 ≤ F ((φ p : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) + (s / 2) • e) :=
    StrongDual.nonneg_apply_add_smul hFe (φ p).property (by linarith)
  obtain ⟨x, hxv⟩ : ∃ x : {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) | 0 ≤ F x},
      (x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) = φ p + (s / 2) • e :=
    ⟨⟨_, hqF⟩, rfl⟩
  have hxF : F x = s / 2 := by
    rw [hxv, map_add, map_smul, hp0, hFe, smul_eq_mul, mul_one, zero_add]
  have hxB : x ∈ closedBall (φ p) s := by
    rw [mem_closedBall, Subtype.dist_eq, hxv, dist_self_add_left, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hxT : x ∈ T := ⟨hxB, hεs.trans hxF.ge⟩
  have hxt := hball hxB
  set q := φ.symm x
  have hq : q ∈ φ.source := φ.map_target hxt
  have hφq : φ q = x := φ.right_inv hxt
  have hqL : ({q} : Compacts M) ≤ L := by
    rw [← SetLike.coe_subset_coe, Compacts.coe_singleton, singleton_subset_iff, hL]
    exact ⟨x, hxT, rfl⟩
  -- `T` is convex in the ambient space, so star-convex about `φ q`
  have hTconv : StarConvex ℝ ((φ q : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))))
      (Subtype.val '' T) := by
    refine Convex.starConvex ?_ ⟨φ q, by rw [hφq]; exact hxT, rfl⟩
    rw [image_inter_preimage, Subtype.image_closedBall]
    exact ((convex_closedBall _ _).inter (convex_halfSpace_ge F.toLinearMap.isLinear _)).inter
      (convex_halfSpace_ge F.toLinearMap.isLinear _)
  have h₁ := isIso_relativeConeHomologyZeroKSheaf_map_halfBall_point S hN φ hp hp0 hr hint hW
    hsr hFe (t := s / 2) (by linarith) (by rw [he]; linarith) (by rw [he]; linarith) hq
    (by rw [hφq, hxv]) (hqL.trans hLB) hB (Compacts.coe_singleton q)
  have h₂ : IsIso ((relativeConeHomologyZeroKSheaf S hN).obj.map (homOfLE hqL).op) := by
    rw [isIso_relativeConeHomologyZeroKSheaf_obj_map_iff]
    exact isIso_homologyMap_relativeConeKPresheafOf_map_singleton_of_boundary S (𝓡∂ (n + 1))
      hN.subset_boundary F.continuous φ (fun y hy h ↦ (hint y hy).2 h) hq hTc
      (inter_subset_left.trans hball) (fun y hy ↦ hε0.trans_le hy.2) (by rw [hφq]; exact hxT)
      hTconv hL n
  rw [← homOfLE_comp hqL hLB, op_comp, Functor.map_comp] at h₁
  exact IsIso.of_isIso_comp_right _ ((relativeConeHomologyZeroKSheaf S hN).obj.map
    (homOfLE hqL).op)

/-- **The relative cone sheaf from a half-ball to its trace on the interior.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset, and `φ` a chart of `M` to
the half-space `{x | 0 ≤ x₀}` of `ULift (EuclideanSpace ℝ (Fin (n + 1)))` with `p` in its source,
`φ p` on the hyperplane `x₀ = 0`, the closed ball of radius `r > 0` about `φ p` in its target, a
point of its source interior to `M` exactly when `φ` reads it with `x₀ > 0`, and the half-ball
`φ.chartBall p r` inside `M° ∪ int N`, as
`SymplecticGeometry.exists_halfBall_subset_interiorUnionInteriorOpens` gives it. Then the
restriction map of `relativeConeHomologyZeroSheaf S hN` from the open half-ball
`U = φ.chartBall p r` to `U ⊓ M°` is an isomorphism. -/
theorem isIso_relativeConeHomologyZeroSheaf_map_chartBall_inf_interiorOpens
    (hN : IsTameBoundarySubset n N) {p : M}
    (φ : OpenPartialHomeomorph M {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) |
      0 ≤ euclideanHalfSpaceFunctional (n + 1) x}) {r : ℝ} (hr0 : 0 < r)
    (hp : p ∈ φ.source) (hp0 : euclideanHalfSpaceFunctional (n + 1) (φ p) = 0)
    (hr : closedBall (φ p) r ⊆ φ.target)
    (hint : ∀ y ∈ φ.source,
      y ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < euclideanHalfSpaceFunctional (n + 1) (φ y))
    (hW : φ.chartBall p r ⊆ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N)
    {U : Opens M} (hU : (U : Set M) = φ.chartBall p r) :
    IsIso ((relativeConeHomologyZeroSheaf S hN).presheaf.map
      (homOfLE (inf_le_left : U ⊓ (𝓡∂ (n + 1)).interiorOpens M ≤ U)).op) := by
  let F := euclideanHalfSpaceFunctional (n + 1)
  -- the radii `s m = r - r / (m + 2)` increase to `r`, the heights `ε m` decrease to `0`
  set s : ℕ → ℝ := fun m ↦ r - r / (m + 2)
  set ε : ℕ → ℝ := fun m ↦ r / (2 * (m + 2))
  have hsr (m : ℕ) : s m < r := sub_lt_self _ (by positivity)
  have hε0 (m : ℕ) : 0 < ε m := by positivity
  have hεs (m : ℕ) : ε m ≤ s m / 2 := by
    simp only [ε, s]
    rw [div_le_iff₀ (by positivity)]
    have : r / (m + 2) * (m + 2) = r := div_mul_cancel₀ _ (by positivity)
    nlinarith [div_pos hr0 (by positivity : (0 : ℝ) < m + 2)]
  have hsm : Monotone s := fun a b h ↦ by
    simp only [s]
    gcongr
  have hεm : Antitone ε := fun a b h ↦ by
    simp only [ε]
    gcongr
  have hsmall {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, r / (m + 2) < δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (r / δ)
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hδ] at hm
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hball (m : ℕ) : closedBall (φ p) (s m) ⊆ φ.target :=
    (closedBall_subset_closedBall (hsr m).le).trans hr
  have hU' : φ.symm '' ball (φ p) r = U := by
    rw [hU, φ.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans hr)]
    ext y
    rw [φ.mem_chartBall, mem_inter_iff, mem_preimage]
  -- the closed half-balls `K m` and their parts `L m` where `x₀ ≥ ε m`
  set T : ℕ → Set {x : ULift.{w} (EuclideanSpace ℝ (Fin (n + 1))) | 0 ≤ F x} :=
    fun m ↦ closedBall (φ p) (s m) ∩ {x | ε m ≤ F x}
  have hTc (m : ℕ) : IsCompact (T m) :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (F.continuous.comp continuous_subtypeVal))
  let K : ℕ → Compacts M := fun m ↦
    ⟨φ.symm '' closedBall (φ p) (s m), φ.isCompact_symm_image_closedBall_halfSpace (hball m)⟩
  let L : ℕ → Compacts M := fun m ↦
    ⟨φ.symm '' T m, (hTc m).image_of_continuousOn
      (φ.continuousOn_symm.mono (inter_subset_left.trans (hball m)))⟩
  have hK : Monotone K := fun a b h ↦
    image_mono (closedBall_subset_closedBall (hsm h))
  have hL : Monotone L := fun a b h ↦
    image_mono (inter_subset_inter (closedBall_subset_closedBall (hsm h))
      fun x (hx : ε a ≤ F x) ↦ (hεm h).trans hx)
  have hLK (m : ℕ) : L m ≤ K m := image_mono inter_subset_left
  have hKU (m : ℕ) : (K m : Set M) ⊆ U := by
    rw [← hU']
    exact image_mono (closedBall_subset_ball (hsr m))
  have hUc (C : Compacts M) (hC : (C : Set M) ⊆ U) :
      (C : Set M) ⊆ φ.source ∩ φ ⁻¹' ball (φ p) r := fun y hy ↦ by
    have := hC hy
    rw [hU, φ.mem_chartBall] at this
    exact this
  -- the radius `s m` exceeds any `s' < r` for large `m`
  have hlarge {s' : ℝ} (hs' : s' < r) : ∃ m, s' ≤ s m := by
    obtain ⟨m, hm⟩ := hsmall (sub_pos.2 hs')
    exact ⟨m, by simp only [s]; linarith⟩
  rw [relativeConeHomologyZeroSheaf_presheaf]
  refine TopCat.KPresheaf.isIso_toPresheaf_map_of_cofinal _ _ hK hL hKU ?_ ?_ ?_ hLK ?_
  · -- the `K m` are cofinal among the compact subsets of `U`
    intro C hC
    obtain ⟨s', -, hs'r, hCs', -⟩ := φ.exists_subset_symm_image_closedBall_halfSpace hr0
      (ball_subset_closedBall.trans hr) C.isCompact (hUc C hC)
    obtain ⟨m, hm⟩ := hlarge hs'r
    exact ⟨m, hCs'.trans (image_mono (closedBall_subset_closedBall hm))⟩
  · -- the `L m` lie in `U ∩ M°`
    rintro m _ ⟨x, hx, rfl⟩
    have hxt := hball m hx.1
    refine ⟨hKU m ⟨x, hx.1, rfl⟩, (hint _ (φ.map_target hxt)).2 ?_⟩
    rw [φ.right_inv hxt]
    exact (hε0 m).trans_le hx.2
  · -- the `L m` are cofinal among the compact subsets of `U ∩ M°`
    intro C hC
    obtain ⟨s', ε', -, hs'r, hε', hCs'⟩ := φ.exists_subset_symm_image_closedBall_inter_halfSpace
      hr0 (ball_subset_closedBall.trans hr) C.isCompact
      (hUc C fun y hy ↦ (hC hy).1)
      fun y hy ↦ (hint y (hUc C (fun z hz ↦ (hC hz).1) hy).1).1 (hC hy).2
    obtain ⟨m₁, hm₁⟩ := hlarge hs'r
    obtain ⟨m₂, hm₂⟩ := hsmall hε'
    have hεm₂ : ε m₂ ≤ ε' := by
      refine le_trans ?_ hm₂.le
      simp only [ε]
      gcongr
      linarith
    refine ⟨max m₁ m₂, hCs'.trans (image_mono (inter_subset_inter
      (closedBall_subset_closedBall (hm₁.trans (hsm (le_max_left _ _))))
      fun x (hx : ε' ≤ F x) ↦ ?_))⟩
    exact (hεm (le_max_right _ _)).trans (hεm₂.trans hx)
  · -- each restriction from `K m` to `L m` is an isomorphism
    intro m
    exact isIso_relativeConeHomologyZeroKSheaf_map_halfBall_inter_halfSpace S hN φ hp hp0 hr hint
      hW (hsr m) (hε0 m) (hεs m) (hLK m) (Compacts.coe_mk _ _) (Compacts.coe_mk _ _)

/-- **Small neighbourhoods on which the relative cone sheaf restricts isomorphically to the
interior.** Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset,
and `p` a point of `M° ∪ int N`. Every open neighbourhood `W` of `p` contains an open
neighbourhood `V` of `p` for which the restriction map of `relativeConeHomologyZeroSheaf S hN`
from `V` to `V ⊓ M°` is an isomorphism: for `p ∈ M°`, `V = W ⊓ M°`; otherwise an open half-ball
about `p`
(`SymplecticGeometry.isIso_relativeConeHomologyZeroSheaf_map_chartBall_inf_interiorOpens`).
This is the hypothesis of
`TopologicalSpace.Opens.isIso_stalkFunctor_map_sheafRestrictPushforwardAdjunction_unit_app`. -/
theorem exists_isIso_relativeConeHomologyZeroSheaf_map_inf_interiorOpens
    (hN : IsTameBoundarySubset n N) {p : M}
    (hp : p ∈ (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N) (W : Opens M) (hpW : p ∈ W) :
    ∃ V ≤ W, p ∈ V ∧ IsIso ((relativeConeHomologyZeroSheaf S hN).presheaf.map
      (homOfLE (inf_le_left : V ⊓ (𝓡∂ (n + 1)).interiorOpens M ≤ V)).op) := by
  by_cases hpi : p ∈ (𝓡∂ (n + 1)).interior M
  · -- `V = W ⊓ M°` lies in `M°`, so the restriction is along an isomorphism of opens
    refine ⟨W ⊓ (𝓡∂ (n + 1)).interiorOpens M, inf_le_left, ⟨hpW, hpi⟩, ?_⟩
    have := homOfLE_isIso_of_eq (inf_le_left : W ⊓ (𝓡∂ (n + 1)).interiorOpens M ⊓
      (𝓡∂ (n + 1)).interiorOpens M ≤ W ⊓ (𝓡∂ (n + 1)).interiorOpens M) (inf_right_idem _ _)
    infer_instance
  · obtain ⟨φ, r, hr0, hpφ, hp0, hr, hint, hrW⟩ :=
      exists_halfBall_subset_interiorUnionInteriorOpens hp hpi (W.isOpen.mem_nhds hpW)
    refine ⟨⟨φ.chartBall p r, φ.isOpen_chartBall p r⟩, fun y hy ↦ (hrW hy).1,
      φ.mem_chartBall_self hpφ hr0, ?_⟩
    exact isIso_relativeConeHomologyZeroSheaf_map_chartBall_inf_interiorOpens S hN φ hr0 hpφ hp0
      hr hint (fun y hy ↦ (hrW hy).2) rfl

end SymplecticGeometry

end
