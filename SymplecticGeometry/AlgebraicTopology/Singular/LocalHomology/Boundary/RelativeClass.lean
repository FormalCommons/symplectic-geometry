/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.RelativeHomology
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Restriction

/-!
# A relative class giving the germs of a section of the orientation sheaf

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `k` a ring, `s` a section of the
orientation sheaf `orientationSheaf k M I` over an open set `U`, and `K ⊆ U` compact. This file
gives a class `α ∈ H_(n+1)(M, (M ∖ K) ∪ ∂M; k)` whose image in `H_(n+1)(M, M ∖ x; k)` is the germ
of `s` at `x`, read through `orientationSheafStalkIsoOfMemInterior`, for every point `x` of the
interior of `M` that lies in `K`
(`SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf`).

The class comes from the relative cone at `N = ∂M`. The orientation sheaf is the sheaf of the
K-sheaf `K ↦ H⁰(cone(C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)))`
(`SymplecticGeometry.orientationSheafRelativeConeIso`), so `s` has a component on `K` in the
cohomology of the cone at `K`. Its image under
`SymplecticGeometry.relativeConeHomologyZeroToRelHomology` is `α`, and the germs of `s` at the
interior points of `K` are the restrictions of that component to the points, which
`SymplecticGeometry.relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap_of_eq`
computes.

For `M` charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f`, with the model
`f.halfSpaceModelWithCorners hf`, the class is stated with the boundary of that model
(`SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf_halfSpace`), through the
charts on `EuclideanHalfSpace (n + 1)` that `ContinuousLinearMap.euclideanHalfSpaceChartedSpace`
gives, which have the same interior and boundary. The compact set can then be taken to be a
neighbourhood of a given point `z ∈ U` inside a given neighbourhood of `z`
(`SymplecticGeometry.exists_isCompact_singularHomology_eq_germ_orientationSheaf`). With
`P = (M ∖ K) ∪ ∂M` and `Q = M ∖ K`, the hypotheses `hs`, `hP` and `hQ` of
`SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset` then hold
at a boundary point `z`. Pardon defines the boundary map of orientation sheaves through the
pair `(M, ∂M)`; on the compact set `K` it is read through the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)`.

The class propagates the comparison of germs with a class `θ ∈ H_(n+1)(M, P; k)`: if `S ⊆ U` is
compact, misses `∂M` and `P`, and `H_(n+1)(M, M ∖ S; k)` maps injectively to the local homology
at a point of `S`, then the germs of `s` at the points of `S` are the restrictions of `θ` as soon
as this holds at that point
(`SymplecticGeometry.germ_orientationSheaf_eq_of_injective_localHomologyRestriction`). Both `θ`
and the class above map to `H_(n+1)(M, M ∖ S; k)`, and their difference vanishes there since it
vanishes at that point. The injectivity holds at `x` when `S` is the image under the inverse of a
chart `φ` of a compact set star-convex about `φ x`, by Tau Ceti's
`TauCeti.isIso_localHomologyRestriction_symm_image`
(`SymplecticGeometry.germ_orientationSheaf_eq_of_starConvex_symm_image`).

## Main results

* `SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf`: for a compact `K ⊆ U`,
  a class of `H_(n+1)(M, (M ∖ K) ∪ ∂M; k)` that gives the germs of `s` at the interior points of
  `K`.
* `SymplecticGeometry.exists_singularHomology_eq_germ_orientationSheaf_halfSpace`: its form for
  `M` charted on the half-space of a nonzero functional.
* `SymplecticGeometry.exists_isCompact_singularHomology_eq_germ_orientationSheaf`: its form for
  the half-space model, with `K` a compact neighbourhood of a point inside a neighbourhood of it.
* `SymplecticGeometry.germ_orientationSheaf_eq_of_injective_localHomologyRestriction` and
  `SymplecticGeometry.germ_orientationSheaf_eq_of_starConvex_symm_image`: along a compact set
  whose homology maps injectively to the local homology at one of its points, such as a compact
  set in a chart star-convex about that point, the germs of `s` are the restrictions of a class at
  every point once they are at that one.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3, Lemma 3.27 (classes over a
  compact set are detected at its points; the propagation here needs only that the restriction
  to one point is injective, not the lemma itself).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.6.2 (the orientation sheaf of a manifold
  with boundary and its boundary map, through the connecting map of the pair `(M, ∂M)`, on a
  compact `K` that of the triple `(M, (M ∖ K) ∪ ∂M, M ∖ K)`).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set TauCeti
open scoped Manifold Topology

universe w

namespace SymplecticGeometry

section EuclideanHalfSpace

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (k : Type w) [Ring k]

/-- **A relative class giving the germs of a section of the orientation sheaf.** Let `M` be a
Hausdorff `(n + 1)`-manifold with boundary, `I` a model on a space of dimension `n + 1` that gives
`M` the interior of `𝓡∂ (n + 1)`, `s` a section of `orientationSheaf k M I` over an open `U`, and
`K ⊆ U` compact. There is a class `α ∈ H_(n+1)(M, (M ∖ K) ∪ ∂M; k)` whose image in
`H_(n+1)(M, M ∖ x; k)` is the germ of `s` at `x`, read through
`orientationSheafStalkIsoOfMemInterior`, for every point `x` of the interior of `M` outside
`(M ∖ K) ∪ ∂M`, that is, in `K`. -/
theorem exists_singularHomology_eq_germ_orientationSheaf (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) {U : Opens M}
    (s : (orientationSheaf k M I).presheaf.obj (op U)) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ α : ↑((TopPair.ofSubset (X := TopCat.of M) (Kᶜ ∪ (𝓡∂ (n + 1)).boundary M)).singularHomology
        (ModuleCat.of k k) (n + 1)),
      ∀ (x : I.interior M) (hxU : x.val ∈ U) (hxP : x.val ∉ Kᶜ ∪ (𝓡∂ (n + 1)).boundary M),
        ((orientationSheaf k M I).presheaf.germ U x.val hxU ≫
          (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hE)) s =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) (n + 1) α := by
  have hN := isTameBoundarySubset_boundary (n := n) M
  let KC : Compacts M := ⟨K, hK⟩
  refine ⟨relativeConeHomologyZeroToRelHomology (ModuleCat.of k k) ((𝓡∂ (n + 1)).boundary M)
      (Compacts.coeOrderHom (TopCat.of M)) n KC
      ((eqToHom (congrArg (fun P ↦ P.obj (op U))
          (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k) hN)) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U KC hKU ≫
        eqToHom (congrArg (fun P ↦ P.obj (op KC))
          (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k) hN)))
        ((orientationSheafRelativeConeIso k hE hI).hom.hom.app (op U) s)), fun x hxU hxP ↦ ?_⟩
  have hxK : x.val ∈ K := by
    by_contra h
    exact hxP (Or.inl h)
  have hxN : x.val ∉ (𝓡∂ (n + 1)).boundary M := fun h ↦ hxP (Or.inr h)
  have hLK : ({x.val} : Compacts M) ≤ KC := Compacts.singleton_le_iff.2 hxK
  have hL : Disjoint ((𝓡∂ (n + 1)).boundary M)
      (Compacts.coeOrderHom (TopCat.of M) ({x.val} : Compacts M)) := by
    rw [Compacts.coeOrderHom_singleton]
    exact disjoint_singleton_right.2 hxN
  have hG := orientationSheafRelativeConeIso_hom_app_comp_germ k hE hI U x hxU
  rw [relativeConeHomologyZeroIsoOfNotMem_hom _ _ _ hL,
    germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    ← (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict_map_assoc U
      (homOfLE hLK).op hKU,
    Functor.congr_hom (relativeConeHomologyZeroKSheaf_obj _ hN) (homOfLE hLK).op] at hG
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hG
  suffices h : (orientationSheafRelativeConeIso k hE hI).hom.hom.app (op U) ≫
      eqToHom (congrArg (fun P ↦ P.obj (op U))
        (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k) hN)) ≫
      (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U KC hKU ≫
      eqToHom (congrArg (fun P ↦ P.obj (op KC))
        (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k) hN)) ≫
      relativeConeHomologyZeroToRelHomology (ModuleCat.of k k) ((𝓡∂ (n + 1)).boundary M)
        (Compacts.coeOrderHom (TopCat.of M)) n KC ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
        (ModuleCat.of k k) (n + 1) =
      (orientationSheaf k M I).presheaf.germ U x.val hxU ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hE) from
    (ConcreteCategory.congr_hom h s).symm
  rw [← hG]
  refine whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ ?_)))
  exact relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap_of_eq (ModuleCat.of k k)
    n hLK hL (Compacts.coeOrderHom_singleton x.val) _

/-- **Germs of a section agree with restrictions of a class along a compact set.** In the
setting of `exists_singularHomology_eq_germ_orientationSheaf`, let `θ ∈ H_(n+1)(M, P; k)` and let
`S ⊆ U` be a compact set disjoint from `∂M` and from `P`, and `x ∈ S` an interior point such that
the restriction `H_(n+1)(M, M ∖ S; k) ⟶ H_(n+1)(M, M ∖ x; k)` is injective. If the germ of `s` at
`x`, read through `orientationSheafStalkIsoOfMemInterior`, is the image of `θ` in
`H_(n+1)(M, M ∖ x; k)`, then the same holds at every interior point `y ∈ S`. -/
theorem germ_orientationSheaf_eq_of_injective_localHomologyRestriction
    (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) {U : Opens M}
    (s : (orientationSheaf k M I).presheaf.obj (op U)) {P : Set M}
    (θ : ↑((TopPair.ofSubset (X := TopCat.of M) P).singularHomology (ModuleCat.of k k) (n + 1)))
    {S : Set M} (hS : IsCompact S) (hSU : S ⊆ U) (hSB : Disjoint S ((𝓡∂ (n + 1)).boundary M))
    (hSP : Disjoint S P) {x : I.interior M} (hxS : x.val ∈ S)
    (hinj : Function.Injective
      (localHomologyRestriction (ModuleCat.of k k) (singleton_subset_iff.2 hxS) (n + 1)))
    (hx : ((orientationSheaf k M I).presheaf.germ U x.val (hSU hxS) ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hE)) s =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
        (subset_compl_singleton_iff.2 fun h ↦ hSP.notMem_of_mem_left hxS h))
        (ModuleCat.of k k) (n + 1) θ)
    {y : I.interior M} (hyS : y.val ∈ S) :
    ((orientationSheaf k M I).presheaf.germ U y.val (hSU hyS) ≫
        (orientationSheafStalkIsoOfMemInterior k M I y).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y.val} : Set M)) hE)) s =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
        (subset_compl_singleton_iff.2 fun h ↦ hSP.notMem_of_mem_left hyS h))
        (ModuleCat.of k k) (n + 1) θ := by
  obtain ⟨α, hα⟩ := exists_singularHomology_eq_germ_orientationSheaf k hE hI s hS hSU
  have hA : Sᶜ ∪ (𝓡∂ (n + 1)).boundary M ⊆ Sᶜ :=
    union_subset subset_rfl hSB.symm.subset_compl_right
  have hP : P ⊆ Sᶜ := hSP.symm.subset_compl_right
  have hnot {z : M} (hz : z ∈ S) : z ∉ Sᶜ ∪ (𝓡∂ (n + 1)).boundary M :=
    notMem_compl_union hz (hSB.notMem_of_mem_left hz)
  have hd : TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) hA)
      (ModuleCat.of k k) (n + 1) α =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) hP)
        (ModuleCat.of k k) (n + 1) θ := by
    refine hinj ?_
    rw [singularHomologyMap_ofSubsetMap_comp_localHomologyRestriction_apply,
      singularHomologyMap_ofSubsetMap_comp_localHomologyRestriction_apply, ← hx]
    exact (hα x (hSU hxS) (hnot hxS)).symm
  rw [hα y (hSU hyS) (hnot hyS)]
  have hy := congrArg (localHomologyRestriction (ModuleCat.of k k)
    (singleton_subset_iff.2 hyS) (n + 1)) hd
  rwa [singularHomologyMap_ofSubsetMap_comp_localHomologyRestriction_apply,
    singularHomologyMap_ofSubsetMap_comp_localHomologyRestriction_apply] at hy

/-- **Germs of a section agree with restrictions of a class along a star-convex set in a
chart.** In the setting of `exists_singularHomology_eq_germ_orientationSheaf`, let
`θ ∈ H_(n+1)(M, P; k)`, `φ : M → F` an open partial homeomorphism to a real normed space and
`L ⊆ φ.target` a compact set whose image `S = φ.symm '' L` lies in `U` and is disjoint from `∂M`
and from `P`. If `x ∈ S` is an interior point, `L` is star-convex about `φ x`, and the germ of `s`
at `x`, read through `orientationSheafStalkIsoOfMemInterior`, is the image of `θ` in
`H_(n+1)(M, M ∖ x; k)`, then the same holds at every interior point `y ∈ S`. -/
theorem germ_orientationSheaf_eq_of_starConvex_symm_image
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) {U : Opens M}
    (s : (orientationSheaf k M I).presheaf.obj (op U)) {P : Set M}
    (θ : ↑((TopPair.ofSubset (X := TopCat.of M) P).singularHomology (ModuleCat.of k k) (n + 1)))
    (φ : OpenPartialHomeomorph M F) {L : Set F} (hLc : IsCompact L)
    (hLφ : L ⊆ φ.target) (hSU : φ.symm '' L ⊆ U)
    (hSB : Disjoint (φ.symm '' L) ((𝓡∂ (n + 1)).boundary M)) (hSP : Disjoint (φ.symm '' L) P)
    {x : I.interior M} (hxS : x.val ∈ φ.symm '' L) (hL : StarConvex ℝ (φ x.val) L)
    (hx : ((orientationSheaf k M I).presheaf.germ U x.val (hSU hxS) ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hE)) s =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
        (subset_compl_singleton_iff.2 fun h ↦ hSP.notMem_of_mem_left hxS h))
        (ModuleCat.of k k) (n + 1) θ)
    {y : I.interior M} (hyS : y.val ∈ φ.symm '' L) :
    ((orientationSheaf k M I).presheaf.germ U y.val (hSU hyS) ≫
        (orientationSheafStalkIsoOfMemInterior k M I y).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y.val} : Set M)) hE)) s =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
        (subset_compl_singleton_iff.2 fun h ↦ hSP.notMem_of_mem_left hyS h))
        (ModuleCat.of k k) (n + 1) θ := by
  have hx' : x.val ∈ φ.source ∧ φ x.val ∈ L := by
    obtain ⟨w, hwL, hw⟩ := id hxS
    rw [← hw, φ.right_inv (hLφ hwL)]
    exact ⟨φ.map_target (hLφ hwL), hwL⟩
  have := isIso_localHomologyRestriction_symm_image (ModuleCat.of k k) φ hL hLc hLφ hx'.1 hx'.2
    (n + 1)
  exact germ_orientationSheaf_eq_of_injective_localHomologyRestriction k hE hI s θ
    (hLc.image_of_continuousOn (φ.continuousOn_symm.mono hLφ)) hSU hSB hSP hxS
    ((ModuleCat.mono_iff_injective _).1 inferInstance) hx hyS

end EuclideanHalfSpace

section HalfSpace

variable {n : ℕ} (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0) [ChartedSpace {x : E | 0 ≤ f x} M]

/-- **A relative class giving the germs of a section of the orientation sheaf, on a half-space.**
The form of `exists_singularHomology_eq_germ_orientationSheaf` for `M` charted on the half-space
`{x | 0 ≤ f x}` of a nonzero functional `f` on a space of dimension `n + 1`. Let `I` be a model on
that space that gives `M` the interior of the model `f.halfSpaceModelWithCorners hf`, such as that
model itself, `s` a section of `orientationSheaf k M I` over an open `U`, and `K ⊆ U` compact.
There is a class `α ∈ H_(n+1)(M, (M ∖ K) ∪ ∂M; k)`, with `∂M` the boundary for the half-space
model, whose image in `H_(n+1)(M, M ∖ x; k)` is the germ of `s` at `x`, read through
`orientationSheafStalkIsoOfMemInterior`, for every point `x` of the interior of `M` outside
`(M ∖ K) ∪ ∂M`, that is, in `K`. -/
theorem exists_singularHomology_eq_germ_orientationSheaf_halfSpace
    (hn : Module.finrank ℝ E = n + 1) {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    (hI : I.interiorOpens M = (f.halfSpaceModelWithCorners hf).interiorOpens M) {U : Opens M}
    (s : (orientationSheaf k M I).presheaf.obj (op U)) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ α : ↑((TopPair.ofSubset (X := TopCat.of M)
        (Kᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary M)).singularHomology
        (ModuleCat.of k k) (n + 1)),
      ∀ (x : I.interior M) (hxU : x.val ∈ U)
        (hxP : x.val ∉ Kᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary M),
        ((orientationSheaf k M I).presheaf.germ U x.val hxU ≫
          (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hn)) s =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) (n + 1) α := by
  -- The charts on `EuclideanHalfSpace (n + 1)` that those on `{x | 0 ≤ f x}` give have the same
  -- interior and boundary.
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M
  rw [← ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace hf hn M]
  exact exists_singularHomology_eq_germ_orientationSheaf k hn
    (hI.trans (ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf hn M).symm)
    s hK hKU

/-- **A relative class giving the germs of a section of the orientation sheaf near a point.** Let
`M` be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on
a space of dimension `n + 1`, with the model `I = f.halfSpaceModelWithCorners hf`, `s` a section
of `orientationSheaf k M I` over an open `U`, `z ∈ U` and `W` a neighbourhood of `z`. There are a
compact neighbourhood `K ⊆ U ∩ W` of `z` and a class `α ∈ H_(n+1)(M, (M ∖ K) ∪ ∂M; k)` whose image
in `H_(n+1)(M, M ∖ x; k)` is the germ of `s` at `x`, read through
`orientationSheafStalkIsoOfMemInterior`, for every point `x` of the interior of `M` outside
`(M ∖ K) ∪ ∂M`, that is, in `K`.

For `z ∈ ∂M`, `P = (M ∖ K) ∪ ∂M` and `Q = M ∖ K`, this gives the hypotheses `hs`, `hP` and `hQ`
of `orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`. -/
theorem exists_isCompact_singularHomology_eq_germ_orientationSheaf
    (hn : Module.finrank ℝ E = n + 1) {U : Opens M}
    (s : (orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.obj (op U))
    {z : M} (hz : z ∈ U) {W : Set M} (hW : W ∈ 𝓝 z) :
    ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 z ∧ K ⊆ U ∧ K ⊆ W ∧
      ∃ α : ↑((TopPair.ofSubset (X := TopCat.of M)
          (Kᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary M)).singularHomology
          (ModuleCat.of k k) (n + 1)),
        ∀ (x : (f.halfSpaceModelWithCorners hf).interior M) (hxU : x.val ∈ U)
          (hxP : x.val ∉ Kᶜ ∪ (f.halfSpaceModelWithCorners hf).boundary M),
          ((orientationSheaf k M (f.halfSpaceModelWithCorners hf)).presheaf.germ U x.val hxU ≫
            (orientationSheafStalkIsoOfMemInterior k M _ x).hom ≫
            eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hn)) s =
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_compl_singleton_iff.2 hxP))
            (ModuleCat.of k k) (n + 1) α := by
  have := Manifold.locallyCompact_of_finiteDimensional (f.halfSpaceModelWithCorners hf) (M := M)
  obtain ⟨K, hKz, hKUW, hK⟩ := local_compact_nhds (Filter.inter_mem (U.isOpen.mem_nhds hz) hW)
  exact ⟨K, hK, hKz, fun y hy ↦ (hKUW hy).1, fun y hy ↦ (hKUW hy).2,
    exists_singularHomology_eq_germ_orientationSheaf_halfSpace k hf hn rfl s hK
      (fun y hy ↦ (hKUW hy).1)⟩

end HalfSpace

end SymplecticGeometry

end
