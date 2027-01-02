/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapIso
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphInterior
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapStalk
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# Naturality of the restriction map of orientation sheaves under homeomorphisms

Let `(Y, B)` and `(Y', B')` be Hausdorff manifolds with boundary of dimensions `n` and `n'`, with
`n' = n`, inside Hausdorff spaces `N` and `N'` charted with corners on models of dimensions
`n.toNat` and `n'.toNat`, with `Y ∖ B` open in `N` and `Y' ∖ B'` open in `N'`. Given
homeomorphisms `Φ : N' ≃ₜ N` and `φ : Y' ≃ₜ Y` that agree on `Y'`, this file shows that the
restriction maps `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of the two pairs
commute, on the stalks at the points of `Y'` outside `B'`, with the transports of orientation
sheaves along `Φ`
(`SymplecticGeometry.orientationSheafStalkIsoOfFinrankEqOfHomeomorph`) and along `φ`
(`TauCeti.IsManifoldBoundaryPair.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair`).

At a point of the manifold interior, all four stalks are local homology groups
(`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`), the restriction maps are the
excision isomorphisms through the manifold interiors
(`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom`, in the namespace
`TauCeti.IsManifoldBoundaryPair`),
and the transports are the maps of local homology induced by `Φ` and `φ`. The square then commutes
by the naturality of the local homology isomorphisms of local homeomorphisms,
`TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyMap`, applied to the restriction
`Y'° → Y°` of `φ`. The points of `Y'` outside `B'` are sent by `φ` to points of `Y` outside `B` by
the topological invariance of the boundary
(`TauCeti.IsManifoldBoundaryPair.coe_apply_mem_iff_of_isLocalHomeomorph`), so no hypothesis on `φ`
and the boundaries is needed.

The same holds as an equation of morphisms of sheaves on `Y'`, both for the restriction maps
`orientationSheafRestrictMap` and, for `Y ⊆ X` and `Y' ⊆ X'` with `X` and `X'` themselves charted,
for the isomorphisms `TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso`, given a
commutative square of inclusions and homeomorphisms. Both cases follow from one statement,
`hom_naturality_of_pullback_map_interior`, about morphisms `ρ : g^* 𝔬_Z ⟶ h.orientationSheaf k`
along maps `g : Y → Z` that restrict to local homeomorphisms on the manifold interior `Y°` and
whose inverse images along `Y° → Y` are comparisons along those local homeomorphisms. Both
morphisms go into the orientation sheaf of `(Y', B')`, which is a pushforward from the manifold
interior `Y'°`, so it suffices to compare their inverse images along `Y'° → Y'`
(`SymplecticGeometry.orientationSheaf_hom_ext_of_pullback_map`). There every map in sight is a
comparison `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` along a local
homeomorphism: for `ρ` by hypothesis, which holds for `orientationSheafRestrictMap` by
`pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph` and
for `pullbackOrientationSheafIso` by
`pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph`, for the
transport along `φ` by
`pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph`, and
for the transport along `Φ` by the lemma
`pullback_map_orientationSheafPullbackIsoOfFinrankEq_hom_comp_pullbackIsoOfIsLocalHomeomorph`.
The composition law `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq`,
applied through the restriction `Y'° → Y°` of `φ`, brings both sides to the comparison along
`Y'° → Z`, and what is left is a coherence of the identifications of iterated inverse images.

## Main results

* `TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafRestrictMap_hom_naturality`: the
  naturality square on stalks at a point of `Y'` outside `B'`.
* `TauCeti.IsManifoldBoundaryPair.hom_naturality_of_pullback_map_interior`: the naturality under
  homeomorphisms of morphisms into orientation sheaves that are determined on the manifold
  interior, as sheaf morphisms on `Y'`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap_naturality`: the naturality of
  `orientationSheafRestrictMap` under homeomorphisms, as sheaf morphisms on `Y'`.
* `TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso_hom_naturality`: the naturality of
  `pullbackOrientationSheafIso` under homeomorphisms, as sheaf morphisms on `Y'`.
* `TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso_hom_of_comp_eq`: the case of two pairs
  in one space `X`, related by a homeomorphism that commutes with the inclusions.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {N : Set X} [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H N]

variable {X' : Type w} [TopologicalSpace X'] {Y' B' : Set X'} [T2Space Y'] {N' : Set X'}
  [T2Space N'] {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [ChartedSpace H' N']

/-- The square of local homology behind the naturality of `orientationSheafRestrictMap`: for a
point `p` of `Y'°`, the excision isomorphism `Hₙ(N', N' ∖ {p}) ≅ Hₙ(Y', Y' ∖ {p})` through `Y'°`
followed by the map induced by `φ` is the map induced by `Φ` followed by the excision isomorphism
of `(Y, B)` at `φ p`, in any degrees that are equal. -/
private theorem localHomology_naturality_aux
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (h' : IsManifoldBoundaryPair Y' B' n) (hYN' : Y' ⊆ N')
    (hopen' : IsOpen ((↑) ⁻¹' (Y' \ B') : Set N')) (Φ : N' ≃ₜ N) (φ : Y' ≃ₜ Y)
    (hΦφ : ∀ y : Y', Φ (ContinuousMap.inclusion hYN' y) = ContinuousMap.inclusion hYN (φ y))
    (p : letI := h'.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')
    (q : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    (hpq : φ p.val = q.val)
    {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ = d₂) (h₁₃ : d₁ = d₃) (h₂₃ : d₂ = d₃) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (isOpenEmbedding_inclusion_comp_subtypeVal h' hYN' hopen').isLocalHomeomorph p d₁).inv ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y') p
        d₁).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({p.val} : Set _)) h₁₃) ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {p.val})
        (T := {q.val}) (fun _ hx ↦ φ.injective ((Set.mem_singleton_iff.1 hx).trans hpq.symm)) d₃ =
    eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k)
        ({ContinuousMap.inclusion hYN' p.val} : Set N')) h₁₂) ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) Φ.toContinuousMap
        (S := {ContinuousMap.inclusion hYN' p.val}) (T := {ContinuousMap.inclusion hYN q.val})
        (fun _ hx ↦ Φ.injective ((Set.mem_singleton_iff.1 hx).trans (by rw [hΦφ, hpq]))) d₂ ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
        q d₂).inv ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y)
        q d₂).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({q.val} : Set _)) h₂₃) := by
  let := h.chartedSpace
  let := h'.chartedSpace
  obtain ⟨q, hq⟩ := q
  dsimp only at hpq
  subst hpq
  subst h₁₂ h₁₃
  simp only [eqToHom_refl, Category.id_comp]
  have hj := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y
  have hj' := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y'
  have hf := (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
  have hf' := (isOpenEmbedding_inclusion_comp_subtypeVal h' hYN' hopen').isLocalHomeomorph
  -- the restriction `ψ : Y'° → Y°` of `φ`
  let ψ := (φ.isLocalHomeomorph).restrictModelWithCornersInterior
    (f := φ.toContinuousMap) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) rfl
  have hψ : ψ ⁻¹' {⟨φ p.val, hq⟩} ⊆ {p} := fun z hz ↦
    Subtype.ext (φ.injective (congrArg Subtype.val (Set.mem_singleton_iff.1 hz)))
  have hY : (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hj'.isLocalHomeomorph
        p d₁).hom ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) φ.toContinuousMap (S := {p.val})
        (T := {φ p.val}) (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) d₁ =
      TauCeti.localHomologyMap (ModuleCat.of k k) ψ (S := {p}) (T := {⟨φ p.val, hq⟩}) hψ d₁ ≫
        (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hj.isLocalHomeomorph
          ⟨φ p.val, hq⟩ d₁).hom :=
    TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyMap _ hj'.isLocalHomeomorph
      hj.isLocalHomeomorph (a := ψ) (F := φ.toContinuousMap) (fun _ ↦ rfl) p hψ
      (fun _ hx ↦ φ.injective (Set.mem_singleton_iff.1 hx)) d₁
  have hN : (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf' p d₁).hom ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) Φ.toContinuousMap
        (S := {ContinuousMap.inclusion hYN' p.val}) (T := {ContinuousMap.inclusion hYN (φ p.val)})
        (fun _ hx ↦ Φ.injective ((Set.mem_singleton_iff.1 hx).trans (hΦφ p.val).symm)) d₁ =
      TauCeti.localHomologyMap (ModuleCat.of k k) ψ (S := {p}) (T := {⟨φ p.val, hq⟩}) hψ d₁ ≫
        (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf ⟨φ p.val, hq⟩ d₁).hom :=
    TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyMap _ hf' hf (a := ψ)
      (F := Φ.toContinuousMap) (fun z ↦ (hΦφ z.val).symm) p hψ
      (fun _ hx ↦ Φ.injective ((Set.mem_singleton_iff.1 hx).trans (hΦφ p.val).symm)) d₁
  rw [← TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _
      hj.isLocalHomeomorph hj,
    ← TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _
      hj'.isLocalHomeomorph hj']
  refine (Iso.inv_comp_eq _).2 (hY.trans ?_)
  have := congrArg (· ≫ (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf
    ⟨φ p.val, hq⟩ d₁).inv ≫ (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
      hj.isLocalHomeomorph ⟨φ p.val, hq⟩ d₁).hom) hN
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at this
  exact this.symm

/-- **Naturality of the restriction map of orientation sheaves under homeomorphisms, on stalks off
the boundary.** Let `(Y, B)` inside `N` and `(Y', B')` inside `N'` be Hausdorff manifolds with
boundary of dimensions `n` and `n'` with `n' = n`, let `N` and `N'` be charted with corners on
models of dimensions `n.toNat` and `n'.toNat` with `Y ∖ B`, `Y' ∖ B'` open in them, and let
`Φ : N' ≃ₜ N` and `φ : Y' ≃ₜ Y` be homeomorphisms that agree on `Y'`. At a point `y` of `Y'`
outside `B'`, the stalk map of the restriction map `orientationSheafRestrictMap` of `(Y', B')` at
`y`, with its source read through `TopCat.Sheaf.stalkPullbackIso`, followed by the stalk
isomorphism of the transport of orientation sheaves along `φ`, is the stalk isomorphism of the
transport along `Φ` at `y`, followed by the identification of the stalks at `Φ y = φ y` and by
the stalk map of the restriction map of `(Y, B)` at `φ y`, again with its source read through
`stalkPullbackIso`. -/
@[reassoc]
theorem stalkFunctor_map_orientationSheafRestrictMap_hom_naturality
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) {n' : ℤ} (h' : IsManifoldBoundaryPair Y' B' n') (hn : n' = n)
    (hYN' : Y' ⊆ N') (hopen' : IsOpen ((↑) ⁻¹' (Y' \ B') : Set N'))
    (hE' : finrank ℝ E' = n'.toNat)
    (Φ : N' ≃ₜ N) (φ : Y' ≃ₜ Y)
    (hΦφ : ∀ y : Y', Φ (ContinuousMap.inclusion hYN' y) = ContinuousMap.inclusion hYN (φ y))
    (y : Y') (hy : (y : X') ∉ B') :
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN'))
        (SymplecticGeometry.orientationSheaf k N' I') y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (h'.orientationSheafRestrictMap k I' hYN' hopen' hE').hom ≫
      (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ y).hom =
    (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I' I (by rw [hE', hE, hn]) Φ
        (ContinuousMap.inclusion hYN' y)).hom ≫
      eqToHom (congrArg (SymplecticGeometry.orientationSheaf k N I).presheaf.stalk (hΦφ y)) ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) (φ y)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (φ y)).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom := by
  subst n'
  -- the stalk isomorphism of the transport along `Φ`, in local homology
  have hΦ :=
  orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    k I' I (hE'.trans hE.symm) Φ
  let := h.chartedSpace
  let := h'.chartedSpace
  have hy' : y ∈ (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y' := by
    rw [h'.interior_chartedSpace]
    exact hy
  have hφy : φ y ∈ (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y := by
    rw [h.interior_chartedSpace]
    exact (h.coe_apply_mem_iff_of_isLocalHomeomorph h' φ.isLocalHomeomorph y).not.2 hy
  let p : (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y' := ⟨y, hy'⟩
  let q : (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y := ⟨φ y, hφy⟩
  -- read the target stalk in `Hₙ(Y, Y ∖ {φ y}; k)`
  refine (cancel_mono (eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y) ↦
      G.presheaf.stalk (φ y)) (h.orientationSheaf_def k)) ≫
    (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      q).hom)).1 ?_
  have hS :=
    orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      φ p (φ y) rfl hφy
  rw [eqToHom_refl, Category.id_comp] at hS
  -- the stalk maps of the two restriction maps, read in local homology in the degrees `dim E'`
  -- and `dim E`, with the change of degree to `dim ULift ℝⁿ` moved to the right
  have hL' := (Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans
    ((Category.assoc _ _ _).trans
      (stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom k I' h' hYN'
        hopen' hE' p)))
  have hL := (Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans
    ((Category.assoc _ _ _).trans
      (stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom k I h hYN
        hopen hE q)))
  rw [orientationSheafStalkLocalHomologyIso_hom_def, TopCat.Sheaf.stalkFunctor_map_eqToHom_hom]
    at hL hL'
  simp only [← Category.assoc] at hL hL'
  rw [comp_eqToHom_iff] at hL hL'
  simp only [Category.assoc] at hL hL'
  rw [orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_hom,
    orientationSheafStalkIsoOfFinrankEqOfHomeomorph_eq_orientationSheafStalkIsoOfHomeomorph]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hΦ := hΦ ⟨_, inclusion_mem_interior I' h' hYN' hopen' hE' p⟩
      (ContinuousMap.inclusion hYN q.val) (hΦφ y) (inclusion_mem_interior I h hYN hopen hE q)
  have hA := localHomology_naturality_aux k h hYN hopen h' hYN' hopen' Φ φ hΦφ p q rfl
    (d₁ := finrank ℝ E') (d₂ := finrank ℝ E)
    (d₃ := finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))) (hE'.trans hE.symm)
    (Module.finrank_ulift_euclideanSpace_fin_eq hE').symm
    (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ hS))) ?_
  refine Eq.trans ((reassoc_of% (hL'.trans (Category.assoc _ _ _))) _) ?_
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (hL.trans (Category.assoc _ _ _)).symm))
  refine Eq.trans ?_ ((reassoc_of% hΦ) _).symm
  exact whisker_eq _ hA

section Interior

variable {Z : Type w} [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z]
  {Z' : Type w} [TopologicalSpace Z'] [T2Space Z'] [ChartedSpace H' Z']

omit [T2Space Z'] in
/-- The left side of `hom_naturality_of_pullback_map_interior` on the manifold interior `Y'°`,
for `n' = n`: write `i : Y'° → Y'` for the inclusion, read the orientation sheaf of `(Y', B')` in
the charts `h'.chartedSpace`, and let `γ : Y'° → Z` be `Φ ∘ g' ∘ i`. The inverse image along `i`
of the left side, followed by the comparison along `i`, is the identification
`i^* φ^* g^* ≅ γ^*` along `g ∘ φ ∘ i = γ`, followed by the comparison along the local
homeomorphism `γ`, for the charts of `Y'°` on `E`, and by the equality of the orientation sheaves
of `Y'°` for its two charted structures. -/
private theorem hom_naturality_of_pullback_map_interior_left
    (h : IsManifoldBoundaryPair Y B n) (hE : finrank ℝ E = n.toNat)
    (h' : IsManifoldBoundaryPair Y' B' n) (g : C(Y, Z)) (g' : C(Y', Z')) (Φ : Z' ≃ₜ Z)
    (φ : Y' ≃ₜ Y)
    (hΦφ : TopCat.ofHom g' ≫ TopCat.ofHom Φ.toContinuousMap =
      (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom ≫ TopCat.ofHom g)
    (ρ : (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).obj
      (SymplecticGeometry.orientationSheaf k Z I) ⟶ h.orientationSheaf k)
    (hg : letI := h.chartedSpace
      IsLocalHomeomorph (g.comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y))))
    (hρ : letI := h.chartedSpace
      letI := h.interiorChartedSpace hE
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)))).map
          (ρ ≫ eqToHom (h.orientationSheaf_def k)) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
            Y).isLocalHomeomorph).hom =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal _)) (g := TopCat.ofHom g)
          (h := TopCat.ofHom (g.comp (ContinuousMap.subtypeVal _))) rfl).hom.app
          (SymplecticGeometry.orientationSheaf k Z I) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _ hg).hom ≫
        eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
          ModelWithCorners.interior_eq_interior_of_boundaryless))
    (hγ : letI := h'.chartedSpace
      IsLocalHomeomorph (Φ.toContinuousMap.comp (g'.comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')))))
    (w : letI := h'.chartedSpace
      TopCat.ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')) ≫
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom ≫ TopCat.ofHom g =
        TopCat.ofHom (Φ.toContinuousMap.comp (g'.comp (ContinuousMap.subtypeVal _)))) :
    letI := h'.chartedSpace
    letI := h'.interiorChartedSpace hE
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')))).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).map ρ ≫
          (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' rfl φ).hom ≫
          eqToHom (h'.orientationSheaf_def k)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
          Y').isLocalHomeomorph).hom =
    (TopCat.Sheaf.pullbackCompCompIsoOfEq (ModuleCat.{w} k) w).hom.app
        (SymplecticGeometry.orientationSheaf k Z I) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _ hγ).hom ≫
      eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
        ModelWithCorners.interior_eq_interior_of_boundaryless) := by
  let := h.chartedSpace
  let := h'.chartedSpace
  let := h'.interiorChartedSpace hE
  simp only [Functor.map_comp, Category.assoc]
  -- read the inverse image along `(TopCat.isoOfHomeo φ).hom` as the one along `φ`
  rw [Functor.congr_hom (congrArg (TopCat.Sheaf.pullback (ModuleCat.{w} k))
      (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ)),
    show ρ = (ρ ≫ eqToHom (h.orientationSheaf_def k)) ≫ eqToHom (h.orientationSheaf_def k).symm
      by simp]
  have hφ : IsLocalHomeomorph φ.toContinuousMap := φ.isLocalHomeomorph
  have hγφ : IsLocalHomeomorph (φ.toContinuousMap.comp (ContinuousMap.subtypeVal
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y'))) :=
    hφ.comp ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
      Y').isLocalHomeomorph
  have hΨ : _ = _ ≫ (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) _ hγφ).hom ≫ _ :=
    pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k h h' φ
  simp only [Functor.map_comp, Category.assoc] at hΨ ⊢
  rw [hΨ]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
    TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc]
  -- through the restriction `ψ : Y'° → Y°` of `φ`, the comparison along `φ ∘ i` splits
  let ψ := hφ.restrictModelWithCornersInterior (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) rfl
  have hψ : IsLocalHomeomorph ψ := hφ.isLocalHomeomorph_restrictModelWithCornersInterior _ _ rfl
  have hψe : (ContinuousMap.subtypeVal _).comp ψ =
      φ.toContinuousMap.comp (ContinuousMap.subtypeVal _) := by
    ext x
    simp [ψ]
  have hjU : IsLocalHomeomorph (ContinuousMap.subtypeVal
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)) :=
    ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
      Y).isLocalHomeomorph
  have hc := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ψ (ContinuousMap.subtypeVal _)
    (φ.toContinuousMap.comp (ContinuousMap.subtypeVal _)) hψ
    hjU hγφ hψe
  rw [Iso.comp_inv_eq, Category.assoc] at hc
  rw [← Functor.mapIso_inv, Iso.eq_inv_comp, ← Iso.app_hom] at hc
  have hc' := (Iso.eq_inv_comp _).2 hc.symm
  rw [hc']
  simp only [Iso.app_inv, Functor.mapIso_hom, Category.assoc]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc,
    TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
  have hP := hρ
  simp only [Functor.map_comp, Category.assoc] at hP
  have hPψ := congrArg
    (fun t ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ)).map t) hP
  simp only [Functor.map_comp] at hPψ
  rw [reassoc_of% hPψ]
  -- change the charts of `Y°` and `Y'°` to those on `E`, then compose along `ψ`
  let cEU := h.interiorChartedSpace hE
  rw [
    pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq_assoc
    k 𝓘(ℝ, E) 𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) 𝓘(ℝ, E)
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
    (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
    ModelWithCorners.interior_eq_interior_of_boundaryless
    ModelWithCorners.interior_eq_interior_of_boundaryless ψ hψ]
  have e : (g.comp (ContinuousMap.subtypeVal _)).comp ψ =
      Φ.toContinuousMap.comp (g'.comp (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y'))) := by
    ext x
    have := ConcreteCategory.congr_hom hΦφ x.val
    simp only [TopCat.hom_comp, ConcreteCategory.hom_ofHom, ContinuousMap.comp_apply,
      ContinuousMap.subtypeVal_apply_coe, Homeomorph.coe_toContinuousMap, TopCat.isoOfHomeo_hom,
      ContinuousMap.comp_assoc, IsLocalHomeomorph.coe_restrictModelWithCornersInterior_apply,
      ψ] at this ⊢
    exact this.symm
  have hc2 := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k
    𝓘(ℝ, E) 𝓘(ℝ, E) I ψ (g.comp (ContinuousMap.subtypeVal _))
    (Φ.toContinuousMap.comp (g'.comp (ContinuousMap.subtypeVal _))) hψ hg hγ e
  rw [Iso.comp_inv_eq, ← Functor.mapIso_inv, Category.assoc, Iso.eq_inv_comp,
    Functor.mapIso_hom] at hc2
  rw [reassoc_of% hc2]
  -- what is left is a coherence of identifications of iterated inverse images
  simp only [eqToHom_trans, ← Category.assoc]
  refine eq_whisker (eq_whisker ?_ _) _
  simp only [Category.assoc]
  have key2 : ∀ (g₀ : TopCat.of Y' ⟶ TopCat.of Y) (e : g₀ = TopCat.ofHom φ.toContinuousMap)
      {l : TopCat.of ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y') ⟶ TopCat.of Z}
      (w₁ : TopCat.ofHom (ContinuousMap.subtypeVal _) ≫ TopCat.ofHom φ.toContinuousMap ≫
        TopCat.ofHom g = l)
      (w₂ : TopCat.ofHom (ContinuousMap.subtypeVal _) ≫ g₀ ≫ TopCat.ofHom g = l),
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')))).map
          (eqToHom (congrArg (fun g₀ ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) g₀).obj
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).obj
              (SymplecticGeometry.orientationSheaf k Z I))) e)) ≫
        (TopCat.Sheaf.pullbackCompCompIsoOfEq (ModuleCat.{w} k) w₁).hom.app
          (SymplecticGeometry.orientationSheaf k Z I) =
      (TopCat.Sheaf.pullbackCompCompIsoOfEq (ModuleCat.{w} k) w₂).hom.app
          (SymplecticGeometry.orientationSheaf k Z I) := by
    rintro _ rfl l w₁ w₂
    simp
  simp only [TopCat.ofHom_comp, TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app]
  exact key2 _ (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ) _ _

omit [T2Space Y] in
/-- The right side of `hom_naturality_of_pullback_map_interior` on the manifold interior `Y'°`,
for `n' = n`: with `i` and `γ` as in `hom_naturality_of_pullback_map_interior_left`, the inverse
image along `i` of the right side, followed by the comparison along `i`, is the same morphism as
there. -/
private theorem hom_naturality_of_pullback_map_interior_right (hE : finrank ℝ E = n.toNat)
    (h' : IsManifoldBoundaryPair Y' B' n) (hE' : finrank ℝ E' = n.toNat) (g : C(Y, Z))
    (g' : C(Y', Z')) (Φ : Z' ≃ₜ Z) (φ : Y' ≃ₜ Y)
    (hΦφ : TopCat.ofHom g' ≫ TopCat.ofHom Φ.toContinuousMap =
      (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom ≫ TopCat.ofHom g)
    (ρ' : (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).obj
      (SymplecticGeometry.orientationSheaf k Z' I') ⟶ h'.orientationSheaf k)
    (hg' : letI := h'.chartedSpace
      IsLocalHomeomorph (g'.comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y'))))
    (hρ' : letI := h'.chartedSpace
      letI := h'.interiorChartedSpace hE'
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')))).map
          (ρ' ≫ eqToHom (h'.orientationSheaf_def k)) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
            Y').isLocalHomeomorph).hom =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal _)) (g := TopCat.ofHom g')
          (h := TopCat.ofHom (g'.comp (ContinuousMap.subtypeVal _))) rfl).hom.app
          (SymplecticGeometry.orientationSheaf k Z' I') ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E') I' _ hg').hom ≫
        eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E')
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (Module.finrank_ulift_euclideanSpace_fin_eq hE').symm
          ModelWithCorners.interior_eq_interior_of_boundaryless))
    (hγ : letI := h'.chartedSpace
      IsLocalHomeomorph (Φ.toContinuousMap.comp (g'.comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')))))
    (w : letI := h'.chartedSpace
      TopCat.ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')) ≫
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom ≫ TopCat.ofHom g =
        TopCat.ofHom (Φ.toContinuousMap.comp (g'.comp (ContinuousMap.subtypeVal _)))) :
    letI := h'.chartedSpace
    letI := h'.interiorChartedSpace hE
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')))).map
        ((TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hΦφ.symm).hom.app
            (SymplecticGeometry.orientationSheaf k Z I) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).map
            (orientationSheafPullbackIsoOfFinrankEq k I' I (hE'.trans hE.symm) Φ).hom ≫
          ρ' ≫ eqToHom (h'.orientationSheaf_def k)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
          Y').isLocalHomeomorph).hom =
    (TopCat.Sheaf.pullbackCompCompIsoOfEq (ModuleCat.{w} k) w).hom.app
        (SymplecticGeometry.orientationSheaf k Z I) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _ hγ).hom ≫
      eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
        ModelWithCorners.interior_eq_interior_of_boundaryless) := by
  let := h'.chartedSpace
  simp only [Functor.map_comp, Category.assoc]
  have hP' := hρ'
  simp only [Functor.map_comp, Category.assoc] at hP'
  rw [hP']
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc]
  let cE' := h'.interiorChartedSpace hE'
  let cE := h'.interiorChartedSpace hE
  rw [reassoc_of%
    pullback_map_orientationSheafPullbackIsoOfFinrankEq_hom_comp_pullbackIsoOfIsLocalHomeomorph
    k 𝓘(ℝ, E') 𝓘(ℝ, E) I' I (hE'.trans hE.symm)
    ModelWithCorners.interior_eq_interior_of_boundaryless Φ
    (Φ.toContinuousMap.comp (g'.comp (ContinuousMap.subtypeVal _)))
    (g'.comp (ContinuousMap.subtypeVal _)) hγ hg' rfl]
  -- what is left is a coherence of identifications of iterated inverse images
  simp only [eqToHom_trans, ← Category.assoc]
  refine eq_whisker (eq_whisker ?_ _) _
  simp only [TopCat.Sheaf.pullbackCompIsoOfComm_hom_app, Functor.map_comp, Category.assoc]
  simp only [TopCat.ofHom_comp, TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app,
    TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app, Functor.comp_obj,
    TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app]

/-- **Naturality under homeomorphisms of morphisms determined on the manifold interior.** Let
`(Y, B)` and `(Y', B')` be Hausdorff manifolds with boundary of dimensions `n` and `n'` with
`n' = n`, let `g : Y → Z` and `g' : Y' → Z'` be maps to Hausdorff spaces charted with corners on
models `I` and `I'` of dimensions `n.toNat` and `n'.toNat`, and let `Φ : Z' ≃ₜ Z` and
`φ : Y' ≃ₜ Y` be homeomorphisms with `g ∘ φ = Φ ∘ g'`. Let `ρ : g^* 𝔬_Z ⟶ h.orientationSheaf k`
and `ρ' : g'^* 𝔬_Z' ⟶ h'.orientationSheaf k` be morphisms such that `g` and `g'` restrict to
local homeomorphisms on the manifold interiors `Y°` and `Y'°`, and the inverse images of `ρ`
along `Y° → Y` and of `ρ'` along `Y'° → Y'`, followed by the comparisons
`orientationSheafPullbackIsoOfIsLocalHomeomorph`, are the comparisons along `Y° → Z` and
`Y'° → Z'` (hypotheses `hρ` and `hρ'`). Then the inverse image of `ρ` along `φ`, followed by the
transport `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` along `φ`, is the
identification `φ^* g^* ≅ g'^* Φ^*` of the square (`TopCat.Sheaf.pullbackCompIsoOfComm`),
followed by the inverse image along `g'` of the transport
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `Φ` and by `ρ'`.

Both `orientationSheafRestrictMap` and `pullbackOrientationSheafIso` satisfy the hypotheses. -/
theorem hom_naturality_of_pullback_map_interior (h : IsManifoldBoundaryPair Y B n)
    (hE : finrank ℝ E = n.toNat) {n' : ℤ} (h' : IsManifoldBoundaryPair Y' B' n') (hn : n' = n)
    (hE' : finrank ℝ E' = n'.toNat) (g : C(Y, Z)) (g' : C(Y', Z')) (Φ : Z' ≃ₜ Z) (φ : Y' ≃ₜ Y)
    (hΦφ : TopCat.ofHom g' ≫ TopCat.ofHom Φ.toContinuousMap =
      (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom ≫ TopCat.ofHom g)
    (ρ : (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).obj
      (SymplecticGeometry.orientationSheaf k Z I) ⟶ h.orientationSheaf k)
    (hg : letI := h.chartedSpace
      IsLocalHomeomorph (g.comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y))))
    (hρ : letI := h.chartedSpace
      letI := h.interiorChartedSpace hE
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)))).map
          (ρ ≫ eqToHom (h.orientationSheaf_def k)) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
            Y).isLocalHomeomorph).hom =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal _)) (g := TopCat.ofHom g)
          (h := TopCat.ofHom (g.comp (ContinuousMap.subtypeVal _))) rfl).hom.app
          (SymplecticGeometry.orientationSheaf k Z I) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _ hg).hom ≫
        eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
          ModelWithCorners.interior_eq_interior_of_boundaryless))
    (ρ' : (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).obj
      (SymplecticGeometry.orientationSheaf k Z' I') ⟶ h'.orientationSheaf k)
    (hg' : letI := h'.chartedSpace
      IsLocalHomeomorph (g'.comp
        (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n'.toNat).interior Y'))))
    (hρ' : letI := h'.chartedSpace
      letI := h'.interiorChartedSpace hE'
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{w} n'.toNat).interior Y')))).map
          (ρ' ≫ eqToHom (h'.orientationSheaf_def k)) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n'.toNat)))
          (modelWithCornersHalfSpaceOrSelf.{w} n'.toNat) (ContinuousMap.subtypeVal _)
          ((modelWithCornersHalfSpaceOrSelf.{w} n'.toNat).isOpenEmbedding_subtypeVal_interior
            Y').isLocalHomeomorph).hom =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal _)) (g := TopCat.ofHom g')
          (h := TopCat.ofHom (g'.comp (ContinuousMap.subtypeVal _))) rfl).hom.app
          (SymplecticGeometry.orientationSheaf k Z' I') ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E') I' _ hg').hom ≫
        eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E')
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n'.toNat)))
          (Module.finrank_ulift_euclideanSpace_fin_eq hE').symm
          ModelWithCorners.interior_eq_interior_of_boundaryless)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).map ρ ≫
      (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom =
    (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hΦφ.symm).hom.app
        (SymplecticGeometry.orientationSheaf k Z I) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).map
        (orientationSheafPullbackIsoOfFinrankEq k I' I (by rw [hE', hE, hn]) Φ).hom ≫ ρ' := by
  subst hn
  let := h'.chartedSpace
  rw [← cancel_mono (eqToHom (h'.orientationSheaf_def k))]
  refine SymplecticGeometry.orientationSheaf_hom_ext_of_pullback_map k Y'
    (modelWithCornersHalfSpaceOrSelf.{w} n'.toNat)
    (TopCat.ofHom (ContinuousMap.subtypeVal
      ((modelWithCornersHalfSpaceOrSelf.{w} n'.toNat).interior Y')))
    (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) ?_
  rw [← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n'.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n'.toNat) (ContinuousMap.subtypeVal _)
        ((modelWithCornersHalfSpaceOrSelf.{w} n'.toNat).isOpenEmbedding_subtypeVal_interior
          Y').isLocalHomeomorph).hom]
  -- both sides are, on `Y'°`, the comparison along `Φ ∘ g' ∘ (Y'° → Y')`
  have hγ : IsLocalHomeomorph (Φ.toContinuousMap.comp (g'.comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n'.toNat).interior Y')))) :=
    (show IsLocalHomeomorph Φ.toContinuousMap from Φ.isLocalHomeomorph).comp hg'
  have w : TopCat.ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{w} n'.toNat).interior Y')) ≫
      (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom ≫ TopCat.ofHom g =
      TopCat.ofHom (Φ.toContinuousMap.comp (g'.comp (ContinuousMap.subtypeVal _))) := by
    rw [← hΦφ, TopCat.ofHom_comp, TopCat.ofHom_comp, Category.assoc]
  simp only [Category.assoc]
  rw [hom_naturality_of_pullback_map_interior_left k I h hE h' g g' Φ φ hΦφ ρ hg hρ hγ w,
    hom_naturality_of_pullback_map_interior_right k I I' hE h' hE' g g' Φ φ hΦφ ρ' hg' hρ' hγ w]

end Interior

/-- **Naturality of the restriction map of orientation sheaves under homeomorphisms.** Let
`(Y, B)` inside `N` and `(Y', B')` inside `N'` be Hausdorff manifolds with boundary of dimensions
`n` and `n'` with `n' = n`, let `N` and `N'` be Hausdorff and charted with corners on models `I`
and `I'` of dimensions `n.toNat` and `n'.toNat`, with `Y ∖ B` open in `N` and `Y' ∖ B'` open in
`N'`, and let `Φ : N' ≃ₜ N` and `φ : Y' ≃ₜ Y` be homeomorphisms that form a commutative square
`j ∘ φ = Φ ∘ j'` with the inclusions `j : Y → N` and `j' : Y' → N'`. Then two morphisms
`φ^* j^* 𝔬_N ⟶ h'.orientationSheaf k` agree:

* the inverse image along `φ` of the restriction map `orientationSheafRestrictMap` of `(Y, B)`,
  followed by the transport `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
  along `φ`;
* the identification `φ^* j^* ≅ j'^* Φ^*` of the square (`TopCat.Sheaf.pullbackCompIsoOfComm`),
  followed by the inverse image along `j'` of the transport
  `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `Φ` and by the restriction
  map `orientationSheafRestrictMap` of `(Y', B')`. -/
@[reassoc]
theorem orientationSheafRestrictMap_naturality
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) {n' : ℤ} (h' : IsManifoldBoundaryPair Y' B' n') (hn : n' = n)
    (hYN' : Y' ⊆ N') (hopen' : IsOpen ((↑) ⁻¹' (Y' \ B') : Set N'))
    (hE' : finrank ℝ E' = n'.toNat) (Φ : N' ≃ₜ N) (φ : Y' ≃ₜ Y)
    (hΦφ : TopCat.ofHom (ContinuousMap.inclusion hYN') ≫ TopCat.ofHom Φ.toContinuousMap =
      (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion hYN)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).map
        (h.orientationSheafRestrictMap k I hYN hopen hE) ≫
      (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom =
    (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hΦφ.symm).hom.app
        (SymplecticGeometry.orientationSheaf k N I) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYN'))).map
        (orientationSheafPullbackIsoOfFinrankEq k I' I (by rw [hE', hE, hn]) Φ).hom ≫
      h'.orientationSheafRestrictMap k I' hYN' hopen' hE' :=
  hom_naturality_of_pullback_map_interior k I I' h hE h' hn hE' _ _ Φ φ hΦφ _
    (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
    (pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k I h hYN hopen hE) _
    (isOpenEmbedding_inclusion_comp_subtypeVal h' hYN' hopen').isLocalHomeomorph
    (pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k I' h' hYN' hopen' hE')

variable [T2Space X] [ChartedSpace H X] [T2Space X'] [ChartedSpace H' X']

/-- **Naturality of `pullbackOrientationSheafIso` under homeomorphisms.** Let `(Y, B)` inside `X`
and `(Y', B')` inside `X'` be Hausdorff manifolds with boundary of dimensions `n` and `n'` with
`n' = n`, let the Hausdorff spaces `X` and `X'` be charted with corners on models `I` and `I'` of
dimensions `n.toNat` and `n'.toNat`, with `Y ∖ B` open in `X` and `Y' ∖ B'` open in `X'`, and let
`Φ : X' ≃ₜ X` and `φ : Y' ≃ₜ Y` be homeomorphisms that form a commutative square
`j ∘ φ = Φ ∘ j'` with the inclusions `j : Y → X` and `j' : Y' → X'`. Then two morphisms
`φ^* j^* 𝔬_X ⟶ h'.orientationSheaf k` agree:

* the inverse image along `φ` of the isomorphism `j^* 𝔬_X ≅ h.orientationSheaf k` of
  `pullbackOrientationSheafIso`, followed by the transport
  `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` along `φ`;
* the identification `φ^* j^* ≅ j'^* Φ^*` of the square (`TopCat.Sheaf.pullbackCompIsoOfComm`),
  followed by the inverse image along `j'` of the transport
  `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `Φ` and by the isomorphism
  `j'^* 𝔬_X' ≅ h'.orientationSheaf k` of `pullbackOrientationSheafIso`. -/
@[reassoc]
theorem pullbackOrientationSheafIso_hom_naturality (h : IsManifoldBoundaryPair Y B n)
    (hopen : IsOpen (Y \ B)) (hE : finrank ℝ E = n.toNat) {n' : ℤ}
    (h' : IsManifoldBoundaryPair Y' B' n') (hn : n' = n) (hopen' : IsOpen (Y' \ B'))
    (hE' : finrank ℝ E' = n'.toNat) (Φ : X' ≃ₜ X) (φ : Y' ≃ₜ Y)
    (hΦφ : TopCat.ofHom (ContinuousMap.subtypeVal Y') ≫ TopCat.ofHom Φ.toContinuousMap =
      (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal Y)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).map
        (h.pullbackOrientationSheafIso k I hopen hE).hom ≫
      (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom =
    (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hΦφ.symm).hom.app
        (SymplecticGeometry.orientationSheaf k X I) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal Y'))).map
        (orientationSheafPullbackIsoOfFinrankEq k I' I (by rw [hE', hE, hn]) Φ).hom ≫
      (h'.pullbackOrientationSheafIso k I' hopen' hE').hom :=
  hom_naturality_of_pullback_map_interior k I I' h hE h' hn hE' _ _ Φ φ hΦφ _
    (isOpenEmbedding_subtypeVal_comp_subtypeVal_interior h hopen).isLocalHomeomorph
    (pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k I h hopen hE) _
    (isOpenEmbedding_subtypeVal_comp_subtypeVal_interior h' hopen').isLocalHomeomorph
    (pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k I' h' hopen' hE')

/-- **`pullbackOrientationSheafIso` along a homeomorphism of subspaces of one space.** Let
`(Y, B)` and `(Y₁, B₁)` be Hausdorff manifolds with boundary of dimensions `n` and `n₁ = n` inside
the Hausdorff space `X`, charted with corners on a model `I` of dimension `n.toNat`, with `Y ∖ B`
and `Y₁ ∖ B₁` open in `X`, and let `φ : Y₁ ≃ₜ Y` be a homeomorphism with `j ∘ φ = j₁` for the
inclusions `j : Y → X` and `j₁ : Y₁ → X`. Then the isomorphism `j₁^* 𝔬_X ≅ h₁.orientationSheaf k`
of `pullbackOrientationSheafIso` is the identification `j₁^* ≅ φ^* j^*` along `j ∘ φ = j₁`
(`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by the inverse image along `φ` of the isomorphism
`j^* 𝔬_X ≅ h.orientationSheaf k` and by the transport
`orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` along `φ`.

This is `pullbackOrientationSheafIso_hom_naturality` for `Φ` the identity of `X`. -/
theorem pullbackOrientationSheafIso_hom_of_comp_eq (h : IsManifoldBoundaryPair Y B n)
    (hopen : IsOpen (Y \ B)) (hE : finrank ℝ E = n.toNat) {Y₁ B₁ : Set X} [T2Space Y₁] {n₁ : ℤ}
    (h₁ : IsManifoldBoundaryPair Y₁ B₁ n₁) (hn : n₁ = n) (hopen₁ : IsOpen (Y₁ \ B₁))
    (φ : Y₁ ≃ₜ Y)
    (hφ : (TopCat.isoOfHomeo (X := TopCat.of Y₁) (Y := TopCat.of Y) φ).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal Y) = TopCat.ofHom (ContinuousMap.subtypeVal Y₁)) :
    (h₁.pullbackOrientationSheafIso k I hopen₁ (by rw [hE, hn])).hom =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hφ).inv.app
          (SymplecticGeometry.orientationSheaf k X I) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.isoOfHomeo (X := TopCat.of Y₁) (Y := TopCat.of Y) φ).hom).map
          (h.pullbackOrientationSheafIso k I hopen hE).hom ≫
        (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h₁ hn φ).hom := by
  -- the square of the naturality, with the identity of `X` as `Homeomorph.refl`
  have w : TopCat.ofHom (ContinuousMap.subtypeVal Y₁) ≫
      TopCat.ofHom (Homeomorph.refl X).toContinuousMap =
      (TopCat.isoOfHomeo (X := TopCat.of Y₁) (Y := TopCat.of Y) φ).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal Y) := by
    rw [hφ, Homeomorph.toContinuousMap_refl, TopCat.ofHom_id, Category.comp_id]
  rw [pullbackOrientationSheafIso_hom_naturality k I I h hopen hE h₁ hn hopen₁ (by rw [hE, hn])
      (Homeomorph.refl X) φ w,
    orientationSheafPullbackIsoOfFinrankEq_refl_hom k _ _ _ rfl]
  simp only [eqToHom_refl, Category.comp_id, Functor.map_comp, Category.assoc]
  rw [TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_comp_pullback_map_eqToHom_assoc]
  case hg => rw [Homeomorph.toContinuousMap_refl, TopCat.ofHom_id]
  -- what is left is a coherence of the identifications of iterated pullbacks
  have w' : TopCat.ofHom (ContinuousMap.subtypeVal Y₁) ≫ 𝟙 _ =
      (TopCat.isoOfHomeo (X := TopCat.of Y₁) (Y := TopCat.of Y) φ).hom ≫
        TopCat.ofHom (ContinuousMap.subtypeVal Y) := by
    rw [hφ, Category.comp_id]
  rw [TopCat.Sheaf.pullbackCompIsoOfComm_symm_hom_app w',
    TopCat.Sheaf.pullbackCompIsoOfComm_inv_app_comp_pullback_map_pullbackIdIso_hom_app_assoc _ hφ,
    Iso.inv_hom_id_app_assoc]

end TauCeti.IsManifoldBoundaryPair

end
