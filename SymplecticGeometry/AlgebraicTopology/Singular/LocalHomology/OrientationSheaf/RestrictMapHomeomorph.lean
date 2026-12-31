/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic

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

## Main results

* `TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafRestrictMap_hom_naturality`: the
  naturality square on stalks at a point of `Y'` outside `B'`.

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

/-- The stalk map of `orientationSheafRestrictMap` at a point `y` of the manifold interior `Y°`,
read in local homology: with the stalks at `y` read in `Hₙ(N, N ∖ {y}; k)`, `n = dim E`, and in
`Hₙ(Y, Y ∖ {y}; k)` through `orientationSheafStalkIsoOfMemInterior`, it is the inverse of the
isomorphism of local homology of the open embedding `Y° → N`, followed by the change of degree and
the isomorphism of local homology of the open embedding `Y° → Y`. -/
private theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom'
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :
    letI := h.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) y.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (eqToHom (h.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        y).hom =
    (orientationSheafStalkIsoOfMemInterior k N I
        ⟨_, inclusion_mem_interior I h hYN hopen hE y⟩).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph y
        (finrank ℝ E)).inv ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm) ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        _).hom := by
  let := h.chartedSpace
  have := stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom k I h hYN
    hopen hE y
  refine Eq.trans ?_ ((eq_whisker this _).trans (Category.assoc _ _ _))
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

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
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({p} : Set _)) h₁₃) ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y') p
        d₃).hom ≫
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
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({q} : Set _)) h₂₃) ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y)
        q d₃).hom := by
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
  have hL' := stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom' k I' h'
    hYN' hopen' hE' p
  have hL := stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom' k I h
    hYN hopen hE q
  rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom] at hL hL'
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
  refine Eq.trans ((reassoc_of% hL') _) ?_
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ hL.symm))
  refine Eq.trans ?_ ((reassoc_of% hΦ) _).symm
  exact whisker_eq _ hA

end TauCeti.IsManifoldBoundaryPair

end
