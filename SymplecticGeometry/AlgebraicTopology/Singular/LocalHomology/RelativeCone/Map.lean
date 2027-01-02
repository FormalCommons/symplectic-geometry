/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.FlatCoefficients

/-!
# Maps of relative cones induced by continuous maps

Let `g : M → M'` be a continuous map that sends `N ⊆ M` into `N' ⊆ M'`, and let `Z`, `Z'` be
monotone maps from the compact subsets of a space `Y` to the subsets of `M` and of `M'` with
`g ⁻¹' Z' K ⊆ Z K` for every `K`. Then `g` and its restriction `N → N'` induce morphisms of the
K-presheaves of relative chains (`TauCeti.localChainKPresheafMap`) that commute with the
inclusions of `N` and `N'` (`SymplecticGeometry.relativeConeInclusion`), so they induce a morphism
of the relative cone K-presheaves `SymplecticGeometry.relativeConeKPresheafOf R N Z p ⟶
SymplecticGeometry.relativeConeKPresheafOf R N' Z' p`
(`SymplecticGeometry.relativeConeKPresheafOfMap`): at each compact set, the map of mapping cones
`CochainComplex.mappingCone.map` of the two chain maps.

These morphisms take the identity to the identity and composites to composites, so that those
induced by a homeomorphism and by its inverse are inverse to each other
(`SymplecticGeometry.relativeConeKPresheafOfMap_homeomorph_hom_inv_id`). They commute with
the inclusions `inr` of the relative chains of `M` and `M'` into the cones. On `H⁰`, in cone
degree `k + 1`, they commute with the connecting morphisms
`SymplecticGeometry.relativeConeHomologyZeroδ` and the maps `H_k(N, N ∖ Z K) ⟶ H_k(N', N' ∖ Z' K)`
of local homology induced by the restriction `N → N'` of `g`, as
`SymplecticGeometry.homologyMap_relativeConeKPresheafOfMap_app_comp_relativeConeHomologyZeroδ_app`
says, by the naturality of the third morphism of the triangle of a mapping cone
(`CochainComplex.mappingCone.homologyMap_map_comp_triangle_mor₃`). They commute with the
identifications of coefficients `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso`,
with the morphisms induced by a map of coefficients
(`SymplecticGeometry.relativeConeKPresheafOfCoefficientMap`), hence with the isomorphisms
`SymplecticGeometry.relativeConeKPresheafOfCoefficientIso`, and on `H⁰`, for a flat
module `V`, with the identification `SymplecticGeometry.relativeConeHomologyZeroTensorIso`
(`SymplecticGeometry.relativeConeHomologyZeroTensorIso_hom_naturality`), as
`TauCeti.localHomologyTensorIso` commutes with `TauCeti.localHomologyMap`
(`TauCeti.localHomologyTensorIso_hom_naturality`).

The component of such a morphism at a compact set depends only on the map, on `N`, `N'` and `p`
(`SymplecticGeometry.relativeConeKPresheafOfMap_app_congr`), and on the supports there, as
`SymplecticGeometry.relativeConeKPresheafOf_obj_eq_of_eq` says for the values
(`SymplecticGeometry.relativeConeKPresheafOfMap_app_eq_of_eq`), both read through `eqToHom` of
the equal cones. A restriction of a relative cone is such a component for the map induced by the
identity (`SymplecticGeometry.relativeConeKPresheafOf_map_eq_relativeConeKPresheafOfMap_id_app`).
The last two rest on the same fact for the maps of mapping cones of relative chains
(`SymplecticGeometry.mappingCone_map_localChainMap_congr`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cones.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti
  MonoidalCategory

universe w v v' u u'

namespace SymplecticGeometry

variable {M M' : Type w} [TopologicalSpace M] [TopologicalSpace M'] (g : C(M, M'))
  {N : Set M} {N' : Set M'} (hN : MapsTo g N N') {Y : TopCat.{w}}
  {Z : Compacts Y →o Set M} {Z' : Compacts Y →o Set M'} (hZ : ∀ K, g ⁻¹' Z' K ⊆ Z K) (p : ℤ)

include hZ in
/-- If `g ⁻¹' Z' K ⊆ Z K`, the restriction `N → N'` of `g` pulls `N' ∩ Z' K` back into
`N ∩ Z K`. -/
lemma restrictMapsTo_preimage_relativeConeSupportOf_subset (K : Compacts Y) :
    g.restrictMapsTo hN ⁻¹' relativeConeSupportOf N' Z' K ⊆ relativeConeSupportOf N Z K :=
  fun x hx ↦ by
    simp only [relativeConeSupportOf_apply, mem_preimage,
      ContinuousMap.coe_restrictMapsTo_apply] at hx ⊢
    exact hZ K hx

section Map

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The morphisms of K-presheaves of relative chains induced by `g` and by its restriction
`N → N'` commute with the inclusions of `N` and `N'`. -/
@[reassoc]
lemma relativeConeInclusion_comp_localChainKPresheafMap :
    relativeConeInclusion R N Z p ≫ localChainKPresheafMap R g hZ p =
      localChainKPresheafMap R (g.restrictMapsTo hN)
          (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p ≫
        relativeConeInclusion R N' Z' p := by
  rw [relativeConeInclusion_def, relativeConeInclusion_def, localChainKPresheafMap_comp,
    localChainKPresheafMap_comp]
  simp only [ContinuousMap.subtypeVal_comp_restrictMapsTo]

/-- The morphism of relative cone K-presheaves `relativeConeKPresheafOf R N Z p ⟶
relativeConeKPresheafOf R N' Z' p` induced by a continuous map `g : M → M'` that sends `N` into
`N'`, with `g ⁻¹' Z' K ⊆ Z K` for every `K`: the map of mapping cones of the morphisms of
K-presheaves of relative chains induced by the restriction `N → N'` of `g` and by `g`. -/
def relativeConeKPresheafOfMap :
    relativeConeKPresheafOf R N Z p ⟶ relativeConeKPresheafOf R N' Z' p :=
  NatTrans.mappingConeFunctorMap
    (localChainKPresheafMap R (g.restrictMapsTo hN)
      (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p)
    (localChainKPresheafMap R g hZ p)
    (relativeConeInclusion_comp_localChainKPresheafMap g hN hZ p R)

lemma relativeConeKPresheafOfMap_def :
    relativeConeKPresheafOfMap g hN hZ p R =
      NatTrans.mappingConeFunctorMap
        (localChainKPresheafMap R (g.restrictMapsTo hN)
          (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p)
        (localChainKPresheafMap R g hZ p)
        (relativeConeInclusion_comp_localChainKPresheafMap g hN hZ p R) :=
  (rfl)

/-- At a compact set `K`, the morphism of relative cones induced by `g` is the map of mapping
cones of the chain maps `C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(N', N' ∖ Z' K)` and
`C_(p - •)(M, M ∖ Z K) ⟶ C_(p - •)(M', M' ∖ Z' K)` induced by `g`. -/
lemma relativeConeKPresheafOfMap_app (K : (Compacts Y)ᵒᵖ) :
    (relativeConeKPresheafOfMap g hN hZ p R).app K =
      CochainComplex.mappingCone.map _ _
        ((localChainKPresheafMap R (g.restrictMapsTo hN)
          (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ) p).app K)
        ((localChainKPresheafMap R g hZ p).app K)
        (congr_app (relativeConeInclusion_comp_localChainKPresheafMap g hN hZ p R) K) :=
  (rfl)

/-- The morphism of relative cones induced by `g` commutes with the inclusions `inr` of the
relative chains of `M` and `M'` into the cones: after `inr`, it is the morphism of relative
chains induced by `g`. -/
@[simp, reassoc]
lemma mappingConeInr_comp_relativeConeKPresheafOfMap :
    NatTrans.mappingConeInr (relativeConeInclusion R N Z p) ≫
        relativeConeKPresheafOfMap g hN hZ p R =
      localChainKPresheafMap R g hZ p ≫ NatTrans.mappingConeInr (relativeConeInclusion R N' Z' p) :=
  NatTrans.mappingConeInr_comp_mappingConeFunctorMap _ _ _

/-- **Naturality of the connecting morphism of relative cones.** For `p = k + 1` and a compact
set `K`, the map that the morphism of relative cones induced by `g` gives on `H⁰` at `K`, followed
by the connecting morphism `relativeConeHomologyZeroδ` of `N' ⊆ M'`, is the connecting morphism of
`N ⊆ M` followed by the map `H_k(N, N ∖ Z K) ⟶ H_k(N', N' ∖ Z' K)` of local homology induced by
the restriction `N → N'` of `g`. -/
@[reassoc]
theorem homologyMap_relativeConeKPresheafOfMap_app_comp_relativeConeHomologyZeroδ_app (k : ℕ)
    (K : (Compacts Y)ᵒᵖ) :
    homologyMap ((relativeConeKPresheafOfMap g hN hZ (k + 1) R).app K) 0 ≫
        (relativeConeHomologyZeroδ R N' Z' k).app K =
      (relativeConeHomologyZeroδ R N Z k).app K ≫
        localHomologyMap R (g.restrictMapsTo hN)
          (restrictMapsTo_preimage_relativeConeSupportOf_subset g hN hZ K.unop) k := by
  rw [relativeConeHomologyZeroδ_app, relativeConeHomologyZeroδ_app, relativeConeKPresheafOfMap_app]
  -- the objects of the composites are values of the triangles of the mapping cones, equal to
  -- those of the local chains only by unfolding, so the steps are composed by `Eq.trans`
  exact (CochainComplex.mappingCone.homologyMap_map_comp_triangle_mor₃_assoc _ _ _ _
    (congr_app (relativeConeInclusion_comp_localChainKPresheafMap g hN hZ (k + 1) R) K) 0 1
    (by simp) _).trans <| (congrArg (_ ≫ _ ≫ ·)
      (homologyMap_localChainKPresheafMap_app_comp_extendHomologyIso_hom R _ _ (k + 1) k
        (by simp) K)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- The morphism of relative cones induced by the identity of `M` is the identity. -/
@[simp]
lemma relativeConeKPresheafOfMap_id (hN : MapsTo (ContinuousMap.id M) N N)
    (hZ : ∀ K, ContinuousMap.id M ⁻¹' Z K ⊆ Z K) :
    relativeConeKPresheafOfMap (ContinuousMap.id M) hN hZ p R = 𝟙 _ := by
  rw [relativeConeKPresheafOfMap_def]
  refine Eq.trans ?_
    (NatTrans.mappingConeFunctorMap_id (τ := relativeConeInclusion R N Z p) (by simp))
  congr 1
  · simp only [ContinuousMap.restrictMapsTo_id, localChainKPresheafMap_id]
  · exact localChainKPresheafMap_id R hZ p

/-- The map of mapping cones of the inclusions of relative chains of `N ⊆ M` and `N' ⊆ M'`,
along the chain maps induced by `f : N → N'` and `f' : M → M'`, depends only on the supports and
on `f`, `f'`: for equal supports and equal maps, the two maps of mapping cones agree after
composing with any `eqToHom` at both ends. The `eqToHom` are arbitrary, so that the lemma applies
to complexes, such as the values of relative cones, that are equal to these cones only by a
proof. -/
lemma mappingCone_map_localChainMap_congr {T₁ T₂ : Set N} {S₁ S₂ : Set M} {T₁' T₂' : Set N'}
    {S₁' S₂' : Set M'} {f₁ f₂ : C(N, N')} {f₁' f₂' : C(M, M')} (hT : T₁ = T₂) (hS : S₁ = S₂)
    (hT' : T₁' = T₂') (hS' : S₁' = S₂') (hf : f₁ = f₂) (hf' : f₁' = f₂')
    (i₁ : ContinuousMap.subtypeVal N ⁻¹' S₁ ⊆ T₁) (i₂ : ContinuousMap.subtypeVal N ⁻¹' S₂ ⊆ T₂)
    (i₁' : ContinuousMap.subtypeVal N' ⁻¹' S₁' ⊆ T₁')
    (i₂' : ContinuousMap.subtypeVal N' ⁻¹' S₂' ⊆ T₂') (j₁ : f₁ ⁻¹' T₁' ⊆ T₁)
    (j₂ : f₂ ⁻¹' T₂' ⊆ T₂) (l₁ : f₁' ⁻¹' S₁' ⊆ S₁) (l₂ : f₂' ⁻¹' S₂' ⊆ S₂) (w₁ w₂)
    {X₀ X₁ X₂ X₃ : CochainComplex A ℤ} (e₁ e₁' e₂ e₃ e₃' e₂') :
    eqToHom (X := X₀) e₁ ≫
      CochainComplex.mappingCone.map
        (extendMap (localChainMap R (ContinuousMap.subtypeVal N) i₁)
          (ComplexShape.embeddingUpIntLE p))
        (extendMap (localChainMap R (ContinuousMap.subtypeVal N') i₁')
          (ComplexShape.embeddingUpIntLE p))
        (extendMap (localChainMap R f₁ j₁) (ComplexShape.embeddingUpIntLE p))
        (extendMap (localChainMap R f₁' l₁) (ComplexShape.embeddingUpIntLE p)) w₁ ≫
      eqToHom (Y := X₁) e₁' =
    eqToHom (X := X₀) (Y := X₂) e₂ ≫
      (eqToHom e₃ ≫ CochainComplex.mappingCone.map
        (extendMap (localChainMap R (ContinuousMap.subtypeVal N) i₂)
          (ComplexShape.embeddingUpIntLE p))
        (extendMap (localChainMap R (ContinuousMap.subtypeVal N') i₂')
          (ComplexShape.embeddingUpIntLE p))
        (extendMap (localChainMap R f₂ j₂) (ComplexShape.embeddingUpIntLE p))
        (extendMap (localChainMap R f₂' l₂) (ComplexShape.embeddingUpIntLE p)) w₂ ≫
        eqToHom e₃') ≫ eqToHom (X := X₃) (Y := X₁) e₂' := by
  subst hT hS hT' hS' hf hf' e₁ e₁'
  simp

/-- The components of the morphism of relative cones induced by `g` depend only on `g`, the
subsets `N`, `N'` and the degree `p`: for equal data, they agree through `eqToHom` of the equal
cones. -/
lemma relativeConeKPresheafOfMap_app_congr {g₁ g₂ : C(M, M')} {N₁ N₂ : Set M}
    {N₁' N₂' : Set M'} {p₁ p₂ : ℤ} (hg : g₁ = g₂) (hN₁₂ : N₁ = N₂) (hN₁₂' : N₁' = N₂')
    (hp : p₁ = p₂) (h₁ : MapsTo g₁ N₁ N₁') (h₂ : MapsTo g₂ N₂ N₂')
    (hZ₁ : ∀ K, g₁ ⁻¹' Z' K ⊆ Z K) (hZ₂ : ∀ K, g₂ ⁻¹' Z' K ⊆ Z K) (K : (Compacts Y)ᵒᵖ) :
    (relativeConeKPresheafOfMap g₁ h₁ hZ₁ p₁ R).app K =
      eqToHom (by subst hN₁₂ hp; rfl) ≫ (relativeConeKPresheafOfMap g₂ h₂ hZ₂ p₂ R).app K ≫
        eqToHom (by subst hN₁₂' hp; rfl) := by
  subst hg hN₁₂ hN₁₂' hp
  simp

/-- The component at a compact set of the morphism of relative cones induced by `g` depends only
on the supports there: for support maps `Z, Z'` on `Y` and `Z₂, Z₂'` on `Y₂` and compact sets
with `Z K = Z₂ K₂` and `Z' K = Z₂' K₂`, the components at `K` and at `K₂` agree, read through
the equalities `relativeConeKPresheafOf_obj_eq_of_eq` of the cones. -/
lemma relativeConeKPresheafOfMap_app_eq_of_eq {Y₂ : TopCat.{w}} {Z₂ : Compacts Y₂ →o Set M}
    {Z₂' : Compacts Y₂ →o Set M'} (hZ₂ : ∀ K, g ⁻¹' Z₂' K ⊆ Z₂ K) {K : (Compacts Y)ᵒᵖ}
    {K₂ : (Compacts Y₂)ᵒᵖ} (h : Z K.unop = Z₂ K₂.unop) (h' : Z' K.unop = Z₂' K₂.unop) :
    (relativeConeKPresheafOfMap g hN hZ p R).app K =
      eqToHom (relativeConeKPresheafOf_obj_eq_of_eq R p (N := N) h.symm) ≫
        (relativeConeKPresheafOfMap g hN hZ₂ p R).app K₂ ≫
        eqToHom (relativeConeKPresheafOf_obj_eq_of_eq R p (N := N') h') := by
  rw [relativeConeKPresheafOfMap_app, relativeConeKPresheafOfMap_app,
    CochainComplex.mappingCone.map_congr (relativeConeInclusion_app R N Z p K)
      (relativeConeInclusion_app R N' Z' p K) (localChainKPresheafMap_app ..)
      (localChainKPresheafMap_app ..),
    CochainComplex.mappingCone.map_congr (relativeConeInclusion_app R N Z₂ p K₂)
      (relativeConeInclusion_app R N' Z₂' p K₂) (localChainKPresheafMap_app ..)
      (localChainKPresheafMap_app ..)]
  exact mappingCone_map_localChainMap_congr p R (T₁ := relativeConeSupportOf N Z K.unop)
    (T₂ := relativeConeSupportOf N Z₂ K₂.unop) (T₁' := relativeConeSupportOf N' Z' K.unop)
    (T₂' := relativeConeSupportOf N' Z₂' K₂.unop)
    (by rw [relativeConeSupportOf_apply, relativeConeSupportOf_apply, h]) h
    (by rw [relativeConeSupportOf_apply, relativeConeSupportOf_apply, h']) h' rfl rfl
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- A restriction of a relative cone is a component of the morphism of relative cones induced by
the identity: for `K ⟶ L` and support maps `Z₂, Z₂'` on `Y₂` with `Z K = Z₂ K₂` and
`Z L = Z₂' K₂`, the restriction from `K` to `L` is the component at `K₂` of the morphism from the
cone along `Z₂` to the cone along `Z₂'`, read through `relativeConeKPresheafOf_obj_eq_of_eq`. -/
lemma relativeConeKPresheafOf_map_eq_relativeConeKPresheafOfMap_id_app {Y₂ : TopCat.{w}}
    {Z₂ Z₂' : Compacts Y₂ →o Set M} (hN : MapsTo (ContinuousMap.id M) N N)
    (hZ₂ : ∀ K, ContinuousMap.id M ⁻¹' Z₂' K ⊆ Z₂ K) {K L : (Compacts Y)ᵒᵖ} (f : K ⟶ L)
    {K₂ : (Compacts Y₂)ᵒᵖ} (h : Z K.unop = Z₂ K₂.unop) (h' : Z L.unop = Z₂' K₂.unop) :
    (relativeConeKPresheafOf R N Z p).map f =
      eqToHom (relativeConeKPresheafOf_obj_eq_of_eq R p (N := N) h.symm) ≫
        (relativeConeKPresheafOfMap (ContinuousMap.id M) hN hZ₂ p R).app K₂ ≫
        eqToHom (relativeConeKPresheafOf_obj_eq_of_eq R p (N := N) h') := by
  rw [relativeConeKPresheafOfMap_app, relativeConeKPresheafOf_map,
    CochainComplex.mappingCone.map_congr (relativeConeInclusion_app R N Z p K)
      (relativeConeInclusion_app R N Z p L)
      ((localChainKPresheaf_map ..).trans (congrArg (extendMap · _) (localChainMap_id R _).symm))
      ((localChainKPresheaf_map ..).trans (congrArg (extendMap · _) (localChainMap_id R _).symm)),
    CochainComplex.mappingCone.map_congr (relativeConeInclusion_app R N Z₂ p K₂)
      (relativeConeInclusion_app R N Z₂' p K₂) (localChainKPresheafMap_app ..)
      (localChainKPresheafMap_app ..)]
  exact mappingCone_map_localChainMap_congr p R (T₁ := relativeConeSupportOf N Z K.unop)
    (T₂ := relativeConeSupportOf N Z₂ K₂.unop) (T₁' := relativeConeSupportOf N Z L.unop)
    (T₂' := relativeConeSupportOf N Z₂' K₂.unop)
    (by rw [relativeConeSupportOf_apply, relativeConeSupportOf_apply, h]) h
    (by rw [relativeConeSupportOf_apply, relativeConeSupportOf_apply, h']) h'
    (ContinuousMap.restrictMapsTo_id hN).symm rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The morphisms of relative cones induced by `g` and `g'` compose to the one induced by
`g' ∘ g`. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfMap_comp {M'' : Type w} [TopologicalSpace M''] (g' : C(M', M''))
    {N'' : Set M''} (hN' : MapsTo g' N' N'') {Z'' : Compacts Y →o Set M''}
    (hZ' : ∀ K, g' ⁻¹' Z'' K ⊆ Z' K) :
    relativeConeKPresheafOfMap g hN hZ p R ≫ relativeConeKPresheafOfMap g' hN' hZ' p R =
      relativeConeKPresheafOfMap (g'.comp g) (hN'.comp hN)
        (fun K ↦ (preimage_mono (hZ' K)).trans (hZ K)) p R := by
  rw [relativeConeKPresheafOfMap_def, relativeConeKPresheafOfMap_def,
    relativeConeKPresheafOfMap_def]
  refine (NatTrans.mappingConeFunctorMap_comp _ _ _ _ _ _).symm.trans ?_
  congr 1
  · simp only [localChainKPresheafMap_comp, ← ContinuousMap.restrictMapsTo_comp]
  · exact localChainKPresheafMap_comp R g g' hZ hZ' p

/-- If `g' ∘ g` is the identity of `M`, the morphism of relative cones induced by `g` followed by
the one induced by `g'` is the identity. -/
@[reassoc]
lemma relativeConeKPresheafOfMap_comp_eq_id (g' : C(M', M)) (hN' : MapsTo g' N' N)
    (hZ' : ∀ K, g' ⁻¹' Z K ⊆ Z' K) (hgg' : g'.comp g = ContinuousMap.id M) :
    relativeConeKPresheafOfMap g hN hZ p R ≫ relativeConeKPresheafOfMap g' hN' hZ' p R = 𝟙 _ := by
  rw [relativeConeKPresheafOfMap_comp]
  -- `hgg'` cannot be rewritten in place, since the proofs of the hypotheses depend on `g' ∘ g`
  have key : ∀ (f : C(M, M)) (_ : f = ContinuousMap.id M) (hN : MapsTo f N N)
      (hZ : ∀ K, f ⁻¹' Z K ⊆ Z K), relativeConeKPresheafOfMap f hN hZ p R = 𝟙 _ := by
    rintro f rfl hN hZ
    exact relativeConeKPresheafOfMap_id (p := p) (R := R) hN hZ
  exact key _ hgg' _ _

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the morphism of relative
cones induced by `φ` followed by the one induced by `φ.symm` is the identity. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfMap_homeomorph_hom_inv_id (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) (hZ : ∀ K, φ ⁻¹' Z' K ⊆ Z K) (hZ' : ∀ K, φ.symm ⁻¹' Z K ⊆ Z' K) :
    relativeConeKPresheafOfMap φ.toContinuousMap hN hZ p R ≫
        relativeConeKPresheafOfMap φ.symm.toContinuousMap hN' hZ' p R = 𝟙 _ :=
  relativeConeKPresheafOfMap_comp_eq_id _ _ _ p R _ _ _ φ.symm_comp_toContinuousMap

/-- For a homeomorphism `φ : M ≃ₜ M'` with `φ(N) ⊆ N'` and `φ⁻¹(N') ⊆ N`, the morphism of relative
cones induced by `φ.symm` followed by the one induced by `φ` is the identity. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfMap_homeomorph_inv_hom_id (φ : M ≃ₜ M') (hN : MapsTo φ N N')
    (hN' : MapsTo φ.symm N' N) (hZ : ∀ K, φ ⁻¹' Z' K ⊆ Z K) (hZ' : ∀ K, φ.symm ⁻¹' Z K ⊆ Z' K) :
    relativeConeKPresheafOfMap φ.symm.toContinuousMap hN' hZ' p R ≫
        relativeConeKPresheafOfMap φ.toContinuousMap hN hZ p R = 𝟙 _ :=
  relativeConeKPresheafOfMap_comp_eq_id _ _ _ p R _ _ _ φ.toContinuousMap_comp_symm

end Map

section MapCoefficients

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  {B : Type u'} [Category.{v'} B] [HasCoproducts.{w} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [PreservesFiniteColimits F] (R : A)

/-- The identification `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso` of the
relative cone mapped termwise by `F` with the relative cone with coefficients `F R` commutes with
the morphisms of relative cones induced by `g`. -/
@[reassoc]
lemma relativeConeKPresheafOfMapCoefficientsIso_hom_naturality :
    Functor.whiskerRight (relativeConeKPresheafOfMap g hN hZ p R) (F.mapHomologicalComplex _) ≫
        (relativeConeKPresheafOfMapCoefficientsIso N' Z' p F R).hom =
      (relativeConeKPresheafOfMapCoefficientsIso N Z p F R).hom ≫
        relativeConeKPresheafOfMap g hN hZ p (F.obj R) := by
  rw [relativeConeKPresheafOfMapCoefficientsIso_def, relativeConeKPresheafOfMapCoefficientsIso_def,
    Iso.trans_hom, Iso.trans_hom, relativeConeKPresheafOfMap_def, relativeConeKPresheafOfMap_def,
    NatTrans.mappingConeFunctorMapIso_hom, NatTrans.mappingConeFunctorMapIso_hom]
  -- the composites are joined with `Eq.trans`: their middle objects are the mapping cone functors,
  -- which `relativeConeKPresheafOf` folds, so the rewriting lemmas do not match them
  refine (NatTrans.mappingConeFunctorCompMapHomologicalComplexIso_hom_map_assoc _ _ _ F _).trans
    ((congrArg (_ ≫ ·) ((NatTrans.mappingConeFunctorMap_comp ..).symm.trans
      (Eq.trans ?_ (NatTrans.mappingConeFunctorMap_comp ..)))).trans (Category.assoc _ _ _).symm)
  congr 1
  · exact whiskerRight_localChainKPresheafMap_comp_localChainKPresheafMapCoefficientsIso_hom ..
  · exact whiskerRight_localChainKPresheafMap_comp_localChainKPresheafMapCoefficientsIso_hom ..

end MapCoefficients

section CoefficientMap

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A} (f : R ⟶ R')

/-- The morphisms of relative cones induced by `g` commute with the morphisms
`SymplecticGeometry.relativeConeKPresheafOfCoefficientMap` induced by a morphism of coefficients
`f : R ⟶ R'`. -/
@[reassoc]
lemma relativeConeKPresheafOfCoefficientMap_naturality :
    relativeConeKPresheafOfMap g hN hZ p R ≫ relativeConeKPresheafOfCoefficientMap N' Z' p f =
      relativeConeKPresheafOfCoefficientMap N Z p f ≫ relativeConeKPresheafOfMap g hN hZ p R' := by
  rw [relativeConeKPresheafOfCoefficientMap_def, relativeConeKPresheafOfCoefficientMap_def,
    relativeConeKPresheafOfMap_def, relativeConeKPresheafOfMap_def]
  refine (NatTrans.mappingConeFunctorMap_comp ..).symm.trans
    (Eq.trans ?_ (NatTrans.mappingConeFunctorMap_comp ..))
  congr 1
  · exact localChainKPresheafMap_comp_localChainKPresheafCoefficientMap ..
  · exact localChainKPresheafMap_comp_localChainKPresheafCoefficientMap ..

end CoefficientMap

section Flat

variable {k : Type w} [CommRing k] (V : ModuleCat.{w} k) [Module.Flat k V]

/-- **Naturality of `H⁰` of relative cones with flat coefficients.** The identification
`SymplecticGeometry.relativeConeHomologyZeroTensorIso` of `H⁰(cone; k) ⊗ V` with `H⁰(cone; V)`
commutes with the maps that the morphisms of relative cones induced by `g` give on `H⁰`. -/
@[reassoc]
theorem relativeConeHomologyZeroTensorIso_hom_naturality :
    Functor.whiskerRight (Functor.whiskerRight (relativeConeKPresheafOfMap g hN hZ p
        (ModuleCat.of k k)) (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0))
        (tensorRight V) ≫ (relativeConeHomologyZeroTensorIso N' Z' p V).hom =
      (relativeConeHomologyZeroTensorIso N Z p V).hom ≫
        Functor.whiskerRight (relativeConeKPresheafOfMap g hN hZ p V)
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) := by
  refine (whiskerRight_whiskerRight_comp_relativeConeHomologyZeroTensorIso_hom N' Z' p V _).trans
    ?_
  rw [relativeConeKPresheafOfMapCoefficientsIso_hom_naturality_assoc,
    relativeConeKPresheafOfCoefficientIso_hom,
    relativeConeKPresheafOfCoefficientMap_naturality]
  ext K : 2
  simp [relativeConeHomologyZeroTensorIso_hom_app, homologyMap_comp]

end Flat

end SymplecticGeometry

end
