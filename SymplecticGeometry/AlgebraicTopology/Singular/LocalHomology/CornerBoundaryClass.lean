/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# A class of the boundary with a given connecting image and a given local image

Let `Q ⊆ P` be subsets of a space `Y`, and `g : Z → Y` a continuous map into `P` that sends a
subset `B'` of `Z` into `Q`. Take a point `z ∈ Z` off `B'` with `g z ∉ Q` at which `g` is
injective. Suppose that the map `H_d(Z, B') ⟶ H_d(P, Q)` induced by `g` is surjective and that
the map of local homology `H_d(Z, Z ∖ {z}) ⟶ H_d(P, P ∖ {g z})` is injective, with coefficients in
a module. Then for classes `ξ ∈ H_d(P, Q)` and `γ ∈ H_d(Z, Z ∖ {z})` with the same image in
`H_d(P, P ∖ {g z})`, there is `β ∈ H_d(Z, B')` with image `ξ` in `H_d(P, Q)` and image `γ` in
`H_d(Z, Z ∖ {z})` (`TauCeti.TopTriple.exists_singularHomologyMap_ofSubsetInnerPairMap_eq_and_eq`):
take a preimage `β` of `ξ`, and compare the two classes in `H_d(Z, Z ∖ {z})` after the injective
map to `H_d(P, P ∖ {g z})`.

The file applies this near a corner point. Let `bF ⊆ F` and `Cr ⊆ bF` be subsets of a `T₁` space
`X`, let `K ⊆ X` be a neighbourhood within `F` of a point `c ∈ Cr`, and let `P = (F ∖ K) ∪ bF`,
`Q = F ∖ K` as subsets of `F` and `B' = bF ∖ K` as a subset of `bF`. If the inclusion
`(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` of pairs of subsets of `X` induces an isomorphism in degree
`d`, as `TauCeti.IsManifoldBoundaryPair.exists_isIso_biprodDesc_singularHomologyMap`
(`LocalHomology/CornerFaces.lean`) gives for the compact neighbourhood `K` that it builds, then
for every `α ∈ H_(d+1)(F, P)` and every `γ ∈ H_d(Cr, Cr ∖ {c})` whose images in
`H_d(P, P ∖ {c})` agree, the first through the connecting map of the triple `(F, P, Q)`, there is
`β ∈ H_d(bF, B')` whose image in `H_d(P, Q)` is the connecting image of `α` and whose image in
`H_d(bF, bF ∖ {c})` is that of `γ`
(`TauCeti.TopTriple.exists_singularHomologyMap_ofSubsetInnerPairMap_eq_singularHomologyδOfSubset`).
The first of these is the hypothesis on `β` of
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset`
(`LocalHomology/OrientationSheaf/BoundaryTriple.lean`), for `Y = F` and `B = bF`.

## Main results

* `TauCeti.TopTriple.exists_singularHomologyMap_ofSubsetInnerPairMap_eq_and_eq`: the class `β`,
  in general.
* `TauCeti.TopTriple.isIso_singularHomologyMap_ofSubsetInnerPairMap_inclusion`: the map
  `H_n(bF, B') ⟶ H_n(P, Q)` of the pairs of subsets of `F` and `bF` is an isomorphism when the
  map of the corresponding pairs of subsets of `X` is one.
* `TauCeti.TopTriple.isIso_localHomologyMap_codRestrict_inclusion`: the inclusion `bF → P`
  induces an isomorphism of local homology at a point near which `P` lies in `bF`.
* `TauCeti.TopTriple.exists_singularHomologyMap_ofSubsetInnerPairMap_eq_singularHomologyδOfSubset`:
  the class `β` near a corner point.

Along the way, `ContinuousMap.preimage_codRestrict_singleton` says that corestricting a continuous
map does not change which points it sends to the image of a given point, the form in which the
local homology maps above take that hypothesis.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Limits Set Topology

universe u

namespace ContinuousMap

/-- The corestriction of `f` to `s` takes a point `y` to the image of `x` exactly when
`f y = f x`. -/
theorem preimage_codRestrict_singleton {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : C(α, β)) (s : Set β) (h : ∀ x, f x ∈ s) (x : α) :
    f.codRestrict s h ⁻¹' {f.codRestrict s h x} = f ⁻¹' {f x} :=
  Set.ext fun y ↦ by simp [codRestrict_apply, Subtype.ext_iff]

end ContinuousMap

namespace TauCeti.TopTriple

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k) {Y Z : Type u} [TopologicalSpace Y]
  [TopologicalSpace Z] {P Q : Set Y} (hQP : Q ⊆ P) {B' : Set Z}

/-- Let `Q ⊆ P ⊆ Y`, and let `g : Z → Y` be continuous with values in `P`, sending `B' ⊆ Z` into
`Q`. Let `z ∈ Z ∖ B'` with `g z ∉ Q` be the only point of `Z` that `g` sends to `g z`. Suppose
that `g` induces a surjection `H_d(Z, B') ⟶ H_d(P, Q)` and an injection
`H_d(Z, Z ∖ {z}) ⟶ H_d(P, P ∖ {g z})`, with coefficients in a module `R`. If `ξ ∈ H_d(P, Q)` and
`γ ∈ H_d(Z, Z ∖ {z})` have the same image in `H_d(P, P ∖ {g z})`, then some `β ∈ H_d(Z, B')` has
image `ξ` in `H_d(P, Q)` and image `γ` in `H_d(Z, Z ∖ {z})`. -/
theorem exists_singularHomologyMap_ofSubsetInnerPairMap_eq_and_eq (g : C(Z, Y))
    (hP : ∀ z, g z ∈ P) (hB' : MapsTo g B' Q) {z : Z} (hz : z ∉ B') (hzQ : g z ∉ Q)
    (hg : g ⁻¹' {g z} ⊆ {z}) {d : ℕ}
    (hsurj : Function.Surjective (TopPair.singularHomologyMap
      (ofSubsetInnerPairMap (X := TopCat.of Y) (Y := TopCat.of Z) hQP (TopCat.ofHom g) hP hB')
      R d))
    (hinj : Function.Injective (localHomologyMap R (g.codRestrict P hP) (S := {z})
      (T := {g.codRestrict P hP z}) ((g.preimage_codRestrict_singleton P hP z).subset.trans hg) d))
    (ξ : ↑((innerPair.obj (ofSubset (X := TopCat.of Y) hQP)).singularHomology R d))
    (γ : ↑(localHomology R ({z} : Set Z) d))
    (hγ : localHomologyMap R (g.codRestrict P hP) (S := {z}) (T := {g.codRestrict P hP z})
        ((g.preimage_codRestrict_singleton P hP z).subset.trans hg) d γ =
      TopPair.singularHomologyMap ((TopPair.ofSubsetPreimageValIso hQP).inv ≫
        TopPair.ofSubsetMap (X := TopCat.of P) (B := Subtype.val ⁻¹' Q)
          (B' := ({g.codRestrict P hP z}ᶜ : Set P)) (𝟙 _) (fun x hx h ↦ hzQ (by
            rw [mem_singleton_iff] at h; subst h
            rwa [mem_preimage, ContinuousMap.coe_codRestrict_apply] at hx))) R d ξ) :
    ∃ β : ↑((TopPair.ofSubset (X := TopCat.of Z) B').singularHomology R d),
      TopPair.singularHomologyMap
        (ofSubsetInnerPairMap (X := TopCat.of Y) (Y := TopCat.of Z) hQP (TopCat.ofHom g) hP hB')
        R d β = ξ ∧
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of Z))
        (subset_compl_singleton_iff.2 hz)) R d β = γ := by
  obtain ⟨β, rfl⟩ := hsurj ξ
  refine ⟨β, rfl, hinj ?_⟩
  rw [hγ, localHomologyMap_def, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  refine congrArg (fun φ ↦ TopPair.singularHomologyMap φ R d β) ?_
  rw [ofSubsetInnerPairMap_comp_ofSubsetPreimageValIso_inv_assoc]
  refine (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ ?_ rfl).trans
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by simp [TopCat.codRestrict_def])).symm
  exact fun x hx h ↦ hz (hg (by simpa [Subtype.ext_iff] using h) ▸ hx)

section Corner

variable {𝒜 : Type*} [Category 𝒜] [HasCoproducts.{u} 𝒜] [Abelian 𝒜] (M : 𝒜)
  {X : Type u} [TopologicalSpace X] {F bF K : Set X} {P Q : Set F} {B' : Set bF}

/-- Let `bF ⊆ F` and `K` be subsets of `X`, and let `Q ⊆ P ⊆ F` and `B' ⊆ bF` be the subsets
`P = (F ∖ K) ∪ bF`, `Q = F ∖ K` and `B' = bF ∖ K`, read in `F` and in `bF`. If the inclusion
`(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` of pairs of subsets of `X` induces an isomorphism on
`H_n`, then so does the inclusion `(bF, B') ⟶ (P, Q)` into the inner pair of the triple
`(F, P, Q)`. -/
theorem isIso_singularHomologyMap_ofSubsetInnerPairMap_inclusion (hbF : bF ⊆ F) (hQP : Q ⊆ P)
    (hP : ∀ x : F, x ∈ P ↔ (x : X) ∉ K ∨ (x : X) ∈ bF) (hQ : ∀ x : F, x ∈ Q ↔ (x : X) ∉ K)
    (hB' : ∀ b : bF, b ∈ B' ↔ (b : X) ∉ K) {n : ℕ}
    (hiso : IsIso (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
      (Y := TopCat.of X) (s := bF \ K) (t := bF) (s' := F \ K) (t' := (F \ K) ∪ bF)
      sdiff_subset subset_union_left (ContinuousMap.inclusion subset_union_right)
      fun _ hx ↦ ⟨hbF hx.1, hx.2⟩) M n)) :
    IsIso (TopPair.singularHomologyMap (ofSubsetInnerPairMap hQP
      (TopCat.ofHom (ContinuousMap.inclusion hbF)) (fun b ↦ (hP _).2 (Or.inr b.property))
      fun b hb ↦ (hQ _).2 ((hB' b).1 hb)) M n) := by
  have hPX : ∀ x : ↥((F \ K) ∪ bF), (x : X) ∈ F := fun x ↦ x.property.elim (·.1) (hbF ·)
  -- the pair `(P, Q)` of subsets of `F` is the pair `((F ∖ K) ∪ bF, F ∖ K)` of subsets of `X`
  let e : TopPair.ofInclusion (X := TopCat.of X) (subset_union_left : F \ K ⊆ (F \ K) ∪ bF) ≅
      innerPair.obj (ofSubset (X := TopCat.of F) hQP) :=
    { hom := TopPair.ofHom
        (TopCat.ofHom ⟨fun x ↦ ⟨⟨x, hPX x⟩, (hP _).2 (x.property.imp (·.2) id)⟩, by fun_prop⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨⟨x, x.property.1⟩, (hQ _).2 x.property.2⟩, by fun_prop⟩)
      inv := TopPair.ofHom
        (TopCat.ofHom ⟨fun x ↦ ⟨x.val.val,
          ((hP _).1 x.property).imp (fun h ↦ ⟨x.val.property, h⟩) id⟩, by fun_prop⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨x.val.val, x.val.property, (hQ _).1 x.property⟩, by fun_prop⟩)
      hom_inv_id := by ext : 2 <;> rfl
      inv_hom_id := by ext : 2 <;> rfl }
  -- the pair `(bF, B')` is the pair `(bF, bF ∖ K)` of subsets of `X`
  let e' : TopPair.ofSubset (X := TopCat.of bF) B' ≅
      TopPair.ofInclusion (X := TopCat.of X) (sdiff_subset : bF \ K ⊆ bF) :=
    { hom := TopPair.ofHom (𝟙 _)
        (TopCat.ofHom ⟨fun x ↦ ⟨x.val.val, x.val.property, (hB' _).1 x.property⟩, by fun_prop⟩)
      inv := TopPair.ofHom (𝟙 _)
        (TopCat.ofHom ⟨fun x : ↥(bF \ K) ↦ ⟨⟨x.val, x.property.1⟩, (hB' _).2 x.property.2⟩,
          by fun_prop⟩)
      hom_inv_id := by ext : 2 <;> rfl
      inv_hom_id := by ext : 2 <;> rfl }
  have hfac : ofSubsetInnerPairMap hQP (TopCat.ofHom (ContinuousMap.inclusion hbF))
      (fun b ↦ (hP _).2 (Or.inr b.property)) (fun b hb ↦ (hQ _).2 ((hB' b).1 hb)) =
      e'.hom ≫ TopPair.ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X) (s := bF \ K)
        (t := bF) (s' := F \ K) (t' := (F \ K) ∪ bF) sdiff_subset subset_union_left
        (ContinuousMap.inclusion subset_union_right) (fun _ hx ↦ ⟨hbF hx.1, hx.2⟩) ≫ e.hom := by
    refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun x ↦
      Subtype.ext (Subtype.ext ?_)))
    refine (congrArg Subtype.val (ofSubsetInnerPairMap_fst_apply hQP _ _ _ x)).trans ?_
    exact (congrArg (fun y : ↥((F \ K) ∪ bF) ↦ (y : X)) (TopPair.ofInclusionMap_fst_apply
      (X := TopCat.of X) (Y := TopCat.of X) (s := bF \ K) (t := bF) (s' := F \ K)
      (t' := (F \ K) ∪ bF) (ContinuousMap.inclusion subset_union_right)
      (fun _ hx ↦ ⟨hbF hx.1, hx.2⟩) x)).symm
  have : IsIso (TopPair.singularHomologyMap e.hom M n) := by
    rw [← TopPair.singularHomologyMapIso_hom]; infer_instance
  have : IsIso (TopPair.singularHomologyMap e'.hom M n) := by
    rw [← TopPair.singularHomologyMapIso_hom]; infer_instance
  rw [hfac, TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
  infer_instance

/-- Let `bF ⊆ F` be subsets of a `T₁` space `X`, let `P` be the subset `(F ∖ K) ∪ bF` of `F`,
and let `b ∈ bF` be a point of which `K` is a neighbourhood within `F`. Then the inclusion
`bF → P` induces an isomorphism `H_n(bF, bF ∖ {b}) ≅ H_n(P, P ∖ {b})`: near `b`, the points of
`P` lie in `bF`. -/
theorem isIso_localHomologyMap_codRestrict_inclusion [T1Space X] (hbF : bF ⊆ F)
    (hP : ∀ x : F, x ∈ P ↔ (x : X) ∉ K ∨ (x : X) ∈ bF) (b : bF) (hK : K ∈ 𝓝[F] (b : X))
    (n : ℕ) :
    IsIso (localHomologyMap M ((ContinuousMap.inclusion hbF).codRestrict P
        fun b ↦ (hP _).2 (Or.inr b.property)) (S := {b})
      (T := {((ContinuousMap.inclusion hbF).codRestrict P
        (fun b ↦ (hP _).2 (Or.inr b.property)) b)})
      (((ContinuousMap.inclusion hbF).preimage_codRestrict_singleton _ _ _).subset.trans
        (ContinuousMap.preimage_inclusion_singleton hbF _).le) n) := by
  refine isIso_localHomologyMap_singleton_of_isEmbedding M ?_ ?_ _ n
  · rw [ContinuousMap.coe_codRestrict]
    exact (IsEmbedding.inclusion hbF).codRestrict _ _
  · have h1 : (Subtype.val ⁻¹' K : Set F) ∈ 𝓝 (Set.inclusion hbF b) :=
      preimage_coe_mem_nhds_subtype.2 hK
    have h2 : (Subtype.val ⁻¹' (Subtype.val ⁻¹' K : Set F) : Set P) ∈
        𝓝 ((ContinuousMap.inclusion hbF).codRestrict P
          (fun b ↦ (hP _).2 (Or.inr b.property)) b) := by
      refine ContinuousAt.preimage_mem_nhds (f := (Subtype.val : P → F))
        continuous_subtypeVal.continuousAt ?_
      rw [ContinuousMap.coe_codRestrict_apply]
      exact h1
    refine Filter.mem_of_superset h2 fun p hp ↦ ?_
    have hpb : ((p : F) : X) ∈ bF := ((hP _).1 p.property).resolve_left (not_not.2 hp)
    exact ⟨⟨p, hpb⟩, Subtype.ext ((ContinuousMap.coe_codRestrict_apply _ _ _ _).trans rfl)⟩

end Corner

variable {X : Type u} [TopologicalSpace X] {F bF K Cr : Set X}

/-- **A class of the boundary near a corner point.** Let `bF ⊆ F` and `Cr ⊆ bF` be subsets of a
`T₁` space `X`, let `c ∈ Cr`, and let `K` be a neighbourhood of `c` within `F`. Let `Q ⊆ P ⊆ F`
and `B' ⊆ bF` be the subsets `P = (F ∖ K) ∪ bF`, `Q = F ∖ K` and `B' = bF ∖ K`, read in `F` and
in `bF`, and suppose that the inclusion `(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` of pairs of
subsets of `X` induces an isomorphism on `H_d`, with coefficients in a module `R`. Let
`α ∈ H_(d+1)(F, P)` and `γ ∈ H_d(Cr, Cr ∖ {c})` be such that the image of `γ` under
`Cr → bF → P` in `H_d(P, P ∖ {c})` is the image of the connecting image `δ α ∈ H_d(P, Q)` of the
triple `(F, P, Q)`. Then some `β ∈ H_d(bF, B')` has image `δ α` in `H_d(P, Q)`, and image in
`H_d(bF, bF ∖ {c})` the image of `γ` under the inclusion of `Cr`.

The first property is the hypothesis on `β` of
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset`
for the triple `(F, P, Q)`. -/
theorem exists_singularHomologyMap_ofSubsetInnerPairMap_eq_singularHomologyδOfSubset
    [T1Space X] (hbF : bF ⊆ F) (hCbF : Cr ⊆ bF) {P Q : Set F} (hQP : Q ⊆ P) {B' : Set bF}
    (hP : ∀ x : F, x ∈ P ↔ (x : X) ∉ K ∨ (x : X) ∈ bF) (hQ : ∀ x : F, x ∈ Q ↔ (x : X) ∉ K)
    (hB' : ∀ b : bF, b ∈ B' ↔ (b : X) ∉ K) {d : ℕ}
    (hiso : IsIso (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
      (Y := TopCat.of X) (s := bF \ K) (t := bF) (s' := F \ K) (t' := (F \ K) ∪ bF)
      sdiff_subset subset_union_left (ContinuousMap.inclusion subset_union_right)
      fun _ hx ↦ ⟨hbF hx.1, hx.2⟩) R d))
    (c : Cr) (hK : K ∈ 𝓝[F] (c : X))
    (α : ↑((TopPair.ofSubset (X := TopCat.of F) P).singularHomology R (d + 1)))
    (γ : ↑(localHomology R ({c} : Set Cr) d))
    (hγ : localHomologyMap R ((ContinuousMap.inclusion hbF).codRestrict P
          fun b ↦ (hP _).2 (Or.inr b.property)) (S := {Set.inclusion hCbF c})
        (T := {((ContinuousMap.inclusion hbF).codRestrict P (fun b ↦ (hP _).2 (Or.inr b.property))
          (Set.inclusion hCbF c))})
        (((ContinuousMap.inclusion hbF).preimage_codRestrict_singleton _ _ _).subset.trans
          (ContinuousMap.preimage_inclusion_singleton hbF _).le) d
        (localHomologyMap R (ContinuousMap.inclusion hCbF)
          (ContinuousMap.preimage_inclusion_singleton hCbF c).le d γ) =
      TopPair.singularHomologyMap ((TopPair.ofSubsetPreimageValIso hQP).inv ≫
        TopPair.ofSubsetMap (X := TopCat.of P) (B := Subtype.val ⁻¹' Q)
          (B' := ({((ContinuousMap.inclusion hbF).codRestrict P
            (fun b ↦ (hP _).2 (Or.inr b.property)) (Set.inclusion hCbF c))}ᶜ : Set P)) (𝟙 _)
          fun x hx h ↦ (hQ _).1 hx (by
            rw [mem_singleton_iff] at h; subst h; rw [ContinuousMap.coe_codRestrict_apply]
            exact mem_of_mem_nhdsWithin (hbF (hCbF c.property)) hK))
        R d (singularHomologyδOfSubset R (X := TopCat.of F) hQP (d + 1) d rfl α)) :
    ∃ β : ↑((TopPair.ofSubset (X := TopCat.of bF) B').singularHomology R d),
      TopPair.singularHomologyMap (ofSubsetInnerPairMap hQP
        (TopCat.ofHom (ContinuousMap.inclusion hbF)) (fun b ↦ (hP _).2 (Or.inr b.property))
        fun b hb ↦ (hQ _).2 ((hB' b).1 hb)) R d β =
        singularHomologyδOfSubset R (X := TopCat.of F) hQP (d + 1) d rfl α ∧
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of bF))
        (subset_compl_singleton_iff.2 fun h ↦ (hB' _).1 h
          (mem_of_mem_nhdsWithin (hbF (hCbF c.property)) hK))) R d β =
        localHomologyMap R (ContinuousMap.inclusion hCbF)
          (ContinuousMap.preimage_inclusion_singleton hCbF c).le d γ := by
  have hKc : (c : X) ∈ K := mem_of_mem_nhdsWithin (hbF (hCbF c.property)) hK
  have := isIso_singularHomologyMap_ofSubsetInnerPairMap_inclusion R hbF hQP hP hQ hB' hiso
  have := isIso_localHomologyMap_codRestrict_inclusion R hbF hP (Set.inclusion hCbF c) hK d
  exact exists_singularHomologyMap_ofSubsetInnerPairMap_eq_and_eq R hQP
    (ContinuousMap.inclusion hbF) _ _ (z := Set.inclusion hCbF c) (fun h ↦ (hB' _).1 h hKc)
    (fun h ↦ (hQ _).1 h hKc) (ContinuousMap.preimage_inclusion_singleton hbF _).le
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    ((ModuleCat.mono_iff_injective _).1 inferInstance) _ _ hγ

end TauCeti.TopTriple

end
