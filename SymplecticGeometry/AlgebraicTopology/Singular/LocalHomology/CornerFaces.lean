/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Topology.Stratification.CellLike
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
import SymplecticGeometry.AlgebraicTopology.Singular.MayerVietoris.HalfSpaces
import SymplecticGeometry.Topology.Stratification.CornerFaces
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair

/-!
# Relative classes near a corner of codimension two split along the two faces

Let `B` be a topological manifold of dimension `d` without boundary in a Hausdorff space `X`, and
let `(F, bF)` and `(F', bF')` be manifolds with boundary of dimension `d` inside `B`, the two faces
at a corner `C ⊆ bF ∩ bF'`. Suppose that near a point `y ∈ C` the faces cover `B` and meet only in
`C`. This file shows that every neighbourhood of `y` contains a compact neighbourhood `K` of `y` in
`B`, on which `bF`, `C` and `bF'` agree, such that the map
`Hₙ(F, (F ∖ K) ∪ bF) ⊞ Hₙ(F', (F' ∖ K) ∪ bF') ⟶ Hₙ(B, (B ∖ K) ∪ (C ∩ K))`
induced by the two inclusions of pairs is an isomorphism in every degree, for coefficients in any
object of an abelian category
(`TauCeti.IsManifoldBoundaryPair.exists_isIso_biprodDesc_singularHomologyMap`).

Near `y` the corner has a bicollar `b : D × ℝ → B` whose two halves lie in the two faces
(`TauCeti.IsManifoldBoundaryPair.exists_isBicollar_inclusion`). Take `K` to be the image under `b`
of `L ×ˢ [-1, 1]` for a compact neighbourhood `L` of `y` in `D`. Each of the three pairs is then
excised to its part in the range of `b`, which `b` identifies with the corresponding pair of the
model `D × ℝ` (`TopPair.isIso_biprodDesc_singularHomologyMap_of_isOpenEmbedding`). The excision
applies to maps of pairs given by an embedding of the ambient spaces
(`TopPair.isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding`, a case of Tau Ceti's
`TopPair.isIso_singularHomologyMap_of_open_cover`). In the model, the map is an isomorphism
(`TopPair.isIso_biprodDesc_singularHomologyMap_halfSpaces`).

For `d = 0` the boundaries `bF` and `bF'`, and so `C`, are empty, and there is no point `y ∈ C`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (excision) and
  Section 2.2 (the relative Mayer–Vietoris sequence).
* [M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962),
  331–341][Brown1962]
-/

public section

open CategoryTheory Limits Set Topology

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Excision along an embedding of pairs of subspaces.** Let `g : t → t'` be an embedding that
carries `s` into `s'` and whose preimage of `s'` is `s`. If `t'` is covered by an open set inside
the range of `g` and an open set inside `s'`, then the map of pairs `(t, s) ⟶ (t', s')` induced by
`g` is an isomorphism on relative singular homology. -/
theorem isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding {X Y : TopCat.{w}}
    {s t : Set X} {s' t' : Set Y} (hst : s ⊆ t) (hst' : s' ⊆ t') (g : C(t, t'))
    (hg : ∀ x : t, (x : X) ∈ s → (g x : Y) ∈ s') (hge : IsEmbedding g)
    (hgs : ∀ x : t, (g x : Y) ∈ s' → (x : X) ∈ s) {O W : Set t'} (hO : IsOpen O)
    (hOg : O ⊆ range g) (hW : IsOpen W) (hWs : ∀ x ∈ W, (x : Y) ∈ s') (hOW : O ∪ W = univ)
    (n : ℕ) : IsIso (TopPair.singularHomologyMap (ofInclusionMap hst hst' g hg) R n) := by
  refine isIso_singularHomologyMap_of_open_cover R _ (by rw [ofInclusionMap_fst]; exact hge)
    (fun x hx ↦ ?_) (fun b : Bool ↦ cond b O W) (by rintro (_ | _) <;> assumption)
    (union_eq_iUnion.symm.trans hOW) ?_ n
  · rw [range_ofInclusion_map, ofInclusionMap_fst_apply] at hx
    rw [range_ofInclusion_map]
    exact hgs x hx
  rintro (_ | _)
  · left
    rw [range_ofInclusion_map]
    exact hWs
  · right
    rw [ofInclusionMap_fst]
    exact hOg

variable {X : Type w} [TopologicalSpace X] {B F F' bF bF' Cr K : Set X} {V : Type w}
  [TopologicalSpace V] {b : V × ℝ → B} {L : Set V} {s : ℝ}

/-- **Relative classes split along the two halves of an open embedding of `V × ℝ`.** Let
`b : V × ℝ → B` be an open embedding into a subspace `B` of `X` that sends `(v, t)` into `F`
exactly when `0 ≤ t`, into `F'` exactly when `t ≤ 0`, and into `Cr` exactly when `t = 0`, where
`F, F' ⊆ B` and `Cr ⊆ bF ∩ bF'` with `bF ⊆ F` and `bF' ⊆ F'`. Let `K` be the image of
`L ×ˢ [-s, s]` for some `L ⊆ V` and `s > 0`, closed in `X`, with `bF ∩ K ⊆ Cr` and
`bF' ∩ K ⊆ Cr`. Then the map
`Hₙ(F, (F ∖ K) ∪ bF) ⊞ Hₙ(F', (F' ∖ K) ∪ bF') ⟶ Hₙ(B, (B ∖ K) ∪ (Cr ∩ K))` induced by the
inclusions of pairs is an isomorphism in every degree `n`. -/
theorem isIso_biprodDesc_singularHomologyMap_of_isOpenEmbedding (hFB : F ⊆ B) (hF'B : F' ⊆ B)
    (hbFF : bF ⊆ F) (hbF'F' : bF' ⊆ F') (hCbF : Cr ⊆ bF) (hCbF' : Cr ⊆ bF') (hCB : Cr ⊆ B)
    (hb : IsOpenEmbedding b) (hbF : ∀ p, (b p : X) ∈ F ↔ 0 ≤ p.2)
    (hbF' : ∀ p, (b p : X) ∈ F' ↔ p.2 ≤ 0) (hbC : ∀ p, (b p : X) ∈ Cr ↔ p.2 = 0)
    (hs : 0 < s) (hK : (fun p ↦ (b p : X)) '' (L ×ˢ Icc (-s) s) = K) (hKc : IsClosed K)
    (hbFK : bF ∩ K ⊆ Cr) (hbF'K : bF' ∩ K ⊆ Cr) (n : ℕ) :
    IsIso (biprod.desc
      (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
        (s := (F \ K) ∪ bF) (t := F) (s' := (B \ K) ∪ (Cr ∩ K)) (t' := B)
        (union_subset sdiff_subset hbFF) (union_subset sdiff_subset (inter_subset_left.trans hCB))
        (ContinuousMap.inclusion hFB) fun x hx ↦ by
          rcases hx with ⟨-, hxK⟩ | hxb
          · exact Or.inl ⟨hFB x.property, hxK⟩
          · by_cases hxK : (x : X) ∈ K
            · exact Or.inr ⟨hbFK ⟨hxb, hxK⟩, hxK⟩
            · exact Or.inl ⟨hFB x.property, hxK⟩) R n)
      (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
        (s := (F' \ K) ∪ bF') (t := F') (s' := (B \ K) ∪ (Cr ∩ K)) (t' := B)
        (union_subset sdiff_subset hbF'F') (union_subset sdiff_subset (inter_subset_left.trans hCB))
        (ContinuousMap.inclusion hF'B) fun x hx ↦ by
          rcases hx with ⟨-, hxK⟩ | hxb
          · exact Or.inl ⟨hF'B x.property, hxK⟩
          · by_cases hxK : (x : X) ∈ K
            · exact Or.inr ⟨hbF'K ⟨hxb, hxK⟩, hxK⟩
            · exact Or.inl ⟨hF'B x.property, hxK⟩) R n)) := by
  set K' : Set (V × ℝ) := L ×ˢ Icc (-s) s
  have hbinj : Function.Injective fun p ↦ (b p : X) :=
    Subtype.val_injective.comp hb.isEmbedding.injective
  -- A point of the model lies in `K'` exactly when its image lies in `K`.
  have hmemK (p : V × ℝ) : (b p : X) ∈ K ↔ p ∈ K' := by
    rw [← hK, hbinj.mem_set_image]
  have hKb {x : X} (hx : x ∈ K) : ∃ p, (b p : X) = x := by
    rw [← hK] at hx
    obtain ⟨p, -, rfl⟩ := hx
    exact ⟨p, rfl⟩
  have hbemb : IsEmbedding fun p ↦ (b p : X) := IsEmbedding.subtypeVal.comp hb.isEmbedding
  -- The three comparison maps from the model, and the open sets along which they excise.
  let gU : C(↥(Prod.snd ⁻¹' Ici (0 : ℝ) : Set (V × ℝ)), F) :=
    ⟨fun p ↦ ⟨b p, (hbF p).2 p.property⟩, by fun_prop⟩
  let gL : C(↥(Prod.snd ⁻¹' Iic (0 : ℝ) : Set (V × ℝ)), F') :=
    ⟨fun p ↦ ⟨b p, (hbF' p).2 p.property⟩, by fun_prop⟩
  let gB : C(↥(univ : Set (V × ℝ)), B) := ⟨fun p ↦ b p, by fun_prop⟩
  have hgU : ∀ x : ↥(Prod.snd ⁻¹' Ici (0 : ℝ) : Set (V × ℝ)),
      (x : V × ℝ) ∈ (Prod.snd ⁻¹' Ici 0 \ K') ∪ Prod.snd ⁻¹' {0} →
        (gU x : X) ∈ (F \ K) ∪ bF := by
    rintro ⟨p, hp⟩ (⟨-, hpK⟩ | hp0)
    · exact Or.inl ⟨(hbF p).2 hp, fun h ↦ hpK ((hmemK p).1 h)⟩
    · exact Or.inr (hCbF ((hbC p).2 hp0))
  have hgL : ∀ x : ↥(Prod.snd ⁻¹' Iic (0 : ℝ) : Set (V × ℝ)),
      (x : V × ℝ) ∈ (Prod.snd ⁻¹' Iic 0 \ K') ∪ Prod.snd ⁻¹' {0} →
        (gL x : X) ∈ (F' \ K) ∪ bF' := by
    rintro ⟨p, hp⟩ (⟨-, hpK⟩ | hp0)
    · exact Or.inl ⟨(hbF' p).2 hp, fun h ↦ hpK ((hmemK p).1 h)⟩
    · exact Or.inr (hCbF' ((hbC p).2 hp0))
  have hgB : ∀ x : ↥(univ : Set (V × ℝ)), (x : V × ℝ) ∈ K'ᶜ ∪ (Prod.snd ⁻¹' {0} ∩ K') →
      (gB x : X) ∈ (B \ K) ∪ (Cr ∩ K) := by
    rintro ⟨p, _⟩ (hpK | ⟨hp0, hpK⟩)
    · exact Or.inl ⟨(b p).property, fun h ↦ hpK ((hmemK p).1 h)⟩
    · exact Or.inr ⟨(hbC p).2 hp0, (hmemK p).2 hpK⟩
  have hsU : (Prod.snd ⁻¹' Ici 0 \ K') ∪ Prod.snd ⁻¹' {0} ⊆ Prod.snd ⁻¹' Ici (0 : ℝ) :=
    union_subset sdiff_subset fun p hp ↦ mem_Ici.2 (mem_singleton_iff.1 hp).ge
  have hsL : (Prod.snd ⁻¹' Iic 0 \ K') ∪ Prod.snd ⁻¹' {0} ⊆ Prod.snd ⁻¹' Iic (0 : ℝ) :=
    union_subset sdiff_subset fun p hp ↦ mem_Iic.2 (mem_singleton_iff.1 hp).le
  have hsF : (F \ K) ∪ bF ⊆ F := union_subset sdiff_subset hbFF
  have hsF' : (F' \ K) ∪ bF' ⊆ F' := union_subset sdiff_subset hbF'F'
  have hsB : (B \ K) ∪ (Cr ∩ K) ⊆ B := union_subset sdiff_subset (inter_subset_left.trans hCB)
  let fU := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of X) hsU hsF gU hgU) R n
  let fL := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of X) hsL hsF' gL hgL) R n
  let fB := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of X) (s := K'ᶜ ∪ (Prod.snd ⁻¹' {0} ∩ K')) (subset_univ _) hsB gB hgB) R n
  have hU : IsIso fU := by
    refine isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding (X := TopCat.of (V × ℝ))
      (Y := TopCat.of X) R _ _ gU hgU ?_ ?_ (O := inclusion hFB ⁻¹' range b)
      (W := Subtype.val ⁻¹' Kᶜ) (hb.isOpen_range.preimage (continuous_inclusion hFB)) ?_
      (hKc.isOpen_compl.preimage continuous_subtypeVal) (fun x hx ↦ Or.inl ⟨x.property, hx⟩) ?_ n
    · exact (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
        (hbemb.comp IsEmbedding.subtypeVal)
    · rintro ⟨p, hp⟩ hx
      by_cases hpK : p ∈ K'
      · refine Or.inr ((hbC p).1 ?_)
        rcases hx with ⟨-, h⟩ | hpb
        · exact absurd ((hmemK p).2 hpK) h
        · exact hbFK ⟨hpb, (hmemK p).2 hpK⟩
      · exact Or.inl ⟨hp, hpK⟩
    · rintro x ⟨p, hp⟩
      have hpx : (b p : X) = x := congrArg Subtype.val hp
      exact ⟨⟨p, (hbF p).1 (hpx ▸ x.property)⟩, Subtype.ext hpx⟩
    · refine eq_univ_of_forall fun x ↦ ?_
      by_cases hxK : (x : X) ∈ K
      · obtain ⟨p, hp⟩ := hKb hxK
        exact Or.inl ⟨p, Subtype.ext hp⟩
      · exact Or.inr hxK
  have hL : IsIso fL := by
    refine isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding (X := TopCat.of (V × ℝ))
      (Y := TopCat.of X) R _ _ gL hgL ?_ ?_ (O := inclusion hF'B ⁻¹' range b)
      (W := Subtype.val ⁻¹' Kᶜ) (hb.isOpen_range.preimage (continuous_inclusion hF'B)) ?_
      (hKc.isOpen_compl.preimage continuous_subtypeVal) (fun x hx ↦ Or.inl ⟨x.property, hx⟩) ?_ n
    · exact (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
        (hbemb.comp IsEmbedding.subtypeVal)
    · rintro ⟨p, hp⟩ hx
      by_cases hpK : p ∈ K'
      · refine Or.inr ((hbC p).1 ?_)
        rcases hx with ⟨-, h⟩ | hpb
        · exact absurd ((hmemK p).2 hpK) h
        · exact hbF'K ⟨hpb, (hmemK p).2 hpK⟩
      · exact Or.inl ⟨hp, hpK⟩
    · rintro x ⟨p, hp⟩
      have hpx : (b p : X) = x := congrArg Subtype.val hp
      exact ⟨⟨p, (hbF' p).1 (hpx ▸ x.property)⟩, Subtype.ext hpx⟩
    · refine eq_univ_of_forall fun x ↦ ?_
      by_cases hxK : (x : X) ∈ K
      · obtain ⟨p, hp⟩ := hKb hxK
        exact Or.inl ⟨p, Subtype.ext hp⟩
      · exact Or.inr hxK
  have hB : IsIso fB := by
    refine isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding (X := TopCat.of (V × ℝ))
      (Y := TopCat.of X) R _ _ gB hgB ?_ ?_ (O := range b) (W := Subtype.val ⁻¹' Kᶜ)
      hb.isOpen_range ?_ (hKc.isOpen_compl.preimage continuous_subtypeVal)
      (fun x hx ↦ Or.inl ⟨x.property, hx⟩) ?_ n
    · exact (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
        (hbemb.comp IsEmbedding.subtypeVal)
    · rintro ⟨p, _⟩ hx
      by_cases hpK : p ∈ K'
      · refine Or.inr ⟨(hbC p).1 ?_, hpK⟩
        rcases hx with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd ((hmemK p).2 hpK) h
        · exact h
      · exact Or.inl hpK
    · rintro x ⟨p, rfl⟩
      exact ⟨⟨p, mem_univ p⟩, rfl⟩
    · refine eq_univ_of_forall fun x ↦ ?_
      by_cases hxK : (x : X) ∈ K
      · obtain ⟨p, hp⟩ := hKb hxK
        exact Or.inl ⟨p, Subtype.ext hp⟩
      · exact Or.inr hxK
  -- The sum map of the model, followed by `fB`, is the sum map of `X` after `fU ⊞ fL`.
  have hM := isIso_biprodDesc_singularHomologyMap_halfSpaces R L hs n
  have := isIso_of_mono_of_epi (biprod.map fU fL)
  have : IsIso (inv (biprod.map fU fL) ≫ biprod.desc
      (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
        (Y := TopCat.of (V × ℝ)) hsU (subset_univ _) (ContinuousMap.inclusion (subset_univ _))
        fun p hp ↦ by
          rcases hp with ⟨-, hp⟩ | hp
          · exact Or.inl hp
          · by_cases hK : (p : V × ℝ) ∈ L ×ˢ Icc (-s) s
            · exact Or.inr ⟨hp, hK⟩
            · exact Or.inl hK) R n)
      (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
        (Y := TopCat.of (V × ℝ)) hsL (subset_univ _) (ContinuousMap.inclusion (subset_univ _))
        fun p hp ↦ by
          rcases hp with ⟨-, hp⟩ | hp
          · exact Or.inl hp
          · by_cases hK : (p : V × ℝ) ∈ L ×ˢ Icc (-s) s
            · exact Or.inr ⟨hp, hK⟩
            · exact Or.inl hK) R n) ≫ fB) := by
    infer_instance
  convert this using 1
  rw [IsIso.eq_inv_comp]
  apply biprod.hom_ext' <;>
    simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_map_assoc,
      biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc, fU, fL, fB,
      ← singularHomologyMap_comp] <;>
    exact congrArg (TopPair.singularHomologyMap · R n)
      (ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ fun _ ↦ by simp [gU, gL, gB])

end TopPair

namespace TauCeti.IsManifoldBoundaryPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : Type w} [TopologicalSpace X] {B F bF F' bF' Cr : Set X} {d : ℤ} {y : X}

/-- **Near a corner of codimension two, relative classes of the base split along the two
faces.** In a Hausdorff space `X`, let `B` be a manifold of dimension `d` without boundary, and
`(F, bF)`, `(F', bF')` manifolds with boundary of dimension `d` contained in `B`, with
`Cr ⊆ bF ∩ bF'`. Let `y ∈ Cr` have a neighbourhood `W` with `W ∩ B ⊆ F ∪ F'` and
`W ∩ F ∩ F' ⊆ Cr`. Then every neighbourhood `N` of `y` contains a compact neighbourhood `K` of `y`
in `B` with `bF ∩ K = Cr ∩ K = bF' ∩ K`, such that in every degree `n` the map
`Hₙ(F, (F ∖ K) ∪ bF) ⊞ Hₙ(F', (F' ∖ K) ∪ bF') ⟶ Hₙ(B, (B ∖ K) ∪ (Cr ∩ K))`
induced by the two inclusions of pairs is an isomorphism, for coefficients in any object `R` of
an abelian category. -/
theorem exists_isIso_biprodDesc_singularHomologyMap [T2Space X]
    (hB : IsManifoldBoundaryPair B ∅ d) (hF : IsManifoldBoundaryPair F bF d)
    (hF' : IsManifoldBoundaryPair F' bF' d) (hFB : F ⊆ B) (hF'B : F' ⊆ B) (hCF : Cr ⊆ bF)
    (hCF' : Cr ⊆ bF') (hy : y ∈ Cr) {W : Set X} (hW : W ∈ 𝓝 y) (hWB : W ∩ B ⊆ F ∪ F')
    (hWC : W ∩ F ∩ F' ⊆ Cr) {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ (K : Set X) (hK : bF ∩ K = Cr ∩ K) (hK' : bF' ∩ K = Cr ∩ K), IsCompact K ∧ K ⊆ B ∧
      K ∈ 𝓝[B] y ∧ K ⊆ N ∧ ∀ n : ℕ, IsIso (biprod.desc
        (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
          (Y := TopCat.of X) (s := (F \ K) ∪ bF) (t := F) (s' := (B \ K) ∪ (Cr ∩ K)) (t' := B)
          (union_subset sdiff_subset hF.subset)
          (union_subset sdiff_subset (inter_subset_left.trans (hCF.trans (hF.subset.trans hFB))))
          (ContinuousMap.inclusion hFB) fun x hx ↦ by
            rcases hx with ⟨-, hxK⟩ | hxb
            · exact Or.inl ⟨hFB x.property, hxK⟩
            · by_cases hxK : (x : X) ∈ K
              · exact Or.inr (hK.subset ⟨hxb, hxK⟩)
              · exact Or.inl ⟨hFB x.property, hxK⟩) R n)
        (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
          (Y := TopCat.of X) (s := (F' \ K) ∪ bF') (t := F') (s' := (B \ K) ∪ (Cr ∩ K)) (t' := B)
          (union_subset sdiff_subset hF'.subset)
          (union_subset sdiff_subset (inter_subset_left.trans (hCF.trans (hF.subset.trans hFB))))
          (ContinuousMap.inclusion hF'B) fun x hx ↦ by
            rcases hx with ⟨-, hxK⟩ | hxb
            · exact Or.inl ⟨hF'B x.property, hxK⟩
            · by_cases hxK : (x : X) ∈ K
              · exact Or.inr (hK'.subset ⟨hxb, hxK⟩)
              · exact Or.inl ⟨hF'B x.property, hxK⟩) R n)) := by
  obtain ⟨D, hDC, b, hyD, -, hb, hbp⟩ :=
    hB.exists_isBicollar_inclusion hF hF' hFB hF'B hCF hCF' hy hW hWB hWC hN
  -- `D × ℝ` is an open subspace of the manifold `B`, so it is locally compact; take a compact
  -- neighbourhood `Q` of `(y, 0)` and its projection `L` to `D`.
  have := hB.locallyCompactSpace
  have : LocallyCompactSpace (D × ℝ) := hb.isOpenEmbedding.locallyCompactSpace
  obtain ⟨Q, hQc, hQ⟩ := exists_compact_mem_nhds ((⟨y, hyD⟩ : D), (0 : ℝ))
  set L : Set D := Prod.fst '' Q
  have hLc : IsCompact L := hQc.image continuous_fst
  have hL : L ∈ 𝓝 (⟨y, hyD⟩ : D) := isOpenMap_fst.image_mem_nhds hQ
  set K := (fun p ↦ (b p : X)) '' (L ×ˢ Icc (-1) 1) with hKdef
  have hbc : Continuous fun p ↦ (b p : X) :=
    continuous_subtypeVal.comp hb.isOpenEmbedding.continuous
  have hKc : IsCompact K := (hLc.prod isCompact_Icc).image hbc
  have hbF (p : D × ℝ) : (b p : X) ∈ bF ↔ (b p : X) ∈ Cr := (hbp p).2.2.2.2.1
  have hbF' (p : D × ℝ) : (b p : X) ∈ bF' ↔ (b p : X) ∈ Cr := (hbp p).2.2.2.2.2
  have hKbF {G : Set X} (hG : ∀ p, (b p : X) ∈ G ↔ (b p : X) ∈ Cr) (hCG : Cr ⊆ G) :
      G ∩ K = Cr ∩ K := by
    ext x
    refine ⟨?_, fun h ↦ ⟨hCG h.1, h.2⟩⟩
    rintro ⟨hx, p, hp, rfl⟩
    exact ⟨(hG p).1 hx, p, hp, rfl⟩
  have hK := hKbF hbF hCF
  have hK' := hKbF hbF' hCF'
  refine ⟨K, hK, hK', hKc, image_subset_iff.2 fun p _ ↦ (b p).property, ?_, ?_, fun n ↦ ?_⟩
  · rw [nhdsWithin_eq_map_subtypeVal (hCF.trans (hF.subset.trans hFB) hy), Filter.mem_map]
    have h0 : b (⟨y, hyD⟩, 0) = ⟨y, hCF.trans (hF.subset.trans hFB) hy⟩ :=
      (hb.apply_zero _).trans (Set.inclusion_mk _ _)
    have := hb.isOpenEmbedding.isOpenMap.image_mem_nhds
      (prod_mem_nhds hL (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
    rw [h0] at this
    refine Filter.mem_of_superset this ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (hbp p).1
  · exact TopPair.isIso_biprodDesc_singularHomologyMap_of_isOpenEmbedding R hFB hF'B hF.subset
      hF'.subset hCF hCF' (hCF.trans (hF.subset.trans hFB)) hb.isOpenEmbedding
      (fun p ↦ (hbp p).2.1) (fun p ↦ (hbp p).2.2.1) (fun p ↦ (hbp p).2.2.2.1) one_pos
      hKdef.symm hKc.isClosed (fun x hx ↦ (hK.subset hx).1) (fun x hx ↦ (hK'.subset hx).1) n

end TauCeti.IsManifoldBoundaryPair

end
