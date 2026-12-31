/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Topology.Stratification.CellLike
public import SymplecticGeometry.Order.BooleanAlgebra.Set
import SymplecticGeometry.AlgebraicTopology.Singular.PairDeformation
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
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
model `D × ℝ`, by the excision of a pair to its preimage under an open embedding,
`TopPair.isIso_singularHomologyMap_ofInclusionMap_of_isOpenEmbedding`, of
`SymplecticGeometry/AlgebraicTopology/Singular/PairMap.lean`. In the model, the map is an
isomorphism (`TopPair.isIso_biprodDesc_singularHomologyMap_halfSpaces`), and so it is in `B`
(`TopPair.isIso_biprodDesc_singularHomologyMap_halfSpaces_of_isOpenEmbedding`).

For the same `K`, the inclusion of pairs `(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` also induces an
isomorphism in every degree, and so does the one for `F'`. This is not a plain case of excision:
the set to excise, the part of `F ∖ bF` outside `K`, has closure meeting `bF ∩ K` on the frontier
of `K`. In the model, the pair is excised instead to its part of height less than `1`, which the
straight-line homotopy to height `0` deforms onto the boundary pair
(`TopPair.isIso_singularHomologyMap_boundary_of_isOpenEmbedding`, with the deformation of
`SymplecticGeometry/AlgebraicTopology/Singular/PairDeformation.lean`). The same steps prove
`TauCeti.IsCollar.isIso_singularHomologyMap_ofSubsetInnerPairMap_compl_image_segments`
(`LocalHomology/Boundary/CollarExcision.lean`) for a one-sided collar in an ambient space, with
the pairs written through complements in that space; here the pairs are subspaces of `X` and the
collar is a half of the bicollar `b`.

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
  {X : Type w} [TopologicalSpace X] {B F F' bF bF' Cr K : Set X} {V : Type w}
  [TopologicalSpace V] {b : V × ℝ → B} {L : Set V} {s : ℝ}

/-- Excision of one face `(G, (G ∖ K) ∪ bG)` to its part in the range of `b`, read in the model
through `b` as the pair `(Hᵥ, (Hᵥ ∖ K') ∪ V × {0})`, where `Hᵥ = V × H` is the preimage of `G`
and `K' = L ×ˢ [-s, s]` is the preimage of `K`. -/
private theorem isIso_singularHomologyMap_face_of_isOpenEmbedding {G bG : Set X} {H : Set ℝ}
    (hGB : G ⊆ B) (hbGG : bG ⊆ G) (hb : IsOpenEmbedding b)
    (hbG : ∀ p, (b p : X) ∈ G ↔ p.2 ∈ H) (hbC : ∀ p, (b p : X) ∈ Cr ↔ p.2 = 0)
    (hKb : K ⊆ range fun p ↦ (b p : X)) (hmemK : ∀ p, (b p : X) ∈ K ↔ p ∈ L ×ˢ Icc (-s) s)
    (hKc : IsClosed K) (hbGK : bG ∩ K ⊆ Cr)
    (hu : (Prod.snd ⁻¹' H \ L ×ˢ Icc (-s) s) ∪ Prod.snd ⁻¹' {0} ⊆ Prod.snd ⁻¹' H)
    (g : C(↥(Prod.snd ⁻¹' H : Set (V × ℝ)), G)) (hgb : ∀ p, (g p : X) = b p)
    (hg : ∀ p : ↥(Prod.snd ⁻¹' H : Set (V × ℝ)),
      (p : V × ℝ) ∈ (Prod.snd ⁻¹' H \ L ×ˢ Icc (-s) s) ∪ Prod.snd ⁻¹' {0} →
        (g p : X) ∈ (G \ K) ∪ bG) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
      (Y := TopCat.of X) hu (union_subset sdiff_subset hbGG) g hg) R n) := by
  refine isIso_singularHomologyMap_ofInclusionMap_of_isOpenEmbedding R _ _ hGB g hgb hg hb hKb hKc
    (fun p hp ↦ (hbG p).1 hp) ?_ (fun x hx ↦ Or.inl hx) n
  rintro p hp (⟨-, h⟩ | h)
  · exact Or.inl ⟨hp, fun hpK ↦ h ((hmemK p).2 hpK)⟩
  · by_cases hpK : p ∈ L ×ˢ Icc (-s) s
    · exact Or.inr ((hbC p).1 (hbGK ⟨h, (hmemK p).2 hpK⟩))
    · exact Or.inl ⟨hp, hpK⟩

/-- **Relative classes split along the two halves of an open embedding of `V × ℝ`.** Let
`b : V × ℝ → B` be an open embedding into a subspace `B` of `X` that sends `(v, t)` into `F`
exactly when `0 ≤ t`, into `F'` exactly when `t ≤ 0`, and into `Cr` exactly when `t = 0`, where
`F, F' ⊆ B` and `Cr ⊆ bF ∩ bF'` with `bF ⊆ F` and `bF' ⊆ F'`. Let `K` be the image of
`L ×ˢ [-s, s]` for some `L ⊆ V` and `s > 0`, closed in `X`, with `bF ∩ K ⊆ Cr` and
`bF' ∩ K ⊆ Cr`. Then the map
`Hₙ(F, (F ∖ K) ∪ bF) ⊞ Hₙ(F', (F' ∖ K) ∪ bF') ⟶ Hₙ(B, (B ∖ K) ∪ (Cr ∩ K))` induced by the
inclusions of pairs is an isomorphism in every degree `n`. This transports
`TopPair.isIso_biprodDesc_singularHomologyMap_halfSpaces` along `b`. -/
theorem isIso_biprodDesc_singularHomologyMap_halfSpaces_of_isOpenEmbedding (hFB : F ⊆ B)
    (hF'B : F' ⊆ B) (hbFF : bF ⊆ F) (hbF'F' : bF' ⊆ F') (hCbF : Cr ⊆ bF) (hCbF' : Cr ⊆ bF')
    (hb : IsOpenEmbedding b) (hbF : ∀ p, (b p : X) ∈ F ↔ 0 ≤ p.2)
    (hbF' : ∀ p, (b p : X) ∈ F' ↔ p.2 ≤ 0) (hbC : ∀ p, (b p : X) ∈ Cr ↔ p.2 = 0)
    (hs : 0 < s) (hK : (fun p ↦ (b p : X)) '' (L ×ˢ Icc (-s) s) = K) (hKc : IsClosed K)
    (hbFK : bF ∩ K ⊆ Cr) (hbF'K : bF' ∩ K ⊆ Cr) (n : ℕ) :
    IsIso (biprod.desc
      (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
        (s := (F \ K) ∪ bF) (t := F) (s' := (B \ K) ∪ (Cr ∩ K)) (t' := B)
        (union_subset sdiff_subset hbFF)
        (union_subset sdiff_subset (inter_subset_left.trans (hCbF.trans (hbFF.trans hFB))))
        (ContinuousMap.inclusion hFB) fun _ hx ↦
          sdiff_union_subset_sdiff_union_inter hFB (hbFF.trans hFB) hbFK hx) R n)
      (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
        (s := (F' \ K) ∪ bF') (t := F') (s' := (B \ K) ∪ (Cr ∩ K)) (t' := B)
        (union_subset sdiff_subset hbF'F')
        (union_subset sdiff_subset (inter_subset_left.trans (hCbF.trans (hbFF.trans hFB))))
        (ContinuousMap.inclusion hF'B) fun _ hx ↦
          sdiff_union_subset_sdiff_union_inter hF'B (hbF'F'.trans hF'B) hbF'K hx) R n)) := by
  set K' : Set (V × ℝ) := L ×ˢ Icc (-s) s
  have hbinj : Function.Injective fun p ↦ (b p : X) :=
    Subtype.val_injective.comp hb.isEmbedding.injective
  -- A point of the model lies in `K'` exactly when its image lies in `K`.
  have hmemK (p : V × ℝ) : (b p : X) ∈ K ↔ p ∈ K' := by
    rw [← hK, hbinj.mem_set_image]
  have hKb : K ⊆ range fun p ↦ (b p : X) := hK ▸ image_subset_range _ _
  -- The three comparison maps from the model.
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
  have hsB : (B \ K) ∪ (Cr ∩ K) ⊆ B :=
    union_subset sdiff_subset (inter_subset_left.trans (hCbF.trans (hbFF.trans hFB)))
  let fU := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of X) hsU (union_subset sdiff_subset hbFF) gU hgU) R n
  let fL := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of X) hsL (union_subset sdiff_subset hbF'F') gL hgL) R n
  let fB := TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
    (Y := TopCat.of X) (s := K'ᶜ ∪ (Prod.snd ⁻¹' {0} ∩ K')) (subset_univ _) hsB gB hgB) R n
  have hU : IsIso fU := isIso_singularHomologyMap_face_of_isOpenEmbedding R hFB hbFF hb hbF hbC
    hKb hmemK hKc hbFK hsU gU (fun _ ↦ by simp [gU]) hgU n
  have hL : IsIso fL := isIso_singularHomologyMap_face_of_isOpenEmbedding R hF'B hbF'F' hb
    hbF' hbC hKb hmemK hKc hbF'K hsL gL (fun _ ↦ by simp [gL]) hgL n
  have hB : IsIso fB := by
    refine isIso_singularHomologyMap_ofInclusionMap_of_isOpenEmbedding R _ hsB subset_rfl gB
      (fun _ ↦ by simp [gB]) hgB hb hKb hKc (fun p _ ↦ mem_univ p) ?_
      (fun x hx ↦ Or.inl hx) n
    intro p _ hp
    by_cases hpK : p ∈ K'
    · refine Or.inr ⟨(hbC p).1 ?_, hpK⟩
      rcases hp with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd ((hmemK p).2 hpK) h
      · exact h
    · exact Or.inl hpK
  -- The sum map of `X` after `fU ⊞ fL` is the sum map of the model followed by `fB`.
  have := isIso_of_mono_of_epi (biprod.map fU fL)
  refine IsIso.of_isIso_fac_left (f := biprod.map fU fL)
    (hh := IsIso.comp_isIso' (isIso_biprodDesc_singularHomologyMap_halfSpaces R L hs n) hB) ?_
  apply biprod.hom_ext' <;>
    simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.inl_map_assoc,
      biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc, fU, fL, fB,
      ← singularHomologyMap_comp] <;>
    exact congrArg (TopPair.singularHomologyMap · R n)
      (ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ fun _ ↦ by simp [gU, gL, gB])

/-- In the model `V × ℝ`, the inclusion of the boundary pair `(V × {0}, (V ∖ L) × {0})` into the
pair of the points of height in `[0, s)` that lie at height `0` or outside `L × ℝ`, relative to
those outside `L × ℝ`, induces an isomorphism on relative singular homology: the straight-line
homotopy to height `0` deforms the second pair onto the first. -/
private theorem isIso_singularHomologyMap_heightLT_of_zero {L : Set V} {A A' M M' : Set (V × ℝ)}
    (hA : A = {p | p.2 = 0}) (hA' : A' = {p | p.2 = 0 ∧ p.1 ∉ L})
    (hM : M = {p | 0 ≤ p.2 ∧ p.2 < s ∧ (p.2 = 0 ∨ p.1 ∉ L)})
    (hM' : M' = {p | 0 ≤ p.2 ∧ p.2 < s ∧ p.1 ∉ L}) (hAA' : A' ⊆ A) (hMM' : M' ⊆ M) (hAM : A ⊆ M)
    (hAM' : A' ⊆ M') (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
      (Y := TopCat.of (V × ℝ)) hAA' hMM' (ContinuousMap.inclusion hAM) fun _ hx ↦ hAM' hx)
      R n) := by
  subst hA hA' hM hM'
  refine isIso_singularHomologyMap_ofInclusionMap_inclusion_of_deformation R hAA' hMM' hAM hAM'
    (fun q ↦ ((q.2 : V × ℝ).1, (1 - (q.1 : ℝ)) * (q.2 : V × ℝ).2)) (by fun_prop) ?_
    (fun x ↦ by simp) (fun x ↦ by simp) ?_ ?_ ?_ ?_ n
  · rintro ⟨τ, ⟨x, h0, hxs, hx⟩⟩
    have := unitInterval.nonneg τ; have := unitInterval.le_one τ
    refine ⟨mul_nonneg (by linarith) h0, ?_, ?_⟩
    · nlinarith
    · rcases hx with hx | hx
      · exact Or.inl (by simp [hx])
      · exact Or.inr hx
  · rintro τ ⟨x, -⟩ (hx : x.2 = 0)
    simp [hx]
  · intro τ x hx
    obtain ⟨h0, hxs, hx⟩ : 0 ≤ (x : V × ℝ).2 ∧ (x : V × ℝ).2 < s ∧ (x : V × ℝ).1 ∉ L := hx
    have := unitInterval.nonneg τ; have := unitInterval.le_one τ
    exact ⟨mul_nonneg (by linarith) h0, by nlinarith, hx⟩
  · intro x hx
    obtain ⟨-, -, hx⟩ : 0 ≤ (x : V × ℝ).2 ∧ (x : V × ℝ).2 < s ∧ (x : V × ℝ).1 ∉ L := hx
    exact ⟨by simp, hx⟩
  · intro τ x hx
    obtain ⟨hx0, hx⟩ : (x : V × ℝ).2 = 0 ∧ (x : V × ℝ).1 ∉ L := hx
    exact ⟨by simp [hx0], hx⟩

/-- **The boundary pair near a bicollared piece of the boundary.** Let `b : V × ℝ → B` be an
open embedding into a subspace `B` of a Hausdorff space `X` that sends `(v, t)` into `F` exactly
when `0 ≤ t` and into `bF` exactly when `t = 0`, where `bF ⊆ F ⊆ B`. Let `K` be the image of
`L ×ˢ [-s, s]` for a compact `L ⊆ V` and `s > 0`. Then the inclusion of pairs
`(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` induces an isomorphism on relative singular homology in
every degree `n`.

This is not a direct case of excision, since the closure of `F ∖ (K ∪ bF)` meets `bF ∩ K`. In
the model, the pair `((F ∖ K) ∪ bF, F ∖ K)` is first excised to its part of height less than `s`,
which then deforms onto `(V × {0}, (V ∖ L) × {0})` by the straight-line homotopy to height `0`. -/
theorem isIso_singularHomologyMap_boundary_of_isOpenEmbedding [T2Space X] {F bF K : Set X}
    (hFB : F ⊆ B) (hbFF : bF ⊆ F) (hb : IsOpenEmbedding b) (hbF : ∀ p, (b p : X) ∈ F ↔ 0 ≤ p.2)
    (hbbF : ∀ p, (b p : X) ∈ bF ↔ p.2 = 0) (hs : 0 < s) (hL : IsCompact L)
    (hK : (fun p ↦ (b p : X)) '' (L ×ˢ Icc (-s) s) = K) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
      (s := bF \ K) (t := bF) (s' := F \ K) (t' := (F \ K) ∪ bF) sdiff_subset subset_union_left
      (ContinuousMap.inclusion subset_union_right) fun _ hx ↦ ⟨hbFF hx.1, hx.2⟩) R n) := by
  set K' : Set (V × ℝ) := L ×ˢ Icc (-s) s
  set f : V × ℝ → X := fun p ↦ (b p : X)
  have hfc : Continuous f := continuous_subtypeVal.comp hb.continuous
  have hfinj : Function.Injective f := Subtype.val_injective.comp hb.isEmbedding.injective
  have hmemK (p : V × ℝ) : f p ∈ K ↔ p ∈ K' := by rw [← hK, hfinj.mem_set_image]
  have hKc : IsClosed K := hK ▸ ((hL.prod isCompact_Icc).image hfc).isClosed
  have hKb : K ⊆ range f := hK ▸ image_subset_range _ _
  -- The model pairs: the boundary `(V × {0}, (V ∖ L) × {0})`, and the part of height less than
  -- `s` of the preimage of `((F ∖ K) ∪ bF, F ∖ K)`.
  set A : Set (V × ℝ) := {p | p.2 = 0}
  set A' : Set (V × ℝ) := {p | p.2 = 0 ∧ p.1 ∉ L}
  set M : Set (V × ℝ) := {p | 0 ≤ p.2 ∧ p.2 < s ∧ (p.2 = 0 ∨ p.1 ∉ L)}
  set M' : Set (V × ℝ) := {p | 0 ≤ p.2 ∧ p.2 < s ∧ p.1 ∉ L}
  have hAA' : A' ⊆ A := fun p hp ↦ hp.1
  have hMM' : M' ⊆ M := fun p hp ↦ ⟨hp.1, hp.2.1, Or.inr hp.2.2⟩
  have hAM : A ⊆ M := fun p (hp : p.2 = 0) ↦ ⟨hp.ge, hp ▸ hs, Or.inl hp⟩
  have hAM' : A' ⊆ M' := fun p hp ↦ ⟨hp.1.ge, hp.1 ▸ hs, hp.2⟩
  -- A point of height in `[0, s)` lies outside `K'` exactly when it lies outside `L × ℝ`.
  have hK'mem {p : V × ℝ} (h0 : 0 ≤ p.2) (hps : p.2 < s) : p ∉ K' ↔ p.1 ∉ L := by
    have : p.2 ∈ Icc (-s) s := ⟨by linarith, hps.le⟩
    simp [K', mem_prod, this]
  -- The comparison maps.
  let gA : C(A, bF) := ⟨fun p ↦ ⟨f p, (hbbF p).2 p.property⟩, by fun_prop⟩
  have hgA : ∀ p : A, (p : V × ℝ) ∈ A' → (gA p : X) ∈ bF \ K := fun p hp ↦
    ⟨(hbbF p).2 hp.1, fun h ↦ hp.2 ((hmemK p).1 h).1⟩
  let gM : C(M, ↥((F \ K) ∪ bF)) := ⟨fun p ↦ ⟨f p, by
    obtain ⟨h0, hps, h | h⟩ := p.property
    · exact Or.inr ((hbbF p).2 h)
    · exact Or.inl ⟨(hbF p).2 h0, fun hK ↦ (hK'mem h0 hps).2 h ((hmemK p).1 hK)⟩⟩, by fun_prop⟩
  have hgM : ∀ p : M, (p : V × ℝ) ∈ M' → (gM p : X) ∈ F \ K := fun p hp ↦
    ⟨(hbF p).2 hp.1, fun hK ↦ (hK'mem hp.1 hp.2.1).2 hp.2.2 ((hmemK p).1 hK)⟩
  -- The boundary of the model is excised from `(bF, bF ∖ K)`.
  have hA : IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
      (Y := TopCat.of X) hAA' sdiff_subset gA hgA) R n) :=
    isIso_singularHomologyMap_ofInclusionMap_of_isOpenEmbedding R hAA' sdiff_subset
      (hbFF.trans hFB) gA (fun _ ↦ rfl) hgA hb hKb hKc (fun p hp ↦ (hbbF p).1 hp)
      (fun p hp h ↦ ⟨hp, fun hL ↦ h.2 ((hmemK p).2 ⟨hL, by simp [show p.2 = 0 from hp, hs.le]⟩)⟩)
      subset_rfl n
  -- The boundary of the model is a deformation retract of the part of height less than `s`.
  have hAMi := isIso_singularHomologyMap_heightLT_of_zero R rfl rfl rfl rfl hAA' hMM' hAM hAM' n
  -- The part of height less than `s` of the model is excised from `((F ∖ K) ∪ bF, F ∖ K)`.
  have hM : IsIso (TopPair.singularHomologyMap (ofInclusionMap (X := TopCat.of (V × ℝ))
      (Y := TopCat.of X) hMM' subset_union_left gM hgM) R n) := by
    have hPB : (F \ K) ∪ bF ⊆ B := union_subset (sdiff_subset.trans hFB) (hbFF.trans hFB)
    -- the points of `K` on `bF` form the compact set `f (L × {0})`
    have hK0c : IsClosed (f '' (L ×ˢ {0})) := ((hL.prod isCompact_singleton).image hfc).isClosed
    refine isIso_singularHomologyMap_ofInclusionMap_of_isEmbedding (X := TopCat.of (V × ℝ))
      (Y := TopCat.of X) (O := Set.inclusion hPB ⁻¹' (b '' {p | p.2 < s}))
      (W := Subtype.val ⁻¹' (f '' (L ×ˢ {0}))ᶜ) R hMM' subset_union_left gM hgM ?_ ?_
      ((hb.isOpenMap _ (isOpen_lt continuous_snd continuous_const)).preimage
        (continuous_inclusion hPB)) ?_ (hK0c.isOpen_compl.preimage continuous_subtypeVal) ?_ ?_ n
    · refine (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_
      have : Subtype.val ∘ gM = f ∘ Subtype.val := rfl
      rw [this]
      exact (IsEmbedding.subtypeVal.comp hb.isEmbedding).comp IsEmbedding.subtypeVal
    · intro x hx
      obtain ⟨h0, hps, -⟩ := x.property
      exact ⟨h0, hps, (hK'mem h0 hps).1 fun h ↦ hx.2 ((hmemK x).2 h)⟩
    · rintro ⟨x, hx⟩ ⟨p, hps, hp⟩
      have hpx : f p = x := congrArg Subtype.val hp
      subst hpx
      have h0 : 0 ≤ p.2 := (hbF p).1 ((union_subset sdiff_subset hbFF) hx)
      refine ⟨⟨p, h0, hps, ?_⟩, rfl⟩
      by_cases hp0 : p.2 = 0
      · exact Or.inl hp0
      · refine Or.inr fun hL ↦ ?_
        rcases hx with ⟨-, hxK⟩ | hxbF
        · exact hxK ((hmemK p).2 ⟨hL, by linarith, hps.le⟩)
        · exact hp0 ((hbbF p).1 hxbF)
    · rintro ⟨x, hx | hx⟩ hxW
      · exact hx
      · refine ⟨hbFF hx, fun hxK ↦ hxW ?_⟩
        obtain ⟨p, hp, rfl⟩ := hK ▸ hxK
        exact ⟨p, ⟨hp.1, (hbbF p).1 hx⟩, rfl⟩
    · refine eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
      by_cases hxW : x ∈ f '' (L ×ˢ {0})
      · obtain ⟨p, hp, rfl⟩ := hxW
        exact Or.inl ⟨p, by simp [show p.2 = 0 from hp.2, hs], rfl⟩
      · exact Or.inr hxW
  -- Both routes from the model boundary to `((F ∖ K) ∪ bF, F ∖ K)` agree.
  refine IsIso.of_isIso_fac_left (f := TopPair.singularHomologyMap (ofInclusionMap
      (X := TopCat.of (V × ℝ)) (Y := TopCat.of X) hAA' sdiff_subset gA hgA) R n)
    (hh := IsIso.comp_isIso' hAMi hM) ?_
  simp only [← singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap · R n)
    (ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ fun _ ↦ rfl)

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
an abelian category. For the same `K`, the inclusions of pairs
`(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` and `(bF', bF' ∖ K) ⟶ ((F' ∖ K) ∪ bF', F' ∖ K)` also
induce isomorphisms in every degree. -/
theorem exists_isIso_biprodDesc_singularHomologyMap [T2Space X]
    (hB : IsManifoldBoundaryPair B ∅ d) (hF : IsManifoldBoundaryPair F bF d)
    (hF' : IsManifoldBoundaryPair F' bF' d) (hFB : F ⊆ B) (hF'B : F' ⊆ B) (hCF : Cr ⊆ bF)
    (hCF' : Cr ⊆ bF') (hy : y ∈ Cr) {W : Set X} (hW : W ∈ 𝓝 y) (hWB : W ∩ B ⊆ F ∪ F')
    (hWC : W ∩ F ∩ F' ⊆ Cr) {N : Set X} (hN : N ∈ 𝓝 y) :
    ∃ (K : Set X) (hK : bF ∩ K = Cr ∩ K) (hK' : bF' ∩ K = Cr ∩ K), IsCompact K ∧ K ⊆ B ∧
      K ∈ 𝓝[B] y ∧ K ⊆ N ∧ (∀ n : ℕ, IsIso (biprod.desc
        (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
          (Y := TopCat.of X) (s := (F \ K) ∪ bF) (t := F) (s' := (B \ K) ∪ (Cr ∩ K)) (t' := B)
          (union_subset sdiff_subset hF.subset)
          (union_subset sdiff_subset (inter_subset_left.trans (hCF.trans (hF.subset.trans hFB))))
          (ContinuousMap.inclusion hFB) fun _ hx ↦ sdiff_union_subset_sdiff_union_inter hFB
            (hF.subset.trans hFB) (hK.subset.trans inter_subset_left) hx) R n)
        (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
          (Y := TopCat.of X) (s := (F' \ K) ∪ bF') (t := F') (s' := (B \ K) ∪ (Cr ∩ K)) (t' := B)
          (union_subset sdiff_subset hF'.subset)
          (union_subset sdiff_subset (inter_subset_left.trans (hCF.trans (hF.subset.trans hFB))))
          (ContinuousMap.inclusion hF'B) fun _ hx ↦ sdiff_union_subset_sdiff_union_inter hF'B
            (hF'.subset.trans hF'B) (hK'.subset.trans inter_subset_left) hx) R n))) ∧
      (∀ n : ℕ, IsIso (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
        (Y := TopCat.of X) (s := bF \ K) (t := bF) (s' := F \ K) (t' := (F \ K) ∪ bF)
        sdiff_subset subset_union_left (ContinuousMap.inclusion subset_union_right)
        fun _ hx ↦ ⟨hF.subset hx.1, hx.2⟩) R n)) ∧
      ∀ n : ℕ, IsIso (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
        (Y := TopCat.of X) (s := bF' \ K) (t := bF') (s' := F' \ K) (t' := (F' \ K) ∪ bF')
        sdiff_subset subset_union_left (ContinuousMap.inclusion subset_union_right)
        fun _ hx ↦ ⟨hF'.subset hx.1, hx.2⟩) R n) := by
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
  refine ⟨K, hK, hK', hKc, image_subset_iff.2 fun p _ ↦ (b p).property, ?_, ?_, fun n ↦ ?_,
    fun n ↦ ?_, fun n ↦ ?_⟩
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
  · exact TopPair.isIso_biprodDesc_singularHomologyMap_halfSpaces_of_isOpenEmbedding R hFB hF'B
      hF.subset hF'.subset hCF hCF' hb.isOpenEmbedding (fun p ↦ (hbp p).2.1)
      (fun p ↦ (hbp p).2.2.1) (fun p ↦ (hbp p).2.2.2.1) one_pos hKdef.symm hKc.isClosed
      (hK.subset.trans inter_subset_left) (hK'.subset.trans inter_subset_left) n
  · exact TopPair.isIso_singularHomologyMap_boundary_of_isOpenEmbedding R hFB hF.subset
      hb.isOpenEmbedding (fun p ↦ (hbp p).2.1) (fun p ↦ (hbF p).trans (hbp p).2.2.2.1) one_pos hLc
      hKdef.symm n
  · -- For `F'`, reverse the direction of the bicollar; this leaves `K` unchanged.
    have hneg : (fun p : D × ℝ ↦ (p.1, -p.2)) '' (L ×ˢ Icc (-1) 1) = L ×ˢ Icc (-1) 1 := by
      rw [show (fun p : D × ℝ ↦ (p.1, -p.2)) = Prod.map id Neg.neg from rfl,
        Set.prodMap_image_prod]
      simp
    have hK'' : (fun p ↦ (b (p.1, -p.2) : X)) '' (L ×ˢ Icc (-1) 1) = K := by
      conv_rhs => rw [hKdef, ← hneg, Set.image_image]
    exact TopPair.isIso_singularHomologyMap_boundary_of_isOpenEmbedding R hF'B hF'.subset
      (b := fun p ↦ b (p.1, -p.2))
      (hb.isOpenEmbedding.comp ((Homeomorph.refl D).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding)
      (fun p ↦ ((hbp _).2.2.1).trans neg_nonpos)
      (fun p ↦ (hbF' _).trans ((hbp _).2.2.2.1.trans neg_eq_zero)) one_pos hLc hK'' n

end TauCeti.IsManifoldBoundaryPair

end
