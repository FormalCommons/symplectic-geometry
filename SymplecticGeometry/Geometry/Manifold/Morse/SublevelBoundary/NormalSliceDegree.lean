/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalSliceExcision
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalDegree
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.PushedAttachingMap

/-!
# The normal-slice map on a sphere in `M_{c+ε}` is a local degree

Let `f` be a Morse function with orientation data `𝔬`, `D : 𝔬.BandCellChoice a b c` choices for
the cells of the band `f⁻¹[a, b]`, of width `ε`, and `q` a critical point of index `m` on the
level `c`, with its stable disc `S_q`, its neighbourhood `V_q` in `M_{c+ε}`, the negative
coordinates `ν_q = 𝔬.negativeCoord q` and the normal-slice map
`ρ_q : Hₘ(M_b, M_a) ⟶ Hₘ(ℝᵐ, ℝᵐ ∖ {0})` of
`SymplecticGeometry/Geometry/Manifold/Morse/SublevelBoundary/StableDisc.lean`.

Let `S` be the unit sphere of `EuclideanSpace ℝ (Fin (m + 1))` and `g : ∂Dᵐ⁺¹ ⟶ M_{c+ε}` a map
from the boundary sphere `∂Dᵐ⁺¹ = ULift S`. On the open set `W ⊆ S` of points that `g` sends to
`V_q` (`TauCeti.MorseOrientation.BandCellChoice.preimageStableDiscNeighborhoodOpens`), the map
`ν_q ∘ g : W → ℝᵐ` is continuous
(`TauCeti.MorseOrientation.BandCellChoice.preimageNormalMap`), and its zeros are the points that
`g` sends to `S_q`, a compact set. We show that `ρ_q` of the image in `Hₘ(M_b, M_a; ℤ)` of the
boundary of the disc generator `TauCeti.diskFundamentalClass (m + 1)` under `g` is the local
degree at `0` of `ν_q ∘ g` on `W`, for the orientation `TauCeti.diskBoundarySphereOrientation m`
of `S` restricted to `W` and the standard orientation of `ℝᵐ`, times the local orientation of
`ℝᵐ` at `0`, carried to universe `u` as in
`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_diskBoundary_eq_localDegree_smul`).

For the attaching sphere of a critical point `p` of index `m + 1` pushed down by the flow of an
adapted pseudo-gradient to a level `d ≤ c + ε`
(`TauCeti.IsAdaptedPseudoGradient.pushedMorseAttachingMap`), that local degree is the normal degree
`TauCeti.IsAdaptedPseudoGradient.normalDegree` of
`SymplecticGeometry/Geometry/Manifold/Morse/SublevelBoundary/NormalDegree.lean`
(`MorseOrientation.BandCellChoice.normalSliceMap_pushedMorseAttachingMap_eq_normalDegree_smul`).
Both hold for every `m`, `m = 0` included.

The proof puts together two results: the normal-slice map on a class pushed into `M_{c+ε}`, read
through excision to `g⁻¹(V_q)`
(`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_singularHomologyπ_diskBoundary`), and
the sphere class in local homology as a local degree, in universe `u`
(`TauCeti.localHomologyMap_singularHomologyδ_diskFundamentalClass_eq_localDegree_smul`). What
links them is that the excision of the first, onto the open subspace `g⁻¹(V_q)` of `∂Dᵐ⁺¹`, and
the excision of the second, along the open embedding `ULift W → ULift S`, differ by the
homeomorphism `ULift W ≃ g⁻¹(V_q)`, under which the two maps to `(ℝᵐ, ℝᵐ ∖ {0})` agree
(`BandCellChoice.preimageStableDiscExcisionIso_inv_comp_singularHomologyMap_eq`).

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Cambridge University Press, 2002,
  §2.1 (excision), §2.2 (local degree).
-/

public section

noncomputable section

open CategoryTheory Limits TopPair Set Metric TopologicalSpace Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.MorseOrientation.BandCellChoice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℝ E] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {𝔬 : MorseOrientation f X} {a b c : ℝ}
  (D : 𝔬.BandCellChoice a b c) {m : ℕ}
  (q : {p : {p : criticalPoints 𝓘(ℝ, E) f // f p = c} //
    manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = m})
  (g : TopCat.diskBoundary.{u} (m + 1) ⟶ TopCat.of {y | f y ≤ c + D.ε})

/-- The open set of points `w` of the unit sphere `S` of `ℝᵐ⁺¹` that a map
`g : ∂Dᵐ⁺¹ ⟶ M_{c+ε}` sends to the neighbourhood `V_q` of the stable disc, where `∂Dᵐ⁺¹` is
`ULift S`. -/
def preimageStableDiscNeighborhoodOpens : Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  ⟨(g.hom ∘ ULift.up) ⁻¹' (((↑) : {y | f y ≤ c + D.ε} → M) ⁻¹' D.stableDiscNeighborhood q),
    (D.isOpen_stableDiscNeighborhood q).preimage (g.hom.continuous.comp continuous_uliftUp)⟩

@[simp]
theorem mem_preimageStableDiscNeighborhoodOpens_iff
    {w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1} :
    w ∈ D.preimageStableDiscNeighborhoodOpens q g ↔
      (g (ULift.up w) : M) ∈ D.stableDiscNeighborhood q :=
  Iff.rfl

/-- The map `ν_q ∘ g` on the open set of points that `g : ∂Dᵐ⁺¹ ⟶ M_{c+ε}` sends to the
neighbourhood `V_q` of the stable disc, where `ν_q` is continuous. -/
def preimageNormalMap :
    C(D.preimageStableDiscNeighborhoodOpens q g, EuclideanSpace ℝ (Fin m)) :=
  ⟨fun w ↦ 𝔬.negativeCoord q (g (ULift.up w.val)),
    (D.continuousOn_negativeCoord q).comp_continuous
      (continuous_subtypeVal.comp (g.hom.continuous.comp (continuous_uliftUp.comp
        continuous_subtypeVal)))
      fun w ↦ ((D.mem_stableDiscNeighborhood_iff q).1 w.property).1⟩

@[simp]
theorem preimageNormalMap_apply (w : D.preimageStableDiscNeighborhoodOpens q g) :
    D.preimageNormalMap q g w = 𝔬.negativeCoord q (g (ULift.up w.val)) :=
  (rfl)

/-- The zeros of `ν_q ∘ g` on `g⁻¹(V_q)` are the points that `g` sends to the stable disc. -/
theorem image_preimageNormalMap_preimage_zero :
    Subtype.val '' (D.preimageNormalMap q g ⁻¹' {0}) =
      (g.hom ∘ ULift.up) ⁻¹' (((↑) : {y | f y ≤ c + D.ε} → M) ⁻¹' D.stableDisc q) := by
  ext w
  rw [← D.stableDiscNeighborhood_inter_preimage_zero q]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.property, hw⟩
  · rintro ⟨hw, h0⟩
    exact ⟨⟨w, hw⟩, h0, rfl⟩

/-- In `∂Dᵐ⁺¹ = ULift S`, the zeros of `ν_q ∘ g` on `ULift W` are the points of `ULift W` that `g`
sends to the stable disc, for `W` the open set of points that `g` sends to `V_q`. -/
theorem preimage_uliftMap_preimage_stableDisc :
    ULift.map Subtype.val ⁻¹' (ULift.down ⁻¹' ((g.hom ∘ ULift.up) ⁻¹'
      (((↑) : {y | f y ≤ c + D.ε} → M) ⁻¹' D.stableDisc q))) =
      ULift.down ⁻¹' (D.preimageNormalMap q g ⁻¹' {0}) := by
  ext x
  exact (Set.ext_iff.1 (D.image_preimageNormalMap_preimage_zero q g) x.down.val).symm.trans
    Subtype.val_injective.mem_set_image

/-- The map of pairs `(ULift W, ULift W ∖ K) ⟶ (g⁻¹(V_q), g⁻¹(V_q) ∖ g⁻¹(S_q))` that identifies
the subspace `ULift W` of `∂Dᵐ⁺¹ = ULift S` with `g⁻¹(V_q)`, for `W` the open set of points of
`S` that `g` sends to `V_q` and `K` the zeros of `ν_q ∘ g` on `W`. -/
private def preimageStableDiscNeighborhoodOpensPairMap :
    ofSubset ((ULift.down ⁻¹' (D.preimageNormalMap q g ⁻¹' {0}))ᶜ :
        Set (TopCat.of (ULift.{u} (D.preimageStableDiscNeighborhoodOpens q g)))) ⟶
      D.preimageStableDiscPair q g :=
  ofSubsetMap (TopCat.ofHom ⟨fun x ↦ ⟨ULift.up x.down.val, x.down.property⟩, by fun_prop⟩)
    fun x hx h0 ↦ hx ((D.stableDiscNeighborhood_inter_preimage_zero q).symm.subset h0).2

private theorem preimageStableDiscNeighborhoodOpensPairMap_fst_apply
    (x : ULift.{u} (D.preimageStableDiscNeighborhoodOpens q g)) :
    (Hom.fst (D.preimageStableDiscNeighborhoodOpensPairMap q g) x).val = ULift.up x.down.val := by
  rw [preimageStableDiscNeighborhoodOpensPairMap]
  exact congrArg Subtype.val (ofSubsetMap_fst_apply (TopCat.ofHom _) _ x)

variable [T2Space M]

/-- The zeros of `ν_q ∘ g` on `g⁻¹(V_q)` form a compact set. -/
theorem isCompact_preimageNormalMap_preimage_zero :
    IsCompact (D.preimageNormalMap q g ⁻¹' {0}) := by
  rw [Subtype.isCompact_iff, image_preimageNormalMap_preimage_zero]
  exact (((D.isClosed_stableDisc q).preimage continuous_subtypeVal).preimage
    (g.hom.continuous.comp continuous_uliftUp)).isCompact

variable {A : Type v} [Category.{w} A] [HasCoproducts.{u} A] [Abelian A] (R : A)

/-- **Matching the two excisions.** For `g : ∂Dᵐ⁺¹ ⟶ M_{c+ε}`, let `W ⊆ S` be the open set of
points that `g` sends to `V_q` and `K` the zeros of `ν_q ∘ g` on `W`. The inverse of the excision
onto `(g⁻¹(V_q), g⁻¹(V_q) ∖ g⁻¹(S_q))`, followed by the map of `ν_q ∘ g` into
`(ℝᵐ, ℝᵐ ∖ {0})`, is the inverse of the excision along the open embedding `ULift W → ULift S`,
followed by the map of local homology of `ν_q ∘ g` with its coordinates relabelled by
`Fin m ≃ ULift (Fin m)`. -/
theorem preimageStableDiscExcisionIso_inv_comp_singularHomologyMap_eq :
    (D.preimageStableDiscExcisionIso q R g m).inv ≫
        TopPair.singularHomologyMap (D.preimageStableDiscPairMap q g ≫ D.negativeCoordPairMap q)
          R m =
      (localHomologyIsoOfIsOpenEmbeddingOfPreimage R
          (D.preimageStableDiscNeighborhoodOpens q g).isOpenEmbedding'.uliftMap
          (D.preimage_uliftMap_preimage_stableDisc q g)
          ((((D.isClosed_stableDisc q).preimage continuous_subtypeVal).preimage
            (g.hom.continuous.comp continuous_uliftUp)).preimage continuous_uliftDown)
          (fun x hx ↦ ⟨ULift.up ⟨x.down, (D.mem_preimageStableDiscNeighborhoodOpens_iff q g).2
            (D.stableDisc_subset_stableDiscNeighborhood q hx)⟩, rfl⟩)
          m).inv ≫
        localHomologyMap R
          (⟨fun x ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m)) (D.preimageNormalMap q g x.down),
              by fun_prop⟩ :
            C(ULift.{u} (D.preimageStableDiscNeighborhoodOpens q g),
              EuclideanSpace ℝ (ULift.{u} (Fin m))))
          (S := ULift.down ⁻¹' (D.preimageNormalMap q g ⁻¹' {0})) (T := {0})
          (fun x hx ↦ by simpa using hx) m := by
  refine (Iso.eq_inv_comp _).2 ?_
  -- The two pairs of the excisions agree only up to unfolding `TopCat.diskBoundary`, so the
  -- composites are compared as terms rather than by rewriting.
  refine Eq.trans (eq_whisker ((localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom _ _ _ _ _ _).trans
    ((localHomologyMap_def _ _ _ _).trans (congrArg (TopPair.singularHomologyMap · R m)
      (hom_ext_of_fst (g := D.preimageStableDiscNeighborhoodOpensPairMap q g ≫
          excisionMap (X := TopCat.diskBoundary.{u} (m + 1))
            (g ⁻¹' ((↑) ⁻¹' D.stableDiscNeighborhood q)) (g ⁻¹' ((↑) ⁻¹' D.stableDisc q))ᶜ) _
        (by
          ext x
          refine (ofSubsetMap_fst_apply _ _ x).trans ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (Hom.fst_comp _ _) x).symm
          refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ x).symm
          refine Eq.trans ?_ (excisionMap_fst_apply _ _ _).symm
          exact (D.preimageStableDiscNeighborhoodOpensPairMap_fst_apply q g x).symm))))) _) ?_
  refine (eq_whisker (TopPair.singularHomologyMap_comp _ _ _ _) _).trans <|
    (Category.assoc _ _ _).trans <| (whisker_eq _ ((eq_whisker
      (D.preimageStableDiscExcisionIso_hom q R g m).symm _).trans
        (Iso.hom_inv_id_assoc _ _))).trans <|
    (TopPair.singularHomologyMap_comp _ _ _ _).symm.trans <|
    Eq.trans ?_ (localHomologyMap_def _ _ _ _).symm
  refine congrArg (TopPair.singularHomologyMap · R m) (hom_ext_of_fst _ ?_)
  ext x
  refine PiLp.ext fun j ↦ ?_
  -- The spaces of these pairs agree with those of the lemmas only up to unfolding
  -- `TopCat.diskBoundary` and `TopCat.of`, so they are rewritten up to that unfolding.
  erw [Hom.fst_comp, Hom.fst_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    negativeCoordPairMap_fst_apply_ofLp, ofSubsetMap_fst_apply, ofSubsetMap_fst_apply,
    preimageStableDiscPairMap_def, interPairMap_fst_apply]
  simp

variable [IsManifold 𝓘(ℝ, E) ∞ M] (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
  (hcompact : IsCompact (f ⁻¹' Icc a b))
  (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c)

/-- **The normal-slice map on a sphere in `M_{c+ε}` is a local degree.** Let `S` be the unit
sphere of `ℝᵐ⁺¹` and `g : ∂Dᵐ⁺¹ ⟶ M_{c+ε}` a map from `∂Dᵐ⁺¹ = ULift S`, and let `W ⊆ S` be the
open set of points that `g` sends to `V_q`. Then `ρ_q` sends the image in `Hₘ(M_b, M_a; ℤ)` of the
boundary of the disc generator `TauCeti.diskFundamentalClass (m + 1)` under `g` to the local
degree at `0` of `ν_q ∘ g : W → ℝᵐ`, for the orientation `TauCeti.diskBoundarySphereOrientation m`
restricted to `W` and the standard orientation of `ℝᵐ`, times the standard local orientation of
`ℝᵐ` at `0`, carried to universe `u` and to the coordinates `ULift (Fin m)` of the target of `ρ_q`
as in `TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass`. This holds
for every `m`, `m = 0` included. -/
theorem normalSliceMap_diskBoundary_eq_localDegree_smul :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit
        ((sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) m
          (SSet.homologyMap (TopCat.toSSet.map
              (g ≫ TopCat.ofHom (sublevelInclusion f (c + D.ε) b D.add_ε_le)))
            (ModuleCat.of ℤ (ULift.{u} ℤ)) m
            ((diskBoundaryPair.{u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{u} ℤ))
              (m + 1) m rfl (diskFundamentalClass.{u} (m + 1))))) =
      ((diskBoundarySphereOrientation m).comap
          (D.preimageStableDiscNeighborhoodOpens q g).isOpenEmbedding').localDegree
          (HomologicalOrientation.euclideanSpace m) finrank_euclideanSpace_fin
          (D.preimageNormalMap q g) 0 •
        TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))).toLinearIsometry.uliftComplZeroPairHom
          m (ULift.up.{u} (HomologicalOrientation.euclideanSpace m 0 :
            localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
              ({0} : Set (EuclideanSpace ℝ (Fin m))) m)) := by
  set W := D.preimageStableDiscNeighborhoodOpens q g
  set R := ModuleCat.of ℤ (ULift.{u} ℤ)
  -- The local-degree formula, with the zero set of `ν_q ∘ g` in `∂Dᵐ⁺¹` written as any set `T`
  -- equal to it: the excision in it depends on proofs about that set.
  have h : ∀ (T : Set (TopCat.diskBoundary.{u} (m + 1)))
      (_ : ULift.down ⁻¹' (Subtype.val '' (D.preimageNormalMap q g ⁻¹' {0})) = T)
      (h₁ : ULift.map Subtype.val ⁻¹' T = ULift.down ⁻¹' (D.preimageNormalMap q g ⁻¹' {0}))
      (h₂ : IsClosed T) (h₃ : T ⊆ range (ULift.map ((↑) : W → _))),
      localHomologyMap R
          (⟨fun x ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m)) (D.preimageNormalMap q g x.down),
              by fun_prop⟩ : C(ULift.{u} W, EuclideanSpace ℝ (ULift.{u} (Fin m))))
          (S := ULift.down ⁻¹' (D.preimageNormalMap q g ⁻¹' {0})) (T := {0})
          (fun x hx ↦ by simpa using hx) m
        ((localHomologyIsoOfIsOpenEmbeddingOfPreimage R W.isOpenEmbedding'.uliftMap h₁ h₂ h₃
            m).inv
          ((TopPair.ofSubset Tᶜ).singularHomologyπ R m
            (((diskBoundaryPair.{u} (m + 1)).singularHomologyδ R (m + 1) m)
              (diskFundamentalClass.{u} (m + 1))))) =
        ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localDegree
            (HomologicalOrientation.euclideanSpace m) finrank_euclideanSpace_fin
            (D.preimageNormalMap q g) 0 •
          TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))).toLinearIsometry.uliftComplZeroPairHom
            m (ULift.up.{u} (HomologicalOrientation.euclideanSpace m 0 :
              localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
                ({0} : Set (EuclideanSpace ℝ (Fin m))) m)) := by
    rintro T rfl _ _ _
    exact localHomologyMap_singularHomologyδ_diskFundamentalClass_eq_localDegree_smul _ _
      (D.isCompact_preimageNormalMap_preimage_zero q g)
  rw [normalSliceMap_singularHomologyπ_diskBoundary]
  refine Eq.trans ?_ (h _
    (congrArg (ULift.down ⁻¹' ·) (D.image_preimageNormalMap_preimage_zero q g))
    (D.preimage_uliftMap_preimage_stableDisc q g)
    ((((D.isClosed_stableDisc q).preimage continuous_subtypeVal).preimage
      (g.hom.continuous.comp continuous_uliftUp)).preimage continuous_uliftDown)
    (fun x hx ↦ ⟨ULift.up ⟨x.down, (D.mem_preimageStableDiscNeighborhoodOpens_iff q g).2
      (D.stableDisc_subset_stableDiscNeighborhood q hx)⟩, rfl⟩))
  exact ConcreteCategory.congr_hom
    (D.preimageStableDiscExcisionIso_inv_comp_singularHomologyMap_eq q g R) _

variable [CompactSpace M] (hX : IsAdaptedPseudoGradient f X) {p : criticalPoints 𝓘(ℝ, E) f}
  (hk : m + 1 ≤ Module.finrank ℝ E) (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) {δ : ℝ}
  (hδ : 0 < δ)
  (hdisc : closedBall 0 √δ ∩ {y | ∀ j : Fin (Module.finrank ℝ E), m + 1 ≤ j.val → y j = 0} ⊆
    (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.target)
  {d : ℝ} (hd : d ≤ f p - δ) (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - δ))
  (hdc : d ≤ c + D.ε)

/-- **The normal-slice map on the pushed-down attaching sphere is the normal degree.** Let `p` be
a critical point of index `m + 1`, with the Morse chart `𝔬.chart p`, in which `X` is linear, and
the attaching sphere `w ↦ ψ⁻¹(√δ • (w, 0))` of its cell on the level `f p - δ`. Push it down by
the flow of the adapted pseudo-gradient `X` to a level `d ≤ c + ε` such that no critical value
lies in `[d, f p - δ]` (`TauCeti.IsAdaptedPseudoGradient.pushedMorseAttachingMap`), and let `W` be
the open set of points `w` of the sphere whose push-down `σ_d w` lies in `V_q`. Then `ρ_q` sends
the image in `Hₘ(M_b, M_a; ℤ)` of the boundary of the disc generator
`TauCeti.diskFundamentalClass (m + 1)` under the pushed-down sphere to the normal degree
`TauCeti.IsAdaptedPseudoGradient.normalDegree` of `σ_d` at `q` on `W`, for the chart `𝔬.chart q`,
times the standard local orientation of `ℝᵐ` at `0` carried to universe `u` as in
`TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_diskBoundary_eq_localDegree_smul`.
This holds for every `m`, `m = 0` included. -/
theorem normalSliceMap_pushedMorseAttachingMap_eq_normalDegree_smul :
    D.normalSliceMap q (ModuleCat.of ℤ (ULift.{u} ℤ)) hfs hcompact hcrit
        ((sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{u} ℤ)) m
          (SSet.homologyMap (TopCat.toSSet.map
              ((hX.pushedMorseAttachingMap (𝔬.chart p) (𝔬.coord_mfderiv_chart p) hk hkp hδ hdisc hd
                  hgap ≫ TopCat.ofHom (sublevelInclusion f d (c + D.ε) hdc)) ≫
                TopCat.ofHom (sublevelInclusion f (c + D.ε) b D.add_ε_le)))
            (ModuleCat.of ℤ (ULift.{u} ℤ)) m
            ((diskBoundaryPair.{u} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{u} ℤ))
              (m + 1) m rfl (diskFundamentalClass.{u} (m + 1))))) =
      hX.normalDegree (𝔬.chart p) (𝔬.chart q.val) hk δ d
          (D.preimageStableDiscNeighborhoodOpens q
            (hX.pushedMorseAttachingMap (𝔬.chart p) (𝔬.coord_mfderiv_chart p) hk hkp hδ hdisc hd
              hgap ≫ TopCat.ofHom (sublevelInclusion f d (c + D.ε) hdc))) •
        TopPair.uliftSingularHomologyMap (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))).toLinearIsometry.uliftComplZeroPairHom
          m (ULift.up.{u} (HomologicalOrientation.euclideanSpace m 0 :
            localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
              ({0} : Set (EuclideanSpace ℝ (Fin m))) m)) := by
  set σ := hX.pushedMorseAttachingMap (𝔬.chart p) (𝔬.coord_mfderiv_chart p) hk hkp hδ hdisc hd
    hgap ≫ TopCat.ofHom (sublevelInclusion f d (c + D.ε) hdc)
  set W := D.preimageStableDiscNeighborhoodOpens q σ
  have hν (w : W) : D.preimageNormalMap q σ w =
      (W : Set _).domRestrict (hX.normalMap (𝔬.chart p) (𝔬.chart q.val) hk δ d) w := by
    simp only [σ, preimageNormalMap_apply, Set.domRestrict_apply,
      IsAdaptedPseudoGradient.normalMap_def, negativeCoord_def]
    exact congrArg _ ((coe_sublevelInclusion_apply f hdc _).trans
      (hX.coe_pushedMorseAttachingMap_apply _ _ hk hkp hδ hdisc hd hgap (ULift.up w.val)))
  have hcont : ContinuousOn (hX.normalMap (𝔬.chart p) (𝔬.chart q.val) hk δ d) W :=
    continuousOn_iff_continuous_domRestrict.2 ((D.preimageNormalMap q σ).continuous.congr hν)
  rw [normalSliceMap_diskBoundary_eq_localDegree_smul,
    IsAdaptedPseudoGradient.normalDegree_def _ _ _ _ _ _ hcont]
  congr 2
  exact ContinuousMap.ext hν

end TauCeti.MorseOrientation.BandCellChoice

end
