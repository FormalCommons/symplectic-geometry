/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.Topology.Category.TopCat.OnePoint
public import TauCeti.Topology.Sets.Compacts

/-!
# The trace on `M` of a compact subset of `OnePoint X`

For a subset `X` of a space `M`, a compact subset `K` of the one-point compactification
`OnePoint X` meets `M` in the subset `K ∩ X`, the image in `M` of the points of `X` that lie in
`K`. This file defines the monotone map `SymplecticGeometry.onePointSupport X` that sends `K` to
`K ∩ X`, from the compact subsets of `OnePoint X` to the subsets of `M`, and proves the facts about
it that make the local chains along it a homotopy K-sheaf and a pure K-presheaf on `OnePoint X`.
It sends `⊥` to `∅`, commutes with `⊔`, and sends a singleton to a set with at most one point
(`SymplecticGeometry.subsingleton_onePointSupport_singleton`). For `X` Hausdorff and weakly
locally compact, it commutes with `⊓`, and if moreover `X` is closed, its values are closed
(`SymplecticGeometry.isClosed_onePointSupport`) and a compact subset of `M` disjoint from its value
at `K` is disjoint from its value at some compact neighbourhood of `K`
(`SymplecticGeometry.exists_mem_compactNhds_disjoint_onePointSupport`). These two facts follow
`TauCeti.ImplicitAtlas.Core.isClosed_deformationSupport` and
`TauCeti.ImplicitAtlas.Core.exists_mem_compactNhds_disjoint_deformationSupport`.

Pulled back to the compact subsets of `X`, the map is the coercion of compact subsets of `X` to
subsets of `M`
(`SymplecticGeometry.coeOrderHom_comp_map_subtypeVal_eq_onePointSupport_comp_map_coe`).

It is the support map of the local chains along `X` on `OnePoint X`, in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/LocalChain/OnePoint.lean`, and of the
relative cone K-presheaf, in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/RelativeCone/Basic.lean`, which
appear in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)].

## Main definitions

* `SymplecticGeometry.onePointSupport X`: the monotone map `K ↦ K ∩ X` from the compact subsets
  of `OnePoint X` to the subsets of `M`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

open Set TopologicalSpace

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] (X : Set M)

/-- The subset `K ∩ X` of `M` of a compact subset `K` of the one-point compactification
`OnePoint X` of a subset `X` of `M`: the image in `M` of the points of `X` that lie in `K`. -/
def onePointSupport : Compacts (OnePoint X) →o Set M :=
  ⟨fun K ↦ (↑) '' (((↑) : X → OnePoint X) ⁻¹' K), fun _ _ h ↦ image_mono (preimage_mono h)⟩

variable {X} in
lemma onePointSupport_apply (K : Compacts (OnePoint X)) :
    onePointSupport X K = (↑) '' (((↑) : X → OnePoint X) ⁻¹' K) :=
  (rfl)

variable {X} in
@[simp]
lemma mem_onePointSupport {K : Compacts (OnePoint X)} {x : M} :
    x ∈ onePointSupport X K ↔ ∃ hx : x ∈ X, ((⟨x, hx⟩ : X) : OnePoint X) ∈ K := by
  rw [onePointSupport_apply]
  simp

variable {X}

@[simp]
lemma onePointSupport_bot : onePointSupport X ⊥ = ∅ := by
  rw [onePointSupport_apply, Compacts.coe_bot, preimage_empty, image_empty]

/-- The subset `K ∩ X` of `M` for `K` the whole one-point compactification is `X`. -/
@[simp]
lemma onePointSupport_top : onePointSupport X ⊤ = X := by
  ext x
  simp [← SetLike.mem_coe]

@[simp]
lemma onePointSupport_sup (K L : Compacts (OnePoint X)) :
    onePointSupport X (K ⊔ L) = onePointSupport X K ∪ onePointSupport X L := by
  rw [onePointSupport_apply, onePointSupport_apply, onePointSupport_apply,
    Compacts.coe_sup, preimage_union, image_union]

/-- At a point of `X`, the support `K ∩ X` of the singleton `{x}` of `OnePoint X` is `{x}`. -/
@[simp]
lemma onePointSupport_singleton_coe (x : X) :
    onePointSupport X {(x : OnePoint X)} = {(x : M)} := by
  ext y
  simp only [mem_onePointSupport, Compacts.mem_singleton, OnePoint.coe_eq_coe,
    Subtype.ext_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ x.property, h⟩⟩

/-- At the point at infinity, the support `K ∩ X` of the singleton `{∞}` is empty. -/
@[simp]
lemma onePointSupport_singleton_infty : onePointSupport X {OnePoint.infty} = ∅ := by
  ext y
  simp

/-- The support `K ∩ X` of a singleton of `OnePoint X` has at most one point. -/
lemma subsingleton_onePointSupport_singleton (x : OnePoint X) :
    (onePointSupport X {x}).Subsingleton := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe x => simp

/-- For a compact subset `K` of `X ⊆ M`, the support `K' ∩ X` of its image `K'` in `OnePoint X`
is `K`, seen in `M`. -/
@[simp]
lemma onePointSupport_map_coe (K : Compacts X) :
    onePointSupport X (K.map ((↑) : X → OnePoint X) OnePoint.continuous_coe) =
      (↑) '' (K : Set X) := by
  rw [onePointSupport_apply, Compacts.coe_map,
    preimage_image_eq _ OnePoint.coe_injective]

variable (X) in
/-- Pulled back to the compact subsets of `X ⊆ M`, the map `K ↦ K ∩ X` on `OnePoint X` is the
coercion of compact subsets to subsets of `M`: both composites send `K` to `K` seen in `M`, the
first through the inclusion `X → M`, the second through `X → OnePoint X` and
`onePointSupport X`. -/
theorem coeOrderHom_comp_map_subtypeVal_eq_onePointSupport_comp_map_coe :
    (Compacts.coeOrderHom (TopCat.of M)).comp
        ⟨Compacts.map (TopCat.ofHom (ContinuousMap.subtypeVal X))
          (TopCat.ofHom (ContinuousMap.subtypeVal X)).hom.continuous, Compacts.map_mono _ _⟩ =
      (onePointSupport X).comp
        ⟨Compacts.map (OnePoint.coeHom X) (OnePoint.coeHom X).hom.continuous,
          Compacts.map_mono _ _⟩ := by
  ext K : 2
  simp

variable [WeaklyLocallyCompactSpace X] [T2Space X]

@[simp]
lemma onePointSupport_inf (K L : Compacts (OnePoint X)) :
    onePointSupport X (K ⊓ L) = onePointSupport X K ∩ onePointSupport X L := by
  rw [onePointSupport_apply, onePointSupport_apply, onePointSupport_apply,
    Compacts.coe_inf, preimage_inter, image_inter Subtype.val_injective]

/-- The values of `onePointSupport` are closed when `X` is. -/
lemma isClosed_onePointSupport (hX : IsClosed X) (K : Compacts (OnePoint X)) :
    IsClosed (onePointSupport X K) :=
  hX.isClosedMap_subtypeVal _ (K.isCompact.isClosed.preimage OnePoint.continuous_coe)

/-- A compact subset of `M` disjoint from `K ∩ X` is disjoint from `L ∩ X` for some compact
neighbourhood `L` of `K` in `OnePoint X`, when `X` is closed. -/
lemma exists_mem_compactNhds_disjoint_onePointSupport (hX : IsClosed X)
    (K : Compacts (OnePoint X)) {T : Set M} (hT : IsCompact T)
    (hTK : Disjoint T (onePointSupport X K)) :
    ∃ L ∈ K.compactNhds, Disjoint T (onePointSupport X L) := by
  have hT' : IsCompact (((↑) : X → OnePoint X) '' ((↑) ⁻¹' T)) :=
    (hX.isClosedEmbedding_subtypeVal.isCompact_preimage hT).image OnePoint.continuous_coe
  rw [onePointSupport_apply] at hTK
  obtain ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT'.isClosed
    (disjoint_image_right.2 (disjoint_image_left.1 hTK.symm))
  refine ⟨L, hL, ?_⟩
  rw [onePointSupport_apply]
  exact (disjoint_image_left.2 (disjoint_image_right.1 hLT)).symm

end SymplecticGeometry

end
