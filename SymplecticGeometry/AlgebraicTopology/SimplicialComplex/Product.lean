/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Hom.Lex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Product
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import SymplecticGeometry.Order.Prod.Lex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.MapEquiv
import SymplecticGeometry.Data.Finset.Image

/-!
# Ordered products on the lexicographic vertex order

Tau Ceti's ordered (staircase) product `AbstractSimplicialComplex.orderedProd K L` of complexes
on linearly ordered vertex types lives on `α × β`, which carries only the coordinatewise partial
order. This file relabels its vertices through `toLex`, as the image complex
`AbstractSimplicialComplex.mapEquiv`, so that the vertex type `α ×ₗ β` is
linearly ordered; on each face the lexicographic order agrees with the coordinatewise one
(`Prod.Lex.le_of_toLex_le`). It then gives the symmetry and the associator of these products as
simplicial maps.

## Main definitions

* `AbstractSimplicialComplex.orderedProdLex K L`: the ordered product on `α ×ₗ β`.
* `PreAbstractSimplicialComplex.orderedProdLex K L`: the same relabelling for pre-complexes,
  for subcomplexes that do not contain every vertex; for complexes it is the underlying
  pre-complex of `AbstractSimplicialComplex.orderedProdLex`
  (`AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex`).
* `AbstractSimplicialComplex.orderedProdLexComm`: the symmetry
  `toLex (a, b) ↦ toLex (b, a)`, a simplicial involution.
* `AbstractSimplicialComplex.orderedProdLexMap`: the product `toLex (a, b) ↦ toLex (f a, g b)` of
  monotone simplicial maps `f` and `g`, which takes identities to the identity and composites to
  composites (`orderedProdLexMap_id`, `orderedProdLexMap_comp`) and commutes with the symmetry
  (`orderedProdLexComm_comp_orderedProdLexMap`).
* `AbstractSimplicialComplex.orderedProdLexAssoc` and `orderedProdLexAssocSymm`: the associator,
  whose vertex map is Mathlib's order isomorphism `Prod.Lex.prodLexAssoc`, and its inverse, as
  mutually inverse simplicial maps. So the associator is an isomorphism of complexes that keeps
  the order of the vertices.

## Main results

* `AbstractSimplicialComplex.mem_orderedProdLex_iff`: the faces of `K.orderedProdLex L`.
* `PreAbstractSimplicialComplex.singleton_mem_orderedProdLex_iff`: the vertices of
  `K.orderedProdLex L` are the pairs of vertices of `K` and of `L`.
* `PreAbstractSimplicialComplex.image_swap_mem_orderedProd_iff`,
  `PreAbstractSimplicialComplex.map_orderedProd_swap`: swapping the coordinates exchanges the
  factors of the staircase product of pre-complexes.
* `PreAbstractSimplicialComplex.orderedProd_simplex_singleton`,
  `PreAbstractSimplicialComplex.orderedProdLex_simplex_singleton`: the staircase product with the
  simplex on one vertex `b` is the copy `a ↦ (a, b)` of the first factor.
* `AbstractSimplicialComplex.image_swap_mem_orderedProd`,
  `AbstractSimplicialComplex.image_assoc_mem_orderedProd`,
  `AbstractSimplicialComplex.image_assoc_symm_mem_orderedProd`: swapping and reassociating the
  coordinates carry faces to faces.
* `AbstractSimplicialComplex.monotoneOn_orderedProdLexComm`: the symmetry keeps the order of the
  vertices of each face (it is not monotone on all vertices).
* `PreAbstractSimplicialComplex.mem_orderedProd_of_image_prodMap_mem`,
  `PreAbstractSimplicialComplex.mem_orderedProdLex_of_image_prodMap_mem`: for strictly increasing
  maps of vertices `f` and `g` along which faces of the factors pull back, faces of the staircase
  product pull back along `Prod.map f g`; `image_prodMap_mem_orderedProd_iff` and
  `image_prodMap_mem_orderedProdLex_iff` are the two-sided versions.
* `PreAbstractSimplicialComplex.image_prodMap_mem_orderedProdLex`: for monotone maps of vertices
  `f` and `g`, a face of the staircase product on `α ×ₗ β` whose two projections push forward to
  faces is carried to a face along `(a, b) ↦ (f a, g b)`.

The proof of `PreAbstractSimplicialComplex.image_prodMap_mem_orderedProdLex` follows the face
condition of Tau Ceti's `PreAbstractSimplicialComplex.SimplicialMap.orderedProdMap`, with the
face condition assumed only for the projections of this face and the vertices relabelled
through `toLex`. `AbstractSimplicialComplex.orderedProdLexMap` is the version of that simplicial
map on the lexicographic vertex types, and gets its face condition from this lemma.

The proof of `PreAbstractSimplicialComplex.map_orderedProd_swap` follows that of Tau Ceti's
`PreAbstractSimplicialComplex.map_join_swap`, with the staircase product in place of the join.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

namespace PreAbstractSimplicialComplex

variable {α β : Type*} [LE α] [LE β] [DecidableEq α] [DecidableEq β]

/-- The ordered (staircase) product `K.orderedProd L` of two pre-complexes, with its vertices
relabelled through `toLex`. When `α` and `β` are linear orders, so is the vertex type `α ×ₗ β`. -/
def orderedProdLex (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    PreAbstractSimplicialComplex (α ×ₗ β) :=
  (K.orderedProd L).map toLex

variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

theorem orderedProdLex_def : K.orderedProdLex L = (K.orderedProd L).map toLex :=
  (rfl)

/-- A face of `K.orderedProdLex L` is a finite set whose image under `ofLex` is a face of the
ordered product. -/
theorem mem_orderedProdLex_iff {σ : Finset (α ×ₗ β)} :
    σ ∈ K.orderedProdLex L ↔ σ.image ofLex ∈ K.orderedProd L := by
  rw [orderedProdLex_def, mem_map_iff]
  refine ⟨fun ⟨τ, hτ, h⟩ => ?_, fun h => ⟨σ.image ofLex, h, ?_⟩⟩
  · subst h
    simpa using hτ
  · simp

/-- A finite set of pairs, relabelled through `toLex`, is a face of `K.orderedProdLex L` exactly
when it is a face of the ordered product. -/
theorem image_toLex_mem_orderedProdLex_iff {σ : Finset (α × β)} :
    σ.image toLex ∈ K.orderedProdLex L ↔ σ ∈ K.orderedProd L :=
  image_mem_map_iff toLex.injective

/-- A vertex `v` is a vertex of `K.orderedProdLex L` exactly when its two coordinates are
vertices of `K` and of `L`. -/
theorem singleton_mem_orderedProdLex_iff {v : α ×ₗ β} :
    ({v} : Finset (α ×ₗ β)) ∈ K.orderedProdLex L ↔
      ({(ofLex v).1} : Finset α) ∈ K ∧ ({(ofLex v).2} : Finset β) ∈ L := by
  simp [mem_orderedProdLex_iff, mem_orderedProd_iff]

/-- The staircase product on `α ×ₗ β` is monotone in both factors. -/
theorem orderedProdLex_mono {K' : PreAbstractSimplicialComplex α}
    {L' : PreAbstractSimplicialComplex β} (hK : K ≤ K') (hL : L ≤ L') :
    K.orderedProdLex L ≤ K'.orderedProdLex L' := fun _ hσ =>
  mem_orderedProdLex_iff.mpr (orderedProd_mono hK hL (mem_orderedProdLex_iff.mp hσ))

/-- For `K ≤ K'` and `L ≤ L'`, the lower part `K.orderedProdLex L' ⊔ K'.orderedProdLex L` of the
staircase product of the pairs lies in `K'.orderedProdLex L'`. -/
theorem orderedProdLex_sup_orderedProdLex_le {K' : PreAbstractSimplicialComplex α}
    {L' : PreAbstractSimplicialComplex β} (hK : K ≤ K') (hL : L ≤ L') :
    K.orderedProdLex L' ⊔ K'.orderedProdLex L ≤ K'.orderedProdLex L' :=
  sup_le (orderedProdLex_mono hK le_rfl) (orderedProdLex_mono le_rfl hL)

/-- For a face `σ` of some staircase product `K'.orderedProdLex L'`, membership of `σ` in
`K.orderedProdLex L` depends only on its two projections: the chain condition holds already. -/
theorem mem_orderedProdLex_iff_of_mem {K' : PreAbstractSimplicialComplex α}
    {L' : PreAbstractSimplicialComplex β} {σ : Finset (α ×ₗ β)} (hσ : σ ∈ K'.orderedProdLex L') :
    σ ∈ K.orderedProdLex L ↔
      (σ.image ofLex).image Prod.fst ∈ K ∧ (σ.image ofLex).image Prod.snd ∈ L := by
  rw [mem_orderedProdLex_iff, mem_orderedProd_iff] at hσ ⊢
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hσ.2.2⟩⟩

/-- Swapping the coordinates carries the faces of `K.orderedProd L` exactly to those of
`L.orderedProd K`. -/
theorem image_swap_mem_orderedProd_iff {σ : Finset (α × β)} :
    σ.image Prod.swap ∈ L.orderedProd K ↔ σ ∈ K.orderedProd L := by
  simp only [mem_orderedProd_iff, Finset.image_image, Function.comp_def,
    Finset.coe_image, ← OrderIso.coe_prodComm, IsChain.image_iso_iff]
  tauto

/-- Swapping the coordinates exchanges the factors of a staircase product. -/
@[simp]
theorem map_orderedProd_swap : (K.orderedProd L).map Prod.swap = L.orderedProd K := by
  refine SetLike.ext fun τ => ⟨?_, fun hτ => mem_map_iff.mpr ⟨τ.image Prod.swap, ?_, ?_⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact image_swap_mem_orderedProd_iff.mpr hσ
  · rwa [← image_swap_mem_orderedProd_iff, Prod.swap_leftInverse.finset_image_image]
  · exact Prod.swap_leftInverse.finset_image_image τ

section SimplexSingleton

variable [Std.Trichotomous ((· ≤ ·) : α → α → Prop)] [Std.Refl ((· ≤ ·) : β → β → Prop)]

/-- The staircase product of `K` with the simplex on one vertex `b` is the copy `a ↦ (a, b)` of
`K`. -/
theorem orderedProd_simplex_singleton (b : β) :
    K.orderedProd (simplex {b}) = K.map fun a => (a, b) := by
  refine SetLike.ext fun σ => ⟨fun hσ => ?_, fun hσ =>
    SimplicialMap.map_prodMkLeft_le_orderedProd K _ b
      (singleton_mem_simplex.mpr (Finset.mem_singleton_self b)) hσ⟩
  obtain ⟨hfst, hsnd, -⟩ := mem_orderedProd_iff.mp hσ
  have hb : ∀ p ∈ σ, p.2 = b := fun p hp =>
    Finset.mem_singleton.mp ((mem_simplex.mp hsnd).2 (Finset.mem_image_of_mem _ hp))
  refine mem_map_iff.mpr ⟨σ.image Prod.fst, hfst, ?_⟩
  rw [Finset.image_image]
  refine Finset.ext fun p => ⟨fun hp => ?_, fun hp => Finset.mem_image.mpr ⟨p, hp, ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    simpa [Function.comp_def, ← hb q hq] using hq
  · simp [← hb p hp]

/-- The staircase product on `α ×ₗ β` of `K` with the simplex on one vertex `b` is the copy
`a ↦ toLex (a, b)` of `K`. -/
theorem orderedProdLex_simplex_singleton (b : β) :
    K.orderedProdLex (simplex {b}) = K.map fun a => toLex (a, b) := by
  rw [orderedProdLex_def, orderedProd_simplex_singleton, map_map, Function.comp_def]

end SimplexSingleton

end PreAbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### Pulling faces back along coordinatewise maps of vertices -/

section PullBack

variable {α β γ δ : Type*} [Preorder α] [Preorder β] [DecidableEq α] [DecidableEq β]
  [LinearOrder γ] [LinearOrder δ] {K : PreAbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex β} {K' : PreAbstractSimplicialComplex γ}
  {L' : PreAbstractSimplicialComplex δ} {f : γ → α} {g : δ → β}

/-- Let `f` and `g` be strictly increasing maps of vertices such that a finite set whose image
under `f` (resp. `g`) is a face of `K` (resp. `L`) is a face of `K'` (resp. `L'`). Then a finite
set of pairs whose image under `Prod.map f g` is a face of `K.orderedProd L` is a face of
`K'.orderedProd L'`. -/
theorem mem_orderedProd_of_image_prodMap_mem (hf : StrictMono f) (hg : StrictMono g)
    (hK : ∀ σ : Finset γ, σ.image f ∈ K → σ ∈ K') (hL : ∀ σ : Finset δ, σ.image g ∈ L → σ ∈ L')
    {σ : Finset (γ × δ)} (hσ : σ.image (Prod.map f g) ∈ K.orderedProd L) :
    σ ∈ K'.orderedProd L' := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_orderedProd_iff.mp hσ
  refine mem_orderedProd_iff.mpr ⟨hK _ ?_, hL _ ?_, fun p hp q hq hpq => ?_⟩
  · simpa [Finset.image_image, Function.comp_def] using h₁
  · simpa [Finset.image_image, Function.comp_def] using h₂
  · -- `Prod.map f g` is injective and reflects the coordinatewise order.
    simpa [Prod.le_def, hf.le_iff_le, hg.le_iff_le] using
      h₃ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))
        ((hf.injective.prodMap hg.injective).ne hpq)

/-- Let `f` and `g` be strictly increasing maps of vertices such that a finite set is a face of
`K'` (resp. `L'`) exactly when its image under `f` (resp. `g`) is a face of `K` (resp. `L`). Then a
finite set of pairs is a face of `K'.orderedProd L'` exactly when its image under `Prod.map f g` is
a face of `K.orderedProd L`. -/
theorem image_prodMap_mem_orderedProd_iff (hf : StrictMono f) (hg : StrictMono g)
    (hK : ∀ σ : Finset γ, σ.image f ∈ K ↔ σ ∈ K') (hL : ∀ σ : Finset δ, σ.image g ∈ L ↔ σ ∈ L')
    {σ : Finset (γ × δ)} :
    σ.image (Prod.map f g) ∈ K.orderedProd L ↔ σ ∈ K'.orderedProd L' := by
  refine ⟨mem_orderedProd_of_image_prodMap_mem hf hg (fun σ => (hK σ).mp)
    (fun σ => (hL σ).mp), fun hσ => ?_⟩
  -- Pushing faces forward is the simplicial map `orderedProdMap` of the factors.
  simpa [Prod.map_def] using
    (SimplicialMap.orderedProdMap ⟨f, fun τ => (hK τ).mpr⟩ ⟨g, fun τ => (hL τ).mpr⟩
      hf.monotone hg.monotone).map_face hσ

/-- The version of `mem_orderedProd_of_image_prodMap_mem` on the lexicographic vertex types: a
finite set of vertices of `γ ×ₗ δ` whose image under `Prod.map f g`, read through `ofLex` and
`toLex`, is a face of `K.orderedProdLex L` is a face of `K'.orderedProdLex L'`. -/
theorem mem_orderedProdLex_of_image_prodMap_mem (hf : StrictMono f) (hg : StrictMono g)
    (hK : ∀ σ : Finset γ, σ.image f ∈ K → σ ∈ K') (hL : ∀ σ : Finset δ, σ.image g ∈ L → σ ∈ L')
    {σ : Finset (γ ×ₗ δ)}
    (hσ : σ.image (fun p => toLex (Prod.map f g (ofLex p))) ∈ K.orderedProdLex L) :
    σ ∈ K'.orderedProdLex L' := by
  rw [mem_orderedProdLex_iff, Finset.image_image] at hσ
  rw [mem_orderedProdLex_iff]
  refine mem_orderedProd_of_image_prodMap_mem hf hg hK hL ?_
  simpa [Finset.image_image, Function.comp_def] using hσ

/-- The version of `image_prodMap_mem_orderedProd_iff` on the lexicographic vertex types: a
finite set of vertices of `γ ×ₗ δ` is a face of `K'.orderedProdLex L'` exactly when its image under
`Prod.map f g`, read through `ofLex` and `toLex`, is a face of `K.orderedProdLex L`. -/
theorem image_prodMap_mem_orderedProdLex_iff (hf : StrictMono f) (hg : StrictMono g)
    (hK : ∀ σ : Finset γ, σ.image f ∈ K ↔ σ ∈ K') (hL : ∀ σ : Finset δ, σ.image g ∈ L ↔ σ ∈ L')
    {σ : Finset (γ ×ₗ δ)} :
    σ.image (fun p => toLex (Prod.map f g (ofLex p))) ∈ K.orderedProdLex L ↔
      σ ∈ K'.orderedProdLex L' := by
  rw [mem_orderedProdLex_iff, mem_orderedProdLex_iff,
    ← image_prodMap_mem_orderedProd_iff hf hg hK hL]
  simp [Finset.image_image, Function.comp_def]

end PullBack

/-! ### Pushing faces forward along monotone maps of vertices -/

section PushForward

variable {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ] [Preorder δ] [DecidableEq α]
  [DecidableEq β] [DecidableEq γ] [DecidableEq δ] {K : PreAbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex β} {K' : PreAbstractSimplicialComplex γ}
  {L' : PreAbstractSimplicialComplex δ} {f : α → γ} {g : β → δ}

/-- Let `f` and `g` be monotone maps of vertices, and `σ` a face of `K.orderedProdLex L` whose
projections, pushed forward along `f` and `g`, are faces of `K'` and `L'`. Then the image of `σ`
under `(a, b) ↦ (f a, g b)`, read through `ofLex` and `toLex`, is a face of
`K'.orderedProdLex L'`. -/
theorem image_prodMap_mem_orderedProdLex (hf : Monotone f) (hg : Monotone g)
    {σ : Finset (α ×ₗ β)} (hσ : σ ∈ K.orderedProdLex L)
    (h₁ : σ.image (fun p => f (ofLex p).1) ∈ K') (h₂ : σ.image (fun p => g (ofLex p).2) ∈ L') :
    σ.image (fun p => toLex (f (ofLex p).1, g (ofLex p).2)) ∈ K'.orderedProdLex L' := by
  rw [mem_orderedProdLex_iff, mem_orderedProd_iff] at hσ ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa [Finset.image_image, Function.comp_def] using h₁
  · simpa [Finset.image_image, Function.comp_def] using h₂
  · -- `Prod.map f g` is monotone, so it carries the chain `σ` to a chain.
    simpa [Finset.image_image, Function.comp_def, Set.image_image, Prod.map_def] using
      (hf.prodMap hg).isChain_image hσ.2.2

end PushForward

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex.SimplicialMap

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The ordered (staircase) product `K.orderedProd L`, with its vertices relabelled through
`toLex`, so that its vertex type `α ×ₗ β` is linearly ordered. On each face the lexicographic
order agrees with the coordinatewise one. -/
def orderedProdLex (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    AbstractSimplicialComplex (α ×ₗ β) :=
  (K.orderedProd L).mapEquiv toLex

/-- `K.orderedProdLex L` is the image of the ordered product under the equivalence `toLex`. -/
theorem orderedProdLex_def (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    K.orderedProdLex L = (K.orderedProd L).mapEquiv toLex :=
  (rfl)

variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- Forgetting the singletons, `K.orderedProdLex L` is the staircase product on `α ×ₗ β` of the
underlying pre-complexes. -/
@[simp]
theorem orderedProdLex_toPreAbstractSimplicialComplex :
    (K.orderedProdLex L).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.orderedProdLex L.toPreAbstractSimplicialComplex := by
  rw [orderedProdLex_def, toPreAbstractSimplicialComplex_mapEquiv,
    orderedProd_toPreAbstractSimplicialComplex, PreAbstractSimplicialComplex.orderedProdLex_def]

/-- A face of `K.orderedProdLex L` is a finite set whose image under `ofLex` is a face of the
ordered product. -/
theorem mem_orderedProdLex_iff {σ : Finset (α ×ₗ β)} :
    σ ∈ K.orderedProdLex L ↔ σ.image ofLex ∈ K.orderedProd L := by
  rw [← mem_toPreAbstractSimplicialComplex, orderedProdLex_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_orderedProdLex_iff, ← mem_toPreAbstractSimplicialComplex,
    orderedProd_toPreAbstractSimplicialComplex]

/-! ### The symmetry -/

/-- Swapping the coordinates carries the faces of `K.orderedProd L` to faces of
`L.orderedProd K`. -/
theorem image_swap_mem_orderedProd {σ : Finset (α × β)} (hσ : σ ∈ K.orderedProd L) :
    σ.image Prod.swap ∈ L.orderedProd K := by
  rw [← mem_toPreAbstractSimplicialComplex, orderedProd_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.image_swap_mem_orderedProd_iff,
    ← orderedProd_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex]
  exact hσ

variable (K L)

/-- The symmetry of ordered products, on the vertices: `toLex (a, b) ↦ toLex (b, a)`, a
simplicial map from `K.orderedProdLex L` to `L.orderedProdLex K`. -/
def orderedProdLexComm :
    PreAbstractSimplicialComplex.SimplicialMap (K.orderedProdLex L).toPreAbstractSimplicialComplex
      (L.orderedProdLex K).toPreAbstractSimplicialComplex where
  toFun := Prod.Lex.swapEquiv α β
  map_face' σ hσ := mem_orderedProdLex_iff.mpr (by
    simpa [Finset.image_image, Function.comp_def] using
      image_swap_mem_orderedProd (mem_orderedProdLex_iff.mp hσ))

@[simp]
theorem orderedProdLexComm_apply (p : α ×ₗ β) :
    orderedProdLexComm K L p = Prod.Lex.swapEquiv α β p :=
  (rfl)

@[simp]
theorem coe_orderedProdLexComm : ⇑(orderedProdLexComm K L) = Prod.Lex.swapEquiv α β :=
  (rfl)

variable {K L}

/-- The symmetry of ordered products is its own inverse. -/
@[simp]
theorem orderedProdLexComm_comp_orderedProdLexComm :
    (orderedProdLexComm L K).comp (orderedProdLexComm K L) =
      PreAbstractSimplicialComplex.SimplicialMap.id _ :=
  DFunLike.ext _ _ fun p => by simp

/-- The symmetry of ordered products keeps the order of the vertices of each face. -/
theorem monotoneOn_orderedProdLexComm {σ : Finset (α ×ₗ β)} (hσ : σ ∈ K.orderedProdLex L) :
    MonotoneOn (orderedProdLexComm K L) σ := by
  intro p hp q hq hpq
  have hch := (mem_orderedProd_iff.mp (mem_orderedProdLex_iff.mp hσ)).2.2
  rw [orderedProdLexComm_apply, orderedProdLexComm_apply, Prod.Lex.swapEquiv_apply,
    Prod.Lex.swapEquiv_apply]
  exact Prod.Lex.toLex_mono (Prod.swap_le_swap.mpr (Prod.Lex.le_of_toLex_le
    (hch.total (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))) hpq))

/-- The symmetry of ordered products is strictly increasing on each face. -/
theorem strictMonoOn_orderedProdLexComm {σ : Finset (α ×ₗ β)} (hσ : σ ∈ K.orderedProdLex L) :
    StrictMonoOn (orderedProdLexComm K L) σ :=
  (monotoneOn_orderedProdLexComm hσ).strictMonoOn_of_injOn fun p _ q _ h ↦ by simpa using h

/-! ### Products of monotone simplicial maps -/

section OrderedProdLexMap

variable {γ δ : Type*} [LinearOrder γ] [LinearOrder δ] {K' : AbstractSimplicialComplex γ}
  {L' : AbstractSimplicialComplex δ}

/-- The product of monotone simplicial maps `f : K → K'` and `g : L → L'`, a simplicial map
from `K.orderedProdLex L` to `K'.orderedProdLex L'` with vertex map
`toLex (a, b) ↦ toLex (f a, g b)`: the version on the lexicographic vertex types of Tau Ceti's
`PreAbstractSimplicialComplex.SimplicialMap.orderedProdMap`. -/
def orderedProdLexMap
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
      L'.toPreAbstractSimplicialComplex) (hf : Monotone f) (hg : Monotone g) :
    PreAbstractSimplicialComplex.SimplicialMap (K.orderedProdLex L).toPreAbstractSimplicialComplex
      (K'.orderedProdLex L').toPreAbstractSimplicialComplex where
  toFun p := toLex (f (ofLex p).1, g (ofLex p).2)
  map_face' σ hσ := by
    rw [orderedProdLex_toPreAbstractSimplicialComplex] at hσ ⊢
    obtain ⟨h₁, h₂, -⟩ := PreAbstractSimplicialComplex.mem_orderedProd_iff.mp
      (PreAbstractSimplicialComplex.mem_orderedProdLex_iff.mp hσ)
    refine PreAbstractSimplicialComplex.image_prodMap_mem_orderedProdLex hf hg hσ ?_ ?_
    · simpa [Finset.image_image, Function.comp_def] using f.map_face h₁
    · simpa [Finset.image_image, Function.comp_def] using g.map_face h₂

@[simp]
theorem orderedProdLexMap_apply
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
      L'.toPreAbstractSimplicialComplex) (hf : Monotone f) (hg : Monotone g) (p : α ×ₗ β) :
    orderedProdLexMap f g hf hg p = toLex (f (ofLex p).1, g (ofLex p).2) :=
  (rfl)

/-- The product of the identity maps is the identity. -/
@[simp]
theorem orderedProdLexMap_id
    (h₁ : Monotone
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex))
    (h₂ : Monotone
      (PreAbstractSimplicialComplex.SimplicialMap.id L.toPreAbstractSimplicialComplex)) :
    orderedProdLexMap (PreAbstractSimplicialComplex.SimplicialMap.id _)
        (PreAbstractSimplicialComplex.SimplicialMap.id _) h₁ h₂ =
      PreAbstractSimplicialComplex.SimplicialMap.id _ :=
  DFunLike.ext _ _ fun p => by simp

/-- The product of composites is the composite of the products. -/
theorem orderedProdLexMap_comp {ε ζ : Type*} [LinearOrder ε] [LinearOrder ζ]
    {K'' : AbstractSimplicialComplex ε} {L'' : AbstractSimplicialComplex ζ}
    (f' : PreAbstractSimplicialComplex.SimplicialMap K'.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex)
    (g' : PreAbstractSimplicialComplex.SimplicialMap L'.toPreAbstractSimplicialComplex
      L''.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
      L'.toPreAbstractSimplicialComplex) (hf' : Monotone f') (hg' : Monotone g')
    (hf : Monotone f) (hg : Monotone g) (h₁ : Monotone (f'.comp f)) (h₂ : Monotone (g'.comp g)) :
    orderedProdLexMap (f'.comp f) (g'.comp g) h₁ h₂ =
      (orderedProdLexMap f' g' hf' hg').comp (orderedProdLexMap f g hf hg) :=
  DFunLike.ext _ _ fun p => by simp

/-- The symmetry of ordered products is natural with respect to products of monotone simplicial
maps: swapping after `f × g` is `g × f` after swapping. -/
theorem orderedProdLexComm_comp_orderedProdLexMap
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
      L'.toPreAbstractSimplicialComplex) (hf : Monotone f) (hg : Monotone g) :
    (orderedProdLexComm K' L').comp (orderedProdLexMap f g hf hg) =
      (orderedProdLexMap g f hg hf).comp (orderedProdLexComm K L) :=
  DFunLike.ext _ _ fun p => by simp

end OrderedProdLexMap

/-! ### The associator -/

variable {γ : Type*} [LinearOrder γ] {R : AbstractSimplicialComplex γ}

/-- Reassociating the vertices carries the faces of `(K.orderedProdLex L).orderedProd R` to
faces of `K.orderedProd (L.orderedProdLex R)`: on a face, the lexicographic order of the first
two coordinates agrees with the coordinatewise one. -/
theorem image_assoc_mem_orderedProd {σ : Finset ((α ×ₗ β) × γ)}
    (hσ : σ ∈ (K.orderedProdLex L).orderedProd R) :
    σ.image (fun p => ((ofLex p.1).1, toLex ((ofLex p.1).2, p.2))) ∈
      K.orderedProd (L.orderedProdLex R) := by
  rw [mem_orderedProd_iff, mem_orderedProdLex_iff, mem_orderedProd_iff] at hσ
  obtain ⟨⟨hK, hL, hch⟩, hR, hch'⟩ := hσ
  -- On two vertices of `σ`, the order of `σ` gives the coordinatewise order of all three
  -- coordinates.
  have key : ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y → ofLex x.1 ≤ ofLex y.1 ∧ x.2 ≤ y.2 := fun x hx y hy h =>
    ⟨Prod.Lex.le_of_toLex_le (hch.total
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)))) h.1, h.2⟩
  rw [mem_orderedProd_iff, mem_orderedProdLex_iff, mem_orderedProd_iff]
  simp only [Finset.image_image, Function.comp_def, ofLex_toLex] at hK hL hR ⊢
  refine ⟨hK, ⟨hL, hR, ?_⟩, ?_⟩ <;> rw [Finset.coe_image] <;>
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
  · rcases hch'.total (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) with h | h
    · obtain ⟨h₁, h₂⟩ := key x hx y hy h
      exact Or.inl ⟨h₁.2, h₂⟩
    · obtain ⟨h₁, h₂⟩ := key y hy x hx h
      exact Or.inr ⟨h₁.2, h₂⟩
  · rcases hch'.total (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) with h | h
    · obtain ⟨h₁, h₂⟩ := key x hx y hy h
      exact Or.inl ⟨h₁.1, Prod.Lex.toLex_mono ⟨h₁.2, h₂⟩⟩
    · obtain ⟨h₁, h₂⟩ := key y hy x hx h
      exact Or.inr ⟨h₁.1, Prod.Lex.toLex_mono ⟨h₁.2, h₂⟩⟩

/-- Reassociating the vertices back carries the faces of `K.orderedProd (L.orderedProdLex R)`
to faces of `(K.orderedProdLex L).orderedProd R`: on a face, the lexicographic order of the
last two coordinates agrees with the coordinatewise one. -/
theorem image_assoc_symm_mem_orderedProd {σ : Finset (α × (β ×ₗ γ))}
    (hσ : σ ∈ K.orderedProd (L.orderedProdLex R)) :
    σ.image (fun p => (toLex (p.1, (ofLex p.2).1), (ofLex p.2).2)) ∈
      (K.orderedProdLex L).orderedProd R := by
  rw [mem_orderedProd_iff, mem_orderedProdLex_iff, mem_orderedProd_iff] at hσ
  obtain ⟨hK, ⟨hL, hR, hch⟩, hch'⟩ := hσ
  -- On two vertices of `σ`, the order of `σ` gives the coordinatewise order of all three
  -- coordinates.
  have key : ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y → x.1 ≤ y.1 ∧ ofLex x.2 ≤ ofLex y.2 := fun x hx y hy h =>
    ⟨h.1, Prod.Lex.le_of_toLex_le (hch.total
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)))) h.2⟩
  rw [mem_orderedProd_iff, mem_orderedProdLex_iff, mem_orderedProd_iff]
  simp only [Finset.image_image, Function.comp_def, ofLex_toLex] at hK hL hR ⊢
  refine ⟨⟨hK, hL, ?_⟩, hR, ?_⟩ <;> rw [Finset.coe_image] <;>
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
  · rcases hch'.total (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) with h | h
    · obtain ⟨h₁, h₂⟩ := key x hx y hy h
      exact Or.inl ⟨h₁, h₂.1⟩
    · obtain ⟨h₁, h₂⟩ := key y hy x hx h
      exact Or.inr ⟨h₁, h₂.1⟩
  · rcases hch'.total (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) with h | h
    · obtain ⟨h₁, h₂⟩ := key x hx y hy h
      exact Or.inl ⟨Prod.Lex.toLex_mono ⟨h₁, h₂.1⟩, h₂.2⟩
    · obtain ⟨h₁, h₂⟩ := key y hy x hx h
      exact Or.inr ⟨Prod.Lex.toLex_mono ⟨h₁, h₂.1⟩, h₂.2⟩

variable (K L R)

/-- The associator of ordered products, a simplicial map from
`(K.orderedProdLex L).orderedProdLex R` to `K.orderedProdLex (L.orderedProdLex R)`. Its vertex
map is the order isomorphism `Prod.Lex.prodLexAssoc`,
`toLex (toLex (a, b), c) ↦ toLex (a, toLex (b, c))`. -/
def orderedProdLexAssoc :
    PreAbstractSimplicialComplex.SimplicialMap
      ((K.orderedProdLex L).orderedProdLex R).toPreAbstractSimplicialComplex
      (K.orderedProdLex (L.orderedProdLex R)).toPreAbstractSimplicialComplex where
  toFun := Prod.Lex.prodLexAssoc α β γ
  map_face' σ hσ := mem_orderedProdLex_iff.mpr (by
    simpa [Finset.image_image, Function.comp_def] using
      image_assoc_mem_orderedProd (mem_orderedProdLex_iff.mp hσ))

/-- The inverse of the associator of ordered products, a simplicial map from
`K.orderedProdLex (L.orderedProdLex R)` to `(K.orderedProdLex L).orderedProdLex R`. Its vertex
map is the order isomorphism `(Prod.Lex.prodLexAssoc α β γ).symm`. -/
def orderedProdLexAssocSymm :
    PreAbstractSimplicialComplex.SimplicialMap
      (K.orderedProdLex (L.orderedProdLex R)).toPreAbstractSimplicialComplex
      ((K.orderedProdLex L).orderedProdLex R).toPreAbstractSimplicialComplex where
  toFun := (Prod.Lex.prodLexAssoc α β γ).symm
  map_face' σ hσ := mem_orderedProdLex_iff.mpr (by
    simpa [Finset.image_image, Function.comp_def] using
      image_assoc_symm_mem_orderedProd (mem_orderedProdLex_iff.mp hσ))

@[simp]
theorem coe_orderedProdLexAssoc :
    ⇑(orderedProdLexAssoc K L R) = Prod.Lex.prodLexAssoc α β γ :=
  (rfl)

@[simp]
theorem coe_orderedProdLexAssocSymm :
    ⇑(orderedProdLexAssocSymm K L R) = (Prod.Lex.prodLexAssoc α β γ).symm :=
  (rfl)

/-- The inverse of the associator is a left inverse. -/
@[simp]
theorem orderedProdLexAssocSymm_comp_orderedProdLexAssoc :
    (orderedProdLexAssocSymm K L R).comp (orderedProdLexAssoc K L R) =
      PreAbstractSimplicialComplex.SimplicialMap.id _ :=
  DFunLike.ext _ _ fun p => by simp

/-- The inverse of the associator is a right inverse. -/
@[simp]
theorem orderedProdLexAssoc_comp_orderedProdLexAssocSymm :
    (orderedProdLexAssoc K L R).comp (orderedProdLexAssocSymm K L R) =
      PreAbstractSimplicialComplex.SimplicialMap.id _ :=
  DFunLike.ext _ _ fun p => by simp

end AbstractSimplicialComplex

end
