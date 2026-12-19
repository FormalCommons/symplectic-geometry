/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
public import TauCeti.Topology.PL.Map
public import TauCeti.Topology.Triangulable.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
import TauCeti.Topology.PL.Simplicial

/-!
# Ordered triangulations and piecewise-linear maps

An **ordered triangulation** of a topological space `M` is a finite, linearly ordered vertex type
`ι`, an abstract simplicial complex `K` on `ι`, and a homeomorphism from the weak realization of
`K` onto `M`. The order of the vertices makes every simplex of `K` an ordered simplex, so that it
can be read as a singular simplex. No condition is put on the links of `K`: unlike a
`TauCeti.PLStructure`, an ordered triangulation need not be a combinatorial manifold.

The triangulation homeomorphism belongs to the data. So two ordered triangulations of `M`
with the same complex need not make the identity of `M` piecewise linear between them.
For ordered triangulations `s` of `M` and `t` of `N`, `OrderedTriangulation.IsPLMap s t f`
asks that `f : M → N`, conjugated by `s.e` and `t.e`, agree on the realization of `s.K` with a
map `(s.ι → ℝ) → (t.ι → ℝ)` that satisfies `TauCeti.IsPLOn` on the set of barycentric
coordinate vectors of that realization. Such maps include the identity, are closed under
composition and continuous, and a homeomorphism among them has an inverse among them. Hence
the piecewise-linear homeomorphisms (`OrderedTriangulation.PLHomeomorph`) form a groupoid.

The product of ordered triangulations of `M` and `N` triangulates `M × N` by Tau Ceti's ordered
(staircase) product `AbstractSimplicialComplex.orderedProd` of the two complexes, whose faces are
the coordinatewise chains of pairs. Its vertex type `ι × κ` carries only the coordinatewise
partial order, so the vertices are relabelled through `toLex`
(`AbstractSimplicialComplex.orderedProdLex`); on each face the lexicographic order agrees with
the coordinatewise one. The realization is identified with the product of the realizations by
Tau Ceti's `AbstractSimplicialComplex.orderedProdRealizationHomeomorph`, under which barycentric
coordinates go to their two marginals. A map that, in barycentric coordinates, pushes the weights
forward along a map of vertices is linear there, hence piecewise linear
(`OrderedTriangulation.isPLMap_of_mapDomain`): this gives the projections, and the symmetry and
the associator of products, which are realized by maps of vertices that keep the order of the
vertices of each simplex.

## Main definitions

* `OrderedTriangulation M`: a triangulation of `M` by a complex on a finite, linearly ordered
  vertex type.
* `OrderedTriangulation.ofRealization`: the realization of such a complex, triangulated by
  itself.
* `OrderedTriangulation.map`: transport of an ordered triangulation along a homeomorphism.
* `OrderedTriangulation.simplex n`: Mathlib's standard `n`-simplex, triangulated by the full
  complex on `Fin (n + 1)`.
* `OrderedTriangulation.IsPLMap`: piecewise-linear maps between triangulated spaces.
* `OrderedTriangulation.PLHomeomorph`: piecewise-linear homeomorphisms, with `refl`, `symm` and
  `trans`.
* `AbstractSimplicialComplex.orderedProdLex`: the ordered product of two complexes on linearly
  ordered vertex types, on the lexicographically ordered vertex type, with
  `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph` onto the product of the
  realizations.
* `AbstractSimplicialComplex.orderedProdLexComm`, `AbstractSimplicialComplex.orderedProdLexAssoc`:
  the symmetry and the associator of ordered products, as simplicial maps.
* `OrderedTriangulation.prod`: the product of two ordered triangulations.
* `OrderedTriangulation.prodComm`, `OrderedTriangulation.prodAssoc`: the symmetry and the
  associator of products, as piecewise-linear homeomorphisms.

## Main results

* `OrderedTriangulation.compactSpace`, `OrderedTriangulation.t2Space`,
  `OrderedTriangulation.isTriangulable`: a space with an ordered triangulation is compact,
  Hausdorff and triangulable.
* `OrderedTriangulation.isPLMap_id`, `OrderedTriangulation.IsPLMap.comp`,
  `OrderedTriangulation.IsPLMap.continuous`, `OrderedTriangulation.IsPLMap.symm`.
* `OrderedTriangulation.isPLMap_map_left_iff`, `OrderedTriangulation.isPLMap_map_right_iff`,
  `OrderedTriangulation.isPLMap_map`: piecewise linearity after transport.
* `OrderedTriangulation.isPLMap_fst`, `OrderedTriangulation.isPLMap_snd`: the projections of a
  product are piecewise linear.
* `AbstractSimplicialComplex.monotoneOn_orderedProdLexComm`,
  `AbstractSimplicialComplex.monotoneOn_orderedProdLexAssoc`: the symmetry and the associator
  keep the order of the vertices of each face.

## Implementation notes

Most of this file adapts Tau Ceti's `TauCeti/Topology/PL/Structure.lean`, with a vertex order
added and the combinatorial manifold condition left out. The following follow, in statement and
proof, the declarations of the same name in the namespace `TauCeti.PLStructure`:

* the structure `OrderedTriangulation` itself, from `TauCeti.PLStructure`;
* `ofRealization`, `ofRealization_e`, `map`, `map_e`, `map_refl` and `map_map`;
* `compactSpace` and `t2Space`;
* `IsPLMap`, from `TauCeti.PLStructure.IsPLMap`, and `isPLMap_iff`;
* `isPLMap_id`, `IsPLMap.comp`, `IsPLMap.continuous` and `IsPLMap.symm`;
* `isPLMap_map_left_iff`, `isPLMap_map_right_iff` and `isPLMap_map`.

The standard simplex `simplex`, `isTriangulable` and `PLHomeomorph` with its API are not taken
from Tau Ceti, nor are the products.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open AbstractSimplicialComplex Set

/-! ### Ordered products with the lexicographic vertex order -/

namespace Prod.Lex

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Of two pairs that are comparable coordinatewise, the lexicographically smaller one is
smaller coordinatewise. -/
theorem le_of_toLex_le {p q : α × β} (h₁ : p ≤ q ∨ q ≤ p) (h₂ : toLex p ≤ toLex q) :
    p ≤ q :=
  h₁.elim id fun h => (toLex.injective (le_antisymm h₂ (toLex_mono h))).le

end Prod.Lex

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex.SimplicialMap

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The ordered (staircase) product `K.orderedProd L`, with its vertices relabelled through
`toLex`, so that its vertex type `α ×ₗ β` is linearly ordered. On each face the lexicographic
order agrees with the coordinatewise one. -/
def orderedProdLex (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    AbstractSimplicialComplex (α ×ₗ β) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (α ×ₗ β)
    ((K.orderedProd L).toPreAbstractSimplicialComplex.map toLex) fun v =>
      ⟨{ofLex v}, (K.orderedProd L).singleton_mem (ofLex v), by simp⟩

variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- Forgetting the singletons, `K.orderedProdLex L` is the image of the ordered product under
`toLex`. -/
theorem orderedProdLex_toPreAbstractSimplicialComplex :
    (K.orderedProdLex L).toPreAbstractSimplicialComplex =
      (K.orderedProd L).toPreAbstractSimplicialComplex.map toLex := by
  ext σ
  rfl

/-- A face of `K.orderedProdLex L` is a finite set whose image under `ofLex` is a face of the
ordered product. -/
theorem mem_orderedProdLex_iff {σ : Finset (α ×ₗ β)} :
    σ ∈ K.orderedProdLex L ↔ σ.image ofLex ∈ K.orderedProd L := by
  rw [← mem_toPreAbstractSimplicialComplex, orderedProdLex_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨fun ⟨τ, hτ, h⟩ => ?_, fun h => ⟨σ.image ofLex, h, ?_⟩⟩
  · subst h
    simpa [Finset.image_image, Function.comp_def] using hτ
  · simp [Finset.image_image, Function.comp_def]

variable (K L)

/-- The relabelling `toLex`, as a simplicial map from the ordered product to
`K.orderedProdLex L`. -/
def orderedProdToLex :
    PreAbstractSimplicialComplex.SimplicialMap (K.orderedProd L).toPreAbstractSimplicialComplex
      (K.orderedProdLex L).toPreAbstractSimplicialComplex where
  toFun := toLex
  map_face' _ hσ := mem_orderedProdLex_iff.mpr (by
    simpa [Finset.image_image, Function.comp_def] using hσ)

/-- The relabelling `ofLex`, as a simplicial map from `K.orderedProdLex L` to the ordered
product. -/
def orderedProdOfLex :
    PreAbstractSimplicialComplex.SimplicialMap (K.orderedProdLex L).toPreAbstractSimplicialComplex
      (K.orderedProd L).toPreAbstractSimplicialComplex where
  toFun := ofLex
  map_face' _ hσ := mem_orderedProdLex_iff.mp hσ

@[simp]
theorem coe_orderedProdToLex : ⇑(orderedProdToLex K L) = toLex :=
  (rfl)

@[simp]
theorem coe_orderedProdOfLex : ⇑(orderedProdOfLex K L) = ofLex :=
  (rfl)

/-- The realization of `K.orderedProdLex L` is the product of the realizations of `K` and `L`,
when the ordered product has finitely many faces: Tau Ceti's
`orderedProdRealizationHomeomorph`, after relabelling the vertices back through `ofLex`. -/
def orderedProdLexRealizationHomeomorph (hprod : (K.orderedProd L).faces.Finite) :
    Realization (K.orderedProdLex L) ≃ₜ Realization K × Realization L :=
  ((orderedProdOfLex K L).realizationHomeomorph (orderedProdToLex K L)
    (by ext x : 2; exact (comp_apply _ _ x).trans (id_apply x).symm)
    (by ext x : 2; exact (comp_apply _ _ x).trans (id_apply x).symm)).trans
      (K.orderedProdRealizationHomeomorph L hprod)

/-- The first factor of the identification is the first marginal of the barycentric
coordinates. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_fst_val (hprod : (K.orderedProd L).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    (K.orderedProdLexRealizationHomeomorph L hprod x).1.val =
      Finsupp.mapDomain (fun p => (ofLex p).1) x.val := by
  simp [orderedProdLexRealizationHomeomorph, ← Finsupp.mapDomain_comp]

/-- The second factor of the identification is the second marginal of the barycentric
coordinates. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_snd_val (hprod : (K.orderedProd L).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    (K.orderedProdLexRealizationHomeomorph L hprod x).2.val =
      Finsupp.mapDomain (fun p => (ofLex p).2) x.val := by
  simp [orderedProdLexRealizationHomeomorph, ← Finsupp.mapDomain_comp]

/-! #### The symmetry and the associator -/

variable {K L} {γ : Type*} [LinearOrder γ] {R : AbstractSimplicialComplex γ}

/-- Swapping the coordinates carries the faces of `K.orderedProd L` to faces of
`L.orderedProd K`. -/
theorem image_swap_mem_orderedProd {σ : Finset (α × β)} (hσ : σ ∈ K.orderedProd L) :
    σ.image Prod.swap ∈ L.orderedProd K := by
  rw [mem_orderedProd_iff] at hσ ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa [Finset.image_image, Function.comp_def] using hσ.2.1
  · simpa [Finset.image_image, Function.comp_def] using hσ.1
  · rw [Finset.coe_image]
    exact Monotone.isChain_image (fun _ _ h => Prod.swap_le_swap.mpr h) hσ.2.2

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

variable (K L R)

/-- The symmetry of ordered products, on the vertices: `toLex (a, b) ↦ toLex (b, a)`, a
simplicial map from `K.orderedProdLex L` to `L.orderedProdLex K`. -/
def orderedProdLexComm :
    PreAbstractSimplicialComplex.SimplicialMap (K.orderedProdLex L).toPreAbstractSimplicialComplex
      (L.orderedProdLex K).toPreAbstractSimplicialComplex where
  toFun p := toLex (ofLex p).swap
  map_face' σ hσ := mem_orderedProdLex_iff.mpr (by
    simpa [Finset.image_image, Function.comp_def] using
      image_swap_mem_orderedProd (mem_orderedProdLex_iff.mp hσ))

@[simp]
theorem orderedProdLexComm_apply (p : α ×ₗ β) :
    orderedProdLexComm K L p = toLex (ofLex p).swap :=
  (rfl)

/-- The associator of ordered products, on the vertices:
`toLex (toLex (a, b), c) ↦ toLex (a, toLex (b, c))`, a simplicial map from
`(K.orderedProdLex L).orderedProdLex R` to `K.orderedProdLex (L.orderedProdLex R)`. -/
def orderedProdLexAssoc :
    PreAbstractSimplicialComplex.SimplicialMap
      ((K.orderedProdLex L).orderedProdLex R).toPreAbstractSimplicialComplex
      (K.orderedProdLex (L.orderedProdLex R)).toPreAbstractSimplicialComplex where
  toFun p := toLex ((ofLex (ofLex p).1).1, toLex ((ofLex (ofLex p).1).2, (ofLex p).2))
  map_face' σ hσ := mem_orderedProdLex_iff.mpr (by
    simpa [Finset.image_image, Function.comp_def] using
      image_assoc_mem_orderedProd (mem_orderedProdLex_iff.mp hσ))

@[simp]
theorem orderedProdLexAssoc_apply (p : (α ×ₗ β) ×ₗ γ) :
    orderedProdLexAssoc K L R p =
      toLex ((ofLex (ofLex p).1).1, toLex ((ofLex (ofLex p).1).2, (ofLex p).2)) :=
  (rfl)

variable {K L R}

/-- The symmetry of vertices is its own inverse. -/
@[simp]
theorem orderedProdLexComm_comp_orderedProdLexComm :
    (orderedProdLexComm L K).comp (orderedProdLexComm K L) =
      PreAbstractSimplicialComplex.SimplicialMap.id _ := by
  ext p : 2
  exact (comp_apply _ _ p).trans ((by simp : _ = p).trans (id_apply p).symm)

/-- The symmetry of vertices keeps the order of the vertices of each face. -/
theorem monotoneOn_orderedProdLexComm {σ : Finset (α ×ₗ β)} (hσ : σ ∈ K.orderedProdLex L) :
    MonotoneOn (orderedProdLexComm K L) σ := by
  intro p hp q hq hpq
  have hch := (mem_orderedProd_iff.mp (mem_orderedProdLex_iff.mp hσ)).2.2
  exact Prod.Lex.toLex_mono (Prod.swap_le_swap.mpr (Prod.Lex.le_of_toLex_le
    (hch.total (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))) hpq))

/-- The associator of vertices is a bijection. -/
theorem bijective_orderedProdLexAssoc : Function.Bijective (orderedProdLexAssoc K L R) := by
  refine ⟨fun p q h => ?_, fun p => ?_⟩
  · simp only [orderedProdLexAssoc_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    apply ofLex.injective
    ext
    · apply ofLex.injective
      ext
      · exact h.1
      · exact h.2.1
    · exact h.2.2
  · exact ⟨toLex (toLex ((ofLex p).1, (ofLex (ofLex p).2).1), (ofLex (ofLex p).2).2), by simp⟩

/-- The associator of vertices keeps the order of the vertices of each face. -/
theorem monotoneOn_orderedProdLexAssoc {σ : Finset ((α ×ₗ β) ×ₗ γ)}
    (hσ : σ ∈ (K.orderedProdLex L).orderedProdLex R) :
    MonotoneOn (orderedProdLexAssoc K L R) σ := by
  intro p hp q hq hpq
  rw [mem_orderedProdLex_iff, mem_orderedProd_iff, mem_orderedProdLex_iff,
    mem_orderedProd_iff] at hσ
  obtain ⟨⟨-, -, hch⟩, -, hch'⟩ := hσ
  have h := Prod.Lex.le_of_toLex_le (hch'.total (Finset.mem_coe.mpr
    (Finset.mem_image_of_mem _ hp)) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))) hpq
  have h' := Prod.Lex.le_of_toLex_le (hch.total
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hp))))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hq))))) h.1
  exact Prod.Lex.toLex_mono ⟨h'.1, Prod.Lex.toLex_mono ⟨h'.2, h.2⟩⟩

variable (K L R)

/-- Under the identification of realizations with products, the symmetry of vertices realizes
the swap of factors. -/
theorem orderedProdLexRealizationHomeomorph_realizationMap_comm
    (hKL : (K.orderedProd L).faces.Finite) (hLK : (L.orderedProd K).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    L.orderedProdLexRealizationHomeomorph K hLK ((orderedProdLexComm K L).realizationMap x) =
      (K.orderedProdLexRealizationHomeomorph L hKL x).swap := by
  ext <;> simp [← Finsupp.mapDomain_comp, Function.comp_def]

/-- Under the identifications of realizations with products, the associator of vertices
realizes the associator of factors. -/
theorem orderedProdLexRealizationHomeomorph_realizationMap_assoc
    (hKL : (K.orderedProd L).faces.Finite) (hLR : (L.orderedProd R).faces.Finite)
    (hKL_R : ((K.orderedProdLex L).orderedProd R).faces.Finite)
    (hK_LR : (K.orderedProd (L.orderedProdLex R)).faces.Finite)
    (x : Realization ((K.orderedProdLex L).orderedProdLex R)) :
    (fun p => (p.1, L.orderedProdLexRealizationHomeomorph R hLR p.2))
        (K.orderedProdLexRealizationHomeomorph (L.orderedProdLex R) hK_LR
          ((orderedProdLexAssoc K L R).realizationMap x)) =
      (fun p => ((K.orderedProdLexRealizationHomeomorph L hKL p.1).1,
          (K.orderedProdLexRealizationHomeomorph L hKL p.1).2, p.2))
        ((K.orderedProdLex L).orderedProdLexRealizationHomeomorph R hKL_R x) := by
  ext <;> simp [← Finsupp.mapDomain_comp, Function.comp_def]

end AbstractSimplicialComplex

namespace SymplecticGeometry

universe u v w

/-- An **ordered triangulation** of a topological space `M`: a finite vertex type with a linear
order, an abstract simplicial complex on it, and a homeomorphism from the weak realization of the
complex onto `M`. The homeomorphism is part of the data. -/
structure OrderedTriangulation (M : Type u) [TopologicalSpace M] where
  /-- The vertex type of the triangulating complex. -/
  ι : Type u
  /-- The order of the vertices. -/
  [linearOrder : LinearOrder ι]
  /-- The triangulating complex has finitely many vertices. -/
  [finite_ι : Finite ι]
  /-- The triangulating complex. -/
  K : AbstractSimplicialComplex ι
  /-- The triangulation homeomorphism. -/
  e : Realization K ≃ₜ M

namespace OrderedTriangulation

attribute [instance] linearOrder finite_ι

/-! ### Construction and transport -/

section Transport

variable {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The realization of a complex on a finite, linearly ordered vertex type, triangulated by
itself. The body is exposed so that the complex of the triangulation is the given complex by
definition. -/
@[expose] def ofRealization {ι : Type u} [LinearOrder ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) : OrderedTriangulation (Realization K) where
  ι := ι
  K := K
  e := Homeomorph.refl _

@[simp]
theorem ofRealization_e {ι : Type u} [LinearOrder ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) :
    (ofRealization K).e = Homeomorph.refl (Realization K) :=
  (rfl)

/-- Transport of an ordered triangulation along a homeomorphism `f : M ≃ₜ N`: the same ordered
complex, triangulating `N` through the triangulation of `M` followed by `f`. The body is exposed
so that the transported triangulation has the same complex by definition. -/
@[expose] def map (s : OrderedTriangulation M) (f : M ≃ₜ N) : OrderedTriangulation N where
  ι := s.ι
  K := s.K
  e := s.e.trans f

@[simp]
theorem map_e (s : OrderedTriangulation M) (f : M ≃ₜ N) : (s.map f).e = s.e.trans f :=
  (rfl)

@[simp]
theorem map_refl (s : OrderedTriangulation M) : s.map (Homeomorph.refl M) = s :=
  (rfl)

@[simp]
theorem map_map (s : OrderedTriangulation M) (f : M ≃ₜ N) (g : N ≃ₜ P) :
    (s.map f).map g = s.map (f.trans g) :=
  (rfl)

end Transport

/-! ### The standard simplex -/

/-- Mathlib's standard `n`-simplex of nonnegative weights on `Fin (n + 1)` summing to one,
triangulated by the full complex on `Fin (n + 1)` with its natural order. -/
@[expose] def simplex (n : ℕ) : OrderedTriangulation (Convexity.StdSimplex ℝ (Fin (n + 1))) :=
  (ofRealization (⊤ : AbstractSimplicialComplex (Fin (n + 1)))).map
    realizationTopHomeomorphStdSimplex

/-- `OrderedTriangulation.simplex` is the realization of the full complex on `Fin (n + 1)`,
transported to the standard simplex. -/
theorem simplex_eq_map (n : ℕ) :
    simplex n = (ofRealization (⊤ : AbstractSimplicialComplex (Fin (n + 1)))).map
      realizationTopHomeomorphStdSimplex :=
  (rfl)

variable {M : Type u} {N : Type v} {P : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P]

/-! ### Topological consequences -/

/-- A space with an ordered triangulation is compact: the triangulating complex has finitely
many vertices. -/
protected theorem compactSpace (s : OrderedTriangulation M) : CompactSpace M :=
  s.e.compactSpace

/-- A space with an ordered triangulation is Hausdorff. -/
protected theorem t2Space (s : OrderedTriangulation M) : T2Space M :=
  s.e.t2Space

/-- A space with an ordered triangulation is triangulable. -/
theorem isTriangulable (s : OrderedTriangulation M) : TauCeti.IsTriangulable.{u} M :=
  (TauCeti.isTriangulable_iff M).mpr ⟨s.ι, s.K, ⟨s.e⟩⟩

/-! ### Piecewise-linear maps -/

/-- A map `f : M → N` is **piecewise linear** for the ordered triangulations `s` of `M` and `t`
of `N` when, read in barycentric coordinates through `s.e` and `t.e`, it is the restriction of a
map of coordinate spaces which is piecewise linear on the coordinate image of the realization of
`s.K`. The vertex orders play no role. -/
def IsPLMap (s : OrderedTriangulation M) (t : OrderedTriangulation N) (f : M → N) : Prop :=
  ∃ F : (s.ι → ℝ) → (t.ι → ℝ),
    TauCeti.IsPLOn F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) ∧
      ∀ y : Realization s.K, F (y.val : s.ι → ℝ) = ((t.e.symm (f (s.e y))).val : t.ι → ℝ)

/-- The witness characterization of `OrderedTriangulation.IsPLMap`. -/
theorem isPLMap_iff {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M → N} :
    s.IsPLMap t f ↔ ∃ F : (s.ι → ℝ) → (t.ι → ℝ),
      TauCeti.IsPLOn F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) ∧
        ∀ y : Realization s.K, F (y.val : s.ι → ℝ) = ((t.e.symm (f (s.e y))).val : t.ι → ℝ) :=
  Iff.rfl

/-- The identity is piecewise linear from an ordered triangulation to itself. -/
@[simp]
theorem isPLMap_id (s : OrderedTriangulation M) : s.IsPLMap s id :=
  ⟨id, TauCeti.isPLOn_id _, fun y => by simp⟩

/-- Piecewise-linear maps compose. -/
theorem IsPLMap.comp {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {r : OrderedTriangulation P} {f : M → N} {g : N → P} (hg : t.IsPLMap r g)
    (hf : s.IsPLMap t f) : s.IsPLMap r (g ∘ f) := by
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨G, hG, hGg⟩ := hg
  refine ⟨G ∘ F, hG.comp hF ?_, fun y => ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨t.e.symm (f (s.e y)), (hFf y).symm⟩
  · simp [hFf, hGg]

/-- A piecewise-linear map is continuous. -/
theorem IsPLMap.continuous {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M → N}
    (h : s.IsPLMap t f) : Continuous f := by
  obtain ⟨F, hF, hFf⟩ := h
  -- Read `f` on the realizations; in coordinates it is the continuous map `F`.
  have hcoord : Continuous fun y : Realization s.K => ((t.e.symm (f (s.e y))).val : t.ι → ℝ) :=
    (hF.continuousOn.comp_continuous (continuous_realization_coe s.K)
      fun y => mem_range_self y).congr hFf
  -- Coordinates are a closed embedding of the realization of a finite complex.
  have hg : Continuous fun y : Realization s.K => t.e.symm (f (s.e y)) :=
    (t.K.isClosedEmbedding_realization_coe (Set.toFinite _)).continuous_iff.mpr hcoord
  exact t.e.symm.comp_continuous_iff.mp (s.e.comp_continuous_iff'.mp hg)

/-- **The inverse of a piecewise-linear homeomorphism is piecewise linear.** In barycentric
coordinates a piecewise-linear homeomorphism is an injective PL map of the compact polyhedron of
`s.K` onto that of `t.K`, and an inverse of such a map is piecewise affine on its image. -/
theorem IsPLMap.symm {s : OrderedTriangulation M} {t : OrderedTriangulation N} {f : M ≃ₜ N}
    (hf : s.IsPLMap t f) : t.IsPLMap s f.symm := by
  -- The coordinate spaces are normed with the sup norm, which needs `Fintype` instances.
  have := Fintype.ofFinite s.ι
  have := Fintype.ofFinite t.ι
  obtain ⟨F, hF, hFf⟩ := hf
  obtain ⟨L, hLfin, hL⟩ := s.K.exists_space_eq_range_coe
  -- `F` is injective on the coordinate image of `s.K`, since barycentric coordinates are.
  have hinj : InjOn F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    rw [hFf, hFf] at h
    obtain rfl : y = y' := by simpa using Subtype.ext (DFunLike.coe_injective h)
    rfl
  -- `F` carries the coordinate image of `s.K` onto that of `t.K`.
  have himage : F '' range (fun y : Realization s.K => (y.val : s.ι → ℝ)) =
      range fun z : Realization t.K => (z.val : t.ι → ℝ) := by
    rw [← range_comp, ← (s.e.trans (f.trans t.e.symm)).surjective.range_comp]
    exact congrArg range (funext fun y => by simp [hFf])
  obtain ⟨G, hG⟩ : ∃ G, LeftInvOn G F (range fun y : Realization s.K => (y.val : s.ι → ℝ)) :=
    ⟨_, hinj.leftInvOn_invFunOn⟩
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn hLfin
    (by rwa [hL]) (by rwa [hL])
  rw [hL, himage] at hpa
  refine ⟨G, hpa.isPLOn, fun z => ?_⟩
  have hz : (z.val : t.ι → ℝ) = F (s.e.symm (f.symm (t.e z))).val := by simp [hFf]
  rw [hz, hG (mem_range_self _)]

/-- Transporting the source triangulation along `g` replaces the map by its composite with
`g`. -/
@[simp]
theorem isPLMap_map_left_iff {N' : Type u} [TopologicalSpace N'] {s : OrderedTriangulation M}
    {t : OrderedTriangulation P} (g : M ≃ₜ N') {f : N' → P} :
    (s.map g).IsPLMap t f ↔ s.IsPLMap t (f ∘ g) :=
  Iff.rfl

/-- Transporting the target triangulation along `g` replaces the map by its composite with
`g.symm`. -/
@[simp]
theorem isPLMap_map_right_iff {P' : Type v} [TopologicalSpace P'] {s : OrderedTriangulation M}
    {t : OrderedTriangulation N} (g : N ≃ₜ P') {f : M → P'} :
    s.IsPLMap (t.map g) f ↔ s.IsPLMap t (g.symm ∘ f) :=
  Iff.rfl

/-- A homeomorphism is piecewise linear from an ordered triangulation to its transport along
it. -/
theorem isPLMap_map {N' : Type u} [TopologicalSpace N'] (s : OrderedTriangulation M)
    (g : M ≃ₜ N') : s.IsPLMap (s.map g) g := by
  simp

/-! ### Piecewise-linear homeomorphisms -/

/-- A **piecewise-linear homeomorphism** from `(M, s)` to `(N, t)`: a homeomorphism `M ≃ₜ N`
that is piecewise linear for `s` and `t`. Its inverse is then piecewise linear too
(`OrderedTriangulation.IsPLMap.symm`). -/
structure PLHomeomorph (s : OrderedTriangulation M) (t : OrderedTriangulation N) where
  /-- The underlying homeomorphism. -/
  toHomeomorph : M ≃ₜ N
  /-- The homeomorphism is piecewise linear. -/
  isPLMap : s.IsPLMap t toHomeomorph

namespace PLHomeomorph

variable {s : OrderedTriangulation M} {t : OrderedTriangulation N} {r : OrderedTriangulation P}

instance : EquivLike (PLHomeomorph s t) M N where
  coe f := f.toHomeomorph
  inv f := f.toHomeomorph.symm
  left_inv f := f.toHomeomorph.left_inv
  right_inv f := f.toHomeomorph.right_inv
  coe_injective' f g h _ := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    obtain rfl : f = g := Homeomorph.ext (congrFun h)
    rfl

instance : HomeomorphClass (PLHomeomorph s t) M N where
  map_continuous f := f.toHomeomorph.continuous
  inv_continuous f := f.toHomeomorph.symm.continuous

@[simp]
theorem coe_toHomeomorph (f : PLHomeomorph s t) : ⇑f.toHomeomorph = f :=
  (rfl)

@[simp]
theorem coe_mk (h : M ≃ₜ N) (hh : s.IsPLMap t h) : ⇑(⟨h, hh⟩ : PLHomeomorph s t) = h :=
  (rfl)

@[ext]
theorem ext {f g : PLHomeomorph s t} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem toHomeomorph_injective :
    Function.Injective (toHomeomorph : PLHomeomorph s t → M ≃ₜ N) := fun _ _ h =>
  ext fun x => congrArg (· x) h

/-- A piecewise-linear homeomorphism is piecewise linear. -/
@[simp]
theorem isPLMap_coe (f : PLHomeomorph s t) : s.IsPLMap t f :=
  f.isPLMap

/-- The identity, as a piecewise-linear homeomorphism. -/
protected def refl (s : OrderedTriangulation M) : PLHomeomorph s s where
  toHomeomorph := Homeomorph.refl M
  isPLMap := isPLMap_id s

/-- The inverse of a piecewise-linear homeomorphism; it is piecewise linear by
`OrderedTriangulation.IsPLMap.symm`. -/
protected def symm (f : PLHomeomorph s t) : PLHomeomorph t s where
  toHomeomorph := f.toHomeomorph.symm
  isPLMap := f.isPLMap.symm

/-- The composite of two piecewise-linear homeomorphisms. -/
protected def trans (f : PLHomeomorph s t) (g : PLHomeomorph t r) : PLHomeomorph s r where
  toHomeomorph := f.toHomeomorph.trans g.toHomeomorph
  isPLMap := g.isPLMap.comp f.isPLMap

@[simp]
theorem refl_toHomeomorph (s : OrderedTriangulation M) :
    (PLHomeomorph.refl s).toHomeomorph = Homeomorph.refl M :=
  (rfl)

@[simp]
theorem symm_toHomeomorph (f : PLHomeomorph s t) : f.symm.toHomeomorph = f.toHomeomorph.symm :=
  (rfl)

@[simp]
theorem trans_toHomeomorph (f : PLHomeomorph s t) (g : PLHomeomorph t r) :
    (f.trans g).toHomeomorph = f.toHomeomorph.trans g.toHomeomorph :=
  (rfl)

@[simp]
theorem coe_toHomeomorph_symm (f : PLHomeomorph s t) : ⇑f.toHomeomorph.symm = f.symm :=
  (rfl)

@[simp]
theorem coe_refl (s : OrderedTriangulation M) : ⇑(PLHomeomorph.refl s) = id :=
  (rfl)

theorem coe_trans (f : PLHomeomorph s t) (g : PLHomeomorph t r) : ⇑(f.trans g) = g ∘ f :=
  (rfl)

@[simp]
theorem trans_apply (f : PLHomeomorph s t) (g : PLHomeomorph t r) (x : M) :
    f.trans g x = g (f x) :=
  (rfl)

@[simp]
theorem symm_trans_apply (f : PLHomeomorph s t) (g : PLHomeomorph t r) (z : P) :
    (f.trans g).symm z = f.symm (g.symm z) :=
  (rfl)

@[simp]
theorem refl_symm (s : OrderedTriangulation M) :
    (PLHomeomorph.refl s).symm = PLHomeomorph.refl s :=
  (rfl)

theorem trans_assoc {Q : Type*} [TopologicalSpace Q] {q : OrderedTriangulation Q}
    (f : PLHomeomorph s t) (g : PLHomeomorph t r) (h : PLHomeomorph r q) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  (rfl)

@[simp]
theorem symm_apply_apply (f : PLHomeomorph s t) (x : M) : f.symm (f x) = x :=
  f.toHomeomorph.symm_apply_apply x

@[simp]
theorem apply_symm_apply (f : PLHomeomorph s t) (y : N) : f (f.symm y) = y :=
  f.toHomeomorph.apply_symm_apply y

@[simp]
theorem symm_symm (f : PLHomeomorph s t) : f.symm.symm = f :=
  (rfl)

@[simp]
theorem refl_trans (f : PLHomeomorph s t) : (PLHomeomorph.refl s).trans f = f :=
  (rfl)

@[simp]
theorem trans_refl (f : PLHomeomorph s t) : f.trans (PLHomeomorph.refl t) = f :=
  (rfl)

@[simp]
theorem self_trans_symm (f : PLHomeomorph s t) : f.trans f.symm = PLHomeomorph.refl s :=
  ext f.symm_apply_apply

@[simp]
theorem symm_trans_self (f : PLHomeomorph s t) : f.symm.trans f = PLHomeomorph.refl t :=
  ext f.apply_symm_apply

/-- A homeomorphism, as a piecewise-linear homeomorphism onto the transported triangulation. -/
def ofMap {N' : Type u} [TopologicalSpace N'] (s : OrderedTriangulation M) (g : M ≃ₜ N') :
    PLHomeomorph s (s.map g) where
  toHomeomorph := g
  isPLMap := isPLMap_map s g

@[simp]
theorem ofMap_toHomeomorph {N' : Type u} [TopologicalSpace N'] (s : OrderedTriangulation M)
    (g : M ≃ₜ N') : (ofMap s g).toHomeomorph = g :=
  (rfl)

end PLHomeomorph

/-! ### Products -/

section Product

variable {M' N' P' : Type u} [TopologicalSpace M'] [TopologicalSpace N'] [TopologicalSpace P']

/-- A map that, read through the triangulations, pushes barycentric coordinates forward along a
map of vertices is piecewise linear: in coordinates it is a linear map. -/
theorem isPLMap_of_mapDomain {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : s.ι → t.ι)
    (hf : ∀ y : Realization s.K, (t.e.symm (f (s.e y))).val = Finsupp.mapDomain φ y.val) :
    s.IsPLMap t f := by
  classical
  have := Fintype.ofFinite s.ι
  -- In coordinates, pushing forward along `φ` sums the weights over each fibre of `φ`.
  let A : (s.ι → ℝ) →ₗ[ℝ] (t.ι → ℝ) :=
    LinearMap.pi fun b => ∑ a ∈ Finset.univ.filter (φ · = b), LinearMap.proj a
  refine ⟨A, ?_, fun y => ?_⟩
  · exact TauCeti.isPLOn_continuousAffineMap
      (LinearMap.toContinuousLinearMap A).toContinuousAffineMap _
  · rw [hf]
    ext b
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [A, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
    simp [Finsupp.single_apply, eq_comm, Finset.sum_filter]

/-- A map that, read through the triangulations, is the realization of a simplicial map is
piecewise linear. -/
theorem isPLMap_of_realizationMap {s : OrderedTriangulation M} {t : OrderedTriangulation N}
    {f : M → N} (φ : PreAbstractSimplicialComplex.SimplicialMap s.K.toPreAbstractSimplicialComplex
      t.K.toPreAbstractSimplicialComplex)
    (hf : ∀ y : Realization s.K, f (s.e y) = t.e (φ.realizationMap y)) : s.IsPLMap t f :=
  isPLMap_of_mapDomain φ fun y => by
    rw [hf, Homeomorph.symm_apply_apply,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]

/-- The product of ordered triangulations of `M` and `N`: the ordered product of the complexes,
on the lexicographically ordered vertex type `s.ι ×ₗ t.ι`, triangulating `M × N` through Tau
Ceti's `AbstractSimplicialComplex.orderedProdRealizationHomeomorph` and the product of the two
triangulation homeomorphisms. The body is exposed so that the vertex type and the complex of
the product are these by definition. -/
@[expose] protected def prod (s : OrderedTriangulation M') (t : OrderedTriangulation N') :
    OrderedTriangulation (M' × N') where
  ι := s.ι ×ₗ t.ι
  finite_ι := inferInstanceAs (Finite (s.ι × t.ι))
  K := s.K.orderedProdLex t.K
  e := (s.K.orderedProdLexRealizationHomeomorph t.K
    (PreAbstractSimplicialComplex.finite_faces _)).trans (s.e.prodCongr t.e)

variable (s : OrderedTriangulation M') (t : OrderedTriangulation N')
  (r : OrderedTriangulation P')

theorem prod_K : (s.prod t).K = s.K.orderedProdLex t.K :=
  (rfl)

theorem prod_e : (s.prod t).e = (s.K.orderedProdLexRealizationHomeomorph t.K
    (PreAbstractSimplicialComplex.finite_faces _)).trans (s.e.prodCongr t.e) :=
  (rfl)

theorem prod_e_apply (y : Realization (s.prod t).K) :
    (s.prod t).e y = (s.e (s.K.orderedProdLexRealizationHomeomorph t.K
      (PreAbstractSimplicialComplex.finite_faces _) y).1,
      t.e (s.K.orderedProdLexRealizationHomeomorph t.K
        (PreAbstractSimplicialComplex.finite_faces _) y).2) :=
  (rfl)

/-- The first coordinate of a point of the product, read in the triangulation of `M'`, has the
first marginal of the barycentric coordinates of the point. -/
theorem symm_prod_e_fst_val (y : Realization (s.prod t).K) :
    (s.e.symm ((s.prod t).e y).1).val = Finsupp.mapDomain (fun p => (ofLex p).1) y.val := by
  rw [prod_e_apply, Homeomorph.symm_apply_apply]
  exact orderedProdLexRealizationHomeomorph_fst_val _ _ _ y

/-- The second coordinate of a point of the product, read in the triangulation of `N'`, has
the second marginal of the barycentric coordinates of the point. -/
theorem symm_prod_e_snd_val (y : Realization (s.prod t).K) :
    (t.e.symm ((s.prod t).e y).2).val = Finsupp.mapDomain (fun p => (ofLex p).2) y.val := by
  rw [prod_e_apply, Homeomorph.symm_apply_apply]
  exact orderedProdLexRealizationHomeomorph_snd_val _ _ _ y

/-- The first projection of a product of ordered triangulations is piecewise linear. -/
theorem isPLMap_fst : (s.prod t).IsPLMap s Prod.fst :=
  isPLMap_of_mapDomain _ (symm_prod_e_fst_val s t)

/-- The second projection of a product of ordered triangulations is piecewise linear. -/
theorem isPLMap_snd : (s.prod t).IsPLMap t Prod.snd :=
  isPLMap_of_mapDomain _ (symm_prod_e_snd_val s t)

end Product

/-! ### The symmetry and the associator of products -/

section ProductIso

variable {M' N' P' : Type u} [TopologicalSpace M'] [TopologicalSpace N'] [TopologicalSpace P']
  (s : OrderedTriangulation M') (t : OrderedTriangulation N') (r : OrderedTriangulation P')

/-- The symmetry `M' × N' ≃ₜ N' × M'` as a piecewise-linear homeomorphism of products of ordered
triangulations. In barycentric coordinates it is the map of vertices
`AbstractSimplicialComplex.orderedProdLexComm`, an involution that keeps the order of the
vertices of each simplex (`AbstractSimplicialComplex.monotoneOn_orderedProdLexComm`). -/
def prodComm : PLHomeomorph (s.prod t) (t.prod s) where
  toHomeomorph := Homeomorph.prodComm M' N'
  isPLMap := isPLMap_of_realizationMap (orderedProdLexComm s.K t.K) fun y => by
    have h := orderedProdLexRealizationHomeomorph_realizationMap_comm s.K t.K
      (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _) y
    -- Both sides are pairs; `prod_e_apply` holds by definition.
    exact Prod.ext (congrArg (fun p : Realization t.K × Realization s.K => t.e p.1) h).symm
      (congrArg (fun p : Realization t.K × Realization s.K => s.e p.2) h).symm

@[simp]
theorem prodComm_toHomeomorph :
    (prodComm s t).toHomeomorph = Homeomorph.prodComm M' N' :=
  (rfl)

/-- The associator `(M' × N') × P' ≃ₜ M' × (N' × P')` as a piecewise-linear homeomorphism of
products of ordered triangulations. In barycentric coordinates it is the map of vertices
`AbstractSimplicialComplex.orderedProdLexAssoc`, a bijection that keeps the order of the
vertices of each simplex (`AbstractSimplicialComplex.monotoneOn_orderedProdLexAssoc`). -/
def prodAssoc : PLHomeomorph ((s.prod t).prod r) (s.prod (t.prod r)) where
  toHomeomorph := Homeomorph.prodAssoc M' N' P'
  isPLMap := isPLMap_of_realizationMap (orderedProdLexAssoc s.K t.K r.K) fun y => by
    have : Finite (s.ι ×ₗ t.ι) := inferInstanceAs (Finite (s.ι × t.ι))
    have : Finite (t.ι ×ₗ r.ι) := inferInstanceAs (Finite (t.ι × r.ι))
    have h := orderedProdLexRealizationHomeomorph_realizationMap_assoc s.K t.K r.K
      (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _)
      (PreAbstractSimplicialComplex.finite_faces _) (PreAbstractSimplicialComplex.finite_faces _) y
    -- Both sides are triples; `prod_e_apply` holds by definition.
    exact Prod.ext (congrArg (fun p : Realization s.K × Realization t.K × Realization r.K =>
        s.e p.1) h).symm
      (Prod.ext (congrArg (fun p : Realization s.K × Realization t.K × Realization r.K =>
        t.e p.2.1) h).symm
        (congrArg (fun p : Realization s.K × Realization t.K × Realization r.K =>
          r.e p.2.2) h).symm)

@[simp]
theorem prodAssoc_toHomeomorph :
    (prodAssoc s t r).toHomeomorph = Homeomorph.prodAssoc M' N' P' :=
  (rfl)

end ProductIso

end OrderedTriangulation

end SymplecticGeometry

end
