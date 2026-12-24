/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Prod
public import SymplecticGeometry.Topology.PL.Triangulation.Restrict.Basic

/-!
# Restricting a product triangulation to a staircase product of subcomplexes

Let `s` and `t` be ordered triangulations of `M` and `N`, let `P ≤ s.K` and `Q ≤ t.K` be
subcomplexes, and let `C ⊆ M × N` be the set of points of the product triangulation `s.prod t`
supported on the staircase product `P.orderedProdLex Q`, which the restriction of `s.prod t` to
that staircase product triangulates. A point of `C` is a pair of a point of `M` supported on `P`
and a point of `N` supported on `Q`. This file shows that the map that sends a point of `C` to the
pair of its coordinates is, in barycentric coordinates, the realization of the simplicial map
that splits each vertex of the staircase product into its two coordinates.

The target is the product `s'.prod t'` of ordered triangulations `s'` of `M₁` and `t'` of `N₁`
that sit in `s` and in `t` along `P` and `Q`: their vertices embed into those of `s` (resp. `t`)
by a strictly increasing embedding `f` (resp. `g`) through which every vertex of `P` (resp. `Q`)
factors, and a set of their vertices is a face whenever its image is a face of `P`
(resp. `Q`). The map of points `F : C → M₁ × N₁` is any map whose coordinates have, pushed forward
along `f` and `g`, the barycentric coordinates of the coordinates of the point in `s` and `t`.
Restrictions `s.restrict P …`, along the inclusion of vertices, are such triangulations, with the
inclusion of the set of points supported on `P` into `M`; so is `s` itself, along the identity,
when `P` is the whole complex. The second case serves a product with a factor taken whole.

## Main definitions

* `OrderedTriangulation.restrictProdVertexEmb`: the splitting of the vertices of the restriction
  of `s.prod t` to `P.orderedProdLex Q` into pairs of vertices of `s'` and of `t'`.
* `OrderedTriangulation.restrictProdSimplicialMap`: that splitting, as a simplicial map to the
  complex of `s'.prod t'`.

## Main results

* `OrderedTriangulation.strictMono_restrictProdVertexEmb`: the splitting is strictly increasing.
* `OrderedTriangulation.restrictProdSimplicialMap_realizationMap`: the map of points `F` is the
  realization of the simplicial map.
* `OrderedTriangulation.isPLMap_of_restrictProd`, `OrderedTriangulation.restrictProd_e_symm_val`:
  that map of points is piecewise linear, and in barycentric coordinates it pushes the weights
  forward along the splitting of vertices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u v

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  (s : OrderedTriangulation M) (t : OrderedTriangulation N)
  {P : PreAbstractSimplicialComplex s.ι} {Q : PreAbstractSimplicialComplex t.ι}
  (hPQ : P.orderedProdLex Q ≤ (s.prod t).K.toPreAbstractSimplicialComplex)
  {C : Set (M × N)}
  (hC : C = (s.prod t).e '' realizationPolyhedron (s.prod t).K (P.orderedProdLex Q))
  {M₁ N₁ : Type*} [TopologicalSpace M₁] [TopologicalSpace N₁]
  {s' : OrderedTriangulation M₁} {t' : OrderedTriangulation N₁}
  (f : s'.ι ↪ s.ι) (g : t'.ι ↪ t.ι) (f' : P.vertices → s'.ι) (g' : Q.vertices → t'.ι)
  (hff' : ∀ a, f (f' a) = a) (hgg' : ∀ b, g (g' b) = b)

/-- The splitting of the vertices of the restriction of `s.prod t` to the staircase product
`P.orderedProdLex Q` into pairs of vertices of `s'` and of `t'`: a vertex `(a, b)` goes to
`(f' a, g' b)`, where `f'` and `g'` lift the vertices of `P` and of `Q` along the embeddings of
vertices `f : s'.ι ↪ s.ι` and `g : t'.ι ↪ t.ι`. -/
def restrictProdVertexEmb :
    ((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).ι ↪ (s'.prod t').ι where
  toFun v :=
    have hv := singleton_mem_orderedProdLex_iff.mp (mem_vertices.mp v.property)
    toLex (f' ⟨(ofLex v.val).1, mem_vertices.mpr hv.1⟩,
      g' ⟨(ofLex v.val).2, mem_vertices.mpr hv.2⟩)
  -- The images of the two coordinates under `f` and `g` are the coordinates of the vertex.
  inj' _ _ h := Subtype.val_injective (ofLex.injective (Prod.ext
    ((hff' _).symm.trans ((congrArg (fun p => f (ofLex p).1) h).trans (hff' _)))
    ((hgg' _).symm.trans ((congrArg (fun p => g (ofLex p).2) h).trans (hgg' _)))))

/-- The splitting of the vertices of the restriction of `s.prod t` to `P.orderedProdLex Q` sends
a vertex to a pair whose first coordinate maps under `f` to the first coordinate of the
vertex. -/
@[simp]
theorem restrictProdVertexEmb_apply_fst
    (v : ((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).ι) :
    f (ofLex (restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg' v)).1 = (ofLex v.val).1 :=
  hff' _

/-- The splitting of the vertices of the restriction of `s.prod t` to `P.orderedProdLex Q` sends
a vertex to a pair whose second coordinate maps under `g` to the second coordinate of the
vertex. -/
@[simp]
theorem restrictProdVertexEmb_apply_snd
    (v : ((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).ι) :
    g (ofLex (restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg' v)).2 = (ofLex v.val).2 :=
  hgg' _

/-- Followed by `Prod.map f g`, the splitting of the vertices of the restriction of `s.prod t` to
`P.orderedProdLex Q` is the inclusion of these vertices into `s.ι × t.ι`. -/
theorem prodMap_restrictProdVertexEmb
    (v : ((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).ι) :
    Prod.map f g (ofLex (restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg' v)) = ofLex v.val :=
  Prod.ext (hff' _) (hgg' _)

variable {f g}

/-- For strictly increasing embeddings of vertices `f` and `g`, the splitting of the vertices of the
restriction of `s.prod t` to `P.orderedProdLex Q` is strictly increasing for the lexicographic
orders. -/
theorem strictMono_restrictProdVertexEmb (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg') := by
  -- Through `Prod.map f g`, the split vertices are the vertices themselves.
  have e : ∀ v, (f.prodMap g).congr toLex toLex
      (restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg' v) = v.val := fun v =>
    congrArg toLex (prodMap_restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg' v)
  intro v w h
  exact (Function.Embedding.strictMono_congr_toLex_prodMap hf hg).lt_iff_lt.mp
    ((e v).trans_lt ((show v.val < w.val from h).trans_eq (e w).symm))

variable (f g)

/-- The splitting of the vertices of the restriction of `s.prod t` to `P.orderedProdLex Q`, as a
simplicial map to the complex of `s'.prod t'`, for strictly increasing embeddings of vertices
`f` and `g` such that a set of vertices of `s'` (resp. `t'`) whose image is a face of `P`
(resp. `Q`) is a face of `s'` (resp. `t'`). -/
def restrictProdSimplicialMap (hf : StrictMono f) (hg : StrictMono g)
    (hK : ∀ σ : Finset s'.ι, σ.map f ∈ P → σ ∈ s'.K)
    (hL : ∀ σ : Finset t'.ι, σ.map g ∈ Q → σ ∈ t'.K) :
    SimplicialMap
      ((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).K.toPreAbstractSimplicialComplex
      (s'.prod t').K.toPreAbstractSimplicialComplex where
  toFun := restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg'
  map_face' σ hσ := by
    have hσ' := PreAbstractSimplicialComplex.mem_orderedProd_iff.mp
      (PreAbstractSimplicialComplex.mem_orderedProdLex_iff.mp
        ((s.prod t).mem_restrict_K_iff hPQ hC σ |>.mp hσ))
    set φ := restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg'
    -- Read back through `Prod.map f g`, the split vertices of `σ` are its vertices. The vertex
    -- type of `s'.prod t'` is a product only up to unfolding, which `rw` does not see through,
    -- so the images are composed in term mode.
    have key : ((σ.image φ).image ofLex).image (Prod.map f g) =
        (σ.map (Function.Embedding.subtype _)).image ofLex :=
      Finset.image_image.trans (Finset.image_image.trans ((Finset.image_congr fun v _ =>
        prodMap_restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg' v).trans
          (Finset.image_image.symm.trans
            (congrArg _ (Finset.map_eq_image (Function.Embedding.subtype _) σ).symm))))
    rw [prod_K, AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_orderedProdLex_iff,
      PreAbstractSimplicialComplex.mem_orderedProd_iff]
    refine ⟨hK _ ?_, hL _ ?_, ?_⟩
    · refine (congrArg (· ∈ P) ?_).mpr hσ'.1
      exact (Finset.map_eq_image _ _).trans (Finset.image_image.trans
        ((Finset.image_image (f := Prod.map f g) (g := Prod.fst)).symm.trans
          (congrArg (Finset.image Prod.fst) key)))
    · refine (congrArg (· ∈ Q) ?_).mpr hσ'.2.1
      exact (Finset.map_eq_image _ _).trans (Finset.image_image.trans
        ((Finset.image_image (f := Prod.map f g) (g := Prod.snd)).symm.trans
          (congrArg (Finset.image Prod.snd) key)))
    · -- `Prod.map f g` is injective and reflects the order, so the chain condition carries over.
      intro p hp q hq hpq
      have hmem : ∀ r ∈ (σ.image φ).image ofLex,
          Prod.map f g r ∈ (σ.map (Function.Embedding.subtype _)).image ofLex := fun r hr =>
        key ▸ Finset.mem_image_of_mem _ hr
      have hne : Prod.map f g p ≠ Prod.map f g q := fun h => hpq
        ((hf.injective.prodMap hg.injective) h)
      rcases hσ'.2.2 (hmem p hp) (hmem q hq) hne with h | h
      · exact Or.inl (Prod.mk_le_mk.mpr ⟨hf.le_iff_le.mp h.1, hg.le_iff_le.mp h.2⟩)
      · exact Or.inr (Prod.mk_le_mk.mpr ⟨hf.le_iff_le.mp h.1, hg.le_iff_le.mp h.2⟩)

variable {f g}

/-- **The restriction of a product triangulation to a staircase product.** Let `F : C → M₁ × N₁`
be a map whose two coordinates, read in `s'` and in `t'` and pushed forward along `f` and `g`,
have the barycentric coordinates of the two coordinates of the point, read in `s` and in `t`.
Read through the triangulations, `F` is the realization of `restrictProdSimplicialMap`. -/
theorem restrictProdSimplicialMap_realizationMap (hf : StrictMono f) (hg : StrictMono g)
    (hK : ∀ σ : Finset s'.ι, σ.map f ∈ P → σ ∈ s'.K)
    (hL : ∀ σ : Finset t'.ι, σ.map g ∈ Q → σ ∈ t'.K) {F : C → M₁ × N₁}
    (hF₁ : ∀ x, Finsupp.mapDomain f (s'.e.symm (F x).1).val = (s.e.symm x.val.1).val)
    (hF₂ : ∀ x, Finsupp.mapDomain g (t'.e.symm (F x).2).val = (t.e.symm x.val.2).val)
    (y : Realization ((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).K) :
    F (((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).e y) =
      (s'.prod t').e
        ((restrictProdSimplicialMap s t hPQ hC f g f' g' hff' hgg' hf hg hK hL).realizationMap
          y) := by
  refine Prod.ext (s'.e.symm.injective (Subtype.ext (Finsupp.mapDomain_injective hf.injective
    ?_))) (t'.e.symm.injective (Subtype.ext (Finsupp.mapDomain_injective hg.injective ?_)))
  · rw [hF₁, prod_e_symm_fst_val s t, symm_restrict_e_val, symm_prod_e_fst_val,
      SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    -- The vertex type of the restriction is a subtype only up to unfolding, which `rw` does not
    -- see through, so the last composite is formed in term mode.
    exact Finsupp.mapDomain_comp.symm.trans (congrArg (Finsupp.mapDomain · _) (funext fun v =>
      (restrictProdVertexEmb_apply_fst s t hPQ hC f g f' g' hff' hgg' v).symm))
  · rw [hF₂, prod_e_symm_snd_val s t, symm_restrict_e_val, symm_prod_e_snd_val,
      SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_comp.symm.trans (congrArg (Finsupp.mapDomain · _) (funext fun v =>
      (restrictProdVertexEmb_apply_snd s t hPQ hC f g f' g' hff' hgg' v).symm))

include hff' hgg' in
/-- A map `F : C → M₁ × N₁` as in `restrictProdSimplicialMap_realizationMap`, such as the map that
sends a point of `C` to the pair of its coordinates, is piecewise linear from the restriction of
`s.prod t` to `P.orderedProdLex Q` to `s'.prod t'`. -/
theorem isPLMap_of_restrictProd (hf : StrictMono f) (hg : StrictMono g)
    (hK : ∀ σ : Finset s'.ι, σ.map f ∈ P → σ ∈ s'.K)
    (hL : ∀ σ : Finset t'.ι, σ.map g ∈ Q → σ ∈ t'.K) {F : C → M₁ × N₁}
    (hF₁ : ∀ x, Finsupp.mapDomain f (s'.e.symm (F x).1).val = (s.e.symm x.val.1).val)
    (hF₂ : ∀ x, Finsupp.mapDomain g (t'.e.symm (F x).2).val = (t.e.symm x.val.2).val) :
    ((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).IsPLMap (s'.prod t') F :=
  isPLMap_of_realizationMap _
    (restrictProdSimplicialMap_realizationMap s t hPQ hC f' g' hff' hgg' hf hg hK hL hF₁ hF₂)

/-- In barycentric coordinates, a map `F : C → M₁ × N₁` as in
`restrictProdSimplicialMap_realizationMap`, such as the map that sends a point of `C` to the pair
of its coordinates, pushes the weights of the restriction of `s.prod t` to `P.orderedProdLex Q`
forward along the splitting of vertices `restrictProdVertexEmb`. -/
theorem restrictProd_e_symm_val (hf : StrictMono f) (hg : StrictMono g)
    (hK : ∀ σ : Finset s'.ι, σ.map f ∈ P → σ ∈ s'.K)
    (hL : ∀ σ : Finset t'.ι, σ.map g ∈ Q → σ ∈ t'.K) {F : C → M₁ × N₁}
    (hF₁ : ∀ x, Finsupp.mapDomain f (s'.e.symm (F x).1).val = (s.e.symm x.val.1).val)
    (hF₂ : ∀ x, Finsupp.mapDomain g (t'.e.symm (F x).2).val = (t.e.symm x.val.2).val)
    (x : C) :
    ((s'.prod t').e.symm (F x)).val =
      Finsupp.mapDomain (restrictProdVertexEmb s t hPQ hC f g f' g' hff' hgg')
        (((s.prod t).restrict (P.orderedProdLex Q) hPQ C hC).e.symm x).val :=
  e_symm_val_of_realizationMap _
    (restrictProdSimplicialMap_realizationMap s t hPQ hC f' g' hff' hgg' hf hg hK hL hF₁ hF₂) x

end OrderedTriangulation

end SymplecticGeometry

end
