/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import SymplecticGeometry.Analysis.Convex.Combination
import SymplecticGeometry.Analysis.Convex.Intrinsic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Glue
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map

/-!
# Triangulating a prism with given ends

Let `K` be a finite geometric simplicial complex in a finite-dimensional real normed space `E`,
and let `L₀` and `L₁` be finite subdivisions of `K`. The prism `|K| × [0,1]` in `E × ℝ` has a
finite triangulation whose simplices each lie in a prism `convexHull σ × [0,1]` over a face `σ`
of `K`, and which restricts to the copy of `L₀` at height `0` and to the copy of `L₁` at
height `1` (`Geometry.SimplicialComplex.exists_prism_extending`).

The copy of a complex at height `c` is its image under `x ↦ (x, c)`
(`Geometry.SimplicialComplex.atLevel`), which is Tau Ceti's `Geometry.SimplicialComplex.map`
along that map (`Geometry.SimplicialComplex.atLevel_eq_map`), so Tau Ceti's API for `map`
applies to it. In particular a subdivision of `K` gives a subdivision of its copy
(`Geometry.SimplicialComplex.IsSubdivision.atLevel`).

The proof follows Tau Ceti's `Geometry.SimplicialComplex.IsSubdivision.exists_extension`, with
the prisms over the faces of `K` as the cells to attach and the two ends as the prescribed
complex: both feed Tau Ceti's relative subdivision of a family of compact convex cells,
`Geometry.SimplicialComplex.exists_subdivision_extending`. The intrinsic interior of a prism is
the open simplex of its base times `(0,1)`, so distinct prisms have disjoint intrinsic
interiors (Tau Ceti's `Geometry.SimplicialComplex.pairwise_disjoint_intrinsicInterior`), and the
intrinsic frontier of a prism lies in its two ends and the prisms over the proper faces of its
base (`IsClosed.intrinsicFrontier_prod_eq` and Tau Ceti's
`Geometry.SimplicialComplex.intrinsicFrontier_convexHull_subset_iUnion`).

## Main definitions

* `Geometry.SimplicialComplex.atLevel K c`: the copy of `K` at height `c` in `E × 𝕜`.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.space_restrict_atLevel`: the copy at height `c` of a
  subdivision of `K` covers the copy of each closed simplex of `K` there.
* `Geometry.SimplicialComplex.exists_prism_extending`: a finite triangulation of `|K| × [0,1]`,
  subordinate to the prisms over the faces of `K`, with prescribed subdivisions of `K` at both
  ends.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Set

section AtLevel

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

namespace Geometry.SimplicialComplex

variable {K L : SimplicialComplex 𝕜 E} {c : 𝕜} {t : Finset (E × 𝕜)}

/-- The copy of a geometric simplicial complex `K` in `E` at height `c` in `E × 𝕜`: its faces are
the images of the faces of `K` under `x ↦ (x, c)`. -/
noncomputable def atLevel (K : SimplicialComplex 𝕜 E) (c : 𝕜) : SimplicialComplex 𝕜 (E × 𝕜) :=
  K.map (fun x => (x, c)) (Prod.mk_left_injective c).injOn fun _ _ =>
    ⟨(AffineMap.id 𝕜 E).prod (AffineMap.const 𝕜 E c), fun x _ => by simp⟩

theorem atLevel_eq_map (K : SimplicialComplex 𝕜 E) (c : 𝕜) :
    K.atLevel c = K.map (fun x => (x, c)) (Prod.mk_left_injective c).injOn fun _ _ =>
      ⟨(AffineMap.id 𝕜 E).prod (AffineMap.const 𝕜 E c), fun x _ => by simp⟩ :=
  (rfl)

theorem mem_atLevel_faces :
    t ∈ (K.atLevel c).faces ↔ ∃ s ∈ K.faces, (fun x => (x, c)) '' (s : Set E) = t := by
  rw [atLevel_eq_map]
  exact mem_map_faces

/-- A finite set `σ` is a face of `K` exactly when its copy at height `c` is a face of the copy
of `K` there. -/
@[simp]
theorem map_sectL_mem_atLevel_faces_iff {σ : Finset E} :
    σ.map (Function.Embedding.sectL E c) ∈ (K.atLevel c).faces ↔ σ ∈ K.faces := by
  rw [mem_atLevel_faces]
  refine ⟨fun ⟨τ, hτ, hτσ⟩ => ?_, fun hσ => ⟨σ, hσ, by simp⟩⟩
  rw [Finset.coe_map] at hτσ
  rwa [← Finset.coe_inj.mp ((Prod.mk_left_injective c).image_injective hτσ)]

/-- The point `(v, c)` is a vertex of the copy of `K` at height `c` exactly when `v` is a vertex
of `K`. -/
@[simp]
theorem mk_mem_atLevel_vertices_iff {v : E} :
    (v, c) ∈ (K.atLevel c).vertices ↔ v ∈ K.vertices := by
  rw [mem_vertices, mem_vertices, ← map_sectL_mem_atLevel_faces_iff (K := K), Finset.map_singleton,
    Function.Embedding.sectL_apply]

/-- If the faces of a complex `Q` in `E × 𝕜` that lie at height `c` form the copy of `K` there,
a finite set `σ` is a face of `K` exactly when its copy at height `c` is a face of `Q`. -/
theorem map_sectL_mem_faces_iff_of_restrict_eq_atLevel {Q : SimplicialComplex 𝕜 (E × 𝕜)}
    (h : Q.restrict {p | p.2 = c} = K.atLevel c) {σ : Finset E} :
    σ.map (Function.Embedding.sectL E c) ∈ Q.faces ↔ σ ∈ K.faces := by
  rw [← map_sectL_mem_atLevel_faces_iff (K := K), ← h, mem_restrict_faces]
  simp [Set.subset_def]

/-- If the faces of a complex `Q` in `E × 𝕜` that lie at height `c` form the copy of `K` there,
the point `(v, c)` is a vertex of `Q` exactly when `v` is a vertex of `K`. -/
theorem mk_mem_vertices_iff_of_restrict_eq_atLevel {Q : SimplicialComplex 𝕜 (E × 𝕜)}
    (h : Q.restrict {p | p.2 = c} = K.atLevel c) {v : E} :
    (v, c) ∈ Q.vertices ↔ v ∈ K.vertices := by
  rw [← mk_mem_atLevel_vertices_iff (K := K), ← h, mem_vertices, mem_vertices, mem_restrict_faces]
  simp

theorem image_mem_atLevel_faces [DecidableEq E] [DecidableEq 𝕜] {s : Finset E}
    (hs : s ∈ K.faces) : s.image (fun x => (x, c)) ∈ (K.atLevel c).faces := by
  rw [atLevel_eq_map]
  exact image_mem_map_faces hs

@[simp]
theorem space_atLevel : (K.atLevel c).space = K.space ×ˢ {c} := by
  rw [atLevel_eq_map]
  exact space_map.trans prod_singleton.symm

theorem finite_faces_atLevel_iff : (K.atLevel c).faces.Finite ↔ K.faces.Finite := by
  rw [atLevel_eq_map]
  exact finite_faces_map_iff

/-- The copy of a subdivision of `K` at height `c` subdivides the copy of `K` there. -/
theorem IsSubdivision.atLevel (h : L.IsSubdivision K) :
    (L.atLevel c).IsSubdivision (K.atLevel c) := by
  rw [atLevel_eq_map, atLevel_eq_map]
  exact h.map

/-- Let `L` subdivide `K`, and `σ` be a face of `K`. The simplices of the copy of `L` at height
`c` with their vertices in the copy of the closed simplex `σ` cover that copy. -/
theorem IsSubdivision.space_restrict_atLevel (h : L.IsSubdivision K) {σ : Finset E}
    (hσ : σ ∈ K.faces) :
    ((L.atLevel c).restrict (convexHull 𝕜 (σ : Set E) ×ˢ {c})).space =
      convexHull 𝕜 (σ : Set E) ×ˢ {c} := by
  classical
  have := h.atLevel.space_restrict (image_mem_atLevel_faces (c := c) hσ)
  rwa [Finset.coe_image, convexHull_image_prodMk_left] at this

end Geometry.SimplicialComplex

end AtLevel

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Triangulating a prism with given ends.** Let `K` be a finite geometric simplicial complex
in a finite-dimensional real normed space `E`, and `L₀`, `L₁` finite subdivisions of `K`. Then
there is a finite geometric simplicial complex `P` in `E × ℝ` with `|P| = |K| × [0,1]`, each
simplex of which lies in the prism `convexHull σ × [0,1]` over a face `σ` of `K`, whose faces
with all their vertices at height `0` are those of the copy of `L₀` there, and whose faces with
all their vertices at height `1` are those of the copy of `L₁` there. -/
theorem exists_prism_extending {K L₀ L₁ : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (h₀ : L₀.IsSubdivision K) (h₁ : L₁.IsSubdivision K) (hL₀ : L₀.faces.Finite)
    (hL₁ : L₁.faces.Finite) :
    ∃ P : SimplicialComplex ℝ (E × ℝ), P.faces.Finite ∧ P.space = K.space ×ˢ Icc 0 1 ∧
      (∀ s ∈ P.faces, ∃ σ ∈ K.faces,
        convexHull ℝ (s : Set (E × ℝ)) ⊆ convexHull ℝ (σ : Set E) ×ˢ Icc 0 1) ∧
      P.restrict {p | p.2 = 0} = L₀.atLevel 0 ∧ P.restrict {p | p.2 = 1} = L₁.atLevel 1 := by
  classical
  have := hK.to_subtype
  -- The prescribed complex `L`: the copies of `L₀` at height `0` and of `L₁` at height `1`,
  -- glued. They lie in disjoint hyperplanes, so their simplices meet properly.
  let A : Bool → SimplicialComplex ℝ (E × ℝ) := fun b => bif b then L₁.atLevel 1 else L₀.atLevel 0
  have hAlev : ∀ b, (A b).space ⊆ {p | p.2 = bif b then 1 else 0} := by
    rintro (_ | _) p hp <;>
      simp only [A, Bool.cond_false, Bool.cond_true, space_atLevel] at hp ⊢ <;>
      exact hp.2
  have hglue : ∀ i j, ∀ ⦃s t : Finset (E × ℝ)⦄, s ∈ (A i).faces → t ∈ (A j).faces →
      convexHull ℝ ↑s ∩ convexHull ℝ ↑t ⊆ convexHull ℝ (s ∩ t : Set (E × ℝ)) := by
    intro i j s t hs ht
    by_cases hij : i = j
    · subst hij
      exact (A i).inter_subset_convexHull hs ht
    · rintro p ⟨hps, hpt⟩
      have h1 := hAlev i (convexHull_subset_space hs hps)
      have h2 := hAlev j (convexHull_subset_space ht hpt)
      cases i <;> cases j <;> simp_all
  let L := glue A hglue
  have hLspace : L.space = K.space ×ˢ {0, 1} := by
    ext ⟨x, t⟩
    simp only [L, space_glue, mem_iUnion, Bool.exists_bool, A, Bool.cond_false, Bool.cond_true,
      space_atLevel, h₀.space_eq, h₁.space_eq, mem_prod, mem_singleton_iff, mem_insert_iff]
    tauto
  have hLfin : L.faces.Finite :=
    finite_faces_glue hglue (by rintro (_ | _) <;> exact finite_faces_atLevel_iff.2 ‹_›)
  -- The cells to attach: the prisms over the faces of `K`.
  let P : K.faces → Set (E × ℝ) := fun σ => convexHull ℝ ((σ : Finset E) : Set E) ×ˢ Icc 0 1
  have hPv : ∀ σ, Convex ℝ (P σ) := fun σ => (convex_convexHull ℝ _).prod (convex_Icc 0 1)
  have hPri : ∀ σ, intrinsicInterior ℝ (P σ) =
      intrinsicInterior ℝ (convexHull ℝ ((σ : Finset E) : Set E)) ×ˢ Ioo 0 1 := by
    intro σ
    rw [intrinsicInterior_prod_eq, TauCeti.intrinsicInterior_Icc zero_lt_one]
  choose q hq using fun σ : K.faces => (convexHull_nonempty_iff.2
    (Finset.coe_nonempty.2 (nonempty_of_mem_faces σ.property))).intrinsicInterior
    (convex_convexHull ℝ _)
  -- Each simplex of `L` lies in a prism.
  have hLP : ∀ s ∈ L.faces, ∃ σ ∈ K.faces,
      (s : Set (E × ℝ)) ⊆ convexHull ℝ (σ : Set E) ×ˢ Icc 0 1 := by
    intro s hs
    obtain ⟨b, hb⟩ := (mem_glue_faces hglue).1 hs
    have key : ∀ {L' : SimplicialComplex ℝ E} {c : ℝ}, L'.IsSubdivision K → c ∈ Icc (0 : ℝ) 1 →
        s ∈ (L'.atLevel c).faces → ∃ σ ∈ K.faces,
          (s : Set (E × ℝ)) ⊆ convexHull ℝ (σ : Set E) ×ˢ Icc 0 1 := by
      intro L' c h hc hs
      obtain ⟨u, hu, hus⟩ := mem_atLevel_faces.1 hs
      obtain ⟨σ, hσ, huσ⟩ := h.exists_convexHull_subset hu
      refine ⟨σ, hσ, hus ▸ (subset_convexHull ℝ _).trans ?_⟩
      rw [convexHull_image_prodMk_left]
      exact prod_mono huσ (singleton_subset_iff.2 hc)
    cases b
    · exact key h₀ (by simp) hb
    · exact key h₁ (by simp) hb
  obtain ⟨M, hML, hMs, hMP, hMf⟩ := exists_subdivision_extending L P
    (fun σ => ((σ : Finset E).finite_toSet.isCompact_convexHull ℝ).prod isCompact_Icc) hPv
    (fun σ => (q σ, 1 / 2)) (fun σ => by rw [hPri]; exact ⟨hq σ, by norm_num, by norm_num⟩)
    (locallyFinite_of_finite P)
    -- distinct prisms have disjoint intrinsic interiors
    (fun σ τ hστ => by
      dsimp only
      rw [hPri, hPri]
      exact (pairwise_disjoint_intrinsicInterior K hστ).set_prod_left _ _)
    -- the intrinsic frontier of a prism lies in its ends, which are in `|L|`, and in the prisms
    -- over the proper faces of its base
    (fun σ => by
      rw [((σ : Finset E).finite_toSet.isClosed_convexHull ℝ).intrinsicFrontier_prod_eq
        isClosed_Icc, intrinsicFrontier_Icc zero_lt_one]
      rintro ⟨x, t⟩ (⟨hxf, ht⟩ | ⟨hx, ht⟩)
      · obtain ⟨τ, hτ, hτ'⟩ :=
          mem_iUnion₂.1 (intrinsicFrontier_convexHull_subset_iUnion σ.property hxf)
        obtain ⟨⟨hne, hτσ⟩, hxτ⟩ := mem_iUnion.1 hτ'
        exact Or.inr (mem_iUnion₂.2 ⟨⟨τ, hτ⟩, ⟨fun h => hne (congrArg Subtype.val h),
          prod_mono hτσ subset_rfl⟩, ⟨hxτ, ht⟩⟩)
      · rw [hLspace]
        exact Or.inl ⟨convexHull_subset_space σ.property hx, ht⟩)
    -- the part of `|L|` in a prism, its two ends, is covered by the simplices of `L` there
    (fun σ => by
      rintro ⟨x, t⟩ ⟨⟨hx, -⟩, hxL⟩
      rw [hLspace] at hxL
      have key : ∀ {L' : SimplicialComplex ℝ E} {c : ℝ}, L'.IsSubdivision K → L'.atLevel c ≤ L →
          c ∈ Icc (0 : ℝ) 1 →
          convexHull ℝ ((σ : Finset E) : Set E) ×ˢ {c} ⊆ (L.restrict (P σ)).space :=
        fun h hle hc => (h.space_restrict_atLevel σ.property).symm.subset.trans
          (space_mono fun _ hs => mem_restrict_faces.2 ⟨hle (mem_restrict_faces.1 hs).1,
            (mem_restrict_faces.1 hs).2.trans (prod_mono subset_rfl (singleton_subset_iff.2 hc))⟩)
      rcases hxL.2 with rfl | rfl
      · exact key h₀ (le_glue hglue false) (by simp) ⟨hx, rfl⟩
      · exact key h₁ (le_glue hglue true) (by simp) ⟨hx, rfl⟩)
    -- the intrinsic interior of a prism misses both ends
    (fun σ => by
      rw [hPri, hLspace]
      exact disjoint_prod.2 (Or.inr (by simp)))
    (fun σ => hLfin.subset fun _ hs => (mem_restrict_faces.1 hs).1)
  have hMspace : M.space = K.space ×ˢ Icc 0 1 := by
    rw [hMs, hLspace]
    have hU : (⋃ σ, P σ) = K.space ×ˢ Icc 0 1 := by
      simp only [P, ← iUnion_prod_const]
      congr 1
      rw [space, biUnion_eq_iUnion]
    rw [hU]
    exact union_eq_right.2 (prod_mono subset_rfl (by simp [insert_subset_iff]))
  have hMface : ∀ s ∈ M.faces, ∃ σ : K.faces, (s : Set (E × ℝ)) ⊆ P σ := by
    intro s hs
    rcases hMf s hs with hs | ⟨σ, -, h⟩
    · obtain ⟨σ, hσ, h⟩ := hLP s hs
      exact ⟨⟨σ, hσ⟩, h⟩
    · exact ⟨σ, h⟩
  -- Since `M` restricts to `L` on `|L|`, its two ends are those of `L`.
  have hlevel : ∀ {L' : SimplicialComplex ℝ E} {c : ℝ} (b : Bool),
      A b = L'.atLevel c → (bif b then (1 : ℝ) else 0) = c →
      M.restrict {p | p.2 = c} = L'.atLevel c := by
    intro L' c b hA hc
    rw [restrict_eq_restrict_of_space_inter_subset hML]
    · ext s
      rw [mem_restrict_faces, ← hA]
      refine ⟨fun ⟨hs, hsc⟩ => ?_, fun hs => ⟨le_glue hglue b hs, ?_⟩⟩
      · obtain ⟨b', hb'⟩ := (mem_glue_faces hglue).1 hs
        obtain ⟨p, hp⟩ := nonempty_of_mem_faces hs
        have h1 := hAlev b' ((A b').subset_space hb' hp)
        have h2 := hsc hp
        have hbb : b' = b := by
          simp only [mem_ofPred_eq] at h1 h2
          rw [← hc] at h2
          revert h1 h2
          cases b <;> cases b' <;> intro h1 h2 <;> simp_all
        exact hbb ▸ hb'
      · intro p hp
        have := hAlev b ((A b).subset_space hs hp)
        exact hc ▸ this
    · rintro ⟨x, t⟩ ⟨hxM, rfl⟩
      rw [hMspace] at hxM
      rw [hLspace]
      refine ⟨hxM.1, ?_⟩
      cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hc <;> subst hc <;> simp
  refine ⟨M, ?_, hMspace, fun s hs => ?_, hlevel false rfl rfl, hlevel true rfl rfl⟩
  · refine (finite_iUnion fun σ => (hMP σ).2).subset fun s hs => ?_
    obtain ⟨σ, h⟩ := hMface s hs
    exact mem_iUnion.2 ⟨σ, mem_restrict_faces.2 ⟨hs, h⟩⟩
  · obtain ⟨σ, h⟩ := hMface s hs
    exact ⟨σ, σ.property, convexHull_min h (hPv σ)⟩

end Geometry.SimplicialComplex

end
