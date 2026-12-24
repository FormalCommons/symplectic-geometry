/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Map
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Triangulating a prism with given ends

Let `K` be a finite geometric simplicial complex in a finite-dimensional real normed space `E`,
and let `L₀` and `L₁` be finite subdivisions of `K`. The prism `|K| × [0,1]` in `E × ℝ` has a
finite triangulation whose simplices each lie in a prism `convexHull σ × [0,1]` over a face `σ`
of `K`, and which restricts to the copy of `L₀` at height `0` and to the copy of `L₁` at
height `1` (`Geometry.SimplicialComplex.exists_prism_extending`).

The copy of a complex at height `c` is its image under `x ↦ (x, c)`
(`Geometry.SimplicialComplex.atLevel`), built with Tau Ceti's
`Geometry.SimplicialComplex.map`.

The proof applies Tau Ceti's relative subdivision of a family of compact convex cells,
`Geometry.SimplicialComplex.exists_subdivision_extending`, to the prisms over the faces of `K`,
with the two ends as the prescribed complex. The intrinsic interior of a prism is the open
simplex of its base times `(0,1)`, so distinct prisms have disjoint intrinsic interiors (Tau
Ceti's `Geometry.SimplicialComplex.pairwise_disjoint_intrinsicInterior`), and the intrinsic
frontier of a prism lies in its two ends and the prisms over the proper faces of its base (Tau
Ceti's `Geometry.SimplicialComplex.intrinsicFrontier_convexHull_subset_iUnion`). The prisms are
then coned off in order of dimension.

## Main definitions

* `Geometry.SimplicialComplex.atLevel K c`: the copy of `K` at height `c` in `E × 𝕜`.

## Main results

* `Geometry.SimplicialComplex.exists_prism_extending`: a finite triangulation of `|K| × [0,1]`,
  subordinate to the prisms over the faces of `K`, with prescribed subdivisions of `K` at both
  ends.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Set

namespace Geometry.SimplicialComplex

section AtLevel

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} {c : 𝕜} {t : Finset (E × 𝕜)}

/-- The copy of a geometric simplicial complex `K` in `E` at height `c` in `E × 𝕜`: its faces are
the images of the faces of `K` under `x ↦ (x, c)`. -/
noncomputable def atLevel (K : SimplicialComplex 𝕜 E) (c : 𝕜) : SimplicialComplex 𝕜 (E × 𝕜) :=
  K.map (fun x => (x, c)) (Prod.mk_left_injective c).injOn fun _ _ =>
    ⟨(AffineMap.id 𝕜 E).prod (AffineMap.const 𝕜 E c), fun x _ => by simp⟩

theorem mem_atLevel_faces :
    t ∈ (K.atLevel c).faces ↔ ∃ s ∈ K.faces, (fun x => (x, c)) '' (s : Set E) = t := by
  unfold atLevel
  exact mem_map_faces

theorem image_mem_atLevel_faces [DecidableEq E] [DecidableEq 𝕜] {s : Finset E}
    (hs : s ∈ K.faces) : s.image (fun x => (x, c)) ∈ (K.atLevel c).faces := by
  unfold atLevel
  exact image_mem_map_faces hs

@[simp]
theorem space_atLevel : (K.atLevel c).space = K.space ×ˢ {c} := by
  unfold atLevel
  exact space_map.trans prod_singleton.symm

theorem finite_faces_atLevel_iff : (K.atLevel c).faces.Finite ↔ K.faces.Finite := by
  unfold atLevel
  exact finite_faces_map_iff

end AtLevel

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
  -- the two ends, glued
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
      revert hij h1 h2
      cases i <;> cases j <;> simp_all
  let L := glue A hglue
  have hLspace : L.space = K.space ×ˢ {0} ∪ K.space ×ˢ {1} := by
    ext p
    simp only [L, space_glue, mem_iUnion, Bool.exists_bool, A, Bool.cond_false, Bool.cond_true,
      space_atLevel, h₀.space_eq, h₁.space_eq, mem_union]
  have hLfin : L.faces.Finite := by
    refine (finite_iUnion fun b => ?_).subset fun s hs => mem_iUnion.2 ((mem_glue_faces hglue).1 hs)
    cases b
    · exact finite_faces_atLevel_iff.2 hL₀
    · exact finite_faces_atLevel_iff.2 hL₁
  -- the prisms over the faces of `K`
  let P : K.faces → Set (E × ℝ) := fun σ => convexHull ℝ ((σ : Finset E) : Set E) ×ˢ Icc 0 1
  have hPv : ∀ σ, Convex ℝ (P σ) := fun σ => (convex_convexHull ℝ _).prod (convex_Icc 0 1)
  have hPri : ∀ σ, intrinsicInterior ℝ (P σ) =
      intrinsicInterior ℝ (convexHull ℝ ((σ : Finset E) : Set E)) ×ˢ Ioo 0 1 := by
    intro σ
    rw [intrinsicInterior_prod_eq, TauCeti.intrinsicInterior_Icc zero_lt_one]
  choose q hq using fun σ : K.faces => (convexHull_nonempty_iff.2
    (Finset.coe_nonempty.2 (nonempty_of_mem_faces σ.property))).intrinsicInterior
    (convex_convexHull ℝ _)
  have hLP : ∀ s ∈ L.faces, ∃ σ ∈ K.faces,
      (s : Set (E × ℝ)) ⊆ convexHull ℝ (σ : Set E) ×ˢ Icc 0 1 := by
    intro s hs
    obtain ⟨b, hb⟩ := (mem_glue_faces hglue).1 hs
    have key : ∀ {L' : SimplicialComplex ℝ E} {c : ℝ}, L'.IsSubdivision K → c ∈ Icc (0 : ℝ) 1 →
        s ∈ (L'.atLevel c).faces → ∃ σ ∈ K.faces,
          (s : Set (E × ℝ)) ⊆ convexHull ℝ (σ : Set E) ×ˢ Icc 0 1 := by
      intro L' c h hc hs
      obtain ⟨u, hu, hus⟩ := mem_atLevel_faces.1 hs
      rw [← hus]
      obtain ⟨σ, hσ, huσ⟩ := h.exists_convexHull_subset hu
      refine ⟨σ, hσ, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨huσ (subset_convexHull ℝ _ hx), hc⟩
    cases b
    · exact key h₀ (by simp) hb
    · exact key h₁ (by simp) hb
  obtain ⟨M, hML, hMs, hMP, hMf⟩ := exists_subdivision_extending L P
    (fun σ => ((σ : Finset E).finite_toSet.isCompact_convexHull ℝ).prod isCompact_Icc) hPv
    (fun σ => (q σ, 1 / 2)) (fun σ => by rw [hPri]; exact ⟨hq σ, by norm_num, by norm_num⟩)
    (locallyFinite_of_finite P)
    (fun σ τ hστ => by
      dsimp only
      rw [hPri, hPri]
      exact (pairwise_disjoint_intrinsicInterior K hστ).set_prod_left _ _)
    (fun σ => by
      rintro ⟨x, t⟩ hxt
      have hcl : IsClosed (P σ) :=
        ((σ : Finset E).finite_toSet.isClosed_convexHull ℝ).prod isClosed_Icc
      rw [← hcl.sdiff_intrinsicInterior, hPri] at hxt
      obtain ⟨⟨hx, ht⟩, hn⟩ := hxt
      by_cases htI : t ∈ Ioo (0 : ℝ) 1
      · have hxf : x ∈ intrinsicFrontier ℝ (convexHull ℝ ((σ : Finset E) : Set E)) := by
          rw [← ((σ : Finset E).finite_toSet.isClosed_convexHull ℝ).sdiff_intrinsicInterior]
          exact ⟨hx, fun h => hn ⟨h, htI⟩⟩
        obtain ⟨τ, hτ, hτ'⟩ :=
          mem_iUnion₂.1 (intrinsicFrontier_convexHull_subset_iUnion σ.property hxf)
        obtain ⟨⟨hne, hτσ⟩, hxτ⟩ := mem_iUnion.1 hτ'
        refine Or.inr (mem_iUnion₂.2 ⟨⟨τ, hτ⟩, ⟨fun h => hne (congrArg Subtype.val h),
          prod_mono hτσ subset_rfl⟩, ⟨hxτ, ht⟩⟩)
      · have hxK : x ∈ K.space := convexHull_subset_space σ.property hx
        left
        rw [hLspace]
        rcases (show t = 0 ∨ t = 1 by
          simp only [mem_Ioo, not_and_or, not_lt] at htI
          rcases htI with h | h
          · exact Or.inl (le_antisymm h ht.1)
          · exact Or.inr (le_antisymm ht.2 h)) with rfl | rfl
        · exact Or.inl ⟨hxK, rfl⟩
        · exact Or.inr ⟨hxK, rfl⟩)
    (fun σ => by
      rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hxL⟩
      have key : ∀ {L' : SimplicialComplex ℝ E} {c : ℝ}, L'.IsSubdivision K → L'.atLevel c ≤ L →
          t = c → (x, t) ∈ (L.restrict (P σ)).space := by
        rintro L' c h hle rfl
        have hxr : x ∈ (L'.restrict (convexHull ℝ ((σ : Finset E) : Set E))).space := by
          rw [h.space_restrict σ.property]
          exact hx
        obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hxr
        obtain ⟨hu, huσ⟩ := mem_restrict_faces.1 hu
        refine mem_space_iff.2 ⟨u.image (fun y => (y, t)),
          mem_restrict_faces.2 ⟨hle (image_mem_atLevel_faces hu), ?_⟩, ?_⟩
        · intro p hp
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
          exact ⟨huσ hy, ht⟩
        · have hcoe : ⇑((AffineMap.id ℝ E).prod (AffineMap.const ℝ E t)) = fun y => (y, t) := by
            ext <;> simp
          rw [Finset.coe_image, ← hcoe, ← AffineMap.image_convexHull]
          exact ⟨x, hxu, by simp⟩
      rw [hLspace] at hxL
      rcases hxL with ⟨-, h⟩ | ⟨-, h⟩
      · exact key h₀ (le_glue hglue false) h
      · exact key h₁ (le_glue hglue true) h)
    (fun σ => by
      rw [hPri, hLspace]
      refine Set.disjoint_left.2 ?_
      rintro ⟨x, t⟩ ⟨-, ht⟩ (⟨-, h⟩ | ⟨-, h⟩) <;>
        simp only [mem_singleton_iff] at h <;> subst h <;> simp at ht)
    (fun σ => hLfin.subset fun _ hs => (mem_restrict_faces.1 hs).1)
  have hMspace : M.space = K.space ×ˢ Icc 0 1 := by
    rw [hMs, hLspace]
    have hU : (⋃ σ, P σ) = K.space ×ˢ Icc 0 1 := by
      simp only [P, ← iUnion_prod_const]
      congr 1
      rw [space, biUnion_eq_iUnion]
    rw [hU]
    refine union_eq_right.2 (union_subset (prod_mono subset_rfl ?_) (prod_mono subset_rfl ?_)) <;>
      simp
  have hMface : ∀ s ∈ M.faces, ∃ σ : K.faces, (s : Set (E × ℝ)) ⊆ P σ := by
    intro s hs
    rcases hMf s hs with hs | ⟨σ, -, h⟩
    · obtain ⟨σ, hσ, h⟩ := hLP s hs
      exact ⟨⟨σ, hσ⟩, h⟩
    · exact ⟨σ, h⟩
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
      cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hc <;> subst hc
      · exact Or.inl ⟨hxM.1, rfl⟩
      · exact Or.inr ⟨hxM.1, rfl⟩
  refine ⟨M, ?_, hMspace, fun s hs => ?_, hlevel false rfl rfl, hlevel true rfl rfl⟩
  · refine (finite_iUnion fun σ => (hMP σ).2).subset fun s hs => ?_
    obtain ⟨σ, h⟩ := hMface s hs
    exact mem_iUnion.2 ⟨σ, mem_restrict_faces.2 ⟨hs, h⟩⟩
  · obtain ⟨σ, h⟩ := hMface s hs
    exact ⟨σ, σ.property, convexHull_min h (hPv σ)⟩

end Geometry.SimplicialComplex

end
