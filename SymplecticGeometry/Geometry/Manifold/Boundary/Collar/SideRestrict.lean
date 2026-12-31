/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.TwoSided
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Chart

/-!
# A collar inside a larger space, read on its side

Let `D ⊆ F ⊆ B` be sets of a space `X` and `c` a collar of the inclusion of `D` into `F`. The
points of the range of `c` outside `D` form a side `A` of `D` in `B`, and `c`, with its values
read in `A ∪ D`, is a collar of the inclusion of `D` into `B` read in `A ∪ D`, in the form that
Tau Ceti's gluing of two one-sided collars into a bicollar, `TauCeti.exists_isBicollar_of_isCollar`,
takes
(`TauCeti.IsCollar.exists_isCollar_sideRestrict`). It uses that a collar of the inclusion meets
`D` only at depth `0`, where it is the inclusion.

## Main results

* `TauCeti.IsCollar.exists_isCollar_sideRestrict`: a collar of `D` in `F ⊆ B` is, with the same
  values, a collar of `D` in `B` read on the side swept out by the collar.

## References

* [M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962),
  331–341][Brown1962]
-/

public section

open Set Topology

namespace TauCeti.IsCollar

/-- **A collar read on its side.** Let `D ⊆ F ⊆ B` be sets of `X` and `c` a collar of the
inclusion of `D` into `F`. Then the inclusion of `D` into `B`, viewed as a map into the union of
`D` with the side `A` of the points of the range of `c` outside `D`, has a collar `cA` with the
same values as `c` in `X`. -/
theorem exists_isCollar_sideRestrict {X : Type*} [TopologicalSpace X] {D F B : Set X}
    {hDF : D ⊆ F} (hFB : F ⊆ B) {c : D × Ico (0 : ℝ) 1 → F} (hc : IsCollar (inclusion hDF) c) :
    ∃ cA, IsCollar (sideRestrict (inclusion (hDF.trans hFB))
      (Subtype.val ⁻¹' (range (fun q ↦ (c q : X)) \ D))) cA ∧
        ∀ q, ((cA q : B) : X) = c q := by
  have hval {q : D × Ico (0 : ℝ) 1} (hq : (q.2 : ℝ) = 0) : (c q : X) = q.1 :=
    congrArg Subtype.val (hc.apply_eq_of_coe_eq_zero hq)
  have hmem (q : D × Ico (0 : ℝ) 1) : (⟨c q, hFB (c q).property⟩ : B) ∈
      Subtype.val ⁻¹' (range (fun q ↦ (c q : X)) \ D) ∪ range (inclusion (hDF.trans hFB)) := by
    by_cases hq : (c q : X) ∈ D
    · -- A point of the collar in `D` has depth `0`.
      have h0 : (q.2 : ℝ) = 0 :=
        hc.apply_mem_range_iff.1 ⟨⟨_, hq⟩, Subtype.ext (coe_inclusion _ _)⟩
      exact Or.inr ⟨q.1, Subtype.ext (hval h0).symm⟩
    · exact Or.inl ⟨⟨q, rfl⟩, hq⟩
  let cA : D × Ico (0 : ℝ) 1 → ↥(Subtype.val ⁻¹' (range (fun q ↦ (c q : X)) \ D) ∪
      range (inclusion (hDF.trans hFB))) := fun q ↦ ⟨⟨c q, hFB (c q).property⟩, hmem q⟩
  have hcA : (Subtype.val ∘ Subtype.val) ∘ cA = Subtype.val ∘ c := rfl
  refine ⟨cA, ⟨⟨(IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).1
    (by rw [hcA]; exact IsEmbedding.subtypeVal.comp hc.isOpenEmbedding.isEmbedding), ?_⟩,
      fun x ↦ Subtype.ext (Subtype.ext (hval rfl))⟩, fun q ↦ rfl⟩
  -- The collar `cA` is onto.
  convert isOpen_univ
  refine eq_univ_of_forall fun ⟨⟨z, hzB⟩, hz⟩ ↦ ?_
  rcases hz with ⟨⟨q, hq⟩, -⟩ | ⟨x, hx⟩
  · exact ⟨q, Subtype.ext (Subtype.ext hq)⟩
  · exact ⟨(x, ⟨0, by norm_num⟩), Subtype.ext (Subtype.ext ((hval rfl).trans
      (congrArg Subtype.val hx)))⟩

end TauCeti.IsCollar

end
