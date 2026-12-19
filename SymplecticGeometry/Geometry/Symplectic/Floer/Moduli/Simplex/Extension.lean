/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic

/-!
# Extending the Hamiltonians of the faces of a simplex

The Hamiltonians of families over the faces of the `(n + 1)`-simplex that agree where the faces
meet extend to a periodic family over the simplex that is smooth there
(`Floer.JHSimplex.exists_extension_H`). Making such an extension constant near the vertices,
keeping the faces, is done in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Vertex`, together with the same
step for the almost complex structures.

## Main results

* `Floer.JHSimplex.exists_extension_H`: the Hamiltonians of families over the faces of a simplex
  that agree where the faces meet extend to a smooth periodic family over the simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
-/

public section

open Finset Set TauCeti

namespace SymplecticGeometry

namespace Floer

/-! ### Families of Floer data over a simplex -/

section JHSimplex

open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

namespace JHSimplex

variable {ω : SmoothTwoForm I M} {n : ℕ}

/-- **The Hamiltonians of the faces extend to the simplex.** Let `σ i`, for `i : Fin (n + 2)`, be
families of Floer data over the faces of the `(n + 1)`-simplex whose Hamiltonians agree where two
faces meet. Then there is a family `H'` of time-dependent Hamiltonians indexed by
`Fin (n + 1) → ℝ`, `1`-periodic in time, smooth on the simplex times `ℝ × M` in the form of
`JHSimplex.exists_contMDiffOn_H`, whose value on the face `i` is the Hamiltonian of `σ i`. -/
theorem exists_extension_H (σ : Fin (n + 2) → JHSimplex ω n)
    (hσ : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → (σ a).H y = (σ b).H z) :
    ∃ H' : (Fin (n + 1) → ℝ) → ℝ → M → ℝ, (∀ x t, H' x (t + 1) = H' x t) ∧
      ContMDiffOn (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ H' p.1.1 p.1.2 p.2)
        ((orderPolytope (Fin (n + 1)) ×ˢ univ) ×ˢ univ) ∧
      ∀ i (y : orderPolytope (Fin n)), H' (simplexCoordsMap i.succAbove y) = (σ i).H y := by
  classical
  choose G hGH hG using fun i ↦ (σ i).exists_contMDiffOn_H
  set Hb := simplexBoundaryExtension fun i (y : orderPolytope (Fin n)) ↦ (σ i).H y
  refine ⟨fun x ↦ if hx : x ∈ orderPolytope (Fin (n + 1)) then Hb ⟨x, hx⟩ else 0, ?_, ?_, ?_⟩
  · intro x t
    dsimp only
    split_ifs with hx
    · simp only [Hb, simplexBoundaryExtension_def, Finset.sum_apply, Pi.smul_apply,
        (σ _).periodic]
    · simp only [Pi.zero_apply]
  · -- the face extensions, with the time and the point of `M` as one parameter in `ℝ × M`
    have hG' (i : Fin (n + 2)) : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ).prod I)) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun q : (Fin n → ℝ) × (ℝ × M) ↦ G i q.1 q.2.1 q.2.2)
        (orderPolytope (Fin n) ×ˢ Set.univ) := by
      have hm : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I)
          (⊤ : ℕ∞) (fun q : (Fin n → ℝ) × (ℝ × M) ↦ ((q.1, q.2.1), q.2.2)) :=
        (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd)
      exact (hG i).comp hm.contMDiffOn fun q hq ↦ ⟨⟨hq.1, mem_univ _⟩, mem_univ _⟩
    have hF := contMDiffOn_simplexBoundaryExtensionFamily
      (G := fun i y (q : ℝ × M) ↦ G i y q.1 q.2) hG'
    have hm : ContMDiff (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I)
        (𝓘(ℝ, Fin (n + 1) → ℝ).prod (𝓘(ℝ).prod I)) (⊤ : ℕ∞)
        (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ (p.1.1, (p.1.2, p.2))) :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    refine (hF.comp (s := (orderPolytope (Fin (n + 1)) ×ˢ Set.univ) ×ˢ Set.univ) hm.contMDiffOn
      fun p hp ↦ ⟨hp.1.1, mem_univ _⟩).congr fun p hp ↦ ?_
    simp only [Function.comp_apply, hp.1.1, ↓reduceDIte, Hb]
    rw [simplexBoundaryExtensionFamily_coe (x := ⟨p.1.1, hp.1.1⟩), simplexBoundaryExtension_def,
      simplexBoundaryExtension_def]
    simp only [Finset.sum_apply, Pi.smul_apply, ← hGH]
  · intro i y
    rw [← coe_simplexCoordsRestrict]
    simp only [Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta, Hb]
    exact simplexBoundaryExtension_simplexCoordsRestrict_succAbove hσ i y

end JHSimplex

end JHSimplex

end Floer

end SymplecticGeometry

end
