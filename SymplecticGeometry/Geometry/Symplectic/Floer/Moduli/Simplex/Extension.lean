/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Basic

/-!
# Extending the Hamiltonians of the faces of a simplex

The Hamiltonians of families over the faces of the `(n + 1)`-simplex that agree where the faces
meet extend to a periodic family over the simplex that is smooth there
(`Floer.JHSimplex.exists_extension_H`). Such an extension can then be made constant near each
vertex of the simplex without changing it on the faces
(`Floer.JHSimplex.exists_extension_H_eventually_eq_vertex`): add to it, near each vertex, a
smooth cutoff times its difference from its value there, with cutoffs of disjoint supports that
vanish wherever a face does not already carry that value.

## Main results

* `Floer.JHSimplex.exists_extension_H`: the Hamiltonians of families over the faces of a simplex
  that agree where the faces meet extend to a smooth periodic family over the simplex.
* `Floer.JHSimplex.exists_extension_H_eventually_eq_vertex`: such an extension can be made
  constant near the vertices, keeping its values on the faces.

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

/-- **The extended Hamiltonians can be made constant near the vertices, keeping the faces.** Let
`σ i`, for `i : Fin (n + 2)`, be families of Floer data over the faces of the `(n + 1)`-simplex,
and let `H'` be a family of time-dependent Hamiltonians indexed by `Fin (n + 1) → ℝ`,
`1`-periodic in time, smooth on the simplex times `ℝ × M` in the form of
`JHSimplex.exists_contMDiffOn_H`, whose value on the face `i` is the Hamiltonian of `σ i`, as
`exists_extension_H` gives. Then there is a family `H''` with the same three properties that, near
each vertex `v` of the simplex, equals the value of `H'` at `v`. -/
theorem exists_extension_H_eventually_eq_vertex (σ : Fin (n + 2) → JHSimplex ω n)
    (H' : (Fin (n + 1) → ℝ) → ℝ → M → ℝ) (hper : ∀ x t, H' x (t + 1) = H' x t)
    (hH' : ContMDiffOn (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ H' p.1.1 p.1.2 p.2)
      ((orderPolytope (Fin (n + 1)) ×ˢ univ) ×ˢ univ))
    (hface : ∀ i (y : orderPolytope (Fin n)), H' (simplexCoordsMap i.succAbove y) = (σ i).H y) :
    ∃ H'' : (Fin (n + 1) → ℝ) → ℝ → M → ℝ, (∀ x t, H'' x (t + 1) = H'' x t) ∧
      ContMDiffOn (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ H'' p.1.1 p.1.2 p.2)
        ((orderPolytope (Fin (n + 1)) ×ˢ univ) ×ˢ univ) ∧
      (∀ i (y : orderPolytope (Fin n)), H'' (simplexCoordsMap i.succAbove y) = (σ i).H y) ∧
      ∀ v, ∀ᶠ x in 𝓝 (simplexVertex (n + 1) v), H'' x = H' (simplexVertex (n + 1) v) := by
  -- The witness is `H' + ∑ v, χ v • (H' v - H')`, with `H' v` the value at the vertex `v`, for
  -- smooth cutoffs `χ v` at the vertices with disjoint supports, each supported where the faces
  -- carry that value.
  classical
  set Hv : Fin (n + 2) → ℝ → M → ℝ := fun v ↦ H' (simplexVertex (n + 1) v) with hHv
  -- near each vertex `v`, the faces carry the value of `H'` at `v`
  have hN (v : Fin (n + 2)) : {x | ∀ i (y : orderPolytope (Fin n)),
      simplexCoordsMap i.succAbove (y : Fin n → ℝ) = x → (σ i).H y = Hv v} ∈
        𝓝 (simplexVertex (n + 1) v) :=
    eventually_forall_simplexCoordsMap_succAbove_eq_imp
      (G := fun x : orderPolytope (Fin (n + 1)) ↦ H' x) (g := fun i y ↦ (σ i).H y)
      (fun i y ↦ by rw [coe_simplexCoordsRestrict, hface]) (fun i w ↦ (σ i).eventually_H_eq w) v
  obtain ⟨χ, hχ, -, hχ1, hχN, hχd⟩ :=
    exists_contDiff_pairwise_disjoint_tsupport (simplexVertex_injective (n + 1)) hN
  refine ⟨fun x t m ↦ H' x t m + ∑ v, χ v x * (Hv v t m - H' x t m), fun x t ↦ ?_, ?_,
    fun i y ↦ ?_, fun v ↦ ?_⟩
  · simp only [hHv, hper]
  · have hHv' (v : Fin (n + 2)) : ContMDiffOn (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I) 𝓘(ℝ)
        (⊤ : ℕ∞) (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ Hv v p.1.2 p.2)
        ((orderPolytope (Fin (n + 1)) ×ˢ univ) ×ˢ univ) := by
      have hm : ContMDiff (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I)
          (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I) (⊤ : ℕ∞)
          (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ ((simplexVertex (n + 1) v, p.1.2), p.2)) :=
        (contMDiff_const.prodMk_space (contDiff_snd.contMDiff.comp contMDiff_fst)).prodMk
          contMDiff_snd
      exact hH'.comp hm.contMDiffOn fun p _ ↦
        ⟨⟨simplexVertex_mem (n + 1) v, mem_univ _⟩, mem_univ _⟩
    have hχ' (v : Fin (n + 2)) : ContMDiffOn (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I) 𝓘(ℝ)
        (⊤ : ℕ∞) (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ χ v p.1.1)
        ((orderPolytope (Fin (n + 1)) ×ˢ univ) ×ˢ univ) :=
      ((hχ v).contMDiff.comp (contDiff_fst.contMDiff.comp contMDiff_fst)).contMDiffOn
    exact hH'.add (contMDiffOn_finsetSum (t := Finset.univ)
      (f := fun v (p : ((Fin (n + 1) → ℝ) × ℝ) × M) ↦
        χ v p.1.1 * (Hv v p.1.2 p.2 - H' p.1.1 p.1.2 p.2))
      fun v _ ↦ (hχ' v).mul ((hHv' v).sub hH'))
  · -- on a face, `χ v x ≠ 0` only where the face already carries the value at `v`
    ext t m
    beta_reduce
    rw [Finset.sum_eq_zero fun v _ ↦ ?_, add_zero, hface]
    by_cases h : χ v (simplexCoordsMap i.succAbove y) = 0
    · rw [h, zero_mul]
    · rw [hface, ← hχN v (subset_tsupport _ h) i y rfl, sub_self, mul_zero]
  · -- near `v`, `χ v = 1` and every other cutoff vanishes
    have hv : simplexVertex (n + 1) v ∈ tsupport (χ v) :=
      subset_tsupport _ <| Function.mem_support.2 <| by
        rw [(hχ1 v).eq_of_nhds]; exact one_ne_zero
    have h0 : ∀ᶠ x in 𝓝 (simplexVertex (n + 1) v), ∀ w, w ≠ v → χ w x = 0 :=
      Filter.eventually_all.2 fun w ↦ by
        by_cases hw : w = v
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hw h
        have : simplexVertex (n + 1) v ∉ tsupport (χ w) := fun h ↦ (hχd hw).ne_of_mem h hv rfl
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with x hx _
        exact hx
    filter_upwards [hχ1 v, h0] with x h1 h0
    ext t m
    rw [Finset.sum_eq_single v (fun w _ hw ↦ by rw [h0 w hw, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ v) h), h1]
    simp only [Pi.one_apply, one_mul, add_sub_cancel, hHv]

end JHSimplex

end JHSimplex

end Floer

end SymplecticGeometry

end
