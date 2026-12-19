/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.CayleyFamily

/-!
# Floer data over a simplex with given faces

The data of families of Floer data `Floer.JHSimplex` over the faces of the `(n + 1)`-simplex
extend to the simplex, but the extensions need not be constant near the vertices, as
`Floer.JHSimplex` asks. This file changes them near the vertices, keeping them on the faces, and
then assembles a family of Floer data over the simplex with the given faces.

Both steps use the same two facts. Near a vertex `v`, every face through a point carries the
value of the family at `v`, since the families of the faces are constant near their vertices
(`SymplecticGeometry.eventually_forall_simplexCoordsMap_succAbove_eq_imp`); and there are smooth
cutoffs `χ v`, equal to `1` near `v`, with disjoint supports inside those neighbourhoods
(`SymplecticGeometry.exists_contDiff_pairwise_disjoint_tsupport`).

For the Hamiltonians
(`SymplecticGeometry.Floer.JHSimplex.exists_extension_H_eventually_eq_vertex`) the new family is
`H' + ∑ v, χ v • (H' v - H')`, with `H' v` the value of `H'` at the vertex `v`.
Where a face meets the support of `χ v` it already carries `H' v`, so nothing changes there.

For the almost complex structures
(`SymplecticGeometry.Floer.JHSimplex.exists_J_eventually_eq_vertex`) the structures do not form a
vector space, and tameness must be kept. Near a vertex `v`, the Cayley coordinate of the family
relative to its structure at `v` is multiplied by `1 - χ v`. The rescaled family is tame and
smooth in the charts by
`TauCeti.SmoothTwoForm.Compatible.exists_smul_cayleyCoord_family`. On the faces near `v` the
structures already equal the one at `v`, so the rescaling does not change them there.

Together, the two steps turn extensions of the data of families over the faces of the
`(n + 1)`-simplex into a family of Floer data over the simplex whose faces are the given ones
(`SymplecticGeometry.Floer.JHSimplex.exists_forall_pullback_δ_eq`). Its structures and
Hamiltonians at a vertex are those of a face through it at one of that face's vertices, so they
are compatible and nondegenerate there.

## Main results

* `SymplecticGeometry.Floer.JHSimplex.exists_extension_H_eventually_eq_vertex`: an extension of
  the Hamiltonians of the faces made constant near the vertices, keeping the faces.
* `SymplecticGeometry.Floer.JHSimplex.exists_J_eventually_eq_vertex`: a tame family of almost
  complex structures made constant near the vertices, keeping the faces.
* `SymplecticGeometry.Floer.JHSimplex.exists_forall_pullback_δ_eq`: a family of Floer data over
  the simplex with the given faces, from extensions of the face data.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5 (the Cayley transform of linear complex structures).
-/

public section

open Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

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
  obtain ⟨χ, hχ, -, hχ1, hχ0, hχN, -⟩ :=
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
    have h0 : ∀ᶠ x in 𝓝 (simplexVertex (n + 1) v), ∀ w, w ≠ v → χ w x = 0 :=
      Filter.eventually_all.2 fun w ↦
        Filter.eventually_imp_distrib_left.2 fun hw ↦ hχ0 v w (Ne.symm hw)
    filter_upwards [hχ1 v, h0] with x h1 h0
    ext t m
    rw [Finset.sum_eq_single v (fun w _ hw ↦ by rw [h0 w hw, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ v) h), h1]
    simp only [Pi.one_apply, one_mul, add_sub_cancel, hHv]

/-- **Making a family of tame structures constant near the vertices, keeping the faces.** Let
`J` be a family of smooth almost complex structures over the `(n + 1)`-simplex, tamed by `ω`,
with an extension to `Fin (n + 1) → ℝ` that is smooth in the charts on the simplex (the form of
`JHSimplex.exists_contDiffOn_J`), and whose restriction to the face `i` is the family of `σ i`.
Then there is a family `J''` with the same three properties that is equal, near each vertex `v`,
to the value of `J` at `v`.

Near `v` it is the structure whose Cayley coordinate relative to that value is `1 - χ v` times
that of `J`, for a cutoff `χ v` equal to `1` near `v`; on the faces near `v` the structures are
already that value, so they do not change. -/
theorem exists_J_eventually_eq_vertex (σ : Fin (n + 2) → JHSimplex ω n)
    {J : orderPolytope (Fin (n + 1)) → SmoothAlmostComplexStructure I M}
    (hJt : ∀ x, ω.Tames (J x))
    (hJs : ∃ J' : (Fin (n + 1) → ℝ) → SmoothAlmostComplexStructure I M,
      (∀ x : orderPolytope (Fin (n + 1)), J' x = J x) ∧
      ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
        (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
        (orderPolytope (Fin (n + 1)) ×ˢ (extChartAt I α).target))
    (hJσ : ∀ i y, J (simplexCoordsRestrict i.succAbove y) = (σ i).J y) :
    ∃ J'' : orderPolytope (Fin (n + 1)) → SmoothAlmostComplexStructure I M,
      (∀ x, ω.Tames (J'' x)) ∧
      (∃ J' : (Fin (n + 1) → ℝ) → SmoothAlmostComplexStructure I M,
        (∀ x : orderPolytope (Fin (n + 1)), J' x = J'' x) ∧
        ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
          (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
          (orderPolytope (Fin (n + 1)) ×ˢ (extChartAt I α).target)) ∧
      (∀ i y, J'' (simplexCoordsRestrict i.succAbove y) = (σ i).J y) ∧
      ∀ v, ∀ᶠ x in 𝓝 (simplexVertexPt (n + 1) v), J'' x = J (simplexVertexPt (n + 1) v) := by
  classical
  obtain ⟨J', hJ'J, hJ's⟩ := hJs
  -- near `v`, the faces carry the structure at `v`
  have hN := eventually_forall_simplexCoordsMap_succAbove_eq_imp (G := J)
    (g := fun i y ↦ (σ i).J y) hJσ (fun i w ↦ (σ i).eventually_J_eq w)
  obtain ⟨χ, hχs, hχ01, hχ1, -, hχN, hχd⟩ :=
    exists_contDiff_pairwise_disjoint_tsupport (simplexVertex_injective (n + 1)) hN
  -- the structure at each vertex is compatible, as that of a vertex of a face through it
  have hcomp : ∀ v, ω.Compatible (J (simplexVertexPt (n + 1) v)) := by
    intro v
    obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne v 0).symm
    rw [← hw, ← simplexCoordsRestrict_vertex, hJσ]
    exact (σ _).compatible w
  have hJ'S : ∀ z ∈ orderPolytope (Fin (n + 1)), ω.Tames (J' z) := fun z hz ↦ by
    simpa only [hJ'J ⟨z, hz⟩] using hJt ⟨z, hz⟩
  choose B _ hBt hB1 hB0 hBJ hBs using fun v ↦
    (hcomp v).exists_smul_cayleyCoord_family hJ'S hJ's (κ := fun x ↦ 1 - χ v x)
      (contDiff_const.sub (hχs v)).contDiffOn
      fun z _ ↦ by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(hχ01 v z).1, (hχ01 v z).2]
  -- the blend at `v` replaces `J'` near `v`
  set U : Fin (n + 2) → Set (Fin (n + 1) → ℝ) := fun v ↦ ⋂ w, ⋂ (_ : w ≠ v), (tsupport (χ w))ᶜ
  have hUo : ∀ v, IsOpen (U v) := fun v ↦
    isOpen_iInter_of_finite fun w ↦ isOpen_iInter_of_finite fun _ ↦
      (isClosed_tsupport _).isOpen_compl
  have hU : ∀ v z, z ∈ tsupport (χ v) → z ∈ U v := by
    intro v z hz
    simp only [U, mem_iInter, mem_compl_iff]
    exact fun w hw hzw ↦ (hχd hw).ne_of_mem hzw hz rfl
  set K : (Fin (n + 1) → ℝ) → SmoothAlmostComplexStructure I M := fun z ↦
    if h : ∃ v, z ∈ tsupport (χ v) then B h.choose z else J' z
  have hcover : ∀ z, ∃ v, z ∈ U v := by
    intro z
    by_cases h : ∃ v, z ∈ tsupport (χ v)
    · exact ⟨h.choose, hU _ _ h.choose_spec⟩
    · refine ⟨0, ?_⟩
      simp only [U, mem_iInter, mem_compl_iff]
      exact fun w _ hw ↦ h ⟨w, hw⟩
  have hKB : ∀ v, ∀ z ∈ orderPolytope (Fin (n + 1)), z ∈ U v → K z = B v z := by
    intro v z hz hzU
    simp only [K]
    split_ifs with h
    · have : h.choose = v := by
        by_contra hne
        simp only [U, mem_iInter, mem_compl_iff] at hzU
        exact hzU _ hne h.choose_spec
      rw [this]
    · refine (hB1 v z hz ?_).symm
      simp [image_eq_zero_of_notMem_tsupport fun hv ↦ h ⟨v, hv⟩]
  refine ⟨fun x ↦ K x, fun x ↦ ?_, ⟨K, fun _ ↦ rfl, fun α ↦ ?_⟩, fun i y ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hcover x
    dsimp only
    rw [hKB v x x.property hv]
    exact hBt v x x.property
  · intro q hq
    obtain ⟨v, hv⟩ := hcover q.1
    refine (hBs v α q hq).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin _ (((hUo v).preimage continuous_fst).mem_nhds hv)]
        with p hp
      simp only [Floer.almostComplexInChartAt_almostComplexStructureAt,
        hKB v p.1 hp.1.1 hp.2]
    · simp only [Floer.almostComplexInChartAt_almostComplexStructureAt, hKB v q.1 hq.1 hv]
  · obtain ⟨v, hv⟩ := hcover (simplexCoordsRestrict i.succAbove y)
    have hzS := (simplexCoordsRestrict i.succAbove y).property
    dsimp only
    rw [hKB v _ hzS hv, ← hJσ, ← hJ'J]
    by_cases hz : (simplexCoordsRestrict i.succAbove y : Fin (n + 1) → ℝ) ∈ tsupport (χ v)
    · have hJv : J' (simplexCoordsRestrict i.succAbove y) = J (simplexVertexPt (n + 1) v) := by
        rw [hJ'J, hJσ]
        exact hχN v hz i y (coe_simplexCoordsRestrict _ _).symm
      rw [hBJ v _ hzS hJv, hJv]
    · exact hB1 v _ hzS (by rw [image_eq_zero_of_notMem_tsupport hz, sub_zero])
  · have h1 : ∀ᶠ x : orderPolytope (Fin (n + 1)) in 𝓝 (simplexVertexPt (n + 1) v),
        χ v x = 1 :=
      (continuous_subtypeVal.tendsto (simplexVertexPt (n + 1) v)).eventually (hχ1 v)
    filter_upwards [h1] with x hx
    have hxs : (x : Fin (n + 1) → ℝ) ∈ tsupport (χ v) :=
      subset_tsupport _ (by simp [Function.mem_support, hx])
    rw [hKB v x x.property (hU v x hxs)]
    exact hB0 v x x.property (by simp [hx])

/-- **Families of Floer data over the faces of a simplex extend to the simplex, given extensions
of their data.** Let `σ i`, for `i : Fin (n + 2)`, be families of Floer data over the faces of the
`(n + 1)`-simplex. Let `H'` be a family of time-dependent Hamiltonians indexed by
`Fin (n + 1) → ℝ`, `1`-periodic in time and smooth on the simplex in the form of
`JHSimplex.exists_contMDiffOn_H`, as `exists_extension_H` gives, and `J` a family of structures
over the simplex tamed by `ω`, with an extension smooth in the charts in the form of
`JHSimplex.exists_contDiffOn_J`, such that on the face `i` both restrict to the data of `σ i`.
Then there is a family of Floer data `τ` over the `(n + 1)`-simplex whose face `i`, the pullback
along `SimplexCategory.δ i`, is `σ i` for every `i`.

The data of `τ` are those of `exists_extension_H_eventually_eq_vertex` and
`exists_J_eventually_eq_vertex`, which are constant near the vertices; at each vertex they are the
data of a face through it at one of its vertices, which gives compatibility and nondegeneracy. -/
theorem exists_forall_pullback_δ_eq (σ : Fin (n + 2) → JHSimplex ω n)
    (H' : (Fin (n + 1) → ℝ) → ℝ → M → ℝ) (hper : ∀ x t, H' x (t + 1) = H' x t)
    (hH' : ContMDiffOn (𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun p : ((Fin (n + 1) → ℝ) × ℝ) × M ↦ H' p.1.1 p.1.2 p.2)
      ((orderPolytope (Fin (n + 1)) ×ˢ univ) ×ˢ univ))
    (hHσ : ∀ i (y : orderPolytope (Fin n)), H' (simplexCoordsMap i.succAbove y) = (σ i).H y)
    {J : orderPolytope (Fin (n + 1)) → SmoothAlmostComplexStructure I M}
    (hJt : ∀ x, ω.Tames (J x))
    (hJs : ∃ J' : (Fin (n + 1) → ℝ) → SmoothAlmostComplexStructure I M,
      (∀ x : orderPolytope (Fin (n + 1)), J' x = J x) ∧
      ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
        (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
        (orderPolytope (Fin (n + 1)) ×ˢ (extChartAt I α).target))
    (hJσ : ∀ i y, J (simplexCoordsRestrict i.succAbove y) = (σ i).J y) :
    ∃ τ : JHSimplex ω (n + 1), ∀ i, τ.pullback (SimplexCategory.δ i) = σ i := by
  obtain ⟨H'', hper'', hH'', hHσ'', hHv⟩ :=
    exists_extension_H_eventually_eq_vertex σ H' hper hH' hHσ
  obtain ⟨J'', hJt'', hJs'', hJσ'', hJv⟩ := exists_J_eventually_eq_vertex σ hJt hJs hJσ
  -- the vertex `v` of the simplex is the vertex `w v` of the face `v.succAbove 0` through it
  choose w hw using fun v : Fin (n + 2) ↦ Fin.exists_succAbove_eq (Fin.succAbove_ne v 0).symm
  have hHw (v : Fin (n + 2)) :
      H'' (simplexVertex (n + 1) v) = (σ (v.succAbove 0)).H (simplexVertexPt n (w v)) := by
    rw [(hHv v).self_of_nhds, ← hHσ, simplexCoordsMap_vertex, hw]
  have hJw (v : Fin (n + 2)) :
      J'' (simplexVertexPt (n + 1) v) = (σ (v.succAbove 0)).J (simplexVertexPt n (w v)) := by
    rw [(hJv v).self_of_nhds, ← hJσ, simplexCoordsRestrict_vertex, hw]
  refine ⟨{
      J := J''
      H := fun x ↦ H'' x
      tames := hJt''
      periodic := fun x ↦ hper'' x
      exists_contDiffOn_J := hJs''
      exists_contMDiffOn_H := ⟨H'', fun _ ↦ rfl, hH''⟩
      eventually_J_eq := fun v ↦ by
        filter_upwards [hJv v] with x hx
        rw [hx, (hJv v).self_of_nhds]
      eventually_H_eq := fun v ↦ by
        filter_upwards [(continuous_subtypeVal.tendsto (simplexVertexPt (n + 1) v)).eventually
          (hHv v)] with x hx
        rw [hx, ← (hHv v).self_of_nhds]
      compatible := fun v ↦ by
        rw [hJw v]
        exact (σ _).compatible _
      nondegenerate := fun v ↦ by
        simpa only [hHw v] using (σ (v.succAbove 0)).nondegenerate (w v) }, fun i ↦ ?_⟩
  -- `⇑(δ i).toOrderHom` is `i.succAbove` by `SimplexCategory.coe_δ`, which holds by `rfl`; its
  -- instance arguments differ syntactically from the goal's, so it does not rewrite here.
  ext : 1 <;> funext x
  · rw [pullback_J]
    exact hJσ'' i x
  · rw [pullback_H]
    dsimp only
    rw [coe_simplexCoordsRestrict]
    exact hHσ'' i x

end SymplecticGeometry.Floer.JHSimplex
