/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.CayleyBallOpen
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.CayleyFamily
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Tames

/-!
# Extending the Floer data of the faces of a simplex

The Hamiltonians of families over the faces of the `(n + 1)`-simplex that agree where the faces
meet extend to a periodic family over the simplex that is smooth there
(`Floer.JHSimplex.exists_extension_H`). On a compact manifold, their almost complex structures
extend to a tame family over the simplex that is smooth there in the charts
(`Floer.JHSimplex.exists_extension_J`).

Tame structures form no vector space, so the second extension is made in Cayley coordinates
relative to a compatible structure `J₀`, the structure of a vertex of a face: the tame structures
are then the fields in the Cayley balls of `ω` at `J₀`, as in [McDuffSalamon2017], §2.5. The
coordinates of the faces are extended by `simplexBoundaryExtension`, which is linear, so the
extension anticommutes with `J₀` and is smooth in the charts
(`contDiffOn_inCoordinates_simplexBoundaryExtension`, from
`contDiffOn_simplexBoundaryExtensionFamily` and Tau Ceti's
`ContinuousLinearMap.inCoordinates_finset_sum`). On the boundary of the simplex it is the
coordinate of a face, so it lies in the balls there, and
`TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family_of_isClosed` cuts it off near the
boundary and turns it into tame structures. On the boundary these are the structures of the faces,
since the Cayley parametrization inverts the Cayley coordinate
(`TauCeti.SmoothAlmostComplexStructure.cayleyParam_cayleyCoord_toEndomorphism`).

Making such an extension constant near the vertices,
keeping the faces, is done in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Vertex`, together with the same
step for the almost complex structures.

## Main results

* `contDiffOn_inCoordinates_simplexBoundaryExtension`: the extension of fields of endomorphisms
  of `TM` from the faces of a simplex is smooth in the charts if they are.
* `Floer.JHSimplex.exists_extension_H`: the Hamiltonians of families over the faces of a simplex
  that agree where the faces meet extend to a smooth periodic family over the simplex.
* `Floer.JHSimplex.exists_extension_J`: so do their almost complex structures, to a smooth tame
  family, on a compact manifold.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, whose Floer data are indexed by simplices.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5 (the Cayley ball of tame complex structures).
-/

public section

open Finset Set TauCeti

namespace SymplecticGeometry

section Charts

open ContinuousLinearMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ}
  {k : WithTop ℕ∞}

/-- **The extension of endomorphism fields from the faces is smooth in the charts.** Let `g i`,
for `i : Fin (n + 2)`, be families of fields of endomorphisms of the tangent spaces of `M` over
the faces of the `(n + 1)`-simplex, which are the restrictions of families `G i` over
`Fin n → ℝ` whose expressions in the trivialization of `End(TM)` at `α` are `Cᵏ` on the face
simplex times `(extChartAt I α).target`. Then the expression of a family `η` that is
`simplexBoundaryExtension g` on the simplex is `Cᵏ` on the simplex times the same set. -/
theorem contDiffOn_inCoordinates_simplexBoundaryExtension
    {g : Fin (n + 2) → orderPolytope (Fin n) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    {η : (Fin (n + 1) → ℝ) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hη : ∀ z (hz : z ∈ orderPolytope (Fin (n + 1))), η z = simplexBoundaryExtension g ⟨z, hz⟩)
    {G : Fin (n + 2) → (Fin n → ℝ) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hGg : ∀ i (y : orderPolytope (Fin n)), G i y = g i y) (α : M)
    (hG : ∀ i, ContDiffOn ℝ k (fun p : (Fin n → ℝ) × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (G i p.1 ((extChartAt I α).symm p.2)))
      (orderPolytope (Fin n) ×ˢ (extChartAt I α).target)) :
    ContDiffOn ℝ k (fun p : (Fin (n + 1) → ℝ) × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2)))
      (orderPolytope (Fin (n + 1)) ×ˢ (extChartAt I α).target) := by
  refine (contDiffOn_simplexBoundaryExtensionFamily (G := fun i w y ↦
    inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm y) α
      ((extChartAt I α).symm y) (G i w ((extChartAt I α).symm y))) hG).congr fun p hp ↦ ?_
  simp only [simplexBoundaryExtensionFamily_def, hη p.1 hp.1, simplexBoundaryExtension_def,
    Finset.sum_apply, Pi.smul_apply, inCoordinates_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inCoordinates_smul, hGg _ ⟨_, mapsTo_simplexExtMap j hp.1⟩]

end Charts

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

/-- **The almost complex structures of the faces extend to the simplex.** Let `σ i`, for
`i : Fin (n + 2)`, be families of Floer data over the faces of the `(n + 1)`-simplex whose almost
complex structures agree where two faces meet, on a compact manifold. Then there is a family `J`
of smooth almost complex structures tamed by `ω`, indexed by the points of the simplex, with an
extension `J'` to `Fin (n + 1) → ℝ` that is smooth on the simplex in the charts of `M`, in the
form of `JHSimplex.exists_contDiffOn_J`, whose value on the face `i` is the structure of `σ i`. -/
theorem exists_extension_J [CompactSpace M] (σ : Fin (n + 2) → JHSimplex ω n)
    (hσ : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → (σ a).J y = (σ b).J z) :
    ∃ (J : orderPolytope (Fin (n + 1)) → SmoothAlmostComplexStructure I M)
      (J' : (Fin (n + 1) → ℝ) → SmoothAlmostComplexStructure I M),
      (∀ x, ω.Tames (J x)) ∧ (∀ x : orderPolytope (Fin (n + 1)), J' x = J x) ∧
      (∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
        (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
        (orderPolytope (Fin (n + 1)) ×ˢ (extChartAt I α).target)) ∧
      ∀ i (y : orderPolytope (Fin n)), J (simplexCoordsRestrict i.succAbove y) = (σ i).J y := by
  classical
  set S := orderPolytope (Fin (n + 1))
  set J₀ := (σ 0).vertexJ 0
  have h₀ : ω.Compatible J₀ := (σ 0).compatible_vertexJ 0
  have hω := h₀.isNondegenerate
  -- the Cayley coordinates of the faces, and their extension `η` to the simplex
  set g : Fin (n + 2) → orderPolytope (Fin n) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun i y x ↦ cayleyCoord (J₀.toEndomorphism x) (((σ i).J y).toEndomorphism x)
  have hg : ∀ a b (y z : orderPolytope (Fin n)),
      simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z → g a y = g b z :=
    fun a b y z h ↦ by simp only [g, hσ a b y z h]
  have hgball (i : Fin (n + 2)) (y : orderPolytope (Fin n)) (x : M) : (g i y x).toLinearMap ∈
      (hω.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) :=
    h₀.cayleyCoord_mem_cayleyBall ((σ i).tames y) x
  set η : (Fin (n + 1) → ℝ) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun z ↦ if hz : z ∈ S then simplexBoundaryExtension g ⟨z, hz⟩ else 0
  have hηface (i : Fin (n + 2)) (y : orderPolytope (Fin n)) :
      η (simplexCoordsRestrict i.succAbove y) = g i y := by
    simp only [η, Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta]
    exact simplexBoundaryExtension_simplexCoordsRestrict_succAbove hg i y
  -- `η` is smooth on the simplex in the charts
  choose G hGJ hG using fun i ↦ (σ i).exists_contDiffOn_J
  have hηc (α : M) := contDiffOn_inCoordinates_simplexBoundaryExtension (g := g) (η := η)
    (fun z hz ↦ dite_eq_left hz)
    (G := fun i w x ↦ cayleyCoord (J₀.toEndomorphism x) ((G i w).toEndomorphism x))
    (fun i y ↦ by simp only [g, hGJ i y]) α fun i ↦
      Floer.contDiffOn_inCoordinates_cayleyCoord (J₀ := J₀) (hG i α) fun z hz x _ ↦ by
        rw [hGJ i ⟨z, hz⟩]
        exact h₀.tames.isUnit_toEndomorphism_add ((σ i).tames _) x
  -- on the boundary `K` of the simplex, `η` lies in the Cayley balls
  set K : Set (Fin (n + 1) → ℝ) :=
    ⋃ i : Fin (n + 2), simplexCoordsMap i.succAbove '' orderPolytope (Fin n)
  have hK : IsCompact K := isCompact_iUnion_image_simplexCoordsMap_succAbove n
  have hηK (z : Fin (n + 1) → ℝ) (hz : z ∈ K) :
      ∃ i, ∃ y : orderPolytope (Fin n), η z = g i y := by
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
    exact ⟨i, ⟨y, hy⟩, by simpa only [coe_simplexCoordsRestrict] using hηface i ⟨y, hy⟩⟩
  have hanti (z : Fin (n + 1) → ℝ) (hz : z ∈ S) (x : M) :
      (η z x).toLinearMap * (J₀.almostComplexStructureAt x).toLinearMap =
        -((J₀.almostComplexStructureAt x).toLinearMap * (η z x).toLinearMap) := by
    simp only [η, hz, ↓reduceDIte, simplexBoundaryExtension_def, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_neg_distrib, ← smul_neg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(SymplecticForm.mem_cayleyBall.1 (hgball _ _ x)).1]
  obtain ⟨J', hJ'eq, hJ'tame, hJ'c⟩ :=
    h₀.exists_cayleyParam_family_of_isClosed hK.isClosed
      (iUnion_image_simplexCoordsMap_succAbove_subset n) hηc hanti fun z hz x ↦ by
      obtain ⟨i, y, hy⟩ := hηK z hz
      rw [hy]
      exact hgball i y x
  refine ⟨fun x ↦ J' x, J', fun x ↦ hJ'tame x x.property, fun _ ↦ rfl, hJ'c, fun i y ↦ ?_⟩
  have hz : (simplexCoordsRestrict i.succAbove y : Fin (n + 1) → ℝ) ∈ K :=
    mem_iUnion.2 ⟨i, y, y.property, (coe_simplexCoordsRestrict _ y).symm⟩
  refine SmoothAlmostComplexStructure.toEndomorphism_injective (ContMDiffSection.ext fun x ↦ ?_)
  rw [hJ'eq _ hz x, hηface]
  exact SmoothAlmostComplexStructure.cayleyParam_cayleyCoord_toEndomorphism
    (h₀.tames.isUnit_toEndomorphism_add ((σ i).tames y) x)

end JHSimplex

end JHSimplex

end Floer

end SymplecticGeometry

end
