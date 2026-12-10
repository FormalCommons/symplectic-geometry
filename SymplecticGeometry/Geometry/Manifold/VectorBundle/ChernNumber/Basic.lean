/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Symplectic.Pullback
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Symplectic.Prod
public import TauCeti.Geometry.Manifold.Degree.Homological
public import SymplecticGeometry.Topology.VectorBundle.Complex.FirstChernClass
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Symplectic.Classification
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Symplectic.FirstChernClass
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.FirstChernClass
import SymplecticGeometry.Topology.VectorBundle.Complex.Structure
import TauCeti.Topology.VectorBundle.Complex.Structure.Prod

/-!
# First Chern numbers of symplectic bundles on surfaces

The first Chern number `chernNumber` of a complex vector bundle over a compact oriented surface
(`SymplecticGeometry/Topology/VectorBundle/Complex/FirstChernClass.lean`) is here related to smooth
data:

* `chernNumber_pullback_eq_degree_mul`: along a `C¹` map of closed oriented surfaces, the number
  of the pull-back is the mapping degree `TauCeti.degree` times the number;
* `chernNumber_pullback_complexStructure`: along a smooth map `φ` from a surface, the number of
  the pull-back of a complex structure is the evaluation of its first Chern class on `φ_*[M]`;
* `chernNumber_ofComplexModule`: a complex vector bundle, seen as a real bundle with multiplication
  by `i` as complex structure, gives back its own first Chern number;
* `symplecticChernNumber o hn G ω`: the first Chern number of a symplectic vector bundle `(V, ω)`,
  the number of the complex bundle `(V, J)` for a complex structure `J` tamed by `ω`;
* `symplecticChernNumber_eq_chernNumber`: every complex structure tamed by `ω`, in particular
  every compatible one, gives the same number;
* `symplecticChernNumber_congr_model`: the number does not depend on the complex model `G`;
* `exists_compatible_symplecticChernNumber_eq_chernNumber`: if every fibre carries a symplectic
  frame from `StdSpace κ`, the number is that of `(V, J)` with model `κ → ℂ`, for some `J`
  compatible with `ω`;
* `symplecticChernNumber_neg`: `(V, -ω)` has the opposite number;
* `symplecticChernNumber_eq_of_forall_bilinFormAt_eq_pos_smul`: a form that is a positive
  multiple of `ω` at every point has the number of `ω`, since both tame the same complex structures;
* `symplecticChernNumber_eq_or_eq_neg` and `symplecticChernNumber_modEq_two`: on a bundle of rank
  two over a connected surface, two nondegenerate forms have equal or opposite numbers, by
  `ContMDiffTwoForm.IsNondegenerate.forall_bilinFormAt_eq_pos_smul_or_neg_smul`, so their numbers
  are congruent modulo `2`;
* `symplecticChernNumber_pullback` and `symplecticChernNumber_congr`: behaviour under pull-backs
  and invariance under isomorphisms of symplectic bundles;
* `symplecticChernNumber_whitneySum`: the number of a direct sum `(V₁ ⊕ V₂, ω₁ ⊕ ω₂)` is the sum
  of the numbers of the summands. A sum of compatible complex structures is compatible with the
  sum of the forms, its complex bundle is the direct sum of theirs (by Tau Ceti's
  `TauCeti.Bundle.ContinuousComplexStructure.prodFiberEquivOfIntertwines`), and the first Chern
  number is additive (`chernNumber_prod`).

## Implementation notes

The complex bundle of a continuous complex structure `J` needs a complex model `G`, with
`Fact (finrank ℝ F = 2 * finrank ℂ G)`; it is a parameter of `symplecticChernNumber`, on which the
number does not depend (`symplecticChernNumber_congr_model`). The number is defined
through a choice of a continuous complex structure tamed by `ω`, and is `0` if there is none; over
a Hausdorff σ-compact base every nondegenerate form tames some complex structure
(`SymplecticGeometry.Bundle.ContMDiffTwoForm.IsNondegenerate.exists_compatible`). Two tamed
complex structures give isomorphic complex bundles
(`SymplecticGeometry.Bundle.ContMDiffTwoForm.Tames.exists_complex_bundleEquiv`), so the choice does
not matter.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7
  (Theorem 2.7.1).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14.
-/

public section

open Bundle Module TauCeti
open scoped Manifold

namespace SymplecticGeometry

namespace Bundle

/-! ### The smooth degree formula -/

section Degree

variable {M M' EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace M] [ChartedSpace EM M] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, EM) 1 M]
  [TopologicalSpace M'] [ChartedSpace EM M'] [T2Space M'] [CompactSpace M']
  [IsManifold 𝓘(ℝ, EM) 1 M'] (hn : finrank ℝ EM = 2)
  (o : Manifold.Orientation 𝓘(ℝ, EM) M (Fin 2)) (o' : Manifold.Orientation 𝓘(ℝ, EM) M' (Fin 2))
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace G E)]
  [FiberBundle G E] [VectorBundle ℂ G E]

/-- **The degree formula for the first Chern number.** For a `C¹` map `φ : M' → M` of closed
oriented surfaces, `M` connected, and a complex vector bundle `E` over `M`, the first Chern number
of the pull-back `φ* E` is the mapping degree of `φ` (the signed count of the preimages of a
regular value) times the first Chern number of `E`. -/
theorem chernNumber_pullback_eq_degree_mul [PreconnectedSpace M] {K : Type*} [FunLike K M' M]
    [ContinuousMapClass K M' M] {φ : K} (hφ : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EM) 1 φ) :
    chernNumber (o'.toHomologicalOrientation hn) hn G ((⇑φ) *ᵖ E) =
      degree o' o φ * chernNumber (o.toHomologicalOrientation hn) hn G E := by
  rw [chernNumber_pullback (o.toHomologicalOrientation hn) hn G E
      (o'.toHomologicalOrientation hn) hn,
    Manifold.Orientation.degree_toHomologicalOrientation_eq_degree hn o' o hφ
      (map_continuous φ).isProperMap, ContinuousMap.coe_ofClass]

end Degree

/-! ### Pull-backs of complex structures -/

section PullbackComplexStructure

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] (o : HomologicalOrientation M EM 2) (hn : finrank ℝ EM = 2)
  {EB HB : Type*} {B : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)] {n : ℕ∞}

/-- **The first Chern number of a pulled-back complex structure.** For a complex structure `K`
on a vector bundle `V` over `B` and a `Cⁿ` map `φ : M → B` from a compact surface with
homological orientation `o`, of any type with `[ContinuousMapClass _ M B]`, the first Chern
number of the complex bundle of the pull-back `K.pullback φ hφ` is the first Chern class of the
complex bundle of `K` evaluated on the image `φ_*[M]` of the fundamental class:
`⟨c₁(φ* V, φ* K), [M]⟩ = ⟨c₁(V, K), φ_*[M]⟩`. -/
theorem chernNumber_pullback_complexStructure (K : ContMDiffComplexStructure I n F V)
    {Φ : Type*} [FunLike Φ M B] [ContinuousMapClass Φ M B] (φ : Φ)
    (hφ : ContMDiff 𝓘(ℝ, EM) I n φ) :
    chernNumber o hn G (K.pullback φ hφ).toContinuousComplexStructure.Fiber =
      (o.evalFundamentalClass hn (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.ofClass φ)
        (firstChernClass G K.toContinuousComplexStructure.Fiber)).down := by
  rw [chernNumber_def, K.firstChernClass_pullback G φ hφ,
    HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap]

end PullbackComplexStructure

/-! ### Multiplication by `i` -/

section OfComplexModule

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] (o : HomologicalOrientation M EM 2) (hn : finrank ℝ EM = 2)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)] (n : ℕ∞)

/-- **Multiplication by `i` gives back the complex bundle.** For a complex vector bundle `V`
over a compact surface, with the complex structure `ContMDiffComplexStructure.ofComplexModule`
of multiplication by `i` on the underlying real bundle, the complex bundle of that structure, with
any complex model `G`, has the first Chern number of `V`. -/
theorem chernNumber_ofComplexModule :
    chernNumber o hn G (ContMDiffComplexStructure.ofComplexModule 𝓘(ℝ, EM) n F V
      ).toContinuousComplexStructure.Fiber = chernNumber o hn F V :=
  -- The identity of each fibre carries the structure to multiplication by `i`.
  chernNumber_congr o hn
    (TauCeti.Bundle.ContinuousComplexStructure.fiberEquivOfCommuteI _
      (fun x ↦ ContinuousLinearEquiv.refl ℝ _) fun x v ↦ by
        rw [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.refl_apply,
          ContMDiffComplexStructure.toContinuousComplexStructure_apply,
          ContMDiffComplexStructure.ofComplexModule_apply])
    (TauCeti.Bundle.ContinuousComplexStructure.continuous_fiberEquivOfCommuteI _ _ _ G
      continuous_id)

end OfComplexModule

/-! ### The first Chern number of a symplectic vector bundle -/

section Symplectic

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] (o : HomologicalOrientation M EM 2) (hn : finrank ℝ EM = 2)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)] {n m : ℕ∞}

open Classical in
/-- The **first Chern number of a symplectic vector bundle** `(V, ω)` over a compact surface with
homological orientation `o`: the first Chern number of the complex vector bundle `(V, J)`, with
model `G`, for a continuous complex structure `J` tamed by `ω`, and `0` if there is none. By
`symplecticChernNumber_eq_chernNumber` every complex structure tamed by `ω` gives this value. -/
noncomputable def symplecticChernNumber (ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V) : ℤ :=
  if h : ∃ J : ContMDiffComplexStructure 𝓘(ℝ, EM) 0 F V, ω.Tames J then
    chernNumber o hn G h.choose.toContinuousComplexStructure.Fiber
  else 0

open Classical in
theorem symplecticChernNumber_def (ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V) :
    symplecticChernNumber o hn G ω =
      if h : ∃ J : ContMDiffComplexStructure 𝓘(ℝ, EM) 0 F V, ω.Tames J then
        chernNumber o hn G h.choose.toContinuousComplexStructure.Fiber
      else 0 := (rfl)

/-- Two complex structures tamed by the same form, of any regularities, give complex bundles with
the same first Chern number. -/
theorem ContMDiffTwoForm.Tames.chernNumber_eq {m' : ℕ∞}
    {ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V} {J : ContMDiffComplexStructure 𝓘(ℝ, EM) m F V}
    {J' : ContMDiffComplexStructure 𝓘(ℝ, EM) m' F V} (h : ω.Tames J) (h' : ω.Tames J') :
    chernNumber o hn G J'.toContinuousComplexStructure.Fiber =
      chernNumber o hn G J.toContinuousComplexStructure.Fiber := by
  rw [chernNumber_def, chernNumber_def, h.firstChernClass_eq G h']

/-- **The first Chern number of a symplectic bundle is that of any tamed complex structure.** If
`ω` tames a complex structure `J`, of any regularity, then the first Chern number of `(V, ω)` is
that of the complex bundle `(V, J)`. This applies in particular to a complex structure compatible
with `ω`. -/
theorem symplecticChernNumber_eq_chernNumber {ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V}
    {J : ContMDiffComplexStructure 𝓘(ℝ, EM) m F V} (h : ω.Tames J) :
    symplecticChernNumber o hn G ω = chernNumber o hn G J.toContinuousComplexStructure.Fiber := by
  have hex : ∃ J : ContMDiffComplexStructure 𝓘(ℝ, EM) 0 F V, ω.Tames J :=
    ⟨J.ofLE zero_le, (ContMDiffTwoForm.tames_ofLE_iff zero_le).2 h⟩
  rw [symplecticChernNumber_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact h.chernNumber_eq o hn G hex.choose_spec

/-- **The first Chern number of a symplectic bundle does not depend on the complex model** `G`
of the complex bundles it is computed from. -/
theorem symplecticChernNumber_congr_model
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ F = 2 * finrank ℂ G')] (ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V) :
    symplecticChernNumber o hn G' ω = symplecticChernNumber o hn G ω := by
  by_cases hex : ∃ J : ContMDiffComplexStructure 𝓘(ℝ, EM) 0 F V, ω.Tames J
  · obtain ⟨J, hJ⟩ := hex
    rw [symplecticChernNumber_eq_chernNumber o hn G hJ,
      symplecticChernNumber_eq_chernNumber o hn G' hJ, chernNumber_def, chernNumber_def,
      J.toContinuousComplexStructure.firstChernClass_congr_model G G']
  · rw [symplecticChernNumber_def, symplecticChernNumber_def,
      dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hex)]

/-- **Reversing the form negates the first Chern number**: `(V, -ω)` has the opposite number,
since `-ω` tames `-J` when `ω` tames `J`, and `(V, -J)` is the conjugate of `(V, J)`. -/
@[simp]
theorem symplecticChernNumber_neg (ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V) :
    symplecticChernNumber o hn G (-ω) = -symplecticChernNumber o hn G ω := by
  by_cases hex : ∃ J : ContMDiffComplexStructure 𝓘(ℝ, EM) 0 F V, ω.Tames J
  · obtain ⟨J, hJ⟩ := hex
    have hJ' : (-ω).Tames (-J) := ContMDiffTwoForm.neg_tames_neg_iff.2 hJ
    rw [symplecticChernNumber_eq_chernNumber o hn G hJ,
      symplecticChernNumber_eq_chernNumber o hn G hJ',
      chernNumber_def, chernNumber_def, J.firstChernClass_neg G, map_neg, ULift.neg_down]
  · have hex' : ¬∃ J : ContMDiffComplexStructure 𝓘(ℝ, EM) 0 F V, (-ω).Tames J := by
      rintro ⟨J, hJ⟩
      exact hex ⟨-J, ContMDiffTwoForm.neg_tames_neg_iff.1
        (by rwa [ContMDiffComplexStructure.neg_neg])⟩
    rw [symplecticChernNumber_def, symplecticChernNumber_def,
      dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hex'),
      neg_zero]

/-- **Positive multiples of a form have the same first Chern number.** If at every point the
bilinear form of `ω'` is a positive multiple of that of `ω`, then `(V, ω')` and `(V, ω)` have the
same first Chern number: both tame the same complex structures. -/
theorem symplecticChernNumber_eq_of_forall_bilinFormAt_eq_pos_smul
    {ω ω' : ContMDiffTwoForm 𝓘(ℝ, EM) n F V}
    (h : ∀ x, ∃ c : ℝ, 0 < c ∧ ω'.bilinFormAt x = c • ω.bilinFormAt x) :
    symplecticChernNumber o hn G ω' = symplecticChernNumber o hn G ω := by
  have h' (x : M) : ∃ c : ℝ, 0 < c ∧ ω.bilinFormAt x = c • ω'.bilinFormAt x := by
    obtain ⟨c, hc, hx⟩ := h x
    exact ⟨c⁻¹, inv_pos.2 hc, by rw [hx, inv_smul_smul₀ hc.ne']⟩
  by_cases hex : ∃ J : ContMDiffComplexStructure 𝓘(ℝ, EM) 0 F V, ω.Tames J
  · obtain ⟨J, hJ⟩ := hex
    rw [symplecticChernNumber_eq_chernNumber o hn G hJ,
      symplecticChernNumber_eq_chernNumber o hn G (hJ.of_forall_bilinFormAt_eq_pos_smul h)]
  · have hex' : ¬∃ J : ContMDiffComplexStructure 𝓘(ℝ, EM) 0 F V, ω'.Tames J :=
      fun ⟨J, hJ⟩ ↦ hex ⟨J, hJ.of_forall_bilinFormAt_eq_pos_smul h'⟩
    rw [symplecticChernNumber_def, symplecticChernNumber_def,
      dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hex')]

/-- **Two nondegenerate forms on a bundle of rank two have equal or opposite first Chern
numbers.** Over a connected closed surface, two nondegenerate forms `ω`, `ω'` on a bundle of rank
two are positive multiples of each other at every point or negative multiples at every point, so
the first Chern number of `(V, ω')` is that of `(V, ω)` or its negative. -/
theorem symplecticChernNumber_eq_or_eq_neg [PreconnectedSpace M]
    [ContMDiffVectorBundle n F V 𝓘(ℝ, EM)] (hF : finrank ℝ F = 2)
    {ω ω' : ContMDiffTwoForm 𝓘(ℝ, EM) n F V} (hω : ω.IsNondegenerate)
    (hω' : ω'.IsNondegenerate) :
    symplecticChernNumber o hn G ω' = symplecticChernNumber o hn G ω ∨
      symplecticChernNumber o hn G ω' = -symplecticChernNumber o hn G ω := by
  rcases hω.forall_bilinFormAt_eq_pos_smul_or_neg_smul hF hω' with h | h
  · exact Or.inl (symplecticChernNumber_eq_of_forall_bilinFormAt_eq_pos_smul o hn G h)
  · refine Or.inr ?_
    rw [← symplecticChernNumber_neg]
    refine symplecticChernNumber_eq_of_forall_bilinFormAt_eq_pos_smul o hn G fun x ↦ ?_
    obtain ⟨c, hc, hx⟩ := h x
    refine ⟨-c, neg_pos.2 hc, ?_⟩
    ext v w
    simp [hx]

/-- Two nondegenerate forms on a bundle of rank two over a connected closed surface have first
Chern numbers that are congruent modulo `2`. -/
theorem symplecticChernNumber_modEq_two [PreconnectedSpace M]
    [ContMDiffVectorBundle n F V 𝓘(ℝ, EM)] (hF : finrank ℝ F = 2)
    {ω ω' : ContMDiffTwoForm 𝓘(ℝ, EM) n F V} (hω : ω.IsNondegenerate)
    (hω' : ω'.IsNondegenerate) :
    symplecticChernNumber o hn G ω' ≡ symplecticChernNumber o hn G ω [ZMOD 2] := by
  rcases symplecticChernNumber_eq_or_eq_neg o hn G hF hω hω' with h | h
  · rw [h]
  · exact h ▸ Int.neg_emod_two _

variable [IsManifold 𝓘(ℝ, EM) ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ContMDiffVectorBundle n F V 𝓘(ℝ, EM)]

/-- **Invariance under isomorphisms of symplectic bundles.** If fibrewise linear equivalences
`Φ : V₁ ≃ V₂`, whose map of total spaces is `Cⁿ`, carry a nondegenerate form `ω₁` to `ω₂`, then
`(V₁, ω₁)` and `(V₂, ω₂)` have the same first Chern number; each may be computed with its own
complex model. -/
theorem symplecticChernNumber_congr
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {V₂ : M → Type} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
    [∀ x, ContinuousSMul ℝ (V₂ x)] [TopologicalSpace (TotalSpace F₂ V₂)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
    [Fact (finrank ℝ F₂ = 2 * finrank ℂ G₂)]
    {ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V} {ω₂ : ContMDiffTwoForm 𝓘(ℝ, EM) n F₂ V₂}
    (hω : ω.IsNondegenerate) (Φ : ∀ x, V x ≃L[ℝ] V₂ x)
    (hΦ : ContMDiff (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) (𝓘(ℝ, EM).prod 𝓘(ℝ, F₂)) n
      (fun v : TotalSpace F V ↦ TotalSpace.mk' F₂ v.proj (Φ v.proj v.snd)))
    (hΦω : ∀ x v w, ω₂.bilinFormAt x (Φ x v) (Φ x w) = ω.bilinFormAt x v w) :
    symplecticChernNumber o hn G₂ ω₂ = symplecticChernNumber o hn G ω := by
  obtain ⟨J, hJ⟩ := hω.exists_compatible
  -- `ω₂` tames the transport of `J` along `Φ`, which `Φ` intertwines with `J`.
  have ht : ω₂.Tames (J.pushforward Φ hΦ) :=
    (ContMDiffTwoForm.pushforward_eq_iff Φ hΦ).2 hΦω ▸ hJ.tames.pushforward Φ hΦ hΦ
  rw [symplecticChernNumber_eq_chernNumber o hn G₂ ht,
    symplecticChernNumber_eq_chernNumber o hn G hJ.tames, chernNumber_def, chernNumber_def,
    J.firstChernClass_pushforward G G₂ Φ hΦ]

/-- **The first Chern number of a pull-back.** For a nondegenerate form `ω` on `V` over a
connected closed surface `M` and a `Cⁿ` map `f : M' → M` from a compact oriented surface, the
first Chern number of the pull-back `(f* V, f* ω)` is the degree of `f` times the first Chern
number of `(V, ω)`. -/
theorem symplecticChernNumber_pullback [PreconnectedSpace M]
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
    {EM' : Type} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [FiniteDimensional ℝ EM']
    [ChartedSpace EM' M'] (o' : HomologicalOrientation M' EM' 2) (hn' : finrank ℝ EM' = 2)
    {ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V} (hω : ω.IsNondegenerate)
    {K : Type*} [FunLike K M' M] [ContinuousMapClass K M' M] (f : K)
    (hf : ContMDiff 𝓘(ℝ, EM') 𝓘(ℝ, EM) n f) :
    symplecticChernNumber o' hn' G (ω.pullback f hf) =
      o'.degree o hn' (ContinuousMap.ofClass f) * symplecticChernNumber o hn G ω := by
  obtain ⟨J, hJ⟩ := hω.exists_compatible
  rw [symplecticChernNumber_eq_chernNumber o' hn' G (hJ.tames.pullback f hf),
    symplecticChernNumber_eq_chernNumber o hn G hJ.tames,
    ← chernNumber_pullback o hn G J.toContinuousComplexStructure.Fiber o' hn' f,
    chernNumber_def, chernNumber_def, J.firstChernClass_pullback G f hf,
    SymplecticGeometry.Bundle.firstChernClass_pullback_coe]

/-- **Symplectic frames on every fibre.** Over a nonempty base, suppose that every fibre of `V`
carries a symplectic frame from the standard space: a linear isomorphism
`Θ : StdSpace κ ≃ V x` with `ω(Θ v, Θ w) = ω₀(v, w)` for `ω₀ = stdForm κ`. Then `ω` is
compatible with some complex structure `J`, the real rank of `V` is twice the cardinality of `κ`,
and the first Chern number of `(V, ω)` is that of the complex bundle `(V, J)` with model
`κ → ℂ`. -/
theorem exists_compatible_symplecticChernNumber_eq_chernNumber [Nonempty M]
    {κ : Type*} [Fintype κ] {ω : ContMDiffTwoForm 𝓘(ℝ, EM) n F V}
    (h : ∀ x, ∃ Θ : StdSpace κ ≃L[ℝ] V x, ∀ v w, ω.bilinFormAt x (Θ v) (Θ w) = stdForm κ v w) :
    ∃ (J : ContMDiffComplexStructure 𝓘(ℝ, EM) n F V)
      (_ : Fact (finrank ℝ F = 2 * finrank ℂ (κ → ℂ))), ω.Compatible J ∧
        symplecticChernNumber o hn G ω =
          chernNumber o hn (κ → ℂ) J.toContinuousComplexStructure.Fiber := by
  obtain ⟨J, hJ⟩ := (ContMDiffTwoForm.isNondegenerate_of_forall_exists (stdForm κ)
    fun x ↦ (h x).elim fun Θ hΘ ↦ ⟨Θ.toLinearEquiv, hΘ⟩).exists_compatible
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨Θ, -⟩ := h x₀
  have : Fact (finrank ℝ F = 2 * finrank ℂ (κ → ℂ)) := by
    refine ⟨?_⟩
    rw [← VectorBundle.finrank_eq ℝ F V x₀,
      ← Θ.toLinearEquiv.finrank_eq, finrank_stdSpace, Module.finrank_fintype_fun_eq_card]
  refine ⟨J, this, hJ, ?_⟩
  rw [← symplecticChernNumber_congr_model o hn G (κ → ℂ) ω,
    symplecticChernNumber_eq_chernNumber o hn (κ → ℂ) hJ.tames]

end Symplectic

/-! ### Direct sums -/

section WhitneySum

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  (o : HomologicalOrientation M EM 2) (hn : finrank ℝ EM = 2) {n : ℕ∞}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle n F₁ V₁ 𝓘(ℝ, EM)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle n F₂ V₂ 𝓘(ℝ, EM)]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (F₁ × F₂) = 2 * finrank ℂ G)]
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ F₁ = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ F₂ = 2 * finrank ℂ G₂)]

/-- **The first Chern number is additive on direct sums of symplectic bundles.** For
nondegenerate forms `ω₁` on `V₁` and `ω₂` on `V₂` over a compact surface with a homological
orientation, the first Chern number of the direct sum `(V₁ ⊕ V₂, ω₁ ⊕ ω₂)` is the sum of those of
`(V₁, ω₁)` and `(V₂, ω₂)`; each of the three may be computed with its own complex model. -/
theorem symplecticChernNumber_whitneySum {ω₁ : ContMDiffTwoForm 𝓘(ℝ, EM) n F₁ V₁}
    {ω₂ : ContMDiffTwoForm 𝓘(ℝ, EM) n F₂ V₂} (hω₁ : ω₁.IsNondegenerate)
    (hω₂ : ω₂.IsNondegenerate) :
    symplecticChernNumber o hn G (ω₁.prod ω₂) =
      symplecticChernNumber o hn G₁ ω₁ + symplecticChernNumber o hn G₂ ω₂ := by
  obtain ⟨J₁, hJ₁⟩ := hω₁.exists_compatible
  obtain ⟨J₂, hJ₂⟩ := hω₂.exists_compatible
  rw [symplecticChernNumber_eq_chernNumber o hn G (hJ₁.prod hJ₂).tames,
    symplecticChernNumber_eq_chernNumber o hn G₁ hJ₁.tames,
    symplecticChernNumber_eq_chernNumber o hn G₂ hJ₂.tames,
    ← chernNumber_congr o hn _
      (J₁.toContinuousComplexStructure.continuous_prodFiberEquivOfIntertwines
        J₂.toContinuousComplexStructure (J₁.prod J₂).toContinuousComplexStructure (f := id)
        (fun x ↦ ContinuousLinearEquiv.refl ℝ _)
        (fun _ _ _ ↦ by simp [ContMDiffComplexStructure.toContinuousComplexStructure_apply])
        G₁ G₂ G
        (continuous_id.congr fun _ ↦ rfl)),
    chernNumber_prod]

end WhitneySum

end Bundle

end SymplecticGeometry
