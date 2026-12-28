/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Chain maps of simplicial maps that are increasing or injective on faces

Tau Ceti's `TauCeti.OrderedSimplicialChain.map` sends an increasingly enumerated cell to the
chain of the tuple of its image vertices, with the sign of the permutation that sorts them. When
the simplicial map is strictly increasing on every face, no sorting is needed, and the chain map
is the linear extension `Finsupp.lmapDomain` of the map on cells. When it is only injective, each
cell goes to its image cell with a sign `±1`, so the chain map sends the support of a chain onto its
image under the map on cells and changes each coefficient only by a sign. For any simplicial map,
each cell of the image of a chain is spanned by the image of a cell of its support.

## Main results

* `TauCeti.OrderedSimplicialChain.map_eq_lmapDomain_of_strictMonoOn`: the chain map of a
  simplicial map that is strictly increasing on every face is `Finsupp.lmapDomain` of the map on
  cells. Tau Ceti's `TauCeti.OrderedSimplicialChain.map_inclusion_eq_lmapDomain`, for the
  inclusion of a subcomplex, is the case of the identity vertex map; the proof here is that of
  Tau Ceti's lemma, for an arbitrary such simplicial map.
* `TauCeti.OrderedSimplicialChain.exists_mem_support_val_eq_image_of_mem_support_map`: each cell
  in the support of the image of a chain is spanned by the image of a cell in its support.
* `TauCeti.OrderedSimplicialChain.exists_map_single_eq_units_smul_single`,
  `TauCeti.OrderedSimplicialChain.exists_map_apply_map_eq_units_smul`: a simplicial map injective
  on a cell sends it to its image cell times a sign; for a map injective on vertices, the
  coefficient of an image cell is the coefficient of the cell times that sign.
* `TauCeti.OrderedSimplicialChain.map_cast`: the chain map commutes with moving a chain to an
  equal degree.
* `TauCeti.OrderedSimplicialChain.map_injective_of_injective`: the chain map of a simplicial map
  injective on vertices is injective.
* `TauCeti.OrderedSimplicialChain.support_map_of_injective`: for a map injective on vertices, the
  support of the image of a chain is the image of its support.
* `TauCeti.OrderedSimplicialChain.map_surjective`: the chain map is onto in a degree in which every
  cell of the target is the image of a cell on which the map is injective.
-/

public section

noncomputable section

open Finsupp AbstractSimplicialComplex

namespace TauCeti.OrderedSimplicialChain

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- The chain map of a simplicial map that is strictly increasing on every face sends each cell
to its image cell, without a sign: it is `Finsupp.lmapDomain` of the map on cells. -/
theorem map_eq_lmapDomain_of_strictMonoOn (R : Type*) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ σ ∈ K, StrictMonoOn f (↑σ : Set ι)) (n : ℕ) :
    map R f n = lmapDomain R R fun c : RealizationCell K n ↦
      c.map f (hf _ c.val.property).injOn := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single]
  exact map_single_of_strictMonoOn f c (hf _ c.val.property) 1

/-- Each cell in the support of the image `map R f n x` of a chain `x` is spanned by the image
of the vertices of a cell in the support of `x`. -/
theorem exists_mem_support_val_eq_image_of_mem_support_map {R : Type*} [Ring R]
    {f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex} {n : ℕ}
    {x : OrderedSimplicialChain K R n} {d : RealizationCell L n}
    (hd : d ∈ (map R f n x).support) :
    ∃ c ∈ x.support, d.val.val = c.val.val.image f := by
  rw [← x.sum_single, map_finsuppSum] at hd
  obtain ⟨c, hc, hdc⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hd)
  exact ⟨c, hc, val_eq_image_of_mem_support_map_single f hdc⟩

/-- Moving a chain to an equal degree with `LinearEquiv.cast` commutes with the chain map of a
simplicial map. -/
theorem map_cast {R : Type*} [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m n : ℕ} (h : m = n) (x : OrderedSimplicialChain K R m) :
    map R f n (LinearEquiv.cast (R := R) (M := OrderedSimplicialChain K R) h x) =
      LinearEquiv.cast (R := R) (M := OrderedSimplicialChain L R) h (map R f m x) := by
  subst h
  rfl

section Injective

variable {R : Type*} [Ring R]
  {f : PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex} {n : ℕ}

variable (R) in
/-- A simplicial map injective on a cell sends each multiple of that cell to the same multiple of
its image cell, up to a sign `u` that depends only on the cell: the sign of the permutation that
sorts the image vertices. -/
theorem exists_map_single_eq_units_smul_single (c : RealizationCell K n)
    (hc : Set.InjOn f (↑c.val.val : Set ι)) :
    ∃ u : ℤˣ, ∀ r : R, map R f n (single c r) = u • single (c.map f hc) r := by
  obtain ⟨π, hπ⟩ := RealizationCell.exists_perm_of_image_eq (g := f ∘ c.vertexEmbedding)
    (c := c.map f hc) (by
      rw [RealizationCell.val_val_map, ← Finset.image_image, RealizationCell.image_vertexEmbedding])
  refine ⟨Equiv.Perm.sign π, fun r ↦ ?_⟩
  rw [map_single, show f ∘ c.vertexEmbedding = (c.map f hc).vertexEmbedding ∘ π from funext hπ,
    tupleChain_vertexEmbedding_comp, smul_comm, smul_single, smul_eq_mul, mul_one]

variable (R) in
/-- Under a simplicial map that is injective on vertices, the coefficient of the image of a cell
`c` in the image of a chain `x` is the coefficient of `c` in `x`, times a sign `u` that depends
only on `c`. -/
theorem exists_map_apply_map_eq_units_smul (hf : Function.Injective f) (c : RealizationCell K n) :
    ∃ u : ℤˣ, ∀ x : OrderedSimplicialChain K R n, map R f n x (c.map f hf.injOn) = u • x c := by
  obtain ⟨u, hu⟩ := exists_map_single_eq_units_smul_single R c hf.injOn
  refine ⟨u, fun x ↦ ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_apply, hx, hy, add_apply, smul_add]
  | single d r =>
    obtain ⟨v, hv⟩ := exists_map_single_eq_units_smul_single R d hf.injOn
    by_cases hdc : d = c
    · subst hdc
      rw [hu, smul_apply, single_eq_same, single_eq_same]
    · rw [hv, smul_apply, single_eq_of_ne ((RealizationCell.map_injective hf).ne hdc).symm,
        single_eq_of_ne (Ne.symm hdc), smul_zero, smul_zero]

variable (R n) in
/-- The chain map of a simplicial map that is injective on vertices is injective. -/
theorem map_injective_of_injective (hf : Function.Injective f) :
    Function.Injective (map R f n) := by
  intro x y h
  ext c
  obtain ⟨u, hu⟩ := exists_map_apply_map_eq_units_smul R hf c
  have := hu x
  rw [h, hu y] at this
  simpa using congrArg (u⁻¹ • ·) this.symm

/-- Under a simplicial map that is injective on vertices, the support of the image of a chain is
the image of its support under the map on cells. -/
theorem support_map_of_injective (hf : Function.Injective f) (x : OrderedSimplicialChain K R n) :
    (map R f n x).support = x.support.image fun c ↦ c.map f hf.injOn := by
  ext d
  constructor
  · intro hd
    obtain ⟨c, hc, hdc⟩ := exists_mem_support_val_eq_image_of_mem_support_map hd
    refine Finset.mem_image.mpr ⟨c, hc, RealizationCell.ext ?_⟩
    rw [RealizationCell.val_val_map, hdc]
  · intro hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨u, hu⟩ := exists_map_apply_map_eq_units_smul R hf c
    rw [Finsupp.mem_support_iff, hu, Ne, smul_eq_zero_iff_eq]
    exact Finsupp.mem_support_iff.mp hc

/-- The chain map of a simplicial map is onto in degree `n` when every `n`-cell of the target is
the image of an `n`-cell on which the map is injective. -/
theorem map_surjective
    (h : ∀ d : RealizationCell L n, ∃ c hc, RealizationCell.map c f hc = d) :
    Function.Surjective (map R f n) := by
  intro y
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add y z hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ a b⟩
  | single d r =>
    obtain ⟨c, hc, rfl⟩ := h d
    obtain ⟨u, hu⟩ := exists_map_single_eq_units_smul_single R c hc
    exact ⟨u⁻¹ • single c r, by
      rw [Units.smul_def, map_zsmul, hu, ← Units.smul_def, inv_smul_smul]⟩

end Injective

end TauCeti.OrderedSimplicialChain

end
