/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Sum
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Ordered simplicial chains as functions on finite sets

An `n`-cell of an abstract simplicial complex `K` on a linearly ordered vertex type `ι` is a face
of `K` with `n + 1` vertices, so an ordered simplicial `n`-chain of `K` is the same as a finitely
supported function on the finite sets of `ι` that vanishes off the faces of `K` with `n + 1`
elements. This file makes that identification a linear map
`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`, and shows that, with integer coefficients, it
carries the ordered simplicial boundary to the face operator `TauCeti.IntervalDiagram.flagFaceSum`
on functions on finite sets. Boundaries of ordered chains can then be computed with functions on
finite sets, where no complex and no dimension is fixed.

## Main definitions

* `TauCeti.OrderedSimplicialChain.toFinsetFinsupp`: an ordered chain as a function on the finite
  sets of vertices.

## Main results

* `TauCeti.OrderedSimplicialChain.toFinsetFinsupp_injective`: the map is injective.
* `TauCeti.OrderedSimplicialChain.mem_range_toFinsetFinsupp_iff`: its range consists of the
  functions supported on faces of `K` with `n + 1` elements.
* `TauCeti.OrderedSimplicialChain.nonempty_of_mem_support_toFinsetFinsupp`: every set in the
  support of the function of a chain is nonempty.
* `TauCeti.OrderedSimplicialChain.mem_supportedOn_iff_toFinsetFinsupp`: a chain is supported on
  `M` exactly when its function is supported on faces of `M`.
* `TauCeti.OrderedSimplicialChain.toFinsetFinsupp_boundary_single`: for any ring of
  coefficients, the function of the boundary of a multiple of a cell `c` is a signed sum of the
  vertex set of `c` with one vertex removed, by
  `TauCeti.OrderedSimplicialChain.boundary_single_eq_sum_vertices`.
* `TauCeti.OrderedSimplicialChain.toFinsetFinsupp_boundary`: with integer coefficients, it
  carries the boundary `TauCeti.OrderedSimplicialChain.boundary` to
  `TauCeti.IntervalDiagram.flagFaceSum`.
* `TauCeti.OrderedSimplicialChain.toFinsetFinsupp_map_of_forall_mem_support_strictMonoOn`,
  `TauCeti.OrderedSimplicialChain.toFinsetFinsupp_map_of_strictMonoOn`: for a simplicial map that
  is strictly increasing on every cell in the support of a chain, or on every face, it carries the
  chain map to `Finsupp.mapDomain` of the image of finite sets under the vertex map.
* `TauCeti.OrderedSimplicialChain.toFinsetFinsupp_map_inclusion`: in particular, the inclusion
  into a larger complex does not change the function of a chain.
* `PreAbstractSimplicialComplex.mem_and_card_of_mem_support_toFinsetFinsupp`: for a pre-complex
  `K`, the function of an `(n + 1)`-chain of `addSingletons ι K` is supported on the faces of `K`
  with `n + 2` elements.
* `PreAbstractSimplicialComplex.mem_and_card_of_mem_support_of_mem_relativeTopCycles`: the
  function of a relative top cycle of dimension `k` is supported on faces with `k + 1` elements.
* `PreAbstractSimplicialComplex.filter_toFinsetFinsupp_of_mem_relativeTopCycles`: restricting
  the function of a relative top cycle to the faces of `K` changes nothing.
* `PreAbstractSimplicialComplex.toFinsetFinsupp_cast_relativeTopCycles`: a change of degree of
  the relative top cycles by `LinearEquiv.cast` keeps the function of a chain.
* `PreAbstractSimplicialComplex.toFinsetFinsupp_relativeTopCyclesTopEquiv_apply`: the relative
  top cycle of the full complex on a finite type that corresponds to `n : ℤ` is `n` on the set
  of all vertices.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1.
-/

public section

noncomputable section

open Finset

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

namespace TauCeti

namespace OrderedSimplicialChain

open _root_.AbstractSimplicialComplex

section Semiring

variable (R : Type*) [Semiring R] (n : ℕ)

/-- An ordered simplicial `n`-chain of `K` as a finitely supported function on the finite sets of
vertices: the linear map that sends a cell `c` to its vertex set `c.val.val`. -/
def toFinsetFinsupp : OrderedSimplicialChain K R n →ₗ[R] (Finset ι →₀ R) :=
  Finsupp.lmapDomain R R fun c : RealizationCell K n ↦ c.val.val

lemma toFinsetFinsupp_def :
    toFinsetFinsupp (K := K) R n =
      Finsupp.lmapDomain R R fun c : RealizationCell K n ↦ c.val.val := (rfl)

variable {R n}

/-- The function of a multiple of one cell is the same multiple of its vertex set. -/
@[simp]
lemma toFinsetFinsupp_single (c : RealizationCell K n) (a : R) :
    toFinsetFinsupp R n (Finsupp.single c a) = Finsupp.single c.val.val a := by
  rw [toFinsetFinsupp_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The value of the function of a chain at the vertex set of a cell is the coefficient of that
cell in the chain. -/
@[simp]
lemma toFinsetFinsupp_apply_val (x : OrderedSimplicialChain K R n) (c : RealizationCell K n) :
    toFinsetFinsupp R n x c.val.val = x c := by
  rw [toFinsetFinsupp_def, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply_of_injective RealizationCell.val_val_injective x c

/-- The support of the function of a chain is the set of vertex sets of the cells in the support
of the chain. -/
lemma support_toFinsetFinsupp [DecidableEq ι] (x : OrderedSimplicialChain K R n) :
    (toFinsetFinsupp R n x).support = x.support.image fun c ↦ c.val.val := by
  rw [toFinsetFinsupp_def, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_support_of_injective RealizationCell.val_val_injective x

/-- An ordered chain is determined by its function on finite sets. -/
lemma toFinsetFinsupp_injective : Function.Injective (toFinsetFinsupp (K := K) R n) := by
  rw [toFinsetFinsupp_def]
  exact Finsupp.mapDomain_injective RealizationCell.val_val_injective

/-- A function on the finite sets of vertices comes from an ordered `n`-chain of `K` exactly when
every set in its support is a face of `K` with `n + 1` elements. -/
lemma mem_range_toFinsetFinsupp_iff {f : Finset ι →₀ R} :
    f ∈ LinearMap.range (toFinsetFinsupp (K := K) R n) ↔ ∀ s ∈ f.support, s ∈ K ∧ #s = n + 1 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ s hs
    rw [support_toFinsetFinsupp, mem_image] at hs
    obtain ⟨c, -, rfl⟩ := hs
    exact ⟨c.val.property, c.property⟩
  · intro hf
    have hrange : (f.support : Set (Finset ι)) ⊆
        Set.range fun c : RealizationCell K n ↦ c.val.val := fun s hs ↦
      ⟨⟨⟨s, (hf s hs).1⟩, (hf s hs).2⟩, rfl⟩
    exact ⟨Finsupp.comapDomain _ f RealizationCell.val_val_injective.injOn,
      Finsupp.mapDomain_comapDomain _ RealizationCell.val_val_injective f hrange⟩

/-- Each set in the support of the function of an ordered `n`-chain has `n + 1` elements. -/
lemma card_of_mem_support_toFinsetFinsupp (x : OrderedSimplicialChain K R n) {s : Finset ι}
    (hs : s ∈ (toFinsetFinsupp R n x).support) : #s = n + 1 :=
  (mem_range_toFinsetFinsupp_iff.1 (LinearMap.mem_range_self _ x) s hs).2

/-- Each set in the support of the function of an ordered `n`-chain is nonempty, since it has
`n + 1` elements. -/
lemma nonempty_of_mem_support_toFinsetFinsupp (x : OrderedSimplicialChain K R n)
    {s : Finset ι} (hs : s ∈ (toFinsetFinsupp R n x).support) : s.Nonempty :=
  card_pos.mp <| card_of_mem_support_toFinsetFinsupp x hs ▸ n.succ_pos

/-- Moving a chain to an equal degree with `LinearEquiv.cast` does not change its function on
finite sets. -/
lemma toFinsetFinsupp_cast {m : ℕ} (h : m = n) (x : OrderedSimplicialChain K R m) :
    toFinsetFinsupp R n (LinearEquiv.cast (R := R) (M := OrderedSimplicialChain K R) h x) =
      toFinsetFinsupp R m x := by
  subst h
  rfl

/-- A chain is supported on `M` exactly when every set in the support of its function on finite
sets is a face of `M`. -/
lemma mem_supportedOn_iff_toFinsetFinsupp {M : PreAbstractSimplicialComplex ι}
    {x : OrderedSimplicialChain K R n} :
    x ∈ supportedOn K R M n ↔ ∀ σ ∈ (toFinsetFinsupp R n x).support, σ ∈ M := by
  classical
  simp only [mem_supportedOn_iff, support_toFinsetFinsupp, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- The function on finite sets of a chain supported on `M` vanishes at every finite set that is
not a face of `M`. -/
lemma toFinsetFinsupp_apply_eq_zero_of_mem_supportedOn
    {M : PreAbstractSimplicialComplex ι} {x : OrderedSimplicialChain K R n}
    (hx : x ∈ supportedOn K R M n) {σ : Finset ι} (hσ : σ ∉ M) : toFinsetFinsupp R n x σ = 0 :=
  Finsupp.notMem_support_iff.mp fun h ↦ hσ (mem_supportedOn_iff_toFinsetFinsupp.mp hx σ h)

end Semiring

variable [LinearOrder ι]

/-- The function on finite sets of the boundary of a multiple of a cell `c` is the sum, over the
vertices `v` of `c`, of `(-1) ^ k` times that multiple of the vertex set of `c` without `v`, where
`k` is the number of vertices of `c` below `v`. -/
theorem toFinsetFinsupp_boundary_single {R : Type*} [Ring R] {n : ℕ}
    (c : RealizationCell K (n + 1)) (r : R) :
    toFinsetFinsupp R n (boundary R n (Finsupp.single c r)) =
      ∑ v ∈ c.val.val, (-1 : R) ^ #{w ∈ c.val.val | w < v} •
        Finsupp.single (c.val.val.erase v) r := by
  rw [boundary_single_eq_sum_vertices, map_sum, ← sum_coe_sort c.val.val]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, toFinsetFinsupp_single, RealizationCell.face_val_orderIsoOfFin_symm]

/-- The function on finite sets of the boundary of an ordered chain with integer coefficients is
the face operator `TauCeti.IntervalDiagram.flagFaceSum` applied to the function of the chain. -/
theorem toFinsetFinsupp_boundary {n : ℕ} (x : OrderedSimplicialChain K ℤ (n + 1)) :
    toFinsetFinsupp ℤ n (boundary ℤ n x) =
      IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c a =>
    rw [toFinsetFinsupp_single, IntervalDiagram.flagFaceSum_single_of_two_le
      (by rw [c.property]; omega), toFinsetFinsupp_boundary_single, smul_sum]
    simp only [Finsupp.smul_single, smul_eq_mul, one_mul, mul_comm]

/-- The face operator vanishes on the function of an ordered `0`-chain, whose support consists of
singletons. -/
@[simp]
theorem flagFaceSum_toFinsetFinsupp_zero (x : OrderedSimplicialChain K ℤ 0) :
    IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single c a =>
    rw [toFinsetFinsupp_single]
    exact IntervalDiagram.flagFaceSum_single_of_card_le_one c.property.le a

/-- Each set in the support of the face operator applied to the function of an ordered `k`-chain
of `K` is a face of `K` with `k` elements. -/
theorem mem_and_card_of_mem_support_flagFaceSum {k : ℕ} (x : OrderedSimplicialChain K ℤ k)
    {ρ : Finset ι} (hρ : ρ ∈ (IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ k x)).support) :
    ρ ∈ K ∧ #ρ = k := by
  cases k with
  | zero => simp at hρ
  | succ n =>
    rw [← toFinsetFinsupp_boundary] at hρ
    exact mem_range_toFinsetFinsupp_iff.1 (LinearMap.mem_range_self _ _) ρ hρ

/-- For a simplicial map `f` that is strictly increasing on every cell in the support of a chain
`z`, the function on finite sets of the image of `z` is that of `z` pushed forward along
`Finset.image f`. -/
theorem toFinsetFinsupp_map_of_forall_mem_support_strictMonoOn {κ : Type*} [LinearOrder κ]
    {L : AbstractSimplicialComplex κ} {R : Type*} [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (z : OrderedSimplicialChain K R n)
    (hf : ∀ c ∈ z.support, StrictMonoOn f (↑c.val.val : Set ι)) :
    toFinsetFinsupp R n (map R f n z) =
      Finsupp.mapDomain (Finset.image f) (toFinsetFinsupp R n z) := by
  rw [← z.sum_single, Finsupp.sum, map_sum, map_sum, map_sum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [map_single_of_strictMonoOn f c (hf c hc), toFinsetFinsupp_single, toFinsetFinsupp_single,
    Finsupp.mapDomain_single, RealizationCell.val_val_map]

/-- For a simplicial map `f` that is strictly increasing on every face, the function on finite
sets of the image of a chain is that of the chain pushed forward along `Finset.image f`: each
coefficient moves to the image of its vertex set. -/
theorem toFinsetFinsupp_map_of_strictMonoOn {κ : Type*} [LinearOrder κ]
    {L : AbstractSimplicialComplex κ} (R : Type*) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ σ ∈ K, StrictMonoOn f (↑σ : Set ι)) {n : ℕ} (z : OrderedSimplicialChain K R n) :
    toFinsetFinsupp R n (map R f n z) =
      Finsupp.mapDomain (Finset.image f) (toFinsetFinsupp R n z) :=
  toFinsetFinsupp_map_of_forall_mem_support_strictMonoOn f z fun c _ ↦ hf _ c.val.property

/-- The inclusion of `K` into a larger complex `L` does not change the function on finite sets of
a chain. -/
@[simp]
theorem toFinsetFinsupp_map_inclusion {L : AbstractSimplicialComplex ι} (R : Type*) [Ring R]
    (h : K.toPreAbstractSimplicialComplex ≤ L.toPreAbstractSimplicialComplex) {n : ℕ}
    (z : OrderedSimplicialChain K R n) :
    toFinsetFinsupp R n (map R (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) n z) =
      toFinsetFinsupp R n z := by
  rw [toFinsetFinsupp_map_of_strictMonoOn R _ fun _ _ ↦ by
    simpa only [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion] using strictMonoOn_id]
  simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion, Finset.image_id]
  exact Finsupp.mapDomain_id

end OrderedSimplicialChain

end TauCeti

namespace PreAbstractSimplicialComplex

/-- Each set in the support of the function on finite sets of an `(n + 1)`-chain of
`addSingletons ι K` is a face of `K` with `n + 2` vertices. -/
theorem mem_and_card_of_mem_support_toFinsetFinsupp {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (c : TauCeti.OrderedSimplicialChain (addSingletons ι K) ℤ (n + 1)) {σ : Finset ι}
    (hσ : σ ∈ (TauCeti.OrderedSimplicialChain.toFinsetFinsupp ℤ (n + 1) c).support) :
    σ ∈ K ∧ #σ = n + 1 + 1 := by
  obtain ⟨hσK, hσc⟩ := (TauCeti.OrderedSimplicialChain.mem_range_toFinsetFinsupp_iff.1
    (LinearMap.mem_range_self _ c)) σ hσ
  exact ⟨mem_of_mem_addSingletons_of_one_lt_card hσK (by omega), hσc⟩

open TauCeti.OrderedSimplicialChain in
/-- A `k`-chain `z` of `addSingletons ι K` is a relative top cycle of `K`, as a pseudomanifold of
dimension `k`, exactly when its function on finite sets is supported on faces of `K` and the face
operator sends that function to one supported on the boundary subcomplex. In positive degree the
first condition always holds; in degree `0` the second does. -/
theorem mem_relativeTopCycles_iff_toFinsetFinsupp [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ}
    {z : TauCeti.OrderedSimplicialChain (addSingletons ι K) ℤ k} :
    z ∈ K.relativeTopCycles ℤ k ↔
      (∀ σ ∈ (toFinsetFinsupp ℤ k z).support, σ ∈ K) ∧
        ∀ ρ ∈ (TauCeti.IntervalDiagram.flagFaceSum (toFinsetFinsupp ℤ k z)).support,
          ρ ∈ K.pseudomanifoldBoundary k := by
  classical
  cases k with
  | zero =>
    rw [mem_relativeTopCycles_zero_iff, support_toFinsetFinsupp, flagFaceSum_toFinsetFinsupp_zero]
    simp only [Finsupp.support_zero, notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  | succ n =>
    rw [mem_relativeTopCycles_succ_iff]
    refine ⟨fun h => ⟨fun σ hσ => (mem_and_card_of_mem_support_toFinsetFinsupp z hσ).1, ?_⟩,
      fun h τ hτ => h.2 _ ?_⟩
    · intro ρ hρ
      rw [← toFinsetFinsupp_boundary, support_toFinsetFinsupp, mem_image] at hρ
      obtain ⟨τ, hτ, rfl⟩ := hρ
      exact h τ hτ
    · rw [← toFinsetFinsupp_boundary, Finsupp.mem_support_iff, toFinsetFinsupp_apply_val]
      exact Finsupp.mem_support_iff.mp hτ

open TauCeti.OrderedSimplicialChain in
/-- Each set in the support of the function on finite sets of a relative top cycle `z` of `K`, as
a pseudomanifold of dimension `k`, is a face of `K` with `k + 1` elements. Unlike
`mem_and_card_of_mem_support_toFinsetFinsupp`, this covers degree `0`. -/
theorem mem_and_card_of_mem_support_of_mem_relativeTopCycles [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ}
    {z : TauCeti.OrderedSimplicialChain (addSingletons ι K) ℤ k}
    (hz : z ∈ K.relativeTopCycles ℤ k) {σ : Finset ι} (hσ : σ ∈ (toFinsetFinsupp ℤ k z).support) :
    σ ∈ K ∧ #σ = k + 1 :=
  ⟨(mem_relativeTopCycles_iff_toFinsetFinsupp.1 hz).1 σ hσ,
    card_of_mem_support_toFinsetFinsupp z hσ⟩

open TauCeti.OrderedSimplicialChain in
/-- The function on finite sets of a relative top cycle `z` of `K` is supported on the faces of
`K`: restricting it to them changes nothing. -/
theorem filter_toFinsetFinsupp_of_mem_relativeTopCycles [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} [DecidablePred (· ∈ K)] {k : ℕ}
    {z : TauCeti.OrderedSimplicialChain (addSingletons ι K) ℤ k}
    (hz : z ∈ K.relativeTopCycles ℤ k) :
    (toFinsetFinsupp ℤ k z).filter (· ∈ K) = toFinsetFinsupp ℤ k z :=
  (Finsupp.filter_eq_self_iff _ _).mpr fun _ hσ ↦
    (mem_and_card_of_mem_support_of_mem_relativeTopCycles hz (Finsupp.mem_support_iff.mpr hσ)).1

open TauCeti.OrderedSimplicialChain in
/-- The change of degree `LinearEquiv.cast` between the relative top cycles of `K` in two equal
degrees keeps the function on finite sets of a chain: `toFinsetFinsupp_cast` for the submodule of
relative top cycles. -/
theorem toFinsetFinsupp_cast_relativeTopCycles [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {R : Type*} [Ring R] {m n : ℕ} (h : m = n)
    (z : K.relativeTopCycles R m) :
    toFinsetFinsupp R n
        (LinearEquiv.cast (R := R) (M := fun n => K.relativeTopCycles R n) h z).val =
      toFinsetFinsupp R m z.val := by
  subst h
  rfl

open TauCeti.OrderedSimplicialChain in
/-- As a function on finite sets, the image of `n` under
`PreAbstractSimplicialComplex.relativeTopCyclesTopEquiv` is `n` on the set of all vertices. -/
theorem toFinsetFinsupp_relativeTopCyclesTopEquiv_apply [LinearOrder ι] [Fintype ι] {k : ℕ}
    (h : Fintype.card ι = k + 1) (n : ℤ) :
    toFinsetFinsupp ℤ k (relativeTopCyclesTopEquiv h n).val = Finsupp.single univ n := by
  rw [coe_relativeTopCyclesTopEquiv_apply, toFinsetFinsupp_single, topCell_val_val]

end PreAbstractSimplicialComplex

end
