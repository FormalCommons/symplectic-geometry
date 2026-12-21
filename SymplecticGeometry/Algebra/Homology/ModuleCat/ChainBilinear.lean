/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import SymplecticGeometry.Algebra.Homology.ModuleCat.HomologyDesc

/-!
# Products on the homology of chain complexes of modules

Let `K₁`, `K₂` and `K₀` be `ℕ`-indexed chain complexes of modules over a commutative ring `R`,
and let `μ p q n h : K₁_p → K₂_q → K₀_n`, for `h : p + q = n`, be a family of bilinear maps
obeying the **Leibniz rule** for the differentials, which lower the degree:

`∂ (μ a b) = μ (∂ a) b + (-1) ^ p • μ a (∂ b)`  for `a` of degree `p`.

Since `K₀` has no degree `-1`, the rule is given in three hypotheses: `hμ` for `a` and `b` both of
positive degree, `hμl` for `a` of degree `0`, where the first term is absent, and `hμr` for `b`
of degree `0`, where the second is.

Such a family makes the product of two cycles a cycle
(`ChainComplex.moduleCatCyclesMap₂`), and the product of a boundary and a cycle, in either order,
a boundary. So it descends to an `R`-bilinear map `H_p(K₁) × H_q(K₂) → H_n(K₀)` on homology
(`ChainComplex.moduleCatHomologyMap₂`), computed on classes of cycles by the product of
representatives (`ChainComplex.moduleCatHomologyMap₂_homologyπ`). An example is the staircase
product of relative ordered simplicial chains,
`TauCeti.OrderedSimplicialChain.relativeStaircaseProdCycles`.

This is the analogue for chain complexes of Tau Ceti's products on the cohomology of cochain
complexes, `TauCeti.CochainComplex.moduleCatCyclesMap₂` and
`TauCeti.CochainComplex.moduleCatHomologyMap₂`, and the constructions and proofs here adapt
theirs, among them `TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk`,
`TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂` and
`TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range`. The descent to
homology is the step shared with cochain complexes,
`HomologicalComplex.moduleCatDescHomology₂`, applied to the product of cycles followed by the
class map.

Tau Ceti's `HomologicalComplex.homologyCross` is the product on homology of a chain map out of the
tensor product complex `K₁ ⊗ K₂`. The product here is meant for families given degree by degree,
such as the staircase product, whose target is not a tensor product complex; where a product is a
chain map out of `K₁ ⊗ K₂`, use `homologyCross` and its API instead.

## Main definitions

* `ChainComplex.moduleCatCyclesMap₂`: the product of cycles.
* `ChainComplex.moduleCatHomologyMap₂`: the product on homology.

## Main results

* `ChainComplex.iCycles_moduleCatCyclesMap₂`: the product of cycles is the product of the
  underlying chains.
* `ChainComplex.moduleCatHomologyMap₂_homologyπ`: the product of the classes of two cycles is the
  class of their product.
* `ChainComplex.moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk`: the same for cycles given as
  elements of the chain modules.
* `ChainComplex.homologyMap_moduleCatHomologyMap₂`: naturality under chain maps intertwining the
  products.
* `ChainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range`: naturality under chain maps
  intertwining the products up to boundaries on cycles.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.B (the boundary of a cross product
  of chains).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {R : Type u} [CommRing R] {K₁ K₂ K₀ : ChainComplex (ModuleCat.{v} R) ℕ}
  (μ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₀.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q + 1 = n) (a : K₁.X (p + 1)) (b : K₂.X (q + 1)),
    (K₀.d (n + 1) n).hom (μ (p + 1) (q + 1) (n + 1) (by omega) a b) =
      μ p (q + 1) n (by omega) ((K₁.d (p + 1) p).hom a) b +
        (-1 : ℤ) ^ (p + 1) • μ (p + 1) q n (by omega) a ((K₂.d (q + 1) q).hom b))
  (hμl : ∀ (q : ℕ) (a : K₁.X 0) (b : K₂.X (q + 1)),
    (K₀.d (q + 1) q).hom (μ 0 (q + 1) (q + 1) (zero_add _) a b) =
      μ 0 q q (zero_add q) a ((K₂.d (q + 1) q).hom b))
  (hμr : ∀ (p : ℕ) (a : K₁.X (p + 1)) (b : K₂.X 0),
    (K₀.d (p + 1) p).hom (μ (p + 1) 0 (p + 1) (add_zero _) a b) =
      μ p 0 p (add_zero p) ((K₁.d (p + 1) p).hom a) b)

include hμ hμl hμr in
/-- The product of two cycles is a cycle: every differential out of its degree vanishes on it. -/
private lemma d_apply_μ_iCycles {p q n : ℕ} (h : p + q = n) (a : K₁.cycles p) (b : K₂.cycles q)
    (j : ℕ) :
    (K₀.d n j).hom (μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b)) = 0 := by
  by_cases hnj : (ComplexShape.down ℕ).Rel n j
  · obtain rfl : j + 1 = n := hnj
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = j := by omega
      rw [hμl]
      simp
    · obtain rfl : p = j := by omega
      rw [hμr]
      simp
    · rw [hμ p q j (by omega)]
      simp
  · simp [K₀.shape _ _ hnj]

/-- **The product of cycles**: for a family of products of chains obeying the Leibniz rule, the
product of the underlying chains of two cycles, as a cycle. -/
def moduleCatCyclesMap₂ (p q n : ℕ) (h : p + q = n) :
    K₁.cycles p →ₗ[R] K₂.cycles q →ₗ[R] K₀.cycles n :=
  LinearMap.mk₂ R
    (fun a b ↦ K₀.moduleCatCyclesMk (μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b))
      _ rfl (d_apply_μ_iCycles μ hμ hμl hμr h a b _))
    (fun a a' b ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun r a b ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun a b b' ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun r a b ↦ K₀.moduleCat_iCycles_injective n (by simp))

/-- On underlying chains, the product of cycles is the product of chains. -/
@[simp]
theorem iCycles_moduleCatCyclesMap₂ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    (K₀.iCycles n).hom (moduleCatCyclesMap₂ μ hμ hμl hμr p q n h a b) =
      μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b) := by
  simp [moduleCatCyclesMap₂]

/-- A boundary times a cycle has zero class. -/
private lemma homologyπ_moduleCatCyclesMap₂_toCycles_left {p q n : ℕ} (h : p + q = n) (i : ℕ)
    (y : K₁.X i) (b : K₂.cycles q) :
    (K₀.homologyπ n).hom
      (moduleCatCyclesMap₂ μ hμ hμl hμr p q n h ((K₁.toCycles i p).hom y) b) = 0 := by
  by_cases hip : (ComplexShape.down ℕ).Rel i p
  · obtain rfl : p + 1 = i := hip
    -- by the Leibniz rule, `∂ y ⊠ b = ∂ (y ⊠ b)`
    have key : moduleCatCyclesMap₂ μ hμ hμl hμr p q n h ((K₁.toCycles (p + 1) p).hom y) b =
        (K₀.toCycles (n + 1) n).hom (μ (p + 1) q (n + 1) (by omega) y ((K₂.iCycles q).hom b)) := by
      apply K₀.moduleCat_iCycles_injective
      rcases q with _ | q
      · obtain rfl : p = n := by omega
        simp [hμr]
      · simp [hμ p q n (by omega)]
    rw [key]
    exact (K₀.moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp) _).2 ⟨_, rfl⟩
  · rw [K₁.toCycles_eq_zero hip]
    simp

/-- A cycle times a boundary has zero class. -/
private lemma homologyπ_moduleCatCyclesMap₂_toCycles_right {p q n : ℕ} (h : p + q = n)
    (a : K₁.cycles p) (i : ℕ) (y : K₂.X i) :
    (K₀.homologyπ n).hom
      (moduleCatCyclesMap₂ μ hμ hμl hμr p q n h a ((K₂.toCycles i q).hom y)) = 0 := by
  by_cases hiq : (ComplexShape.down ℕ).Rel i q
  · obtain rfl : q + 1 = i := hiq
    -- by the Leibniz rule, `a ⊠ ∂ y = (-1) ^ p • ∂ (a ⊠ y)`
    have key : moduleCatCyclesMap₂ μ hμ hμl hμr p q n h a ((K₂.toCycles (q + 1) q).hom y) =
        (K₀.toCycles (n + 1) n).hom
          ((-1 : ℤ) ^ p • μ p (q + 1) (n + 1) (by omega) ((K₁.iCycles p).hom a) y) := by
      apply K₀.moduleCat_iCycles_injective
      rcases p with _ | p
      · obtain rfl : q = n := by omega
        simp [hμl]
      · simp [hμ p q n (by omega), smul_smul, ← mul_pow]
    rw [key]
    exact (K₀.moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp) _).2 ⟨_, rfl⟩
  · rw [K₂.toCycles_eq_zero hiq]
    simp

/-- **The product on homology** `H_p(K₁) × H_q(K₂) → H_n(K₀)`, `p + q = n`, of a family of
products of chains obeying the Leibniz rule: the class of the product of representing cycles
(`ChainComplex.moduleCatHomologyMap₂_homologyπ`). -/
def moduleCatHomologyMap₂ (p q n : ℕ) (h : p + q = n) :
    K₁.homology p →ₗ[R] K₂.homology q →ₗ[R] K₀.homology n :=
  moduleCatDescHomology₂ ((moduleCatCyclesMap₂ μ hμ hμl hμr p q n h).compr₂ (K₀.homologyπ n).hom)
    (fun y b ↦ homologyπ_moduleCatCyclesMap₂_toCycles_left μ hμ hμl hμr h _ y b)
    (fun a y ↦ homologyπ_moduleCatCyclesMap₂_toCycles_right μ hμ hμl hμr h a _ y)

/-- **The product on classes**: the product of the classes of two cycles is the class of their
product. -/
@[simp]
theorem moduleCatHomologyMap₂_homologyπ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    moduleCatHomologyMap₂ μ hμ hμl hμr p q n h ((K₁.homologyπ p).hom a)
        ((K₂.homologyπ q).hom b) =
      (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ hμl hμr p q n h a b) := by
  -- `rw` with `moduleCatDescHomology₂_homologyπ` fails to match the instances on `K₀.homology n`
  rw [moduleCatHomologyMap₂]
  exact (moduleCatDescHomology₂_homologyπ _ _ _ a b).trans (LinearMap.compr₂_apply _ _ a b)

/-- **The product on classes of elements**: the product of the classes of two cycles given as
elements of the chain modules is the class of their product. -/
theorem moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk {p q n : ℕ} (h : p + q = n)
    (x : K₁.X p) (m₁ : ℕ) (hm₁ : (ComplexShape.down ℕ).next p = m₁) (hx : (K₁.d p m₁).hom x = 0)
    (y : K₂.X q) (m₂ : ℕ) (hm₂ : (ComplexShape.down ℕ).next q = m₂) (hy : (K₂.d q m₂).hom y = 0) :
    moduleCatHomologyMap₂ μ hμ hμl hμr p q n h
        ((K₁.homologyπ p).hom (K₁.moduleCatCyclesMk x m₁ hm₁ hx))
        ((K₂.homologyπ q).hom (K₂.moduleCatCyclesMk y m₂ hm₂ hy)) =
      (K₀.homologyπ n).hom (K₀.moduleCatCyclesMk (μ p q n h x y) _ rfl (by
        simpa using d_apply_μ_iCycles μ hμ hμl hμr h (K₁.moduleCatCyclesMk x m₁ hm₁ hx)
          (K₂.moduleCatCyclesMk y m₂ hm₂ hy) ((ComplexShape.down ℕ).next n))) := by
  rw [moduleCatHomologyMap₂_homologyπ]
  congr 1
  apply K₀.moduleCat_iCycles_injective
  simp

section Naturality

variable {L₁ L₂ L₀ : ChainComplex (ModuleCat.{v} R) ℕ}
  (ν : ∀ p q n : ℕ, p + q = n → L₁.X p →ₗ[R] L₂.X q →ₗ[R] L₀.X n)
  (hν : ∀ (p q n : ℕ) (h : p + q + 1 = n) (a : L₁.X (p + 1)) (b : L₂.X (q + 1)),
    (L₀.d (n + 1) n).hom (ν (p + 1) (q + 1) (n + 1) (by omega) a b) =
      ν p (q + 1) n (by omega) ((L₁.d (p + 1) p).hom a) b +
        (-1 : ℤ) ^ (p + 1) • ν (p + 1) q n (by omega) a ((L₂.d (q + 1) q).hom b))
  (hνl : ∀ (q : ℕ) (a : L₁.X 0) (b : L₂.X (q + 1)),
    (L₀.d (q + 1) q).hom (ν 0 (q + 1) (q + 1) (zero_add _) a b) =
      ν 0 q q (zero_add q) a ((L₂.d (q + 1) q).hom b))
  (hνr : ∀ (p : ℕ) (a : L₁.X (p + 1)) (b : L₂.X 0),
    (L₀.d (p + 1) p).hom (ν (p + 1) 0 (p + 1) (add_zero _) a b) =
      ν p 0 p (add_zero p) ((L₁.d (p + 1) p).hom a) b)
  (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (f₀ : K₀ ⟶ L₀)

/-- **Naturality of the product on homology, up to boundaries.** Chain maps `f₁`, `f₂` and `f₀`
such that, for all cycles `a` and `b`, the difference `f₀ (μ a b) - ν (f₁ a) (f₂ b)` is a boundary
intertwine the induced products on homology. The boundary may be taken from any degree `k`; the
differential `d k n` vanishes unless `k = n + 1`. -/
theorem homologyMap_moduleCatHomologyMap₂_of_sub_mem_range {p q n : ℕ} (k : ℕ) (h : p + q = n)
    (hf : ∀ (a : K₁.X p) (b : K₂.X q), (K₁.d p (p - 1)).hom a = 0 → (K₂.d q (q - 1)).hom b = 0 →
      (f₀.f n).hom (μ p q n h a b) - ν p q n h ((f₁.f p).hom a) ((f₂.f q).hom b) ∈
        LinearMap.range (L₀.d k n).hom)
    (α : K₁.homology p) (β : K₂.homology q) :
    (homologyMap f₀ n).hom (moduleCatHomologyMap₂ μ hμ hμl hμr p q n h α β) =
      moduleCatHomologyMap₂ ν hν hνl hνr p q n h ((homologyMap f₁ p).hom α)
        ((homologyMap f₂ q).hom β) := by
  obtain ⟨a, rfl⟩ := K₁.moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
  obtain ⟨x, hx⟩ := hf ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b) (by simp) (by simp)
  simp only [moduleCat_homologyMap_homologyπ, moduleCatHomologyMap₂_homologyπ]
  exact L₀.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d x (by simp [hx])

/-- **Naturality of the product on homology.** Chain maps `f₁`, `f₂` and `f₀` such that
`f₀ (μ a b) = ν (f₁ a) (f₂ b)` on chains intertwine the induced products on homology. -/
theorem homologyMap_moduleCatHomologyMap₂
    (hf : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
      (f₀.f n).hom (μ p q n h a b) = ν p q n h ((f₁.f p).hom a) ((f₂.f q).hom b))
    (p q n : ℕ) (h : p + q = n) (α : K₁.homology p) (β : K₂.homology q) :
    (homologyMap f₀ n).hom (moduleCatHomologyMap₂ μ hμ hμl hμr p q n h α β) =
      moduleCatHomologyMap₂ ν hν hνl hνr p q n h ((homologyMap f₁ p).hom α)
        ((homologyMap f₂ q).hom β) :=
  homologyMap_moduleCatHomologyMap₂_of_sub_mem_range μ hμ hμl hμr ν hν hνl hνr f₁ f₂ f₀ n h
    (fun a b _ _ ↦ by simp [hf]) α β

end Naturality

end ChainComplex

end
