/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Algebra.Homology.ModuleCat.Basic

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
theirs: the descent to homology goes through the presentation of homology as the cokernel of the
map from boundaries to cycles, first in the second variable and then in the first.

## Main definitions

* `ChainComplex.moduleCatCyclesMap₂`: the product of cycles.
* `ChainComplex.moduleCatHomologyMap₂`: the product on homology.

## Main results

* `ChainComplex.iCycles_moduleCatCyclesMap₂`: the product of cycles is the product of the
  underlying chains.
* `ChainComplex.moduleCatHomologyMap₂_homologyπ`: the product of the classes of two cycles is the
  class of their product.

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

/-- The product with a fixed cycle on the left, on homology. -/
private def moduleCatHomologyMap₂Left (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p) :
    K₂.homology q ⟶ K₀.homology n :=
  (CokernelCofork.IsColimit.desc' (K₂.homologyIsCokernel _ q rfl)
    (ModuleCat.ofHom (moduleCatCyclesMap₂ μ hμ hμl hμr p q n h a) ≫ K₀.homologyπ n) (by
      ext y
      exact homologyπ_moduleCatCyclesMap₂_toCycles_right μ hμ hμl hμr h a _ y)).val

private lemma moduleCatHomologyMap₂Left_homologyπ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    (moduleCatHomologyMap₂Left μ hμ hμl hμr p q n h a).hom ((K₂.homologyπ q).hom b) =
      (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ hμl hμr p q n h a b) :=
  ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc' (K₂.homologyIsCokernel _ q rfl)
    (ModuleCat.ofHom (moduleCatCyclesMap₂ μ hμ hμl hμr p q n h a) ≫ K₀.homologyπ n) _).property b

/-- The product on the left with a cycle, on homology, as a linear function of the cycle. -/
private def moduleCatHomologyMap₂Cycles (p q n : ℕ) (h : p + q = n) :
    K₁.cycles p ⟶ ModuleCat.of R (K₂.homology q →ₗ[R] K₀.homology n) :=
  ModuleCat.ofHom (X := K₁.cycles p)
    { toFun a := (moduleCatHomologyMap₂Left μ hμ hμl hμr p q n h a).hom
      map_add' a a' := LinearMap.ext fun β ↦ by
        obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
        simp only [moduleCatHomologyMap₂Left_homologyπ, map_add, LinearMap.add_apply]
      map_smul' r a := LinearMap.ext fun β ↦ by
        obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
        simp only [moduleCatHomologyMap₂Left_homologyπ, LinearMap.smul_apply, RingHom.id_apply]
        rw [map_smul, LinearMap.smul_apply, map_smul] }

private lemma toCycles_comp_moduleCatHomologyMap₂Cycles (p q n : ℕ) (h : p + q = n) :
    K₁.toCycles ((ComplexShape.down ℕ).prev p) p ≫
      moduleCatHomologyMap₂Cycles μ hμ hμl hμr p q n h = 0 := by
  ext y : 2
  refine LinearMap.ext fun β ↦ ?_
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
  exact (moduleCatHomologyMap₂Left_homologyπ μ hμ hμl hμr p q n h _ b).trans
    (homologyπ_moduleCatCyclesMap₂_toCycles_left μ hμ hμl hμr h _ y b)

/-- **The product on homology** `H_p(K₁) × H_q(K₂) → H_n(K₀)`, `p + q = n`, of a family of
products of chains obeying the Leibniz rule: the class of the product of representing cycles
(`ChainComplex.moduleCatHomologyMap₂_homologyπ`). -/
def moduleCatHomologyMap₂ (p q n : ℕ) (h : p + q = n) :
    K₁.homology p →ₗ[R] K₂.homology q →ₗ[R] K₀.homology n :=
  (CokernelCofork.IsColimit.desc' (K₁.homologyIsCokernel _ p rfl)
    (moduleCatHomologyMap₂Cycles μ hμ hμl hμr p q n h)
    (toCycles_comp_moduleCatHomologyMap₂Cycles μ hμ hμl hμr p q n h)).val.hom

/-- **The product on classes**: the product of the classes of two cycles is the class of their
product. -/
@[simp]
theorem moduleCatHomologyMap₂_homologyπ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    moduleCatHomologyMap₂ μ hμ hμl hμr p q n h ((K₁.homologyπ p).hom a)
        ((K₂.homologyπ q).hom b) =
      (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ hμl hμr p q n h a b) := by
  have hfac := ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc'
    (K₁.homologyIsCokernel _ p rfl) (moduleCatHomologyMap₂Cycles μ hμ hμl hμr p q n h)
    (toCycles_comp_moduleCatHomologyMap₂Cycles μ hμ hμl hμr p q n h)).property a
  rw [moduleCatHomologyMap₂, ← moduleCatHomologyMap₂Left_homologyπ]
  exact LinearMap.congr_fun hfac _

end ChainComplex

end
