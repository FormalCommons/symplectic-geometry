/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Algebra
import all TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import SymplecticGeometry.Algebra.Module.IntSMul
import TauCeti.Algebra.DirectSum.Pow

/-!
# The ring of even-degree integral cohomology classes

For a space `X`, the integral cup product `TopCat.integralCup` of Tau Ceti is associative,
unital and graded commutative with the sign `(-1) ^ (p * q)`. In even degrees the sign is `1`, so
the direct sum `⨁ k, H^{2k}(X; ℤ)` is a commutative ring. This file builds it, as Mathlib's
`DirectSum.GCommRing` structure on the family `k ↦ H^{2k}(X; ℤ)`, indexed by half the degree.

## Main definitions

* `TopCat.EvenIntegralCohomology X`: the commutative ring `⨁ k : ℕ, H^{2k}(X; ℤ)`, whose product
  is the cup product and whose unit is the class of the constant cocycle `1`.
* `TopCat.evenIntegralCohomologyOf X k`: the inclusion of `H^{2k}(X; ℤ)`, with
  `evenIntegralCohomologyOf_mul` (and `evenIntegralCohomologyOf_mul_of_add_eq`, with a prescribed
  target degree) and `evenIntegralCohomologyOf_one`; `evenIntegralCohomologyOf_mul_apply` and
  `evenIntegralCohomologyOf_mul_apply_of_add_eq` give the components of a product with a
  homogeneous class.
* `TopCat.EvenIntegralCohomology.gAlgebra`: the graded `ℤ`-algebra structure, with structure map
  `r ↦ r • 1` (`gAlgebra_toFun_apply`), from `mk_zsmul_one_mul` and `mk_mul_mk_zsmul_one`. It is
  not an instance: the `Algebra ℤ` structure it induces through Mathlib's `DirectSum.instAlgebra`
  acts through the `ℤ`-modules of the summands, so it equals the ring's `Ring.toIntAlgebra` only
  propositionally. Proofs install it locally to apply Tau Ceti's lemmas on graded algebras,
  such as `DirectSum.aeval_of_one_apply`, and carry the results back to the default instance.
* `TopCat.evenIntegralCohomologyOf_pow_succ_apply`: by Tau Ceti's
  `DirectSum.of_one_pow_eq_of_apply`, the power `a ^ (k + 1)` of a class of degree two is
  `a ^ k ⌣ a` in degree `2(k + 1)`.
* `TopCat.one_add_evenIntegralCohomologyOf_pow_apply`: the component of degree `2k` of
  `(1 + a) ^ n` is `n.choose k • a ^ k`, by `DirectSum.aeval_of_one_apply`;
  `TopCat.one_add_evenIntegralCohomologyOf_pow_apply_one` is its case `k = 1`, `n • a`.
* `TopCat.evenIntegralCohomologyMap f`: the ring map induced by a continuous map `f : X ⟶ Y`,
  the pull-back in each degree, with `evenIntegralCohomologyMap_of`,
  `evenIntegralCohomologyMap_toAddMonoidHom` (as an additive map, the direct sum of the
  pull-backs), `evenIntegralCohomologyMap_apply` (its degree-`k` component),
  `evenIntegralCohomologyMap_id` and `evenIntegralCohomologyMap_comp`.

A lemma on Tau Ceti's `TopCat.integralCup` comes first: `TopCat.integralCup_heq`, which says
that the product does not depend on the proof that the degrees add up.

The ring map preserves the unit by `TopCat.singularCohomologyMap_integralCohomologyOne`, the
pull-back of the unit class, which Tau Ceti does not state; its proof reads the definition of
`TopCat.integralCohomologyOne` through `import all`.

The graded ring is Tau Ceti's `TauCeti.DirectSum.gRingOfMul` of the cup product and the unit
class, with graded commutativity added. The proofs of its laws and the lemmas on the inclusions
follow Tau Ceti's `TauCeti.NormalizedCubicalChain.gRing` and `TauCeti.cubicalChainLof_mul`,
`TauCeti.cubicalChainLof_one`. The graded `ℤ`-algebra structure follows Tau Ceti's
`LinearMap.cohomologyGAlgebra`, with `mk_zsmul_one_mul` and `mk_mul_mk_zsmul_one` in the roles
of `LinearMap.cohomologyGRing_smul_one_mul` and `LinearMap.cohomologyGRing_mul_smul_one`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §20
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §3.2
-/

public section

noncomputable section

open CategoryTheory DirectSum

namespace TopCat

variable (X : TopCat.{0})

/-- The integral cup product of two classes does not depend on the proof of the equality of
degrees, up to the identification of the target degrees: the two products are heterogeneously
equal. -/
theorem integralCup_heq {p q n n' : ℕ} (h : p + q = n) (h' : p + q = n')
    (a : X.integralCohomology p) (b : X.integralCohomology q) :
    X.integralCup p q n h a b ≍ X.integralCup p q n' h' a b := by
  subst h h'
  rfl

namespace EvenIntegralCohomology

/-- The integral cup product makes the even-degree classes a graded commutative ring. Its product
is the cup product `H^{2i} × H^{2j} → H^{2(i + j)}` and its unit the unit class; Tau Ceti's
`TauCeti.DirectSum.gRingOfMul` fills in the fields that follow from bi-additivity. -/
instance gCommRing : DirectSum.GCommRing fun k : ℕ ↦ ↥(X.integralCohomology (2 * k)) :=
  { TauCeti.DirectSum.gRingOfMul
      (fun i j ↦ LinearMap.toAddMonoidHom'.comp
        (X.integralCup (2 * i) (2 * j) (2 * (i + j)) (by ring)).toAddMonoidHom)
      X.integralCohomologyOne
      (fun {n} b ↦ Sigma.ext (Nat.zero_add n) <|
        (X.integralCup_heq (p := 0) (q := 2 * n) (n := 2 * (0 + n)) (by ring) (zero_add _) _
          b).trans (heq_of_eq (X.integralCup_integralCohomologyOne (2 * n) b)))
      (fun {n} a ↦ Sigma.ext (Nat.add_zero n) <|
        (X.integralCup_heq (p := 2 * n) (q := 0) (n := 2 * (n + 0)) (by ring) (add_zero _) a
          _).trans (heq_of_eq (X.integralCup_integralCohomologyOne_right (2 * n) a)))
      (fun {i j k} a b c ↦ Sigma.ext (Nat.add_assoc i j k) <|
        (heq_of_eq (X.integralCup_assoc (p := 2 * i) (q := 2 * j) (r := 2 * k)
          (m := 2 * (i + j)) (m' := 2 * (j + k)) (n := 2 * (i + j + k)) (by ring) (by ring)
          (by ring) (by ring) a b c)).trans (X.integralCup_heq _ _ _ _)) with
    mul_comm := fun ⟨i, a⟩ ⟨j, b⟩ ↦ Sigma.ext (Nat.add_comm i j) <| by
      have h := X.integralCup_gradedComm (p := 2 * j) (q := 2 * i) (n := 2 * (i + j))
        (by ring) (by ring) b a
      rw [Even.neg_one_pow ⟨2 * j * i, by ring⟩, one_smul] at h
      exact (heq_of_eq h).trans (X.integralCup_heq _ _ _ _) }

/-- The unit of the graded structure is the unit class. -/
@[simp]
theorem gOne_one :
    (GradedMonoid.GOne.one (A := fun k : ℕ ↦ ↥(X.integralCohomology (2 * k)))) =
      X.integralCohomologyOne :=
  (rfl)

/-- The multiplication of the graded structure is the integral cup product. -/
@[simp]
theorem gMul_mul {i j : ℕ} (a : X.integralCohomology (2 * i)) (b : X.integralCohomology (2 * j)) :
    GradedMonoid.GMul.mul (A := fun k : ℕ ↦ ↥(X.integralCohomology (2 * k))) a b =
      X.integralCup (2 * i) (2 * j) (2 * (i + j)) (by ring) a b :=
  (rfl)

/-- Multiplying a class on the left by an integer multiple `r • 1` of the unit class is
multiplication by `r`, in the graded monoid of even-degree classes. -/
theorem mk_zsmul_one_mul (r : ℤ) {i : ℕ} (a : X.integralCohomology (2 * i)) :
    GradedMonoid.mk (A := fun k : ℕ ↦ ↥(X.integralCohomology (2 * k))) 0
        (r • X.integralCohomologyOne) * GradedMonoid.mk i a = GradedMonoid.mk i (r • a) := by
  have h : X.integralCup 0 (2 * i) (2 * i) (zero_add _) (r • X.integralCohomologyOne) a =
      r • a := by
    rw [map_zsmul, LinearMap.zsmul_apply, X.integralCup_integralCohomologyOne]
  exact Sigma.ext (Nat.zero_add i) <| (X.integralCup_heq (p := 0) (q := 2 * i)
    (n := 2 * (0 + i)) (by ring) (zero_add _) _ a).trans (heq_of_eq h)

/-- Multiplying a class on the right by an integer multiple `r • 1` of the unit class is
multiplication by `r`, in the graded monoid of even-degree classes. -/
theorem mk_mul_mk_zsmul_one (r : ℤ) {i : ℕ} (a : X.integralCohomology (2 * i)) :
    GradedMonoid.mk i a * GradedMonoid.mk (A := fun k : ℕ ↦ ↥(X.integralCohomology (2 * k))) 0
        (r • X.integralCohomologyOne) = GradedMonoid.mk i (r • a) := by
  have h : X.integralCup (2 * i) 0 (2 * i) (add_zero _) a (r • X.integralCohomologyOne) =
      r • a := by
    rw [map_zsmul, X.integralCup_integralCohomologyOne_right]
  exact Sigma.ext (Nat.add_zero i) <| (X.integralCup_heq (p := 2 * i) (q := 0)
    (n := 2 * (i + 0)) (by ring) (add_zero _) a _).trans (heq_of_eq h)

/-- The even-degree classes form a graded `ℤ`-algebra, with structure map `r ↦ r • 1` into
degree zero.

This is a definition, not an instance. Mathlib's `DirectSum.instAlgebra` would turn it into an
`Algebra ℤ` structure on the ring whose action is that of the `ℤ`-modules of the summands. That
action is not definitionally the ring's `zsmul`, so the structure would be a second `Algebra ℤ`
instance, equal to `Ring.toIntAlgebra` (`Algebra ℤ R` is a subsingleton) but not definitionally.
Proofs install it locally to apply lemmas on graded algebras, and carry what they get back to
the default instance. -/
abbrev gAlgebra : DirectSum.GAlgebra ℤ fun k : ℕ ↦ ↥(X.integralCohomology (2 * k)) where
  toFun := zmultiplesHom _ X.integralCohomologyOne
  map_one := one_zsmul _
  map_mul r s := by
    simp only [zmultiplesHom_apply]
    rw [← GradedMonoid.mk_mul_mk, mk_zsmul_one_mul, mul_comm r s, mul_zsmul']
  commutes r x := (mk_zsmul_one_mul X r x.2).trans (mk_mul_mk_zsmul_one X r x.2).symm
  -- The action on the graded monoid is that of the module structures, `zsmul` that of the group.
  smul_def r x := (congrArg (GradedMonoid.mk x.1) (int_smul_eq_zsmul _ r x.2)).trans
    (mk_zsmul_one_mul X r x.2).symm

/-- The structure map of the graded `ℤ`-algebra sends `r` to `r • 1`. -/
theorem gAlgebra_toFun_apply (r : ℤ) :
    (gAlgebra X).toFun r = r • X.integralCohomologyOne :=
  (rfl)

end EvenIntegralCohomology

/-- The **even integral cohomology ring** `⨁ k, H^{2k}(X; ℤ)` of a space `X`, indexed by half the
degree. With the integral cup product it is a commutative ring, by Mathlib's instance
`DirectSum.commRing` for the graded structure `EvenIntegralCohomology.gCommRing`. -/
abbrev EvenIntegralCohomology : Type :=
  ⨁ k : ℕ, ↥(X.integralCohomology (2 * k))

/-- The inclusion of `H^{2k}(X; ℤ)` into the even integral cohomology ring. -/
abbrev evenIntegralCohomologyOf (k : ℕ) :
    X.integralCohomology (2 * k) →+ X.EvenIntegralCohomology :=
  DirectSum.of (fun k : ℕ ↦ ↥(X.integralCohomology (2 * k))) k

/-- The product of two homogeneous classes in the even integral cohomology ring is their cup
product. -/
theorem evenIntegralCohomologyOf_mul {i j : ℕ} (a : X.integralCohomology (2 * i))
    (b : X.integralCohomology (2 * j)) :
    X.evenIntegralCohomologyOf i a * X.evenIntegralCohomologyOf j b =
      X.evenIntegralCohomologyOf (i + j)
        (X.integralCup (2 * i) (2 * j) (2 * (i + j)) (by ring) a b) := by
  simp [DirectSum.of_mul_of]

/-- The product of two homogeneous classes of degrees `2i` and `2j` in the even integral cohomology
ring is their cup product, placed in degree `2k` for any `k` with `i + j = k`. -/
theorem evenIntegralCohomologyOf_mul_of_add_eq {i j k : ℕ} (h : i + j = k)
    (a : X.integralCohomology (2 * i)) (b : X.integralCohomology (2 * j)) :
    X.evenIntegralCohomologyOf i a * X.evenIntegralCohomologyOf j b =
      X.evenIntegralCohomologyOf k (X.integralCup (2 * i) (2 * j) (2 * k) (by omega) a b) := by
  subst h
  exact X.evenIntegralCohomologyOf_mul a b

/-- The unit class in degree `0` is the unit of the even integral cohomology ring. -/
theorem evenIntegralCohomologyOf_one :
    X.evenIntegralCohomologyOf 0 X.integralCohomologyOne = 1 := by
  rw [← EvenIntegralCohomology.gOne_one, DirectSum.one_def]

/-- The component of degree `2(i + j)` of the product of a class `a` of degree `2i` with an
element `y` of the even integral cohomology ring is the cup product of `a` with the component of
degree `2j` of `y`. -/
theorem evenIntegralCohomologyOf_mul_apply {i : ℕ} (a : X.integralCohomology (2 * i))
    (y : X.EvenIntegralCohomology) (j : ℕ) :
    (X.evenIntegralCohomologyOf i a * y) (i + j) =
      X.integralCup (2 * i) (2 * j) (2 * (i + j)) (by ring) a (y j) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of l b =>
    rw [evenIntegralCohomologyOf_mul]
    rcases eq_or_ne l j with rfl | hl
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hl),
        map_zero]
  | add y z hy hz =>
    rw [mul_add (X.evenIntegralCohomologyOf i a), DFinsupp.add_apply, DFinsupp.add_apply, hy, hz,
      map_add]

/-- The component of degree `2k` of the product of a class `a` of degree `2i` with an element `y`
of the even integral cohomology ring, for `i + j = k`, is the cup product of `a` with the
component of degree `2j` of `y`. -/
theorem evenIntegralCohomologyOf_mul_apply_of_add_eq {i j k : ℕ} (h : i + j = k)
    (a : X.integralCohomology (2 * i)) (y : X.EvenIntegralCohomology) :
    (X.evenIntegralCohomologyOf i a * y) k =
      X.integralCup (2 * i) (2 * j) (2 * k) (by omega) a (y j) := by
  subst h
  exact X.evenIntegralCohomologyOf_mul_apply a y j

/-- For a class `a` of degree two, the component of degree `2(k + 1)` of `a ^ (k + 1)` is the cup
product of the component of degree `2k` of `a ^ k` with `a`. -/
theorem evenIntegralCohomologyOf_pow_succ_apply (a : X.integralCohomology 2) (k : ℕ) :
    (X.evenIntegralCohomologyOf 1 a ^ (k + 1)) (k + 1) =
      X.integralCup (2 * k) (2 * 1) (2 * (k + 1)) (by ring)
        ((X.evenIntegralCohomologyOf 1 a ^ k) k) a := by
  conv_lhs => rw [pow_succ, DirectSum.of_one_pow_eq_of_apply, evenIntegralCohomologyOf_mul]
  exact DirectSum.of_eq_same _ _

/-- For a class `a` of degree two, the component of degree `2k` of `(1 + a) ^ n` is the binomial
coefficient `n.choose k` times the component of degree `2k` of `a ^ k`. -/
theorem one_add_evenIntegralCohomologyOf_pow_apply (a : X.integralCohomology 2) (n k : ℕ) :
    ((1 + X.evenIntegralCohomologyOf 1 a) ^ n) k =
      (n.choose k : ℤ) • (X.evenIntegralCohomologyOf 1 a ^ k) k := by
  let := EvenIntegralCohomology.gAlgebra X
  have h := DirectSum.aeval_of_one_apply (A := fun k : ℕ ↦ ↥(X.integralCohomology (2 * k))) a
    ((1 + Polynomial.X : Polynomial ℤ) ^ n) k
  simp only [map_pow, map_add, map_one, Polynomial.aeval_X] at h
  rw [h, Polynomial.coeff_one_add_X_pow]
  -- The two sides use the `ℤ`-action of the module structure and that of the group structure.
  exact int_smul_eq_zsmul _ _ _

/-- For a class `a` of degree two, the component of degree two of `(1 + a) ^ n` is `n • a`. -/
theorem one_add_evenIntegralCohomologyOf_pow_apply_one (a : X.integralCohomology 2) (n : ℕ) :
    ((1 + X.evenIntegralCohomologyOf 1 a) ^ n) 1 = (n : ℤ) • a := by
  rw [one_add_evenIntegralCohomologyOf_pow_apply, Nat.choose_one_right, pow_one,
    DirectSum.of_eq_same]

variable {X} {Y Z : TopCat.{0}}

/-- Pulling back along a continuous map sends the unit class to the unit class. -/
@[simp]
theorem singularCohomologyMap_integralCohomologyOne (f : X ⟶ Y) :
    TopCat.singularCohomologyMap f 0 Y.integralCohomologyOne = X.integralCohomologyOne :=
  -- Tau Ceti states no equation for `integralCohomologyOne`, the class of a constant cocycle;
  -- its body, seen through `import all`, is the class that this lemma of Tau Ceti pulls back.
  singularCohomologyMap_homologyπ_constSingularCocycle f ℤ _

/-- The ring map `⨁ k, H^{2k}(Y; ℤ) → ⨁ k, H^{2k}(X; ℤ)` induced by a continuous map
`f : X ⟶ Y`: the pull-back along `f` in each degree. -/
def evenIntegralCohomologyMap (f : X ⟶ Y) :
    Y.EvenIntegralCohomology →+* X.EvenIntegralCohomology :=
  DirectSum.toSemiring
    (fun k ↦ (X.evenIntegralCohomologyOf k).comp
      (TopCat.singularCohomologyMap f (2 * k)).hom.toAddMonoidHom)
    (by
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, EvenIntegralCohomology.gOne_one]
      exact (congrArg _ (singularCohomologyMap_integralCohomologyOne f)).trans
        (evenIntegralCohomologyOf_one X))
    (fun {i j} a b ↦ by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        EvenIntegralCohomology.gMul_mul, evenIntegralCohomologyOf_mul]
      rw [integralCup_naturality])

/-- The ring map induced by `f` sends a homogeneous class to the image of its pull-back. -/
@[simp]
theorem evenIntegralCohomologyMap_of (f : X ⟶ Y) (k : ℕ) (a : Y.integralCohomology (2 * k)) :
    evenIntegralCohomologyMap f (Y.evenIntegralCohomologyOf k a) =
      X.evenIntegralCohomologyOf k (TopCat.singularCohomologyMap f (2 * k) a) := by
  simp only [evenIntegralCohomologyMap, DirectSum.toSemiring_of, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe]

/-- As an additive map, the ring map induced by `f` is the direct sum of the pull-backs along `f`
in each degree. -/
theorem evenIntegralCohomologyMap_toAddMonoidHom (f : X ⟶ Y) :
    (evenIntegralCohomologyMap f).toAddMonoidHom =
      DirectSum.map fun k ↦ (TopCat.singularCohomologyMap f (2 * k)).hom.toAddMonoidHom :=
  DirectSum.addHom_ext fun k a ↦ by simp

/-- The degree-`k` component of the image of a class under the ring map induced by `f` is the
pull-back of its degree-`k` component. -/
@[simp]
theorem evenIntegralCohomologyMap_apply (f : X ⟶ Y) (x : Y.EvenIntegralCohomology) (k : ℕ) :
    evenIntegralCohomologyMap f x k = TopCat.singularCohomologyMap f (2 * k) (x k) :=
  congr($(evenIntegralCohomologyMap_toAddMonoidHom f) x k)

/-- The ring map induced by the identity is the identity. -/
@[simp]
theorem evenIntegralCohomologyMap_id :
    evenIntegralCohomologyMap (𝟙 X) = RingHom.id X.EvenIntegralCohomology :=
  DirectSum.ringHom_ext fun k a ↦ by simp

/-- The ring map induced by a composite is the composite of the ring maps, in the reverse
order. -/
theorem evenIntegralCohomologyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    evenIntegralCohomologyMap (f ≫ g) =
      (evenIntegralCohomologyMap f).comp (evenIntegralCohomologyMap g) :=
  DirectSum.ringHom_ext fun k a ↦ by
    simp [TopCat.singularCohomologyMap_comp_apply]

end TopCat

end
