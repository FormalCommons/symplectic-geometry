/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic

/-!
# The cap formula of a tube, for any coefficient pairing

Let `E → B` be a real vector bundle with Thom pair `(E, E₀)`, and let `Φ : E → X` be a tube
around a map `f : B → X` with closed image: an open embedding of the total space that is `f` on
the zero section. For a relative class `α ∈ Hᵖ(E, E₀; R, M)`, a class `z ∈ Hₘ(X; T)` and a class
`x ∈ Hₘ(E, E₀; T)` whose image under the map of pairs of the tube is the image of `z` in
`Hₘ(X, X ∖ f(B))`, capping `z` with the tubular extension of `α` gives

`z ⌢ i_!(α) = f_* π_* (x ⌢ α)` in `H_q(X; N)`, `p + q = m`,

for the cap products of any pairing `u : T ⟶ R ⊗ S`, `μ : M ⊗ S ⟶ N` of coefficients.

Tau Ceti's `TauCeti.singularCap_tubeExtension` is the case of `K`-modules paired by the left
unitor with cohomology of `K` with values in `K`, written with the shriek map of the tube. The
proof here has the same three steps as that one: the cap product with the image of a relative
class is the relative cap product with the image of `z` (`TopPair.singularCap_singularCohomologyπ`),
naturality of the relative cap product along the map of pairs of the tube
(`TopPair.singularCap_naturality`), and `TauCeti.singularHomologyFunctor_map_tubeHom`.

## Main results

* `TauCeti.singularCap_tubeExtension_of_comp_eq`: the cap formula, for classes given as
  morphisms into homology, in any abelian monoidal category of coefficients.
* `TauCeti.singularCap_tubeExtension_apply_of_singularHomologyπ_eq`: the same for elements, with
  coefficients in modules over a ring.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (naturality of the cap
  product).
-/

public section

universe u v w

open Bundle CategoryTheory Limits MonoidalCategory Set

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {X : Type w} [TopologicalSpace X] {f : C(B, X)} {Φ : C(TotalSpace F E, X)}

section Morphisms

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N : C}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]
  (k : Type*) [Ring k] [Linear k C] [MonoidalLinear k C]

/-- **The cap formula of a tube, for any pairing.** For a tube `Φ : E → X` around `f`, a relative
class `α ∈ Hᵖ(E, E₀; R, M)` and morphisms `z : Y ⟶ Hₘ(X; T)` and `x : Y ⟶ Hₘ(E, E₀; T)` whose
images in `Hₘ(X, X ∖ f(B))` agree, the first through the restriction and the second through the
map of pairs of the tube, capping `z` with the tubular extension of `α` is capping `x` with `α`
and pushing forward along `π` and then along `f`, for the cap products of the pairing
`(u, μ)`. -/
theorem singularCap_tubeExtension_of_comp_eq (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ S ⟶ N) {p q m : ℕ} (h : p + q = m) (α : (thomPair F E).singularCohomology R k M p)
    {Y : C} (z : Y ⟶ ((AlgebraicTopology.singularHomologyFunctor C m).obj T).obj (TopCat.of X))
    (x : Y ⟶ (thomPair F E).singularHomology T m)
    (hx : z ≫ (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ T m =
      x ≫ TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) T m) :
    z ≫ (TopCat.of X).singularCap k u μ p q m h (tubeExtension R k M F E hΦ hΦf hf p α) =
      x ≫ (thomPair F E).singularCap k u μ p q m h α ≫
        ((AlgebraicTopology.singularHomologyFunctor C q).obj N).map (thomPairProj F E) ≫
          ((AlgebraicTopology.singularHomologyFunctor C q).obj N).map (TopCat.ofHom f) := by
  -- Write `α` as the pull-back through the tube of a class `c` of `(X, X ∖ f(B))`; its tubular
  -- extension is the image of `c` in `Hᵖ(X)`.
  obtain ⟨c, rfl⟩ : ∃ c, TopPair.singularCohomologyMap (tubePairMap F E Φ hΦ.injective hΦf) p c
      = α :=
    ⟨_, by rw [← tubeCohomologyIso_hom R k M F E hΦ hΦf hf p]; exact Iso.inv_hom_id_apply _ α⟩
  rw [tubeExtension_singularCohomologyMap_tubePairMap, ← singularHomologyFunctor_map_tubeHom _ F E
    hΦf, ← tubePairMap_fst F E hΦ.injective hΦf]
  -- Term mode: the ambient space of `(X, X ∖ f(B))` is `TopCat.of X` only after unfolding, and the
  -- instances of the relative cap product of the Thom pair agree with those of
  -- `TopPair.singularCap_naturality` only after unfolding, so neither lemma can rewrite.
  refine (congrArg (z ≫ ·) (TopPair.singularCap_singularCohomologyπ
    (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ) k u μ p q m h c)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [hx, Category.assoc]
  exact congrArg (x ≫ ·) (TopPair.singularCap_naturality _ k u μ p q m h c).symm

end Morphisms

section Elements

variable {K : Type w} [CommRing K] {R S T M N : ModuleCat.{w} K} (k : Type*) [Ring k]
  [Linear k (ModuleCat.{w} K)] [MonoidalLinear k (ModuleCat.{w} K)]

/-- **The cap formula of a tube, for any pairing, applied to a class.** For a tube `Φ : E → X`
around `f`, a relative class `α ∈ Hᵖ(E, E₀; R, M)`, a class `z ∈ Hₘ(X; T)` and a class
`x ∈ Hₘ(E, E₀; T)` that the map of pairs of the tube carries to the image of `z` in
`Hₘ(X, X ∖ f(B))`, `z ⌢ i_!(α) = f_* π_* (x ⌢ α)` for the cap products of the pairing `(u, μ)`. -/
theorem singularCap_tubeExtension_apply_of_singularHomologyπ_eq (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F E b) = f b) (hf : IsClosed (range f)) (u : T ⟶ R ⊗ S)
    (μ : M ⊗ S ⟶ N) {p q m : ℕ} (h : p + q = m) (α : (thomPair F E).singularCohomology R k M p)
    {z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) m).obj T).obj
      (TopCat.of X)}
    {x : ((thomPair F E).singularHomology T m : ModuleCat.{w} K)}
    (hx : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ T m z =
      TopPair.singularHomologyMap (tubePairMap F E Φ hΦ.injective hΦf) T m x) :
    (TopCat.of X).singularCap k u μ p q m h (tubeExtension R k M F E hΦ hΦf hf p α) z =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj N).map (TopCat.ofHom f)
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj N).map
          (thomPairProj F E) ((thomPair F E).singularCap k u μ p q m h α x)) := by
  -- `erw`: the elements are applied through `ConcreteCategory.hom`, while `ModuleCat.ofHom` and
  -- `LinearMap.toSpanSingleton` are stated through `ModuleCat.Hom.hom`.
  have hz : ModuleCat.ofHom (LinearMap.toSpanSingleton K _ z) (1 : K) = z := one_smul K z
  have hx1 : ModuleCat.ofHom (LinearMap.toSpanSingleton K _ x) (1 : K) = x := one_smul K x
  have key := singularCap_tubeExtension_of_comp_eq F E k hΦ hΦf hf u μ h α
    (ModuleCat.ofHom (LinearMap.toSpanSingleton K _ z))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton K _ x))
    (ModuleCat.hom_ext (LinearMap.ext_ring (by
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz, hx1]
      exact hx)))
  have := ConcreteCategory.congr_hom key (1 : K)
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hz, hx1] at this
  exact this

end Elements

end TauCeti
