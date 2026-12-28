/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.AddCircle
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Assoc
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The shear of a pair times the circle

For a pair `(X, A)`, the circle `S = ℝ / pℤ` (`AddCircle p`, `p ≠ 0`) and a continuous map
`h : X → S`, the shear `σ (x, u) = (x, h x + u)` of `X × S` (Tau Ceti's
`TauCeti.prodVAddHomeomorph` is such a map) is a map of the pair `(X × S, A × S ∪ X × ∅)` to
itself. This file shows that, with coefficients in a commutative ring `k`, its map on relative
homology fixes every cross product `a × b` of a class `a ∈ Hₙ(X, A; k)` with a class
`b ∈ H₁(S; k)` (`TopCat.singularHomologyMap_shear_singularHomologyCrossRelPair`). The map `h`
need not be null-homotopic. The claim fails for `b ∈ H₀(S; k)`: the shear sends `a × [pt]` to the
image of `a` under the graph of `h`, followed by the translation by the point.

## Main results

* `TopCat.singularHomologyMap_tensorHom_singularHomologyCrossRelPair`: the naturality of the cross
  product of pairs, with coefficients in `k` and read through the unitor `k ⊗ k ≅ k`, on elements.
* `TopCat.singularHomologyMap_shear_singularHomologyCrossRelPair`: the shear fixes `a × b` for
  `b ∈ H₁(S; k)`.

## Proof

Write `Φ = (id, h)` and `ι₀ = (id, 0)` for the graphs of `h` and of `0`, and
`m ((x, v), u) = (x, v + u)`. Then `σ = m ∘ (Φ × id)` and `id = m ∘ (ι₀ × id)`, so by naturality
`σ_* (a × b) - a × b = m_* (d × b)` for `d = Φ_* a - ι₀_* a`. The projection to `X` kills `d`.
In degree `0` the projection is injective (`TopCat.singularHomologyMap_fst_addCircle_injective`),
so `d = 0`. In degree `i + 1`, `d = c × g` for some `c ∈ Hᵢ(X, A; k)` and the generator `g` of
`H₁(S; k)` (`TopCat.exists_eq_singularHomologyCrossRelPair_singularHomologyGenerator_iff`). Then
`m_* ((c × g) × b) = c × μ_* (g × b)` by the associativity of the cross product
(`TopCat.singularHomologyCrossRelPair_mul_assoc`) and naturality, for the addition
`μ : S × S → S`, and `μ_* (g × b)` lies in `H₂(S; k) = 0`
(`AddCircle.isZero_singularHomology_of_two_le`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Section 8.7, where the shear of `N × S¹` appears.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the cross product
  and the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicTopology

namespace TopCat

section Naturality

universe u

variable {k : Type u} [CommRing k]

/-- **Naturality of the cross product of pairs, on elements.** With coefficients in a commutative
ring `k` and the cross product of pairs read through the unitor `k ⊗ k ≅ k`, for maps of pairs
`f : (X, A) ⟶ (X', A')` and `g : (Y, B) ⟶ (Y', B')`, `a ∈ Hᵢ(X, A; k)` and `b ∈ Hⱼ(Y, B; k)`,
the map of pairs induced by `f × g` sends `a × b` to `f_* a × g_* b`. -/
theorem singularHomologyMap_tensorHom_singularHomologyCrossRelPair {X Y X' Y' : TopCat.{u}}
    {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B') {i j n : ℕ}
    (hij : i + j = n)
    (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) i : ModuleCat.{u} k))
    (b : ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) j : ModuleCat.{u} k)) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (f ⊗ₘ g)
        (mapsTo_tensorHom_preimage_union f g hf hg)) (ModuleCat.of k k) n
      ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom n
        (singularHomologyCrossRelPair X Y A B (ModuleCat.of k k) (ModuleCat.of k k) i j n hij
          (a ⊗ₜ b))) =
      (TopPair.ofSubset (fst X' Y' ⁻¹' A' ∪ snd X' Y' ⁻¹' B')).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom n
        (singularHomologyCrossRelPair X' Y' A' B' (ModuleCat.of k k) (ModuleCat.of k k) i j n hij
          (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) (ModuleCat.of k k) i a ⊗ₜ
            TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) (ModuleCat.of k k) j b)) := by
  have key := singularHomologyCrossRelPair_naturality X Y A B (ModuleCat.of k k)
    (ModuleCat.of k k) i j n hij f hf g hg =≫
      (TopPair.ofSubset (fst X' Y' ⁻¹' A' ∪ snd X' Y' ⁻¹' B')).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom n
  simp only [Category.assoc] at key
  -- The coefficients `k ⊗ k` and `𝟙_ ⊗ 𝟙_` of the two maps agree only up to unfolding, so the
  -- change of coefficients is moved past the map of pairs with `erw`.
  erw [TopPair.singularHomologyMap_singularHomologyCoefficientMap
    (R := ModuleCat.of k k ⊗ ModuleCat.of k k) (λ_ (𝟙_ (ModuleCat.{u} k))).hom] at key
  exact (ConcreteCategory.congr_hom key (a ⊗ₜ b)).symm

end Naturality

section Shear

variable {k : Type} [CommRing k] (X : TopCat.{0}) (A : Set X) (p : ℝ)

/-- The addition of the circle, as a morphism of `TopCat`. -/
private def addMap : of (AddCircle p) ⊗ of (AddCircle p) ⟶ of (AddCircle p) :=
  ofHom ⟨fun z ↦ z.1 + z.2, by fun_prop⟩

private theorem mapsTo_addMap : Set.MapsTo (addMap p)
    (fst (of (AddCircle p)) (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))) ∪
      snd (of (AddCircle p)) (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))) ∅ :=
  fun _ hz ↦ by simp at hz

/-- The map of pairs `((x, v), u) ↦ (x, v + u)` from `((X × S) × S, ...)` to
`(X × S, A × S ∪ X × ∅)`. -/
private def addPairMap :
    TopPair.ofSubset (fst (X ⊗ of (AddCircle p)) (of (AddCircle p)) ⁻¹'
        (fst X (of (AddCircle p)) ⁻¹' A ∪ snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))
        ∪ snd (X ⊗ of (AddCircle p)) (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))) ⟶
      TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
        snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))) :=
  TopPair.ofSubsetMap (α_ X (of (AddCircle p)) (of (AddCircle p))).hom
      (mapsTo_associator_hom_preimage_union X _ _ A ∅ ∅) ≫
    TopPair.ofSubsetMap (𝟙 X ⊗ₘ addMap p)
      (mapsTo_tensorHom_preimage_union (𝟙 X) (addMap p) (fun _ hx ↦ hx : Set.MapsTo (𝟙 X) A A)
        (mapsTo_addMap p))

/-- For a section `(id, f₂)` of the projection `X × S ⟶ X`, a map `g` of `X × S` with
`g = m ∘ ((id, f₂) × id)` sends `a × b` to `m_* ((id, f₂)_* a × b)`, for the map of pairs
`m ((x, v), u) = (x, v + u)`. -/
private theorem singularHomologyMap_crossRelPair_of_section (f₂ : X ⟶ of (AddCircle p))
    (g : X ⊗ of (AddCircle p) ⟶ X ⊗ of (AddCircle p))
    (hg : (lift (𝟙 X) f₂ ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ addMap p) = g)
    (hgA : Set.MapsTo g (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))
      (fst X (of (AddCircle p)) ⁻¹' A ∪ snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))))
    {i j : ℕ} (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) i : ModuleCat.{0} k))
    (b : ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomology (ModuleCat.of k k) j :
      ModuleCat.{0} k)) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap g hgA) (ModuleCat.of k k) (i + j)
      ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
          snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{0} k))).hom (i + j)
        (singularHomologyCrossRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
          (ModuleCat.of k k) i j (i + j) rfl (a ⊗ₜ b))) =
      TopPair.singularHomologyMap (addPairMap X A p) (ModuleCat.of k k) (i + j)
        ((TopPair.ofSubset (fst (X ⊗ of (AddCircle p)) (of (AddCircle p)) ⁻¹'
            (fst X (of (AddCircle p)) ⁻¹' A ∪
              snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))) ∪
            snd (X ⊗ of (AddCircle p)) (of (AddCircle p)) ⁻¹'
              (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
          (λ_ (𝟙_ (ModuleCat.{0} k))).hom (i + j)
          (singularHomologyCrossRelPair (X ⊗ of (AddCircle p)) (of (AddCircle p))
            (fst X (of (AddCircle p)) ⁻¹' A ∪
              snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))) ∅ (ModuleCat.of k k)
            (ModuleCat.of k k) i j (i + j) rfl
            (TopPair.singularHomologyMap (TopPair.ofSubsetMap (lift (𝟙 X) f₂)
              (fun _ hx ↦ Or.inl hx)) (ModuleCat.of k k) i a ⊗ₜ b))) := by
  have hfac : TopPair.ofSubsetMap g hgA =
      TopPair.ofSubsetMap (lift (𝟙 X) f₂ ⊗ₘ 𝟙 _) (mapsTo_tensorHom_preimage_union _ _
        (fun _ hx ↦ Or.inl hx : Set.MapsTo (lift (𝟙 X) f₂) A _)
        (fun _ hx ↦ hx : Set.MapsTo (𝟙 (of (AddCircle p))) ∅ ∅)) ≫ addPairMap X A p := by
    subst hg
    rw [addPairMap, TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl,
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hgA rfl]
    exact (mapsTo_tensorHom_preimage_union (𝟙 X) (addMap p) (fun _ hx ↦ hx : Set.MapsTo (𝟙 X) A A)
      (mapsTo_addMap p)).comp (mapsTo_associator_hom_preimage_union X _ _ A ∅ ∅)
  rw [hfac, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply,
    singularHomologyMap_tensorHom_singularHomologyCrossRelPair, TopPair.ofSubsetMap_id,
    TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]
  exacts [fun _ hx ↦ Or.inl hx, fun _ hx ↦ hx]

variable [NeZero p]

/-- The map of pairs `m ((x, v), u) = (x, v + u)` kills `(c × g) × b` for `g, b ∈ H₁(S; k)`:
it is `c × μ_* (g × b)` for the addition `μ` of the circle, and `H₂(S; k) = 0`. -/
private theorem singularHomologyMap_addPairMap_crossRelPair_crossRelPair (i : ℕ)
    (c : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) i : ModuleCat.{0} k))
    (g b : ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomology
      (ModuleCat.of k k) 1 : ModuleCat.{0} k)) :
    TopPair.singularHomologyMap (addPairMap X A p) (ModuleCat.of k k) (i + 1 + 1)
        ((TopPair.ofSubset (fst (X ⊗ of (AddCircle p)) (of (AddCircle p)) ⁻¹'
            (fst X (of (AddCircle p)) ⁻¹' A ∪
              snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))) ∪
            snd (X ⊗ of (AddCircle p)) (of (AddCircle p)) ⁻¹'
              (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
          (λ_ (𝟙_ (ModuleCat.{0} k))).hom (i + 1 + 1)
          (singularHomologyCrossRelPair (X ⊗ of (AddCircle p)) (of (AddCircle p))
            (fst X (of (AddCircle p)) ⁻¹' A ∪
              snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))) ∅ (ModuleCat.of k k)
            (ModuleCat.of k k) (i + 1) 1 (i + 1 + 1) rfl
            ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪ snd X (of (AddCircle p)) ⁻¹'
                (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
              (λ_ (𝟙_ (ModuleCat.{0} k))).hom (i + 1)
              (singularHomologyCrossRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
                (ModuleCat.of k k) i 1 (i + 1) rfl (c ⊗ₜ g)) ⊗ₜ b))) = 0 := by
  have key := ConcreteCategory.congr_hom (singularHomologyCrossRelPair_mul_assoc X
    (of (AddCircle p)) (of (AddCircle p)) A ∅ ∅ i 1 1 (i + 1) 2 (i + 1 + 1) rfl rfl rfl rfl
    (R := ModuleCat.of k k) (λ_ (𝟙_ (ModuleCat.{0} k))).hom (by monoidal)) ((c ⊗ₜ g) ⊗ₜ b)
  simp only [ConcreteCategory.comp_apply] at key
  rw [addPairMap, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at key
  simp only [ConcreteCategory.comp_apply] at key
  rw [key]
  rw [singularHomologyMap_tensorHom_singularHomologyCrossRelPair (𝟙 X) (fun _ hx ↦ hx)
    (addMap p) (mapsTo_addMap p)]
  have : IsEmpty (TopPair.ofSubset (∅ : Set (of (AddCircle p)))).snd :=
    inferInstanceAs (IsEmpty (∅ : Set (of (AddCircle p))))
  -- `H₂(S, ∅; k)` vanishes, as `H₂(S; k)` does.
  have := ModuleCat.subsingleton_of_isZero
    ((AddCircle.isZero_singularHomology_of_two_le p (ModuleCat.of k k) (q := 2) le_rfl).of_iso
      (asIso ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
        (ModuleCat.of k k) 2)).symm)
  rw [Subsingleton.elim (ConcreteCategory.hom (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (addMap p) (mapsTo_addMap p)) (ModuleCat.of k k) 2) _) 0,
    TensorProduct.tmul_zero,
    map_zero, map_zero]

/-- **The shear of `X × S` by a map to the circle fixes the cross products with `H₁(S)`.** Let
`S = ℝ / pℤ`, let `h : X → S` be continuous and let `σ` be the shear `(x, u) ↦ (x, h x + u)` of
`X × S`, a map of the pair `(X × S, A × S ∪ X × ∅)` to itself. With coefficients in a commutative
ring `k` and the cross product of pairs read through the unitor `k ⊗ k ≅ k`, the map induced by
`σ` sends `a × b` to `a × b` for every `a ∈ Hₙ(X, A; k)` and `b ∈ H₁(S; k)`. -/
theorem singularHomologyMap_shear_singularHomologyCrossRelPair (h : X ⟶ of (AddCircle p))
    (σ : X ⊗ of (AddCircle p) ⟶ X ⊗ of (AddCircle p)) (hσ : ∀ z, σ z = (z.1, h z.1 + z.2))
    (hσA : Set.MapsTo σ (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))
      (fst X (of (AddCircle p)) ⁻¹' A ∪ snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p)))))
    (n : ℕ) (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) n : ModuleCat.{0} k))
    (b : ((TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomology (ModuleCat.of k k) 1 :
      ModuleCat.{0} k)) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap σ hσA) (ModuleCat.of k k) (n + 1)
      ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
          snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{0} k))).hom (n + 1)
        (singularHomologyCrossRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
          (ModuleCat.of k k) n 1 (n + 1) rfl (a ⊗ₜ b))) =
      (TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
          snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{0} k))).hom (n + 1)
        (singularHomologyCrossRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
          (ModuleCat.of k k) n 1 (n + 1) rfl (a ⊗ₜ b)) := by
  -- The shear is `m ∘ (Φ × id)` for the graph `Φ = (id, h)`, and the identity is
  -- `m ∘ (ι₀ × id)` for `ι₀ = (id, 0)`, where `m ((x, v), u) = (x, v + u)`.
  -- The points of `X ⊗ S` are the pairs of `X × S`, so both factorizations hold pointwise by
  -- definition.
  have hΦ := singularHomologyMap_crossRelPair_of_section X A p h σ
    (ConcreteCategory.hom_ext _ _ fun z ↦ by rw [hσ]; rfl) hσA a b
  have hι := singularHomologyMap_crossRelPair_of_section X A p
    (ofHom (ContinuousMap.const X 0)) (𝟙 _)
    (ConcreteCategory.hom_ext _ _ fun z ↦
      (Prod.ext rfl (zero_add z.2) : ((z.1, 0 + z.2) : X × AddCircle p) = z)) (fun _ hz ↦ hz) a b
  -- `TopPair.ofSubsetMap_id` matches the identity of `X ⊗ S` only up to unfolding, hence `erw`,
  -- here and in `hfst` below.
  erw [TopPair.ofSubsetMap_id, TopPair.singularHomologyMap_id, ConcreteCategory.id_apply] at hι
  rw [hΦ, ← sub_eq_zero]
  conv_lhs => rw [hι]
  rw [← map_sub, ← map_sub, ← map_sub, ← TensorProduct.sub_tmul]
  -- `Φ_* a - ι₀_* a` is killed by the projection, since `Φ` and `ι₀` are sections of it.
  have hfst (f₂ : X ⟶ of (AddCircle p)) :
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (fst X (of (AddCircle p)))
          (mapsTo_fst_preimage_union_snd_preimage_empty X (of (AddCircle p)) A))
        (ModuleCat.of k k) n
        (TopPair.singularHomologyMap (TopPair.ofSubsetMap (lift (𝟙 X) f₂)
          (fun _ hx ↦ Or.inl hx)) (ModuleCat.of k k) n a) = a := by
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    erw [
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (fun _ hx ↦ hx) (lift_fst _ _),
      TopPair.ofSubsetMap_id, TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]
  have hd := (map_sub _ _ _).trans
    ((congrArg₂ (· - ·) (hfst h) (hfst (ofHom (ContinuousMap.const X 0)))).trans (sub_self a))
  cases n with
  | zero =>
    rw [singularHomologyMap_fst_addCircle_injective X A p (hd.trans (map_zero _).symm),
      TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  | succ i =>
    obtain ⟨c, hc⟩ := (exists_eq_singularHomologyCrossRelPair_singularHomologyGenerator_iff
      X A p i _).2 hd
    rw [hc]
    exact singularHomologyMap_addPairMap_crossRelPair_crossRelPair X A p i c _ b

end Shear

end TopCat

end
