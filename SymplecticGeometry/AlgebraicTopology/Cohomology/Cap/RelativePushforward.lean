/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.AbsoluteRelative
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Pushforward
public import TauCeti.Algebra.Homology.Embedding.Add

/-!
# Capping relative chains with an absolute cocycle, then pushing forward

For a map of topological pairs `p : P ⟶ Q`, `P = (X, Z)`, and a cocycle `φ` of degree `n` of the
ambient space `X` with coefficients in a commutative ring `K`, this file defines the chain map

`TopPair.absolutePushforwardCapChainMap`: `C_{n+j}(X, Z; A) ⟶ C_j(Q; A)`,
`x ↦ (-1)^(n j) p_*(x ⌢ φ)`,

for any `K`-module `A`, as an instance of Tau Ceti's `TauCeti.ChainComplex.capChainMap`. Capping
with an absolute cochain sends chains of `Z` to chains of `Z`, so it acts on relative chains with
values in relative chains: the cap product is taken along Tau Ceti's right relative
Alexander–Whitney diagonal `TopPair.rightAlexanderWhitneyDiagonal`, with the coefficients acting
through the pairing on relative chains `SSetPair.chainComplexPairing`, and is followed by the chain
map of `p` on relative chains. On homology it is, up to the sign `(-1)^(n j)`, the cap product
`TopPair.absoluteSingularCap` of `Cohomology/Cap/AbsoluteRelative.lean` followed by `p_*`
(`TopPair.homologyMap_absolutePushforwardCapChainMap_comp_extendHomologyIso_hom`).

It is the counterpart of Tau Ceti's `TopPair.pushforwardCapChainMap`, which caps relative chains
with a *relative* cocycle and lands in the absolute chains of the target, and it uses the same sign
`(-1)^(n j)` and the same placement of the target (extended along `embeddingDownAdd n`).

## Main definitions and results

* `TopPair.absolutePushforwardCapChainMap`, with `TopPair.absolutePushforwardCapChainMap_def` and
  its components `TopPair.absolutePushforwardCapChainMap_f_comp_extendXIso_hom`.
* `TopPair.homologyMap_absolutePushforwardCapChainMap_comp_extendHomologyIso_hom`: on homology
  in degree `n + j`, read in `H_j(Q; A)`, the chain map is `(-1)^(n j)` times
  `TopPair.absoluteSingularCap` with the class of `φ`, followed by `p_*`.
* `TopPair.absolutePushforwardCapChainMap_naturality`: naturality in maps of pairs over a square
  `f ≫ p = p' ≫ g`, the cocycle being pulled back along `f`.
* `TopPair.absolutePushforwardCapChainMap_comp_singularChainComplexπ`: for a relative cocycle `φ`
  of `P`, capping with its image in the absolute cochains of `X` is Tau Ceti's
  `TopPair.pushforwardCapChainMap` followed by the quotient map to the relative chains of `Q`;
  `TopPair.absolutePushforwardCapChainMap_chainComplexMap_comp_singularChainComplexπ` is the same
  for the pull-back of that cocycle along a map of pairs `f : P' ⟶ P`.
* `TopPair.singularChainComplexMap_comp_absolutePushforwardCapChainMap_eq_zero`: the composite
  with the chain map of a map of pairs `g : P' ⟶ P` vanishes when `φ` pulls back to zero along
  `g`.

The proof of the naturality follows that of Tau Ceti's `TopPair.pushforwardCapChainMap_naturality`
(`Cohomology/Cap/Pushforward.lean`), with Tau Ceti's
`TopPair.rightAlexanderWhitneyDiagonal_naturality` and `SSetPair.chainComplexPairing_naturality`
in place of their absolute forms. The comparison with `TopPair.pushforwardCapChainMap` follows the
proof of Tau Ceti's `TopPair.absoluteSingularCap_singularCohomologyπ`
(`Cohomology/Cap/AbsoluteRelative.lean`): both chain maps are compared with capping along the
diagonal `C(X, Z) ⟶ C(X, Z) ⊗ C(X, Z)`, through
`TopPair.alexanderWhitneyDiagonal_whiskerLeft_singularChainComplexπ`.
The computation on homology follows the proof of Tau Ceti's
`TopPair.homologyMap_pushforwardCapChainMap_comp_extendHomologyIso_hom`, with the step of
`TopPair.pushforwardCap_eq_cap` (moving `p_*` out of the action through
`TauCeti.ChainComplex.cap_naturality`) for the relative chains of the target.

## References

* [E. H. Spanier, *Algebraic Topology*][Spanier1966], Chapter 5, Section 6 (the cap product
  `C_n(X, A) ⊗ Cᵖ(X) ⟶ C_{n-p}(X, A)`).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3, the relative cap
  product `Cₙ(X, A; R) × Cᵖ(X; R) ⟶ C_{n - p}(X, A; R)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex ComplexShape

universe w

namespace TopPair

variable {K : Type w} [CommRing K] {P Q : TopPair.{w}} (p : P ⟶ Q) (A : ModuleCat.{w} K) (n : ℕ)

/-- **`x ↦ p_*(x ⌢ φ)` on relative chains, as a chain map.** For a map of pairs
`p : P ⟶ Q`, `P = (X, Z)`, and a cocycle `φ` of degree `n` of `X` with coefficients in `K`, the
chain map from the relative chains of `P` to the relative chains of `Q` placed `n` degrees higher
which sends a relative chain `x` of degree `n + j` to `(-1)^(n j) p_*(x ⌢ φ)`, with coefficients in
any `K`-module `A`: capping with `φ` (`TauCeti.ChainComplex.capChainMap`) along the right relative
Alexander–Whitney diagonal, with `K` acting on the relative chains of `P` by the left unitor
`K ⊗ A ≅ A`, followed by the chain map of `p`. -/
def absolutePushforwardCapChainMap
    (φ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    P.singularChainComplex A ⟶ (Q.singularChainComplex A).extend (embeddingDownAdd n) :=
  TauCeti.ChainComplex.capChainMap K (P.rightAlexanderWhitneyDiagonal (λ_ A).inv)
    ((toSSetPair.obj P).chainComplexPairing (λ_ A).hom ≫ singularChainComplexMap p A) n φ hφ

/-- `TopPair.absolutePushforwardCapChainMap` is capping with the cocycle along the right relative
Alexander–Whitney diagonal, with the pairing of coefficients on relative chains followed by the
chain map of `p` as the action. -/
theorem absolutePushforwardCapChainMap_def
    (φ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    absolutePushforwardCapChainMap p A n φ hφ =
      TauCeti.ChainComplex.capChainMap K (P.rightAlexanderWhitneyDiagonal (λ_ A).inv)
        ((toSSetPair.obj P).chainComplexPairing (λ_ A).hom ≫ singularChainComplexMap p A)
        n φ hφ :=
  (rfl)

/-- In degree `m = n + j`, the chain map `TopPair.absolutePushforwardCapChainMap`, read in the
relative chains of `Q` of degree `j`, is `(-1)^(n j)` times `x ↦ p_*(x ⌢ φ)`. -/
@[reassoc (attr := simp)]
theorem absolutePushforwardCapChainMap_f_comp_extendXIso_hom
    (φ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0)
    (j m : ℕ) (h : n + j = m) :
    (absolutePushforwardCapChainMap p A n φ hφ).f m ≫
        ((Q.singularChainComplex A).extendXIso (embeddingDownAdd n)
          (by rw [embeddingDownAdd_f]; omega)).hom =
      ((-1 : ℤ) ^ (n * j)) • TauCeti.ChainComplex.capChain K
        (P.rightAlexanderWhitneyDiagonal (λ_ A).inv)
        ((toSSetPair.obj P).chainComplexPairing (λ_ A).hom ≫ singularChainComplexMap p A)
        n j m h φ :=
  TauCeti.ChainComplex.capChainMap_f_comp_extendXIso_hom _ _ hφ j m h

/-- **`x ↦ p_*(x ⌢ φ)` on relative chains computes the cap product on homology**: for an absolute
cocycle `φ` of degree `n` of `X`, the map that `TopPair.absolutePushforwardCapChainMap` induces on
homology in degree `m = n + q`, read in `H_q(Q; A)`, is `(-1)^(n q)` times the cap product
`TopPair.absoluteSingularCap` with the class of `φ`, `H_m(X, Z; A) ⟶ H_q(X, Z; A)`, followed by
the map `p_*` on relative homology. -/
theorem homologyMap_absolutePushforwardCapChainMap_comp_extendHomologyIso_hom (q m : ℕ)
    (h : n + q = m)
    (φ : (P.fst.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).cycles n) :
    homologyMap (absolutePushforwardCapChainMap p A n
          ((P.fst.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles n φ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) φ)) m ≫
        ((Q.singularChainComplex A).extendHomologyIso (embeddingDownAdd n)
          ((embeddingDownAdd_f n q).trans (by omega))).hom =
      ((-1 : ℤ) ^ (n * q)) • (P.absoluteSingularCap K (λ_ A).inv (λ_ A).hom n q m h
          ((P.fst.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n φ) ≫
        TopPair.singularHomologyMap p A q) := by
  -- Capping with the pairing followed by `p_*` is capping with the pairing, then `p_*` on homology.
  have hcap := TauCeti.ChainComplex.cap_naturality (k := K)
    (P.rightAlexanderWhitneyDiagonal (λ_ A).inv)
    ((toSSetPair.obj P).chainComplexPairing (λ_ A).hom ≫ singularChainComplexMap p A)
    (P.rightAlexanderWhitneyDiagonal (λ_ A).inv)
    ((toSSetPair.obj P).chainComplexPairing (λ_ A).hom)
    (𝟙 _) (𝟙 _) (𝟙 _) (singularChainComplexMap p A) (by simp) (by simp) n q m h
    ((P.fst.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ n φ)
  simp only [op_id, CategoryTheory.Functor.map_id, TauCeti.ChainComplex.linearYonedaFunctor_obj,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
    Category.id_comp] at hcap
  -- The cocycle is an element of the module of cochains, so the general statement is applied up
  -- to unfolding that module and `TopPair.absolutePushforwardCapChainMap` rather than by rewriting.
  refine (TauCeti.ChainComplex.homologyMap_capChainMap_comp_extendHomologyIso_hom (k := K) _ _ q m
    h φ).trans ?_
  rw [absoluteSingularCap_def]
  exact congrArg (((-1 : ℤ) ^ (n * q)) • ·) hcap.symm

/-- **Naturality of `x ↦ p_*(x ⌢ φ)` on relative chains**, the chain-level projection formula:
for maps of pairs `f : P' ⟶ P`, `p' : P' ⟶ Q'` and `g : Q' ⟶ Q` with `f ≫ p = p' ≫ g`, pushing
relative chains forward along `f` and then capping with `φ` and pushing forward along `p` is
capping with the pull-back `f^*φ`, pushing forward along `p'`, and then along `g`. -/
theorem absolutePushforwardCapChainMap_naturality {P' Q' : TopPair.{w}} (f : P' ⟶ P)
    (p' : P' ⟶ Q') (g : Q' ⟶ Q) (hf : f ≫ p = p' ≫ g)
    (φ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    singularChainComplexMap f A ≫ absolutePushforwardCapChainMap p A n φ hφ =
      absolutePushforwardCapChainMap p' A n
          ((SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) (ModuleCat.of K K)).f n ≫ φ)
          (d_comp_f_comp_eq_zero _ hφ) ≫
        extendMap (singularChainComplexMap g A) (embeddingDownAdd n) := by
  -- Pushing forward along `p'` and then `g` is pushing forward along `f` and then `p`.
  have hg : singularChainComplexMap p' A ≫ singularChainComplexMap g A =
      singularChainComplexMap f A ≫ singularChainComplexMap p A := by
    rw [← singularChainComplexMap_comp, ← singularChainComplexMap_comp, hf]
  -- The two sides of the action square differ only in writing the unit `𝟙_ (ModuleCat K)` of the
  -- monoidal structure as `ModuleCat.of K K`; the two are definitionally equal, so `rfl` closes it.
  exact TauCeti.ChainComplex.capChainMap_naturality _ _ _ _ _ _ _ _
    (rightAlexanderWhitneyDiagonal_naturality f (λ_ A).inv)
    (by rw [Category.assoc, hg, ← SSetPair.chainComplexPairing_naturality_assoc]; rfl) hφ

/-- **Comparison with Tau Ceti's `TopPair.pushforwardCapChainMap`**: for a *relative* cocycle `φ`
of `P = (X, Z)`, capping relative chains with its image `π^*φ` in the cochains of `X` and pushing
forward to the relative chains of `Q` is capping with `φ` and pushing forward to the chains of the
ambient space of `Q` (`TopPair.pushforwardCapChainMap` along the map of ambient spaces of `p`),
followed by the quotient map to the relative chains of `Q`. When the subspace of `Q` is empty, that
quotient map is an isomorphism. -/
theorem absolutePushforwardCapChainMap_comp_singularChainComplexπ
    (φ : (P.singularChainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : (P.singularChainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    absolutePushforwardCapChainMap p A n ((P.singularChainComplexπ (ModuleCat.of K K)).f n ≫ φ)
        (d_comp_f_comp_eq_zero _ hφ) =
      P.pushforwardCapChainMap (Hom.fst p) A n φ hφ ≫
        extendMap (Q.singularChainComplexπ A) (embeddingDownAdd n) := by
  -- Both sides are capping with `φ` along the diagonal `C(X, Z) ⟶ C(X, Z) ⊗ C(X, Z)`.
  have h₁ := TauCeti.ChainComplex.capChainMap_naturality (k := K)
    (P.rightAlexanderWhitneyDiagonal (λ_ A).inv ≫
      (P.singularChainComplexπ (ModuleCat.of K K) ▷ P.singularChainComplex A))
    ((toSSetPair.obj P).chainComplexPairing (λ_ A).hom ≫ singularChainComplexMap p A)
    (P.rightAlexanderWhitneyDiagonal (λ_ A).inv)
    ((toSSetPair.obj P).chainComplexPairing (λ_ A).hom ≫ singularChainComplexMap p A)
    (𝟙 _) (P.singularChainComplexπ (ModuleCat.of K K)) (𝟙 _) (𝟙 _)
    (Category.id_comp _) (by simp) hφ
  have h₂ := TauCeti.ChainComplex.capChainMap_naturality (k := K)
    (P.rightAlexanderWhitneyDiagonal (λ_ A).inv ≫
      (P.singularChainComplexπ (ModuleCat.of K K) ▷ P.singularChainComplex A))
    ((toSSetPair.obj P).chainComplexPairing (λ_ A).hom ≫ singularChainComplexMap p A)
    (P.alexanderWhitneyDiagonal (λ_ A).inv)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (λ_ A).hom ≫
      SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst p)) A)
    (𝟙 _) (𝟙 _) (P.singularChainComplexπ A) (Q.singularChainComplexπ A)
    ((Category.id_comp _).trans
      (alexanderWhitneyDiagonal_whiskerLeft_singularChainComplexπ P (λ_ A).inv).symm)
    ((Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (singularChainComplexπ_pair_naturality p A)).trans <|
        (SSetPair.chainComplexπ_chainComplexPairing_assoc (toSSetPair.obj P) (λ_ A).hom _).symm)
    hφ
  rw [Category.id_comp] at h₁ h₂
  rw [extendMap_id, Category.comp_id] at h₁
  rw [absolutePushforwardCapChainMap_def, pushforwardCapChainMap_def, ← h₁, h₂]
  simp

/-- **Comparison with Tau Ceti's `TopPair.pushforwardCapChainMap`, through a map of pairs**: let
`f : P' ⟶ P` and `p' : P' ⟶ Q` be maps of pairs, and `p₀` a map from the ambient space of `P` to
that of `Q` with `f ≫ p₀ = p'` on ambient spaces. For a *relative* cocycle `φ` of `P`, capping the
relative chains of `P'` with the pull-back along `f` of the image of `φ` in the cochains of the
ambient space of `P`, and pushing forward along `p'`, is pushing forward along `f`, capping with
`φ` and pushing forward along `p₀` (`TopPair.pushforwardCapChainMap`), and then the quotient map to
the relative chains of `Q`. The map `p₀` need not send the subspace of `P` into that of `Q`. -/
theorem absolutePushforwardCapChainMap_chainComplexMap_comp_singularChainComplexπ
    {P' : TopPair.{w}} (f : P' ⟶ P) (p' : P' ⟶ Q) (p₀ : P.fst ⟶ Q.fst)
    (hp : Hom.fst f ≫ p₀ = Hom.fst p')
    (φ : (P.singularChainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : (P.singularChainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0) :
    absolutePushforwardCapChainMap p' A n
        ((SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) (ModuleCat.of K K)).f n ≫
          (P.singularChainComplexπ (ModuleCat.of K K)).f n ≫ φ)
        (d_comp_f_comp_eq_zero _ (d_comp_f_comp_eq_zero _ hφ)) =
      singularChainComplexMap f A ≫ P.pushforwardCapChainMap p₀ A n φ hφ ≫
        extendMap (Q.singularChainComplexπ A) (embeddingDownAdd n) := by
  -- The pull-back along `f` of the image of `φ` is the image of the pull-back of `φ`.
  have hπ : (SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst f)) (ModuleCat.of K K)).f n ≫
      (P.singularChainComplexπ (ModuleCat.of K K)).f n ≫ φ =
        (P'.singularChainComplexπ (ModuleCat.of K K)).f n ≫
          (singularChainComplexMap f (ModuleCat.of K K)).f n ≫ φ :=
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ φ) <| (comp_f _ _ n).symm.trans <|
      (congr_hom (singularChainComplexπ_pair_naturality f (ModuleCat.of K K)) n).trans
        (comp_f _ _ n)).trans (Category.assoc _ _ _)
  have hcap : ∀ (φ₁ φ₂ : ((TopCat.toSSet.obj P'.fst).chainComplex (ModuleCat.of K K)).X n ⟶
      ModuleCat.of K K) h₁ h₂, φ₁ = φ₂ →
        absolutePushforwardCapChainMap p' A n φ₁ h₁ = absolutePushforwardCapChainMap p' A n φ₂ h₂ :=
    fun _ _ _ _ h ↦ h ▸ rfl
  have hY : SSet.chainComplexMap (TopCat.toSSet.map (𝟙 Q.fst)) A = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, SSet.chainComplexMap_id]
  have h := pushforwardCapChainMap_naturality P p₀ A n f (Hom.fst p') (𝟙 _)
    (hp.trans (Category.comp_id _).symm) φ hφ
  rw [hY, extendMap_id, Category.comp_id] at h
  rw [hcap _ _ _ (d_comp_f_comp_eq_zero _ (d_comp_f_comp_eq_zero _ hφ)) hπ,
    absolutePushforwardCapChainMap_comp_singularChainComplexπ p' A n _ (d_comp_f_comp_eq_zero _ hφ)]
  exact (congrArg (· ≫ _) h).symm.trans (Category.assoc _ _ _)

/-- **Vanishing on chains along which the cocycle vanishes**: if the cocycle `φ` of `X` pulls back
to zero along a map of pairs `g : P' ⟶ P`, then pushing relative chains forward along `g` and then
applying `TopPair.absolutePushforwardCapChainMap` is zero. -/
theorem singularChainComplexMap_comp_absolutePushforwardCapChainMap_eq_zero {P' : TopPair.{w}}
    (g : P' ⟶ P)
    (φ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K)
    (hφ : ((TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of K K)).d (n + 1) n ≫ φ = 0)
    (hg : (SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst g)) (ModuleCat.of K K)).f n ≫ φ = 0) :
    singularChainComplexMap g A ≫ absolutePushforwardCapChainMap p A n φ hφ = 0 := by
  rw [absolutePushforwardCapChainMap_naturality p A n g (g ≫ p) (𝟙 Q) (Category.comp_id _).symm,
    singularChainComplexMap_id, extendMap_id, Category.comp_id]
  ext m : 1
  by_cases hm : n ≤ m
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [zero_f, ← cancel_mono ((Q.singularChainComplex A).extendXIso
        (embeddingDownAdd n)
        (show (embeddingDownAdd n).f j = n + j by rw [embeddingDownAdd_f]; omega)).hom,
      absolutePushforwardCapChainMap_f_comp_extendXIso_hom _ _ _ _ _ j _ rfl, hg, map_zero,
      smul_zero, Limits.zero_comp]
  · exact ((Q.singularChainComplex A).isZero_extend_embeddingDownAdd_X (by omega)).eq_of_tgt _ _

end TopPair
