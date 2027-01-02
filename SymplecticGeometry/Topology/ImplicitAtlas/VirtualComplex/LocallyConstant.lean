/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.LocallyConstant
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Basic

/-!
# Multiplying the virtual cochain complex by invariant locally constant functions

Let `𝒜` be an implicit atlas, `B` a finite set of indices, and `f` a family of locally constant
functions `f_(I,J) : D_(I,J,B) → k` on the deformation spaces, one for each interval `I ⊆ J ⊆ B`,
such that each `f_(I,J)` is invariant under the action `deformationAction` of `Γ_B`, and such that
`f_(I',J') ∘ deformationMap = f_(I,J)` for the comparison maps `D_(I,J,B) → D_(I',J',B)`. This
file builds the endomorphism of the virtual cochain complex `C_vir(−; B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplex`) that multiplies the invariant chains of each
partial virtual complex `R_IJ` by `f_(I,J)`.

* `TauCeti.ImplicitAtlas.Core.partialVirtualComplexLocallyConstantSmul`: the endomorphism of
  K-presheaves of `R_IJ` given on each compact set by
  `TauCeti.ImplicitAtlas.invariantChainsLocallyConstantSmul`; it is natural in the compact set by
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplex_map_comp_invariantChainsLocallyConstantSmul`.
* `partialVirtualComplexArrow_comp_partialVirtualComplexLocallyConstantSmul`:
  it commutes with the weighted interval arrows `R_IJ ⟶ R_I'J'`, by
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap_app_comp_invariantChainsLocallyConstantSmul`.
* `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramLocallyConstantSmul`: these endomorphisms as an
  endomorphism of the interval diagram of partial virtual complexes.
* `TauCeti.ImplicitAtlas.Core.virtualComplexLocallyConstantSmul`: the induced endomorphism of flag
  totals (`TopCat.KPresheaf.intervalDiagramTotalMap`), with
  `TauCeti.ImplicitAtlas.Core.virtualComplexLocallyConstantSmul_def`, and its value on the top
  summand `R_BB`:
  `TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexLocallyConstantSmul`.
* At each of the three levels, multiplying by `1` is the identity and multiplying by a product is
  the composite of the multiplications (the lemmas `_one` and `_mul`), from
  `TauCeti.ImplicitAtlas.invariantChainsLocallyConstantSmul_one` and
  `TauCeti.ImplicitAtlas.invariantChainsLocallyConstantSmul_mul`, and for flag totals from
  `TopCat.KPresheaf.intervalDiagramTotalMap_id` and `TopCat.KPresheaf.intervalDiagramTotalMap_comp`.

Pardon multiplies the virtual complex of a top stratum by its locally constant sign in this way,
in the proof of [Pardon2016], Proposition 6.2.3; the specialization to those signs is in
`SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.Sign`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6
  (the virtual cochain complexes) and the proof of Proposition 6.2.3.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)
  (k : Type u) [CommRing k] (d : ℤ)

/-! ### On one partial virtual complex -/

/-- **Multiplication of a partial virtual complex by an invariant locally constant function.** For
`I ⊆ J ⊆ B` and a locally constant `f : D_(I,J,B) → k` invariant under `deformationAction`, the
endomorphism of the K-presheaf `R_IJ` that multiplies, on each compact set `K`, the invariant
relative chains of the deformation pair of `K` by `f`. -/
def partialVirtualComplexLocallyConstantSmul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (f : LocallyConstant (𝒜.deformationSpace I hJB) k)
    (hf : ∀ g : (α : B) → Γ α, f.comap (𝒜.deformationAction I hJB g).toContinuousMap = f) :
    𝒜.partialVirtualComplex k d I hJB ⟶ 𝒜.partialVirtualComplex k d I hJB where
  app K := invariantChainsLocallyConstantSmul ρ k B _ (𝒜.deformationPairFunctor I hJB K.unop) f
    fun g ↦ (𝒜.comap_deformationPairFunctor_map_fst I hJB K.unop f g).trans (hf g)
  naturality _ _ h := 𝒜.partialVirtualComplex_map_comp_invariantChainsLocallyConstantSmul d I hJB f
    (fun K g ↦ (𝒜.comap_deformationPairFunctor_map_fst I hJB K f g).trans (hf g)) h

variable {𝒜 k d}

/-- The component at `K` of the multiplication of `R_IJ` by `f` is the multiplication by `f` of
the invariant chains of the deformation pair of `K`. -/
theorem partialVirtualComplexLocallyConstantSmul_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (f : LocallyConstant (𝒜.deformationSpace I hJB) k)
    (hf : ∀ g : (α : B) → Γ α, f.comap (𝒜.deformationAction I hJB g).toContinuousMap = f)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.partialVirtualComplexLocallyConstantSmul k d I hJB f hf).app K =
      invariantChainsLocallyConstantSmul ρ k B _ (𝒜.deformationPairFunctor I hJB K.unop) f
        fun g ↦ (𝒜.comap_deformationPairFunctor_map_fst I hJB K.unop f g).trans (hf g) :=
  (rfl)

/-- Multiplying `R_IJ` by the constant function `1` is the identity. -/
@[simp]
theorem partialVirtualComplexLocallyConstantSmul_one (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B)
    (hf : ∀ g : (α : B) → Γ α,
      (1 : LocallyConstant (𝒜.deformationSpace I hJB) k).comap
        (𝒜.deformationAction I hJB g).toContinuousMap = 1) :
    𝒜.partialVirtualComplexLocallyConstantSmul k d I hJB 1 hf = 𝟙 _ := by
  ext K : 2
  rw [partialVirtualComplexLocallyConstantSmul_app, NatTrans.id_app]
  exact invariantChainsLocallyConstantSmul_one ..

/-- Multiplying `R_IJ` by a product `f * f'` of invariant locally constant functions is
multiplying by `f` and then by `f'`. -/
theorem partialVirtualComplexLocallyConstantSmul_mul (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (f f' : LocallyConstant (𝒜.deformationSpace I hJB) k)
    (hf : ∀ g : (α : B) → Γ α, f.comap (𝒜.deformationAction I hJB g).toContinuousMap = f)
    (hf' : ∀ g : (α : B) → Γ α, f'.comap (𝒜.deformationAction I hJB g).toContinuousMap = f')
    (hff' : ∀ g : (α : B) → Γ α,
      (f * f').comap (𝒜.deformationAction I hJB g).toContinuousMap = f * f') :
    𝒜.partialVirtualComplexLocallyConstantSmul k d I hJB (f * f') hff' =
      𝒜.partialVirtualComplexLocallyConstantSmul k d I hJB f hf ≫
        𝒜.partialVirtualComplexLocallyConstantSmul k d I hJB f' hf' := by
  ext K : 2
  rw [NatTrans.comp_app, partialVirtualComplexLocallyConstantSmul_app,
    partialVirtualComplexLocallyConstantSmul_app, partialVirtualComplexLocallyConstantSmul_app]
  exact invariantChainsLocallyConstantSmul_mul ..

/-- **The multiplications commute with the weighted interval arrows.** For
`I ⊆ I' ⊆ J' ⊆ J ⊆ B` and invariant locally constant functions `f` on `D_(I,J,B)` and `f'` on
`D_(I',J',B)` with `f' ∘ deformationMap = f`, the interval arrow `R_IJ ⟶ R_I'J'` intertwines the
multiplications by `f` and by `f'`. -/
@[reassoc]
theorem partialVirtualComplexArrow_comp_partialVirtualComplexLocallyConstantSmul
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (f : LocallyConstant (𝒜.deformationSpace I hJB) k)
    (hf : ∀ g : (α : B) → Γ α, f.comap (𝒜.deformationAction I hJB g).toContinuousMap = f)
    (f' : LocallyConstant (𝒜.deformationSpace I' (hJ'J.trans hJB)) k)
    (hf' : ∀ g : (α : B) → Γ α,
      f'.comap (𝒜.deformationAction I' (hJ'J.trans hJB) g).toContinuousMap = f')
    (hff' : ∀ p, f' (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) = f p) :
    𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB ≫
        𝒜.partialVirtualComplexLocallyConstantSmul k d I' (hJ'J.trans hJB) f' hf' =
      𝒜.partialVirtualComplexLocallyConstantSmul k d I hJB f hf ≫
        𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB := by
  rw [partialVirtualComplexArrow_def, Linear.smul_comp, Linear.comp_smul]
  congr 1
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, partialVirtualComplexLocallyConstantSmul_app,
    partialVirtualComplexLocallyConstantSmul_app]
  exact partialVirtualComplexMap_app_comp_invariantChainsLocallyConstantSmul 𝒜 d hII' hI'J' hJ'J
    hJB K f _ f' _ hff'

/-! ### On the interval diagram and the virtual cochain complex -/

variable {B : Finset A}
  (f : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B), LocallyConstant (𝒜.deformationSpace I hJB) k)
  (hf : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α),
    (f I hJB).comap (𝒜.deformationAction I hJB g).toContinuousMap = f I hJB)
  (hff : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hJB : J ⊆ B) p,
    f I' (hJ'J.trans hJB) (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
      f I hJB p)

variable (𝒜 k) in
/-- **Multiplication of the interval diagram of partial virtual complexes by a family of invariant
locally constant functions.** For a family of locally constant functions `f_(I,J)` on the
deformation spaces `D_(I,J,B)`, invariant under `deformationAction` and compatible with the
comparison maps `deformationMap`, the endomorphism of the interval diagram of partial virtual
complexes of `B` that multiplies `R_IJ` by `f_(I,J)`. -/
def partialVirtualDiagramLocallyConstantSmul (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ) :
    𝒜.partialVirtualDiagram k hΓ d B ⟶ 𝒜.partialVirtualDiagram k hΓ d B where
  app x := 𝒜.partialVirtualComplexLocallyConstantSmul k d x.unop.fst.val x.unop.snd.property
    (f _ _) (hf _ _)
  naturality x y g :=
    partialVirtualComplexArrow_comp_partialVirtualComplexLocallyConstantSmul hΓ
      (NonemptyInterval.le_def.1 (leOfHom g.unop)).1 y.unop.fst_le_snd
      (NonemptyInterval.le_def.1 (leOfHom g.unop)).2 x.unop.snd.property _ _ _ _
      (hff _ y.unop.fst_le_snd _ _)

-- Not `@[simp]`, for the reason given at `TauCeti.ImplicitAtlas.Core.Shrinking.
-- partialVirtualDiagramHom_app`.
/-- The component at an interval `I ⊆ J` of the multiplication of the interval diagram is the
multiplication of `R_IJ` by `f_(I,J)`. -/
theorem partialVirtualDiagramLocallyConstantSmul_app (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (d : ℤ) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property ⟶
        𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property)
      ((𝒜.partialVirtualDiagramLocallyConstantSmul k f hf hff hΓ d).app x)
      (𝒜.partialVirtualComplexLocallyConstantSmul k d x.unop.fst.val x.unop.snd.property
        (f _ _) (hf _ _)) :=
  (rfl)

/-- Multiplying the interval diagram of partial virtual complexes by the constant family `1` is
the identity. -/
@[simp]
theorem partialVirtualDiagramLocallyConstantSmul_one (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (d : ℤ)
    (hf : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α),
      (1 : LocallyConstant (𝒜.deformationSpace I hJB) k).comap
        (𝒜.deformationAction I hJB g).toContinuousMap = 1)
    (hff : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
      (hJB : J ⊆ B) p,
      (1 : LocallyConstant (𝒜.deformationSpace I' (hJ'J.trans hJB)) k)
          (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
        (1 : LocallyConstant (𝒜.deformationSpace I hJB) k) p) :
    𝒜.partialVirtualDiagramLocallyConstantSmul k (fun _ _ _ ↦ 1) hf hff hΓ d = 𝟙 _ := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  exact (partialVirtualDiagramLocallyConstantSmul_app _ _ _ hΓ d x).trans
    (partialVirtualComplexLocallyConstantSmul_one _ _ _)

/-- Multiplying the interval diagram of partial virtual complexes by the product `f * f'` of two
families is multiplying by `f` and then by `f'`. -/
theorem partialVirtualDiagramLocallyConstantSmul_mul (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (d : ℤ)
    (f' : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B),
      LocallyConstant (𝒜.deformationSpace I hJB) k)
    (hf' : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α),
      (f' I hJB).comap (𝒜.deformationAction I hJB g).toContinuousMap = f' I hJB)
    (hff' : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
      (hJB : J ⊆ B) p,
      f' I' (hJ'J.trans hJB) (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
        f' I hJB p)
    (hm : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α),
      (f I hJB * f' I hJB).comap (𝒜.deformationAction I hJB g).toContinuousMap =
        f I hJB * f' I hJB)
    (hmm : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
      (hJB : J ⊆ B) p,
      (f I' (hJ'J.trans hJB) * f' I' (hJ'J.trans hJB))
          (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
        (f I hJB * f' I hJB) p) :
    𝒜.partialVirtualDiagramLocallyConstantSmul k (fun I _ hJB ↦ f I hJB * f' I hJB) hm hmm hΓ d =
      𝒜.partialVirtualDiagramLocallyConstantSmul k f hf hff hΓ d ≫
        𝒜.partialVirtualDiagramLocallyConstantSmul k f' hf' hff' hΓ d := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  exact (partialVirtualDiagramLocallyConstantSmul_app _ _ _ hΓ d x).trans
    (partialVirtualComplexLocallyConstantSmul_mul _ _ _ _ (hf _ _) (hf' _ _) _)

variable (𝒜 k) in
/-- **Multiplication of the virtual cochain complex by a family of invariant locally constant
functions.** For a family of locally constant functions `f_(I,J)` on the deformation spaces
`D_(I,J,B)`, invariant under `deformationAction` and compatible with the comparison maps
`deformationMap`, the endomorphism of the K-presheaf `C_vir(−; B)` that multiplies the summands
`R_IJ` of the flag total by `f_(I,J)`: the map of flag totals
(`TopCat.KPresheaf.intervalDiagramTotalMap`) of `partialVirtualDiagramLocallyConstantSmul`. -/
def virtualComplexLocallyConstantSmul (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ) :
    𝒜.virtualComplex k hΓ d B ⟶ 𝒜.virtualComplex k hΓ d B :=
  TopCat.KPresheaf.intervalDiagramTotalMap _
    (𝒜.partialVirtualDiagramLocallyConstantSmul k f hf hff hΓ d)

/-- The multiplication of the virtual cochain complex is the map of flag totals of the
multiplication of the interval diagram of partial virtual complexes. -/
theorem virtualComplexLocallyConstantSmul_def (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ) :
    𝒜.virtualComplexLocallyConstantSmul k f hf hff hΓ d =
      TopCat.KPresheaf.intervalDiagramTotalMap _
        (𝒜.partialVirtualDiagramLocallyConstantSmul k f hf hff hΓ d) :=
  (rfl)

/-- Multiplying the virtual cochain complex by the constant family `1` is the identity. -/
@[simp]
theorem virtualComplexLocallyConstantSmul_one (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)
    (hf : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α),
      (1 : LocallyConstant (𝒜.deformationSpace I hJB) k).comap
        (𝒜.deformationAction I hJB g).toContinuousMap = 1)
    (hff : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
      (hJB : J ⊆ B) p,
      (1 : LocallyConstant (𝒜.deformationSpace I' (hJ'J.trans hJB)) k)
          (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
        (1 : LocallyConstant (𝒜.deformationSpace I hJB) k) p) :
    𝒜.virtualComplexLocallyConstantSmul k (fun _ _ _ ↦ 1) hf hff hΓ d = 𝟙 _ := by
  rw [virtualComplexLocallyConstantSmul_def, partialVirtualDiagramLocallyConstantSmul_one]
  exact TopCat.KPresheaf.intervalDiagramTotalMap_id _ _

/-- Multiplying the virtual cochain complex by the product `f * f'` of two families is multiplying
by `f` and then by `f'`. -/
theorem virtualComplexLocallyConstantSmul_mul (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)
    (f' : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B),
      LocallyConstant (𝒜.deformationSpace I hJB) k)
    (hf' : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α),
      (f' I hJB).comap (𝒜.deformationAction I hJB g).toContinuousMap = f' I hJB)
    (hff' : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
      (hJB : J ⊆ B) p,
      f' I' (hJ'J.trans hJB) (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
        f' I hJB p)
    (hm : ∀ (I : Finset A) {J : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α),
      (f I hJB * f' I hJB).comap (𝒜.deformationAction I hJB g).toContinuousMap =
        f I hJB * f' I hJB)
    (hmm : ∀ {I I' J J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
      (hJB : J ⊆ B) p,
      (f I' (hJ'J.trans hJB) * f' I' (hJ'J.trans hJB))
          (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
        (f I hJB * f' I hJB) p) :
    𝒜.virtualComplexLocallyConstantSmul k (fun I _ hJB ↦ f I hJB * f' I hJB) hm hmm hΓ d =
      𝒜.virtualComplexLocallyConstantSmul k f hf hff hΓ d ≫
        𝒜.virtualComplexLocallyConstantSmul k f' hf' hff' hΓ d := by
  rw [virtualComplexLocallyConstantSmul_def, virtualComplexLocallyConstantSmul_def,
    virtualComplexLocallyConstantSmul_def,
    partialVirtualDiagramLocallyConstantSmul_mul f hf hff hΓ d f' hf' hff']
  exact TopCat.KPresheaf.intervalDiagramTotalMap_comp _ _ _

/-- **The multiplication on the top summand.** On the summand `R_BB` of `C_vir(−; B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), the multiplication of the virtual cochain
complex is the multiplication of `R_BB` by `f_(B,B)`. -/
@[reassoc]
theorem virtualComplexTopι_comp_virtualComplexLocallyConstantSmul
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ) :
    𝒜.virtualComplexTopι k hΓ d B ≫ 𝒜.virtualComplexLocallyConstantSmul k f hf hff hΓ d =
      𝒜.partialVirtualComplexLocallyConstantSmul k d B (subset_refl B) (f B (subset_refl B))
          (hf B (subset_refl B)) ≫
        𝒜.virtualComplexTopι k hΓ d B := by
  rw [virtualComplexTopι_eq_intervalDiagramTotalVertexι, virtualComplexLocallyConstantSmul_def]
  -- The component of the map of diagrams at `[⊤, ⊤]` is the multiplication of `R_BB` only by
  -- `partialVirtualDiagramLocallyConstantSmul_app`, a `rfl` lemma stated at a value of the
  -- diagram, so the naturality of the vertex inclusion is applied by unification.
  exact TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap _ (⊤ : Set.Iic B)
    (𝒜.partialVirtualDiagramLocallyConstantSmul k f hf hff hΓ d)

end TauCeti.ImplicitAtlas.Core
