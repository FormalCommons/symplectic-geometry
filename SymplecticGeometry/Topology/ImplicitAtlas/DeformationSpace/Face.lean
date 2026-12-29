/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Slice
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Quadrant
import SymplecticGeometry.AlgebraicTopology.Singular.PairHomotopy
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.OnePoint
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.Topology.ImplicitAtlas.DeformationSpace.LocalHomology

/-!
# Local homology of a deformation space along its faces

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) and `I ⊆ J ⊆ B`
finite sets of indices. The deformation space `D_(I,J,B)`
(`TauCeti.ImplicitAtlas.Core.deformationSpace`) is locally a topological manifold with corners,
whose corner coordinates are the parameters `t_α`, `α ∈ I`
(`TauCeti.ImplicitAtlasWithBoundary.exists_homeomorph_deformationSpace`). Its faces are the sets
where some `t_α`, `α ∈ I`, vanishes.

This file proves that local homology of `D_(I,J,B)` vanishes at the points of these faces: if
`t_α = 0` at `p` for some `α ∈ I`, then `Hₖ(D_(I,J,B), D_(I,J,B) ∖ {p}) = 0` in every degree, with
coefficients in any object of an abelian category with coproducts
(`isZero_localHomology_deformationSpace_singleton_of_param_eq_zero`, in the namespace
`TauCeti.ImplicitAtlasWithBoundary`).
In a corner chart at `p` the point has a vanishing corner coordinate, and the local homology of a
corner chart vanishes at such points
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_prod_quadrant`); near the boundary `∂X_J` the
normal coordinate of the half-space is one more corner coordinate
(`TauCeti.isZero_localHomology_singleton_of_homeomorph_prod_nnreal_quadrant`). The case split
follows the proof of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isCompact_deformationSpace`.

The hypothesis `I ⊆ J` cannot be dropped: a parameter `t_α` with `α ∈ I ∖ J` vanishes at every
point, while `D_(I,J,B) = D_(I ∩ J,J,B)` has points off its faces.

With coefficients in a module, the vanishing extends to every closed subset `W` of the union of
the faces, compact or not (`isZero_localHomology_deformationSpace_of_subset_face`): local homology
of `D_(I,J,B)` along compact sets is bounded above
(`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_of_isCompact_deformationSpace`), so the
pointwise vanishing gives the vanishing along `W`
(`SymplecticGeometry.isZero_localHomology_of_isClosed_of_isZero_singleton`). Hence the open part
`D⁺` of `D_(I,J,B)` where every `t_α`, `α ∈ I`, is positive
(`TauCeti.ImplicitAtlas.Core.deformationSpacePos`) computes the local homology of `D_(I,J,B)`
along every closed set `T`: the inclusion `(D⁺, D⁺ ∖ T) ⟶ (D_(I,J,B), D_(I,J,B) ∖ T)` is an
isomorphism on homology (`isIso_localHomologyMap_deformationSpacePos`), since `T ∖ D⁺` is a closed
subset of the faces (`TauCeti.isIso_localHomologyMap_of_isZero_diff_range`). This applies to the
supports `Z_K` of closed sets `K ⊆ X`, which are closed.

Together with the product decomposition of `D⁺`, this shows that the slice at `t = 1_I`
(`TauCeti.ImplicitAtlasWithBoundary.deformationSlice`) induces a quasi-isomorphism of relative
singular chains `C_•(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ deformationSlice⁻¹ Z_K; N) ⟶
C_•(D_(I,J,B), D_(I,J,B) ∖ Z_K; N)` for every closed `K ⊆ X`
(`quasiIso_singularChainComplexMap_deformationSlice`). In the coordinates
`D⁺ ≃ₜ ℝ_{>0}^I × E_(B ∖ I) × Y_IJ` of
`TauCeti.ImplicitAtlasWithBoundary.deformationSpacePosHomeomorph`, the slice into `D⁺` is
`q ↦ (1_I, q)`, the projection onto `(e', x)` is a left inverse of it, and the straight-line
homotopy from `1_I` to `t` in the convex set `ℝ_{>0}^I` joins its composite with the projection
to the identity. Whether a point of `D⁺` lies in `Z_K` does not depend on `t`
(`val_deformationSpacePosHomeomorph_symm_snd_mem_deformationSupport_iff`),
so these are maps and homotopies of pairs, and the slice into `D⁺` is a homotopy equivalence of
pairs onto `(D⁺, D⁺ ∖ Z_K)` (`TopPair.quasiIso_singularChainComplexMap`). Its composite with the
inclusion of `D⁺` is the slice. All maps here are maps of spaces: no orientation of `ℝ_{>0}^I`
enters, so the quasi-isomorphism carries no sign. The same holds for the slice of an implicit
atlas (`TauCeti.ImplicitAtlas.quasiIso_singularChainComplexMap_deformationSlice`), seen as an
implicit atlas with empty boundary, such as the boundary atlas of an implicit atlas with boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Section 4.2 (deformation spaces
  are topological manifolds with corners) and Section 4.3.
-/

public section

open CategoryTheory Limits Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas (positiveIndices)

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {I J B : Finset A}
  {𝒞 : Type*} [Category 𝒞] [HasCoproducts.{u} 𝒞] [Abelian 𝒞] (R : 𝒞)

/-- **Local homology of a deformation space vanishes at the points of its faces.** For an implicit
atlas with boundary and `I ⊆ J ⊆ B`, let `p = (e, t, x)` be a point of the deformation space
`D_(I,J,B)` whose parameter `t_α` vanishes for some `α ∈ I`. Then the local homology
`Hₖ(D_(I,J,B), D_(I,J,B) ∖ {p})` with coefficients in `R` vanishes in every degree `k`. -/
theorem isZero_localHomology_deformationSpace_singleton_of_param_eq_zero (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {p : 𝒜.deformationSpace I hJB} {α : A} (hα : α ∈ I)
    (hp : p.val.2.1 ⟨α, hJB (hIJ hα)⟩ = 0) (k : ℕ) : IsZero (localHomology R {p} k) := by
  rcases exists_homeomorph_deformationSpace hIJ hJB p with
    ⟨m, ⟨-, U, O, hU, hpU, hO, φ, hφ⟩ | ⟨-, U, O, hU, hpU, hO, φ, hφ⟩⟩
  · refine isZero_localHomology_singleton_of_homeomorph_prod_quadrant R hU hO φ hpU
      (j := ⟨α, hα⟩) ?_ k
    rw [hφ]
    exact hp
  · refine isZero_localHomology_singleton_of_homeomorph_prod_nnreal_quadrant R hU hO φ hpU
      (j := ⟨α, hα⟩) ?_ k
    rw [hφ]
    exact hp

section Module

variable {Λ : Type u} [Ring Λ] (N : ModuleCat.{u} Λ)

/-- **Local homology of a deformation space vanishes along closed subsets of its faces.** For an
implicit atlas with boundary and `I ⊆ J ⊆ B`, let `W` be a closed subset of the deformation space
`D_(I,J,B)`, compact or not, at each point of which some parameter `t_α`, `α ∈ I`, vanishes. Then
the local homology `Hₖ(D_(I,J,B), D_(I,J,B) ∖ W)` with coefficients in a module `N` vanishes in
every degree `k`. -/
theorem isZero_localHomology_deformationSpace_of_subset_face (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {W : Set (𝒜.deformationSpace I hJB)} (hW : IsClosed W)
    (hWI : ∀ p ∈ W, ∃ α : I, p.val.2.1 ⟨α, hJB (hIJ α.property)⟩ = 0) (k : ℕ) :
    IsZero (localHomology N W k) :=
  SymplecticGeometry.isZero_localHomology_of_isClosed_of_isZero_singleton N hW
    (fun p hp k ↦ by
      obtain ⟨α, hα⟩ := hWI p hp
      exact isZero_localHomology_deformationSpace_singleton_of_param_eq_zero N hIJ hJB α.property
        hα k)
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_deformationSpace N hJB
      (Int.self_le_toNat _) hK hk) k

/-- **The positive part of a deformation space computes its local homology along closed sets.**
For an implicit atlas with boundary and `I ⊆ J ⊆ B`, let `D⁺` be the open part of the deformation
space `D_(I,J,B)` where every parameter `t_α`, `α ∈ I`, is positive, and `T` a closed subset of
`D_(I,J,B)`. Then the inclusion of pairs `(D⁺, D⁺ ∖ T) ⟶ (D_(I,J,B), D_(I,J,B) ∖ T)` is an
isomorphism on singular homology with coefficients in a module `N`, in every degree. This applies
to the support `Z_K` of every closed `K ⊆ X`
(`TauCeti.ImplicitAtlas.Core.isClosed_deformationSupport`). -/
theorem isIso_localHomologyMap_deformationSpacePos (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {T : Set (𝒜.deformationSpace I hJB)} (hT : IsClosed T) (k : ℕ) :
    IsIso (localHomologyMap N (ContinuousMap.subtypeVal (𝒜.deformationSpacePos hIJ hJB))
      (T := T) subset_rfl k) := by
  have hD := 𝒜.isOpen_deformationSpacePos hIJ hJB
  -- the part of `T` outside `D⁺` is a closed subset of the faces
  have hW (k : ℕ) : IsZero (localHomology N (T \ range (ContinuousMap.subtypeVal
      (𝒜.deformationSpacePos hIJ hJB))) k) := by
    rw [show range (ContinuousMap.subtypeVal (𝒜.deformationSpacePos hIJ hJB)) =
        𝒜.deformationSpacePos hIJ hJB by ext; simp]
    exact isZero_localHomology_deformationSpace_of_subset_face N hIJ hJB
      (hT.sdiff hD) (fun p hp ↦ ImplicitAtlas.Core.notMem_deformationSpacePos_iff.1 hp.2) k
  exact isIso_localHomologyMap_of_isZero_diff_range N _ hD.isOpenEmbedding_subtypeVal rfl hT k
    (hW k) (hW (k + 1))

/-- **The slice at `t = 1_I` computes the local homology of a deformation space along the
supports.** For an implicit atlas with boundary, `I ⊆ J ⊆ B` and a closed set `K ⊆ X`, the slice
`E_(B ∖ I) × Y_IJ → D_(I,J,B)` at `t = 1_I` (`deformationSlice`), as a map of pairs
`(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ deformationSlice⁻¹ Z_K) ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)`,
induces a quasi-isomorphism of relative singular chain complexes with coefficients in a module
`N`. -/
theorem quasiIso_singularChainComplexMap_deformationSlice (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {K : Set X} (hK : IsClosed K) :
    QuasiIso (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap
        (B := (𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ)
        (B' := (𝒜.deformationSupport I hJB K)ᶜ) (TopCat.ofHom (𝒜.deformationSlice hIJ hJB))
        fun _ hq ↦ hq) N) := by
  set Φ := 𝒜.deformationSpacePosHomeomorph hIJ hJB
  set Z := 𝒜.deformationSupport I hJB K
  let ι := ContinuousMap.subtypeVal (𝒜.deformationSpacePos hIJ hJB)
  -- the slice into `D⁺`, and the projection of `D⁺` onto its coordinates `(e', x)`
  let s : C(((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ, 𝒜.deformationSpacePos hIJ hJB) :=
    ⟨fun q ↦ Φ.symm (fun _ ↦ ⟨1, one_pos⟩, q),
      Φ.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let r : C(𝒜.deformationSpacePos hIJ hJB, ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :=
    ⟨fun p ↦ (Φ p).2, continuous_snd.comp Φ.continuous⟩
  have hs : MapsTo (TopCat.ofHom s) (𝒜.deformationSlice hIJ hJB ⁻¹' Z)ᶜ (ι ⁻¹' Z)ᶜ :=
    fun q hq h ↦ hq (by rwa [mem_preimage, deformationSlice_apply])
  have hr : MapsTo (TopCat.ofHom r) (ι ⁻¹' Z)ᶜ (𝒜.deformationSlice hIJ hJB ⁻¹' Z)ᶜ :=
    fun p hp h ↦ hp <| by
      rw [mem_preimage, deformationSlice_apply] at h
      exact (val_deformationSpacePosHomeomorph_symm_snd_mem_deformationSupport_iff _ p).1 h
  have hι : MapsTo (TopCat.ofHom ι) (ι ⁻¹' Z)ᶜ Zᶜ := fun _ hp ↦ hp
  -- the slice into `D⁺` is a homotopy equivalence of pairs, with homotopy inverse `r`
  have hsr : TopPair.ofSubsetMap _ hs ≫ TopPair.ofSubsetMap _ hr = 𝟙 _ := by
    refine (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hs hr
      (fun _ hq ↦ by simpa using hq) (g'' := 𝟙 _) ?_).trans (TopPair.ofSubsetMap_id _)
    ext q
    · simp [s, r]
    · simp [s, r]
  -- the straight-line homotopy from `t = 1_I` to `t`, in the coordinates of `D⁺`
  have ht (τ : unitInterval) (t : Ioi (0 : ℝ)) : 0 < 1 - (τ : ℝ) + τ * t := by
    simpa using convex_Ioi (0 : ℝ) (mem_Ioi.2 one_pos) t.property (sub_nonneg.2 τ.property.2)
      τ.property.1 (sub_add_cancel 1 _)
  have hq₁ : QuasiIso (TopPair.singularChainComplexMap (TopPair.ofSubsetMap _ hs) N) := by
    refine TopPair.quasiIso_singularChainComplexMap _ (TopPair.ofSubsetMap _ hr)
      (.ofEq hsr) (.ofHomotopyFst
        { toFun x := Φ.symm (fun α ↦ ⟨_, ht x.1 ((Φ x.2).1 α)⟩, (Φ x.2).2)
          continuous_toFun := by
            have := Φ.continuous
            fun_prop
          map_zero_left p := by simp [s, r]
          map_one_left p := by simp } fun τ x h ↦ x.property ?_) N
    exact (val_deformationSpacePosHomeomorph_symm_snd_mem_deformationSupport_iff _ _).1 h
  -- the inclusion of `D⁺` is an isomorphism on local homology along `Z_K`
  have hq₂ : QuasiIso (TopPair.singularChainComplexMap (TopPair.ofSubsetMap _ hι) N) := by
    refine (TopPair.quasiIso_singularChainComplexMap_iff _ _).2 fun n ↦ ?_
    have h := isIso_localHomologyMap_deformationSpacePos N hIJ hJB
      (𝒜.toCore.isClosed_deformationSupport hK) n
    rw [localHomologyMap_def] at h
    -- relative singular homology is, by definition, the homology of the relative chains
    exact h
  have hcomp : TopPair.ofSubsetMap _ hs ≫ TopPair.ofSubsetMap _ hι =
      TopPair.ofSubsetMap (B := (𝒜.deformationSlice hIJ hJB ⁻¹' Z)ᶜ) (B' := Zᶜ)
        (TopCat.ofHom (𝒜.deformationSlice hIJ hJB)) fun _ hq ↦ hq :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hs hι _ (by
      ext q : 1
      simp [s, ι, Φ, deformationSlice_apply])
  rw [← hcomp, TopPair.singularChainComplexMap_comp]
  infer_instance

end Module

end TauCeti.ImplicitAtlasWithBoundary

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {d : ℤ}
  {𝒜 : ImplicitAtlas Γ E ρ T act X d} {I J B : Finset A}
  {Λ : Type u} [Ring Λ] (N : ModuleCat.{u} Λ)

/-- **The slice of an implicit atlas computes the local homology of its deformation spaces.** For
an implicit atlas, `I ⊆ J ⊆ B` and a closed set `K ⊆ X`, the slice
`E_(B ∖ I) × Y_IJ → D_(I,J,B)` at `t = 1_I` (`TauCeti.ImplicitAtlas.deformationSlice`), as a map
of pairs `(E_(B ∖ I) × Y_IJ, E_(B ∖ I) × Y_IJ ∖ deformationSlice⁻¹ Z_K) ⟶
(D_(I,J,B), D_(I,J,B) ∖ Z_K)`, induces a quasi-isomorphism of relative singular chain complexes
with coefficients in a module `N`: this is
`TauCeti.ImplicitAtlasWithBoundary.quasiIso_singularChainComplexMap_deformationSlice` for the atlas
seen as an implicit atlas with empty boundary, whose deformation spaces and supports are those of
the atlas. -/
theorem quasiIso_singularChainComplexMap_deformationSlice (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {K : Set X} (hK : IsClosed K) :
    QuasiIso (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap
        (B := (𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ)
        (B' := (𝒜.deformationSupport I hJB K)ᶜ) (TopCat.ofHom (𝒜.deformationSlice hIJ hJB))
        fun _ hq ↦ hq) N) := by
  set 𝒜' := 𝒜.toImplicitAtlasWithBoundary
  have hZ := 𝒜.deformationSupport_toImplicitAtlasWithBoundary I hJB K
  -- The deformation spaces of `𝒜` and of `𝒜'` are equal sets, with the same supports.
  let e := Homeomorph.setCongr (𝒜.deformationSpace_toImplicitAtlasWithBoundary I hJB)
  have he : ∀ p, p ∈ (𝒜'.deformationSupport I hJB K)ᶜ ↔ e p ∈ (𝒜.deformationSupport I hJB K)ᶜ :=
    fun p ↦ by rw [hZ]; exact Iff.rfl
  have : QuasiIso (TopPair.singularChainComplexMap (TopPair.ofSubsetMap
      (TopCat.ofHom e.toContinuousMap) fun p ↦ (he p).1) N) := by
    rw [← TopPair.ofSubsetIso_hom (X := TopCat.of (𝒜'.deformationSpace I hJB))
      (Y := TopCat.of (𝒜.deformationSpace I hJB)) e he]
    infer_instance
  have := ImplicitAtlasWithBoundary.quasiIso_singularChainComplexMap_deformationSlice
    (𝒜 := 𝒜') N hIJ hJB hK
  -- Hence the preimages of the supports under the two slices agree, and the slice of `𝒜` is that
  -- of `𝒜'` followed by `e`. The two preimages are equal only propositionally, so the source
  -- pair is generalized over a set `S` equal to them.
  suffices key : ∀ (S : Set (((α : ↥(B \ I)) → E α) × 𝒜'.regLocusSlice hIJ))
      (_ : S = 𝒜'.deformationSlice hIJ hJB ⁻¹' 𝒜'.deformationSupport I hJB K)
      (h : MapsTo (𝒜.deformationSlice hIJ hJB) Sᶜ (𝒜.deformationSupport I hJB K)ᶜ),
      QuasiIso (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (B := Sᶜ)
        (B' := (𝒜.deformationSupport I hJB K)ᶜ) (TopCat.ofHom (𝒜.deformationSlice hIJ hJB)) h) N)
      from key _ (by rw [hZ, coe_deformationSlice, preimage_comp]) fun _ hq ↦ hq
  rintro _ rfl h
  rw [← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
    (g := TopCat.ofHom (𝒜'.deformationSlice hIJ hJB)) (g' := TopCat.ofHom e.toContinuousMap)
    (g'' := TopCat.ofHom (𝒜.deformationSlice hIJ hJB))
    (fun _ hq ↦ hq) (fun p ↦ (he p).1) h
    (ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_), TopPair.singularChainComplexMap_comp]
  · infer_instance
  simp only [TopCat.hom_comp, ConcreteCategory.hom_ofHom, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap]
  exact (val_deformationSlice_apply q).symm

end TauCeti.ImplicitAtlas

end
