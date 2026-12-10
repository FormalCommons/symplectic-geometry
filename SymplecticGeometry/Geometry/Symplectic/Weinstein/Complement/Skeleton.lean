/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Basic
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Weinstein
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Skeleton
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

/-!
# The skeleton of the complement of a Donaldson hypersurface

Let `M` be closed, with a symplectic form `σ`, a compatible almost complex structure `J` and a
connection form `α` of curvature `-2π σ`, and let `s` be a section of `PowerBundle P k`, `k > 0`,
whose zero set `Z` is cut out transversally as in Giroux's Proposition 5. Assume that `s` is
`κ`-quasiholomorphic with `κ < 1` and that `φ = -log ‖s‖` is Morse on `M ∖ Z`. Then `M ∖ Z` is
the interior of a Weinstein domain `W`, by a symplectic diffeomorphism `Ψ`
(`SymplecticGeometry.exists_isWeinsteinDomain_compl_zeroSet`). This file proves Giroux's
Corollary 4 for it, and his Remark 3: given a Donaldson sequence `s₀`, for each large `k` some
section has the conclusions of
`SymplecticGeometry.exists_isSteinFunction_and_isWeinsteinDomain_compl` and of Corollary 4, and
has a zero set Hamiltonian isotopic to that of `s₀ k`.

The skeleton of `W` is the set of interior points from which a forward integral curve of the
Liouville field `Y` starts (`SymplecticGeometry.skeleton`, of
`SymplecticGeometry.Geometry.Symplectic.Weinstein.Skeleton`). Its image under `Ψ` is a countable
union of isotropic embedded discs of dimension at most half that of `M`, countably many through
each of finitely many points, and its complement in `M` is the image of
the disc bundle of area `1/k` of the restriction of the line bundle to `Z`, with the model form, by
a symplectic diffeomorphism that is the inclusion of `Z` on the zero section.

## Main definitions

* `SymplecticGeometry.HasSkeletonDiscBundleDecomposition`: the conclusion of Corollary 4 on the
  data of a Weinstein compactification of an open set `O`. The image of the skeleton under `Ψ` is
  a countable union of isotropic embedded discs, countably many through each of finitely many
  points, and its complement in `M` is the image of a disc
  bundle of area `1/k` by a symplectic diffeomorphism that is `f` on the zero section.

## Main results

* `SymplecticGeometry.exists_isWeinsteinDomain_skeleton_compl_zeroSet`: Giroux's Corollary 4,
  where his stable manifolds of the critical points are replaced by countably many isotropic
  embedded discs at each of finitely many points. The proof takes from
  `SymplecticGeometry.exists_isWeinsteinDomain_and_hasDiscBundleEmbedding_compl_zeroSet` a
  correction `h` that gives both the Weinstein domain and the disc bundle embedding of
  Corollary 8, with `dΨ` carrying `Y` to the Liouville field `X'` of the corrected primitive. So
  `Ψ` carries the skeleton of `Y` onto the forward-complete set of `X'` in `M ∖ Z`
  (`Diffeomorph.image_forwardCompleteSet`), and that set is the complement of the image of the
  disc bundle
  (`SymplecticGeometry.PowerBundle.hasDiscBundleEmbedding_def`). The discs are those of
  `SymplecticGeometry.IsWeinsteinDomain.exists_isSmoothEmbedding_iUnion_range_eq_skeleton`,
  carried to `M` by `Ψ`, which is symplectic.
* `IsUniformlyTransverse.eventually_exists_isSteinFunction_and_isWeinsteinDomain_compl`, in the
  namespace `SymplecticGeometry`:
  for a given asymptotically holomorphic, uniformly transverse sequence `s₀`, every large degree
  `k` has a section `s`, obtained from
  `SymplecticGeometry.IsUniformlyTransverse.eventually_exists_isQuasiholomorphic_image_zeroSet`,
  with Stein and Weinstein complements, the latter with Corollary 4, whose zero set is the
  image of that of `s₀ k` under the time-one map of a compactly supported Hamiltonian diffeotopy
  (Giroux's Remark 3).

`SymplecticGeometry.Geometry.Symplectic.Liouville.Skeleton` has the same basename and is about
another set: the flow-out of the boundary of a Liouville domain in its completion.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Remark 3 and
  Corollary 4
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
-/

public section

open scoped Manifold ContDiff Topology TauCeti.ComplexManifold
open Set Function Module TauCeti TauCeti.OrthonormalFrameBundle Bundle Manifold

/-- Tau Ceti's line `ℂ` on which the circle acts through the character `z ↦ zᵏ`. -/
local notation "𝕃[" k "]" => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

namespace SymplecticGeometry

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

universe u

/-! ### The skeleton and disc bundle conclusion of Corollary 4 -/

section SkeletonDiscBundleDecomposition

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- **A splitting of `M` into an isotropic skeleton and a disc bundle.** Let `σ` be a two-form on
`M`, `α` a connection form on `P`, `f : B → M` a smooth map (with `hf` its smoothness), `τ` a
two-form on `B`, `O` an open set of `M`, `Y` a vector field on the manifold with boundary `W`
(of dimension `n + 1`) and `Ψ` a diffeomorphism of the interior of `W` onto `O`. The
predicate says that there are
* a finite set `C` of points of `O`, and for each `p ∈ C` an integer `m p` with `2 * m p ≤ n + 1`
  and smooth embeddings `d p j`, `j : ℕ`, of `EuclideanSpace ℝ (Fin (m p))` into `M`, with
  `d p j 0 = p`, each pulling `σ` back to zero;
* an open set `V` of `M` and a diffeomorphism `Θ` from the disc bundle of area `1/k` of
  `PowerBundle (f *ᵖ P) k` onto `V`, sending the point of the zero section over `b` to `f b`,
  and symplectic from the restriction of the model form `modelForm k τ _` to that of `σ`
  (`PowerBundle.IsSymplecticDiscBundleDiffeomorph`),

such that the complement of `V` is both the image under `Ψ` of the skeleton of `Y` and the union
of the ranges of all the `d p j`.

For the complement `O` of the zero set `Z` of a section, with `f` the inclusion of `Z` and
`τ = f^* σ`, this is the conclusion of Giroux's Corollary 4
(`exists_isWeinsteinDomain_skeleton_compl_zeroSet`), except that Giroux has the stable manifolds
of the critical points where this has countably many isotropic embedded discs at each of finitely
many points. -/
def HasSkeletonDiscBundleDecomposition {K : Type*} [FunLike K B M] [ContinuousMapClass K B M]
    (f : K) (hf : ContMDiff IB I ∞ f) [ContMDiffFiberBundle ∞ Circle ((f : B → M) *ᵖ P) IB (𝓡 1)]
    (k : ℤ) (σ : SmoothTwoForm I M)
    (hα : IsCircleConnectionForm α) (τ : SmoothForm IB B ℝ 2) {O : TopologicalSpace.Opens M}
    (Y : Π x : W, TangentSpace (𝓡∂ (n + 1)) x)
    (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O) : Prop :=
  ∃ (C : Finset M) (m : C → ℕ) (d : ∀ p : C, ℕ → EuclideanSpace ℝ (Fin (m p)) → M)
    (hd : ∀ p j, IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (m p))) I ∞ (d p j)),
    (∀ p : C, (p : M) ∈ O) ∧ (∀ p, 2 * m p ≤ n + 1) ∧
    (∀ p j, d p j 0 = p) ∧ (∀ p j, SmoothForm.mpullback (d p j) (hd p j).contMDiff σ = 0) ∧
    ∃ (V : TopologicalSpace.Opens M)
      (Θ : PowerBundle.discBundleOpens ((f : B → M) *ᵖ P) k
        ≃ₘ⟮IB.prod 𝓘(ℝ, 𝕃[k]), I⟯ V),
      PowerBundle.IsSymplecticDiscBundleDiffeomorph f hf k σ hα τ Θ f ∧
      (V : Set M)ᶜ = (fun x ↦ (Ψ x : M)) '' skeleton (𝓡∂ (n + 1)) Y ∧
      (V : Set M)ᶜ = ⋃ p, ⋃ j, range (d p j)

variable {K : Type*} [FunLike K B M] [ContinuousMapClass K B M] {f : K}
  {hf : ContMDiff IB I ∞ f} [ContMDiffFiberBundle ∞ Circle ((f : B → M) *ᵖ P) IB (𝓡 1)]
  {k : ℤ} {σ : SmoothTwoForm I M} {hα : IsCircleConnectionForm α}
  {τ : SmoothForm IB B ℝ 2} {O : TopologicalSpace.Opens M}
  {Y : Π x : W, TangentSpace (𝓡∂ (n + 1)) x} {Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O}

/-- The defining property of `HasSkeletonDiscBundleDecomposition`. -/
theorem hasSkeletonDiscBundleDecomposition_def :
    HasSkeletonDiscBundleDecomposition f hf k σ hα τ Y Ψ ↔
      ∃ (C : Finset M) (m : C → ℕ) (d : ∀ p : C, ℕ → EuclideanSpace ℝ (Fin (m p)) → M)
        (hd : ∀ p j, IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (m p))) I ∞ (d p j)),
        (∀ p : C, (p : M) ∈ O) ∧ (∀ p, 2 * m p ≤ n + 1) ∧
        (∀ p j, d p j 0 = p) ∧ (∀ p j, SmoothForm.mpullback (d p j) (hd p j).contMDiff σ = 0) ∧
        ∃ (V : TopologicalSpace.Opens M)
          (Θ : PowerBundle.discBundleOpens ((f : B → M) *ᵖ P) k
            ≃ₘ⟮IB.prod 𝓘(ℝ, 𝕃[k]), I⟯ V),
          PowerBundle.IsSymplecticDiscBundleDiffeomorph f hf k σ hα τ Θ f ∧
          (V : Set M)ᶜ = (fun x ↦ (Ψ x : M)) '' skeleton (𝓡∂ (n + 1)) Y ∧
          (V : Set M)ᶜ = ⋃ p, ⋃ j, range (d p j) :=
  Iff.rfl

/-- Under `HasSkeletonDiscBundleDecomposition`, the image under `Ψ` of the skeleton of `Y` is a
countable union of embedded discs in `O`, countably many through each of finitely many points,
of dimension at most half of `n + 1`, on which `σ` vanishes. -/
theorem HasSkeletonDiscBundleDecomposition.exists_image_skeleton_eq_iUnion_range
    (h : HasSkeletonDiscBundleDecomposition f hf k σ hα τ Y Ψ) :
    ∃ (C : Finset M) (m : C → ℕ) (d : ∀ p : C, ℕ → EuclideanSpace ℝ (Fin (m p)) → M)
      (hd : ∀ p j, IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (m p))) I ∞ (d p j)),
      (∀ p : C, (p : M) ∈ O) ∧ (∀ p, 2 * m p ≤ n + 1) ∧
      (∀ p j, d p j 0 = p) ∧ (∀ p j, SmoothForm.mpullback (d p j) (hd p j).contMDiff σ = 0) ∧
      (fun x ↦ (Ψ x : M)) '' skeleton (𝓡∂ (n + 1)) Y = ⋃ p, ⋃ j, range (d p j) := by
  obtain ⟨C, m, d, hd, hC, hm, hd0, hdσ, V, Θ, -, hV, hV'⟩ :=
    hasSkeletonDiscBundleDecomposition_def.1 h
  exact ⟨C, m, d, hd, hC, hm, hd0, hdσ, hV.symm.trans hV'⟩

end SkeletonDiscBundleDecomposition

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The skeleton of the complement of a zero set.** In the setting of
`exists_isWeinsteinDomain_compl_zeroSet`, with `Z` the zero set of `s` and `ι` its inclusion,
there are `W`, `σ_W`, `Y`, `f`, `c`, `q`, `e` and `Ψ` with the conclusion of that theorem, and
moreover `HasSkeletonDiscBundleDecomposition` for `ι`, `ι^* σ`, `Y` and `Ψ`, that is:
* a finite set `C` of points of the complement `nonzeroOpens hs` of `Z`, and for each `p ∈ C` an
  integer `m p` with `2 * m p` at most the dimension of `M`, and smooth embeddings `d p j`,
  `j : ℕ`, of `EuclideanSpace ℝ (Fin (m p))` into `M`, with `d p j 0 = p`, each pulling `σ` back
  to zero;
* an open set `V` of `M` and a diffeomorphism `Θ` from the disc bundle of area `1/k` of the
  restriction of `PowerBundle P k` to `Z` onto `V`, sending the point of the zero section over
  `z` to `ι z`, and symplectic from the model form to `σ`,

such that the complement of `V` is both the image under `Ψ` of the skeleton of `Y` (`skeleton`),
the set of interior points from which an integral curve on `[0, ∞)` of the restriction of `Y` to
the interior starts, and the union of the ranges of all the `d p j`. -/
theorem exists_isWeinsteinDomain_skeleton_compl_zeroSet {k : ℤ} {s : Π x, PowerBundle P k x}
    {n : ℕ} (hn : finrank ℝ E = n + 1) (hk : 0 < k)
    (hα : IsCircleConnectionForm α) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hασ : hα.curvature = -(2 * Real.pi) • σ)
    (D : CovariantDerivative I (𝕃[k]) (PowerBundle P k))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, 𝕃[k])) ∞ fun x ↦ TotalSpace.mk' (𝕃[k]) x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ (𝕃[k]) = finrank ℝ E)
    {κ : ℝ} (hκ₁ : κ < 1) (hq : letI := hc.riemannianBundle; IsQuasiholomorphic J α k κ s)
    (hmorse : ∀ x ∈ criticalPoints I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖),
      IsManifoldNondegenerateCriticalPoint I (fun y : nonzeroOpens hs ↦ -Real.log ‖s y‖) x) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
      (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x)
      (f : W → ℝ) (c : ℝ) (q : C(W, M))
      (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, (𝓘(ℝ, E').prod (𝓡 1))⟯
        ManifoldTotalSpace Circle
          (Fiber ℂ (𝕃[k]) (PowerBundle ((ι : _ → M) *ᵖ P) k) ℂ))
      (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ nonzeroOpens hs),
      IsWeinsteinCompactification σ σW Y f c q Ψ
        (fun x ↦ ι (ManifoldTotalSpace.proj _ _ (e x))) ∧
      HasSkeletonDiscBundleDecomposition ι ι.contMDiff k σ hα
        (SmoothForm.mpullback ι ι.contMDiff σ) Y Ψ := by
  intro ι
  let := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  obtain ⟨h, hh, hΘ, W, tW, cW, mW, t2W, kW, σW, Y, f, c, q, e, Ψ, ⟨hW, hqΨ, hΨσ, hqe⟩, hΨY,
    hnd⟩ := exists_isWeinsteinDomain_and_hasDiscBundleEmbedding_compl_zeroSet hn hk hα hσ hc hασ
      D hs hdom hE hκ₁ hq hmorse
  obtain ⟨V, Θ, ⟨hΘ0, hΘσ⟩, -, hV⟩ := PowerBundle.hasDiscBundleEmbedding_def.1 hΘ
  obtain ⟨hfin, d', hd', hidx, hd'0, hd'σ, hskel⟩ :=
    hW.exists_isSmoothEmbedding_iUnion_range_eq_skeleton hnd
  set X' := PowerBundle.correctedLiouvilleField (σ := σ) k α hα hs
    (hσ.isNondegenerate.mpullback_subtype_val _) hh
  have hΨY' (x : (𝓡∂ (n + 1)).interior W) :
      mfderiv (𝓡 (n + 1)) I Ψ x ((𝓡∂ (n + 1)).restrictInterior Y x) = X' (Ψ x) := by
    rw [ModelWithCorners.restrictInterior_apply]
    exact hΨY x
  -- `Ψ` carries the skeleton of `Y` onto the forward-complete set of `X'`.
  have hΨskel : Ψ '' skeleton (𝓡∂ (n + 1)) Y = forwardCompleteSet I X' := by
    rw [skeleton_def]
    exact Ψ.image_forwardCompleteSet (by simp) hΨY'
  -- The zero set lies in `V`, as the image of the zero section.
  have hZV (x : M) (hx : s x = 0) : x ∈ V := by
    have h0 := hΘ0 ⟨x, hx⟩
    rw [show ι ⟨x, hx⟩ = x from congrFun (SmoothEmbedding.coe_ofNormDbarLt hc _ D hs hdom hE)
      ⟨x, hx⟩] at h0
    exact h0 ▸ (Θ _).property
  have hVc : (V : Set M)ᶜ = (fun x ↦ (Ψ x : M)) '' skeleton (𝓡∂ (n + 1)) Y := by
    rw [← image_image Subtype.val Ψ, hΨskel]
    ext x
    refine ⟨fun hx ↦ ⟨⟨x, Bundle.mem_nonzeroOpens.2 fun h0 ↦ hx (hZV x h0)⟩, (hV _).1 hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact (hV y).2 hy
  -- The critical points of `f` on the interior, carried to `M`, and a choice of preimages.
  let C' := criticalPoints (𝓡 (n + 1)) fun x : (𝓡∂ (n + 1)).interior W ↦ f x
  let g : (𝓡∂ (n + 1)).interior W → M := fun x ↦ Ψ x
  have hg : Injective g := Subtype.val_injective.comp Ψ.injective
  let C : Finset M := (hfin.image g).toFinset
  have hC (p : C) : (p : M) ∈ g '' C' := (hfin.image g).mem_toFinset.1 p.property
  choose pre hpre using fun p : C ↦ (show ∃ y : C', g y = p from
    let ⟨y, hy, hyp⟩ := hC p; ⟨⟨y, hy⟩, hyp⟩)
  have hpre_surj : Surjective pre := fun y ↦
    ⟨⟨g y, (hfin.image g).mem_toFinset.2 (mem_image_of_mem g y.property)⟩,
      Subtype.ext (hg (hpre _))⟩
  refine ⟨W, tW, cW, mW, t2W, kW, σW, Y, f, c, q, e, Ψ, ⟨hW, hqΨ, hΨσ, hqe⟩,
    hasSkeletonDiscBundleDecomposition_def.2 ⟨C,
    fun p ↦ manifoldMorseIndex (𝓡 (n + 1)) (fun x : (𝓡∂ (n + 1)).interior W ↦ f x) (pre p),
    fun p j v ↦ g (d' (pre p) j v),
    fun p j ↦ isSmoothEmbedding_subtypeVal_comp_iff.2 (Ψ.isSmoothEmbedding_comp (by simp)
      (hd' (pre p) j)),
    fun p ↦ hpre p ▸ (Ψ (pre p)).property, fun p ↦ hidx (pre p),
    fun p j ↦ by simp only [hd'0, hpre], fun p j ↦ ?_, V, Θ,
    ⟨hΘ0, hΘσ⟩,
    hVc, ?_⟩⟩
  · -- `Ψ` is symplectic and the discs of the skeleton pull the form of `W` back to zero.
    rw [SmoothTwoForm.isSymplecticMap_iff_mpullback_eq Ψ.contMDiff] at hΨσ
    calc SmoothForm.mpullback _ _ σ
        = SmoothForm.mpullback (d' (pre p) j) (hd' (pre p) j).contMDiff
            (SmoothForm.mpullback Ψ Ψ.contMDiff
              (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal
                σ)) := by
          rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
          -- Both sides are the composite `Subtype.val ∘ Ψ ∘ d' (pre p) j`, written with `g`.
          rfl
      _ = 0 := by
        rw [hΨσ]
        exact hd'σ (pre p) j
  · rw [hVc, hskel, image_iUnion]
    simp_rw [image_iUnion, ← range_comp]
    exact (hpre_surj.iUnion_comp fun y ↦ ⋃ j, range (g ∘ d' y j)).symm

/-- **Giroux's Remark 3 and Corollary 4 for a given Donaldson sequence.** In the setting of
`exists_isSteinFunction_and_isWeinsteinDomain_compl`, with the metric `g(v, w) = σ(v, J w)`, let
`D` be rescaled unitary charts of radius `ρ₀ > 0`, and `s₀` asymptotically holomorphic for `D`
and uniformly transverse with constant `η₀ > 0`. Then for every large `k` there is a smooth
section `s` of `PowerBundle P k` whose derivative `∇s = powerConnection α k s` at each zero has a
complex-antilinear part smaller than its complex-linear part, such that
* the complement of the zero set `Z` of `s` has the Stein conclusion of
  `exists_isSteinFunction_and_isWeinsteinDomain_compl`;
* it has the Weinstein conclusion of that theorem, together with the skeleton and the disc
  bundle of `exists_isWeinsteinDomain_skeleton_compl_zeroSet`
  (`HasSkeletonDiscBundleDecomposition`);
* the time-one map of a compactly supported Hamiltonian diffeotopy of `(M, σ)` carries the zero
  set of `s₀ k` onto `Z`.

Giroux's Remark 3 compares his hypersurfaces with the zero sets of every such sequence, through
Auroux's uniqueness theorem, while this theorem compares them only with those of `s₀`; and his
Corollary 4 has the stable manifolds of the critical points, while here the skeleton is a union
of countably many isotropic embedded discs through each of finitely many points. -/
theorem IsUniformlyTransverse.eventually_exists_isSteinFunction_and_isWeinsteinDomain_compl
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] [Nonempty ι] {k₀ : ℕ} {ρ₀ : ℝ} {n : ℕ}
    (hn : finrank ℝ E = 2 * (n + 1)) (hE' : finrank ℝ E' = 2 * n)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hc : σ.Compatible J) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * Real.pi) • σ)
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hρ₀ : 0 < ρ₀) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₀ : D.IsAsymptoticallyHolomorphic s₀)
    (ht₀ : IsUniformlyTransverse J α η₀ s₀)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hF : finrank ℝ F = 2 * (n + 1)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      have hE : finrank ℝ E' + finrank ℝ (𝕃[k]) = finrank ℝ E := by
        rw [CharacterLine.finrank_real_eq_two, hn, hE']; ring
      ∃ (s : Π x, PowerBundle P k x)
        (hs : ContMDiff I (I.prod 𝓘(ℝ, 𝕃[k])) ∞
          fun x ↦ TotalSpace.mk' (𝕃[k]) x (s x))
        (hdom : ∀ x, s x = 0 →
          letI := hc.riemannianBundle
          ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
              (powerConnection α k s x)‖ <
            ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
              (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
              (powerConnection α k s x)‖),
        (∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace F N)
          (_ : IsManifold 𝓘(ℂ, F) ∞ N) (ψ : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
          (e : N ≃ₘ⟮𝓘(ℝ, F), I⟯ nonzeroOpens hs),
          (∀ p, ψ p < 0) ∧ (∀ p, IsManifoldStrictlyPlurisubharmonicAt F ψ p) ∧
          (∀ ε > 0, IsCompact (ψ ⁻¹' Iic (-ε))) ∧
          SmoothForm.mpullback e e.contMDiff
              (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) =
            mextDerivₗ 𝓘(ℝ, F) 1 ((SmoothAlmostComplexStructure.ofComplexManifold F N
              ).covectorComplexStructure (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction ψ))) ∧
          (criticalPoints 𝓘(ℝ, F) ψ).Finite ∧
          (∃ ε > 0, criticalPoints 𝓘(ℝ, F) ψ ⊆ ψ ⁻¹' Iic (-ε)) ∧
          IsSteinFunction F (fun p ↦ -Real.log (-ψ p)) ∧
          criticalPoints 𝓘(ℝ, F) (fun p ↦ -Real.log (-ψ p)) = criticalPoints 𝓘(ℝ, F) ψ) ∧
        (letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k)
          (powerConnection α k) hs hdom hE
        ∃ (W : Type u) (_ : TopologicalSpace W)
          (_ : ChartedSpace (EuclideanHalfSpace (2 * n + 1 + 1)) W)
          (_ : IsManifold (𝓡∂ (2 * n + 1 + 1)) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
          (σW : SmoothTwoForm (𝓡∂ (2 * n + 1 + 1)) W)
          (Y : Π x, TangentSpace (𝓡∂ (2 * n + 1 + 1)) x)
          (f : W → ℝ) (c : ℝ) (q : C(W, M))
          (e : (𝓡∂ (2 * n + 1 + 1)).boundary W ≃ₘ⟮𝓡 (2 * n + 1), (𝓘(ℝ, E').prod (𝓡 1))⟯
            ManifoldTotalSpace Circle
              (Fiber ℂ (𝕃[k]) (PowerBundle ((ι : _ → M) *ᵖ P) k) ℂ))
          (Ψ : (𝓡∂ (2 * n + 1 + 1)).interior W ≃ₘ⟮𝓡 (2 * n + 1 + 1), I⟯ nonzeroOpens hs),
          IsWeinsteinCompactification σ σW Y f c q Ψ
            (fun x ↦ ι (ManifoldTotalSpace.proj _ _ (e x))) ∧
          HasSkeletonDiscBundleDecomposition ι ι.contMDiff k σ hα
            (SmoothForm.mpullback ι ι.contMDiff σ) Y Ψ) ∧
        ∃ Φ : Diffeotopy I ∞ M, Φ.IsCompactlySupportedHamiltonian σ ∧
          Φ.timeSlice 1 '' {x | s₀ k x = 0} = {x | s x = 0} := by
  have hn' : finrank ℝ E = 2 * n + 1 + 1 := by omega
  -- `σ` is closed, as `-2π σ` is a curvature form, and nondegenerate, as `J` is compatible.
  have hσ : σ.IsSymplectic :=
    ⟨hα.isClosed_of_curvature_eq_smul (by simp [Real.pi_ne_zero]) hασ, hc.tames.isNondegenerate⟩
  obtain rfl := hc.eq_riemannianBundle hg
  let := hc.riemannianBundle
  filter_upwards [ht₀.eventually_exists_isQuasiholomorphic_image_zeroSet hn hg hσ.isClosed hc hα
    D hρ₀ hη₀ hs₀, Filter.eventually_gt_atTop 0] with k ⟨s, hs, hdom, hq, hmorse, hΦ⟩ hk
  intro hE
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  exact ⟨s, hs, hdom,
    exists_isSteinFunction_compl_zeroSet hn' hk' hα hσ hc hασ _ hs hdom hE one_half_lt_one hq
      hmorse (by omega),
    exists_isWeinsteinDomain_skeleton_compl_zeroSet hn' hk' hα hσ hc hασ _ hs hdom hE
      one_half_lt_one hq hmorse, hΦ⟩

end SymplecticGeometry

end
