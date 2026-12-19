/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Homology

/-!
# The cells of a band with one critical value, through inclusions of sublevel pairs

Let `f` be smooth on a Hausdorff, finite-dimensional, boundaryless manifold `M`, write
`M_a = {f ≤ a}`, and let `a < c < b` be such that the band `f⁻¹[a, b]` is compact and `c` is the
only critical value of `f` in `[a, b]`. Tau Ceti's
`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap` says that the
characteristic maps of the cells of the critical points on the level `c` give the relative
homology of the narrow pair `(M_{c+ε}, M_{c-ε})`. This file carries that statement to the whole
band by maps induced by inclusions of sublevel pairs, and not by an abstract isomorphism.

There is no inclusion of pairs `(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_a)`, since `M_{c-ε}` is not contained
in `M_a`. The two pairs are joined instead by the inclusions
`(M_{c+ε}, M_{c-ε}) ⟶ (M_b, M_{c-ε}) ⟵ (M_b, M_a)`, and both induce isomorphisms on relative
singular homology, because the collars `f⁻¹[c + ε, b]` and `f⁻¹[a, c - ε]` hold no critical
point (`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_upper_of_criticalValue` and
`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue`). The first
follows from Tau Ceti's
`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero` for a regular collar
at the top; the second from its counterpart for a regular collar at the bottom,
`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_lower_of_mfderiv_ne_zero`, which is
proved here from the long exact sequence of the triple `M_a ⊆ M_s ⊆ M_b`, as Tau Ceti proves the
top case from that of `M_s ⊆ M_t ⊆ M_b`.

So the characteristic maps of the cells of index `m`, each followed by the inclusion into
`(M_b, M_{c-ε})`, induce an isomorphism `∐ Hₘ(Dᵐ, ∂Dᵐ; R) ≅ Hₘ(M_b, M_{c-ε}; R)`
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion`),
and `Hₘ(M_b, M_a; R) ⟶ Hₘ(M_b, M_{c-ε}; R)` is an isomorphism too. Composing the first with the
inverse of the second identifies the coproduct with `Hₘ(M_b, M_a; R)`, and the class of a cell in
`Hₘ(M_b, M_a; R)` is the unique class whose image in `Hₘ(M_b, M_{c-ε}; R)` is the image of the
fundamental class of its disc pair. For a Morse function, the normalized Morse charts provide the
cells for every small width
(`IsMorse.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion`).

Tau Ceti's identification of `Hₘ(M_b, M_a; R)` with `Hₘ(M_{c+ε}, M_{c-ε}; R)`,
`TauCeti.singularHomologySublevelPairIsoSymmetricBand`, followed by the map of the upper
inclusion, is the map of the lower inclusion
(`TauCeti.singularHomologySublevelPairIsoSymmetricBand_hom_comp_singularHomologyMap`). The proof
cancels an inclusion that is an isomorphism on homology and compares composites of inclusions,
as the proof of Tau Ceti's lemma
`singularHomologySublevelPairIsoOfCollars_hom_comp_singularHomologyMap_sublevelPairInclusion`
does for the identification across collars.

## Main results

* `TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_lower_of_mfderiv_ne_zero`: shrinking
  the subspace of a sublevel pair across a compact regular collar is an isomorphism on homology.
* `TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_upper_of_criticalValue` and
  `TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue`: the two
  inclusions that join `(M_{c+ε}, M_{c-ε})` and `(M_b, M_a)`.
* `TauCeti.singularHomologySublevelPairIsoSymmetricBand_hom_comp_singularHomologyMap`: Tau Ceti's
  identification of `(M_b, M_a)` with `(M_{c+ε}, M_{c-ε})` agrees with the two inclusions.
* `TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion`
  and its Morse form
  `IsMorse.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion`:
  the cells give the relative homology of the band.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Annals of Mathematics Studies 51,
  Princeton University Press, 1963, Theorem 3.2.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §3 and §7.
-/

public section

noncomputable section

open CategoryTheory Function Limits Set Metric
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a b c ε : ℝ}

section Collars

variable {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A]

/-- **Shrinking the subspace across a regular collar.** If `a ≤ s ≤ b` and the band `f⁻¹[a, s]` is
compact and contains no critical point of the smooth function `f`, then the inclusion
`({f ≤ b}, {f ≤ a}) ⟶ ({f ≤ b}, {f ≤ s})` induces isomorphisms on relative singular homology: the
relative homology of `({f ≤ s}, {f ≤ a})` vanishes
(`TauCeti.isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero`). -/
theorem isIso_singularHomologyMap_sublevelPairInclusion_lower_of_mfderiv_ne_zero
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {s : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a s)) (hreg : ∀ x, a ≤ f x → f x ≤ s → mfderiv I 𝓘(ℝ) f x ≠ 0)
    (R : A) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (sublevelPairInclusion f (has.trans hsb) hsb has le_rfl) R n) := by
  let T := TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f has) (sublevel_mono f hsb)
  -- The inclusion is the map `(X, B) ⟶ (X, A)` of the triple `({f ≤ b}, {f ≤ s}, {f ≤ a})`.
  have e : sublevelPairInclusion f (has.trans hsb) hsb has le_rfl = TopTriple.totalToOuter.app T :=
    TopPair.hom_ext_of_fst _ (by
      rw [sublevelPairInclusion_fst, TopTriple.totalToOuter_app_fst]
      ext x
      rfl)
  have h := isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero hf has hcompact hreg R
  rw [e]
  exact T.isIso_singularHomologyMap_totalToOuter_of_isZero R n (h n) fun m _ ↦ h m

/-- **The upper inclusion of a band with one critical value.** Let `a < c < b`, with the band
`f⁻¹[a, b]` compact and every critical point of `f` in it on the level `c`, and let
`0 < ε ≤ min (c - a) (b - c)`. Then the inclusion
`({f ≤ c + ε}, {f ≤ c - ε}) ⟶ ({f ≤ b}, {f ≤ c - ε})` induces isomorphisms on relative singular
homology. -/
theorem isIso_singularHomologyMap_sublevelPairInclusion_upper_of_criticalValue
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) (hε : 0 < ε)
    (hεδ : ε ≤ min (c - a) (b - c)) (R : A) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (sublevelPairInclusion f (a := c - ε) (b := c + ε)
      (a' := c - ε) (b' := b) (by linarith) (by linarith [min_le_right (c - a) (b - c)]) le_rfl
      (by linarith [min_le_right (c - a) (b - c)])) R n) := by
  have hcb : c + ε ≤ b := by linarith [min_le_right (c - a) (b - c)]
  exact isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero hf (by linarith) hcb
    (isCompact_preimage_Icc_of_subset hf.continuous hcompact
      (by linarith [min_le_left (c - a) (b - c)]) le_rfl)
    (mfderiv_ne_zero_of_notMem_Icc hcrit (by linarith [min_le_left (c - a) (b - c)]) le_rfl
      fun h ↦ by linarith [h.1]) R n

/-- **The lower inclusion of a band with one critical value.** Let `a < c < b`, with the band
`f⁻¹[a, b]` compact and every critical point of `f` in it on the level `c`, and let
`0 < ε ≤ min (c - a) (b - c)`. Then the inclusion `({f ≤ b}, {f ≤ a}) ⟶ ({f ≤ b}, {f ≤ c - ε})`
induces isomorphisms on relative singular homology. -/
theorem isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) (hε : 0 < ε)
    (hεδ : ε ≤ min (c - a) (b - c)) (R : A) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (sublevelPairInclusion f (a := a) (b := b) (a' := c - ε)
      (b' := b) (by linarith [min_le_left (c - a) (b - c), min_le_right (c - a) (b - c)])
      (by linarith [min_le_left (c - a) (b - c), min_le_right (c - a) (b - c)])
      (by linarith [min_le_left (c - a) (b - c)]) le_rfl) R n) := by
  have has : a ≤ c - ε := by linarith [min_le_left (c - a) (b - c)]
  have hcb : c - ε ≤ b := by linarith [min_le_right (c - a) (b - c)]
  exact isIso_singularHomologyMap_sublevelPairInclusion_lower_of_mfderiv_ne_zero hf has
    (by linarith) (isCompact_preimage_Icc_of_subset hf.continuous hcompact le_rfl (by linarith))
    (mfderiv_ne_zero_of_notMem_Icc hcrit le_rfl (by linarith) fun h ↦ by linarith [h.2]) R n

/-- **Narrowing a band, then widening it above.** Let `a < c < b`, with the band `f⁻¹[a, b]`
compact and every critical point of `f` in it on the level `c`, and `0 < ε ≤ min (c - a) (b - c)`.
The identification `Hₙ({f ≤ b}, {f ≤ a}) ≅ Hₙ({f ≤ c + ε}, {f ≤ c - ε})` of
`TauCeti.singularHomologySublevelPairIsoSymmetricBand`, followed by the map induced by the
inclusion `({f ≤ c + ε}, {f ≤ c - ε}) ⟶ ({f ≤ b}, {f ≤ c - ε})`, is the map induced by the
inclusion `({f ≤ b}, {f ≤ a}) ⟶ ({f ≤ b}, {f ≤ c - ε})`. -/
@[reassoc]
theorem singularHomologySublevelPairIsoSymmetricBand_hom_comp_singularHomologyMap
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hac : a < c) (hcb : c < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) (hε : 0 < ε)
    (hεδ : ε ≤ min (c - a) (b - c)) (R : A) (n : ℕ) :
    (singularHomologySublevelPairIsoSymmetricBand hf hac hcb hcompact hcrit hε hεδ R n).hom ≫
        TopPair.singularHomologyMap (sublevelPairInclusion f (a := c - ε) (b := c + ε)
          (a' := c - ε) (b' := b) (by linarith) (by linarith [hεδ.trans (min_le_right _ _)])
          le_rfl (by linarith [hεδ.trans (min_le_right _ _)])) R n =
      TopPair.singularHomologyMap (sublevelPairInclusion f (hac.trans hcb).le
        (by linarith [hεδ.trans (min_le_right _ _)]) (by linarith [hεδ.trans (min_le_left _ _)])
        le_rfl) R n := by
  have hband := Icc_subset_and_isCompact_preimage_Icc hf.continuous hcompact hεδ
  have hεb : c + ε ≤ b := by linarith [hεδ.trans (min_le_right _ _)]
  have hreg := mfderiv_ne_zero_of_notMem_Icc hcrit (a₁ := c + ε) (b₁ := b) (by linarith) le_rfl
    fun h ↦ (lt_add_of_pos_right c hε).not_ge h.1
  have hcompact₂ := isCompact_preimage_Icc_of_subset hf.continuous hcompact
    (by linarith : a ≤ c + ε) le_rfl
  -- The inclusion `({f ≤ t₀}, {f ≤ a₀}) ⟶ ({f ≤ b}, {f ≤ a})` is an isomorphism on homology for
  -- `a₀ = a` and `t₀ = c + ε`, whatever form these levels take.
  have hiso : ∀ (a₀ t₀ : ℝ), a₀ = a → t₀ = c + ε → ∀ (h₁ : a₀ ≤ t₀) (h₂ : a ≤ b)
      (h₃ : a₀ ≤ a) (h₄ : t₀ ≤ b),
      IsIso (TopPair.singularHomologyMap (sublevelPairInclusion f h₁ h₂ h₃ h₄) R n) := by
    rintro a₀ t₀ rfl rfl h₁ _ _ h₄
    exact isIso_singularHomologyMap_sublevelPairInclusion_of_mfderiv_ne_zero hf h₁ h₄ hcompact₂
      hreg R n
  have key := singularHomologyMap_comp_singularHomologySublevelPairIsoOfCriticalValue_hom hf hac
    hcb (by linarith : c - ε < c) (by linarith : c < c + ε) hcompact hband.2 hcrit
    (fun x hx hfx ↦ hcrit x hx (hband.1 hfx)) R n
  have := hiso _ _ (min_eq_left (show a ≤ c - ε by linarith [hεδ.trans (min_le_left _ _)]))
    (min_eq_right hεb) ((min_le_left a (c - ε)).trans (hac.trans (lt_min hcb (by linarith))).le)
    (hac.trans hcb).le (min_le_left a (c - ε)) (min_le_left b (c + ε))
  rw [singularHomologySublevelPairIsoSymmetricBand_def, ← cancel_epi (TopPair.singularHomologyMap
    (sublevelPairInclusion f _ _ (min_le_left a (c - ε)) (min_le_left b (c + ε))) R n),
    reassoc_of% key, ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
    sublevelPairInclusion_comp_sublevelPairInclusion,
    sublevelPairInclusion_comp_sublevelPairInclusion]

end Collars

/-! ### The cells of the band -/

section CharacteristicMap

variable {ι : Type u} [Finite ι] {n : ℕ}

/-- **The characteristic maps of Morse cells give the relative homology of a band.** Let
`a < c < b`, with the band `f⁻¹[a, b]` compact and every critical point of `f` in it on the level
`c`, and let `0 < ε ≤ min (c - a) (b - c)`. Let `ψ i`, for `i` in a finite type, be charts of `M`
with pairwise disjoint sources, each containing the closed ball of radius `√(2ε)` about `0` in its
target, in which `f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`, whose sources contain the critical
points of `f` on the level `c`. Then, in every degree `m`, the characteristic maps
`(Dᵐ, ∂Dᵐ) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of the cells of index `m`, each followed by the
inclusion into `({f ≤ b}, {f ≤ c - ε})`, induce an isomorphism
`∐_{k i = m} Hₘ(Dᵐ, ∂Dᵐ; R) ≅ Hₘ({f ≤ b}, {f ≤ c - ε}; R)`. Together with the isomorphism
`Hₘ({f ≤ b}, {f ≤ a}; R) ≅ Hₘ({f ≤ b}, {f ≤ c - ε}; R)` induced by the inclusion
(`TauCeti.isIso_singularHomologyMap_sublevelPairInclusion_lower_of_criticalValue`), this
identifies the coproduct with `Hₘ({f ≤ b}, {f ≤ a}; R)`. -/
theorem isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) (hε : 0 < ε)
    (hεδ : ε ≤ min (c - a) (b - c))
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) {k : ι → ℕ} (hk : ∀ i, k i ≤ n)
    (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hsrc : criticalPoints I f ∩ f ⁻¹' {c} ⊆ ⋃ i, (ψ i).source)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (m : ℕ) :
    IsIso (Sigma.desc fun i : {i // k i = m} ↦ (diskBoundaryPair.{u} m).singularHomologyMap
      ((ψ i.val).toOpenPartialHomeomorph.morseCharacteristicPairMap (k := m)
        (closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i.val))
        (i.property ▸ hf i.val) (i.property ▸ hk i.val) hε.le) R m ≫
      TopPair.singularHomologyMap (sublevelPairInclusion f (a := c - ε) (b := c + ε)
        (a' := c - ε) (b' := b) (by linarith) (by linarith [min_le_right (c - a) (b - c)]) le_rfl
        (by linarith [min_le_right (c - a) (b - c)])) R m) := by
  have hband := Icc_subset_and_isCompact_preimage_Icc hfs.continuous hcompact hεδ
  -- The critical points of the narrow band lie on the level `c`, hence in the chart sources.
  have hcrit' : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source :=
    fun x hx ↦ hsrc ⟨hx.1, hcrit x hx.1 (hband.1 hx.2)⟩
  have h₁ := isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap hfs ψ hψ hk hε hball hf
    hband.2 hcrit' R m
  have h₂ := isIso_singularHomologyMap_sublevelPairInclusion_upper_of_criticalValue hfs hcompact
    hcrit hε hεδ R m
  convert IsIso.comp_isIso' h₁ h₂ using 1
  exact Sigma.hom_ext _ _ fun i ↦ by simp

/-- **The cells of a band of a Morse function give its relative homology.** Let `f` be a Morse
function on a Hausdorff manifold, and let `a < c < b`, with the band `f⁻¹[a, b]` compact and every
critical point of `f` in it on the level `c`. Then there are a width
`0 < ε₀ ≤ min (c - a) (b - c)` and normalized Morse charts `ψ p` with pairwise disjoint sources,
indexed by the critical points `p` on the level `c`, with `ψ p p = 0`, with the closed ball of
radius `√(2ε₀)` in the target of `ψ p`, and in which `f = c - Σ_{i < λ} yᵢ² + Σ_{i ≥ λ} yᵢ²`,
where `λ` is the Morse index of `f` at `p`, such that for every `0 < ε ≤ ε₀` and every degree `m`
the characteristic maps `(Dᵐ, ∂Dᵐ) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of the cells of the critical
points of index `m`, each followed by the inclusion into `({f ≤ b}, {f ≤ c - ε})`, induce an
isomorphism `∐_{λ(p) = m} Hₘ(Dᵐ, ∂Dᵐ; R) ≅ Hₘ({f ≤ b}, {f ≤ c - ε}; R)`. -/
theorem IsMorse.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap_comp_inclusion
    (hf : IsMorse I f) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) :
    ∃ ε₀, 0 < ε₀ ∧ ∃ hε₀ : ε₀ ≤ min (c - a) (b - c),
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0) ∧
        ∃ (hball : ∀ p, closedBall 0 √(2 * ε₀) ⊆ (ψ p).target)
          (hψf : ∀ p, ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2),
          ∀ ε (hε : 0 < ε) (hεε₀ : ε ≤ ε₀) {A : Type v} [Category.{w} A] [Abelian A]
            [HasCoproducts.{u} A] (R : A) (m : ℕ),
            IsIso (Sigma.desc fun p : {p : ↥(criticalPoints I f ∩ f ⁻¹' {c}) //
                manifoldMorseIndex I f p = m} ↦
              (diskBoundaryPair.{u} m).singularHomologyMap
                ((ψ p.val).toOpenPartialHomeomorph.morseCharacteristicPairMap (k := m)
                  (inter_subset_left.trans
                    ((closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans
                      (hball p.val)))
                  (p.property ▸ hψf p.val) (p.property ▸ manifoldMorseIndex_le_finrank) hε.le)
                R m ≫
              TopPair.singularHomologyMap (sublevelPairInclusion f (a := c - ε) (b := c + ε)
                (a' := c - ε) (b' := b) (by linarith)
                (by linarith [min_le_right (c - a) (b - c)]) le_rfl
                (by linarith [hεε₀.trans (hε₀.trans (min_le_right (c - a) (b - c)))])) R m) := by
  have hδ : 0 < min (c - a) (b - c) := lt_min (by linarith) (by linarith)
  obtain ⟨ε₀, hε₀, hε₀δ, ψ, hψ, hψp, hball, hψf, h⟩ :=
    hf.exists_isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap (c := c) hδ
      (Icc_subset_and_isCompact_preimage_Icc hf.contMDiff.continuous hcompact le_rfl).2
  refine ⟨ε₀, hε₀, hε₀δ, ψ, hψ, hψp, hball, hψf, fun ε hε hεε₀ {A} _ _ _ R m ↦ ?_⟩
  have h₁ := h ε hε hεε₀ R m
  have h₂ := isIso_singularHomologyMap_sublevelPairInclusion_upper_of_criticalValue
    hf.contMDiff hcompact hcrit hε (hεε₀.trans hε₀δ) R m
  convert IsIso.comp_isIso' h₁ h₂ using 1
  exact Sigma.hom_ext _ _ fun i ↦ by simp

end CharacteristicMap

end TauCeti

end
