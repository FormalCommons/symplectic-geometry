/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Basic
public import SymplecticGeometry.Topology.Sets.Opens.Basic
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Ball.Comp
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-!
# Normalized base data of a map to `ℙ¹`

Let `π` be a map to `ℙ¹` on the complement of a finite set `B` in a manifold `M` with a two-form
`σ` and an almost complex structure `J`. *Normalized base data* for `(σ, J, B, π)` consist of a
radius `δ > 0`, maps `ψ b : StdSpace (Fin 2) → M` and matrices `g b : GL (Fin 2) ℂ` such that
`J` is compatible with `σ`, the images under the `ψ b` of the closed ball of radius `δ` are
pairwise disjoint, and at each `b ∈ B` the map `ψ b` is a symplectic embedding of that ball,
centred at `b`, pseudoholomorphic on the open ball, and along which `π` is `z ↦ g b • [z]` off
the centre.

Donaldson's pencils come with such data
(`SymplecticGeometry.eventually_exists_isLefschetzPencil_pencilMap`), and, on a four-manifold
modelled on `Fin 2 → ℂ`, they are what blowing up a Lefschetz pencil at its base points needs
(`Lefschetz/Pencil/NormalizedBaseData.lean`). The predicate is meant for four-manifolds, as
all its uses assume, but the model of `M` is arbitrary here: for a general model, a nonempty
`B` only forces `M` to have dimension at least four, and in higher dimension the maps `ψ b` do
not cover a neighbourhood of `b`.

## Main definitions

* `SymplecticGeometry.IsNormalizedBaseData σ J B π δ ψ g`: the maps `ψ b` and the matrices `g b`
  are normalized base data of radius `δ` for `(σ, J, B, π)`.

## Main results

* `SymplecticGeometry.isNormalizedBaseData_restrict_iff`: for a map `f` on all of `M`, normalized
  base data for its restriction to the complement of `B`, read at the points `ψ b z` themselves.
* `SymplecticGeometry.IsNormalizedBaseData.pullback`,
  `SymplecticGeometry.isNormalizedBaseData_pullback_iff`: along a diffeomorphism `φ : X → Y`,
  normalized base data `(δ, ψ, g)` on `Y` give the data `(δ, b ↦ φ⁻¹ ∘ ψ (φ b), g ∘ φ)` for the
  pulled-back form, almost complex structure and map, and conversely.
* `SymplecticGeometry.isNormalizedBaseData_remodel_iff`: on `Remodel Φ X`, the same `δ`, `ψ`,
  `g`, base locus and map serve on both sides of `remodelDiffeomorph Φ X`.

## Implementation notes

The transport along `φ` follows `SymplecticGeometry.IsLefschetzPencil.pullback`: the base
locus on `X` is any finite set `B'` whose complement `φ` maps onto that of `B`, and the map on its
complement is `π` composed with Tau Ceti's restriction `Diffeomorph.subtype`. The ball embeddings
move by `SymplecticGeometry.isSymplecticBallEmbedding_diffeomorph_comp_iff`, compatibility by
`TauCeti.SmoothTwoForm.compatible_mpullback_iff`, and pseudoholomorphy by Tau Ceti's chain rule
`IsPseudoholomorphicOn.comp` with `φ⁻¹`, which is pseudoholomorphic from `J` to `J.pullback φ`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 and the sketch of proof after Theorem 7.4.12.
-/

public section

noncomputable section

open Set Metric
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace SymplecticGeometry

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T1Space M]

/-- The maps `ψ b` and the matrices `g b` are *normalized base data* of radius `δ` for the
form `σ`, the almost complex structure `J` and the map `π` on the complement of `B`: `J` is
compatible with `σ`, `δ > 0`, the images under the `ψ b` of the closed ball of radius `δ` are
pairwise disjoint over `B`, and for each `b ∈ B` the map `ψ b` is a symplectic embedding of that
ball with `ψ b 0 = b`, pseudoholomorphic on the open ball from the standard structure `J₀` to `J`,
and at each `z ≠ 0` of the open ball, `ψ b z` lies off `B` and `π` there is `g b • [w]`, for `w`
the point `z` read in `Fin 2 → ℂ`. -/
def IsNormalizedBaseData (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (B : Finset M) (π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)) (δ : ℝ) (ψ : M → StdSpace (Fin 2) → M)
    (g : M → GL (Fin 2) ℂ) : Prop :=
  σ.Compatible J ∧ 0 < δ ∧ (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) ∧
    ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
      IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) ∧
      ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
        ∃ y : B.complOpens, (y : M) = ψ b z ∧ π y =
          g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
            ((LinearEquiv.map_ne_zero_iff _).2 hz)

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {B : Finset M} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {δ : ℝ} {ψ : M → StdSpace (Fin 2) → M}
  {g : M → GL (Fin 2) ℂ}

theorem isNormalizedBaseData_def :
    IsNormalizedBaseData σ J B π δ ψ g ↔
      σ.Compatible J ∧ 0 < δ ∧ (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) ∧
        ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
          IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) ∧
          ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0,
            ∃ y : B.complOpens, (y : M) = ψ b z ∧ π y =
              g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
                ((LinearEquiv.map_ne_zero_iff _).2 hz) :=
  Iff.rfl

/-- For a map `f` defined on all of `M`, the condition of normalized base data on its
restriction to the complement of `B` reads at the points `ψ b z` themselves: they lie off `B`,
and `f` there is `g b • [w]`. -/
theorem isNormalizedBaseData_restrict_iff {f : M → ℙ ℂ (Fin 2 → ℂ)} :
    IsNormalizedBaseData σ J B (fun y : B.complOpens ↦ f y) δ ψ g ↔
      σ.Compatible J ∧ 0 < δ ∧ (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) ∧
        ∀ b ∈ B, IsSymplecticBallEmbedding σ δ (ψ b) ∧ ψ b 0 = b ∧
          IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) ∧
          ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, ∀ hz : z ≠ 0, ψ b z ∉ B ∧
            f (ψ b z) = g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
              ((LinearEquiv.map_ne_zero_iff _).2 hz) := by
  simp only [isNormalizedBaseData_def, Subtype.exists, Finset.mem_complOpens, exists_prop,
    and_left_comm (a := _ ∉ B), exists_eq_left]

namespace IsNormalizedBaseData

variable (hD : IsNormalizedBaseData σ J B π δ ψ g)
include hD

/-- The almost complex structure of normalized base data is compatible with the form. -/
theorem compatible : σ.Compatible J := hD.1

/-- The radius of normalized base data is positive. -/
theorem pos : 0 < δ := hD.2.1

/-- The images of the closed balls of radius `δ` under the maps of normalized base data are
pairwise disjoint over the base locus. -/
theorem pairwiseDisjoint : (B : Set M).PairwiseDisjoint (fun b ↦ ψ b '' closedBall 0 δ) :=
  hD.2.2.1

/-- At a base point `b`, the map `ψ b` of normalized base data is a symplectic embedding of the
closed ball of radius `δ`. -/
theorem isSymplecticBallEmbedding {b : M} (hb : b ∈ B) : IsSymplecticBallEmbedding σ δ (ψ b) :=
  (hD.2.2.2 b hb).1

/-- At a base point `b`, the map `ψ b` of normalized base data sends `0` to `b`. -/
theorem apply_zero {b : M} (hb : b ∈ B) : ψ b 0 = b :=
  (hD.2.2.2 b hb).2.1

/-- At a base point `b`, the map `ψ b` of normalized base data is pseudoholomorphic on the open
ball of radius `δ`, from the standard structure `J₀` to `J`. -/
theorem isPseudoholomorphicOn {b : M} (hb : b ∈ B) :
    IsPseudoholomorphicOn (stdComplexStructure (Fin 2)).constSmooth J (ψ b) (ball 0 δ) :=
  (hD.2.2.2 b hb).2.2.1

/-- At a base point `b`, the map `ψ b` of normalized base data sends no nonzero point of the open
ball of radius `δ` into `B`. -/
theorem apply_notMem {b : M} (hb : b ∈ B) {z : StdSpace (Fin 2)} (hz : z ∈ ball 0 δ)
    (h0 : z ≠ 0) : ψ b z ∉ B := by
  obtain ⟨y, hy, -⟩ := (hD.2.2.2 b hb).2.2.2 z hz h0
  exact hy ▸ Finset.mem_complOpens.1 y.property

/-- Along the map `ψ b` of normalized base data at a base point `b`, the map `π` is `g b • [w]`
at `ψ b z` for `z ≠ 0` in the open ball of radius `δ`, with `w` the point `z` read in
`Fin 2 → ℂ`. -/
theorem apply_eq_smul_mk {b : M} (hb : b ∈ B) {z : StdSpace (Fin 2)} (hz : z ∈ ball 0 δ)
    (h0 : z ≠ 0) :
    π ⟨ψ b z, Finset.mem_complOpens.2 (hD.apply_notMem hb hz h0)⟩ =
      g b • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
        ((LinearEquiv.map_ne_zero_iff _).2 h0) := by
  obtain ⟨y, hy, hπ⟩ := (hD.2.2.2 b hb).2.2.2 z hz h0
  rw [← hπ]
  congr 1
  exact Subtype.ext hy.symm

end IsNormalizedBaseData

/-! ### Transport along a diffeomorphism -/

section Pullback

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T1Space X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y] [T1Space Y]

/-- **Pulling normalized base data back along a diffeomorphism.** Let `φ : X → Y` be a
diffeomorphism carrying the complement of the finite set `B'` onto that of `B`. If `ψ` and `g`
are normalized base data of radius `δ` for `(τ, J, B, π)` on `Y`, then `b ↦ φ⁻¹ ∘ ψ (φ b)` and
`g ∘ φ` are normalized base data of radius `δ` on `X` for the pulled-back form and almost complex
structure, the base locus `B'` and `π` composed with the restriction of `φ`. -/
theorem IsNormalizedBaseData.pullback {τ : SmoothTwoForm I' Y}
    {J : SmoothAlmostComplexStructure I' Y} {B : Finset Y} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}
    {δ : ℝ} {ψ : Y → StdSpace (Fin 2) → Y} {g : Y → GL (Fin 2) ℂ}
    (hD : IsNormalizedBaseData τ J B π δ ψ g) (φ : X ≃ₘ⟮I, I'⟯ Y) {B' : Finset X}
    (hB : ∀ x, x ∈ B'.complOpens ↔ φ x ∈ B.complOpens) :
    IsNormalizedBaseData (SmoothForm.mpullback φ φ.contMDiff τ) (J.pullback φ) B'
      (π ∘ φ.subtype hB) δ (fun b ↦ φ.symm ∘ ψ (φ b)) (g ∘ φ) := by
  have hmem : ∀ {b : X}, b ∈ B' → φ b ∈ B := fun {b} hb ↦ by
    simpa using (hB b).not.1 (by simpa using hb)
  have hφ : IsPseudoholomorphic J (J.pullback φ) φ.symm := by
    simpa using SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ.symm (J.pullback φ)
  refine ⟨(SmoothTwoForm.compatible_mpullback_iff φ).2 hD.compatible, hD.pos,
    fun b hb b' hb' hbb' ↦ ?_, fun b hb ↦ ⟨?_, ?_, ?_, fun z hz h0 ↦ ?_⟩⟩
  · simp only [Function.onFun, Set.image_comp]
    exact (disjoint_image_iff φ.symm.injective).2
      (hD.pairwiseDisjoint (hmem hb) (hmem hb') (φ.injective.ne hbb'))
  · rw [← isSymplecticBallEmbedding_diffeomorph_comp_iff]
    simpa [Function.comp_def] using hD.isSymplecticBallEmbedding (hmem hb)
  · simp [hD.apply_zero (hmem hb)]
  · exact (hφ.isPseudoholomorphicOn univ).comp (hD.isPseudoholomorphicOn (hmem hb))
      (mapsTo_univ _ _)
  · refine ⟨⟨φ.symm (ψ (φ b) z), (hB _).2 (by
      simpa using Finset.mem_complOpens.2 (hD.apply_notMem (hmem hb) hz h0))⟩, rfl, ?_⟩
    simp only [Function.comp_apply]
    rw [← hD.apply_eq_smul_mk (hmem hb) hz h0]
    exact congrArg π (Subtype.ext (by simp [φ.subtype_apply_coe hB]))

/-- **Normalized base data along a diffeomorphism.** Let `φ : X → Y` be a diffeomorphism
carrying the complement of the finite set `B'` onto that of `B`. Then `b ↦ φ⁻¹ ∘ ψ (φ b)` and
`g ∘ φ` are normalized base data of radius `δ` on `X` for the pulled-back form and almost complex
structure, the base locus `B'` and `π` composed with the restriction of `φ` if and only if `ψ` and
`g` are normalized base data of radius `δ` for `(τ, J, B, π)` on `Y`. -/
theorem isNormalizedBaseData_pullback_iff {τ : SmoothTwoForm I' Y}
    {J : SmoothAlmostComplexStructure I' Y} {B : Finset Y} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}
    {δ : ℝ} {ψ : Y → StdSpace (Fin 2) → Y} {g : Y → GL (Fin 2) ℂ} (φ : X ≃ₘ⟮I, I'⟯ Y)
    {B' : Finset X} (hB : ∀ x, x ∈ B'.complOpens ↔ φ x ∈ B.complOpens) :
    IsNormalizedBaseData (SmoothForm.mpullback φ φ.contMDiff τ) (J.pullback φ) B'
        (π ∘ φ.subtype hB) δ (fun b ↦ φ.symm ∘ ψ (φ b)) (g ∘ φ) ↔
      IsNormalizedBaseData τ J B π δ ψ g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback φ hB⟩
  have hB' : ∀ y, y ∈ B.complOpens ↔ φ.symm y ∈ B'.complOpens := fun y ↦ by
    rw [hB, Diffeomorph.apply_symm_apply]
  have h' := h.pullback φ.symm hB'
  have hπ : (π ∘ φ.subtype hB) ∘ φ.symm.subtype hB' = π :=
    funext fun y ↦ congrArg π (Subtype.ext (by
      rw [φ.subtype_apply_coe, φ.symm.subtype_apply_coe, φ.apply_symm_apply]))
  have hψ : (fun b ↦ φ.symm.symm ∘ (φ.symm ∘ ψ (φ (φ.symm b)))) = ψ := by
    ext b z
    simp
  have hg : (g ∘ φ) ∘ φ.symm = g := by
    ext b
    simp
  rwa [SmoothForm.mpullback_symm_mpullback, SmoothAlmostComplexStructure.pullback_symm_pullback,
    hπ, hψ, hg] at h'

variable (Φ : H ≃ₘ⟮I, I'⟯ H') (B : Finset (Remodel Φ X))

/-- **Normalized base data on a re-modelled manifold.** For a map `π` on the complement of `B` in
`Remodel Φ X`, the maps `ψ` and the matrices `g` are normalized base data of radius `δ` on `X`
for the form and almost complex structure pulled back along `remodelDiffeomorph Φ X`, the same
base locus `B` and the same map `π`, read on the complement of `B` in `X`, if and only if they are
normalized base data of radius `δ` for `(σ, J, B, π)` on `Remodel Φ X`. -/
theorem isNormalizedBaseData_remodel_iff {σ : SmoothTwoForm I' (Remodel Φ X)}
    {J : SmoothAlmostComplexStructure I' (Remodel Φ X)} {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)}
    {δ : ℝ} {ψ : Remodel Φ X → StdSpace (Fin 2) → Remodel Φ X}
    {g : Remodel Φ X → GL (Fin 2) ℂ} :
    IsNormalizedBaseData
        (SmoothForm.mpullback (remodelDiffeomorph Φ X) (remodelDiffeomorph Φ X).contMDiff σ)
        (J.pullback (remodelDiffeomorph Φ X)) (B : Finset X)
        (fun x : (B : Finset X).complOpens ↦ π ⟨x, x.property⟩) δ
        (ψ : X → StdSpace (Fin 2) → X) (g : X → GL (Fin 2) ℂ) ↔
      IsNormalizedBaseData σ J B π δ ψ g := by
  have hψ : (fun b ↦ (remodelDiffeomorph Φ X).symm ∘ ψ (remodelDiffeomorph Φ X b)) =
      (ψ : X → StdSpace (Fin 2) → X) := by
    rw [coe_remodelDiffeomorph, coe_remodelDiffeomorph_symm, coe_remodelHomeomorph,
      coe_remodelHomeomorph_symm]
    -- the two sides differ only by `id` and the type synonym `Remodel Φ X` of `X`
    rfl
  have hg : g ∘ remodelDiffeomorph Φ X = (g : X → GL (Fin 2) ℂ) := by
    rw [coe_remodelDiffeomorph, coe_remodelHomeomorph]
    -- the two sides differ only by `id` and the type synonym `Remodel Φ X` of `X`
    rfl
  conv_lhs => rw [← hψ, ← hg, ← comp_subtype_remodelDiffeomorph Φ X B π]
  exact isNormalizedBaseData_pullback_iff _ _

end Pullback

end SymplecticGeometry

end
