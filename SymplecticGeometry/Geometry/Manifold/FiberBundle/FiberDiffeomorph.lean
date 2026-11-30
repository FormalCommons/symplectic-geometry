/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber

/-!
# Fibre maps of a diffeomorphism over the base

Let `proj : M → B` and `proj' : M' → B` be maps with the same model fibre `F`, and
`Φ : M ≃ₘ^n⟮IM, IM'⟯ M'` a diffeomorphism over the base, `proj' ∘ Φ = proj`. Read through a
trivialization `e` of `proj` and a trivialization `e'` of `proj'`, both `C^n` with `C^n` inverses,
the restriction of `Φ` to the fibre over a point `b` of both base sets is the map
`v ↦ (e' (Φ (e⁻¹ (b, v)))).2` of `F`. This file makes it a diffeomorphism of `F`, shows that it is
`C^n` jointly in `b` and `v`, and says how it changes with the trivializations.

The fibre map is the coordinate change over `b` from `e` to the pull-back of `e'` along `Φ`
(`Bundle.Trivialization.compHomeomorphOver`, with the identity of the base), so the
diffeomorphism is `Bundle.Trivialization.coordChangeDiffeomorph` for that pair.

## Main definitions

* `Bundle.Trivialization.fiberDiffeomorph`: the fibre map of `Φ` over `b`, read through `e` and
  `e'`, as a `C^n` diffeomorphism of the model fibre.

## Main results

* `Bundle.Trivialization.fiberDiffeomorph_apply` and `Bundle.Trivialization.fiberDiffeomorph_symm`:
  it is `v ↦ (e' (Φ (e⁻¹ (b, v)))).2`, and its inverse is the same construction for `Φ⁻¹`, with
  `e` and `e'` exchanged.
* `Bundle.Trivialization.contMDiffOn_snd_comp_symm`: the fibre maps are `C^n` jointly
  in the base point and the fibre point, over `(e.baseSet ∩ e'.baseSet) × F`; this holds for any
  `C^n` map over the base.
* `Bundle.Trivialization.fiberDiffeomorph_eq_coordChangeDiffeomorph_trans` and
  `Bundle.Trivialization.fiberDiffeomorph_eq_trans_coordChangeDiffeomorph`: replacing `e` by `e₁`
  composes the fibre map on the right with the coordinate change from `e₁` to `e`, and replacing
  `e'` by `e₁'` composes it on the left with the coordinate change from `e'` to `e₁'`.
* `Bundle.Trivialization.fiberDiffeomorph_refl`: for the identity of `M`, the fibre map is the
  coordinate change `Bundle.Trivialization.coordChangeDiffeomorph`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1.
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM'] {HM' : Type*}
  [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace HM' M'] {proj : M → B} {proj' : M' → B}
  (e : Trivialization F proj) (e' : Trivialization F proj') {b : B}

/-- **Joint smoothness of the fibre maps.** For a `C^n` map `Φ : M → M'` with
`proj' ∘ Φ = proj`, the fibre maps of `Φ` read through `e` and `e'`, taken together as the map
`(b, v) ↦ (e' (Φ (e⁻¹ (b, v)))).2`, are `C^n` on `(e.baseSet ∩ e'.baseSet) × F` when the inverse
of `e` is `C^n` on its target and `e'` is `C^n` on its source. -/
theorem contMDiffOn_snd_comp_symm
    (he : ContMDiffOn (IB.prod IF) IM n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn IM' (IB.prod IF) n e' e'.source) {Φ : M → M'}
    (hΦ : ContMDiff IM IM' n Φ) (h : ∀ p, proj' (Φ p) = proj p) :
    ContMDiffOn (IB.prod IF) IF n (fun q : B × F ↦ (e' (Φ (e.toOpenPartialHomeomorph.symm q))).2)
      ((e.baseSet ∩ e'.baseSet) ×ˢ univ) := by
  have hs : (e.baseSet ∩ e'.baseSet) ×ˢ univ ⊆ e.target := fun q hq ↦ e.mem_target.2 hq.1.1
  refine (e'.contMDiffOn_snd he').comp (hΦ.comp_contMDiffOn (he.mono hs)) fun q hq ↦ ?_
  rw [mem_preimage, e'.mem_source, h, e.proj_symm_apply (hs hq)]
  exact hq.1.2

variable {e e'}

/-- The fibre map over `b` of a `C^n` diffeomorphism `Φ : M → M'` over the base
(`proj' ∘ Φ = proj`), read through trivializations `e` of `proj` and `e'` of `proj'` that are
`C^n` with `C^n` inverses, as a `C^n` diffeomorphism of the model fibre: it sends `v` to
`(e' (Φ (e⁻¹ (b, v)))).2` (`Bundle.Trivialization.fiberDiffeomorph_apply`). -/
def fiberDiffeomorph (he : e.IsContMDiff n IB IF IM) (he' : e'.IsContMDiff n IB IF IM')
    (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p) (hb : b ∈ e.baseSet)
    (hb' : b ∈ e'.baseSet) : F ≃ₘ^n⟮IF, IF⟯ F :=
  -- The pull-back of `e'` along `Φ`, over the identity of `B`, is a trivialization of `proj`.
  have hΦ : ∀ p, proj' (Φ.toHomeomorph p) = Homeomorph.refl B (proj p) := by simpa using h
  e.coordChangeDiffeomorph (e'.compHomeomorphOver Φ.toHomeomorph (.refl B) hΦ) he
    (he'.compHomeomorphOver hΦ Φ.contMDiff Φ.symm.contMDiff contMDiff_id contMDiff_id) hb
    (by simpa using hb')

variable (he : e.IsContMDiff n IB IF IM) (he' : e'.IsContMDiff n IB IF IM')
  (Φ : M ≃ₘ^n⟮IM, IM'⟯ M') (h : ∀ p, proj' (Φ p) = proj p) (hb : b ∈ e.baseSet)
  (hb' : b ∈ e'.baseSet)

/-- The fibre diffeomorphism of `Φ` sends `v` to `(e' (Φ (e⁻¹ (b, v)))).2`. -/
@[simp]
theorem fiberDiffeomorph_apply (v : F) :
    fiberDiffeomorph he he' Φ h hb hb' v = (e' (Φ (e.toOpenPartialHomeomorph.symm (b, v)))).2 := by
  rw [fiberDiffeomorph, coe_coordChangeDiffeomorph, coordChange_compHomeomorphOver_right,
    Diffeomorph.coe_toHomeomorph]

/-- The inverse of the fibre diffeomorphism of `Φ`, read through `e` and `e'`, is the fibre
diffeomorphism of `Φ⁻¹`, read through `e'` and `e`. -/
@[simp]
theorem fiberDiffeomorph_symm :
    (fiberDiffeomorph he he' Φ h hb hb').symm =
      fiberDiffeomorph he' he Φ.symm (fun p ↦ by rw [← h, Diffeomorph.apply_symm_apply]) hb'
        hb := by
  have hΦ (p : M') : proj (Φ.symm p) = proj' p := by rw [← h, Diffeomorph.apply_symm_apply]
  ext v
  rw [← (EquivLike.injective (fiberDiffeomorph he he' Φ h hb hb')).eq_iff,
    Diffeomorph.apply_symm_apply, fiberDiffeomorph_apply, fiberDiffeomorph_apply]
  have hy : Φ.symm (e'.toOpenPartialHomeomorph.symm (b, v)) ∈ e.source := by
    rw [e.mem_source, hΦ, e'.proj_symm_apply' hb']
    exact hb
  have hp : (e (Φ.symm (e'.toOpenPartialHomeomorph.symm (b, v)))).1 = b := by
    rw [e.coe_fst hy, hΦ, e'.proj_symm_apply' hb']
  rw [show (b, (e (Φ.symm (e'.toOpenPartialHomeomorph.symm (b, v)))).2) =
      e (Φ.symm (e'.toOpenPartialHomeomorph.symm (b, v))) from Prod.ext hp.symm rfl,
    ← e.coe_coe, e.toOpenPartialHomeomorph.left_inv hy, Diffeomorph.apply_symm_apply,
    e'.apply_symm_apply' hb']

variable (e₁ : Trivialization F proj) (he₁ : e₁.IsContMDiff n IB IF IM) (hb₁ : b ∈ e₁.baseSet)

/-- Replacing `e` by another trivialization `e₁` of `proj` composes the fibre diffeomorphism on
the right with the coordinate change from `e₁` to `e` over `b`. -/
theorem fiberDiffeomorph_eq_coordChangeDiffeomorph_trans :
    fiberDiffeomorph he₁ he' Φ h hb₁ hb' =
      (e₁.coordChangeDiffeomorph e he₁ he hb₁ hb).trans (fiberDiffeomorph he he' Φ h hb hb') := by
  ext v
  rw [Diffeomorph.coe_trans, comp_apply, fiberDiffeomorph_apply, fiberDiffeomorph_apply,
    coe_coordChangeDiffeomorph, e₁.symm_apply_mk_coordChange e hb₁ hb]

variable (e₁' : Trivialization F proj') (he₁' : e₁'.IsContMDiff n IB IF IM')
  (hb₁' : b ∈ e₁'.baseSet)

/-- Replacing `e'` by another trivialization `e₁'` of `proj'` composes the fibre diffeomorphism
on the left with the coordinate change from `e'` to `e₁'` over `b`. -/
theorem fiberDiffeomorph_eq_trans_coordChangeDiffeomorph :
    fiberDiffeomorph he he₁' Φ h hb hb₁' =
      (fiberDiffeomorph he he' Φ h hb hb').trans (e'.coordChangeDiffeomorph e₁' he' he₁' hb' hb₁')
    := by
  ext v
  have hp : proj' (Φ (e.toOpenPartialHomeomorph.symm (b, v))) = b := by
    rw [h, e.proj_symm_apply' hb]
  rw [Diffeomorph.coe_trans, comp_apply, fiberDiffeomorph_apply, fiberDiffeomorph_apply,
    coe_coordChangeDiffeomorph, ← e'.coordChange_apply_snd e₁' (hp.symm ▸ hb'), hp]

/-- For the identity of `M`, the fibre diffeomorphism read through `e` and `e'` is the coordinate
change from `e` to `e'` over `b`. -/
@[simp]
theorem fiberDiffeomorph_refl (e' : Trivialization F proj) (he' : e'.IsContMDiff n IB IF IM)
    (hb' : b ∈ e'.baseSet) :
    fiberDiffeomorph he he' (Diffeomorph.refl IM M n) (fun _ ↦ by rw [Diffeomorph.coe_refl, id_eq])
      hb hb' =
      e.coordChangeDiffeomorph e' he he' hb hb' := by
  ext v
  rw [fiberDiffeomorph_apply, coe_coordChangeDiffeomorph, Diffeomorph.coe_refl, id_eq, coordChange]

end Bundle.Trivialization

end
