/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace

/-!
# Slices of families of forms

Tau Ceti's `TauCeti.SmoothForm.lineMapFamily α₀ α₁ hc` is the smooth form on `ℝ × M` whose slice
at time `t` is `α₀ + c(t) (α₁ - α₀)`, and `TauCeti.SmoothForm.mpullback_prodMk_lineMapFamily`
states this for the smooth pullback. This file states the same identity for the underlying rough
forms and the rough pullback `TauCeti.mpullback`, the form in which proofs that work pointwise
meet the slices.

It then computes the slices of the pullback of a form `α` on `P × N` along `c × f`, for a smooth
map `c : P' → P` of parameter manifolds and a smooth map `f : M → N`: since
`(c × f) ∘ ι_t = ι_{c t} ∘ f`, where `ι_t x = (t, x)`, functoriality of the pullback
(`TauCeti.SmoothForm.mpullback_comp`) gives `ι_t^* (c × f)^* α = f^* ι_{c t}^* α`.

Last, for a map `κ : P × V → M` from a product of normed spaces, the slices `(κ (p, ·))^* η` of a
smooth form, read as flat forms on `V`, depend smoothly on `(p, y)`.

## Main results

* `TauCeti.SmoothForm.coe_mpullback_prodMk_lineMapFamily`: the slices of
  `TauCeti.SmoothForm.lineMapFamily`, stated for the underlying rough forms.
* `TauCeti.SmoothForm.mpullback_prodMk_mpullback_prodMap'`: `ι_t^* (c × f)^* α = f^* ι_{c t}^* α`
  for a smooth map `c` of parameter manifolds. Its case `f = id` is Tau Ceti's
  `TauCeti.SmoothForm.mpullback_prodMk_mpullback_prodMap_id`, and its case `c = id` is Tau Ceti's
  `TauCeti.SmoothForm.mpullback_prodMk_mpullback_prodMap`.
* `TauCeti.SmoothForm.contDiffOn_mpullback_prodMk`: for a map `κ : P × V → M` from a product of
  normed spaces, smooth on an open set, the pullbacks of a smooth form along the maps `κ (p, ·)`,
  read as flat forms on `V`, are jointly smooth in `(p, y)`. They are the pullback along `κ`
  composed with the inclusion of the second factor, and Tau Ceti's
  `TauCeti.SmoothForm.contDiffOn_mpullback` gives the smoothness of that pullback.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The slices of `TauCeti.SmoothForm.lineMapFamily α₀ α₁ hc`, as rough forms: the pullback of
the underlying form along `x ↦ (t, x)` is the underlying form of `α₀ + c(t) (α₁ - α₀)`. -/
@[simp]
theorem coe_mpullback_prodMk_lineMapFamily (α₀ α₁ : SmoothForm I M F k) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    TauCeti.mpullback (F := F) I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) (lineMapFamily α₀ α₁ hc).val =
      (α₀ + c t • (α₁ - α₀)).val :=
  (mpullback_eq_iff _).1 (mpullback_prodMk_lineMapFamily α₀ α₁ hc t)

/-! ### Slices of pullbacks along `c × f` -/

section prodMap

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- The slice at `t` of the pullback of a form `α` on `P × N` along `c × f`, for smooth maps
`c : P' → P` of parameter manifolds and `f : M → N`, is the pullback along `f` of the slice of `α`
at `c t`: `ι_t^* (c × f)^* α = f^* ι_{c t}^* α`. -/
theorem mpullback_prodMk_mpullback_prodMap' {EP HP P EP' HP' P' : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {K : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold K 1 P]
    [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
    {K' : ModelWithCorners ℝ EP' HP'} [TopologicalSpace P'] [ChartedSpace HP' P']
    [IsManifold K' 1 P'] {c : P' → P} (hc : ContMDiff K' K ∞ c)
    (f : M → N) (hf : ContMDiff I J ∞ f) (α : SmoothForm (K.prod J) (P × N) F k) (t : P') :
    mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (mpullback (Prod.map c f) (hc.prodMap hf) α) =
      mpullback f hf (mpullback (Prod.mk (c t)) (contMDiff_const.prodMk contMDiff_id) α) :=
  -- The square `Prod.map c f ∘ Prod.mk t = Prod.mk (c t) ∘ f` commutes by definition.
  mpullback_mpullback_of_comp_eq (contMDiff_const.prodMk contMDiff_id) (hc.prodMap hf) hf
    (contMDiff_const.prodMk contMDiff_id) rfl α

end prodMap

/-! ### Joint smoothness of pullbacks along a family of maps from a vector space -/

section ModelSpace

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **Pullbacks along a smooth family of maps from a vector space.** For a smooth form `η` on
`M` and a map `κ : P × V → M` of normed spaces into `M`, smooth on an open set `U`, the pullbacks
`(κ (p, ·))^* η` of `η` along the slices of `κ`, read as flat forms on `V`, are jointly smooth in
`(p, y)` on `U`. They are the restrictions to `V` of the pullback `κ^* η` on `P × V`. -/
theorem contDiffOn_mpullback_prodMk (η : SmoothForm I M G k) {κ : P × V → M} {U : Set (P × V)}
    (hU : IsOpen U) (hκ : ContMDiffOn 𝓘(ℝ, P × V) I ∞ κ U) :
    ContDiffOn ℝ (F := V [⋀^Fin k]→L[ℝ] G) ∞
      (fun q : P × V ↦ TauCeti.mpullback 𝓘(ℝ, V) I (fun y ↦ κ (q.1, y)) η.val q.2) U := by
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin k) (F := G)
    (ContinuousLinearMap.inr ℝ P V)
  refine (L.contDiff.comp_contDiffOn (contDiffOn_mpullback η hU hκ)).congr fun ⟨p, y⟩ hq ↦ ?_
  -- the derivative of `κ (p, ·)` at `y` is that of `κ` at `(p, y)` on the second factor
  have hm : mfderiv 𝓘(ℝ, V) I (fun y ↦ κ (p, y)) y =
      (mfderiv 𝓘(ℝ, P × V) I κ (p, y)).comp (ContinuousLinearMap.inr ℝ P V) :=
    (((hκ _ hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      (hasFDerivAt_prodMk_right p y).hasMFDerivAt |>.mfderiv
  ext v
  refine (TauCeti.mpullback_apply (I := 𝓘(ℝ, V)) (I' := I) (fun y ↦ κ (p, y)) η.val y v).trans
    (Eq.trans ?_ (TauCeti.mpullback_apply (I := 𝓘(ℝ, P × V)) (I' := I) (F := G) κ η.val (p, y)
      _).symm)
  simp only [hm]
  -- both sides apply the same derivative to `v`, once through `comp` and once through `∘`, in
  -- tangent spaces that are `V` and `P × V` by definition; `ContinuousLinearMap.comp_apply`
  -- does not fire across these identifications
  rfl

end ModelSpace

end TauCeti.SmoothForm

end
