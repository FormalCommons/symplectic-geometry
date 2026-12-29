/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Support
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Append

/-!
# Pullbacks of rough forms along the projections and slices of a product

For rough forms, with no smoothness of the forms and no manifold or boundary hypotheses on the
factors, this file evaluates the pullbacks of forms along the two projections of a product
`M × M'`, and along its slices:

* `TauCeti.RoughForm.mpullback_fst_apply` and `TauCeti.RoughForm.mpullback_snd_apply`: the
  pullback along `Prod.fst` (resp. `Prod.snd`) reads the first (resp. second) components of the
  tangent vectors;
* `TauCeti.RoughForm.wedge_mpullback_fst_snd_apply_append`: on a frame whose first `k` vectors
  `(u i, 0)` are tangent to the first factor and whose last `l` vectors `(0, w j)` are tangent to
  the second, `pr₁^* α ∧ pr₂^* β` takes the value `α u * β w`;
* `TauCeti.RoughForm.tsupport_wedge_mpullback_fst_snd_subset`: the support of
  `pr₁^* α ∧ pr₂^* β` lies in the product of the supports of `α` and `β`, so it is compact when
  both supports are (`TauCeti.RoughForm.isCompact_tsupport_wedge_mpullback_fst_snd`);
* `TauCeti.RoughForm.mpullback_prodMk_apply`: the slice `y ↦ (b, y)` of a form on `M × M'` takes
  at `y`, on vectors `v i`, the value of the form at `(b, y)` on the vectors `(0, v i)`, with
  `TauCeti.RoughForm.mpullback_prodMk_apply_one` and `TauCeti.RoughForm.mpullback_prodMk_apply_two`
  for one- and two-forms;
* `TauCeti.RoughForm.mpullback_prodMk_left_apply`: in the same way, the slice `x ↦ (x, b)` takes
  at `x`, on vectors `v i`, the value of the form at `(x, b)` on the vectors `(v i, 0)`, with
  `TauCeti.RoughForm.mpullback_prodMk_left_apply_one` and
  `TauCeti.RoughForm.mpullback_prodMk_left_apply_two`.

The slice lemmas also come in a primed form, `TauCeti.RoughForm.mpullback_prodMk_apply'` and
`TauCeti.RoughForm.mpullback_prodMk_left_apply'`, with the two-form cases
`TauCeti.RoughForm.mpullback_prodMk_apply_two'` and
`TauCeti.RoughForm.mpullback_prodMk_left_apply_two'`, whose vectors are written as
`(Manifold.tangentSpaceProdEquiv _).symm (0, v)` and
`(Manifold.tangentSpaceProdEquiv _).symm (v, 0)`.
In the unprimed form, the pairs are tangent vectors of `M × M'` only once `TangentSpace` is
unfolded to the product of the model spaces, so a lemma that evaluates a form through
`Manifold.tangentSpaceProdEquiv` cannot rewrite them; in the primed form,
`ContinuousLinearEquiv.apply_symm_apply` then gives the components.

The unprimed slice lemmas follow from Tau Ceti's `TauCeti.mpullback_apply` and the differentials
of the slice inclusions (`mfderiv_prodMk_right_apply`, Tau Ceti's
`TauCeti.mfderiv_prod_left_apply`); the primed ones from `TauCeti.mpullback_apply` and
`TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_right` (resp. `_left`).

The first three are the rough-form versions of Tau Ceti's `TauCeti.SmoothForm.mpullback_fst_apply`,
`TauCeti.SmoothForm.mpullback_snd_apply` and
`TauCeti.SmoothForm.wedge_mpullback_fst_snd_apply_append`
(`TauCeti/Geometry/Manifold/DifferentialForm/Pullback/Smooth.lean`), and their proofs adapt
those of Tau Ceti to rough forms.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

namespace RoughForm

variable {E E' H H' M M' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousConstSMul ℝ F] {k l : ℕ}

/-- The pullback of a rough form along the first projection of a product, evaluated on tangent
vectors, is the form evaluated on their first components. -/
theorem mpullback_fst_apply (φ : RoughForm I M F k) (p : M × M')
    (v : Fin k → TangentSpace (I.prod I') p) :
    mpullback (I.prod I') I Prod.fst φ p v =
      φ p.1 (fun i ↦ (Manifold.tangentSpaceProdEquiv p (v i)).1) := by
  simp only [mpullback_apply, TauCeti.mfderiv_fst_apply, Manifold.tangentSpaceProdEquiv_apply]

/-- The pullback of a rough form along the second projection of a product, evaluated on tangent
vectors, is the form evaluated on their second components. -/
theorem mpullback_snd_apply (φ : RoughForm I' M' F k) (p : M × M')
    (v : Fin k → TangentSpace (I.prod I') p) :
    mpullback (I.prod I') I' Prod.snd φ p v =
      φ p.2 (fun i ↦ (Manifold.tangentSpaceProdEquiv p (v i)).2) := by
  simp only [mpullback_apply, TauCeti.mfderiv_snd_apply, Manifold.tangentSpaceProdEquiv_apply]

/-- **The wedge of pullbacks from the two factors on a block frame.** On a tangent frame of
`M × M'` whose first `k` vectors `(u i, 0)` are tangent to the first factor and whose last `l`
vectors `(0, w j)` are tangent to the second, `pr₁^* α ∧ pr₂^* β` takes the value `α u * β w`. -/
theorem wedge_mpullback_fst_snd_apply_append (α : RoughForm I M ℝ k) (β : RoughForm I' M' ℝ l)
    (q : M × M') (u : Fin k → TangentSpace I q.1) (w : Fin l → TangentSpace I' q.2) :
    RoughForm.wedge (mpullback (I.prod I') I Prod.fst α) (mpullback (I.prod I') I' Prod.snd β) q
      (Fin.append (fun i ↦ ((u i, 0) : E × E')) fun j ↦ ((0, w j) : E × E')) =
      α q.1 u * β q.2 w := by
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  refine (ContinuousAlternatingMap.pairedWedge_apply_append_of_forall _ _ _ _ _ _
    fun y i j ↦ ?_).trans ?_
  · -- The second factor vanishes on a frame containing a vector tangent to the first factor.
    exact (mpullback_snd_apply _ q _).trans
      (ContinuousAlternatingMap.map_coord_zero _ j
        ((congrArg Prod.snd (Manifold.tangentSpaceProdEquiv_apply q _)).trans
          (congrArg Prod.snd (Function.update_self j _ y))))
  · rw [ContinuousLinearMap.mul_apply']
    refine (congrArg₂ (· * ·) (mpullback_fst_apply _ q _) (mpullback_snd_apply _ q _)).trans ?_
    exact congrArg₂ (fun u w ↦ α q.1 u * β q.2 w)
      (funext fun i ↦ congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_apply q _))
      (funext fun j ↦ congrArg Prod.snd (Manifold.tangentSpaceProdEquiv_apply q _))

/-- The support of `pr₁^* α ∧ pr₂^* β` lies in the product of the supports of `α` and `β`. -/
theorem tsupport_wedge_mpullback_fst_snd_subset (α : RoughForm I M ℝ k)
    (β : RoughForm I' M' ℝ l) :
    _root_.tsupport (α := (E × E') [⋀^Fin (k + l)]→L[ℝ] ℝ)
        (RoughForm.wedge (mpullback (I.prod I') I Prod.fst α)
          (mpullback (I.prod I') I' Prod.snd β)) ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α ×ˢ
        _root_.tsupport (α := E' [⋀^Fin l]→L[ℝ] ℝ) β :=
  subset_inter (tsupport_mpullback_wedge_subset_preimage continuous_fst α _)
    (tsupport_wedge_mpullback_subset_preimage continuous_snd _ β)

/-- If `α` and `β` have compact support, so does `pr₁^* α ∧ pr₂^* β`. -/
theorem isCompact_tsupport_wedge_mpullback_fst_snd {α : RoughForm I M ℝ k}
    {β : RoughForm I' M' ℝ l} (hα : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α))
    (hβ : IsCompact (_root_.tsupport (α := E' [⋀^Fin l]→L[ℝ] ℝ) β)) :
    IsCompact (_root_.tsupport (α := (E × E') [⋀^Fin (k + l)]→L[ℝ] ℝ)
      (RoughForm.wedge (mpullback (I.prod I') I Prod.fst α)
        (mpullback (I.prod I') I' Prod.snd β))) :=
  (hα.prod hβ).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_wedge_mpullback_fst_snd_subset α β)

/-- The slice `y ↦ (b, y)` of a rough form `φ` on `M × M'` takes at `y`, on vectors `v i`, the
value of `φ` at `(b, y)` on the vectors `(0, v i)`. -/
theorem mpullback_prodMk_apply (b : M) (φ : RoughForm (I.prod I') (M × M') F k) (y : M')
    (v : Fin k → TangentSpace I' y) :
    mpullback I' (I.prod I') (Prod.mk b) φ y v =
      φ (b, y) fun i ↦ (((0 : E), v i) : TangentSpace (I.prod I') (b, y)) := by
  rw [mpullback_apply]
  exact congrArg _ (funext fun i ↦ mfderiv_prodMk_right_apply (v i))

/-- The slice `y ↦ (b, y)` of a rough one-form `φ` on `M × M'` takes at `y`, on a vector `v`,
the value of `φ` at `(b, y)` on the vector `(0, v)`. -/
theorem mpullback_prodMk_apply_one (b : M) (φ : RoughForm (I.prod I') (M × M') F 1) (y : M')
    (v : TangentSpace I' y) :
    mpullback I' (I.prod I') (Prod.mk b) φ y ![v] =
      φ (b, y) ![(((0 : E), v) : TangentSpace (I.prod I') (b, y))] := by
  rw [mpullback_prodMk_apply]
  exact congrArg _ (funext fun i ↦ by fin_cases i; simp)

/-- The slice `y ↦ (b, y)` of a rough two-form `φ` on `M × M'` takes at `y`, on vectors `v` and
`w`, the value of `φ` at `(b, y)` on the vectors `(0, v)` and `(0, w)`. -/
theorem mpullback_prodMk_apply_two (b : M) (φ : RoughForm (I.prod I') (M × M') F 2) (y : M')
    (v w : TangentSpace I' y) :
    mpullback I' (I.prod I') (Prod.mk b) φ y ![v, w] =
      φ (b, y) ![(((0 : E), v) : TangentSpace (I.prod I') (b, y)), ((0 : E), w)] := by
  rw [mpullback_prodMk_apply]
  exact congrArg _ (funext fun i ↦ by fin_cases i <;> simp)

/-- The slice `y ↦ (b, y)` of a rough form `φ` on `M × M'` takes at `y`, on vectors `v i`, the
value of `φ` at `(b, y)` on the vectors `(0, v i)`, carried to the tangent space of `M × M'` by
the inverse of `Manifold.tangentSpaceProdEquiv`. Unlike in `mpullback_prodMk_apply`, these
vectors are tangent vectors of `M × M'` without unfolding `TangentSpace`, so lemmas that
evaluate a form through `Manifold.tangentSpaceProdEquiv` rewrite the right-hand side. -/
theorem mpullback_prodMk_apply' (b : M) (φ : RoughForm (I.prod I') (M × M') F k) (y : M')
    (v : Fin k → TangentSpace I' y) :
    mpullback I' (I.prod I') (Prod.mk b) φ y v =
      φ (b, y) fun i ↦ (Manifold.tangentSpaceProdEquiv (b, y)).symm (0, v i) := by
  rw [mpullback_apply]
  exact congrArg _ (funext fun i ↦ (ContinuousLinearEquiv.eq_symm_apply _).2
    (Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_right (x := b) (v i)))

/-- The slice `y ↦ (b, y)` of a rough two-form `φ` on `M × M'` takes at `y`, on vectors `v` and
`w`, the value of `φ` at `(b, y)` on the vectors `(0, v)` and `(0, w)`, carried to the tangent
space of `M × M'` by the inverse of `Manifold.tangentSpaceProdEquiv`. Unlike in
`mpullback_prodMk_apply_two`, these vectors are tangent vectors of `M × M'` without unfolding
`TangentSpace`, so lemmas that evaluate a form through `Manifold.tangentSpaceProdEquiv` rewrite
the right-hand side. -/
theorem mpullback_prodMk_apply_two' (b : M) (φ : RoughForm (I.prod I') (M × M') F 2) (y : M')
    (v w : TangentSpace I' y) :
    mpullback I' (I.prod I') (Prod.mk b) φ y ![v, w] =
      φ (b, y) ![(Manifold.tangentSpaceProdEquiv (b, y)).symm (0, v),
        (Manifold.tangentSpaceProdEquiv (b, y)).symm (0, w)] := by
  rw [mpullback_prodMk_apply']
  exact congrArg _ (funext fun i ↦ by fin_cases i <;> simp)

/-- The slice `x ↦ (x, b)` of a rough form `φ` on `M × M'` takes at `x`, on vectors `v i`, the
value of `φ` at `(x, b)` on the vectors `(v i, 0)`. -/
theorem mpullback_prodMk_left_apply (b : M') (φ : RoughForm (I.prod I') (M × M') F k) (x : M)
    (v : Fin k → TangentSpace I x) :
    mpullback I (I.prod I') (fun x ↦ (x, b)) φ x v =
      φ (x, b) fun i ↦ ((v i, (0 : E')) : TangentSpace (I.prod I') (x, b)) := by
  rw [mpullback_apply]
  exact congrArg _ (funext fun i ↦ TauCeti.mfderiv_prod_left_apply _ _ (v i))

/-- The slice `x ↦ (x, b)` of a rough one-form `φ` on `M × M'` takes at `x`, on a vector `v`,
the value of `φ` at `(x, b)` on the vector `(v, 0)`. -/
theorem mpullback_prodMk_left_apply_one (b : M') (φ : RoughForm (I.prod I') (M × M') F 1)
    (x : M) (v : TangentSpace I x) :
    mpullback I (I.prod I') (fun x ↦ (x, b)) φ x ![v] =
      φ (x, b) ![((v, (0 : E')) : TangentSpace (I.prod I') (x, b))] := by
  rw [mpullback_prodMk_left_apply]
  exact congrArg _ (funext fun i ↦ by fin_cases i; simp)

/-- The slice `x ↦ (x, b)` of a rough two-form `φ` on `M × M'` takes at `x`, on vectors `v` and
`w`, the value of `φ` at `(x, b)` on the vectors `(v, 0)` and `(w, 0)`. -/
theorem mpullback_prodMk_left_apply_two (b : M') (φ : RoughForm (I.prod I') (M × M') F 2)
    (x : M) (v w : TangentSpace I x) :
    mpullback I (I.prod I') (fun x ↦ (x, b)) φ x ![v, w] =
      φ (x, b) ![((v, (0 : E')) : TangentSpace (I.prod I') (x, b)), (w, 0)] := by
  rw [mpullback_prodMk_left_apply]
  exact congrArg _ (funext fun i ↦ by fin_cases i <;> simp)

/-- The slice `x ↦ (x, b)` of a rough form `φ` on `M × M'` takes at `x`, on vectors `v i`, the
value of `φ` at `(x, b)` on the vectors `(v i, 0)`, carried to the tangent space of `M × M'` by
the inverse of `Manifold.tangentSpaceProdEquiv`. Unlike in `mpullback_prodMk_left_apply`, these
vectors are tangent vectors of `M × M'` without unfolding `TangentSpace`, so lemmas that
evaluate a form through `Manifold.tangentSpaceProdEquiv` rewrite the right-hand side. -/
theorem mpullback_prodMk_left_apply' (b : M') (φ : RoughForm (I.prod I') (M × M') F k) (x : M)
    (v : Fin k → TangentSpace I x) :
    mpullback I (I.prod I') (fun x ↦ (x, b)) φ x v =
      φ (x, b) fun i ↦ (Manifold.tangentSpaceProdEquiv (x, b)).symm (v i, 0) := by
  rw [mpullback_apply]
  exact congrArg _ (funext fun i ↦ (ContinuousLinearEquiv.eq_symm_apply _).2
    (Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_left (y := b) (v i)))

/-- The slice `x ↦ (x, b)` of a rough two-form `φ` on `M × M'` takes at `x`, on vectors `v` and
`w`, the value of `φ` at `(x, b)` on the vectors `(v, 0)` and `(w, 0)`, carried to the tangent
space of `M × M'` by the inverse of `Manifold.tangentSpaceProdEquiv`. Unlike in
`mpullback_prodMk_left_apply_two`, these vectors are tangent vectors of `M × M'` without
unfolding `TangentSpace`, so lemmas that evaluate a form through
`Manifold.tangentSpaceProdEquiv` rewrite the right-hand side. -/
theorem mpullback_prodMk_left_apply_two' (b : M') (φ : RoughForm (I.prod I') (M × M') F 2)
    (x : M) (v w : TangentSpace I x) :
    mpullback I (I.prod I') (fun x ↦ (x, b)) φ x ![v, w] =
      φ (x, b) ![(Manifold.tangentSpaceProdEquiv (x, b)).symm (v, 0),
        (Manifold.tangentSpaceProdEquiv (x, b)).symm (w, 0)] := by
  rw [mpullback_prodMk_left_apply']
  exact congrArg _ (funext fun i ↦ by fin_cases i <;> simp)

end RoughForm

end TauCeti

end
