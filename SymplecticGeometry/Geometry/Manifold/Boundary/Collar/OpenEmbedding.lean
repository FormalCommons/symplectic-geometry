/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Collars carried by open embeddings

An open embedding `φ : X → X'` carries a collar `c : D × [0, 1) → X` of a subset `D` of `X`, in
the sense of Tau Ceti's `TauCeti.IsCollar`, to a collar of the image `φ '' D`: the map that sends
`(φ m, t)` to `φ (c (m, t))`. A homeomorphism `e` is the case `φ = e`, with
`e.isEmbedding.homeomorphImage D` in place of `e.image D`. Tau Ceti's
`TauCeti.IsCollared.of_homeomorph` says that a collar of the image exists for a homeomorphism;
this file names one, so that statements about the collar of `φ '' D` can be computed from those
about `c`.

## Main definitions

* `TauCeti.IsCollar.embeddingCollar`: for an embedding `φ`, the map `φ '' D × [0, 1) → X'` that
  sends `(φ m, t)` to `φ (c (m, t))`.

## Main results

* `TauCeti.IsCollar.embeddingCollar_image_apply`: it sends `(φ m, t)` to `φ (c (m, t))`.
* `TauCeti.IsCollar.isCollar_embeddingCollar`: it is a collar of `φ '' D` when `c` is a collar
  of `D` and `φ` is an open embedding. The proof follows that of Tau Ceti's
  `TauCeti.IsCollared.of_homeomorph`, for the explicit collar in place of its existence, with
  Mathlib's `Topology.IsEmbedding.homeomorphImage` in place of `Homeomorph.image`.
-/

public section

open Set Topology

namespace TauCeti.IsCollar

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {φ : X → X'}
  (hφ : IsEmbedding φ) {D : Set X} (c : D × Ico (0 : ℝ) 1 → X)

/-- The map `c : D × [0, 1) → X` carried by an embedding `φ : X → X'` to a map
`φ '' D × [0, 1) → X'`, sending `(φ m, t)` to `φ (c (m, t))`. It is a collar of `φ '' D` when
`c` is a collar of `D` and `φ` is an open embedding (`TauCeti.IsCollar.isCollar_embeddingCollar`).
-/
noncomputable def embeddingCollar : ↥(φ '' D) × Ico (0 : ℝ) 1 → X' :=
  φ ∘ c ∘ Prod.map (hφ.homeomorphImage D).symm id

lemma embeddingCollar_def :
    embeddingCollar hφ c = φ ∘ c ∘ Prod.map (hφ.homeomorphImage D).symm id :=
  (rfl)

/-- The collar carried by `φ` sends `(φ m, t)` to `φ (c (m, t))`. -/
@[simp]
lemma embeddingCollar_image_apply (m : D) (t : Ico (0 : ℝ) 1) :
    embeddingCollar hφ c (hφ.homeomorphImage D m, t) = φ (c (m, t)) := by
  rw [embeddingCollar_def, Function.comp_apply, Function.comp_apply, Prod.map_apply,
    Homeomorph.symm_apply_apply, id]

/-- A collar `c` of `D` carried by an open embedding `φ` is a collar of `φ '' D`. -/
theorem isCollar_embeddingCollar (hφ : IsOpenEmbedding φ)
    (hc : IsCollar (Subtype.val : D → X) c) :
    IsCollar (Subtype.val : ↥(φ '' D) → X') (embeddingCollar hφ.isEmbedding c) := by
  have h := (hc.comp_homeomorph (hφ.isEmbedding.homeomorphImage D).symm).isOpenEmbedding_comp hφ
  -- `φ` sends the point of `D` corresponding to `y ∈ φ '' D` back to `y`.
  have hval : (φ ∘ Subtype.val ∘ (hφ.isEmbedding.homeomorphImage D).symm : ↥(φ '' D) → X') =
      Subtype.val :=
    funext fun y ↦ congrArg Subtype.val ((hφ.isEmbedding.homeomorphImage D).apply_symm_apply y)
  rw [hval] at h
  exact h

end TauCeti.IsCollar

end
