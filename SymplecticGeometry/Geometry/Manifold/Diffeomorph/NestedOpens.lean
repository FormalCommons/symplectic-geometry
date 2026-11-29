/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Open subsets of an open subset, read in the ambient manifold

Let `W` be an open subset of a manifold `M`, and `V` an open subset of `W`. The image of `V`
under the inclusion `W → M` is an open subset `imageVal V` of `M`, contained in `W`, and `V` is
diffeomorphic to it by `diffeomorphImageVal V`, which keeps every point where it is. This
diffeomorphism and its inverse have identity differential, since the inclusions have.

## Main definitions

* `TopologicalSpace.Opens.imageVal`: the image in `M` of an open subset of `W`.
* `TopologicalSpace.Opens.diffeomorphImageVal`: the diffeomorphism from `V` onto `imageVal V`.

## Main results

* `TopologicalSpace.Opens.mfderiv_diffeomorphImageVal_apply`,
  `TopologicalSpace.Opens.mfderiv_diffeomorphImageVal_symm_apply`: both have identity
  differential.
* `TopologicalSpace.Opens.smul_mem_imageVal`: the image of an invariant open subset is invariant.

The two maps of `diffeomorphImageVal`, and the proofs that they are smooth, adapt the private
declarations `toImage`, `ofImage`, `contMDiff_toImage` and `contMDiff_ofImage` of Tau Ceti's
`TauCeti/Geometry/Manifold/Sheaf/Smooth/Restrict.lean`, which treat the image in `M` of an open
subset `V` of `U` as `U.isOpenEmbedding.isOpenMap.functor.obj V`, at smoothness `∞`; here the
image is an `Opens M` and the smoothness is any `n`.
-/

public section

open Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

namespace TopologicalSpace.Opens

variable {W : Opens M} (V : Opens W)

/-- The image in `M` of an open subset `V` of an open subset `W` of `M`. -/
def imageVal : Opens M :=
  ⟨Subtype.val '' (V : Set W), W.isOpen.isOpenMap_subtypeVal _ V.isOpen⟩

theorem coe_imageVal : (imageVal V : Set M) = Subtype.val '' (V : Set W) := (rfl)

variable {V} in
@[simp]
theorem mem_imageVal {x : M} : x ∈ imageVal V ↔ ∃ h : x ∈ W, (⟨x, h⟩ : W) ∈ V := by
  rw [← SetLike.mem_coe, coe_imageVal]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.property, hy⟩, fun ⟨h, hx⟩ ↦ ⟨_, hx, rfl⟩⟩

theorem coe_mem_imageVal (y : V) : ((y : W) : M) ∈ imageVal V :=
  ⟨y, y.property, rfl⟩

theorem imageVal_le : imageVal V ≤ W := by
  rintro _ ⟨y, -, rfl⟩
  exact y.property

/-- If `G` acts on `W` so that the inclusion `W → M` is equivariant, the image of a
`G`-invariant open subset of `W` is `G`-invariant. -/
theorem smul_mem_imageVal {G : Type*} [SMul G M] [SMul G W]
    (hc : ∀ (g : G) (x : W), ((g • x : W) : M) = g • (x : M)) {V : Opens W}
    (hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V) (g : G) {x : M} (hx : x ∈ imageVal V) :
    g • x ∈ imageVal V := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨g • y, hV g y hy, hc g y⟩

/-- An open subset `V` of an open subset `W` of `M` is diffeomorphic to its image in `M`, by the
map that keeps every point where it is. -/
noncomputable def diffeomorphImageVal : V ≃ₘ^n⟮I, I⟯ imageVal V where
  toFun y := ⟨y, coe_mem_imageVal V y⟩
  invFun x := ⟨⟨x, imageVal_le V x.property⟩, (mem_imageVal.1 x.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    (contMDiff_subtypeVal.comp contMDiff_subtypeVal :
      ContMDiff I I n ((Subtype.val : W → M) ∘ (Subtype.val : V → W)))
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1
    ((TauCeti.ContMDiff.subtypeVal_comp_iff W _).1
      (contMDiff_subtypeVal : ContMDiff I I n (Subtype.val : imageVal V → M)))

@[simp]
theorem coe_diffeomorphImageVal_apply (y : V) :
    (diffeomorphImageVal (I := I) (n := n) V y : M) = y := (rfl)

@[simp]
theorem coe_diffeomorphImageVal_symm_apply (x : imageVal V) :
    (((diffeomorphImageVal (I := I) (n := n) V).symm x : W) : M) = x := (rfl)

/-- The diffeomorphism onto the image, followed by the inclusion of the image in `W`, is the
inclusion of `V` in `W`. -/
theorem inclusion_comp_diffeomorphImageVal :
    inclusion (imageVal_le V) ∘ diffeomorphImageVal (I := I) (n := n) V = Subtype.val :=
  funext fun _ ↦ rfl

/-- The inverse of the diffeomorphism onto the image, followed by the inclusion of `V` in `W`, is
the inclusion of the image in `W`. -/
theorem subtypeVal_comp_diffeomorphImageVal_symm :
    Subtype.val ∘ (diffeomorphImageVal (I := I) (n := n) V).symm = inclusion (imageVal_le V) :=
  funext fun _ ↦ rfl

/-- The diffeomorphism from `V` onto its image has identity differential. -/
theorem mfderiv_diffeomorphImageVal_apply (y : V) (v : TangentSpace I y) :
    mfderiv I I (diffeomorphImageVal (I := I) (n := n) V) y v = v := by
  have h : (Subtype.val : imageVal V → M) ∘ diffeomorphImageVal (I := I) (n := n) V =
      (Subtype.val : W → M) ∘ Subtype.val :=
    funext (coe_diffeomorphImageVal_apply V)
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply, h,
    TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
  exact TauCeti.Manifold.mfderiv_subtype_val_apply _ _

/-- The inverse of the diffeomorphism from `V` onto its image has identity differential. -/
theorem mfderiv_diffeomorphImageVal_symm_apply (x : imageVal V) (v : TangentSpace I x) :
    mfderiv I I (diffeomorphImageVal (I := I) (n := n) V).symm x v = v := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply, subtypeVal_comp_diffeomorphImageVal_symm,
    TauCeti.Manifold.mfderiv_inclusion_apply]

end TopologicalSpace.Opens

end
