/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Eigenbundle.Involutive
public import TauCeti.Geometry.Symplectic.Manifold.Surface
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Related
import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis.CovariantDerivative

/-!
# The Nijenhuis tensor: naturality and the formula through a connection

This file adds to Tau Ceti's Nijenhuis tensor `TauCeti.SmoothAlmostComplexStructure.nijenhuis`
of a smooth almost complex structure `J`, which with Mathlib's bracket `mlieBracket` is
`N_J(X, Y) = [JX, JY] - [X, Y] - J[JX, Y] - J[X, JY]`:

* `N_J(v, Jv) = 0`;
* smoothness: `x ↦ N_J(x)` is a smooth section of the bundle of bilinear maps `TM × TM → TM`.
  On smooth vector fields `N_J` is the bracket expression above, which is smooth by Mathlib's
  `ContMDiffAt.mlieBracket_vectorField`; testing on the local frame of a trivialization of `TM`,
  twice, through Tau Ceti's `TauCeti.Manifold.contMDiffOn_hom_of_localFrame`, then gives the
  smoothness of the section, as Tau Ceti's `TauCeti.Manifold.contMDiffOn_bilinear_of_localFrame`
  does for bilinear forms;
* naturality for related vector fields: if a `C²` map `f : M → N` intertwines `J` with `K` near
  `x`, `df ∘ J = K ∘ df`, and the fields `X, Y` on `M` are `f`-related near `x` to fields `V, W`
  on `N`, then `df_x (N_J(X, Y) x) = N_K(V, W) (f x)`. The differential of `f` need not be
  invertible: each bracket is handled by Tau Ceti's
  `TauCeti.mfderiv_mlieBracket_of_eventually_related`;
* naturality: for a diffeomorphism `h : M → N` and a structure `J` on `N`, the Nijenhuis tensor of
  the pullback `h^* J` is the pullback of the Nijenhuis tensor of `J`. This is the case of the
  previous point where `f = h`, `h^* J` and `J` are intertwined by `dh`, and the fields on `M`
  are the pullbacks of fields on `N`;
* for a torsion-free covariant derivative `∇` on `TM`,
  `N_J(v, w) = (∇_{Jv} J) w - (∇_{Jw} J) v + (∇_v J) (J w) - (∇_w J) (J v)`, where
  `∇J` is the induced connection `CovariantDerivative.hom` applied to `J`. This is Tau Ceti's
  `nijenhuis_eq_hom_of_isTorsionFree`, whose last two terms the anticommutation of `∇_v J` with
  `J` (Tau Ceti's `CovariantDerivative.hom_apply_apply_anticomm`) brings to this form;
* the theorem `nijenhuis_tensor` that collects these with the properties of `N_J` that Tau Ceti and
  `IsIntegrable.nijenhuis_eq_zero` prove.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_self_apply`: `N_J(v, Jv) = 0`.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_nijenhuis`: `N_J` is a smooth section.
* `TauCeti.SmoothAlmostComplexStructure.contMDiffAt_nijenhuis_apply`: `N_J` of vector fields
  `C^n` at a point, for `n ≤ ∞`, is `C^n` there.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_nijenhuis_of_eventually_related`: naturality for
  related vector fields along any `C²` map intertwining two structures.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_pullback`: naturality under pullback along a
  diffeomorphism, on tangent vectors.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_mpullback`: the same on vector fields,
  `N_{h^* J}(h^* X, h^* Y) = h^* N_J(X, Y)`.
* `TauCeti.SmoothAlmostComplexStructure.nijenhuis_tensor`: the properties of the Nijenhuis
  tensor, as one theorem.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Proposition 4.2.1, Exercise 4.2.3, Lemma 4.2.4 and equation (4.2.4).
-/

public section

open Bundle FiberBundle VectorField Module.End Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- The Nijenhuis tensor vanishes on a vector and its image under `J`: `N_J(v, Jv) = 0`. -/
theorem nijenhuis_self_apply {x : M} (v : TangentSpace I x) : J.nijenhuis x v (J x v) = 0 := by
  simp

section Smooth

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField in
/-- A step of `contMDiff_nijenhuis`: on vector fields that are `C^∞` at `x`, `N_J` is the bracket
expression, which is `C^∞` at `x`. -/
private theorem contMDiffAt_nijenhuis_apply_of_smooth {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (T% (fun y ↦ J.nijenhuis y (X y) (Y y))) x := by
  have hJ {V : Π x : M, TangentSpace I x} (hV : CMDiffAt ∞ (T% V) x) :
      CMDiffAt ∞ (T% (fun z ↦ J z (V z))) x :=
    (J.toEndomorphism.contMDiff x).clm_bundle_apply hV
  have hbr {V W : Π x : M, TangentSpace I x} (hV : CMDiffAt ∞ (T% V) x)
      (hW : CMDiffAt ∞ (T% W) x) : CMDiffAt ∞ (T% (mlieBracket I V W)) x :=
    hV.mlieBracket_vectorField hW (by simp)
  -- The bracket expression is smooth at `x`, and near `x` it is the Nijenhuis tensor applied to
  -- `X` and `Y`, since these are differentiable there.
  have h := (((hbr (hJ hX) (hJ hY)).sub_section (hbr hX hY)).sub_section
    (hJ (hbr (hJ hX) hY))).sub_section (hJ (hbr hX (hJ hY)))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hX.of_le (by simp)),
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hY.of_le (by simp))] with y hXy hYy
  rw [J.nijenhuis_apply (hXy.mdifferentiableAt (by simp)) (hYy.mdifferentiableAt (by simp))]
  simp only [Pi.sub_apply]

/-- **The Nijenhuis tensor is smooth.** The map `x ↦ N_J(x)` is a smooth section of the bundle of
bilinear maps `TM × TM → TM`, the bundle of continuous linear maps from `TM` to the bundle of
continuous linear maps from `TM` to `TM`. -/
theorem contMDiff_nijenhuis :
    CMDiff ∞ (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
      (J.nijenhuis x)) := by
  intro x₀
  set e := trivializationAt E (TangentSpace I) x₀
  have he : e.baseSet ∈ 𝓝 x₀ := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀)
  let b := Module.finBasis ℝ E
  refine ContMDiffOn.contMDiffAt ?_ he
  -- Test the outer and then the inner linear maps on the local frame of `e`, on which `N_J` is
  -- smooth by `contMDiffAt_nijenhuis_apply_of_smooth`.
  apply TauCeti.Manifold.contMDiffOn_hom_of_localFrame
    (V' := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
    (e' := e.continuousLinearMap (RingHom.id ℝ) e) b (f := id) contMDiffOn_id
    (fun y hy ↦ ⟨hy, hy, hy⟩)
  intro i
  apply TauCeti.Manifold.contMDiffOn_hom_of_localFrame (V' := TangentSpace I) (e' := e) b
    (f := id) contMDiffOn_id (fun y hy ↦ ⟨hy, hy⟩)
  intro j y hy
  have hF (k : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (e.localFrame b k)) y :=
    (e.contMDiffOn_localFrame_baseSet_of_basis b k).contMDiffAt (e.open_baseSet.mem_nhds hy)
  exact (J.contMDiffAt_nijenhuis_apply_of_smooth (hF i) (hF j)).contMDiffWithinAt

/-- The Nijenhuis tensor sends vector fields that are `C^n` at `x`, for `n ≤ ∞`, to a vector field
that is `C^n` at `x`. -/
theorem contMDiffAt_nijenhuis_apply {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : CMDiffAt n (T% X) x) (hY : CMDiffAt n (T% Y) x) :
    CMDiffAt n (T% (fun y ↦ J.nijenhuis y (X y) (Y y))) x :=
  ((J.contMDiff_nijenhuis x).of_le hn).clm_bundle_apply₂ hX hY

end Smooth

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField in
/-- **Naturality of the Nijenhuis tensor for related vector fields.** Let `f : M → N` be `C²` at
`x` and intertwine `J` on `M` with `K` on `N` near `x`, `df_z ∘ J_z = K_{f z} ∘ df_z`. If the vector
fields `X, Y` on `M`, differentiable at `x`, are `f`-related near `x` to vector fields `V, W` on
`N`, differentiable at `f x`, then `df_x (N_J(X, Y) x) = N_K(V, W) (f x)`. The differential of `f`
need not be invertible. -/
theorem mfderiv_nijenhuis_of_eventually_related (K : SmoothAlmostComplexStructure I' N) {f : M → N}
    {x : M} (hf : ContMDiffAt I I' 2 f x)
    (hJK : ∀ᶠ z in 𝓝 x, ∀ v : TangentSpace I z,
      mfderiv I I' f z (J z v) = K (f z) (mfderiv I I' f z v))
    {X Y : Π z : M, TangentSpace I z} {V W : Π y : N, TangentSpace I' y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hV : MDiffAt (T% V) (f x))
    (hW : MDiffAt (T% W) (f x)) (hXV : ∀ᶠ z in 𝓝 x, mfderiv I I' f z (X z) = V (f z))
    (hYW : ∀ᶠ z in 𝓝 x, mfderiv I I' f z (Y z) = W (f z)) :
    mfderiv I I' f x (J.nijenhuis x (X x) (Y x)) = K.nijenhuis (f x) (V (f x)) (W (f x)) := by
  -- `J X` is related to `K V` near `x`, and likewise for `Y` and `W`.
  have hJ {A : Π z : M, TangentSpace I z} {B : Π y : N, TangentSpace I' y}
      (hAB : ∀ᶠ z in 𝓝 x, mfderiv I I' f z (A z) = B (f z)) :
      ∀ᶠ z in 𝓝 x, mfderiv I I' f z (J z (A z)) = K (f z) (B (f z)) := by
    filter_upwards [hJK, hAB] with z hz hzAB
    rw [hz, hzAB]
  have hbr {A B : Π z : M, TangentSpace I z} {A' B' : Π y : N, TangentSpace I' y}
      (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (hA' : MDiffAt (T% A') (f x))
      (hB' : MDiffAt (T% B') (f x)) (hAA' : ∀ᶠ z in 𝓝 x, mfderiv I I' f z (A z) = A' (f z))
      (hBB' : ∀ᶠ z in 𝓝 x, mfderiv I I' f z (B z) = B' (f z)) :
      mfderiv I I' f x (mlieBracket I A B x) = mlieBracket I' A' B' (f x) :=
    TauCeti.mfderiv_mlieBracket_of_eventually_related hf (by simp) hA hB hA' hB' hAA' hBB'
  have hJX := J.mdifferentiableAt_apply hX
  have hJY := J.mdifferentiableAt_apply hY
  have hKV := K.mdifferentiableAt_apply hV
  have hKW := K.mdifferentiableAt_apply hW
  rw [J.nijenhuis_apply hX hY, K.nijenhuis_apply hV hW, map_sub, map_sub, map_sub,
    hJK.self_of_nhds, hJK.self_of_nhds, hbr hJX hJY hKV hKW (hJ hXV) (hJ hYW),
    hbr hX hY hV hW hXV hYW, hbr hJX hY hKV hW (hJ hXV) hYW, hbr hX hJY hV hKW hXV (hJ hYW)]

/-- **Naturality of the Nijenhuis tensor.** For a diffeomorphism `h : M → N` and a smooth almost
complex structure `J` on `N`, the Nijenhuis tensor of the pullback `h^* J` at `x` is the Nijenhuis
tensor of `J` at `h x` read through the differential `dh_x`:
`N_{h^* J}(v, w) = (dh_x)⁻¹ N_J(dh_x v, dh_x w)`. -/
theorem nijenhuis_pullback (h : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N) (x : M)
    (v w : TangentSpace I x) :
    (pullback h J).nijenhuis x v w = (mfderiv I I' h x).inverse
      (J.nijenhuis (h x) (mfderiv I I' h x v) (mfderiv I I' h x w)) := by
  have hinv := h.isInvertible_mfderiv (by simp) (x := x)
  have hval (u : TangentSpace I x) :
      VectorField.mpullback I I' h (extend E' (mfderiv I I' h x u)) x = u := by
    rw [VectorField.mpullback_apply, extend_apply_self, hinv.inverse_apply_self]
  have hext (u : TangentSpace I x) : MDiffAt (T% (extend E' (mfderiv I I' h x u))) (h x) :=
    mdifferentiableAt_extend ..
  have key := (pullback h J).mfderiv_nijenhuis_of_eventually_related J
    ((h.contMDiff x).of_le (by simp)) (.of_forall (mfderiv_pullback_apply h J))
    ((hext v).mpullback_vectorField (h.contMDiff x) hinv (by simp))
    ((hext w).mpullback_vectorField (h.contMDiff x) hinv (by simp)) (hext v) (hext w)
    (.of_forall (h.mfderiv_apply_mpullback (by simp) _))
    (.of_forall (h.mfderiv_apply_mpullback (by simp) _))
  rw [hval, hval, extend_apply_self, extend_apply_self] at key
  rw [← key, hinv.inverse_apply_self]

/-- **Naturality of the Nijenhuis tensor on vector fields.** For a diffeomorphism `h : M → N`, a
smooth almost complex structure `J` on `N` and vector fields `X`, `Y` on `N`,
`N_{h^* J}(h^* X, h^* Y) = h^* N_J(X, Y)`. -/
theorem nijenhuis_mpullback (h : M ≃ₘ⟮I, I'⟯ N) (J : SmoothAlmostComplexStructure I' N)
    (X Y : Π z : N, TangentSpace I' z) (x : M) :
    (pullback h J).nijenhuis x (VectorField.mpullback I I' h X x)
        (VectorField.mpullback I I' h Y x) =
      VectorField.mpullback I I' h (fun y ↦ J.nijenhuis y (X y) (Y y)) x := by
  rw [nijenhuis_pullback, h.mfderiv_apply_mpullback (by simp),
    h.mfderiv_apply_mpullback (by simp), VectorField.mpullback_apply]

end Pullback

/-- **The Nijenhuis tensor.** Let `J` be a smooth almost complex structure on `M`. Brackets are
Mathlib's `mlieBracket`, and `N_J(X, Y) = [JX, JY] - [X, Y] - J[JX, Y] - J[X, JY]`.

1. `N_J` is a tensor, a continuous bilinear map on each tangent space, whose value on vector fields
   differentiable at a point is the expression above; it is skew-symmetric, and `x ↦ N_J(x)` is a
   smooth section of the bundle of bilinear maps `TM × TM → TM`.
2. `N_J(v, Jv) = 0`, `N_J(Jv, w) = N_J(v, Jw) = -J N_J(v, w)`, and `N_J = 0` in dimension two.
3. For a diffeomorphism `φ : M' → M` and vector fields `X`, `Y` on `M`,
   `N_{φ^* J}(φ^* X, φ^* Y) = φ^* N_J(X, Y)`.
4. A linear complex structure, constant on the model space `E`, has `N = 0`; so has `J` when it is
   integrable.
5. For every covariant derivative `∇` on `TM` without torsion,
   `N_J(v, w) = (∇_{Jv} J) w - (∇_{Jw} J) v + (∇_v J) (J w) - (∇_w J) (J v)`.
6. The bundle of `i`-eigenspaces of `J` in the complexified tangent bundle, whose sections are
   the fields `X - i J X`, is involutive if and only if `N_J = 0`.

Milestone: *Nijenhuis tensor*. -/
theorem nijenhuis_tensor :
    (∀ {X Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% X) x → MDiffAt (T% Y) x →
      J.nijenhuis x (X x) (Y x) =
        mlieBracket I (fun y ↦ J y (X y)) (fun y ↦ J y (Y y)) x - mlieBracket I X Y x -
          J x (mlieBracket I (fun y ↦ J y (X y)) Y x) -
          J x (mlieBracket I X (fun y ↦ J y (Y y)) x)) ∧
    (∀ (x : M) (v w : TangentSpace I x), J.nijenhuis x v w = -J.nijenhuis x w v) ∧
    CMDiff ∞ (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
      (J.nijenhuis x)) ∧
    (∀ (x : M) (v w : TangentSpace I x), J.nijenhuis x v (J x v) = 0 ∧
      J.nijenhuis x (J x v) w = -J x (J.nijenhuis x v w) ∧
      J.nijenhuis x v (J x w) = -J x (J.nijenhuis x v w)) ∧
    (Module.finrank ℝ E = 2 → J.nijenhuis = 0) ∧
    (∀ {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
      [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
      [ChartedSpace H' M'] [IsManifold I' ∞ M'] (φ : M' ≃ₘ⟮I', I⟯ M)
      (X Y : Π x : M, TangentSpace I x) (x : M'),
      (pullback φ J).nijenhuis x (VectorField.mpullback I' I φ X x)
          (VectorField.mpullback I' I φ Y x) =
        VectorField.mpullback I' I φ (fun y ↦ J.nijenhuis y (X y) (Y y)) x) ∧
    (∀ J₀ : AlmostComplexStructure E, J₀.constSmooth.nijenhuis = 0) ∧
    (J.IsIntegrable → J.nijenhuis = 0) ∧
    (∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), cov.torsion = 0 →
      ∀ (x : M) (v w : TangentSpace I x), J.nijenhuis x v w =
        cov.hom cov J.toEndomorphism x (J x v) w - cov.hom cov J.toEndomorphism x (J x w) v +
          cov.hom cov J.toEndomorphism x v (J x w) -
          cov.hom cov J.toEndomorphism x w (J x v)) ∧
    (IsInvolutiveComplexDistribution I
        (fun x ↦ eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) Complex.I) ↔
      J.nijenhuis = 0) := by
  exact ⟨fun hX hY ↦ J.nijenhuis_apply hX hY, fun x ↦ J.nijenhuis_antisymm, J.contMDiff_nijenhuis,
    fun x v w ↦ ⟨J.nijenhuis_self_apply v, J.nijenhuis_apply_left v w,
      J.nijenhuis_apply_right v w⟩, J.nijenhuis_eq_zero_of_finrank_eq_two,
    fun φ X Y x ↦ nijenhuis_mpullback φ J X Y x, fun J₀ ↦ J₀.nijenhuis_constSmooth,
    IsIntegrable.nijenhuis_eq_zero,
    fun cov hcov x v w ↦ by
      rw [J.nijenhuis_eq_hom_of_isTorsionFree (cov.isTorsionFree_iff_torsion_eq_zero.2 hcov),
        cov.hom_apply_apply_anticomm (J.mdifferentiableAt_toEndomorphism x) J.square_neg v w,
        cov.hom_apply_apply_anticomm (J.mdifferentiableAt_toEndomorphism x) J.square_neg w v]
      abel,
    J.isInvolutiveComplexDistribution_eigenspace_I_iff⟩

end SmoothAlmostComplexStructure

end TauCeti

end
