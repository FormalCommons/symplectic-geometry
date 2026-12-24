/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import SymplecticGeometry.Geometry.Manifold.Riemannian.PartialDiffeomorph
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionField
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Koszul
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Levi-Civita connection read through a partial diffeomorphism

Let `ψ : M → F` be a `C²` partial diffeomorphism from a Riemannian manifold onto an open subset of
a finite-dimensional real normed space, and let `G : F → F →L[ℝ] F →L[ℝ] ℝ` be the metric read in
`ψ` on an open set `U ⊆ ψ.target`, that is, `G = PartialDiffeomorph.gramInChart ψ` on `U`, so that
`G z u v = ⟪dψ⁻¹_z u, dψ⁻¹_z v⟫`. For a vector field `W` on `M` whose reading
`w z = dψ (W (ψ⁻¹ z))` is differentiable at `z ∈ U`, the Levi-Civita connection reads as the flat
derivative plus the Christoffel symbols of `G`:

`∇_{dψ⁻¹_z u} W = dψ⁻¹_z (Dw(z) u + Γ_G(z)(u, w z))`.

Put in terms of `CovariantDerivative.IsConnectionFieldAt`: at each point of `U`, the Levi-Civita
connection reads as `d + Γ_G` in `ψ` and the differentials `dψ_{ψ⁻¹ y}`.

The proof is that of Tau Ceti's
`TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add_christoffelSecondKind` and
`TauCeti.Manifold.two_mul_leviCivitaConnection_model_space`, through the Koszul formula applied to
the pullbacks along `ψ` of `w` and of constant fields. The Koszul expression on `M` is moved to
`F` by `TauCeti.Manifold.koszulBilinear_mpullback_of_eventually`, and computed on `F` by
`TauCeti.Manifold.koszulBilinear_const_const_model_space`. This gives `G` on the image under `dψ`
of the covariant derivative of the pullback of `w`; near `ψ⁻¹ z` the field `W` is that pullback,
and `G z` is nondegenerate, which gives the formula. The properties of `G` that this uses, its
symmetry, differentiability and nondegeneracy, are those of the metric in the chart.

## Main results

* `CovariantDerivative.apply_mfderiv_leviCivitaConnection_mpullback`: the pairing under `G` of
  the covariant derivative of the pullback of `w`, read through `dψ`, with a vector of `F`.
* `CovariantDerivative.leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind`: the
  Levi-Civita connection read through a partial diffeomorphism.
* `CovariantDerivative.isConnectionFieldAt_leviCivitaConnection_mfderiv`: the same reading,
  stated with `CovariantDerivative.IsConnectionFieldAt` and the Christoffel field `Γ_G`.

## References

* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176 (2018),
  Theorem 5.10 (the Koszul formula) and the Christoffel symbols of a metric in coordinates.
-/

public section

open Bundle Filter Manifold Set VectorField TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- **The Koszul formula pulled back from a normed space.** Let `f : M → F` be `C²` at `p`, with
invertible differentials near `p`, and let a field `G` of bilinear forms on `F`, differentiable
at `f p` with `G (f p)` symmetric, pull back to the metric of `M` near `p`. For constant fields
`u`, `v` and a field `w` on `F` differentiable at `f p`, write `X`, `Y`, `Z` for the pullbacks of
`u`, `w`, `v` along `f`. Then `2 ⟪∇_X Y, Z⟫(p)` is
`2 G(Dw(u), v) + (DG(u))(w, v) + (DG(w))(v, u) - (DG(v))(u, w)`, at `f p`. -/
theorem two_inner_leviCivitaConnection_mpullback_const {f : M → F} {p : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p)
    (hinv : ∀ᶠ y in 𝓝 p, (mfderiv I 𝓘(ℝ, F) f y).IsInvertible) {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hb : ∀ᶠ y in 𝓝 p, ∀ a c : TangentSpace I y,
      innerSL ℝ a c = G (f y) (mfderiv I 𝓘(ℝ, F) f y a) (mfderiv I 𝓘(ℝ, F) f y c))
    (hGd : DifferentiableAt ℝ G (f p)) (hsymm : ∀ a c, G (f p) a c = G (f p) c a) {w : F → F}
    (hw : DifferentiableAt ℝ w (f p)) (u v : F) :
    2 * inner ℝ (leviCivitaConnection I M (mpullback I 𝓘(ℝ, F) f w) p
        (mpullback I 𝓘(ℝ, F) f (fun _ ↦ u) p)) (mpullback I 𝓘(ℝ, F) f (fun _ ↦ v) p) =
      2 * G (f p) (fderiv ℝ w (f p) u) v + fderiv ℝ G (f p) u (w (f p)) v +
        fderiv ℝ G (f p) (w (f p)) v u - fderiv ℝ G (f p) v u (w (f p)) := by
  have hb' : ∀ ⦃V V' : Π y : F, TangentSpace 𝓘(ℝ, F) y⦄, MDiffAt (T% V) (f p) →
      MDiffAt (T% V') (f p) → MDiffAt (fun y ↦ G y (V y) (V' y)) (f p) := by
    intro V V' hV hV'
    rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt] at hV hV'
    rw [mdifferentiableAt_iff_differentiableAt]
    exact (hGd.clm_apply hV).clm_apply hV'
  -- The constant fields on `F`, the field `w`, and their pullbacks to `M`.
  let C (a : F) : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
  let w' : Π y : F, TangentSpace 𝓘(ℝ, F) y := w
  have hC (a : F) : MDiffAt (T% (C a)) (f p) :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)
  have hw' : MDiffAt (T% w') (f p) :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hw
  have hpull {V : Π y : F, TangentSpace 𝓘(ℝ, F) y} (hV : MDiffAt (T% V) (f p)) :
      MDiffAt (T% (mpullback I 𝓘(ℝ, F) f V)) p :=
    hV.mpullback_vectorField hf hinv.self_of_nhds le_rfl
  -- The Koszul formula on `M`, and the Koszul expression moved to `F` and computed there.
  have hKB := koszulBilinear_mpullback_of_eventually (b := fun _ ↦ innerSL ℝ) (b' := G)
    hf hinv hb hb' (hC u) (Y := w) hw' (hC v)
  rw [koszulBilinear_const_const_model_space hGd hw hsymm u v] at hKB
  exact (two_inner_leviCivitaConnection_eq_koszul (hpull (hC u)) (hpull hw') (hpull (hC v))).trans
    ((koszul_apply ..).trans ((koszulBilinear_apply ..).symm.trans hKB))

/-- **The Koszul formula read through a partial diffeomorphism.** Let `ψ : M → F` be a `C^n`
partial diffeomorphism, `2 ≤ n`, onto an open subset of a normed space, and `G` equal on an open
set `U ⊆ ψ.target` to the metric in the chart `ψ.gramInChart`, `G y u v = ⟪dψ⁻¹_y u, dψ⁻¹_y v⟫`. For
`w : F → F` differentiable at `z ∈ U`, the covariant derivative `A` of the pullback of `w` along
`ψ` in the direction `dψ⁻¹_z u` satisfies `G z (dψ A) v = G z (Dw(z) u) v + Γ₁(z)(u, w z, v)`,
with `Γ₁` the Christoffel symbols of the first kind of `G`. -/
theorem apply_mfderiv_leviCivitaConnection_mpullback {n : ℕ∞ω}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hn : 2 ≤ n) {U : Set F} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hG : EqOn G ψ.gramInChart U)
    {w : F → F} {z : F} (hz : z ∈ U) (hwz : DifferentiableAt ℝ w z) (u v : F) :
    G z (mfderiv I 𝓘(ℝ, F) ψ (ψ.symm z) (leviCivitaConnection I M (mpullback I 𝓘(ℝ, F) ψ w)
        (ψ.symm z) (mfderiv 𝓘(ℝ, F) I ψ.symm z u))) v =
      G z (fderiv ℝ w z u) v + christoffelFirstKind G z u (w z) v := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hzt : z ∈ ψ.target := hUψ hz
  set p := ψ.symm z
  have hp : p ∈ ψ.source := ψ.map_target hzt
  have hψp : ψ p = z := ψ.right_inv hzt
  have hO : ψ.source ∩ ψ ⁻¹' U ∈ 𝓝 p :=
    -- `show` states the membership through the coercion of `ψ` that `hψp` rewrites.
    (ψ.toOpenPartialHomeomorph.isOpen_inter_preimage hU).mem_nhds
      ⟨hp, show ψ p ∈ U from hψp.symm ▸ hz⟩
  have hinv : ∀ᶠ y in 𝓝 p, (mfderiv I 𝓘(ℝ, F) ψ y).IsInvertible :=
    eventually_of_mem hO fun y hy ↦ ψ.isInvertible_mfderiv hn0 hy.1
  have hψC : ContMDiffAt I 𝓘(ℝ, F) n ψ p :=
    (ψ.contMDiffOn p hp).contMDiffAt (ψ.open_source.mem_nhds hp)
  -- Near `p`, the inner product is `G` read through `dψ`.
  have hb : ∀ᶠ y in 𝓝 p, ∀ a c : TangentSpace I y,
      innerSL ℝ a c = G (ψ y) (mfderiv I 𝓘(ℝ, F) ψ y a) (mfderiv I 𝓘(ℝ, F) ψ y c) := by
    filter_upwards [hO] with y hy a c
    rw [hG hy.2, ψ.gramInChart_apply_mfderiv_apply hn0 hy.1, innerSL_apply_apply]
  have hGd : DifferentiableAt ℝ G z :=
    (((ψ.contDiffOn_gramInChart (m := 1) (by rw [one_add_one_eq_two]; exact hn)).differentiableOn
      one_ne_zero z hzt).differentiableAt (ψ.open_target.mem_nhds hzt)).congr_of_eventuallyEq
      (hG.eventuallyEq_of_mem (hU.mem_nhds hz))
  have hsymm : ∀ y ∈ U, ∀ a c, G y a c = G y c a := fun y hy a c ↦ by
    rw [hG hy, ψ.gramInChart_comm]
  have hK := two_inner_leviCivitaConnection_mpullback_const (hψC.of_le hn) hinv hb
    (hψp ▸ hGd) (hψp ▸ hsymm z hz) (hψp ▸ hwz) u v
  rw [hψp] at hK
  let C (a : F) : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
  rw [← ψ.mpullback_apply_symm hn0 (C u) hzt]
  set A := leviCivitaConnection I M (mpullback I 𝓘(ℝ, F) ψ w) p (mpullback I 𝓘(ℝ, F) ψ (C u) p)
  -- The pairing on the left, moved to `F`.
  have hin : inner ℝ A (mpullback I 𝓘(ℝ, F) ψ (C v) p) = G z (mfderiv I 𝓘(ℝ, F) ψ p A) v := by
    have hv : mfderiv I 𝓘(ℝ, F) ψ p (mpullback I 𝓘(ℝ, F) ψ (C v) p) = v := by
      rw [mpullback_apply]; exact hinv.self_of_nhds.self_apply_inverse _
    rw [← innerSL_apply_apply, hb.self_of_nhds, hv, hψp]
  have hc := TauCeti.fderiv_apply_apply_comm (c := G)
    (eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ hsymm y hy u v) (w z)
  rw [christoffelFirstKind_apply]
  linarith

/-- **The Levi-Civita connection read through a partial diffeomorphism.** Let
`ψ : M → F` be a `C^n` partial diffeomorphism, `2 ≤ n`, onto an open subset of a normed space,
and `G` equal on an open set `U ⊆ ψ.target` to the metric in the chart `ψ.gramInChart`,
`G z u v = ⟪dψ⁻¹_z u, dψ⁻¹_z v⟫`. If a vector field `W` on `M` reads as
`w y = dψ (W (ψ⁻¹ y))` on `U`, and `w` is differentiable at `z ∈ U`, then
`∇_{dψ⁻¹_z u} W = dψ⁻¹_z (Dw(z) u + Γ_G(z)(u, w z))`, with `Γ_G` the Christoffel symbols of the
second kind of `G`, its direction first. -/
theorem leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind {n : ℕ∞ω}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hn : 2 ≤ n) {U : Set F} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hG : EqOn G ψ.gramInChart U)
    {W : Π x : M, TangentSpace I x} {w : F → F}
    (hw : ∀ y ∈ U, w y = mfderiv I 𝓘(ℝ, F) ψ (ψ.symm y) (W (ψ.symm y)))
    {z : F} (hz : z ∈ U) (hwz : DifferentiableAt ℝ w z) (u : F) :
    leviCivitaConnection I M W (ψ.symm z) (mfderiv 𝓘(ℝ, F) I ψ.symm z u) =
      mfderiv 𝓘(ℝ, F) I ψ.symm z (fderiv ℝ w z u + christoffelSecondKind G z u (w z)) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hzt : z ∈ ψ.target := hUψ hz
  set p := ψ.symm z
  have hp : p ∈ ψ.source := ψ.map_target hzt
  have hψp : ψ p = z := ψ.right_inv hzt
  -- Near `p`, the field `W` is the pullback of `w`, so the two have the same covariant derivative.
  have hO : ψ.source ∩ ψ ⁻¹' U ∈ 𝓝 p :=
    -- `show` states the membership through the coercion of `ψ` that `hψp` rewrites.
    (ψ.toOpenPartialHomeomorph.isOpen_inter_preimage hU).mem_nhds
      ⟨hp, show ψ p ∈ U from hψp.symm ▸ hz⟩
  have hWY : ∀ᶠ y in 𝓝 p, W y = mpullback I 𝓘(ℝ, F) ψ w y :=
    eventually_of_mem hO (ψ.eqOn_mpullback hn0 (Y := w) hw)
  let w' : Π y : F, TangentSpace 𝓘(ℝ, F) y := w
  have hY : MDiffAt (T% (mpullback I 𝓘(ℝ, F) ψ w')) p := by
    refine MDifferentiableAt.mpullback_vectorField ?_
      ((ψ.contMDiffOn p hp).contMDiffAt (ψ.open_source.mem_nhds hp)) 
      (ψ.isInvertible_mfderiv hn0 hp) hn
    rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt, hψp]; exact hwz
  have hW : MDiffAt (T% W) p := hY.congr_of_eventuallyEq <| by
    filter_upwards [hWY] with y hy
    rw [hy]
  rw [(leviCivitaConnection I M).isCovariantDerivativeOn.congr_of_eventuallyEq hW hY
    Filter.univ_mem hWY]
  -- The pairing of `dψ` of the left side with every `v` under the nondegenerate `G z` is known.
  set A := leviCivitaConnection I M (mpullback I 𝓘(ℝ, F) ψ w') p (mfderiv 𝓘(ℝ, F) I ψ.symm z u)
  have hnd := hG hz ▸ ψ.nondegenerate_gramInChart hn0 hzt
  have hmain : mfderiv I 𝓘(ℝ, F) ψ p A = fderiv ℝ w z u + christoffelSecondKind G z u (w z) := by
    -- `show` gives the differential the type `F`, rather than a tangent space of `F`, so that
    -- the difference is taken in `F`.
    refine sub_eq_zero.1 (hnd.1 ((show F from mfderiv I 𝓘(ℝ, F) ψ p A) -
      (fderiv ℝ w z u + christoffelSecondKind G z u (w z))) fun v ↦ ?_)
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub, map_add, sub_apply, add_apply,
      apply_christoffelSecondKind hnd,
      apply_mfderiv_leviCivitaConnection_mpullback ψ hn hU hUψ hG hz hwz u v]
    ring
  -- The tangent spaces at `z` and at `ψ p` are both `F`.
  have hback : ∀ z' : F, z' = ψ p →
      mfderiv 𝓘(ℝ, F) I ψ.symm z' (mfderiv I 𝓘(ℝ, F) ψ p A) = A := by
    rintro _ rfl
    exact ψ.mfderiv_symm_apply_mfderiv_apply hn0 hp A
  rw [← hmain]
  exact (hback z hψp.symm).symm

/-- **The Levi-Civita connection reads as `d + Γ_G` through a partial diffeomorphism.** Let
`ψ : M → F` be a `C^n` partial diffeomorphism, `2 ≤ n`, onto an open subset of a normed space,
and `G` equal on an open set `U ⊆ ψ.target` to the metric in the chart `ψ.gramInChart`. Then at
each `z ∈ U` the Levi-Civita connection reads as `d + Γ_G` in `ψ` and the differentials
`dψ_{ψ⁻¹ y}` (`CovariantDerivative.IsConnectionFieldAt`), where `Γ_G` is the field of
Christoffel symbols of the second kind of `G`. -/
theorem isConnectionFieldAt_leviCivitaConnection_mfderiv {n : ℕ∞ω}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hn : 2 ≤ n) {U : Set F} (hU : IsOpen U)
    (hUψ : U ⊆ ψ.target) {G : F → F →L[ℝ] F →L[ℝ] ℝ} (hG : EqOn G ψ.gramInChart U)
    {z : F} (hz : z ∈ U) :
    IsConnectionFieldAt (leviCivitaConnection I M) ψ U
      (fun y ↦ mfderiv I 𝓘(ℝ, F) ψ (ψ.symm y)) (christoffelSecondKind G) z :=
  (isConnectionFieldAt_mfderiv_iff ψ (by rintro rfl; simp at hn) (hUψ hz)).2
    fun _ _ hw hwz u ↦ leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind ψ hn
      hU hUψ hG hw hz hwz u

end CovariantDerivative

end
