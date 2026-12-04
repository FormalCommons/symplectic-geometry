/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Nondegeneracy of reflexive bilinear forms, their restrictions and perturbations

For a reflexive bilinear form `B` and a submodule `W`, the restriction of `B` to `W` is
nondegenerate exactly when the only vector of `W` that pairs to zero under `B` with all of `W`
is zero (`LinearMap.BilinForm.IsRefl.nondegenerate_restrict_iff`). This is the vector form of
Tau Ceti's `LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal`, and holds over
any commutative semiring. Its proof follows the elementwise step of Tau Ceti's
`Module.Dual.isContact_iff_of_isRefl`, checking both sides of nondegeneracy directly.

A linear equivalence `e` that carries a bilinear form `B` to `B'` carries the restriction of `B` to
the preimage of a submodule `W` to the restriction of `B'` to `W`, so one is nondegenerate exactly
when the other is (`LinearMap.BilinForm.nondegenerate_restrict_comap_iff`).

## Block diagonal forms

If `M` is the direct sum of submodules `W` and `H`, and a reflexive form `B` pairs `W` with `H`
to zero, then `B` is nondegenerate exactly when its restrictions to `W` and `H` both are
(`LinearMap.BilinForm.IsRefl.nondegenerate_iff_of_isCompl`).

## Nondegeneracy from a hyperplane with a one-dimensional radical

Let `B` be a reflexive bilinear form on a module `M` over a commutative ring without zero
divisors, and let `W` be a submodule that, together with one vector `e`, spans `M`. Suppose that
the radical of the restriction of `B` to `W` is the line spanned by a vector `x ∈ W`, and that
`B x e ≠ 0`. Then `B` is nondegenerate
(`LinearMap.BilinForm.IsRefl.nondegenerate_of_ker_restrict_eq_span_singleton`).

Over a field this applies to a hyperplane `W` and any `e ∉ W`; the hypotheses force `e ∉ W`
anyway, since `x` pairs to zero with all of `W`. For alternating forms this is the step, on each
tangent space, of the proof that the coupling forms of the minimal coupling construction of
Sternberg and Weinstein are symplectic (McDuff–Salamon, Proposition 5.1.9): there `W` is the
kernel of the differential of the coupling parameter, and `x` is the generator of the circle
action.

## Adding a decomposable form to an alternating one

Let `B` be a nondegenerate alternating form, `a` and `b` linear forms, and `w` the vector with
`B w = b`. If `1 + a w ≠ 0`, then `B + linMulLin a b - linMulLin b a`, the form
`(v, v') ↦ B v v' + a v * b v' - b v * a v'`, is again nondegenerate
(`LinearMap.BilinForm.IsAlt.nondegenerate_add_linMulLin_sub`); no finiteness is needed. Over a
field, if `a` and the linear form `l` are also represented by `B`, as `B u = a` and `B y = l`,
the vector representing `l` for the new form is given explicitly in terms of `u`, `w` and `y`
(`LinearMap.BilinForm.IsAlt.eq_add_smul_of_add_linMulLin_sub`), and its value under `a` is
`(1 + a w)⁻¹ * a y` (`LinearMap.BilinForm.IsAlt.apply_eq_inv_mul_of_add_linMulLin_sub`). The
proofs use only that `B v v = 0`, which gives `a u = b w = 0` and `b u = -a w`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Proposition 5.1.9
-/

public section

namespace LinearMap.BilinForm

section Restrict

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- For a reflexive bilinear form `B`, the restriction of `B` to a submodule `W` is
nondegenerate if and only if every `u ∈ W` with `B u w = 0` for all `w ∈ W` is zero. -/
theorem IsRefl.nondegenerate_restrict_iff {B : LinearMap.BilinForm R M} (hB : B.IsRefl)
    {W : Submodule R M} :
    (B.restrict W).Nondegenerate ↔ ∀ u ∈ W, (∀ w ∈ W, B u w = 0) → u = 0 :=
  ⟨fun h u hu hw ↦ congrArg Subtype.val (h.1 ⟨u, hu⟩ fun w ↦ hw w w.property),
    fun h ↦ ⟨fun u hu ↦ Subtype.ext (h u u.property fun w hw ↦ hu ⟨w, hw⟩),
      fun u hu ↦ Subtype.ext (h u u.property fun w hw ↦ hB _ _ (hu ⟨w, hw⟩))⟩⟩

/-- Let `e : M ≃ₗ[R] M'` carry the bilinear form `B` to `B'`, that is `B u v = B' (e u) (e v)`.
Then for every submodule `W` of `M'`, the restriction of `B` to the preimage of `W` under `e` is
nondegenerate if and only if the restriction of `B'` to `W` is. -/
theorem nondegenerate_restrict_comap_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    {B : LinearMap.BilinForm R M} {B' : LinearMap.BilinForm R M'} (e : M ≃ₗ[R] M')
    (he : ∀ u v, B u v = B' (e u) (e v)) (W : Submodule R M') :
    (B.restrict (W.comap e.toLinearMap)).Nondegenerate ↔ (B'.restrict W).Nondegenerate := by
  let f := e.ofSubmodules (W.comap e.toLinearMap) W
    (Submodule.map_comap_eq_of_surjective e.surjective W)
  have hf : B.restrict (W.comap e.toLinearMap) = congr f.symm (B'.restrict W) := by
    ext u v
    simp [f, he]
  rw [hf, nondegenerate_congr_iff]

end Restrict

section IsCompl

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Let `W` and `H` be complementary submodules for which the reflexive bilinear form `B` is block
diagonal: `B w h = 0` for `w ∈ W` and `h ∈ H`. Then `B` is nondegenerate if and only if its
restrictions to `W` and to `H` both are. -/
theorem IsRefl.nondegenerate_iff_of_isCompl {B : LinearMap.BilinForm R M} (hB : B.IsRefl)
    {W H : Submodule R M} (hWH : IsCompl W H) (hB₀ : ∀ w ∈ W, ∀ h ∈ H, B w h = 0) :
    B.Nondegenerate ↔ (B.restrict W).Nondegenerate ∧ (B.restrict H).Nondegenerate := by
  have hB₁ : ∀ h ∈ H, ∀ w ∈ W, B h w = 0 := fun h hh w hw ↦ hB _ _ (hB₀ w hw h hh)
  rw [Nondegenerate, LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB,
    hB.nondegenerate_restrict_iff, hB.nondegenerate_restrict_iff]
  constructor
  · intro h
    refine ⟨fun u hu hW ↦ h u fun v ↦ ?_, fun u hu hH ↦ h u fun v ↦ ?_⟩ <;>
      obtain ⟨w, k, hw, hk, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hWH.codisjoint v
    · rw [map_add, hW w hw, hB₀ u hu k hk, add_zero]
    · rw [map_add, hB₁ u hu w hw, hH k hk, add_zero]
  · rintro ⟨hW, hH⟩ v hv
    obtain ⟨w, k, hw, hk, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hWH.codisjoint v
    have hw0 : w = 0 := hW w hw fun w' hw' ↦ by simpa [hB₁ k hk w' hw'] using hv w'
    have hk0 : k = 0 := hH k hk fun k' hk' ↦ by simpa [hB₀ w hw k' hk'] using hv k'
    rw [hw0, hk0, add_zero]

end IsCompl

variable {R M : Type*} [CommRing R] [NoZeroDivisors R] [AddCommGroup M] [Module R M]

/-- Let `B` be a reflexive bilinear form, and `W` a submodule with `W ⊔ R ∙ e = ⊤`. If the
kernel of the restriction of `B` to `W` is the line spanned by `x ∈ W`, and `B x e ≠ 0`, then `B`
is nondegenerate. -/
theorem IsRefl.nondegenerate_of_ker_restrict_eq_span_singleton {B : LinearMap.BilinForm R M}
    (hB : B.IsRefl) {W : Submodule R M} {x : W}
    (hW : LinearMap.ker (B.restrict W) = R ∙ x) {e : M} (hWe : W ⊔ R ∙ e = ⊤)
    (hxe : B x e ≠ 0) : B.Nondegenerate := by
  rw [Nondegenerate, LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB]
  intro v hv
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp (hWe ▸ Submodule.mem_top : v ∈ W ⊔ R ∙ e)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hx : x ∈ LinearMap.ker (B.restrict W) := hW ▸ Submodule.mem_span_singleton_self x
  have hxw : B x w = 0 := by simpa using LinearMap.congr_fun hx ⟨w, hw⟩
  have hc : c = 0 := by
    have h := hv x
    rw [map_add, LinearMap.add_apply, hB _ _ hxw, zero_add, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right fun hex ↦ hxe (hB _ _ hex)
  subst hc
  rw [zero_smul, add_zero] at hv ⊢
  have hwker : (⟨w, hw⟩ : W) ∈ LinearMap.ker (B.restrict W) :=
    LinearMap.ext fun w' ↦ by simpa using hv w'
  rw [hW] at hwker
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hwker
  have hw' : w = a • (x : M) := by simpa using congrArg Subtype.val ha.symm
  have h := hv e
  rw [hw', map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [hw', (mul_eq_zero.mp h).resolve_right hxe, zero_smul]

section LinMulLin

variable {R M : Type*} [CommRing R] [NoZeroDivisors R] [AddCommGroup M] [Module R M]

/-- Let `B` be a nondegenerate alternating bilinear form, `a` and `b` linear forms, and `w` a
vector with `B w v = b v` for all `v`. If `1 + a w ≠ 0`, then the bilinear form
`(v, v') ↦ B v v' + a v * b v' - b v * a v'` is nondegenerate. -/
theorem IsAlt.nondegenerate_add_linMulLin_sub {B : LinearMap.BilinForm R M} (hB : B.IsAlt)
    (hBn : B.Nondegenerate) {a b : M →ₗ[R] R} {w : M} (hw : ∀ v, B w v = b v)
    (haw : 1 + a w ≠ 0) : (B + linMulLin a b - linMulLin b a).Nondegenerate := by
  have hC : (B + linMulLin a b - linMulLin b a).IsAlt := fun v ↦ by
    simp [linMulLin_apply, hB.self_eq_zero, mul_comm]
  rw [Nondegenerate, LinearMap.IsRefl.nondegenerate_iff_separatingLeft hC.isRefl]
  intro x hx
  have hx' : ∀ v, B x v = b x * a v - a x * b v := fun v ↦ by
    have := hx v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, linMulLin_apply] at this
    linear_combination this
  have hbw : b w = 0 := by rw [← hw, hB.self_eq_zero]
  have hbx : b x = 0 := by
    have h := hx' w
    rw [← hB.neg_eq, hw, hbw, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp (show b x * (1 + a w) = 0 by linear_combination -h)).resolve_right haw
  have hxw : x = -a x • w := by
    rw [← sub_eq_zero]
    refine hBn.1 _ fun v ↦ ?_
    simp [hx', hbx, hw]
  have hax : a x = 0 := by
    have h := congrArg a hxw
    rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp (show a x * (1 + a w) = 0 by linear_combination h)).resolve_right haw
  rw [hxw, hax, neg_zero, zero_smul]

end LinMulLin

section LinMulLinField

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Let `B` be a nondegenerate alternating bilinear form, `a`, `b` and `l` linear forms, and
`u`, `w` and `y` vectors dual to `a`, `b` and `l` under `B`: `B u v = a v`, `B w v = b v` and
`B y v = l v` for all `v`. If `1 + a w ≠ 0` and `x` is dual to `l` under the bilinear form
`(v, v') ↦ B v v' + a v * b v' - b v * a v'`, then `x = y + (1 + a w)⁻¹ • (b y • u - a y • w)`. -/
theorem IsAlt.eq_add_smul_of_add_linMulLin_sub {B : LinearMap.BilinForm K M} (hB : B.IsAlt)
    (hBn : B.Nondegenerate) {a b l : M →ₗ[K] K} {u w y x : M} (hu : ∀ v, B u v = a v)
    (hw : ∀ v, B w v = b v) (hy : ∀ v, B y v = l v) (haw : 1 + a w ≠ 0)
    (hx : ∀ v, (B + linMulLin a b - linMulLin b a) x v = l v) :
    x = y + (1 + a w)⁻¹ • (b y • u - a y • w) := by
  have hxy : x = y - a x • w + b x • u := by
    rw [← sub_eq_zero]
    refine hBn.1 _ fun v ↦ ?_
    have := hx v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, linMulLin_apply] at this
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hu, hw, hy]
    linear_combination this
  have hau : a u = 0 := by rw [← hu, hB.self_eq_zero]
  have hbw : b w = 0 := by rw [← hw, hB.self_eq_zero]
  have hbu : b u = -a w := by rw [← hw, ← hu, hB.neg_eq]
  have hax : a x * (1 + a w) = a y := by
    have h := congrArg a hxy
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hau] at h
    linear_combination h
  have hbx : b x * (1 + a w) = b y := by
    have h := congrArg b hxy
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hbw, hbu] at h
    linear_combination h
  rw [eq_mul_inv_iff_mul_eq₀ haw |>.mpr hax, eq_mul_inv_iff_mul_eq₀ haw |>.mpr hbx] at hxy
  rw [hxy]
  module

/-- Under the hypotheses of `LinearMap.BilinForm.IsAlt.eq_add_smul_of_add_linMulLin_sub`, the
vector `x` dual to `l` under `(v, v') ↦ B v v' + a v * b v' - b v * a v'` satisfies
`a x = (1 + a w)⁻¹ * a y`. -/
theorem IsAlt.apply_eq_inv_mul_of_add_linMulLin_sub {B : LinearMap.BilinForm K M}
    (hB : B.IsAlt) (hBn : B.Nondegenerate) {a b l : M →ₗ[K] K} {u w y x : M}
    (hu : ∀ v, B u v = a v) (hw : ∀ v, B w v = b v) (hy : ∀ v, B y v = l v) (haw : 1 + a w ≠ 0)
    (hx : ∀ v, (B + linMulLin a b - linMulLin b a) x v = l v) :
    a x = (1 + a w)⁻¹ * a y := by
  have hau : a u = 0 := by rw [← hu, hB.self_eq_zero]
  rw [hB.eq_add_smul_of_add_linMulLin_sub hBn hu hw hy haw hx]
  simp only [map_add, map_smul, map_sub, smul_eq_mul, hau]
  field_simp
  ring

end LinMulLinField

end LinearMap.BilinForm

end
