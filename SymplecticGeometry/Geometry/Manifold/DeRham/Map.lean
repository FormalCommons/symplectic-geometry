/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Pullbacks of closed forms

A complement to Tau Ceti's `TauCeti/Geometry/Manifold/DeRham/Map.lean`: the membership form of
the fact that a smooth map pulls closed forms back to closed forms,
`TauCeti.SmoothForm.mpullback_mem_closedForms`. It lets a caller state closedness of
`SmoothForm.mpullback f hf φ` directly, without passing through the subtype map
`TauCeti.closedForms.mpullback`. Also the form-level consequence of homotopy invariance,
`TauCeti.SmoothForm.mpullback_sub_mem_exactForms_of_homotopy`: smoothly homotopic maps pull a
closed form back to forms that differ by an exact form, and its case for the slices of a smooth
map `F : [0, 1] × M → M'`,
`TauCeti.SmoothForm.mpullback_slice_zero_sub_mpullback_slice_mem_exactForms`, through the
homotopy `(x, s) ↦ F (s t, x)`; in particular for the slices of a smooth isotopy,
`TauCeti.SmoothForm.mpullback_sub_mpullback_timeSlice_mem_exactForms`. Also the class-level
form of an identity of pull-backs, `TauCeti.deRhamCohomology.map_mk_eq_mk_of_mpullback_eq`: a
smooth map that pulls a closed form `α` back to a closed form `β` sends the class of `α` to that
of `β`; in particular, a diffeomorphism in the stabilizer of a closed form fixes its class,
`TauCeti.deRhamCohomology.map_mk_of_mem_diffeomorphStabilizer`. Two maps that differ by a
self-map inducing the identity on cohomology induce the same map,
`TauCeti.deRhamCohomology.map_eq_of_eq_comp_of_map_eq_id`; in particular, pulling a class
back along a map and then along a section of it gives the class back,
`TauCeti.deRhamCohomology.map_map_of_leftInverse`.

Finally, products `U × N` whose first factor `U` contracts smoothly to a point `c`: the map
`(u, y) ↦ (c, y)` induces the identity on de Rham cohomology,
`TauCeti.deRhamCohomology.map_prodMk_const_snd_eq_id`, and at the level of forms a closed form
on `U × N` differs by an exact form from the pull-back along `Prod.snd` of its restriction to the
slice `{c} × N`, `TauCeti.SmoothForm.sub_mpullback_snd_mpullback_prodMk_mem_exactForms`. Both
apply homotopy invariance to the homotopy `((u, y), t) ↦ (G (u, t), y)` built from a contraction
`G` of `U`.

## References

* [R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §2 (pullback
  commutes with the exterior derivative) and §4 (homotopy invariance).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M M' : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']

/-- The pullback of a closed smooth form along a smooth map is closed. -/
theorem mpullback_mem_closedForms (f : M → M') (hf : ContMDiff I I' ∞ f) {k : ℕ}
    {φ : SmoothForm I' M' ℝ k} (hφ : φ ∈ closedForms I' M' k) :
    SmoothForm.mpullback f hf φ ∈ closedForms I M k := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback,
    (mem_closedForms_iff_mextDerivₗ_eq_zero I' φ).mp hφ, map_zero]

/-- **Homotopic maps pull back closed forms to cohomologous forms.** If `F : M × [0, 1] → M'`
is a smooth homotopy from `f` to `g`, then for every closed real form `γ` on `M'` the difference
`f^* γ - g^* γ` is exact. -/
theorem mpullback_sub_mem_exactForms_of_homotopy [IsManifold I ∞ M] {f g : M → M'}
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g) {F : M × Set.Icc (0 : ℝ) 1 → M'}
    (hF : ContMDiff (I.prod (𝓡∂ 1)) I' ∞ F) (h₀ : ∀ x, F (x, 0) = f x)
    (h₁ : ∀ x, F (x, 1) = g x) {k : ℕ} {γ : SmoothForm I' M' ℝ k}
    (hγ : γ ∈ closedForms I' M' k) :
    SmoothForm.mpullback f hf γ - SmoothForm.mpullback g hg γ ∈ exactForms I M k := by
  have h := congrArg (· (deRhamCohomology.mk I' k ⟨γ, hγ⟩))
    (deRhamCohomology.map_eq_of_homotopy hf hg hF h₀ h₁ k)
  simp only [deRhamCohomology.map_mk] at h
  rw [deRhamCohomology.mk_eq_mk_iff] at h
  simpa using h

/-- The slices of a smooth map `F : [0, 1] × M → M'` pull a closed form `γ` back into one
class: for every time `t`, the difference `F(0, ·)^* γ - F(t, ·)^* γ` is exact. -/
theorem mpullback_slice_zero_sub_mpullback_slice_mem_exactForms [IsManifold I ∞ M]
    {F : unitInterval × M → M'} (hF : ContMDiff ((𝓡∂ 1).prod I) I' ∞ F) (t : unitInterval)
    {k : ℕ} {γ : SmoothForm I' M' ℝ k} (hγ : γ ∈ closedForms I' M' k) :
    SmoothForm.mpullback (fun x ↦ F (0, x)) (hF.comp (contMDiff_const.prodMk contMDiff_id)) γ -
        SmoothForm.mpullback (fun x ↦ F (t, x)) (hF.comp (contMDiff_const.prodMk contMDiff_id))
          γ ∈
      exactForms I M k :=
  mpullback_sub_mem_exactForms_of_homotopy _ _
    (F := fun q : M × Set.Icc (0 : ℝ) 1 ↦ F (Set.Icc.convexComb 0 t q.2, q.1))
    (hF.comp ((contMDiff_const.convexComb contMDiff_const contMDiff_snd).prodMk
      contMDiff_fst)) (fun x ↦ by simp) (fun x ↦ by simp) hγ

/-- The slices of a smooth isotopy `h` from `f₀` pull a closed form `γ` back into one class:
for every time `t`, the difference `f₀^* γ - (h_t)^* γ` is exact, where `h_t` is the slice of
`h` at time `t`. -/
theorem mpullback_sub_mpullback_timeSlice_mem_exactForms [IsManifold I ∞ M]
    {f₀ f₁ : C^∞⟮I, M; I', M'⟯} (h : SmoothIsotopy f₀ f₁) (t : unitInterval) {k : ℕ}
    {γ : SmoothForm I' M' ℝ k} (hγ : γ ∈ closedForms I' M' k) :
    SmoothForm.mpullback f₀ f₀.contMDiff γ -
        SmoothForm.mpullback (h.timeSlice t) (h.timeSlice t).contMDiff γ ∈
      exactForms I M k := by
  rw [SmoothForm.mpullback_congr _ (h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      (funext fun x ↦ (h.apply_zero x).symm),
    SmoothForm.mpullback_congr _ (h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      (funext (h.timeSlice_apply t))]
  exact mpullback_slice_zero_sub_mpullback_slice_mem_exactForms h.contMDiff t hγ

section ProdContraction

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {U N : Type*} [TopologicalSpace U] [ChartedSpace H U]
  [IsManifold I ∞ U] [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- **Closed forms on a product with a contractible factor.** Let `G : U × [0, 1] → U` be a
smooth homotopy from the identity of `U` to the constant map at `c`. Then every closed form `Θ`
on `U × N` differs by an exact form from `pr₂^* (ι_c^* Θ)`, the pull-back along the second
projection of the restriction of `Θ` to the slice `ι_c : y ↦ (c, y)`. -/
theorem sub_mpullback_snd_mpullback_prodMk_mem_exactForms {G : U × Set.Icc (0 : ℝ) 1 → U}
    (hG : ContMDiff (I.prod (𝓡∂ 1)) I ∞ G) {c : U} (hG₀ : ∀ x, G (x, 0) = x)
    (hG₁ : ∀ x, G (x, 1) = c) {k : ℕ} {Θ : SmoothForm (I.prod J) (U × N) ℝ k}
    (hΘ : Θ ∈ closedForms (I.prod J) (U × N) k) :
    Θ - SmoothForm.mpullback Prod.snd contMDiff_snd
        (SmoothForm.mpullback (fun y ↦ (c, y)) (contMDiff_const.prodMk contMDiff_id) Θ) ∈
      exactForms (I.prod J) (U × N) k := by
  have h := mpullback_sub_mem_exactForms_of_homotopy contMDiff_id
    (g := fun p : U × N ↦ (c, p.2)) (contMDiff_const.prodMk contMDiff_snd)
    (F := fun q : (U × N) × Set.Icc (0 : ℝ) 1 ↦ (G (q.1.1, q.2), q.1.2))
    ((hG.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)) (fun x ↦ by simp [hG₀]) (fun x ↦ by simp [hG₁]) hΘ
  rw [mpullback_id, LinearMap.id_apply] at h
  rwa [mpullback_mpullback,
    mpullback_congr (f := (fun y : N ↦ (c, y)) ∘ Prod.snd) _
      (contMDiff_const.prodMk contMDiff_snd) rfl]

end ProdContraction

end TauCeti.SmoothForm

namespace TauCeti.deRhamCohomology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- **Classes of pull-backs.** If a smooth map `f : M → M'` pulls a closed form `α` on `M'`
back to a closed form `β` on `M`, the map that `f` induces on de Rham cohomology sends the class
of `α` to that of `β`. -/
theorem map_mk_eq_mk_of_mpullback_eq {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] {f : M → M'} (hf : ContMDiff I I' ∞ f) {k : ℕ}
    {α : closedForms I' M' k} {β : closedForms I M k}
    (h : SmoothForm.mpullback f hf α.val = β.val) :
    map f hf k (mk I' k α) = mk I k β := by
  rw [map_mk]
  congr 1
  ext1
  rw [closedForms.coe_mpullback]
  exact h

/-- **A diffeomorphism that preserves a closed form fixes its class.** If `φ` lies in the
stabilizer of a closed form `σ`, the map that `φ` induces on de Rham cohomology sends the class
of `σ` to itself. -/
theorem map_mk_of_mem_diffeomorphStabilizer {k : ℕ} {σ : closedForms I M k}
    {φ : M ≃ₘ⟮I, I⟯ M} (hφ : φ ∈ SmoothForm.diffeomorphStabilizer σ.val) :
    map φ φ.contMDiff k (mk I k σ) = mk I k σ :=
  map_mk_eq_mk_of_mpullback_eq _ (SmoothForm.mem_diffeomorphStabilizer.1 hφ)

/-- **Maps that differ by a map that is the identity on cohomology.** Let `f : M → M` be a smooth
map that induces the identity on `H^k_dR(M)`. If smooth maps `g₁ g₂ : M → M'` satisfy
`g₁ = g₂ ∘ f`, then `g₁` and `g₂` induce the same map on `H^k_dR`. -/
theorem map_eq_of_eq_comp_of_map_eq_id {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M'] {f : M → M}
    {g₁ g₂ : M → M'} (hf : ContMDiff I I ∞ f) (hg₁ : ContMDiff I I' ∞ g₁)
    (hg₂ : ContMDiff I I' ∞ g₂) (hg : g₁ = g₂ ∘ f) {k : ℕ} (h : map f hf k = LinearMap.id) :
    map g₁ hg₁ k = map g₂ hg₂ k := by
  rw [map_congr hg₁ (hg₂.comp hf) hg, map_comp f g₂ hf hg₂ k, h, LinearMap.id_comp]

/-- **Pulling back along a map and then along a section.** If `s : M → M'` is a section of a
smooth map `f : M' → M`, that is `f ∘ s = id`, then pulling a class on `M` back along `f` and
then along `s` gives the class back. -/
theorem map_map_of_leftInverse {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] {f : M' → M} {s : M → M'}
    (hf : ContMDiff I' I ∞ f) (hs : ContMDiff I I' ∞ s) (hfs : Function.LeftInverse f s)
    {k : ℕ} (c : deRhamCohomology I M k) :
    map s hs k (map f hf k c) = c := by
  rw [← LinearMap.comp_apply, ← map_comp, map_congr (f := f ∘ s) _ contMDiff_id (funext hfs),
    map_id, LinearMap.id_apply]

section ProdContraction

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {U N : Type*} [TopologicalSpace U] [ChartedSpace H U]
  [IsManifold I ∞ U] [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- **Collapsing a contractible factor.** Let `G : U × [0, 1] → U` be a smooth homotopy from
the identity of `U` to the constant map at `c`. Then the map `(u, y) ↦ (c, y)` of `U × N` to
itself induces the identity on de Rham cohomology in every degree. -/
theorem map_prodMk_const_snd_eq_id {G : U × Set.Icc (0 : ℝ) 1 → U}
    (hG : ContMDiff (I.prod (𝓡∂ 1)) I ∞ G) {c : U} (hG₀ : ∀ x, G (x, 0) = x)
    (hG₁ : ∀ x, G (x, 1) = c) (k : ℕ) :
    map (I := I.prod J) (fun p : U × N ↦ (c, p.2)) (contMDiff_const.prodMk contMDiff_snd) k =
      LinearMap.id := by
  rw [← map_id]
  exact (map_eq_of_homotopy contMDiff_id (contMDiff_const.prodMk contMDiff_snd)
    (F := fun q : (U × N) × Set.Icc (0 : ℝ) 1 ↦ (G (q.1.1, q.2), q.1.2))
    ((hG.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)) (fun x ↦ by simp [hG₀]) (fun x ↦ by simp [hG₁])
    k).symm

end ProdContraction

end TauCeti.deRhamCohomology

end
