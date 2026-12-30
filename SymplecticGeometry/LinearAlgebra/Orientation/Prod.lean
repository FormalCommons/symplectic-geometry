/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Prod
public import TauCeti.LinearAlgebra.Orientation.ShortExact

/-!
# Product orientations: zero-dimensional factors and block-triangular maps

A module of rank zero has two orientations of the empty index type, `positiveOrientation` and
its negative. The product orientation (Tau Ceti's `Orientation.prod`) of an orientation `o` of
`E` with the positive orientation of a zero-dimensional module `F` is the image of `o` under the
inclusion `E ≃ E × F`, `v ↦ (v, 0)` (`Orientation.prod_positiveOrientation_right`). This is the
case of Tau Ceti's `Orientation.reindex_prod_of_right_eq_zero` where the second orientation is
the positive one, so that no sign and no reindexing appear. When both
factors have rank zero, the product of two orientations is positive exactly when they have the
same sign (`Orientation.prod_eq_positiveOrientation_iff`): the product of the two positive
orientations is positive, and Tau Ceti's `Orientation.prod_eq_prod_iff` compares two products.

Over a linearly ordered field, a linear equivalence `f : E × F ≃ U × W` that is block lower
triangular, sending `(x, 0)` to `(e x, *)` and `(0, y)` to `(0, e' y)`, carries the product of
orientations `o` and `p` to the product of their images under `e` and `e'`
(`Orientation.map_prod_of_blockTriangular`). The proof factors `f` as `e × e'` followed by a
shear, and applies Tau Ceti's `Orientation.map_prod` and `Orientation.map_skewProd_refl`. For a
splitting `V = H ⊕ N` this gives `Orientation.map_map_prodEquivOfIsCompl_prod`: an equivalence
`D : V ≃ U × W` that maps `N` into `{0} × W` sends the orientation of `V` induced by orientations
of `H` and `N` to the product of their images in `U` and `W`.

For the same splitting, bases `bH` of `H` and `bN` of `N`, and any vectors `x i ∈ N`, the vectors
`bH i - x i` followed by those of `bN` form a basis of `V` with the orientation induced by those of
`bH` and `bN` (`Orientation.exists_basis_orientation_eq_map_prodEquivOfIsCompl_prod`, and
`Orientation.map_prodEquivOfIsCompl_prod` for a given basis): it is the image of the product
basis under a lower triangular shear of `H × N`, which Tau Ceti's `Orientation.map_skewProd_refl`
says preserves orientations. When `bN` has `b` vectors followed by `c` vectors, the first `b` and
the vectors `bH i - x i` lie in the kernel of a surjection `π : V → W`, and the images of the last
`c` form a basis `bW` of `W`, the first two blocks form a basis of `ker π` whose orientation is
the one induced by those of `V` and of `bW` through `0 → ker π → V → W → 0`, Tau Ceti's
`Orientation.shortExactLeft`
(`Orientation.exists_basis_orientation_eq_shortExactLeft_reindex_map_prodEquivOfIsCompl_prod`, and
`Orientation.shortExactLeft_reindex_map_prodEquivOfIsCompl_prod` for a given basis). Its proof
applies Tau Ceti's `Orientation.shortExactLeft_eq_iff` and
`Orientation.shortExact_basis_orientation`.
-/

public section

open Module

namespace Orientation

section CommRing

variable {R E F : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] {m : ℕ}
  [Module.Free R E] [Module.Finite R E] [Module.Free R F] [Module.Finite R F]

/-- The product of an orientation `o` of `E` with the positive orientation of a zero-dimensional
module `F` is the image of `o` under the inclusion `E ≃ E × F`, `v ↦ (v, 0)`. -/
theorem prod_positiveOrientation_right [Unique F] (o : Orientation R E (Fin m))
    (hm : finrank R E = m) (hn : finrank R F = 0) :
    o.prod positiveOrientation hm hn =
      o.map (Fin m) (LinearEquiv.prodUnique (R := R) (M := E) (M₂ := F)).symm := by
  -- The sign of the positive orientation relative to the empty basis of `F` is `1`.
  have hc : signBasis positiveOrientation (Module.finBasisOfFinrankEq R F hn) = 1 := by
    rw [← (Module.finBasisOfFinrankEq R F hn).orientation_isEmpty, signBasis_orientation]
  have h := reindex_prod_of_right_eq_zero o positiveOrientation hm hn (add_zero m) rfl
    (LinearEquiv.prodUnique (R := R) (M := E) (M₂ := F)).symm
    fun v ↦ Prod.ext rfl (Subsingleton.elim _ _)
  simpa [hc, finCongr_refl, reindex_refl] using h

/-- For empty index types `Fin m` and `Fin n`, the product of orientations `o` and `p` is the
positive orientation if and only if `o` and `p` are both positive or both negative. -/
theorem prod_eq_positiveOrientation_iff {n : ℕ} [IsEmpty (Fin m)] [IsEmpty (Fin n)]
    [IsEmpty (Fin (m + n))] (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : finrank R E = m) (hn : finrank R F = n) :
    o.prod p hm hn = positiveOrientation ↔
      (o = positiveOrientation ↔ p = positiveOrientation) := by
  have hpp : prod (positiveOrientation : Orientation R E (Fin m))
      (positiveOrientation : Orientation R F (Fin n)) hm hn = positiveOrientation := by
    rw [← (finBasisOfFinrankEq R E hm).orientation_isEmpty,
      ← (finBasisOfFinrankEq R F hn).orientation_isEmpty, prod_basis_orientation,
      Basis.orientation_isEmpty]
  rw [← hpp, prod_eq_prod_iff]

end CommRing

section Field

variable {K E F U W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] {m n : ℕ}

/-- A block lower triangular linear equivalence `f : E × F ≃ U × W`, one whose first component
on `(x, 0)` is `e x` and which sends `(0, y)` to `(0, e' y)`, carries the product of orientations
`o` of `E` and `p` of `F` to the product of the orientations `e o` of `U` and `e' p` of `W`. -/
theorem map_prod_of_blockTriangular (f : (E × F) ≃ₗ[K] U × W) (e : E ≃ₗ[K] U)
    (e' : F ≃ₗ[K] W) (hf₁ : ∀ x, (f (x, 0)).1 = e x) (hf₂ : ∀ y, f (0, y) = (0, e' y))
    (o : Orientation K E (Fin m)) (p : Orientation K F (Fin n)) (hm : finrank K E = m)
    (hn : finrank K F = n) :
    Orientation.map (Fin (m + n)) f (o.prod p hm hn) =
      (Orientation.map (Fin m) e o).prod (Orientation.map (Fin n) e' p)
        (e.finrank_eq.symm.trans hm) (e'.finrank_eq.symm.trans hn) := by
  -- `f` is `e × e'` followed by the shear `(u, w) ↦ (u, w + s u)`.
  let s : U →ₗ[K] W := LinearMap.snd K U W ∘ₗ f.toLinearMap ∘ₗ LinearMap.inl K E F ∘ₗ
    e.symm.toLinearMap
  have hf : f = (e.prodCongr e').trans
      ((LinearEquiv.refl K U).skewProd (LinearEquiv.refl K W) s) := by
    refine LinearEquiv.ext fun z ↦ ?_
    have hz : f z = f (z.1, 0) + f (0, z.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hz, hf₂]
    ext <;> simp [s, hf₁, add_comm]
  rw [hf, map_trans, map_prod, map_skewProd_refl]
  simp [finrank_prod, e.finrank_eq.symm.trans hm, e'.finrank_eq.symm.trans hn]

/-- Let `V = H ⊕ N` and let `D : V ≃ U × W` map `N` into `{0} × W`, with `D k = (0, e' k)` for
`k ∈ N` and `(D h).1 = e h` for `h ∈ H`. Then `D` carries the orientation of `V` induced by
orientations `o` of `H` and `p` of `N` (the image of their product under `H × N ≃ V`) to the
product of the orientations `e o` of `U` and `e' p` of `W`. -/
theorem map_map_prodEquivOfIsCompl_prod {V : Type*} [AddCommGroup V] [Module K V]
    {H N : Submodule K V} [FiniteDimensional K H] [FiniteDimensional K N] (hc : IsCompl H N)
    (D : V ≃ₗ[K] U × W) (e : H ≃ₗ[K] U) (e' : N ≃ₗ[K] W) (hD₁ : ∀ h : H, (D h).1 = e h)
    (hD₂ : ∀ k : N, D k = (0, e' k)) (o : Orientation K H (Fin m))
    (p : Orientation K N (Fin n)) (hm : finrank K H = m) (hn : finrank K N = n) :
    Orientation.map (Fin (m + n)) D
        (Orientation.map (Fin (m + n)) (Submodule.prodEquivOfIsCompl H N hc) (o.prod p hm hn)) =
      (Orientation.map (Fin m) e o).prod (Orientation.map (Fin n) e' p)
        (e.finrank_eq.symm.trans hm) (e'.finrank_eq.symm.trans hn) := by
  rw [← map_trans]
  exact map_prod_of_blockTriangular _ e e' (fun x ↦ by simp [hD₁]) (fun y ↦ by simp [hD₂]) o p
    hm hn

end Field

section IsCompl

variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {H N : Submodule K V} {a b c n : ℕ}

/-- Let `V = H ⊕ N`, let `bH` be a basis of `H` and `bN` one of `N`, and let `x` be any family of
vectors of `N` indexed like `bH`. Then the vectors `bH i - x i`, followed by the vectors of `bN`,
form a basis of `V`, and its orientation is the one that the product of the orientations of `bH`
and `bN` induces through `H × N ≃ V`. -/
theorem exists_basis_orientation_eq_map_prodEquivOfIsCompl_prod (hc : IsCompl H N)
    (bH : Basis (Fin a) K H) (bN : Basis (Fin n) K N) (x : Fin a → N)
    (ha : finrank K H = a) (hn : finrank K N = n) :
    ∃ B : Basis (Fin (a + n)) K V, (∀ i, B (Fin.castAdd n i) = (bH i : V) - x i) ∧
      (∀ j, B (Fin.natAdd a j) = bN j) ∧
      B.orientation = Orientation.map (Fin (a + n)) (Submodule.prodEquivOfIsCompl H N hc)
        (bH.orientation.prod bN.orientation ha hn) := by
  -- Subtracting `x` is the lower triangular shear `(u, w) ↦ (u, w + s u)` of `H × N`.
  let s : H →ₗ[K] N := bH.constr K (-x)
  let φ := ((LinearEquiv.refl K H).skewProd (LinearEquiv.refl K N) s).trans
    (Submodule.prodEquivOfIsCompl H N hc)
  refine ⟨((bH.prod bN).reindex finSumFinEquiv).map φ, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · simp [φ, s, sub_eq_add_neg]
  · simp [φ]
  · rw [Basis.orientation_map, ← prod_basis_orientation, map_trans, map_skewProd_refl]
    simp [finrank_prod, ha, hn]

/-- Let `V = H ⊕ N`, let `bH` be a basis of `H` and `bN` one of `N`, and let `x` be any family of
vectors of `N` indexed like `bH`. A basis `B` of `V` made of the vectors `bH i - x i` followed by
the vectors of `bN` has the orientation that the product of the orientations of `bH` and `bN`
induces through `H × N ≃ V`. -/
theorem map_prodEquivOfIsCompl_prod (hc : IsCompl H N) (bH : Basis (Fin a) K H)
    (bN : Basis (Fin n) K N) (x : Fin a → N) (ha : finrank K H = a) (hn : finrank K N = n)
    (B : Basis (Fin (a + n)) K V) (hB₁ : ∀ i, B (Fin.castAdd n i) = (bH i : V) - x i)
    (hB₂ : ∀ j, B (Fin.natAdd a j) = bN j) :
    Orientation.map (Fin (a + n)) (Submodule.prodEquivOfIsCompl H N hc)
      (bH.orientation.prod bN.orientation ha hn) = B.orientation := by
  obtain ⟨B', hB'₁, hB'₂, hB'⟩ :=
    exists_basis_orientation_eq_map_prodEquivOfIsCompl_prod hc bH bN x ha hn
  have hBB' : B = B' := Basis.eq_of_apply_eq fun k ↦
    Fin.addCases (fun i ↦ (hB₁ i).trans (hB'₁ i).symm) (fun j ↦ (hB₂ j).trans (hB'₂ j).symm) k
  rw [hBB', hB']

/-- Let `V = H ⊕ N` carry the orientation `oV` induced by the orientations of bases `bH` of `H`
and `bN` of `N`, where `bN` has `b` vectors followed by `c` vectors, and let `π : V → W` be onto,
with `W` oriented by a basis `bW` whose vectors are the images under `π` of the last `c` vectors
of `bN`. Let `B` be a basis of `ker π` made of vectors `bH i - x i`, with `x i ∈ N`, followed by
the first `b` vectors of `bN`. Then the orientation of `ker π` that `oV` and the orientation of
`bW` induce through `0 → ker π → V → W → 0` is that of `B`. -/
theorem shortExactLeft_reindex_map_prodEquivOfIsCompl_prod (hc : IsCompl H N)
    (bH : Basis (Fin a) K H) (bN : Basis (Fin (b + c)) K N) (x : Fin a → N)
    (ha : finrank K H = a) (hn : finrank K N = b + c) (π : V →ₗ[K] W)
    (hπ : Function.Surjective π) (bW : Basis (Fin c) K W)
    (hk : finrank K (LinearMap.ker π) = a + b) (hw : finrank K W = c)
    (hW : ∀ l, π (bN (Fin.natAdd b l)) = bW l) (B : Basis (Fin (a + b)) K (LinearMap.ker π))
    (hB₁ : ∀ i, (B (Fin.castAdd b i) : V) = bH i - x i)
    (hB₂ : ∀ j, (B (Fin.natAdd a j) : V) = bN (Fin.castAdd c j)) :
    shortExactLeft (LinearMap.ker π).injective_subtype π.exact_subtype_ker_map hπ hk hw
      (Orientation.reindex K V (finCongr (add_assoc a b c).symm)
        (Orientation.map (Fin (a + (b + c))) (Submodule.prodEquivOfIsCompl H N hc)
          (bH.orientation.prod bN.orientation ha hn))) bW.orientation = B.orientation := by
  obtain ⟨BV, hBV₁, hBV₂, hBV⟩ :=
    exists_basis_orientation_eq_map_prodEquivOfIsCompl_prod hc bH bN x ha hn
  rw [← hBV, ← Basis.orientation_reindex, shortExactLeft_eq_iff]
  refine shortExact_basis_orientation _ _ _ _ _ _ _ _ (fun k ↦ ?_) (fun l ↦ ?_)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Basis.reindex_apply, Submodule.subtype_apply, hB₁,
        show (finCongr (add_assoc a b c).symm).symm (Fin.castAdd c (Fin.castAdd b i)) =
          Fin.castAdd (b + c) i from Fin.ext (by simp), hBV₁]
    · rw [Basis.reindex_apply, Submodule.subtype_apply, hB₂,
        show (finCongr (add_assoc a b c).symm).symm (Fin.castAdd c (Fin.natAdd a j)) =
          Fin.natAdd a (Fin.castAdd c j) from Fin.ext (by simp), hBV₂]
  · rw [Basis.reindex_apply,
      show (finCongr (add_assoc a b c).symm).symm (Fin.natAdd (a + b) l) =
        Fin.natAdd a (Fin.natAdd b l) from Fin.ext (by simp [Nat.add_assoc]), hBV₂, hW]

/-- Let `V = H ⊕ N` carry the orientation `oV` induced by the orientations of bases `bH` of `H`
and `bN` of `N`, where `bN` has `b` vectors followed by `c` vectors, and let `π : V → W` be onto,
with `W` oriented by a basis `bW` whose vectors are the images under `π` of the last `c` vectors
of `bN`. If the vectors `bH i - x i`, with `x i ∈ N`, and the first `b` vectors of `bN` lie in
`ker π`, then they form a basis of `ker π`, and its orientation is the one that `oV` and the
orientation of `bW` induce through `0 → ker π → V → W → 0`. -/
theorem exists_basis_orientation_eq_shortExactLeft_reindex_map_prodEquivOfIsCompl_prod
    (hc : IsCompl H N) (bH : Basis (Fin a) K H) (bN : Basis (Fin (b + c)) K N) (x : Fin a → N)
    (ha : finrank K H = a) (hn : finrank K N = b + c) (π : V →ₗ[K] W)
    (hπ : Function.Surjective π) (bW : Basis (Fin c) K W)
    (hk : finrank K (LinearMap.ker π) = a + b) (hw : finrank K W = c)
    (hW : ∀ l, π (bN (Fin.natAdd b l)) = bW l) (hx : ∀ i, π ((bH i : V) - x i) = 0)
    (hb : ∀ j, π (bN (Fin.castAdd c j)) = 0) :
    ∃ B : Basis (Fin (a + b)) K (LinearMap.ker π),
      (∀ i, (B (Fin.castAdd b i) : V) = bH i - x i) ∧
      (∀ j, (B (Fin.natAdd a j) : V) = bN (Fin.castAdd c j)) ∧
      B.orientation =
        shortExactLeft (LinearMap.ker π).injective_subtype π.exact_subtype_ker_map hπ hk hw
          (Orientation.reindex K V (finCongr (add_assoc a b c).symm)
            (Orientation.map (Fin (a + (b + c))) (Submodule.prodEquivOfIsCompl H N hc)
              (bH.orientation.prod bN.orientation ha hn))) bW.orientation := by
  obtain ⟨BV, hBV₁, hBV₂, -⟩ :=
    exists_basis_orientation_eq_map_prodEquivOfIsCompl_prod hc bH bN x ha hn
  let u : Fin (a + b) → LinearMap.ker π :=
    Fin.append (fun i ↦ ⟨bH i - x i, hx i⟩) (fun j ↦ ⟨bN (Fin.castAdd c j), hb j⟩)
  -- In `V`, the family `u` is the restriction of `BV` to its first `a + b` indices.
  have hu : (LinearMap.ker π).subtype ∘ u = BV ∘ Fin.castLE (by omega) := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hi : ∀ h, Fin.castLE h (Fin.castAdd b i) = Fin.castAdd (b + c) i :=
        fun _ ↦ Fin.ext (by simp)
      simp [u, hBV₁, hi]
    · have hj : ∀ h, Fin.castLE h (Fin.natAdd a j) = Fin.natAdd a (Fin.castAdd c j) :=
        fun _ ↦ Fin.ext (by simp)
      simp [u, hBV₂, hj]
  have hli : LinearIndependent K u := LinearIndependent.of_comp _
    (hu ▸ BV.linearIndependent.comp _ (Fin.castLE_injective _))
  let B := basisOfLinearIndependentOfCardEqFinrank' u hli (by simp [hk])
  have hB₁ : ∀ i, (B (Fin.castAdd b i) : V) = bH i - x i := fun i ↦ by simp [B, u]
  have hB₂ : ∀ j, (B (Fin.natAdd a j) : V) = bN (Fin.castAdd c j) := fun j ↦ by simp [B, u]
  exact ⟨B, hB₁, hB₂, (shortExactLeft_reindex_map_prodEquivOfIsCompl_prod hc bH bN x ha hn π hπ
    bW hk hw hW B hB₁ hB₂).symm⟩

end IsCompl

end Orientation
