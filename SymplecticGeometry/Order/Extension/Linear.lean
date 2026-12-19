/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Image
public import TauCeti.Order.Extension.Linear
import SymplecticGeometry.Data.Finset.Image

/-!
# The embedding of a partial order in its linear extension

Mathlib's `toLinearExtension` is a monotone map from a partial order `α` to its linear extension
`LinearExtension α`. Since it is injective, it is strictly monotone
(`strictMono_toLinearExtension`). The identity map back, Tau Ceti's `TauCeti.ofLinearExtension`,
is injective as well (`TauCeti.ofLinearExtension_injective`), and it carries a finite set read in
the linear extension back to itself (`TauCeti.image_ofLinearExtension_map_linearExtensionEquiv`).
-/

public section

variable {α : Type*} [PartialOrder α]

/-- The embedding of a partial order in its linear extension is strictly monotone. -/
theorem strictMono_toLinearExtension : StrictMono (toLinearExtension (α := α)) :=
  toLinearExtension.monotone.strictMono_of_injective fun _ _ h ↦ h

/-- The identity map from the linear extension of a partial order back to the order is
injective. -/
theorem TauCeti.ofLinearExtension_injective :
    Function.Injective (TauCeti.ofLinearExtension (S := α)) :=
  Function.LeftInverse.injective TauCeti.toLinearExtension_ofLinearExtension

/-- Carrying a finite set of a partial order to its linear extension along
`TauCeti.linearExtensionEquiv` and back by `TauCeti.ofLinearExtension` gives the set back. Since
`Equiv.finsetCongr_apply` is a `simp` lemma, `simp` uses this one to show
`(Equiv.finsetCongr linearExtensionEquiv s).image ofLinearExtension = s`. -/
@[simp]
theorem TauCeti.image_ofLinearExtension_map_linearExtensionEquiv [DecidableEq α]
    (s : Finset α) :
    (s.map TauCeti.linearExtensionEquiv.toEmbedding).image TauCeti.ofLinearExtension = s := by
  rw [← TauCeti.coe_linearExtensionEquiv_symm, Equiv.symm_image_map_of_finset]

/-- Carrying a finite set of the linear extension of a partial order to the lexicographic copy
`Lex α` along `toLex ∘ TauCeti.ofLinearExtension` and reading it through `ofLex` is the same as
mapping it to `α` by `TauCeti.ofLinearExtension`. -/
theorem TauCeti.image_ofLex_finsetCongr_linearExtensionEquiv_symm_trans_toLex [DecidableEq α]
    (s : Finset (LinearExtension α)) :
    (Equiv.finsetCongr (TauCeti.linearExtensionEquiv.symm.trans toLex) s).image ofLex =
      s.image TauCeti.ofLinearExtension := by
  rw [Equiv.finsetCongr_apply, Equiv.trans_toEmbedding, ← Finset.map_map,
    Finset.image_ofLex_map_toLex, Finset.map_eq_image, Equiv.coe_toEmbedding,
    TauCeti.coe_linearExtensionEquiv_symm]

end
