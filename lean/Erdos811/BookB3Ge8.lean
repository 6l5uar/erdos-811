import Erdos811.BookB3m8

/-!
# Book `B_3 = K_2 + \overline{K_3}` for ALL `m ≥ 8`

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **`hasRainbow_B3_m8`**:  `m = 8, t ≥ 406,319` (`Flag5` + `TB(7v, ν ≤ 2)` RGS-factored cert).
- **`hasRainbow_B3_ge8`**: Unified theorem for **all** `m ≥ 8` (`t₀ = 1` for `m ≥ 9`).
- **`hasBalancedRainbowProperty_of_core_B3_ge8`**: Core extension via `greedy_forest_extension`.
- **`fc_hasRainbow_B3_ge8`**: DeepMind `FormalConjectures` `TopEdgeLabeling` bridge.
-/

namespace Erdos811.BookB3Ge8

open Finset
open scoped BigOperators
open Erdos811

/-- **Unified Book `B_3` Theorem for ALL `m ≥ 8`** (`t₀ = 1` for `m ≥ 9`, `t₀ = 406,319` for `m = 8`). -/
theorem hasRainbow_B3_ge8 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : if m = 8 then 406319 ≤ t else 1 ≤ t) :
    HasRainbow c (EndToEnd.graphBook 3) := by
  by_cases h8 : m = 8
  · subst h8; simp at ht; exact hasRainbow_B3_m8 c hn ht
  · have hm9 : 9 ≤ m := by omega
    have ht1 : 1 ≤ t := by simpa [h8] using ht
    exact EndToEnd.hasRainbow_Book_Br_zero_exc c hn (r := 3) (by decide) (by omega) ht1

/-- Any graph `H` on `k` vertices whose `B_3` core `S` peels up to `univ` satisfies
the balanced rainbow property for every `m ≥ max 8 e(H)` and sufficiently large `t`. -/
theorem hasBalancedRainbowProperty_of_core_B3_ge8 {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (S : Finset (Fin k))
    (hpeel : PeelsFrom H S Finset.univ)
    (hcore : ∀ {n m t : ℕ} (c : BalancedColoring n m t),
      HasRainbow c (EndToEnd.graphBook 3) → HasRainbowOn c H S) :
    ∀ {n m t : ℕ} (c : BalancedColoring n m t),
      n = m * t + 1 → 8 ≤ m → H.edgeFinset.card ≤ m →
      max (k - 1) (if m = 8 then 406319 else 1) ≤ t →
      HasRainbow c H := by
  intro n m t c hn hm he ht
  have hk := hasRainbow_B3_ge8 c hn hm (by
    have htr := le_trans (le_max_right (k - 1) (if m = 8 then 406319 else 1)) ht
    split_ifs at htr ⊢ <;> exact htr)
  have hbase := hcore c hk
  have hext := greedy_forest_extension c H hn he (by omega) (le_trans (le_max_left _ _) ht) hpeel hbase
  rcases hext with ⟨f, hinj, hrain⟩
  exact ⟨⟨f, fun a b h => hinj (mem_univ a) (mem_univ b) h⟩,
    fun u1 v1 u2 v2 h1 h2 hc => hrain (mem_univ u1) (mem_univ v1) (mem_univ u2) (mem_univ v2) h1 h2 hc⟩

/-- Direct DeepMind `FormalConjectures` `TopEdgeLabeling` corollary for Book `B_3` (`m ≥ 8`). -/
theorem fc_hasRainbow_B3_ge8 {n m t : ℕ}
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : if m = 8 then 406319 ≤ t else 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (EndToEnd.graphBook 3).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C :=
  (EndToEnd.hasRainbow_iff_fc_copy (by omega) hn C hbal (EndToEnd.graphBook 3)).mp
    (hasRainbow_B3_ge8 (EndToEnd.balancedColoringOfFC (by omega) hn C hbal) hn hm ht)

end Erdos811.BookB3Ge8
