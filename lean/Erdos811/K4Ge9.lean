import Erdos811.K4m11
import Erdos811.K4m10
import Erdos811.K4m9
import Erdos811.SlackTheorems
import Erdos811.SlackEndToEnd

/-!
# `K_4` for All `m ≥ 9` (`m = 9, 10, 11` Pure-Kernel 5-Value `rain5` Certificates)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **`hasRainbow_K4_m11`**: Every balanced 11-coloring of `K_{11t+1}` (`t ≥ 1`, **zero exceptions**)
  contains a rainbow `K_4` (3 five-value `rain5` cuts).
- **`hasRainbow_K4_m10`**: Every balanced 10-coloring of `K_{10t+1}` (`t ≥ 1`, **zero exceptions**)
  contains a rainbow `K_4` (19 five-value `rain5` cuts).
- **`hasRainbow_K4_m9`**: Every balanced 9-coloring of `K_{9t+1}` (`t ≥ 487`)
  contains a rainbow `K_4` (25 five-value `rain5` cuts).
- **`hasRainbow_K4_ge9`**: Unified theorem for **all** `m ≥ 9` (combining `m = 9, 10, 11` with
  `Erdos811.Slack.hasRainbow_K4_ge12` for `m ≥ 12`).
- **`hasBalancedRainbowProperty_of_core_K4_ge9`**: Any graph containing a `K_4` that peels down
  to it (e.g., `K_4 + pendant`, `K_4 ⊔ K_2`) satisfies the balanced rainbow property for `m ≥ 9`.
- **`fc_hasRainbow_K4_ge9`**: DeepMind `FormalConjectures` `TopEdgeLabeling` bridge.
-/

namespace Erdos811.K4Ge9

open Finset
open scoped BigOperators
open Erdos811

/-! ### Section 3: Unified `m ≥ 9` Theorem, Core Extension, and `FormalConjectures` Bridge -/

/-- **Unified `K_4` Theorem for ALL `m ≥ 9`** (with `t₀ = 1` for `m ≥ 10`, `t₀ = 487` for `m = 9`). -/
theorem hasRainbow_K4_ge9 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 9 ≤ m) (ht : if m = 9 then 487 ≤ t else 1 ≤ t) :
    HasRainbow c graphK4 := by
  by_cases h9 : m = 9
  · subst h9; simp at ht; exact hasRainbow_K4_m9 c hn ht
  · by_cases h10 : m = 10
    · subst h10; simp at ht; exact hasRainbow_K4_m10 c hn ht
    · by_cases h11 : m = 11
      · subst h11; simp at ht; exact hasRainbow_K4_m11 c hn ht
      · have hm12 : 12 ≤ m := by omega
        have ht1 : 1 ≤ t := by simpa [h9] using ht
        exact Erdos811.Slack.hasRainbow_K4_ge12 c hn hm12 ht1

/-- Any graph `H` on `k` vertices whose `K_4` core `S` peels up to `univ` satisfies the balanced
rainbow property for every `m ≥ max 9 e(H)` and sufficiently large `t` (e.g., `K_4 + pendant`, `K_4 ⊔ K_2`). -/
theorem hasBalancedRainbowProperty_of_core_K4_ge9 {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (S : Finset (Fin k))
    (hpeel : PeelsFrom H S Finset.univ)
    (hcore : ∀ {n m t : ℕ} (c : BalancedColoring n m t), HasRainbow c graphK4 → HasRainbowOn c H S) :
    ∀ {n m t : ℕ} (c : BalancedColoring n m t),
      n = m * t + 1 → 9 ≤ m → H.edgeFinset.card ≤ m →
      max (k - 1) (if m = 9 then 487 else 1) ≤ t →
      HasRainbow c H := by
  intro n m t c hn hm he ht
  have hk4 := hasRainbow_K4_ge9 c hn hm (by
    have htr := le_trans (le_max_right (k - 1) (if m = 9 then 487 else 1)) ht
    split_ifs at htr ⊢ <;> exact htr)
  have hbase := hcore c hk4
  have hext := greedy_forest_extension c H hn he (by omega) (le_trans (le_max_left _ _) ht) hpeel hbase
  rcases hext with ⟨f, hinj, hrain⟩
  exact ⟨⟨f, fun a b h => hinj (mem_univ a) (mem_univ b) h⟩,
    fun u1 v1 u2 v2 h1 h2 hc => hrain (mem_univ u1) (mem_univ v1) (mem_univ u2) (mem_univ v2) h1 h2 hc⟩

/-- Direct DeepMind `FormalConjectures` `TopEdgeLabeling` corollary for `K_4` (`m ≥ 9`). -/
theorem fc_hasRainbow_K4_ge9 {n m t : ℕ}
    (hn : n = m * t + 1) (hm : 9 ≤ m) (ht : if m = 9 then 487 ≤ t else 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : graphK4.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C :=
  (EndToEnd.hasRainbow_iff_fc_copy (by omega) hn C hbal graphK4).mp
    (hasRainbow_K4_ge9 (EndToEnd.balancedColoringOfFC (by omega) hn C hbal) hn hm ht)

end Erdos811.K4Ge9
