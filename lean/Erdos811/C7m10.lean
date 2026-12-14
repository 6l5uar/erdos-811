import Erdos811.Elementary
import Erdos811.C7m10Bridge

namespace Erdos811

/-!
# Cycle $C_7$ with $m = 10$ Colors (`hasRainbow_C7_m10`)

Every balanced 10-coloring of $K_{10t+1}$ with $t \ge 1266$ ($n_0 = 12661$) contains
a rainbow copy of `graphC7` (pure Lean 4 kernel proof: 0 `sorry`, 0 `native_decide`,
0 custom axioms).

Mirrors `research/v1_5/verifiers/verify_c7_m10_exact.py` and `certs/c7_m10_rigorous_cert.json`:
1. `C7m10Covers`: 32,768 12-bit minimal bipartite vertex cover sizes (`covSize`).
2. `C7m10Analytic`: universal-color 4-path bound (`288 * t^3`, eliminating $\tau \le 1$
   for $t \ge 154$), $|H| \le 20$ elimination for $t \ge 1266$, and explicit vertex-cover
   edge bound $\sum_{c \in R} \mathrm{vc} \ge 18$ for all $t \ge 11$.
3. `C7m10Stage2B`: 8-tuple antichain domination, $S_4 \times S_6$ orbit pruning, and
   canonical reduction to 812 $F_0$ classes.
4. `C7m10DPLL`: compact bitmask + BDD DPLL refutation of all 812 classes for $|F| = 21$.
-/

/-- **Step 1B ($C_7$ at $m = 10$)**: Every balanced 10-coloring of $K_{10t+1}$ with
$t \ge 1266$ ($n_0 = 12661$) contains a rainbow `graphC7`. -/
theorem hasRainbow_C7_m10 {n t : ℕ} (c : BalancedColoring n 10 t)
    (hn : n = 10 * t + 1) (ht : 1266 ≤ t) :
    HasRainbow c graphC7 :=
  C7m10.hasRainbow_C7_m10 c hn ht

private lemma hasRainbowOn_of_core_embedding {n m t k r : ℕ}
    (c : BalancedColoring n m t) (hn : 0 < n)
    (H : SimpleGraph (Fin k)) (C : SimpleGraph (Fin r))
    (S : Finset (Fin k)) (e : Fin r ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin r, H.Adj (e u) (e v) → C.Adj u v)
    (hC : HasRainbow c C) :
    HasRainbowOn c H S := by
  classical
  rcases hC with ⟨g, hrain⟩
  let f : Fin k → Fin n := fun x =>
    if h : x ∈ S then
      g (Classical.choose (Finset.mem_image.mp (himg.symm ▸ h)))
    else ⟨0, hn⟩
  have hf_e : ∀ u : Fin r, f (e u) = g u := by
    intro u
    have huS : e u ∈ S := himg ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
    simp only [f, huS, ↓reduceDIte]
    have hspec := Classical.choose_spec (Finset.mem_image.mp (himg.symm ▸ huS))
    rw [e.injective hspec.2]
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp (himg.symm ▸ (Finset.mem_coe.mp hx)) with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp (himg.symm ▸ (Finset.mem_coe.mp hy)) with ⟨v, _, rfl⟩
    rw [hf_e u, hf_e v] at hxy
    rw [g.injective hxy]
  · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 hcol
    rcases Finset.mem_image.mp (himg.symm ▸ hu₁) with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp (himg.symm ▸ hv₁) with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp (himg.symm ▸ hu₂) with ⟨a₂, _, rfl⟩
    rcases Finset.mem_image.mp (himg.symm ▸ hv₂) with ⟨b₂, _, rfl⟩
    rw [hf_e a₁, hf_e b₁, hf_e a₂, hf_e b₂] at hcol
    have hsym := hrain (hadj a₁ b₁ h1) (hadj a₂ b₂ h2) hcol
    rw [Sym2.eq_iff] at hsym ⊢
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- **2-Core Lifting for $C_7$ at $m = 10$**: Any finite graph $H$ with $10$ edges
peeling down to `graphC7` satisfies `HasBalancedRainbowProperty H`. -/
theorem hasBalancedRainbowProperty_of_core_C7_m10 {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (e : Fin 7 ↪ Fin k)
    (himg : Finset.univ.image e = S)
    (hadj : ∀ u v : Fin 7, H.Adj (e u) (e v) → graphC7.Adj u v)
    (hpeel : PeelsFrom H S Finset.univ) (hm : H.edgeFinset.card = 10) :
    HasBalancedRainbowProperty H := by
  refine ⟨max 1266 (k - 1), fun t ht c => ?_⟩
  have ht0 : 1266 ≤ t := le_trans (le_max_left _ _) ht
  have htk : k - 1 ≤ t := le_trans (le_max_right _ _) ht
  have hcore : HasRainbow c graphC7 := by
    generalize H.edgeFinset.card = m at hm c
    subst hm
    exact hasRainbow_C7_m10 c rfl ht0
  have hbase : HasRainbowOn c H S :=
    hasRainbowOn_of_core_embedding c (Nat.succ_pos _) H graphC7 S e himg hadj hcore
  exact hasRainbow_of_hasRainbowOn_univ
    (greedy_forest_extension c H rfl le_rfl (by omega) htk hpeel hbase)

end Erdos811
