import Erdos811.NibbleMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Cover-Locally-Sparse Independent Transversal Nibble (`LocallySparseNibble.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Combines `NibbleMoments` (McDiarmid on `N'_w`, 1-line Markov on `Z_w` and `T2_3(w)`)
with `HaxellTransversal.haxell_independent_transversal` to prove:
1. `greedy_embed_bad_parts`: greedy embedding of `BadParts` inside surviving sets `P'_w`.
2. `nibble_one_round_exists`: single wasteful nibble round reducing `D / N` by at least
   `0.42 * c_step`.
3. `locally_sparse_it_nibble`: static-gate `T`-round nibble + Haxell endgame yielding an
   independent transversal across all active parts.
-/

namespace Erdos811.LocallySparseNibble

open Finset SimpleGraph Erdos811.FiniteConcentration Erdos811.HaxellTransversal
open scoped BigOperators Classical

/-! ### 1. Greedy Embedding of Small Bad Parts -/

/-- If `Bad` is a set of parts, each `P' w` has size `≥ L_min`, every vertex in `P' w₁`
has degree `≤ Δ` into every `P' w₂`, and `Bad.card * Δ < L_min`, then `Bad` admits an
independent transversal inside `P'`. -/
lemma greedy_embed_bad_parts {V : Type*} [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    {b Δ L_min : ℕ} (Bad : Finset (Fin b)) (P' : Fin b → Finset V)
    (hcard : ∀ w ∈ Bad, L_min ≤ (P' w).card)
    (hdeg : ∀ w₁ ∈ Bad, ∀ u ∈ P' w₁, ∀ w₂ ∈ Bad, degIn G (P' w₂) u ≤ Δ)
    (hsize : Bad.card * Δ < L_min) :
    ∃ f : Fin b → V,
      (∀ w ∈ Bad, f w ∈ P' w) ∧
      (∀ w₁ ∈ Bad, ∀ w₂ ∈ Bad, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) := by
  have hbuild : ∀ T : Finset (Fin b), T ⊆ Bad →
      ∃ f : Fin b → V,
        (∀ w ∈ T, f w ∈ P' w) ∧
        (∀ w₁ ∈ T, ∀ w₂ ∈ T, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
    | @insert r T hr ih =>
      intro hsub
      have hT : T ⊆ Bad := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hrB : r ∈ Bad := hsub (Finset.mem_insert_self r T)
      rcases ih hT with ⟨f, hf_mem, hf_ind⟩
      let blocked : Finset V := T.biUnion fun w => (P' r).filter (G.Adj (f w))
      have hbi : ∀ U : Finset (Fin b),
          (U.biUnion fun w => (P' r).filter (G.Adj (f w))).card ≤
          ∑ w ∈ U, ((P' r).filter (G.Adj (f w))).card := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp
        | @insert a U ha ihU =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ihU _)
      have hblk_le : blocked.card ≤ T.card * Δ :=
        calc blocked.card ≤ ∑ w ∈ T, degIn G (P' r) (f w) := hbi T
          _ ≤ ∑ _w ∈ T, Δ := Finset.sum_le_sum fun w hw => hdeg w (hT hw) (f w) (hf_mem w hw) r hrB
          _ = T.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      have hT_lt : T.card < Bad.card :=
        lt_of_lt_of_le (by have := Finset.card_insert_of_notMem hr; omega)
          (Finset.card_le_card hsub)
      have hblk_lt : blocked.card < (P' r).card := by
        have := Nat.mul_le_mul_right Δ hT_lt.le
        have := hcard r hrB
        omega
      have hrem : (P' r \ blocked).Nonempty := Finset.card_pos.mp (by
        have hsd := Finset.card_sdiff_add_card_inter (P' r) blocked
        have hint : (P' r ∩ blocked).card ≤ blocked.card := Finset.card_le_card Finset.inter_subset_right
        omega)
      rcases hrem with ⟨cand, hcand⟩
      rcases Finset.mem_sdiff.mp hcand with ⟨hc_mem, hc_nb⟩
      refine ⟨Function.update f r cand, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwT
        · simpa using hc_mem
        · rw [Function.update_of_ne (show w ≠ r from fun h => hr (h ▸ hwT))]; exact hf_mem w hwT
      · intro w₁ hw₁ w₂ hw₂ hne
        rcases Finset.mem_insert.mp hw₁ with rfl | hw1T <;>
        rcases Finset.mem_insert.mp hw₂ with rfl | hw2T
        · exact absurd rfl hne
        · rw [Function.update_self, Function.update_of_ne hne.symm]
          intro hadj
          exact hc_nb (Finset.mem_biUnion.mpr ⟨w₂, hw2T, Finset.mem_filter.mpr ⟨hc_mem, hadj.symm⟩⟩)
        · rw [Function.update_of_ne hne, Function.update_self]
          intro hadj
          exact hc_nb (Finset.mem_biUnion.mpr ⟨w₁, hw1T, Finset.mem_filter.mpr ⟨hc_mem, hadj⟩⟩)
        · rw [Function.update_of_ne (show w₁ ≠ r from fun h => hr (h ▸ hw1T)),
              Function.update_of_ne (show w₂ ≠ r from fun h => hr (h ▸ hw2T))]
          exact hf_ind w₁ hw1T w₂ hw2T hne
  exact hbuild Bad (Finset.Subset.refl _)

/-! ### 2. Single Wasteful Nibble Round -/

/-- Exact one-round transition lemma: reduces `D / N` by at least `0.42 * c_step` while
permanently embedding `Accepted ∪ BadParts` as an independent set non-adjacent to all
surviving vertices. -/
theorem nibble_one_round_exists {V : Type*} [DecidableEq V] [Nonempty V] (G : SimpleGraph V) {b : ℕ}
    {S : Finset (Fin b)} {P : Fin b → Finset V} {N D Δ Q_max : ℕ}
    (rd : RoundData G S P N D Δ Q_max)
    {c_step K : ℝ}
    (hc_pos : 0 < c_step) (hc_ub : c_step ≤ 1 / 200)
    (hK_pos : 1 ≤ K)
    (hΔ_q : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    (hΔD : 4 * Δ ≤ D)
    (hε_ub : rd.epsOf c_step ≤ 1 / 100)
    (hεΔ1 : rd.epsOf c_step * (Δ : ℝ) / N ≤ 1 / 4)
    (h24Δ : 24 * (Δ : ℝ) ≤ rd.epsOf c_step * c_step * (D : ℝ))
    (hN_mc : (S.card : ℝ) *
      Real.exp (-2 * ((1 / 20 : ℝ) * rd.epsOf c_step * RoundData.qTarget c_step * N) ^ 2 /
        ((S.card : ℝ) * (Δ : ℝ) ^ 2 + N)) < 1 / 3)
    (hZ_mk : K * ((N : ℝ) * ((D : ℝ) + rd.epsOf c_step * (Δ : ℝ) * (D : ℝ) +
        (4 * rd.epsOf c_step / N) * (2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ)))) /
      (((1 / 20 : ℝ) * rd.epsOf c_step * RoundData.qTarget c_step * N) *
        ((1 / 10 : ℝ) * rd.epsOf c_step * (1 - rd.epsOf c_step) * RoundData.qTarget c_step * D) ^ 2) ≤ 1 / 3)
    (hT2_mk : 1536 * K * c_step ^ 3 ≤ (8 / 100 : ℝ) * rd.epsOf c_step * RoundData.qTarget c_step)
    (hbad_g : (2 / K) * (S.card : ℝ) * (Δ : ℝ) ≤ (1 / 100 : ℝ) * rd.epsOf c_step * RoundData.qTarget c_step * N)
    (hfloor : 1 ≤ (1 / 100 : ℝ) * rd.epsOf c_step * RoundData.qTarget c_step * N)
    (hD_pos_next : 1 ≤ Nat.floor ((1 - (64 / 100 : ℝ) * rd.epsOf c_step) * RoundData.qTarget c_step * D)) :
    let N_next := Nat.floor ((1 - (20 / 100 : ℝ) * rd.epsOf c_step) * RoundData.qTarget c_step * N)
    let D_next := Nat.floor ((1 - (64 / 100 : ℝ) * rd.epsOf c_step) * RoundData.qTarget c_step * D)
    ∃ (S_next : Finset (Fin b)) (P_next : Fin b → Finset V) (f_done : Fin b → V),
      S_next ⊆ S ∧
      (∀ w ∈ S \ S_next, f_done w ∈ P w) ∧
      (∀ w₁ ∈ S \ S_next, ∀ w₂ ∈ S \ S_next, w₁ ≠ w₂ → ¬ G.Adj (f_done w₁) (f_done w₂)) ∧
      (∀ w ∈ S_next, P_next w ⊆ P w) ∧
      (∀ w₁ ∈ S \ S_next, ∀ w₂ ∈ S_next, ∀ u ∈ P_next w₂, ¬ G.Adj (f_done w₁) u) ∧
      Nonempty (RoundData G S_next P_next N_next D_next Δ Q_max) := by
  intro N_next D_next
  set ε : ℝ := rd.epsOf c_step
  set q : ℝ := RoundData.qTarget c_step
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast rd.hN
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast rd.hD
  have hε_pos : 0 < ε := by dsimp [ε, RoundData.epsOf]; positivity
  have hε0 : 0 ≤ ε := hε_pos.le
  have hε1 : ε ≤ 1 := by linarith
  have hq_pos : 0 < q := RoundData.qTarget_pos c_step
  have hq_lb : (99 / 100 : ℝ) ≤ q := by
    have h1 : (-1 / 100 : ℝ) ≤ -c_step * (1 + 1 / 1000000) := by linarith
    have h2 : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have hN_next_pos : 1 ≤ N_next := by
    have h1 : (1 : ℝ) ≤ (1 - (20 / 100 : ℝ) * ε) * q * (N : ℝ) := by
      have h3 : (1 / 100 : ℝ) * ε * q * (N : ℝ) ≤ (1 - (20 / 100 : ℝ) * ε) * q * (N : ℝ) := by
        nlinarith [mul_pos hq_pos hN_pos]
      linarith
    exact Nat.le_floor (by simpa only [Nat.cast_one] using h1)
  by_cases hS_empty : S = ∅
  · subst hS_empty
    exact ⟨∅, P, fun _ => Classical.arbitrary V, Finset.Subset.refl _, by simp, by simp, by simp, by simp,
      ⟨⟨hN_next_pos, hD_pos_next, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩⟩
  have hS_pos : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS_empty)
  set PR := rd.PRound hc_pos.le hΔ_q hε0 hε1
  set δN : ℝ := (1 / 20 : ℝ) * ε * q * N
  set θ1 : ℝ := (1 / 10 : ℝ) * ε * (1 - ε) * q * D
  set θ2 : ℝ := (1 / 4 : ℝ) * ε * D
  set thrZ : ℝ := δN * θ1 ^ 2
  set thrT2 : ℝ := ((8 / 100 : ℝ) * ε * q * N) * θ2 ^ 3
  -- Bad event 1: some part fails `N'_w > q * N - δN`
  let ev1 : rd.XSpace × rd.WSpace → Prop :=
    fun p => ∃ w ∈ S.attach, rd.Nprime p w ≤ q * N - δN
  have hP1 : cprob PR ev1 < 1 / 3 := by
    calc cprob PR ev1 ≤ ∑ w ∈ S.attach, cprob PR (fun p => rd.Nprime p w ≤ q * N - δN) :=
            cprob_exists_le PR S.attach _
      _ ≤ ∑ _w ∈ S.attach, Real.exp (-2 * δN ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + N)) :=
            Finset.sum_le_sum fun w _ => rd.cprob_Nprime_lower_tail hc_pos.le hΔ_q hε0 hε1 w (by positivity)
      _ = (S.card : ℝ) * Real.exp (-2 * δN ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + N)) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ < 1 / 3 := hN_mc
  -- Bad event 2: more than `(2 / K) * |S|` parts fail `Z_w ≤ thrZ ∧ T2_3(w) ≤ thrT2`
  let isBadPart (p : rd.XSpace × rd.WSpace) (w : {w : Fin b // w ∈ S}) : Prop :=
    thrZ < rd.Zw p c_step w ∨ thrT2 < rd.T2_3 p.1 w
  let badCnt (p : rd.XSpace × rd.WSpace) : ℝ :=
    ∑ w ∈ S.attach, ind (isBadPart p w)
  have hE_bad : expVal PR badCnt ≤ (2 / (3 * K)) * (S.card : ℝ) := by
    rw [expVal_ind_sum]
    have hpt : ∀ w ∈ S.attach, cprob PR (fun p => isBadPart p w) ≤ 2 / (3 * K) := by
      intro w _
      have hu := cprob_union_le PR (fun p => thrZ < rd.Zw p c_step w) (fun p => thrT2 < rd.T2_3 p.1 w)
      have h1m : 0 < 1 - ε := by linarith
      have hthrZ_pos : 0 < thrZ := by positivity
      have hthrT2_pos : 0 < thrT2 := by positivity
      have hZ_pr : cprob PR (fun p => thrZ < rd.Zw p c_step w) ≤ 1 / (3 * K) := by
        have hm := cprob_le_expVal_div PR (fun p => rd.Zw p c_step w)
          (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _) hthrZ_pos
        have hev := rd.expVal_Zw_le hc_pos.le (by linarith) hΔ_q hΔD hε0 hε1 hεΔ1 w
        calc _ ≤ expVal PR (fun p => rd.Zw p c_step w) / thrZ := hm
          _ ≤ ((N : ℝ) * ((D : ℝ) + ε * (Δ : ℝ) * (D : ℝ) +
                (4 * ε / N) * (2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ)))) / thrZ :=
              div_le_div_of_nonneg_right hev hthrZ_pos.le
          _ ≤ 1 / (3 * K) := by
              rw [div_le_div_iff₀ hthrZ_pos (by positivity : (0 : ℝ) < 3 * K)]
              have := (div_le_iff₀ hthrZ_pos).mp hZ_mk
              linarith
      have hT2_pr : cprob PR (fun p => thrT2 < rd.T2_3 p.1 w) ≤ 1 / (3 * K) := by
        have hfst := cprob_prodProb2_fst (rd.PX hε0 hε1) (rd.PW hc_pos.le hΔ_q) (fun x => thrT2 < rd.T2_3 x w)
        rw [show PR = prodProb2 (rd.PX hε0 hε1) (rd.PW hc_pos.le hΔ_q) from rfl, hfst]
        have hm := cprob_le_expVal_div (rd.PX hε0 hε1) (fun x => rd.T2_3 x w)
          (fun x => Finset.sum_nonneg fun _ _ => pow_nonneg
            (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => ind_nonneg _)) 3)
          hthrT2_pos
        have hev := rd.expVal_T2_3_le hc_pos.le (by linarith) hε0 hε1 h24Δ w
        calc _ ≤ expVal (rd.PX hε0 hε1) (fun x => rd.T2_3 x w) / thrT2 := hm
          _ ≤ (8 * (N : ℝ) * (ε * c_step * D) ^ 3) / thrT2 :=
              div_le_div_of_nonneg_right hev hthrT2_pos.le
          _ ≤ 1 / (3 * K) := by
              rw [div_le_div_iff₀ hthrT2_pos (by positivity : (0 : ℝ) < 3 * K)]
              have hmul_eq : (8 * (N : ℝ) * (ε * c_step * D) ^ 3) * (3 * K) =
                  (1536 * K * c_step ^ 3) * (N : ℝ) * θ2 ^ 3 := by dsimp [θ2]; ring
              rw [hmul_eq, one_mul]
              have hpos_r : 0 ≤ (N : ℝ) * θ2 ^ 3 := by positivity
              dsimp [thrT2]
              have := mul_le_mul_of_nonneg_right hT2_mk hpos_r
              linarith only [this]
      linarith only [hu, hZ_pr, hT2_pr, show (1 : ℝ) / (3 * K) + 1 / (3 * K) = 2 / (3 * K) by ring]
    calc ∑ w ∈ S.attach, cprob PR (fun p => isBadPart p w)
        ≤ ∑ _w ∈ S.attach, (2 / (3 * K)) := Finset.sum_le_sum hpt
      _ = (2 / (3 * K)) * (S.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_comm]
  let ev2 : rd.XSpace × rd.WSpace → Prop := fun p => (2 / K) * (S.card : ℝ) < badCnt p
  have hP2 : cprob PR ev2 ≤ 1 / 3 := by
    have hm := cprob_le_expVal_div PR badCnt
      (fun p => Finset.sum_nonneg fun _ _ => ind_nonneg _)
      (show 0 < (2 / K) * (S.card : ℝ) by positivity)
    have hdiv : ((2 / (3 * K)) * (S.card : ℝ)) / ((2 / K) * (S.card : ℝ)) = 1 / 3 := by
      field_simp [hS_pos.ne', (show 0 < K by linarith).ne']
    exact (hm.trans (div_le_div_of_nonneg_right hE_bad (by positivity))).trans hdiv.le
  have hlt1 : cprob PR (fun p => ev1 p ∨ ev2 p) < 1 := by
    linarith [cprob_union_le PR ev1 ev2]
  rcases exists_of_cprob_lt_one PR _ hlt1 with ⟨p, hp_good⟩
  push Not at hp_good
  rcases hp_good with ⟨hN_ok, hbad_ok⟩
  -- Define surviving sets `P' w`, `Acc`, `Bad`, `S_next`.
  let P' : Fin b → Finset V := fun w =>
    (P w).filter fun u => ∃ huV : u ∈ rd.VS,
      rd.survX p.1 ⟨u, huV⟩ ∧ p.2 (rd.vtxEquiv.symm ⟨u, huV⟩) = true
  let Acc : Finset (Fin b) := S.filter (fun w => rd.acceptedPart p.1 w)
  let Rem : Finset (Fin b) := S \ Acc
  let Bad : Finset (Fin b) := Rem.filter (fun w => ∃ hw : w ∈ S, isBadPart p ⟨w, hw⟩)
  let S_next : Finset (Fin b) := Rem \ Bad
  -- Cardinality bounds on `P' w` and `Bad`.
  have hP'_card : ∀ w ∈ S, q * N - δN < ((P' w).card : ℝ) := by
    intro w hw
    have heq : ((P' w).card : ℝ) = rd.Nprime p ⟨w, hw⟩ := by
      unfold P' RoundData.Nprime RoundData.indR ind
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_bij (fun u hu => (⟨u, Finset.mem_biUnion.mpr ⟨w, hw, hu⟩⟩ : {x // x ∈ rd.VS})) ?_ ?_ ?_ ?_
      · intro u hu
        exact mem_filter.mpr ⟨mem_attach _ _,
          rd.partOf_eq_of_mem (v := ⟨u, Finset.mem_biUnion.mpr ⟨w, hw, hu⟩⟩) hw hu⟩
      · intro _ _ _ _ h
        exact congrArg Subtype.val h
      · intro v hv
        have hvw : (rd.partOf v).1 = w := (mem_filter.mp hv).2
        exact ⟨v.1, hvw ▸ rd.mem_partOf v, Subtype.ext rfl⟩
      · intro u hu
        have huV : u ∈ rd.VS := Finset.mem_biUnion.mpr ⟨w, hw, hu⟩
        by_cases h : rd.survX p.1 ⟨u, huV⟩ ∧ p.2 (rd.vtxEquiv.symm ⟨u, huV⟩) = true <;> simp [huV, h]
    rw [heq]
    exact lt_of_not_ge fun hle => hN_ok ⟨⟨w, hw⟩, mem_attach _ _, hle⟩
  have hBad_card : (Bad.card : ℝ) ≤ (2 / K) * (S.card : ℝ) := by
    have hle : (Bad.card : ℝ) ≤ badCnt p := by
      have hle_n : Bad.card ≤ (S.attach.filter (fun w => isBadPart p w)).card := by
        have himg : Bad ⊆ (S.attach.filter (fun w => isBadPart p w)).image Subtype.val := by
          intro w hw
          have hwS : w ∈ S := (mem_sdiff.mp (mem_filter.mp hw).1).1
          exact Finset.mem_image.mpr ⟨(⟨w, hwS⟩ : {x : Fin b // x ∈ S}),
            mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hw).2.choose_spec⟩, rfl⟩
        exact (Finset.card_le_card himg).trans Finset.card_image_le
      calc (Bad.card : ℝ) ≤ ((S.attach.filter (fun w => isBadPart p w)).card : ℝ) := by exact_mod_cast hle_n
        _ = ∑ w ∈ S.attach, (if isBadPart p w then (1 : ℝ) else 0) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun w _ => by by_cases h : isBadPart p w <;> simp [h]
        _ = badCnt p := by
            dsimp [badCnt]; unfold ind
            refine Finset.sum_congr rfl fun w _ => by by_cases h : isBadPart p w <;> simp [h]
    exact hle.trans (le_of_not_gt hbad_ok)
  -- Step A: Greedily embed `Bad` inside `P'`.
  let L_min : ℕ := Nat.floor (q * N - δN)
  have hBad_sz : Bad.card * Δ < L_min := by
    have h1 : (Bad.card : ℝ) * (Δ : ℝ) ≤ (1 / 100 : ℝ) * ε * q * N := by
      have := mul_le_mul_of_nonneg_right hBad_card (Nat.cast_nonneg (α := ℝ) Δ)
      exact this.trans hbad_g
    have h2 : (1 / 100 : ℝ) * ε * q * N + 1 ≤ q * N - δN := by
      dsimp [δN]
      have h7 : (7 / 100 : ℝ) * ε * q * N ≤ q * N := by
        have := mul_le_mul_of_nonneg_right (show (7 / 100 : ℝ) * ε ≤ 1 by linarith only [hε_ub])
          (mul_nonneg hq_pos.le hN_pos.le)
        linarith only [this]
      linarith only [hfloor, h7]
    have h3 : (Bad.card : ℝ) * (Δ : ℝ) + 1 ≤ (L_min : ℝ) + 1 := by
      have hf := Nat.sub_one_lt_floor (q * N - δN)
      linarith
    have h4 : (Bad.card : ℝ) * (Δ : ℝ) < (L_min : ℝ) := by
      have hf := Nat.sub_one_lt_floor (q * N - δN)
      linarith
    exact_mod_cast h4
  have hP'_Lmin : ∀ w ∈ Bad, L_min ≤ (P' w).card := by
    intro w hw
    have hwS : w ∈ S := (mem_sdiff.mp (mem_filter.mp hw).1).1
    have hlt := hP'_card w hwS
    have : (L_min : ℝ) ≤ q * N - δN := Nat.floor_le (by dsimp [δN]; nlinarith [mul_pos hq_pos hN_pos])
    exact_mod_cast this.trans hlt.le
  have hP'_deg : ∀ w₁ ∈ Bad, ∀ u ∈ P' w₁, ∀ w₂ ∈ Bad, degIn G (P' w₂) u ≤ Δ := by
    intro w₁ hw₁ u hu w₂ hw₂
    have h1 : w₁ ∈ S := (mem_sdiff.mp (mem_filter.mp hw₁).1).1
    have h2 : w₂ ∈ S := (mem_sdiff.mp (mem_filter.mp hw₂).1).1
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      (rd.hdeg_part w₁ h1 u (mem_filter.mp hu).1 w₂ h2)
  rcases greedy_embed_bad_parts G Bad P' hP'_Lmin hP'_deg hBad_sz with ⟨f_bad, hf_bad_mem, hf_bad_ind⟩
  -- Step B: Define combined assignment `f_done` on `S \ S_next = Acc ∪ Bad`.
  let f_done : Fin b → V := fun w =>
    if w ∈ Acc then (rd.chosenAcc p.1 w).getD (Classical.arbitrary V) else f_bad w
  have hf_acc : ∀ w ∈ Acc, ∃ u : V, rd.chosenAcc p.1 w = some u ∧ f_done w = u ∧
      u ∈ P w ∧ ∀ i : Fin rd.s, (rd.partEquiv i).1 ≠ w → ∀ u', p.1 i = some u' → ¬ G.Adj u u'.1 := by
    intro w hw
    rcases (mem_filter.mp hw).2 with ⟨hwS, u, hch, hind⟩
    have hmem : u ∈ P w := by
      unfold RoundData.chosenAcc at hch
      rw [dif_pos hwS] at hch
      cases hxi : p.1 (rd.partEquiv.symm ⟨w, hwS⟩) with
      | none => simp [hxi] at hch
      | some v =>
        simp only [hxi, Option.map_some, Option.some.injEq] at hch
        subst hch
        have hvv := v.2
        simpa using hvv
    exact ⟨u, hch, by simp [f_done, hw, hch], hmem, hind⟩
  -- Step C: Prune `P' w` for `w ∈ S_next` to `P_good w` and verify size ≥ `N_next` and deg ≤ `D_next`.
  let P_good : Fin b → Finset V := fun w =>
    if hw : w ∈ S then
      (P' w).filter fun u =>
        |rd.term1 p ⟨w, hw⟩ u - (1 - ε) * q * (degIn G rd.VS u : ℝ)| ≤ θ1 ∧
        rd.term2Tilde p.1 ⟨w, hw⟩ u ≤ θ2 ∧
        ∀ w' ∈ Bad, ¬ G.Adj u (f_bad w')
    else ∅
  have hP_good_card : ∀ w ∈ S_next, N_next ≤ (P_good w).card := by
    intro w hw
    have hwRem : w ∈ Rem := (mem_sdiff.mp hw).1
    have hwNB : w ∉ Bad := (mem_sdiff.mp hw).2
    have hwS : w ∈ S := (mem_sdiff.mp hwRem).1
    have hnotBad : ¬ isBadPart p ⟨w, hwS⟩ := fun hb => hwNB (mem_filter.mpr ⟨hwRem, hwS, hb⟩)
    rcases not_or.mp hnotBad with ⟨hZw_not, hT2_not⟩
    have hZw_le : rd.Zw p c_step ⟨w, hwS⟩ ≤ thrZ := le_of_not_gt hZw_not
    have hT2_le : rd.T2_3 p.1 ⟨w, hwS⟩ ≤ thrT2 := le_of_not_gt hT2_not
    let B1 := (P w).filter fun u => θ1 < |rd.term1 p ⟨w, hwS⟩ u - (1 - ε) * q * (degIn G rd.VS u : ℝ)|
    let B2 := (P w).filter fun u => θ2 < rd.term2Tilde p.1 ⟨w, hwS⟩ u
    let B3 := (P w).filter fun u => ∃ w' ∈ Bad, G.Adj u (f_bad w')
    have hB1 : (B1.card : ℝ) ≤ δN := by
      have h1m : 0 < 1 - ε := by linarith
      have hθ1_pos : 0 < θ1 := by positivity
      have hsum : (B1.card : ℝ) * θ1 ^ 2 ≤ rd.Zw p c_step ⟨w, hwS⟩ := by
        unfold RoundData.Zw
        calc (B1.card : ℝ) * θ1 ^ 2
            = ∑ _u ∈ B1, θ1 ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ B1, (rd.term1 p ⟨w, hwS⟩ u - (1 - ε) * q * (degIn G rd.VS u : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun u hu => by
                have hlt := (mem_filter.mp hu).2
                have hsq : θ1 ^ 2 ≤ |rd.term1 p ⟨w, hwS⟩ u - (1 - ε) * q * (degIn G rd.VS u : ℝ)| ^ 2 :=
                  pow_le_pow_left₀ hθ1_pos.le hlt.le 2
                rwa [sq_abs] at hsq
          _ ≤ ∑ u ∈ P w, (rd.term1 p ⟨w, hwS⟩ u - (1 - ε) * q * (degIn G rd.VS u : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have : (B1.card : ℝ) * θ1 ^ 2 ≤ δN * θ1 ^ 2 := hsum.trans hZw_le
      exact le_of_mul_le_mul_right this (sq_pos_of_pos hθ1_pos)
    have hB2 : (B2.card : ℝ) ≤ (8 / 100 : ℝ) * ε * q * N := by
      have hθ2_pos : 0 < θ2 := by positivity
      have hsum : (B2.card : ℝ) * θ2 ^ 3 ≤ rd.T2_3 p.1 ⟨w, hwS⟩ := by
        unfold RoundData.T2_3
        calc (B2.card : ℝ) * θ2 ^ 3
            = ∑ _u ∈ B2, θ2 ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ B2, (rd.term2Tilde p.1 ⟨w, hwS⟩ u) ^ 3 :=
              Finset.sum_le_sum fun u hu => pow_le_pow_left₀ hθ2_pos.le (le_of_lt (mem_filter.mp hu).2) 3
          _ ≤ ∑ u ∈ P w, (rd.term2Tilde p.1 ⟨w, hwS⟩ u) ^ 3 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ =>
                pow_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => ind_nonneg _)) 3
      have : (B2.card : ℝ) * θ2 ^ 3 ≤ ((8 / 100 : ℝ) * ε * q * N) * θ2 ^ 3 := hsum.trans hT2_le
      exact le_of_mul_le_mul_right this (pow_pos hθ2_pos 3)
    have hB3 : (B3.card : ℝ) ≤ (1 / 100 : ℝ) * ε * q * N := by
      have hc : B3.card ≤ Bad.card * Δ := by
        have hsub : B3 ⊆ Bad.biUnion fun w' => (P w).filter (G.Adj (f_bad w')) := by
          intro u hu
          rcases mem_filter.mp hu with ⟨huP, w', hw', hadj⟩
          exact Finset.mem_biUnion.mpr ⟨w', hw', mem_filter.mpr ⟨huP, hadj.symm⟩⟩
        have hbi : ∀ U : Finset (Fin b),
            (U.biUnion fun w' => (P w).filter (G.Adj (f_bad w'))).card ≤
            ∑ w' ∈ U, ((P w).filter (G.Adj (f_bad w'))).card := by
          intro U; induction U using Finset.induction_on with
          | empty => simp
          | @insert a U ha ihU =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ihU _)
        calc B3.card ≤ ∑ w' ∈ Bad, degIn G (P w) (f_bad w') := (Finset.card_le_card hsub).trans (hbi Bad)
          _ ≤ ∑ _w' ∈ Bad, Δ := Finset.sum_le_sum fun w' hw' =>
              rd.hdeg_part w' (mem_sdiff.mp (mem_filter.mp hw').1).1 (f_bad w')
                (mem_filter.mp (hf_bad_mem w' hw')).1 w hwS
          _ = Bad.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      calc (B3.card : ℝ) ≤ (Bad.card : ℝ) * (Δ : ℝ) := by exact_mod_cast hc
        _ ≤ (2 / K) * (S.card : ℝ) * (Δ : ℝ) := mul_le_mul_of_nonneg_right hBad_card (Nat.cast_nonneg _)
        _ ≤ (1 / 100 : ℝ) * ε * q * N := hbad_g
    have hcov : P' w ⊆ P_good w ∪ (B1 ∪ B2 ∪ B3) := by
      intro u hu
      by_cases h1 : θ1 < |rd.term1 p ⟨w, hwS⟩ u - (1 - ε) * q * (degIn G rd.VS u : ℝ)|
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hu).1, h1⟩)))
      · by_cases h2 : θ2 < rd.term2Tilde p.1 ⟨w, hwS⟩ u
        · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hu).1, h2⟩)))
        · by_cases h3 : ∃ w' ∈ Bad, G.Adj u (f_bad w')
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hu).1, h3⟩))
          · push Not at h1 h2 h3
            exact mem_union_left _ (by dsimp [P_good]; rw [dif_pos hwS]; exact mem_filter.mpr ⟨hu, h1, h2, h3⟩)
    have hcard_nat : (P' w).card ≤ (P_good w).card + B1.card + B2.card + B3.card := by
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le (P_good w) (B1 ∪ B2 ∪ B3)
      have h3 := Finset.card_union_le (B1 ∪ B2) B3
      have h4 := Finset.card_union_le B1 B2
      omega
    have hcard_r : ((P' w).card : ℝ) ≤ ((P_good w).card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
      exact_mod_cast hcard_nat
    have hN_le : (N_next : ℝ) ≤ (1 - (20 / 100 : ℝ) * ε) * q * N :=
      Nat.floor_le (mul_nonneg (mul_nonneg (by linarith only [hε_ub]) hq_pos.le) hN_pos.le)
    have hgt := hP'_card w hwS
    have hgood_r : (1 - (20 / 100 : ℝ) * ε) * q * N ≤ ((P_good w).card : ℝ) := by
      have hgt' : q * N - (1 / 20 : ℝ) * ε * q * N < ((P' w).card : ℝ) := hgt
      have hB1' : (B1.card : ℝ) ≤ (1 / 20 : ℝ) * ε * q * N := hB1
      have hεqN : 0 ≤ ε * q * N := mul_nonneg (mul_nonneg hε_pos.le hq_pos.le) hN_pos.le
      linarith only [hgt', hcard_r, hB1', hB2, hB3, hεqN]
    exact_mod_cast hN_le.trans hgood_r
  -- Trim each `P_good w` to exact size `N_next`.
  let P_next : Fin b → Finset V := fun w =>
    if hw : w ∈ S_next then
      (Finset.exists_subset_card_eq (hP_good_card w hw)).choose
    else ∅
  have hP_next_sub_good : ∀ w ∈ S_next, P_next w ⊆ P_good w := fun w hw => by
    dsimp [P_next]; rw [dif_pos hw]
    exact (Finset.exists_subset_card_eq (hP_good_card w hw)).choose_spec.1
  have hP_next_card : ∀ w ∈ S_next, (P_next w).card = N_next := fun w hw => by
    dsimp [P_next]; rw [dif_pos hw]
    exact (Finset.exists_subset_card_eq (hP_good_card w hw)).choose_spec.2
  have hP_next_sub_P' : ∀ w ∈ S_next, P_next w ⊆ P' w := by
    intro w hw u hu
    have hwS : w ∈ S := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
    have hg := hP_next_sub_good w hw hu
    dsimp [P_good] at hg; rw [dif_pos hwS] at hg
    exact (mem_filter.mp hg).1
  have hP_next_sub_P : ∀ w ∈ S_next, P_next w ⊆ P w := fun w hw u hu =>
    (mem_filter.mp (hP_next_sub_P' w hw hu)).1
  have hS_next_sub : S_next ⊆ S := fun w hw => (mem_sdiff.mp (mem_sdiff.mp hw).1).1
  -- Verify `degIn G (S_next.biUnion P_next) u ≤ Term1(u) + Term2_tilde(u) ≤ D_next`.
  have hdeg_next : ∀ w ∈ S_next, ∀ u ∈ P_next w, degIn G (S_next.biUnion P_next) u ≤ D_next := by
    intro w hw u hu
    have hwS : w ∈ S := hS_next_sub hw
    have hug : u ∈ P_good w := hP_next_sub_good w hw hu
    dsimp [P_good] at hug; rw [dif_pos hwS] at hug
    rcases mem_filter.mp hug with ⟨_, ht1_bd, ht2_bd, _⟩
    have hdeg_split : (degIn G (S_next.biUnion P_next) u : ℝ) ≤
        rd.term1 p ⟨w, hwS⟩ u + rd.term2Tilde p.1 ⟨w, hwS⟩ u := by
      have hsub_u : (S_next.biUnion P_next).filter (G.Adj u) ⊆
          (S_next.erase w).biUnion (fun w' => (P_next w').filter (G.Adj u)) := by
        intro v hv
        rcases mem_filter.mp hv with ⟨hvU, hadj⟩
        rcases Finset.mem_biUnion.mp hvU with ⟨w', hw', hvP⟩
        have hne : w' ≠ w := fun heq => by
          rw [heq] at hvP
          exact rd.hindep w hwS u (hP_next_sub_P w hw hu) v (hP_next_sub_P w hw hvP) hadj
        exact Finset.mem_biUnion.mpr ⟨w', Finset.mem_erase.mpr ⟨hne, hw'⟩, mem_filter.mpr ⟨hvP, hadj⟩⟩
      let S_in := (S_next.erase w).filter fun w' => rd.chosenAcc p.1 w' = none
      let S_act := (S_next.erase w).filter fun w' => (rd.chosenAcc p.1 w').isSome
      have hle_in : ∑ w' ∈ S_in, (degIn G (P_next w') u : ℝ) ≤ rd.term1 p ⟨w, hwS⟩ u := by
        have hmap : ∑ w' ∈ S_in, degIn G (P_next w') u ≤
            (rd.VS.attach.filter (fun v => (rd.partOf v).1 ≠ w ∧ G.Adj u v.1 ∧
              p.1 (rd.partEquiv.symm (rd.partOf v)) = none ∧ rd.survX p.1 v ∧
              p.2 (rd.vtxEquiv.symm v) = true)).card := by
          have hcard_in : ∑ w' ∈ S_in, degIn G (P_next w') u =
              (S_in.biUnion fun w' => (P_next w').filter (G.Adj u)).card := by
            refine (Finset.card_biUnion ?_).symm
            intro w₁ hw₁ w₂ hw₂ hne
            have h1 := hS_next_sub (mem_of_mem_erase (mem_filter.mp hw₁).1)
            have h2 := hS_next_sub (mem_of_mem_erase (mem_filter.mp hw₂).1)
            exact (rd.hdisj w₁ h1 w₂ h2 hne).mono
              ((Finset.filter_subset _ _).trans (hP_next_sub_P w₁ (mem_of_mem_erase (mem_filter.mp hw₁).1)))
              ((Finset.filter_subset _ _).trans (hP_next_sub_P w₂ (mem_of_mem_erase (mem_filter.mp hw₂).1)))
          rw [hcard_in]
          have himg : (S_in.biUnion fun w' => (P_next w').filter (G.Adj u)) ⊆
              (rd.VS.attach.filter (fun v => (rd.partOf v).1 ≠ w ∧ G.Adj u v.1 ∧
                p.1 (rd.partEquiv.symm (rd.partOf v)) = none ∧ rd.survX p.1 v ∧
                p.2 (rd.vtxEquiv.symm v) = true)).image Subtype.val := by
            intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨w', hw', hvf⟩
            have hw'ne : w' ≠ w := (mem_erase.mp (mem_filter.mp hw').1).1
            have hw'n : w' ∈ S_next := mem_of_mem_erase (mem_filter.mp hw').1
            have hw'S : w' ∈ S := hS_next_sub hw'n
            have hch : rd.chosenAcc p.1 w' = none := (mem_filter.mp hw').2
            rcases mem_filter.mp hvf with ⟨hvPn, hadj⟩
            rcases mem_filter.mp (hP_next_sub_P' w' hw'n hvPn) with ⟨hvP, hvV, hsurv, hwcoin⟩
            have hpo : (rd.partOf ⟨v, hvV⟩).1 = w' := rd.partOf_eq_of_mem hw'S hvP
            have hnone : p.1 (rd.partEquiv.symm (rd.partOf ⟨v, hvV⟩)) = none := by
              have hsub : rd.partOf ⟨v, hvV⟩ = ⟨w', hw'S⟩ := Subtype.ext hpo
              rw [hsub]
              unfold RoundData.chosenAcc at hch; rw [dif_pos hw'S] at hch
              cases hx : p.1 (rd.partEquiv.symm ⟨w', hw'S⟩) with
              | none => rfl
              | some a => simp [hx] at hch
            exact Finset.mem_image.mpr ⟨⟨v, hvV⟩,
              mem_filter.mpr ⟨mem_attach _ _, hpo ▸ hw'ne, hadj, hnone, hsurv, hwcoin⟩, rfl⟩
          exact (Finset.card_le_card himg).trans Finset.card_image_le
        calc ∑ w' ∈ S_in, (degIn G (P_next w') u : ℝ)
            ≤ ((rd.VS.attach.filter (fun v => (rd.partOf v).1 ≠ w ∧ G.Adj u v.1 ∧
                p.1 (rd.partEquiv.symm (rd.partOf v)) = none ∧ rd.survX p.1 v ∧
                p.2 (rd.vtxEquiv.symm v) = true)).card : ℝ) := by exact_mod_cast hmap
          _ = rd.term1 p ⟨w, hwS⟩ u := by
              unfold RoundData.term1 RoundData.indY ind
              rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases h1 : (rd.partOf a).1 ≠ w ∧ G.Adj u a.1 <;>
                by_cases h2 : p.1 (rd.partEquiv.symm (rd.partOf a)) = none ∧ rd.survX p.1 a ∧
                  p.2 (rd.vtxEquiv.symm a) = true <;> simp [h1, h2]
      have hle_act : ∑ w' ∈ S_act, (degIn G (P_next w') u : ℝ) ≤ rd.term2Tilde p.1 ⟨w, hwS⟩ u := by
        unfold RoundData.term2Tilde
        let Fw := Finset.univ.filter (fun i : Fin rd.s => (rd.partEquiv i).1 ≠ w)
        calc ∑ w' ∈ S_act, (degIn G (P_next w') u : ℝ)
            ≤ ∑ w' ∈ S_act, (degIn G (P w') u : ℝ) :=
              Finset.sum_le_sum fun w' hw' => by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
                  (hP_next_sub_P w' (mem_of_mem_erase (mem_filter.mp hw').1)))
          _ = ∑ i ∈ Fw, (if (rd.partEquiv i).1 ∈ S_act then (degIn G (P (rd.partEquiv i).1) u : ℝ) else 0) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij
                (fun w' hw' => rd.partEquiv.symm ⟨w', hS_next_sub (mem_of_mem_erase (mem_filter.mp hw').1)⟩)
                ?_ ?_ ?_ ?_
              · intro w' hw'
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
                · simpa using (mem_erase.mp (mem_filter.mp hw').1).1
                · simpa using hw'
              · intro a _ b _ h
                have := congrArg (fun k => (rd.partEquiv k).1) h
                simpa using this
              · intro i hi
                rcases mem_filter.mp hi with ⟨_, hi_act⟩
                exact ⟨(rd.partEquiv i).1, hi_act, by simp⟩
              · intro w' _; simp
          _ ≤ ∑ i ∈ Fw,
                (degIn G (P (rd.partEquiv i).1) u : ℝ) *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i),
                    ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                      ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
                        ind (G.Adj v.1 z.1 ∧ p.1 i = some v ∧ p.1 j = some z) := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : (rd.partEquiv i).1 ∈ S_act
              · rw [if_pos hi]
                have hw'n : (rd.partEquiv i).1 ∈ S_next := mem_of_mem_erase (mem_filter.mp hi).1
                have hw'S : (rd.partEquiv i).1 ∈ S := (rd.partEquiv i).2
                have hnotAcc : ¬ rd.acceptedPart p.1 (rd.partEquiv i).1 := fun ha =>
                  (mem_sdiff.mp (mem_sdiff.mp hw'n).1).2 (mem_filter.mpr ⟨hw'S, ha⟩)
                have hsome : (rd.chosenAcc p.1 (rd.partEquiv i).1).isSome = true := (mem_filter.mp hi).2
                cases hxi : p.1 i with
                | none =>
                  have hch_n : rd.chosenAcc p.1 (rd.partEquiv i).1 = none := by
                    unfold RoundData.chosenAcc; rw [dif_pos hw'S]
                    change (p.1 (rd.partEquiv.symm (rd.partEquiv i))).map Subtype.val = none
                    rw [Equiv.symm_apply_apply, hxi]; rfl
                  rw [hch_n] at hsome; simp at hsome
                | some v0 =>
                  have hch : rd.chosenAcc p.1 (rd.partEquiv i).1 = some v0.1 := by
                    unfold RoundData.chosenAcc; rw [dif_pos hw'S]
                    change (p.1 (rd.partEquiv.symm (rd.partEquiv i))).map Subtype.val = some v0.1
                    rw [Equiv.symm_apply_apply, hxi]; rfl
                  have hex_conf : ∃ j : Fin rd.s, (rd.partEquiv j).1 ≠ (rd.partEquiv i).1 ∧
                      ∃ z, p.1 j = some z ∧ G.Adj v0.1 z.1 := by
                    by_contra hno; push Not at hno
                    exact hnotAcc ⟨hw'S, v0.1, hch, hno⟩
                  rcases hex_conf with ⟨j0, hj0_ne, z0, hxj0, hadj⟩
                  have hj0_i : j0 ≠ i := fun he => hj0_ne (by rw [he])
                  have hge1 : (1 : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i),
                      ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                        ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
                          ind (G.Adj v.1 z.1 ∧ p.1 i = some v ∧ p.1 j = some z) := by
                    have h1 : ind (G.Adj v0.1 z0.1 ∧ p.1 i = some v0 ∧ p.1 j0 = some z0) = 1 := by
                      rw [ind, if_pos ⟨hadj, hxi, hxj0⟩]
                    rw [← h1]
                    have hs1 := Finset.single_le_sum (f := fun z : {a : V // a ∈ P (rd.partEquiv j0).1} =>
                      ind (G.Adj v0.1 z.1 ∧ p.1 i = some v0 ∧ p.1 j0 = some z))
                      (fun _ _ => ind_nonneg _) (mem_univ z0)
                    have hs2 := Finset.single_le_sum (f := fun v : {a : V // a ∈ P (rd.partEquiv i).1} =>
                      ∑ z : {a : V // a ∈ P (rd.partEquiv j0).1},
                        ind (G.Adj v.1 z.1 ∧ p.1 i = some v ∧ p.1 j0 = some z))
                      (fun _ _ => Finset.sum_nonneg fun _ _ => ind_nonneg _) (mem_univ v0)
                    have hs3 := Finset.single_le_sum
                      (s := Finset.univ.filter (fun j : Fin rd.s => j ≠ i))
                      (f := fun j : Fin rd.s =>
                        ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                          ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
                            ind (G.Adj v.1 z.1 ∧ p.1 i = some v ∧ p.1 j = some z))
                      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ind_nonneg _)
                      (mem_filter.mpr ⟨mem_univ j0, hj0_i⟩)
                    exact (hs1.trans hs2).trans hs3
                  have hm := mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg (α := ℝ) (degIn G (P (rd.partEquiv i).1) u))
                  rw [mul_one] at hm
                  rw [hxi] at hm
                  exact hm
              · rw [if_neg hi]
                exact mul_nonneg (Nat.cast_nonneg _)
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => ind_nonneg _)
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin rd.s => (rd.partEquiv i).1 ≠ w),
                (degIn G (P (rd.partEquiv i).1) u : ℝ) *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i),
                    ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                      ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
                        ind (G.Adj v.1 z.1 ∧ p.1 i = some v ∧ p.1 j = some z) := le_rfl
      have htot_deg : degIn G (S_next.biUnion P_next) u ≤ ∑ w' ∈ S_next.erase w, degIn G (P_next w') u := by
        unfold degIn
        have hbi : ∀ U : Finset (Fin b),
            (U.biUnion fun w' => (P_next w').filter (G.Adj u)).card ≤
            ∑ w' ∈ U, ((P_next w').filter (G.Adj u)).card := by
          intro U; induction U using Finset.induction_on with
          | empty => simp
          | @insert a U ha ihU =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ihU _)
        exact (Finset.card_le_card hsub_u).trans (hbi _)
      have hpart_eq : ∑ w' ∈ S_next.erase w, (degIn G (P_next w') u : ℝ) =
          ∑ w' ∈ S_in, (degIn G (P_next w') u : ℝ) + ∑ w' ∈ S_act, (degIn G (P_next w') u : ℝ) := by
        have := (Finset.sum_filter_add_sum_filter_not (S_next.erase w)
          (fun w' => rd.chosenAcc p.1 w' = none) (fun w' => (degIn G (P_next w') u : ℝ))).symm
        rw [this]; congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w'; simp only [S_act, mem_filter, Option.isSome_iff_ne_none]
      calc (degIn G (S_next.biUnion P_next) u : ℝ)
          ≤ ∑ w' ∈ S_next.erase w, (degIn G (P_next w') u : ℝ) := by exact_mod_cast htot_deg
        _ = _ := hpart_eq
        _ ≤ rd.term1 p ⟨w, hwS⟩ u + rd.term2Tilde p.1 ⟨w, hwS⟩ u := add_le_add hle_in hle_act
    have hdu : (degIn G rd.VS u : ℝ) ≤ D := by exact_mod_cast rd.hdeg w hwS u (hP_next_sub_P w hw hu)
    have ht1_le : rd.term1 p ⟨w, hwS⟩ u ≤ (1 - (90 / 100 : ℝ) * ε) * q * D := by
      have hab : rd.term1 p ⟨w, hwS⟩ u - (1 - ε) * q * (degIn G rd.VS u : ℝ) ≤ θ1 := (abs_le.mp ht1_bd).2
      have h1 : (1 - ε) * q * (degIn G rd.VS u : ℝ) ≤ (1 - ε) * q * (D : ℝ) :=
        mul_le_mul_of_nonneg_left hdu (mul_nonneg (by linarith only [hε_ub]) hq_pos.le)
      have hθ1 : θ1 = (1 / 10 : ℝ) * ε * (1 - ε) * q * (D : ℝ) := rfl
      have hεqD : 0 ≤ ε ^ 2 * q * (D : ℝ) :=
        mul_nonneg (mul_nonneg (sq_nonneg ε) hq_pos.le) hD_pos.le
      linarith only [hab, h1, hθ1, hεqD]
    have ht2_le : rd.term2Tilde p.1 ⟨w, hwS⟩ u ≤ (26 / 100 : ℝ) * ε * q * D := by
      have hθ2 : θ2 = (1 / 4 : ℝ) * ε * (D : ℝ) := rfl
      have h1 : (1 / 4 : ℝ) ≤ (26 / 100 : ℝ) * q := by linarith only [hq_lb]
      have h2 : (1 / 4 : ℝ) * (ε * (D : ℝ)) ≤ (26 / 100 : ℝ) * q * (ε * (D : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hε_pos.le hD_pos.le)
      linarith only [ht2_bd, hθ2, h2]
    have hsum_le : (degIn G (S_next.biUnion P_next) u : ℝ) ≤ (1 - (64 / 100 : ℝ) * ε) * q * D := by
      linarith only [hdeg_split, ht1_le, ht2_le]
    exact Nat.le_floor hsum_le
  -- Assemble all return invariants.
  refine ⟨S_next, P_next, f_done, hS_next_sub, ?_, ?_, hP_next_sub_P, ?_, ?_⟩
  · intro w hw
    have hwS : w ∈ S := (mem_sdiff.mp hw).1
    have hwNS : w ∉ S_next := (mem_sdiff.mp hw).2
    by_cases hwa : w ∈ Acc
    · rcases hf_acc w hwa with ⟨u, _, hfd, hmem, _⟩; rwa [hfd]
    · have hwB : w ∈ Bad := by
        by_contra hnb; exact hwNS (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwS, hwa⟩, hnb⟩)
      simp only [f_done, hwa, ↓reduceIte]
      exact (mem_filter.mp (hf_bad_mem w hwB)).1
  · intro w₁ hw₁ w₂ hw₂ hne
    have h1S : w₁ ∈ S := (mem_sdiff.mp hw₁).1
    have h2S : w₂ ∈ S := (mem_sdiff.mp hw₂).1
    by_cases ha1 : w₁ ∈ Acc <;> by_cases ha2 : w₂ ∈ Acc
    · rcases hf_acc w₁ ha1 with ⟨u₁, _, hfd1, _, hind1⟩
      rcases hf_acc w₂ ha2 with ⟨u₂, hch2, hfd2, _, _⟩
      rw [hfd1, hfd2]
      unfold RoundData.chosenAcc at hch2; rw [dif_pos h2S] at hch2
      cases hx2 : p.1 (rd.partEquiv.symm ⟨w₂, h2S⟩) with
      | none => simp [hx2] at hch2
      | some v2 =>
        simp only [hx2, Option.map_some, Option.some.injEq] at hch2; subst hch2
        exact hind1 (rd.partEquiv.symm ⟨w₂, h2S⟩) (by simpa using hne.symm) v2 hx2
    · have hb2 : w₂ ∈ Bad := by
        by_contra hnb; exact (mem_sdiff.mp hw₂).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2S, ha2⟩, hnb⟩)
      rcases hf_acc w₁ ha1 with ⟨u₁, hch1, hfd1, _, _⟩
      rw [hfd1]; simp only [f_done, ha2, ↓reduceIte]
      rcases mem_filter.mp (hf_bad_mem w₂ hb2) with ⟨_, hvV2, hsurv2, _⟩
      unfold RoundData.chosenAcc at hch1; rw [dif_pos h1S] at hch1
      cases hx1 : p.1 (rd.partEquiv.symm ⟨w₁, h1S⟩) with
      | none => simp [hx1] at hch1
      | some v1 =>
        simp only [hx1, Option.map_some, Option.some.injEq] at hch1; subst hch1
        have hpo : (rd.partOf ⟨f_bad w₂, hvV2⟩).1 = w₂ :=
          rd.partOf_eq_of_mem h2S (mem_filter.mp (hf_bad_mem w₂ hb2)).1
        intro hadj
        exact hsurv2 (rd.partEquiv.symm ⟨w₁, h1S⟩) (by simpa [hpo] using hne) v1 hx1 hadj.symm
    · have hb1 : w₁ ∈ Bad := by
        by_contra hnb; exact (mem_sdiff.mp hw₁).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1S, ha1⟩, hnb⟩)
      rcases hf_acc w₂ ha2 with ⟨u₂, hch2, hfd2, _, _⟩
      rw [hfd2]; simp only [f_done, ha1, ↓reduceIte]
      rcases mem_filter.mp (hf_bad_mem w₁ hb1) with ⟨_, hvV1, hsurv1, _⟩
      unfold RoundData.chosenAcc at hch2; rw [dif_pos h2S] at hch2
      cases hx2 : p.1 (rd.partEquiv.symm ⟨w₂, h2S⟩) with
      | none => simp [hx2] at hch2
      | some v2 =>
        simp only [hx2, Option.map_some, Option.some.injEq] at hch2; subst hch2
        have hpo : (rd.partOf ⟨f_bad w₁, hvV1⟩).1 = w₁ :=
          rd.partOf_eq_of_mem h1S (mem_filter.mp (hf_bad_mem w₁ hb1)).1
        exact hsurv1 (rd.partEquiv.symm ⟨w₂, h2S⟩) (by simpa [hpo] using hne.symm) v2 hx2
    · have hb1 : w₁ ∈ Bad := by
        by_contra hnb; exact (mem_sdiff.mp hw₁).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1S, ha1⟩, hnb⟩)
      have hb2 : w₂ ∈ Bad := by
        by_contra hnb; exact (mem_sdiff.mp hw₂).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h2S, ha2⟩, hnb⟩)
      simp only [f_done, ha1, ha2, ↓reduceIte]
      exact hf_bad_ind w₁ hb1 w₂ hb2 hne
  · intro w₁ hw₁ w₂ hw₂ u hu
    have h1S : w₁ ∈ S := (mem_sdiff.mp hw₁).1
    have h2S : w₂ ∈ S := hS_next_sub hw₂
    have hne : w₁ ≠ w₂ := fun heq => (mem_sdiff.mp hw₁).2 (heq ▸ hw₂)
    by_cases ha1 : w₁ ∈ Acc
    · rcases hf_acc w₁ ha1 with ⟨u₁, hch1, hfd1, _, _⟩
      rw [hfd1]
      rcases mem_filter.mp (hP_next_sub_P' w₂ hw₂ hu) with ⟨huP, huV, hsurv2, _⟩
      unfold RoundData.chosenAcc at hch1; rw [dif_pos h1S] at hch1
      cases hx1 : p.1 (rd.partEquiv.symm ⟨w₁, h1S⟩) with
      | none => simp [hx1] at hch1
      | some v1 =>
        simp only [hx1, Option.map_some, Option.some.injEq] at hch1; subst hch1
        have hpo : (rd.partOf ⟨u, huV⟩).1 = w₂ := rd.partOf_eq_of_mem h2S huP
        intro hadj
        exact hsurv2 (rd.partEquiv.symm ⟨w₁, h1S⟩) (by simpa [hpo] using hne) v1 hx1 hadj.symm
    · have hb1 : w₁ ∈ Bad := by
        by_contra hnb; exact (mem_sdiff.mp hw₁).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h1S, ha1⟩, hnb⟩)
      simp only [f_done, ha1, ↓reduceIte]
      have hug := hP_next_sub_good w₂ hw₂ hu
      dsimp [P_good] at hug; rw [dif_pos h2S] at hug
      intro hadj
      exact (mem_filter.mp hug).2.2.2 w₁ hb1 hadj.symm
  · refine ⟨⟨hN_next_pos, hD_pos_next, ?_, hP_next_card, ?_, hdeg_next, ?_, ?_⟩⟩
    · intro w₁ hw₁ w₂ hw₂ hne
      exact (rd.hdisj w₁ (hS_next_sub hw₁) w₂ (hS_next_sub hw₂) hne).mono
        (hP_next_sub_P w₁ hw₁) (hP_next_sub_P w₂ hw₂)
    · intro w hw u hu v hv
      exact rd.hindep w (hS_next_sub hw) u (hP_next_sub_P w hw hu) v (hP_next_sub_P w hw hv)
    · intro w hw u hu w' hw'
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (hP_next_sub_P w' hw'))).trans
        (rd.hdeg_part w (hS_next_sub hw) u (hP_next_sub_P w hw hu) w' (hS_next_sub hw'))
    · intro w hw u hu
      have hsubV : S_next.biUnion P_next ⊆ rd.VS := by
        intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨w', hw', hzP⟩
        exact Finset.mem_biUnion.mpr ⟨w', hS_next_sub hw', hP_next_sub_P w' hw' hzP⟩
      exact (c4Count_mono G hsubV u).trans (rd.hc4 w (hS_next_sub hw) u (hP_next_sub_P w hw hu))

/-! ### 3. Full `T`-Round Nibble + Haxell Endgame -/

/-- Full wasteful iterative nibble with geometric floor `N_min ≤ γ^T * N_init` and ratio gate
`r_0 ≤ N_init / D_init`, terminating in Haxell's independent transversal theorem once
`2 * D ≤ N`. -/
theorem locally_sparse_it_nibble {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (T : ℕ) (S_init : Finset (Fin b)) (P_init : Fin b → Finset V)
    (N_init D_init Δ Q_max : ℕ)
    (rd0 : RoundData G S_init P_init N_init D_init Δ Q_max)
    {c_step K r_0 N_min : ℝ}
    (hc_pos : 0 < c_step) (hc_ub : c_step ≤ 1 / 200)
    (hK_pos : 1 ≤ K)
    (hr0_pos : 0 < r_0) (hr0_init : r_0 ≤ (N_init : ℝ) / (D_init : ℝ))
    (hN_min_pos : 0 < N_min)
    (hN_min_le : N_min ≤ ((1 - (42 / 100 : ℝ) * c_step) * RoundData.qTarget c_step) ^ T * (N_init : ℝ))
    (hΔ_q : c_step * (Δ : ℝ) / (N_min / 2) ≤ 1 / 1000000)
    (hΔD : 4 * (Δ : ℝ) ≤ N_min / 2)
    (h24Δ : 24 * (Δ : ℝ) ≤ c_step ^ 2 * N_min)
    (hN_mc : (S_init.card : ℝ) *
      Real.exp (-2 * ((1 / 20 : ℝ) * (c_step * r_0) * RoundData.qTarget c_step * N_min) ^ 2 /
        ((S_init.card : ℝ) * (Δ : ℝ) ^ 2 + N_init)) < 1 / 3)
    (hZ_mk : K * ((N_init : ℝ) * ((D_init : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_init : ℝ) +
        (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_init : ℝ) ^ 2 + (D_init : ℝ) ^ 2 + (Q_max : ℝ)))) /
      (((1 / 20 : ℝ) * (c_step * r_0) * RoundData.qTarget c_step * N_min) *
        ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * RoundData.qTarget c_step * N_min) ^ 2) ≤ 1 / 3)
    (hT2_mk : 1536 * K * c_step ^ 3 ≤
      (8 / 100 : ℝ) * (c_step * r_0) * RoundData.qTarget c_step)
    (hbad_g : (2 / K) * (S_init.card : ℝ) * (Δ : ℝ) ≤
      (1 / 100 : ℝ) * (c_step * r_0) * RoundData.qTarget c_step * N_min)
    (hfloor : 1 ≤ (1 / 100 : ℝ) * (c_step * r_0) * RoundData.qTarget c_step * N_min)
    (hRatio_end : (D_init : ℝ) / (N_init : ℝ) - (42 / 100 : ℝ) * c_step * (T : ℝ) ≤ 1 / 2) :
    ∃ f : Fin b → V,
      (∀ w ∈ S_init, f w ∈ P_init w) ∧
      (∀ w₁ ∈ S_init, ∀ w₂ ∈ S_init, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) := by
  set q : ℝ := RoundData.qTarget c_step
  set γ : ℝ := (1 - (42 / 100 : ℝ) * c_step) * q
  have hq_pos : 0 < q := RoundData.qTarget_pos c_step
  have hq_le1 : q ≤ 1 := RoundData.qTarget_le_one hc_pos.le
  have hq_lb : (99 / 100 : ℝ) ≤ q := by
    have h1 : (-1 / 100 : ℝ) ≤ -c_step * (1 + 1 / 1000000) := by linarith
    have h2 : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have hγ_pos : 0 < γ := mul_pos (by linarith) hq_pos
  have hγ_le1 : γ ≤ 1 := by dsimp [γ]; nlinarith
  suffices hrun : ∀ (k : ℕ) (S : Finset (Fin b)) (P : Fin b → Finset V) (N D : ℕ),
      k ≤ T →
      RoundData G S P N D Δ Q_max →
      S.card ≤ S_init.card →
      N ≤ N_init → D ≤ D_init →
      γ ^ (T - k) * (N_init : ℝ) ≤ (N : ℝ) →
      r_0 ≤ (N : ℝ) / (D : ℝ) →
      (D : ℝ) / (N : ℝ) - (42 / 100 : ℝ) * c_step * (k : ℝ) ≤ 1 / 2 →
      ∃ f : Fin b → V,
        (∀ w ∈ S, f w ∈ P w) ∧
        (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) by
    exact hrun T S_init P_init N_init D_init (le_refl _) rd0 (le_refl _) (le_refl _) (le_refl _)
      (by simp) hr0_init hRatio_end
  intro k
  induction k with
  | zero =>
    intro S P N D _ rd _ _ _ _ _ hrat
    have h2DN : 2 * D ≤ N := by
      have hNp : (0 : ℝ) < N := by exact_mod_cast rd.hN
      have h1 : (D : ℝ) / (N : ℝ) ≤ 1 / 2 := by simpa using hrat
      have h2 : 2 * (D : ℝ) ≤ (N : ℝ) := by
        rw [div_le_div_iff₀ hNp (by norm_num : (0 : ℝ) < 2)] at h1; linarith
      exact_mod_cast h2
    let eS := rd.partEquiv
    let VS := rd.VS
    let Gsub : SimpleGraph {v : V // v ∈ VS} := G.induce (VS : Set V)
    let Psub : Fin rd.s → Finset {v : V // v ∈ VS} := fun i =>
      (P (eS i).1).attach.map
        { toFun := fun u : {v : V // v ∈ P (eS i).1} =>
            ⟨u.1, Finset.mem_biUnion.mpr ⟨(eS i).1, (eS i).2, u.2⟩⟩
          inj' := fun _ _ h => Subtype.ext (congrArg (fun x : {v : V // v ∈ VS} => x.1) h) }
    have hdisj : ∀ i j, i ≠ j → Disjoint (Psub i) (Psub j) := by
      intro i j hij; rw [Finset.disjoint_left]
      intro v hvi hvj
      rcases Finset.mem_map.mp hvi with ⟨u1, _, he1⟩
      rcases Finset.mem_map.mp hvj with ⟨u2, _, he2⟩
      have hveq : u1.1 = u2.1 := congrArg (fun x : {v : V // v ∈ VS} => x.1) (he1.trans he2.symm)
      have hwne : (eS i).1 ≠ (eS j).1 := fun h => hij (eS.injective (Subtype.ext h))
      exact Finset.disjoint_left.mp (rd.hdisj _ (eS i).2 _ (eS j).2 hwne) u1.2 (hveq.symm ▸ u2.2)
    have hdeg : ∀ v : {v : V // v ∈ VS}, (Gsub.neighborFinset v).card ≤ D := by
      intro v
      have hc : (Gsub.neighborFinset v).card ≤ degIn G VS v.1 := by
        unfold degIn
        refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro x hx
        have ha : G.Adj v.1 x.1 := by
          have := (SimpleGraph.mem_neighborFinset Gsub v x).mp hx
          simpa [Gsub] using this
        convert Finset.mem_coe.mpr ((Finset.mem_filter (p := G.Adj v.1)).mpr ⟨x.2, ha⟩)
      exact hc.trans (rd.hdeg _ (rd.partOf v).2 v.1 (rd.mem_partOf v))
    have hcard : ∀ i : Fin rd.s, max 1 (2 * D) ≤ (Psub i).card := by
      intro i
      rw [Finset.card_map, Finset.card_attach, rd.hcard (eS i).1 (eS i).2]
      exact max_le rd.hN h2DN
    rcases haxell_independent_transversal Gsub Psub hdisj hdeg hcard with ⟨g, hg_mem, hg_ind⟩
    refine ⟨fun w => if hw : w ∈ S then (g (eS.symm ⟨w, hw⟩)).1 else Classical.arbitrary V, ?_, ?_⟩
    · intro w hw; simp only [dif_pos hw]
      rcases Finset.mem_map.mp (hg_mem (eS.symm ⟨w, hw⟩)) with ⟨u, _, heq⟩
      have hv : (g (eS.symm ⟨w, hw⟩)).1 = u.1 := congrArg (fun x : {v : V // v ∈ VS} => x.1) heq.symm
      rw [hv]; exact (by simpa using u.2)
    · intro w₁ hw₁ w₂ hw₂ hne; simp only [dif_pos hw₁, dif_pos hw₂]
      have hine : eS.symm ⟨w₁, hw₁⟩ ≠ eS.symm ⟨w₂, hw₂⟩ := fun h => hne (by
        have := congrArg (fun j => (eS j).1) h; simpa using this)
      exact fun hadj => hg_ind _ _ hine (by simpa [Gsub] using hadj)
  | succ t ih =>
    intro S P N D hk rd hS_le hN_hi hD_hi hN_pow hr0_le hrat
    have hNp : (0 : ℝ) < N := by exact_mod_cast rd.hN
    have hDp : (0 : ℝ) < D := by exact_mod_cast rd.hD
    have hN_min_le_N : N_min ≤ (N : ℝ) := by
      have hp : γ ^ T ≤ γ ^ (T - (t + 1)) := pow_le_pow_of_le_one hγ_pos.le hγ_le1 (by omega)
      calc N_min ≤ γ ^ T * (N_init : ℝ) := hN_min_le
        _ ≤ γ ^ (T - (t + 1)) * (N_init : ℝ) := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) := hN_pow
    by_cases h2DN : 2 * D ≤ N
    · have hp : γ ^ (T - t) ≤ γ ^ (T - (t + 1)) :=
        pow_le_pow_of_le_one hγ_pos.le hγ_le1 (by omega)
      exact ih S P N D (by omega) rd hS_le hN_hi hD_hi
        ((mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans hN_pow) hr0_le (by
          have h1 : (D : ℝ) / (N : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hNp (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast (by omega : D * 2 ≤ 1 * N)
          have hsub_t : 0 ≤ (42 / 100 : ℝ) * c_step * (t : ℝ) := by positivity
          linarith only [h1, hsub_t])
    push Not at h2DN
    have hN_lt_2D : (N : ℝ) < 2 * (D : ℝ) := by exact_mod_cast h2DN
    have hD_ge_half : N_min / 2 ≤ (D : ℝ) := by linarith
    set ε : ℝ := rd.epsOf c_step
    have hεD_eq : ε * (D : ℝ) = c_step * (N : ℝ) := by
      dsimp [ε, RoundData.epsOf]; field_simp [hDp.ne']
    have hε_lo : c_step * r_0 ≤ ε := by
      dsimp [ε, RoundData.epsOf]
      calc c_step * r_0 ≤ c_step * ((N : ℝ) / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hr0_le hc_pos.le
        _ = c_step * (N : ℝ) / (D : ℝ) := by ring
    have hε_hi : ε ≤ 2 * c_step := by
      dsimp [ε, RoundData.epsOf]
      rw [div_le_iff₀ hDp]
      have := mul_le_mul_of_nonneg_left hN_lt_2D.le hc_pos.le
      linarith only [this]
    have hε_ub' : ε ≤ 1 / 100 := by linarith
    have hε_pos : 0 < ε := lt_of_lt_of_le (mul_pos hc_pos hr0_pos) hε_lo
    have hΔ_q' : c_step * (Δ : ℝ) / (D : ℝ) ≤ 1 / 1000000 :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity : (0 : ℝ) < N_min / 2) hD_ge_half).trans hΔ_q
    have hΔD' : 4 * Δ ≤ D := by exact_mod_cast (hΔD.trans hD_ge_half)
    have hεΔ1' : ε * (Δ : ℝ) / (N : ℝ) ≤ 1 / 4 := by
      have : ε * (Δ : ℝ) / (N : ℝ) = c_step * (Δ : ℝ) / (D : ℝ) := by
        dsimp [ε, RoundData.epsOf]; field_simp [hNp.ne', hDp.ne']
      linarith
    have h24Δ' : 24 * (Δ : ℝ) ≤ ε * c_step * (D : ℝ) := by
      have heq : ε * c_step * (D : ℝ) = c_step ^ 2 * (N : ℝ) := by
        calc ε * c_step * (D : ℝ) = c_step * (ε * (D : ℝ)) := by ring
          _ = c_step * (c_step * (N : ℝ)) := by rw [hεD_eq]
          _ = c_step ^ 2 * (N : ℝ) := by ring
      rw [heq]
      exact h24Δ.trans (mul_le_mul_of_nonneg_left hN_min_le_N (sq_nonneg c_step))
    have hfloor' : 1 ≤ (1 / 100 : ℝ) * ε * q * (N : ℝ) := by
      have h1 : c_step * r_0 * N_min ≤ ε * (N : ℝ) :=
        mul_le_mul hε_lo hN_min_le_N hN_min_pos.le hε_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 100 : ℝ) * q by positivity)
      linarith only [hfloor, h2]
    have hD_pos_next : 1 ≤ Nat.floor ((1 - (64 / 100 : ℝ) * ε) * q * (D : ℝ)) := by
      have hN_ge : (10000 : ℝ) ≤ (N : ℝ) := by
        have h1 : ε * q ≤ 1 / 100 := by
          have := mul_le_mul hε_ub' hq_le1 hq_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 100)
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right h1 hNp.le
        linarith only [hfloor', h2]
      have hD_ge1 : (1 : ℝ) ≤ (1 - (64 / 100 : ℝ) * ε) * q * (D : ℝ) := by
        have h1m : (99 / 100 : ℝ) ≤ 1 - (64 / 100 : ℝ) * ε := by linarith only [hε_ub']
        have hcoef : (1 / 2 : ℝ) ≤ (1 - (64 / 100 : ℝ) * ε) * q := by
          have := mul_le_mul h1m hq_lb (by norm_num : (0 : ℝ) ≤ 99 / 100) (by linarith only [h1m])
          linarith only [this]
        have hD_ge5 : (5000 : ℝ) ≤ (D : ℝ) := by linarith only [hN_lt_2D, hN_ge]
        have := mul_le_mul hcoef hD_ge5 (by norm_num : (0 : ℝ) ≤ 5000) (by linarith only [hcoef])
        linarith only [this]
      exact Nat.le_floor (by simpa only [Nat.cast_one] using hD_ge1)
    have hN_mc' : (S.card : ℝ) *
        Real.exp (-2 * ((1 / 20 : ℝ) * ε * q * (N : ℝ)) ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + (N : ℝ))) < 1 / 3 := by
      have hSc : (S.card : ℝ) ≤ S_init.card := by exact_mod_cast hS_le
      have hδ_le : (1 / 20 : ℝ) * (c_step * r_0) * q * N_min ≤ (1 / 20 : ℝ) * ε * q * (N : ℝ) := by
        have h1 : c_step * r_0 * N_min ≤ ε * (N : ℝ) := mul_le_mul hε_lo hN_min_le_N hN_min_pos.le hε_pos.le
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 20 : ℝ) * q by positivity)
        linarith only [h2]
      have hden_le : (S.card : ℝ) * (Δ : ℝ) ^ 2 + (N : ℝ) ≤ (S_init.card : ℝ) * (Δ : ℝ) ^ 2 + (N_init : ℝ) := by
        have hNr : (N : ℝ) ≤ N_init := by exact_mod_cast hN_hi
        have hmul := mul_le_mul_of_nonneg_right hSc (sq_nonneg (Δ : ℝ))
        linarith only [hmul, hNr]
      have hexp_le : Real.exp (-2 * ((1 / 20 : ℝ) * ε * q * (N : ℝ)) ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + (N : ℝ))) ≤
          Real.exp (-2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 /
            ((S_init.card : ℝ) * (Δ : ℝ) ^ 2 + (N_init : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hnum : 2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 ≤
            2 * ((1 / 20 : ℝ) * ε * q * (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδ_le 2) (by norm_num)
        have hd1 : 0 < (S.card : ℝ) * (Δ : ℝ) ^ 2 + (N : ℝ) := by positivity
        have hdv := div_le_div₀ (by positivity) hnum hd1 hden_le
        have hneg1 : -2 * ((1 / 20 : ℝ) * ε * q * (N : ℝ)) ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + (N : ℝ)) =
            -(2 * ((1 / 20 : ℝ) * ε * q * (N : ℝ)) ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + (N : ℝ))) := by ring
        have hneg2 : -2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 /
            ((S_init.card : ℝ) * (Δ : ℝ) ^ 2 + (N_init : ℝ)) =
            -(2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 /
            ((S_init.card : ℝ) * (Δ : ℝ) ^ 2 + (N_init : ℝ))) := by ring
        rw [hneg1, hneg2]; linarith only [hdv]
      exact lt_of_le_of_lt (mul_le_mul hSc hexp_le (Real.exp_pos _).le (Nat.cast_nonneg _)) hN_mc
    have hZ_mk' : K * ((N : ℝ) * ((D : ℝ) + ε * (Δ : ℝ) * (D : ℝ) +
        (4 * ε / (N : ℝ)) * (2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ)))) /
      (((1 / 20 : ℝ) * ε * q * (N : ℝ)) * ((1 / 10 : ℝ) * ε * (1 - ε) * q * (D : ℝ)) ^ 2) ≤ 1 / 3 := by
      have hNr : (N : ℝ) ≤ N_init := by exact_mod_cast hN_hi
      have hDr : (D : ℝ) ≤ D_init := by exact_mod_cast hD_hi
      have hnum_le : K * ((N : ℝ) * ((D : ℝ) + ε * (Δ : ℝ) * (D : ℝ) +
          (4 * ε / (N : ℝ)) * (2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ)))) ≤
          K * ((N_init : ℝ) * ((D_init : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_init : ℝ) +
          (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_init : ℝ) ^ 2 + (D_init : ℝ) ^ 2 + (Q_max : ℝ)))) := by
        have hfr : 4 * ε / (N : ℝ) ≤ 4 * (2 * c_step) / N_min :=
          div_le_div₀ (by positivity) (by linarith only [hε_hi]) hN_min_pos hN_min_le_N
        have h1 : (D : ℝ) + ε * (Δ : ℝ) * (D : ℝ) ≤ (D_init : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_init : ℝ) := by
          have hm1 : ε * (Δ : ℝ) * (D : ℝ) ≤ (2 * c_step) * (Δ : ℝ) * (D_init : ℝ) := by
            have := mul_le_mul hε_hi hDr hDp.le (by positivity : 0 ≤ 2 * c_step)
            have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) Δ)
            linarith only [this]
          linarith only [hDr, hm1]
        have h2 : 2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ) ≤
            2 * (Δ : ℝ) * (D_init : ℝ) ^ 2 + (D_init : ℝ) ^ 2 + (Q_max : ℝ) := by
          have hsq : (D : ℝ) ^ 2 ≤ (D_init : ℝ) ^ 2 := pow_le_pow_left₀ hDp.le hDr 2
          have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (Δ : ℝ) by positivity)
          linarith only [hsq, hm]
        have h3 := mul_le_mul hfr h2 (by positivity) (by positivity)
        have h4 := mul_le_mul hNr (add_le_add h1 h3) (by positivity) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left h4 (by linarith only [hK_pos])
      have hden_ge : ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) *
          ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min) ^ 2 ≤
          ((1 / 20 : ℝ) * ε * q * (N : ℝ)) * ((1 / 10 : ℝ) * ε * (1 - ε) * q * (D : ℝ)) ^ 2 := by
        have h1 : (1 / 20 : ℝ) * (c_step * r_0) * q * N_min ≤ (1 / 20 : ℝ) * ε * q * (N : ℝ) := by
          have hm := mul_le_mul hε_lo hN_min_le_N hN_min_pos.le hε_pos.le
          have h2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 / 20 : ℝ) * q by positivity)
          linarith only [h2]
        have h2 : (1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min ≤ (1 / 10 : ℝ) * ε * (1 - ε) * q * (D : ℝ) := by
          have heq : (1 / 10 : ℝ) * ε * (1 - ε) * q * (D : ℝ) = (1 / 10 : ℝ) * c_step * (1 - ε) * q * (N : ℝ) := by
            calc (1 / 10 : ℝ) * ε * (1 - ε) * q * (D : ℝ) = (1 / 10 : ℝ) * (1 - ε) * q * (ε * (D : ℝ)) := by ring
              _ = (1 / 10 : ℝ) * (1 - ε) * q * (c_step * (N : ℝ)) := by rw [hεD_eq]
              _ = (1 / 10 : ℝ) * c_step * (1 - ε) * q * (N : ℝ) := by ring
          rw [heq]
          have h1m : (99 / 100 : ℝ) ≤ 1 - ε := by linarith only [hε_ub']
          have ha := mul_le_mul h1m hN_min_le_N hN_min_pos.le (by linarith only [h1m])
          have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1 / 10 : ℝ) * c_step * q by positivity)
          linarith only [hb]
        exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 2) (sq_nonneg _) (by positivity)
      have hden_pos : 0 < ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) *
          ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min) ^ 2 := by positivity
      exact (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge).trans hZ_mk
    have hT2_mk' : 1536 * K * c_step ^ 3 ≤ (8 / 100 : ℝ) * ε * q :=
      hT2_mk.trans (by
        have := mul_le_mul_of_nonneg_right hε_lo hq_pos.le
        linarith only [this])
    have hbad_g' : (2 / K) * (S.card : ℝ) * (Δ : ℝ) ≤ (1 / 100 : ℝ) * ε * q * (N : ℝ) := by
      have hSc : (S.card : ℝ) ≤ S_init.card := by exact_mod_cast hS_le
      have h1 : (2 / K) * (S.card : ℝ) * (Δ : ℝ) ≤ (2 / K) * (S_init.card : ℝ) * (Δ : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hSc (show 0 ≤ 2 / K by positivity)
        exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
      have h2 : c_step * r_0 * N_min ≤ ε * (N : ℝ) := mul_le_mul hε_lo hN_min_le_N hN_min_pos.le hε_pos.le
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 / 100 : ℝ) * q by positivity)
      exact (h1.trans hbad_g).trans (by linarith only [h3])
    rcases nibble_one_round_exists G rd hc_pos hc_ub hK_pos hΔ_q' hΔD' hε_ub' hεΔ1' h24Δ'
      hN_mc' hZ_mk' hT2_mk' hbad_g' hfloor' hD_pos_next
      with ⟨S_next, P_next, f_done, hS_sub, hf_mem, hf_ind, hP_sub, hf_cross, ⟨rd_next⟩⟩
    set N_next := Nat.floor ((1 - (20 / 100 : ℝ) * ε) * q * (N : ℝ))
    set D_next := Nat.floor ((1 - (64 / 100 : ℝ) * ε) * q * (D : ℝ))
    have hN_next_hi : N_next ≤ N_init := by
      have h1 : (1 - (20 / 100 : ℝ) * ε) * q * (N : ℝ) ≤ (N : ℝ) := by
        have hc1 : (1 - (20 / 100 : ℝ) * ε) * q ≤ 1 := by
          have := mul_le_mul (show 1 - (20 / 100 : ℝ) * ε ≤ 1 by linarith only [hε_pos]) hq_le1 hq_pos.le (by norm_num : (0 : ℝ) ≤ 1)
          linarith only [this]
        have := mul_le_mul_of_nonneg_right hc1 hNp.le
        linarith only [this]
      exact (Nat.floor_le_of_le h1).trans hN_hi
    have hD_next_hi : D_next ≤ D_init := by
      have h1 : (1 - (64 / 100 : ℝ) * ε) * q * (D : ℝ) ≤ (D : ℝ) := by
        have hc1 : (1 - (64 / 100 : ℝ) * ε) * q ≤ 1 := by
          have := mul_le_mul (show 1 - (64 / 100 : ℝ) * ε ≤ 1 by linarith only [hε_pos]) hq_le1 hq_pos.le (by norm_num : (0 : ℝ) ≤ 1)
          linarith only [this]
        have := mul_le_mul_of_nonneg_right hc1 hDp.le
        linarith only [this]
      exact (Nat.floor_le_of_le h1).trans hD_hi
    have hNn_lb : (1 - (21 / 100 : ℝ) * ε) * q * (N : ℝ) ≤ (N_next : ℝ) := by
      have hfl : (1 - (20 / 100 : ℝ) * ε) * q * (N : ℝ) - 1 < (N_next : ℝ) :=
        Nat.sub_one_lt_floor _
      linarith only [hfl, hfloor']
    have hN_next_pow : γ ^ (T - t) * (N_init : ℝ) ≤ (N_next : ℝ) := by
      have hge_g : γ * (N : ℝ) ≤ (1 - (21 / 100 : ℝ) * ε) * q * (N : ℝ) := by
        have h1 : 1 - (42 / 100 : ℝ) * c_step ≤ 1 - (21 / 100 : ℝ) * ε := by linarith only [hε_hi]
        dsimp [γ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hq_pos.le) hNp.le
      have hexp : T - t = (T - (t + 1)) + 1 := by omega
      calc γ ^ (T - t) * (N_init : ℝ)
          = γ * (γ ^ (T - (t + 1)) * (N_init : ℝ)) := by rw [hexp, pow_succ']; ring
        _ ≤ γ * (N : ℝ) := mul_le_mul_of_nonneg_left hN_pow hγ_pos.le
        _ ≤ (N_next : ℝ) := hge_g.trans hNn_lb
    have hrat_drop : (D_next : ℝ) / (N_next : ℝ) ≤ (D : ℝ) / (N : ℝ) - (42 / 100 : ℝ) * c_step := by
      have hDn : (D_next : ℝ) ≤ (1 - (64 / 100 : ℝ) * ε) * q * (D : ℝ) :=
        Nat.floor_le (mul_nonneg (mul_nonneg (by linarith only [hε_ub']) hq_pos.le) hDp.le)
      have hNn_pos : 0 < (1 - (21 / 100 : ℝ) * ε) * q * (N : ℝ) :=
        mul_pos (mul_pos (by linarith only [hε_ub']) hq_pos) hNp
      have hdiv_le : (D_next : ℝ) / (N_next : ℝ) ≤
          ((1 - (64 / 100 : ℝ) * ε) * q * (D : ℝ)) / ((1 - (21 / 100 : ℝ) * ε) * q * (N : ℝ)) :=
        div_le_div₀ (mul_nonneg (mul_nonneg (by linarith only [hε_ub']) hq_pos.le) hDp.le)
          hDn hNn_pos hNn_lb
      have hsimp : ((1 - (64 / 100 : ℝ) * ε) * q * (D : ℝ)) / ((1 - (21 / 100 : ℝ) * ε) * q * (N : ℝ)) =
          (D : ℝ) / (N : ℝ) - (43 / 100 : ℝ) * c_step / (1 - (21 / 100 : ℝ) * ε) := by
        have hd1 : 1 - (21 / 100 : ℝ) * ε ≠ 0 := by linarith only [hε_ub']
        have hnum : (1 - (64 / 100 : ℝ) * ε) * (D : ℝ) =
            (1 - (21 / 100 : ℝ) * ε) * (D : ℝ) - (43 / 100 : ℝ) * c_step * (N : ℝ) := by
          have hm := congrArg (fun x => (43 / 100 : ℝ) * x) hεD_eq
          linarith only [hm]
        calc ((1 - (64 / 100 : ℝ) * ε) * q * (D : ℝ)) / ((1 - (21 / 100 : ℝ) * ε) * q * (N : ℝ))
            = (((1 - (64 / 100 : ℝ) * ε) * (D : ℝ)) * q) / (((1 - (21 / 100 : ℝ) * ε) * (N : ℝ)) * q) := by ring
          _ = ((1 - (64 / 100 : ℝ) * ε) * (D : ℝ)) / ((1 - (21 / 100 : ℝ) * ε) * (N : ℝ)) :=
              mul_div_mul_right _ _ hq_pos.ne'
          _ = ((1 - (21 / 100 : ℝ) * ε) * (D : ℝ) - (43 / 100 : ℝ) * c_step * (N : ℝ)) /
                ((1 - (21 / 100 : ℝ) * ε) * (N : ℝ)) := by rw [hnum]
          _ = ((1 - (21 / 100 : ℝ) * ε) * (D : ℝ)) / ((1 - (21 / 100 : ℝ) * ε) * (N : ℝ)) -
                (((43 / 100 : ℝ) * c_step) * (N : ℝ)) / ((1 - (21 / 100 : ℝ) * ε) * (N : ℝ)) := by
              rw [sub_div]
          _ = (D : ℝ) / (N : ℝ) - (43 / 100 : ℝ) * c_step / (1 - (21 / 100 : ℝ) * ε) := by
              rw [mul_div_mul_left _ _ hd1, mul_div_mul_right _ _ hNp.ne']
      have hdrop : (42 / 100 : ℝ) * c_step ≤ (43 / 100 : ℝ) * c_step / (1 - (21 / 100 : ℝ) * ε) := by
        have hd1 : 0 < 1 - (21 / 100 : ℝ) * ε := by linarith only [hε_ub']
        rw [le_div_iff₀ hd1]
        have h1 : (42 / 100 : ℝ) * (1 - (21 / 100 : ℝ) * ε) ≤ 43 / 100 := by linarith only [hε_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
        linarith only [h2]
      linarith only [hdiv_le, hsimp, hdrop]
    have hr0_next : r_0 ≤ (N_next : ℝ) / (D_next : ℝ) := by
      have hDn_p : (0 : ℝ) < D_next := by exact_mod_cast rd_next.hD
      have hNn_p : (0 : ℝ) < N_next := by exact_mod_cast rd_next.hN
      have hsub_nn : 0 ≤ (42 / 100 : ℝ) * c_step := by positivity
      have h1 : (D_next : ℝ) / (N_next : ℝ) ≤ (D : ℝ) / (N : ℝ) := by linarith only [hrat_drop, hsub_nn]
      rw [div_le_div_iff₀ hNn_p hNp] at h1
      rw [le_div_iff₀ hDn_p]
      have h2 : r_0 * (D : ℝ) ≤ (N : ℝ) := (le_div_iff₀ hDp).mp hr0_le
      have h3 : r_0 * (D_next : ℝ) * (N : ℝ) ≤ r_0 * (D : ℝ) * (N_next : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hr0_pos.le
        linarith only [this]
      have h4 : r_0 * (D : ℝ) * (N_next : ℝ) ≤ (N : ℝ) * (N_next : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hNn_p.le
      exact le_of_mul_le_mul_right (by linarith only [h3, h4] : (r_0 * (D_next : ℝ)) * (N : ℝ) ≤ (N_next : ℝ) * (N : ℝ)) hNp
    have hrat_next : (D_next : ℝ) / (N_next : ℝ) - (42 / 100 : ℝ) * c_step * (t : ℝ) ≤ 1 / 2 := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hrat
      linarith only [hrat, hrat_drop]
    rcases ih S_next P_next N_next D_next (by omega) rd_next
      ((Finset.card_le_card hS_sub).trans hS_le) hN_next_hi hD_next_hi hN_next_pow hr0_next hrat_next
      with ⟨f_rest, hf_rest_mem, hf_rest_ind⟩
    refine ⟨fun w => if w ∈ S_next then f_rest w else f_done w, ?_, ?_⟩
    · intro w hw
      by_cases hwn : w ∈ S_next
      · simp only [hwn, ↓reduceIte]; exact hP_sub w hwn (hf_rest_mem w hwn)
      · simp only [hwn, ↓reduceIte]; exact hf_mem w (mem_sdiff.mpr ⟨hw, hwn⟩)
    · intro w₁ hw₁ w₂ hw₂ hne
      by_cases h1 : w₁ ∈ S_next <;> by_cases h2 : w₂ ∈ S_next
      · simp only [h1, h2, ↓reduceIte]; exact hf_rest_ind w₁ h1 w₂ h2 hne
      · simp only [h1, h2, ↓reduceIte]
        exact fun hadj => hf_cross w₂ (mem_sdiff.mpr ⟨hw₂, h2⟩) w₁ h1 (f_rest w₁) (hf_rest_mem w₁ h1) hadj.symm
      · simp only [h1, h2, ↓reduceIte]
        exact hf_cross w₁ (mem_sdiff.mpr ⟨hw₁, h1⟩) w₂ h2 (f_rest w₂) (hf_rest_mem w₂ h2)
      · simp only [h1, h2, ↓reduceIte]
        exact hf_ind w₁ (mem_sdiff.mpr ⟨hw₁, h1⟩) w₂ (mem_sdiff.mpr ⟨hw₂, h2⟩) hne

end Erdos811.LocallySparseNibble
