import Erdos811.Orbits7
import Erdos811.FastKernel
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

/-! ### Section 0: Small `Pat5Tree` Chunk Helper -/

def pat5TreeToList : Pat5Tree → List Pat5
  | .leaf => []
  | .node k l r => k :: (pat5TreeToList l ++ pat5TreeToList r)

private lemma pat5Tree_all_eq_toList_all (t : Pat5Tree) (f : Pat5 → Bool) :
    t.all f = (pat5TreeToList t).all f := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr =>
      simp [Pat5Tree.all, pat5TreeToList, ihl, ihr, List.all_append, Bool.and_assoc]

private lemma list_all_drop_step {α : Type*} {f : α → Bool} (n k : ℕ) (l : List α)
    (h1 : ((l.drop n).take k).all f = true) (h2 : (l.drop (n + k)).all f = true) :
    (l.drop n).all f = true := by
  rw [← List.take_append_drop k (l.drop n), List.all_append, h1, List.drop_drop, h2]; rfl

private lemma list_all_drop_end {α : Type*} {f : α → Bool} (n : ℕ) (l : List α)
    (hle : l.length ≤ n) : (l.drop n).all f = true := by
  rw [List.drop_eq_nil_of_le hle]; rfl

lemma pat5Tree_all_of_chunks32 (t : Pat5Tree) (f : Pat5 → Bool)
    (h0 : (((pat5TreeToList t).drop 0).take 32).all f = true)
    (h1 : (((pat5TreeToList t).drop 32).take 32).all f = true)
    (h2 : (((pat5TreeToList t).drop 64).take 32).all f = true)
    (h3 : (((pat5TreeToList t).drop 96).take 32).all f = true)
    (h4 : (((pat5TreeToList t).drop 128).take 32).all f = true)
    (h5 : (((pat5TreeToList t).drop 160).take 32).all f = true)
    (h6 : (((pat5TreeToList t).drop 192).take 32).all f = true)
    (h7 : (((pat5TreeToList t).drop 224).take 32).all f = true)
    (h8 : (((pat5TreeToList t).drop 256).take 32).all f = true)
    (h9 : (((pat5TreeToList t).drop 288).take 32).all f = true)
    (hend : (pat5TreeToList t).length ≤ 320) : t.all f = true := by
  rw [pat5Tree_all_eq_toList_all]
  let l := pat5TreeToList t
  have d10 : (l.drop 320).all f = true := list_all_drop_end 320 l hend
  have d9 := list_all_drop_step 288 32 l h9 d10
  have d8 := list_all_drop_step 256 32 l h8 d9
  have d7 := list_all_drop_step 224 32 l h7 d8
  have d6 := list_all_drop_step 192 32 l h6 d7
  have d5 := list_all_drop_step 160 32 l h5 d6
  have d4 := list_all_drop_step 128 32 l h4 d5
  have d3 := list_all_drop_step 96 32 l h3 d4
  have d2 := list_all_drop_step 64 32 l h2 d3
  have d1 := list_all_drop_step 32 32 l h1 d2
  have d0 := list_all_drop_step 0 32 l h0 d1
  simpa [l] using d0

/-! ### Section 1: Fast `K_4` Detector & Pigeonhole Completeness into `orbitsTree7` -/

private def patHasK4At (p : Pat5) (a b c d : Fin 5) : Bool :=
  let e0 := p.edge a b
  let e1 := p.edge a c
  let e2 := p.edge a d
  let e3 := p.edge b c
  let e4 := p.edge b d
  let e5 := p.edge c d
  e0 != e1 && e0 != e2 && e0 != e3 && e0 != e4 && e0 != e5 &&
  e1 != e2 && e1 != e3 && e1 != e4 && e1 != e5 &&
  e2 != e3 && e2 != e4 && e2 != e5 &&
  e3 != e4 && e3 != e5 &&
  e4 != e5

def patHasK4Fast (p : Pat5) : Bool :=
  patHasK4At p 1 2 3 4 ||
  patHasK4At p 0 2 3 4 ||
  patHasK4At p 0 1 3 4 ||
  patHasK4At p 0 1 2 4 ||
  patHasK4At p 0 1 2 3

private lemma patHasK4At_sound {p : Pat5} {a b c d : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hat : patHasK4At p a b c d = true) : p.HasRainbow graphK4 := by
  unfold patHasK4At at hat
  simp only [Bool.and_eq_true, bne_iff_ne] at hat
  rcases hat with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
  let f : Fin 4 → Fin 5 | 0 => a | 1 => b | 2 => c | 3 => d
  have hf_inj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first | rfl | exact hab hij | exact hab hij.symm | exact hac hij | exact hac hij.symm |
              exact had hij | exact had hij.symm | exact hbc hij | exact hbc hij.symm |
              exact hbd hij | exact hbd hij.symm | exact hcd hij | exact hcd hij.symm
  let colOf : Fin 6 → ℕ
    | 0 => p.edge a b | 1 => p.edge a c | 2 => p.edge a d
    | 3 => p.edge b c | 4 => p.edge b d | 5 => p.edge c d
  let eid : Fin 4 → Fin 4 → Fin 6
    | 0, 1 | 1, 0 => 0
    | 0, 2 | 2, 0 => 1
    | 0, 3 | 3, 0 => 2
    | 1, 2 | 2, 1 => 3
    | 1, 3 | 3, 1 => 4
    | 2, 3 | 3, 2 => 5
    | _, _ => 0
  have he_eq : ∀ u v : Fin 4, graphK4.Adj u v → p.edge (f u) (f v) = colOf (eid u v) := by
    intro u v hA
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd hA (by decide)
      | (change p.edge _ _ = p.edge _ _; first | rfl | exact Pat5.edge_symm p _ _)
  have hcol_inj : Function.Injective colOf := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [colOf] at hij <;>
      first
      | rfl
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h04 | exact absurd hij.symm h04
      | exact absurd hij h05 | exact absurd hij.symm h05
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h15 | exact absurd hij.symm h15
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h25 | exact absurd hij.symm h25
      | exact absurd hij h34 | exact absurd hij.symm h34
      | exact absurd hij h35 | exact absurd hij.symm h35
      | exact absurd hij h45 | exact absurd hij.symm h45
  have heid_inj : ∀ u1 v1 u2 v2 : Fin 4, graphK4.Adj u1 v1 → graphK4.Adj u2 v2 →
      eid u1 v1 = eid u2 v2 → s(u1, v1) = s(u2, v2) := by
    intro u1 v1 u2 v2 h1 h2 he
    have hne1 : u1 ≠ v1 := graphK4.ne_of_adj h1
    have hne2 : u2 ≠ v2 := graphK4.ne_of_adj h2
    fin_cases u1 <;> fin_cases v1 <;> try exact (hne1 rfl).elim
    all_goals fin_cases u2 <;> fin_cases v2 <;> try exact (hne2 rfl).elim
    all_goals first | exact absurd he (by decide) | simp [Sym2.eq_swap]
  refine ⟨⟨f, hf_inj⟩, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
  dsimp only [Function.Embedding.coeFn_mk] at hc
  rw [he_eq u1 v1 h1, he_eq u2 v2 h2] at hc
  exact heid_inj u1 v1 u2 v2 h1 h2 (hcol_inj hc)

lemma patHasK4Fast_sound {p : Pat5} (h : patHasK4Fast p = true) :
    p.HasRainbow graphK4 := by
  unfold patHasK4Fast at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact patHasK4At_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact patHasK4At_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact patHasK4At_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact patHasK4At_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact patHasK4At_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h

private lemma patHasK4At_of_pair_ne {p : Pat5} {a b c d : Fin 5}
    (hne : ∀ u1 v1 u2 v2 : Fin 5,
      (u1 = a ∨ u1 = b ∨ u1 = c ∨ u1 = d) →
      (v1 = a ∨ v1 = b ∨ v1 = c ∨ v1 = d) →
      (u2 = a ∨ u2 = b ∨ u2 = c ∨ u2 = d) →
      (v2 = a ∨ v2 = b ∨ v2 = c ∨ v2 = d) →
      u1 ≠ v1 → u2 ≠ v2 → (u1, v1) ≠ (u2, v2) → (u1, v1) ≠ (v2, u2) →
      p.edge u1 v1 ≠ p.edge u2 v2)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    patHasK4At p a b c d = true := by
  unfold patHasK4At
  simp only [Bool.and_eq_true, bne_iff_ne]
  have g01 : p.edge a b ≠ p.edge a c := hne a b a c (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hab hac (fun h => hbc (Prod.mk.inj h).2) (fun h => hac (Prod.mk.inj h).1)
  have g02 : p.edge a b ≠ p.edge a d := hne a b a d (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) hab had (fun h => hbd (Prod.mk.inj h).2) (fun h => had (Prod.mk.inj h).1)
  have g03 : p.edge a b ≠ p.edge b c := hne a b b c (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) hab hbc (fun h => hab (Prod.mk.inj h).1) (fun h => hac (Prod.mk.inj h).1)
  have g04 : p.edge a b ≠ p.edge b d := hne a b b d (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hab hbd (fun h => hab (Prod.mk.inj h).1) (fun h => had (Prod.mk.inj h).1)
  have g05 : p.edge a b ≠ p.edge c d := hne a b c d (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hab hcd (fun h => hac (Prod.mk.inj h).1) (fun h => had (Prod.mk.inj h).1)
  have g12 : p.edge a c ≠ p.edge a d := hne a c a d (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) hac had (fun h => hcd (Prod.mk.inj h).2) (fun h => had (Prod.mk.inj h).1)
  have g13 : p.edge a c ≠ p.edge b c := hne a c b c (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) hac hbc (fun h => hab (Prod.mk.inj h).1) (fun h => hbc (Prod.mk.inj h).2.symm)
  have g14 : p.edge a c ≠ p.edge b d := hne a c b d (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hac hbd (fun h => hab (Prod.mk.inj h).1) (fun h => had (Prod.mk.inj h).1)
  have g15 : p.edge a c ≠ p.edge c d := hne a c c d (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hac hcd (fun h => hac (Prod.mk.inj h).1) (fun h => had (Prod.mk.inj h).1)
  have g23 : p.edge a d ≠ p.edge b c := hne a d b c (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) had hbc (fun h => hab (Prod.mk.inj h).1) (fun h => hac (Prod.mk.inj h).1)
  have g24 : p.edge a d ≠ p.edge b d := hne a d b d (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) had hbd (fun h => hab (Prod.mk.inj h).1) (fun h => hbd (Prod.mk.inj h).2.symm)
  have g25 : p.edge a d ≠ p.edge c d := hne a d c d (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) had hcd (fun h => hac (Prod.mk.inj h).1) (fun h => hcd (Prod.mk.inj h).2.symm)
  have g34 : p.edge b c ≠ p.edge b d := hne b c b d (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hbc hbd (fun h => hcd (Prod.mk.inj h).2) (fun h => hbd (Prod.mk.inj h).1)
  have g35 : p.edge b c ≠ p.edge c d := hne b c c d (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hbc hcd (fun h => hbc (Prod.mk.inj h).1) (fun h => hbd (Prod.mk.inj h).1)
  have g45 : p.edge b d ≠ p.edge c d := hne b d c d (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hbd hcd (fun h => hbc (Prod.mk.inj h).1) (fun h => hcd (Prod.mk.inj h).2.symm)
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g01, g02⟩, g03⟩, g04⟩, g05⟩, g12⟩, g13⟩, g14⟩, g15⟩, g23⟩, g24⟩, g25⟩, g34⟩, g35⟩, g45⟩

lemma patHasK4Fast_complete {p : Pat5} (h : p.HasRainbow graphK4) :
    patHasK4Fast p = true := by
  rcases h with ⟨f, hrf⟩
  have hex_miss : ∃ x : Fin 5, x ≠ f 0 ∧ x ≠ f 1 ∧ x ≠ f 2 ∧ x ≠ f 3 := by
    have hsub : (Finset.univ.image f).card = 4 := by
      rw [Finset.card_image_of_injective _ f.injective]; simp
    have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (Fin 5)).card := by simp [hsub]
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨x, _, hx⟩
    refine ⟨x, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> exact hx (heq ▸ mem_image_of_mem f (mem_univ _))
  rcases hex_miss with ⟨x, hx0, hx1, hx2, hx3⟩
  have hset_eq : ({f 0, f 1, f 2, f 3} : Finset (Fin 5)) = Finset.univ.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [mem_erase, mem_univ, and_true]; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hx0.symm
      · exact hx1.symm
      · exact hx2.symm
      · exact hx3.symm
    · have hnd : ({f 0, f 1, f 2, f 3} : Finset (Fin 5)).card = 4 := by
        have : ({f 0, f 1, f 2, f 3} : Finset (Fin 5)) = Finset.univ.image f := by
          ext z; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        rw [this, Finset.card_image_of_injective _ f.injective]; simp
      rw [Finset.card_erase_of_mem (mem_univ x), hnd]; simp
  have hne_of_not_x : ∀ u1 v1 u2 v2 : Fin 5, u1 ≠ x → v1 ≠ x → u2 ≠ x → v2 ≠ x →
      u1 ≠ v1 → u2 ≠ v2 → (u1, v1) ≠ (u2, v2) → (u1, v1) ≠ (v2, u2) →
      p.edge u1 v1 ≠ p.edge u2 v2 := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 h1 h2 hn1 hn2 hc
    have hmem : ∀ z : Fin 5, z ≠ x → ∃ i : Fin 4, f i = z := fun z hz => by
      have hm : z ∈ ({f 0, f 1, f 2, f 3} : Finset (Fin 5)) := by
        rw [hset_eq]; exact mem_erase.mpr ⟨hz, mem_univ z⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    rcases hmem u1 hu1 with ⟨i1, rfl⟩
    rcases hmem v1 hv1 with ⟨j1, rfl⟩
    rcases hmem u2 hu2 with ⟨i2, rfl⟩
    rcases hmem v2 hv2 with ⟨j2, rfl⟩
    have hk4_adj : ∀ a b : Fin 4, a ≠ b → graphK4.Adj a b := by decide
    have ha1 : graphK4.Adj i1 j1 := hk4_adj i1 j1 (fun he => h1 (congrArg f he))
    have ha2 : graphK4.Adj i2 j2 := hk4_adj i2 j2 (fun he => h2 (congrArg f he))
    have hs := hrf ha1 ha2 hc
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn1 rfl
    · exact hn2 rfl
  have hperm_at : ∀ a b c d : Fin 5,
      a ≠ x → b ≠ x → c ≠ x → d ≠ x →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      patHasK4At p a b c d = true := fun a b c d hax hbx hcx hdx hab hac had hbc hbd hcd =>
    patHasK4At_of_pair_ne (fun u1 v1 u2 v2 hu1 hv1 hu2 hv2 =>
      hne_of_not_x u1 v1 u2 v2
        (by rcases hu1 with rfl|rfl|rfl|rfl <;> assumption)
        (by rcases hv1 with rfl|rfl|rfl|rfl <;> assumption)
        (by rcases hu2 with rfl|rfl|rfl|rfl <;> assumption)
        (by rcases hv2 with rfl|rfl|rfl|rfl <;> assumption))
      hab hac had hbc hbd hcd
  unfold patHasK4Fast; simp only [Bool.or_eq_true]
  fin_cases x
  · left; left; left; left; exact hperm_at 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · left; left; left; right; exact hperm_at 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · left; left; right; exact hperm_at 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · left; right; exact hperm_at 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · right; exact hperm_at 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma k4_hit_false {p : Pat5} (hno : patHasK4Fast p = false)
    (E : Finset (Fin 5 × Fin 5))
    (hE_def : E = Finset.univ.filter (fun e => e.1.val < e.2.val))
    (x : Fin 5)
    (hx : ∀ e1 ∈ E, ∀ e2 ∈ E, e1 ≠ e2 → p.edge e1.1 e1.2 = p.edge e2.1 e2.2 →
      (e1.1 = x ∨ e1.2 = x ∨ e2.1 = x ∨ e2.2 = x)) : False := by
  have hne : ∀ u1 v1 u2 v2 : Fin 5, u1 ≠ x → v1 ≠ x → u2 ≠ x → v2 ≠ x →
      u1 ≠ v1 → u2 ≠ v2 → (u1, v1) ≠ (u2, v2) → (u1, v1) ≠ (v2, u2) →
      p.edge u1 v1 ≠ p.edge u2 v2 := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 h1 h2 hneq1 hneq2 heq
    let o1 : Fin 5 × Fin 5 := if u1.val < v1.val then (u1, v1) else (v1, u1)
    let o2 : Fin 5 × Fin 5 := if u2.val < v2.val then (u2, v2) else (v2, u2)
    have ho1 : o1 ∈ E := by
      rw [hE_def]; dsimp only [o1]
      by_cases h : u1.val < v1.val
      · simp only [h, ↓reduceIte, mem_filter, mem_univ, true_and]
      · simp only [h, ↓reduceIte, mem_filter, mem_univ, true_and]
        have : u1.val ≠ v1.val := fun hv => h1 (Fin.ext hv); omega
    have ho2 : o2 ∈ E := by
      rw [hE_def]; dsimp only [o2]
      by_cases h : u2.val < v2.val
      · simp only [h, ↓reduceIte, mem_filter, mem_univ, true_and]
      · simp only [h, ↓reduceIte, mem_filter, mem_univ, true_and]
        have : u2.val ≠ v2.val := fun hv => h2 (Fin.ext hv); omega
    have ho1e : p.edge o1.1 o1.2 = p.edge u1 v1 := by
      dsimp only [o1]; split_ifs <;> first | rfl | exact Pat5.edge_symm p _ _
    have ho2e : p.edge o2.1 o2.2 = p.edge u2 v2 := by
      dsimp only [o2]; split_ifs <;> first | rfl | exact Pat5.edge_symm p _ _
    have hone : o1 ≠ o2 := by
      dsimp only [o1, o2]; split_ifs <;> intro h
      · exact hneq1 h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hneq2 rfl
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hneq2 rfl
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hneq1 rfl
    have hbad := hx o1 ho1 o2 ho2 hone (by rw [ho1e, ho2e, heq])
    have hor1 : o1.1 = u1 ∧ o1.2 = v1 ∨ o1.1 = v1 ∧ o1.2 = u1 := by
      dsimp only [o1]; split_ifs <;> simp
    have hor2 : o2.1 = u2 ∧ o2.2 = v2 ∨ o2.1 = v2 ∧ o2.2 = u2 := by
      dsimp only [o2]; split_ifs <;> simp
    rcases hor1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hor2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rw [a1, b1, a2, b2] at hbad <;>
      rcases hbad with h | h | h | h
    all_goals first
      | exact hu1 h | exact hv1 h | exact hu2 h | exact hv2 h
  have hperm_at : ∀ a b c d : Fin 5,
      a ≠ x → b ≠ x → c ≠ x → d ≠ x →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      patHasK4At p a b c d = true := fun a b c d hax hbx hcx hdx hab hac had hbc hbd hcd =>
    patHasK4At_of_pair_ne (fun u1 v1 u2 v2 hu1 hv1 hu2 hv2 =>
      hne u1 v1 u2 v2
        (by rcases hu1 with rfl|rfl|rfl|rfl <;> assumption)
        (by rcases hv1 with rfl|rfl|rfl|rfl <;> assumption)
        (by rcases hu2 with rfl|rfl|rfl|rfl <;> assumption)
        (by rcases hv2 with rfl|rfl|rfl|rfl <;> assumption))
      hab hac had hbc hbd hcd
  have ht : patHasK4Fast p = true := by
    unfold patHasK4Fast; simp only [Bool.or_eq_true]
    fin_cases x
    · left; left; left; left; exact hperm_at 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · left; left; left; right; exact hperm_at 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · left; left; right; exact hperm_at 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · left; right; exact hperm_at 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · right; exact hperm_at 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hno] at ht; cases ht

private lemma pair_verts_ge3 {e1 e2 : Fin 5 × Fin 5}
    (o1 : e1.1.val < e1.2.val) (o2 : e2.1.val < e2.2.val) (hne : e1 ≠ e2) :
    3 ≤ ({e1.1, e1.2, e2.1, e2.2} : Finset (Fin 5)).card := by
  have h1 : e1.1 ≠ e1.2 := fun h => by rw [h] at o1; omega
  have h2 : e2.1 ≠ e2.2 := fun h => by rw [h] at o2; omega
  by_contra hlt; push Not at hlt
  have heq_sub : ({e2.1, e2.2} : Finset (Fin 5)) ⊆ {e1.1, e1.2} := by
    by_contra hnotsub; rw [Finset.not_subset] at hnotsub; rcases hnotsub with ⟨w, hw, hw1⟩
    have hsub3 : (insert w {e1.1, e1.2} : Finset (Fin 5)) ⊆ {e1.1, e1.2, e2.1, e2.2} := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · rcases mem_insert.mp hw with rfl | hw'
        · simp
        · simp [mem_singleton.mp hw']
      · rcases mem_insert.mp hz' with rfl | hz''
        · simp
        · simp [mem_singleton.mp hz'']
    have h3 := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem hw1, Finset.card_pair h1] at h3; omega
  have h21 := heq_sub (mem_insert_self e2.1 _)
  have h22 := heq_sub (mem_insert_of_mem (mem_singleton_self e2.2))
  simp only [mem_insert, mem_singleton] at h21 h22
  apply hne; ext <;> rcases h21 with h21 | h21 <;> rcases h22 with h22 | h22 <;>
    first | exact congrArg Fin.val h21 | exact congrArg Fin.val h22 | (rw [h21, h22] at o2; omega)

/-- Every `K_4`-free `Pat5` uses at most 7 distinct colors across its 10 edges. -/
lemma k4Free_card_colors_le_seven {p : Pat5} (hno : patHasK4Fast p = false) :
    p.toList.toFinset.card ≤ 7 := by
  by_contra hgt
  push Not at hgt
  let E : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun e => e.1.val < e.2.val)
  have hE_card : E.card = 10 := by decide
  have hE_ne : ∀ e ∈ E, e.1 ≠ e.2 := fun e he => by
    have := (mem_filter.mp he).2; intro h; rw [h] at this; omega
  have hE_img : E.image (fun e => p.edge e.1 e.2) = p.toList.toFinset := by
    ext x
    simp only [mem_image, E, mem_filter, mem_univ, true_and, List.mem_toFinset, Pat5.toList,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [Pat5.edge]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0, 1), by decide, rfl⟩
      · exact ⟨(0, 2), by decide, rfl⟩
      · exact ⟨(0, 3), by decide, rfl⟩
      · exact ⟨(0, 4), by decide, rfl⟩
      · exact ⟨(1, 2), by decide, rfl⟩
      · exact ⟨(1, 3), by decide, rfl⟩
      · exact ⟨(1, 4), by decide, rfl⟩
      · exact ⟨(2, 3), by decide, rfl⟩
      · exact ⟨(2, 4), by decide, rfl⟩
      · exact ⟨(3, 4), by decide, rfl⟩
  let colFib (c : ℕ) := E.filter (fun e => p.edge e.1 e.2 = c)
  let C := p.toList.toFinset
  have hC_gt : 7 < C.card := hgt
  have hsum_fib : ∑ c ∈ C, (colFib c).card = 10 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun e : Fin 5 × Fin 5 => p.edge e.1 e.2)
      (s := E) (t := C) (by intro e he; dsimp only [C]; rw [← hE_img]; exact mem_image_of_mem _ he)
    simpa [colFib, hE_card] using h1.symm
  have hpos : ∀ c ∈ C, 1 ≤ (colFib c).card := by
    intro c hc; dsimp only [C] at hc; rw [← hE_img] at hc; rcases mem_image.mp hc with ⟨e, he, rfl⟩
    exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
  have hsum_exc : ∑ c ∈ C, ((colFib c).card - 1) ≤ 2 := by
    have hadd : ∑ c ∈ C, ((colFib c).card - 1) + C.card = ∑ c ∈ C, (colFib c).card := by
      have hc1 : C.card = ∑ _c ∈ C, 1 := by simp
      rw [hc1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have := hpos c hc; omega
    omega
  let badCols := C.filter (fun c => 2 ≤ (colFib c).card)
  have hmem_bad : ∀ f1 ∈ E, ∀ f2 ∈ E, f1 ≠ f2 → p.edge f1.1 f1.2 = p.edge f2.1 f2.2 →
      p.edge f1.1 f1.2 ∈ badCols := by
    intro f1 hf1 f2 hf2 hfne hfeq
    refine mem_filter.mpr ⟨by dsimp only [C]; rw [← hE_img]; exact mem_image_of_mem _ hf1, ?_⟩
    have hsub : ({f1, f2} : Finset _) ⊆ colFib (p.edge f1.1 f1.2) := by
      intro e he; rcases mem_insert.mp he with rfl | he'
      · exact mem_filter.mpr ⟨hf1, rfl⟩
      · rw [mem_singleton.mp he']; exact mem_filter.mpr ⟨hf2, hfeq.symm⟩
    calc 2 = ({f1, f2} : Finset _).card := by rw [Finset.card_pair hfne]
      _ ≤ _ := Finset.card_le_card hsub
  have hbad_cols_le : badCols.card ≤ 2 := by
    calc badCols.card = ∑ _c ∈ badCols, 1 := by simp
      _ ≤ ∑ c ∈ badCols, ((colFib c).card - 1) := Finset.sum_le_sum fun c hc => by
          have := (mem_filter.mp hc).2; omega
      _ ≤ ∑ c ∈ C, ((colFib c).card - 1) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 2 := hsum_exc
  have hbad_card : ∀ c ∈ badCols, (colFib c).card = 2 ∨ (colFib c).card = 3 := by
    intro c hc
    have hge := (mem_filter.mp hc).2
    have hle : (colFib c).card - 1 ≤ 2 :=
      le_trans (Finset.single_le_sum (f := fun x => (colFib x).card - 1)
        (fun _ _ => Nat.zero_le _) (mem_filter.mp hc).1) hsum_exc
    omega
  by_cases hbc0 : badCols.card = 0
  · refine k4_hit_false hno E rfl 0 fun f1 hf1 f2 hf2 hfne hfeq => ?_
    have hc := Finset.card_pos.mpr ⟨_, hmem_bad f1 hf1 f2 hf2 hfne hfeq⟩; omega
  · by_cases hbc1 : badCols.card = 1
    · rcases Finset.card_eq_one.mp hbc1 with ⟨c1, hc1⟩
      have hc1_mem : c1 ∈ badCols := hc1 ▸ mem_singleton_self c1
      rcases hbad_card c1 hc1_mem with hcard2 | hcard3
      · rcases Finset.card_eq_two.mp hcard2 with ⟨e1, e2, hne, hset⟩
        refine k4_hit_false hno E rfl e1.1 fun f1 hf1 f2 hf2 hfne hfeq => ?_
        have hfc : p.edge f1.1 f1.2 = c1 := by
          have hm := hmem_bad f1 hf1 f2 hf2 hfne hfeq; rw [hc1, mem_singleton] at hm; exact hm
        have hf1m : f1 ∈ ({e1, e2} : Finset _) := hset ▸ mem_filter.mpr ⟨hf1, hfc⟩
        have hf2m : f2 ∈ ({e1, e2} : Finset _) := hset ▸ mem_filter.mpr ⟨hf2, hfeq.symm.trans hfc⟩
        rcases mem_insert.mp hf1m with h1 | h1
        · rw [h1]; exact Or.inl rfl
        · rw [mem_singleton.mp h1] at hfne ⊢
          rcases mem_insert.mp hf2m with h2 | h2
          · rw [h2]; exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (mem_singleton.mp h2).symm hfne
      · rcases Finset.card_eq_three.mp hcard3 with ⟨e1, e2, e3, h12, h13, h23, hset⟩
        have he1m : e1 ∈ E := (mem_filter.mp (hset ▸ mem_insert_self e1 _)).1
        have he2m : e2 ∈ E := (mem_filter.mp (hset ▸ mem_insert_of_mem (mem_insert_self e2 _))).1
        have he3m : e3 ∈ E := (mem_filter.mp (hset ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self e3)))).1
        have hex_deg2 : ∃ x : Fin 5, 2 ≤ (({e1, e2, e3} : Finset (Fin 5 × Fin 5)).filter (fun e => e.1 = x ∨ e.2 = x)).card := by
          by_contra hno2; push Not at hno2
          have hsum_deg : ∑ x : Fin 5, (({e1, e2, e3} : Finset _).filter (fun e => e.1 = x ∨ e.2 = x)).card = 6 := by
            trans ∑ e ∈ ({e1, e2, e3} : Finset _), (Finset.univ.filter (fun x : Fin 5 => e.1 = x ∨ e.2 = x)).card
            · simp_rw [Finset.card_filter]; exact Finset.sum_comm
            · have he_card2 : ∀ e ∈ ({e1, e2, e3} : Finset _),
                  (Finset.univ.filter (fun x : Fin 5 => e.1 = x ∨ e.2 = x)).card = 2 := by
                intro e he
                have hne' : e.1 ≠ e.2 := by
                  rcases mem_insert.mp he with he1 | h
                  · rw [he1]; exact hE_ne e1 he1m
                  · rcases mem_insert.mp h with he2 | h'
                    · rw [he2]; exact hE_ne e2 he2m
                    · rw [mem_singleton.mp h']; exact hE_ne e3 he3m
                have heq : Finset.univ.filter (fun x : Fin 5 => e.1 = x ∨ e.2 = x) = {e.1, e.2} := by
                  ext z; simp [eq_comm]
                rw [heq, Finset.card_pair hne']
              rw [Finset.sum_congr rfl he_card2, Finset.sum_const, nsmul_eq_mul]
              rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
              norm_num
          have hle5 : ∑ x : Fin 5, (({e1, e2, e3} : Finset _).filter (fun e => e.1 = x ∨ e.2 = x)).card ≤ 5 := by
            calc _ ≤ ∑ _x : Fin 5, 1 := Finset.sum_le_sum fun x _ => by have := hno2 x; omega
              _ = 5 := by simp
          omega
        rcases hex_deg2 with ⟨x, hx2⟩
        refine k4_hit_false hno E rfl x fun f1 hf1 f2 hf2 hfne hfeq => ?_
        have hfc : p.edge f1.1 f1.2 = c1 := by
          have hm := hmem_bad f1 hf1 f2 hf2 hfne hfeq; rw [hc1, mem_singleton] at hm; exact hm
        have hf1m : f1 ∈ ({e1, e2, e3} : Finset _) := hset ▸ mem_filter.mpr ⟨hf1, hfc⟩
        have hf2m : f2 ∈ ({e1, e2, e3} : Finset _) := hset ▸ mem_filter.mpr ⟨hf2, hfeq.symm.trans hfc⟩
        by_contra hnohit; push Not at hnohit
        rcases hnohit with ⟨hn1, hn2, hn3, hn4⟩
        have hsub : ({e1, e2, e3} : Finset _).filter (fun e => e.1 = x ∨ e.2 = x) ⊆
            ({e1, e2, e3} : Finset _) \ {f1, f2} := by
          intro e he; rcases mem_filter.mp he with ⟨he1, he2⟩
          refine mem_sdiff.mpr ⟨he1, ?_⟩
          simp only [mem_insert, mem_singleton, not_or]
          constructor
          · intro h; subst h; rcases he2 with h | h; exact hn1 h; exact hn2 h
          · intro h; subst h; rcases he2 with h | h; exact hn3 h; exact hn4 h
        have hsub2 : ({f1, f2} : Finset _) ⊆ {e1, e2, e3} := by
          intro e he; rcases mem_insert.mp he with rfl | h'; exact hf1m; rw [mem_singleton.mp h']; exact hf2m
        have hdiff_card : (({e1, e2, e3} : Finset _) \ {f1, f2}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub2,
              Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23, Finset.card_pair hfne]
        have := Finset.card_le_card hsub; omega
    · have hbc2 : badCols.card = 2 := by omega
      rcases Finset.card_eq_two.mp hbc2 with ⟨c1, c2, h12c, hsetc⟩
      have hc1_mem : c1 ∈ badCols := hsetc ▸ mem_insert_self c1 _
      have hc2_mem : c2 ∈ badCols := hsetc ▸ mem_insert_of_mem (mem_singleton_self c2)
      have hcard_each : (colFib c1).card = 2 ∧ (colFib c2).card = 2 := by
        have hsum2 : ((colFib c1).card - 1) + ((colFib c2).card - 1) ≤ 2 := by
          have hsub_bc : badCols ⊆ C := Finset.filter_subset _ _
          have := Finset.sum_le_sum_of_subset (f := fun c => (colFib c).card - 1) hsub_bc
          rw [hsetc, Finset.sum_pair h12c] at this; omega
        have g1 := (mem_filter.mp hc1_mem).2; have g2 := (mem_filter.mp hc2_mem).2; omega
      rcases Finset.card_eq_two.mp hcard_each.1 with ⟨e1, e2, he12, hs1⟩
      rcases Finset.card_eq_two.mp hcard_each.2 with ⟨f1, f2, hf12, hs2⟩
      have he1E : e1 ∈ E := (mem_filter.mp (hs1.symm ▸ mem_insert_self e1 _)).1
      have he2E : e2 ∈ E := (mem_filter.mp (hs1.symm ▸ mem_insert_of_mem (mem_singleton_self e2))).1
      have hf1E : f1 ∈ E := (mem_filter.mp (hs2.symm ▸ mem_insert_self f1 _)).1
      have hf2E : f2 ∈ E := (mem_filter.mp (hs2.symm ▸ mem_insert_of_mem (mem_singleton_self f2))).1
      have hv1 := pair_verts_ge3 (mem_filter.mp he1E).2 (mem_filter.mp he2E).2 he12
      have hv2 := pair_verts_ge3 (mem_filter.mp hf1E).2 (mem_filter.mp hf2E).2 hf12
      have hinter : (({e1.1, e1.2, e2.1, e2.2} : Finset (Fin 5)) ∩ {f1.1, f1.2, f2.1, f2.2}).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hu := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
        have hle5 : (({e1.1, e1.2, e2.1, e2.2} : Finset (Fin 5)) ∪ {f1.1, f1.2, f2.1, f2.2}).card ≤ 5 :=
          calc _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = 5 := by simp
        omega
      rcases hinter with ⟨x, hx⟩; rw [mem_inter] at hx
      refine k4_hit_false hno E rfl x fun g1 hg1 g2 hg2 hgne hgeq => ?_
      have hgc : p.edge g1.1 g1.2 = c1 ∨ p.edge g1.1 g1.2 = c2 := by
        have hm := hmem_bad g1 hg1 g2 hg2 hgne hgeq
        rw [hsetc, mem_insert, mem_singleton] at hm; exact hm
      have hit_pair : ∀ (a b : Fin 5 × Fin 5),
          x ∈ ({a.1, a.2, b.1, b.2} : Finset (Fin 5)) →
          g1 ∈ ({a, b} : Finset _) → g2 ∈ ({a, b} : Finset _) →
          g1.1 = x ∨ g1.2 = x ∨ g2.1 = x ∨ g2.2 = x := by
        intro a b hxm h1 h2
        simp only [mem_insert, mem_singleton] at hxm h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (hgne rfl).elim
        · rcases hxm with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rcases hxm with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact (hgne rfl).elim
      rcases hgc with hc | hc
      · exact hit_pair e1 e2 hx.1 (hs1 ▸ mem_filter.mpr ⟨hg1, hc⟩) (hs1 ▸ mem_filter.mpr ⟨hg2, hgeq.symm.trans hc⟩)
      · exact hit_pair f1 f2 hx.2 (hs2 ▸ mem_filter.mpr ⟨hg1, hc⟩) (hs2 ▸ mem_filter.mpr ⟨hg2, hgeq.symm.trans hc⟩)

/-- Every element in an RGS `Pat5` with `≤ 7` distinct entries is `< 7`. -/
private lemma isRGS_valid7_of_card_le {q : Pat5} (hrgs : q.IsRGS) (hcard : q.toList.toFinset.card ≤ 7) :
    q.Valid 7 := by
  rcases hrgs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hcov : ∀ (s : Finset ℕ) (x : ℕ), (∀ k, k ∈ s ↔ k < s.card) →
      x ≤ s.card → ∀ k, k ∈ insert x s ↔ k < (insert x s).card := by
    intro s x hs hx k
    by_cases hmem : x ∈ s
    · rw [Finset.insert_eq_of_mem hmem]; exact hs k
    · have hx_eq : x = s.card := by
        have := (hs x).not.mp hmem; omega
      rw [Finset.card_insert_of_notMem hmem, Finset.mem_insert, hs k]; omega
  let s0 : Finset ℕ := {q.e0}
  have c0 : ∀ k, k ∈ s0 ↔ k < s0.card := fun k => by simp [s0, h0]
  let s1 := insert q.e1 s0
  have c1 : ∀ k, k ∈ s1 ↔ k < s1.card := hcov s0 q.e1 c0 (by
    change q.e1 ≤ ({q.e0} : Finset ℕ).card; simp; exact h1)
  have hrange : ∀ (s : Finset ℕ), s ⊆ q.toList.toFinset → s.card ≤ 7 :=
    fun _ hsub => le_trans (Finset.card_le_card hsub) hcard
  have hmax_mem : ∀ (a b : ℕ), max a b = a ∨ max a b = b := fun a b => by
    by_cases h : a ≤ b <;> [exact Or.inr (max_eq_right h); exact Or.inl (max_eq_left (by omega))]
  have hstep : ∀ (s : Finset ℕ) (x m : ℕ), (∀ k, k ∈ s ↔ k < s.card) →
      m ∈ s → x ≤ m + 1 → ∀ k, k ∈ insert x s ↔ k < (insert x s).card := by
    intro s x m hs hm hx; exact hcov s x hs (by have := (hs m).mp hm; omega)
  have hm0 : 0 ∈ s0 := by simp [s0, h0]
  have hm1_0 : 0 ∈ s1 := mem_insert_of_mem hm0
  have hm1_1 : q.e1 ∈ s1 := mem_insert_self _ _
  have hm1_mx : max 0 q.e1 ∈ s1 := by rcases hmax_mem 0 q.e1 with he | he <;> rw [he] <;> assumption
  let s2 := insert q.e2 s1
  have c2 : ∀ k, k ∈ s2 ↔ k < s2.card := hstep s1 q.e2 (max 0 q.e1) c1 hm1_mx h2
  have hm2_mx : max (max 0 q.e1) q.e2 ∈ s2 := by
    rcases hmax_mem (max 0 q.e1) q.e2 with he | he <;> rw [he]
    · exact mem_insert_of_mem hm1_mx
    · exact mem_insert_self _ _
  let s3 := insert q.e3 s2
  have c3 : ∀ k, k ∈ s3 ↔ k < s3.card := hstep s2 q.e3 _ c2 hm2_mx h3
  have hm3_mx : max (max (max 0 q.e1) q.e2) q.e3 ∈ s3 := by
    rcases hmax_mem _ q.e3 with he | he <;> rw [he]
    · exact mem_insert_of_mem hm2_mx
    · exact mem_insert_self _ _
  let s4 := insert q.e4 s3
  have c4 : ∀ k, k ∈ s4 ↔ k < s4.card := hstep s3 q.e4 _ c3 hm3_mx h4
  have hm4_mx : max (max (max (max 0 q.e1) q.e2) q.e3) q.e4 ∈ s4 := by
    rcases hmax_mem _ q.e4 with he | he <;> rw [he]
    · exact mem_insert_of_mem hm3_mx
    · exact mem_insert_self _ _
  let s5 := insert q.e5 s4
  have c5 : ∀ k, k ∈ s5 ↔ k < s5.card := hstep s4 q.e5 _ c4 hm4_mx h5
  have hm5_mx : max (max (max (max (max 0 q.e1) q.e2) q.e3) q.e4) q.e5 ∈ s5 := by
    rcases hmax_mem _ q.e5 with he | he <;> rw [he]
    · exact mem_insert_of_mem hm4_mx
    · exact mem_insert_self _ _
  let s6 := insert q.e6 s5
  have c6 : ∀ k, k ∈ s6 ↔ k < s6.card := hstep s5 q.e6 _ c5 hm5_mx h6
  have hm6_mx : max (max (max (max (max (max 0 q.e1) q.e2) q.e3) q.e4) q.e5) q.e6 ∈ s6 := by
    rcases hmax_mem _ q.e6 with he | he <;> rw [he]
    · exact mem_insert_of_mem hm5_mx
    · exact mem_insert_self _ _
  let s7 := insert q.e7 s6
  have c7 : ∀ k, k ∈ s7 ↔ k < s7.card := hstep s6 q.e7 _ c6 hm6_mx h7
  have hm7_mx : max (max (max (max (max (max (max 0 q.e1) q.e2) q.e3) q.e4) q.e5) q.e6) q.e7 ∈ s7 := by
    rcases hmax_mem _ q.e7 with he | he <;> rw [he]
    · exact mem_insert_of_mem hm6_mx
    · exact mem_insert_self _ _
  let s8 := insert q.e8 s7
  have c8 : ∀ k, k ∈ s8 ↔ k < s8.card := hstep s7 q.e8 _ c7 hm7_mx h8
  have hm8_mx : max (max (max (max (max (max (max (max 0 q.e1) q.e2) q.e3) q.e4) q.e5) q.e6) q.e7) q.e8 ∈ s8 := by
    rcases hmax_mem _ q.e8 with he | he <;> rw [he]
    · exact mem_insert_of_mem hm7_mx
    · exact mem_insert_self _ _
  let s9 := insert q.e9 s8
  have c9 : ∀ k, k ∈ s9 ↔ k < s9.card := hstep s8 q.e9 _ c8 hm8_mx h9
  have hsub9 : s9 ⊆ q.toList.toFinset := by
    intro z hz
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, mem_insert, mem_singleton] at hz
    simp only [List.mem_toFinset, Pat5.toList, List.mem_cons, List.not_mem_nil, or_false]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hlt7 : ∀ z ∈ s9, z < 7 := fun z hz => lt_of_lt_of_le ((c9 z).mp hz) (hrange s9 hsub9)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact hlt7 _ (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0])

/-- Canonicalize any `K_4`-free `Pat5` with colors `< m` (`m ≥ 7`) directly into `orbitsTree7`. -/
lemma k4Free_exists_canon7 {m : ℕ} {p : Pat5} (hp : p.Valid m)
    (hno : patHasK4Fast p = false) :
    ∃ (π : Equiv.Perm (Fin 5)) (σ : Equiv.Perm (Fin m)),
      let q := (permPat5 π p).map (permFun σ)
      q.Valid 7 ∧ orbitsTree7.Mem q := by
  rcases exists_canon5 p hp with ⟨π, σ, _, hrgs, hmin⟩
  refine ⟨π, σ, ?_⟩
  let q := (permPat5 π p).map (permFun σ)
  have hq_no : patHasK4Fast q = false := by
    by_contra h
    have ht : patHasK4Fast q = true := by cases h1 : patHasK4Fast q <;> simp_all
    have hrp := Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) (patHasK4Fast_sound ht))
    have hback := patHasK4Fast_complete hrp
    rw [hno] at hback; cases hback
  have hq_val7 : q.Valid 7 := isRGS_valid7_of_card_le hrgs (k4Free_card_colors_le_seven hq_no)
  exact ⟨hq_val7, mem_of_checkRGSWitness orbits7_complete q hq_val7 hrgs hmin⟩

/-! ### Section 2: Generic 5-Value `rain5` Evaluator, Invariance, and Pure-Kernel PSD -/

structure Vec5 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α

def Vec5.get {α : Type} (v : Vec5 α) : ℕ → α
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | _ => v.v4

abbrev Pack5 := Vec5 (Vec5 (Vec5 (ℤ × List ℤ)))

def dotW : List ℤ → List ℤ → List ℤ → ℤ
  | w :: ws, x :: xs, y :: ys =>
    if x == 0 || y == 0 then dotW ws xs ys else w * x * y + dotW ws xs ys
  | _, _, _ => 0

def diagW : List ℤ → List ℤ → ℤ
  | w :: ws, x :: xs =>
    if x == 0 then diagW ws xs else w * x * x + diagW ws xs
  | _, _ => 0

private def cellWf (ws : List ℤ) (c : ℤ × List ℤ) : Bool :=
  (c.2.isEmpty && c.1 == 0) || (c.2.length == ws.length && c.1 == diagW ws c.2)

private def rowWf (ws : List ℤ) (r : Vec5 (ℤ × List ℤ)) : Bool :=
  cellWf ws r.v0 && cellWf ws r.v1 && cellWf ws r.v2 && cellWf ws r.v3 && cellWf ws r.v4

private def matWf (ws : List ℤ) (mt : Vec5 (Vec5 (ℤ × List ℤ))) : Bool :=
  rowWf ws mt.v0 && rowWf ws mt.v1 && rowWf ws mt.v2 && rowWf ws mt.v3 && rowWf ws mt.v4

def packWf (ws : List ℤ) (pack : Pack5) : Bool :=
  matWf ws pack.v0 && matWf ws pack.v1 && matWf ws pack.v2 && matWf ws pack.v3 && matWf ws pack.v4

def cutValAt (pack : Pack5) (k : ℕ) (a b d : ℕ) : ℤ :=
  (((pack.get a).get b).get d).2.getD k 0

def idx5 (c01 c02 c12 cs x : ℕ) : ℕ :=
  if x == c01 then 0
  else if x == c02 then 1
  else if x == c12 then 2
  else if x == cs then 3
  else 4

private lemma idx5_inj {f : ℕ → ℕ} (hf : Function.Injective f) (c01 c02 c12 cs x : ℕ) :
    idx5 (f c01) (f c02) (f c12) (f cs) (f x) = idx5 c01 c02 c12 cs x := by
  unfold idx5
  have h1 : (f x == f c01) = (x == c01) := by by_cases h : x = c01 <;> simp [h, hf.ne]
  have h2 : (f x == f c02) = (x == c02) := by by_cases h : x = c02 <;> simp [h, hf.ne]
  have h3 : (f x == f c12) = (x == c12) := by by_cases h : x = c12 <;> simp [h, hf.ne]
  have h4 : (f x == f cs) = (x == cs) := by by_cases h : x = cs <;> simp [h, hf.ne]
  rw [h1, h2, h3, h4]

private lemma dotW_eq_sum (ws xs ys : List ℤ) :
    dotW ws xs ys = ∑ k ∈ Finset.range ws.length, ws.getD k 0 * xs.getD k 0 * ys.getD k 0 := by
  induction ws generalizing xs ys with
  | nil => simp [dotW]
  | cons w ws ih =>
    cases xs with
    | nil => simp [dotW]
    | cons x xs =>
      cases ys with
      | nil => simp [dotW]
      | cons y ys =>
        simp only [dotW, List.length_cons]
        rw [Finset.sum_range_succ', add_comm]
        by_cases hxy : (x == 0 || y == 0) = true
        · rw [if_pos hxy, ih xs ys]
          simp only [Bool.or_eq_true, beq_iff_eq] at hxy
          rcases hxy with rfl | rfl <;> simp
        · rw [if_neg hxy, ih xs ys]; simp

private lemma diagW_eq_sum (ws xs : List ℤ) :
    diagW ws xs = ∑ k ∈ Finset.range ws.length, ws.getD k 0 * (xs.getD k 0) ^ 2 := by
  induction ws generalizing xs with
  | nil => simp [diagW]
  | cons w ws ih =>
    cases xs with
    | nil => simp [diagW]
    | cons x xs =>
      simp only [diagW, List.length_cons]
      rw [Finset.sum_range_succ', add_comm]
      by_cases hx : (x == 0) = true
      · rw [if_pos hx, ih xs]
        simp only [beq_iff_eq] at hx; subst hx; simp
      · rw [if_neg hx, ih xs]; simp [sq, mul_assoc]

private lemma vec5_get_true {α : Type} {v : Vec5 α} {P : α → Bool}
    (h0 : P v.v0 = true) (h1 : P v.v1 = true) (h2 : P v.v2 = true)
    (h3 : P v.v3 = true) (h4 : P v.v4 = true) (i : ℕ) : P (v.get i) = true := by
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => exact h4

private lemma packWf_cell {ws : List ℤ} {pack : Pack5} (h : packWf ws pack = true) (a b d : ℕ) :
    cellWf ws (((pack.get a).get b).get d) = true := by
  unfold packWf at h; simp only [Bool.and_eq_true] at h
  have hm : matWf ws (pack.get a) = true :=
    vec5_get_true h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 a
  unfold matWf at hm; simp only [Bool.and_eq_true] at hm
  have hr : rowWf ws ((pack.get a).get b) = true :=
    vec5_get_true hm.1.1.1.1 hm.1.1.1.2 hm.1.1.2 hm.1.2 hm.2 b
  unfold rowWf at hr; simp only [Bool.and_eq_true] at hr
  exact vec5_get_true hr.1.1.1.1 hr.1.1.1.2 hr.1.1.2 hr.1.2 hr.2 d

private lemma cell_fst_eq {ws : List ℤ} {c : ℤ × List ℤ} (h : cellWf ws c = true) :
    c.1 = ∑ k ∈ Finset.range ws.length, ws.getD k 0 * (c.2.getD k 0) ^ 2 := by
  unfold cellWf at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨he, h1⟩ | ⟨_, h1⟩
  · simp [he, h1]
  · rw [h1, diagW_eq_sum]

def cellDot (ws : List ℤ) (c1 c2 : ℤ × List ℤ) : ℤ × ℤ :=
  match c1, c2 with
  | (d1v, l1), (d2v, l2) =>
    match l1, l2 with
    | [], _ => (0, d2v)
    | _, [] => (0, d1v)
    | _, _  => (2 * dotW ws l1 l2, d1v + d2v)

private lemma cell_dot_eq {ws : List ℤ} {c1 c2 : ℤ × List ℤ}
    (h1 : cellWf ws c1 = true) (h2 : cellWf ws c2 = true) :
    cellDot ws c1 c2 =
    (∑ k ∈ Finset.range ws.length, ws.getD k 0 * (2 * (c1.2.getD k 0 * c2.2.getD k 0)),
     ∑ k ∈ Finset.range ws.length, ws.getD k 0 * ((c1.2.getD k 0) ^ 2 + (c2.2.getD k 0) ^ 2)) := by
  have hd1 := cell_fst_eq h1
  have hd2 := cell_fst_eq h2
  rcases c1 with ⟨d1v, l1⟩; rcases c2 with ⟨d2v, l2⟩
  dsimp only [cellDot] at hd1 hd2 ⊢
  cases l1 with
  | nil =>
    exact Prod.ext (by simp) (by simp [hd2])
  | cons a as =>
    cases l2 with
    | nil =>
      exact Prod.ext (by simp) (by simp [hd1])
    | cons b bs =>
      refine Prod.ext ?_ ?_
      · dsimp only; rw [dotW_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · dsimp only; rw [hd1, hd2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring

def rain5PairSum (ws : List ℤ) (pack : Pack5) (c01 c02 c12 a1 b1 d1 a2 b2 d2 cs : ℕ) : ℤ × ℤ :=
  cellDot ws
    (((pack.get (idx5 c01 c02 c12 cs a1)).get (idx5 c01 c02 c12 cs b1)).get (idx5 c01 c02 c12 cs d1))
    (((pack.get (idx5 c01 c02 c12 cs a2)).get (idx5 c01 c02 c12 cs b2)).get (idx5 c01 c02 c12 cs d2))

private lemma rain5PairSum_eq {ws : List ℤ} {pack : Pack5} (hpwf : packWf ws pack = true)
    (c01 c02 c12 a1 b1 d1 a2 b2 d2 cs : ℕ) :
    rain5PairSum ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 cs =
    (∑ k ∈ Finset.range ws.length, ws.getD k 0 *
      (2 * (cutValAt pack k (idx5 c01 c02 c12 cs a1) (idx5 c01 c02 c12 cs b1) (idx5 c01 c02 c12 cs d1) *
            cutValAt pack k (idx5 c01 c02 c12 cs a2) (idx5 c01 c02 c12 cs b2) (idx5 c01 c02 c12 cs d2))),
     ∑ k ∈ Finset.range ws.length, ws.getD k 0 *
      ((cutValAt pack k (idx5 c01 c02 c12 cs a1) (idx5 c01 c02 c12 cs b1) (idx5 c01 c02 c12 cs d1)) ^ 2 +
       (cutValAt pack k (idx5 c01 c02 c12 cs a2) (idx5 c01 c02 c12 cs b2) (idx5 c01 c02 c12 cs d2)) ^ 2)) :=
  cell_dot_eq (packWf_cell hpwf _ _ _) (packWf_cell hpwf _ _ _)

private def isUsed (cs a1 b1 d1 a2 b2 d2 : ℕ) : Bool :=
  cs == a1 || cs == b1 || cs == d1 || cs == a2 || cs == b2 || cs == d2

private def rain5CSLoop (ws : List ℤ) (pack : Pack5)
    (c01 c02 c12 a1 b1 d1 a2 b2 d2 : ℕ) : List ℕ → ℤ → ℤ → ℕ → ℤ × ℤ
  | [], s, d, rem =>
    match rain5PairSum ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 7 with
    | (ds, dd) => (s + Int.ofNat rem * ds, d + Int.ofNat rem * dd)
  | cs :: rest, s, d, rem =>
    if cs == c01 || cs == c02 || cs == c12 then
      rain5CSLoop ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 rest s d rem
    else if isUsed cs a1 b1 d1 a2 b2 d2 then
      match rain5PairSum ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 cs with
      | (ps, pd) => rain5CSLoop ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 rest (s + ps) (d + pd) (rem - 1)
    else
      rain5CSLoop ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 rest s d rem

private lemma rain5CSLoop_eq (ws : List ℤ) (pack : Pack5)
    (c01 c02 c12 a1 b1 d1 a2 b2 d2 : ℕ) (l : List ℕ) (s d : ℤ) (rem : ℕ) :
    let P (cs : ℕ) : Bool := !(cs == c01 || cs == c02 || cs == c12) && isUsed cs a1 b1 d1 a2 b2 d2
    let f (cs : ℕ) := rain5PairSum ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 cs
    rain5CSLoop ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 l s d rem =
    (s + ((l.filter P).map (fun x => (f x).1)).sum + Int.ofNat (rem - (l.filter P).length) * (f 7).1,
     d + ((l.filter P).map (fun x => (f x).2)).sum + Int.ofNat (rem - (l.filter P).length) * (f 7).2) := by
  dsimp only
  induction l generalizing s d rem with
  | nil =>
    simp only [rain5CSLoop, List.filter_nil, List.map_nil, List.sum_nil, List.length_nil,
      Nat.sub_zero, add_zero]
  | cons x xs ih =>
    simp only [rain5CSLoop, List.filter_cons]
    by_cases hc : (x == c01 || x == c02 || x == c12) = true
    · have hPf : (!(x == c01 || x == c02 || x == c12) && isUsed x a1 b1 d1 a2 b2 d2) = false := by
        rw [hc]; rfl
      rw [if_pos hc, if_neg (by rw [hPf]; decide)]
      exact ih s d rem
    · have hcf : (x == c01 || x == c02 || x == c12) = false := by
        cases h1 : (x == c01 || x == c02 || x == c12) <;> simp_all
      rw [if_neg hc]
      by_cases hu : isUsed x a1 b1 d1 a2 b2 d2 = true
      · have hPt : (!(x == c01 || x == c02 || x == c12) && isUsed x a1 b1 d1 a2 b2 d2) = true := by
          rw [hcf, hu]; rfl
        rw [if_pos hu, if_pos hPt]
        cases hpx : rain5PairSum ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 x with
        | mk ps pd =>
          rw [ih (s + ps) (d + pd) (rem - 1)]
          simp only [List.map_cons, List.sum_cons, List.length_cons, hpx]
          have hrem : rem - 1 - (xs.filter (fun cs => !(cs == c01 || cs == c02 || cs == c12) && isUsed cs a1 b1 d1 a2 b2 d2)).length =
              rem - ((xs.filter (fun cs => !(cs == c01 || cs == c02 || cs == c12) && isUsed cs a1 b1 d1 a2 b2 d2)).length + 1) := by omega
          exact Prod.ext (by rw [hrem]; ring) (by rw [hrem]; ring)
      · have huf : isUsed x a1 b1 d1 a2 b2 d2 = false := by
          cases h1 : isUsed x a1 b1 d1 a2 b2 d2 <;> simp_all
        have hPf : (!(x == c01 || x == c02 || x == c12) && isUsed x a1 b1 d1 a2 b2 d2) = false := by
          rw [hcf, huf]; rfl
        rw [if_neg hu, if_neg (by rw [hPf]; decide)]
        exact ih s d rem

def rain5TriCSAcc (m : ℕ) (ws : List ℤ) (pack : Pack5)
    (c01 c02 c12 a1 b1 d1 a2 b2 d2 : ℕ) (s d : ℤ) : ℤ × ℤ :=
  rain5CSLoop ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 [0, 1, 2, 3, 4, 5, 6] s d (m - 3)

private lemma rain5TriCSAcc_eq {m : ℕ} (hm7 : 7 ≤ m) (ws : List ℤ) (pack : Pack5)
    {c01 c02 c12 a1 b1 d1 a2 b2 d2 : ℕ} (s d : ℤ)
    (hc1 : c01 < 7) (hc2 : c02 < 7) (hc3 : c12 < 7)
    (hd12 : c01 ≠ c02) (hd13 : c01 ≠ c12) (hd23 : c02 ≠ c12)
    (ha1 : a1 < 7) (hb1 : b1 < 7) (hd1 : d1 < 7)
    (ha2 : a2 < 7) (hb2 : b2 < 7) (hd2 : d2 < 7) :
    rain5TriCSAcc m ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 s d =
    (s + ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12
      then (rain5PairSum ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 cs.val).1 else 0,
     d + ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12
      then (rain5PairSum ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 cs.val).2 else 0) := by
  let f (cs : ℕ) := rain5PairSum ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 cs
  let P (cs : ℕ) : Bool := !(cs == c01 || cs == c02 || cs == c12) && isUsed cs a1 b1 d1 a2 b2 d2
  have hidx_eq : ∀ cs : ℕ, isUsed cs a1 b1 d1 a2 b2 d2 = false → f cs = f 7 := by
    intro cs hu
    unfold isUsed at hu
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu
    rcases hu with ⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩, hn6⟩
    have hi : ∀ x : ℕ, x < 7 → x ≠ cs → idx5 c01 c02 c12 cs x = idx5 c01 c02 c12 7 x := by
      intro x hx hne; unfold idx5
      have h7 : (x == 7) = false := beq_false_of_ne (by omega)
      have hc : (x == cs) = false := beq_false_of_ne hne
      simp [h7, hc]
    dsimp only [f, rain5PairSum]
    rw [hi a1 ha1 hn1.symm, hi b1 hb1 hn2.symm, hi d1 hd1 hn3.symm,
        hi a2 ha2 hn4.symm, hi b2 hb2 hn5.symm, hi d2 hd2 hn6.symm]
  have hfin_eq : ∀ (g : ℕ → ℤ),
      (∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then g cs.val else 0) =
      ∑ cs ∈ (Finset.range m).filter (fun cs => cs ≠ c01 ∧ cs ≠ c02 ∧ cs ≠ c12), g cs := by
    intro g; rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun cs : Fin m => cs.val) ?_ ?_ ?_ ?_
    · intro cs hcs; simp only [mem_filter, mem_univ, true_and, mem_range] at hcs ⊢; exact ⟨cs.isLt, hcs⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro x hx; rw [Finset.mem_coe, mem_filter, mem_range] at hx
      exact ⟨⟨x, hx.1⟩, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hx.2⟩), rfl⟩
    · intro _ _; rfl
  let extAll := (Finset.range m).filter (fun cs => cs ≠ c01 ∧ cs ≠ c02 ∧ cs ≠ c12)
  let extUsed := (Finset.range 7).filter (fun cs => cs ≠ c01 ∧ cs ≠ c02 ∧ cs ≠ c12 ∧ isUsed cs a1 b1 d1 a2 b2 d2 = true)
  let extUn := extAll \ extUsed
  have hsub : extUsed ⊆ extAll := by
    intro x hx; simp only [extUsed, extAll, mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  have hcard_all : extAll.card = m - 3 := by
    have htri : ({c01, c02, c12} : Finset ℕ) ⊆ Finset.range m := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rw [Finset.mem_range]; rcases hx with rfl | rfl | rfl <;> omega
    have heq : extAll = Finset.range m \ {c01, c02, c12} := by ext x; simp [extAll, not_or]
    rw [heq, Finset.card_sdiff_of_subset htri, Finset.card_range,
        Finset.card_insert_of_notMem (by simp [hd12, hd13]), Finset.card_pair hd23]
  have hun_eq : ∀ x ∈ extUn, isUsed x a1 b1 d1 a2 b2 d2 = false := by
    intro x hx; rw [mem_sdiff] at hx; rcases hx with ⟨hxA, hxU⟩
    cases ht' : isUsed x a1 b1 d1 a2 b2 d2
    · rfl
    · simp only [extAll, mem_filter, mem_range] at hxA
      have hlt7 : x < 7 := by
        unfold isUsed at ht'; simp only [Bool.or_eq_true, beq_iff_eq] at ht'
        rcases ht' with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> omega
      exact (hxU (mem_filter.mpr ⟨mem_range.mpr hlt7, hxA.2.1, hxA.2.2.1, hxA.2.2.2, ht'⟩)).elim
  have hsplit_sum : ∀ (g : ℕ → ℤ), (∀ x ∈ extUn, g x = g 7) →
      ∑ x ∈ extAll, g x = (∑ x ∈ extUsed, g x) + Int.ofNat (m - 3 - extUsed.card) * g 7 := by
    intro g hg
    have hu : extAll = extUsed ∪ extUn := (Finset.union_sdiff_of_subset hsub).symm
    rw [hu, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_congr rfl hg, Finset.sum_const,
        nsmul_eq_mul, Finset.card_sdiff_of_subset hsub, hcard_all]; rfl
  have hnd : ([0, 1, 2, 3, 4, 5, 6].filter P).Nodup := List.Nodup.filter P (by decide)
  have htoF : ([0, 1, 2, 3, 4, 5, 6].filter P).toFinset = extUsed := by
    ext x
    have hmem7 : x ∈ ([0, 1, 2, 3, 4, 5, 6] : List ℕ) ↔ x < 7 := by
      constructor
      · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · intro h; match x with | 0|1|2|3|4|5|6 => simp | _+7 => omega
    rw [List.mem_toFinset, List.mem_filter, hmem7]
    change (x < 7 ∧ (!(x == c01 || x == c02 || x == c12) && isUsed x a1 b1 d1 a2 b2 d2) = true) ↔
           x ∈ (Finset.range 7).filter (fun cs => cs ≠ c01 ∧ cs ≠ c02 ∧ cs ≠ c12 ∧ isUsed cs a1 b1 d1 a2 b2 d2 = true)
    rw [mem_filter, mem_range]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨fun ⟨hx, ⟨⟨h1, h2⟩, h3⟩, hu⟩ => ⟨hx, h1, h2, h3, hu⟩,
           fun ⟨hx, h1, h2, h3, hu⟩ => ⟨hx, ⟨⟨h1, h2⟩, h3⟩, hu⟩⟩
  have hsum1 : (([0, 1, 2, 3, 4, 5, 6].filter P).map (fun x => (f x).1)).sum = ∑ x ∈ extUsed, (f x).1 := by
    rw [← htoF, List.sum_toFinset _ hnd]
  have hsum2 : (([0, 1, 2, 3, 4, 5, 6].filter P).map (fun x => (f x).2)).sum = ∑ x ∈ extUsed, (f x).2 := by
    rw [← htoF, List.sum_toFinset _ hnd]
  have hlen : ([0, 1, 2, 3, 4, 5, 6].filter P).length = extUsed.card := by
    rw [← htoF, List.toFinset_card_of_nodup hnd]
  unfold rain5TriCSAcc
  rw [rain5CSLoop_eq ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 [0, 1, 2, 3, 4, 5, 6] s d (m - 3)]
  rw [hsum1, hsum2, hlen, hfin_eq (fun x => (f x).1), hfin_eq (fun x => (f x).2)]
  exact Prod.ext
    (by rw [hsplit_sum (fun x => (f x).1) fun x hx => congrArg Prod.fst (hidx_eq x (hun_eq x hx))]; ring)
    (by rw [hsplit_sum (fun x => (f x).2) fun x hx => congrArg Prod.snd (hidx_eq x (hun_eq x hx))]; ring)

private def rain5Tri6Acc (m : ℕ) (ws : List ℤ) (pack : Pack5)
    (c01 c02 c12 a1 b1 d1 a2 b2 d2 : ℕ) (s d : ℤ) : ℤ × ℤ :=
  if c01 == c02 || c01 == c12 || c02 == c12 then (s, d)
  else
    match rain5TriCSAcc m ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 s d with
    | (s0, d0) =>
      match rain5TriCSAcc m ws pack c02 c01 c12 a1 d1 b1 a2 d2 b2 s0 d0 with
      | (s1, d1v) =>
        match rain5TriCSAcc m ws pack c01 c12 c02 b1 a1 d1 b2 a2 d2 s1 d1v with
        | (s2, d2v) =>
          match rain5TriCSAcc m ws pack c12 c01 c02 b1 d1 a1 b2 d2 a2 s2 d2v with
          | (s3, d3v) =>
            match rain5TriCSAcc m ws pack c02 c12 c01 d1 a1 b1 d2 a2 b2 s3 d3v with
            | (s4, d4v) =>
              rain5TriCSAcc m ws pack c12 c02 c01 d1 b1 a1 d2 b2 a2 s4 d4v

def rain5EvalPack (m : ℕ) (ws : List ℤ) (pack : Pack5) (p : Pat5) : ℤ × ℤ :=
  match rain5Tri6Acc m ws pack p.e0 p.e1 p.e4 p.e2 p.e5 p.e7 p.e3 p.e6 p.e8 0 0 with
  | (s0, d0) =>
    match rain5Tri6Acc m ws pack p.e0 p.e2 p.e5 p.e1 p.e4 p.e7 p.e3 p.e6 p.e9 s0 d0 with
    | (s1, d1) =>
      match rain5Tri6Acc m ws pack p.e0 p.e3 p.e6 p.e1 p.e4 p.e8 p.e2 p.e5 p.e9 s1 d1 with
      | (s2, d2) =>
        match rain5Tri6Acc m ws pack p.e1 p.e2 p.e7 p.e0 p.e4 p.e5 p.e3 p.e8 p.e9 s2 d2 with
        | (s3, d3) =>
          match rain5Tri6Acc m ws pack p.e1 p.e3 p.e8 p.e0 p.e4 p.e6 p.e2 p.e7 p.e9 s3 d3 with
          | (s4, d4) =>
            match rain5Tri6Acc m ws pack p.e2 p.e3 p.e9 p.e0 p.e5 p.e6 p.e1 p.e7 p.e8 s4 d4 with
            | (s5, d5) =>
              match rain5Tri6Acc m ws pack p.e4 p.e5 p.e7 p.e0 p.e1 p.e2 p.e6 p.e8 p.e9 s5 d5 with
              | (s6, d6) =>
                match rain5Tri6Acc m ws pack p.e4 p.e6 p.e8 p.e0 p.e1 p.e3 p.e5 p.e7 p.e9 s6 d6 with
                | (s7, d7) =>
                  match rain5Tri6Acc m ws pack p.e5 p.e6 p.e9 p.e0 p.e2 p.e3 p.e4 p.e7 p.e8 s7 d7 with
                  | (s8, d8) =>
                    rain5Tri6Acc m ws pack p.e7 p.e8 p.e9 p.e1 p.e2 p.e3 p.e4 p.e5 p.e6 s8 d8

def v5S5Raw (m : ℕ) (v5 : ℕ → ℕ → ℕ → ℤ) (p : Pat5) : ℤ :=
  ∑ τ : Equiv.Perm (Fin 5),
    let c01 := p.edge (τ 0) (τ 1)
    let c02 := p.edge (τ 0) (τ 2)
    let c12 := p.edge (τ 1) (τ 2)
    if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
      ∑ cs : Fin m,
        if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
          v5 (idx5 c01 c02 c12 cs.val (p.edge (τ 0) (τ 3)))
             (idx5 c01 c02 c12 cs.val (p.edge (τ 1) (τ 3)))
             (idx5 c01 c02 c12 cs.val (p.edge (τ 2) (τ 3))) *
          v5 (idx5 c01 c02 c12 cs.val (p.edge (τ 0) (τ 4)))
             (idx5 c01 c02 c12 cs.val (p.edge (τ 1) (τ 4)))
             (idx5 c01 c02 c12 cs.val (p.edge (τ 2) (τ 4)))
        else 0
    else 0

def v5D4Raw (m : ℕ) (v5 : ℕ → ℕ → ℕ → ℤ) (p : Pat5) : ℤ :=
  ∑ τ : Equiv.Perm (Fin 5),
    let c01 := p.edge (τ 0) (τ 1)
    let c02 := p.edge (τ 0) (τ 2)
    let c12 := p.edge (τ 1) (τ 2)
    if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
      ∑ cs : Fin m,
        if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
          (v5 (idx5 c01 c02 c12 cs.val (p.edge (τ 0) (τ 3)))
              (idx5 c01 c02 c12 cs.val (p.edge (τ 1) (τ 3)))
              (idx5 c01 c02 c12 cs.val (p.edge (τ 2) (τ 3)))) ^ 2
        else 0
    else 0

private def perms120List : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  let tri := [ (0,1,2,3,4), (0,1,3,2,4), (0,1,4,2,3), (0,2,3,1,4), (0,2,4,1,3),
               (0,3,4,1,2), (1,2,3,0,4), (1,2,4,0,3), (1,3,4,0,2), (2,3,4,0,1) ]
  tri.flatMap fun (i, j, k, u, v) =>
    [ (i,j,k,u,v), (i,k,j,u,v), (j,i,k,u,v), (j,k,i,u,v), (k,i,j,u,v), (k,j,i,u,v),
      (i,j,k,v,u), (i,k,j,v,u), (j,i,k,v,u), (j,k,i,v,u), (k,i,j,v,u), (k,j,i,v,u) ]

private def T12 {α : Type*} [Add α] (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → α)
    (i j k u v : Fin 5) : α :=
  F i j k u v + F i j k v u +
  F i k j u v + F i k j v u +
  F j i k u v + F j i k v u +
  F j k i u v + F j k i v u +
  F k i j u v + F k i j v u +
  F k j i u v + F k j i v u

private lemma sum_perm5_eq_tri10 {α : Type*} [AddCommMonoid α]
    (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → α) :
    ∑ τ : Equiv.Perm (Fin 5), F (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) =
    T12 F 0 1 2 3 4 + T12 F 0 1 3 2 4 + T12 F 0 1 4 2 3 + T12 F 0 2 3 1 4 + T12 F 0 2 4 1 3 +
    T12 F 0 3 4 1 2 + T12 F 1 2 3 0 4 + T12 F 1 2 4 0 3 + T12 F 1 3 4 0 2 + T12 F 2 3 4 0 1 := by
  let S : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    Finset.univ.filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2.1 ∧ t.1 ≠ t.2.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2.1 ∧ t.2.1 ≠ t.2.2.2.2 ∧
      t.2.2.1 ≠ t.2.2.2.1 ∧ t.2.2.1 ≠ t.2.2.2.2 ∧ t.2.2.2.1 ≠ t.2.2.2.2)
  have hbij : ∑ τ : Equiv.Perm (Fin 5), F (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) =
      ∑ t ∈ S, F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    refine Finset.sum_nbij (fun τ => (τ 0, τ 1, τ 2, τ 3, τ 4)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro τ _; simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide),
             τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide),
             τ.injective.ne (by decide), τ.injective.ne (by decide), τ.injective.ne (by decide),
             τ.injective.ne (by decide)⟩
    · intro τ1 _ τ2 _ h
      simp only [Prod.mk.injEq] at h
      ext i; fin_cases i
      · exact congrArg Fin.val h.1
      · exact congrArg Fin.val h.2.1
      · exact congrArg Fin.val h.2.2.1
      · exact congrArg Fin.val h.2.2.2.1
      · exact congrArg Fin.val h.2.2.2.2
    · intro ⟨a, b, c, d, e⟩ hS
      rw [Finset.mem_coe, mem_filter] at hS
      rcases hS.2 with ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
      let f : Fin 5 → Fin 5 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
      have hf : Function.Injective f := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
          first | rfl | exact hab hij | exact hab hij.symm | exact hac hij | exact hac hij.symm |
                  exact had hij | exact had hij.symm | exact hae hij | exact hae hij.symm |
                  exact hbc hij | exact hbc hij.symm | exact hbd hij | exact hbd hij.symm |
                  exact hbe hij | exact hbe hij.symm | exact hcd hij | exact hcd hij.symm |
                  exact hce hij | exact hce hij.symm | exact hde hij | exact hde hij.symm
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩),
             Finset.mem_coe.mpr (mem_univ _), rfl⟩
  have hL_nd : perms120List.Nodup := by decide +kernel
  have hL_eq : perms120List.toFinset = S := by decide +kernel
  rw [hbij, ← hL_eq, List.sum_toFinset _ hL_nd]
  simp only [perms120List, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, T12]
  ac_rfl

private def G1Of (m : ℕ) (ws : List ℤ) (pack : Pack5) (p : Pat5) (a b c x y : Fin 5) : ℤ :=
  let c01 := p.edge a b; let c02 := p.edge a c; let c12 := p.edge b c
  if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
    ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
      ∑ idx ∈ Finset.range ws.length, ws.getD idx 0 *
        (cutValAt pack idx (idx5 c01 c02 c12 cs.val (p.edge a x))
                           (idx5 c01 c02 c12 cs.val (p.edge b x))
                           (idx5 c01 c02 c12 cs.val (p.edge c x)) *
         cutValAt pack idx (idx5 c01 c02 c12 cs.val (p.edge a y))
                           (idx5 c01 c02 c12 cs.val (p.edge b y))
                           (idx5 c01 c02 c12 cs.val (p.edge c y)))
    else 0
  else 0

private def G2Of (m : ℕ) (ws : List ℤ) (pack : Pack5) (p : Pat5) (a b c x _y : Fin 5) : ℤ :=
  let c01 := p.edge a b; let c02 := p.edge a c; let c12 := p.edge b c
  if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
    ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
      ∑ idx ∈ Finset.range ws.length, ws.getD idx 0 *
        (cutValAt pack idx (idx5 c01 c02 c12 cs.val (p.edge a x))
                           (idx5 c01 c02 c12 cs.val (p.edge b x))
                           (idx5 c01 c02 c12 cs.val (p.edge c x))) ^ 2
    else 0
  else 0

private lemma rain5Tri6Acc_eq {m : ℕ} (hm7 : 7 ≤ m) {ws : List ℤ} {pack : Pack5}
    (hpwf : packWf ws pack = true) {p : Pat5} (hp : p.Valid 7) (i j k u v : Fin 5) (s d : ℤ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hiu : i ≠ u) (hju : j ≠ u) (hku : k ≠ u)
    (hiv : i ≠ v) (hjv : j ≠ v) (hkv : k ≠ v) :
    rain5Tri6Acc m ws pack (p.edge i j) (p.edge i k) (p.edge j k)
      (p.edge i u) (p.edge j u) (p.edge k u)
      (p.edge i v) (p.edge j v) (p.edge k v) s d =
      (s + T12 (G1Of m ws pack p) i j k u v,
       d + T12 (G2Of m ws pack p) i j k u v) := by
  have h12 : p.edge i j < 7 := Pat5.edge_lt hp i j hij
  have h13 : p.edge i k < 7 := Pat5.edge_lt hp i k hik
  have h23 : p.edge j k < 7 := Pat5.edge_lt hp j k hjk
  have hiu' : p.edge i u < 7 := Pat5.edge_lt hp i u hiu
  have hju' : p.edge j u < 7 := Pat5.edge_lt hp j u hju
  have hku' : p.edge k u < 7 := Pat5.edge_lt hp k u hku
  have hiv' : p.edge i v < 7 := Pat5.edge_lt hp i v hiv
  have hjv' : p.edge j v < 7 := Pat5.edge_lt hp j v hjv
  have hkv' : p.edge k v < 7 := Pat5.edge_lt hp k v hkv
  unfold rain5Tri6Acc
  by_cases hr : p.edge i j ≠ p.edge i k ∧ p.edge i j ≠ p.edge j k ∧ p.edge i k ≠ p.edge j k
  · rcases hr with ⟨d12, d13, d23⟩
    have hb : (p.edge i j == p.edge i k || p.edge i j == p.edge j k || p.edge i k == p.edge j k) = false := by
      simp [beq_false_of_ne d12, beq_false_of_ne d13, beq_false_of_ne d23]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hstep : ∀ (a b c : Fin 5) (c01 c02 c12 a1 b1 d1 a2 b2 d2 : ℕ) (sa da : ℤ),
        c01 = p.edge a b → c02 = p.edge a c → c12 = p.edge b c →
        a1 = p.edge a u → b1 = p.edge b u → d1 = p.edge c u →
        a2 = p.edge a v → b2 = p.edge b v → d2 = p.edge c v →
        c01 < 7 → c02 < 7 → c12 < 7 →
        c01 ≠ c02 → c01 ≠ c12 → c02 ≠ c12 →
        a1 < 7 → b1 < 7 → d1 < 7 → a2 < 7 → b2 < 7 → d2 < 7 →
        rain5TriCSAcc m ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 sa da =
        (sa + (G1Of m ws pack p a b c u v + G1Of m ws pack p a b c v u),
         da + (G2Of m ws pack p a b c u v + G2Of m ws pack p a b c v u)) := by
      intro a b c c01 c02 c12 a1 b1 d1 a2 b2 d2 sa da e1 e2 e3 f1 f2 f3 g1 g2 g3 l1 l2 l3 q1 q2 q3 m1 m2 m3 n1 n2 n3
      rw [rain5TriCSAcc_eq hm7 ws pack sa da l1 l2 l3 q1 q2 q3 m1 m2 m3 n1 n2 n3]
      unfold G1Of G2Of; dsimp only
      rw [← e1, ← e2, ← e3, ← f1, ← f2, ← f3, ← g1, ← g2, ← g3, if_pos ⟨q1, q2, q3⟩, if_pos ⟨q1, q2, q3⟩,
          if_pos ⟨q1, q2, q3⟩, if_pos ⟨q1, q2, q3⟩]
      refine Prod.ext ?_ ?_
      · dsimp only; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun cs _ => ?_
        by_cases hcs : cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12
        · rw [if_pos hcs, if_pos hcs, if_pos hcs]
          have hp1 := congrArg Prod.fst (rain5PairSum_eq hpwf c01 c02 c12 a1 b1 d1 a2 b2 d2 cs.val)
          dsimp only at hp1; rw [hp1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun idx _ => by ring
        · rw [if_neg hcs, if_neg hcs, if_neg hcs]; rfl
      · dsimp only; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun cs _ => ?_
        by_cases hcs : cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12
        · rw [if_pos hcs, if_pos hcs, if_pos hcs]
          have hp2 := congrArg Prod.snd (rain5PairSum_eq hpwf c01 c02 c12 a1 b1 d1 a2 b2 d2 cs.val)
          dsimp only at hp2; rw [hp2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun idx _ => by ring
        · rw [if_neg hcs, if_neg hcs, if_neg hcs]; rfl
    rw [hstep i j k _ _ _ _ _ _ _ _ _ s d rfl rfl rfl rfl rfl rfl rfl rfl rfl h12 h13 h23 d12 d13 d23 hiu' hju' hku' hiv' hjv' hkv']
    dsimp only
    rw [hstep i k j _ _ _ _ _ _ _ _ _ _ _ rfl rfl (Pat5.edge_symm p k j).symm rfl rfl rfl rfl rfl rfl h13 h12 h23 d12.symm d23 d13 hiu' hku' hju' hiv' hkv' hjv']
    dsimp only
    rw [hstep j i k _ _ _ _ _ _ _ _ _ _ _ (Pat5.edge_symm p j i).symm rfl rfl rfl rfl rfl rfl rfl rfl h12 h23 h13 d13 d12 d23.symm hju' hiu' hku' hjv' hiv' hkv']
    dsimp only
    rw [hstep j k i _ _ _ _ _ _ _ _ _ _ _ rfl (Pat5.edge_symm p j i).symm (Pat5.edge_symm p k i).symm rfl rfl rfl rfl rfl rfl h23 h12 h13 d13.symm d23.symm d12 hju' hku' hiu' hjv' hkv' hiv']
    dsimp only
    rw [hstep k i j (p.edge i k) (p.edge j k) (p.edge i j) (p.edge k u) (p.edge i u) (p.edge j u) (p.edge k v) (p.edge i v) (p.edge j v) _ _
      (Pat5.edge_symm p k i).symm (Pat5.edge_symm p k j).symm rfl rfl rfl rfl rfl rfl rfl h13 h23 h12 d23 d12.symm d13.symm hku' hiu' hju' hkv' hiv' hjv']
    dsimp only
    rw [hstep k j i _ _ _ _ _ _ _ _ _ _ _ (Pat5.edge_symm p k j).symm (Pat5.edge_symm p k i).symm (Pat5.edge_symm p j i).symm rfl rfl rfl rfl rfl rfl h23 h13 h12 d23.symm d13.symm d12.symm hku' hju' hiu' hkv' hjv' hiv']
    unfold T12
    exact Prod.ext (by ring) (by ring)
  · have hb : (p.edge i j == p.edge i k || p.edge i j == p.edge j k || p.edge i k == p.edge j k) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]; tauto
    simp only [hb, ↓reduceIte]
    unfold T12 G1Of G2Of
    simp only [Pat5.edge_symm p k j, Pat5.edge_symm p j i, Pat5.edge_symm p k i]
    have hdis : p.edge i j = p.edge i k ∨ p.edge i j = p.edge j k ∨ p.edge i k = p.edge j k := by tauto
    rcases hdis with h | h | h <;> simp [h]

lemma rain5EvalPack_eq {m : ℕ} (hm7 : 7 ≤ m) (ws : List ℤ) (pack : Pack5)
    (hpwf : packWf ws pack = true) {p : Pat5} (hp : p.Valid 7) :
    rain5EvalPack m ws pack p =
      (∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) p,
       ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5D4Raw m (cutValAt pack k) p) := by
  have hswap1 : ∀ (a b c x y : Fin 5),
      (∑ k ∈ Finset.range ws.length, ws.getD k 0 *
        (let c01 := p.edge a b; let c02 := p.edge a c; let c12 := p.edge b c
         if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
           ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
             cutValAt pack k (idx5 c01 c02 c12 cs.val (p.edge a x)) (idx5 c01 c02 c12 cs.val (p.edge b x)) (idx5 c01 c02 c12 cs.val (p.edge c x)) *
             cutValAt pack k (idx5 c01 c02 c12 cs.val (p.edge a y)) (idx5 c01 c02 c12 cs.val (p.edge b y)) (idx5 c01 c02 c12 cs.val (p.edge c y))
           else 0
         else 0)) = G1Of m ws pack p a b c x y := by
    intro a b c x y; unfold G1Of; dsimp only
    split_ifs
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cs _ => ?_
      split_ifs <;> simp
    · simp
  have hswap2 : ∀ (a b c x y : Fin 5),
      (∑ k ∈ Finset.range ws.length, ws.getD k 0 *
        (let c01 := p.edge a b; let c02 := p.edge a c; let c12 := p.edge b c
         if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
           ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
             (cutValAt pack k (idx5 c01 c02 c12 cs.val (p.edge a x)) (idx5 c01 c02 c12 cs.val (p.edge b x)) (idx5 c01 c02 c12 cs.val (p.edge c x))) ^ 2
           else 0
         else 0)) = G2Of m ws pack p a b c x y := by
    intro a b c x y; unfold G2Of; dsimp only
    split_ifs
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cs _ => ?_
      split_ifs <;> simp
    · simp
  have hstep_ep : ∀ (i j k u v : Fin 5) (c01 c02 c12 a1 b1 d1 a2 b2 d2 : ℕ) (s d : ℤ),
      c01 = p.edge i j → c02 = p.edge i k → c12 = p.edge j k →
      a1 = p.edge i u → b1 = p.edge j u → d1 = p.edge k u →
      a2 = p.edge i v → b2 = p.edge j v → d2 = p.edge k v →
      i ≠ j → i ≠ k → j ≠ k → i ≠ u → j ≠ u → k ≠ u → i ≠ v → j ≠ v → k ≠ v →
      rain5Tri6Acc m ws pack c01 c02 c12 a1 b1 d1 a2 b2 d2 s d =
      (s + T12 (G1Of m ws pack p) i j k u v, d + T12 (G2Of m ws pack p) i j k u v) := by
    intro i j k u v c01 c02 c12 a1 b1 d1 a2 b2 d2 s d hc1 hc2 hc3 ha1 hb1 hd1 ha2 hb2 hd2 h1 h2 h3 h4 h5 h6 h7 h8 h9
    subst hc1 hc2 hc3 ha1 hb1 hd1 ha2 hb2 hd2
    exact rain5Tri6Acc_eq hm7 hpwf hp i j k u v s d h1 h2 h3 h4 h5 h6 h7 h8 h9
  have heval : rain5EvalPack m ws pack p =
      (T12 (G1Of m ws pack p) 0 1 2 3 4 + T12 (G1Of m ws pack p) 0 1 3 2 4 +
       T12 (G1Of m ws pack p) 0 1 4 2 3 + T12 (G1Of m ws pack p) 0 2 3 1 4 +
       T12 (G1Of m ws pack p) 0 2 4 1 3 + T12 (G1Of m ws pack p) 0 3 4 1 2 +
       T12 (G1Of m ws pack p) 1 2 3 0 4 + T12 (G1Of m ws pack p) 1 2 4 0 3 +
       T12 (G1Of m ws pack p) 1 3 4 0 2 + T12 (G1Of m ws pack p) 2 3 4 0 1,
       T12 (G2Of m ws pack p) 0 1 2 3 4 + T12 (G2Of m ws pack p) 0 1 3 2 4 +
       T12 (G2Of m ws pack p) 0 1 4 2 3 + T12 (G2Of m ws pack p) 0 2 3 1 4 +
       T12 (G2Of m ws pack p) 0 2 4 1 3 + T12 (G2Of m ws pack p) 0 3 4 1 2 +
       T12 (G2Of m ws pack p) 1 2 3 0 4 + T12 (G2Of m ws pack p) 1 2 4 0 3 +
       T12 (G2Of m ws pack p) 1 3 4 0 2 + T12 (G2Of m ws pack p) 2 3 4 0 1) := by
    have he0 : p.e0 = p.edge 0 1 := rfl
    have he1 : p.e1 = p.edge 0 2 := rfl
    have he2 : p.e2 = p.edge 0 3 := rfl
    have he3 : p.e3 = p.edge 0 4 := rfl
    have he4 : p.e4 = p.edge 1 2 := rfl
    have he5 : p.e5 = p.edge 1 3 := rfl
    have he6 : p.e6 = p.edge 1 4 := rfl
    have he7 : p.e7 = p.edge 2 3 := rfl
    have he8 : p.e8 = p.edge 2 4 := rfl
    have he9 : p.e9 = p.edge 3 4 := rfl
    unfold rain5EvalPack
    rw [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9]
    have hsy : ∀ (a b : Fin 5), p.edge a b = p.edge b a := fun a b => Pat5.edge_symm p a b
    rw [hstep_ep 0 1 2 3 4 _ _ _ _ _ _ _ _ _ 0 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 0 1 3 2 4 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (hsy 2 3) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 0 1 4 2 3 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (hsy 2 4) rfl rfl (hsy 3 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 0 2 3 1 4 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (hsy 1 2) (hsy 1 3) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 0 2 4 1 3 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (hsy 1 2) (hsy 1 4) rfl rfl (hsy 3 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 0 3 4 1 2 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl (hsy 1 3) (hsy 1 4) rfl (hsy 2 3) (hsy 2 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 1 2 3 0 4 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (hsy 0 1) (hsy 0 2) (hsy 0 3) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 1 2 4 0 3 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (hsy 0 1) (hsy 0 2) (hsy 0 4) rfl rfl (hsy 3 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 1 3 4 0 2 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (hsy 0 1) (hsy 0 3) (hsy 0 4) rfl (hsy 2 3) (hsy 2 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    rw [hstep_ep 2 3 4 0 1 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (hsy 0 2) (hsy 0 3) (hsy 0 4) (hsy 1 2) (hsy 1 3) (hsy 1 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact Prod.ext (by ring) (by ring)
  rw [heval]
  unfold v5S5Raw v5D4Raw
  refine Prod.ext ?_ ?_
  · dsimp only
    have hsw : ∑ k ∈ Finset.range ws.length, ws.getD k 0 *
        ∑ τ : Equiv.Perm (Fin 5),
          (let c01 := p.edge (τ 0) (τ 1); let c02 := p.edge (τ 0) (τ 2); let c12 := p.edge (τ 1) (τ 2)
           if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
             ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
               cutValAt pack k (idx5 c01 c02 c12 cs.val (p.edge (τ 0) (τ 3))) (idx5 c01 c02 c12 cs.val (p.edge (τ 1) (τ 3))) (idx5 c01 c02 c12 cs.val (p.edge (τ 2) (τ 3))) *
               cutValAt pack k (idx5 c01 c02 c12 cs.val (p.edge (τ 0) (τ 4))) (idx5 c01 c02 c12 cs.val (p.edge (τ 1) (τ 4))) (idx5 c01 c02 c12 cs.val (p.edge (τ 2) (τ 4)))
             else 0
           else 0) =
        ∑ τ : Equiv.Perm (Fin 5), G1Of m ws pack p (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => hswap1 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4)
    rw [hsw, sum_perm5_eq_tri10 (G1Of m ws pack p)]
  · dsimp only
    have hsw : ∑ k ∈ Finset.range ws.length, ws.getD k 0 *
        ∑ τ : Equiv.Perm (Fin 5),
          (let c01 := p.edge (τ 0) (τ 1); let c02 := p.edge (τ 0) (τ 2); let c12 := p.edge (τ 1) (τ 2)
           if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
             ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
               (cutValAt pack k (idx5 c01 c02 c12 cs.val (p.edge (τ 0) (τ 3))) (idx5 c01 c02 c12 cs.val (p.edge (τ 1) (τ 3))) (idx5 c01 c02 c12 cs.val (p.edge (τ 2) (τ 3)))) ^ 2
             else 0
           else 0) =
        ∑ τ : Equiv.Perm (Fin 5), G2Of m ws pack p (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => hswap2 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4)
    rw [hsw, sum_perm5_eq_tri10 (G2Of m ws pack p)]

lemma v5S5Raw_perm (m : ℕ) (v5 : ℕ → ℕ → ℕ → ℤ) (π : Equiv.Perm (Fin 5)) (p : Pat5) :
    v5S5Raw m v5 (permPat5 π p) = v5S5Raw m v5 p := by
  unfold v5S5Raw
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => ?_
  have he : ∀ i j : Fin 5, i ≠ j → (permPat5 π p).edge (τ i) (τ j) = p.edge ((Equiv.mulLeft π τ) i) ((Equiv.mulLeft π τ) j) :=
    fun i j hij => permPat5_edge π p (τ.injective.ne hij)
  simp only [he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
    he 0 3 (by decide), he 1 3 (by decide), he 2 3 (by decide),
    he 0 4 (by decide), he 1 4 (by decide), he 2 4 (by decide)]

lemma v5D4Raw_perm (m : ℕ) (v5 : ℕ → ℕ → ℕ → ℤ) (π : Equiv.Perm (Fin 5)) (p : Pat5) :
    v5D4Raw m v5 (permPat5 π p) = v5D4Raw m v5 p := by
  unfold v5D4Raw
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => ?_
  have he : ∀ i j : Fin 5, i ≠ j → (permPat5 π p).edge (τ i) (τ j) = p.edge ((Equiv.mulLeft π τ) i) ((Equiv.mulLeft π τ) j) :=
    fun i j hij => permPat5_edge π p (τ.injective.ne hij)
  simp only [he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
    he 0 3 (by decide), he 1 3 (by decide), he 2 3 (by decide)]

lemma v5S5Raw_recolor {m : ℕ} (v5 : ℕ → ℕ → ℕ → ℤ) (σ : Equiv.Perm (Fin m)) (p : Pat5) :
    v5S5Raw m v5 (p.map (permFun σ)) = v5S5Raw m v5 p := by
  unfold v5S5Raw
  have hinj := permFun_injective σ
  refine Finset.sum_congr rfl fun τ _ => ?_
  have he : ∀ i j : Fin 5, i ≠ j → (p.map (permFun σ)).edge (τ i) (τ j) = permFun σ (p.edge (τ i) (τ j)) :=
    fun i j hij => Pat5.edge_map (permFun σ) p (τ.injective.ne hij)
  simp only [he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
    he 0 3 (by decide), he 1 3 (by decide), he 2 3 (by decide),
    he 0 4 (by decide), he 1 4 (by decide), he 2 4 (by decide), hinj.ne_iff]
  split_ifs
  · refine Fintype.sum_equiv σ⁻¹ _ _ fun cs => ?_
    have hcs : cs.val = permFun σ ((σ⁻¹ cs).val) := by
      have := permFun_val σ (σ⁻¹ cs)
      change permFun σ (σ.symm cs).val = (σ (σ.symm cs)).val at this
      rw [σ.apply_symm_apply] at this
      exact this.symm
    conv_lhs => rw [hcs]
    simp only [hinj.ne_iff, idx5_inj hinj]
  · rfl

lemma v5D4Raw_recolor {m : ℕ} (v5 : ℕ → ℕ → ℕ → ℤ) (σ : Equiv.Perm (Fin m)) (p : Pat5) :
    v5D4Raw m v5 (p.map (permFun σ)) = v5D4Raw m v5 p := by
  unfold v5D4Raw
  have hinj := permFun_injective σ
  refine Finset.sum_congr rfl fun τ _ => ?_
  have he : ∀ i j : Fin 5, i ≠ j → (p.map (permFun σ)).edge (τ i) (τ j) = permFun σ (p.edge (τ i) (τ j)) :=
    fun i j hij => Pat5.edge_map (permFun σ) p (τ.injective.ne hij)
  simp only [he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
    he 0 3 (by decide), he 1 3 (by decide), he 2 3 (by decide), hinj.ne_iff]
  split_ifs
  · refine Fintype.sum_equiv σ⁻¹ _ _ fun cs => ?_
    have hcs : cs.val = permFun σ ((σ⁻¹ cs).val) := by
      have := permFun_val σ (σ⁻¹ cs)
      change permFun σ (σ.symm cs).val = (σ (σ.symm cs)).val at this
      rw [σ.apply_symm_apply] at this
      exact this.symm
    conv_lhs => rw [hcs]
    simp only [hinj.ne_iff, idx5_inj hinj]
  · rfl

private lemma list_getD_mem_of_lt {α : Type*} (l : List α) (d : α) {k : ℕ} (hk : k < l.length) :
    l.getD k d ∈ l := by
  induction l generalizing k with
  | nil => cases hk
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.getD_cons_succ, List.mem_cons]
      exact Or.inr (ih (by simpa using hk))

/-- Pure-kernel PSD inequality for ANY 5-value table `v5` on ANY balanced `m`-coloring of `K_n`. -/
theorem sum_rain5_psd_nonneg {n m t : ℕ} (c : BalancedColoring n m t)
    (hn5 : 5 ≤ n) (v5 : ℕ → ℕ → ℕ → ℤ) :
    0 ≤ ∑ u ∈ U5 n, ((n - 4 : ℤ) * v5S5Raw m v5 (extractPat5 c u) +
                      v5D4Raw m v5 (extractPat5 c u)) := by
  have hreidx : ∀ (F : Pat5 → ℤ),
      ∑ u ∈ U5 n, ∑ τ : Equiv.Perm (Fin 5), F (permPat5 τ (extractPat5 c u)) =
      (120 : ℤ) * ∑ u ∈ U5 n, F (extractPat5 c u) := by
    intro F
    rw [Finset.sum_comm]
    have hper : ∀ τ : Equiv.Perm (Fin 5),
        ∑ u ∈ U5 n, F (permPat5 τ (extractPat5 c u)) = ∑ u ∈ U5 n, F (extractPat5 c u) := by
      intro τ
      refine Finset.sum_nbij (fun u => u ∘ τ) ?_ ?_ ?_ ?_
      · intro u hu; rw [U5, mem_filter] at hu ⊢; exact ⟨mem_univ _, hu.2.comp τ.injective⟩
      · intro u1 _ u2 _ h; funext i; have := congrFun h (τ⁻¹ i); simpa using this
      · intro u hu; rw [Finset.mem_coe, U5, mem_filter] at hu
        let τi : Equiv.Perm (Fin 5) := τ⁻¹
        refine ⟨u ∘ τi, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hu.2.comp τi.injective⟩), ?_⟩
        funext i; simp [τi]
      · intro u _; rw [extractPat5_comp]
    rw [Finset.sum_congr rfl fun τ _ => hper τ, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  let fS (p : Pat5) : ℤ :=
    let c01 := p.edge 0 1; let c02 := p.edge 0 2; let c12 := p.edge 1 2
    if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
      ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
        v5 (idx5 c01 c02 c12 cs.val (p.edge 0 3)) (idx5 c01 c02 c12 cs.val (p.edge 1 3)) (idx5 c01 c02 c12 cs.val (p.edge 2 3)) *
        v5 (idx5 c01 c02 c12 cs.val (p.edge 0 4)) (idx5 c01 c02 c12 cs.val (p.edge 1 4)) (idx5 c01 c02 c12 cs.val (p.edge 2 4))
      else 0
    else 0
  let fD (p : Pat5) : ℤ :=
    let c01 := p.edge 0 1; let c02 := p.edge 0 2; let c12 := p.edge 1 2
    if c01 ≠ c02 ∧ c01 ≠ c12 ∧ c02 ≠ c12 then
      ∑ cs : Fin m, if cs.val ≠ c01 ∧ cs.val ≠ c02 ∧ cs.val ≠ c12 then
        (v5 (idx5 c01 c02 c12 cs.val (p.edge 0 3)) (idx5 c01 c02 c12 cs.val (p.edge 1 3)) (idx5 c01 c02 c12 cs.val (p.edge 2 3))) ^ 2
      else 0
    else 0
  have hS_eq : ∑ u ∈ U5 n, v5S5Raw m v5 (extractPat5 c u) = (120 : ℤ) * ∑ u ∈ U5 n, fS (extractPat5 c u) := by
    rw [← hreidx fS]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [fS]
    simp only [permPat5_edge τ _ (by decide : (0 : Fin 5) ≠ 1), permPat5_edge τ _ (by decide : (0 : Fin 5) ≠ 2),
      permPat5_edge τ _ (by decide : (1 : Fin 5) ≠ 2), permPat5_edge τ _ (by decide : (0 : Fin 5) ≠ 3),
      permPat5_edge τ _ (by decide : (1 : Fin 5) ≠ 3), permPat5_edge τ _ (by decide : (2 : Fin 5) ≠ 3),
      permPat5_edge τ _ (by decide : (0 : Fin 5) ≠ 4), permPat5_edge τ _ (by decide : (1 : Fin 5) ≠ 4),
      permPat5_edge τ _ (by decide : (2 : Fin 5) ≠ 4)]
  have hD_eq : ∑ u ∈ U5 n, v5D4Raw m v5 (extractPat5 c u) = (120 : ℤ) * ∑ u ∈ U5 n, fD (extractPat5 c u) := by
    rw [← hreidx fD]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun τ _ => ?_
    dsimp only [fD]
    simp only [permPat5_edge τ _ (by decide : (0 : Fin 5) ≠ 1), permPat5_edge τ _ (by decide : (0 : Fin 5) ≠ 2),
      permPat5_edge τ _ (by decide : (1 : Fin 5) ≠ 2), permPat5_edge τ _ (by decide : (0 : Fin 5) ≠ 3),
      permPat5_edge τ _ (by decide : (1 : Fin 5) ≠ 3), permPat5_edge τ _ (by decide : (2 : Fin 5) ≠ 3)]
  let T3 := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)
  let rem (p : Fin n × Fin n × Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun x => x ≠ p.1 ∧ x ≠ p.2.1 ∧ x ≠ p.2.2)
  let g (p : Fin n × Fin n × Fin n) (cs : Fin m) (x : Fin n) : ℤ :=
    let c01 := (c.color p.1 p.2.1).val; let c02 := (c.color p.1 p.2.2).val; let c12 := (c.color p.2.1 p.2.2).val
    v5 (idx5 c01 c02 c12 cs.val (c.color p.1 x).val)
       (idx5 c01 c02 c12 cs.val (c.color p.2.1 x).val)
       (idx5 c01 c02 c12 cs.val (c.color p.2.2 x).val)
  let isRain3 (p : Fin n × Fin n × Fin n) : Prop :=
    (c.color p.1 p.2.1).val ≠ (c.color p.1 p.2.2).val ∧
    (c.color p.1 p.2.1).val ≠ (c.color p.2.1 p.2.2).val ∧
    (c.color p.1 p.2.2).val ≠ (c.color p.2.1 p.2.2).val
  let isExt3 (p : Fin n × Fin n × Fin n) (cs : Fin m) : Prop :=
    cs.val ≠ (c.color p.1 p.2.1).val ∧
    cs.val ≠ (c.color p.1 p.2.2).val ∧
    cs.val ≠ (c.color p.2.1 p.2.2).val
  have hsingle_nonneg : (0 : ℤ) ≤
      (n - 4 : ℤ) * ∑ u ∈ U5 n, fS (extractPat5 c u) + ∑ u ∈ U5 n, fD (extractPat5 c u) := by
    have hsq : (0 : ℤ) ≤ ∑ p ∈ T3,
        if isRain3 p then
          ∑ cs : Fin m, if isExt3 p cs then (∑ x ∈ rem p, g p cs x) ^ 2 else 0
        else 0 :=
      Finset.sum_nonneg fun p _ => by
        by_cases hr : isRain3 p
        · rw [if_pos hr]
          refine Finset.sum_nonneg fun cs _ => ?_
          by_cases hc : isExt3 p cs
          · rw [if_pos hc]; exact sq_nonneg _
          · rw [if_neg hc]
        · rw [if_neg hr]
    have hsplit : ∀ (p : Fin n × Fin n × Fin n) (cs : Fin m),
        (∑ x ∈ rem p, g p cs x) ^ 2 =
        (∑ x ∈ rem p, ∑ y ∈ (rem p).erase x, g p cs x * g p cs y) + ∑ x ∈ rem p, (g p cs x) ^ 2 := by
      intro p cs; rw [sq, Finset.sum_mul]
      have ht : ∀ x ∈ rem p, g p cs x * ∑ y ∈ rem p, g p cs y =
          (∑ y ∈ (rem p).erase x, g p cs x * g p cs y) + (g p cs x) ^ 2 := fun x hx => by
        rw [Finset.mul_sum, ← Finset.sum_erase_add (rem p) (fun y => g p cs x * g p cs y) hx, sq]
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib]
    have hU5_bij : ∀ (H : (Fin n × Fin n × Fin n) → Fin n → Fin n → ℤ),
        ∑ u ∈ U5 n, H (u 0, u 1, u 2) (u 3) (u 4) =
        ∑ p ∈ T3, ∑ x ∈ rem p, ∑ y ∈ (rem p).erase x, H p x y := by
      intro H
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun u => ⟨⟨(u 0, u 1, u 2), u 3⟩, u 4⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u hu; rw [U5, mem_filter] at hu
        simp only [Finset.mem_sigma, T3, rem, mem_filter, mem_erase, mem_univ, true_and]
        exact ⟨⟨⟨hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩,
                ⟨hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩⟩,
               ⟨hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide), hu.2.ne (by decide)⟩⟩
      · intro u1 _ u2 _ h
        have h1 := congrArg (fun z => z.1.1) h
        have h2 := congrArg (fun z => z.1.2) h
        have h3 := congrArg Sigma.snd h
        simp only [Prod.mk.injEq] at h1
        funext i; fin_cases i
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2
        · exact h2
        · exact h3
      · intro ⟨⟨⟨a, b, d⟩, x⟩, y⟩ hmem
        simp only [Finset.mem_coe, Finset.mem_sigma, T3, rem, mem_filter, mem_erase, mem_univ, true_and] at hmem
        rcases hmem with ⟨⟨⟨hab, had, hbd⟩, ⟨hxa, hxb, hxd⟩⟩, ⟨hyx, hya, hyb, hyd⟩⟩
        let u : Fin 5 → Fin n | 0 => a | 1 => b | 2 => d | 3 => x | 4 => y
        have hu : Function.Injective u := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;>
            first | rfl | exact hab hij | exact hab hij.symm | exact had hij | exact had hij.symm |
                    exact hbd hij | exact hbd hij.symm | exact hxa hij | exact hxa hij.symm |
                    exact hxb hij | exact hxb hij.symm | exact hxd hij | exact hxd hij.symm |
                    exact hya hij | exact hya hij.symm | exact hyb hij | exact hyb hij.symm |
                    exact hyd hij | exact hyd hij.symm | exact hyx hij | exact hyx hij.symm
        exact ⟨u, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hu⟩), rfl⟩
    have hrem_erase_card : ∀ p ∈ T3, ∀ x ∈ rem p, ((rem p).erase x).card = n - 4 := by
      intro ⟨a, b, d⟩ hp x hx
      simp only [T3, mem_filter, mem_univ, true_and] at hp
      simp only [rem, mem_filter, mem_univ, true_and] at hx
      have hset : (rem (a, b, d)).erase x = Finset.univ \ ({a, b, d, x} : Finset (Fin n)) := by
        ext z; simp [rem, not_or]; tauto
      have h4 : ({a, b, d, x} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hp.1, hp.2.1, hx.1.symm]),
            Finset.card_insert_of_notMem (by simp [hp.2.2, hx.2.1.symm]),
            Finset.card_pair hx.2.2.symm]
      rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h4]
    have hS_sum : ∑ u ∈ U5 n, fS (extractPat5 c u) =
        ∑ p ∈ T3, if isRain3 p then
          ∑ cs : Fin m, if isExt3 p cs then
            ∑ x ∈ rem p, ∑ y ∈ (rem p).erase x, g p cs x * g p cs y else 0
        else 0 := by
      have heq_u : ∀ u ∈ U5 n, fS (extractPat5 c u) =
          (fun (p : Fin n × Fin n × Fin n) (x y : Fin n) =>
            if isRain3 p then ∑ cs : Fin m, if isExt3 p cs then g p cs x * g p cs y else 0 else 0)
            (u 0, u 1, u 2) (u 3) (u 4) := by
        intro u _
        dsimp only [fS, isRain3, isExt3, g]
        simp only [extractPat5_edge c u (by decide : (0 : Fin 5) ≠ 1),
          extractPat5_edge c u (by decide : (0 : Fin 5) ≠ 2),
          extractPat5_edge c u (by decide : (1 : Fin 5) ≠ 2),
          extractPat5_edge c u (by decide : (0 : Fin 5) ≠ 3),
          extractPat5_edge c u (by decide : (1 : Fin 5) ≠ 3),
          extractPat5_edge c u (by decide : (2 : Fin 5) ≠ 3),
          extractPat5_edge c u (by decide : (0 : Fin 5) ≠ 4),
          extractPat5_edge c u (by decide : (1 : Fin 5) ≠ 4),
          extractPat5_edge c u (by decide : (2 : Fin 5) ≠ 4)]
      rw [Finset.sum_congr rfl heq_u,
          hU5_bij (fun p x y => if isRain3 p then ∑ cs : Fin m, if isExt3 p cs then g p cs x * g p cs y else 0 else 0)]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hr : isRain3 p
      · simp only [if_pos hr]
        trans ∑ x ∈ rem p, ∑ cs : Fin m, ∑ y ∈ (rem p).erase x,
            if isExt3 p cs then g p cs x * g p cs y else 0
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun cs _ => ?_
          by_cases hc : isExt3 p cs
          · simp only [if_pos hc]
          · simp only [if_neg hc, Finset.sum_const_zero]
      · simp [if_neg hr]
    have hD_sum : ∑ u ∈ U5 n, fD (extractPat5 c u) =
        (n - 4 : ℤ) * ∑ p ∈ T3, if isRain3 p then
          ∑ cs : Fin m, if isExt3 p cs then ∑ x ∈ rem p, (g p cs x) ^ 2 else 0
        else 0 := by
      have heq_u : ∀ u ∈ U5 n, fD (extractPat5 c u) =
          (fun (p : Fin n × Fin n × Fin n) (x _y : Fin n) =>
            if isRain3 p then ∑ cs : Fin m, if isExt3 p cs then (g p cs x) ^ 2 else 0 else 0)
            (u 0, u 1, u 2) (u 3) (u 4) := by
        intro u _
        dsimp only [fD, isRain3, isExt3, g]
        simp only [extractPat5_edge c u (by decide : (0 : Fin 5) ≠ 1),
          extractPat5_edge c u (by decide : (0 : Fin 5) ≠ 2),
          extractPat5_edge c u (by decide : (1 : Fin 5) ≠ 2),
          extractPat5_edge c u (by decide : (0 : Fin 5) ≠ 3),
          extractPat5_edge c u (by decide : (1 : Fin 5) ≠ 3),
          extractPat5_edge c u (by decide : (2 : Fin 5) ≠ 3)]
      rw [Finset.sum_congr rfl heq_u,
          hU5_bij (fun p x _y => if isRain3 p then ∑ cs : Fin m, if isExt3 p cs then (g p cs x) ^ 2 else 0 else 0),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hcard_p : ∀ x ∈ rem p,
          (∑ _y ∈ (rem p).erase x, (if isRain3 p then ∑ cs : Fin m, if isExt3 p cs then (g p cs x) ^ 2 else 0 else 0)) =
          (n - 4 : ℤ) * (if isRain3 p then ∑ cs : Fin m, if isExt3 p cs then (g p cs x) ^ 2 else 0 else 0) :=
        fun x hx => by
          rw [Finset.sum_const, nsmul_eq_mul, hrem_erase_card p hp x hx]
          have : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
          rw [this]
      rw [Finset.sum_congr rfl hcard_p, ← Finset.mul_sum]
      congr 1
      by_cases hr : isRain3 p
      · simp only [if_pos hr]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cs _ => ?_
        by_cases hc : isExt3 p cs
        · simp only [if_pos hc]
        · simp only [if_neg hc, Finset.sum_const_zero]
      · simp [if_neg hr]
    rw [hS_sum, hD_sum, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_nonneg (by omega) ?_
    refine le_trans hsq (le_of_eq ?_)
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hr : isRain3 p
    · rw [if_pos hr, if_pos hr, if_pos hr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun cs _ => ?_
      by_cases hc : isExt3 p cs
      · rw [if_pos hc, if_pos hc, if_pos hc]; exact hsplit p cs
      · rw [if_neg hc, if_neg hc, if_neg hc]; rfl
    · rw [if_neg hr, if_neg hr, if_neg hr]; rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hS_eq, hD_eq]
  linarith

def intPos : ℤ → Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

private lemma intPos_sound {z : ℤ} (h : intPos z = true) : (1 : ℤ) ≤ z := by
  cases z with
  | ofNat n => cases n with
    | zero => cases h
    | succ k => exact Int.ofNat_le.mpr (Nat.succ_pos k)
  | negSucc _ => cases h

/-- Generic end-to-end contradiction driver for `K_4` from a verified 5-value `rain5` certificate. -/
theorem hasRainbow_K4_of_rain5_cert {n m t t0 : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hm7 : 7 ≤ m) (ht : t0 ≤ t) (hn5 : 5 ≤ m * t0 + 1)
    (yRow : YRowFn) (hS3 : checkYRowS3 yRow = true)
    (ws : List ℤ) (pack : Pack5)
    (hws : ∀ w ∈ ws, (0 : ℤ) ≤ w)
    (hpwf : packWf ws pack = true)
    (hcheck : orbitsTree7.all (fun p =>
      if patHasK4Fast p then true
      else
        match balAB20Fast m yRow p, rain5EvalPack m ws pack p with
        | (a20, b20), (s5, d4) =>
          let gv := a20 - s5
          let dv := b20 + d4
          intPos gv && intPos (((m * t0 + 1 : ℤ) - 4) * gv - dv)) = true) :
    HasRainbow c graphK4 := by
  by_contra hno
  let yW := yWOfRow yRow
  have hn5_act : 5 ≤ n := by
    have : m * t0 ≤ m * t := Nat.mul_le_mul_left m ht; omega
  let psdSum (p : Pat5) : ℤ :=
    6 * ∑ k ∈ Finset.range ws.length,
      ws.getD k 0 * ((n - 4 : ℤ) * v5S5Raw m (cutValAt pack k) p + v5D4Raw m (cutValAt pack k) p)
  have hpsd_nonneg : (0 : ℤ) ≤ ∑ u ∈ U5 n, psdSum (extractPat5 c u) := by
    dsimp only [psdSum]
    rw [← Finset.mul_sum]
    refine mul_nonneg (by decide) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    have hwk : (0 : ℤ) ≤ ws.getD k 0 := hws _ (list_getD_mem_of_lt ws 0 (Finset.mem_range.mp hk))
    rw [← Finset.mul_sum]
    exact mul_nonneg hwk (sum_rain5_psd_nonneg c hn5_act (cutValAt pack k))
  have hbal0 := sum_balance_eq_zero c hn hn5_act yW
  have htot_le : ∑ u ∈ U5 n,
      (((n - 4 : ℤ) * balA120 m yW (extractPat5 c u) - balB120 m yW (extractPat5 c u)) -
       psdSum (extractPat5 c u)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, hbal0]; omega
  have hpw : ∀ u ∈ U5 n,
      (0 : ℤ) < ((n - 4 : ℤ) * balA120 m yW (extractPat5 c u) - balB120 m yW (extractPat5 c u)) -
                psdSum (extractPat5 c u) := by
    intro u hu
    have hu_inj : Function.Injective u := (mem_filter.mp hu).2
    let p := extractPat5 c u
    have hp_val : p.Valid m := extractPat5_valid c u
    have hp_no : patHasK4Fast p = false := by
      by_contra h
      have ht' : patHasK4Fast p = true := by cases h1 : patHasK4Fast p <;> simp_all
      exact hno (hasRainbow_of_extractPat5 hu_inj (patHasK4Fast_sound ht'))
    rcases k4Free_exists_canon7 hp_val hp_no with ⟨π, σ, hq_val7, hq_mem⟩
    let q := (permPat5 π p).map (permFun σ)
    have hq_no : patHasK4Fast q = false := by
      by_contra h
      have ht' : patHasK4Fast q = true := by cases h1 : patHasK4Fast q <;> simp_all
      have hrp := Pat5.hasRainbow_perm π (Pat5.hasRainbow_recolor (permFun_injective σ) (patHasK4Fast_sound ht'))
      exact hno (hasRainbow_of_extractPat5 hu_inj hrp)
    have hok := Pat5Tree.all_sound hcheck q hq_mem
    dsimp only at hok
    rw [hq_no] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
    rw [balAB20Fast_eq m yRow hS3 q] at hok
    have hpack := rain5EvalPack_eq hm7 ws pack hpwf hq_val7
    rw [hpack] at hok
    simp only [Bool.and_eq_true] at hok
    have hge1 : (1 : ℤ) ≤ balA20Fast m yW q -
        ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) q :=
      intPos_sound hok.1
    have hge2 : (1 : ℤ) ≤ ((m * t0 + 1 : ℤ) - 4) *
        (balA20Fast m yW q - ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) q) -
        (balB20Fast m yW q + ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5D4Raw m (cutValAt pack k) q) :=
      intPos_sound hok.2
    have hA : balA120 m yW p = 6 * balA20Fast m yW q := by
      rw [← balA120_perm m yW π p, ← balA120_recolor yW σ (permPat5 π p), balA120_eq_six_mul_fast]
    have hB : balB120 m yW p = 6 * balB20Fast m yW q := by
      rw [← balB120_perm m yW π p, ← balB120_recolor yW σ (permPat5 π p), balB120_eq_six_mul_fast]
    have hpsd_eq : psdSum p =
        6 * ((n - 4 : ℤ) * (∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) q) +
             (∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5D4Raw m (cutValAt pack k) q)) := by
      dsimp only [psdSum]; congr 1
      have hterm : ∀ k ∈ Finset.range ws.length,
          ws.getD k 0 * ((n - 4 : ℤ) * v5S5Raw m (cutValAt pack k) p + v5D4Raw m (cutValAt pack k) p) =
          (n - 4 : ℤ) * (ws.getD k 0 * v5S5Raw m (cutValAt pack k) q) +
          ws.getD k 0 * v5D4Raw m (cutValAt pack k) q := by
        intro k _
        have hS : v5S5Raw m (cutValAt pack k) p = v5S5Raw m (cutValAt pack k) q := by
          dsimp only [q]; rw [v5S5Raw_recolor, v5S5Raw_perm]
        have hD : v5D4Raw m (cutValAt pack k) p = v5D4Raw m (cutValAt pack k) q := by
          dsimp only [q]; rw [v5D4Raw_recolor, v5D4Raw_perm]
        rw [hS, hD]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hA, hB, hpsd_eq]
    have hx_ge : ((m * t0 + 1 : ℤ) - 4) ≤ (n - 4 : ℤ) := by
      have : m * t0 ≤ m * t := Nat.mul_le_mul_left m ht; omega
    have hmul := mul_le_mul_of_nonneg_right hx_ge (by linarith [hge1] : (0 : ℤ) ≤
        balA20Fast m yW q - ∑ k ∈ Finset.range ws.length, ws.getD k 0 * v5S5Raw m (cutValAt pack k) q)
    linarith [hmul, hge2]
  have hU5_ne : (U5 n).Nonempty :=
    ⟨fun i : Fin 5 => ⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
  have hpos := Finset.sum_pos hpw hU5_ne
  omega


/-! ### Section K4-m11: Pure-Kernel Proof of `K_4` for `m = 11`, `t ≥ 1` (`3` 5-value cuts) -/

end Erdos811.K4Ge9
