import Erdos811.Core

namespace Erdos811

/-!
# Exact 6-Vertex Tutte–Berge Classification ($\nu(H) \le 2$)

Proves directly (zero enumeration overhead, pure elementary augmenting-path reasoning)
that every simple graph $H$ on `Fin 6` with no 3-matching is isomorphic (under `Equiv.Perm (Fin 6)`)
to a subgraph of one of the 4 canonical maximal graphs:
- `oid = 0`: $K_2 + 4K_1$ (vertex cover $\{0, 1\}$, 9 edges)
- `oid = 1`: $K_4$ with two leaves attached to vertex $0$ (cut vertex $0$, isolated $\{4, 5\}$ in $H \setminus \{0\}$, 8 edges)
- `oid = 2`: $K_5 \sqcup K_1$ (isolated vertex $5$, 10 edges)
- `oid = 3`: $K_3 \sqcup K_3$ (components $\{0, 1, 5\}$ and $\{2, 3, 4\}$, 6 edges)

Matches `canonMasks6` and `allowed_36` in `research/v1_5/certs/k23_m6_sharpened_cert.json` verbatim.
-/

/-- The 4 canonical maximal $\nu \le 2$ edge predicates on `Fin 6`, matching
`k23_m6_sharpened_cert.json` (`tutte_berge_bases[0..3]`). -/
def canonMaskAdj (oid : Fin 4) (a b : Fin 6) : Prop :=
  a ≠ b ∧ match oid with
  | 0 => a.val < 2 ∨ b.val < 2
  | 1 => a.val = 0 ∨ b.val = 0 ∨ (a.val < 4 ∧ b.val < 4)
  | 2 => a.val < 5 ∧ b.val < 5
  | 3 => ((a.val = 0 ∨ a.val = 1 ∨ a.val = 5) ∧ (b.val = 0 ∨ b.val = 1 ∨ b.val = 5)) ∨
         ((a.val = 2 ∨ a.val = 3 ∨ a.val = 4) ∧ (b.val = 2 ∨ b.val = 3 ∨ b.val = 4))

instance instDecidableCanonMaskAdj (oid : Fin 4) (a b : Fin 6) :
    Decidable (canonMaskAdj oid a b) := by
  unfold canonMaskAdj
  match oid with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => infer_instance

/-- Boolean allowed-pair predicate matching `allowed_36` in `k23_m6_sharpened_cert.json`. -/
def canonAllowed (oid : Fin 4) (a b : Fin 6) : Bool :=
  (a == b) || decide (canonMaskAdj oid a b)

/-- Given 2 distinct vertices in `Fin 6`, build a permutation sending them to any 2 distinct targets. -/
private lemma exists_perm_pair (x0 x1 y0 y1 : Fin 6) (hx : x0 ≠ x1) (hy : y0 ≠ y1) :
    ∃ π : Equiv.Perm (Fin 6), π x0 = y0 ∧ π x1 = y1 := by
  let p1 := Equiv.swap x0 y0
  have hne : p1 x1 ≠ y0 := fun h => hx (p1.injective (by simpa [p1] using h.symm))
  let p2 := Equiv.swap (p1 x1) y1
  refine ⟨p2 * p1, ?_, ?_⟩
  · change p2 (p1 x0) = y0
    rw [show p1 x0 = y0 from Equiv.swap_apply_left x0 y0]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hy
  · exact Equiv.swap_apply_left (p1 x1) y1

/-- Given 3 distinct vertices in `Fin 6`, build a permutation sending them to any 3 distinct targets. -/
private lemma exists_perm_triple (x0 x1 x2 y0 y1 y2 : Fin 6)
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2) :
    ∃ π : Equiv.Perm (Fin 6), π x0 = y0 ∧ π x1 = y1 ∧ π x2 = y2 := by
  obtain ⟨p, hp0, hp1⟩ := exists_perm_pair x0 x1 y0 y1 hx01 hy01
  have hne0 : p x2 ≠ y0 := fun h => hx02 (p.injective (hp0.trans h.symm))
  have hne1 : p x2 ≠ y1 := fun h => hx12 (p.injective (hp1.trans h.symm))
  let q := Equiv.swap (p x2) y2
  refine ⟨q * p, ?_, ?_, ?_⟩
  · change q (p x0) = y0; rw [hp0]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hne0) hy02
  · change q (p x1) = y1; rw [hp1]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hne1) hy12
  · exact Equiv.swap_apply_left (p x2) y2

/-- Every simple graph on `Fin 6` with no 3-matching satisfies one of the 4 Tutte–Berge
structural shapes. -/
private lemma tutte_berge_shapes_fin6 (adj : Fin 6 → Fin 6 → Prop)
    (hsymm : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a)
    (hno3 : ∀ a1 b1 a2 b2 a3 b3 : Fin 6,
      adj a1 b1 → adj a2 b2 → adj a3 b3 →
      List.Nodup [a1, b1, a2, b2, a3, b3] → False) :
    (∃ s0 s1 : Fin 6, s0 ≠ s1 ∧ ∀ a b, adj a b → a = s0 ∨ a = s1 ∨ b = s0 ∨ b = s1) ∨
    (∃ s a b : Fin 6, s ≠ a ∧ s ≠ b ∧ a ≠ b ∧
      ∀ x y, adj x y → x = s ∨ y = s ∨ (x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b)) ∨
    (∃ iso : Fin 6, ∀ x y, adj x y → x ≠ iso ∧ y ≠ iso) ∨
    (∃ A : Finset (Fin 6), A.card = 3 ∧ ∀ x y, adj x y → (x ∈ A ↔ y ∈ A)) := by
  classical
  have mkNo3 : ∀ {a1 b1 a2 b2 a3 b3 : Fin 6},
      a1 ≠ b1 → a1 ≠ a2 → a1 ≠ b2 → a1 ≠ a3 → a1 ≠ b3 →
      b1 ≠ a2 → b1 ≠ b2 → b1 ≠ a3 → b1 ≠ b3 →
      a2 ≠ b2 → a2 ≠ a3 → a2 ≠ b3 →
      b2 ≠ a3 → b2 ≠ b3 →
      a3 ≠ b3 →
      adj a1 b1 → adj a2 b2 → adj a3 b3 → False := by
    intro a1 b1 a2 b2 a3 b3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 e1 e2 e3
    exact hno3 a1 b1 a2 b2 a3 b3 e1 e2 e3 (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩)
  -- Helper: from 6 pairwise-distinct vertices in `Fin 6`, every `z : Fin 6` is one of them.
  have univ6 : ∀ {a1 b1 a2 b2 a3 b3 : Fin 6},
      a1 ≠ b1 → a1 ≠ a2 → a1 ≠ b2 → a1 ≠ a3 → a1 ≠ b3 →
      b1 ≠ a2 → b1 ≠ b2 → b1 ≠ a3 → b1 ≠ b3 →
      a2 ≠ b2 → a2 ≠ a3 → a2 ≠ b3 →
      b2 ≠ a3 → b2 ≠ b3 →
      a3 ≠ b3 →
      ∀ z : Fin 6, z = a1 ∨ z = b1 ∨ z = a2 ∨ z = b2 ∨ z = a3 ∨ z = b3 := by
    intro a1 b1 a2 b2 a3 b3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 z
    have hS : ({a1, b1, a2, b2, a3, b3} : Finset (Fin 6)).card = 6 := by
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    have hU := Finset.eq_univ_of_card ({a1, b1, a2, b2, a3, b3} : Finset (Fin 6))
      (by rw [hS, Fintype.card_fin])
    have hz : z ∈ ({a1, b1, a2, b2, a3, b3} : Finset (Fin 6)) := hU ▸ Finset.mem_univ z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz
  -- Helper for shape 2 (isolated vertex)
  have mkIso : ∀ iso : Fin 6, (∀ z, ¬ adj z iso) →
      (∃ i : Fin 6, ∀ a b, adj a b → a ≠ i ∧ b ≠ i) :=
    fun iso hiso => ⟨iso, fun a b hab =>
      ⟨fun ha => hiso b (ha ▸ hsymm _ _ hab), fun hb => hiso a (hb ▸ hab)⟩⟩
  -- Helper: when w1 hits both ends of a matching edge (p1, q1) alongside (p2, q2)
  have case_both : ∀ p1 q1 p2 q2 w1 w2 : Fin 6,
      p1 ≠ q1 → p1 ≠ p2 → p1 ≠ q2 → p1 ≠ w1 → p1 ≠ w2 →
      q1 ≠ p2 → q1 ≠ q2 → q1 ≠ w1 → q1 ≠ w2 →
      p2 ≠ q2 → p2 ≠ w1 → p2 ≠ w2 →
      q2 ≠ w1 → q2 ≠ w2 → w1 ≠ w2 →
      adj p1 q1 → adj p2 q2 → adj w1 p1 → adj w1 q1 →
      (∃ s0 s1 : Fin 6, s0 ≠ s1 ∧ ∀ a b, adj a b → a = s0 ∨ a = s1 ∨ b = s0 ∨ b = s1) ∨
      (∃ s a b : Fin 6, s ≠ a ∧ s ≠ b ∧ a ≠ b ∧
        ∀ a' b', adj a' b' → a' = s ∨ b' = s ∨ (a' ≠ a ∧ a' ≠ b ∧ b' ≠ a ∧ b' ≠ b)) ∨
      (∃ iso : Fin 6, ∀ a b, adj a b → a ≠ iso ∧ b ≠ iso) ∨
      (∃ A : Finset (Fin 6), A.card = 3 ∧ ∀ a b, adj a b → (a ∈ A ↔ b ∈ A)) := by
    intro p1 q1 p2 q2 w1 w2 h_p1q1 h_p1p2 h_p1q2 h_p1w1 h_p1w2
      h_q1p2 h_q1q2 h_q1w1 h_q1w2 h_p2q2 h_p2w1 h_p2w2 h_q2w1 h_q2w2 h_w1w2
      ep1 ep2 hw1p hw1q
    have hall6 := univ6 h_p1q1 h_p1p2 h_p1q2 h_p1w1 h_p1w2
      h_q1p2 h_q1q2 h_q1w1 h_q1w2 h_p2q2 h_p2w1 h_p2w2 h_q2w1 h_q2w2 h_w1w2
    have hnw1w2 : ¬ adj w1 w2 := fun h =>
      mkNo3 h_p1q1 h_p1p2 h_p1q2 h_p1w1 h_p1w2 h_q1p2 h_q1q2 h_q1w1 h_q1w2
        h_p2q2 h_p2w1 h_p2w2 h_q2w1 h_q2w2 h_w1w2 ep1 ep2 h
    have hnw2p1 : ¬ adj w2 p1 := fun h =>
      mkNo3 h_q1w1.symm h_w1w2 h_p1w1.symm h_p2w1.symm h_q2w1.symm
        h_q1w2 h_p1q1.symm h_q1p2 h_q1q2 h_p1w2.symm h_p2w2.symm h_q2w2.symm
        h_p1p2 h_p1q2 h_p2q2 hw1q h ep2
    have hnw2q1 : ¬ adj w2 q1 := fun h =>
      mkNo3 h_p1w1.symm h_w1w2 h_q1w1.symm h_p2w1.symm h_q2w1.symm
        h_p1w2 h_p1q1 h_p1p2 h_p1q2 h_q1w2.symm h_p2w2.symm h_q2w2.symm
        h_q1p2 h_q1q2 h_p2q2 hw1p h ep2
    have sub_w2 : ∀ a2 b2 : Fin 6,
        p1 ≠ a2 → p1 ≠ b2 → q1 ≠ a2 → q1 ≠ b2 →
        a2 ≠ b2 → a2 ≠ w1 → a2 ≠ w2 → b2 ≠ w1 → b2 ≠ w2 →
        adj a2 b2 → adj w2 a2 →
        (∃ s a b : Fin 6, s ≠ a ∧ s ≠ b ∧ a ≠ b ∧
          ∀ a' b', adj a' b' → a' = s ∨ b' = s ∨ (a' ≠ a ∧ a' ≠ b ∧ b' ≠ a ∧ b' ≠ b)) ∨
        (∃ A : Finset (Fin 6), A.card = 3 ∧ ∀ a b, adj a b → (a ∈ A ↔ b ∈ A)) := by
      intro a2 b2 hp1a2 hp1b2 hq1a2 hq1b2 ha2b2 ha2w1 ha2w2 hb2w1 hb2w2 ea2 hw2a
      have hall6' := univ6 h_p1q1 hp1a2 hp1b2 h_p1w1 h_p1w2 hq1a2 hq1b2 h_q1w1 h_q1w2
        ha2b2 ha2w1 ha2w2 hb2w1 hb2w2 h_w1w2
      have hnb2w1 : ¬ adj b2 w1 := fun h =>
        mkNo3 h_p1q1 h_p1w2 hp1a2 hp1b2 h_p1w1 h_q1w2 hq1a2 hq1b2 h_q1w1
          ha2w2.symm hb2w2.symm h_w1w2.symm ha2b2 ha2w1 hb2w1 ep1 hw2a h
      have hnb2p1 : ¬ adj b2 p1 := fun h =>
        mkNo3 h_q1w1.symm h_w1w2 ha2w1.symm hb2w1.symm h_p1w1.symm
          h_q1w2 hq1a2 hq1b2 h_p1q1.symm ha2w2.symm hb2w2.symm h_p1w2.symm ha2b2 hp1a2.symm hp1b2.symm hw1q hw2a h
      have hnb2q1 : ¬ adj b2 q1 := fun h =>
        mkNo3 h_p1w1.symm h_w1w2 ha2w1.symm hb2w1.symm h_q1w1.symm
          h_p1w2 hp1a2 hp1b2 h_p1q1 ha2w2.symm hb2w2.symm h_q1w2.symm ha2b2 hq1a2.symm hq1b2.symm hw1p hw2a h
      by_cases hw2b : adj w2 b2
      · have hna2w1 : ¬ adj a2 w1 := fun h =>
          mkNo3 h_p1q1 h_p1w2 hp1b2 hp1a2 h_p1w1 h_q1w2 hq1b2 hq1a2 h_q1w1
            (Ne.symm hb2w2) (Ne.symm ha2w2) (Ne.symm h_w1w2) (Ne.symm ha2b2) hb2w1 ha2w1 ep1 hw2b h
        have hna2p1 : ¬ adj a2 p1 := fun h =>
          mkNo3 (Ne.symm h_q1w1) h_w1w2 (Ne.symm hb2w1) (Ne.symm ha2w1) (Ne.symm h_p1w1)
            h_q1w2 hq1b2 hq1a2 (Ne.symm h_p1q1) (Ne.symm hb2w2) (Ne.symm ha2w2) (Ne.symm h_p1w2) (Ne.symm ha2b2) (Ne.symm hp1b2) (Ne.symm hp1a2) hw1q hw2b h
        have hna2q1 : ¬ adj a2 q1 := fun h =>
          mkNo3 (Ne.symm h_p1w1) h_w1w2 (Ne.symm hb2w1) (Ne.symm ha2w1) (Ne.symm h_q1w1)
            h_p1w2 hp1b2 hp1a2 h_p1q1 (Ne.symm hb2w2) (Ne.symm ha2w2) (Ne.symm h_q1w2) (Ne.symm ha2b2) (Ne.symm hq1b2) (Ne.symm hq1a2) hw1p hw2b h
        refine Or.inr ⟨{p1, q1, w1}, by simp [h_p1q1, h_p1w1, h_q1w1], ?_⟩
        intro u v huv
        have hmem : ∀ z : Fin 6, z ∈ ({p1, q1, w1} : Finset (Fin 6)) ↔ (z = p1 ∨ z = q1 ∨ z = w1) :=
          fun z => by simp
        rw [hmem, hmem]
        rcases hall6' u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall6' v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact (hirr _ huv).elim
          | exact Iff.rfl
          | exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
          | exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr (Or.inl rfl)⟩
          | exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => Or.inr (Or.inr rfl)⟩
          | exact (hna2p1 huv).elim | exact (hna2p1 (hsymm _ _ huv)).elim
          | exact (hna2q1 huv).elim | exact (hna2q1 (hsymm _ _ huv)).elim
          | exact (hna2w1 huv).elim | exact (hna2w1 (hsymm _ _ huv)).elim
          | exact (hnb2p1 huv).elim | exact (hnb2p1 (hsymm _ _ huv)).elim
          | exact (hnb2q1 huv).elim | exact (hnb2q1 (hsymm _ _ huv)).elim
          | exact (hnb2w1 huv).elim | exact (hnb2w1 (hsymm _ _ huv)).elim
          | exact (hnw2p1 huv).elim | exact (hnw2p1 (hsymm _ _ huv)).elim
          | exact (hnw2q1 huv).elim | exact (hnw2q1 (hsymm _ _ huv)).elim
          | exact (hnw1w2 huv).elim | exact (hnw1w2 (hsymm _ _ huv)).elim
          | exact (by simp [ha2w1, hb2w1, Ne.symm hp1a2, Ne.symm hp1b2, Ne.symm h_p1w2, Ne.symm hq1a2, Ne.symm hq1b2,
              Ne.symm h_q1w2, Ne.symm h_w1w2])
      · refine Or.inl ⟨a2, b2, w2, ha2b2, ha2w2, hb2w2, ?_⟩
        intro u v huv
        rcases hall6' u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall6' v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact (hirr _ huv).elim
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr ⟨by assumption, by assumption, by assumption, by assumption⟩)
          | exact Or.inr (Or.inr ⟨hp1b2, h_p1w2, hq1b2, h_q1w2⟩)
          | exact Or.inr (Or.inr ⟨hp1b2, h_p1w2, hb2w1.symm, h_w1w2⟩)
          | exact Or.inr (Or.inr ⟨hq1b2, h_q1w2, hp1b2, h_p1w2⟩)
          | exact Or.inr (Or.inr ⟨hq1b2, h_q1w2, hb2w1.symm, h_w1w2⟩)
          | exact Or.inr (Or.inr ⟨hb2w1.symm, h_w1w2, hp1b2, h_p1w2⟩)
          | exact Or.inr (Or.inr ⟨hb2w1.symm, h_w1w2, hq1b2, h_q1w2⟩)
          | exact (hw2b huv).elim | exact (hw2b (hsymm _ _ huv)).elim
          | exact (hnb2p1 huv).elim | exact (hnb2p1 (hsymm _ _ huv)).elim
          | exact (hnb2q1 huv).elim | exact (hnb2q1 (hsymm _ _ huv)).elim
          | exact (hnb2w1 huv).elim | exact (hnb2w1 (hsymm _ _ huv)).elim
          | exact (hnw2p1 huv).elim | exact (hnw2p1 (hsymm _ _ huv)).elim
          | exact (hnw2q1 huv).elim | exact (hnw2q1 (hsymm _ _ huv)).elim
          | exact (hnw1w2 huv).elim | exact (hnw1w2 (hsymm _ _ huv)).elim
    by_cases hw2p2 : adj w2 p2
    · rcases sub_w2 p2 q2 h_p1p2 h_p1q2 h_q1p2 h_q1q2 h_p2q2 h_p2w1 h_p2w2 h_q2w1 h_q2w2 ep2 hw2p2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · by_cases hw2q2 : adj w2 q2
      · rcases sub_w2 q2 p2 h_p1q2 h_p1p2 h_q1q2 h_q1p2 h_p2q2.symm h_q2w1 h_q2w2 h_p2w1 h_p2w2 (hsymm _ _ ep2) hw2q2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · refine Or.inr (Or.inr (Or.inl (mkIso w2 fun z => ?_)))
        rcases hall6 z with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun h => hnw2p1 (hsymm _ _ h)
        · exact fun h => hnw2q1 (hsymm _ _ h)
        · exact fun h => hw2p2 (hsymm _ _ h)
        · exact fun h => hw2q2 (hsymm _ _ h)
        · exact hnw1w2
        · exact hirr z
  -- Start with a maximum matching
  by_cases hM1 : ∃ u1 v1 : Fin 6, adj u1 v1
  · rcases hM1 with ⟨u1, v1, e1⟩
    have h1ne : u1 ≠ v1 := fun h => hirr u1 (h ▸ e1)
    by_cases hM2 : ∃ u2 v2 : Fin 6, u2 ≠ u1 ∧ u2 ≠ v1 ∧ v2 ≠ u1 ∧ v2 ≠ v1 ∧ adj u2 v2
    · rcases hM2 with ⟨u2, v2, hu2u1, hu2v1, hv2u1, hv2v1, e2⟩
      have h2ne : u2 ≠ v2 := fun h => hirr u2 (h ▸ e2)
      let S4 : Finset (Fin 6) := {u1, v1, u2, v2}
      have hS4_card : S4.card = 4 := by
        simp [S4, h1ne, Ne.symm hu2u1, Ne.symm hu2v1, Ne.symm hv2u1, Ne.symm hv2v1, h2ne]
      have hRem_card : (Finset.univ \ S4).card = 2 := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S4)
        rw [Finset.card_univ, Fintype.card_fin, hS4_card] at h
        omega
      obtain ⟨x, y, hxy, hRem_eq⟩ := Finset.card_eq_two.mp hRem_card
      have hx_not : x ∉ S4 := (Finset.mem_sdiff.mp (hRem_eq ▸ Finset.mem_insert_self x {y})).2
      have hy_not : y ∉ S4 := (Finset.mem_sdiff.mp (hRem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not hy_not
      rcases hx_not with ⟨hxu1, hxv1, hxu2, hxv2⟩
      rcases hy_not with ⟨hyu1, hyv1, hyu2, hyv2⟩
      have hnot_xy : ¬ adj x y := fun exy =>
        mkNo3 h1ne (Ne.symm hu2u1) (Ne.symm hv2u1) (Ne.symm hxu1) (Ne.symm hyu1)
          (Ne.symm hu2v1) (Ne.symm hv2v1) (Ne.symm hxv1) (Ne.symm hyv1)
          h2ne (Ne.symm hxu2) (Ne.symm hyu2) (Ne.symm hxv2) (Ne.symm hyv2) hxy e1 e2 exy
      have hno_cross1 : ¬ (adj x u1 ∧ adj y v1) := fun ⟨h1, h2⟩ =>
        mkNo3 hxu1 hxy hxv1 hxu2 hxv2 (Ne.symm hyu1) h1ne (Ne.symm hu2u1) (Ne.symm hv2u1) hyv1 hyu2 hyv2
          (Ne.symm hu2v1) (Ne.symm hv2v1) h2ne h1 h2 e2
      have hno_cross1' : ¬ (adj x v1 ∧ adj y u1) := fun ⟨h1, h2⟩ =>
        mkNo3 hxv1 hxy hxu1 hxu2 hxv2 (Ne.symm hyv1) (Ne.symm h1ne) (Ne.symm hu2v1) (Ne.symm hv2v1) hyu1 hyu2 hyv2
          (Ne.symm hu2u1) (Ne.symm hv2u1) h2ne h1 h2 e2
      have hno_cross2 : ¬ (adj x u2 ∧ adj y v2) := fun ⟨h1, h2⟩ =>
        mkNo3 hxu2 hxy hxv2 hxu1 hxv1 (Ne.symm hyu2) h2ne hu2u1 hu2v1 hyv2 hyu1 hyv1
          hv2u1 hv2v1 h1ne h1 h2 e1
      have hno_cross2' : ¬ (adj x v2 ∧ adj y u2) := fun ⟨h1, h2⟩ =>
        mkNo3 hxv2 hxy hxu2 hxu1 hxv1 (Ne.symm hyv2) (Ne.symm h2ne) hv2u1 hv2v1 hyu2 hyu1 hyv1
          hu2u1 hu2v1 h1ne h1 h2 e1
      by_cases hxi : ∀ z, ¬ adj z x
      · exact Or.inr (Or.inr (Or.inl (mkIso x hxi)))
      by_cases hyi : ∀ z, ¬ adj z y
      · exact Or.inr (Or.inr (Or.inl (mkIso y hyi)))
      -- Apply `case_both` whenever x or y hits both ends of M1 or M2
      by_cases hxb1 : adj x u1 ∧ adj x v1
      · exact case_both u1 v1 u2 v2 x y h1ne (Ne.symm hu2u1) (Ne.symm hv2u1) (Ne.symm hxu1) (Ne.symm hyu1)
          (Ne.symm hu2v1) (Ne.symm hv2v1) (Ne.symm hxv1) (Ne.symm hyv1) h2ne (Ne.symm hxu2) (Ne.symm hyu2) (Ne.symm hxv2) (Ne.symm hyv2) hxy e1 e2 hxb1.1 hxb1.2
      by_cases hyb1 : adj y u1 ∧ adj y v1
      · exact case_both u1 v1 u2 v2 y x h1ne (Ne.symm hu2u1) (Ne.symm hv2u1) (Ne.symm hyu1) (Ne.symm hxu1)
          (Ne.symm hu2v1) (Ne.symm hv2v1) (Ne.symm hyv1) (Ne.symm hxv1) h2ne (Ne.symm hyu2) (Ne.symm hxu2) (Ne.symm hyv2) (Ne.symm hxv2) (Ne.symm hxy) e1 e2 hyb1.1 hyb1.2
      by_cases hxb2 : adj x u2 ∧ adj x v2
      · exact case_both u2 v2 u1 v1 x y h2ne hu2u1 hu2v1 (Ne.symm hxu2) (Ne.symm hyu2)
          hv2u1 hv2v1 (Ne.symm hxv2) (Ne.symm hyv2) h1ne (Ne.symm hxu1) (Ne.symm hyu1) (Ne.symm hxv1) (Ne.symm hyv1) hxy e2 e1 hxb2.1 hxb2.2
      by_cases hyb2 : adj y u2 ∧ adj y v2
      · exact case_both u2 v2 u1 v1 y x h2ne hu2u1 hu2v1 (Ne.symm hyu2) (Ne.symm hxu2)
          hv2u1 hv2v1 (Ne.symm hyv2) (Ne.symm hxv2) h1ne (Ne.symm hyu1) (Ne.symm hxu1) (Ne.symm hyv1) (Ne.symm hxv1) (Ne.symm hxy) e2 e1 hyb2.1 hyb2.2
      -- Now select a1 ∈ {u1, v1}, a2 ∈ {u2, v2} so {x, y} avoids {b1, b2}.
      have hs1_ex : ∃ a1 b1 : Fin 6, (a1 = u1 ∧ b1 = v1 ∨ a1 = v1 ∧ b1 = u1) ∧
          ¬ adj x b1 ∧ ¬ adj y b1 := by
        by_cases h1 : adj x u1
        · exact ⟨u1, v1, Or.inl ⟨rfl, rfl⟩, fun h => hxb1 ⟨h1, h⟩, fun h => hno_cross1 ⟨h1, h⟩⟩
        · by_cases h2 : adj y u1
          · exact ⟨u1, v1, Or.inl ⟨rfl, rfl⟩, fun h => hno_cross1' ⟨h, h2⟩, fun h => hyb1 ⟨h2, h⟩⟩
          · exact ⟨v1, u1, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
      have hs2_ex : ∃ a2 b2 : Fin 6, (a2 = u2 ∧ b2 = v2 ∨ a2 = v2 ∧ b2 = u2) ∧
          ¬ adj x b2 ∧ ¬ adj y b2 := by
        by_cases h1 : adj x u2
        · exact ⟨u2, v2, Or.inl ⟨rfl, rfl⟩, fun h => hxb2 ⟨h1, h⟩, fun h => hno_cross2 ⟨h1, h⟩⟩
        · by_cases h2 : adj y u2
          · exact ⟨u2, v2, Or.inl ⟨rfl, rfl⟩, fun h => hno_cross2' ⟨h, h2⟩, fun h => hyb2 ⟨h2, h⟩⟩
          · exact ⟨v2, u2, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
      rcases hs1_ex with ⟨a1, b1, h1eq, hnx_b1, hny_b1⟩
      rcases hs2_ex with ⟨a2, b2, h2eq, hnx_b2, hny_b2⟩
      have hpa : a1 ≠ b1 ∧ a1 ≠ a2 ∧ a1 ≠ b2 ∧ a1 ≠ x ∧ a1 ≠ y ∧
                 b1 ≠ a2 ∧ b1 ≠ b2 ∧ b1 ≠ x ∧ b1 ≠ y ∧
                 a2 ≠ b2 ∧ a2 ≠ x ∧ a2 ≠ y ∧
                 b2 ≠ x ∧ b2 ≠ y := by
        rcases h1eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1ne, Ne.symm hu2u1, Ne.symm hv2u1, Ne.symm hxu1, Ne.symm hyu1, Ne.symm hu2v1, Ne.symm hv2v1, Ne.symm hxv1, Ne.symm hyv1, h2ne, Ne.symm hxu2, Ne.symm hyu2, Ne.symm hxv2, Ne.symm hyv2⟩
        · exact ⟨h1ne, Ne.symm hv2u1, Ne.symm hu2u1, Ne.symm hxu1, Ne.symm hyu1, Ne.symm hv2v1, Ne.symm hu2v1, Ne.symm hxv1, Ne.symm hyv1, Ne.symm h2ne, Ne.symm hxv2, Ne.symm hyv2, Ne.symm hxu2, Ne.symm hyu2⟩
        · exact ⟨Ne.symm h1ne, Ne.symm hu2v1, Ne.symm hv2v1, Ne.symm hxv1, Ne.symm hyv1, Ne.symm hu2u1, Ne.symm hv2u1, Ne.symm hxu1, Ne.symm hyu1, h2ne, Ne.symm hxu2, Ne.symm hyu2, Ne.symm hxv2, Ne.symm hyv2⟩
        · exact ⟨Ne.symm h1ne, Ne.symm hv2v1, Ne.symm hu2v1, Ne.symm hxv1, Ne.symm hyv1, Ne.symm hv2u1, Ne.symm hu2u1, Ne.symm hxu1, Ne.symm hyu1, Ne.symm h2ne, Ne.symm hxv2, Ne.symm hyv2, Ne.symm hxu2, Ne.symm hyu2⟩
      rcases hpa with ⟨ha1b1, ha1a2, ha1b2, ha1x, ha1y, hb1a2, hb1b2, hb1x, hb1y, ha2b2, ha2x, ha2y, hb2x, hb2y⟩
      have hall_ab := univ6 ha1b1 ha1a2 ha1b2 ha1x ha1y hb1a2 hb1b2 hb1x hb1y ha2b2 ha2x ha2y hb2x hb2y hxy
      by_cases hb1b2_e : adj b1 b2
      · have hno_d1 : ¬ (adj x a1 ∧ adj y a2) := fun ⟨h1, h2⟩ =>
          mkNo3 (Ne.symm ha1x) hxy (Ne.symm ha2x) (Ne.symm hb1x) (Ne.symm hb2x) ha1y ha1a2 ha1b1 ha1b2
            (Ne.symm ha2y) (Ne.symm hb1y) (Ne.symm hb2y) (Ne.symm hb1a2) ha2b2 hb1b2 h1 h2 hb1b2_e
        have hno_d2 : ¬ (adj x a2 ∧ adj y a1) := fun ⟨h1, h2⟩ =>
          mkNo3 (Ne.symm ha2x) hxy (Ne.symm ha1x) (Ne.symm hb1x) (Ne.symm hb2x) ha2y (Ne.symm ha1a2) (Ne.symm hb1a2) ha2b2
            (Ne.symm ha1y) (Ne.symm hb1y) (Ne.symm hb2y) ha1b1 ha1b2 hb1b2 h1 h2 hb1b2_e
        have hx_12 : adj x a1 ∨ adj x a2 := by
          by_contra h; push Not at h; apply hxi; intro z
          rcases hall_ab z with rfl | rfl | rfl | rfl | rfl | rfl
          · exact fun ha => h.1 (hsymm _ _ ha)
          · exact fun ha => hnx_b1 (hsymm _ _ ha)
          · exact fun ha => h.2 (hsymm _ _ ha)
          · exact fun ha => hnx_b2 (hsymm _ _ ha)
          · exact hirr z
          · exact fun ha => hnot_xy (hsymm _ _ ha)
        have hy_12 : adj y a1 ∨ adj y a2 := by
          by_contra h; push Not at h; apply hyi; intro z
          rcases hall_ab z with rfl | rfl | rfl | rfl | rfl | rfl
          · exact fun ha => h.1 (hsymm _ _ ha)
          · exact fun ha => hny_b1 (hsymm _ _ ha)
          · exact fun ha => h.2 (hsymm _ _ ha)
          · exact fun ha => hny_b2 (hsymm _ _ ha)
          · exact hnot_xy
          · exact hirr z
        rcases hx_12 with hx1 | hx2
        · have hny2 : ¬ adj y a2 := fun h => hno_d1 ⟨hx1, h⟩
          have hy1 : adj y a1 := hy_12.resolve_right hny2
          have hnx2 : ¬ adj x a2 := fun h => hno_d2 ⟨h, hy1⟩
          refine Or.inr (Or.inl ⟨a1, x, y, ha1x, ha1y, hxy, ?_⟩)
          intro u v huv
          rcases hall_ab u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hall_ab v with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact (hirr _ huv).elim
            | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
            | exact (hnx_b1 huv).elim | exact (hnx_b1 (hsymm _ _ huv)).elim
            | exact (hny_b1 huv).elim | exact (hny_b1 (hsymm _ _ huv)).elim
            | exact (hnx_b2 huv).elim | exact (hnx_b2 (hsymm _ _ huv)).elim
            | exact (hny_b2 huv).elim | exact (hny_b2 (hsymm _ _ huv)).elim
            | exact (hnx2 huv).elim | exact (hnx2 (hsymm _ _ huv)).elim
            | exact (hny2 huv).elim | exact (hny2 (hsymm _ _ huv)).elim
            | exact (hnot_xy huv).elim | exact (hnot_xy (hsymm _ _ huv)).elim
            | exact Or.inr (Or.inr ⟨hb1x, hb1y, ha2x, ha2y⟩)
            | exact Or.inr (Or.inr ⟨hb1x, hb1y, hb2x, hb2y⟩)
            | exact Or.inr (Or.inr ⟨ha2x, ha2y, hb1x, hb1y⟩)
            | exact Or.inr (Or.inr ⟨ha2x, ha2y, hb2x, hb2y⟩)
            | exact Or.inr (Or.inr ⟨hb2x, hb2y, hb1x, hb1y⟩)
            | exact Or.inr (Or.inr ⟨hb2x, hb2y, ha2x, ha2y⟩)
        · have hny1 : ¬ adj y a1 := fun h => hno_d2 ⟨hx2, h⟩
          have hy2 : adj y a2 := hy_12.resolve_left hny1
          have hnx1 : ¬ adj x a1 := fun h => hno_d1 ⟨h, hy2⟩
          refine Or.inr (Or.inl ⟨a2, x, y, ha2x, ha2y, hxy, ?_⟩)
          intro u v huv
          rcases hall_ab u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hall_ab v with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact (hirr _ huv).elim
            | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
            | exact (hnx_b1 huv).elim | exact (hnx_b1 (hsymm _ _ huv)).elim
            | exact (hny_b1 huv).elim | exact (hny_b1 (hsymm _ _ huv)).elim
            | exact (hnx_b2 huv).elim | exact (hnx_b2 (hsymm _ _ huv)).elim
            | exact (hny_b2 huv).elim | exact (hny_b2 (hsymm _ _ huv)).elim
            | exact (hnx1 huv).elim | exact (hnx1 (hsymm _ _ huv)).elim
            | exact (hny1 huv).elim | exact (hny1 (hsymm _ _ huv)).elim
            | exact (hnot_xy huv).elim | exact (hnot_xy (hsymm _ _ huv)).elim
            | exact Or.inr (Or.inr ⟨ha1x, ha1y, hb1x, hb1y⟩)
            | exact Or.inr (Or.inr ⟨ha1x, ha1y, hb2x, hb2y⟩)
            | exact Or.inr (Or.inr ⟨hb1x, hb1y, ha1x, ha1y⟩)
            | exact Or.inr (Or.inr ⟨hb1x, hb1y, hb2x, hb2y⟩)
            | exact Or.inr (Or.inr ⟨hb2x, hb2y, ha1x, ha1y⟩)
            | exact Or.inr (Or.inr ⟨hb2x, hb2y, hb1x, hb1y⟩)
      · refine Or.inl ⟨a1, a2, ha1a2, ?_⟩
        intro u v huv
        rcases hall_ab u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall_ab v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact (hirr _ huv).elim
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
          | exact (hnx_b1 huv).elim | exact (hnx_b1 (hsymm _ _ huv)).elim
          | exact (hny_b1 huv).elim | exact (hny_b1 (hsymm _ _ huv)).elim
          | exact (hnx_b2 huv).elim | exact (hnx_b2 (hsymm _ _ huv)).elim
          | exact (hny_b2 huv).elim | exact (hny_b2 (hsymm _ _ huv)).elim
          | exact (hb1b2_e huv).elim | exact (hb1b2_e (hsymm _ _ huv)).elim
          | exact (hnot_xy huv).elim | exact (hnot_xy (hsymm _ _ huv)).elim
    · refine Or.inl ⟨u1, v1, h1ne, ?_⟩
      intro a b hab
      by_contra h
      push Not at h
      exact hM2 ⟨a, b, h.1, h.2.1, h.2.2.1, h.2.2.2, hab⟩
  · refine Or.inl ⟨0, 1, by decide, ?_⟩
    intro a b hab
    exact (hM1 ⟨a, b, hab⟩).elim

/-- Master 6-vertex Tutte–Berge orbit classification theorem:
Every symmetric irreflexive relation on `Fin 6` with no 3-matching maps via some
`π ∈ S_6` into one of the 4 canonical maximal graphs `canonMaskAdj oid`. -/
theorem tutte_berge_canon_fin6 (adj : Fin 6 → Fin 6 → Prop)
    (hsymm : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a)
    (hno3 : ∀ a1 b1 a2 b2 a3 b3 : Fin 6,
      adj a1 b1 → adj a2 b2 → adj a3 b3 →
      List.Nodup [a1, b1, a2, b2, a3, b3] → False) :
    ∃ (oid : Fin 4) (π : Equiv.Perm (Fin 6)),
      ∀ a b : Fin 6, adj a b → canonMaskAdj oid (π a) (π b) := by
  rcases tutte_berge_shapes_fin6 adj hsymm hirr hno3 with
    ⟨s0, s1, hne, hcov⟩ | ⟨s, a, b, hsa, hsb, hab, hcov⟩ | ⟨iso, hcov⟩ | ⟨A, hA, hcov⟩
  · obtain ⟨π, h0, h1⟩ := exists_perm_pair s0 s1 0 1 hne (by decide)
    refine ⟨0, π, fun x y hxy => ⟨fun heq => hirr x ((π.injective heq) ▸ hxy), ?_⟩⟩
    rcases hcov x y hxy with rfl | rfl | rfl | rfl
    · left; rw [h0]; decide
    · left; rw [h1]; decide
    · right; rw [h0]; decide
    · right; rw [h1]; decide
  · obtain ⟨π, hs, ha, hb⟩ := exists_perm_triple s a b 0 4 5 hsa hsb hab (by decide) (by decide) (by decide)
    refine ⟨1, π, fun x y hxy => ⟨fun heq => hirr x ((π.injective heq) ▸ hxy), ?_⟩⟩
    rcases hcov x y hxy with rfl | rfl | ⟨hxa, hxb, hya, hyb⟩
    · left; rw [hs]; rfl
    · right; left; rw [hs]; rfl
    · right; right
      have h4x : π x ≠ 4 := fun h => hxa (π.injective (h.trans ha.symm))
      have h5x : π x ≠ 5 := fun h => hxb (π.injective (h.trans hb.symm))
      have h4y : π y ≠ 4 := fun h => hya (π.injective (h.trans ha.symm))
      have h5y : π y ≠ 5 := fun h => hyb (π.injective (h.trans hb.symm))
      omega
  · let π := Equiv.swap iso 5
    refine ⟨2, π, fun x y hxy => ⟨fun heq => hirr x ((π.injective heq) ▸ hxy), ?_⟩⟩
    obtain ⟨hx, hy⟩ := hcov x y hxy
    have hpx : π x ≠ 5 := fun h => hx (π.injective (h.trans (Equiv.swap_apply_left iso 5).symm))
    have hpy : π y ≠ 5 := fun h => hy (π.injective (h.trans (Equiv.swap_apply_left iso 5).symm))
    omega
  · obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := Finset.card_eq_three.mp hA
    obtain ⟨π, ha, hb, hc⟩ := exists_perm_triple a b c 0 1 5 hab hac hbc (by decide) (by decide) (by decide)
    have hmem_iff : ∀ z : Fin 6, z ∈ A ↔ (π z = 0 ∨ π z = 1 ∨ π z = 5) := by
      intro z
      rw [hAeq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr hc)
      · rintro (h | h | h)
        · exact Or.inl (π.injective (h.trans ha.symm))
        · exact Or.inr (Or.inl (π.injective (h.trans hb.symm)))
        · exact Or.inr (Or.inr (π.injective (h.trans hc.symm)))
    refine ⟨3, π, fun x y hxy => ⟨fun heq => hirr x ((π.injective heq) ▸ hxy), ?_⟩⟩
    have hiff := hcov x y hxy
    by_cases hx : x ∈ A
    · left
      have hx' := (hmem_iff x).mp hx
      have hy' := (hmem_iff y).mp (hiff.mp hx)
      omega
    · right
      have hx' : ¬ (π x = 0 ∨ π x = 1 ∨ π x = 5) := mt (hmem_iff x).mpr hx
      have hy' : ¬ (π y = 0 ∨ π y = 1 ∨ π y = 5) := mt (hmem_iff y).mpr (fun hy => hx (hiff.mpr hy))
      omega

/-- Corollary for a balanced 6-coloring avoiding rainbow $K_{2,3}$:
for every distinct pair `u ≠ v`, there exists a canonical mask `oid : Fin 4` and a color
permutation `π : Equiv.Perm (Fin 6)` such that EVERY cherry `w ≠ u, v` has its permuted
color pair `(π (c u w), π (c v w))` inside `canonAllowed oid`! -/
theorem pair_color_mask_of_no_K23 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hno : ¬ HasRainbow c graphK23) {u v : Fin n} (huv : u ≠ v) :
    ∃ (oid : Fin 4) (π : Equiv.Perm (Fin 6)),
      ∀ w : Fin n, w ≠ u → w ≠ v →
        canonAllowed oid (π (c.color u w)) (π (c.color v w)) = true := by
  let adj (a b : Fin 6) : Prop :=
    a ≠ b ∧ ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧
      ((c.color u w = a ∧ c.color v w = b) ∨ (c.color u w = b ∧ c.color v w = a))
  have hsymm : ∀ a b, adj a b → adj b a := by
    rintro a b ⟨hne, w, hwu, hwv, h | h⟩
    · exact ⟨hne.symm, w, hwu, hwv, Or.inr h⟩
    · exact ⟨hne.symm, w, hwu, hwv, Or.inl h⟩
  have hirr : ∀ a, ¬ adj a a := fun _ ⟨hne, _⟩ => hne rfl
  have hno3 : ∀ a1 b1 a2 b2 a3 b3 : Fin 6,
      adj a1 b1 → adj a2 b2 → adj a3 b3 →
      List.Nodup [a1, b1, a2, b2, a3, b3] → False := by
    rintro a1 b1 a2 b2 a3 b3 ⟨_, w1, hw1u, hw1v, h1⟩ ⟨_, w2, hw2u, hw2v, h2⟩ ⟨_, w3, hw3u, hw3v, h3⟩ hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    obtain ⟨⟨h_a1b1, h_a1a2, h_a1b2, h_a1a3, h_a1b3⟩, ⟨h_b1a2, h_b1b2, h_b1a3, h_b1b3⟩,
            ⟨h_a2b2, h_a2a3, h_a2b3⟩, ⟨h_b2a3, h_b2b3⟩, h_a3b3⟩ := hnd
    have hdisj : ∀ (x y p q : Fin 6),
        (x = a1 ∧ y = b1 ∨ x = b1 ∧ y = a1) → (p = a2 ∧ q = b2 ∨ p = b2 ∧ q = a2) →
        x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q := by
      rintro x y p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    have h12 := hdisj _ _ _ _ h1 h2
    have h13 : c.color u w1 ≠ c.color u w3 ∧ c.color u w1 ≠ c.color v w3 ∧
               c.color v w1 ≠ c.color u w3 ∧ c.color v w1 ≠ c.color v w3 := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    have h23 : c.color u w2 ≠ c.color u w3 ∧ c.color u w2 ≠ c.color v w3 ∧
               c.color v w2 ≠ c.color u w3 ∧ c.color v w2 ≠ c.color v w3 := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    have h1ne : c.color u w1 ≠ c.color v w1 := by
      rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact h_a1b1
      · exact Ne.symm h_a1b1
    have h2ne : c.color u w2 ≠ c.color v w2 := by
      rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact h_a2b2
      · exact Ne.symm h_a2b2
    have h3ne : c.color u w3 ≠ c.color v w3 := by
      rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact h_a3b3
      · exact Ne.symm h_a3b3
    have hw12 : w1 ≠ w2 := fun h => h12.1 (by rw [h])
    have hw13 : w1 ≠ w3 := fun h => h13.1 (by rw [h])
    have hw23 : w2 ≠ w3 := fun h => h23.1 (by rw [h])
    let f : Fin 5 → Fin n := fun
      | 0 => u | 1 => v | 2 => w1 | 3 => w2 | 4 => w3
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
        first
          | rfl
          | exact (huv hij).elim | exact (huv hij.symm).elim
          | exact (hw1u hij).elim | exact (hw1u hij.symm).elim
          | exact (hw1v hij).elim | exact (hw1v hij.symm).elim
          | exact (hw2u hij).elim | exact (hw2u hij.symm).elim
          | exact (hw2v hij).elim | exact (hw2v hij.symm).elim
          | exact (hw3u hij).elim | exact (hw3u hij.symm).elim
          | exact (hw3v hij).elim | exact (hw3v hij.symm).elim
          | exact (hw12 hij).elim | exact (hw12 hij.symm).elim
          | exact (hw13 hij).elim | exact (hw13 hij.symm).elim
          | exact (hw23 hij).elim | exact (hw23 hij.symm).elim
    -- All 6 edges of K_{2,3} have pairwise distinct colors
    have hcol_ne : ∀ (a b d e : Fin 5), graphK23.Adj a b → graphK23.Adj d e →
        s(a, b) ≠ s(d, e) → c.color (f a) (f b) ≠ c.color (f d) (f e) := by
      intro a b d e h1' h2' hne'
      have hval : ∀ (x y : Fin 5), graphK23.Adj x y →
          ((x = 0 ∧ y = 2 ∨ y = 0 ∧ x = 2) ∧ c.color (f x) (f y) = c.color u w1) ∨
          ((x = 1 ∧ y = 2 ∨ y = 1 ∧ x = 2) ∧ c.color (f x) (f y) = c.color v w1) ∨
          ((x = 0 ∧ y = 3 ∨ y = 0 ∧ x = 3) ∧ c.color (f x) (f y) = c.color u w2) ∨
          ((x = 1 ∧ y = 3 ∨ y = 1 ∧ x = 3) ∧ c.color (f x) (f y) = c.color v w2) ∨
          ((x = 0 ∧ y = 4 ∨ y = 0 ∧ x = 4) ∧ c.color (f x) (f y) = c.color u w3) ∨
          ((x = 1 ∧ y = 4 ∨ y = 1 ∧ x = 4) ∧ c.color (f x) (f y) = c.color v w3) := by
        intro x y hxy
        fin_cases x <;> fin_cases y
        all_goals
          first
            | (exfalso; revert hxy; decide)
            | (left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
            | (left; exact ⟨Or.inr ⟨rfl, rfl⟩, c.symm w1 u⟩)
            | (right; left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
            | (right; left; exact ⟨Or.inr ⟨rfl, rfl⟩, c.symm w1 v⟩)
            | (right; right; left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
            | (right; right; left; exact ⟨Or.inr ⟨rfl, rfl⟩, c.symm w2 u⟩)
            | (right; right; right; left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
            | (right; right; right; left; exact ⟨Or.inr ⟨rfl, rfl⟩, c.symm w2 v⟩)
            | (right; right; right; right; left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
            | (right; right; right; right; left; exact ⟨Or.inr ⟨rfl, rfl⟩, c.symm w3 u⟩)
            | (right; right; right; right; right; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
            | (right; right; right; right; right; exact ⟨Or.inr ⟨rfl, rfl⟩, c.symm w3 v⟩)
      rcases hval a b h1' with ⟨p1, e1⟩ | ⟨p1, e1⟩ | ⟨p1, e1⟩ | ⟨p1, e1⟩ | ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
      rcases hval d e h2' with ⟨p2, e2⟩ | ⟨p2, e2⟩ | ⟨p2, e2⟩ | ⟨p2, e2⟩ | ⟨p2, e2⟩ | ⟨p2, e2⟩ <;>
      rw [e1, e2] <;>
      first
        | exact h1ne | exact h1ne.symm
        | exact h2ne | exact h2ne.symm
        | exact h3ne | exact h3ne.symm
        | exact h12.1 | exact h12.1.symm | exact h12.2.1 | exact h12.2.1.symm
        | exact h12.2.2.1 | exact h12.2.2.1.symm | exact h12.2.2.2 | exact h12.2.2.2.symm
        | exact h13.1 | exact h13.1.symm | exact h13.2.1 | exact h13.2.1.symm
        | exact h13.2.2.1 | exact h13.2.2.1.symm | exact h13.2.2.2 | exact h13.2.2.2.symm
        | exact h23.1 | exact h23.1.symm | exact h23.2.1 | exact h23.2.1.symm
        | exact h23.2.2.1 | exact h23.2.2.1.symm | exact h23.2.2.2 | exact h23.2.2.2.symm
        | (rcases p1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases p2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact (hne' (by simp [Sym2.eq_swap])).elim)
    apply hno
    refine ⟨⟨f, hf_inj⟩, ?_⟩
    intro i1 j1 i2 j2 he1 he2 heq
    by_contra hne
    exact hcol_ne i1 j1 i2 j2 he1 he2 hne heq
  obtain ⟨oid, π, hπ⟩ := tutte_berge_canon_fin6 adj hsymm hirr hno3
  refine ⟨oid, π, fun w hwu hwv => ?_⟩
  unfold canonAllowed
  by_cases heq : c.color u w = c.color v w
  · simp [heq]
  · have hm : canonMaskAdj oid (π (c.color u w)) (π (c.color v w)) :=
      hπ _ _ ⟨heq, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩
    simp [hm]

end Erdos811
