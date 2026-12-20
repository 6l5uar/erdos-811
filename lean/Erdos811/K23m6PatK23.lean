import Erdos811.K23m6Dir3Data
import Erdos811.K5MinusP4OrbitsBridge

namespace Erdos811

/-!
# Rainbow `K_{2,3}` Pattern Check & `H3_dir` Cut Functional on `Pat5`

Defines:
- `patHasK23Bool (p : Pat5) : Bool` with soundness `patHasK23_of_bool`.
- `dir3CutSum10 (p : Pat5) : Int` summing `dir3Weight` over the 10 unordered pairs `{u < v}` in `Fin 5`.
- Exact `S_5` permutation invariance and `S_6` recoloring invariance of `dir3CutSum10`.
-/

def k23PairConfigs : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) := [
  (0, 1, 2, 3, 4), (0, 2, 1, 3, 4), (0, 3, 1, 2, 4), (0, 4, 1, 2, 3),
  (1, 2, 0, 3, 4), (1, 3, 0, 2, 4), (1, 4, 0, 2, 3),
  (2, 3, 0, 1, 4), (2, 4, 0, 1, 3),
  (3, 4, 0, 1, 2)
]

def isK23Rainbow (p : Pat5) (u v w1 w2 w3 : Fin 5) : Bool :=
  let c0 := p.edge u w1; let c1 := p.edge u w2; let c2 := p.edge u w3
  let c3 := p.edge v w1; let c4 := p.edge v w2; let c5 := p.edge v w3
  (c0 != c1) && (c0 != c2) && (c0 != c3) && (c0 != c4) && (c0 != c5) &&
  (c1 != c2) && (c1 != c3) && (c1 != c4) && (c1 != c5) &&
  (c2 != c3) && (c2 != c4) && (c2 != c5) &&
  (c3 != c4) && (c3 != c5) &&
  (c4 != c5)

def patHasK23Bool (p : Pat5) : Bool :=
  k23PairConfigs.any fun (u, v, w1, w2, w3) => isK23Rainbow p u v w1 w2 w3

private lemma hasRainbow_k23_of_cfg (p : Pat5) (u v w1 w2 w3 : Fin 5)
    (hnd : List.Nodup [u, v, w1, w2, w3])
    (h : isK23Rainbow p u v w1 w2 w3 = true) :
    p.HasRainbow graphK23 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨huv, huw1, huw2, huw3⟩, ⟨hvw1, hvw2, hvw3⟩, ⟨hw12, hw13⟩, hw23⟩
  unfold isK23Rainbow at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
  let f : Fin 5 → Fin 5 := fun
    | 0 => u | 1 => v | 2 => w1 | 3 => w2 | 4 => w3
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
      first
        | rfl
        | exact (huv hij).elim | exact (huv hij.symm).elim
        | exact (huw1 hij).elim | exact (huw1 hij.symm).elim
        | exact (huw2 hij).elim | exact (huw2 hij.symm).elim
        | exact (huw3 hij).elim | exact (huw3 hij.symm).elim
        | exact (hvw1 hij).elim | exact (hvw1 hij.symm).elim
        | exact (hvw2 hij).elim | exact (hvw2 hij.symm).elim
        | exact (hvw3 hij).elim | exact (hvw3 hij.symm).elim
        | exact (hw12 hij).elim | exact (hw12 hij.symm).elim
        | exact (hw13 hij).elim | exact (hw13 hij.symm).elim
        | exact (hw23 hij).elim | exact (hw23 hij.symm).elim
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro i1 j1 i2 j2 he1 he2 heq
  have hval : ∀ (x y : Fin 5), graphK23.Adj x y →
      ((x = 0 ∧ y = 2 ∨ y = 0 ∧ x = 2) ∧ p.edge (f x) (f y) = p.edge u w1) ∨
      ((x = 0 ∧ y = 3 ∨ y = 0 ∧ x = 3) ∧ p.edge (f x) (f y) = p.edge u w2) ∨
      ((x = 0 ∧ y = 4 ∨ y = 0 ∧ x = 4) ∧ p.edge (f x) (f y) = p.edge u w3) ∨
      ((x = 1 ∧ y = 2 ∨ y = 1 ∧ x = 2) ∧ p.edge (f x) (f y) = p.edge v w1) ∨
      ((x = 1 ∧ y = 3 ∨ y = 1 ∧ x = 3) ∧ p.edge (f x) (f y) = p.edge v w2) ∨
      ((x = 1 ∧ y = 4 ∨ y = 1 ∧ x = 4) ∧ p.edge (f x) (f y) = p.edge v w3) := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals
      first
        | (exfalso; revert hxy; decide)
        | (left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
        | (left; exact ⟨Or.inr ⟨rfl, rfl⟩, p.edge_symm w1 u⟩)
        | (right; left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
        | (right; left; exact ⟨Or.inr ⟨rfl, rfl⟩, p.edge_symm w2 u⟩)
        | (right; right; left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
        | (right; right; left; exact ⟨Or.inr ⟨rfl, rfl⟩, p.edge_symm w3 u⟩)
        | (right; right; right; left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
        | (right; right; right; left; exact ⟨Or.inr ⟨rfl, rfl⟩, p.edge_symm w1 v⟩)
        | (right; right; right; right; left; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
        | (right; right; right; right; left; exact ⟨Or.inr ⟨rfl, rfl⟩, p.edge_symm w2 v⟩)
        | (right; right; right; right; right; exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
        | (right; right; right; right; right; exact ⟨Or.inr ⟨rfl, rfl⟩, p.edge_symm w3 v⟩)
  change p.edge (f i1) (f j1) = p.edge (f i2) (f j2) at heq
  rcases hval i1 j1 he1 with ⟨p1, e1⟩ | ⟨p1, e1⟩ | ⟨p1, e1⟩ | ⟨p1, e1⟩ | ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
  rcases hval i2 j2 he2 with ⟨p2, e2⟩ | ⟨p2, e2⟩ | ⟨p2, e2⟩ | ⟨p2, e2⟩ | ⟨p2, e2⟩ | ⟨p2, e2⟩ <;>
  rw [e1, e2] at heq <;>
  first
    | (exact (h01 heq).elim) | (exact (h01 heq.symm).elim)
    | (exact (h02 heq).elim) | (exact (h02 heq.symm).elim)
    | (exact (h03 heq).elim) | (exact (h03 heq.symm).elim)
    | (exact (h04 heq).elim) | (exact (h04 heq.symm).elim)
    | (exact (h05 heq).elim) | (exact (h05 heq.symm).elim)
    | (exact (h12 heq).elim) | (exact (h12 heq.symm).elim)
    | (exact (h13 heq).elim) | (exact (h13 heq.symm).elim)
    | (exact (h14 heq).elim) | (exact (h14 heq.symm).elim)
    | (exact (h15 heq).elim) | (exact (h15 heq.symm).elim)
    | (exact (h23 heq).elim) | (exact (h23 heq.symm).elim)
    | (exact (h24 heq).elim) | (exact (h24 heq.symm).elim)
    | (exact (h25 heq).elim) | (exact (h25 heq.symm).elim)
    | (exact (h34 heq).elim) | (exact (h34 heq.symm).elim)
    | (exact (h35 heq).elim) | (exact (h35 heq.symm).elim)
    | (exact (h45 heq).elim) | (exact (h45 heq.symm).elim)
    | (rcases p1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases p2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap])

theorem patHasK23_of_bool {p : Pat5} (h : patHasK23Bool p = true) :
    p.HasRainbow graphK23 := by
  unfold patHasK23Bool at h
  simp only [List.any_eq_true] at h
  obtain ⟨⟨u, v, w1, w2, w3⟩, hmem, hr⟩ := h
  have hnd : List.Nodup [u, v, w1, w2, w3] := by
    have hall : k23PairConfigs.all (fun t => decide (List.Nodup [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2])) = true := by
      decide +kernel
    exact decide_eq_true_iff.mp (List.all_eq_true.mp hall _ hmem)
  exact hasRainbow_k23_of_cfg p u v w1 w2 w3 hnd hr

/-! ### `dir3Weight` Symmetry & `dir3CutSum10` -/

lemma wDirIntList_ge_neg100 : ∀ w ∈ wDirIntList, (-100 : Int) ≤ w := by
  have h : wDirIntList.all (fun w => decide ((-100 : Int) ≤ w)) = true := by decide +kernel
  intro w hw
  exact decide_eq_true_iff.mp (List.all_eq_true.mp h w hw)

lemma dir3Weight_ge_neg100 (p1 p2 p3 : Nat) : (-100 : Int) ≤ dir3Weight p1 p2 p3 := by
  unfold dir3Weight
  by_cases hlen : dir3OrbitIdx p1 p2 p3 < wDirIntList.length
  · rw [getElem!_pos wDirIntList _ hlen]
    exact wDirIntList_ge_neg100 _ (List.getElem_mem hlen)
  · rw [getElem!_neg wDirIntList _ hlen]
    decide

def dir3TermOfCfg (p : Pat5) (cfg : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Int :=
  let (u, v, w1, w2, w3) := cfg
  dir3Weight ((p.edge u w1 % 6) * 6 + p.edge v w1 % 6)
             ((p.edge u w2 % 6) * 6 + p.edge v w2 % 6)
             ((p.edge u w3 % 6) * 6 + p.edge v w3 % 6)

def dir3CutSum10 (p : Pat5) : Int :=
  (k23PairConfigs.map (dir3TermOfCfg p)).sum

lemma canonDir3Tuple_swap (a1 b1 a2 b2 a3 b3 : Nat) :
    canonDir3Tuple b1 a1 b2 a2 b3 a3 = canonDir3Tuple a1 b1 a2 b2 a3 b3 := by
  unfold canonDir3Tuple
  dsimp only
  ac_rfl

lemma canonDir3Tuple_swap12 (a1 b1 a2 b2 a3 b3 : Nat) :
    canonDir3Tuple a2 b2 a1 b1 a3 b3 = canonDir3Tuple a1 b1 a2 b2 a3 b3 := by
  unfold canonDir3Tuple
  dsimp only
  ac_rfl

lemma canonDir3Tuple_swap23 (a1 b1 a2 b2 a3 b3 : Nat) :
    canonDir3Tuple a1 b1 a3 b3 a2 b2 = canonDir3Tuple a1 b1 a2 b2 a3 b3 := by
  unfold canonDir3Tuple
  dsimp only
  ac_rfl

lemma dir3Weight_swap (a1 b1 a2 b2 a3 b3 : Fin 6) :
    dir3Weight (b1.val * 6 + a1.val) (b2.val * 6 + a2.val) (b3.val * 6 + a3.val) =
    dir3Weight (a1.val * 6 + b1.val) (a2.val * 6 + b2.val) (a3.val * 6 + b3.val) := by
  unfold dir3Weight dir3OrbitIdx
  have hdiv : ∀ (x y : Fin 6), (x.val * 6 + y.val) / 6 = x.val ∧ (x.val * 6 + y.val) % 6 = y.val :=
    fun x y => ⟨by omega, by omega⟩
  rw [(hdiv b1 a1).1, (hdiv b1 a1).2, (hdiv b2 a2).1, (hdiv b2 a2).2, (hdiv b3 a3).1, (hdiv b3 a3).2,
      (hdiv a1 b1).1, (hdiv a1 b1).2, (hdiv a2 b2).1, (hdiv a2 b2).2, (hdiv a3 b3).1, (hdiv a3 b3).2,
      canonDir3Tuple_swap]

lemma dir3Weight_swap12 (p1 p2 p3 : Nat) :
    dir3Weight p2 p1 p3 = dir3Weight p1 p2 p3 := by
  unfold dir3Weight dir3OrbitIdx
  rw [canonDir3Tuple_swap12]

lemma dir3Weight_swap23 (p1 p2 p3 : Nat) :
    dir3Weight p1 p3 p2 = dir3Weight p1 p2 p3 := by
  unfold dir3Weight dir3OrbitIdx
  rw [canonDir3Tuple_swap23]

lemma dir3Weight_swap13 (p1 p2 p3 : Nat) :
    dir3Weight p3 p2 p1 = dir3Weight p1 p2 p3 := by
  calc dir3Weight p3 p2 p1 = dir3Weight p2 p3 p1 := dir3Weight_swap12 p2 p3 p1
    _ = dir3Weight p2 p1 p3 := dir3Weight_swap23 p2 p1 p3
    _ = dir3Weight p1 p2 p3 := dir3Weight_swap12 p1 p2 p3

/-- Sum of `dir3Weight` over all ordered distinct triples `(w1, w2, w3)` in `V \ {u, v}`. -/
def dir3PairOrderedSum (p : Pat5) (u v : Fin 5) : Int :=
  ∑ w1 : Fin 5, ∑ w2 : Fin 5, ∑ w3 : Fin 5,
    if w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v ∧ w3 ≠ u ∧ w3 ≠ v ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 then
      dir3Weight ((p.edge u w1 % 6) * 6 + p.edge v w1 % 6)
                 ((p.edge u w2 % 6) * 6 + p.edge v w2 % 6)
                 ((p.edge u w3 % 6) * 6 + p.edge v w3 % 6)
    else 0

private lemma dir3PairOrderedSum_swap_uv (p : Pat5) (u v : Fin 5) :
    dir3PairOrderedSum p v u = dir3PairOrderedSum p u v := by
  unfold dir3PairOrderedSum
  refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w3 _ => ?_
  by_cases hc : w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v ∧ w3 ≠ u ∧ w3 ≠ v ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3
  · have hc' : w1 ≠ v ∧ w1 ≠ u ∧ w2 ≠ v ∧ w2 ≠ u ∧ w3 ≠ v ∧ w3 ≠ u ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 :=
      ⟨hc.2.1, hc.1, hc.2.2.2.1, hc.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2⟩
    rw [if_pos hc', if_pos hc]
    exact dir3Weight_swap ⟨p.edge u w1 % 6, Nat.mod_lt _ (by norm_num)⟩ ⟨p.edge v w1 % 6, Nat.mod_lt _ (by norm_num)⟩
      ⟨p.edge u w2 % 6, Nat.mod_lt _ (by norm_num)⟩ ⟨p.edge v w2 % 6, Nat.mod_lt _ (by norm_num)⟩
      ⟨p.edge u w3 % 6, Nat.mod_lt _ (by norm_num)⟩ ⟨p.edge v w3 % 6, Nat.mod_lt _ (by norm_num)⟩
  · have hc' : ¬ (w1 ≠ v ∧ w1 ≠ u ∧ w2 ≠ v ∧ w2 ≠ u ∧ w3 ≠ v ∧ w3 ≠ u ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3) :=
      fun h => hc ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
    rw [if_neg hc', if_neg hc]

private lemma dir3_six_perms (p : Pat5) (u v a b c : Fin 5) :
    let f (w1 w2 w3 : Fin 5) : Int :=
      dir3Weight ((p.edge u w1 % 6) * 6 + p.edge v w1 % 6)
                 ((p.edge u w2 % 6) * 6 + p.edge v w2 % 6)
                 ((p.edge u w3 % 6) * 6 + p.edge v w3 % 6)
    f a b c + f a c b + f b a c + f b c a + f c a b + f c b a = 6 * f a b c := by
  intro f
  have e1 : f a c b = f a b c := dir3Weight_swap23 _ _ _
  have e2 : f b a c = f a b c := dir3Weight_swap12 _ _ _
  have e3 : f b c a = f a b c := (dir3Weight_swap23 _ _ _).trans (dir3Weight_swap12 _ _ _)
  have e4 : f c a b = f a b c := (dir3Weight_swap12 _ _ _).trans (dir3Weight_swap23 _ _ _)
  have e5 : f c b a = f a b c := dir3Weight_swap13 _ _ _
  rw [e1, e2, e3, e4, e5]; ring

private lemma dir3PairOrderedSum_01 (p : Pat5) : dir3PairOrderedSum p 0 1 = 6 * dir3TermOfCfg p (0, 1, 2, 3, 4) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 0 1 2 3 4; dsimp only at this; linarith

private lemma dir3PairOrderedSum_02 (p : Pat5) : dir3PairOrderedSum p 0 2 = 6 * dir3TermOfCfg p (0, 2, 1, 3, 4) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 0 2 1 3 4; dsimp only at this; linarith

private lemma dir3PairOrderedSum_03 (p : Pat5) : dir3PairOrderedSum p 0 3 = 6 * dir3TermOfCfg p (0, 3, 1, 2, 4) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 0 3 1 2 4; dsimp only at this; linarith

private lemma dir3PairOrderedSum_04 (p : Pat5) : dir3PairOrderedSum p 0 4 = 6 * dir3TermOfCfg p (0, 4, 1, 2, 3) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 0 4 1 2 3; dsimp only at this; linarith

private lemma dir3PairOrderedSum_12 (p : Pat5) : dir3PairOrderedSum p 1 2 = 6 * dir3TermOfCfg p (1, 2, 0, 3, 4) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 1 2 0 3 4; dsimp only at this; linarith

private lemma dir3PairOrderedSum_13 (p : Pat5) : dir3PairOrderedSum p 1 3 = 6 * dir3TermOfCfg p (1, 3, 0, 2, 4) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 1 3 0 2 4; dsimp only at this; linarith

private lemma dir3PairOrderedSum_14 (p : Pat5) : dir3PairOrderedSum p 1 4 = 6 * dir3TermOfCfg p (1, 4, 0, 2, 3) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 1 4 0 2 3; dsimp only at this; linarith

private lemma dir3PairOrderedSum_23 (p : Pat5) : dir3PairOrderedSum p 2 3 = 6 * dir3TermOfCfg p (2, 3, 0, 1, 4) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 2 3 0 1 4; dsimp only at this; linarith

private lemma dir3PairOrderedSum_24 (p : Pat5) : dir3PairOrderedSum p 2 4 = 6 * dir3TermOfCfg p (2, 4, 0, 1, 3) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 2 4 0 1 3; dsimp only at this; linarith

private lemma dir3PairOrderedSum_34 (p : Pat5) : dir3PairOrderedSum p 3 4 = 6 * dir3TermOfCfg p (3, 4, 0, 1, 2) := by
  unfold dir3PairOrderedSum dir3TermOfCfg
  simp only [Fin.sum_univ_five, ne_eq, Fin.reduceEq, not_true_eq_false, not_false_eq_true, and_self,
    and_false, false_and, ite_true, ite_false, add_zero, zero_add]
  have := dir3_six_perms p 3 4 0 1 2; dsimp only at this; linarith

theorem dir3CutSum10_mul_12 (p : Pat5) :
    12 * dir3CutSum10 p = ∑ u : Fin 5, ∑ v : Fin 5, if u ≠ v then dir3PairOrderedSum p u v else 0 := by
  simp only [Fin.sum_univ_five, ne_eq, not_true_eq_false, ite_false,
    Fin.reduceEq, not_false_eq_true, ite_true, add_zero, zero_add]
  rw [dir3PairOrderedSum_swap_uv p 0 1, dir3PairOrderedSum_swap_uv p 0 2,
      dir3PairOrderedSum_swap_uv p 0 3, dir3PairOrderedSum_swap_uv p 0 4,
      dir3PairOrderedSum_swap_uv p 1 2, dir3PairOrderedSum_swap_uv p 1 3,
      dir3PairOrderedSum_swap_uv p 1 4, dir3PairOrderedSum_swap_uv p 2 3,
      dir3PairOrderedSum_swap_uv p 2 4, dir3PairOrderedSum_swap_uv p 3 4,
      dir3PairOrderedSum_01, dir3PairOrderedSum_02, dir3PairOrderedSum_03,
      dir3PairOrderedSum_04, dir3PairOrderedSum_12, dir3PairOrderedSum_13,
      dir3PairOrderedSum_14, dir3PairOrderedSum_23, dir3PairOrderedSum_24,
      dir3PairOrderedSum_34]
  unfold dir3CutSum10 k23PairConfigs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma dir3PairOrderedSum_perm (p : Pat5) (σ : Equiv.Perm (Fin 5)) (u v : Fin 5) :
    dir3PairOrderedSum (permPat5 σ p) u v = dir3PairOrderedSum p (σ u) (σ v) := by
  unfold dir3PairOrderedSum
  refine Fintype.sum_equiv σ _ _ fun w1 => ?_
  refine Fintype.sum_equiv σ _ _ fun w2 => ?_
  refine Fintype.sum_equiv σ _ _ fun w3 => ?_
  by_cases hc : w1 ≠ u ∧ w1 ≠ v ∧ w2 ≠ u ∧ w2 ≠ v ∧ w3 ≠ u ∧ w3 ≠ v ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3
  · have hc' : σ w1 ≠ σ u ∧ σ w1 ≠ σ v ∧ σ w2 ≠ σ u ∧ σ w2 ≠ σ v ∧
        σ w3 ≠ σ u ∧ σ w3 ≠ σ v ∧ σ w1 ≠ σ w2 ∧ σ w1 ≠ σ w3 ∧ σ w2 ≠ σ w3 :=
      ⟨σ.injective.ne hc.1, σ.injective.ne hc.2.1, σ.injective.ne hc.2.2.1, σ.injective.ne hc.2.2.2.1,
       σ.injective.ne hc.2.2.2.2.1, σ.injective.ne hc.2.2.2.2.2.1,
       σ.injective.ne hc.2.2.2.2.2.2.1, σ.injective.ne hc.2.2.2.2.2.2.2.1,
       σ.injective.ne hc.2.2.2.2.2.2.2.2⟩
    rw [if_pos hc, if_pos hc',
        permPat5_edge σ p hc.1.symm, permPat5_edge σ p hc.2.1.symm,
        permPat5_edge σ p hc.2.2.1.symm, permPat5_edge σ p hc.2.2.2.1.symm,
        permPat5_edge σ p hc.2.2.2.2.1.symm, permPat5_edge σ p hc.2.2.2.2.2.1.symm]
  · have hc' : ¬ (σ w1 ≠ σ u ∧ σ w1 ≠ σ v ∧ σ w2 ≠ σ u ∧ σ w2 ≠ σ v ∧
        σ w3 ≠ σ u ∧ σ w3 ≠ σ v ∧ σ w1 ≠ σ w2 ∧ σ w1 ≠ σ w3 ∧ σ w2 ≠ σ w3) :=
      fun h' => hc ⟨fun e => h'.1 (congrArg σ e), fun e => h'.2.1 (congrArg σ e),
        fun e => h'.2.2.1 (congrArg σ e), fun e => h'.2.2.2.1 (congrArg σ e),
        fun e => h'.2.2.2.2.1 (congrArg σ e), fun e => h'.2.2.2.2.2.1 (congrArg σ e),
        fun e => h'.2.2.2.2.2.2.1 (congrArg σ e), fun e => h'.2.2.2.2.2.2.2.1 (congrArg σ e),
        fun e => h'.2.2.2.2.2.2.2.2 (congrArg σ e)⟩
    rw [if_neg hc, if_neg hc']

lemma dir3CutSum10_perm (p : Pat5) (σ : Equiv.Perm (Fin 5)) :
    dir3CutSum10 (permPat5 σ p) = dir3CutSum10 p := by
  have h12 : (12 : Int) * dir3CutSum10 (permPat5 σ p) = (12 : Int) * dir3CutSum10 p := by
    rw [dir3CutSum10_mul_12, dir3CutSum10_mul_12]
    refine Fintype.sum_equiv σ _ _ fun u => ?_
    refine Fintype.sum_equiv σ _ _ fun v => ?_
    have huv : (u ≠ v) ↔ (σ u ≠ σ v) := by
      constructor
      · intro h heq; exact h (σ.injective heq)
      · intro h heq; exact h (congrArg σ heq)
    by_cases h : u ≠ v
    · rw [if_pos h, if_pos (huv.mp h)]
      exact dir3PairOrderedSum_perm p σ u v
    · rw [if_neg h, if_neg (fun h' => h (huv.mpr h'))]
  omega

/-- Explicit invariance of `canonDir3Tuple` under ANY injective recoloring `f : Nat → Nat`. -/
lemma canonDir3Tuple_inj (f : Nat → Nat) (hf : Function.Injective f)
    (a1 b1 a2 b2 a3 b3 : Nat) :
    canonDir3Tuple (f a1) (f b1) (f a2) (f b2) (f a3) (f b3) =
    canonDir3Tuple a1 b1 a2 b2 a3 b3 := by
  unfold canonDir3Tuple
  have hnorm : ∀ x1 y1 x2 y2 x3 y3 : Nat,
      (let c0 := 0
       let c1 := if f y1 == f x1 then 0 else 1
       let n1 := if f y1 == f x1 then 1 else 2
       let (c2, n2) := if f x2 == f x1 then (0, n1) else if f x2 == f y1 then (c1, n1) else (n1, n1 + 1)
       let (c3, n3) := if f y2 == f x1 then (0, n2) else if f y2 == f y1 then (c1, n2) else if f y2 == f x2 then (c2, n2) else (n2, n2 + 1)
       let (c4, n4) := if f x3 == f x1 then (0, n3) else if f x3 == f y1 then (c1, n3) else if f x3 == f x2 then (c2, n3) else if f x3 == f y2 then (c3, n3) else (n3, n3 + 1)
       let c5 := if f y3 == f x1 then 0 else if f y3 == f y1 then c1 else if f y3 == f x2 then c2 else if f y3 == f y2 then c3 else if f y3 == f x3 then c4 else n4
       ((((c0 * 6 + c1) * 6 + c2) * 6 + c3) * 6 + c4) * 6 + c5) =
      (let c0 := 0
       let c1 := if y1 == x1 then 0 else 1
       let n1 := if y1 == x1 then 1 else 2
       let (c2, n2) := if x2 == x1 then (0, n1) else if x2 == y1 then (c1, n1) else (n1, n1 + 1)
       let (c3, n3) := if y2 == x1 then (0, n2) else if y2 == y1 then (c1, n2) else if y2 == x2 then (c2, n2) else (n2, n2 + 1)
       let (c4, n4) := if x3 == x1 then (0, n3) else if x3 == y1 then (c1, n3) else if x3 == x2 then (c2, n3) else if x3 == y2 then (c3, n3) else (n3, n3 + 1)
       let c5 := if y3 == x1 then 0 else if y3 == y1 then c1 else if y3 == x2 then c2 else if y3 == y2 then c3 else if y3 == x3 then c4 else n4
       ((((c0 * 6 + c1) * 6 + c2) * 6 + c3) * 6 + c4) * 6 + c5) := by
    intro x1 y1 x2 y2 x3 y3
    have hbeq : ∀ u v, (f u == f v) = (u == v) := by
      intro u v
      by_cases h : u = v
      · simp [h]
      · simp [h, hf.ne h]
    simp only [hbeq]
  simp only [hnorm]

lemma dir3Weight_recolor (σ : Equiv.Perm (Fin 6)) (a1 b1 a2 b2 a3 b3 : Fin 6) :
    dir3Weight ((σ a1).val * 6 + (σ b1).val) ((σ a2).val * 6 + (σ b2).val) ((σ a3).val * 6 + (σ b3).val) =
    dir3Weight (a1.val * 6 + b1.val) (a2.val * 6 + b2.val) (a3.val * 6 + b3.val) := by
  unfold dir3Weight dir3OrbitIdx
  have hdiv : ∀ (x y : Fin 6), (x.val * 6 + y.val) / 6 = x.val ∧ (x.val * 6 + y.val) % 6 = y.val :=
    fun x y => ⟨by omega, by omega⟩
  rw [(hdiv (σ a1) (σ b1)).1, (hdiv (σ a1) (σ b1)).2,
      (hdiv (σ a2) (σ b2)).1, (hdiv (σ a2) (σ b2)).2,
      (hdiv (σ a3) (σ b3)).1, (hdiv (σ a3) (σ b3)).2,
      (hdiv a1 b1).1, (hdiv a1 b1).2,
      (hdiv a2 b2).1, (hdiv a2 b2).2,
      (hdiv a3 b3).1, (hdiv a3 b3).2]
  let f : Nat → Nat := fun k => if h : k < 6 then (σ ⟨k, h⟩).val else k
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    by_cases hx : x < 6 <;> by_cases hy : y < 6
    · simp only [dif_pos hx, dif_pos hy] at hxy
      have := σ.injective (Fin.ext hxy)
      exact congrArg Fin.val this
    · simp only [dif_pos hx, dif_neg hy] at hxy
      have := (σ ⟨x, hx⟩).isLt; omega
    · simp only [dif_neg hx, dif_pos hy] at hxy
      have := (σ ⟨y, hy⟩).isLt; omega
    · simp only [dif_neg hx, dif_neg hy] at hxy; exact hxy
  have hf_val : ∀ x : Fin 6, f x.val = (σ x).val := fun x => by simp [f, x.isLt]
  simp only [← hf_val]
  rw [canonDir3Tuple_inj f hf_inj]

lemma dir3CutSum10_recolor {p : Pat5} (hp : p.Valid 6) (σ : Equiv.Perm (Fin 6)) :
    dir3CutSum10 (p.map (permFun σ)) = dir3CutSum10 p := by
  unfold dir3CutSum10
  refine congrArg List.sum ?_
  refine List.map_congr_left fun cfg hmem => ?_
  have hnd : List.Nodup [cfg.1, cfg.2.1, cfg.2.2.1, cfg.2.2.2.1, cfg.2.2.2.2] := by
    have hall : k23PairConfigs.all (fun t => decide (List.Nodup [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2])) = true := by
      decide +kernel
    exact decide_eq_true_iff.mp (List.all_eq_true.mp hall _ hmem)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases cfg with ⟨u, v, w1, w2, w3⟩
  rcases hnd with ⟨⟨_, huw1, huw2, huw3⟩, ⟨hvw1, hvw2, hvw3⟩, _, _⟩
  dsimp only at huw1 huw2 huw3 hvw1 hvw2 hvw3
  have hfn : ∀ x y : Fin 5, (hxy : x ≠ y) →
      ((p.map (permFun σ)).edge x y) % 6 = (σ ⟨p.edge x y, Pat5.edge_lt hp x y hxy⟩).val := by
    intro x y hxy
    rw [Pat5.edge_map _ _ hxy]
    have hlt := (σ ⟨p.edge x y, Pat5.edge_lt hp x y hxy⟩).isLt
    have hval : permFun σ (p.edge x y) = (σ ⟨p.edge x y, Pat5.edge_lt hp x y hxy⟩).val := by
      simp [permFun, Pat5.edge_lt hp x y hxy]
    rw [hval, Nat.mod_eq_of_lt hlt]
  have hfn0 : ∀ x y : Fin 5, (hxy : x ≠ y) →
      p.edge x y % 6 = (⟨p.edge x y, Pat5.edge_lt hp x y hxy⟩ : Fin 6).val :=
    fun x y hxy => Nat.mod_eq_of_lt (Pat5.edge_lt hp x y hxy)
  change dir3Weight ((p.map (permFun σ)).edge u w1 % 6 * 6 + (p.map (permFun σ)).edge v w1 % 6)
    ((p.map (permFun σ)).edge u w2 % 6 * 6 + (p.map (permFun σ)).edge v w2 % 6)
    ((p.map (permFun σ)).edge u w3 % 6 * 6 + (p.map (permFun σ)).edge v w3 % 6) =
    dir3Weight (p.edge u w1 % 6 * 6 + p.edge v w1 % 6)
    (p.edge u w2 % 6 * 6 + p.edge v w2 % 6)
    (p.edge u w3 % 6 * 6 + p.edge v w3 % 6)
  rw [hfn u w1 huw1, hfn v w1 hvw1, hfn u w2 huw2, hfn v w2 hvw2, hfn u w3 huw3, hfn v w3 hvw3,
      hfn0 u w1 huw1, hfn0 v w1 hvw1, hfn0 u w2 huw2, hfn0 v w2 hvw2, hfn0 u w3 huw3, hfn0 v w3 hvw3]
  exact dir3Weight_recolor σ ⟨p.edge u w1, Pat5.edge_lt hp u w1 huw1⟩ ⟨p.edge v w1, Pat5.edge_lt hp v w1 hvw1⟩
    ⟨p.edge u w2, Pat5.edge_lt hp u w2 huw2⟩ ⟨p.edge v w2, Pat5.edge_lt hp v w2 hvw2⟩
    ⟨p.edge u w3, Pat5.edge_lt hp u w3 huw3⟩ ⟨p.edge v w3, Pat5.edge_lt hp v w3 hvw3⟩

end Erdos811
