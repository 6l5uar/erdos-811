import Erdos811.Orbits7
import Erdos811.K5MinusP4QTreeData

namespace Erdos811

def Pat5Tree.toList : Pat5Tree → List Pat5
  | .leaf => []
  | .node p l r => p :: (l.toList ++ r.toList)

private lemma pat5Tree_all_node (f : Pat5 → Bool) (p : Pat5) (l r : Pat5Tree) :
    (Pat5Tree.node p l r).all f = (f p && l.all f && r.all f) := rfl

private lemma pat5Tree_all_leaf (f : Pat5 → Bool) :
    Pat5Tree.leaf.all f = true := rfl

lemma Pat5Tree.all_eq_toList_all (f : Pat5 → Bool) :
    ∀ t : Pat5Tree, t.all f = t.toList.all f := by
  intro t
  induction t with
  | leaf => rfl
  | node p l r ihl ihr =>
      rw [pat5Tree_all_node, Pat5Tree.toList, List.all_cons, List.all_append, ihl, ihr]
      cases f p <;> cases l.toList.all f <;> cases r.toList.all f <;> rfl

lemma list_all_take_drop {α : Type*} {f : α → Bool} (k : ℕ) (l : List α)
    (h1 : (l.take k).all f = true) (h2 : (l.drop k).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl

lemma list_all_drop_step {α : Type*} {f : α → Bool} (n k : ℕ) (l : List α)
    (h1 : ((l.drop n).take k).all f = true) (h2 : (l.drop (n + k)).all f = true) :
    (l.drop n).all f = true := by
  apply list_all_take_drop k (l.drop n) h1
  rw [List.drop_drop]
  exact h2

lemma list_all_drop_end {α : Type*} {f : α → Bool} (n : ℕ) (l : List α)
    (hle : l.length ≤ n) : (l.drop n).all f = true := by
  rw [List.drop_eq_nil_of_le hle]; rfl

lemma pat5Tree_all_of_drop0 {f : Pat5 → Bool} {t : Pat5Tree}
    (h : (t.toList.drop 0).all f = true) : t.all f = true := by
  rw [Pat5Tree.all_eq_toList_all]
  simpa using h

def checkOrbitK5P4_m7 : Pat5 → Bool :=
  checkOrbitK5P4Tree yRow_K5MinusP4_m7 t_v1_m7 t_mono_m7 t_bi_m7 t_rain_m7

lemma checkOrbitK5P4_m7_eq :
    checkOrbitK5P4 yRow_K5MinusP4_m7 codes_v1_m7 qint_v1_m7
      codes_mono_m7 qint_mono_m7 codes_bi_m7 qint_bi_m7 codes_rain_m7 qint_rain_m7 =
    checkOrbitK5P4_m7 :=
  funext checkOrbitK5P4_m7_eq_tree

end Erdos811
