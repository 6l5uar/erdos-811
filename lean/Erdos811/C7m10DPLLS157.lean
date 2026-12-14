import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_8_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 8 ((specs_810.drop 8).take 1) = true := by
  decide +kernel

private def specs_638 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_638 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 5 (.pus 6 (.pus 10 (.pus 11 (.pus 14 (.pus 15 (.pus 18 (.pus 19 .leaf)))))))) (.cons (.pus 6 (.pus 7 (.pus 10 (.pus 11 (.pus 13 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 5 (.pus 6 (.pus 7 (.pus 8 (.pus 10 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 3 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_638_ok :
    checkClassRefuted (getClassList 638) specs_638 gt_638 = true := by
  decide +kernel

theorem class_638_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 638)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 638 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 638).length := by
    cases h : getClassList 638
    · simp [h] at hm
    · simp
  have hle : (getClassList 638).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 638) hpos hle specs_638 gt_638 class_638_ok

private def specs_550 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_550 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 4 (.pus 5 (.pus 6 .leaf))) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_550_ok :
    checkClassRefuted (getClassList 550) specs_550 gt_550 = true := by
  decide +kernel

theorem class_550_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 550)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 550 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 550).length := by
    cases h : getClassList 550
    · simp [h] at hm
    · simp
  have hle : (getClassList 550).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 550) hpos hle specs_550 gt_550 class_550_ok

private def specs_368 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_368 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 1 .leaf) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_368_ok :
    checkClassRefuted (getClassList 368) specs_368 gt_368 = true := by
  decide +kernel

theorem class_368_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 368)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 368 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 368).length := by
    cases h : getClassList 368
    · simp [h] at hm
    · simp
  have hle : (getClassList 368).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 368) hpos hle specs_368 gt_368 class_368_ok

private def specs_193 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_193 : GTree := (.pus 6 .leaf)

private theorem class_193_ok :
    checkClassRefuted (getClassList 193) specs_193 gt_193 = true := by
  decide +kernel

theorem class_193_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 193)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 193 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 193).length := by
    cases h : getClassList 193
    · simp [h] at hm
    · simp
  have hle : (getClassList 193).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 193) hpos hle specs_193 gt_193 class_193_ok

end Erdos811.C7m10
