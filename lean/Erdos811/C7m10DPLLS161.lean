import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_797_5_2_ok :
    checkCutSlice (getClassList 797) apAnc_797 5 ((specs_797.drop 5).take 2) = true := by
  decide +kernel

private def specs_741 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_741 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32, 17, 18, 19, 20, 21, 22, 23, 24] (.cons (.pus 11 (.pus 12 (.pus 13 (.pus 14 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 8 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_741_ok :
    checkClassRefuted (getClassList 741) specs_741 gt_741 = true := by
  decide +kernel

theorem class_741_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 741)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 741 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 741).length := by
    cases h : getClassList 741
    · simp [h] at hm
    · simp
  have hle : (getClassList 741).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 741) hpos hle specs_741 gt_741 class_741_ok

private def specs_551 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_551 : GTree := (.bc 1 [19, 20, 21, 22, 23, 24, 25, 26, 6, 7, 8, 9, 15, 16, 17, 18] (.cons (.pus 5 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 7 .leaf))) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_551_ok :
    checkClassRefuted (getClassList 551) specs_551 gt_551 = true := by
  decide +kernel

theorem class_551_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 551)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 551 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 551).length := by
    cases h : getClassList 551
    · simp [h] at hm
    · simp
  have hle : (getClassList 551).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 551) hpos hle specs_551 gt_551 class_551_ok

private def specs_262 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_262 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_262_ok :
    checkClassRefuted (getClassList 262) specs_262 gt_262 = true := by
  decide +kernel

theorem class_262_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 262)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 262 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 262).length := by
    cases h : getClassList 262
    · simp [h] at hm
    · simp
  have hle : (getClassList 262).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 262) hpos hle specs_262 gt_262 class_262_ok

private def specs_144 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_144 : GTree := (.pus 5 .leaf)

private theorem class_144_ok :
    checkClassRefuted (getClassList 144) specs_144 gt_144 = true := by
  decide +kernel

theorem class_144_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 144)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 144 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 144).length := by
    cases h : getClassList 144
    · simp [h] at hm
    · simp
  have hle : (getClassList 144).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 144) hpos hle specs_144 gt_144 class_144_ok

private def specs_78 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_78 : GTree := .leaf

private theorem class_78_ok :
    checkClassRefuted (getClassList 78) specs_78 gt_78 = true := by
  decide +kernel

theorem class_78_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 78)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 78 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 78).length := by
    cases h : getClassList 78
    · simp [h] at hm
    · simp
  have hle : (getClassList 78).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 78) hpos hle specs_78 gt_78 class_78_ok

end Erdos811.C7m10
