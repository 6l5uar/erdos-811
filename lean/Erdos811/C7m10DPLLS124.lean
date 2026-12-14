import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_810_6_1_ok :
    checkCutSlice (getClassList 810) apAnc_810 6 ((specs_810.drop 6).take 1) = true := by
  decide +kernel

private def specs_552 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_552 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 26, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 6 (.pus 7 (.pus 10 (.pus 13 (.pus 16 .leaf)))))) (.cons (.pus 4 (.pus 5 (.pus 6 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 3 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_552_ok :
    checkClassRefuted (getClassList 552) specs_552 gt_552 = true := by
  decide +kernel

theorem class_552_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 552)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 552 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 552).length := by
    cases h : getClassList 552
    · simp [h] at hm
    · simp
  have hle : (getClassList 552).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 552) hpos hle specs_552 gt_552 class_552_ok

private def specs_517 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_517 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_517_ok :
    checkClassRefuted (getClassList 517) specs_517 gt_517 = true := by
  decide +kernel

theorem class_517_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 517)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 517 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 517).length := by
    cases h : getClassList 517
    · simp [h] at hm
    · simp
  have hle : (getClassList 517).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 517) hpos hle specs_517 gt_517 class_517_ok

private def specs_570 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_570 : GTree := (.pus 21 (.pus 11 (.pus 18 (.pus 22 (.pus 23 (.pus 24 .leaf))))))

private theorem class_570_ok :
    checkClassRefuted (getClassList 570) specs_570 gt_570 = true := by
  decide +kernel

theorem class_570_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 570)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 570 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 570).length := by
    cases h : getClassList 570
    · simp [h] at hm
    · simp
  have hle : (getClassList 570).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 570) hpos hle specs_570 gt_570 class_570_ok

private def specs_127 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_127 : GTree := .leaf

private theorem class_127_ok :
    checkClassRefuted (getClassList 127) specs_127 gt_127 = true := by
  decide +kernel

theorem class_127_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 127)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 127 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 127).length := by
    cases h : getClassList 127
    · simp [h] at hm
    · simp
  have hle : (getClassList 127).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 127) hpos hle specs_127 gt_127 class_127_ok

end Erdos811.C7m10
