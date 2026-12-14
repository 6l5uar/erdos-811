import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_804_1_1_ok :
    checkCutSlice (getClassList 804) apAnc_804 1 ((specs_804.drop 1).take 1) = true := by
  decide +kernel

private def specs_671 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_671 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 3 (.pus 8 (.pus 12 (.pus 15 (.pus 18 (.pus 19 (.pus 22 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 6 (.pus 7 (.pus 8 (.pus 10 .leaf)))))) (.cons (.pus 5 (.pus 7 (.pus 8 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_671_ok :
    checkClassRefuted (getClassList 671) specs_671 gt_671 = true := by
  decide +kernel

theorem class_671_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 671)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 671 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 671).length := by
    cases h : getClassList 671
    · simp [h] at hm
    · simp
  have hle : (getClassList 671).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 671) hpos hle specs_671 gt_671 class_671_ok

private def specs_660 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_660 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 17, 18, 19, 20] (.cons (.pus 2 (.pus 4 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))

private theorem class_660_ok :
    checkClassRefuted (getClassList 660) specs_660 gt_660 = true := by
  decide +kernel

theorem class_660_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 660)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 660 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 660).length := by
    cases h : getClassList 660
    · simp [h] at hm
    · simp
  have hle : (getClassList 660).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 660) hpos hle specs_660 gt_660 class_660_ok

private def specs_350 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_350 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 6, 7, 8, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_350_ok :
    checkClassRefuted (getClassList 350) specs_350 gt_350 = true := by
  decide +kernel

theorem class_350_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 350)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 350 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 350).length := by
    cases h : getClassList 350
    · simp [h] at hm
    · simp
  have hle : (getClassList 350).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 350) hpos hle specs_350 gt_350 class_350_ok

private def specs_174 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_174 : GTree := (.pus 5 .leaf)

private theorem class_174_ok :
    checkClassRefuted (getClassList 174) specs_174 gt_174 = true := by
  decide +kernel

theorem class_174_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 174)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 174 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 174).length := by
    cases h : getClassList 174
    · simp [h] at hm
    · simp
  have hle : (getClassList 174).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 174) hpos hle specs_174 gt_174 class_174_ok

private def specs_128 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_128 : GTree := .leaf

private theorem class_128_ok :
    checkClassRefuted (getClassList 128) specs_128 gt_128 = true := by
  decide +kernel

theorem class_128_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 128)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 128 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 128).length := by
    cases h : getClassList 128
    · simp [h] at hm
    · simp
  have hle : (getClassList 128).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 128) hpos hle specs_128 gt_128 class_128_ok

end Erdos811.C7m10
