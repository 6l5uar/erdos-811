import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_799_2_1_ok :
    checkCutSlice (getClassList 799) apAnc_799 2 ((specs_799.drop 2).take 1) = true := by
  decide +kernel

private def specs_706 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_706 : GTree := (.bc 1 [22, 23, 24, 25, 26, 27, 28, 29, 30, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 4 (.pus 9 (.pus 12 (.pus 14 (.pus 17 (.pus 18 (.pus 21 (.pus 27 (.pus 28 .leaf))))))))) (.cons (.pus 4 (.pus 5 (.pus 8 (.pus 12 (.pus 13 (.pus 14 (.pus 16 (.pus 17 .leaf)))))))) (.cons (.pus 13 (.pus 14 (.pus 17 (.pus 18 (.pus 20 .leaf))))) (.cons (.pus 4 (.pus 5 (.pus 8 (.pus 9 (.pus 10 (.pus 12 .leaf)))))) (.cons (.pus 5 (.pus 9 (.pus 10 (.pus 11 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 3 (.pus 5 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_706_ok :
    checkClassRefuted (getClassList 706) specs_706 gt_706 = true := by
  decide +kernel

theorem class_706_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 706)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 706 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 706).length := by
    cases h : getClassList 706
    · simp [h] at hm
    · simp
  have hle : (getClassList 706).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 706) hpos hle specs_706 gt_706 class_706_ok

private def specs_493 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_493 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 1 (.pus 5 (.pus 6 (.pus 7 (.pus 9 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_493_ok :
    checkClassRefuted (getClassList 493) specs_493 gt_493 = true := by
  decide +kernel

theorem class_493_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 493)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 493 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 493).length := by
    cases h : getClassList 493
    · simp [h] at hm
    · simp
  have hle : (getClassList 493).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 493) hpos hle specs_493 gt_493 class_493_ok

private def specs_464 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_464 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 3 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_464_ok :
    checkClassRefuted (getClassList 464) specs_464 gt_464 = true := by
  decide +kernel

theorem class_464_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 464)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 464 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 464).length := by
    cases h : getClassList 464
    · simp [h] at hm
    · simp
  have hle : (getClassList 464).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 464) hpos hle specs_464 gt_464 class_464_ok

private def specs_341 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_341 : GTree := (.pus 7 (.pus 8 .leaf))

private theorem class_341_ok :
    checkClassRefuted (getClassList 341) specs_341 gt_341 = true := by
  decide +kernel

theorem class_341_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 341)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 341 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 341).length := by
    cases h : getClassList 341
    · simp [h] at hm
    · simp
  have hle : (getClassList 341).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 341) hpos hle specs_341 gt_341 class_341_ok

private def specs_99 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_99 : GTree := .leaf

private theorem class_99_ok :
    checkClassRefuted (getClassList 99) specs_99 gt_99 = true := by
  decide +kernel

theorem class_99_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 99)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 99 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 99).length := by
    cases h : getClassList 99
    · simp [h] at hm
    · simp
  have hle : (getClassList 99).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 99) hpos hle specs_99 gt_99 class_99_ok

end Erdos811.C7m10
