import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_802_1_1_ok :
    checkCutSlice (getClassList 802) apAnc_802 1 ((specs_802.drop 1).take 1) = true := by
  decide +kernel

private def specs_714 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_714 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 30, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.sp 23 (.pua 5 22 (.pua 6 23 (.pua 7 22 (.pus 8 (.pua 9 22 .leaf))))) (.pus 16 (.pus 28 (.pus 30 (.pus 6 (.pus 7 (.pus 10 .leaf))))))) (.cons (.pus 7 (.pus 12 (.pus 14 (.pus 17 (.pus 19 (.pus 21 (.pus 25 .leaf))))))) (.cons (.pus 1 (.pus 11 (.pus 14 (.pus 17 (.pus 19 (.pus 20 .leaf)))))) (.cons (.pus 2 (.pus 8 (.pus 12 (.pus 13 (.pus 15 .leaf))))) (.cons (.pus 2 (.pus 6 (.pus 8 (.pus 10 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))

private theorem class_714_ok :
    checkClassRefuted (getClassList 714) specs_714 gt_714 = true := by
  decide +kernel

theorem class_714_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 714)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 714 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 714).length := by
    cases h : getClassList 714
    · simp [h] at hm
    · simp
  have hle : (getClassList 714).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 714) hpos hle specs_714 gt_714 class_714_ok

private def specs_604 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_604 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 4 (.pus 6 (.pus 9 (.pus 10 (.pus 12 .leaf))))) (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 4 (.pus 5 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_604_ok :
    checkClassRefuted (getClassList 604) specs_604 gt_604 = true := by
  decide +kernel

theorem class_604_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 604)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 604 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 604).length := by
    cases h : getClassList 604
    · simp [h] at hm
    · simp
  have hle : (getClassList 604).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 604) hpos hle specs_604 gt_604 class_604_ok

private def specs_428 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_428 : GTree := (.bc 1 [17, 18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 14, 15, 16] (.cons (.pus 1 (.pus 2 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_428_ok :
    checkClassRefuted (getClassList 428) specs_428 gt_428 = true := by
  decide +kernel

theorem class_428_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 428)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 428 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 428).length := by
    cases h : getClassList 428
    · simp [h] at hm
    · simp
  have hle : (getClassList 428).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 428) hpos hle specs_428 gt_428 class_428_ok

private def specs_294 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_294 : GTree := (.pus 16 (.pus 17 .leaf))

private theorem class_294_ok :
    checkClassRefuted (getClassList 294) specs_294 gt_294 = true := by
  decide +kernel

theorem class_294_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 294)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 294 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 294).length := by
    cases h : getClassList 294
    · simp [h] at hm
    · simp
  have hle : (getClassList 294).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 294) hpos hle specs_294 gt_294 class_294_ok

private def specs_27 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_27 : GTree := .leaf

private theorem class_27_ok :
    checkClassRefuted (getClassList 27) specs_27 gt_27 = true := by
  decide +kernel

theorem class_27_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 27)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 27 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 27).length := by
    cases h : getClassList 27
    · simp [h] at hm
    · simp
  have hle : (getClassList 27).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 27) hpos hle specs_27 gt_27 class_27_ok

end Erdos811.C7m10
