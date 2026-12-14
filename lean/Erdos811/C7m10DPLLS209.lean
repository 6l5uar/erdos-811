import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_16_3_ok :
    checkCutSlice (getClassList 811) apAnc_811 16 ((specs_811.drop 16).take 3) = true := by
  decide +kernel

private def specs_745 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_745 : GTree := (.bc 1 [24, 25, 26, 27, 28, 29, 30, 31, 32, 5, 6, 7, 8, 9, 18, 19, 20, 21, 22, 23] (.cons (.pus 16 (.pus 17 (.pus 32 (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 12 (.pus 13 .leaf)))))))))) (.cons (.pus 4 (.pus 15 (.pus 17 (.pus 28 (.pus 31 (.pus 2 (.pus 6 (.pus 8 (.pus 9 .leaf))))))))) (.cons (.pus 4 (.pus 8 (.pus 9 (.pus 13 (.pus 15 (.pus 16 (.pus 17 (.pus 19 (.pus 20 .leaf))))))))) (.cons (.pus 1 (.pus 3 (.pus 14 (.pus 15 (.pus 16 (.pus 17 (.pus 18 .leaf))))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 9 (.pus 10 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 6 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 4 (.pus 6 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_745_ok :
    checkClassRefuted (getClassList 745) specs_745 gt_745 = true := by
  decide +kernel

theorem class_745_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 745)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 745 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 745).length := by
    cases h : getClassList 745
    · simp [h] at hm
    · simp
  have hle : (getClassList 745).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 745) hpos hle specs_745 gt_745 class_745_ok

private def specs_656 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_656 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 10 (.pus 14 (.pus 15 (.pus 16 (.pus 18 .leaf))))) (.cons (.pus 1 (.pus 7 (.pus 8 (.pus 11 (.pus 13 (.pus 15 .leaf)))))) (.cons (.pus 3 (.pus 5 (.pus 7 (.pus 9 .leaf)))) (.cons (.pus 3 (.pus 5 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_656_ok :
    checkClassRefuted (getClassList 656) specs_656 gt_656 = true := by
  decide +kernel

theorem class_656_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 656)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 656 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 656).length := by
    cases h : getClassList 656
    · simp [h] at hm
    · simp
  have hle : (getClassList 656).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 656) hpos hle specs_656 gt_656 class_656_ok

private def specs_533 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_533 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 5 (.pus 6 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_533_ok :
    checkClassRefuted (getClassList 533) specs_533 gt_533 = true := by
  decide +kernel

theorem class_533_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 533)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 533 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 533).length := by
    cases h : getClassList 533
    · simp [h] at hm
    · simp
  have hle : (getClassList 533).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 533) hpos hle specs_533 gt_533 class_533_ok

private def specs_406 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_406 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_406_ok :
    checkClassRefuted (getClassList 406) specs_406 gt_406 = true := by
  decide +kernel

theorem class_406_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 406)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 406 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 406).length := by
    cases h : getClassList 406
    · simp [h] at hm
    · simp
  have hle : (getClassList 406).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 406) hpos hle specs_406 gt_406 class_406_ok

private def specs_160 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_160 : GTree := (.pus 5 .leaf)

private theorem class_160_ok :
    checkClassRefuted (getClassList 160) specs_160 gt_160 = true := by
  decide +kernel

theorem class_160_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 160)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 160 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 160).length := by
    cases h : getClassList 160
    · simp [h] at hm
    · simp
  have hle : (getClassList 160).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 160) hpos hle specs_160 gt_160 class_160_ok

private def specs_112 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_112 : GTree := .leaf

private theorem class_112_ok :
    checkClassRefuted (getClassList 112) specs_112 gt_112 = true := by
  decide +kernel

theorem class_112_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 112)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 112 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 112).length := by
    cases h : getClassList 112
    · simp [h] at hm
    · simp
  have hle : (getClassList 112).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 112) hpos hle specs_112 gt_112 class_112_ok

end Erdos811.C7m10
