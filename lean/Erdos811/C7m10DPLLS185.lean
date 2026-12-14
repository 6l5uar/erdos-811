import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_798_2_1_ok :
    checkCutSlice (getClassList 798) apAnc_798 2 ((specs_798.drop 2).take 1) = true := by
  decide +kernel

private def specs_720 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_720 : GTree := (.bc 0 [23, 24, 25, 26, 27, 28, 29, 30, 31, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (.cons (.pus 5 (.pus 10 (.pus 12 (.pus 16 (.pus 19 (.pus 22 (.pus 28 (.pus 29 (.pus 30 .leaf))))))))) (.cons (.pus 9 (.pus 11 (.pus 12 (.pus 14 (.pus 16 (.pus 17 .leaf)))))) (.cons (.pus 5 (.pus 6 (.pus 10 (.pus 11 (.pus 12 (.pus 14 (.pus 15 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf)))))) (.cons (.pus 5 (.pus 6 (.pus 7 (.pus 10 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 2 (.pus 3 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_720_ok :
    checkClassRefuted (getClassList 720) specs_720 gt_720 = true := by
  decide +kernel

theorem class_720_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 720)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 720 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 720).length := by
    cases h : getClassList 720
    · simp [h] at hm
    · simp
  have hle : (getClassList 720).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 720) hpos hle specs_720 gt_720 class_720_ok

private def specs_615 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_615 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 2 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_615_ok :
    checkClassRefuted (getClassList 615) specs_615 gt_615 = true := by
  decide +kernel

theorem class_615_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 615)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 615 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 615).length := by
    cases h : getClassList 615
    · simp [h] at hm
    · simp
  have hle : (getClassList 615).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 615) hpos hle specs_615 gt_615 class_615_ok

private def specs_478 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_478 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_478_ok :
    checkClassRefuted (getClassList 478) specs_478 gt_478 = true := by
  decide +kernel

theorem class_478_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 478)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 478 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 478).length := by
    cases h : getClassList 478
    · simp [h] at hm
    · simp
  have hle : (getClassList 478).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 478) hpos hle specs_478 gt_478 class_478_ok

private def specs_266 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_266 : GTree := (.pus 8 (.pus 9 .leaf))

private theorem class_266_ok :
    checkClassRefuted (getClassList 266) specs_266 gt_266 = true := by
  decide +kernel

theorem class_266_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 266)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 266 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 266).length := by
    cases h : getClassList 266
    · simp [h] at hm
    · simp
  have hle : (getClassList 266).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 266) hpos hle specs_266 gt_266 class_266_ok

private def specs_8 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_8 : GTree := .leaf

private theorem class_8_ok :
    checkClassRefuted (getClassList 8) specs_8 gt_8 = true := by
  decide +kernel

theorem class_8_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 8)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 8 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 8).length := by
    cases h : getClassList 8
    · simp [h] at hm
    · simp
  have hle : (getClassList 8).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 8) hpos hle specs_8 gt_8 class_8_ok

end Erdos811.C7m10
