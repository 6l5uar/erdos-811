import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData0

namespace Erdos811.C7m10

theorem cutslice_811_25_1_ok :
    checkCutSlice (getClassList 811) apAnc_811 25 ((specs_811.drop 25).take 1) = true := by
  decide +kernel

private def specs_579 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_579 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 10, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 1 (.pus 2 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 6 .leaf))) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_579_ok :
    checkClassRefuted (getClassList 579) specs_579 gt_579 = true := by
  decide +kernel

theorem class_579_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 579)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 579 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 579).length := by
    cases h : getClassList 579
    · simp [h] at hm
    · simp
  have hle : (getClassList 579).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 579) hpos hle specs_579 gt_579 class_579_ok

private def specs_279 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_279 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 9, 10, 11, 12, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_279_ok :
    checkClassRefuted (getClassList 279) specs_279 gt_279 = true := by
  decide +kernel

theorem class_279_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 279)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 279 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 279).length := by
    cases h : getClassList 279
    · simp [h] at hm
    · simp
  have hle : (getClassList 279).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 279) hpos hle specs_279 gt_279 class_279_ok

private def specs_167 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_167 : GTree := (.pus 10 .leaf)

private theorem class_167_ok :
    checkClassRefuted (getClassList 167) specs_167 gt_167 = true := by
  decide +kernel

theorem class_167_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 167)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 167 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 167).length := by
    cases h : getClassList 167
    · simp [h] at hm
    · simp
  have hle : (getClassList 167).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 167) hpos hle specs_167 gt_167 class_167_ok

private def specs_119 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_119 : GTree := .leaf

private theorem class_119_ok :
    checkClassRefuted (getClassList 119) specs_119 gt_119 = true := by
  decide +kernel

theorem class_119_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 119)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 119 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 119).length := by
    cases h : getClassList 119
    · simp [h] at hm
    · simp
  have hle : (getClassList 119).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 119) hpos hle specs_119 gt_119 class_119_ok

end Erdos811.C7m10
