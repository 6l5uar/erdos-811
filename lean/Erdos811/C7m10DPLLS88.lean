import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_803_4_2_ok :
    checkCutSlice (getClassList 803) apAnc_803 4 ((specs_803.drop 4).take 2) = true := by
  decide +kernel

private def specs_507 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_507 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 12, 13, 14, 15, 16, 17] (.cons (.pus 3 (.pus 5 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 4 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_507_ok :
    checkClassRefuted (getClassList 507) specs_507 gt_507 = true := by
  decide +kernel

theorem class_507_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 507)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 507 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 507).length := by
    cases h : getClassList 507
    · simp [h] at hm
    · simp
  have hle : (getClassList 507).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 507) hpos hle specs_507 gt_507 class_507_ok

private def specs_458 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_458 : GTree := (.bc 1 [18, 19, 20, 21, 22, 23, 24, 5, 6, 7, 14, 15, 16, 17] (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_458_ok :
    checkClassRefuted (getClassList 458) specs_458 gt_458 = true := by
  decide +kernel

theorem class_458_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 458)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 458 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 458).length := by
    cases h : getClassList 458
    · simp [h] at hm
    · simp
  have hle : (getClassList 458).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 458) hpos hle specs_458 gt_458 class_458_ok

private def specs_220 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_220 : GTree := (.pus 4 .leaf)

private theorem class_220_ok :
    checkClassRefuted (getClassList 220) specs_220 gt_220 = true := by
  decide +kernel

theorem class_220_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 220)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 220 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 220).length := by
    cases h : getClassList 220
    · simp [h] at hm
    · simp
  have hle : (getClassList 220).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 220) hpos hle specs_220 gt_220 class_220_ok

end Erdos811.C7m10
