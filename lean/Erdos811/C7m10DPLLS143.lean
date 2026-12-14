import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_11_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 11 ((specs_808.drop 11).take 1) = true := by
  decide +kernel

private def specs_740 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_740 : GTree := (.bc 0 [25, 26, 27, 28, 29, 30, 31, 32] (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf)))))) (.cons (.pus 3 (.pus 4 (.pus 7 (.pus 8 (.pus 11 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 (.pus 10 .leaf))))))) (.cons (.pus 1 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons (.pus 1 (.pus 2 .leaf)) .nil)))))))))

private theorem class_740_ok :
    checkClassRefuted (getClassList 740) specs_740 gt_740 = true := by
  decide +kernel

theorem class_740_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 740)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 740 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 740).length := by
    cases h : getClassList 740
    · simp [h] at hm
    · simp
  have hle : (getClassList 740).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 740) hpos hle specs_740 gt_740 class_740_ok

private def specs_518 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_518 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 2 (.pus 5 (.pus 8 (.pus 11 .leaf)))) (.cons (.pus 4 (.pus 7 .leaf)) (.cons (.pus 2 (.pus 4 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))

private theorem class_518_ok :
    checkClassRefuted (getClassList 518) specs_518 gt_518 = true := by
  decide +kernel

theorem class_518_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 518)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 518 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 518).length := by
    cases h : getClassList 518
    · simp [h] at hm
    · simp
  have hle : (getClassList 518).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 518) hpos hle specs_518 gt_518 class_518_ok

private def specs_476 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_476 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_476_ok :
    checkClassRefuted (getClassList 476) specs_476 gt_476 = true := by
  decide +kernel

theorem class_476_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 476)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 476 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 476).length := by
    cases h : getClassList 476
    · simp [h] at hm
    · simp
  have hle : (getClassList 476).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 476) hpos hle specs_476 gt_476 class_476_ok

private def specs_182 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_182 : GTree := (.pus 5 .leaf)

private theorem class_182_ok :
    checkClassRefuted (getClassList 182) specs_182 gt_182 = true := by
  decide +kernel

theorem class_182_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 182)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 182 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 182).length := by
    cases h : getClassList 182
    · simp [h] at hm
    · simp
  have hle : (getClassList 182).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 182) hpos hle specs_182 gt_182 class_182_ok

end Erdos811.C7m10
