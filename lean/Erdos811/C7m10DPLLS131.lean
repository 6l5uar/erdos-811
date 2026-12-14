import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_808_10_1_ok :
    checkCutSlice (getClassList 808) apAnc_808 10 ((specs_808.drop 10).take 1) = true := by
  decide +kernel

private def specs_637 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_637 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 10 (.pus 11 (.pus 12 (.pus 13 .leaf))))))) (.cons (.pus 4 (.pus 6 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 5 (.pus 6 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 6 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_637_ok :
    checkClassRefuted (getClassList 637) specs_637 gt_637 = true := by
  decide +kernel

theorem class_637_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 637)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 637 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 637).length := by
    cases h : getClassList 637
    · simp [h] at hm
    · simp
  have hle : (getClassList 637).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 637) hpos hle specs_637 gt_637 class_637_ok

private def specs_492 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_492 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 1 (.pus 2 (.pus 7 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_492_ok :
    checkClassRefuted (getClassList 492) specs_492 gt_492 = true := by
  decide +kernel

theorem class_492_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 492)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 492 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 492).length := by
    cases h : getClassList 492
    · simp [h] at hm
    · simp
  have hle : (getClassList 492).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 492) hpos hle specs_492 gt_492 class_492_ok

private def specs_230 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_230 : GTree := (.bc 0 [14, 15, 16, 17, 18, 19, 20, 21, 5, 6, 7, 8, 9, 10, 11, 12, 13] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_230_ok :
    checkClassRefuted (getClassList 230) specs_230 gt_230 = true := by
  decide +kernel

theorem class_230_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 230)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 230 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 230).length := by
    cases h : getClassList 230
    · simp [h] at hm
    · simp
  have hle : (getClassList 230).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 230) hpos hle specs_230 gt_230 class_230_ok

private def specs_249 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_249 : GTree := (.pus 4 .leaf)

private theorem class_249_ok :
    checkClassRefuted (getClassList 249) specs_249 gt_249 = true := by
  decide +kernel

theorem class_249_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 249)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 249 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 249).length := by
    cases h : getClassList 249
    · simp [h] at hm
    · simp
  have hle : (getClassList 249).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 249) hpos hle specs_249 gt_249 class_249_ok

end Erdos811.C7m10
