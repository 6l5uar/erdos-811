import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_794_2_3_ok :
    checkCutSlice (getClassList 794) apAnc_794 2 ((specs_794.drop 2).take 3) = true := by
  decide +kernel

private def specs_513 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_513 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 25, 11, 12, 13, 14, 15, 16] (.cons (.pus 6 .leaf) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_513_ok :
    checkClassRefuted (getClassList 513) specs_513 gt_513 = true := by
  decide +kernel

theorem class_513_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 513)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 513 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 513).length := by
    cases h : getClassList 513
    · simp [h] at hm
    · simp
  have hle : (getClassList 513).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 513) hpos hle specs_513 gt_513 class_513_ok

private def specs_333 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_333 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 9, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_333_ok :
    checkClassRefuted (getClassList 333) specs_333 gt_333 = true := by
  decide +kernel

theorem class_333_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 333)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 333 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 333).length := by
    cases h : getClassList 333
    · simp [h] at hm
    · simp
  have hle : (getClassList 333).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 333) hpos hle specs_333 gt_333 class_333_ok

end Erdos811.C7m10
