import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem root_794_ok :
    checkRootOnly (getClassList 794) apAnc_794 gt_794 = true := by
  decide +kernel

private def specs_300 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_300 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_300_ok :
    checkClassRefuted (getClassList 300) specs_300 gt_300 = true := by
  decide +kernel

theorem class_300_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 300)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 300 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 300).length := by
    cases h : getClassList 300
    · simp [h] at hm
    · simp
  have hle : (getClassList 300).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 300) hpos hle specs_300 gt_300 class_300_ok

private def specs_215 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_215 : GTree := (.pus 8 .leaf)

private theorem class_215_ok :
    checkClassRefuted (getClassList 215) specs_215 gt_215 = true := by
  decide +kernel

theorem class_215_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 215)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 215 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 215).length := by
    cases h : getClassList 215
    · simp [h] at hm
    · simp
  have hle : (getClassList 215).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 215) hpos hle specs_215 gt_215 class_215_ok

end Erdos811.C7m10
