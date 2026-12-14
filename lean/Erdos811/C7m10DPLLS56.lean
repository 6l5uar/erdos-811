import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem root_776_ok :
    checkRootOnly (getClassList 776) apAnc_776 gt_776 = true := by
  decide +kernel

private def specs_242 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_242 : GTree := (.bc 2 [14, 15, 16, 17, 18, 19, 20, 21, 2, 3, 4, 5, 10, 11, 12, 13, 1] (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_242_ok :
    checkClassRefuted (getClassList 242) specs_242 gt_242 = true := by
  decide +kernel

theorem class_242_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 242)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 242 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 242).length := by
    cases h : getClassList 242
    · simp [h] at hm
    · simp
  have hle : (getClassList 242).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 242) hpos hle specs_242 gt_242 class_242_ok

private def specs_212 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_212 : GTree := (.pus 7 .leaf)

private theorem class_212_ok :
    checkClassRefuted (getClassList 212) specs_212 gt_212 = true := by
  decide +kernel

theorem class_212_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 212)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 212 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 212).length := by
    cases h : getClassList 212
    · simp [h] at hm
    · simp
  have hle : (getClassList 212).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 212) hpos hle specs_212 gt_212 class_212_ok

end Erdos811.C7m10
