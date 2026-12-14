import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_16_3_ok :
    checkCutSlice (getClassList 807) apAnc_807 16 ((specs_807.drop 16).take 3) = true := by
  decide +kernel

private def specs_688 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_688 : GTree := (.bc 0 [22, 23, 24, 25, 26, 27, 28, 29, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (.cons (.pus 2 (.pus 8 (.pus 9 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 .leaf)))) (.cons (.pus 6 .leaf) (.cons (.pus 2 .leaf) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_688_ok :
    checkClassRefuted (getClassList 688) specs_688 gt_688 = true := by
  decide +kernel

theorem class_688_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 688)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 688 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 688).length := by
    cases h : getClassList 688
    · simp [h] at hm
    · simp
  have hle : (getClassList 688).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 688) hpos hle specs_688 gt_688 class_688_ok

private def specs_536 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_536 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 9, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 5 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 3 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_536_ok :
    checkClassRefuted (getClassList 536) specs_536 gt_536 = true := by
  decide +kernel

theorem class_536_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 536)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 536 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 536).length := by
    cases h : getClassList 536
    · simp [h] at hm
    · simp
  have hle : (getClassList 536).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 536) hpos hle specs_536 gt_536 class_536_ok

private def specs_377 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_377 : GTree := (.pus 20 (.bc 0 [16, 17, 18, 19, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_377_ok :
    checkClassRefuted (getClassList 377) specs_377 gt_377 = true := by
  decide +kernel

theorem class_377_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 377)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 377 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 377).length := by
    cases h : getClassList 377
    · simp [h] at hm
    · simp
  have hle : (getClassList 377).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 377) hpos hle specs_377 gt_377 class_377_ok

private def specs_224 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_224 : GTree := (.pus 4 .leaf)

private theorem class_224_ok :
    checkClassRefuted (getClassList 224) specs_224 gt_224 = true := by
  decide +kernel

theorem class_224_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 224)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 224 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 224).length := by
    cases h : getClassList 224
    · simp [h] at hm
    · simp
  have hle : (getClassList 224).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 224) hpos hle specs_224 gt_224 class_224_ok

end Erdos811.C7m10
