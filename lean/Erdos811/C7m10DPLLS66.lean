import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_801_5_3_ok :
    checkCutSlice (getClassList 801) apAnc_801 5 ((specs_801.drop 5).take 3) = true := by
  decide +kernel

private def specs_286 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_286 : GTree := (.bc 0 [14, 15, 16, 17, 18, 19, 20, 21, 22, 6, 7, 8, 9, 10, 11, 12, 13] (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_286_ok :
    checkClassRefuted (getClassList 286) specs_286 gt_286 = true := by
  decide +kernel

theorem class_286_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 286)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 286 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 286).length := by
    cases h : getClassList 286
    · simp [h] at hm
    · simp
  have hle : (getClassList 286).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 286) hpos hle specs_286 gt_286 class_286_ok

private def specs_142 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_142 : GTree := (.pus 6 .leaf)

private theorem class_142_ok :
    checkClassRefuted (getClassList 142) specs_142 gt_142 = true := by
  decide +kernel

theorem class_142_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 142)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 142 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 142).length := by
    cases h : getClassList 142
    · simp [h] at hm
    · simp
  have hle : (getClassList 142).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 142) hpos hle specs_142 gt_142 class_142_ok

private def specs_73 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_73 : GTree := .leaf

private theorem class_73_ok :
    checkClassRefuted (getClassList 73) specs_73 gt_73 = true := by
  decide +kernel

theorem class_73_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 73)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 73 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 73).length := by
    cases h : getClassList 73
    · simp [h] at hm
    · simp
  have hle : (getClassList 73).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 73) hpos hle specs_73 gt_73 class_73_ok

end Erdos811.C7m10
