import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData1

namespace Erdos811.C7m10

theorem cutslice_802_6_3_ok :
    checkCutSlice (getClassList 802) apAnc_802 6 ((specs_802.drop 6).take 3) = true := by
  decide +kernel

private def specs_606 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_606 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 27, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 12 .leaf))))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 4 (.pus 5 .leaf)) (.cons .leaf (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_606_ok :
    checkClassRefuted (getClassList 606) specs_606 gt_606 = true := by
  decide +kernel

theorem class_606_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 606)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 606 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 606).length := by
    cases h : getClassList 606
    · simp [h] at hm
    · simp
  have hle : (getClassList 606).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 606) hpos hle specs_606 gt_606 class_606_ok

private def specs_529 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_529 : GTree := (.bc 0 [18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 3 .leaf) (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_529_ok :
    checkClassRefuted (getClassList 529) specs_529 gt_529 = true := by
  decide +kernel

theorem class_529_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 529)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 529 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 529).length := by
    cases h : getClassList 529
    · simp [h] at hm
    · simp
  have hle : (getClassList 529).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 529) hpos hle specs_529 gt_529 class_529_ok

private def specs_338 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_338 : GTree := (.bc 1 [15, 16, 17, 18, 19, 20, 21, 22, 3, 4, 5, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_338_ok :
    checkClassRefuted (getClassList 338) specs_338 gt_338 = true := by
  decide +kernel

theorem class_338_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 338)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 338 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 338).length := by
    cases h : getClassList 338
    · simp [h] at hm
    · simp
  have hle : (getClassList 338).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 338) hpos hle specs_338 gt_338 class_338_ok

private def specs_20 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_20 : GTree := .leaf

private theorem class_20_ok :
    checkClassRefuted (getClassList 20) specs_20 gt_20 = true := by
  decide +kernel

theorem class_20_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 20)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 20 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 20).length := by
    cases h : getClassList 20
    · simp [h] at hm
    · simp
  have hle : (getClassList 20).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 20) hpos hle specs_20 gt_20 class_20_ok

end Erdos811.C7m10
