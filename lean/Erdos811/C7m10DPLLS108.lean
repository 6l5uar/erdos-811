import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_798_6_3_ok :
    checkCutSlice (getClassList 798) apAnc_798 6 ((specs_798.drop 6).take 3) = true := by
  decide +kernel

private def specs_650 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_650 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 8 (.pus 9 (.pus 10 .leaf))) (.cons (.pus 2 (.pus 7 (.pus 9 .leaf))) (.cons (.pus 2 (.pus 7 .leaf)) (.cons (.pus 2 (.pus 5 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_650_ok :
    checkClassRefuted (getClassList 650) specs_650 gt_650 = true := by
  decide +kernel

theorem class_650_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 650)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 650 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 650).length := by
    cases h : getClassList 650
    · simp [h] at hm
    · simp
  have hle : (getClassList 650).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 650) hpos hle specs_650 gt_650 class_650_ok

private def specs_467 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_467 : GTree := (.bc 0 [17, 18, 19, 20, 21, 22, 23, 24, 8, 9, 10, 11, 12, 13, 14, 15, 16] (.cons (.pus 3 (.pus 6 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_467_ok :
    checkClassRefuted (getClassList 467) specs_467 gt_467 = true := by
  decide +kernel

theorem class_467_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 467)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 467 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 467).length := by
    cases h : getClassList 467
    · simp [h] at hm
    · simp
  have hle : (getClassList 467).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 467) hpos hle specs_467 gt_467 class_467_ok

private def specs_296 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_296 : GTree := (.pus 17 (.pus 18 .leaf))

private theorem class_296_ok :
    checkClassRefuted (getClassList 296) specs_296 gt_296 = true := by
  decide +kernel

theorem class_296_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 296)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 296 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 296).length := by
    cases h : getClassList 296
    · simp [h] at hm
    · simp
  have hle : (getClassList 296).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 296) hpos hle specs_296 gt_296 class_296_ok

private def specs_31 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_31 : GTree := .leaf

private theorem class_31_ok :
    checkClassRefuted (getClassList 31) specs_31 gt_31 = true := by
  decide +kernel

theorem class_31_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 31)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 31 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 31).length := by
    cases h : getClassList 31
    · simp [h] at hm
    · simp
  have hle : (getClassList 31).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 31) hpos hle specs_31 gt_31 class_31_ok

end Erdos811.C7m10
