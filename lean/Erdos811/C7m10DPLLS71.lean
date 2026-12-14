import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

theorem cutslice_807_4_1_ok :
    checkCutSlice (getClassList 807) apAnc_807 4 ((specs_807.drop 4).take 1) = true := by
  decide +kernel

private def specs_416 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_416 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))

private theorem class_416_ok :
    checkClassRefuted (getClassList 416) specs_416 gt_416 = true := by
  decide +kernel

theorem class_416_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 416)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 416 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 416).length := by
    cases h : getClassList 416
    · simp [h] at hm
    · simp
  have hle : (getClassList 416).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 416) hpos hle specs_416 gt_416 class_416_ok

private def specs_315 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_315 : GTree := (.pus 19 (.pus 22 .leaf))

private theorem class_315_ok :
    checkClassRefuted (getClassList 315) specs_315 gt_315 = true := by
  decide +kernel

theorem class_315_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 315)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 315 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 315).length := by
    cases h : getClassList 315
    · simp [h] at hm
    · simp
  have hle : (getClassList 315).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 315) hpos hle specs_315 gt_315 class_315_ok

private def specs_76 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_76 : GTree := .leaf

private theorem class_76_ok :
    checkClassRefuted (getClassList 76) specs_76 gt_76 = true := by
  decide +kernel

theorem class_76_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 76)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 76 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 76).length := by
    cases h : getClassList 76
    · simp [h] at hm
    · simp
  have hle : (getClassList 76).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 76) hpos hle specs_76 gt_76 class_76_ok

end Erdos811.C7m10
