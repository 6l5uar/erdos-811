import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData3

namespace Erdos811.C7m10

private def specs_756 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_756 : GTree := (.bc 1 [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 3] (.cons (.pus 13 (.pus 19 (.sp 25 (.pus 2 (.pua 5 24 (.pua 6 25 (.pua 7 24 (.pua 9 24 (.pua 10 25 (.pua 11 24 .leaf))))))) (.pus 2 (.sp 26 (.pua 5 24 (.pus 6 (.pua 7 24 (.pus 8 (.pua 9 24 .leaf))))) (.sp 27 (.pua 4 24 (.pua 6 24 (.pus 7 (.pua 8 24 (.pus 9 .leaf))))) (.pus 17 (.pus 30 (.pus 32 (.pus 33 (.pus 6 .leaf))))))))))) (.cons (.sp 26 (.pus 1 (.pus 2 (.pus 5 (.pua 6 25 (.pua 7 26 (.pus 9 (.pua 10 25 (.pua 11 25 (.pua 12 26 (.pus 13 .leaf)))))))))) (.pus 13 (.pus 18 (.pus 12 (.pus 23 (.pus 28 (.pus 31 (.pus 32 (.pus 33 (.pus 1 (.pus 2 .leaf))))))))))) (.cons (.pus 11 (.pus 13 (.pus 2 (.pus 1 (.sp 27 .leaf (.pus 15 (.pus 18 (.pus 19 (.pus 21 (.pus 22 .leaf)))))))))) (.cons (.pus 17 (.pus 19 (.pus 12 (.pus 13 (.pus 14 (.pus 18 (.pus 20 .leaf))))))) (.cons (.pus 19 (.pus 2 (.pus 10 (.pus 11 (.pus 14 (.pus 16 (.pus 17 .leaf))))))) (.cons (.pus 12 (.pus 17 (.pus 18 (.pus 23 (.pus 31 (.pus 32 (.pus 1 .leaf))))))) (.cons (.pus 9 (.pus 12 (.pus 15 (.pus 18 (.pus 21 (.pus 23 (.pus 31 .leaf))))))) (.cons (.pus 2 (.pus 3 (.pus 10 (.pus 11 (.pus 13 .leaf))))) (.cons (.pus 3 (.pus 8 (.pus 9 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons .leaf (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))))))

private theorem class_756_ok :
    checkClassRefuted (getClassList 756) specs_756 gt_756 = true := by
  decide +kernel

theorem class_756_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 756)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 756 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 756).length := by
    cases h : getClassList 756
    · simp [h] at hm
    · simp
  have hle : (getClassList 756).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 756) hpos hle specs_756 gt_756 class_756_ok

theorem cutslice_782_0_1_ok :
    checkCutSlice (getClassList 782) apAnc_782 0 ((specs_782.drop 0).take 1) = true := by
  decide +kernel

private def specs_667 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_667 : GTree := (.bc 0 [20, 21, 22, 23, 24, 25, 26, 27, 28, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] (.cons (.pus 3 (.pus 6 (.pus 8 (.pus 9 (.pus 11 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 (.pus 7 (.pus 8 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 1 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_667_ok :
    checkClassRefuted (getClassList 667) specs_667 gt_667 = true := by
  decide +kernel

theorem class_667_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 667)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 667 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 667).length := by
    cases h : getClassList 667
    · simp [h] at hm
    · simp
  have hle : (getClassList 667).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 667) hpos hle specs_667 gt_667 class_667_ok

private def specs_554 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_554 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 4 (.pus 6 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 1 .leaf) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_554_ok :
    checkClassRefuted (getClassList 554) specs_554 gt_554 = true := by
  decide +kernel

theorem class_554_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 554)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 554 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 554).length := by
    cases h : getClassList 554
    · simp [h] at hm
    · simp
  have hle : (getClassList 554).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 554) hpos hle specs_554 gt_554 class_554_ok

private def specs_309 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_309 : GTree := (.bc 0 [15, 16, 17, 18, 19, 20, 21, 22, 6, 7, 8, 9, 10, 11, 12, 13, 14] (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))

private theorem class_309_ok :
    checkClassRefuted (getClassList 309) specs_309 gt_309 = true := by
  decide +kernel

theorem class_309_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 309)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 309 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 309).length := by
    cases h : getClassList 309
    · simp [h] at hm
    · simp
  have hle : (getClassList 309).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 309) hpos hle specs_309 gt_309 class_309_ok

private def specs_217 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_217 : GTree := (.pus 9 .leaf)

private theorem class_217_ok :
    checkClassRefuted (getClassList 217) specs_217 gt_217 = true := by
  decide +kernel

theorem class_217_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 217)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 217 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 217).length := by
    cases h : getClassList 217
    · simp [h] at hm
    · simp
  have hle : (getClassList 217).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 217) hpos hle specs_217 gt_217 class_217_ok

end Erdos811.C7m10
