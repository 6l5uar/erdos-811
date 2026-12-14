import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_803_6_2_ok :
    checkCutSlice (getClassList 803) apAnc_803 6 ((specs_803.drop 6).take 2) = true := by
  decide +kernel

private def specs_680 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_680 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 (.pus 9 (.pus 10 (.pus 11 .leaf))))))) (.cons (.pus 6 (.pus 7 (.pus 9 (.pus 10 .leaf)))) (.cons (.pus 3 (.pus 4 (.pus 8 (.pus 9 (.pus 10 .leaf))))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 5 (.pus 7 .leaf))))) (.cons (.pus 1 (.pus 3 (.pus 4 (.pus 5 .leaf)))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_680_ok :
    checkClassRefuted (getClassList 680) specs_680 gt_680 = true := by
  decide +kernel

theorem class_680_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 680)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 680 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 680).length := by
    cases h : getClassList 680
    · simp [h] at hm
    · simp
  have hle : (getClassList 680).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 680) hpos hle specs_680 gt_680 class_680_ok

private def specs_586 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_586 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 13, 14, 15, 16, 17, 18] (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 7 .leaf))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))

private theorem class_586_ok :
    checkClassRefuted (getClassList 586) specs_586 gt_586 = true := by
  decide +kernel

theorem class_586_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 586)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 586 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 586).length := by
    cases h : getClassList 586
    · simp [h] at hm
    · simp
  have hle : (getClassList 586).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 586) hpos hle specs_586 gt_586 class_586_ok

private def specs_363 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_363 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_363_ok :
    checkClassRefuted (getClassList 363) specs_363 gt_363 = true := by
  decide +kernel

theorem class_363_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 363)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 363 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 363).length := by
    cases h : getClassList 363
    · simp [h] at hm
    · simp
  have hle : (getClassList 363).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 363) hpos hle specs_363 gt_363 class_363_ok

private def specs_189 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_189 : GTree := (.pus 5 .leaf)

private theorem class_189_ok :
    checkClassRefuted (getClassList 189) specs_189 gt_189 = true := by
  decide +kernel

theorem class_189_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 189)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 189 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 189).length := by
    cases h : getClassList 189
    · simp [h] at hm
    · simp
  have hle : (getClassList 189).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 189) hpos hle specs_189 gt_189 class_189_ok

end Erdos811.C7m10
