import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_801_0_1_ok :
    checkCutSlice (getClassList 801) apAnc_801 0 ((specs_801.drop 0).take 1) = true := by
  decide +kernel

private def specs_674 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_674 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 4 (.pus 8 (.pus 10 (.pus 13 (.pus 16 (.pus 19 (.pus 20 (.pus 26 .leaf)))))))) (.cons (.pus 4 (.pus 8 (.pus 10 (.pus 13 (.pus 15 (.pus 16 (.pus 18 .leaf))))))) (.cons (.pus 6 (.pus 8 (.pus 9 (.pus 10 (.pus 12 .leaf))))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 1 (.pus 2 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 (.pus 5 .leaf))) (.cons (.pus 2 (.pus 3 .leaf)) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))

private theorem class_674_ok :
    checkClassRefuted (getClassList 674) specs_674 gt_674 = true := by
  decide +kernel

theorem class_674_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 674)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 674 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 674).length := by
    cases h : getClassList 674
    · simp [h] at hm
    · simp
  have hle : (getClassList 674).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 674) hpos hle specs_674 gt_674 class_674_ok

private def specs_584 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_584 : GTree := (.bc 0 [19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 13, 14, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 8 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 4 .leaf)) (.cons (.pus 1 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_584_ok :
    checkClassRefuted (getClassList 584) specs_584 gt_584 = true := by
  decide +kernel

theorem class_584_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 584)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 584 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 584).length := by
    cases h : getClassList 584
    · simp [h] at hm
    · simp
  have hle : (getClassList 584).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 584) hpos hle specs_584 gt_584 class_584_ok

private def specs_273 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_273 : GTree := (.bc 2 [15, 16, 17, 18, 19, 20, 21, 22, 3, 4, 5, 6, 7, 8, 13, 14] (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_273_ok :
    checkClassRefuted (getClassList 273) specs_273 gt_273 = true := by
  decide +kernel

theorem class_273_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 273)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 273 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 273).length := by
    cases h : getClassList 273
    · simp [h] at hm
    · simp
  have hle : (getClassList 273).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 273) hpos hle specs_273 gt_273 class_273_ok

private def specs_149 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_149 : GTree := (.pus 4 .leaf)

private theorem class_149_ok :
    checkClassRefuted (getClassList 149) specs_149 gt_149 = true := by
  decide +kernel

theorem class_149_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 149)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 149 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 149).length := by
    cases h : getClassList 149
    · simp [h] at hm
    · simp
  have hle : (getClassList 149).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 149) hpos hle specs_149 gt_149 class_149_ok

private def specs_89 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_89 : GTree := .leaf

private theorem class_89_ok :
    checkClassRefuted (getClassList 89) specs_89 gt_89 = true := by
  decide +kernel

theorem class_89_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 89)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 89 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 89).length := by
    cases h : getClassList 89
    · simp [h] at hm
    · simp
  have hle : (getClassList 89).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 89) hpos hle specs_89 gt_89 class_89_ok

end Erdos811.C7m10
