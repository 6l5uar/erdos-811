import Erdos811.C7m10DPLLCore
import Erdos811.C7m10DPLLHeavyData2

namespace Erdos811.C7m10

theorem cutslice_788_2_1_ok :
    checkCutSlice (getClassList 788) apAnc_788 2 ((specs_788.drop 2).take 1) = true := by
  decide +kernel

private def specs_707 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_707 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.sp 22 (.pua 4 21 (.pua 5 21 (.pus 6 (.pua 7 21 (.pua 8 21 (.pus 9 (.pua 10 21 (.pus 11 .leaf)))))))) (.pus 8 (.sp 23 (.pus 1 (.pus 2 (.pua 4 21 (.pua 5 21 (.pua 6 23 (.pua 7 21 .leaf)))))) (.sp 24 (.pus 2 (.pua 3 21 (.pua 5 21 (.pua 6 21 (.pus 7 (.pua 9 21 .leaf)))))) (.pus 6 (.pus 7 (.pus 11 (.pus 12 (.pus 15 (.pus 16 .leaf)))))))))) (.cons (.pus 7 (.pus 8 (.pus 12 (.pus 16 (.pus 20 (.pus 25 (.pus 27 (.pus 29 (.pus 30 .leaf))))))))) (.cons (.pus 5 (.pus 8 (.sp 24 .leaf (.pus 1 (.pus 2 (.pus 4 (.pus 7 (.pus 10 .leaf)))))))) (.cons (.pus 6 (.pus 8 (.pus 11 (.pus 12 (.pus 13 (.pus 15 (.pus 16 .leaf))))))) (.cons (.pus 1 (.pus 2 (.pus 3 (.pus 5 (.pus 6 (.pus 8 .leaf)))))) (.cons (.pus 6 (.pus 7 (.pus 8 (.pus 11 (.pus 12 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 6 .leaf)))) (.cons (.pus 2 (.pus 3 (.pus 4 .leaf))) (.cons (.pus 1 (.pus 2 .leaf)) (.cons (.pus 3 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))))))))

private theorem class_707_ok :
    checkClassRefuted (getClassList 707) specs_707 gt_707 = true := by
  decide +kernel

theorem class_707_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 707)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 707 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 707).length := by
    cases h : getClassList 707
    · simp [h] at hm
    · simp
  have hle : (getClassList 707).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 707) hpos hle specs_707 gt_707 class_707_ok

private def specs_684 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_684 : GTree := (.bc 0 [21, 22, 23, 24, 25, 26, 27, 28, 29, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (.cons (.pus 2 (.pus 4 (.pus 7 (.pus 8 (.pus 11 (.pus 12 (.pus 15 .leaf))))))) (.cons (.pus 6 (.pus 8 (.pus 10 (.pus 12 .leaf)))) (.cons (.pus 2 (.pus 4 (.pus 8 (.pus 10 (.pus 11 .leaf))))) (.cons (.pus 3 (.pus 4 (.pus 5 (.pus 7 .leaf)))) (.cons (.pus 4 (.pus 7 (.pus 8 (.pus 9 .leaf)))) (.cons (.pus 1 (.pus 3 .leaf)) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))))))))

private theorem class_684_ok :
    checkClassRefuted (getClassList 684) specs_684 gt_684 = true := by
  decide +kernel

theorem class_684_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 684)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 684 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 684).length := by
    cases h : getClassList 684
    · simp [h] at hm
    · simp
  have hle : (getClassList 684).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 684) hpos hle specs_684 gt_684 class_684_ok

private def specs_558 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_558 : GTree := (.bc 1 [19, 20, 21, 22, 23, 24, 25, 26, 5, 6, 7, 8, 15, 16, 17, 18] (.cons (.pus 3 (.pus 4 (.pus 6 (.pus 7 .leaf)))) (.cons (.pus 7 .leaf) (.cons (.pus 3 (.pus 4 .leaf)) (.cons (.pus 2 .leaf) (.cons (.pus 1 .leaf) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil)))))))))))))))))

private theorem class_558_ok :
    checkClassRefuted (getClassList 558) specs_558 gt_558 = true := by
  decide +kernel

theorem class_558_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 558)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 558 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 558).length := by
    cases h : getClassList 558
    · simp [h] at hm
    · simp
  have hle : (getClassList 558).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 558) hpos hle specs_558 gt_558 class_558_ok

private def specs_386 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_386 : GTree := (.bc 0 [16, 17, 18, 19, 20, 21, 22, 23, 9, 10, 11, 12, 13, 14, 15] (.cons (.pus 2 (.pus 3 .leaf)) (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf (.cons .leaf .nil))))))))))))))))

private theorem class_386_ok :
    checkClassRefuted (getClassList 386) specs_386 gt_386 = true := by
  decide +kernel

theorem class_386_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 386)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 386 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 386).length := by
    cases h : getClassList 386
    · simp [h] at hm
    · simp
  have hle : (getClassList 386).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 386) hpos hle specs_386 gt_386 class_386_ok

private def specs_177 : List (Vec64 Bool × Vec64 Bool × GTree) := []
private def gt_177 : GTree := (.pus 6 .leaf)

private theorem class_177_ok :
    checkClassRefuted (getClassList 177) specs_177 gt_177 = true := by
  decide +kernel

theorem class_177_refuted {F : Vec64 Bool} :
    (let d := buildClassData (getClassList 177)
     ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F) → False := by
  have hm := classes_meta_ok 177 (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  have hpos : 0 < (getClassList 177).length := by
    cases h : getClassList 177
    · simp [h] at hm
    · simp
  have hle : (getClassList 177).length ≤ 64 := hm.1.1.1.2
  exact refute_of_checkClassRefuted (getClassList 177) hpos hle specs_177 gt_177 class_177_ok

end Erdos811.C7m10
