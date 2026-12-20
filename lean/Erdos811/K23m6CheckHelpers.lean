import Erdos811.Orbits6
import Erdos811.K23m6QTreeData
import Erdos811.K23m6PatK23
import Erdos811.K5MinusP4CheckHelpers

namespace Erdos811

def checkOrbitK23 (yRow : YRowFn)
    (codesV1 : Array ℕ) (qintV1 : Array ℤ)
    (codesM : Array ℕ) (qintM : Array ℤ)
    (codesB : Array ℕ) (qintB : Array ℤ)
    (codesR : Array ℕ) (qintR : Array ℤ)
    (p : Pat5) : Bool :=
  if patHasK23Bool p then true
  else
    let (s15, s60, s30) := evalV1Pat5 6 (by decide) codesV1 qintV1 p
    let ((s5_m, d4_m), (s5_b, d4_b), (s5_r, d4_r)) :=
      evalV3Pat5 6 (by decide) codesM qintM codesB qintB codesR qintR p
    let (balA20, balB20) := balAB20Fast 6 yRow p
    let s5_tot : ℤ := 2 * s15 + 12 * s5_m + 4 * s5_b + 12 * s5_r
    let d4_tot : ℤ := 2 * s60 + 6 * d4_m + 2 * d4_b + 6 * d4_r
    let c0 : ℤ := 6 * balA20 + s5_tot + u_coeff_m6 * (571490 - 5000 * dir3CutSum10 p)
    let e1 : ℤ := -6 * balB20 + d4_tot
    let e2 : ℤ := s30
    decide (c0 ≤ -Delta_int_m6 ∧ e1 ≤ M1_int_m6 ∧ e2 ≤ M2_int_m6)

def checkOrbitK23Tree (yRow : YRowFn)
    (tV1 tM tB tR : QTree) (p : Pat5) : Bool :=
  if patHasK23Bool p then true
  else
    let (s15, s60, s30) := evalV1Pat5Tree 6 (by decide) tV1 p
    let ((s5_m, d4_m), (s5_b, d4_b), (s5_r, d4_r)) := evalV3Pat5Tree 6 (by decide) tM tB tR p
    let (balA20, balB20) := balAB20Fast 6 yRow p
    let s5_tot : ℤ := 2 * s15 + 12 * s5_m + 4 * s5_b + 12 * s5_r
    let d4_tot : ℤ := 2 * s60 + 6 * d4_m + 2 * d4_b + 6 * d4_r
    let c0 : ℤ := 6 * balA20 + s5_tot + u_coeff_m6 * (571490 - 5000 * dir3CutSum10 p)
    let e1 : ℤ := -6 * balB20 + d4_tot
    let e2 : ℤ := s30
    decide (c0 ≤ -Delta_int_m6 ∧ e1 ≤ M1_int_m6 ∧ e2 ≤ M2_int_m6)

def checkOrbitK23_m6 : Pat5 → Bool :=
  checkOrbitK23Tree yRow_K23_m6 qtree_v1_m6 qtree_mono_m6 qtree_bi_m6 qtree_rain_m6

lemma checkOrbitK23_m6_eq_tree (p : Pat5) :
    checkOrbitK23 yRow_K23_m6 codes_v1_m6 qint_v1_m6
      codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6 p =
    checkOrbitK23_m6 p := by
  have hv1 : ∀ code, lookupQInt codes_v1_m6 qint_v1_m6 code = qtree_v1_m6.lookup code :=
    fun code => (qtree_v1_m6_eq code).symm
  have hm : ∀ code, lookupQInt codes_mono_m6 qint_mono_m6 code = qtree_mono_m6.lookup code :=
    fun code => (qtree_mono_m6_eq code).symm
  have hb : ∀ code, lookupQInt codes_bi_m6 qint_bi_m6 code = qtree_bi_m6.lookup code :=
    fun code => (qtree_bi_m6_eq code).symm
  have hr : ∀ code, lookupQInt codes_rain_m6 qint_rain_m6 code = qtree_rain_m6.lookup code :=
    fun code => (qtree_rain_m6_eq code).symm
  unfold checkOrbitK23 checkOrbitK23_m6 checkOrbitK23Tree
  have hev1 : evalV1Pat5 6 (by decide) codes_v1_m6 qint_v1_m6 p = evalV1Pat5Tree 6 (by decide) qtree_v1_m6 p := by
    unfold evalV1Pat5 evalV1Pat5Tree
    simp only [hv1, canonV1Flat_eq]
  have hev3 : evalV3Pat5 6 (by decide) codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6 p =
      evalV3Pat5Tree 6 (by decide) qtree_mono_m6 qtree_bi_m6 qtree_rain_m6 p := by
    unfold evalV3Pat5 evalV3Pat5Tree
    simp only [hm, hb, hr, canonV3FlatN_eq]
  rw [hev1, hev3]

lemma checkOrbitK23_m6_eq :
    checkOrbitK23 yRow_K23_m6 codes_v1_m6 qint_v1_m6
      codes_mono_m6 qint_mono_m6 codes_bi_m6 qint_bi_m6 codes_rain_m6 qint_rain_m6 =
    checkOrbitK23_m6 :=
  funext checkOrbitK23_m6_eq_tree

end Erdos811
