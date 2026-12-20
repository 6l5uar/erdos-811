import Erdos811.K23m6SOS3Core
import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6Dir3Data
import Erdos811.K23m6SOS3Data_1
import Erdos811.K23m6SOS3Snap_1
import Erdos811.K23m6Birkhoff

namespace Erdos811

lemma m1_mon3_ok : checkMon3Exact m1_kp1 m1_mon3 = true := by decide +kernel
lemma m1_mon3_bounds : checkMon3Bounds m1_kp1 m1_mon3 = true := by decide +kernel
lemma m1_box_ok : checkBirkhoffBox m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_B = true := by decide +kernel

lemma m1_ld_0_ok : checkLDLTAll m1_kp1 m1_ld_0 m1_qr_0 = true := by decide +kernel
lemma m1_ld_1_ok : checkLDLTAll m1_kp1 m1_ld_1 m1_qr_1 = true := by decide +kernel
lemma m1_ld_2_ok : checkLDLTAll m1_kp1 m1_ld_2 m1_qr_2 = true := by decide +kernel
lemma m1_ld_3_ok : checkLDLTAll m1_kp1 m1_ld_3 m1_qr_3 = true := by decide +kernel
lemma m1_ld_4_ok : checkLDLTAll m1_kp1 m1_ld_4 m1_qr_4 = true := by decide +kernel
lemma m1_ld_5_ok : checkLDLTAll m1_kp1 m1_ld_5 m1_qr_5 = true := by decide +kernel
lemma m1_ld_6_ok : checkLDLTAll m1_kp1 m1_ld_6 m1_qr_6 = true := by decide +kernel
lemma m1_ld_7_ok : checkLDLTAll m1_kp1 m1_ld_7 m1_qr_7 = true := by decide +kernel
lemma m1_ld_8_ok : checkLDLTAll m1_kp1 m1_ld_8 m1_qr_8 = true := by decide +kernel
lemma m1_ld_9_ok : checkLDLTAll m1_kp1 m1_ld_9 m1_qr_9 = true := by decide +kernel
lemma m1_ld_10_ok : checkLDLTAll m1_kp1 m1_ld_10 m1_qr_10 = true := by decide +kernel
lemma m1_ld_11_ok : checkLDLTAll m1_kp1 m1_ld_11 m1_qr_11 = true := by decide +kernel
lemma m1_ld_12_ok : checkLDLTAll m1_kp1 m1_ld_12 m1_qr_12 = true := by decide +kernel
lemma m1_ld_13_ok : checkLDLTAll m1_kp1 m1_ld_13 m1_qr_13 = true := by decide +kernel
lemma m1_ld_14_ok : checkLDLTAll m1_kp1 m1_ld_14 m1_qr_14 = true := by decide +kernel
lemma m1_ld_15_ok : checkLDLTAll m1_kp1 m1_ld_15 m1_qr_15 = true := by decide +kernel
lemma m1_ld_16_ok : checkLDLTAll m1_kp1 m1_ld_16 m1_qr_16 = true := by decide +kernel
lemma m1_ld_17_ok : checkLDLTAll m1_kp1 m1_ld_17 m1_qr_17 = true := by decide +kernel
lemma m1_ld_18_ok : checkLDLTAll m1_kp1 m1_ld_18 m1_qr_18 = true := by decide +kernel
lemma m1_ld_19_ok : checkLDLTAll m1_kp1 m1_ld_19 m1_qr_19 = true := by decide +kernel
lemma m1_ld_20_ok : checkLDLTAll m1_kp1 m1_ld_20 m1_qr_20 = true := by decide +kernel
lemma m1_ld_21_ok : checkLDLTAll m1_kp1 m1_ld_21 m1_qr_21 = true := by decide +kernel

def m1_aff_alpha_0 : List Int := [0, (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), 1, 0, 0, 0, 0, 0]
lemma m1_aff_0_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[0]! 0 1 m1_aff_alpha_0 = true := by decide +kernel
def m1_aff_alpha_1 : List Int := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
lemma m1_aff_1_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[1]! 1 1 m1_aff_alpha_1 = true := by decide +kernel
def m1_aff_alpha_2 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
lemma m1_aff_2_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[2]! 2 1 m1_aff_alpha_2 = true := by decide +kernel
def m1_aff_alpha_3 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
lemma m1_aff_3_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[3]! 3 1 m1_aff_alpha_3 = true := by decide +kernel
def m1_aff_alpha_4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
lemma m1_aff_4_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[4]! 4 1 m1_aff_alpha_4 = true := by decide +kernel
def m1_aff_alpha_5 : List Int := [1, 1, 1, 1, 1, 1, (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), 0]
lemma m1_aff_5_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[5]! 5 1 m1_aff_alpha_5 = true := by decide +kernel
def m1_aff_alpha_6 : List Int := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_6_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[6]! 6 1 m1_aff_alpha_6 = true := by decide +kernel
def m1_aff_alpha_7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_7_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[7]! 7 1 m1_aff_alpha_7 = true := by decide +kernel
def m1_aff_alpha_8 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_8_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[8]! 8 1 m1_aff_alpha_8 = true := by decide +kernel
def m1_aff_alpha_9 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_9_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[9]! 9 1 m1_aff_alpha_9 = true := by decide +kernel
def m1_aff_alpha_10 : List Int := [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_10_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[10]! 10 1 m1_aff_alpha_10 = true := by decide +kernel
def m1_aff_alpha_11 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_11_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[11]! 11 1 m1_aff_alpha_11 = true := by decide +kernel
def m1_aff_alpha_12 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_12_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[12]! 12 1 m1_aff_alpha_12 = true := by decide +kernel
def m1_aff_alpha_13 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_13_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[13]! 13 1 m1_aff_alpha_13 = true := by decide +kernel
def m1_aff_alpha_14 : List Int := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_14_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[14]! 14 1 m1_aff_alpha_14 = true := by decide +kernel
def m1_aff_alpha_15 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_15_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[15]! 15 1 m1_aff_alpha_15 = true := by decide +kernel
def m1_aff_alpha_16 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_16_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[16]! 16 1 m1_aff_alpha_16 = true := by decide +kernel
def m1_aff_alpha_17 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_17_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[17]! 17 1 m1_aff_alpha_17 = true := by decide +kernel
def m1_aff_alpha_18 : List Int := [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_18_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[18]! 18 1 m1_aff_alpha_18 = true := by decide +kernel
def m1_aff_alpha_19 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_19_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[19]! 19 1 m1_aff_alpha_19 = true := by decide +kernel
def m1_aff_alpha_20 : List Int := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
lemma m1_aff_20_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[20]! 20 1 m1_aff_alpha_20 = true := by decide +kernel
def m1_aff_alpha_21 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m1_aff_21_ok : checkEdgeAffine m1_kp1 m1_Dm m1_allowed m1_freeCols m1_m0 m1_Psp[21]! 21 1 m1_aff_alpha_21 = true := by decide +kernel

def m1_wOf (i j l : Nat) : Int := dir3Weight m1_allowed[i]! m1_allowed[j]! m1_allowed[l]!

def m1_checkT2_i (i : Nat) : Bool :=
  m1_t2All[i]!.all fun (j, row) =>
    let t := accumT2Row m1_d m1_wOf m1_Psp i j (m1_Psp.drop j) j (zeroTrie 5)
    checkSparse5Eq m1_kp1 t row

def m1_checkT1_i (i : Nat) : Bool :=
  let tAcc := m1_t2All[i]!.foldl (fun acc (j, row) => addProdToTrie9 m1_kp1 m1_Psp[j]! row acc) (zeroTrie 9)
  checkTrieEq9 m1_kp1 tAcc (buildT1Trie9 m1_kp1 m1_t1All[i]!)

lemma m1_t2_0_ok : m1_checkT2_i 0 = true := by decide +kernel
lemma m1_t2_1_ok : m1_checkT2_i 1 = true := by decide +kernel
lemma m1_t2_2_ok : m1_checkT2_i 2 = true := by decide +kernel
lemma m1_t2_3_ok : m1_checkT2_i 3 = true := by decide +kernel
lemma m1_t2_4_ok : m1_checkT2_i 4 = true := by decide +kernel
lemma m1_t2_5_ok : m1_checkT2_i 5 = true := by decide +kernel
lemma m1_t2_6_ok : m1_checkT2_i 6 = true := by decide +kernel
lemma m1_t2_7_ok : m1_checkT2_i 7 = true := by decide +kernel
lemma m1_t2_8_ok : m1_checkT2_i 8 = true := by decide +kernel
lemma m1_t2_9_ok : m1_checkT2_i 9 = true := by decide +kernel
lemma m1_t2_10_ok : m1_checkT2_i 10 = true := by decide +kernel
lemma m1_t2_11_ok : m1_checkT2_i 11 = true := by decide +kernel
lemma m1_t2_12_ok : m1_checkT2_i 12 = true := by decide +kernel
lemma m1_t2_13_ok : m1_checkT2_i 13 = true := by decide +kernel
lemma m1_t2_14_ok : m1_checkT2_i 14 = true := by decide +kernel
lemma m1_t2_15_ok : m1_checkT2_i 15 = true := by decide +kernel
lemma m1_t2_16_ok : m1_checkT2_i 16 = true := by decide +kernel
lemma m1_t2_17_ok : m1_checkT2_i 17 = true := by decide +kernel
lemma m1_t2_18_ok : m1_checkT2_i 18 = true := by decide +kernel
lemma m1_t2_19_ok : m1_checkT2_i 19 = true := by decide +kernel
lemma m1_t2_20_ok : m1_checkT2_i 20 = true := by decide +kernel
lemma m1_t2_21_ok : m1_checkT2_i 21 = true := by decide +kernel
lemma m1_t1_0_ok : m1_checkT1_i 0 = true := by decide +kernel
lemma m1_t1_1_ok : m1_checkT1_i 1 = true := by decide +kernel
lemma m1_t1_2_ok : m1_checkT1_i 2 = true := by decide +kernel
lemma m1_t1_3_ok : m1_checkT1_i 3 = true := by decide +kernel
lemma m1_t1_4_ok : m1_checkT1_i 4 = true := by decide +kernel
lemma m1_t1_5_ok : m1_checkT1_i 5 = true := by decide +kernel
lemma m1_t1_6_ok : m1_checkT1_i 6 = true := by decide +kernel
lemma m1_t1_7_ok : m1_checkT1_i 7 = true := by decide +kernel
lemma m1_t1_8_ok : m1_checkT1_i 8 = true := by decide +kernel
lemma m1_t1_9_ok : m1_checkT1_i 9 = true := by decide +kernel
lemma m1_t1_10_ok : m1_checkT1_i 10 = true := by decide +kernel
lemma m1_t1_11_ok : m1_checkT1_i 11 = true := by decide +kernel
lemma m1_t1_12_ok : m1_checkT1_i 12 = true := by decide +kernel
lemma m1_t1_13_ok : m1_checkT1_i 13 = true := by decide +kernel
lemma m1_t1_14_ok : m1_checkT1_i 14 = true := by decide +kernel
lemma m1_t1_15_ok : m1_checkT1_i 15 = true := by decide +kernel
lemma m1_t1_16_ok : m1_checkT1_i 16 = true := by decide +kernel
lemma m1_t1_17_ok : m1_checkT1_i 17 = true := by decide +kernel
lemma m1_t1_18_ok : m1_checkT1_i 18 = true := by decide +kernel
lemma m1_t1_19_ok : m1_checkT1_i 19 = true := by decide +kernel
lemma m1_t1_20_ok : m1_checkT1_i 20 = true := by decide +kernel
lemma m1_t1_21_ok : m1_checkT1_i 21 = true := by decide +kernel

lemma m1_bound_ok : checkSparseResidualBound m1_cAzDm2 m1_cf ((m1_Dm : Int) ^ 3) m1_rhs m1_B m1_mon3 m1_azFinal m1_fFinal = true := by decide +kernel

end Erdos811
