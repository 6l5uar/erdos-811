import Erdos811.K23m6SOS3Core
import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6Dir3Data
import Erdos811.K23m6SOS3Data_3
import Erdos811.K23m6SOS3Snap_3
import Erdos811.K23m6Birkhoff

namespace Erdos811

lemma m3_mon3_ok : checkMon3Exact m3_kp1 m3_mon3 = true := by decide +kernel
lemma m3_mon3_bounds : checkMon3Bounds m3_kp1 m3_mon3 = true := by decide +kernel
lemma m3_box_ok : checkBirkhoffBox m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_B = true := by decide +kernel

lemma m3_ld_0_ok : checkLDLTAll m3_kp1 m3_ld_0 m3_qr_0 = true := by decide +kernel
lemma m3_ld_1_ok : checkLDLTAll m3_kp1 m3_ld_1 m3_qr_1 = true := by decide +kernel
lemma m3_ld_2_ok : checkLDLTAll m3_kp1 m3_ld_2 m3_qr_2 = true := by decide +kernel
lemma m3_ld_3_ok : checkLDLTAll m3_kp1 m3_ld_3 m3_qr_3 = true := by decide +kernel
lemma m3_ld_4_ok : checkLDLTAll m3_kp1 m3_ld_4 m3_qr_4 = true := by decide +kernel
lemma m3_ld_5_ok : checkLDLTAll m3_kp1 m3_ld_5 m3_qr_5 = true := by decide +kernel
lemma m3_ld_6_ok : checkLDLTAll m3_kp1 m3_ld_6 m3_qr_6 = true := by decide +kernel
lemma m3_ld_7_ok : checkLDLTAll m3_kp1 m3_ld_7 m3_qr_7 = true := by decide +kernel
lemma m3_ld_8_ok : checkLDLTAll m3_kp1 m3_ld_8 m3_qr_8 = true := by decide +kernel
lemma m3_ld_9_ok : checkLDLTAll m3_kp1 m3_ld_9 m3_qr_9 = true := by decide +kernel
lemma m3_ld_10_ok : checkLDLTAll m3_kp1 m3_ld_10 m3_qr_10 = true := by decide +kernel
lemma m3_ld_11_ok : checkLDLTAll m3_kp1 m3_ld_11 m3_qr_11 = true := by decide +kernel
lemma m3_ld_12_ok : checkLDLTAll m3_kp1 m3_ld_12 m3_qr_12 = true := by decide +kernel
lemma m3_ld_13_ok : checkLDLTAll m3_kp1 m3_ld_13 m3_qr_13 = true := by decide +kernel
lemma m3_ld_14_ok : checkLDLTAll m3_kp1 m3_ld_14 m3_qr_14 = true := by decide +kernel
lemma m3_ld_15_ok : checkLDLTAll m3_kp1 m3_ld_15 m3_qr_15 = true := by decide +kernel
lemma m3_ld_16_ok : checkLDLTAll m3_kp1 m3_ld_16 m3_qr_16 = true := by decide +kernel
lemma m3_ld_17_ok : checkLDLTAll m3_kp1 m3_ld_17 m3_qr_17 = true := by decide +kernel

def m3_aff_alpha_0 : List Int := [0, (-1 : Int), 0, 0, 0, (-1 : Int), 1, 0, 0, 0, 0, 0]
lemma m3_aff_0_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[0]! 0 1 m3_aff_alpha_0 = true := by decide +kernel
def m3_aff_alpha_1 : List Int := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
lemma m3_aff_1_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[1]! 1 1 m3_aff_alpha_1 = true := by decide +kernel
def m3_aff_alpha_2 : List Int := [1, 1, 0, 0, 0, 1, (-1 : Int), (-1 : Int), 0, 0, 0, 0]
lemma m3_aff_2_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[2]! 2 1 m3_aff_alpha_2 = true := by decide +kernel
def m3_aff_alpha_3 : List Int := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_3_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[3]! 3 1 m3_aff_alpha_3 = true := by decide +kernel
def m3_aff_alpha_4 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_4_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[4]! 4 1 m3_aff_alpha_4 = true := by decide +kernel
def m3_aff_alpha_5 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_5_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[5]! 5 1 m3_aff_alpha_5 = true := by decide +kernel
def m3_aff_alpha_6 : List Int := [0, 0, 0, (-1 : Int), (-1 : Int), 0, 0, 0, 1, 0, 0, 0]
lemma m3_aff_6_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[6]! 6 1 m3_aff_alpha_6 = true := by decide +kernel
def m3_aff_alpha_7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
lemma m3_aff_7_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[7]! 7 1 m3_aff_alpha_7 = true := by decide +kernel
def m3_aff_alpha_8 : List Int := [0, 0, 1, 1, 1, 0, 0, 0, (-1 : Int), (-1 : Int), 0, 0]
lemma m3_aff_8_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[8]! 8 1 m3_aff_alpha_8 = true := by decide +kernel
def m3_aff_alpha_9 : List Int := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_9_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[9]! 9 1 m3_aff_alpha_9 = true := by decide +kernel
def m3_aff_alpha_10 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_10_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[10]! 10 1 m3_aff_alpha_10 = true := by decide +kernel
def m3_aff_alpha_11 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_11_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[11]! 11 1 m3_aff_alpha_11 = true := by decide +kernel
def m3_aff_alpha_12 : List Int := [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_12_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[12]! 12 1 m3_aff_alpha_12 = true := by decide +kernel
def m3_aff_alpha_13 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_13_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[13]! 13 1 m3_aff_alpha_13 = true := by decide +kernel
def m3_aff_alpha_14 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_14_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[14]! 14 1 m3_aff_alpha_14 = true := by decide +kernel
def m3_aff_alpha_15 : List Int := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
lemma m3_aff_15_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[15]! 15 1 m3_aff_alpha_15 = true := by decide +kernel
def m3_aff_alpha_16 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_16_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[16]! 16 1 m3_aff_alpha_16 = true := by decide +kernel
def m3_aff_alpha_17 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
lemma m3_aff_17_ok : checkEdgeAffine m3_kp1 m3_Dm m3_allowed m3_freeCols m3_m0 m3_Psp[17]! 17 1 m3_aff_alpha_17 = true := by decide +kernel

def m3_wOf (i j l : Nat) : Int := dir3Weight m3_allowed[i]! m3_allowed[j]! m3_allowed[l]!

def m3_checkT2_i (i : Nat) : Bool :=
  m3_t2All[i]!.all fun (j, row) =>
    let t := accumT2Row m3_d m3_wOf m3_Psp i j (m3_Psp.drop j) j (zeroTrie 5)
    checkSparse5Eq m3_kp1 t row

def m3_checkT1_i (i : Nat) : Bool :=
  let tAcc := m3_t2All[i]!.foldl (fun acc (j, row) => addProdToTrie9 m3_kp1 m3_Psp[j]! row acc) (zeroTrie 9)
  checkTrieEq9 m3_kp1 tAcc (buildT1Trie9 m3_kp1 m3_t1All[i]!)

lemma m3_t2_0_ok : m3_checkT2_i 0 = true := by decide +kernel
lemma m3_t2_1_ok : m3_checkT2_i 1 = true := by decide +kernel
lemma m3_t2_2_ok : m3_checkT2_i 2 = true := by decide +kernel
lemma m3_t2_3_ok : m3_checkT2_i 3 = true := by decide +kernel
lemma m3_t2_4_ok : m3_checkT2_i 4 = true := by decide +kernel
lemma m3_t2_5_ok : m3_checkT2_i 5 = true := by decide +kernel
lemma m3_t2_6_ok : m3_checkT2_i 6 = true := by decide +kernel
lemma m3_t2_7_ok : m3_checkT2_i 7 = true := by decide +kernel
lemma m3_t2_8_ok : m3_checkT2_i 8 = true := by decide +kernel
lemma m3_t2_9_ok : m3_checkT2_i 9 = true := by decide +kernel
lemma m3_t2_10_ok : m3_checkT2_i 10 = true := by decide +kernel
lemma m3_t2_11_ok : m3_checkT2_i 11 = true := by decide +kernel
lemma m3_t2_12_ok : m3_checkT2_i 12 = true := by decide +kernel
lemma m3_t2_13_ok : m3_checkT2_i 13 = true := by decide +kernel
lemma m3_t2_14_ok : m3_checkT2_i 14 = true := by decide +kernel
lemma m3_t2_15_ok : m3_checkT2_i 15 = true := by decide +kernel
lemma m3_t2_16_ok : m3_checkT2_i 16 = true := by decide +kernel
lemma m3_t2_17_ok : m3_checkT2_i 17 = true := by decide +kernel
lemma m3_t1_0_ok : m3_checkT1_i 0 = true := by decide +kernel
lemma m3_t1_1_ok : m3_checkT1_i 1 = true := by decide +kernel
lemma m3_t1_2_ok : m3_checkT1_i 2 = true := by decide +kernel
lemma m3_t1_3_ok : m3_checkT1_i 3 = true := by decide +kernel
lemma m3_t1_4_ok : m3_checkT1_i 4 = true := by decide +kernel
lemma m3_t1_5_ok : m3_checkT1_i 5 = true := by decide +kernel
lemma m3_t1_6_ok : m3_checkT1_i 6 = true := by decide +kernel
lemma m3_t1_7_ok : m3_checkT1_i 7 = true := by decide +kernel
lemma m3_t1_8_ok : m3_checkT1_i 8 = true := by decide +kernel
lemma m3_t1_9_ok : m3_checkT1_i 9 = true := by decide +kernel
lemma m3_t1_10_ok : m3_checkT1_i 10 = true := by decide +kernel
lemma m3_t1_11_ok : m3_checkT1_i 11 = true := by decide +kernel
lemma m3_t1_12_ok : m3_checkT1_i 12 = true := by decide +kernel
lemma m3_t1_13_ok : m3_checkT1_i 13 = true := by decide +kernel
lemma m3_t1_14_ok : m3_checkT1_i 14 = true := by decide +kernel
lemma m3_t1_15_ok : m3_checkT1_i 15 = true := by decide +kernel
lemma m3_t1_16_ok : m3_checkT1_i 16 = true := by decide +kernel
lemma m3_t1_17_ok : m3_checkT1_i 17 = true := by decide +kernel

lemma m3_bound_ok : checkSparseResidualBound m3_cAzDm2 m3_cf ((m3_Dm : Int) ^ 3) m3_rhs m3_B m3_mon3 m3_azFinal m3_fFinal = true := by decide +kernel

end Erdos811
