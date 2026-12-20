import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_1
import Erdos811.K23m6SOS3Snap_1

namespace Erdos811

lemma m1_f_b4_ok : checkFBatch m1_kp1 364 (((m1_Psp.zip m1_t1All).drop 12).take 3) m1_f_s4 m1_f_s5 = true := by decide +kernel

end Erdos811
