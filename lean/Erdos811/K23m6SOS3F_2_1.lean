import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_2
import Erdos811.K23m6SOS3Snap_2

namespace Erdos811

lemma m2_f_b1_ok : checkFBatch m2_kp1 969 (((m2_Psp.zip m2_t1All).drop 3).take 3) m2_f_s1 m2_f_s2 = true := by decide +kernel

end Erdos811
