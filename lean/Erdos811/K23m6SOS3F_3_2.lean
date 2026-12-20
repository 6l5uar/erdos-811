import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_3
import Erdos811.K23m6SOS3Snap_3

namespace Erdos811

lemma m3_f_b2_ok : checkFBatch m3_kp1 165 (((m3_Psp.zip m3_t1All).drop 6).take 3) m3_f_s2 m3_f_s3 = true := by decide +kernel

end Erdos811
