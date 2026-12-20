import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_0
import Erdos811.K23m6SOS3Snap_0

namespace Erdos811

lemma m0_f_b5_ok : checkFBatch m0_kp1 560 (((m0_Psp.zip m0_t1All).drop 15).take 3) m0_f_s5 m0_f_s6 = true := by decide +kernel

end Erdos811
