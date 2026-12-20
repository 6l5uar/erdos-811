import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_0
import Erdos811.K23m6SOS3Snap_0

namespace Erdos811

set_option maxRecDepth 200000 in
lemma m0_f_b0_ok : checkFBatch m0_kp1 560 (((m0_Psp.zip m0_t1All).drop 0).take 3) [] m0_f_s1 = true := by decide +kernel

end Erdos811
