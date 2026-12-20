import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_0
import Erdos811.K23m6SOS3Snap_0

namespace Erdos811

lemma m0_az_b7_ok : checkAzBatch m0_kp1 560 (((m0_Psp.zip m0_qrows).drop 14).take 2) m0_az_s7 m0_az_s8 = true := by decide +kernel

end Erdos811
