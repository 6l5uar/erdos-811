import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_3
import Erdos811.K23m6SOS3Snap_3

namespace Erdos811

lemma m3_az_b7_ok : checkAzBatch m3_kp1 165 (((m3_Psp.zip m3_qrows).drop 14).take 2) m3_az_s7 m3_az_s8 = true := by decide +kernel

end Erdos811
