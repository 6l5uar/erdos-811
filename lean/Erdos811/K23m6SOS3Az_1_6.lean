import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_1
import Erdos811.K23m6SOS3Snap_1

namespace Erdos811

lemma m1_az_b6_ok : checkAzBatch m1_kp1 364 (((m1_Psp.zip m1_qrows).drop 12).take 2) m1_az_s6 m1_az_s7 = true := by decide +kernel

end Erdos811
