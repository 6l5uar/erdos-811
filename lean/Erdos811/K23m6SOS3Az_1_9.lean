import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_1
import Erdos811.K23m6SOS3Snap_1

namespace Erdos811

lemma m1_az_b9_ok : checkAzBatch m1_kp1 364 (((m1_Psp.zip m1_qrows).drop 18).take 2) m1_az_s9 m1_az_s10 = true := by decide +kernel

end Erdos811
