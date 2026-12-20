import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_2
import Erdos811.K23m6SOS3Snap_2

namespace Erdos811

lemma m2_az_b0_ok : checkAzBatch m2_kp1 969 (((m2_Psp.zip m2_qrows).drop 0).take 2) [] m2_az_s1 = true := by decide +kernel

end Erdos811
