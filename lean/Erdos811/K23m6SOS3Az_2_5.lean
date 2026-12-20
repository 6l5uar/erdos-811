import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_2
import Erdos811.K23m6SOS3Snap_2

namespace Erdos811

lemma m2_az_b5_ok : checkAzBatch m2_kp1 969 (((m2_Psp.zip m2_qrows).drop 10).take 2) m2_az_s5 m2_az_s6 = true := by decide +kernel

end Erdos811
