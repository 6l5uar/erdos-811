import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_2
import Erdos811.K23m6SOS3Snap_2

namespace Erdos811

lemma m2_az_b4_ok : checkAzBatch m2_kp1 969 (((m2_Psp.zip m2_qrows).drop 8).take 2) m2_az_s4 m2_az_s5 = true := by decide +kernel

end Erdos811
