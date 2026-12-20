import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_2
import Erdos811.K23m6SOS3Snap_2

namespace Erdos811

lemma m2_az_b10_ok : checkAzBatch m2_kp1 969 (((m2_Psp.zip m2_qrows).drop 20).take 2) m2_az_s10 m2_az_s11 = true := by decide +kernel

end Erdos811
