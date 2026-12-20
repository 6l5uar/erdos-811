import Erdos811.K23m6SOS3Sparse
import Erdos811.K23m6SOS3Data_0
import Erdos811.K23m6SOS3Snap_0

namespace Erdos811

lemma m0_az_b11_ok : checkAzBatch m0_kp1 560 (((m0_Psp.zip m0_qrows).drop 22).take 2) m0_az_s11 m0_azFinal = true := by decide +kernel

end Erdos811
