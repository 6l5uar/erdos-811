import Erdos811.BookB3m8Core
import Erdos811.BookB3m8TBData
import Erdos811.BookB3m8QShardMAll
import Erdos811.BookB3m8QShardBAll
import Erdos811.BookB3m8QShardRAll
import Erdos811.BookB3m8Check0
import Erdos811.BookB3m8Check1
import Erdos811.BookB3m8Check2
import Erdos811.BookB3m8Check3

/-! # Book `B_3 = K_2 + \overline{K_3}` at `m = 8` (`t ≥ 406,319`) -/

namespace Erdos811.BookB3Ge8
open Erdos811

theorem hasRainbow_B3_m8 {n t : ℕ} (c : BalancedColoring n 8 t)
    (hn : n = 8 * t + 1) (ht : 406319 ≤ t) :
    HasRainbow c (EndToEnd.graphBook 3) := by
  have hTree := orbitsTree7_all_of_quarters b3m8_check_q0 b3m8_check_q1 b3m8_check_q2 b3m8_check_q3
    b3m8_check_r b3m8_check_rL b3m8_check_rR
  exact hasRainbow_B3_m8_of_cert c hn ht (by decide)
    yRow_b3_m8 cert_b3_m8_yS3
    lamArr_b3_m8 alphas_b3_m8 betas_b3_m8 wts_b3_m8 u0s_b3_m8 ues_b3_m8 dTbs_b3_m8 all_tb_ok
    M_tb_b3_m8 (by decide) M_tb_ge_all
    codes_mono_m8 codes_mono_m8_sorted sizes_mono_m8 qnum_mono_m8 qint_mono_m8 sz_mono_m8_eq qscale_mono_m8
    ws_mono_m8 ws_mono_m8_nonneg vs_mono_m8 ranges_mono_m8 hranges_mono_m8 cnts_mono_m8 qsums_mono_m8 htot_mono_m8 hlen_mono_m8 hshards_mono_m8
    codes_bi_m8 codes_bi_m8_sorted sizes_bi_m8 qnum_bi_m8 qint_bi_m8 sz_bi_m8_eq qscale_bi_m8
    ws_bi_m8 ws_bi_m8_nonneg vs_bi_m8 ranges_bi_m8 hranges_bi_m8 cnts_bi_m8 qsums_bi_m8 htot_bi_m8 hlen_bi_m8 hshards_bi_m8
    codes_rain_m8 codes_rain_m8_sorted sizes_rain_m8 qnum_rain_m8 qint_rain_m8 sz_rain_m8_eq qscale_rain_m8
    ws_rain_m8 ws_rain_m8_nonneg vs_rain_m8 ranges_rain_m8 hranges_rain_m8 cnts_rain_m8 qsums_rain_m8 htot_rain_m8 hlen_rain_m8 hshards_rain_m8
    hTree

end Erdos811.BookB3Ge8
