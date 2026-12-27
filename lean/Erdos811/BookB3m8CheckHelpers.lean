import Erdos811.Orbits7
import Erdos811.K5MinusP4CheckHelpers
import Erdos811.BookB3m8Core
import Erdos811.BookB3m8TBData
import Erdos811.BookB3m8QTreeData

namespace Erdos811.BookB3Ge8
open Erdos811

def checkOrbitB3m8_m8 : Pat5 → Bool :=
  checkOrbitB3m8Tree yRow_b3_m8 lamArr_b3_m8 M_tb_b3_m8 406319 t_mono_m8 t_bi_m8 t_rain_m8

lemma checkOrbitB3m8_m8_eq_tree (p : Pat5) :
    checkOrbitB3m8 yRow_b3_m8 lamArr_b3_m8 M_tb_b3_m8 406319
      codes_mono_m8 qint_mono_m8 codes_bi_m8 qint_bi_m8 codes_rain_m8 qint_rain_m8 p =
    checkOrbitB3m8_m8 p :=
  checkOrbitB3m8_eq_tree yRow_b3_m8 lamArr_b3_m8 M_tb_b3_m8 406319
    codes_mono_m8 qint_mono_m8 t_mono_m8 t_mono_m8_lookup_eq
    codes_bi_m8 qint_bi_m8 t_bi_m8 t_bi_m8_lookup_eq
    codes_rain_m8 qint_rain_m8 t_rain_m8 t_rain_m8_lookup_eq p

lemma checkOrbitB3m8_m8_eq :
    checkOrbitB3m8 yRow_b3_m8 lamArr_b3_m8 M_tb_b3_m8 406319
      codes_mono_m8 qint_mono_m8 codes_bi_m8 qint_bi_m8 codes_rain_m8 qint_rain_m8 =
    checkOrbitB3m8_m8 :=
  funext checkOrbitB3m8_m8_eq_tree

end Erdos811.BookB3Ge8
