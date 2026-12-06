import Erdos811.FastKernel
import Erdos811.Orbits6
import Erdos811.Orbits7
import Erdos811.Orbits8

namespace Erdos811

/-!
# Pure-Kernel Pure-LP Certificates: Rainbow House at $m = 6, 7, 8$

- $m = 6$: `cert_House_m6_purelp.json[min_n0]` (136 balance terms, 200/203 rows, exact $n_0 = 2196$, $t \ge 366$).
- $m = 7$: `cert_House_m7_purelp.json[sparse]` (51 balance terms, 144/203 rows, exact $n_0 = 9$, $t \ge 2$ —
  **SHARP** against the $\mathbb{F}_2^3$ XOR coloring on $K_8$!).
- $m = 8$: `cert_House_m8_purelp.json` (74 balance terms, 177/203 rows, exact $n_0 = 5$, ALL $t \ge 1$!).
-/

def yRow_House_m6 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨-837, 0, 80, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-837, 0, 80, 0, 0, 0, 0⟩
          | 1 => some ⟨-853, 7, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨-173, 92, 92, 0, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-837, 0, 80, 0, 0, 0, 0⟩
          | 1 => some ⟨-853, 7, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨-173, 92, 92, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-853, 7, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨453, 460, 0, -206, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-173, 92, 92, 0, 0, 0, 0⟩
          | 1 => some ⟨453, 460, 0, -206, 0, 0, 0⟩
          | 2 => some ⟨453, 0, 460, -206, 0, 0, 0⟩
          | 3 => some ⟨1074, 0, 0, 0, -206, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨927, -167, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨507, 0, -229, 0, 0, 0, 0⟩
          | 2 => some ⟨465, -19, 384, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨507, 0, -229, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 993, -329, 0, 0, 0, 0⟩
          | 2 => some ⟨-10, 0, 524, -193, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨465, -19, 384, 0, 0, 0, 0⟩
          | 1 => some ⟨-10, 0, 524, -193, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 792, -432, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 125, 125, -337, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-930, 0, 237, 0, 0, 0, 0⟩
          | 1 => some ⟨-496, 0, 123, 0, 0, 0, 0⟩
          | 2 => some ⟨-596, 0, 390, 262, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-496, 0, 123, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 882, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨-293, -263, 413, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-596, 0, 390, 262, 0, 0, 0⟩
          | 1 => some ⟨-293, -263, 413, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 684, 0, 0, 0, 0⟩
          | 3 => some ⟨43, -37, 147, 147, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-1063, -217, 0, 143, 0, 0, 0⟩
          | 1 => some ⟨-75, 0, 43, 120, 0, 0, 0⟩
          | 2 => some ⟨-610, -85, 191, 0, 0, 0, 0⟩
          | 3 => some ⟨-388, -11, 0, 248, 53, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-75, 0, 43, 120, 0, 0, 0⟩
          | 1 => some ⟨0, 326, -565, -616, 0, 0, 0⟩
          | 2 => some ⟨0, -303, 234, -326, 0, 0, 0⟩
          | 3 => some ⟨417, 0, 0, 340, -60, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-610, -85, 191, 0, 0, 0, 0⟩
          | 1 => some ⟨0, -303, 234, -326, 0, 0, 0⟩
          | 2 => some ⟨0, 55, 380, -652, 0, 0, 0⟩
          | 3 => some ⟨293, 98, 0, -135, -292, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨-388, -11, 0, 248, 53, 0, 0⟩
          | 1 => some ⟨417, 0, 0, 340, -60, 0, 0⟩
          | 2 => some ⟨293, 98, 0, -135, -292, 0, 0⟩
          | 3 => some ⟨246, 0, -433, 256, -485, 0, 0⟩
          | 4 => some ⟨555, 201, -128, 0, 0, -25, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | 1 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨927, -167, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨507, 0, -229, 0, 0, 0, 0⟩
          | 2 => some ⟨465, -19, 384, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-930, 0, 237, 0, 0, 0, 0⟩
          | 1 => some ⟨-496, 0, 123, 0, 0, 0, 0⟩
          | 2 => some ⟨-596, 0, 390, 262, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-1063, -217, 0, 143, 0, 0, 0⟩
          | 1 => some ⟨-75, 0, 43, 120, 0, 0, 0⟩
          | 2 => some ⟨-610, -85, 191, 0, 0, 0, 0⟩
          | 3 => some ⟨-388, -11, 0, 248, 53, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨507, 0, -229, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 993, -329, 0, 0, 0, 0⟩
          | 2 => some ⟨-10, 0, 524, -193, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-496, 0, 123, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 882, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨-293, -263, 413, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-75, 0, 43, 120, 0, 0, 0⟩
          | 1 => some ⟨0, 326, -565, -616, 0, 0, 0⟩
          | 2 => some ⟨0, -303, 234, -326, 0, 0, 0⟩
          | 3 => some ⟨417, 0, 0, 340, -60, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨465, -19, 384, 0, 0, 0, 0⟩
          | 1 => some ⟨-10, 0, 524, -193, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 792, -432, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 125, 125, -337, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-596, 0, 390, 262, 0, 0, 0⟩
          | 1 => some ⟨-293, -263, 413, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 684, 0, 0, 0, 0⟩
          | 3 => some ⟨43, -37, 147, 147, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-610, -85, 191, 0, 0, 0, 0⟩
          | 1 => some ⟨0, -303, 234, -326, 0, 0, 0⟩
          | 2 => some ⟨0, 55, 380, -652, 0, 0, 0⟩
          | 3 => some ⟨293, 98, 0, -135, -292, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨-388, -11, 248, 0, 53, 0, 0⟩
          | 1 => some ⟨417, 0, 340, 0, -60, 0, 0⟩
          | 2 => some ⟨246, 0, 256, -433, -485, 0, 0⟩
          | 3 => some ⟨293, 98, -135, 0, -292, 0, 0⟩
          | 4 => some ⟨555, 201, 0, -128, 0, -25, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨882, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨993, 0, -329, 0, 0, 0, 0⟩
          | 2 => some ⟨326, 0, -565, -616, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, -496, 123, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 507, -229, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -75, 43, 120, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨-263, -293, 413, 0, 0, 0, 0⟩
          | 1 => some ⟨0, -10, 524, -193, 0, 0, 0⟩
          | 2 => some ⟨-303, 0, 234, -326, 0, 0, 0⟩
          | 3 => some ⟨0, 417, 340, 0, -60, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -496, 123, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 507, -229, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -75, 43, 120, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, -930, 237, 0, 0, 0, 0⟩
          | 1 => some ⟨-167, 927, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨-217, -1063, 0, 143, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, -596, 390, 262, 0, 0, 0⟩
          | 1 => some ⟨-19, 465, 384, 0, 0, 0, 0⟩
          | 2 => some ⟨-85, -610, 191, 0, 0, 0, 0⟩
          | 3 => some ⟨-11, -388, 248, 0, 53, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨-263, -293, 413, 0, 0, 0, 0⟩
          | 1 => some ⟨0, -10, 524, -193, 0, 0, 0⟩
          | 2 => some ⟨-303, 0, 234, -326, 0, 0, 0⟩
          | 3 => some ⟨0, 417, 340, 0, -60, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, -596, 390, 262, 0, 0, 0⟩
          | 1 => some ⟨-19, 465, 384, 0, 0, 0, 0⟩
          | 2 => some ⟨-85, -610, 191, 0, 0, 0, 0⟩
          | 3 => some ⟨-11, -388, 248, 0, 53, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 684, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 792, -432, 0, 0, 0⟩
          | 2 => some ⟨55, 0, 380, -652, 0, 0, 0⟩
          | 3 => some ⟨0, 246, 256, -433, -485, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨-37, 43, 147, 147, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 125, 125, -337, 0, 0⟩
          | 2 => some ⟨98, 293, 0, -135, -292, 0, 0⟩
          | 3 => some ⟨98, 293, -135, 0, -292, 0, 0⟩
          | 4 => some ⟨201, 555, 0, 0, -128, -25, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨1208, -204, -204, 0, 0, 0, 0⟩
          | 1 => some ⟨1026, -110, 0, -108, 0, 0, 0⟩
          | 2 => some ⟨1026, 0, -110, -108, 0, 0, 0⟩
          | 3 => some ⟨951, 313, 313, -329, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 107, -446, 583, 0, 0, 0⟩
          | 1 => some ⟨0, 279, -320, 111, 0, 0, 0⟩
          | 2 => some ⟨-352, 378, -352, 0, 0, 0, 0⟩
          | 3 => some ⟨-6, 307, -55, 0, 257, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨279, -320, 0, 111, 0, 0, 0⟩
          | 2 => some ⟨-110, 0, 1026, -108, 0, 0, 0⟩
          | 3 => some ⟨-147, 142, 207, 0, -1, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, -131, -84, 203, 214, 0, 0⟩
          | 1 => some ⟨207, -147, 142, 0, -1, 0, 0⟩
          | 2 => some ⟨2, -16, 2, 255, 0, 0, 0⟩
          | 3 => some ⟨-109, 6, 277, 0, -147, 0, 0⟩
          | 4 => some ⟨0, 105, 217, 121, -359, -906, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨279, 0, -320, 111, 0, 0, 0⟩
          | 1 => some ⟨-110, 1026, 0, -108, 0, 0, 0⟩
          | 3 => some ⟨-147, 207, 142, 0, -1, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨107, 0, -446, 583, 0, 0, 0⟩
          | 1 => some ⟨-204, 1208, -204, 0, 0, 0, 0⟩
          | 2 => some ⟨-320, 279, 0, 111, 0, 0, 0⟩
          | 3 => some ⟨-131, 0, -84, 203, 214, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨378, -352, -352, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 1026, -110, -108, 0, 0, 0⟩
          | 2 => some ⟨0, -110, 1026, -108, 0, 0, 0⟩
          | 3 => some ⟨-16, 2, 2, 255, 0, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨307, -6, -55, 0, 257, 0, 0⟩
          | 1 => some ⟨313, 951, 313, -329, 0, 0, 0⟩
          | 2 => some ⟨142, -147, 207, 0, -1, 0, 0⟩
          | 3 => some ⟨6, -109, 277, 0, -147, 0, 0⟩
          | 4 => some ⟨105, 0, 217, -359, 121, -906, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -446, 107, 583, 0, 0, 0⟩
          | 1 => some ⟨-352, -352, 378, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -320, 279, 111, 0, 0, 0⟩
          | 3 => some ⟨-6, -55, 307, 0, 257, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 1750, 0, 0, 0⟩
          | 1 => some ⟨-446, 0, 107, 583, 0, 0, 0⟩
          | 2 => some ⟨-446, 107, 0, 583, 0, 0, 0⟩
          | 3 => some ⟨-765, -763, -763, 0, 272, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨107, -446, 0, 583, 0, 0, 0⟩
          | 1 => some ⟨-320, 0, 279, 111, 0, 0, 0⟩
          | 2 => some ⟨-204, -204, 1208, 0, 0, 0, 0⟩
          | 3 => some ⟨-131, -84, 0, 203, 214, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨-763, -765, -763, 0, 272, 0, 0⟩
          | 1 => some ⟨-55, -6, 307, 0, 257, 0, 0⟩
          | 2 => some ⟨-84, -131, 0, 203, 214, 0, 0⟩
          | 3 => some ⟨-50, -50, 0, 140, 245, 0, 0⟩
          | 4 => some ⟨8, 8, -107, 29, 29, 0, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, -84, -131, 203, 214, 0, 0⟩
          | 1 => some ⟨2, 2, -16, 255, 0, 0, 0⟩
          | 2 => some ⟨207, 142, -147, 0, -1, 0, 0⟩
          | 3 => some ⟨-109, 277, 6, 0, -147, 0, 0⟩
          | 4 => some ⟨0, 217, 105, 121, -359, -906, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨-763, -763, -765, 0, 272, 0, 0⟩
          | 1 => some ⟨-84, 0, -131, 203, 214, 0, 0⟩
          | 2 => some ⟨-55, 307, -6, 0, 257, 0, 0⟩
          | 3 => some ⟨-50, 0, -50, 140, 245, 0, 0⟩
          | 4 => some ⟨8, -107, 8, 29, 29, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨307, -55, -6, 0, 257, 0, 0⟩
          | 1 => some ⟨142, 207, -147, 0, -1, 0, 0⟩
          | 2 => some ⟨313, 313, 951, -329, 0, 0, 0⟩
          | 3 => some ⟨6, 277, -109, 0, -147, 0, 0⟩
          | 4 => some ⟨105, 217, 0, -359, 121, -906, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, -50, -50, 140, 245, 0, 0⟩
          | 1 => some ⟨277, -109, 6, 0, -147, 0, 0⟩
          | 2 => some ⟨277, 6, -109, 0, -147, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -315, 0, 0⟩
          | 4 => some ⟨164, 0, 0, -356, -633, 204, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨-107, 8, 8, 29, 29, 0, 0⟩
          | 1 => some ⟨217, 0, 105, 121, -359, -906, 0⟩
          | 2 => some ⟨217, 105, 0, -359, 121, -906, 0⟩
          | 3 => some ⟨0, 164, 0, -356, -633, 204, 0⟩
          | 4 => some ⟨0, 0, 164, -633, -356, 204, 0⟩
          | 5 => some ⟨0, 0, 0, 1269, 1269, 1269, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def yRow_House_m7 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 2 => some ⟨4, 0, 0, -1, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨4, 0, 0, -1, 0, 0, 0⟩
          | 2 => some ⟨4, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨39, 0, 0, 0, 0, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, -1, 0, 0, -17, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -8, 0, 0, 0⟩
          | 3 => some ⟨6, 0, -5, -5, -7, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨1, 0, -7, 0, -6, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨2, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨3, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨7, 0, 0, 0, -7, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 1 => some ⟨3, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨6, 6, 0, 0, -3, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨1, 0, -7, 0, -6, 0, 0⟩
          | 1 => some ⟨7, 0, 0, 0, -7, 0, 0⟩
          | 2 => some ⟨6, 6, 0, 0, -3, 0, 0⟩
          | 3 => some ⟨5, 0, 0, 0, -8, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | 1 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨1, 0, -7, 0, -6, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨2, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨3, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨7, 0, 0, 0, -7, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, -1, 0, 0, -17, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -8, 0, 0, 0⟩
          | 3 => some ⟨6, 0, -5, -5, -7, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 1 => some ⟨3, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨6, 6, 0, 0, -3, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, -7, -6, 0, 0⟩
          | 1 => some ⟨7, 0, 0, 0, -7, 0, 0⟩
          | 2 => some ⟨5, 0, 0, 0, -8, 0, 0⟩
          | 3 => some ⟨6, 6, 0, 0, -3, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 2, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 3, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 7, 0, 0, -7, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 5, 0, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 0, -7, -6, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 3, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 7, 0, 0, -7, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 0, -7, -6, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -8, 0, 0, 0⟩
          | 3 => some ⟨0, 5, 0, 0, -8, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 6, -5, -5, -7, 0, 0⟩
          | 1 => some ⟨-1, 0, 0, 0, -17, 0, 0⟩
          | 2 => some ⟨6, 6, 0, 0, -3, 0, 0⟩
          | 3 => some ⟨6, 6, 0, 0, -3, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 3 => some ⟨4, 9, 9, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 3, 9, 0, -6, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 3 => some ⟨-3, 0, 0, 0, -8, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | 1 => some ⟨0, -3, 0, 0, -8, 0, 0⟩
          | 2 => some ⟨0, 0, 0, 0, -8, 0, 0⟩
          | 3 => some ⟨0, 0, 4, 0, -7, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 48, 0, -50, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 3 => some ⟨-3, 0, 0, 0, -8, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 3 => some ⟨0, 0, 0, 0, -8, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨3, 0, 9, 0, -6, 0, 0⟩
          | 1 => some ⟨9, 4, 9, 0, 0, 0, 0⟩
          | 2 => some ⟨0, -3, 0, 0, -8, 0, 0⟩
          | 3 => some ⟨0, 0, 4, 0, -7, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 48, -50, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 9, 3, 0, -6, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 2, 2, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨2, 0, 2, 0, 0, 0, 0⟩
          | 1 => some ⟨9, 0, 3, 0, -6, 0, 0⟩
          | 2 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -8, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 0, -19, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | 1 => some ⟨0, 0, 0, 0, -8, 0, 0⟩
          | 2 => some ⟨0, 0, -3, 0, -8, 0, 0⟩
          | 3 => some ⟨0, 4, 0, 0, -7, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 48, 0, -50, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨2, 2, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | 2 => some ⟨9, 3, 0, 0, -6, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -8, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 0, -19, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨3, 9, 0, 0, -6, 0, 0⟩
          | 1 => some ⟨0, 0, -3, 0, -8, 0, 0⟩
          | 2 => some ⟨9, 9, 4, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 4, 0, 0, -7, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 48, -50, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -8, 0, 0⟩
          | 1 => some ⟨4, 0, 0, 0, -7, 0, 0⟩
          | 2 => some ⟨4, 0, 0, 0, -7, 0, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, 0, -19, 0⟩
          | 1 => some ⟨0, 0, 0, 48, 0, -50, 0⟩
          | 2 => some ⟨0, 0, 0, 0, 48, -50, 0⟩
          | 5 => some ⟨0, 0, 0, 2, 2, 2, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def yRow_House_m8 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨2, 0, 0, 0, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨2, 0, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨1, 0, 0, -3, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨2, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨1, 0, 0, -3, 0, 0, 0⟩
          | 2 => some ⟨1, 0, 0, -3, 0, 0, 0⟩
          | 3 => some ⟨13, 0, 0, 0, -2, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 0, 0, -2, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 3 => some ⟨3, 0, 0, 0, -5, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨3, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨1, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨3, 0, 0, 0, -2, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨2, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨4, 0, -3, 0, -6, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, -2, 0, 0, 0⟩
          | 1 => some ⟨2, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨4, 3, 0, 0, -3, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨3, 0, 0, 0, -2, 0, 0⟩
          | 1 => some ⟨4, 0, -3, 0, -6, 0, 0⟩
          | 2 => some ⟨4, 3, 0, 0, -3, 0, 0⟩
          | 3 => some ⟨2, 0, 0, 0, -5, 0, 0⟩
          | 4 => some ⟨2, 0, 0, 0, 0, -4, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | 1 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨3, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨1, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨3, 0, 0, 0, -2, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨2, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨4, 0, -3, 0, -6, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 0, 0, -2, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 3 => some ⟨3, 0, 0, 0, -5, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, -2, 0, 0, 0⟩
          | 1 => some ⟨2, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨4, 3, 0, 0, -3, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨3, 0, 0, 0, -2, 0, 0⟩
          | 1 => some ⟨4, 0, 0, -3, -6, 0, 0⟩
          | 2 => some ⟨2, 0, 0, 0, -5, 0, 0⟩
          | 3 => some ⟨4, 3, 0, 0, -3, 0, 0⟩
          | 4 => some ⟨2, 0, 0, 0, 0, -4, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 2 => some ⟨0, 2, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 4, 0, -3, -6, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 3, 0, -1, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 3, 0, 0, -2, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 2 => some ⟨0, 2, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 4, 0, -3, -6, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 3, 0, 0, -2, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 3 => some ⟨0, 2, 0, 0, -5, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 3, 0, 0, -5, 0, 0⟩
          | 1 => some ⟨1, 0, 0, 0, -2, 0, 0⟩
          | 2 => some ⟨3, 4, 0, 0, -3, 0, 0⟩
          | 3 => some ⟨3, 4, 0, 0, -3, 0, 0⟩
          | 4 => some ⟨0, 2, 0, 0, 0, -4, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 2, 2, -2, -2, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 1 => some ⟨0, 1, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 2, 3, -1, -3, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, -1, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 2, 1, 0, -4, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨2, 0, 1, 0, -2, 0, 0⟩
          | 1 => some ⟨1, 0, 2, 0, -4, 0, 0⟩
          | 2 => some ⟨0, 0, 0, 0, -5, 0, 0⟩
          | 3 => some ⟨0, 1, 2, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 0, 1, 6, -2, -13, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 2, 0, -4, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 2, 1, 0, -2, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -5, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨2, 0, 3, -1, -3, 0, 0⟩
          | 1 => some ⟨2, 0, 2, -2, -2, 0, 0⟩
          | 2 => some ⟨2, 0, 1, 0, -4, 0, 0⟩
          | 3 => some ⟨1, 0, 2, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 0, 1, -2, 6, -13, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 1, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 3, 2, -1, -3, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 3 => some ⟨0, 2, 2, 0, -1, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 1, -1, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 2, 0, -2, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨2, 0, 2, 0, -1, 0, 0⟩
          | 1 => some ⟨3, 0, 2, -1, -3, 0, 0⟩
          | 2 => some ⟨1, 0, 2, 0, -2, 0, 0⟩
          | 3 => some ⟨0, 0, 2, 0, -3, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 0, -6, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨2, 1, 0, 0, -2, 0, 0⟩
          | 1 => some ⟨0, 0, 0, 0, -5, 0, 0⟩
          | 2 => some ⟨1, 2, 0, 0, -4, 0, 0⟩
          | 3 => some ⟨0, 2, 1, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 1, 0, 6, -2, -13, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨2, 2, 0, 0, -1, 0, 0⟩
          | 1 => some ⟨1, 2, 0, 0, -2, 0, 0⟩
          | 2 => some ⟨3, 2, 0, -1, -3, 0, 0⟩
          | 3 => some ⟨0, 2, 0, 0, -3, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 0, -6, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨2, 3, 0, -1, -3, 0, 0⟩
          | 1 => some ⟨2, 1, 0, 0, -4, 0, 0⟩
          | 2 => some ⟨2, 2, 0, -2, -2, 0, 0⟩
          | 3 => some ⟨1, 2, 0, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 1, 0, -2, 6, -13, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨2, 0, 0, 0, -3, 0, 0⟩
          | 1 => some ⟨2, 0, 1, 0, -5, 0, 0⟩
          | 2 => some ⟨2, 1, 0, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 0, -3, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, 0, -6, 0⟩
          | 1 => some ⟨1, 0, 0, 6, -2, -13, 0⟩
          | 2 => some ⟨1, 0, 0, -2, 6, -13, 0⟩
          | 3 => some ⟨0, 0, 0, 0, 0, -3, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 0, -3, 0⟩
          | 5 => some ⟨0, 0, 0, 3, 3, 3, -5⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private lemma cert_House_m6_yS3 : checkYRowS3 yRow_House_m6 = true := by decide +kernel
private lemma cert_House_m7_yS3 : checkYRowS3 yRow_House_m7 = true := by decide +kernel
private lemma cert_House_m8_yS3 : checkYRowS3 yRow_House_m8 = true := by decide +kernel

private def cert_House_m6_ok (p : Pat5) : Bool :=
  if patHasHouseFast p then true
  else
    let ab := balAB20Fast 6 yRow_House_m6 p
    decide (0 < ab.1 ∧ ((2196 : ℤ) - 4) * ab.1 > ab.2)

private lemma cert_House_m6_q0 : orbitsTree6_q0.all cert_House_m6_ok = true := by decide +kernel
private lemma cert_House_m6_q1 : orbitsTree6_q1.all cert_House_m6_ok = true := by decide +kernel
private lemma cert_House_m6_q2 : orbitsTree6_q2.all cert_House_m6_ok = true := by decide +kernel
private lemma cert_House_m6_q3 : orbitsTree6_q3.all cert_House_m6_ok = true := by decide +kernel
private lemma cert_House_m6_sp :
    cert_House_m6_ok orbitsTree6_r = true ∧
    cert_House_m6_ok orbitsTree6_rL = true ∧
    cert_House_m6_ok orbitsTree6_rR = true := by decide +kernel

private lemma cert_House_m6_check : orbitsTree6.all cert_House_m6_ok = true :=
  orbitsTree6_all_of_quarters cert_House_m6_q0 cert_House_m6_q1 cert_House_m6_q2 cert_House_m6_q3 cert_House_m6_sp.1 cert_House_m6_sp.2.1 cert_House_m6_sp.2.2

private def cert_House_m7_ok (p : Pat5) : Bool :=
  if patHasHouseFast p then true
  else
    let ab := balAB20Fast 7 yRow_House_m7 p
    decide (0 < ab.1 ∧ ((9 : ℤ) - 4) * ab.1 > ab.2)

private lemma cert_House_m7_q0 : orbitsTree7_q0.all cert_House_m7_ok = true := by decide +kernel
private lemma cert_House_m7_q1 : orbitsTree7_q1.all cert_House_m7_ok = true := by decide +kernel
private lemma cert_House_m7_q2 : orbitsTree7_q2.all cert_House_m7_ok = true := by decide +kernel
private lemma cert_House_m7_q3 : orbitsTree7_q3.all cert_House_m7_ok = true := by decide +kernel
private lemma cert_House_m7_sp :
    cert_House_m7_ok orbitsTree7_r = true ∧
    cert_House_m7_ok orbitsTree7_rL = true ∧
    cert_House_m7_ok orbitsTree7_rR = true := by decide +kernel

private lemma cert_House_m7_check : orbitsTree7.all cert_House_m7_ok = true :=
  orbitsTree7_all_of_quarters cert_House_m7_q0 cert_House_m7_q1 cert_House_m7_q2 cert_House_m7_q3 cert_House_m7_sp.1 cert_House_m7_sp.2.1 cert_House_m7_sp.2.2

private def cert_House_m8_ok (p : Pat5) : Bool :=
  if patHasHouseFast p then true
  else
    let ab := balAB20Fast 8 yRow_House_m8 p
    decide (0 < ab.1 ∧ ((5 : ℤ) - 4) * ab.1 > ab.2)

private lemma cert_House_m8_q0 : orbitsTree8_q0.all cert_House_m8_ok = true := by decide +kernel
private lemma cert_House_m8_q1 : orbitsTree8_q1.all cert_House_m8_ok = true := by decide +kernel
private lemma cert_House_m8_q2 : orbitsTree8_q2.all cert_House_m8_ok = true := by decide +kernel
private lemma cert_House_m8_q3 : orbitsTree8_q3.all cert_House_m8_ok = true := by decide +kernel
private lemma cert_House_m8_sp :
    cert_House_m8_ok orbitsTree8_r = true ∧
    cert_House_m8_ok orbitsTree8_rL = true ∧
    cert_House_m8_ok orbitsTree8_rR = true := by decide +kernel

private lemma cert_House_m8_check : orbitsTree8.all cert_House_m8_ok = true :=
  orbitsTree8_all_of_quarters cert_House_m8_q0 cert_House_m8_q1 cert_House_m8_q2 cert_House_m8_q3 cert_House_m8_sp.1 cert_House_m8_sp.2.1 cert_House_m8_sp.2.2

theorem hasRainbow_House_m6 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 366 ≤ t) : HasRainbow c graphHouse :=
  hasRainbow_of_pureLP_fast c hn orbitsTree6
    orbitsWs6_0 orbitsWs6_1 orbitsWs6_2 orbitsWs6_3 orbitsWs6_4
    patHasHouseFast yRow_House_m6 2196 (by omega) (by omega)
    (fun _ => patHasHouseFast_sound) orbits6_complete cert_House_m6_yS3 cert_House_m6_check

/-- **Sharp Theorem for House at $m = 7$**: holds for ALL $t \ge 2$ ($n \ge 15$); $t = 1$ ($K_8$) fails via $\mathbb{F}_2^3$! -/
theorem hasRainbow_House_m7 {n t : ℕ} (c : BalancedColoring n 7 t)
    (hn : n = 7 * t + 1) (ht : 2 ≤ t) : HasRainbow c graphHouse :=
  hasRainbow_of_pureLP_fast c hn orbitsTree7
    orbitsWs7_0 orbitsWs7_1 orbitsWs7_2 orbitsWs7_3 orbitsWs7_4
    patHasHouseFast yRow_House_m7 9 (by omega) (by omega)
    (fun _ => patHasHouseFast_sound) orbits7_complete cert_House_m7_yS3 cert_House_m7_check

/-- **Zero-Exception Theorem for House at $m = 8$**: holds for ALL $t \ge 1$! -/
theorem hasRainbow_House_m8 {n t : ℕ} (c : BalancedColoring n 8 t)
    (hn : n = 8 * t + 1) (ht : 1 ≤ t) : HasRainbow c graphHouse :=
  hasRainbow_of_pureLP_fast c hn orbitsTree8
    orbitsWs8_0 orbitsWs8_1 orbitsWs8_2 orbitsWs8_3 orbitsWs8_4
    patHasHouseFast yRow_House_m8 5 (le_refl 5) (by omega)
    (fun _ => patHasHouseFast_sound) orbits8_complete cert_House_m8_yS3 cert_House_m8_check

end Erdos811
