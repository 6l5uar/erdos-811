import Erdos811.FastKernel
import Erdos811.Orbits6
import Erdos811.Orbits7

namespace Erdos811

/-!
# Pure-Kernel Pure-LP Certificates: Rainbow $C_5$ at $m = 6$ and $m = 7$

- $m = 6$: `cert_C5_m6_purelp.json[min_n0]` (56 balance terms, 157/203 rows, exact $n_0 = 183$, $t \ge 31$).
- $m = 7$: `cert_C5_m7_purelp.json[min_n0]` (69 balance terms, 183/203 rows, exact $n_0 = 9$, $t \ge 2$ —
  **SHARP** against the $\mathbb{F}_2^3$ XOR coloring on $K_8$!).
-/

def yRow_C5_m6 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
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
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, -4, 0, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -4, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -4, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -13, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -13, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -13, 0, 0, 0⟩
          | 3 => some ⟨41, 0, 0, 0, -22, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -11, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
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
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 3 => some ⟨17, 0, 0, 0, -16, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨6, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 2 => some ⟨3, 0, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -21, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 2 => some ⟨4, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨16, 0, 0, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨3, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨4, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨10, 0, 0, 2, -17, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -21, 0, 0⟩
          | 1 => some ⟨16, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨10, 0, 0, 2, -17, 0, 0⟩
          | 3 => some ⟨0, 3, -8, 0, 0, 0, 0⟩
          | 4 => some ⟨20, 0, 0, -15, -15, 0, 0⟩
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
          | 0 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨6, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 2 => some ⟨3, 0, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -21, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 2 => some ⟨4, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨16, 0, 0, 0, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -11, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 3 => some ⟨17, 0, 0, 0, -16, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨3, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨4, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨10, 0, 0, 2, -17, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -21, 0, 0⟩
          | 1 => some ⟨16, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 3, 0, -8, 0, 0, 0⟩
          | 3 => some ⟨10, 0, 2, 0, -17, 0, 0⟩
          | 4 => some ⟨20, 0, -15, 0, -15, 0, 0⟩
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
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 4, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨0, 16, 0, 0, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 6, 0, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 2 => some ⟨0, 3, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -21, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 4, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨0, 16, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 2 => some ⟨0, 3, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -21, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -11, 0, 0, 0⟩
          | 3 => some ⟨3, 0, 0, -8, 0, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 17, 0, 0, -16, 0, 0⟩
          | 1 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
          | 2 => some ⟨0, 10, 0, 2, -17, 0, 0⟩
          | 3 => some ⟨0, 10, 2, 0, -17, 0, 0⟩
          | 4 => some ⟨0, 20, -15, -15, 0, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨6, 0, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 6, -6, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 1, -4, -9, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 6, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 15, 0, -10, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, -18, 0, 0, -20, 0, 0⟩
          | 1 => some ⟨15, 0, 0, 0, -10, 0, 0⟩
          | 2 => some ⟨0, -2, 0, 0, -10, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 14, -9, -65, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 6, -6, 0, 0, 0⟩
          | 3 => some ⟨0, 15, 0, 0, -10, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨6, 0, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨-18, 0, 0, 0, -20, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 3 => some ⟨-2, 0, 0, 0, -10, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 1, -4, -9, 0, 0⟩
          | 1 => some ⟨0, 6, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 15, 0, -10, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
          | 4 => some ⟨0, 0, 0, -9, 14, -65, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 2 => some ⟨0, 6, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 0, -4, -9, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 3 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨6, 0, 0, -6, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 1, 0, 0, 0, 0⟩
          | 3 => some ⟨-18, 0, 0, 0, -20, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | 1 => some ⟨1, 0, 0, -4, -9, 0, 0⟩
          | 2 => some ⟨0, -18, 0, 0, -20, 0, 0⟩
          | 3 => some ⟨0, 0, 4, 0, -3, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 0, -38, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -18, 0, -20, 0, 0⟩
          | 1 => some ⟨0, 0, -2, 0, -10, 0, 0⟩
          | 2 => some ⟨15, 0, 0, 0, -10, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 14, -9, -65, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -4, 0, 0⟩
          | 1 => some ⟨0, 0, -18, 0, -20, 0, 0⟩
          | 2 => some ⟨1, 0, 0, -4, -9, 0, 0⟩
          | 3 => some ⟨0, 4, 0, 0, -3, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 0, 0, -38, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 1, 0, -4, -9, 0, 0⟩
          | 1 => some ⟨0, 15, 0, 0, -10, 0, 0⟩
          | 2 => some ⟨0, 0, 6, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
          | 4 => some ⟨0, 0, 0, -9, 14, -65, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4, 0, 0, 0, -3, 0, 0⟩
          | 1 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
          | 2 => some ⟨0, 0, 0, 0, -11, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, 9, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 21, 8, 0, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, 0, -38, 0⟩
          | 1 => some ⟨0, 0, 0, 14, -9, -65, 0⟩
          | 2 => some ⟨0, 0, 0, -9, 14, -65, 0⟩
          | 3 => some ⟨0, 0, 0, 21, 8, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 8, 21, 0, 0⟩
          | 5 => some ⟨0, 0, 0, 144, 144, 144, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def yRow_C5_m7 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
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
          | 2 => some ⟨0, 0, 0, -7, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨2, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -7, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -7, 0, 0, 0⟩
          | 3 => some ⟨15, 0, 0, 0, -5, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 3 => some ⟨0, 1, -1, -1, -5, 0, 0⟩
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
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 3 => some ⟨6, 0, 0, 0, -11, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 2 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨2, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨5, 0, 0, 0, -6, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨4, -1, 0, 0, -7, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | 1 => some ⟨5, 0, 0, 0, -6, 0, 0⟩
          | 2 => some ⟨4, -1, 0, 0, -7, 0, 0⟩
          | 3 => some ⟨0, 2, -3, 0, -4, 0, 0⟩
          | 4 => some ⟨4, 0, 0, 0, 0, -5, 0⟩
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
          | 1 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 2 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨2, 0, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨5, 0, 0, 0, -6, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 3 => some ⟨0, 1, -1, -1, -5, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 3 => some ⟨6, 0, 0, 0, -11, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨4, -1, 0, 0, -7, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | 1 => some ⟨5, 0, 0, 0, -6, 0, 0⟩
          | 2 => some ⟨0, 2, 0, -3, -4, 0, 0⟩
          | 3 => some ⟨4, -1, 0, 0, -7, 0, 0⟩
          | 4 => some ⟨4, 0, 0, 0, 0, -5, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 1 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 2, 0, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨0, 5, 0, 0, -6, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, -2, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, -1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 5, 0, -1, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -2, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -6, 0, 0, 0⟩
          | 3 => some ⟨0, 5, 0, 0, -6, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -1, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -4, 0, 0, 0⟩
          | 3 => some ⟨2, 0, 0, -3, -4, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 6, 0, 0, -11, 0, 0⟩
          | 1 => some ⟨1, 0, -1, -1, -5, 0, 0⟩
          | 2 => some ⟨-1, 4, 0, 0, -7, 0, 0⟩
          | 3 => some ⟨-1, 4, 0, 0, -7, 0, 0⟩
          | 4 => some ⟨0, 4, 0, 0, 0, -5, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 1, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 1, 0, -1, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 1, -3, -5, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 2 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 4, 0, -4, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4, 0, 0, 0, -4, 0, 0⟩
          | 1 => some ⟨4, 0, 0, 0, -4, 0, 0⟩
          | 2 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | 3 => some ⟨0, 0, 6, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 4, -2, -15, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 1 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 4, 0, 0, -4, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨0, 4, 0, 0, -4, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨1, 0, 0, 0, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 1, 0, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 0, 1, -3, -5, 0, 0⟩
          | 1 => some ⟨1, 0, 1, 0, -1, 0, 0⟩
          | 2 => some ⟨0, 0, 4, 0, -4, 0, 0⟩
          | 3 => some ⟨0, 0, 6, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 0, 0, -2, 4, -15, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 1, 0, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 3 => some ⟨0, 1, 0, -3, -5, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 1 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 3 => some ⟨3, 0, 0, 0, -3, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, -3, 0, 0, 0⟩
          | 1 => some ⟨0, 0, 0, -5, 0, 0, 0⟩
          | 2 => some ⟨0, 0, 1, 0, 0, 0, 0⟩
          | 3 => some ⟨0, 0, 4, 0, -4, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨0, 3, 0, 0, -3, 0, 0⟩
          | 1 => some ⟨1, 0, 0, -3, -5, 0, 0⟩
          | 2 => some ⟨0, 0, 4, 0, -4, 0, 0⟩
          | 3 => some ⟨0, 0, 4, 0, -2, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 6, 6, -9, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4, 0, 0, 0, -4, 0, 0⟩
          | 1 => some ⟨0, 0, 0, 0, -7, 0, 0⟩
          | 2 => some ⟨4, 0, 0, 0, -4, 0, 0⟩
          | 3 => some ⟨0, 6, 0, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 4, -2, -15, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨0, 0, 3, 0, -3, 0, 0⟩
          | 1 => some ⟨0, 4, 0, 0, -4, 0, 0⟩
          | 2 => some ⟨1, 0, 0, -3, -5, 0, 0⟩
          | 3 => some ⟨0, 4, 0, 0, -2, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 6, 6, -9, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨0, 1, 0, -3, -5, 0, 0⟩
          | 1 => some ⟨0, 4, 0, 0, -4, 0, 0⟩
          | 2 => some ⟨1, 1, 0, 0, -1, 0, 0⟩
          | 3 => some ⟨0, 6, 0, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 0, 0, -2, 4, -15, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4, 0, 0, 0, -2, 0, 0⟩
          | 1 => some ⟨6, 0, 0, 0, -5, 0, 0⟩
          | 2 => some ⟨6, 0, 0, 0, -5, 0, 0⟩
          | 4 => some ⟨0, 0, 0, 4, 6, -1, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨0, 0, 0, 6, 6, -9, 0⟩
          | 1 => some ⟨0, 0, 0, 4, -2, -15, 0⟩
          | 2 => some ⟨0, 0, 0, -2, 4, -15, 0⟩
          | 3 => some ⟨0, 0, 0, 4, 6, -1, 0⟩
          | 4 => some ⟨0, 0, 0, 6, 4, -1, 0⟩
          | 5 => some ⟨0, 0, 0, 5, 5, 5, -7⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private lemma cert_C5_m6_yS3 : checkYRowS3 yRow_C5_m6 = true := by decide +kernel
private lemma cert_C5_m7_yS3 : checkYRowS3 yRow_C5_m7 = true := by decide +kernel

private def cert_C5_m6_ok (p : Pat5) : Bool :=
  if patHasC5Fast p then true
  else
    let ab := balAB20Fast 6 yRow_C5_m6 p
    decide (0 < ab.1 ∧ ((183 : ℤ) - 4) * ab.1 > ab.2)

private lemma cert_C5_m6_q0 : orbitsTree6_q0.all cert_C5_m6_ok = true := by decide +kernel
private lemma cert_C5_m6_q1 : orbitsTree6_q1.all cert_C5_m6_ok = true := by decide +kernel
private lemma cert_C5_m6_q2 : orbitsTree6_q2.all cert_C5_m6_ok = true := by decide +kernel
private lemma cert_C5_m6_q3 : orbitsTree6_q3.all cert_C5_m6_ok = true := by decide +kernel
private lemma cert_C5_m6_sp :
    cert_C5_m6_ok orbitsTree6_r = true ∧
    cert_C5_m6_ok orbitsTree6_rL = true ∧
    cert_C5_m6_ok orbitsTree6_rR = true := by decide +kernel

private lemma cert_C5_m6_check : orbitsTree6.all cert_C5_m6_ok = true :=
  orbitsTree6_all_of_quarters cert_C5_m6_q0 cert_C5_m6_q1 cert_C5_m6_q2 cert_C5_m6_q3 cert_C5_m6_sp.1 cert_C5_m6_sp.2.1 cert_C5_m6_sp.2.2

private def cert_C5_m7_ok (p : Pat5) : Bool :=
  if patHasC5Fast p then true
  else
    let ab := balAB20Fast 7 yRow_C5_m7 p
    decide (0 < ab.1 ∧ ((9 : ℤ) - 4) * ab.1 > ab.2)

private lemma cert_C5_m7_q0 : orbitsTree7_q0.all cert_C5_m7_ok = true := by decide +kernel
private lemma cert_C5_m7_q1 : orbitsTree7_q1.all cert_C5_m7_ok = true := by decide +kernel
private lemma cert_C5_m7_q2 : orbitsTree7_q2.all cert_C5_m7_ok = true := by decide +kernel
private lemma cert_C5_m7_q3 : orbitsTree7_q3.all cert_C5_m7_ok = true := by decide +kernel
private lemma cert_C5_m7_sp :
    cert_C5_m7_ok orbitsTree7_r = true ∧
    cert_C5_m7_ok orbitsTree7_rL = true ∧
    cert_C5_m7_ok orbitsTree7_rR = true := by decide +kernel

private lemma cert_C5_m7_check : orbitsTree7.all cert_C5_m7_ok = true :=
  orbitsTree7_all_of_quarters cert_C5_m7_q0 cert_C5_m7_q1 cert_C5_m7_q2 cert_C5_m7_q3 cert_C5_m7_sp.1 cert_C5_m7_sp.2.1 cert_C5_m7_sp.2.2

theorem hasRainbow_C5_m6 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 31 ≤ t) : HasRainbow c graphC5 :=
  hasRainbow_of_pureLP_fast c hn orbitsTree6
    orbitsWs6_0 orbitsWs6_1 orbitsWs6_2 orbitsWs6_3 orbitsWs6_4
    patHasC5Fast yRow_C5_m6 183 (by omega) (by omega)
    (fun _ => patHasC5Fast_sound) orbits6_complete cert_C5_m6_yS3 cert_C5_m6_check

/-- **Sharp Theorem for $C_5$ at $m = 7$**: holds for ALL $t \ge 2$ ($n \ge 15$); $t = 1$ ($K_8$) fails via $\mathbb{F}_2^3$! -/
theorem hasRainbow_C5_m7 {n t : ℕ} (c : BalancedColoring n 7 t)
    (hn : n = 7 * t + 1) (ht : 2 ≤ t) : HasRainbow c graphC5 :=
  hasRainbow_of_pureLP_fast c hn orbitsTree7
    orbitsWs7_0 orbitsWs7_1 orbitsWs7_2 orbitsWs7_3 orbitsWs7_4
    patHasC5Fast yRow_C5_m7 9 (by omega) (by omega)
    (fun _ => patHasC5Fast_sound) orbits7_complete cert_C5_m7_yS3 cert_C5_m7_check

end Erdos811
