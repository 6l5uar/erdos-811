namespace Erdos811

/-! Pure data for the 37 canonical 3-pair orbits and `w_int_over_100`. -/

def dir3CanonCodes : List Nat := [0, 1, 7, 8, 37, 38, 42, 43, 44, 48, 49, 50, 51, 266, 267, 296, 297, 301, 303, 310, 1333, 1334, 1338, 1340, 1347, 1371, 1374, 1376, 1377, 1386, 1387, 1390, 1527, 1596, 1599, 1606, 1865]

def wDirIntList : List Int := [(-100 : Int), 100, (-100 : Int), (-100 : Int), (-100 : Int), 100, (-100 : Int), 100, 100, 100, 100, 77, (-60 : Int), 90, (-85 : Int), 100, (-100 : Int), 100, (-100 : Int), 100, 100, (-97 : Int), 100, (-100 : Int), (-100 : Int), 100, (-100 : Int), (-100 : Int), 100, 100, 100, 99, (-100 : Int), (-100 : Int), 100, 100, (-100 : Int)]

def canonDir3Tuple (a1 b1 a2 b2 a3 b3 : Nat) : Nat :=
  let norm (x1 y1 x2 y2 x3 y3 : Nat) : Nat :=
    let c0 := 0
    let c1 := if y1 == x1 then 0 else 1
    let n1 := if y1 == x1 then 1 else 2
    let (c2, n2) := if x2 == x1 then (0, n1) else if x2 == y1 then (c1, n1) else (n1, n1 + 1)
    let (c3, n3) := if y2 == x1 then (0, n2) else if y2 == y1 then (c1, n2) else if y2 == x2 then (c2, n2) else (n2, n2 + 1)
    let (c4, n4) := if x3 == x1 then (0, n3) else if x3 == y1 then (c1, n3) else if x3 == x2 then (c2, n3) else if x3 == y2 then (c3, n3) else (n3, n3 + 1)
    let c5 := if y3 == x1 then 0 else if y3 == y1 then c1 else if y3 == x2 then c2 else if y3 == y2 then c3 else if y3 == x3 then c4 else n4
    ((((c0 * 6 + c1) * 6 + c2) * 6 + c3) * 6 + c4) * 6 + c5
  let p1 := norm a1 b1 a2 b2 a3 b3
  let p2 := norm a1 b1 a3 b3 a2 b2
  let p3 := norm a2 b2 a1 b1 a3 b3
  let p4 := norm a2 b2 a3 b3 a1 b1
  let p5 := norm a3 b3 a1 b1 a2 b2
  let p6 := norm a3 b3 a2 b2 a1 b1
  let q1 := norm b1 a1 b2 a2 b3 a3
  let q2 := norm b1 a1 b3 a3 b2 a2
  let q3 := norm b2 a2 b1 a1 b3 a3
  let q4 := norm b2 a2 b3 a3 b1 a1
  let q5 := norm b3 a3 b1 a1 b2 a2
  let q6 := norm b3 a3 b2 a2 b1 a1
  min (min (min p1 p2) (min p3 p4)) (min (min p5 p6) (min (min (min q1 q2) (min q3 q4)) (min q5 q6)))

private def lookupIdx (code : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: rest, i => if x == code then i else lookupIdx code rest (i + 1)

def dir3OrbitIdx (p1 p2 p3 : Nat) : Nat :=
  lookupIdx (canonDir3Tuple (p1 / 6) (p1 % 6) (p2 / 6) (p2 % 6) (p3 / 6) (p3 % 6)) dir3CanonCodes 0

def dir3Weight (p1 p2 p3 : Nat) : Int :=
  wDirIntList[dir3OrbitIdx p1 p2 p3]!

end Erdos811
