/-!
# `K_{10}` (`K_{2,4}, m = 9, t = 1`) Zero-Import Pure-Kernel DFS Core

Pure Lean 4 `Init` definitions (zero Mathlib imports) for fast kernel reduction:
- `getC`, `setC1`, `setC`, `getUsed`, `setUsed`, `adjGet`, `adjAdd`, `buildAdjLoop`,
  `hasC3Adj`, `pairHasC3B`, `checkRowPairs`, `fwdOk`, and direct non-closure `k10Dfs`.
- `rep1List` (14 canonical `B_4`-orbit representatives, 1-indexed) and `repBoardList`
  (their 14 literal `(bd, us)` encodings).
- `all_initBoardOk`: pure-kernel verification of symmetry, edge values, and `used` masks.
-/

namespace Erdos811.K24m9DfsCore

def getC (bd u v : Nat) : Nat :=
  (bd >>> (4 * (10 * u + v))) &&& 15

/-- Bitwise nibble write (zero subtraction, clean `testBit` proof). -/
def setC1 (bd u v c : Nat) : Nat :=
  let sh := 4 * (10 * u + v)
  let old := (bd >>> sh) &&& 15
  (bd ^^^ (old <<< sh)) ||| (c <<< sh)

def setC (bd u v c : Nat) : Nat :=
  setC1 (setC1 bd u v c) v u c

def getUsed (us u : Nat) : Nat :=
  (us >>> (9 * u)) &&& 511

def setUsed (us u c : Nat) : Nat :=
  us ||| (1 <<< (9 * u + c))

def popIs2 (x : Nat) : Bool :=
  let a := x &&& (x - 1)
  x != 0 && a != 0 && (a &&& (a - 1)) == 0

def ctz9 (x : Nat) : Nat :=
  if (x &&& 1) != 0 then 0 else
  if (x &&& 2) != 0 then 1 else
  if (x &&& 4) != 0 then 2 else
  if (x &&& 8) != 0 then 3 else
  if (x &&& 16) != 0 then 4 else
  if (x &&& 32) != 0 then 5 else
  if (x &&& 64) != 0 then 6 else
  if (x &&& 128) != 0 then 7 else 8

def adjGet (adj a : Nat) : Nat :=
  (adj >>> (9 * a)) &&& 511

def adjAdd (adj a b : Nat) : Nat :=
  adj ||| (1 <<< (9 * a + b)) ||| (1 <<< (9 * b + a))

def buildAdjLoop (bd u v w adj : Nat) : Nat :=
  match w with
  | 0 => adj
  | w' + 1 =>
    let adj' :=
      if w' == u || w' == v then adj
      else
        let a := getC bd u w'
        let b := getC bd v w'
        if a < 9 && b < 9 && a != b then adjAdd adj a b else adj
    buildAdjLoop bd u v w' adj'

def hasC3Adj (adj : Nat) : Bool :=
  let chk (a : Nat) : Bool :=
    let na := adjGet adj a
    if popIs2 na then
      let b := ctz9 na
      let c := ctz9 (na ^^^ (1 <<< b))
      ((adjGet adj b) &&& (1 <<< c)) != 0
    else false
  chk 0 || chk 1 || chk 2 || chk 3 || chk 4 || chk 5 || chk 6 || chk 7 || chk 8

def pairHasC3B (bd u v : Nat) : Bool :=
  hasC3Adj (buildAdjLoop bd u v 10 0)

def checkRowPairs (bd u u0 : Nat) : Bool :=
  match u0 with
  | 0 => true
  | u0' + 1 => pairHasC3B bd u0' u && checkRowPairs bd u u0'

def fwdOk (bd us u rem_u w start : Nat) : Bool :=
  match w with
  | 0 => true
  | w' + 1 =>
    let idx := start + w'
    let ok1 := if getC bd u idx == 9 then (rem_u &&& (511 ^^^ getUsed us idx)) != 0 else true
    ok1 && fwdOk bd us u rem_u w' start

/-- Direct non-closure pure-kernel DFS refutation returning `true` iff no completion has
a `C_3` in every pair-graph `H_{u0, u}`. -/
def k10Dfs (fuel bd us u v : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if 10 ≤ v then
      if !checkRowPairs bd u u then true
      else if u == 8 then !checkRowPairs bd 9 9
      else k10Dfs fuel' bd us (u + 1) (u + 2)
    else if getC bd u v != 9 then
      k10Dfs fuel' bd us u (v + 1)
    else
      let avail := 511 ^^^ (getUsed us u ||| getUsed us v)
      let tc (c' : Nat) : Bool :=
        if (avail &&& (1 <<< c')) == 0 then true
        else
          let bd' := setC bd u v c'
          let us' := setUsed (setUsed us u c') v c'
          let rem_u := 511 ^^^ getUsed us' u
          if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel' bd' us' u (v + 1) else true
      tc 8 && (tc 7 && (tc 6 && (tc 5 && (tc 4 && (tc 3 && (tc 2 && (tc 1 && tc 0)))))))

/-- Helper for clean depth-splitting of `k10Dfs` across pure-kernel sub-lemmas. -/
theorem k10Dfs_step_branch {fuel bd us u v : Nat} (hv : ¬ (10 ≤ v)) (he : getC bd u v = 9)
    (h : ∀ c' : Nat, c' < 9 →
      let avail := 511 ^^^ (getUsed us u ||| getUsed us v)
      (if (avail &&& (1 <<< c')) == 0 then true
       else
         let bd' := setC bd u v c'
         let us' := setUsed (setUsed us u c') v c'
         let rem_u := 511 ^^^ getUsed us' u
         if fwdOk bd' us' u rem_u (9 - v) (v + 1) then k10Dfs fuel bd' us' u (v + 1) else true) = true) :
    k10Dfs (fuel + 1) bd us u v = true := by
  unfold k10Dfs
  simp only [hv, he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
  exact ⟨h 8 (by decide), h 7 (by decide), h 6 (by decide), h 5 (by decide),
    h 4 (by decide), h 3 (by decide), h 2 (by decide), h 1 (by decide), h 0 (by decide)⟩

theorem k10Dfs_step_skip {fuel bd us u v : Nat} (hv : ¬ (10 ≤ v)) (hne : getC bd u v ≠ 9)
    (h : k10Dfs fuel bd us u (v + 1) = true) :
    k10Dfs (fuel + 1) bd us u v = true := by
  unfold k10Dfs
  simp [hv, hne, h]

/-- Expected initial cell value for `(u, v)` given 1-indexed row 1 (`r1 : List Nat`). -/
def expectedInitC (r1 : List Nat) (u v : Nat) : Nat :=
  if u == v then 10
  else if u == 0 then v - 1
  else if v == 0 then u - 1
  else if u == 1 then r1.getD (v - 2) 9
  else if v == 1 then r1.getD (u - 2) 9
  else if (u == 2 && v == 3) || (u == 3 && v == 2) ||
          (u == 4 && v == 5) || (u == 5 && v == 4) ||
          (u == 6 && v == 7) || (u == 7 && v == 6) ||
          (u == 8 && v == 9) || (u == 9 && v == 8) then 0
  else 9

def initBoardOk (bd us : Nat) (r1 : List Nat) : Bool :=
  let okBd := (List.range 10).all fun u =>
    (List.range 10).all fun v =>
      getC bd u v == expectedInitC r1 u v
  let okUs := (List.range 10).all fun u =>
    (List.range 9).all fun a =>
      (getUsed us u).testBit a ==
        (List.range 10).any fun v => v != u && getC bd u v == a
  okBd && okUs

/-- Exact 14 canonical 1-indexed `B_4`-orbit representatives for `K_{10}` (`m = 9, t = 1`). -/
def rep1List : List (List Nat) := [
  [2, 1, 4, 5, 3, 7, 8, 6],
  [2, 1, 5, 6, 7, 8, 3, 4],
  [2, 1, 5, 7, 8, 4, 6, 3],
  [2, 3, 1, 5, 4, 7, 8, 6],
  [2, 3, 1, 5, 6, 7, 8, 4],
  [2, 3, 1, 5, 7, 4, 8, 6],
  [2, 3, 1, 5, 7, 8, 4, 6],
  [2, 3, 1, 5, 7, 8, 6, 4],
  [2, 3, 5, 6, 7, 8, 1, 4],
  [2, 3, 5, 7, 8, 4, 6, 1],
  [3, 4, 5, 7, 1, 8, 2, 6],
  [3, 4, 5, 7, 1, 8, 6, 2],
  [3, 5, 1, 7, 8, 4, 6, 2],
  [3, 5, 2, 7, 8, 4, 6, 1],
]

/-- Exact 14 literal `(bd, us)` board encodings matching `rep1List`. -/
def repBoardList : List (Nat × Nat) := [
  (1619958321839693592777652946451539926712065246790017114016838435134183891025706351868362260072017195956254626224653148426, 777950268139615948590022655),
  (1619958321764540230128719404196202905890917135902245055139836800188103761269570978271184471592752050257220384502988349706, 660723425323335413772845055),
  (1619958321726963548804440599927695295695433602087739287049722435650691103800270760176314043879826309765680925762870518026, 641642853431348010990698495),
  (1619958321839693592777652946451539926712065246818286667053292584407516580885514456280797224510272436855776786380394537226, 777950268283730175398510591),
  (1619958321764540230128890283159076547614806461998803931561134647091548789820257159983609239019453724488521622643508715786, 661893390465416903081852927),
  (1619958321839693592777652946451539833463958420068099922028483504698607342085646270537819431473306478548104710875502551306, 777949237283674680725602303),
  (1619958321839693592777516243281241019549494241125565609538710968314386541422407359211848169526850723133903183674112942346, 776818082937074811020509183),
  (1619958321764540230128821931573927109574872096944141193641312018996468643222014975739631010367237194012196833874516582666, 660987877845248153218973695),
  (1619958321764540230128651052611053436768280495207647629472169513643388348380932672982269456426644368247817517105141719306, 660695091124438196706869247),
  (1619958321651810186155677936635231916598174817211717445484656199788057792711240071415181869554105098634571708565427527946, 627135743595972461699530751),
  (1619958321839693592777447891696091550426857600261350865652370208147090949687371008346968734567254314221302736223354429706, 776761412272845925462835199),
  (1619958321689386867480059268281463730477613311898502033857572309511255153286586241402534416248027255977890036624161710346, 631973655908062603210915839),
  (1619958321689386867480059268281463606146804209649728366267189317719374354719650626681764135478831715070235194042425221386, 631971446874428920036327423),
  (1619958321651810186155677936635231916598174817211717445484656199788057722559161479574377091642369778998815540968549458186, 627135743595970540776456191),
]

theorem all_initBoardOk :
    (List.zip repBoardList rep1List).all (fun p => initBoardOk p.1.1 p.1.2 p.2) = true :=
  Eq.refl true

end Erdos811.K24m9DfsCore
