import Erdos811.C7m10CovBDD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace Erdos811.C7m10

/-!
# C7 at m = 10: Compact Bitmask DPLL Kernel Engine & Soundness Proof

Defines the pure-Bool/unboxed-Nat kernel DPLL verifier (`walkGTree`) supporting
subtree cut-nodes (`.cut`), and proves `walkGTree_sound` and `cutChain_sound`:
no 21-element surviving subset `F ⊆ f0` satisfying `miss` coverage and `vc_sum ≥ 18`
can exist when `walkGTree` returns `true`.
-/

/-! ## 1. Vector & Bitmask Helpers -/

def B10.bList (rb : B10) : Vec8 Nat :=
  let rec go (i : Nat) (acc : List Nat) : List Nat :=
    match i with
    | 0 => acc
    | i' + 1 => if !rb.get i' then go i' (i' :: acc) else go i' acc
  match go 10 [] with
  | [a0,a1,a2,a3,a4,a5] => ⟨a0,a1,a2,a3,a4,a5,0,0⟩
  | _ => ⟨0,0,0,0,0,0,0,0⟩

def G15.vc (x : G15) : Nat := covBDD x

structure G4 where
  (g0 g1 g2 g3 : G15)
  deriving Inhabited

def G4.and (x y : G4) : G4 :=
  ⟨G15.and x.g0 y.g0, G15.and x.g1 y.g1, G15.and x.g2 y.g2, G15.and x.g3 y.g3⟩

def G4.vcSum (x : G4) : Nat := x.g0.vc + x.g1.vc + x.g2.vc + x.g3.vc

structure StEntry where
  (g0 : G15) (v0 : Nat)
  (g1 : G15) (v1 : Nat)
  (g2 : G15) (v2 : Nat)
  (g3 : G15) (v3 : Nat)
  (sum : Nat)
  deriving Inhabited

def StEntry.toG4 (s : StEntry) : G4 := ⟨s.g0, s.g1, s.g2, s.g3⟩

def StEntry.ofG4 (g : G4) : StEntry :=
  let v0 := g.g0.vc; let v1 := g.g1.vc; let v2 := g.g2.vc; let v3 := g.g3.vc
  ⟨g.g0, v0, g.g1, v1, g.g2, v2, g.g3, v3, v0 + v1 + v2 + v3⟩

def G15.eqb (x y : G15) : Bool :=
  (x.b0 == y.b0) && (x.b1 == y.b1) && (x.b2 == y.b2) && (x.b3 == y.b3) && (x.b4 == y.b4) &&
  (x.b5 == y.b5) && (x.b6 == y.b6) && (x.b7 == y.b7) && (x.b8 == y.b8) && (x.b9 == y.b9) &&
  (x.b10 == y.b10) && (x.b11 == y.b11) && (x.b12 == y.b12) && (x.b13 == y.b13) && (x.b14 == y.b14)

def StEntry.apply (s : StEntry) (k : G4) : StEntry :=
  let ng0 := G15.and s.g0 k.g0
  let nv0 := if G15.eqb ng0 s.g0 then s.v0 else ng0.vc
  let ng1 := G15.and s.g1 k.g1
  let nv1 := if G15.eqb ng1 s.g1 then s.v1 else ng1.vc
  let ng2 := G15.and s.g2 k.g2
  let nv2 := if G15.eqb ng2 s.g2 then s.v2 else ng2.vc
  let ng3 := G15.and s.g3 k.g3
  let nv3 := if G15.eqb ng3 s.g3 then s.v3 else ng3.vc
  ⟨ng0, nv0, ng1, nv1, ng2, nv2, ng3, nv3, nv0 + nv1 + nv2 + nv3⟩

def StEntry.applyVc (s : StEntry) (k : G4) : Nat :=
  let ng0 := G15.and s.g0 k.g0
  let nv0 := if G15.eqb ng0 s.g0 then s.v0 else ng0.vc
  let ng1 := G15.and s.g1 k.g1
  let nv1 := if G15.eqb ng1 s.g1 then s.v1 else ng1.vc
  let ng2 := G15.and s.g2 k.g2
  let nv2 := if G15.eqb ng2 s.g2 then s.v2 else ng2.vc
  let ng3 := G15.and s.g3 k.g3
  let nv3 := if G15.eqb ng3 s.g3 then s.v3 else ng3.vc
  nv0 + nv1 + nv2 + nv3

def mkG15 (rbA : B10) (b1 : Vec8 Nat) (c : Nat) : G15 :=
  let h (u v : Nat) := rbA.get c || rbA.get (b1.get u) || rbA.get (b1.get v)
  ⟨h 0 1, h 0 2, h 0 3, h 0 4, h 0 5, h 1 2, h 1 3, h 1 4, h 1 5, h 2 3, h 2 4, h 2 5, h 3 4, h 3 5, h 4 5⟩

def mkG4 (rbA rbJ : B10) (rj : List Nat) : G4 :=
  let b1 := rbJ.bList
  match rj with
  | [c0, c1, c2, c3] =>
    ⟨mkG15 rbA b1 c0, mkG15 rbA b1 c1, mkG15 rbA b1 c2, mkG15 rbA b1 c3⟩
  | _ => default

def mkG4B1 (rbA : B10) (b1 : Vec8 Nat) (rj : List Nat) : G4 :=
  let q0 := rbA.get (b1.get 0); let q1 := rbA.get (b1.get 1)
  let q2 := rbA.get (b1.get 2); let q3 := rbA.get (b1.get 3)
  let q4 := rbA.get (b1.get 4); let q5 := rbA.get (b1.get 5)
  let mk15 := fun (c : Nat) =>
    let qc := rbA.get c
    ⟨qc || q0 || q1, qc || q0 || q2, qc || q0 || q3, qc || q0 || q4, qc || q0 || q5,
     qc || q1 || q2, qc || q1 || q3, qc || q1 || q4, qc || q1 || q5,
     qc || q2 || q3, qc || q2 || q4, qc || q2 || q5,
     qc || q3 || q4, qc || q3 || q5, qc || q4 || q5⟩
  match rj with
  | [c0, c1, c2, c3] => ⟨mk15 c0, mk15 c1, mk15 c2, mk15 c3⟩
  | _ => default

lemma mkG4B1_eq (rbA rbJ : B10) (rj : List Nat) :
    mkG4B1 rbA rbJ.bList rj = mkG4 rbA rbJ rj := by
  rcases rj with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> rfl

def false64 : Vec64 Bool :=
  let f8 : Vec8 Bool := ⟨false,false,false,false,false,false,false,false⟩
  ⟨f8,f8,f8,f8,f8,f8,f8,f8⟩

def Vec64.ofList {α : Type} [Inhabited α] (xs : List α) : Vec64 α :=
  let rec go (i : Nat) (l : List α) (acc : Vec64 α) : Vec64 α :=
    match l with
    | [] => acc
    | a :: r => go (i + 1) r (acc.set i a)
  go 0 xs ⟨default,default,default,default,default,default,default,default⟩

def B8.beqBool (x y : Vec8 Bool) : Bool :=
  (x.x0 == y.x0) && (x.x1 == y.x1) && (x.x2 == y.x2) && (x.x3 == y.x3) &&
  (x.x4 == y.x4) && (x.x5 == y.x5) && (x.x6 == y.x6) && (x.x7 == y.x7)

def B64.beqBool (x y : Vec64 Bool) : Bool :=
  B8.beqBool x.x0 y.x0 && B8.beqBool x.x1 y.x1 && B8.beqBool x.x2 y.x2 && B8.beqBool x.x3 y.x3 &&
  B8.beqBool x.x4 y.x4 && B8.beqBool x.x5 y.x5 && B8.beqBool x.x6 y.x6 && B8.beqBool x.x7 y.x7

def B64.and (x y : Vec64 Bool) : Vec64 Bool :=
  let a8 (u v : Vec8 Bool) : Vec8 Bool :=
    ⟨u.x0&&v.x0, u.x1&&v.x1, u.x2&&v.x2, u.x3&&v.x3, u.x4&&v.x4, u.x5&&v.x5, u.x6&&v.x6, u.x7&&v.x7⟩
  ⟨a8 x.x0 y.x0, a8 x.x1 y.x1, a8 x.x2 y.x2, a8 x.x3 y.x3, a8 x.x4 y.x4, a8 x.x5 y.x5, a8 x.x6 y.x6, a8 x.x7 y.x7⟩

def B64.or (x y : Vec64 Bool) : Vec64 Bool :=
  let o8 (u v : Vec8 Bool) : Vec8 Bool :=
    ⟨u.x0||v.x0, u.x1||v.x1, u.x2||v.x2, u.x3||v.x3, u.x4||v.x4, u.x5||v.x5, u.x6||v.x6, u.x7||v.x7⟩
  ⟨o8 x.x0 y.x0, o8 x.x1 y.x1, o8 x.x2 y.x2, o8 x.x3 y.x3, o8 x.x4 y.x4, o8 x.x5 y.x5, o8 x.x6 y.x6, o8 x.x7 y.x7⟩

def B64.andNot (x y : Vec64 Bool) : Vec64 Bool :=
  let n8 (u v : Vec8 Bool) : Vec8 Bool :=
    ⟨u.x0&&!v.x0, u.x1&&!v.x1, u.x2&&!v.x2, u.x3&&!v.x3, u.x4&&!v.x4, u.x5&&!v.x5, u.x6&&!v.x6, u.x7&&!v.x7⟩
  ⟨n8 x.x0 y.x0, n8 x.x1 y.x1, n8 x.x2 y.x2, n8 x.x3 y.x3, n8 x.x4 y.x4, n8 x.x5 y.x5, n8 x.x6 y.x6, n8 x.x7 y.x7⟩

def B64.count (x : Vec64 Bool) : Nat :=
  let c8 (u : Vec8 Bool) : Nat :=
    (if u.x0 then 1 else 0) + (if u.x1 then 1 else 0) + (if u.x2 then 1 else 0) + (if u.x3 then 1 else 0) +
    (if u.x4 then 1 else 0) + (if u.x5 then 1 else 0) + (if u.x6 then 1 else 0) + (if u.x7 then 1 else 0)
  c8 x.x0 + c8 x.x1 + c8 x.x2 + c8 x.x3 + c8 x.x4 + c8 x.x5 + c8 x.x6 + c8 x.x7

def B64.any (x : Vec64 Bool) : Bool :=
  let a8 (u : Vec8 Bool) : Bool := u.x0||u.x1||u.x2||u.x3||u.x4||u.x5||u.x6||u.x7
  a8 x.x0 || a8 x.x1 || a8 x.x2 || a8 x.x3 || a8 x.x4 || a8 x.x5 || a8 x.x6 || a8 x.x7

def B64.anyAndZero (x y : Vec64 Bool) : Bool :=
  let z8 (u v : Vec8 Bool) : Bool :=
    !((u.x0&&v.x0)||(u.x1&&v.x1)||(u.x2&&v.x2)||(u.x3&&v.x3)||(u.x4&&v.x4)||(u.x5&&v.x5)||(u.x6&&v.x6)||(u.x7&&v.x7))
  z8 x.x0 y.x0 && z8 x.x1 y.x1 && z8 x.x2 y.x2 && z8 x.x3 y.x3 &&
  z8 x.x4 y.x4 && z8 x.x5 y.x5 && z8 x.x6 y.x6 && z8 x.x7 y.x7

def mkAllTrue (nF : Nat) : Vec64 Bool :=
  let rec go (i : Nat) (acc : Vec64 Bool) : Vec64 Bool :=
    match i with | 0 => acc | i' + 1 => go i' (acc.set i' true)
  go nF false64

/-! ## 2. GTree & Kernel DPLL Engine -/

mutual
inductive GTree where
  | leaf : GTree
  | cut : Nat → Vec64 Bool → Vec64 Bool → GTree
  | pua : Nat → Nat → GTree → GTree
  | pus : Nat → GTree → GTree
  | puc : Nat → Nat → GTree → GTree
  | pu21 : Nat → Nat → GTree → GTree
  | sp : Nat → GTree → GTree → GTree
  | bc : Nat → List Nat → GTreeList → GTree

inductive GTreeList where
  | nil : GTreeList
  | cons : GTree → GTreeList → GTreeList
end

mutual
def cutsMatch (specs : List (Vec64 Bool × Vec64 Bool)) (kMax : Nat) : GTree → Bool
  | .leaf => true
  | .cut k expAp expAnc =>
    if k < kMax then
      match specs[k]? with
      | some (ap, anc) => B64.beqBool expAp ap && B64.beqBool expAnc anc
      | none => false
    else false
  | .pua _ _ ch => cutsMatch specs kMax ch
  | .pus _ ch => cutsMatch specs kMax ch
  | .puc _ _ ch => cutsMatch specs kMax ch
  | .pu21 _ _ ch => cutsMatch specs kMax ch
  | .sp _ c1 c2 => cutsMatch specs kMax c1 && cutsMatch specs kMax c2
  | .bc _ _ chs => cutsMatchList specs kMax chs

def cutsMatchList (specs : List (Vec64 Bool × Vec64 Bool)) (kMax : Nat) : GTreeList → Bool
  | .nil => true
  | .cons ch chs => cutsMatch specs kMax ch && cutsMatchList specs kMax chs
end

def buildClassData (f0 : List Nat) : (Nat × List (Vec64 Bool) × Vec64 StEntry × Vec64 (Vec64 G4)) :=
  let nF := f0.length
  let fBools := f0.map getRBool
  let fB1s := fBools.map B10.bList
  let fSets := f0.map getRSet
  let fB1Sets := List.zip fB1s fSets
  let miss := (List.range 10).map (fun col => Vec64.ofList (fBools.map (fun rb => !(rb.get col))))
  let r0b : B10 := ⟨true, true, true, true, false, false, false, false, false, false⟩
  let st0 := Vec64.ofList (fB1Sets.map (fun (b1, rsj) => StEntry.ofG4 (mkG4B1 r0b b1 rsj)))
  let keep := Vec64.ofList (fBools.map (fun rba =>
    Vec64.ofList (fB1Sets.map (fun (b1, rsj) => mkG4B1 rba b1 rsj))))
  (nF, miss, st0, keep)

def applyAnchor (nF a : Nat) (alive : Vec64 Bool) (keepRow : Vec64 G4) (st : Vec64 StEntry) : Vec64 StEntry :=
  let rec go (fi : Nat) (cur : Vec64 StEntry) : Vec64 StEntry :=
    match fi with
    | 0 => cur
    | fi' + 1 =>
      let c := if alive.get fi' && fi' != a then cur.set fi' ((cur.get fi').apply (keepRow.get fi')) else cur
      go fi' c
  go nF st

def applyMany (nF : Nat) (bits alive : Vec64 Bool) (keep : Vec64 (Vec64 G4)) (st : Vec64 StEntry) : Vec64 StEntry :=
  let rec collect (fi : Nat) (acc : List (Nat × Vec64 G4)) : List (Nat × Vec64 G4) :=
    match fi with
    | 0 => acc
    | fi' + 1 => if bits.get fi' then collect fi' ((fi', keep.get fi') :: acc) else collect fi' acc
  let ancs := collect nF []
  let rec go (fj : Nat) (cur : Vec64 StEntry) : Vec64 StEntry :=
    match fj with
    | 0 => cur
    | fj' + 1 =>
      if alive.get fj' then
        let s := cur.get fj'
        let gcomb := ancs.foldl (fun (g : G4) (ak : Nat × Vec64 G4) =>
          if ak.1 != fj' then G4.and g (ak.2.get fj') else g) ⟨s.g0, s.g1, s.g2, s.g3⟩
        let ns := s.apply gcomb
        go fj' (cur.set fj' ns)
      else go fj' cur
  go nF st

def mkStateFromAnc (nF : Nat) (keep : Vec64 (Vec64 G4)) (st0 : Vec64 StEntry) (ap anc : Vec64 Bool) : Vec64 StEntry :=
  applyMany nF (anc.set 0 false) ap keep st0

def checkAncAndFilter (nF : Nat) (alive anchors : Vec64 Bool) (st : Vec64 StEntry) : Option (Vec64 Bool) :=
  let rec go (fi : Nat) (ap : Vec64 Bool) : Option (Vec64 Bool) :=
    match fi with
    | 0 => some ap
    | fi' + 1 =>
      let s := st.get fi'
      if anchors.get fi' && s.sum < 18 then none
      else
        let ap' := if alive.get fi' && s.sum >= 18 then ap.set fi' true else ap
        go fi' ap'
  go nF false64

def stepMiss (miss : List (Vec64 Bool)) (alive anchors : Vec64 Bool) : Option (Vec64 Bool) :=
  let rec go (ms : List (Vec64 Bool)) (added : Vec64 Bool) : Option (Vec64 Bool) :=
    match ms with
    | [] => some added
    | mm :: rest =>
      let mc := B64.and mm alive
      let cnt := B64.count mc
      if cnt == 0 then none
      else
        let ancMissed := !(B64.anyAndZero mm anchors)
        let added' := if !ancMissed && cnt == 1 then B64.or added mc else added
        go rest added'
  go miss false64

def propagateNoProbe (nF fuel : Nat) (miss : List (Vec64 Bool)) (keep : Vec64 (Vec64 G4))
    (alive anchors : Vec64 Bool) (st : Vec64 StEntry) : Option (Vec64 Bool × Vec64 Bool × Vec64 StEntry) :=
  match fuel with
  | 0 => some (alive, anchors, st)
  | fuel' + 1 =>
    match checkAncAndFilter nF alive anchors st with
    | none => none
    | some ap =>
      let na := B64.count ap
      let nanc := B64.count anchors
      if na < 21 || nanc > 21 then none
      else
        match stepMiss miss ap anchors with
        | none => none
        | some added0 =>
          let added := if na == 21 && nanc < 21 then B64.or added0 (B64.andNot ap anchors) else added0
          if B64.any added then
            let st' := applyMany nF added ap keep st
            propagateNoProbe nF fuel' miss keep ap (B64.or anchors added) st'
          else if nanc == 21 then
            if miss.any (fun mm => B64.anyAndZero mm anchors) then none
            else some (ap, anchors, st)
          else some (ap, anchors, st)

def probeUAOk (nF a : Nat) (anchors : Vec64 Bool) (keepCand : Vec64 G4) (st : Vec64 StEntry) : Bool :=
  a < nF && anchors.get a && ((st.get a).applyVc (keepCand.get a) < 18)

def probeUSOk (nF cand : Nat) (alive anchors : Vec64 Bool) (keepCand : Vec64 G4) (st : Vec64 StEntry) : Bool :=
  let rec go (fi cnt : Nat) : Bool :=
    match fi with
    | 0 => cnt < 21
    | fi' + 1 =>
      if alive.get fi' then
        if anchors.get fi' || fi' == cand then go fi' (cnt + 1)
        else if (st.get fi').applyVc (keepCand.get fi') >= 18 then go fi' (cnt + 1)
        else go fi' cnt
      else go fi' cnt
  go nF 0

def probeUCOk (nF cand : Nat) (mm alive anchors : Vec64 Bool) (keepCand : Vec64 G4) (st : Vec64 StEntry) : Bool :=
  let rec go (fi : Nat) : Bool :=
    match fi with
    | 0 => true
    | fi' + 1 =>
      if mm.get fi' && alive.get fi' then
        if anchors.get fi' || fi' == cand then false
        else if (st.get fi').applyVc (keepCand.get fi') >= 18 then false
        else go fi'
      else go fi'
  go nF

mutual
def walkGTree (ok : Nat → Bool) (nF : Nat) (miss : List (Vec64 Bool)) (keep : Vec64 (Vec64 G4))
    (node : GTree) (alive anchors : Vec64 Bool) (st : Vec64 StEntry) : Bool :=
  match propagateNoProbe nF 64 miss keep alive anchors st with
  | none => true
  | some (ap, anc, st') =>
    match node with
    | .leaf => false
    | .cut k expAp expAnc =>
      ok k && B64.beqBool ap expAp && B64.beqBool anc expAnc
    | .pua cand a rest =>
      if cand >= nF then false
      else if !(ap.get cand) || anc.get cand then walkGTree ok nF miss keep rest ap anc st'
      else if probeUAOk nF a anc (keep.get cand) st' then
        walkGTree ok nF miss keep rest (ap.set cand false) anc st'
      else false
    | .pus cand rest =>
      if cand >= nF then false
      else if !(ap.get cand) || anc.get cand then walkGTree ok nF miss keep rest ap anc st'
      else if probeUSOk nF cand ap anc (keep.get cand) st' then
        walkGTree ok nF miss keep rest (ap.set cand false) anc st'
      else false
    | .puc cand col rest =>
      if cand >= nF || col >= miss.length then false
      else if !(ap.get cand) || anc.get cand then walkGTree ok nF miss keep rest ap anc st'
      else if probeUCOk nF cand (miss[col]!) ap anc (keep.get cand) st' then
        walkGTree ok nF miss keep rest (ap.set cand false) anc st'
      else false
    | .pu21 cand col rest =>
      if cand >= nF || col >= miss.length then false
      else if !(ap.get cand) || anc.get cand then walkGTree ok nF miss keep rest ap anc st'
      else
        let anc' := anc.set cand true
        if B64.count anc' == 21 && B64.anyAndZero (miss[col]!) anc' then
          walkGTree ok nF miss keep rest (ap.set cand false) anc st'
        else false
    | .sp fi chIn chOut =>
      if fi >= nF then false
      else if !(ap.get fi) then walkGTree ok nF miss keep chOut ap anc st'
      else if anc.get fi then walkGTree ok nF miss keep chIn ap anc st'
      else
        let stIn := applyAnchor nF fi ap (keep.get fi) st'
        walkGTree ok nF miss keep chIn ap (anc.set fi true) stIn &&
        walkGTree ok nF miss keep chOut (ap.set fi false) anc st'
    | .bc col cands children =>
      if col >= miss.length then false
      else
        let mm := miss[col]!
        if !(B64.anyAndZero mm anc) then false
        else
          let mc := B64.and mm ap
          let covered := (List.range nF).all (fun i => !(mc.get i) || cands.elem i)
          if !covered then false
          else walkGTreeList ok nF miss keep anc st' cands children ap

def walkGTreeList (ok : Nat → Bool) (nF : Nat) (miss : List (Vec64 Bool)) (keep : Vec64 (Vec64 G4))
    (anc : Vec64 Bool) (st' : Vec64 StEntry) (cs : List Nat) (chs : GTreeList) (curA : Vec64 Bool) : Bool :=
  match cs, chs with
  | [], .nil => true
  | fi :: csr, .cons ch chsr =>
    if fi >= nF then false
    else if curA.get fi then
      let stIn := applyAnchor nF fi curA (keep.get fi) st'
      if walkGTree ok nF miss keep ch curA (anc.set fi true) stIn then
        walkGTreeList ok nF miss keep anc st' csr chsr (curA.set fi false)
      else false
    else walkGTreeList ok nF miss keep anc st' csr chsr curA
  | _, _ => false
end

/-! ## 3. Structural Soundness Proofs -/

lemma Vec8.get_set_same {α : Type} (v : Vec8 α) {i : Nat} (hi : i < 8) (val : α) :
    (v.set i val).get i = val := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma Vec8.get_set_ne {α : Type} (v : Vec8 α) {i j : Nat} (hi : i < 8) (hj : j < 8)
    (hne : j ≠ i) (val : α) : (v.set i val).get j = v.get j := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | rfl

lemma Vec64.get_set_same {α : Type} (v : Vec64 α) {i : Nat} (hi : i < 64) (val : α) :
    (v.set i val).get i = val := by
  simp only [Vec64.get, Vec64.set]
  rw [Vec8.get_set_same _ (by omega), Vec8.get_set_same _ (by omega)]

lemma Vec64.get_set_ne {α : Type} (v : Vec64 α) {i j : Nat} (hi : i < 64) (hj : j < 64)
    (hne : j ≠ i) (val : α) : (v.set i val).get j = v.get j := by
  simp only [Vec64.get, Vec64.set]
  by_cases hq : j / 8 = i / 8
  · have hr : j % 8 ≠ i % 8 := by omega
    rw [hq, Vec8.get_set_same _ (by omega), Vec8.get_set_ne _ (by omega) (by omega) hr]
  · rw [Vec8.get_set_ne _ (by omega) (by omega) hq]

lemma Vec8.get_const {α : Type} (c : α) (i : Nat) : (⟨c,c,c,c,c,c,c,c⟩ : Vec8 α).get i = c := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

lemma false64_get (i : Nat) : false64.get i = false := by
  simp only [Vec64.get, false64, Vec8.get_const]

lemma mkAllTrue_get (nF : Nat) (hnF : nF ≤ 64) {i : Nat} (hi : i < 64) :
    (mkAllTrue nF).get i = decide (i < nF) := by
  have key : ∀ bound acc, bound ≤ 64 →
      (mkAllTrue.go bound acc).get i = if i < bound then true else acc.get i := by
    intro bound acc hb
    induction bound generalizing acc with
    | zero => simp [mkAllTrue.go]
    | succ b ih =>
      simp only [mkAllTrue.go]
      rw [ih _ (by omega)]
      by_cases hib : i = b
      · subst hib; rw [Vec64.get_set_same _ (by omega)]; simp
      · rw [Vec64.get_set_ne _ (by omega) hi hib]
        by_cases hlt : i < b
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
  rw [mkAllTrue, key nF false64 hnF, false64_get]
  by_cases h : i < nF <;> simp [h]

lemma Vec8.get_set_same' {α : Type} (v : Vec8 α) {i : Nat} (hi : i < 8) (val : α) :
    (v.set i val).get i = val := Vec8.get_set_same v hi val

lemma B8.beqBool_eq {x y : Vec8 Bool} (h : B8.beqBool x y = true) : x = y := by
  rcases x with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  rcases y with ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩
  simp only [B8.beqBool, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

lemma B64.beqBool_eq {x y : Vec64 Bool} (h : B64.beqBool x y = true) : x = y := by
  rcases x with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  rcases y with ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩
  simp only [B64.beqBool, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [B8.beqBool_eq h0, B8.beqBool_eq h1, B8.beqBool_eq h2, B8.beqBool_eq h3,
      B8.beqBool_eq h4, B8.beqBool_eq h5, B8.beqBool_eq h6, B8.beqBool_eq h7]

lemma B64.and_get (x y : Vec64 Bool) {i : Nat} (hi : i < 64) :
    (B64.and x y).get i = (x.get i && y.get i) := by
  simp only [Vec64.get, B64.and]
  have hq : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := by omega
  rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7) with
    h | h | h | h | h | h | h | h <;> rw [h] <;>
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
    h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h', Vec8.get]

lemma B64.or_get (x y : Vec64 Bool) {i : Nat} (hi : i < 64) :
    (B64.or x y).get i = (x.get i || y.get i) := by
  simp only [Vec64.get, B64.or]
  rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7) with
    h | h | h | h | h | h | h | h <;> rw [h] <;>
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
    h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h', Vec8.get]

lemma B64.andNot_get (x y : Vec64 Bool) {i : Nat} (hi : i < 64) :
    (B64.andNot x y).get i = (x.get i && !y.get i) := by
  simp only [Vec64.get, B64.andNot]
  rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7) with
    h | h | h | h | h | h | h | h <;> rw [h] <;>
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with
    h' | h' | h' | h' | h' | h' | h' | h' <;> simp [h', Vec8.get]

lemma B8.any_iff (u : Vec8 Bool) :
    (u.x0||u.x1||u.x2||u.x3||u.x4||u.x5||u.x6||u.x7) = true ↔ ∃ j < 8, u.get j = true := by
  constructor
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
    · exact ⟨4, by omega, h⟩
    · exact ⟨5, by omega, h⟩
    · exact ⟨6, by omega, h⟩
    · exact ⟨7, by omega, h⟩
  · rintro ⟨j, hj, h⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Vec8.get]

lemma Vec64.get_mul8 {α : Type} (x : Vec64 α) (q : Nat) {j : Nat} (hj : j < 8) :
    x.get (q * 8 + j) = (Vec8.get x q).get j := by
  simp only [Vec64.get, show (q * 8 + j) / 8 = q by omega, show (q * 8 + j) % 8 = j by omega]

private lemma B8.or8_iff (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) :
    (a0||a1||a2||a3||a4||a5||a6||a7) = true ↔
    a0 = true ∨ a1 = true ∨ a2 = true ∨ a3 = true ∨ a4 = true ∨ a5 = true ∨ a6 = true ∨ a7 = true := by
  simp only [Bool.or_eq_true]; tauto

private def B8.anyB (u : Vec8 Bool) : Bool :=
  u.x0||u.x1||u.x2||u.x3||u.x4||u.x5||u.x6||u.x7

lemma B64.any_iff (x : Vec64 Bool) : B64.any x = true ↔ ∃ i < 64, x.get i = true := by
  change (B8.anyB x.x0 || B8.anyB x.x1 || B8.anyB x.x2 || B8.anyB x.x3 ||
          B8.anyB x.x4 || B8.anyB x.x5 || B8.anyB x.x6 || B8.anyB x.x7) = true ↔ _
  rw [B8.or8_iff]
  constructor
  · rintro (h|h|h|h|h|h|h|h)
    · obtain ⟨j, hj, h⟩ := (B8.any_iff x.x0).mp h; exact ⟨0 * 8 + j, by omega, by rw [Vec64.get_mul8 _ 0 hj]; exact h⟩
    · obtain ⟨j, hj, h⟩ := (B8.any_iff x.x1).mp h; exact ⟨1 * 8 + j, by omega, by rw [Vec64.get_mul8 _ 1 hj]; exact h⟩
    · obtain ⟨j, hj, h⟩ := (B8.any_iff x.x2).mp h; exact ⟨2 * 8 + j, by omega, by rw [Vec64.get_mul8 _ 2 hj]; exact h⟩
    · obtain ⟨j, hj, h⟩ := (B8.any_iff x.x3).mp h; exact ⟨3 * 8 + j, by omega, by rw [Vec64.get_mul8 _ 3 hj]; exact h⟩
    · obtain ⟨j, hj, h⟩ := (B8.any_iff x.x4).mp h; exact ⟨4 * 8 + j, by omega, by rw [Vec64.get_mul8 _ 4 hj]; exact h⟩
    · obtain ⟨j, hj, h⟩ := (B8.any_iff x.x5).mp h; exact ⟨5 * 8 + j, by omega, by rw [Vec64.get_mul8 _ 5 hj]; exact h⟩
    · obtain ⟨j, hj, h⟩ := (B8.any_iff x.x6).mp h; exact ⟨6 * 8 + j, by omega, by rw [Vec64.get_mul8 _ 6 hj]; exact h⟩
    · obtain ⟨j, hj, h⟩ := (B8.any_iff x.x7).mp h; exact ⟨7 * 8 + j, by omega, by rw [Vec64.get_mul8 _ 7 hj]; exact h⟩
  · rintro ⟨i, hi, h⟩
    have hi8 : i = (i / 8) * 8 + (i % 8) := by omega
    rw [hi8, Vec64.get_mul8 _ (i / 8) (by omega)] at h
    rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7) with
      hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at h
    · exact Or.inl ((B8.any_iff x.x0).mpr ⟨i % 8, by omega, h⟩)
    · exact Or.inr (Or.inl ((B8.any_iff x.x1).mpr ⟨i % 8, by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inl ((B8.any_iff x.x2).mpr ⟨i % 8, by omega, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((B8.any_iff x.x3).mpr ⟨i % 8, by omega, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((B8.any_iff x.x4).mpr ⟨i % 8, by omega, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((B8.any_iff x.x5).mpr ⟨i % 8, by omega, h⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((B8.any_iff x.x6).mpr ⟨i % 8, by omega, h⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((B8.any_iff x.x7).mpr ⟨i % 8, by omega, h⟩)))))))

private lemma bool_not_eq_true_iff (b : Bool) : ((!b) = true) ↔ b = false := by
  cases b <;> simp

private lemma bool_or_eq_false_iff' (a b : Bool) : ((a || b) = false) ↔ (a = false ∧ b = false) := by
  cases a <;> cases b <;> simp

lemma B8.z8_iff (u v : Vec8 Bool) :
    ((!((u.x0&&v.x0)||(u.x1&&v.x1)||(u.x2&&v.x2)||(u.x3&&v.x3)||(u.x4&&v.x4)||(u.x5&&v.x5)||(u.x6&&v.x6)||(u.x7&&v.x7))) = true) ↔
    ∀ j < 8, ((!((u.get j) && (v.get j))) = true) := by
  rw [bool_not_eq_true_iff]
  simp only [bool_or_eq_false_iff', bool_not_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
              h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩

lemma B64.anyAndZero_iff (x y : Vec64 Bool) :
    B64.anyAndZero x y = true ↔ ∀ i < 64, ((!(x.get i && y.get i)) = true) := by
  simp only [B64.anyAndZero, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ i hi
    have hi8 : i = (i / 8) * 8 + (i % 8) := by omega
    rw [hi8, Vec64.get_mul8 x (i / 8) (by omega), Vec64.get_mul8 y (i / 8) (by omega)]
    rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7) with
      hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq]
    · exact (B8.z8_iff _ _).mp h0 (i % 8) (by omega)
    · exact (B8.z8_iff _ _).mp h1 (i % 8) (by omega)
    · exact (B8.z8_iff _ _).mp h2 (i % 8) (by omega)
    · exact (B8.z8_iff _ _).mp h3 (i % 8) (by omega)
    · exact (B8.z8_iff _ _).mp h4 (i % 8) (by omega)
    · exact (B8.z8_iff _ _).mp h5 (i % 8) (by omega)
    · exact (B8.z8_iff _ _).mp h6 (i % 8) (by omega)
    · exact (B8.z8_iff _ _).mp h7 (i % 8) (by omega)
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> rw [B8.z8_iff] <;> intro j hj
    · change ((!((Vec8.get x 0).get j && (Vec8.get y 0).get j)) = true)
      rw [← Vec64.get_mul8 x 0 hj, ← Vec64.get_mul8 y 0 hj]; exact h (0*8+j) (by omega)
    · change ((!((Vec8.get x 1).get j && (Vec8.get y 1).get j)) = true)
      rw [← Vec64.get_mul8 x 1 hj, ← Vec64.get_mul8 y 1 hj]; exact h (1*8+j) (by omega)
    · change ((!((Vec8.get x 2).get j && (Vec8.get y 2).get j)) = true)
      rw [← Vec64.get_mul8 x 2 hj, ← Vec64.get_mul8 y 2 hj]; exact h (2*8+j) (by omega)
    · change ((!((Vec8.get x 3).get j && (Vec8.get y 3).get j)) = true)
      rw [← Vec64.get_mul8 x 3 hj, ← Vec64.get_mul8 y 3 hj]; exact h (3*8+j) (by omega)
    · change ((!((Vec8.get x 4).get j && (Vec8.get y 4).get j)) = true)
      rw [← Vec64.get_mul8 x 4 hj, ← Vec64.get_mul8 y 4 hj]; exact h (4*8+j) (by omega)
    · change ((!((Vec8.get x 5).get j && (Vec8.get y 5).get j)) = true)
      rw [← Vec64.get_mul8 x 5 hj, ← Vec64.get_mul8 y 5 hj]; exact h (5*8+j) (by omega)
    · change ((!((Vec8.get x 6).get j && (Vec8.get y 6).get j)) = true)
      rw [← Vec64.get_mul8 x 6 hj, ← Vec64.get_mul8 y 6 hj]; exact h (6*8+j) (by omega)
    · change ((!((Vec8.get x 7).get j && (Vec8.get y 7).get j)) = true)
      rw [← Vec64.get_mul8 x 7 hj, ← Vec64.get_mul8 y 7 hj]; exact h (7*8+j) (by omega)

lemma B8.c8_eq_sum (u : Vec8 Bool) :
    ((if u.x0 then 1 else 0) + (if u.x1 then 1 else 0) + (if u.x2 then 1 else 0) + (if u.x3 then 1 else 0) +
     (if u.x4 then 1 else 0) + (if u.x5 then 1 else 0) + (if u.x6 then 1 else 0) + (if u.x7 then 1 else 0)) =
    ∑ j ∈ Finset.range 8, if u.get j then 1 else 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Vec8.get]

private lemma sum_range_8 (g : Nat → Nat) :
    (∑ q ∈ Finset.range 8, g q) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_mul8 (f : Nat → Nat) (n : Nat) :
    (∑ i ∈ Finset.range (n * 8), f i) = ∑ q ∈ Finset.range n, ∑ j ∈ Finset.range 8, f (q * 8 + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ (fun q => ∑ j ∈ Finset.range 8, f (q * 8 + j)) n]

lemma B64.count_eq_sum (x : Vec64 Bool) :
    B64.count x = ∑ i ∈ Finset.range 64, if x.get i then 1 else 0 := by
  have h8 : ∀ q : Nat, q < 8 →
      (∑ j ∈ Finset.range 8, if (x.get (q * 8 + j)) then 1 else 0) =
      ∑ j ∈ Finset.range 8, if (Vec8.get x q).get j then 1 else 0 := by
    intro q _
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Vec64.get_mul8 x q hj]
  have hsplit : (∑ i ∈ Finset.range 64, if x.get i then 1 else 0) =
      ∑ q ∈ Finset.range 8, ∑ j ∈ Finset.range 8, if x.get (q * 8 + j) then 1 else 0 :=
    sum_range_mul8 (fun i => if x.get i then 1 else 0) 8
  rw [hsplit, sum_range_8]
  rw [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega),
      h8 4 (by omega), h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]
  rw [← B8.c8_eq_sum (Vec8.get x 0), ← B8.c8_eq_sum (Vec8.get x 1),
      ← B8.c8_eq_sum (Vec8.get x 2), ← B8.c8_eq_sum (Vec8.get x 3),
      ← B8.c8_eq_sum (Vec8.get x 4), ← B8.c8_eq_sum (Vec8.get x 5),
      ← B8.c8_eq_sum (Vec8.get x 6), ← B8.c8_eq_sum (Vec8.get x 7)]
  simp only [B64.count, Vec8.get]

lemma B64.count_le_of_sub {x y : Vec64 Bool} (h : ∀ i < 64, x.get i = true → y.get i = true) :
    B64.count x ≤ B64.count y := by
  rw [B64.count_eq_sum, B64.count_eq_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hx : x.get i = true
  · simp [hx, h i hi hx]
  · simp [hx]

lemma B64.eq_of_sub_count {x y : Vec64 Bool}
    (hsub : ∀ i < 64, x.get i = true → y.get i = true)
    (hcnt : B64.count x = B64.count y) :
    ∀ i < 64, x.get i = y.get i := by
  intro i hi
  by_contra hne
  have hx : x.get i = false := by
    cases hxi : x.get i
    · rfl
    · exfalso; exact hne (by rw [hxi, hsub i hi hxi])
  have hy : y.get i = true := by
    cases hyi : y.get i
    · exfalso; exact hne (by rw [hx, hyi])
    · rfl
  rw [B64.count_eq_sum, B64.count_eq_sum] at hcnt
  have hlt : (∑ j ∈ Finset.range 64, if x.get j then 1 else 0) <
      ∑ j ∈ Finset.range 64, if y.get j then 1 else 0 := by
    apply Finset.sum_lt_sum
    · intro j hj
      rw [Finset.mem_range] at hj
      by_cases hxj : x.get j = true
      · simp [hxj, hsub j hj hxj]
      · simp [hxj]
    · exact ⟨i, Finset.mem_range.mpr hi, by simp [hx, hy]⟩
  omega

/-! ## 4. G15 / G4 / StEntry Algebraic Lemmas -/

lemma G15.eqb_eq {x y : G15} (h : G15.eqb x y = true) : x = y := by
  rcases x with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩
  rcases y with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14⟩
  simp only [G15.eqb, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

lemma G15.sub_iff_get (x y : G15) :
    x.sub y = true ↔ ∀ e < 15, x.get e = true → y.get e = true := by
  simp only [G15.sub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩ e he hxe
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨
      e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [G15.get]
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · cases hx : x.b0 <;> [left; right] <;> [rfl; exact h 0 (by omega) hx]
    · cases hx : x.b1 <;> [left; right] <;> [rfl; exact h 1 (by omega) hx]
    · cases hx : x.b2 <;> [left; right] <;> [rfl; exact h 2 (by omega) hx]
    · cases hx : x.b3 <;> [left; right] <;> [rfl; exact h 3 (by omega) hx]
    · cases hx : x.b4 <;> [left; right] <;> [rfl; exact h 4 (by omega) hx]
    · cases hx : x.b5 <;> [left; right] <;> [rfl; exact h 5 (by omega) hx]
    · cases hx : x.b6 <;> [left; right] <;> [rfl; exact h 6 (by omega) hx]
    · cases hx : x.b7 <;> [left; right] <;> [rfl; exact h 7 (by omega) hx]
    · cases hx : x.b8 <;> [left; right] <;> [rfl; exact h 8 (by omega) hx]
    · cases hx : x.b9 <;> [left; right] <;> [rfl; exact h 9 (by omega) hx]
    · cases hx : x.b10 <;> [left; right] <;> [rfl; exact h 10 (by omega) hx]
    · cases hx : x.b11 <;> [left; right] <;> [rfl; exact h 11 (by omega) hx]
    · cases hx : x.b12 <;> [left; right] <;> [rfl; exact h 12 (by omega) hx]
    · cases hx : x.b13 <;> [left; right] <;> [rfl; exact h 13 (by omega) hx]
    · cases hx : x.b14 <;> [left; right] <;> [rfl; exact h 14 (by omega) hx]

lemma G15.and_get (x y : G15) {e : Nat} (he : e < 15) :
    (x.and y).get e = (x.get e && y.get e) := by
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨
    e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

lemma G15.sub_refl (x : G15) : x.sub x = true :=
  (G15.sub_iff_get x x).mpr (fun _ _ h => h)

lemma G15.sub_trans {x y z : G15} (hxy : x.sub y = true) (hyz : y.sub z = true) : x.sub z = true :=
  (G15.sub_iff_get x z).mpr (fun e he hx => (G15.sub_iff_get y z).mp hyz e he ((G15.sub_iff_get x y).mp hxy e he hx))

lemma G15.and_sub_left (x y : G15) : (x.and y).sub x = true := by
  rw [G15.sub_iff_get]; intro e he h; rw [G15.and_get _ _ he, Bool.and_eq_true] at h; exact h.1

lemma G15.and_sub_right (x y : G15) : (x.and y).sub y = true := by
  rw [G15.sub_iff_get]; intro e he h; rw [G15.and_get _ _ he, Bool.and_eq_true] at h; exact h.2

lemma G15.sub_and {b x y : G15} (hx : b.sub x = true) (hy : b.sub y = true) : b.sub (x.and y) = true := by
  rw [G15.sub_iff_get]; intro e he hb
  rw [G15.and_get _ _ he, Bool.and_eq_true]
  exact ⟨(G15.sub_iff_get b x).mp hx e he hb, (G15.sub_iff_get b y).mp hy e he hb⟩

private lemma ite_bool_mul (b : Bool) (k : Nat) : (if b then k else 0) = (if b then 1 else 0) * k := by
  cases b <;> simp

private def packBools : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * packBools bs

private lemma div_two_pack (b : Bool) (r : Nat) :
    ((if b then 1 else 0) + 2 * r) / 2 = r ∧ ((if b then 1 else 0) + 2 * r) % 2 = if b then 1 else 0 := by
  cases b <;> simp; omega

private lemma packBools_bit (bs : List Bool) (e : Nat) (he : e < bs.length) :
    (packBools bs / 2 ^ e) % 2 = if bs[e] then 1 else 0 := by
  induction bs generalizing e with
  | nil => simp at he
  | cons b bs ih =>
    cases e with
    | zero =>
      simp only [packBools, pow_zero, Nat.div_one, List.getElem_cons_zero]
      exact (div_two_pack b (packBools bs)).2
    | succ e' =>
      simp only [packBools, List.getElem_cons_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, (div_two_pack b (packBools bs)).1]
      exact ih e' (by simpa using he)

lemma G15.bitAt_toNat (x : G15) {e : Nat} (he : e < 15) :
    bitAt x.toNat e = x.get e := by
  have hpow : pow2 e = 2 ^ e := pow2_eq_two_pow he
  let bs := [x.b0, x.b1, x.b2, x.b3, x.b4, x.b5, x.b6, x.b7,
             x.b8, x.b9, x.b10, x.b11, x.b12, x.b13, x.b14]
  have hpack : x.toNat = packBools bs := by
    simp only [G15.toNat, bs, packBools]
    rw [ite_bool_mul x.b1 2, ite_bool_mul x.b2 4, ite_bool_mul x.b3 8, ite_bool_mul x.b4 16,
        ite_bool_mul x.b5 32, ite_bool_mul x.b6 64, ite_bool_mul x.b7 128, ite_bool_mul x.b8 256,
        ite_bool_mul x.b9 512, ite_bool_mul x.b10 1024, ite_bool_mul x.b11 2048, ite_bool_mul x.b12 4096,
        ite_bool_mul x.b13 8192, ite_bool_mul x.b14 16384]
    ring
  have hbs : bs[e]'(by simpa [bs] using he) = x.get e := by
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨
      e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl
  simp only [bitAt, hpow, hpack]
  rw [packBools_bit bs e (by simpa [bs] using he), hbs]
  cases x.get e <;> decide

lemma G15.isSub15_iff (x y : G15) : isSub15 x.toNat y.toNat ↔ x.sub y = true := by
  rw [G15.sub_iff_get]
  constructor
  · intro h e he hxe
    rw [← G15.bitAt_toNat y he]
    exact h e he (by rw [G15.bitAt_toNat x he]; exact hxe)
  · intro h e he hxe
    rw [G15.bitAt_toNat y he]
    exact h e he (by rw [← G15.bitAt_toNat x he]; exact hxe)

def G4.sub (x y : G4) : Prop :=
  x.g0.sub y.g0 = true ∧ x.g1.sub y.g1 = true ∧ x.g2.sub y.g2 = true ∧ x.g3.sub y.g3 = true

lemma G4.sub_refl (x : G4) : G4.sub x x :=
  ⟨G15.sub_refl _, G15.sub_refl _, G15.sub_refl _, G15.sub_refl _⟩

lemma G4.sub_trans {x y z : G4} (hxy : G4.sub x y) (hyz : G4.sub y z) : G4.sub x z :=
  ⟨G15.sub_trans hxy.1 hyz.1, G15.sub_trans hxy.2.1 hyz.2.1,
   G15.sub_trans hxy.2.2.1 hyz.2.2.1, G15.sub_trans hxy.2.2.2 hyz.2.2.2⟩

lemma G4.sub_and {b x y : G4} (hx : G4.sub b x) (hy : G4.sub b y) : G4.sub b (G4.and x y) :=
  ⟨G15.sub_and hx.1 hy.1, G15.sub_and hx.2.1 hy.2.1,
   G15.sub_and hx.2.2.1 hy.2.2.1, G15.sub_and hx.2.2.2 hy.2.2.2⟩

lemma G4.and_sub_left (x y : G4) : G4.sub (G4.and x y) x :=
  ⟨G15.and_sub_left _ _, G15.and_sub_left _ _, G15.and_sub_left _ _, G15.and_sub_left _ _⟩

lemma G4.and_sub_right (x y : G4) : G4.sub (G4.and x y) y :=
  ⟨G15.and_sub_right _ _, G15.and_sub_right _ _, G15.and_sub_right _ _, G15.and_sub_right _ _⟩

def StEntry.wf (s : StEntry) : Prop :=
  s.v0 = s.g0.vc ∧ s.v1 = s.g1.vc ∧ s.v2 = s.g2.vc ∧ s.v3 = s.g3.vc ∧
  s.sum = s.v0 + s.v1 + s.v2 + s.v3

lemma StEntry.ofG4_wf (g : G4) : (StEntry.ofG4 g).wf := ⟨rfl, rfl, rfl, rfl, rfl⟩
lemma StEntry.ofG4_toG4 (g : G4) : (StEntry.ofG4 g).toG4 = g := rfl
lemma StEntry.apply_toG4 (s : StEntry) (k : G4) : (s.apply k).toG4 = G4.and s.toG4 k := rfl

lemma StEntry.apply_wf {s : StEntry} (hs : s.wf) (k : G4) : (s.apply k).wf := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> simp only [StEntry.apply] <;> split_ifs with h
  · rw [G15.eqb_eq h]; exact hs.1
  · rfl
  · rw [G15.eqb_eq h]; exact hs.2.1
  · rfl
  · rw [G15.eqb_eq h]; exact hs.2.2.1
  · rfl
  · rw [G15.eqb_eq h]; exact hs.2.2.2.1
  · rfl

lemma StEntry.applyVc_eq {s : StEntry} (hs : s.wf) (k : G4) :
    s.applyVc k = (G4.and s.toG4 k).vcSum := by
  simp only [StEntry.applyVc, G4.vcSum, G4.and, StEntry.toG4]
  congr 1; congr 1; congr 1
  · split_ifs with h <;> [rw [G15.eqb_eq h, hs.1]; rfl]
  · split_ifs with h <;> [rw [G15.eqb_eq h, hs.2.1]; rfl]
  · split_ifs with h <;> [rw [G15.eqb_eq h, hs.2.2.1]; rfl]
  · split_ifs with h <;> [rw [G15.eqb_eq h, hs.2.2.2.1]; rfl]

/-! ## 5. `ValidF`, `StateInv`, and `walkGTree_sound` -/

def maskFoldGo (keep : Vec64 (Vec64 G4)) (S : Vec64 Bool) (j : Nat) : Nat → G4 → G4
  | 0, cur => cur
  | a' + 1, cur =>
    if S.get a' && a' != j then maskFoldGo keep S j a' (G4.and cur ((keep.get a').get j))
    else maskFoldGo keep S j a' cur

def maskAt (nF : Nat) (keep : Vec64 (Vec64 G4)) (st0 : Vec64 StEntry) (S : Vec64 Bool) (j : Nat) : G4 :=
  maskFoldGo keep S j nF (st0.get j).toG4

lemma G4.sub_maskFoldGo_base (keep : Vec64 (Vec64 G4)) (S : Vec64 Bool) (j a : Nat) (cur : G4) :
    G4.sub (maskFoldGo keep S j a cur) cur := by
  induction a generalizing cur with
  | zero => exact G4.sub_refl cur
  | succ a' ih =>
    simp only [maskFoldGo]
    split_ifs
    · exact G4.sub_trans (ih _) (G4.and_sub_left _ _)
    · exact ih _

lemma G4.sub_maskFoldGo_mem (keep : Vec64 (Vec64 G4)) (S : Vec64 Bool) (j a : Nat) (cur : G4)
    {a0 : Nat} (ha0 : a0 < a) (hS : S.get a0 = true) (hne : a0 ≠ j) :
    G4.sub (maskFoldGo keep S j a cur) ((keep.get a0).get j) := by
  induction a generalizing cur with
  | zero => omega
  | succ a' ih =>
    simp only [maskFoldGo]
    rcases (by omega : a0 = a' ∨ a0 < a') with rfl | hlt
    · have hcond : (S.get a0 && a0 != j) = true := by simp [hS, hne]
      rw [if_pos hcond]
      exact G4.sub_trans (G4.sub_maskFoldGo_base _ _ _ _ _) (G4.and_sub_right _ _)
    · split_ifs
      · exact ih _ hlt
      · exact ih _ hlt

lemma G4.sub_maskAt_base {nF : Nat} (keep : Vec64 (Vec64 G4)) (st0 : Vec64 StEntry) (S : Vec64 Bool) (j : Nat) :
    G4.sub (maskAt nF keep st0 S j) (st0.get j).toG4 :=
  G4.sub_maskFoldGo_base keep S j nF (st0.get j).toG4

lemma G4.sub_maskAt_mem {nF : Nat} (keep : Vec64 (Vec64 G4)) (st0 : Vec64 StEntry) (S : Vec64 Bool) (j : Nat)
    {a0 : Nat} (ha0 : a0 < nF) (hS : S.get a0 = true) (hne : a0 ≠ j) :
    G4.sub (maskAt nF keep st0 S j) ((keep.get a0).get j) :=
  G4.sub_maskFoldGo_mem keep S j nF (st0.get j).toG4 ha0 hS hne

structure ValidF (nF : Nat) (miss : List (Vec64 Bool)) (keep : Vec64 (Vec64 G4))
    (st0 : Vec64 StEntry) (F : Vec64 Bool) : Prop where
  dom : ∀ i, nF ≤ i → i < 64 → F.get i = false
  zero : F.get 0 = true
  card : B64.count F = 21
  missHit : ∀ mm ∈ miss, ∃ i < nF, mm.get i = true ∧ F.get i = true
  vcGe : ∀ j < nF, F.get j = true → ∀ g : G4, G4.sub (maskAt nF keep st0 F j) g → 18 ≤ g.vcSum

structure StateInv (nF : Nat) (keep : Vec64 (Vec64 G4)) (st0 : Vec64 StEntry)
    (F alive anchors : Vec64 Bool) (st : Vec64 StEntry) : Prop where
  aliveDom : ∀ i, nF ≤ i → i < 64 → alive.get i = false
  ancDom : ∀ i, nF ≤ i → i < 64 → anchors.get i = false
  subAlive : ∀ i < 64, F.get i = true → alive.get i = true
  subAnc : ∀ i < 64, anchors.get i = true → F.get i = true
  stInv : ∀ j < nF, alive.get j = true →
    G4.sub (maskAt nF keep st0 F j) (st.get j).toG4 ∧ (st.get j).wf

lemma rootStateInv {nF : Nat} (hnF : nF ≤ 64) (hnF0 : 0 < nF)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    (hst0 : ∀ j < nF, (st0.get j).wf)
    {F : Vec64 Bool} (hF : ValidF nF miss keep st0 F) :
    StateInv nF keep st0 F (mkAllTrue nF) (false64.set 0 true) st0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi h64
    rw [mkAllTrue_get nF hnF h64]; simp [show ¬(i < nF) by omega]
  · intro i hi h64
    rw [Vec64.get_set_ne _ (by omega) h64 (by omega), false64_get]
  · intro i hi hFi
    have hlt : i < nF := by
      by_contra hge
      have := hF.dom i (by omega) hi
      simp [hFi] at this
    rw [mkAllTrue_get nF hnF hi]; simp [hlt]
  · intro i hi hai
    by_cases h0 : i = 0
    · subst h0; exact hF.zero
    · rw [Vec64.get_set_ne _ (by omega) hi h0, false64_get] at hai
      simp at hai
  · intro j hj _
    exact ⟨G4.sub_maskAt_base keep st0 F j, hst0 j hj⟩

lemma applyAnchor_sound {nF : Nat} (hnF : nF ≤ 64)
    {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F alive anc : Vec64 Bool} {st : Vec64 StEntry}
    (hs : StateInv nF keep st0 F alive anc st)
    {a : Nat} (ha : a < nF) (hFa : F.get a = true) :
    StateInv nF keep st0 F alive (anc.set a true) (applyAnchor nF a alive (keep.get a) st) := by
  refine ⟨hs.aliveDom, ?_, hs.subAlive, ?_, ?_⟩
  · intro i hi h64
    rw [Vec64.get_set_ne _ (by omega) h64 (by omega)]
    exact hs.ancDom i hi h64
  · intro i hi hai
    by_cases hia : i = a
    · subst hia; exact hFa
    · rw [Vec64.get_set_ne _ (by omega) hi hia] at hai
      exact hs.subAnc i hi hai
  · have key : ∀ fi cur, fi ≤ nF →
        (∀ j < nF, alive.get j = true → G4.sub (maskAt nF keep st0 F j) (cur.get j).toG4 ∧ (cur.get j).wf) →
        ∀ j < nF, alive.get j = true →
          G4.sub (maskAt nF keep st0 F j) ((applyAnchor.go a alive (keep.get a) fi cur).get j).toG4 ∧
          ((applyAnchor.go a alive (keep.get a) fi cur).get j).wf := by
      intro fi cur hfi hcur
      induction fi generalizing cur with
      | zero => exact hcur
      | succ fi' ih =>
        simp only [applyAnchor.go]
        apply ih _ (by omega)
        intro j hj haj
        by_cases hjf : j = fi'
        · subst hjf
          split_ifs with hcond
          · rw [Vec64.get_set_same _ (by omega)]
            have hprev := hcur j hj haj
            have hne : a ≠ j := by
              simp only [Bool.and_eq_true, bne_iff_ne] at hcond
              exact hcond.2.symm
            refine ⟨?_, StEntry.apply_wf hprev.2 _⟩
            rw [StEntry.apply_toG4]
            exact G4.sub_and hprev.1 (G4.sub_maskAt_mem keep st0 F j ha hFa hne)
          · exact hcur j hj haj
        · split_ifs
          · rw [Vec64.get_set_ne _ (by omega) (by omega) hjf]
            exact hcur j hj haj
          · exact hcur j hj haj
    exact key nF st (le_refl nF) hs.stInv

lemma applyMany_sound {nF : Nat} (hnF : nF ≤ 64)
    {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F bits alive anc : Vec64 Bool} {st : Vec64 StEntry}
    (hs : StateInv nF keep st0 F alive anc st)
    (hbits : ∀ a < nF, bits.get a = true → F.get a = true) :
    StateInv nF keep st0 F alive anc (applyMany nF bits alive keep st) := by
  refine ⟨hs.aliveDom, hs.ancDom, hs.subAlive, hs.subAnc, ?_⟩
  have hcol : ∀ fi acc, fi ≤ nF →
      (∀ p ∈ acc, p.1 < nF ∧ F.get p.1 = true ∧ p.2 = keep.get p.1) →
      ∀ p ∈ applyMany.collect bits keep fi acc, p.1 < nF ∧ F.get p.1 = true ∧ p.2 = keep.get p.1 := by
    intro fi acc hfi hacc
    induction fi generalizing acc with
    | zero => exact hacc
    | succ fi' ih =>
      simp only [applyMany.collect]
      split_ifs with hb
      · apply ih _ (by omega)
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨by omega, hbits fi' (by omega) hb, rfl⟩
        · exact hacc p hp'
      · exact ih acc (by omega) hacc
  have hancs := hcol nF [] (le_refl nF) (by intro p hp; simp at hp)
  have hfold : ∀ (ls : List (Nat × Vec64 G4)) (fj : Nat) (init : G4),
      (∀ p ∈ ls, p.1 < nF ∧ F.get p.1 = true ∧ p.2 = keep.get p.1) →
      G4.sub (maskAt nF keep st0 F fj) init →
      G4.sub (maskAt nF keep st0 F fj)
        (ls.foldl (fun (g : G4) (ak : Nat × Vec64 G4) =>
          if ak.1 != fj then G4.and g (ak.2.get fj) else g) init) := by
    intro ls fj init hls hinit
    induction ls generalizing init with
    | nil => exact hinit
    | cons ak rest ih =>
      simp only [List.foldl_cons]
      have hak := hls ak List.mem_cons_self
      have hrest : ∀ p ∈ rest, p.1 < nF ∧ F.get p.1 = true ∧ p.2 = keep.get p.1 :=
        fun p hp => hls p (List.mem_cons_of_mem _ hp)
      apply ih _ hrest
      split_ifs with hne
      · have hne' : ak.1 ≠ fj := by simpa [bne_iff_ne] using hne
        rw [hak.2.2]
        exact G4.sub_and hinit (G4.sub_maskAt_mem keep st0 F fj hak.1 hak.2.1 hne')
      · exact hinit
  have key : ∀ fj cur, fj ≤ nF →
      (∀ j < nF, alive.get j = true → G4.sub (maskAt nF keep st0 F j) (cur.get j).toG4 ∧ (cur.get j).wf) →
      ∀ j < nF, alive.get j = true →
        G4.sub (maskAt nF keep st0 F j) ((applyMany.go alive (applyMany.collect bits keep nF []) fj cur).get j).toG4 ∧
        ((applyMany.go alive (applyMany.collect bits keep nF []) fj cur).get j).wf := by
    intro fj cur hfj hcur
    induction fj generalizing cur with
    | zero => exact hcur
    | succ fj' ih =>
      simp only [applyMany.go]
      split_ifs with hal
      · apply ih _ (by omega)
        intro j hj haj
        by_cases hjf : j = fj'
        · subst hjf
          rw [Vec64.get_set_same _ (by omega)]
          have hprev := hcur j hj haj
          refine ⟨?_, StEntry.apply_wf hprev.2 _⟩
          rw [StEntry.apply_toG4]
          exact G4.sub_and hprev.1 (hfold _ j ⟨(cur.get j).g0, (cur.get j).g1, (cur.get j).g2, (cur.get j).g3⟩ hancs hprev.1)
        · rw [Vec64.get_set_ne _ (by omega) (by omega) hjf]
          exact hcur j hj haj
      · exact ih cur (by omega) hcur
  exact key nF st (le_refl nF) hs.stInv

lemma mkStateFromAnc_sound {nF : Nat} (hnF : nF ≤ 64) (hnF0 : 0 < nF)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    (hst0 : ∀ j < nF, (st0.get j).wf)
    {F : Vec64 Bool} (hF : ValidF nF miss keep st0 F)
    {expAp expAnc : Vec64 Bool}
    (hapDom : ∀ i, nF ≤ i → i < 64 → expAp.get i = false)
    (hancDom : ∀ i, nF ≤ i → i < 64 → expAnc.get i = false)
    (hsub1 : ∀ i < 64, F.get i = true → expAp.get i = true)
    (hsub2 : ∀ i < 64, expAnc.get i = true → F.get i = true) :
    StateInv nF keep st0 F expAp expAnc (mkStateFromAnc nF keep st0 expAp expAnc) := by
  have hbase : StateInv nF keep st0 F expAp (false64.set 0 true) st0 := by
    refine ⟨hapDom, ?_, hsub1, ?_, ?_⟩
    · intro i hi h64; rw [Vec64.get_set_ne _ (by omega) h64 (by omega), false64_get]
    · intro i hi hai
      by_cases h0 : i = 0
      · subst h0; exact hF.zero
      · rw [Vec64.get_set_ne _ (by omega) hi h0, false64_get] at hai; simp at hai
    · intro j hj _; exact ⟨G4.sub_maskAt_base keep st0 F j, hst0 j hj⟩
  have hmany := applyMany_sound hnF hbase (bits := expAnc.set 0 false) (fun a ha hbit => by
    by_cases h0 : a = 0
    · subst h0; rw [Vec64.get_set_same _ (by omega)] at hbit; simp at hbit
    · rw [Vec64.get_set_ne _ (by omega) (by omega) h0] at hbit
      exact hsub2 a (by omega) hbit)
  exact ⟨hapDom, hancDom, hsub1, hsub2, fun j hj hal => hmany.stInv j hj hal⟩

lemma checkAncAndFilter_none_contra {nF : Nat} (hnF : nF ≤ 64)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F alive anc : Vec64 Bool} {st : Vec64 StEntry}
    (hF : ValidF nF miss keep st0 F) (hs : StateInv nF keep st0 F alive anc st)
    (hnone : checkAncAndFilter nF alive anc st = none) : False := by
  have key : ∀ fi ap, fi ≤ nF →
      checkAncAndFilter.go alive anc st fi ap = none → False := by
    intro fi ap hfi hgo
    induction fi generalizing ap with
    | zero => simp [checkAncAndFilter.go] at hgo
    | succ fi' ih =>
      simp only [checkAncAndFilter.go] at hgo
      split_ifs at hgo with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hFfi : F.get fi' = true := hs.subAnc fi' (by omega) hcond.1
        have hal : alive.get fi' = true := hs.subAlive fi' (by omega) hFfi
        have ⟨hsub, hwf⟩ := hs.stInv fi' (by omega) hal
        have hvc := hF.vcGe fi' (by omega) hFfi _ hsub
        rw [hwf.2.2.2.2, hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1] at hcond
        have hvc' : 18 ≤ (st.get fi').g0.vc + (st.get fi').g1.vc + (st.get fi').g2.vc + (st.get fi').g3.vc := hvc
        omega
      · exact ih _ (by omega) hgo
      · exact ih _ (by omega) hgo
  exact key nF false64 (le_refl nF) hnone

lemma checkAncAndFilter_some {nF : Nat} (hnF : nF ≤ 64)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F alive anc ap : Vec64 Bool} {st : Vec64 StEntry}
    (hF : ValidF nF miss keep st0 F) (hs : StateInv nF keep st0 F alive anc st)
    (hsome : checkAncAndFilter nF alive anc st = some ap) :
    StateInv nF keep st0 F ap anc st := by
  have key : ∀ fi acc res, fi ≤ nF →
      checkAncAndFilter.go alive anc st fi acc = some res →
      ∀ i < 64, res.get i = true ↔
        ((i < fi ∧ alive.get i = true ∧ (st.get i).sum ≥ 18) ∨ acc.get i = true) := by
    intro fi acc res hfi hgo i hi
    induction fi generalizing acc with
    | zero =>
      simp only [checkAncAndFilter.go, Option.some.injEq] at hgo
      subst hgo; simp
    | succ fi' ih =>
      simp only [checkAncAndFilter.go] at hgo
      split_ifs at hgo with hanc hcond
      · rw [ih _ (by omega) hgo]
        by_cases hif : i = fi'
        · subst hif
          rw [Vec64.get_set_same _ (by omega)]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          constructor
          · intro _; left; exact ⟨by omega, hcond.1, hcond.2⟩
          · intro _; right; rfl
        · rw [Vec64.get_set_ne _ (by omega) hi hif]
          constructor
          · rintro (⟨hlt, h1, h2⟩ | hacc)
            · left; exact ⟨by omega, h1, h2⟩
            · right; exact hacc
          · rintro (⟨hlt, h1, h2⟩ | hacc)
            · left; exact ⟨by omega, h1, h2⟩
            · right; exact hacc
      · rw [ih acc (by omega) hgo]
        constructor
        · rintro (⟨hlt, h1, h2⟩ | hacc)
          · left; exact ⟨by omega, h1, h2⟩
          · right; exact hacc
        · rintro (⟨hlt, h1, h2⟩ | hacc)
          · rcases (by omega : i = fi' ∨ i < fi') with rfl | hlt'
            · simp [h1, h2] at hcond
            · left; exact ⟨hlt', h1, h2⟩
          · right; exact hacc
  have hiff := key nF false64 ap (le_refl nF) hsome
  refine ⟨?_, hs.ancDom, ?_, hs.subAnc, ?_⟩
  · intro i hi h64
    cases hap : ap.get i
    · rfl
    · rw [hiff i h64] at hap
      rcases hap with ⟨hlt, _⟩ | hfalse
      · omega
      · rw [false64_get] at hfalse; simp at hfalse
  · intro i hi hFi
    have hlt : i < nF := by by_contra hge; have := hF.dom i (by omega) hi; simp [hFi] at this
    have hal := hs.subAlive i hi hFi
    have ⟨hsub, hwf⟩ := hs.stInv i hlt hal
    have hvc := hF.vcGe i hlt hFi _ hsub
    have hsum : (st.get i).sum ≥ 18 := by
      rw [hwf.2.2.2.2, hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1]; exact hvc
    exact (hiff i hi).mpr (Or.inl ⟨hlt, hal, hsum⟩)
  · intro j hj hapj
    have ⟨_, hal, _⟩ := ((hiff j (by omega)).mp hapj).resolve_right (by rw [false64_get]; simp)
    exact hs.stInv j hj hal

lemma stepMiss_sound {nF : Nat} (hnF : nF ≤ 64)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F alive anc : Vec64 Bool} {st : Vec64 StEntry}
    (hF : ValidF nF miss keep st0 F) (hs : StateInv nF keep st0 F alive anc st) :
    (stepMiss miss alive anc = none → False) ∧
    (∀ added, stepMiss miss alive anc = some added → ∀ i < 64, added.get i = true → F.get i = true) := by
  have key : ∀ ms acc, (∀ mm ∈ ms, mm ∈ miss) →
      (∀ i < 64, acc.get i = true → F.get i = true) →
      (stepMiss.go alive anc ms acc = none → False) ∧
      (∀ added, stepMiss.go alive anc ms acc = some added → ∀ i < 64, added.get i = true → F.get i = true) := by
    intro ms acc hms hacc
    induction ms generalizing acc with
    | nil =>
      refine ⟨fun h => by simp [stepMiss.go] at h, fun added hsome i hi had => ?_⟩
      simp only [stepMiss.go, Option.some.injEq] at hsome
      subst hsome; exact hacc i hi had
    | cons mm rest ih =>
      have hmm : mm ∈ miss := hms mm List.mem_cons_self
      have hrest : ∀ m ∈ rest, m ∈ miss := fun m hm => hms m (List.mem_cons_of_mem _ hm)
      obtain ⟨iw, hiw_lt, hiw_mm, hiw_F⟩ := hF.missHit mm hmm
      have hiw_al : alive.get iw = true := hs.subAlive iw (by omega) hiw_F
      have hmc_iw : (B64.and mm alive).get iw = true := by
        rw [B64.and_get _ _ (by omega)]; simp [hiw_mm, hiw_al]
      have hcnt_pos : 1 ≤ B64.count (B64.and mm alive) := by
        rw [B64.count_eq_sum]
        have hmem : iw ∈ Finset.range 64 := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun i => if (B64.and mm alive).get i then 1 else 0)
          (fun _ _ => by omega) hmem
        simpa [hmc_iw] using hle
      simp only [stepMiss.go]
      have hcnt_ne : (B64.count (B64.and mm alive) == 0) = false := by
        simp [Nat.ne_of_gt hcnt_pos]
      rw [if_neg (by simp [hcnt_ne])]
      apply ih _ hrest
      intro i hi had
      split_ifs at had with hcond
      · rw [B64.or_get _ _ hi, Bool.or_eq_true] at had
        rcases had with had0 | hmc_i
        · exact hacc i hi had0
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have heq : i = iw := by
            by_contra hne
            have hcnt := hcond.2
            rw [B64.count_eq_sum] at hcnt
            have hpair : ({i, iw} : Finset Nat) ⊆ Finset.range 64 := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_range.mpr hi
              · exact Finset.mem_range.mpr (by omega)
            have hsum := Finset.sum_le_sum_of_subset (f := fun k => if (B64.and mm alive).get k then 1 else 0) hpair
            have h2 : (∑ k ∈ ({i, iw} : Finset Nat), if (B64.and mm alive).get k then 1 else 0) = 2 := by
              rw [Finset.sum_pair hne, hmc_i, hmc_iw]; rfl
            omega
          subst heq; exact hiw_F
      · exact hacc i hi had
  exact key miss false64 (fun _ h => h) (fun i _ h => by rw [false64_get] at h; simp at h)

lemma propagateNoProbe_sound {nF fuel : Nat} (hnF : nF ≤ 64)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F alive anc : Vec64 Bool} {st : Vec64 StEntry}
    (hF : ValidF nF miss keep st0 F) (hs : StateInv nF keep st0 F alive anc st) :
    (propagateNoProbe nF fuel miss keep alive anc st = none → False) ∧
    (∀ ap anc' st', propagateNoProbe nF fuel miss keep alive anc st = some (ap, anc', st') →
      StateInv nF keep st0 F ap anc' st') := by
  induction fuel generalizing alive anc st with
  | zero =>
    simp only [propagateNoProbe]
    exact ⟨fun h => by simp at h, fun ap anc' st' h => by
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact hs⟩
  | succ fuel' ih =>
    simp only [propagateNoProbe]
    cases hcaf : checkAncAndFilter nF alive anc st with
    | none =>
      exact ⟨fun _ => checkAncAndFilter_none_contra hnF hF hs hcaf, fun _ _ _ h => by simp at h⟩
    | some ap =>
      have hap_inv := checkAncAndFilter_some hnF hF hs hcaf
      have hna_ge : 21 ≤ B64.count ap := by
        rw [← hF.card]; exact B64.count_le_of_sub hap_inv.subAlive
      have hnanc_le : B64.count anc ≤ 21 := by
        rw [← hF.card]; exact B64.count_le_of_sub hap_inv.subAnc
      have hbad : (decide (B64.count ap < 21) || decide (B64.count anc > 21)) = false := by
        simp [show ¬(B64.count ap < 21) by omega, show ¬(B64.count anc > 21) by omega]
      dsimp only
      rw [if_neg (by simp [hbad])]
      have hsm := stepMiss_sound hnF hF hap_inv
      cases hsm_res : stepMiss miss ap anc with
      | none =>
        exact ⟨fun _ => hsm.1 hsm_res, fun _ _ _ h => by simp at h⟩
      | some added0 =>
        have hadded0 : ∀ i < 64, added0.get i = true → F.get i = true := hsm.2 added0 hsm_res
        let added := if B64.count ap == 21 && B64.count anc < 21 then B64.or added0 (B64.andNot ap anc) else added0
        have hadded : ∀ i < 64, added.get i = true → F.get i = true := by
          intro i hi had
          dsimp only [added] at had
          split_ifs at had with h21
          · rw [B64.or_get _ _ hi, Bool.or_eq_true] at had
            rcases had with had0 | hand
            · exact hadded0 i hi had0
            · rw [B64.andNot_get _ _ hi, Bool.and_eq_true] at hand
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h21
              have heq := B64.eq_of_sub_count hap_inv.subAlive (by rw [hF.card, h21.1]) i hi
              rw [heq]; exact hand.1
          · exact hadded0 i hi had
        dsimp only
        by_cases hany : B64.any added = true
        · have hany' : B64.any (if (B64.count ap == 21 && decide (B64.count anc < 21)) = true then B64.or added0 (B64.andNot ap anc) else added0) = true := hany
          rw [if_pos hany']
          have hmany := applyMany_sound hnF hap_inv (fun a ha => hadded a (by omega))
          have hanc_next : StateInv nF keep st0 F ap (B64.or anc added) (applyMany nF added ap keep st) := by
            refine ⟨hmany.aliveDom, ?_, hmany.subAlive, ?_, hmany.stInv⟩
            · intro i hi h64
              rw [B64.or_get _ _ h64]
              have ha1 := hmany.ancDom i hi h64
              have ha2 : added.get i = false := by
                cases had : added.get i
                · rfl
                · exfalso; have hFi := hadded i h64 had; have := hF.dom i hi h64; simp [hFi] at this
              simp [ha1, ha2]
            · intro i hi hor
              rw [B64.or_get _ _ hi, Bool.or_eq_true] at hor
              rcases hor with ha1 | ha2
              · exact hmany.subAnc i hi ha1
              · exact hadded i hi ha2
          exact ih hanc_next
        · have hanyf : B64.any (if (B64.count ap == 21 && decide (B64.count anc < 21)) = true then B64.or added0 (B64.andNot ap anc) else added0) = false :=
            Bool.eq_false_iff.mpr hany
          have hif_neg : ¬(B64.any (if (B64.count ap == 21 && decide (B64.count anc < 21)) = true then B64.or added0 (B64.andNot ap anc) else added0) = true) := by
            rw [hanyf]; decide
          rw [if_neg hif_neg]
          by_cases h21 : B64.count anc = 21
          · rw [if_pos (by simp [h21])]
            by_cases hm : miss.any (fun mm => B64.anyAndZero mm anc) = true
            · exfalso
              simp only [List.any_eq_true] at hm
              obtain ⟨mm, hmm, hzero⟩ := hm
              obtain ⟨iw, hiw_lt, hiw_mm, hiw_F⟩ := hF.missHit mm hmm
              have heq := B64.eq_of_sub_count hap_inv.subAnc (by rw [h21, hF.card]) iw (by omega)
              have hzero' := (B64.anyAndZero_iff mm anc).mp hzero iw (by omega)
              rw [heq, hiw_mm, hiw_F] at hzero'; simp at hzero'
            · have hmf : miss.any (fun mm => B64.anyAndZero mm anc) = false := Bool.eq_false_iff.mpr hm
              rw [if_neg (by simp [hmf])]
              exact ⟨fun h => by simp at h, fun ap' anc' st' h => by
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩; exact hap_inv⟩
          · rw [if_neg (by simp [h21])]
            exact ⟨fun h => by simp at h, fun ap' anc' st' h => by
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩; exact hap_inv⟩

private lemma prefix_sum_le_probeUSOk {nF cand : Nat} (hnF : nF ≤ 64)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F alive anc : Vec64 Bool} {st : Vec64 StEntry}
    (hF : ValidF nF miss keep st0 F) (hs : StateInv nF keep st0 F alive anc st)
    (hFc : F.get cand = true) (hcand : cand < nF) :
    ∀ fi cnt, fi ≤ nF →
      probeUSOk.go cand alive anc (keep.get cand) st fi cnt = true →
      (∑ i ∈ Finset.range fi, if F.get i then 1 else 0) + cnt < 21 := by
  intro fi cnt hfi hgo
  induction fi generalizing cnt with
  | zero => simpa [probeUSOk.go] using hgo
  | succ fi' ih =>
    simp only [probeUSOk.go] at hgo
    rw [Finset.sum_range_succ]
    by_cases hFfi : F.get fi' = true
    · have hal : alive.get fi' = true := hs.subAlive fi' (by omega) hFfi
      rw [if_pos hal] at hgo
      by_cases h1 : (anc.get fi' || (fi' == cand)) = true
      · rw [if_pos h1] at hgo
        have ih' := ih (cnt + 1) (by omega) hgo
        simp only [hFfi, ↓reduceIte]; omega
      · have h1f : (anc.get fi' || (fi' == cand)) = false := Bool.eq_false_iff.mpr h1
        rw [if_neg (by simp [h1f])] at hgo
        have hne : cand ≠ fi' := by intro h; subst h; simp at h1f
        have ⟨hsub, hwf⟩ := hs.stInv fi' (by omega) hal
        have hsub' := G4.sub_and hsub (G4.sub_maskAt_mem keep st0 F fi' hcand hFc hne)
        have hvc := hF.vcGe fi' (by omega) hFfi _ hsub'
        rw [← StEntry.applyVc_eq hwf] at hvc
        rw [if_pos (by simp [hvc])] at hgo
        have ih' := ih (cnt + 1) (by omega) hgo
        simp only [hFfi, ↓reduceIte]; omega
    · have hFfif : F.get fi' = false := Bool.eq_false_iff.mpr hFfi
      simp only [hFfif, Bool.false_eq_true, ↓reduceIte, add_zero]
      split_ifs at hgo
      · have := ih (cnt + 1) (by omega) hgo; omega
      · have := ih (cnt + 1) (by omega) hgo; omega
      · exact ih cnt (by omega) hgo
      · exact ih cnt (by omega) hgo

private lemma count_range_eq_B64 {nF : Nat} (hnF : nF ≤ 64) {F : Vec64 Bool}
    (hdom : ∀ i, nF ≤ i → i < 64 → F.get i = false) :
    (∑ i ∈ Finset.range nF, if F.get i then 1 else 0) = B64.count F := by
  rw [B64.count_eq_sum]
  have hsplit : Finset.range 64 = Finset.range nF ∪ (Finset.range 64 \ Finset.range nF) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_sdiff]; omega
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
  have hzero : ∑ x ∈ Finset.range 64 \ Finset.range nF, (if F.get x then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_range] at hx
    simp [hdom x (by omega) hx.1]
  omega

private lemma stateInv_drop_false {nF : Nat} (hnF : nF ≤ 64)
    {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F ap anc : Vec64 Bool} {st' : Vec64 StEntry}
    (hs' : StateInv nF keep st0 F ap anc st') {cand : Nat} (hcand : cand < nF) (hFc : F.get cand = false) :
    StateInv nF keep st0 F (ap.set cand false) anc st' := by
  refine ⟨fun i hi h64 => ?_, hs'.ancDom, fun i hi hFi => ?_, hs'.subAnc, fun j hj halj => ?_⟩
  · by_cases hic : i = cand
    · subst hic; rw [Vec64.get_set_same _ (by omega)]
    · rw [Vec64.get_set_ne _ (by omega) h64 hic]; exact hs'.aliveDom i hi h64
  · have hne : i ≠ cand := fun h => by subst h; simp [hFc] at hFi
    rw [Vec64.get_set_ne _ (by omega) hi hne]; exact hs'.subAlive i hi hFi
  · by_cases hjc : j = cand
    · subst hjc; rw [Vec64.get_set_same _ (by omega)] at halj; simp at halj
    · rw [Vec64.get_set_ne _ (by omega) (by omega) hjc] at halj; exact hs'.stInv j hj halj

mutual
theorem walkGTree_sound {apAnc : List (Vec64 Bool × Vec64 Bool)} {kMax : Nat}
    {nF : Nat} (hnF : nF ≤ 64)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F : Vec64 Bool} (hF : ValidF nF miss keep st0 F)
    (hok : ∀ k (hk : k < kMax) (hkl : k < apAnc.length),
      let expAp := (apAnc[k]).1
      let expAnc := (apAnc[k]).2
      (∀ i, nF ≤ i → i < 64 → expAp.get i = false) →
      (∀ i, nF ≤ i → i < 64 → expAnc.get i = false) →
      (∀ i < 64, F.get i = true → expAp.get i = true) →
      (∀ i < 64, expAnc.get i = true → F.get i = true) → False)
    (node : GTree) (hcm : cutsMatch apAnc kMax node = true)
    (alive anc : Vec64 Bool) (st : Vec64 StEntry)
    (hs : StateInv nF keep st0 F alive anc st)
    (hw : walkGTree (fun j => decide (j < kMax)) nF miss keep node alive anc st = true) : False := by
  have hp := propagateNoProbe_sound (fuel := 64) hnF hF hs
  rw [walkGTree] at hw
  cases hpr : propagateNoProbe nF 64 miss keep alive anc st with
  | none => exact hp.1 hpr
  | some p =>
    rcases p with ⟨ap, anc', st'⟩
    rw [hpr] at hw
    have hs' := hp.2 ap anc' st' hpr
    cases node with
    | leaf => simp at hw
    | cut k expAp expAnc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      have hk := hw.1.1
      have hap_eq := B64.beqBool_eq hw.1.2
      have hanc_eq := B64.beqBool_eq hw.2
      simp only [cutsMatch] at hcm
      split_ifs at hcm
      · cases hget : apAnc[k]? with
        | none => simp [hget] at hcm
        | some pr =>
          rw [hget] at hcm
          simp only [Bool.and_eq_true] at hcm
          have hkl : k < apAnc.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          have hpr_eq : apAnc[k] = pr := by
            have := List.getElem?_eq_getElem hkl
            rw [this] at hget; exact Option.some.inj hget
          have h1 := B64.beqBool_eq hcm.1
          have h2 := B64.beqBool_eq hcm.2
          have hap_pr : ap = (apAnc[k]).1 := by rw [hap_eq, h1, hpr_eq]
          have hanc_pr : anc' = (apAnc[k]).2 := by rw [hanc_eq, h2, hpr_eq]
          rw [hap_pr, hanc_pr] at hs'
          exact hok k hk hkl hs'.aliveDom hs'.ancDom hs'.subAlive hs'.subAnc
    | pua cand a rest =>
      simp only [cutsMatch] at hcm
      dsimp only at hw
      split_ifs at hw with _ _ hok_ua
      · exact walkGTree_sound hnF hF hok rest hcm ap anc' st' hs' hw
      · have hcand : cand < nF := by omega
        have hF_cand : F.get cand = false := by
          by_cases hFc : F.get cand = true
          · exfalso
            simp only [probeUAOk, Bool.and_eq_true, decide_eq_true_eq] at hok_ua
            have ha_lt := hok_ua.1.1
            have ha_anc := hok_ua.1.2
            have hFa := hs'.subAnc a (by omega) ha_anc
            have hanc_cand_f : anc'.get cand = false := by
              cases h : anc'.get cand
              · rfl
              · simp [h] at *
            have hne : cand ≠ a := by intro h; subst h; simp [ha_anc] at hanc_cand_f
            have hal_a := hs'.subAlive a (by omega) hFa
            have ⟨hsub, hwf⟩ := hs'.stInv a ha_lt hal_a
            have hsub' := G4.sub_and hsub (G4.sub_maskAt_mem keep st0 F a hcand hFc hne)
            have hvc := hF.vcGe a ha_lt hFa _ hsub'
            rw [← StEntry.applyVc_eq hwf] at hvc
            omega
          · exact Bool.eq_false_iff.mpr hFc
        exact walkGTree_sound hnF hF hok rest hcm (ap.set cand false) anc' st' (stateInv_drop_false hnF hs' hcand hF_cand) hw
    | pus cand rest =>
      simp only [cutsMatch] at hcm
      dsimp only at hw
      split_ifs at hw with _ _ hok_us
      · exact walkGTree_sound hnF hF hok rest hcm ap anc' st' hs' hw
      · have hcand : cand < nF := by omega
        have hF_cand : F.get cand = false := by
          by_cases hFc : F.get cand = true
          · exfalso
            have hlt := prefix_sum_le_probeUSOk hnF hF hs' hFc hcand nF 0 (le_refl nF) hok_us
            rw [count_range_eq_B64 hnF hF.dom, hF.card] at hlt
            omega
          · exact Bool.eq_false_iff.mpr hFc
        exact walkGTree_sound hnF hF hok rest hcm (ap.set cand false) anc' st' (stateInv_drop_false hnF hs' hcand hF_cand) hw
    | puc cand col rest =>
      simp only [cutsMatch] at hcm
      dsimp only at hw
      split_ifs at hw with hbad _ hok_uc
      · exact walkGTree_sound hnF hF hok rest hcm ap anc' st' hs' hw
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        have hcand : cand < nF := hbad.1
        have hcol : col < miss.length := hbad.2
        have hF_cand : F.get cand = false := by
          by_cases hFc : F.get cand = true
          · exfalso
            obtain ⟨iw, hiw_lt, hiw_mm, hiw_F⟩ := hF.missHit (miss[col]) (List.getElem_mem hcol)
            have hiw_al := hs'.subAlive iw (by omega) hiw_F
            have hbang : miss[col]! = miss[col] := by simp [hcol]
            rw [hbang] at hok_uc
            have key_uc : ∀ fi, fi ≤ nF →
                probeUCOk.go cand (miss[col]) ap anc' (keep.get cand) st' fi = true →
                ∀ i < fi, (miss[col]).get i = true → ap.get i = true →
                  i ≠ cand ∧ ¬((st'.get i).applyVc ((keep.get cand).get i) ≥ 18) := by
              intro fi hfi hgo i hi hmm_i hap_i
              induction fi with
              | zero => omega
              | succ fi' ih =>
                simp only [probeUCOk.go] at hgo
                rcases (by omega : i = fi' ∨ i < fi') with rfl | hlt
                · have hcond : ((miss[col]).get i && ap.get i) = true := by simp [hmm_i, hap_i]
                  rw [if_pos hcond] at hgo
                  split_ifs at hgo with h1 h2
                  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
                  exact ⟨h1.2, h2⟩
                · split_ifs at hgo
                  · exact ih (by omega) hgo hlt
                  · exact ih (by omega) hgo hlt
            obtain ⟨hne_c, hlt18⟩ := key_uc nF (le_refl nF) hok_uc iw hiw_lt hiw_mm hiw_al
            have ⟨hsub, hwf⟩ := hs'.stInv iw hiw_lt hiw_al
            have hsub' := G4.sub_and hsub (G4.sub_maskAt_mem keep st0 F iw hcand hFc hne_c.symm)
            have hvc := hF.vcGe iw hiw_lt hiw_F _ hsub'
            rw [← StEntry.applyVc_eq hwf] at hvc
            exact hlt18 hvc
          · exact Bool.eq_false_iff.mpr hFc
        exact walkGTree_sound hnF hF hok rest hcm (ap.set cand false) anc' st' (stateInv_drop_false hnF hs' hcand hF_cand) hw
    | pu21 cand col rest =>
      simp only [cutsMatch] at hcm
      dsimp only at hw
      split_ifs at hw with hbad _ hok_u21
      · exact walkGTree_sound hnF hF hok rest hcm ap anc' st' hs' hw
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        have hcand : cand < nF := hbad.1
        have hcol : col < miss.length := hbad.2
        have hF_cand : F.get cand = false := by
          by_cases hFc : F.get cand = true
          · exfalso
            simp only [Bool.and_eq_true, beq_iff_eq] at hok_u21
            have hcnt21 := hok_u21.1
            have hzero := hok_u21.2
            have hsub_anc' : ∀ i < 64, (anc'.set cand true).get i = true → F.get i = true := by
              intro i hi hai
              by_cases hic : i = cand
              · subst hic; exact hFc
              · rw [Vec64.get_set_ne _ (by omega) hi hic] at hai; exact hs'.subAnc i hi hai
            have heq := B64.eq_of_sub_count hsub_anc' (by rw [hcnt21, hF.card])
            obtain ⟨iw, hiw_lt, hiw_mm, hiw_F⟩ := hF.missHit (miss[col]) (List.getElem_mem hcol)
            have hbang : miss[col]! = miss[col] := by simp [hcol]
            rw [hbang] at hzero
            have hzero' := (B64.anyAndZero_iff (miss[col]) (anc'.set cand true)).mp hzero iw (by omega)
            rw [heq iw (by omega), hiw_mm, hiw_F] at hzero'; simp at hzero'
          · exact Bool.eq_false_iff.mpr hFc
        exact walkGTree_sound hnF hF hok rest hcm (ap.set cand false) anc' st' (stateInv_drop_false hnF hs' hcand hF_cand) hw
    | sp fi chIn chOut =>
      simp only [cutsMatch, Bool.and_eq_true] at hcm
      dsimp only at hw
      split_ifs at hw with _ _ _
      · exact walkGTree_sound hnF hF hok chOut hcm.2 ap anc' st' hs' hw
      · exact walkGTree_sound hnF hF hok chIn hcm.1 ap anc' st' hs' hw
      · have hfi : fi < nF := by omega
        simp only [Bool.and_eq_true] at hw
        by_cases hFfi : F.get fi = true
        · have hs_in := applyAnchor_sound hnF hs' hfi hFfi
          exact walkGTree_sound hnF hF hok chIn hcm.1 ap (anc'.set fi true) (applyAnchor nF fi ap (keep.get fi) st') hs_in hw.1
        · have hFfif : F.get fi = false := Bool.eq_false_iff.mpr hFfi
          exact walkGTree_sound hnF hF hok chOut hcm.2 (ap.set fi false) anc' st' (stateInv_drop_false hnF hs' hfi hFfif) hw.2
    | bc col cands children =>
      simp only [cutsMatch] at hcm
      dsimp only at hw
      split_ifs at hw with hcol _ hcov
      · have hcol' : col < miss.length := by omega
        obtain ⟨iw, hiw_lt, hiw_mm, hiw_F⟩ := hF.missHit (miss[col]) (List.getElem_mem hcol')
        have hbang : miss[col]! = miss[col] := by simp [hcol']
        rw [hbang] at hcov
        have hiw_al := hs'.subAlive iw (by omega) hiw_F
        have hmc : (B64.and (miss[col]) ap).get iw = true := by
          rw [B64.and_get _ _ (by omega)]; simp [hiw_mm, hiw_al]
        have hcov' : ((List.range nF).all (fun i => !((B64.and (miss[col]) ap).get i) || cands.elem i)) = true := by
          cases hc : (List.range nF).all (fun i => !((B64.and (miss[col]) ap).get i) || cands.elem i)
          · exfalso; apply hcov; rw [hc]; rfl
          · rfl
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hcov'
        have hmem_iw : iw ∈ cands := by
          have := hcov' iw hiw_lt
          rcases this with hfalse | helem
          · simp [hmc] at hfalse
          · exact List.mem_of_elem_eq_true helem
        exact walkGTreeList_sound hnF hF hok anc' st' cands children hcm ap hs' ⟨iw, hmem_iw, hiw_lt, hiw_F⟩ hw

theorem walkGTreeList_sound {apAnc : List (Vec64 Bool × Vec64 Bool)} {kMax : Nat}
    {nF : Nat} (hnF : nF ≤ 64)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    {F : Vec64 Bool} (hF : ValidF nF miss keep st0 F)
    (hok : ∀ k (hk : k < kMax) (hkl : k < apAnc.length),
      let expAp := (apAnc[k]).1
      let expAnc := (apAnc[k]).2
      (∀ i, nF ≤ i → i < 64 → expAp.get i = false) →
      (∀ i, nF ≤ i → i < 64 → expAnc.get i = false) →
      (∀ i < 64, F.get i = true → expAp.get i = true) →
      (∀ i < 64, expAnc.get i = true → F.get i = true) → False)
    (anc : Vec64 Bool) (st' : Vec64 StEntry)
    (cands : List Nat) (children : GTreeList)
    (hcm : cutsMatchList apAnc kMax children = true) (curA : Vec64 Bool)
    (hs : StateInv nF keep st0 F curA anc st')
    (hmem : ∃ i ∈ cands, i < nF ∧ F.get i = true)
    (hw : walkGTreeList (fun j => decide (j < kMax)) nF miss keep anc st' cands children curA = true) : False := by
  cases cands with
  | nil => obtain ⟨_, hmem, _⟩ := hmem; simp at hmem
  | cons fi csr =>
    cases children with
    | nil => simp [walkGTreeList] at hw
    | cons ch chsr =>
      simp only [cutsMatchList, Bool.and_eq_true] at hcm
      simp only [walkGTreeList] at hw
      split_ifs at hw with _ hcur hch
      · have hfi : fi < nF := by omega
        by_cases hFfi : F.get fi = true
        · have hs_in := applyAnchor_sound hnF hs hfi hFfi
          exact walkGTree_sound hnF hF hok ch hcm.1 curA (anc.set fi true) (applyAnchor nF fi curA (keep.get fi) st') hs_in hch
        · have hFfif : F.get fi = false := Bool.eq_false_iff.mpr hFfi
          obtain ⟨iw, hmem_iw, hiw_lt, hiw_F⟩ := hmem
          rcases List.mem_cons.mp hmem_iw with rfl | hmem_csr
          · simp [hFfif] at hiw_F
          · exact walkGTreeList_sound hnF hF hok anc st' csr chsr hcm.2 (curA.set fi false)
              (stateInv_drop_false hnF hs hfi hFfif) ⟨iw, hmem_csr, hiw_lt, hiw_F⟩ hw
      · obtain ⟨iw, hmem_iw, hiw_lt, hiw_F⟩ := hmem
        rcases List.mem_cons.mp hmem_iw with rfl | hmem_csr
        · have hal := hs.subAlive iw (by omega) hiw_F
          simp [hal] at hcur
        · exact walkGTreeList_sound hnF hF hok anc st' csr chsr hcm.2 curA hs ⟨iw, hmem_csr, hiw_lt, hiw_F⟩ hw
end

theorem cutChain_sound {nF : Nat} (hnF : nF ≤ 64) (hnF0 : 0 < nF)
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry}
    (hst0 : ∀ j < nF, (st0.get j).wf)
    {F : Vec64 Bool} (hF : ValidF nF miss keep st0 F)
    (specs : List (Vec64 Bool × Vec64 Bool × GTree))
    (root : GTree)
    (hspecs : ∀ k (hk : k < specs.length),
      let s := specs[k]
      cutsMatch (specs.map fun x => (x.1, x.2.1)) k s.2.2 = true ∧
      walkGTree (fun j => decide (j < k)) nF miss keep s.2.2 s.1 s.2.1 (mkStateFromAnc nF keep st0 s.1 s.2.1) = true ∧
      (∀ i, nF ≤ i → i < 64 → s.1.get i = false) ∧
      (∀ i, nF ≤ i → i < 64 → s.2.1.get i = false))
    (hroot_cm : cutsMatch (specs.map fun x => (x.1, x.2.1)) specs.length root = true)
    (hroot_w : walkGTree (fun j => decide (j < specs.length)) nF miss keep root (mkAllTrue nF) (false64.set 0 true) st0 = true) :
    False := by
  let apAnc := specs.map fun x => (x.1, x.2.1)
  have hlen : apAnc.length = specs.length := by simp [apAnc]
  have hind : ∀ bound, bound ≤ specs.length →
      ∀ k (hk : k < bound) (hkl : k < apAnc.length),
      let expAp := (apAnc[k]).1
      let expAnc := (apAnc[k]).2
      (∀ i, nF ≤ i → i < 64 → expAp.get i = false) →
      (∀ i, nF ≤ i → i < 64 → expAnc.get i = false) →
      (∀ i < 64, F.get i = true → expAp.get i = true) →
      (∀ i < 64, expAnc.get i = true → F.get i = true) → False := by
    intro bound hbound
    induction bound with
    | zero => intro k hk; omega
    | succ b ih =>
      intro k hk hkl expAp expAnc hapDom hancDom hsub1 hsub2
      rcases (by omega : k < b ∨ k = b) with hlt | rfl
      · exact ih (by omega) k hlt hkl hapDom hancDom hsub1 hsub2
      · have hk_specs : k < specs.length := by omega
        obtain ⟨hcm_k, hw_k, _, _⟩ := hspecs k hk_specs
        have hst_k := mkStateFromAnc_sound hnF hnF0 hst0 hF hapDom hancDom hsub1 hsub2
        have hap_eq : (apAnc[k]).1 = (specs[k]).1 := by simp [apAnc]
        have hanc_eq : (apAnc[k]).2 = (specs[k]).2.1 := by simp [apAnc]
        dsimp only [expAp, expAnc] at hst_k
        rw [hap_eq, hanc_eq] at hst_k
        exact walkGTree_sound hnF hF (ih (by omega)) (specs[k]).2.2 hcm_k
          (specs[k]).1 (specs[k]).2.1 (mkStateFromAnc nF keep st0 (specs[k]).1 (specs[k]).2.1) hst_k hw_k
  exact walkGTree_sound hnF hF (hind specs.length (le_refl _)) root hroot_cm
    (mkAllTrue nF) (false64.set 0 true) st0 (rootStateInv hnF hnF0 hst0 hF) hroot_w

lemma Vec64.ofList_get {α : Type} [Inhabited α] (xs : List α) {j : Nat}
    (hj : j < xs.length) (hlen : xs.length ≤ 64) :
    (Vec64.ofList xs).get j = xs[j] := by
  have hgo : ∀ (l : List α) (i : Nat) (acc : Vec64 α), i + l.length ≤ 64 →
      ∀ k < 64, (Vec64.ofList.go i l acc).get k =
        if h : i ≤ k ∧ k < i + l.length then l[k - i] else acc.get k := by
    intro l
    induction l with
    | nil =>
      intro i acc _ k _
      simp [Vec64.ofList.go]
    | cons a r ih =>
      intro i acc hle k hk
      simp only [Vec64.ofList.go]
      have hle' : (i + 1) + r.length ≤ 64 := by simp only [List.length_cons] at hle; omega
      rw [ih (i + 1) (acc.set i a) hle' k hk]
      by_cases h1 : i + 1 ≤ k ∧ k < (i + 1) + r.length
      · rw [dif_pos h1, dif_pos (by simp only [List.length_cons]; omega)]
        have hki_sub : k - i = (k - (i + 1)) + 1 := by omega
        simp [hki_sub]
      · rw [dif_neg h1]
        by_cases hki : k = i
        · subst hki
          rw [dif_pos (by simp only [List.length_cons]; omega), Vec64.get_set_same _ (by omega)]
          simp
        · rw [dif_neg (by simp only [List.length_cons]; omega), Vec64.get_set_ne _ (by omega) hk hki]
  have h0 := hgo xs 0 ⟨default,default,default,default,default,default,default,default⟩ (by omega) j (by omega)
  rw [Vec64.ofList, h0, dif_pos (by omega)]
  simp

def checkDom64 (nF : Nat) (v : Vec64 Bool) : Bool :=
  (List.range (64 - nF)).all fun off => !(v.get (nF + off))

lemma checkDom64_sound {nF : Nat} (hnF : nF ≤ 64) {v : Vec64 Bool} (h : checkDom64 nF v = true) :
    ∀ i, nF ≤ i → i < 64 → v.get i = false := by
  intro i hi h64
  simp only [checkDom64, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have := h (i - nF) (by omega)
  simpa [show nF + (i - nF) = i by omega] using this

lemma buildClassData_st0_wf (f0 : List Nat) (hf0 : f0.length ≤ 64) :
    let d := buildClassData f0
    ∀ j < d.1, (d.2.2.1.get j).wf := by
  intro d j hj
  dsimp only [d, buildClassData] at hj ⊢
  have hzip : ((List.zip (f0.map getRBool |>.map B10.bList) (f0.map getRSet)).map
      (fun p => StEntry.ofG4 (mkG4B1 ⟨true,true,true,true,false,false,false,false,false,false⟩ p.1 p.2))).length = f0.length := by
    simp
  rw [Vec64.ofList_get _ (by omega) (by omega)]
  simp only [List.getElem_map]
  exact StEntry.ofG4_wf _

def checkCutStep (apAnc : List (Vec64 Bool × Vec64 Bool)) (k nF : Nat)
    (miss : List (Vec64 Bool)) (keep : Vec64 (Vec64 G4)) (st0 : Vec64 StEntry)
    (ap anc : Vec64 Bool) (gt : GTree) : Bool :=
  cutsMatch apAnc k gt &&
  walkGTree (fun j => decide (j < k)) nF miss keep gt ap anc (mkStateFromAnc nF keep st0 ap anc) &&
  checkDom64 nF ap &&
  checkDom64 nF anc

def checkCutSliceGo (apAnc : List (Vec64 Bool × Vec64 Bool)) (nF : Nat)
    (miss : List (Vec64 Bool)) (keep : Vec64 (Vec64 G4)) (st0 : Vec64 StEntry) :
    Nat → List (Vec64 Bool × Vec64 Bool × GTree) → Bool
  | _, [] => true
  | k, s :: rest =>
    checkCutStep apAnc k nF miss keep st0 s.1 s.2.1 s.2.2 &&
    checkCutSliceGo apAnc nF miss keep st0 (k + 1) rest

def checkCutSlice (f0 : List Nat) (apAnc : List (Vec64 Bool × Vec64 Bool))
    (startIdx : Nat) (subSpecs : List (Vec64 Bool × Vec64 Bool × GTree)) : Bool :=
  let d := buildClassData f0
  checkCutSliceGo apAnc d.1 d.2.1 d.2.2.2 d.2.2.1 startIdx subSpecs

def checkRootOnly (f0 : List Nat) (apAnc : List (Vec64 Bool × Vec64 Bool)) (root : GTree) : Bool :=
  let d := buildClassData f0
  cutsMatch apAnc apAnc.length root &&
  walkGTree (fun j => decide (j < apAnc.length)) d.1 d.2.1 d.2.2.2 root (mkAllTrue d.1) (false64.set 0 true) d.2.2.1

def checkClassRefuted (f0 : List Nat) (specs : List (Vec64 Bool × Vec64 Bool × GTree)) (root : GTree) : Bool :=
  let d := buildClassData f0
  let apAnc := specs.map fun x => (x.1, x.2.1)
  checkCutSliceGo apAnc d.1 d.2.1 d.2.2.2 d.2.2.1 0 specs &&
  cutsMatch apAnc specs.length root &&
  walkGTree (fun j => decide (j < specs.length)) d.1 d.2.1 d.2.2.2 root (mkAllTrue d.1) (false64.set 0 true) d.2.2.1

lemma checkCutSliceGo_mem {apAnc : List (Vec64 Bool × Vec64 Bool)} {nF : Nat}
    {miss : List (Vec64 Bool)} {keep : Vec64 (Vec64 G4)} {st0 : Vec64 StEntry} :
    ∀ {startIdx : Nat} {subSpecs : List (Vec64 Bool × Vec64 Bool × GTree)},
      checkCutSliceGo apAnc nF miss keep st0 startIdx subSpecs = true →
      ∀ j (hj : j < subSpecs.length),
        let s := subSpecs[j]
        checkCutStep apAnc (startIdx + j) nF miss keep st0 s.1 s.2.1 s.2.2 = true := by
  intro startIdx subSpecs h j hj
  induction subSpecs generalizing startIdx j with
  | nil => simp at hj
  | cons s rest ih =>
    simp only [checkCutSliceGo, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih h.2 j' hj'

lemma checkCutSlice_sound {f0 : List Nat} {specs : List (Vec64 Bool × Vec64 Bool × GTree)}
    {startIdx len : Nat}
    (h : checkCutSlice f0 (specs.map fun x => (x.1, x.2.1)) startIdx ((specs.drop startIdx).take len) = true) :
    ∀ k (_hk1 : startIdx ≤ k) (_hk2 : k < startIdx + len) (_hk3 : k < specs.length),
      let d := buildClassData f0
      let s := specs[k]
      checkCutStep (specs.map fun x => (x.1, x.2.1)) k d.1 d.2.1 d.2.2.2 d.2.2.1 s.1 s.2.1 s.2.2 = true := by
  intro k hk1 hk2 hk3
  have hlen : k - startIdx < ((specs.drop startIdx).take len).length := by
    rw [List.length_take, List.length_drop]; omega
  have hmem := checkCutSliceGo_mem h (k - startIdx) hlen
  have hk_eq : startIdx + (k - startIdx) = k := by omega
  have hs_eq : ((specs.drop startIdx).take len)[k - startIdx] = specs[k] := by
    simp [hk_eq]
  rw [hk_eq, hs_eq] at hmem
  exact hmem

theorem refute_of_data (f0 : List Nat) (hf0_pos : 0 < f0.length) (hf0_le : f0.length ≤ 64)
    (specs : List (Vec64 Bool × Vec64 Bool × GTree)) (root : GTree)
    (hspecs : ∀ k (hk : k < specs.length),
      let d := buildClassData f0
      let s := specs[k]
      checkCutStep (specs.map fun x => (x.1, x.2.1)) k d.1 d.2.1 d.2.2.2 d.2.2.1 s.1 s.2.1 s.2.2 = true)
    (hroot : checkRootOnly f0 (specs.map fun x => (x.1, x.2.1)) root = true)
    {F : Vec64 Bool} :
    let d := buildClassData f0
    ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F → False := by
  intro d hF
  have hnF : d.1 ≤ 64 := hf0_le
  have hnF0 : 0 < d.1 := hf0_pos
  have hst0 := buildClassData_st0_wf f0 hf0_le
  simp only [checkRootOnly, List.length_map, Bool.and_eq_true] at hroot
  refine cutChain_sound hnF hnF0 hst0 hF specs root ?_ hroot.1 hroot.2
  intro k hk
  have hs := hspecs k hk
  simp only [checkCutStep, Bool.and_eq_true] at hs
  exact ⟨hs.1.1.1, hs.1.1.2, checkDom64_sound hnF hs.1.2, checkDom64_sound hnF hs.2⟩

theorem refute_of_checkClassRefuted (f0 : List Nat) (hf0_pos : 0 < f0.length) (hf0_le : f0.length ≤ 64)
    (specs : List (Vec64 Bool × Vec64 Bool × GTree)) (root : GTree)
    (href : checkClassRefuted f0 specs root = true)
    {F : Vec64 Bool} :
    let d := buildClassData f0
    ValidF d.1 d.2.1 d.2.2.2 d.2.2.1 F → False := by
  simp only [checkClassRefuted, Bool.and_eq_true] at href
  refine refute_of_data f0 hf0_pos hf0_le specs root (fun k hk => ?_) ?_
  · simpa using checkCutSliceGo_mem href.1.1 k hk
  · simpa [checkRootOnly] using ⟨href.1.2, href.2⟩

end Erdos811.C7m10
