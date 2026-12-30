import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucx
open ProximityPrize.SubmissionBinaryLower.FQ
def u2n (_n:Nat):Int:=127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336
noncomputable def HaR (n:Nat) (c:C):Bool:=
  @C.casesOn (fun _=>Bool) c (fun rs ws=>
    fin (u2n n) (run (D1I (u2n n) n (u2n n)) rs ws))
noncomputable def ucv (n:Nat) (cs:List C):Bool:=
  @List.rec C (fun _=>Bool) true (fun c _ ih=>HaR n c && ih) cs
theorem ST1 (n:Nat):HaR n F1W=true:=by
  show fin (u2n n) (run (D1I (u2n n) n (u2n n)) [.le (.k 1) (.k 0)] [1])=true
  generalize D1I (u2n n) n (u2n n)=l
  rfl
theorem M1p (n:Nat):∀ (cs:List C) (i:Nat),ucv n cs=true ->HaR n (ANx cs i)=true
  | [],_,_=>ST1 n
  | c::cs,i,h=>by
    have h':(HaR n c && ucv n cs)=true:=h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero=>exact h'.1
    | succ j=>exact M1p n cs j h'.2
theorem Sih (env:List Int) (n:Nat) (B:Int) (rs:List R) (ws:List Int)
    (hs:All env rs) (hlen:env.length=n)
    (hc:fin B (run (D1I B n B) rs ws)=true):False:=by
  apply Msc env n B rs ws hs hlen
  rw [LIK,RWO]
  exact hc
theorem uq3 (env:List Int) (n:Nat) (cs:List C) (h:ucv n cs=true) (i:Nat)
    (hs:All env (ANx cs i).rs) (hlen:env.length=n):False:=by
  have hc:=M1p n cs i h
  revert hs hc
  cases ANx cs i with
  | mk rs ws=>
    intro hs hc
    exact Sih env n (u2n n) rs ws hs hlen hc
theorem ung (env:List Int) (n:Nat) (cs:List C) (h:ucv n cs=true) (i:Nat)
    (hlen:env.length=n):AOU env (ANx cs i).rs:=
  GTU env _ (fun hs=>uq3 env n cs h i hs hlen)
theorem f1 {x0:Int} {cs:List C} (h:ucv 1 cs=true) (i:Nat):
    AOU [x0] (ANx cs i).rs:=
  ung [x0] 1 cs h i rfl
theorem f2 {x0 x1:Int} {cs:List C} (h:ucv 2 cs=true) (i:Nat):
    AOU [x0,x1] (ANx cs i).rs:=
  ung [x0,x1] 2 cs h i rfl
theorem f3 {x0 x1 x2:Int} {cs:List C} (h:ucv 3 cs=true) (i:Nat):
    AOU [x0,x1,x2] (ANx cs i).rs:=
  ung [x0,x1,x2] 3 cs h i rfl
theorem f4 {x0 x1 x2 x3:Int} {cs:List C} (h:ucv 4 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3] (ANx cs i).rs:=
  ung [x0,x1,x2,x3] 4 cs h i rfl
theorem f5 {x0 x1 x2 x3 x4:Int} {cs:List C} (h:ucv 5 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4] 5 cs h i rfl
theorem f6 {x0 x1 x2 x3 x4 x5:Int} {cs:List C} (h:ucv 6 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5] 6 cs h i rfl
theorem f7 {x0 x1 x2 x3 x4 x5 x6:Int} {cs:List C} (h:ucv 7 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6] 7 cs h i rfl
theorem f8 {x0 x1 x2 x3 x4 x5 x6 x7:Int} {cs:List C} (h:ucv 8 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7] 8 cs h i rfl
theorem f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8:Int} {cs:List C} (h:ucv 9 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8] 9 cs h i rfl
theorem MX {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int} {cs:List C} (h:ucv 10 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] 10 cs h i rfl
theorem Pt {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW:Int} {cs:List C} (h:ucv 11 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW] 11 cs h i rfl
theorem ZO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH:Int} {cs:List C} (h:ucv 12 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH] 12 cs h i rfl
theorem Mv {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS:Int} {cs:List C} (h:ucv 13 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS] 13 cs h i rfl
theorem Qf {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU:Int} {cs:List C} (h:ucv 14 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU] 14 cs h i rfl
theorem Rc {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp:Int} {cs:List C} (h:ucv 15 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp] 15 cs h i rfl
theorem TZ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN:Int} {cs:List C} (h:ucv 16 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN] 16 cs h i rfl
theorem OO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La:Int} {cs:List C} (h:ucv 17 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La] 17 cs h i rfl
theorem W8 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku:Int} {cs:List C} (h:ucv 18 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku] 18 cs h i rfl
theorem MQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV:Int} {cs:List C} (h:ucv 19 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV] 19 cs h i rfl
theorem Ko {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL:Int} {cs:List C} (h:ucv 20 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL] 20 cs h i rfl
theorem Om {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI:Int} {cs:List C} (h:ucv 21 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI] 21 cs h i rfl
theorem RF {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU:Int} {cs:List C} (h:ucv 22 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU] 22 cs h i rfl
theorem Uw {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ:Int} {cs:List C} (h:ucv 23 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ] 23 cs h i rfl
theorem VQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD:Int} {cs:List C} (h:ucv 24 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD] 24 cs h i rfl
theorem Xt {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq:Int} {cs:List C} (h:ucv 25 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD,Mq] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD,Mq] 25 cs h i rfl
theorem PA {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ:Int} {cs:List C} (h:ucv 26 cs=true) (i:Nat):
    AOU [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD,Mq,NJ] (ANx cs i).rs:=
  ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,KW,LH,LS,LU,Kp,KN,La,Ku,KV,KL,MI,MU,MJ,MD,Mq,NJ] 26 cs h i rfl
end ProximityPrize.SubmissionBinaryLower.ucx
