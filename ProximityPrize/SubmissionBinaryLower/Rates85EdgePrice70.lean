import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucx
open ProximityPrize.SubmissionBinaryLower.FQ
def u2n(_n:Nat):Int:=0x100000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def okay73 (n:Nat)(c:C):Bool :=
  @C.casesOn (fun _=>Bool) c (fun rs ws =>
    fin (u2n n) (run (geoList (u2n n) n (u2n n)) rs ws))
noncomputable def ucv (n:Nat)(a:List C):Bool :=
 @List.rec C (fun _=>Bool) true (fun c _ ih=>okay73 n c && ih) a
lemma uCcL(n:Nat):okay73 n dflt=true:=by
 show fin (u2n n) (run (geoList (u2n n) n (u2n n)) [.le (.k 1) (.k 0)] [1])=true
 generalize geoList (u2n n) n (u2n n)=l
 rfl
lemma uBAN(n:Nat) : ∀ (cs:List C)(i:Nat),ucv n cs=true->okay73 n (getC cs i)=true
 | [],_,_=>uCcL n
 | c :: cs,i,h=>by
  have a:(okay73 n c && ucv n cs)=true:=h;rw[Bool.and_eq_true] at a
  cases i with
  | zero=>exact a.1
  | succ j=>exact uBAN n cs j a.2
lemma uDG1(env:List Int)(n:Nat)(B:Int)(a:List R)(b:List Int)(e:All env a)(c:env.length=n)(d:fin B (run (geoList B n B) a b)=true):False:=by apply uAkm env n B a b e c;rw[checkB_eq,uAwN];exact d
lemma uq3(env:List Int)(n:Nat)(a:List C)(h:ucv n a=true)(i:Nat)(c:All env (getC a i).rs)(d:env.length=n):False:=by
 have b:=uBAN n a i h
 revert c b
 cases getC a i with
 | mk rs ws =>
  intro c b;exact uDG1 env n (u2n n) rs ws c d b
lemma ung(env:List Int)(n:Nat)(a:List C)(h:ucv n a=true)(i:Nat)(b:env.length=n):ApplyRows env (getC a i).rs :=
 curryRows env _ (fun hs=>uq3 env n a h i hs b)
lemma f1{x0:Int}{a:List C}(h:ucv 1 a=true)(i:Nat) :
  ApplyRows [x0] (getC a i).rs :=
 ung [x0] 1 a h i rfl
lemma f2{x0 x1:Int}{a:List C}(h:ucv 2 a=true)(i:Nat) :
  ApplyRows [x0,x1] (getC a i).rs :=
 ung [x0,x1] 2 a h i rfl
lemma f3{x0 x1 x2:Int}{a:List C}(h:ucv 3 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2] (getC a i).rs :=
 ung [x0,x1,x2] 3 a h i rfl
lemma f4{x0 x1 x2 x3:Int}{a:List C}(h:ucv 4 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3] (getC a i).rs :=
 ung [x0,x1,x2,x3] 4 a h i rfl
lemma f5{x0 x1 x2 x3 x4:Int}{a:List C}(h:ucv 5 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4] 5 a h i rfl
lemma f6{x0 x1 x2 x3 x4 x5:Int}{a:List C}(h:ucv 6 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5] 6 a h i rfl
lemma f7{x0 x1 x2 x3 x4 x5 x6:Int}{a:List C}(h:ucv 7 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6] 7 a h i rfl
lemma f8{x0 x1 x2 x3 x4 x5 x6 x7:Int}{a:List C}(h:ucv 8 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7] 8 a h i rfl
lemma f9{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}{a:List C}(h:ucv 9 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8] 9 a h i rfl
lemma f10{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}{a:List C}(h:ucv 10 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] 10 a h i rfl
lemma f11{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}{a:List C}(h:ucv 11 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] 11 a h i rfl
lemma f12{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}{a:List C}(h:ucv 12 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] 12 a h i rfl
lemma f13{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}{a:List C}(h:ucv 13 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] 13 a h i rfl
lemma f14{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}{a:List C}(h:ucv 14 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] 14 a h i rfl
lemma f15{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}{a:List C}(h:ucv 15 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] 15 a h i rfl
lemma f16{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}{a:List C}(h:ucv 16 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] 16 a h i rfl
lemma f17{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}{a:List C}(h:ucv 17 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] 17 a h i rfl
lemma f18{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int}{a:List C}(h:ucv 18 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] 18 a h i rfl
lemma f19{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:Int}{a:List C}(h:ucv 19 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18] 19 a h i rfl
lemma f20{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:Int}{a:List C}(h:ucv 20 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19] 20 a h i rfl
lemma f21{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:Int}{a:List C}(h:ucv 21 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20] 21 a h i rfl
lemma f22{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:Int}{a:List C}(h:ucv 22 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] 22 a h i rfl
lemma f23{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22:Int}{a:List C}(h:ucv 23 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22] 23 a h i rfl
lemma f24{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23:Int}{a:List C}(h:ucv 24 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] 24 a h i rfl
lemma f25{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24:Int}{a:List C}(h:ucv 25 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24] 25 a h i rfl
lemma f26{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25:Int}{a:List C}(h:ucv 26 a=true)(i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25] (getC a i).rs :=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25] 26 a h i rfl
