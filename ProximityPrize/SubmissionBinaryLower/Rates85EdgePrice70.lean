import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucx
open ProximityPrize.SubmissionBinaryLower.FQ
def u2n(_n:Nat):Int:=127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336
noncomputable def dHg (n:Nat)(c:C):Bool:=
  @C.casesOn (fun _=>Bool) c (fun a b=>
    fin (u2n n) (run (bEX (u2n n) n (u2n n)) a b))
noncomputable def ucv (n:Nat)(a:List C):Bool:=
 @List.rec C (fun _=>Bool) true (fun c _ b=>dHg n c && b) a
lemma l7o(n:Nat):dHg n cEB=true:=by
 show fin (u2n n) (run (bEX (u2n n) n (u2n n)) [.le (.k 1) (.k 0)] [1])=true
 generalize bEX (u2n n) n (u2n n)=l
 rfl
lemma hOb(n:Nat): ∀ (cs:List C)(i:Nat),ucv n cs=true->dHg n (getC cs i)=true
 | [],_,_=>l7o n
 | c::cs,i,h=>by
  have a:(dHg n c && ucv n cs)=true:=h
  rw[Bool.and_eq_true] at a
  cases i with
  | zero=>exact a.1
  | succ j=>exact hOb n cs j a.2
lemma mjl(env:List Int)(n:Nat)(B:Int)(b:List R)(c:List Int)
  (e:All env b)(a:env.length=n)
  (d:fin B (run (bEX B n B) b c)=true):False:=by
 apply iaI env n B b c e a
 rw[fQi,k4l]
 exact d
lemma uq3(env:List Int)(n:Nat)(b:List C)(h:ucv n b=true)(i:Nat)
  (d:All env (getC b i).rs)(a:env.length=n):False:=by
 have c:=hOb n b i h
 revert d c
 cases getC b i with
 | mk rs ws=>
  intro d c
  exact mjl env n (u2n n) rs ws d a c
lemma ung(env:List Int)(n:Nat)(b:List C)(h:ucv n b=true)(i:Nat)
  (a:env.length=n):ApplyRows env (getC b i).rs:=
 cQB env _ (fun c=>uq3 env n b h i c a)
lemma oK{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}{a:List C}(h:ucv 14 a=true)(i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (getC a i).rs:=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] 14 a h i rfl
lemma jW{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}{a:List C}(h:ucv 15 a=true)(i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (getC a i).rs:=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] 15 a h i rfl
lemma kI{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}{a:List C}(h:ucv 16 a=true)(i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (getC a i).rs:=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] 16 a h i rfl
lemma PN{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}{a:List C}(h:ucv 17 a=true)(i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (getC a i).rs:=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] 17 a h i rfl
lemma Fk{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int}{a:List C}(h:ucv 18 a=true)(i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (getC a i).rs:=
 ung [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] 18 a h i rfl
