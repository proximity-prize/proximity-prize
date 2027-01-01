import ProximityPrize.SubmissionLower.TicketCost18
import ProximityPrize.SubmissionLower.Slateord9_14
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
noncomputable section
namespace Aster71.Biv
open Contact TicketCost18
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
def mFast18F(b u a w m e A U M r₁ p q δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w -ₙ u≤a -ₙ b∧U≤A) &&
  hot (a -ₙ b) (w -ₙ u) m &&
  Tests.check (fun j=>decide (p *ₙ fastCost4 a w (m -ₙ e *ₙ j) +ₙ q *ₙ fastCost4 A U (M -ₙ r₁ *ₙ j) ≤
   δ +ₙ p *ₙ fastCost4 (a -ₙ b) (w -ₙ u) (m -ₙ (e +ₙ 1) *ₙ j))) (b +ₙ u +ₙ 1)
theorem mFast18F_eq:mFast18F=twinMeterTest:=by
 funext b u a w m e A U M r₁ p q δ
 simp only[mFast18F,twinMeterTest,fastCost4_eq]
 rfl
def TwinStep.testF18(b u n A U i:ℕ)(x:TwinStep):=
 let d:=132023
 let a:=x.degree
 let w:=x.width
 let m:=x.depth
 let e:=x.charge
 let j:=x.high
 let M:=x.cover
 let r₁:=x.copies
 let p:=x.first
 let q:=x.second
 let δ:=x.bill
 decide (e*(j+178295-d)+j≤ m*178295∧0<r₁∧r₁*j≤M*178295∧M≤186 ∧
  Tests.Below b u (a+b) (w+u) n) &&
  twinEnd d i b u a w m e A U M r₁ p q δ &&
  twinEnd d j b u a w m e A U M r₁ p q δ && mFast18F b u a w m e A U M r₁ p q δ

theorem tFast18F_eq:TwinStep.testF18=TwinStep.test:=by
 funext b u n A U i x
 simp only[TwinStep.testF18,TwinStep.test,mFast18F_eq]
def schedF18(b u n A U:ℕ):ℕ→ List TwinStep→Bool
 | i,[]=>decide ((b+u)*178295< i)
 | i,x::xs=>x.testF18 b u n A U i && schedF18 b u n A U (x.high+1) xs
theorem schedF18_eq:schedF18=twinSchedule:=by
 funext b u n A U i ts
 induction ts generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[schedF18,twinSchedule,tFast18F_eq,ih]
def T18(b u n A U:ℕ)(xs:List TwinStep):=
 decide ((A+b≤251∧U+u≤109)∧Tests.Below b u (251+b) (109+u) n) &&
  schedF18 b u n A U (132023*b) xs
theorem T18.ok{b u n A U:ℕ}{xs:List TwinStep}(h:T18 b u n A U xs=true):
  TwinPlan b u n A U:=by
 unfold T18 at h
 rw[schedF18_eq] at h
 exact twinTest.sound (xs:=xs) h
end Aster71.Biv
end
