import ProximityPrize.SubmissionLower.PackedStep14Kit
import ProximityPrize.SubmissionLower.FundRoute103x5
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem polyTicketFundTwinQuick1919_eq(a w m:Nat):
    Aster71.Step14.Speed.swift a w m=Aster71.Biv.costFast a w m:=by
 rw[Aster71.Step14.Speed.swift_eq,Aster71.Biv.Tariff18.swift_eq]
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000
noncomputable section
namespace Aster71.Biv
open Contact TicketCost18
variable{b u n A U:ℕ}
private def nEG1(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (Aster71.Step14.Speed.swift a w n≤n*massFast a w-degFast a w)
private def nEG0(b u a w m e A U M r₁ p q δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧U≤A) &&
  nEG1 (a-b) (w-u) m &&
  Tests.check (fun j=>decide (p*Aster71.Step14.Speed.swift a w (m-e*j)+q*Aster71.Step14.Speed.swift A U (M-r₁*j) ≤
   δ+p*Aster71.Step14.Speed.swift (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
private def TwinStep.nEF0(b u n A U i:ℕ)(x:TwinStep):=
 let d:=131994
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
 decide (e*(j+178286-d)+j≤ m*178286∧0<r₁∧r₁*j≤M*178286∧M≤186 ∧
  Tests.Below b u (a+b) (w+u) n) &&
  twinEnd d i b u a w m e A U M r₁ p q δ &&
  twinEnd d j b u a w m e A U M r₁ p q δ && nEG0 b u a w m e A U M r₁ p q δ
private def nEE4(b u n A U:ℕ):ℕ→ List TwinStep→Bool
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>x.nEF0 b u n A U i && nEE4 b u n A U (x.high+1) xs
private def nEG2(b u n A U:ℕ)(xs:List TwinStep):=
 decide ((A+b≤251∧U+u≤109)∧Tests.Below b u (251+b) (109+u) n) &&
  nEE4 b u n A U (131994*b) xs
private theorem nEH5(x:TwinStep)(i:ℕ):
  x.nEF0 b u n A U i=x.test b u n A U i:=by
 simp only[TwinStep.nEF0,TwinStep.test,nEG0,twinMeterTest,nEG1,hot,polyTicketFundTwinQuick1919_eq]
private theorem nEH6(i:ℕ)(xs:List TwinStep):
  nEE4 b u n A U i xs=twinSchedule b u n A U i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>simp only[nEE4,twinSchedule,nEH5,ih]
theorem nai4{xs:List TwinStep}(h:nEG2 b u n A U xs=true):
  TwinPlan b u n A U:=by
 apply twinTest.sound (xs:=xs)
 simpa only[nEG2,twinTest,nEH6] using h
end Aster71.Biv
