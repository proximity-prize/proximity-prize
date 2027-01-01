import ProximityPrize.SubmissionLower.TicketCost18
import ProximityPrize.SubmissionLower.Dues
/- Reuse the checked TicketCost18 evaluator for the existing Biv grid proof.
   Exact boolean equality transfers every original certificate unchanged. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Biv
def gridHotF18(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (TicketCost18.fastCost4 a w n≤n*massFast a w-degFast a w)
theorem gridHotF18_eq(a w m:ℕ):gridHotF18 a w m=hot a w m:=by
 simp only[gridHotF18,hot,TicketCost18.fastCost4_eq]
def gridMeterF18(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  gridHotF18 (a-b) (w-u) m &&
  Tests.check (fun j=>decide (TicketCost18.fastCost4 a w (m-e*j) ≤
   δ+TicketCost18.fastCost4 (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem gridMeterF18_eq(b u a w m e δ:ℕ):
 gridMeterF18 b u a w m e δ=meterTest b u a w m e δ:=by
 simp only[gridMeterF18,meterTest,gridHotF18_eq,TicketCost18.fastCost4_eq]
def Step.gridPassF18(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178295∧e*(j+178295-d)+j≤ m*178295∧Tests.Below b u (a+b) (w+u) n) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && gridMeterF18 b u a w m e δ
theorem Step.gridPassF18_eq(d b u n i:ℕ)(x:Step):
 x.gridPassF18 d b u n i=x.passes d b u n i:=by
 simp only[Step.gridPassF18,Step.passes,gridMeterF18_eq]
def gridScheduleF18(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178295< i)
 | i,x::xs=>x.gridPassF18 d b u n i && gridScheduleF18 d b u n (x.high+1) xs
theorem gridScheduleF18_eq(d b u n i:ℕ)(xs:List Step):
 gridScheduleF18 d b u n i xs=schedule d b u n i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[gridScheduleF18,schedule,Step.gridPassF18_eq,ih]
def gridTestF18(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (251+b) (109+u) n) && gridScheduleF18 d b u n (d*b) xs
theorem gridTestF18_eq(d b u n:ℕ)(xs:List Step):
 gridTestF18 d b u n xs=gridTest d b u n xs:=by
 simp only[gridTestF18,gridTest,gridScheduleF18_eq]
theorem grid_sound_fast18{d b u n:ℕ}{xs:List Step}(h:gridTestF18 d b u n xs=true):
 Contact.GridCertificate d b u n:=by
 rw[gridTestF18_eq] at h
 exact grid_sound h
end Aster71.Biv
end
