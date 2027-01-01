import ProximityPrize.SubmissionLower.PeakHeight7114
import ProximityPrize.SubmissionLower.TicketCost18
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Bevel
open Biv Biv.TicketCost18
def shortCheckF (M b u a w l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w w w L₀ && ready (a-b) (w-u) (w-u) (w-u) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨(131071+M)*b≤ i)∧max i ((131071+M)*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295) &&
  cornerB b u a w w w L₀ u u L₁ l m e δ c i 0 && cornerB b u a w w w L₀ u u L₁ l m e δ c (max i ((131071+M)*b)) M &&
  cornerB b u a w w w L₀ u u L₁ l m e δ c j 0 && cornerB b u a w w w L₀ u u L₁ l m e δ c j M &&
  speedMeter b u a w L₀ L₁ m e δ
theorem shortCheckF_eq(M b u a w l d c g₀ g₁ i:ℕ)(x:Ticket):
 shortCheckF M b u a w l d c g₀ g₁ i x=x.limited M b u a w w w u u l d c g₀ g₁ i:=by
 simp only[shortCheckF,Ticket.limited,speedMeter_eq]
def shortPackF (M b u a w l d c g₀ g₁ j:ℕ):ℕ→List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>shortCheckF M b u a w l d c g₀ g₁ i x &&
   shortPackF M b u a w l d c g₀ g₁ j (x.top+1) xs
theorem shortPackF_eq(M b u a w l d c g₀ g₁ j i:ℕ)(xs:List Ticket):
 shortPackF M b u a w l d c g₀ g₁ j i xs=shortPack M b u a w w w u u l d c g₀ g₁ j i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[shortPackF,shortPack,shortCheckF_eq,ih]
theorem shortAgreeF {M b u a w l d c g₀ g₁ i j:ℕ} {xs:List Ticket}
 (hx:shortPackF M b u a w l d c g₀ g₁ j i xs=true):
 ShortCoverage M b u a w w w u u l d c i j g₀ g₁:=by
 rw[shortPackF_eq] at hx
 exact shortAgree hx
end Aster71.Bevel
end
