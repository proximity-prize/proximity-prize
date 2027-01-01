import ProximityPrize.SubmissionLower.PeakHeight7114
import ProximityPrize.SubmissionLower.PackedStep14Kit
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Bevel
open Biv Biv.TicketCost18
namespace ShortFee18
open Step14.Speed
def order(b u a w y l t j δ:ℕ):=
 let z:=localY b u a w y t
 let v:=Nat.sub (Nat.add z l) (Nat.add b u)
 let out:=lineCost (Nat.sub a b) (Nat.sub w u) v (Nat.sub t j)
 let income:=Nat.add (lineCost a w z t) δ
 decide (b+u≤l+z∧Flat.easy a w z t∧Flat.easy (a-b) (w-u) v (t-j)) &&
  (decide (out≤ income)&&flatFee b u a w t j (Nat.sub income out))
theorem order_eq(b u a w y l t j δ:ℕ):
 order b u a w y l t j δ=Flat.testOrder b u a w y l t j δ:=by
 simp only[order,localY_eq,lineCost_eq,Rapid.exact_line,flatFee_eq,Flat.testOrder,Flat.step]<;>rfl
def bulk(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧w≤2*w+1∧w-u≤2*(w-u)+1∧w-u≤w-u∧
   swift a w m≤δ+swift (a-b) (w-u) (m-j))
theorem bulk_eq(b u a w m j δ:ℕ):bulk b u a w m j δ=bulkTest b u a w w w u u m j δ:=by
 simp only[bulk,bulkTest,if_pos (le_refl w),swift_eq,Tariff18.swift_eq]
def meter(b u a w L₀ L₁ m e δ:ℕ):=
 if L₀<a+w then
  let y:=a+w-L₀
  decide (b≤a∧u≤w∧L₁≤a+w-y) && Flat.hotTest (a-b) (w-u) m &&
   Flat.check (fun j=>order b u a w y L₁ (Nat.sub m (Nat.mul e j)) j δ) (b+u+1)
 else
  decide (b≤a∧u≤w∧u≤w∧u≤w∧L₁≤L₀) &&
  hotN (a-b) (w-u) (w-u) (w-u) m &&
  (decide (a-b+(w-u)≤L₀-L₁) &&
   Tests.check (fun j=>bulk b u a w (Nat.sub m (Nat.mul e j)) j δ) (b+u+1))
theorem meter_eq(b u a w L₀ L₁ m e δ:ℕ):
 meter b u a w L₀ L₁ m e δ=ticketMeter b u a w w w L₀ u u L₁ m e δ:=by
 simp only[meter,ticketMeter,and_true,Flat.meter,order_eq,bulk_eq,hotN_eq]
 split_ifs with h
 · rfl
 rw[meterTestB,if_pos (le_of_not_gt h)]<;>rfl
end ShortFee18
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
  ShortFee18.meter b u a w L₀ L₁ m e δ
theorem shortCheckF_eq(M b u a w l d c g₀ g₁ i:ℕ)(x:Ticket):
 shortCheckF M b u a w l d c g₀ g₁ i x=x.limited M b u a w w w u u l d c g₀ g₁ i:=by
 simp only[shortCheckF,Ticket.limited,ShortFee18.meter_eq]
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
theorem agreeS {b u a w l d c g₀ g₁ i j:ℕ} {xs:List Ticket}
 (hx:shortPackF 952 b u a w l d c g₀ g₁ j i xs=true):
 Coverage b u a w w w u u l d c i j g₀ g₁:=
 fun h L g=>shortAgreeF hx h L g le_rfl
end Aster71.Bevel
end
