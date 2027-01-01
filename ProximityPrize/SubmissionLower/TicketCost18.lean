import ProximityPrize.SubmissionLower.TicketRows
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 512
section TicketCost18
noncomputable section
namespace Aster71.Biv.TicketCost18
abbrev atom {α:Sort _}(n:ℕ)(f:ℕ→α):α:=FastCost.atom n f
abbrev queryMain:=FastCost.queryMain
abbrev queryTail:=FastCost.queryTail
theorem queryMain_eq(x m:ℕ):queryMain x m=evalMain x m:=FastCost.queryMain_eq x m
theorem queryTail_eq(x m:ℕ):queryTail x m=evalTail x m:=FastCost.queryTail_eq x m
abbrev fastCost4(a w m:ℕ):ℕ:=costFast a w m
theorem fastCost4_eq(a w m:ℕ):fastCost4 a w m=costFast a w m:=rfl
end Aster71.Biv.TicketCost18
namespace Aster71.Bevel
open Biv Biv.TicketCost18
namespace Flat
local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
def scoreF(a b d e f n:ℕ):ℕ:=
 atom n fun n=>
 let s:=n *ₚ (n -ₚ 1)
 let p:=s *ₚ (2 *ₚ n -ₚ 1)
 let g:=15 *ₚ s *ₚ s
 60 *ₚ n *ₚ a *ₚ d +ₚ 30 *ₚ s *ₚ b *ₚ d +ₚ 10 *ₚ p *ₚ (a *ₚ f +ₚ 4 *ₚ d) +ₚ
  g *ₚ b *ₚ f +ₚ 2 *ₚ p *ₚ (3 *ₚ s -ₚ 1) *ₚ 4 *ₚ f -ₚ e *ₚ
   (30 *ₚ s *ₚ a +ₚ 10 *ₚ p *ₚ b +ₚ g *ₚ 4)
def rowF(n v f a b x r:ℕ):ℕ:=
 let t:=x -ₚ v *ₚ r
 let q:=t /ₚ 4
 let d:=t -ₚ 2 *ₚ q
 scoreF a b ((q +ₚ 1) *ₚ d) (v *ₚ (d +ₚ 2 *ₚ (q +ₚ 1))) f
   (min ((n +ₚ 3 -ₚ r) /ₚ 4) (q /ₚ v +ₚ 1))
def spanF(n v f x:ℕ):ℕ:=
 atom x fun x=>
 (rowF n v f 1 4 x 0 +ₚ rowF n v f 4 8 x 2 +ₚ
  (rowF n v f 2 6 x 1 +ₚ rowF n v f 6 10 x 3)) /ₚ 60
def lineF(a w y m:ℕ):ℕ:=
 atom y fun y=>
 spanF y 2 8 (m +ₚ w +ₚ y -ₚ (a +ₚ 1)) -ₚ spanF y 1 2 (m +ₚ w -ₚ (a +ₚ 1))
theorem lineF_eq(a w y m:ℕ):lineF a w y m=fastLine a w y m:=rfl
def speedBulk(b u a w m j δ:ℕ):=
 Nat.ble w a && Nat.ble (w -ₚ u) (a -ₚ b) && Nat.ble (fastCost4 a w m) (δ +ₚ fastCost4 (a -ₚ b) (w -ₚ u) (m -ₚ j))
def speedStep(b u a w y v m j δ:ℕ):=
 atom (lineF (a -ₚ b) (w -ₚ u) v (m -ₚ j)) fun out=>
 atom (lineF a w y m +ₚ δ) fun income=>
 Nat.ble out income && speedBulk b u a w m j (income -ₚ out)
def speedOrder(b u a w y l t j δ:ℕ):=
 atom (localTrim b u a w y t) fun z=>
 atom (z +ₚ l -ₚ (b +ₚ u)) fun v=>
 decide (b+u≤l+z∧easy a w z t∧easy (a-b) (w-u) v (t-j)) &&
  speedStep b u a w z v t j δ
def speedMeter(b u a w y l m e δ:ℕ):=
 Nat.ble b a && Nat.ble u w && Nat.ble l (a +ₚ w -ₚ y) && hotTest (a -ₚ b) (w -ₚ u) m &&
 check (fun j=>speedOrder b u a w y l (m -ₚ e *ₚ j) j δ) (b +ₚ u +ₚ 1)
theorem speedMeter_eq(b u a w y l m e δ:ℕ):speedMeter b u a w y l m e δ=meter b u a w y l m e δ:=by
 have hb1 (x y:ℕ):Nat.ble x y=decide (x≤y):=by apply Bool.eq_iff_iff.mpr;simp only[Nat.ble_eq,decide_eq_true_eq]
 have hsb (b u a w m j δ:ℕ):speedBulk b u a w m j δ=bulkTest b u a w m j δ:=by
  apply Bool.eq_iff_iff.mpr;simp only[speedBulk,bulkTest,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,fastCost4_eq,and_assoc];rfl
 have hss (b u a w y v m j δ:ℕ):speedStep b u a w y v m j δ=step b u a w y v m j δ:=by
  unfold speedStep step;change (Nat.ble _ _ && speedBulk _ _ _ _ _ _ _) = _;rw[hb1,hsb];rfl
 have hso (b u a w y l t j δ:ℕ):speedOrder b u a w y l t j δ=testOrder b u a w y l t j δ:=by
  unfold speedOrder testOrder;change (_ && speedStep _ _ _ _ _ _ _ _ _) = _;rw[hss];rfl
 unfold speedMeter meter
 have hm1:(Nat.ble b a && Nat.ble u w && Nat.ble l (a +ₚ w -ₚ y))=decide (b≤a∧u≤w∧l≤a+w-y):=by
  apply Bool.eq_iff_iff.mpr;simp only[Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc];rfl
 rw[hm1];congr 1;congr 1;funext j;exact hso ..
end Flat
def directBulk(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧w≤2*w+1∧w-u≤2*(w-u)+1∧w-u≤w-u∧
   fastCost4 a w m≤δ+fastCost4 (a-b) (w-u) (m-j))
theorem directBulk_eq(b u a w m j δ:ℕ):directBulk b u a w m j δ=bulkTest b u a w w w u u m j δ:=by
 simp only[directBulk,bulkTest,if_pos (le_refl w),fastCost4_eq]
def speedMeter(b u a w L₀ L₁ m e δ:ℕ):=
 if L₀<a+w then Flat.speedMeter b u a w (a+w-L₀) L₁ m e δ
 else
  decide (b≤a∧u≤w∧u≤w∧u≤w∧L₁≤L₀) &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  (decide (a-b+(w-u)≤L₀-L₁) &&
   Tests.check (fun j=>directBulk b u a w (m-e*j) j δ) (b+u+1))
theorem speedMeter_eq(b u a w L₀ L₁ m e δ:ℕ):
 speedMeter b u a w L₀ L₁ m e δ=ticketMeter b u a w w w L₀ u u L₁ m e δ:=by
 simp only[speedMeter,ticketMeter,and_true,Flat.speedMeter_eq,directBulk_eq]
 split_ifs with h
 · rfl
 rw[meterTestB,if_pos (le_of_not_gt h)]
def speedCheck (b u a w l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w w w L₀ && ready (a-b) (w-u) (w-u) (w-u) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨132023*b≤ i)∧max i (132023*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295) &&
  cornerB b u a w w w L₀ u u L₁ l m e δ c i 0 && cornerB b u a w w w L₀ u u L₁ l m e δ c (max i (132023*b)) 952 &&
  cornerB b u a w w w L₀ u u L₁ l m e δ c j 0 && cornerB b u a w w w L₀ u u L₁ l m e δ c j 952 &&
  speedMeter b u a w L₀ L₁ m e δ
theorem speedCheck_eq(b u a w l d c g₀ g₁ i:ℕ)(x:Ticket):
 speedCheck b u a w l d c g₀ g₁ i x=x.check b u a w w w u u l d c g₀ g₁ i:=by
 simp only[speedCheck,Ticket.check,speedMeter_eq]
def speedPack (b u a w l d c g₀ g₁ j:ℕ):ℕ→List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>speedCheck b u a w l d c g₀ g₁ i x &&
   speedPack b u a w l d c g₀ g₁ j (x.top+1) xs
theorem speedPack_eq(b u a w l d c g₀ g₁ j i:ℕ)(xs:List Ticket):
 speedPack b u a w l d c g₀ g₁ j i xs=pack b u a w w w u u l d c g₀ g₁ j i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[speedPack,pack,speedCheck_eq,ih]
theorem agreeF {b u a w l d c g₀ g₁ i j:ℕ} {xs:List Ticket}
 (hx:speedPack b u a w l d c g₀ g₁ j i xs=true):
 Coverage b u a w w w u u l d c i j g₀ g₁:=by
 rw[speedPack_eq] at hx
 exact agree hx
end Aster71.Bevel
end
end TicketCost18
