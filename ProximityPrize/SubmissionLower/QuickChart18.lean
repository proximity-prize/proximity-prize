import ProximityPrize.SubmissionLower.Sides18
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4300000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Contact.Window18
open Biv High18 Layers Biv.TicketCost18
local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
local infixl:70 " %ₚ " => Nat.mod
def priceF(B U b u n a w m:ℕ):Bool:=
 let a':=a +ₚ (B -ₚ 1)
 let w':=w +ₚ (U -ₚ 3)
 let v:=2 *ₚ u -ₚ 5
 let r:=max (33 *ₚ v) (40 *ₚ (b -ₚ 1))
 let t:=v *ₚ (20 *ₚ v *ₚ (6 *ₚ u *ₚ a' +ₚ 6 *ₚ w' *ₚ b) +ₚ 12 *ₚ u *ₚ w' *ₚ r -ₚ 220 *ₚ u *ₚ w' *ₚ v)
 let bound:=720 *ₚ n
 decide (117879^2 *ₚ t<bound) ||
 (decide (a'≤7652 ∧ (m +ₚ (B +ₚ U)) *ₚ 178295 +ₚ (a' +ₚ w') *ₚ 102332<2130706433) &&
  decide (7745500000 *ₚ t<bound))
theorem priceF_eq(B U b u n a w m:ℕ):priceF B U b u n a w m=decide (Price B U b u n a w m):=by
 apply Bool.eq_iff_iff.mpr
 rw[decide_eq_true_eq]
 simp only[priceF, Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Price,Quote,Tests.mv,and_assoc]
 rfl
def pricesF(s:Sides)(B U a w m:ℕ):Bool:=
 s.all fun x=>atom x.1 fun b=>atom x.2.1 fun u=>atom x.2.2 fun n=>priceF B U b u n a w m
theorem pricesF_eq:pricesF=prices:=by
 funext s B U a w m
 simp only[pricesF,priceF_eq,prices]
 rfl
def cropF(A U Y₀ m:ℕ):ℕ:=
 atom m fun t=>
  TicketCost18.fastCost4 A U t -ₚ Bevel.Flat.lineF A U (min Y₀ ((3 *ₚ A +ₚ U -ₚ 3 *ₚ t) /ₚ 5)) t
theorem cropF_eq:cropF=cropCost:=by
 funext A U Y₀ m
 simp only[cropF, TicketCost18.fastCost4_eq,cropCost]
 rfl
def slopeF(b u a w m e A U Y₀ M r₁ p q δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w -ₚ u≤a -ₚ b∧2 *ₚ U≤A∧2 *ₚ Y₀≤U) &&
  hot (a -ₚ b) (w -ₚ u) m &&
  Tests.check (fun j=>decide (p *ₚ Biv.TicketCost18.fastCost4 a w (m -ₚ e *ₚ j) +ₚ q *ₚ cropF A U Y₀ (M -ₚ r₁ *ₚ j) ≤
   δ +ₚ p *ₚ Biv.TicketCost18.fastCost4 (a -ₚ b) (w -ₚ u) (m -ₚ (e +ₚ 1) *ₚ j))) (b +ₚ u +ₚ 1)
theorem slopeF_eq : slopeF=slopeMeterTest:=by
 funext b u a w m e A U Y₀ M r₁ p q δ
 simp only[slopeF,slopeMeterTest,cropF_eq]
 rfl
def Step.passF(s:Sides)(B U A W i:ℕ):Step→Bool
 | .direct ⟨a,w,m,e,j,δ⟩=>
  decide (e*(j+178295-132145)+j≤ m*178295) &&
  pricesF s B U a w m &&
  Biv.endTest 132145 i B U a w m e δ &&
  Biv.endTest 132145 j B U a w m e δ &&
  Biv.tokenMeter B U a w m e δ
 | .joint ⟨j,a,w,m,e,c,r,p,q,δ,y⟩=>
  decide (e*(j+178295-132145)+j≤ m*178295∧0<W∧0<r ∧
   r*j≤c*178295∧c*178295≤225*178295+(r-1)*i) &&
  pricesF s B U a w m &&
  slopeEnd 132145 i B U a w m e A W y c r p q δ &&
  slopeEnd 132145 j B U a w m e A W y c r p q δ &&
  slopeF B U a w m e A W y c r p q δ
def scheduleF(s:Sides)(B U A W:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((B+U)*178295< i)
 | i,x::xs=>x.passF s B U A W i && scheduleF s B U A W (x.high+1) xs
def testF(s:Sides)(B U A W:ℕ)(xs:List Step):=
 decide (A+B≤303∧W+U≤132) &&
 s.all (fun x=>decide (Quote (117879^2) x.1 x.2.1 303 132 x.2.2)) &&
 scheduleF s B U A W (132145*B) xs
theorem passF_eq : Step.passF=Step.pass:=by
 funext s B U A W i t
 cases t with
 | direct t=>cases t;simp only[Step.passF,Step.pass,pricesF_eq]
 | joint t=>cases t;simp only[Step.passF,Step.pass,pricesF_eq,slopeF_eq]
theorem scheduleF_eq : scheduleF=schedule:=by
 funext s B U A W i ts
 induction ts generalizing i with
 | nil=>rfl
 | cons z zs ih=>rw[scheduleF,schedule,passF_eq,ih]
def Chart.runF(x:Chart)(xs:List Step):=testF x.sides x.b x.u x.a x.w xs
theorem chartF_eq : Chart.runF=Chart.testify:=by
 funext x xs
 simp only[Chart.runF,Chart.testify,testF,test,scheduleF_eq]
end Aster71.Contact.Window18
end
