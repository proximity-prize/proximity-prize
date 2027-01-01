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
private def priceCore(a' w':ℕ)(hdr:Bool)(b u n:ℕ):Bool:=
 let v:=2 *ₚ u -ₚ 5
 let r1:=33 *ₚ v
 let r2:=40 *ₚ (b -ₚ 1)
 let r:=bif Nat.ble r1 r2 then r2 else r1
 atom (v *ₚ (20 *ₚ v *ₚ (6 *ₚ u *ₚ a' +ₚ 6 *ₚ w' *ₚ b) +ₚ 12 *ₚ u *ₚ w' *ₚ r -ₚ 220 *ₚ u *ₚ w' *ₚ v)) fun t=>
 let bound:=720 *ₚ n
 Nat.blt (13895458641 *ₚ t) bound || (hdr && Nat.blt (7745500000 *ₚ t) bound)
def priceF(B U b u n a w m:ℕ):Bool:=
 atom (a +ₚ (B -ₚ 1)) fun a'=>
 atom (w +ₚ (U -ₚ 3)) fun w'=>
 let hdr:=Nat.ble a' 7652 && Nat.blt ((m +ₚ (B +ₚ U)) *ₚ 178295 +ₚ (a' +ₚ w') *ₚ 102332) 2130706433
 priceCore a' w' hdr b u n
theorem priceF_eq(B U b u n a w m:ℕ):priceF B U b u n a w m=decide (Price B U b u n a w m):=by
 have hmax (x y:ℕ):(bif Nat.ble x y then y else x)=max x y:=by
  by_cases h:x≤y
  · rw[Nat.ble_eq.mpr h,max_eq_right h];rfl
  · have hf:Nat.ble x y=false:=by cases hq:Nat.ble x y;rfl;exact absurd (Nat.ble_eq.mp hq) h
    rw[hf,max_eq_left (Nat.le_of_not_ge h)];rfl
 unfold priceF priceCore
 change (Nat.blt (13895458641 * _) _ || _) = _
 simp only[hmax]
 apply Bool.eq_iff_iff.mpr
 rw[decide_eq_true_eq]
 simp only[Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Price,Quote,Tests.mv,and_assoc]
 rfl
def pricesF(s:Sides)(B U a w m:ℕ):Bool:=
 atom (a +ₚ (B -ₚ 1)) fun a'=>
 atom (w +ₚ (U -ₚ 3)) fun w'=>
 match Nat.ble a' 7652 && Nat.blt ((m +ₚ (B +ₚ U)) *ₚ 178295 +ₚ (a' +ₚ w') *ₚ 102332) 2130706433 with
 | true => s.all fun x=>atom x.1 fun b=>atom x.2.1 fun u=>atom x.2.2 fun n=>priceCore a' w' true b u n
 | false => s.all fun x=>atom x.1 fun b=>atom x.2.1 fun u=>atom x.2.2 fun n=>priceCore a' w' false b u n
theorem pricesF_eq:pricesF=prices:=by
 funext s B U a w m
 unfold pricesF prices
 have hmatch : ∀ (c : Bool) (f : Bool → Bool), (match c with | true => f true | false => f false) = f c := fun c _ => by cases c <;> rfl
 change (match (Nat.ble (a +ₚ (B -ₚ 1)) 7652 && Nat.blt ((m +ₚ (B +ₚ U)) *ₚ 178295 +ₚ ((a +ₚ (B -ₚ 1)) +ₚ (w +ₚ (U -ₚ 3))) *ₚ 102332) 2130706433) with | true => List.all s (fun x=>priceCore (a +ₚ (B -ₚ 1)) (w +ₚ (U -ₚ 3)) true x.1 x.2.1 x.2.2) | false => List.all s (fun x=>priceCore (a +ₚ (B -ₚ 1)) (w +ₚ (U -ₚ 3)) false x.1 x.2.1 x.2.2)) = _
 rw [hmatch (f := fun b => List.all s (fun x => priceCore (a +ₚ (B -ₚ 1)) (w +ₚ (U -ₚ 3)) b x.1 x.2.1 x.2.2))]
 change List.all s (fun x=>priceF B U x.1 x.2.1 x.2.2 a w m) = _
 congr 1;funext x
 exact priceF_eq B U x.1 x.2.1 x.2.2 a w m
def cropF(A U Y₀ m:ℕ):ℕ:=
 atom m fun t=>
  TicketCost18.fastCost4 A U t -ₚ Bevel.Flat.lineF A U (min Y₀ ((3 *ₚ A +ₚ U -ₚ 3 *ₚ t) /ₚ 5)) t
theorem cropF_eq:cropF=cropCost:=by
 funext A U Y₀ m
 simp only[cropF, TicketCost18.fastCost4_eq,cropCost]
 rfl
def slopeF(b u a w m e A U Y₀ M r₁ p q δ:ℕ):=
 atom (a -ₚ b) fun a'=>atom (w -ₚ u) fun w'=>atom (e +ₚ 1) fun e1=>
 Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble w' a' && Nat.ble (2 *ₚ U) A && Nat.ble (2 *ₚ Y₀) U &&
  hot a' w' m &&
  Tests.check (fun j=>Nat.ble (p *ₚ Biv.TicketCost18.fastCost4 a w (m -ₚ e *ₚ j) +ₚ q *ₚ cropF A U Y₀ (M -ₚ r₁ *ₚ j))
   (δ +ₚ p *ₚ Biv.TicketCost18.fastCost4 a' w' (m -ₚ e1 *ₚ j))) (b +ₚ u +ₚ 1)
theorem slopeF_eq : slopeF=slopeMeterTest:=by
 funext b u a w m e A U Y₀ M r₁ p q δ
 unfold slopeF slopeMeterTest
 change ((Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble (w-u) (a-b) && Nat.ble (2*U) A && Nat.ble (2*Y₀) U) && hot (a-b) (w-u) m && Tests.check _ _) = _
 have h0:(Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble (w-u) (a-b) && Nat.ble (2*U) A && Nat.ble (2*Y₀) U) =
   decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧2*U≤A∧2*Y₀≤U):=by
  apply Bool.eq_iff_iff.mpr;simp only[Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc]
 have h1:(fun j=>Nat.ble (p *ₚ Biv.TicketCost18.fastCost4 a w (m -ₚ e *ₚ j) +ₚ q *ₚ cropF A U Y₀ (M -ₚ r₁ *ₚ j))
   (δ +ₚ p *ₚ Biv.TicketCost18.fastCost4 (a -ₚ b) (w -ₚ u) (m -ₚ (e +ₚ 1) *ₚ j))) =
   (fun j=>decide (p * Biv.TicketCost18.fastCost4 a w (m - e * j) + q * cropCost A U Y₀ (M - r₁ * j) ≤
    δ + p * Biv.TicketCost18.fastCost4 (a - b) (w - u) (m - (e + 1) * j))):=by
  funext j;apply Bool.eq_iff_iff.mpr
  simp only[Nat.ble_eq,decide_eq_true_eq,cropF_eq];rfl
 rw[h0,h1];rfl
def tokenMeterF(b u a w m e δ:ℕ):Bool:=
 atom (a -ₚ b) fun a'=>atom (w -ₚ u) fun w'=>atom (e +ₚ 1) fun e1=>
 (Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble w' a') &&
  hot a' w' m &&
  Tests.check (fun j=>Nat.ble (Biv.TicketCost18.fastCost4 a w (m -ₚ e *ₚ j))
   (δ +ₚ Biv.TicketCost18.fastCost4 a' w' (m -ₚ e1 *ₚ j))) (b +ₚ u +ₚ 1)
theorem tokenMeterF_eq : tokenMeterF = Biv.tokenMeter := by
 funext b u a w m e δ
 unfold tokenMeterF Biv.tokenMeter
 change ((Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble (w - u) (a - b)) && hot (a - b) (w - u) m && Tests.check _ _) = _
 have h0 : (Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble (w - u) (a - b)) = decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) := by
  apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, and_assoc]
 have h1 : (fun j=>Nat.ble (Biv.TicketCost18.fastCost4 a w (m -ₚ e *ₚ j)) (δ +ₚ Biv.TicketCost18.fastCost4 (a -ₚ b) (w -ₚ u) (m -ₚ (e +ₚ 1) *ₚ j))) =
   (fun j=>decide (Biv.TicketCost18.fastCost4 a w (m - e * j) ≤ δ + Biv.TicketCost18.fastCost4 (a - b) (w - u) (m - (e + 1) * j))) := by
  funext j; apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq, decide_eq_true_eq]; rfl
 rw [h0, h1]; rfl
def Step.passF(s:Sides)(B U A W i:ℕ):Step→Bool
 | .direct ⟨a,w,m,e,j,δ⟩=>
  decide (e*(j+178295-132145)+j≤ m*178295) &&
  pricesF s B U a w m &&
  Biv.endTest 132145 i B U a w m e δ &&
  Biv.endTest 132145 j B U a w m e δ &&
  tokenMeterF B U a w m e δ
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
 | direct t=>cases t;simp only[Step.passF,Step.pass,pricesF_eq,tokenMeterF_eq]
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
