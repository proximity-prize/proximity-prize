import ProximityPrize.SubmissionBinaryLower.Bill77Core
import ProximityPrize.SubmissionBinaryLower.Bill77Q1
import ProximityPrize.SubmissionBinaryLower.Bill77Q2
import ProximityPrize.SubmissionBinaryLower.Bill77Q3
import ProximityPrize.SubmissionBinaryLower.Bill77Q4
import ProximityPrize.SubmissionBinaryLower.Bill77JoinA
import ProximityPrize.SubmissionBinaryLower.Bill77JoinB
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
open Polynomial ubQ ufC T60
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {ι : Type*} {A : Finset ι} {v : ι → Site} {x : Scalar77.Point}
theorem uAQK_0 {J:ℕ} (hj:6<=J)
 (r : ∀ a ∈ A,AQKFrame (v a)) (p : ∀ a ∈ A,Pole77 (v a))
 (t : ∀ a ∈ A,Tax77 J (v a))
 (b64:(2:ℤ)^J=64->uAQK_0_h64Totals A v x/\
  Scalar77.uAQK_0_h64Native x/\Scalar77.uAQK_0_h64Unpaid x)
 (b128:(2:ℤ)^J=128->uAQK_0_h128Totals A v x/\
  Scalar77.uAQK_0_h128Native x/\Scalar77.uAQK_0_h128Unpaid x)
 (b256:(2:ℤ)^J=256->uAQK_0_h256Totals A v x/\
  Scalar77.uAQK_0_h256Native x/\Scalar77.uAQK_0_h256Unpaid x)
 (b512:512<=(2:ℤ)^J->uAQK_0_h512Totals A v x/\
  Scalar77.uAQK_0_h512Native x/\Scalar77.uAQK_0_h512Unpaid x):False:=by
 rcases heightCases77 hj with h|h|h|⟨h,_⟩
 ·obtain ⟨s,n,u⟩:=b64 h
  exact uAQK_0_h64 s
   (fun a w => (r a w).q05 (t a w))
   (fun a w => (r a w).q06 (t a w))
   (fun a w => (r a w).q07 (t a w) (p a w) h)
   n u
 ·obtain ⟨s,n,u⟩:=b128 h
  exact uAQK_0_h128 s
   (fun a w => (r a w).q06 (t a w))
   (fun a w => (r a w).q08 (t a w) (p a w) h)
   n u
 ·obtain ⟨s,n,u⟩:=b256 h
  exact uAQK_0_h256 s
   (fun a w => (r a w).q09 (t a w) h)
   (fun a w => (r a w).q10 (t a w) (p a w) h)
   n u
 ·obtain ⟨s,n,u⟩:=b512 h
  exact uAQK_0_h512 s
   (fun a w => (r a w).q11 (t a w) (p a w) h)
   n u
theorem uAQF_0Close (t:uAQF_0Totals A v x)
 (r : ∀ i ∈ A,FlatFrame (v i))
 (a : ∀ i ∈ A,let s:=v i;Vanishing77 s.G s.bb s.u s.n s.D)
 (p : ∀ i ∈ A,Pole77 (v i))
 (h:Scalar77.uAQF_0Core x) (fee:Scalar77.Flat77 x)
 (b:Scalar77.uAQF_0BasePrices x) (price:Scalar77.newsharp_1d6dfb8eb9 x):False:=
 uAQF_0 t
  (fun i w => (r i w).q13 (a i w) (p i w))
  (fun i w => (r i w).q14 (a i w) (p i w))
  (fun i w => (r i w).q15 (a i w) (p i w))
  (Scalar77.uAQF_0Inputs h fee) (Scalar77.uAQF_0Prices b price)
theorem uAQF_1Close (t:uAQF_1Totals A v x)
 (r : ∀ i ∈ A,FlatFrame (v i))
 (a : ∀ i ∈ A,let s:=v i;Vanishing77 s.G s.bb s.u s.n s.D)
 (p : ∀ i ∈ A,Pole77 (v i))
 (h:Scalar77.uAQF_1Core x) (fee:Scalar77.Flat77 x)
 (b:Scalar77.uAQF_1BasePrices x) (price:Scalar77.newsharp_1d6dfb8eb9 x):False:=
 uAQF_1 t
  (fun i w => (r i w).q13 (a i w) (p i w))
  (fun i w => (r i w).q14 (a i w) (p i w))
  (fun i w => (r i w).q15 (a i w) (p i w))
  (Scalar77.uAQF_1Inputs h fee) (Scalar77.uAQF_1Prices b price)
theorem u3lo63_0Close (t:u3lo63_0Totals A v x)
 (r : ∀ i ∈ A,ThirdFrame (v i))
 (a : ∀ i ∈ A,let s:=v i;Nonzero77 s.G s.bb s.u s.n s.D s.ht)
 (h:Scalar77.u3lo63_0Core x) (fee:Scalar77.Shared77 x)
 (b:Scalar77.u3lo63_0BasePrices x) (price:Scalar77.newsharp_6d7d2435cf x):False:=
 u3lo63_0 t
  (fun i w => (r i w).q16 (a i w))
  (fun i w => (r i w).q17 (a i w))
  (fun i w => (r i w).q18 (a i w))
  (fun i w => (r i w).q19 (a i w))
  (fun i w => (r i w).q20 (a i w))
  (Scalar77.u3lo63_0Inputs h fee) (Scalar77.u3lo63_0Prices b price)
theorem u3lo63_1Close (t:u3lo63_1Totals A v x)
 (r : ∀ i ∈ A,ThirdFrame (v i))
 (a : ∀ i ∈ A,let s:=v i;Nonzero77 s.G s.bb s.u s.n s.D s.ht)
 (h:Scalar77.u3lo63_1Core x) (fee:Scalar77.Shared77 x)
 (b:Scalar77.u3lo63_1BasePrices x) (price:Scalar77.newsharp_6d7d2435cf x):False:=
 u3lo63_1 t
  (fun i w => (r i w).q16 (a i w))
  (fun i w => (r i w).q17 (a i w))
  (fun i w => (r i w).q18 (a i w))
  (fun i w => (r i w).q19 (a i w))
  (fun i w => (r i w).q20 (a i w))
  (Scalar77.u3lo63_1Inputs h fee) (Scalar77.u3lo63_1Prices b price)
theorem uACp_0Close {J:ℕ} (tot:uACp_0Totals A v x)
 (r : ∀ i ∈ A,RiseFrame (v i)) (t : ∀ i ∈ A,Rise77 J (v i))
 (h:Scalar77.uACp_0Native x) (b:Scalar77.uACp_0Unpaid x):False:=
 uACp_0 tot (fun i w => (r i w).q04 (t i w)) h b
theorem uACp_1Close {J:ℕ} (tot:uACp_1Totals A v x)
 (r : ∀ i ∈ A,RiseFrame (v i)) (t : ∀ i ∈ A,Rise77 J (v i))
 (h:Scalar77.uACp_1Native x) (b:Scalar77.uACp_1Unpaid x):False:=
 uACp_1 tot (fun i w => (r i w).q41 (t i w)) (fun i w => (r i w).q42 (t i w))
  (fun i w => (r i w).q43 (t i w)) h b
theorem hPayYes73_0Close (t:hPayYes73_0Totals A v x)
 (r : ∀ i ∈ A,MiddleFrame (v i)) (p : ∀ i ∈ A,Pole77 (v i))
 (h:Scalar77.hPayYes73_0Native x) (b:Scalar77.hPayYes73_0Unpaid x):False:=
 hPayYes73_0 t (fun i w => (r i w).q12 (p i w)) h b
theorem uAQK_1Close {J:ℕ} (tot:uAQK_1Totals A v x)
 (r : ∀ i ∈ A,AQKSecond (v i)) (t : ∀ i ∈ A,Tax77 J (v i))
 (h:Scalar77.uAQK_1Native x) (b:Scalar77.uAQK_1Unpaid x):False:=
 uAQK_1 tot (fun i w => (r i w).q44 (t i w)) h b
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
