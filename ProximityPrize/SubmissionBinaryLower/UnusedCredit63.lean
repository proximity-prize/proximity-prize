import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace B6407NativePlace.Fourth47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {D:KerD45Data}
def Credited63 (D:KerD45Data) (c:ℕ):Prop :=
 340136128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      4300000000000+1600000000*((D.n0:ℤ)-c)+20000000*(back49 D 1 1 1:ℤ)
theorem Area.credited54 (ar:Area D) {c:ℕ} (ps:Credited63 D c) (l:ℕ) (sm:c≤D.n0) {a:ℤ} {B:ℕ}
  (ticket:Ticket54 a B) (buy:Credit54 a l c):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+1201)) s (B-7251) ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+1201) s c:=by
 obtain ⟨ll,_,cc,ia⟩:=buy
 have ht:=ar.ok.2
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 obtain ⟨s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega) (by omega)
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only[hx,natDegree_one]
 refine ⟨s,⟨d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - u4 u2 ll sm ht;omega
 ·clear * - u5;omega
 unfold Credited63 at ps
 clear * - ps ka sm ia
 omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
