import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 430000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom

noncomputable def UnitExcess72 (D:KerD45Data):ℤ:=
 341668128000-1100000*((D.W_F:ℤ)-5242874)-20000*(back49 D 1 1 1:ℤ)-
  1433000*D.n0-1403000*D.n1+1346750*D.n3
def UnitGood72 (D:KerD45Data):Prop:=
 0<UnitExcess72 D ∧ D.n0+D.n1+D.n3≤16500 ∧
 UnitExcess72 D+8000*((D.n0:ℤ)+D.n1+D.n3)≤237000000+90*(back49 D 1 1 1:ℤ) ∧
 UnitExcess72 D+8000*((D.n0:ℤ)+D.n1+D.n3)≤283000000

theorem unitRate72 (l c:ℕ) (ps:UnitGood72 D) (sm:c≤D.n0) {B:ℕ}
  (ofr:UnitOffer72 l c B):
  ∃s:ℤ,Graph47.Ledger.unitQuote72 D (2*(l+1921)) s (B-7571) ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+1921) s c:=by
 obtain ⟨a,r,lr,credit,low,high⟩:=ofr
 obtain ⟨base,ex,p,q⟩:=ps
 have hx:HeightSlack47 D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 have wh:=D.hWF_lo
 unfold wY at wh
 have facts: ∃y w:ℤ,UnitChain72 (y-a) w B c ∧
    1000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*(l+1921))-2*1479061-1048575)≤
    1000*w+2726*((D.n0:ℤ)+D.n1+D.n3) ∧
    UnitExcess72 D+8000*((D.n0:ℤ)+D.n1+D.n3)≤10000*(y-430000):=by
  by_cases g:255550≤back49 D 1 1 1
  ·refine ⟨458300,497407+2*r,high,?_,by clear * - q;omega⟩
   unfold N47.H
   unfold UnitExcess72 at base
   clear * - wh g lr base
   omega
  refine ⟨456000,502053+2*r,low,?_,by clear * - p g; omega⟩
  unfold N47.H
  unfold UnitExcess72 at base
  clear * - wh lr base
  omega
 obtain ⟨y,w,ticket,hw,cash⟩:=facts
 obtain ⟨N,hN,s,d,m,e,x,b,p',u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket ((D.n0:ℤ)+D.n1+D.n3) (by clear * - sm;omega) (by clear * - ex;omega)
 unfold Graph47.Ledger.unitQuote72 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  clear * - hN u v
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,b,p',u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - hw u4;omega
 ·clear * - u5;omega
 clear * - cash ka sm credit
 unfold UnitExcess72 at cash
 omega
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
