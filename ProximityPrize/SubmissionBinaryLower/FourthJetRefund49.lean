import ProximityPrize.SubmissionBinaryLower.RootD53
import ProximityPrize.SubmissionBinaryLower.Light54
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open B6407Prefix.Jet49
/- At a zero of the pole polynomial the finite ledger uses the blank slot.
The cost of order t at the fixed pole is at most 25t.  The ledger has
already debited 9t, leaving 5*25t-9t=116t to charge against a pole of
order 2t. Seven units on a low node are reserved for the pilot. -/
def poleCash53 (R c p i:ℕ):ℕ :=
 if p=0 then 0 else 5*R-(100*c+58*p+7*i)
def refund49 (D:KerD45Data) (r pole:K[X]) (v:L):=
 max (guarded51 v ((D.gj 2).map jK) ((D.gj 1).map jK) (rootMultiplicity v (D.ResY.map jK))
  (34+11*rootMultiplicity v (Ndom.map jK)+31*(squarePolarAllowance D v).toNat+
   20*rootMultiplicity v (r.map jK)+8*rootMultiplicity v (pole.map jK))
  (9*rootMultiplicity v (pole.map jK)))
  (max (if rootMultiplicity v (r.map jK)=0∧rootMultiplicity v (pole.map jK)=0 ∧
     rootMultiplicity v (Ndom.map jK)=0 then
   creditD53 v (rootMultiplicity v (D.ResY.map jK)) ((D.gj 2).map jK)
    ((D.gj 1).map jK) ((D.f0.coeff 2).map jK)
  else poleCash53 (rootMultiplicity v (D.ResY.map jK)) (rootMultiplicity v (r.map jK))
   (rootMultiplicity v (pole.map jK)) (squarePolarAllowance D v).toNat)
   (if rootMultiplicity v (r.map jK)=0∧rootMultiplicity v (pole.map jK)=0 then
    Light54.cash D v (rootMultiplicity v (D.ResY.map jK))
     (25+20*rootMultiplicity v (Ndom.map jK)+31*(squarePolarAllowance D v).toNat)
    else 0))
theorem minRefund51 {d u lead src mode det dir r0 r1 ds:ℤ} {p h a o:ℕ}
  (dm:det=2*d) (dr:dir=det+u-r0) (ln:0≤lead) (sn:0≤src) (b0:0≤mode)
  (ro:(p:ℤ)=11*(h:ℤ)+lead+src+4*dir)
  (rr:r1=0∨r1=lead) (sel:ds=r0-u) :
  8*(d-2*(a:ℤ)-(o:ℤ))-4*(ds+(a:ℤ))+r1-34-31*mode ≤
  ((p-(34+11*h+31*mode.toNat+20*a+8*o):ℕ):ℤ) :=by
 omega
def rebate49 (D:KerD45Data) (r pole:K[X]):=
 ∑v∈(D.ResY.map jK).roots.toFinset,refund49 D r pole v
theorem refund49_sum (D:KerD45Data) (r pole:K[X]) (S:Finset L):
  (∑v∈S,refund49 D r pole v)≤ rebate49 D r pole:=by
 let V:=(D.ResY.map jK).roots.toFinset
 have eq:(∑v∈V∪S,refund49 D r pole v)=rebate49 D r pole:=by
  symm
  apply Finset.sum_subset (show V⊆V∪S from Finset.subset_union_left)
  intro z _ h
  have e:rootMultiplicity z (D.ResY.map jK)=0:=by
   rw [←count_roots]
   exact Multiset.count_eq_zero.mpr fun m=>h (Multiset.mem_toFinset.mpr m)
  unfold refund49
  rw [e]
  have zz (u v w:ℕ):poleCash53 0 u v w=0:=by unfold poleCash53;split<;>omega
  have zc (a b f:L[X]):creditD53 z 0 a b f=0:=by simp [creditD53]
  have cl (u i:ℕ):Light54.cash D z 0 (25+20*u+31*i)=0:=by unfold Light54.cash;split<;>omega
  rw [zz,zc,ite_self,cl,ite_self,max_self,max_eq_left (Nat.zero_le _)]
  rw [guarded51,(cash_cap51).2 (by omega)]
  omega
 exact (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans_eq eq
def back49 (D:KerD45Data) (r t u:K[X]):=
 rebate49 D r (t^2*u) - (u.natDegree+9*t.natDegree)
