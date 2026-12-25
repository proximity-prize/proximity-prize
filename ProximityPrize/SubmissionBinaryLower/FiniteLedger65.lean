import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
theorem split65 (M:Finset L) (f:Option L→ℕ) :
  (∑v∈M.image some,f v)=(∑v∈M,f (some v)):=by
 rw[Finset.sum_image (show Function.Injective (some:L→ Option L) from
  fun _ _ h=>Option.some.inj h).injOn]
def funds65 (M:Finset L) := ∑v∈M.image some,(b.d v).d.cost
def reward65 (M:Finset L) (i:K) := ∑v∈M.image some,(b.d v).credit i
def tally65 (M:Finset L) (i j:K) := ∑v∈M.image some,(b.d v).cnt i j
include w
theorem left4965 :
  b.funds65 M+20000000*back49 D r t u+10000^2*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)+
   3050000000*D.n0+1420000000*D.n1+2580250000*Tloss47 D t+820250000*C.card ≤
  10000^2*(resultant47 D).natDegree+3870250000*2097152+3229750000*D.n3+200000*b.charge:=by
 have grid:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.spend i
 have far0:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).1
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,pilot_sum,saved50,Finset.sum_const,
  Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at grid far0
 have ub:=upto M (resultant47 D)
 have pay:=w.spend
 rw[funds65,charge,split65,split_fin M w.grid]
 have cash:20000000*back49 D r t u≤∑v∈M,gain49 D r t u v:=by
  simp only[gain49,←Finset.mul_sum]
  apply Nat.mul_le_mul_left
  unfold back49
  have rr:rebate49 D r (t^2*u)≤∑v∈M,refund49 D r (t^2*u) v:=
   Finset.sum_le_sum_of_subset w.cash
  have le (a b:ℕ):a≤ a-b+b:=by omega
  have de:=Finset.sum_le_sum (s:=M) fun v _=>le
   (refund49 D r (t^2*u) v) (ord v u+9*ord v t)
  simp only[Finset.sum_add_distrib,←Finset.mul_sum] at de
  have ut:=upto_ord M u
  have tt:=upto_ord M t
  omega
 rw[split_fin M w.grid] at ub pay cash
 omega
theorem right65 (j:K) (hj:j∈U) :
  10000*(hval D P S t j).natDegree+40500*good D P S t j C+9500*D.n3+b.charge ≤
   b.reward65 M j+10000*(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree ) ∧
  b.tally65 M j j+2*good D P S t j C≤(hval D P S t j).natDegree+4*(D.n0+D.n1):=by
 have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).1
 have g2:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).2
 have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).1
 have f2:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).2
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,fits_sum] at g1 g2 f1
 have pay:=w.debit
 have ub:=w.hdeg j hj
 rw[split_fin M w.grid] at ub pay
 constructor
 ·rw[charge,reward65,split65,split_fin M w.grid]
  omega
 ·rw[tally65,split65,split_fin M w.grid]
  omega
include a
theorem pair65 (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k) :
  b.tally65 M j k+r.natDegree≤(dif P S j k).natDegree:=by
 have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.atp i j hj k hk ne
 have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).2.2 j hj k hk ne
 simp only[Finset.sum_add_distrib] at g1 f1
 have pay:=w.dr
 have ub:=upto_ord M (dif P S j k)
 rw[split_fin M w.grid] at ub pay
 rw[tally65,split65,split_fin M w.grid]
 omega
def sites65 (M:Finset L):=active (M.image some) fun v=>(b.d v).d
theorem gs65 (M:Finset L) (i j:K) :
  gram (b.sites65 M) b.row i j=(b.funds65 M:ℤ)+10000000000*(b.tally65 M i j:ℤ)-
   100000*((b.reward65 M i:ℤ)+(b.reward65 M j:ℤ)):=by
 unfold gram sites65 active row funds65 tally65 reward65
 rw[Finset.sum_sigma]
 push_cast
 simp only[Slot47.trace,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

def β65 (D:KerD45Data):ℕ:=D.W_F-5242874-(D.gj 2).natDegree
def γ65 (D:KerD45Data):ℕ:=D.W_F-3145724-(D.gj 1).natDegree
def bonus65 (D:KerD45Data):ℤ:=(R D:ℤ)-(resultant47 D).natDegree-10*((β65 D:ℤ)+γ65 D+2)
def alt65 (D:KerD45Data) (r t u:K[X]) (i l g:ℕ):Prop:=
 -336332128000+1100000*((D.W_F:ℤ)-5242874)+20000*(rebate49 D r (t^2*u):ℤ)+
    3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
    1120000*u.natDegree-8400000*i-5519750*Tloss47 D t-8100000*l+12000000*g+100000*(bonus65 D-53000)≤0
def drop65 (D:KerD45Data) (P S:K→K[X]) (t:K[X]) (ix:ℕ) (i:K):=
 heightH D S t ix i-(hval D P S t i).natDegree
def off65 (P S:K→K[X]) (t:K[X]) (ix:ℕ) (i j:K):=
 width S t ix i j-(dif P S i j).natDegree
def poor65 (D:KerD45Data) (P S:K→K[X]) (r t u:K[X]) (ix:ℕ) (C:Finset I) (i:K):Prop:=
 ∃ l k:ℕ,l≤D.n0 ∧ k+(S i).natDegree≤r.natDegree ∧
  1477700≤good D P S t i C+l+Tloss47 D t ∧ ¬alt65 D r t u ix l k
def bill65 (M:Finset L) (i:K):ℤ:=(b.funds65 M:ℤ)+10000000000*((width S t ix i i:ℤ)-r.natDegree)-200000*b.reward65 M i
include a w
theorem fee65 (cn:C.card=D.n0) {i:K} (hi:i∈U) (e:poor65 D P S r t u ix C i):
 b.bill65 M i ≤ 1000000000*(2*(drop65 D P S t ix i:ℤ)-β65 D-γ65 D-2*ix-200):=by
 have sp:=b.left4965 w
 have er:=(b.right65 w i hi).1
 have sz:=D.hWF_lo
 norm_num[wY] at sz
 have gd:=natDegree_le_of_dvd a.gt a.tn
 obtain ⟨l,k,lm,lk,fit,no⟩:=e
 unfold alt65 bonus65 R N47.H at no
 unfold back49 at sp
 unfold bill65 width drop65 heightH cover N47.H
 omega
end Ledger
end
end Graph47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
