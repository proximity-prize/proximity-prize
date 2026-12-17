import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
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
variable {C:Finset I} {boost:Bool} (b:Ledger U D P S r t u g ix C boost) (w:Ground M U D P S r t u g)

def tCut50 (D:KerD45Data) (t:K[X]):=
  t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree

def shade49 (D:KerD45Data) (r t u:K[X]) (ix loss c:ℕ) (s:ℤ):Prop:=
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(r.natDegree:ℤ)+9665000000*(t.natDegree:ℤ)+8578710000*(ix:ℤ)+1086000000*(u.natDegree:ℤ)+
    8451200000*(loss:ℤ)≤892780000*(D.n0:ℤ)+17766125*(back49 D r t u:ℤ)+1352000000*(tCut50 D t:ℤ)+s*10000000000+12460000000*(c:ℤ)+2783000000*(Tloss47 D t:ℤ)+200000000*(thinCount6451 D t:ℤ)

def shade51 (D:KerD45Data) (r t u:K[X]) (ix loss c:ℕ) (s:ℤ) (boost:Bool) (hits:ℕ):Prop:=
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(r.natDegree:ℤ)+9665000000*(t.natDegree:ℤ)+8578710000*(ix:ℤ)+1086000000*(u.natDegree:ℤ)+
    8451200000*(loss:ℤ)+
    (if boost then 1574094245*((D.n1:ℤ)-Tloss47 D t)+199945805*(thinCount6451 D t:ℤ)-3000000000*(hits:ℤ) else 0)≤892780000*(D.n0:ℤ)+17766125*(back49 D r t u:ℤ)+1352000000*(tCut50 D t:ℤ)+s*10000000000+12460000000*(c:ℤ)+2783000000*(Tloss47 D t:ℤ)+200000000*(thinCount6451 D t:ℤ)

theorem hitOne51_eq (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K) (C:Finset I)
    (lo:∀i∈C,D.k i=0):
    hitOne51 D P S t j C=((fitsProjective47 D (P j) (S j*t) t).filter fun i=>D.k i=1).card:=by
  let V:=(fitsProjective47 D (P j) (S j*t) t).filter fun i=>D.k i=1
  have h:=flag_sum (fun i=>i∈V)
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter] at h
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro i _
  by_cases e:D.k i=1
  · have ne:i∉C:=by intro hi;have:=lo i hi;omega
    simp [one,kept50,V,flag,e,ne]
  simp [one,kept50,V,flag,e]

theorem shade51_of (D:KerD45Data) (r t U:K[X]) (i loss c hits:ℕ)
    (pay:325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3997480318*D.n0-1214000000*D.n1+
    1302626789*D.n3+7000000*((D.n0:ℤ)+D.n1+D.n3)+8223387500*r.natDegree+
    9665000000*t.natDegree+8578710000*i+1086000000*U.natDegree+8451200000*loss+
    1775430000*D.n1≤3000000000*(hits:ℤ)+1352000000*tCut50 D t+
    5160000000000+12460000000*c+2783000000*Tloss47 D t+200000000*thinCount6451 D t):
    shade51 D r t U i loss c 516 true hits:=by
  have le:thinCount6451 D t≤D.n1:=by
    rw [←sums1 D]
    apply Finset.sum_le_sum
    intro j _
    unfold thinSite6451 one flag
    split_ifs <;> first | omega | grind
  simp only [shade51,ite_true]
  omega

variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
    shade51 D r t u ix l c s boost (hitOne51 D P S t j C) ∧
    c+(S j).natDegree≤ r.natDegree∧1479141≤ good D P S t j C+l)
variable (fm:∀j∈U,1479141≤ good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem fee_bound48 (j:K) (hj:j∈U):
    b.bill M j+8451200000*(max 0 ((good D P S t j C:ℤ)-1479141)) ≤
      s*10000000000-7000000*(bad D:ℤ):=by
  have sp:=b.left49 w ct
  have er:=(b.right w j hj).1
  have sz:=D.hWF_lo
  norm_num [wY] at sz
  unfold R N47.H at sp
  unfold heightH cover N47.H at er
  have lc:=b.lc
  have gd:=natDegree_le_of_dvd a.gt a.tn
  have sd:=(a.base j hj).2.1
  obtain ⟨l,c,z,c1,c2⟩:=ok j hj
  have gd50:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
    (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
  have cap50:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
  unfold shade51 tCut50 at z
  unfold bill bad width
  cases boost <;> simp only [tipLimit51,tipRebate51,ite_true,Bool.false_eq_true,ite_false,add_zero] at z sp er <;> lia

theorem side48 (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
    gram (b.sites M) b.row j k≤ s*10000000000-7000000*(bad D:ℤ) ∧
    (s≤516→1480000< good D P S t j C→1480000< good D P S t k C →
      gram (b.sites M) b.row j k ≤ -1000000000000):=by
  have jp:=b.fee_bound48 a w ct ok fm cn j hj
  have kp:=b.fee_bound48 a w ct ok fm cn k hk
  have js:1479141≤ good D P S t j C+loss:=fm j hj
  have ks:1479141≤ good D P S t k C+loss:=fm k hk
  have pair:=b.pair a w j hj k hk ne
  unfold bill width at jp kp
  unfold width at pair
  rw [gs]
  lia

theorem top48 (ar:Area D) (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ min 20000 (12000+2*(D.n0+D.n1)))
    (sl:s≤516) (j:K) (hj:j∈U):
    gram (b.sites M) b.row j j≤7250000000000000 ∧
    (bad D≤24000→ gram (b.sites M) b.row j j≤6100000000000000):=by
  have jp:=b.fee_bound48 a w ct ok fm cn j hj
  have js:1479141≤ good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  obtain ⟨low,high,exc,cap,_,dense⟩:=ar
  unfold bill width at jp
  unfold heightH cover at er
  rw [gs]
  rw [bad] at jp ⊢
  lia

end Ledger

end
end Graph47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
