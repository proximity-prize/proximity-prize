import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 350000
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

def tCut50 (D:KerD45Data) (t:K[X]):=
  t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree

def shade49 (D:KerD45Data) (r t u:K[X]) (ix loss c:ℕ) (s:ℤ):Prop:=
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(r.natDegree:ℤ)+9665000000*(t.natDegree:ℤ)+8578710000*(ix:ℤ)+1086000000*(u.natDegree:ℤ)+
    8451200000*(loss:ℤ)≤892780000*(D.n0:ℤ)+17766125*(back49 D r t u:ℤ)+1352000000*(tCut50 D t:ℤ)+s*10000000000+12460000000*(c:ℤ)+2783000000*(Tloss47 D t:ℤ)

variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
    shade49 D r t u ix l c s ∧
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
  unfold shade49 tCut50 at z
  unfold bill bad width
  lia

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
