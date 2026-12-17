import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
import ProximityPrize.SubmissionBinaryLower.FourthColorMass48
import ProximityPrize.SubmissionBinaryLower.FourthColorCancel48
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

theorem shade_count51 (boost:Bool) (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (p:Projective47 D U P S r t u ix loss)
    (tp:TInput47 D t) (res50:∀n:Projective47.Normal D t,t^19*n.G^6∣D.ResY)
    (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
    (small:t.natDegree+ix≤9000)
    (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ min 20000 (12000+2*(D.n0+D.n1)))
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (s:ℤ) (B:ℕ) (sl:s≤516) (ts:Graph47.Ledger.tier D s B)
    (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
    (ok:∀i∈U,∃l:ℕ,Graph47.Ledger.shade51 D r t u ix l
      (EuclideanDomain.gcd (S i) (P i)).natDegree s boost (Graph47.Ledger.hitOne51 D P S t i excl50) ∧
      l≤ loss∧1479141≤((fitsProjective47 D (P i) (S i*t) t)\excl50).card+l):
    U.card≤ B+45000:=by
  obtain ⟨V,sub,sz,A,C,h,a,clean⟩:=normalizeGraph48 ct tp res50 p pair
  obtain ⟨e⟩:=a.ledger ct cap (Graph47.infReady47 ct (by omega) ha hb) excl50 zero boost
  obtain ⟨M,w⟩:=Graph47.ground (U:=V) (D:=D) (P:=A) (S:=C)
    (r:=r) (t:=t) (u:=u) (g:=h)
  have news(i:K)(hi:i∈V): ∃l c:ℕ,Graph47.Ledger.shade51 D r t u ix l c s boost (Graph47.Ledger.hitOne51 D A C t i excl50) ∧
      c+(C i).natDegree≤ r.natDegree∧l≤ loss∧1479141≤ Graph47.Ledger.good D A C t i excl50+l:=by
    obtain ⟨l,pay,fee,fit⟩:=ok i (sub hi)
    have subfit:=Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl excl50)
    refine ⟨l,_,?_,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card subfit) _)⟩
    have more:Graph47.Ledger.hitOne51 D P S t i excl50≤Graph47.Ledger.hitOne51 D A C t i excl50:=by
      apply Finset.sum_le_sum
      intro j _
      apply Nat.mul_le_mul_left
      unfold Graph47.kept50 flag
      split_ifs with x y
      · exact le_rfl
      · exact False.elim (y (subfit x))
      all_goals exact Nat.zero_le _
    unfold Graph47.Ledger.shade51 at pay ⊢
    split_ifs at pay ⊢ <;> omega
  have main:=e.mass48 a w ct ar span cn s B sl ts (fun i hi=>by
    obtain ⟨_,_,_,_,fee,fit⟩:=news i hi
    exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
    obtain ⟨l,c,price,de,_,fit⟩:=news i hi
    exact ⟨l,c,price,de,fit⟩)
  omega

theorem shade_count49 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (p:Projective47 D U P S r t u ix loss)
    (tp:TInput47 D t) (res50:∀n:Projective47.Normal D t,t^19*n.G^6∣D.ResY)
    (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
    (small:t.natDegree+ix≤9000)
    (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ min 20000 (12000+2*(D.n0+D.n1)))
    (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
    (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
    (s:ℤ) (B:ℕ) (sl:s≤516) (ts:Graph47.Ledger.tier D s B)
    (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
    (ok:∀i∈U,∃l:ℕ,Graph47.Ledger.shade49 D r t u ix l
      (EuclideanDomain.gcd (S i) (P i)).natDegree s ∧
      l≤ loss∧1479141≤((fitsProjective47 D (P i) (S i*t) t)\excl50).card+l):
    U.card≤ B+45000:=by
  apply shade_count51 false ct cap ar p tp res50 pair small span ha hb s B sl ts excl50 cn zero
  simpa only [Graph47.Ledger.shade51,Graph47.Ledger.shade49,Bool.false_eq_true,ite_false,add_zero] using ok

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
