import ProximityPrize.SubmissionBinaryLower.FiniteLedger65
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

theorem dif2_65 (P S:K→K[X]) (i j:K):
 (dif P S i j)^2=(P i)^2*(S j)^2-(P j)^2*(S i)^2:=by
 rw[dif,CharTwo.add_sq,mul_pow,mul_pow,sub_eq_add_neg,CharTwo.neg_eq]
theorem triple65 (D:KerD45Data) (P S:K→K[X]) (t:K[X]) (i j k:K):
 D.gj 2*(dif P S i j)^2*(dif P S i k)^2*(dif P S j k)^2=
 hval D P S t i*(S j)^2*(S k)^2*(dif P S j k)^2-
 hval D P S t j*(S i)^2*(S k)^2*(dif P S i k)^2+
 hval D P S t k*(S i)^2*(S j)^2*(dif P S i j)^2:=by
 simp only[dif2_65,hval,liftH]
 ring
theorem double65 (D:KerD45Data) (P S:K→K[X]) (t:K[X]) (i j:K):
 D.gj 2*(dif P S i j)^2*((P i)^2*(S j)^2+(P j)^2*(S i)^2)+
 D.gj 1*t^2*(dif P S i j)^2*(S i)^2*(S j)^2=
 hval D P S t i*(S j)^4-hval D P S t j*(S i)^4:=by
 simp only[dif2_65,hval,liftH]
 ring
def near65 (D:KerD45Data) (P S:K→K[X]) (t:K[X]) (ix n:ℕ) (i j:K):Prop:=
 n≤4*off65 P S t ix i j+min (β65 D) (γ65 D+2*ix)
theorem flip65 {i j:K} {n:ℕ} (h:near65 D P S t ix n i j):near65 D P S t ix n j i:=by
 unfold near65 off65 width dif at *
 rw[add_comm (P j*S i)]
 omega
include a
theorem chain65 {i j k:K} {n:ℕ} (hi:i∈U) (hj:j∈U) (hk:k∈U) (ne:j≠k)
 (p:near65 D P S t ix n i j) (q:near65 D P S t ix n i k):near65 D P S t ix n j k:=by
 have e:dif P S j k*S i=dif P S i k*S j-dif P S i j*S k:=by
  have minus (x y:K[X]):x+y=x-y:=by rw[sub_eq_add_neg,CharTwo.neg_eq]
  unfold dif
  rw[minus (P j*S k),minus (P i*S j),minus (P i*S k)]
  ring
 have h:=natDegree_sub_le (dif P S i k*S j) (dif P S i j*S k)
 rw[←e,natDegree_mul (a.dn hj hk ne) (a.base _ hi).1] at h
 have h1:=h.trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have x:=a.dd hi hj
 have y:=a.dd hi hk
 unfold near65 off65 at p q ⊢
 unfold width at x y p q ⊢
 omega
theorem two65 {i j:K} {n:ℕ} (hi:i∈U) (hj:j∈U) (ne:i≠j)
 (bn:D.gj 1≠0)
 (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
 (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
 (lt:γ65 D+2*ix<β65 D)
 (li:n+(hval D P S t i).natDegree≤heightH D S t ix i)
 (lj:n+(hval D P S t j).natDegree≤heightH D S t ix j):
 near65 D P S t ix n i j:=by
 have x:=a.dd hi hj
 have e:=double65 D P S t i j
 rw[←show (dif P S i j)^2=(P i)^2*(S j)^2+(P j)^2*(S i)^2 by rw[dif,CharTwo.add_sq,mul_pow,mul_pow]] at e
 have h:=natDegree_sub_le (hval D P S t i*(S j)^4) (hval D P S t j*(S i)^4)
 rw[←e] at h
 have he:=a.dn hi hj ne
 have h1:=(a.base i hi).1
 have h2:=(a.base j hj).1
 have bnd:=h.trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have lt2:(D.gj 2*(dif P S i j)^2*(dif P S i j)^2).natDegree<
    (D.gj 1*t^2*(dif P S i j)^2*(S i)^2*(S j)^2).natDegree:=by
  simp only[natDegree_mul,mul_ne_zero_iff,pow_ne_zero,he,h1,h2,D.g2_ne_zero,bn,a.tn,ne_eq,
   not_false_eq_true,and_self,natDegree_pow]
  unfold width at x
  unfold β65 γ65 at lt
  omega
 rw[natDegree_add_eq_right_of_natDegree_lt lt2] at bnd
 simp only[natDegree_mul,mul_ne_zero_iff,pow_ne_zero,he,h1,h2,bn,a.tn,ne_eq,
   not_false_eq_true,and_self,natDegree_pow] at bnd
 unfold near65 off65
 rw[min_eq_right lt.le]
 unfold γ65
 unfold β65 γ65 at lt
 unfold width at x ⊢
 unfold heightH cover N47.H at li lj
 omega
theorem three65 {i j k:K} {n:ℕ} (hi:i∈U) (hj:j∈U) (hk:k∈U) (ij:i≠j) (ik:i≠k) (jk:j≠k)
 (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
 (le:β65 D≤γ65 D+2*ix)
 (li:n+(hval D P S t i).natDegree≤heightH D S t ix i)
 (lj:n+(hval D P S t j).natDegree≤heightH D S t ix j)
 (lk:n+(hval D P S t k).natDegree≤heightH D S t ix k):
 near65 D P S t ix n i j ∨ near65 D P S t ix n i k ∨ near65 D P S t ix n j k:=by
 have x:=a.dd hi hj
 have y:=a.dd hi hk
 have z:=a.dd hj hk
 have m:=a.dn hi hj ij
 have o:=a.dn hi hk ik
 have p:=a.dn hj hk jk
 have si:=(a.base i hi).1
 have sj:=(a.base j hj).1
 have sk:=(a.base k hk).1
 have e:=triple65 D P S t i j k
 have bnd:=(congrArg Polynomial.natDegree e).le.trans ((natDegree_add_le _ _).trans (max_le_max (natDegree_sub_le _ _) (le_refl _)))
 simp only[natDegree_mul,mul_ne_zero_iff,pow_ne_zero,m,o,p,si,sj,sk,D.g2_ne_zero,a.hn hi,a.hn hj,a.hn hk,ne_eq,not_false_eq_true,and_self,natDegree_pow] at bnd
 unfold near65 off65 width
 rw[min_eq_left le]
 unfold width at x y z
 unfold heightH cover N47.H at li lj lk
 unfold β65 at le ⊢
 omega
end Ledger
end
end Graph47
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
