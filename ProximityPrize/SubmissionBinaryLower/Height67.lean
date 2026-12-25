import ProximityPrize.SubmissionBinaryLower.Minor67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

def Prim67 (a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0→b.eval x=0→c.eval x=0→d.eval x=0→f.eval x=0→g.eval x=0→False

private theorem atRoot67 {a b c d f g l:F[X]} {x:F}
 (u:(a^64*l^2+b^64*l+c^64).eval x=0)
 (v:(d^64*l^2+f^64*l+g^64).eval x=0):
 (det67 a b c d f g).eval x=0:=by
 let t:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
 have dt:t^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
 have grab {A B C₀:F[X]} (h:(A^64*l^2+B^64*l+C₀^64).eval x=0):
    A.eval x*t^2+B.eval x*t+C₀.eval x=0:=by
  simp only [eval_add,eval_mul,eval_pow,←dt] at h
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
  linear_combination h
 have ax:=grab u
 have dx:=grab v
 let P:=a.eval x*f.eval x-b.eval x*d.eval x
 have left:a.eval x*g.eval x-c.eval x*d.eval x= -P*t:=by
  unfold P
  linear_combination a.eval x*dx-d.eval x*ax
 have right:b.eval x*g.eval x-c.eval x*f.eval x=P*t^2:=by
  unfold P
  linear_combination b.eval x*dx-f.eval x*ax
 simp only[det67,eval_sub,eval_mul,eval_pow]
 rw[left,right]
 unfold P;ring

theorem height67 [IsAlgClosed F] {a b c d f g l M:F[X]} {m:ℕ}
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m)
 (dn:det67 a b c d f g≠0) (prim:Prim67 a b c d f g)
 (dl:∀x:F,(derivative l).eval x≠0)
 (mn:M≠0) (inN:M∣a^64*l^2+b^64*l+c^64) (inT:M∣d^64*l^2+f^64*l+g^64):
 (∀x:F,M.rootMultiplicity x≤2) ∧ M.natDegree≤8*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x≤2:=by
  by_contra! bad
  have dv:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
  obtain ⟨za,zb,zc⟩:=flat67 (dl x) (dvd_trans dv inN)
  obtain ⟨zd,zf,zg⟩:=flat67 (dl x) (dvd_trans dv inT)
  exact prim x za zb zc zd zf zg
 refine ⟨cap,?_⟩
 have sub:M∣(det67 a b c d f g)^2:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero dn dn)]
  by_cases z:M.eval x=0
  ·have vanish {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:=atRoot67 (vanish inN) (vanish inT)
   have pd:=(rootMultiplicity_pos dn).mpr (show (det67 a b c d f g).IsRoot x from v)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 have size:=natDegree_le_of_dvd sub (pow_ne_zero 2 dn)
 rw[natDegree_pow] at size
 have:=detBound67 da db dc dd df dg
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
