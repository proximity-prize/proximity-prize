import ProximityPrize.SubmissionBinaryLower.ProbeSpecial72
import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial B6444Field B6430Wall1Hasse2
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem ratio72 {J e m q:F[X]} (hs:Sparse m) (hz:m.coeff 0=0)
 (eq:J=m*e+q) (bound:e.natDegree≤q.natDegree) (i:ℕ):
 (hasseD i J e).natDegree≤e.natDegree+q.natDegree:=by
 have sm:∀n:ℕ,(m^4).coeff n≠0→∃j,n=2^j:=by
  intro n nz
  by_cases nn:n=0
  ·subst n
   obtain ⟨u,hu,h⟩:=support_pow m 2 0 nz
   rw[show u=0 by norm_num at hu;omega,hz] at h
   contradiction
  exact (hs.twist 2) n (by omega) nz
 have le:4*(2^0*e.natDegree)≤(q^4).natDegree:=by rw[natDegree_pow];omega
 have pow:J^4=m^4*e^4+q^4:=by
  rw[eq,show 4=2^2 by decide,add_pow_char_pow _ _ 2,mul_pow]
 have v:=hasseD_degree_cap41 _ J e _ 0 i sm pow le
 rw[natDegree_pow] at v
 omega
theorem budget72 {s b:ℕ} {a:F} (f:Frame S 256 8192 h l p)
 (sp:Sparse h) (hz:h.coeff 0=0) (pow:s=16∨s=32)
 (pos:1≤b) (lo:(p+C a*(Polynomial.X^s*S.e)).natDegree≤S.e.natDegree+b)
 (i:ℕ): (hasseD i S.J S.e).natDegree≤2*S.e.natDegree+b:=by
 let m:=h+C a*Polynomial.X^s
 let q:=p+C a*(Polynomial.X^s*S.e)
 have sm:Sparse m:=by
  apply sp.add
  intro n _ nz
  by_cases g:n=s
  ·rw[g];rcases pow with rfl|rfl;exact ⟨4,rfl⟩;exact ⟨5,rfl⟩
  simp[coeff_C_mul,coeff_X_pow,g] at nz
 have mz:m.coeff 0=0:=by
  rw[show m=h+_ from rfl,coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),hz,mul_zero,add_zero]
 have eq:S.J=m*S.e+q:=by
  unfold m q
  rw[f.ej]
  linear_combination -CharTwo.add_self_eq_zero (C a*(Polynomial.X^s*S.e))
 by_cases v:S.e.natDegree≤q.natDegree
 ·have hh:=ratio72 sm mz eq v i
  change q.natDegree≤S.e.natDegree+b at lo
  omega
 let M:=m+Polynomial.X
 let Q:=q+Polynomial.X*S.e
 have qd:Q.natDegree=1+S.e.natDegree:=by
  have v1:(Polynomial.X*S.e).natDegree=1+S.e.natDegree:=by rw[natDegree_mul X_ne_zero f.en,natDegree_X]
  unfold Q
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega),v1]
 have MM:Sparse M:=sm.add (sparse_small (by rw[natDegree_X];decide))
 have MZ:M.coeff 0=0:=by simp[M,coeff_add,mz]
 have eq':S.J=M*S.e+Q:=by
  unfold M Q
  rw[eq]
  linear_combination -CharTwo.add_self_eq_zero (Polynomial.X*S.e)
 have hh:=ratio72 MM MZ eq' (by omega) i
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
