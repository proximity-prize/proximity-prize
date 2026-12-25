import ProximityPrize.SubmissionBinaryLower.Translate67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F]

private def band (d s n:ℕ) (x:F[X]):Prop:=
 x=0 ∨ ∃i c:ℕ,i≤n ∧ c≤385 ∧ x.natDegree=d+i*s+c

private theorem top {d s n:ℕ} (hs:385<s) {a b:F[X]}
 (ha:a=0∨∃c:ℕ,c≤385∧a.natDegree=d+(n+1)*s+c)
 (hb:band d s n b):band d s (n+1) (a+b):=by
 rcases ha with eq|⟨c,hc,ea⟩
 ·rw[eq,zero_add]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have lt:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi
  omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt lt).trans ea⟩

private theorem sizes {a b c d u v:F[X]} {s:ℕ} (hs:385<s) (un:u≠0) (vn:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (da:a.natDegree≤385) (db:b.natDegree≤385) (dc:c.natDegree≤385) (dd:d.natDegree≤385):
 band (3*v.natDegree) s 3 (cube a b c d u v):=by
 unfold cube
 rw[add_assoc,add_assoc]
 apply top (n:=2) hs
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine ⟨_,da,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=1) hs
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) vn,
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=0) hs
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,dc,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ vn),natDegree_mul z un,natDegree_pow];omega
 by_cases z:d=0
 ·left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,dd,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ vn),natDegree_pow];omega

private theorem clash {i m n d a b:ℕ} (hi:1 ≤ i) (ui:i≤6) (hm:m≤3) (hn:n≤3)
 (ha:a≤385) (hb:b≤385)
 (eq:16384+(d+m*(1024*i)+a)=d+n*(1024*i)+b):False:=by
 interval_cases i <;>omega

theorem avoid {a b c d A B C₀ D u v h:F[X]}
 (un:u≠0) (vn:v≠0) (cp:IsCoprime u v) (dh:h.natDegree=16384)
 (du:u.natDegree≤7040) (big:385<u.natDegree)
 (da:a.natDegree≤385) (db:b.natDegree≤385) (dc:c.natDegree≤385) (dd:d.natDegree≤385)
 (dA:A.natDegree≤385) (dB:B.natDegree≤385) (dC:C₀.natDegree≤385) (dD:D.natDegree≤385)
 (live:d≠0)
 (eq:h*cube a b c d u v+cube A B C₀ D u v=0)
 (jump:∃i:ℕ,u.natDegree=v.natDegree+1024*i∧0 < i):False:=by
 obtain ⟨i,di,pos⟩:=jump
 have hz:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have nn:cube a b c d u v≠0:=by
  intro z
  unfold cube at z
  have dvd:u∣d:=(cp.pow_right (n:=3)).dvd_of_dvd_mul_right
    ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination z⟩
  exact (not_le.mpr big) ((natDegree_le_of_dvd dvd live).trans dd)
 have zz:cube A B C₀ D u v≠0:=by
  intro z
  rw[z,add_zero] at eq
  exact mul_ne_zero hz nn eq
 obtain ⟨m,aa,hm,ha,ta⟩:=(sizes (by omega:385<1024*i) un vn di da db dc dd).resolve_left nn
 obtain ⟨n,bb,hn,hb,tb⟩:=(sizes (by omega:385<1024*i) un vn di dA dB dC dD).resolve_left zz
 have rel:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left eq)
 rw[natDegree_mul hz nn,natDegree_neg,dh,ta,tb] at rel
 exact clash pos (by omega) hm hn ha hb rel

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
