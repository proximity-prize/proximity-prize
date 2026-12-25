import ProximityPrize.SubmissionBinaryLower.CubicHeight67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open B6444Field Polynomial Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open J65
private theorem pair65 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:385<u.natDegree) (db:b.natDegree≤385) (e:a*u+b*v=0):a=0∧b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩

private theorem gap66 {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree≤16383)
 (eq:h*x+y=0):x=0∧y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩

private theorem separate66 {a b c u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:385<u.natDegree) (db:b.natDegree≤385) (dc:c.natDegree≤385)
 (eq:form65 a b c u v=0):a=0∧b=0∧c=0:=by
 unfold form65 at eq
 have div:u∣c:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination eq⟩
 have cz:c=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dc)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un
  rw[cz] at eq
  linear_combination eq
 obtain ⟨aa,bb⟩:=pair65 un cp du db e
 exact ⟨aa,bb,cz⟩


theorem obstruction [PerfectRing F 2] (η:BF64 →+* F) {S:Source F}
 {p a b c d A B C₀ D:F[X]} (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (lo:3200≤S.U.natDegree) (hi:S.U.natDegree≤7040)
 (da:a.natDegree≤385) (db:b.natDegree≤385) (dc:c.natDegree≤385) (dd:d.natDegree≤385)
 (dA:A.natDegree≤385) (dB:B.natDegree≤385) (dC:C₀.natDegree≤385) (dD:D.natDegree≤385)
 (eq:linear η high5*cube a b c d S.U (S.e^S.ℓ)+cube A B C₀ D S.U (S.e^S.ℓ)=0)
 (mix:p*d=S.e*D):
 a=0∧b=0∧c=0∧d=0∧A=0∧B=0∧C₀=0∧D=0:=by
 let h:=linear η high5
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh:h.natDegree=16384:=linear_degree η high5 14 (by decide) (by decide +kernel)
 change h*cube a b c d u v+cube A B C₀ D u v=0 at eq
 by_cases z:d=0
 ·have zD:D=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*form65 a b c u v+form65 A B C₀ u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold cube at eq
   unfold form65
   rw[z,zD] at eq
   linear_combination eq
  have cap:(form65 A B C₀ u v).natDegree≤16383:=by
   have su:u.natDegree≤7040:=hi
   have sv:v.natDegree≤7040:=by omega
   unfold form65
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have hh:(B*u).natDegree≤B.natDegree+u.natDegree:=natDegree_mul_le
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain ⟨ab,de⟩:=gap66 dh cap rel
  obtain ⟨aa,bb,cc⟩:=separate66 f.un f.redU (by omega) db dc ab
  obtain ⟨xx,yy,zz⟩:=separate66 f.un f.redU (by omega) dB dC de
  exact ⟨aa,bb,cc,z,xx,yy,zz,zD⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply avoid f.un vn f.redU dh hi (by omega) da db dc dd dA dB dC dD z eq
 have tr:linear η high5*cube a b c d (linear η low5*S.e^128+p^128) (S.e^128)+
   cube A B C₀ D (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at eq
  rwa[f.eu,f.len] at eq
 obtain ⟨i,di,pos⟩:=translate η f.en cp top da db dc dd dA dB dC dD z tr mix
 exact ⟨i,by omega,pos⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
