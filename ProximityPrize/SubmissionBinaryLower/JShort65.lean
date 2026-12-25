import ProximityPrize.SubmissionBinaryLower.JLinear65
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
open Polynomial B6444Field Narrow52
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem pick65 {p:F[X]} (hp:p.natDegree<128) (q:F[X]) (j i:ℕ) (hi:i<128):
 (p*q^128).coeff (i+j*128)=p.coeff i*(q.coeff j)^128:=by
 rw[coeff_mul,Finset.sum_eq_single (i,j*128)]
 ·exact congrArg (p.coeff i*·) (power q j 7)
 ·rintro ⟨a,b⟩ hab ne
  have e:a+b=i+j*128:=Finset.mem_antidiagonal.mp hab
  dsimp only
  by_cases h:p.coeff a=0
  ·rw[h,zero_mul]
  have l:=le_natDegree_of_ne_zero h
  by_cases z:(q^128).coeff b=0
  ·rw[z,mul_zero]
  obtain ⟨k,hk,_⟩:=support_pow q 7 b z
  norm_num at hk
  exact (ne (Prod.ext (by dsimp;omega) (by dsimp;omega))).elim
 simp [Finset.mem_antidiagonal]

private theorem slice65 {p q r s c d f g:F[X]}
 (dp:p.natDegree<128) (dq:q.natDegree<128) (dr:r.natDegree<128) (ds:s.natDegree<128)
 (eq:p*c^128=q*d^128+r*f^128+s*g^128) (j:ℕ):
 p*C ((c.coeff j)^128)=q*C ((d.coeff j)^128)+r*C ((f.coeff j)^128)+s*C ((g.coeff j)^128):=by
 ext i
 simp only[coeff_add,coeff_mul_C]
 by_cases hi:i<128
 ·have e:=congrArg (fun a:F[X]=>a.coeff (i+j*128)) eq
  simp only[coeff_add,pick65 dp _ _ _ hi,pick65 dq _ _ _ hi,pick65 dr _ _ _ hi,pick65 ds _ _ _ hi] at e
  exact e
 simp[coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show r.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show s.natDegree < i by omega)]

private theorem separate3 {t l:F[X]} (lt:l.coeff 1≠0) (ta:t.coeff 1=0) (tb:t.coeff 2≠0)
 {a b c:F} (q:t*C a+l*C b+C c=0):a=0 ∧ b=0 ∧ c=0:=by
 have e:=congrArg (fun p:F[X]=>p.coeff 1) q
 simp only[coeff_add,coeff_mul_C,ta,zero_mul,zero_add,coeff_C,one_ne_zero,ite_false,add_zero,coeff_zero] at e
 have bz:=(mul_eq_zero.mp e).resolve_left lt
 rw[bz,map_zero,mul_zero,add_zero] at q
 have w:=congrArg (fun p:F[X]=>p.coeff 2) q
 simp[coeff_mul_C] at w
 have az:=w.resolve_left tb
 rw[az,map_zero,mul_zero,zero_add] at q
 exact ⟨az,bz,C_injective (q.trans (map_zero C).symm)⟩

theorem short65 {p e l t c d f g:F[X]} (en:e≠0) (cn:c≠0)
 (dp:p.natDegree≤70) (de:e.natDegree≤4) (dl:l.natDegree≤64) (dt:t.natDegree≤64)
 (lt:l.coeff 1≠0) (ta:t.coeff 1=0) (tb:t.coeff 2≠0)
 (eq:p*c^128=t*e*d^128+l*e*f^128+e*g^128):
 ∃ a b u:F, d=C a*c ∧ f=C b*c ∧ g=C u*c ∧
 p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
 have all:=slice65 (by omega) (natDegree_mul_le.trans_lt (by omega))
  (natDegree_mul_le.trans_lt (by omega)) (by omega) eq
 let j:=c.natDegree
 have live:c.coeff j≠0:=leadingCoeff_ne_zero.mpr cn
 have nz:C ((c.coeff j)^128)≠(0:F[X]):=C_ne_zero.mpr (pow_ne_zero _ live)
 let a:=d.coeff j/c.coeff j
 let b:=f.coeff j/c.coeff j
 let u:=g.coeff j/c.coeff j
 have ident:p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
  apply mul_right_cancel₀ nz
  rw[all]
  have da:d.coeff j=a*c.coeff j:=(div_mul_cancel₀ _ live).symm
  have db:f.coeff j=b*c.coeff j:=(div_mul_cancel₀ _ live).symm
  have du:g.coeff j=u*c.coeff j:=(div_mul_cancel₀ _ live).symm
  rw[da,db,du,mul_pow,mul_pow,mul_pow,map_mul,map_mul,map_mul]
  ring
 have sep (i:ℕ):
    d.coeff i=a*c.coeff i ∧ f.coeff i=b*c.coeff i ∧ g.coeff i=u*c.coeff i:=by
  have q:=all i
  rw[ident] at q
  have main:t*C ((d.coeff i)^128-(a*c.coeff i)^128)+
     l*C ((f.coeff i)^128-(b*c.coeff i)^128)+C ((g.coeff i)^128-(u*c.coeff i)^128)=0:=by
   apply mul_left_cancel₀ en
   simp only[mul_pow,map_mul,map_sub]
   linear_combination -q
  obtain ⟨da,db,du⟩:=separate3 lt ta tb main
  have inj (x y:F) (v:x^128-y^128=0):x=y:=by
   have r:(x-y)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7];exact v
   exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero r)
  exact ⟨inj _ _ da,inj _ _ db,inj _ _ du⟩
 refine ⟨a,b,u,?_,?_,?_,ident⟩
 ·ext i;rw[coeff_C_mul];exact (sep i).1
 ·ext i;rw[coeff_C_mul];exact (sep i).2.1
 ·ext i;rw[coeff_C_mul];exact (sep i).2.2
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.J65
