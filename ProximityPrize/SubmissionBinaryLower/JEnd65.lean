import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
section UnitJLinear65
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def scan (η:BF64 →+* F) (p:F[X]):F:=
 p.coeff 2 * η (elt 0xd045ae1f1f66207b)+
 p.coeff 4 * η (elt 0x253530ddf8e40696)+
 p.coeff 8 * η (elt 0xd8348c23d838c84f)+
 p.coeff 16 * η (elt 0xa786e4d7f3de3edf)+
 p.coeff 32 * η (elt 0xcc5db6b54e56c9b5)+
 p.coeff 64 * η (elt 0xb32028cb4e2073ee)
variable (η:BF64 →+* F)
theorem scan_sum (p q:F[X]): scan η (p+q)=scan η p+scan η q:=by
 simp only[scan,coeff_add];ring
theorem scan_scale (a:F) (p:F[X]):scan η (C a*p)=a*scan η p:=by
 simp only[scan,coeff_C_mul];ring
theorem scan_small {p:F[X]} (dp:p.natDegree<=1):scan η p=0:=by
 unfold scan
 simp only[coeff_eq_zero_of_natDegree_lt (show p.natDegree<2 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<4 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<8 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<16 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<32 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<64 by omega),zero_mul,add_zero]
theorem scan_high (q:F[X]):scan η (q*Polynomial.X^128)=0:=by
 unfold scan
 simp [coeff_mul_X_pow',show ¬128<=2 by decide,show ¬128<=4 by decide,show ¬128<=8 by decide,show ¬128<=16 by decide,show ¬128<=32 by decide,show ¬128<=64 by decide]
theorem zHb:scan η ((linear η k4b))=1:=by
 have c1:((linear η k4b)).coeff 2=η (elt 0x778affbe3d66a96f):=by
  exact uek η k4b 1
 have c2:((linear η k4b)).coeff 4=η (elt 0xc5eba22f5f53ce05):=by
  exact uek η k4b 2
 have c3:((linear η k4b)).coeff 8=η (elt 0xaa11931116bbc1cf):=by
  exact uek η k4b 3
 have c4:((linear η k4b)).coeff 16=η (elt 0x8d4f38e66dc75d6c):=by
  exact uek η k4b 4
 have c5:((linear η k4b)).coeff 32=η (elt 0xf942708d93b9639f):=by
  exact uek η k4b 5
 have c6:((linear η k4b)).coeff 64=η (elt 0xf60399a4dd9e6971):=by
  exact uek η k4b 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_one η]
 exact congrArg η (by decide +kernel)
theorem zHm:scan η ((linear η k4a))=0:=by
 have c1:((linear η k4a)).coeff 2=η (elt 0x415ef51567df0905):=by
  exact uek η k4a 1
 have c2:((linear η k4a)).coeff 4=η (elt 0x9651ede8ca84bc28):=by
  exact uek η k4a 2
 have c3:((linear η k4a)).coeff 8=η (elt 0xadc35617ac21fd8d):=by
  exact uek η k4a 3
 have c4:((linear η k4a)).coeff 16=η (elt 0x5a33b8dde01ea7b5):=by
  exact uek η k4a 4
 have c5:((linear η k4a)).coeff 32=η (elt 0x2be76cb4474c4df3):=by
  exact uek η k4a 5
 have c6:((linear η k4a)).coeff 64=η (elt 0x70878191d39820e1):=by
  exact uek η k4a 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
theorem zHr:scan η ((linear η low5))=0:=by
 have c1:((linear η low5)).coeff 2=η (elt 0xe4eb500ca8e7e954):=by
  exact uek η low5 1
 have c2:((linear η low5)).coeff 4=η (elt 0x60b3545d0fa0453e):=by
  exact uek η low5 2
 have c3:((linear η low5)).coeff 8=η (elt 0x5b97c47763182a81):=by
  exact uek η low5 3
 have c4:((linear η low5)).coeff 16=η (elt 0x57ae11b595aedc48):=by
  exact uek η low5 4
 have c5:((linear η low5)).coeff 32=η (elt 0x89ac285eb45d26d2):=by
  exact uek η low5 5
 have c6:((linear η low5)).coeff 64=η (elt 0xabe6d8e0784ce5e9):=by
  exact uek η low5 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
theorem zHt:scan η ((linear η k4a)^2)=0:=by
 have c1:((linear η k4a)^2).coeff 2=η (elt 0x76c0795493fcf409):=by
  have h:=power (linear η k4a) (2^0) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c2:((linear η k4a)^2).coeff 4=η (elt 0xa40ffd4e06ea1aa1):=by
  have h:=power (linear η k4a) (2^1) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η k4a)^2).coeff 8=η (elt 0x8a99eb0c5e3c1eda):=by
  have h:=power (linear η k4a) (2^2) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η k4a)^2).coeff 16=η (elt 0xef3c7477ff8d5acc):=by
  have h:=power (linear η k4a) (2^3) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η k4a)^2).coeff 32=η (elt 0xf9ac7625f5d22961):=by
  have h:=power (linear η k4a) (2^4) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η k4a)^2).coeff 64=η (elt 0x7aa50d96cb27e3b5):=by
  have h:=power (linear η k4a) (2^5) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
theorem zGQ:scan η ((linear η low5)^2)=0:=by
 have c1:((linear η low5)^2).coeff 2=η (elt 0x7f18e9ba0b7646cb):=by
  have h:=power (linear η low5) (2^0) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c2:((linear η low5)^2).coeff 4=η (elt 0x59f74ea3ff411621):=by
  have h:=power (linear η low5) (2^1) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η low5)^2).coeff 8=η (elt 0xdc53f376baa0a924):=by
  have h:=power (linear η low5) (2^2) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η low5)^2).coeff 16=η (elt 0xb9b4db8075f586dd):=by
  have h:=power (linear η low5) (2^3) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η low5)^2).coeff 32=η (elt 0xebd0ef484a4da6f0):=by
  have h:=power (linear η low5) (2^4) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η low5)^2).coeff 64=η (elt 0x83cdba216ed5fd42):=by
  have h:=power (linear η low5) (2^5) 1
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
theorem zHx:scan η ((linear η low5)^4)=0:=by
 have c1:((linear η low5)^4).coeff 2=η (elt 0):=by
  rw[show elt 0=(0:BF64) by decide +kernel,map_zero]
  by_contra nz
  obtain ⟨k,e,_⟩:=uiL (linear η low5) 2 2 nz
  norm_num at e;omega
 have c2:((linear η low5)^4).coeff 4=η (elt 0xc04208d30ac9e1f2):=by
  have h:=power (linear η low5) (2^0) 2
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η low5)^4).coeff 8=η (elt 0xf88916c7b60ea86d):=by
  have h:=power (linear η low5) (2^1) 2
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η low5)^4).coeff 16=η (elt 0x2935ef704337c28d):=by
  have h:=power (linear η low5) (2^2) 2
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η low5)^4).coeff 32=η (elt 0xa4cce3a62da5910b):=by
  have h:=power (linear η low5) (2^3) 2
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η low5)^4).coeff 64=η (elt 0xaf47b565f12e381):=by
  have h:=power (linear η low5) (2^4) 2
  rw[uek,←map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[←map_mul,←map_add]
 rw[←map_zero η]
 exact congrArg η (by decide +kernel)
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJLinear65
section UnitJEnd65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem a7 {p:F[X]} (hp:p.natDegree<128) (q:F[X]) (j i:ℕ) (hi:i<128):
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
  obtain ⟨k,hk,_⟩:=uiL q 7 b z
  norm_num at hk
  exact (ne (Prod.ext (by dsimp;omega) (by dsimp;omega))).elim
 simp [Finset.mem_antidiagonal]
private theorem a9 {p q r s c d f g:F[X]}
 (dp:p.natDegree<128) (dq:q.natDegree<128) (dr:r.natDegree<128) (ds:s.natDegree<128)
 (eq:p*c^128=q*d^128+r*f^128+s*g^128) (j:ℕ):
 p*C ((c.coeff j)^128)=q*C ((d.coeff j)^128)+r*C ((f.coeff j)^128)+s*C ((g.coeff j)^128):=by
 ext i
 simp only[coeff_add,coeff_mul_C]
 by_cases hi:i<128
 ·have e:=congrArg (fun a:F[X]=>a.coeff (i+j*128)) eq
  simp only[coeff_add,a7 dp _ _ _ hi,a7 dq _ _ _ hi,a7 dr _ _ _ hi,a7 ds _ _ _ hi] at e
  exact e
 simp[coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show r.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show s.natDegree < i by omega)]
private theorem ab {t l:F[X]} (lt:l.coeff 1≠0) (ta:t.coeff 1=0) (tb:t.coeff 2≠0)
 {a b c:F} (q:t*C a+l*C b+C c=0):a=0/\b=0/\c=0:=by
 have e:=congrArg (fun p:F[X]=>p.coeff 1) q
 simp only[coeff_add,coeff_mul_C,ta,zero_mul,zero_add,coeff_C,one_ne_zero,ite_false,add_zero,coeff_zero] at e
 have bz:=(mul_eq_zero.mp e).resolve_left lt
 rw[bz,map_zero,mul_zero,add_zero] at q
 have w:=congrArg (fun p:F[X]=>p.coeff 2) q
 simp[coeff_mul_C] at w
 have az:=w.resolve_left tb
 rw[az,map_zero,mul_zero,zero_add] at q
 exact ⟨az,bz,C_injective (q.trans (map_zero C).symm)⟩
theorem zHy {p e l t c d f g:F[X]} (en:e≠0) (cn:c≠0)
 (dp:p.natDegree<=70) (de:e.natDegree<=4) (dl:l.natDegree<=64) (dt:t.natDegree<=64)
 (lt:l.coeff 1≠0) (ta:t.coeff 1=0) (tb:t.coeff 2≠0)
 (eq:p*c^128=t*e*d^128+l*e*f^128+e*g^128):
 ∃ a b u:F,d=C a*c/\f=C b*c/\g=C u*c/\
 p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
 have all:=a9 (by omega) (natDegree_mul_le.trans_lt (by omega))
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
    d.coeff i=a*c.coeff i/\f.coeff i=b*c.coeff i/\g.coeff i=u*c.coeff i:=by
  have q:=all i
  rw[ident] at q
  have main:t*C ((d.coeff i)^128-(a*c.coeff i)^128)+
     l*C ((f.coeff i)^128-(b*c.coeff i)^128)+C ((g.coeff i)^128-(u*c.coeff i)^128)=0:=by
   apply mul_left_cancel₀ en
   simp only[mul_pow,map_mul,map_sub]
   linear_combination -q
  obtain ⟨da,db,du⟩:=ab lt ta tb main
  have inj (x y:F) (v:x^128-y^128=0):x=y:=by
   have r:(x-y)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7];exact v
   exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero r)
  exact ⟨inj _ _ da,inj _ _ db,inj _ _ du⟩
 refine ⟨a,b,u,?_,?_,?_,ident⟩
 ·ext i;rw[coeff_C_mul];exact (sep i).1
 ·ext i;rw[coeff_C_mul];exact (sep i).2.1
 ·ext i;rw[coeff_C_mul];exact (sep i).2.2
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem ai [PerfectRing F 2] (η:BF64 →+* F):
 ∃ (t:F[X]) (z:F),(linear η low5)^2=t+(C z*Polynomial.X)^128/\t.natDegree<=64/\
 t.coeff 1=0/\t.coeff 2≠0/\(linear η low5).coeff 1≠0:=by
 let l:=linear η low5
 let a:=l.coeff 64
 let z:=((frobeniusEquiv F 2).symm^[7]) (a^2)
 have dz:z^128=a^2:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 _ 7
 let v:=l-C a*Polynomial.X^64
 have dv:v.natDegree<=32:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases eq:j=64
  ·subst j;simp[v,a]
  have w:l.coeff j=0:=by
   by_contra h
   obtain ⟨i,rfl⟩:=usv η low5 j h
   have lim:2^i<=64:=(le_natDegree_of_ne_zero h).trans (ujC η low5 6 (by decide))
   have lo:5 < i:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp hj
   have hi:i<=6:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp lim
   have :i=6:=by omega
   subst i;exact eq rfl
  simp[v,w,coeff_C_mul,coeff_X_pow,eq,Ne.symm eq]
 have n:l.coeff 1≠0:=by
  have r:l.coeff 1=η (YKN low5 0):=uek η low5 0
  rw[r]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have vn:v.coeff 1≠0:=by simpa [v,coeff_C_mul,coeff_X_pow] using n
 refine ⟨v^2,z,?_,?_,?_,?_,n⟩
 ·have h:l=v+C a*Polynomial.X^64:=by unfold v;ring
  change l^2=_
  rw[h,CharTwo.add_sq,mul_pow,mul_pow,←map_pow C z 128,dz,map_pow C a 2,←pow_mul]
 ·rw[natDegree_pow];omega
 ·by_contra nz
  obtain ⟨k,hk,_⟩:=uiL v 1 1 nz
  norm_num at hk;omega
 ·have eq:(v^2).coeff 2=(v.coeff 1)^2:=power v 1 1
  rw[eq];exact pow_ne_zero _ vn
private theorem a8 (η:BF64 →+* F) {t:F[X]} {z:F}
 (eq:(linear η low5)^2=t+(C z*Polynomial.X)^128) (a b u:F):
 let P:=linear η k4a+(t*C (a^128)+linear η low5*C (b^128)+C (u^128))
 scan η P=0/\scan η (P^2)=0:=by
 intro P
 have z0:scan η ((C z*Polynomial.X)^128)=0:=by rw[mul_pow];exact scan_high _ _
 have z1:scan η (((C z*Polynomial.X)^128)^2)=0:=by
  rw[mul_pow,pow_two]
  rw[←mul_assoc]
  exact scan_high _ _
 have st:scan η t=0:=by
  have r:=zGQ η
  rwa[eq,scan_sum,z0,add_zero] at r
 have tt:scan η (t^2)=0:=by
  have r:=zHx η
  rw[show (4:ℕ)=2*2 by decide,pow_mul,eq,CharTwo.add_sq,scan_sum,z1,add_zero] at r
  exact r
 have sc (x:F):scan η (C x)=0:=scan_small _ (by simp)
 have rwP:P=linear η k4a+(C (a^128)*t+C (b^128)*linear η low5+C (u^128)):=by unfold P;ring
 rw[rwP]
 constructor
 ·simp only[scan_sum,scan_scale,zHm,zHr,st,sc,mul_zero,add_zero]
 simp only[CharTwo.add_sq,mul_pow,←map_pow,scan_sum,scan_scale,zHt,zGQ,tt,sc,mul_zero,add_zero]
theorem KcA [PerfectRing F 2] (η:BF64 →+* F)
 {p e c d f g:F[X]} (cn:c≠0) (en:e≠0) (dp:p.natDegree<=65) (de:e.natDegree<=4)
 (mix:p*c^128=e*(linear η k4a*c^128+(d^128*(linear η low5)^2+f^128*linear η low5+g^128)))
 (eq:c*e^2*linear η k4b+(d*p^2+f*p*e+g*e^2)=0):False:=by
 obtain ⟨t,z,et,dt,ta,tb,nz⟩:=ai η
 let y:=linear η k4a
 let l:=linear η low5
 let h:=linear η k4b
 let v:=C z*Polynomial.X
 have dy:y.natDegree<=64:=ujC η k4a 6 (by decide)
 have dl:l.natDegree<=64:=ujC η low5 6 (by decide)
 have dp':(p-e*y).natDegree<=70:=(natDegree_sub_le _ _).trans (max_le (by omega)
   (natDegree_mul_le.trans (by omega)))
 have link:(p-e*y)*c^128=t*e*d^128+l*e*f^128+e*(g+v*d)^128:=by
  change p*c^128=e*(y*c^128+(d^128*l^2+f^128*l+g^128)) at mix
  change l^2=t+v^128 at et
  rw[et] at mix
  rw[show (g+v*d)^128=g^128+(v*d)^128 from add_pow_char_pow _ _ 2 7,mul_pow]
  linear_combination mix
 obtain ⟨a,b,u,da,fb,gg,pp⟩:=zHy en cn dp' de dl dt nz ta tb link
 let P:=y+(t*C (a^128)+l*C (b^128)+C (u^128))
 have pet:p=e*P:=by unfold P;linear_combination pp
 have gt:g=(C u-v*C a)*c:=by rw[da] at gg;linear_combination gg
 have res:h+C a*P^2+C b*P+(C u-v*C a)=0:=by
  change c*e^2*h+(d*p^2+f*p*e+g*e^2)=0 at eq
  rw[gt,pet,da,fb] at eq
  apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  linear_combination eq
 have deg:(C u-v*C a).natDegree<=1:=by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·simp
  apply natDegree_mul_le.trans
  simpa using (show v.natDegree<=1 from natDegree_mul_le.trans (by simp))
 obtain ⟨cp,cq⟩:=a8 η et a b u
 change scan η P=0 at cp
 change scan η (P^2)=0 at cq
 have hh:scan η h=1:=zHb η
 have r:=congrArg (scan η) res
 rw[scan_sum,scan_sum,scan_sum,scan_scale,scan_scale,cp,cq,scan_small η deg,hh,
   scan_small η (p:=0) (by simp)] at r
 simpa using r
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJEnd65
