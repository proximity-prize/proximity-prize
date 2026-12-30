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
def scan (η:BF64 →+* F)(p:F[X]):F:=
 p.coeff 2 * η (elt 0xd045ae1f1f66207b)+
 p.coeff 4 * η (elt 0x253530ddf8e40696)+
 p.coeff 8 * η (elt 0xd8348c23d838c84f)+
 p.coeff 16 * η (elt 0xa786e4d7f3de3edf)+
 p.coeff 32 * η (elt 0xcc5db6b54e56c9b5)+
 p.coeff 64 * η (elt 0xb32028cb4e2073ee)
variable (η:BF64 →+* F)
lemma scan_sum (p q:F[X]): scan η (p+q)=scan η p+scan η q:=by simp only[scan,coeff_add];ring
lemma scan_scale (a:F)(p:F[X]):scan η (C a*p)=a*scan η p:=by simp only[scan,coeff_C_mul];ring
lemma scan_small {p:F[X]}(a:p.natDegree<=1):scan η p=0:=by
 unfold scan;simp only[coeff_eq_zero_of_natDegree_lt (show p.natDegree<2 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<4 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<8 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<16 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<32 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<64 by omega),zero_mul,add_zero]
lemma scan_high (q:F[X]):scan η (q*Polynomial.X^128)=0:=by
 unfold scan;simp [coeff_mul_X_pow',show ¬128<=2 by decide,show ¬128<=4 by decide,show ¬128<=8 by decide,show ¬128<=16 by decide,show ¬128<=32 by decide,show ¬128<=64 by decide]
lemma scan0:scan η ((linear η top52))=1:=by
 have a:((linear η top52)).coeff 2=η (elt 0x778affbe3d66a96f):=by
  exact uek η top52 1
 have b:((linear η top52)).coeff 4=η (elt 0xc5eba22f5f53ce05):=by
  exact uek η top52 2
 have c:((linear η top52)).coeff 8=η (elt 0xaa11931116bbc1cf):=by
  exact uek η top52 3
 have d:((linear η top52)).coeff 16=η (elt 0x8d4f38e66dc75d6c):=by
  exact uek η top52 4
 have e:((linear η top52)).coeff 32=η (elt 0xf942708d93b9639f):=by
  exact uek η top52 5
 have f:((linear η top52)).coeff 64=η (elt 0xf60399a4dd9e6971):=by
  exact uek η top52 6
 unfold scan;rw[a,b,c,d,e,f];simp only[<-map_mul,<-map_add];rw[<-map_one η];exact congrArg η (by decide +kernel)
lemma scan1:scan η ((linear η base52))=0:=by
 have a:((linear η base52)).coeff 2=η (elt 0x415ef51567df0905):=by
  exact uek η base52 1
 have b:((linear η base52)).coeff 4=η (elt 0x9651ede8ca84bc28):=by
  exact uek η base52 2
 have c:((linear η base52)).coeff 8=η (elt 0xadc35617ac21fd8d):=by
  exact uek η base52 3
 have d:((linear η base52)).coeff 16=η (elt 0x5a33b8dde01ea7b5):=by
  exact uek η base52 4
 have e:((linear η base52)).coeff 32=η (elt 0x2be76cb4474c4df3):=by
  exact uek η base52 5
 have f:((linear η base52)).coeff 64=η (elt 0x70878191d39820e1):=by
  exact uek η base52 6
 unfold scan;rw[a,b,c,d,e,f];simp only[<-map_mul,<-map_add];rw[<-map_zero η];exact congrArg η (by decide +kernel)
lemma scan2:scan η ((linear η low5))=0:=by
 have a:((linear η low5)).coeff 2=η (elt 0xe4eb500ca8e7e954):=by
  exact uek η low5 1
 have b:((linear η low5)).coeff 4=η (elt 0x60b3545d0fa0453e):=by
  exact uek η low5 2
 have c:((linear η low5)).coeff 8=η (elt 0x5b97c47763182a81):=by
  exact uek η low5 3
 have d:((linear η low5)).coeff 16=η (elt 0x57ae11b595aedc48):=by
  exact uek η low5 4
 have e:((linear η low5)).coeff 32=η (elt 0x89ac285eb45d26d2):=by
  exact uek η low5 5
 have f:((linear η low5)).coeff 64=η (elt 0xabe6d8e0784ce5e9):=by
  exact uek η low5 6
 unfold scan;rw[a,b,c,d,e,f];simp only[<-map_mul,<-map_add];rw[<-map_zero η];exact congrArg η (by decide +kernel)
lemma scan3:scan η ((linear η base52)^2)=0:=by
 have a:((linear η base52)^2).coeff 2=η (elt 0x76c0795493fcf409):=by
  have h:=power (linear η base52) (2^0) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have b:((linear η base52)^2).coeff 4=η (elt 0xa40ffd4e06ea1aa1):=by
  have h:=power (linear η base52) (2^1) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have c:((linear η base52)^2).coeff 8=η (elt 0x8a99eb0c5e3c1eda):=by
  have h:=power (linear η base52) (2^2) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have d:((linear η base52)^2).coeff 16=η (elt 0xef3c7477ff8d5acc):=by
  have h:=power (linear η base52) (2^3) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have e:((linear η base52)^2).coeff 32=η (elt 0xf9ac7625f5d22961):=by
  have h:=power (linear η base52) (2^4) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have f:((linear η base52)^2).coeff 64=η (elt 0x7aa50d96cb27e3b5):=by
  have h:=power (linear η base52) (2^5) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 unfold scan;rw[a,b,c,d,e,f];simp only[<-map_mul,<-map_add];rw[<-map_zero η];exact congrArg η (by decide +kernel)
lemma scan4:scan η ((linear η low5)^2)=0:=by
 have a:((linear η low5)^2).coeff 2=η (elt 0x7f18e9ba0b7646cb):=by
  have h:=power (linear η low5) (2^0) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have b:((linear η low5)^2).coeff 4=η (elt 0x59f74ea3ff411621):=by
  have h:=power (linear η low5) (2^1) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have c:((linear η low5)^2).coeff 8=η (elt 0xdc53f376baa0a924):=by
  have h:=power (linear η low5) (2^2) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have d:((linear η low5)^2).coeff 16=η (elt 0xb9b4db8075f586dd):=by
  have h:=power (linear η low5) (2^3) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have e:((linear η low5)^2).coeff 32=η (elt 0xebd0ef484a4da6f0):=by
  have h:=power (linear η low5) (2^4) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have f:((linear η low5)^2).coeff 64=η (elt 0x83cdba216ed5fd42):=by
  have h:=power (linear η low5) (2^5) 1;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 unfold scan;rw[a,b,c,d,e,f];simp only[<-map_mul,<-map_add];rw[<-map_zero η];exact congrArg η (by decide +kernel)
lemma scan5:scan η ((linear η low5)^4)=0:=by
 have a:((linear η low5)^4).coeff 2=η (elt 0):=by
  rw[show elt 0=(0:BF64) by decide +kernel,map_zero]
  by_contra nz
  obtain ⟨k,e,_⟩:=uiL (linear η low5) 2 2 nz;norm_num at e;omega
 have b:((linear η low5)^4).coeff 4=η (elt 0xc04208d30ac9e1f2):=by
  have h:=power (linear η low5) (2^0) 2;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have c:((linear η low5)^4).coeff 8=η (elt 0xf88916c7b60ea86d):=by
  have h:=power (linear η low5) (2^1) 2;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have d:((linear η low5)^4).coeff 16=η (elt 0x2935ef704337c28d):=by
  have h:=power (linear η low5) (2^2) 2;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have f:((linear η low5)^4).coeff 32=η (elt 0xa4cce3a62da5910b):=by
  have h:=power (linear η low5) (2^3) 2;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 have g:((linear η low5)^4).coeff 64=η (elt 0xaf47b565f12e381):=by
  have h:=power (linear η low5) (2^4) 2;rw[uek,<-map_pow] at h;exact h.trans (congrArg η (by decide +kernel))
 unfold scan;rw[a,b,c,d,f,g];simp only[<-map_mul,<-map_add];rw[<-map_zero η];exact congrArg η (by decide +kernel)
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
private lemma pick65 {p:F[X]}(d:p.natDegree<128)(q:F[X])(j i:ℕ)(c:i<128):
 (p*q^128).coeff (i+j*128)=p.coeff i*(q.coeff j)^128:=by
 rw[coeff_mul,Finset.sum_eq_single (i,j*128)]
 .exact congrArg (p.coeff i*·) (power q j 7)
 .rintro ⟨a,b⟩ hab ne
  have e:a+b=i+j*128:=Finset.mem_antidiagonal.mp hab
  dsimp only
  by_cases h:p.coeff a=0
  .rw[h,zero_mul]
  have l:=le_natDegree_of_ne_zero h
  by_cases z:(q^128).coeff b=0
  .rw[z,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 b z
  norm_num at hk
  exact (ne (Prod.ext (by dsimp;omega) (by dsimp;omega))).elim
 simp [Finset.mem_antidiagonal]
private lemma uDaE {p q r s c d f g:F[X]}(h:p.natDegree<128)(k:q.natDegree<128)(l:r.natDegree<128)(ds:s.natDegree<128)(m:p*c^128=q*d^128+r*f^128+s*g^128)(j:ℕ):
 p*C ((c.coeff j)^128)=q*C ((d.coeff j)^128)+r*C ((f.coeff j)^128)+s*C ((g.coeff j)^128):=by
 ext i;simp only[coeff_add,coeff_mul_C]
 by_cases b:i<128
 .have e:=congrArg (fun a:F[X]=>a.coeff (i+j*128)) m
  simp only[coeff_add,pick65 h _ _ _ b,pick65 k _ _ _ b,pick65 l _ _ _ b,pick65 ds _ _ _ b] at e;exact e
 simp[coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show r.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show s.natDegree < i by omega)]
private lemma uABy {t l:F[X]}(g:l.coeff 1≠0)(h:t.coeff 1=0)(i:t.coeff 2≠0)
 {a b c:F}(q:t*C a+l*C b+C c=0):a=0 /\ b=0 /\ c=0:=by
 have e:=congrArg (fun p:F[X]=>p.coeff 1) q
 simp only[coeff_add,coeff_mul_C,h,zero_mul,zero_add,coeff_C,one_ne_zero,ite_false,add_zero,coeff_zero] at e;have f:=(mul_eq_zero.mp e).resolve_left g;rw[f,map_zero,mul_zero,add_zero] at q;have w:=congrArg (fun p:F[X]=>p.coeff 2) q
 simp[coeff_mul_C] at w;have d:=w.resolve_left i;rw[d,map_zero,mul_zero,zero_add] at q;exact ⟨d,f,C_injective (q.trans (map_zero C).symm)⟩
lemma uDL1 {p e l t c d f g:F[X]}(en:e≠0)(cn:c≠0)(dp:p.natDegree<=70)(de:e.natDegree<=4)(dl:l.natDegree<=64)(dt:t.natDegree<=64)(lt:l.coeff 1≠0)(ta:t.coeff 1=0)(tb:t.coeff 2≠0)(eq:p*c^128=t*e*d^128+l*e*f^128+e*g^128):
 ∃ a b u:F,d=C a*c /\ f=C b*c /\ g=C u*c /\
 p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
 have w:=uDaE (by omega) (natDegree_mul_le.trans_lt (by omega))
  (natDegree_mul_le.trans_lt (by omega)) (by omega) eq
 let j:=c.natDegree;have h:c.coeff j≠0:=leadingCoeff_ne_zero.mpr cn;have nz:C ((c.coeff j)^128)≠(0:F[X]):=C_ne_zero.mpr (pow_ne_zero _ h);let a:=d.coeff j/c.coeff j;let b:=f.coeff j/c.coeff j;let u:=g.coeff j/c.coeff j
 have s:p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
  apply mul_right_cancel₀ nz;rw[w];have n:d.coeff j=a*c.coeff j:=(div_mul_cancel₀ _ h).symm;have db:f.coeff j=b*c.coeff j:=(div_mul_cancel₀ _ h).symm;have o:g.coeff j=u*c.coeff j:=(div_mul_cancel₀ _ h).symm;rw[n,db,o,mul_pow,mul_pow,mul_pow,map_mul,map_mul,map_mul];ring
 have m (i:ℕ):
    d.coeff i=a*c.coeff i /\ f.coeff i=b*c.coeff i /\ g.coeff i=u*c.coeff i:=by
  have q:=w i;rw[s] at q
  have z:t*C ((d.coeff i)^128-(a*c.coeff i)^128)+
     l*C ((f.coeff i)^128-(b*c.coeff i)^128)+C ((g.coeff i)^128-(u*c.coeff i)^128)=0:=by
   apply mul_left_cancel₀ en;simp only[mul_pow,map_mul,map_sub];linear_combination -q
  obtain ⟨n,db,o⟩:=uABy lt ta tb z
  have k (x y:F) (v:x^128-y^128=0):x=y:=by
   have r:(x-y)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7];exact v
   exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero r)
  exact ⟨k _ _ n,k _ _ db,k _ _ o⟩
 refine ⟨a,b,u,?_,?_,?_,s⟩
 .ext i;rw[coeff_C_mul];exact (m i).1
 .ext i;rw[coeff_C_mul];exact (m i).2.1
 .ext i;rw[coeff_C_mul];exact (m i).2.2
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
private lemma uCWS [PerfectRing F 2](η:BF64 →+* F):
 ∃ (t:F[X])(z:F),(linear η low5)^2=t+(C z*Polynomial.X)^128 /\ t.natDegree<=64 /\
 t.coeff 1=0 /\ t.coeff 2≠0 /\ (linear η low5).coeff 1≠0:=by
 let l:=linear η low5;let a:=l.coeff 64;let z:=((frobeniusEquiv F 2).symm^[7]) (a^2);have c:z^128=a^2:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 _ 7;let v:=l-C a*Polynomial.X^64
 have e:v.natDegree<=32:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj
  by_cases eq:j=64
  .subst j;simp[v,a]
  have w:l.coeff j=0:=by
   by_contra h
   obtain ⟨i,rfl⟩:=usv η low5 j h;have b:2^i<=64:=(le_natDegree_of_ne_zero h).trans (ujC η low5 6 (by decide))
   have lo:5 < i:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp hj
   have f:i<=6:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp b
   have :i=6:=by omega
   subst i;exact eq rfl
  simp[v,w,coeff_C_mul,coeff_X_pow,eq,Ne.symm eq]
 have n:l.coeff 1≠0:=by
  have r:l.coeff 1=η (atIndex low5 0):=uek η low5 0;rw[r];exact (map_ne_zero η).mpr (by decide +kernel)
 have d:v.coeff 1≠0:=by simpa [v,coeff_C_mul,coeff_X_pow] using n
 refine ⟨v^2,z,?_,?_,?_,?_,n⟩
 .have h:l=v+C a*Polynomial.X^64:=by unfold v;ring
  change l^2=_;rw[h,CharTwo.add_sq,mul_pow,mul_pow,<-map_pow C z 128,c,map_pow C a 2,<-pow_mul]
 .rw[natDegree_pow];omega
 .by_contra nz
  obtain ⟨k,hk,_⟩:=uiL v 1 1 nz;norm_num at hk;omega
 .have eq:(v^2).coeff 2=(v.coeff 1)^2:=power v 1 1
  rw[eq];exact pow_ne_zero _ d
private lemma cash65 (η:BF64 →+* F) {t:F[X]} {z:F}(c:(linear η low5)^2=t+(C z*Polynomial.X)^128)(a b u:F):
 let P:=linear η base52+(t*C (a^128)+linear η low5*C (b^128)+C (u^128))
 scan η P=0 /\ scan η (P^2)=0:=by
 intro P;have g:scan η ((C z*Polynomial.X)^128)=0:=by rw[mul_pow];exact scan_high _ _
 have h:scan η (((C z*Polynomial.X)^128)^2)=0:=by
  rw[mul_pow,pow_two];rw[<-mul_assoc];exact scan_high _ _
 have e:scan η t=0:=by
  have r:=scan4 η;rwa[c,scan_sum,g,add_zero] at r
 have f:scan η (t^2)=0:=by
  have r:=scan5 η;rw[show (4:ℕ)=2*2 by decide,pow_mul,c,CharTwo.add_sq,scan_sum,h,add_zero] at r
  exact r
 have sc (x:F):scan η (C x)=0:=scan_small _ (by simp)
 have d:P=linear η base52+(C (a^128)*t+C (b^128)*linear η low5+C (u^128)):=by unfold P;ring
 rw[d];constructor
 .simp only[scan_sum,scan_scale,scan1,scan2,e,sc,mul_zero,add_zero]
 simp only[CharTwo.add_sq,mul_pow,<-map_pow,scan_sum,scan_scale,scan3,scan4,f,sc,mul_zero,add_zero]
lemma end65 [PerfectRing F 2](η:BF64 →+* F)
 {p e c d f g:F[X]}(k:c≠0)(m:e≠0)(dp:p.natDegree<=65)(w:e.natDegree<=4)(i:p*c^128=e*(linear η base52*c^128+(d^128*(linear η low5)^2+f^128*linear η low5+g^128)))(j:c*e^2*linear η top52+(d*p^2+f*p*e+g*e^2)=0):False:=by
 obtain ⟨t,z,et,dt,ta,tb,nz⟩:=uCWS η;let y:=linear η base52;let l:=linear η low5;let h:=linear η top52;let v:=C z*Polynomial.X;have dy:y.natDegree<=64:=ujC η base52 6 (by decide)
 have x:l.natDegree<=64:=ujC η low5 6 (by decide)
 have o:(p-e*y).natDegree<=70:=(natDegree_sub_le _ _).trans (max_le (by omega)
   (natDegree_mul_le.trans (by omega)))
 have n:(p-e*y)*c^128=t*e*d^128+l*e*f^128+e*(g+v*d)^128:=by
  change p*c^128=e*(y*c^128+(d^128*l^2+f^128*l+g^128)) at i;change l^2=t+v^128 at et;rw[et] at i;rw[show (g+v*d)^128=g^128+(v*d)^128 from add_pow_char_pow _ _ 2 7,mul_pow];linear_combination i
 obtain ⟨a,b,u,da,fb,gg,pp⟩:=uDL1 m k o w x dt nz ta tb n;let P:=y+(t*C (a^128)+l*C (b^128)+C (u^128));have q:p=e*P:=by unfold P;linear_combination pp
 have gt:g=(C u-v*C a)*c:=by rw[da] at gg;linear_combination gg
 have s:h+C a*P^2+C b*P+(C u-v*C a)=0:=by
  change c*e^2*h+(d*p^2+f*p*e+g*e^2)=0 at j;rw[gt,q,da,fb] at j;apply mul_left_cancel₀ (mul_ne_zero k (pow_ne_zero 2 m));linear_combination j
 have deg:(C u-v*C a).natDegree<=1:=by
  apply (natDegree_sub_le _ _).trans;apply max_le
  .simp
  apply natDegree_mul_le.trans;simpa using (show v.natDegree<=1 from natDegree_mul_le.trans (by simp))
 obtain ⟨cp,cq⟩:=cash65 η et a b u;change scan η P=0 at cp;change scan η (P^2)=0 at cq;have hh:scan η h=1:=scan0 η;have r:=congrArg (scan η) s
 rw[scan_sum,scan_sum,scan_sum,scan_scale,scan_scale,cp,cq,scan_small η deg,hh,
   scan_small η (p:=0) (by simp)] at r
 simpa using r
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJEnd65
