import ProximityPrize.SubmissionBinaryLower.JGrid53
set_option Elab.async false
set_option linter.all false
section UnitJMass52
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
noncomputable section
namespace ukN
variable {F:Type} [Field F]
section
def APu:List BF64:=[HE 14420655465752952238,HE 4710471732561905925,HE 10831700162888645672,HE 12520946048692256141,HE 6499741950313146293,HE 3163616784797158899,HE 8108592117424070881]
def ARO:List BF64:=[HE 5350820038331330747,HE 8613978429838502255,HE 14261670969345297925,HE 12254737762656960975,HE 10182419844843396460,HE 17961042017278059423,HE 17727181491632236913,HE 1]
theorem split (η:BF64→+*F) [CharP F 2]:
  linear η AHY=linear η APu+(linear η ARO)^128:=by
 have h:AHY=plus APu (shift 7 ARO):=by decide+kernel
 rw[show (128:ℕ)=2^7 by decide,ujc,h]
 unfold linear
 rw[Agc]
def B9E (f:F[X]):Prop:=ATk f/\f.natDegree<=128
private theorem bits {f:F[X]} (sf:B9E f) {n:ℕ} (hn:f.coeff n≠0):
  n<=8\/n=16\/n=32\/n=64\/n=128:=by
 by_cases h:n<=8
 .exact .inl h
 have hi:n<=128:=(le_natDegree_of_ne_zero hn).trans sf.2
 obtain ⟨i,rfl⟩:=sf.1 n (by omega) hn
 have a:4<=i:=by
  by_contra! t
  have w:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i<=3 by omega)
  omega
 have b:i<=7:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp hi
 interval_cases i<;>decide
private theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw[coeff_mul] at h
 obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private theorem pair {p q:F[X]} (hp:B9E p) (hq:B9E q)
  (i j:ℕ) (ij:i=16/\j=32\/i=16/\j=64\/i=32/\j=64):
  (p*q).coeff (i+j)=p.coeff i*q.coeff j+p.coeff j*q.coeff i:=by
 let s:Finset (ℕ×ℕ):={(i,j),(j,i)}
 have sub:s⊆Finset.antidiagonal (i+j):=by
  intro z mem
  simp only[s,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only;omega
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[s,show i≠j by omega]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=i+j:=Finset.mem_antidiagonal.mp mem
 simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have:=bits hp (left_ne_zero_of_mul ne:p.coeff u≠0)
 have:=bits hq (right_ne_zero_of_mul ne:q.coeff v≠0)
 lia
private theorem triple {p q r:F[X]} (hp:B9E p) (hq:B9E q) (hr:B9E r):
  (p*q*r).coeff 112=
   (p.coeff 16*q.coeff 32+p.coeff 32*q.coeff 16)*r.coeff 64+
   ((p.coeff 16*q.coeff 64+p.coeff 64*q.coeff 16)*r.coeff 32+
   (p.coeff 32*q.coeff 64+p.coeff 64*q.coeff 32)*r.coeff 16):=by
 let s:Finset (ℕ×ℕ):={(48,64),(80,32),(96,16)}
 have sub:s⊆Finset.antidiagonal 112:=by
  intro z mem
  simp only[s,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .have a:(p*q).coeff 48=_:=pair hp hq 16 32 (by decide)
  have b:(p*q).coeff 80=_:=pair hp hq 16 64 (by decide)
  have c:(p*q).coeff 96=_:=pair hp hq 32 64 (by decide)
  simp[s,a,b,c]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=112:=Finset.mem_antidiagonal.mp mem
 simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 obtain ⟨i,j,e,hi,hj⟩:=factor (left_ne_zero_of_mul ne:(p*q).coeff u≠0)
 have bi:=bits hp hi
 have bj:=bits hq hj
 have bv:=bits hr (right_ne_zero_of_mul ne:r.coeff v≠0)
 omega
theorem LSd [CharP F 2] (η:BF64→+*F):B9E (linear η ARO):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
theorem LJj [CharP F 2] (η:BF64→+*F):B9E (linear η APu):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
theorem LRs [CharP F 2] (η:BF64→+*F):B9E (linear η ZN):=
 ⟨ueW η _,ujC η _ 7 (by decide)⟩
private def minor (a b c:List BF64):BF64:=
 (pI a 4*pI b 5+pI a 5*pI b 4)*pI c 6+
 ((pI a 4*pI b 6+pI a 6*pI b 4)*pI c 5+
  (pI a 5*pI b 6+pI a 6*pI b 5)*pI c 4)
theorem nonzero [CharP F 2] (η:BF64→+*F):
  (linear η ARO*linear η APu*linear η ZN).coeff 112≠0:=by
 rw[triple (LSd η) (LJj η) (LRs η),
  show (16:ℕ)=2^4 by decide,show (32:ℕ)=2^5 by decide,show (64:ℕ)=2^6 by decide]
 simp only[uek,<-map_mul,<-map_add]
 exact (map_ne_zero η).mpr (show minor ARO APu ZN≠0 by unfold minor;simp only [<-FastBF64.BR7];decide+kernel)
variable [CharP F 2]
private theorem AYf {a b:F[X]} (ha:a.natDegree<=4) {j:ℕ}
  (nz:(a*b^128).coeff j≠0):∃ k:ℕ,128*k<=j/\j<=128*k+4:=by
 obtain ⟨u,v,e,hu,hv⟩:=factor nz
 obtain ⟨k,hk,_⟩:=uiL b 7 v hv
 have h:u<=4:=(le_natDegree_of_ne_zero hu).trans ha
 refine ⟨k,?_⟩
 norm_num at hk
 omega
private theorem K2 {a p q:F[X]} (ha:a.natDegree<=4) (hp:B9E p) (hq:B9E q)
  (b:F[X]) (n:ℕ) (cn:n<=4):
  (a*b^128*(p*q)).coeff (129*n+112)=0:=by
 by_contra nz
 obtain ⟨j,k,e,hj,hk⟩:=factor nz
 obtain ⟨i,lo,hi⟩:=AYf ha hj
 obtain ⟨x,y,hxy,hx,hy⟩:=factor hk
 have bx:=bits hp hx
 have by':=bits hq hy
 have bj:i<=n:=by omega
 have bq:x+y<=256:=by omega
 have li:i=n\/i+1=n:=by omega
 rcases li with rfl|rfl<;>omega
private theorem K8 {a p q r:F[X]} (ha:a.natDegree<=4) (an:a≠0)
  (hp:B9E p) (hq:B9E q) (hr:B9E r) (nz:(p*q*r).coeff 112≠0):
  (a*a^128*(p*q*r)).coeff (129*a.natDegree+112)≠0:=by
 have dn:(a*a^128).natDegree=129*a.natDegree:=by
  rw[natDegree_mul an (pow_ne_zero _ an),natDegree_pow]
  omega
 rw[coeff_mul,Finset.sum_eq_single (129*a.natDegree,112)]
 .exact mul_ne_zero (show (a*a^128).coeff (129*a.natDegree)≠0 by rw[<-dn];exact leadingCoeff_ne_zero.mpr (mul_ne_zero an (pow_ne_zero _ an))) nz
 .rintro ⟨j,k⟩ mem AOM
  have e:j+k=129*a.natDegree+112:=Finset.mem_antidiagonal.mp mem
  by_contra h
  obtain ⟨i,lo,hi⟩:=AYf ha (left_ne_zero_of_mul h:(a*a^128).coeff j≠0)
  obtain ⟨u,v,huv,hu,hv⟩:=factor (right_ne_zero_of_mul h:(p*q*r).coeff k≠0)
  obtain ⟨x,y,hxy,hx,hy⟩:=factor hu
  have bx:=bits hp hx
  have by':=bits hq hy
  have bv:=bits hr hv
  have bj:i<=a.natDegree:=by omega
  have bq:x+y+v<=384:=by omega
  have li:i=a.natDegree\/i+1=a.natDegree\/i+2=a.natDegree:=by omega
  apply AOM
  rw[Prod.mk.injEq]
  rcases li with hi|hi|hi<;>omega
 .intro h
  exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
theorem Iat {a b c d p q r:F[X]}
  (ha:a.natDegree<=4) (hb:b.natDegree<=4) (hc:c.natDegree<=4) (hd:d.natDegree<=4)
  (an:a≠0) (hp:B9E p) (hq:B9E q) (hr:B9E r) (nz:(p*q*r).coeff 112≠0)
  (eq:((a*p+c)*q+(b*p+d))*(a^128*r+b^128)=(a*p+c)*(c^128*r+d^128)):False:=by
 have one:B9E (1:F[X]):=by
  refine ⟨?_,by simp⟩
  intro n pos hn
  exact False.elim (hn (coeff_eq_zero_of_natDegree_lt (by simpa using pos)))
 have e:a*a^128*(p*q*r)+a*b^128*(p*q)+c*a^128*(q*r)+c*b^128*(q*1)+
   b*a^128*(p*r)+b*b^128*(p*1)+d*a^128*(r*1)+d*b^128*(1*1)=
   a*c^128*(p*r)+a*d^128*(p*1)+c*c^128*(r*1)+c*d^128*(1*1):=by
  linear_combination eq
 have z:=congrArg (fun f:F[X]=>f.coeff (129*a.natDegree+112)) e
 simp only[coeff_add,K2 ha hp hq b _ ha,K2 hc hq hr a _ ha,
  K2 hc hq one b _ ha,K2 hb hp hr a _ ha,K2 hb hp one b _ ha,
  K2 hd hr one a _ ha,K2 hd one one b _ ha,K2 ha hp hr c _ ha,
  K2 ha hp one d _ ha,K2 hc hr one c _ ha,K2 hc one one d _ ha,add_zero] at z
 exact K8 ha an hp hq hr nz z
theorem SLn {b c d p q r:F[X]}
  (hb:b.natDegree<=4) (hc:c.natDegree<=4) (hd:d.natDegree<=4)
  (bn:b≠0) (hp:B9E p) (hq:B9E q) (hr:B9E r) (nz:(p*q*r).coeff 112≠0)
  (dq:q.natDegree<=64) (dr:r.natDegree<=64)
  (eq:(c*q+(b*p+d))*b^128=c*(c^128*r+d^128)):False:=by
 have q2:B9E (q^2):=⟨hq.1.ASe 1,by rw[natDegree_pow];omega⟩
 have r2:B9E (r^2):=⟨hr.1.ASe 1,by rw[natDegree_pow];omega⟩
 have e:b*b^128*(p*q*r)+c*b^128*(q^2*r)+d*b^128*(q*r)=
   c*c^128*(q*r^2)+c*d^128*(q*r):=by
  linear_combination q*r*eq
 have z:=congrArg (fun f:F[X]=>f.coeff (129*b.natDegree+112)) e
 simp only[coeff_add,K2 hc q2 hr b _ hb,K2 hd hq hr b _ hb,
  K2 hc hq r2 c _ hb,K2 hc hq hr d _ hb,add_zero] at z
 exact K8 hb bn hp hq hr nz z
end
section
open uoI
variable [CharP F 2]
private theorem BQi (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[AVl,coeff_mul,coeff_mul]
 split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z
  norm_num at hk
  rw[AVl,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z
 norm_num at hk
 rw[AVl,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem Cxq [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[BGy,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases eq:n%128=i
  .have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[AVl,eq]
    simp[AVl,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[AVl,eq]
  simp[AVl,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=Cxq i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 .simp[zero]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[AVl,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem K9 {A B W p h a b w:F[X]} {i:ℕ}
  (MN:A.natDegree<=600) (dB:B.natDegree<=600) (dW:W.natDegree<=2048) (dh:h.natDegree=128)
  (e:A*h^128+B=W*p^128)
  (ea:residue 128 i A=Polynomial.X^i*a^128) (eb:residue 128 i B=Polynomial.X^i*b^128)
  (ew:residue 128 i W=Polynomial.X^i*w^128)
  (db:128*b.natDegree<=B.natDegree) (dw:128*w.natDegree<=W.natDegree):
  a*h+b=w*p/\w^128*A=W*a^128/\w^128*B=W*b^128:=by
 have sm:=congrArg (residue 128 i) e
 rw[BGy,BQi,BQi,ea,eb,ew,mul_assoc,mul_assoc,<-mul_add] at sm
 have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) sm
 have r:a*h+b=w*p:=by
  have pe:(a*h+b)^(2^7)=(w*p)^(2^7):=by
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   exact s
  have z:(a*h+b-w*p)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7,pe,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
 have id:(w^128*A-W*a^128)*h^128=W*b^128-w^128*B:=by
  linear_combination w^128*e-W*s
 have t:w^128*A=W*a^128:=by
  by_contra hn
  have hn':h≠0:=by intro zz;rw[zz,natDegree_zero] at dh;omega
  have top:16384<=((w^128*A-W*a^128)*h^128).natDegree:=by
   rw[natDegree_mul (sub_ne_zero.mpr hn) (pow_ne_zero _ hn'),natDegree_pow,dh]
   omega
  rw[id] at top
  have small:(W*b^128-w^128*B).natDegree<=2648:=by
   apply (natDegree_sub_le _ _).trans
   apply max_le
   .apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  omega
 rw[t,sub_self,zero_mul] at id
 exact ⟨r,t,(sub_eq_zero.mp id.symm).symm⟩
private theorem EGX [PerfectRing F 2]
  {A B XP D W p e y h l:F[X]}
  (dA:A.natDegree<=600) (dB:B.natDegree<=600) (dC:XP.natDegree<=600) (dD:D.natDegree<=600)
  (dW:W.natDegree<=2048) (dh:h.natDegree=128) (an:A≠0\/B≠0) (wn:W≠0)
  (AdM:A*h^128+XP=W*e^128) (Af5:B*h^128+D=W*p^128)
  (mix:(e*y+p)*(A*l+B)=e*(XP*l+D))
  (sh:B9E h) (sy:B9E y) (sl:B9E l) (nz:(h*y*l).coeff 112≠0)
  (dy:y.natDegree<=64) (dl:l.natDegree<=64):False:=by
 let T:=if A=0 then B else A
 have tn:T≠0:=by unfold T;split<;>tauto
 let i:=T.natDegree%128
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i XP
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨w,ew,dw⟩:=root i W
 have Het:a≠0\/b≠0:=by
  by_contra! z
  have top:T.coeff T.natDegree≠0:=leadingCoeff_ne_zero.mpr tn
  have eq:(residue 128 i T).coeff T.natDegree=T.coeff T.natDegree:=by
   rw[AVl,ite_eq_left rfl]
  have tr:residue 128 i T=0:=by
   unfold T
   split
   .rw[eb,z.2,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
   rw[ea,z.1,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  rw[tr,coeff_zero] at eq
  exact top eq.symm
 obtain ⟨ALm,ANG,Aye⟩:=K9 dA dC dW dh AdM ea ec ew dc dw
 obtain ⟨AQK,ATB,Bi0⟩:=K9 dB dD dW dh Af5 eb ed ew dd dw
 have rel:((a*h+c)*y+(b*h+d))*(a^128*l+b^128)=(a*h+c)*(c^128*l+d^128):=by
  rw[ALm,AQK]
  apply mul_left_cancel₀ wn
  linear_combination w*w^128*mix-w*(e*y+p)*l*ANG-w*(e*y+p)*ATB+w*e*l*Aye+w*e*Bi0
 by_cases az:a=0
 .simp only[az,zero_pow (by decide:(128:ℕ)≠0),zero_mul,zero_add] at rel
  exact SLn (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
   (Het.resolve_left (not_not.mpr az)) sh sy sl nz dy dl rel
 exact Iat (a:=a) (b:=b) (c:=c) (d:=d) (by omega) (by omega) (by omega)
  (by omega) az sh sy sl nz rel
theorem GTr [PerfectRing F 2] (η:BF64→+*F)
  {A B XP D W p e U:F[X]}
  (dA:A.natDegree<=435) (dB:B.natDegree<=435) (dC:XP.natDegree<=435) (dD:D.natDegree<=435)
  (lo:15808<=U.natDegree) (wn:W≠0)
  (AdM:A*linear η AHY+XP=W*e^128) (Af5:B*linear η AHY+D=W*U)
  (eu:U=linear η ZN*e^128+p^128) (mix:p*B=e*D):False:=by
 have dW:W.natDegree<=2048:=by
  have un:U≠0:=by intro zu;rw[zu,natDegree_zero] at lo;omega
  have dl:(B*linear η AHY+D).natDegree<=435+16384:=by
   apply (natDegree_add_le _ _).trans
   exact max_le (natDegree_mul_le.trans (Nat.add_le_add dB (ujC η AHY 14
    (by decide)))) (by omega)
  rw[Af5,natDegree_mul wn un] at dl
  omega
 let y:=linear η APu
 let h:=linear η ARO
 let l:=linear η ZN
 have dy:y.natDegree<=64:=ujC η APu 6 (by decide)
 have dh:h.natDegree=128:=udv η ARO 7 (by decide) (by decide+kernel)
 have dl:l.natDegree<=64:=ujC η ZN 6 (by decide)
 have M9:(B-A*l).natDegree<=499:=(natDegree_sub_le _ _).trans (max_le (by omega)
  (natDegree_mul_le.trans (Nat.add_le_add dA dl)))
 have MP:(XP+A*y).natDegree<=499:=(natDegree_add_le _ _).trans (max_le (by omega)
  (natDegree_mul_le.trans (Nat.add_le_add dA dy)))
 have MM:(D-XP*l+(B-A*l)*y).natDegree<=600:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le (by omega) ?_)) ?_
  .exact natDegree_mul_le.trans ((Nat.add_le_add dC dl).trans (by decide))
  exact natDegree_mul_le.trans ((Nat.add_le_add M9 dy).trans (by decide))
 have an:A≠0\/B-A*l≠0:=by
  by_contra! z
  have un:U≠0:=by intro zu;rw[zu,natDegree_zero] at lo;omega
  have bz:B=0:=by simpa [z.1] using z.2
  rw[bz,zero_mul,zero_add] at Af5
  rw[Af5,natDegree_mul wn un] at dD
  omega
 rw[split η] at AdM Af5
 change A*(y+h^128)+XP=W*e^128 at AdM
 change B*(y+h^128)+D=W*U at Af5
 change U=l*e^128+p^128 at eu
 rw[eu] at Af5
 apply EGX (A:=A) (B:=B-A*l) (XP:=XP+A*y) (D:=D-XP*l+(B-A*l)*y)
  (e:=e) (p:=p) (by omega) (by omega) (by omega) MM dW dh an wn
  _ _ _ (LSd η) (LJj η) (LRs η) (nonzero η) dy dl
 .linear_combination AdM
 .linear_combination Af5-l*AdM
 linear_combination mix
end
section
variable {S:Source F} {p:F[X]} (η:BF64→+*F)
local notation "Hi" => linear η AHY
local notation "Lo" => linear η ZN
attribute [local irreducible] linear
private theorem ImL (f:Frame S 128 16384 Hi Lo p)
  (de:S.e.natDegree<=145) (dp:p.natDegree<=145):
  ABj S 1 0 145 Hi/\ABj S 1 0 145 1:=by
 constructor
 .refine ⟨AFa S.e*C Hi-AFa p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   refine max_le (natDegree_mul_le.trans ?_) ((AiC _).trans dp)
   rw[natDegree_C,add_zero]
   exact (AiC _).trans de
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  rw[map_sub,map_mul,A5b,A5b,BYq,pow_zero,one_mul,pow_one]
  change S.e.eval₂ σ x*(Hi).eval₂ σ (x+y)=_
  rw[f.high R σ x y]
  linear_combination hJ
 refine ⟨AFa S.e,(AiC _).trans de,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_one,mul_one,pow_one,pow_zero,one_mul,A5b]
private theorem mix [CharP F 2] (f:Frame S 128 16384 Hi Lo p)
  (de:S.e.natDegree<=145) (dp:p.natDegree<=145)
  (no:¬ Cut S ((16819+S.U.natDegree)/3)) {B D W:F[X]} (dB:B.natDegree<=435) (dD:D.natDegree<=435)
  (Af5:B*Hi+D=W*S.U):p*B=S.e*D:=by
 by_contra n
 apply no
 refine ⟨1,by decide,p*B-S.e*D,sub_ne_zero.mpr n,?_,?_⟩
 .apply (natDegree_sub_le _ _).trans_lt
  apply max_lt
  .exact natDegree_mul_le.trans_lt ((Nat.add_le_add dp dB).trans_lt (by omega))
  exact natDegree_mul_le.trans_lt ((Nat.add_le_add de dD).trans_lt (by omega))
 intro R _ _ σ x y nil hJ hU he
 rw[pow_one] at nil
 have z:p*B-S.e*D=S.J*B-S.e*W*S.U:=by rw[f.ej];linear_combination -S.e*Af5
 rw[nil,add_zero,z,map_sub,map_mul,map_mul]
 have hv:(eval₂RingHom σ x) S.J=0:=hJ
 have hu:(eval₂RingHom σ x) S.U=0:=hU
 rw[hv,hu,zero_mul,mul_zero,sub_zero]
variable [CharP F 2] [PerfectRing F 2]
private theorem narrow (f:Frame S 128 16384 Hi Lo p)
  (lo:15808<=S.U.natDegree) (hi:S.e.natDegree<=145) (dp:p.natDegree<=145)
  (no:¬ Cut S ((16819+S.U.natDegree)/3)) {A B XP D:F[X]}
  (dA:A.natDegree<=435) (dB:B.natDegree<=435) (dC:XP.natDegree<=435) (dD:D.natDegree<=435)
  (eq:(A*Hi+XP)*S.U=(B*Hi+D)*S.e^S.ℓ):A=0/\B=0/\XP=0/\D=0:=by
 have ex:S.e^S.ℓ∣A*Hi+XP:=f.AsZ.symm.dvd_of_dvd_mul_right ⟨B*Hi+D,by rw[eq,mul_comm]⟩
 obtain ⟨W,hw⟩:=ex
 rw[mul_comm (S.e^S.ℓ)] at hw
 have hx:B*Hi+D=W*S.U:=by
  apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
  rw[<-eq,hw]
  ring
 have dh:(Hi).natDegree=16384:=udv η AHY 14 uhw.1 uhw.2
 have nh:Hi≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 by_cases wn:W=0
 .have low (a c:F[X]) (dc:c.natDegree<=435) (he:a*Hi+c=0):a=0/\c=0:=by
   by_cases az:a=0
   .exact ⟨az,by simpa [az] using he⟩
   have dl:c.natDegree<(a*Hi).natDegree:=by rw[natDegree_mul az nh,dh];omega
   have d':=(natDegree_add_eq_left_of_natDegree_lt dl)
   rw[he,natDegree_zero,natDegree_mul az nh,dh] at d'
   omega
  rw[wn,zero_mul] at hw hx
  obtain ⟨a,c⟩:=low A XP dC hw
  obtain ⟨b,d⟩:=low B D dD hx
  exact ⟨a,b,c,d⟩
 rw[f.len] at hw
 exact False.elim (GTr η dA dB dC dD lo wn hw hx
  (by rw[f.eu,f.len]) (mix η f hi dp no dB dD hx))
private theorem independent (f:Frame S 128 16384 Hi Lo p)
  (lo:15808<=S.U.natDegree) (hi:S.e.natDegree<=145) (dp:p.natDegree<=145)
  (no:¬ Cut S ((16819+S.U.natDegree)/3))
  (w:Bool × Bool × Fin (435+1) ->F) (hn:w≠0):
  (∑ i,C (w i)*BDs Hi 1 S.U (S.e^S.ℓ) 435 i)≠0:=by
 let r (i j:Bool):=row (fun t=>w (i,j,t))
 let g (i:Bool):=∑ j,pick S.U (S.e^S.ℓ) j*r i j
 have eq:(∑ i,C (w i)*BDs Hi 1 S.U (S.e^S.ℓ) 435 i)=∑ i,pick Hi 1 i*g i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold BDs
  ring
 rw[eq]
 intro z
 simp only[g,Fintype.sum_bool,pick,ite_true,Bool.false_eq_true,ite_false] at z
 have rd (i j:Bool):(r i j).natDegree<=435:=BYu _
 obtain ⟨a,b,c,d⟩:=narrow η f lo hi dp no (rd true true)
  (show (-(r true false)).natDegree<=435 by rw[natDegree_neg];exact rd _ _)
  (rd false true)
  (show (-(r false false)).natDegree<=435 by rw[natDegree_neg];exact rd _ _)
  (by linear_combination z)
 have zr:∀ i j,r i j=0:=by
  rintro (_|_) (_|_)
  .exact neg_eq_zero.mp d
  .exact c
  .exact neg_eq_zero.mp b
  exact a
 apply hn
 funext ⟨i,j,t⟩
 exact row_zero _ (zr i j) t
theorem u8E (f:Frame S 128 16384 Hi Lo p)
  (lo:15808<=S.U.natDegree) (hi:S.U.natDegree<=18560):Cut S ((16819+S.U.natDegree)/3):=by
 have t:=f.top
 have de:S.e.natDegree<=145:=by omega
 have dp:p.natDegree<=145:=by omega
 obtain ⟨ph,po⟩:=ImL η f de dp
 have dh:(Hi).natDegree=16384:=udv η AHY 14 uhw.1 uhw.2
 by_contra no
 obtain ⟨_,_,pu,pe⟩:=f.pack le_rfl
 let P:=BDs Hi 1 S.U (S.e^S.ℓ) 435
 have pk (z):ABj S 1 S.ℓ (145+435) (P z):=by
  have a:ABj S 1 0 145 (pick Hi 1 z.1):=by unfold pick;split;exact ph;exact po
  have b:ABj S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pe
  simpa [P,BDs] using ((a.mul b).shift z.2.2.val).raise
   (show 145+0+z.2.2.val<=145+435 by omega)
 have top (z):(P z).natDegree<=16384+S.U.natDegree+435:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  .apply natDegree_mul_le.trans
   apply Nat.add_le_add
   .unfold pick
    split
    .exact dh.le
    simp
   unfold pick
   split
   .exact le_rfl
   rw[natDegree_pow,f.len]
   omega
  rw[natDegree_X_pow];omega
 have count:(145+435+1)*3<Fintype.card (Bool × Bool × Fin (435+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  decide
 obtain ⟨q,hq,dq,MG⟩:=BhN S P 1 S.ℓ (145+435) 3 _ pk top
  (independent η f (by omega) de dp no) (by rw[f.len];decide) count
 exact no ⟨3,by decide,q,hq,by omega,MG⟩
end
end ukN
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] LY
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64→+*F)
private def K3:List BF64:=[HE 8579163616932992086,HE 14201539980197455030,HE 380895073862046077,HE 15005724791827166294]
private theorem L7:AUS η 6 K3 (linear η AcN)=1:=by
 rw[ui0,show dot 6 K3 AcN=1 by decide+kernel,map_one]
private theorem L6:AUS η 6 K3 ((linear η Abc)^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 K3 (shift 0 Abc)=0 by decide+kernel,map_zero]
private theorem LP:AUS η 6 K3 ((linear η Abc)^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 K3 (shift 1 Abc)=0 by decide+kernel,map_zero]
private def K5:List BF64:=[HE 12896990603122257228,HE 9652093818385525639]
private theorem hi9:AUS η 6 K5 (linear η A9F)=1:=by
 rw[ui0,show dot 6 K5 A9F=1 by decide+kernel,map_one]
private theorem LR:AUS η 6 K5 ((linear η AqA)^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 K5 (shift 0 AqA)=0 by decide+kernel,map_zero]
private theorem Lg (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64<=V/\V<=512/\AXS S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have hd:(linear η AcN).natDegree<=2048:=ujC η AcN 11 (by decide)
 have st2:=f.start (ueW η AcN) hd (L7 η) 2
 have st1:=f.reduce (ueW η Abc) dt 1 (by decide)
  (LP η) 1024 st2 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 10 m (by omega) hi⟩)
 have st0:=f.reduce (ueW η Abc) dt 0 (by decide)
  (L6 η) 512 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem Ln (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+2048):
  ∃ V:ℕ,64<=V/\V<=1024/\AXS S 1 (1*1024) c (d+1*(1024*d)) V:=by
 have hd:(linear η AcN).natDegree<=2048:=ujC η AcN 11 (by decide)
 have st1:=f.start (ueW η AcN) hd (L7 η) 1
 have st0:=f.reduce (ueW η Abc) dt 0 (by decide)
  (L6 η) 1024 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 10 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem Lq (f:Frame S 2048 1024 (linear η A9F) (linear η AqA) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree<=c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=2048*S.e.natDegree+1024):
  ∃ V:ℕ,64<=V/\V<=512/\AXS S 1 (1*2048) c (d+1*(2048*d)) V:=by
 have hd:(linear η A9F).natDegree<=1024:=ujC η A9F 10 (by decide)
 have st1:=f.start (ueW η A9F) hd (hi9 η) 1
 have st0:=f.reduce (ueW η AqA) dt 0 (by decide)
  (LR η) 512 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,Ba1 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,u,a⟩
private theorem Ls (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  (dy:S.U.natDegree=1536):Cut S 460:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+512:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=Mx5 η f rfl cc (by omega) dt
 apply oD u v w 8 3 1 63 56 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk'<;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem Lw (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  (dy:S.U.natDegree=2048):Cut S 640:=by
 have t:=f.top
 by_cases ed:S.e.natDegree=0
 .obtain ⟨r,hr,q,hq,dq,uq⟩:=Haq η f ed (by omega)
  exact ⟨r,hr,q,hq,by omega,uq⟩
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=Lg η f rfl cc (by omega) dt
 by_cases small:V<=319
 .apply oD u v w 5 1 2 63 27 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0\/k.val=1\/k.val=2:=by omega
   have hk':k'.val=0\/k'.val=1\/k'.val=2:=by omega
   rcases hk with hk|hk|hk<;>rcases hk' with hk'|hk'|hk'<;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 apply oD u v w 11 1 1 319 43 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk'<;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
omit [CharP F 2] in
private theorem Lx (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  (dy:S.U.natDegree=2560):Cut S 810:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+512:=by lia
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 5 3 0 511 23 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>lia
 .omega
 .decide
private theorem M5 (f:Frame S 1024 2048 (linear η AcN) (linear η Abc) p)
  (dy:S.U.natDegree=3072):Cut S 1250:=by
 have t:=f.top
 by_cases z:S.e.natDegree=0
 .have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+3072:=by omega
  obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
  apply oD u v (flat S) 2 6 0 1023 20 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  .omega
  .decide
 by_cases one:S.e.natDegree=1
 .have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
  have dt:S.U.natDegree=1024*S.e.natDegree+2048:=by omega
  obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
  obtain ⟨V,lV,uV,w⟩:=Ln η f rfl cc (by omega) dt
  apply oD u (flat S) w 2 0 1 63 5 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0\/k.val=1:=by omega
   have hk':k'.val=0\/k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk'<;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=5:=by omega
 have dt:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 apply oD u v (flat S) 8 1 0 1023 17 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 .omega
 .decide
private theorem M8 (f:Frame S 2048 1024 (linear η A9F) (linear η AqA) p)
  (dy:S.U.natDegree=3072):Cut S 635:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 have dt:S.U.natDegree=2048*S.e.natDegree+1024:=by omega
 obtain ⟨u,v⟩:=f.Ag5 rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=Lq η f rfl cc (by omega) dt
 by_cases small:V<=319
 .apply oD u (flat S) w 12 0 2 63 27 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0\/k.val=1\/k.val=2:=by omega
   have hk':k'.val=0\/k'.val=1\/k'.val=2:=by omega
   rcases hk with hk|hk|hk<;>rcases hk' with hk'|hk'|hk'<;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 apply oD u (flat S) w 15 0 1 319 29 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0\/k.val=1:=by omega
  have hk':k'.val=0\/k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk'<;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
end
structure Owt (H z y m:ℤ):Prop extends HX4 H z y m where
 TF0:H=32->15808<=y->16768<=y\/16000+4*z<=y\/m<=11800
 TFq:H=128->(y<=4352->2*m<=680+y)/\(4608<=y->5376<=y\/2*m<=520+y)
 TF5:H=64->(y<=8576->3*m<=8448+y->6*m+z<=3*y+11880)/\(548864+16*z<=67*y->9216<=y\/3*m<=8900+y)
 TFr:H=256->(y=1536→m<=460)/\(y=2048→m<=640)/\(y=2560→m<=810)/\
  (3072<=y->3584<=y\/m<=1250)
 TFs:H=512->3072<=y->4096<=y\/m<=635
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
private theorem K4 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem Oyd (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  Owt ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (AM7 (A.WT B) U ON):=by
 intro U
 refine ⟨GXt A B j J e jn en gd ed num ON,?_,?_,?_,?_,?_⟩
 .intro hh lo
  have hp:j=5:=K4 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 5 J e jn en gd ed num ON ZN AHY 16384
   (by decide) (udv emb ZN 6 unQ.1 unQ.2) CRg
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:16768<=(U.natDegree:ℤ)
  .exact .inl hi
  right
  by_cases O1:16000+4*(B.den.natDegree:ℤ)<=U.natDegree
  .exact .inl O1
  have GBr:=bound _ (f.witness (ukN.u8E emb f (by omega) (by omega)))
  exact .inr (by omega)
 .intro hh
  have hp:j=7:=K4 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 7 J e jn en gd ed num ON AHr AG6 4096
   (by decide) (udv emb AHr 8 uqC.1 uqC.2) C6x
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  constructor
  .intro low
   have x:=bound _ (f.witness (unp emb f ((S.U.natDegree+680)/2) (.inl (by omega))))
   omega
  intro lo
  by_cases high:5376<=(U.natDegree:ℤ)
  .exact .inl high
  right
  have x:=bound _ (f.witness (unp emb f ((S.U.natDegree+520)/2) (.inr (by omega))))
  omega
 .intro hh
  have hp:j=6:=K4 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 6 J e jn en gd ed num ON ABx AAZ 8192
   (by decide) (udv emb ABx 7 ujt.1 ujt.2) Ci1
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  constructor
  .intro lo yL
   by_cases top:S.U.natDegree<=6528
   .have x:=bound _ (f.witness (R9b emb f top))
    omega
   have yb:6656<=S.U.natDegree:=by omega
   omega
  intro lo
  by_cases high:9216<=(U.natDegree:ℤ)
  .exact .inl high
  right
  have x:=bound _ (f.witness (R9a emb f (by omega) (by omega)))
  omega
 .intro hh
  have hp:j=8:=K4 _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 8 J e jn en gd ed num ON Abc AcN 2048
   (by decide) (udv emb Abc 9 u4D.1 u4D.2) GZH
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  refine ⟨?_,?_,?_,?_⟩
  .intro h
   exact bound _ (f.witness (Ls emb f (by omega)))
  .intro h
   exact bound _ (f.witness (Lw emb f (by omega)))
  .intro h
   exact bound _ (f.witness (Lx emb f (by omega)))
  intro lower
  by_cases upper:3584<=(U.natDegree:ℤ)
  .exact .inl upper
  exact .inr (bound _ (f.witness (M5 emb f (by omega))))
 .intro hh lower
  have hp:j=9:=K4 _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=BK6 A B 9 J e jn en gd ed num ON AqA A9F 1024
   (by decide) (udv emb AqA 10 u4E.1 u4E.2) EsI
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->AM7 (A.WT B) U ON<=(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases upper:4096<=(U.natDegree:ℤ)
  .exact .inl upper
  exact .inr (bound _ (f.witness (M8 emb f (by omega))))
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJMass52
section UnitJPaint65
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw[coeff_mul] at h
 obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
theorem bits {p:F[X]} (hp:ATk p) {n:ℕ} (hn:p.coeff n≠0) (hi:n<128):
  n<=2\/n=4\/n=8\/n=16\/n=32\/n=64:=by
 by_cases low:n<=2
 .exact .inl low
 obtain ⟨i,rfl⟩:=hp n (by omega) hn
 have k:i<=6:=by
  by_contra! h
  have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 7<=i by omega)
  omega
 interval_cases i<;>omega
theorem AEK (p:F[X]) (r j:ℕ):
  (p^(2^j)).coeff (r*2^j)=(p.coeff r)^(2^j):=by
 have eq:p=∑n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 conv=>lhs;rw[eq,sum_pow_char_pow,finsetSum_coeff]
 rw[Finset.sum_eq_single r]
 .rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
 .intro x _ nx
  have dif:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne dif.symm]
 intro h
 have z:p.coeff r=0:=by by_contra a;exact h (mem_support_iff.mpr a)
 rw[z,map_zero,zero_pow (by positivity),coeff_zero]
private theorem L8 {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 20=
 (a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,4),(4,16)}
 have sub:t⊆Finset.antidiagonal 20:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=20:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem LC {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 36=
 (a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,4),(4,32)}
 have sub:t⊆Finset.antidiagonal 36:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=36:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem Kj {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 68=
 (a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,4),(4,64)}
 have sub:t⊆Finset.antidiagonal 68:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=68:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem L9 {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 24=
 (a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,8),(8,16)}
 have sub:t⊆Finset.antidiagonal 24:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=24:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem LI {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 40=
 (a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,8),(8,32)}
 have sub:t⊆Finset.antidiagonal 40:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=40:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem L5 {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 72=
 (a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,8),(8,64)}
 have sub:t⊆Finset.antidiagonal 72:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=72:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem LL {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 48=
 (a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,16),(16,32)}
 have sub:t⊆Finset.antidiagonal 48:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=48:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem K6 {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 80=
 (a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,16),(16,64)}
 have sub:t⊆Finset.antidiagonal 80:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=80:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
private theorem K7 {a b:F[X]} (ha:ATk a) (hb:ATk b):
 (a*b).coeff 96=
 (a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,32),(32,64)}
 have sub:t⊆Finset.antidiagonal 96:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=96:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hb (right_ne_zero_of_mul ne:b.coeff v≠0) (by omega)
 have hu:(a).coeff u≠0:=left_ne_zero_of_mul ne
 have bx:=bits ha hu (by omega)
 omega
theorem G2w {a b c:F[X]} (ha:ATk a) (hb:ATk b) (hc:ATk c):
 (a*b*c).coeff 112=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 16+(a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,16),(80,32),(48,64)}
 have sub:t⊆Finset.antidiagonal 112:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t,K7 ha hb,K6 ha hb,LL ha hb]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=112:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem G2v {a b c:F[X]} (ha:ATk a) (hb:ATk b) (hc:ATk c):
 (a*b*c).coeff 104=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,8),(72,32),(40,64)}
 have sub:t⊆Finset.antidiagonal 104:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t,K7 ha hb,L5 ha hb,LI ha hb]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=104:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem GY4 {a b c:F[X]} (ha:ATk a) (hb:ATk b) (hc:ATk c):
 (a*b*c).coeff 88=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,8),(72,16),(24,64)}
 have sub:t⊆Finset.antidiagonal 88:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t,K6 ha hb,L5 ha hb,L9 ha hb]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=88:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem G2u {a b c:F[X]} (ha:ATk a) (hb:ATk b) (hc:ATk c):
 (a*b*c).coeff 100=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,4),(68,32),(36,64)}
 have sub:t⊆Finset.antidiagonal 100:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t,K7 ha hb,Kj ha hb,LC ha hb]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=100:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
theorem GY3 {a b c:F[X]} (ha:ATk a) (hb:ATk b) (hc:ATk c):
 (a*b*c).coeff 84=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,4),(68,16),(20,64)}
 have sub:t⊆Finset.antidiagonal 84:=by
  intro z mem
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset sub]
 .simp[add_assoc,t,K6 ha hb,Kj ha hb,L8 ha hb]
 rintro ⟨u,v⟩ mem AOM
 have eq:u+v=84:=Finset.mem_antidiagonal.mp mem
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at AOM
 by_contra ne
 have hv:=bits hc (right_ne_zero_of_mul ne:c.coeff v≠0) (by omega)
 have hu:(a*b).coeff u≠0:=left_ne_zero_of_mul ne
 obtain ⟨r,s,eq1,hr,hs⟩:=factor hu
 have bs:=bits hb hs (by omega)
 have bx:=bits ha hr (by omega)
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJPaint65
