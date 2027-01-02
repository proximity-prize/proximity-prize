import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
section UnitJLinear65
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def scan(η:BF64 →+* F)(p:F[X]):F:=
 p.coeff 2*η (iU 15007592781976051835)+
 p.coeff 4*η (iU 2681102883090597526)+
 p.coeff 8*η (iU 15579231096560732239)+
 p.coeff 16*η (iU 12071587467373723359)+
 p.coeff 32*η (iU 14726127246391036341)+
 p.coeff 64*η (iU 12907361385698063342)
variable (η:BF64 →+* F)
lemma ccR(p q:F[X]):scan η (p+q)=scan η p+scan η q:=by
 simp only[scan,coeff_add];ring
lemma dxW(a:F)(p:F[X]):scan η (C a*p)=a*scan η p:=by
 simp only[scan,coeff_C_mul];ring
lemma epP{p:F[X]}(a:p.natDegree<=1):scan η p=0:=by
 unfold scan
 simp only[coeff_eq_zero_of_natDegree_lt (show p.natDegree<2 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<4 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<8 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<16 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<32 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<64 by omega),zero_mul,add_zero]
lemma fQ7(q:F[X]):scan η (q*Polynomial.X^128)=0:=by
 unfold scan
 simp[coeff_mul_X_pow',show ¬128<=2 by decide,show ¬128<=4 by decide,show ¬128<=8 by decide,show ¬128<=16 by decide,show ¬128<=32 by decide,show ¬128<=64 by decide]
lemma jUl:scan η ((linear η abF))=1:=by
 have a:((linear η abF)).coeff 2=η (iU 8613978429838502255):=by
  exact uek η abF 1
 have b:((linear η abF)).coeff 4=η (iU 14261670969345297925):=by
  exact uek η abF 2
 have c:((linear η abF)).coeff 8=η (iU 12254737762656960975):=by
  exact uek η abF 3
 have d:((linear η abF)).coeff 16=η (iU 10182419844843396460):=by
  exact uek η abF 4
 have e:((linear η abF)).coeff 32=η (iU 17961042017278059423):=by
  exact uek η abF 5
 have f:((linear η abF)).coeff 64=η (iU 17727181491632236913):=by
  exact uek η abF 6
 unfold scan
 rw[a,b,c,d,e,f]
 simp only[<-map_mul,<-map_add]
 rw[<-map_one η]
 exact congrArg η (by decide+kernel)
lemma jUm:scan η ((linear η abh))=0:=by
 have a:((linear η abh)).coeff 2=η (iU 4710471732561905925):=by
  exact uek η abh 1
 have b:((linear η abh)).coeff 4=η (iU 10831700162888645672):=by
  exact uek η abh 2
 have c:((linear η abh)).coeff 8=η (iU 12520946048692256141):=by
  exact uek η abh 3
 have d:((linear η abh)).coeff 16=η (iU 6499741950313146293):=by
  exact uek η abh 4
 have e:((linear η abh)).coeff 32=η (iU 3163616784797158899):=by
  exact uek η abh 5
 have f:((linear η abh)).coeff 64=η (iU 8108592117424070881):=by
  exact uek η abh 6
 unfold scan
 rw[a,b,c,d,e,f]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide+kernel)
lemma jUn:scan η ((linear η Cz))=0:=by
 have a:((linear η Cz)).coeff 2=η (iU 16495366075478174036):=by
  exact uek η Cz 1
 have b:((linear η Cz)).coeff 4=η (iU 6968005807143142718):=by
  exact uek η Cz 2
 have c:((linear η Cz)).coeff 8=η (iU 6599959795977431681):=by
  exact uek η Cz 3
 have d:((linear η Cz)).coeff 16=η (iU 6318006798845402184):=by
  exact uek η Cz 4
 have e:((linear η Cz)).coeff 32=η (iU 9920348466408400594):=by
  exact uek η Cz 5
 have f:((linear η Cz)).coeff 64=η (iU 12386826283731707369):=by
  exact uek η Cz 6
 unfold scan
 rw[a,b,c,d,e,f]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide+kernel)
lemma jUo:scan η ((linear η abh)^2)=0:=by
 have a:((linear η abh)^2).coeff 2=η (iU 8556972696170984457):=by
  have h:=QB (linear η abh) (2^0) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have b:((linear η abh)^2).coeff 4=η (iU 11821946058436123297):=by
  have h:=QB (linear η abh) (2^1) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have c:((linear η abh)^2).coeff 8=η (iU 9987272087023918810):=by
  have h:=QB (linear η abh) (2^2) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have d:((linear η abh)^2).coeff 16=η (iU 17238781532404800204):=by
  have h:=QB (linear η abh) (2^3) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have e:((linear η abh)^2).coeff 32=η (iU 17990884516848347489):=by
  have h:=QB (linear η abh) (2^4) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have f:((linear η abh)^2).coeff 64=η (iU 8837484785089110965):=by
  have h:=QB (linear η abh) (2^5) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 unfold scan
 rw[a,b,c,d,e,f]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide+kernel)
lemma gzm:scan η ((linear η Cz)^2)=0:=by
 have a:((linear η Cz)^2).coeff 2=η (iU 9158326827523393227):=by
  have h:=QB (linear η Cz) (2^0) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have b:((linear η Cz)^2).coeff 4=η (iU 6482736654892209697):=by
  have h:=QB (linear η Cz) (2^1) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have c:((linear η Cz)^2).coeff 8=η (iU 15876300802673912100):=by
  have h:=QB (linear η Cz) (2^2) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have d:((linear η Cz)^2).coeff 16=η (iU 13381561737605908189):=by
  have h:=QB (linear η Cz) (2^3) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have e:((linear η Cz)^2).coeff 32=η (iU 16992344487832168176):=by
  have h:=QB (linear η Cz) (2^4) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have f:((linear η Cz)^2).coeff 64=η (iU 9497451841950448962):=by
  have h:=QB (linear η Cz) (2^5) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 unfold scan
 rw[a,b,c,d,e,f]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide+kernel)
lemma jUp:scan η ((linear η Cz)^4)=0:=by
 have a:((linear η Cz)^4).coeff 2=η (iU 0):=by
  rw[show iU 0=(0:BF64) by decide+kernel,map_zero]
  by_contra j
  obtain⟨k,e,_⟩:=uiL (linear η Cz) 2 2 j
  norm_num at e;omega
 have b:((linear η Cz)^4).coeff 4=η (iU 13853645106257191410):=by
  have h:=QB (linear η Cz) (2^0) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have c:((linear η Cz)^4).coeff 8=η (iU 17908870440224204909):=by
  have h:=QB (linear η Cz) (2^1) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have d:((linear η Cz)^4).coeff 16=η (iU 2969542794763813517):=by
  have h:=QB (linear η Cz) (2^2) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have f:((linear η Cz)^4).coeff 32=η (iU 11875116620339056907):=by
  have h:=QB (linear η Cz) (2^3) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 have g:((linear η Cz)^4).coeff 64=η (iU 789391445589156737):=by
  have h:=QB (linear η Cz) (2^4) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide+kernel))
 unfold scan
 rw[a,b,c,d,f,g]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide+kernel)
end
end ProximityPrize.SubmissionBinaryLower.DE.J65
end UnitJLinear65
section UnitJEnd65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma dHv{p:F[X]}(d:p.natDegree<128)(q:F[X])(j i:ℕ)(c:i<128):
 (p*q^128).coeff (i+j*128)=p.coeff i*(q.coeff j)^128:=by
 rw[coeff_mul,Finset.sum_eq_single (i,j*128)]
 ·exact congrArg (p.coeff i*·) (QB q j 7)
 ·rintro⟨a,b⟩ hab ne
  have e:a+b=i+j*128:=Finset.mem_antidiagonal.mp hab
  dsimp only
  by_cases h:p.coeff a=0
  ·rw[h,zero_mul]
  have l:=le_natDegree_of_ne_zero h
  by_cases z:(q^128).coeff b=0
  ·rw[z,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 7 b z
  norm_num at hk
  exact(ne (Prod.ext (by dsimp;omega) (by dsimp;omega))).elim
 simp[Finset.mem_antidiagonal]
private lemma mFc{p q r s c d f g:F[X]}
 (h:p.natDegree<128)(k:q.natDegree<128)(l:r.natDegree<128)(ds:s.natDegree<128)
 (m:p*c^128=q*d^128+r*f^128+s*g^128)(j:ℕ):
 p*C ((c.coeff j)^128)=q*C ((d.coeff j)^128)+r*C ((f.coeff j)^128)+s*C ((g.coeff j)^128):=by
 ext i
 simp only[coeff_add,coeff_mul_C]
 by_cases b:i<128
 ·have e:=congrArg (fun a:F[X]=>a.coeff (i+j*128)) m
  simp only[coeff_add,dHv h _ _ _ b,dHv k _ _ _ b,dHv l _ _ _ b,dHv ds _ _ _ b] at e
  exact e
 simp[coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show r.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show s.natDegree < i by omega)]
private lemma cMc{t l:F[X]}(g:l.coeff 1≠0)(h:t.coeff 1=0)(j:t.coeff 2≠0)
 {a b c:F}(q:t*C a+l*C b+C c=0):a=0/\b=0/\c=0:=by
 have e:=congrArg (fun p:F[X]=>p.coeff 1) q
 simp only[coeff_add,coeff_mul_C,h,zero_mul,zero_add,coeff_C,one_ne_zero,ite_false,add_zero,coeff_zero] at e
 have f:=(mul_eq_zero.mp e).resolve_left g
 rw[f,map_zero,mul_zero,add_zero] at q
 have w:=congrArg (fun p:F[X]=>p.coeff 2) q
 simp[coeff_mul_C] at w
 have d:=w.resolve_left j
 rw[d,map_zero,mul_zero,zero_add] at q
 exact⟨d,f,C_injective (q.trans (map_zero C).symm)⟩
lemma mmB{p e l t c d f g:F[X]}(D:e≠0)(B:c≠0)
 (M:p.natDegree<=70)(K:e.natDegree<=4)(L:l.natDegree<=64)(dt:t.natDegree<=64)
 (G:l.coeff 1≠0)(I:t.coeff 1=0)(J:t.coeff 2≠0)
 (E:p*c^128=t*e*d^128+l*e*f^128+e*g^128):
 ∃ a b u:F,d=C a*c/\f=C b*c/\g=C u*c /\
 p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
 have o:=mFc (by omega) (natDegree_mul_le.trans_lt (by omega))
  (natDegree_mul_le.trans_lt (by omega)) (by omega) E
 let j:=c.natDegree
 have h:c.coeff j≠0:=leadingCoeff_ne_zero.mpr B
 have H:C ((c.coeff j)^128)≠(0:F[X]):=C_ne_zero.mpr (pow_ne_zero _ h)
 let a:=d.coeff j/c.coeff j
 let b:=f.coeff j/c.coeff j
 let u:=g.coeff j/c.coeff j
 have k:p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
  apply mul_right_cancel₀ H
  rw[o]
  have w:d.coeff j=a*c.coeff j:=(div_mul_cancel₀ _ h).symm
  have z:f.coeff j=b*c.coeff j:=(div_mul_cancel₀ _ h).symm
  have A:g.coeff j=u*c.coeff j:=(div_mul_cancel₀ _ h).symm
  rw[w,z,A,mul_pow,mul_pow,mul_pow,map_mul,map_mul,map_mul]
  ring
 have n (i:ℕ):
    d.coeff i=a*c.coeff i/\f.coeff i=b*c.coeff i/\g.coeff i=u*c.coeff i:=by
  have q:=o i
  rw[k] at q
  have s:t*C ((d.coeff i)^128-(a*c.coeff i)^128)+
     l*C ((f.coeff i)^128-(b*c.coeff i)^128)+C ((g.coeff i)^128-(u*c.coeff i)^128)=0:=by
   apply mul_left_cancel₀ D
   simp only[mul_pow,map_mul,map_sub]
   linear_combination -q
  obtain⟨w,z,A⟩:=cMc G I J s
  have m (x y:F)(v:x^128-y^128=0):x=y:=by
   have r:(x-y)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7];exact v
   exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero r)
  exact⟨m _ _ w,m _ _ z,m _ _ A⟩
 refine⟨a,b,u,?_,?_,?_,k⟩
 ·ext i;rw[coeff_C_mul];exact(n i).1
 ·ext i;rw[coeff_C_mul];exact(n i).2.1
 ·ext i;rw[coeff_C_mul];exact(n i).2.2
end
end ProximityPrize.SubmissionBinaryLower.DE.J65
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma l2f[PerfectRing F 2](η:BF64 →+* F):
 ∃ (t:F[X])(z:F),(linear η Cz)^2=t+(C z*Polynomial.X)^128/\t.natDegree<=64 /\
 t.coeff 1=0/\t.coeff 2≠0/\(linear η Cz).coeff 1≠0:=by
 let l:=linear η Cz
 let a:=l.coeff 64
 let z:=((frobeniusEquiv F 2).symm^[7]) (a^2)
 have d:z^128=a^2:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 _ 7
 let v:=l-C a*Polynomial.X^64
 have m:v.natDegree<=32:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j e
  by_cases b:j=64
  ·subst j;simp[v,a]
  have w:l.coeff j=0:=by
   by_contra h
   obtain⟨i,rfl⟩:=usv η Cz j h
   have c:2^i<=64:=(le_natDegree_of_ne_zero h).trans (ujC η Cz 6 (by decide))
   have p:5 < i:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp e
   have o:i<=6:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp c
   have:i=6:=by omega
   subst i;exact b rfl
  simp[v,w,coeff_C_mul,coeff_X_pow,b,Ne.symm b]
 have n:l.coeff 1≠0:=by
  have r:l.coeff 1=η (Gg Cz 0):=uek η Cz 0
  rw[r]
  exact(map_ne_zero η).mpr (by decide+kernel)
 have g:v.coeff 1≠0:=by simpa [v,coeff_C_mul,coeff_X_pow] using n
 refine⟨v^2,z,?_,?_,?_,?_,n⟩
 ·have h:l=v+C a*Polynomial.X^64:=by unfold v;ring
  change l^2=_
  rw[h,CharTwo.add_sq,mul_pow,mul_pow,<-map_pow C z 128,d,map_pow C a 2,<-pow_mul]
 ·rw[natDegree_pow];omega
 ·by_contra f
  obtain⟨k,hk,_⟩:=uiL v 1 1 f
  norm_num at hk;omega
 ·have b:(v^2).coeff 2=(v.coeff 1)^2:=QB v 1 1
  rw[b];exact pow_ne_zero _ g
private lemma i43(η:BF64 →+* F){t:F[X]}{z:F}
 (d:(linear η Cz)^2=t+(C z*Polynomial.X)^128)(a b u:F):
 let P:=linear η abh+(t*C (a^128)+linear η Cz*C (b^128)+C (u^128))
 scan η P=0/\scan η (P^2)=0:=by
 intro P
 have h:scan η ((C z*Polynomial.X)^128)=0:=by rw[mul_pow];exact fQ7 _ _
 have j:scan η (((C z*Polynomial.X)^128)^2)=0:=by
  rw[mul_pow,pow_two]
  rw[<-mul_assoc]
  exact fQ7 _ _
 have f:scan η t=0:=by
  have r:=gzm η
  rwa[d,ccR,h,add_zero] at r
 have g:scan η (t^2)=0:=by
  have r:=jUp η
  rw[show (4:ℕ)=2*2 by decide,pow_mul,d,CharTwo.add_sq,ccR,j,add_zero] at r
  exact r
 have e (x:F):scan η (C x)=0:=epP _ (by simp)
 have c:P=linear η abh+(C (a^128)*t+C (b^128)*linear η Cz+C (u^128)):=by unfold P;ring
 rw[c]
 constructor
 ·simp only[ccR,dxW,jUm,jUn,f,e,mul_zero,add_zero]
 simp only[CharTwo.add_sq,mul_pow,<-map_pow,ccR,dxW,jUo,gzm,g,e,mul_zero,add_zero]
lemma jme[PerfectRing F 2](η:BF64 →+* F)
 {p e c d f g:F[X]}(w:c≠0)(x:e≠0)(G:p.natDegree<=65)(A:e.natDegree<=4)
 (j:p*c^128=e*(linear η abh*c^128+(d^128*(linear η Cz)^2+f^128*linear η Cz+g^128)))
 (o:c*e^2*linear η abF+(d*p^2+f*p*e+g*e^2)=0):False:=by
 obtain⟨t,z,et,dt,ta,tb,nz⟩:=l2f η
 let y:=linear η abh
 let l:=linear η Cz
 let h:=linear η abF
 let v:=C z*Polynomial.X
 have H:y.natDegree<=64:=ujC η abh 6 (by decide)
 have B:l.natDegree<=64:=ujC η Cz 6 (by decide)
 have n:(p-e*y).natDegree<=70:=(natDegree_sub_le _ _).trans (max_le (by omega)
   (natDegree_mul_le.trans (by omega)))
 have k:(p-e*y)*c^128=t*e*d^128+l*e*f^128+e*(g+v*d)^128:=by
  change p*c^128=e*(y*c^128+(d^128*l^2+f^128*l+g^128)) at j
  change l^2=t+v^128 at et
  rw[et] at j
  rw[show (g+v*d)^128=g^128+(v*d)^128 from add_pow_char_pow _ _ 2 7,mul_pow]
  linear_combination j
 obtain⟨a,b,u,da,fb,gg,pp⟩:=mmB x w n A B dt nz ta tb k
 let P:=y+(t*C (a^128)+l*C (b^128)+C (u^128))
 have q:p=e*P:=by unfold P;linear_combination pp
 have D:g=(C u-v*C a)*c:=by rw[da] at gg;linear_combination gg
 have s:h+C a*P^2+C b*P+(C u-v*C a)=0:=by
  change c*e^2*h+(d*p^2+f*p*e+g*e^2)=0 at o
  rw[D,q,da,fb] at o
  apply mul_left_cancel₀ (mul_ne_zero w (pow_ne_zero 2 x))
  linear_combination o
 have m:(C u-v*C a).natDegree<=1:=by
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·simp
  apply natDegree_mul_le.trans
  simpa using (show v.natDegree<=1 from natDegree_mul_le.trans (by simp))
 obtain⟨cp,cq⟩:=i43 η et a b u
 change scan η P=0 at cp
 change scan η (P^2)=0 at cq
 have E:scan η h=1:=jUl η
 have r:=congrArg (scan η) s
 rw[ccR,ccR,ccR,dxW,dxW,cp,cq,epP η m,E,
   epP η (p:=0) (by simp)] at r
 simpa using r
