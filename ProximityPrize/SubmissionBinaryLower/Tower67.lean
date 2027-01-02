import ProximityPrize.SubmissionBinaryLower.JEnd65
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section UnitJConic65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private lemma wc(i:ℕ)(p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private lemma wn[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases e:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma wb[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=wn i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma wg{A B C₀ a b c:F[X]}{i:ℕ}(p e:F[X])
 (d:residue 128 i A=Polynomial.X^i*a^128)
 (f:residue 128 i B=Polynomial.X^i*b^128)
 (g:residue 128 i C₀=Polynomial.X^i*c^128):
 residue 128 i (VT A B C₀ (p^128) (e^128))=Polynomial.X^i*(VT a b c p e)^128:=by
 unfold VT
 rw[residue_add,residue_add,<-pow_mul,<-pow_mul,show (128*2:ℕ)=2*128 by decide,
   pow_mul,pow_mul,wc,wc,wc,wc,d,f,g]
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma wi(a b c p e:F[X]):
 (VT a b c p e)^128=VT (a^128) (b^128) (c^128) (p^128) (e^128):=by
 unfold VT
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma wo{a b c d f g h p e N T:F[X]}(k:e≠0)
 (q:VT a b c p e*h+VT d f g p e=0)(j:p*N=e*T):
 (a*h+d)*T^2+(b*h+f)*T*N+(c*h+g)*N^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 k)
 unfold VT at q
 linear_combination N^2*q-((a*h+d)*(p*N+e*T)+(b*h+f)*e*N)*j
private lemma wf{A B:F[X]}(b:A≠0\/B≠0):
 ∃ i:ℕ,residue 128 i A≠0\/residue 128 i B≠0:=by
 have a (x:F[X])(nx:x≠0):residue 128 (x.natDegree%128) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases b with h|h
 ·exact⟨_,Or.inl (a _ h)⟩
 exact⟨_,Or.inr (a _ h)⟩
lemma l3a[PerfectRing F 2](η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}
 (O:A.natDegree<=453)(P:B.natDegree<=453)(Q:C₀.natDegree<=453)
 (R:D.natDegree<=453)(S:E.natDegree<=453)(U:G.natDegree<=517)
 (K:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=4))(I:p.natDegree<=65)(u:e≠0)(H:IsCoprime (e^128) (p^128))
 (top:1200<max (p^128).natDegree (e^128).natDegree)
 (m:VT A B C₀ (linear η Cz) 1≠0)
 (s:VT A B C₀ (p^128) (e^128)*(linear η abF)^128+VT D E G (p^128) (e^128)=0)
 (o:p*VT A B C₀ (linear η Cz) 1=
  e*((linear η abh)*VT A B C₀ (linear η Cz) 1+VT D E G (linear η Cz) 1)):False:=by
 obtain⟨i,hi⟩:∃i:ℕ,residue 128 i A≠0\/residue 128 i B≠0\/(residue 128 i C₀≠0/\e.natDegree<=4):=by
  rcases K with a|b|⟨c,V⟩
  ·obtain⟨i,h⟩:=wf (B:=B) (.inl a)
   exact⟨i,by tauto⟩
  ·obtain⟨i,h⟩:=wf (A:=A) (.inr b)
   exact⟨i,by tauto⟩
  obtain⟨i,h⟩:=wf (A:=C₀) (B:=C₀) (.inl c)
  exact⟨i,by tauto⟩
 obtain⟨a,ea,da⟩:=wb i A
 obtain⟨b,eb,db⟩:=wb i B
 obtain⟨c,ec,dc⟩:=wb i C₀
 obtain⟨d,ed,dd⟩:=wb i D
 obtain⟨f,ef,df⟩:=wb i E
 obtain⟨g,eg,dg⟩:=wb i G
 let h:=linear η abF
 let y:=linear η abh
 let l:=linear η Cz
 have k:VT a b c p e*h+VT d f g p e=0:=by
  have q:=congrArg (residue 128 i) s
  have L:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,wc,wg _ _ ea eb ec,wg _ _ ed ef eg,L,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^7)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have x:=congrArg (fun z:F[X]=>z^(2^7)) k
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^7:ℕ)≠0),show (2^7:ℕ)=128 by decide,
     wi,wi] at x
 let N:=VT (a^128) (b^128) (c^128) l 1
 let T:=VT (d^128) (f^128) (g^128) l 1
 have t:VT A B C₀ l 1*T=VT D E G l 1*N:=by
  apply mGv H top oT oT oT oT oT oT
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change VT A B C₀ (p^128) (e^128)*h^128+VT D E G (p^128) (e^128)=0 at s
  linear_combination VT A B C₀ (p^128) (e^128)*x-VT (a^128) (b^128) (c^128) (p^128) (e^128)*s
 have j:p*N=e*(y*N+T):=by
  change p*VT A B C₀ l 1=e*(y*VT A B C₀ l 1+VT D E G l 1) at o
  apply mul_left_cancel₀ m
  change VT A B C₀ l 1*_=VT A B C₀ l 1*_
  linear_combination N*o-e*t
 have J:a≠0\/b≠0:=by
  by_contra! z
  have w:residue 128 i C₀≠0/\e.natDegree<=4:=by simpa [ea,eb,z.1,z.2] using hi
  have C:c≠0:=by intro M;apply w.1;simp[ec,M]
  apply jme η C u I w.2
  ·simpa only[N,T,y,l,VT,z.1,z.2,zero_pow (by decide:(128:ℕ)≠0),zero_mul,
    zero_add,one_pow,mul_one] using j
  simpa only[VT,h,z.1,z.2,zero_mul,zero_add] using k
 apply mka (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η
  oT oT oT oT oT oT J
 have r:=wo u k j
 simp only[N,T,VT,mul_one,one_pow] at r
 exact r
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
private lemma wh{h x y:F[X]}(d:h.natDegree=16384)(dy:y.natDegree<=9000)
 (a:h*x+y=0):x=0/\y=0:=by
 have b:x=0:=by
  by_contra g
  have f:h≠0:=by intro z;rw[z,natDegree_zero] at d;omega
  have e:h*x= -y:=eq_neg_of_add_eq_zero_left a
  have c:=natDegree_mul f g
  rw[e,natDegree_neg] at c
  omega
 exact⟨b,by simpa[b] using a⟩
private lemma we{a b u v:F[X]}(g:u≠0)(d:IsCoprime u v)
 (du:325<u.natDegree)(db:b.natDegree<=325)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=d.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra c
  exact(not_le.mpr du) ((natDegree_le_of_dvd f c).trans db)
 rw[z,zero_mul,add_zero] at e
 exact⟨(mul_eq_zero.mp e).resolve_right g,z⟩
private lemma wq{A B C₀ D E G p e u:F[X]} [PerfectRing F 2](η:BF64 →+* F)
 (I:e≠0)(q:IsCoprime (e^128) (p^128))
 (top:1200<max (p^128).natDegree (e^128).natDegree)
 (n:u=linear η Cz*e^128+p^128)
 (k:A.natDegree<=325)(m:B.natDegree<=325)(r:C₀.natDegree<=325)
 (s:D.natDegree<=325)(t:E.natDegree<=325)(v:G.natDegree<=325)
 (J:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=4))(C:p.natDegree<=65)(o:C₀≠0)
 (g:linear η Kl*VT A B C₀ u (e^128)+VT D E G u (e^128)=0)
 (j:p*C₀=e*G):False:=by
 let y:=linear η abh
 let h:=linear η abF
 let l:=linear η Cz
 have O:y.natDegree<=64:=ujC η abh 6 oQ
 have M:l.natDegree<=64:=ujC η Cz 6 oQ
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have d (a b c:F[X])(da:a.natDegree<=325)(db:b.natDegree<=325)(dc:c.natDegree<=325):
    (a*l^2+b*l+c).natDegree<=453:=by
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) oT
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have H:V.natDegree<=453:=d A B C₀ k m r
 have N:W.natDegree<=453:=d D E G s t v
 have w:(D+A*y).natDegree<=453:=(natDegree_add_le _ _).trans
  (max_le oT (natDegree_mul_le.trans oT))
 have x:(E+B*y).natDegree<=453:=(natDegree_add_le _ _).trans
  (max_le oT (natDegree_mul_le.trans oT))
 have z:(W+V*y).natDegree<=517:=(natDegree_add_le _ _).trans
  (max_le oT (natDegree_mul_le.trans oT))
 have f:VT A B V l 1=C₀:=by
  unfold VT V
  ring_nf
  simp[CharTwo.two_eq_zero]
 apply l3a η (by exact k.trans oQ) (by exact m.trans oQ)
  H w x z (by by_cases K:A=0<;>by_cases L:B=0<;>simp[V,K,L] at J ⊢<;>tauto) C I q top
 ·exact f.symm ▸ o
 ·rw[ukN.split η] at g
  change (y+h^128)*VT A B C₀ u (e^128)+VT D E G u (e^128)=0 at g
  change u=l*e^128+p^128 at n
  rw[n] at g
  change VT A B V (p^128) (e^128)*h^128+VT (D+A*y) (E+B*y) (W+V*y) (p^128) (e^128)=0
  unfold VT at *
  rw[CharTwo.add_sq] at g
  unfold W V
  linear_combination g
 ·change p*VT A B V l 1=e*(y*VT A B V l 1+VT (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[f]
  unfold VT V W
  linear_combination (norm:=(ring_nf;simp[CharTwo.two_eq_zero])) j
private lemma wp{h x y:F[X]}(d:h.natDegree=16384)(dy:y.natDegree<=16383)
 (a:h*x+y=0):x=0/\y=0:=by
 have b:x=0:=by
  by_contra g
  have f:h≠0:=by intro z;rw[z,natDegree_zero] at d;omega
  have e:h*x= -y:=eq_neg_of_add_eq_zero_left a
  have c:=natDegree_mul f g
  rw[e,natDegree_neg] at c
  omega
 exact⟨b,by simpa[b] using a⟩
private lemma wj{a b c u v:F[X]}(j:u≠0)(g:IsCoprime u v)
 (du:325<u.natDegree)(db:b.natDegree<=325)(k:c.natDegree<=325)
 (d:VT a b c u v=0):a=0/\b=0/\c=0:=by
 unfold VT at d
 have f:u∣c:=(g.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination d⟩
 have h:c=0:=by
  by_contra l
  exact(not_le.mpr du) ((natDegree_le_of_dvd f l).trans k)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ j
  rw[h] at d
  linear_combination d
 obtain⟨aa,bb⟩:=we j g du db e
 exact⟨aa,bb,h⟩
lemma lrl[PerfectRing F 2](η:BF64 →+* F){S:Source F}{p A B C₀ D E G:F[X]}
 (f:Frame S 128 16384 (linear η Kl) (linear η Cz) p)
 (k:5568<=S.U.natDegree)(L:S.U.natDegree<=8384)
 (I:A.natDegree<=325)(n:B.natDegree<=325)(s:C₀.natDegree<=325)
 (x:D.natDegree<=325)(l:E.natDegree<=325)(o:G.natDegree<=325)
 (b:linear η Kl*VT A B C₀ S.U (S.e^S.ℓ)+VT D E G S.U (S.e^S.ℓ)=0)
 (d:p*C₀=S.e*G):
 A=0/\B=0/\C₀=0/\D=0/\E=0/\G=0:=by
 let h:=linear η Kl
 let u:=S.U
 let v:=S.e^S.ℓ
 have y:v≠0:=pow_ne_zero _ f.en
 have K:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have q:h.natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
 change h*VT A B C₀ u v+VT D E G u v=0 at b
 by_cases M:7488<=S.U.natDegree
 case neg=>
  have c:(VT D E G u v).natDegree<=16383:=by
   have N:u.natDegree<7488:=by unfold u;omega
   have O:v.natDegree<7488:=by omega
   unfold VT
   apply(natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have h:(E*u).natDegree<=E.natDegree+u.natDegree:=natDegree_mul_le
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain⟨ab,de⟩:=wp q c b
  obtain⟨aa,bb,cc⟩:=wj f.un f.redU oT n s ab
  obtain⟨dd,ee,gg⟩:=wj f.un f.redU oT l o de
  exact⟨aa,bb,cc,dd,ee,gg⟩
 by_cases z:C₀=0
 ·have C:G=0:=by rw[z,mul_zero] at d;exact(mul_eq_zero.mp d.symm).resolve_left f.en
  have g:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold VT at b
   rw[z,C] at b
   linear_combination b
  have c:(D*u+E*v).natDegree<=9000:=by
   apply(natDegree_add_le _ _).trans
   apply max_le<;>apply natDegree_mul_le.trans<;>unfold u at *<;>omega
  obtain⟨wa,wd⟩:=wh q c g
  obtain⟨za,zb⟩:=we f.un f.redU oT n wa
  obtain⟨zd,ze⟩:=we f.un f.redU oT l wd
  exact⟨za,zb,z,zd,ze,C⟩
 have m:A≠0\/B≠0\/(C₀≠0/\S.e.natDegree<=4):=by
  by_cases J:S.e.natDegree<=4
  ·exact .inr (.inr ⟨z,J⟩)
  suffices A≠0\/B≠0 from by tauto
  by_contra! m
  unfold VT at b
  rw[m.1,m.2] at b
  have g:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination b
  have j:325<v.natDegree:=by omega
  obtain⟨w,zd⟩:=we y f.redU.symm.pow_right j x
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact g)
  obtain⟨r,_⟩:=we y f.redU.symm j l w
  exact z (wh q (o.trans oQ) r).1
 exfalso
 have H:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1200<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply wq (u:=S.U) η f.en H top (by simpa only[f.len] using f.eu)
  I n s x l o m oT z _ d
 unfold v at b
 rwa[f.len] at b
end
end ProximityPrize.SubmissionBinaryLower.DE.J65
end UnitJConic65
section UnitTower67
section EarlierProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.R67
open Fq Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def co0:List BF64:=[iU 1303618024835544134,iU 5684479608514716914,iU 14794250692487772167,iU 3932708424563777137,iU 14419344604273111850,iU 17767548665829407787]
def co1:List BF64:=[iU 15280965353600664308,iU 16603442231987070788,iU 1915903065863907817,iU 12016253143573823205,iU 7214403359884645075]
def brc:List BF64:=[iU 14301461738089283277,iU 5492276394380966289,iU 13628259470826628925,iU 14971874567122902241]
private lemma wk:Fq.sq Cz=plus (plus co0 (Fq.scale (iU 7912219416426136313) Cz)) (Fq.shift 7 [iU 18433010755362860723]):=by decide+kernel
private lemma wl:Fq.sq co0=plus (plus co1 (Fq.scale (iU 1387671194695260064) Cz)) (Fq.scale (iU 13754472596262200021) co0):=by decide+kernel
private lemma wm:abh=plus (plus (plus (Fq.scale (iU 12569172795180910173) Cz) (Fq.scale (iU 11811154227172110532) co0)) (Fq.scale (iU 10876024392548676657) co1)) brc:=by decide+kernel
structure Basis (l y:F[X]) where
 u:F[X]
 v:F[X]
 z:F[X]
 q:F[X]
 a:F
 b:F
 c:F
 d:F
 e:F
 g:F
 dl:l.natDegree=64
 du:u.natDegree=32
 dv:v.natDegree=16
 dz:z.natDegree=8
 low:l^2=u+C a*l+q^128
 mid:u^2=v+C b*l+C c*u
 top:y=C d*l+C e*u+C g*v+z
def basis(η:BF64 →+* F):Basis (linear η Cz) (linear η abh) where
 u:=linear η co0
 v:=linear η co1
 z:=linear η brc
 q:=linear η [iU 18433010755362860723]
 a:=η (iU 7912219416426136313)
 b:=η (iU 1387671194695260064)
 c:=η (iU 13754472596262200021)
 d:=η (iU 12569172795180910173)
 e:=η (iU 11811154227172110532)
 g:=η (iU 10876024392548676657)
 dl:=Kt η Cz 6 unQ.1 unQ.2
 du:=Kt η co0 5 oQ (by decide+kernel)
 dv:=Kt η co1 4 oQ (by decide+kernel)
 dz:=Kt η brc 3 oQ (by decide+kernel)
 low:=by
  unfold linear
  rw[<-lsq,wk,afO,afO,amJ,avk]
  rfl
 mid:=by
  unfold linear
  rw[<-lsq,wl,afO,afO,amJ,amJ]
  rfl
 top:=by
  unfold linear
  conv=>lhs;rw[wm,afO,afO,afO,amJ,amJ,amJ]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.DE.R67
end EarlierProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def Flat(a:F[X]):Prop:=∃p:F[X],a=p^128
def aCQ(P:F[X]->Prop)(u b:F[X]):Prop:=∃p q:F[X],P p/\P q/\b=p+q*u
structure bP6 (P:F[X]->Prop):Prop where
 zero:P 0
 add:∀{a b},P a->P b->P (a+b)
 sc:∀{a b},P a->Flat b->P (a*b)
lemma ay9:bP6 (Flat (F:=F)):=by
 constructor
 ·exact⟨0,by simp⟩
 ·rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact⟨a+b,(add_pow_char_pow a b 2 7).symm⟩
 rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
 exact⟨a*b,(mul_pow _ _ _).symm⟩
namespace bP6
variable {P:F[X]->Prop}(h:bP6 P){x u:F[X]}
include h
lemma lift(a:P x)(u:F[X]):aCQ P u x:=⟨x,0,a,h.zero,by ring⟩
lemma times(a:P x)(u:F[X]):aCQ P u (x*u):=⟨0,x,h.zero,a,by ring⟩
lemma lU(u:F[X]):bP6 (aCQ P u):=by
 constructor
 ·exact h.lift h.zero u
 ·rintro _ _ ⟨a,b,e,f,rfl⟩ ⟨c,d,j,k,rfl⟩
  exact⟨a+c,b+d,h.add e j,h.add f k,by ring⟩
 rintro _ t ⟨a,b,e,f,rfl⟩ g
 exact⟨a*t,b*t,h.sc e g,h.sc f g,by ring⟩
lemma scale[PerfectRing F 2](d:P x)(a:F):P (C a*x):=by
 rw[mul_comm]
 apply h.sc d
 let b:=((frobeniusEquiv F 2).symm^[7]) a
 have c:b^128=a:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 a 7
 exact⟨C b,by rw[<-map_pow,c]⟩
end bP6
def bip(P:F[X]->Prop)(d:ℕ):Prop:=∀{p},P p->d∣p.natDegree
lemma cP6:bip (Flat (F:=F)) 128:=by
 rintro _ ⟨p,rfl⟩
 rw[natDegree_pow]
 exact dvd_mul_right _ _
lemma bip.down{P:F[X]->Prop}{d:ℕ}(m:0<d)
 (h:bip P (2*d))(u:F[X])(du:u.natDegree=d):bip (aCQ P u) d:=by
 rintro _ ⟨a,b,k,l,rfl⟩
 obtain⟨x,hx⟩:=h k
 obtain⟨y,hy⟩:=h l
 by_cases z:b=0
 ·rw[z,zero_mul,add_zero,hx]
  exact⟨2*x,by ring⟩
 have p:u≠0:=by intro g;rw[g,natDegree_zero] at du;omega
 have f:(b*u).natDegree=d*(2*y+1):=by rw[natDegree_mul z p,du,hy];ring
 have c:a.natDegree=d*(2*x):=by rw[hx];ring
 have o:a.natDegree≠(b*u).natDegree:=by
  rw[c,f]
  exact fun e=>by have:=Nat.eq_of_mul_eq_mul_left m e;omega
 rcases lt_or_gt_of_ne o with n|j
 ·rw[natDegree_add_eq_right_of_natDegree_lt n,f];exact dvd_mul_right _ _
 rw[natDegree_add_eq_left_of_natDegree_lt j,c];exact dvd_mul_right _ _
variable {l y:F[X]}(s:Basis l y)
abbrev L1(l:F[X]):F[X]->Prop:=aCQ Flat l
abbrev L2{l y:F[X]}(s:Basis l y):F[X]->Prop:=aCQ (L1 l) s.u
abbrev L3{l y:F[X]}(s:Basis l y):F[X]->Prop:=aCQ (L2 s) s.v
lemma bAD(l:F[X]):bP6 (L1 l):=ay9.lU l
lemma bnm:bP6 (L2 s):=(bAD l).lU s.u
lemma close3:bP6 (L3 s):=(bnm s).lU s.v
lemma fv2:bip (L2 s) 32:=
 bip.down (d:=32) oQ (bip.down (d:=64) oQ cP6 l s.dl) s.u s.du
lemma eh3:bip (L3 s) 16:=bip.down (d:=16) oQ (fv2 s) s.v s.dv
variable [PerfectRing F 2]
lemma eoo{a:F[X]}(f:L1 l a):L2 s (a*l^2):=by
 obtain⟨c,d,hc,hd,rfl⟩:=f
 have T:L1 l (c+d*l):=⟨_,_,hc,hd,rfl⟩
 have b:=bAD l
 have e:=bnm s
 have L:L2 s ((c+d*l)*l):=by
  have m:=b.add (ay9.times hc l)
    (b.add (b.scale (ay9.times hd l) s.a)
      (ay9.lift (ay9.sc hd (show Flat (s.q^128) from ⟨_,rfl⟩)) l))
  convert e.add (b.lift m s.u) (b.times (ay9.lift hd l) s.u) using 1
  linear_combination d*s.low
 rw[s.low,mul_add,mul_add,mul_left_comm (c+d*l) (C s.a)]
 exact e.add (e.add (b.times T s.u) (e.scale L s.a))
  (b.lift (b.sc T (show Flat (s.q^128) from ⟨_,rfl⟩)) s.u)
lemma dGU{a:F[X]}(b:L1 l a):L2 s (a*l):=by
 obtain⟨c,d,hc,hd,rfl⟩:=b
 rw[add_mul,mul_assoc,<-sq]
 exact(bnm s).add ((bAD l).lift (ay9.times hc l) s.u)
  (eoo s (ay9.lift hd l))
lemma cdR{a:F[X]}(h:L2 s a):L3 s (a*s.u):=by
 obtain⟨c,d,hc,hd,rfl⟩:=h
 have f:=bAD l
 have e:=bnm s
 have g:=close3 s
 rw[add_mul,mul_assoc,<-sq,s.mid,mul_add,mul_add,mul_left_comm d (C s.b),mul_left_comm d (C s.c)]
 exact g.add (e.lift (f.times hc s.u) s.v)
  (g.add (g.add (e.times (f.lift hd s.u) s.v)
   (e.lift (e.scale (dGU s hd) s.b) s.v))
    (e.lift (e.scale (f.times hd s.u) s.c) s.v))
lemma dDG{a:F[X]}(b:L2 s a):L3 s (a*l):=by
 obtain⟨c,d,hc,hd,rfl⟩:=b
 rw[add_mul,mul_right_comm d s.u l]
 exact(close3 s).add ((bnm s).lift (dGU s hc) s.v) (cdR s (dGU s hd))
def XL(a b c d x w:F[X]):F[X]:=a*x^3+b*x^2*w+c*x*w^2+d*w^3
lemma eqr{a b c d:F[X]}(e:Flat a)(f:Flat b)(g:Flat c)(h:Flat d):
 L2 s (XL a b c d l 1):=by
 have m:L1 l (b+a*l):=⟨_,_,f,e,rfl⟩
 have n:L1 l (d+c*l):=⟨_,_,h,g,rfl⟩
 convert (bnm s).add (eoo s m) ((bAD l).lift n s.u) using 1
 unfold XL
 ring
lemma iBt{n t:F[X]}(a:L2 s n)(c:L2 s t):
 ∃b:F[X],L3 s b/\y*n+t=s.z*n+b:=by
 have h:=close3 s
 refine⟨_,h.add (h.add (h.add (h.scale (dDG s a) s.d)
  (h.scale (cdR s a) s.e)) (h.scale ((bnm s).times a s.v) s.g))
  ((bnm s).lift c s.v),?_⟩
 linear_combination n*s.top
lemma bM0{n t p e:F[X]}(g:L2 s n)(l:L2 s t)
 (j:n≠0)(f:e≠0)(d:p*n=e*(y*n+t)):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i/\0 < i:=by
 obtain⟨b,hb,ee⟩:=iBt s g l
 have u:s.z≠0:=by intro q;have:=s.dz;rw[q,natDegree_zero] at this;omega
 have dz:(s.z*n).natDegree=8+n.natDegree:=by rw[natDegree_mul u j,s.dz]
 have w:32∣n.natDegree:=fv2 s g
 have v:16∣b.natDegree:=eh3 s hb
 have o:(s.z*n).natDegree≠b.natDegree:=by omega
 have c:8∣(s.z*n+b).natDegree/\8+n.natDegree<=(s.z*n+b).natDegree:=by
  rcases lt_or_gt_of_ne o with m|k
  ·rw[natDegree_add_eq_right_of_natDegree_lt m];omega
  rw[natDegree_add_eq_left_of_natDegree_lt k];omega
 have a:s.z*n+b≠0:=by intro q;rw[q,natDegree_zero] at c;omega
 rw[ee] at d
 have r:p≠0:=left_ne_zero_of_mul (d.symm ▸ mul_ne_zero f a)
 have h:=congrArg Polynomial.natDegree d
 rw[natDegree_mul r j,natDegree_mul f a] at h
 exact⟨(p.natDegree-e.natDegree)/8,by omega,by omega⟩
