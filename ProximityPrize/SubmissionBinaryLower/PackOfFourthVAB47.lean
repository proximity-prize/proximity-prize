import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
section UnitAbSpread60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
section
attribute [local irreducible] jF
namespace DF
variable {S:pX D}
lemma ei3 (f:DF S) (y:K):
  op (D.gj 2) f.κ (jF*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (ueL S)^4*f.E:=by
 obtain⟨Δ,hd⟩:=(uiP _).mp
  (show (delta S).derivative=0 from uif _)
 have a:Δ^2=delta S:=hd.symm
 rw[<-f.oe]
 unfold atw
 change _=op _ _ (jF*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show jF*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    jF*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*jF) by
      rw[add_pow_char _ _ 2,<-a]
      linear_combination jF*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   a6w _ _ _ f.mh,mul_zero,add_zero]
variable (f:DF S) {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
include f
omit f in
private lemma l9N {a n c e h j:ℤ}
  (b:0<=a) (k:0<=n) (l:n<=1) (d:0<=c) (f:0<=e)
  (m:2*a-2-3*n<=e) (g:a<=h+c)
  (o:a+e=2*h\/a+e=n+2*j\/2*h<=a+e):
  a<=(if 0<a then n else 0)+c+e:=by
 split<;>omega
private lemma moO (i:K →+* F) (x:F)
    (n:D.gj 2∣f.H*f.C0):
    v4 i x (D.gj 2)<=(if x∈uy2 i D then 1 else 0:ℤ) +
      v4 i x (loc (low D)) + v4 i x f.C0 + v4 i x f.E:=by
 have c:=f.Hn
 have o:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en
 have p:=ar3 i x
 have q:=FM i x (D.gj 2)
 have r:=FM i x (loc (low D))
 have b:=agM i x (mul_ne_zero c f.cn) n
 rw[Kh i x c f.cn] at b
 have k:v4 i x (D.gj 2)<=(if 0<v4 i x (D.gj 2) then v4 i x jF else 0)+v4 i x f.C0+v4 i x f.E:=by
  refine l9N (j:=v4 i x f.J) q (FM i x _) p (FM i x _) (FM i x _) ?_ b ?_
  ·have t:=f.bO7 i x
   have s:=FM i x (loc (off S))
   omega
  have a:v4 i x (C f.μ*D.gj 2*f.E)=v4 i x (D.gj 2)+v4 i x f.E:=by
   rw[Kh i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en,
       Kh i x (C_ne_zero.mpr f.mn) D.GV,aUp,zero_add]
  by_cases h:f.J=0
  ·have g:=f.Hsq
   rw[h,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at g
   rw[g,Qg i x c] at a
   left;norm_num at a;exact a.symm
  have l:=a1B i x o (pow_ne_zero 2 c) (mul_ne_zero aat (pow_ne_zero 2 h)) f.Hsq
  rw[a,Qg i x c,Kh i x aat (pow_ne_zero 2 h),Qg i x h] at l
  norm_num at l
  obtain⟨lo,g⟩:=l
  by_cases e:2*v4 i x f.H=v4 i x jF+2*v4 i x f.J
  ·omega
  specialize g e
  omega
 split
 ·split at k<;>omega
 ·rename_i d
  by_contra! m
  apply d
  exact u7m i x (by split at k<;>omega) (by split at k<;>omega)
    (by split at k<;>omega)
private lemma hWJ (i:K →+* F) (x:F)
 (d:0<v4 i x (loc (Frame.ueZ D))):
 2*v4 i x (D.gj 2)<=v4 i x f.E:=by
 obtain⟨vn,vt⟩:=Frame.ukH i x d
 have p:=f.co2 i x d
 have l:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero aat f.m0)
 obtain⟨j,hj,hx⟩:=ax7 i x d
 obtain⟨r,c,b,a⟩:=Frame.u5U (S:=S) i x l j hx (Finset.mem_filter.mp hj).2
 let J:=jF*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have g:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.ei3 (D.y j)
 have h:op (D.gj 2) f.κ J≠0:=by
  rw[g];exact mul_ne_zero (pow_ne_zero _ (Ox _)) f.en
 have o:J≠0:=by intro z;simp[z,op] at h
 have q:=FM i x (loc (low D))
 have s:=FM i x (loc (off S))
 have t:=FM i x (loc (ueL S))
 have w:=aCu i x S
 have u:4+2*v4 i x (loc (ueL S))<=v4 i x J:=by
  have k:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have m:=c.mul ((PY i x (delta S)).pow 2)
  have n:=((a4 i x jF).mul ((k.weaken (min_le_left _ _)).add (m.weaken (min_le_right _ _)))) o
  unfold J
  norm_num at n
  omega
 have v:=vop i x (D.gj 2) f.κ J h
 have e:=congrArg (v4 i x) g
 rw[Kh i x (pow_ne_zero _ (Ox _)) f.en,Qg i x (Ox _)] at e
 norm_num at e
 omega
private lemma moP (i:K →+* F) (x:F) (d:D.gj 2∣f.H*f.C0):
  v4 i x (D.gj 2)+3*v4 i x (loc (Frame.ueZ D))<=
   (if x∈uy2 i D then 1 else 0:ℤ)+v4 i x f.C0+v4 i x f.E:=by
 have e:=FM i x (D.gj 2)
 have g:=FM i x f.C0
 have m:=FM i x f.E
 have n:=FM i x (loc (low D))
 have r:=FM i x (loc (off S))
 have o:=ar3 i x
 have p:=f.bO7 i x
 by_cases a:0<v4 i x (loc (Frame.ueZ D))
 ·obtain⟨nt,tt⟩:=Frame.ukH i x a
  have l:=f.co2 i x a
  have b:=fxY i x a
  have c:v4 i x (loc (low D))=0:=by
   obtain⟨j,hj,hx⟩:=ax7 i x a
   by_contra q
   obtain⟨k,hk,xx⟩:=ax7 i x (A:=low D) (by omega)
   have h:k=j:=BinaryIRSProfile.domain.injective (i.injective (xx.symm.trans hx))
   subst k
   have:=(Finset.mem_filter.mp hj).2
   have:=(Finset.mem_filter.mp hk).2
   omega
  rw[if_pos (u7m i x nt c b)]
  have s:=f.hWJ i x a
  omega
 by_cases c:v4 i x (loc (low D))=0
 ·have:=f.moO i x d
  omega
 split<;>omega
omit f in
private lemma iCD {a d k l n c e h j:ℤ}
  (q:0<=a) (s:0<=d) (z:0<=k) (A:0<=l) (C:0<=n) (r:0<=c) (t:0<=e)
  (x:0<=h) (y:0<=j) (D:n<=1) (B:l<=n) (b:n=0\/l=1)
  (o:a=2*k+d) (G:d<=1) (v:a+l<=h+c)
  (E:2*a-2-3*n+4*l<=e)
  (w:0<h->1<h) (jj:0<j->1<j)
  (p:min (2*h) (n+2*j)<=a+e/\(2*h≠n+2*j->a+e=min (2*h) (n+2*j))):
  a+l<=c+e/\a+d+l<=2*c+e:=by
 by_cases m:3<=a
 ·omega
 by_cases g:2*h=n+2*j
 ·omega
 have u:=p.2 g
 omega
omit f in
private lemma cPH (i:K →+* F) (x:F) {p:K[X]} (b:p≠0) (c:p.derivative=0)
  (a:0<v4 i x p):1<v4 i x p:=by
 apply(bWW i x b).mpr
 exact⟨(aol i x b).mp a,by rw[c,Polynomial.map_zero,eval_zero]⟩
omit f in
private lemma itB (i:K →+* F) (x:F) (e:K[X]) (d:e≠0):
   v4 i x (denominator e)<=1:=by
 by_contra! h
 obtain⟨a,b⟩:=(bWW i x (uta e d).1).mp h
 obtain⟨u,v,c⟩:=ueT e d
 have t:=congrArg (fun p:K[X]=>(p.map i).eval x) c
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
  a,b,mul_zero,add_zero,eval_one] at t
 exact zero_ne_one t
private lemma fOX (i:K →+* F) (x:F)
    (o:D.gj 2*loc (low D)∣f.H*f.C0):
    v4 i x (D.gj 2)+v4 i x (loc (low D))+3*v4 i x (loc (Frame.ueZ D))<=
      (if x∈uy2 i D then 1 else 0:ℤ)+v4 i x f.C0+v4 i x f.E /\
    v4 i x (D.gj 2)+v4 i x (denominator (D.gj 2))+v4 i x (loc (low D))+3*v4 i x (loc (Frame.ueZ D))<=
      2*(if x∈uy2 i D then 1 else 0:ℤ)+2*v4 i x f.C0+v4 i x f.E:=by
 have r:=FM i x (D.gj 2)
 have t:=FM i x (denominator (D.gj 2))
 have cn:=FM i x f.C0
 have en:=FM i x f.E
 have y:=FM i x (loc (low D))
 have B:=FM i x jF
 have C:=ar3 i x
 have G:=itB i x _ D.GV
 obtain⟨g,gn,gf,ga⟩:=VE.u6m (D.gj 2) D.GV
 obtain⟨k,gk⟩:=(uiP g).mp gf
 have w:k≠0:=by intro e;rw[gk,e,zero_pow (by decide:(2:ℕ)≠0)] at gn;exact gn rfl
 have m:v4 i x (D.gj 2)=2*v4 i x k+v4 i x (denominator (D.gj 2)):=by
  have l:=congrArg (v4 i x) ga
  rw[Kh i x gn (uta _ D.GV).1,gk,Qg i x w] at l
  norm_num at l
  exact l.symm
 have Q:=FM i x (loc (Frame.ueZ D))
 by_cases a:v4 i x jF=1/\v4 i x (loc (low D))=0
 ·have d:=f.moP i x ((dvd_mul_right _ _).trans o)
  have M:=FM i x k
  by_cases q:1<=v4 i x (D.gj 2)
  ·have b:=u7m i x a.1 a.2 q
   rw[if_pos b] at d ⊢
   omega
  by_cases b:x∈uy2 i D<;>simp only[b,if_false,if_true] at d ⊢<;>omega
 have h:v4 i x (loc (Frame.ueZ D))=0:=by
  by_contra s
  have b:0<v4 i x (loc (Frame.ueZ D)):=by omega
  apply a
  refine⟨(Frame.ukH i x b).1,?_⟩
  obtain⟨u,hu,hx⟩:=ax7 i x b
  by_contra z
  obtain⟨v,hv,xx⟩:=ax7 i x (A:=low D) (by omega)
  have p:v=u:=BinaryIRSProfile.domain.injective (i.injective (xx.symm.trans hx))
  subst v
  have:=(Finset.mem_filter.mp hu).2
  have:=(Finset.mem_filter.mp hv).2
  omega
 have j:=a1B i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en)
   (pow_ne_zero 2 f.Hn) (mul_ne_zero aat (pow_ne_zero 2 f.Jn)) f.Hsq
 rw[Kh i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en,
    Kh i x (C_ne_zero.mpr f.mn) D.GV,aUp,zero_add,Qg i x f.Hn,
    Kh i x aat (pow_ne_zero 2 f.Jn),Qg i x f.Jn] at j
 norm_num at j
 have c:=agM i x (mul_ne_zero f.Hn f.cn) o
 rw[Kh i x D.GV (Ox _),Kh i x f.Hn f.cn] at c
 have L:=aCu i x S
 have O:=FM i x (loc (off S))
 have N:=FM i x (loc (ueL S))
 have P:=f.bO7 i x
 have n:=iCD r t (FM i x k) y B cn en (FM i x f.H) (FM i x f.J)
    C (by omega) (by omega) m G c (by omega)
    (cPH i x f.Hn f.ekc) (cPH i x f.Jn f.jd) ⟨min_le_iff.mpr j.1,j.2⟩
 split<;>omega
lemma hXX (i:K →+* F) (a:D.gj 2*loc (low D)∣f.H*f.C0):
   (D.gj 2).natDegree+(loc (low D)).natDegree+3*D.n3<=
    (ac7 D).card+f.C0.natDegree+f.E.natDegree /\
   (D.gj 2).natDegree+(denominator (D.gj 2)).natDegree+(loc (low D)).natDegree+3*D.n3<=
    2*(ac7 D).card+2*f.C0.natDegree+f.E.natDegree:=by
 let roots (p:K[X]):Finset F:=(p.map i).roots.toFinset
 let s:=roots (D.gj 2)∪roots (denominator (D.gj 2))∪roots (loc (low D))∪roots (loc (Frame.ueZ D))
 have b:roots (D.gj 2)⊆s:=fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
 have d:roots (denominator (D.gj 2))⊆s:=fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
 have g:roots (loc (low D))⊆s:=fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h)
 have j:roots (loc (Frame.ueZ D))⊆s:=Finset.subset_union_right
 have q:(∑ x∈s,(if x∈uy2 i D then 1 else 0:ℤ))<=(ac7 D).card:=by
  rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have n:(s.filter fun x=>x∈uy2 i D)⊆uy2 i D:=fun _ m=>(Finset.mem_filter.mp m).2
  have r:=Finset.card_le_card n
  have o:(uy2 i D).card<=(ac7 D).card:=Finset.card_image_le
  omega
 have k:=Finset.sum_le_sum (s:=s) (fun x _=>(f.fOX i x a).1)
 have l:=Finset.sum_le_sum (s:=s) (fun x _=>(f.fOX i x a).2)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,am7 i (D.gj 2) s b,am7 i (denominator (D.gj 2)) s d,
  am7 i (loc (low D)) s g,am7 i (loc (Frame.ueZ D)) s j,Frame.urk] at k l
 have c:=ajY i f.C0 s
 have e:=ajY i f.E s
 omega
lemma iAH (i:K →+* F) (b:f.C0.derivative≠0):
  2097166+11*D.n3<=7*cost D+8*(D.n0+D.n1) /\
  2097166+7*D.n3<=6*cost D+7*(D.n0+D.n1)+(ac7 D).card /\
  2097166+3*D.n3+(denominator (D.gj 2)).natDegree<=
   6*cost D+7*(D.n0+D.n1)+2*(ac7 D).card:=by
 have c:D.gj 2*loc (low D)∣f.H*f.C0:=by
  refine⟨loc (off S)^2*f.Δ*f.B*f.C0.derivative,?_⟩
  apply mul_left_cancel₀ f.γn
  rw[<-mul_assoc (C f.γ) f.H,f.HK b,<-f.dd]
  linear_combination (loc (off S))^2*f.Δ*(f.KC b)
 have a:=f.hXX i c
 have cd:=f.cd
 have l:(loc (low D)).natDegree=D.n0+D.n1:=by rw[ada,awS]
 have e:=f.cap.high
 have syz:=f.cap.syz
 have raw:=f.cap.raw
 have slack:=f.slack
 have d:=(afM D).1
 exact⟨by omega,by omega,by omega⟩
set_option maxHeartbeats 8000000
private lemma en6 (i:K →+* F) (x:F) (a:0<v4 i x (loc (Frame.ueZ D))):
  4<=v4 i x f.C0:=by
 obtain⟨j,hj,hx⟩:=ax7 i x a
 have z:3<=D.k j:=(Finset.mem_filter.mp hj).2
 have v:S.Q2.comp (X^2)≠0:=mt (uhb _).mp S.ut9
 let l:=X-C (BinaryIRSProfile.domain j)
 have d:l≠0:=X_sub_C_ne_zero _
 have o:0<v4 i x l:=by
  apply(aol i x d).mpr
  rw[hx,aDC];simp[l]
 have b (n:ℕ) (u:l^n∣S.Q2.comp (X^2)):(n:ℤ)<=v4 i x (S.Q2.comp (X^2)):=by
  have h:=agM i x v u
  rw[Qg i x d] at h
  exact(le_mul_of_one_le_right (Int.natCast_nonneg n) o).trans h
 have w:12+4*v4 i x (loc (off S))<=v4 i x (S.Q2.comp (X^2)):=by
  by_cases c:S.arQ j
  ·have A:¬0<v4 i x (loc (off S)):=by
    intro g
    obtain⟨k,hk,hy⟩:=ax7 i x g
    have y:j=k:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans hy))
    subst k
    exact(Finset.mem_filter.mp hk).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c⟩)
   have s:=b 12 ((pow_dvd_pow _ (show 12<=2*(if D.k j<=1 then 0 else 4*D.k j-6) by
     split<;>omega)).trans ((u03 _ _ _).mpr (S.dsD j)))
   omega
  ·have t:=b 16 ((pow_dvd_pow _ (show 16<=2*(if D.k j=0 then 0 else if D.k j=1 then 1 else 4*D.k j-4) by
     split_ifs<;>omega)).trans ((u03 _ _ _).mpr (S.cNa j c)))
   have:=aCu i x S
   have:=FM i x (loc (low D))
   have:=FM i x (loc (ueL S))
   have:=ar3 i x
   omega
 obtain⟨ab,ac,bc⟩:=uuj S
 have m:(f.p^2+f.q*f.r)^2=(delta S)^2*S.Q2.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2,ab,ac,bc]
  unfold delta pX.Q2
  rw[add_comp,mul_comp,pow_comp]
  ring
 have e:S.Q2.comp (X^2)=loc (ueL S)^4*loc (off S)^8*f.C0^2:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH S))
  rw[<-m,f.ck]
  ring
 rw[e,Kh i x (mul_ne_zero (pow_ne_zero _ (Ox _)) (pow_ne_zero _ (Ox _))) (pow_ne_zero _ f.cn),
  Kh i x (pow_ne_zero _ (Ox _)) (pow_ne_zero _ (Ox _)),Qg i x (Ox _),
  Qg i x (Ox _),Qg i x f.cn] at w
 have:=aCu i x S
 have:=ar3 i x
 have:=FM i x (loc (low D))
 omega
lemma hXQ (i:K →+* F) (x:F)
    (C:f.C0.derivative≠0)
    (nn:v4 i x jF=0) (a:v4 i x (D.gj 2)=2)
    (e:v4 i x f.E=2) (c:v4 i x f.C0=0) (T:v4 i x f.C0.derivative=0):False:=by
 have sp:=aCu i x S
 have on:=FM i x (loc (off S))
 have W:=FM i x (loc (ueL S))
 have ln:=FM i x (loc (low D))
 have dn:=FM i x f.Δ
 have dd:=f.vΔ i x
 have qn:=FM i x f.q1
 have ck:=f.ck
 have A:=mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH S) (pow_ne_zero 2 (Ox (ueL S))))
    (pow_ne_zero 4 (Ox (off S)))) f.cn
 have b: ¬(GF i x f.p (v4 i x f.Δ+1)/\GF i x f.q (v4 i x f.Δ+1)):=by
  rintro⟨hp,hq⟩
  have G:f.Δ∣f.r:=by
   apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
   rw[f.dd,f.r2,(uuj S).2.2]
   exact dvd_mul_right _ _
  have u:GF i x f.r (v4 i x f.Δ):=fun rn=>agM i x rn G
  have h:=((hp.pow 2).weaken (by omega:2*v4 i x f.Δ+1<=(2:ℕ)*(v4 i x f.Δ+1))).add
    ((hq.mul u).weaken (by omega))
  rw[ck] at h
  have z:=h A
  rw[Kh i x (mul_ne_zero (mul_ne_zero (uiH _) (pow_ne_zero 2 (Ox _)))
    (pow_ne_zero 4 (Ox _))) f.cn,Kh i x (mul_ne_zero (uiH _) (pow_ne_zero 2 (Ox _))) (pow_ne_zero 4 (Ox _)),
    Kh i x (uiH _) (pow_ne_zero 2 (Ox _)),Qg i x (Ox _),Qg i x (Ox _)] at z
  omega
 have d:0<v4 i x f.Δ:=by
  by_contra! d
  apply b
  constructor
  ·intro k
   have v:=((a4 i x (D.gj 2)).mul (PY i x (D.gj 0))).deriv
   rw[<-f.p2] at v
   have h:=v (pow_ne_zero 2 k)
   rw[Qg i x k] at h
   omega
  ·intro J
   have v:=((a4 i x (D.gj 2)).mul (PY i x (D.gj 1))).deriv
   rw[<-f.q2] at v
   have h:=v (pow_ne_zero 2 J)
   rw[Qg i x J] at h
   omega
 have g: ¬GF i x (D.gj 1*S.R^2) 1:=by
  intro h
  have r:=((PY i x (D.gj 0)).mul ((a4 i x (delta S)).pow 2)).weaken (by omega:(1:ℤ)<=0+(2:ℕ)*v4 i x (delta S))
  have j:=(PY i x jF).mul (h.add r)
  let m:=jF*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)
  have o:op (D.gj 2) f.κ m=loc (ueL S)^4*f.E:=f.oe
  have s:op (D.gj 2) f.κ m≠0:=by rw[o];exact mul_ne_zero (pow_ne_zero 4 (Ox _)) f.en
  have P:m≠0:=by intro z;simp[z,op] at s
  have N:=j P
  have low:=vop i x (D.gj 2) f.κ m s
  rw[o,Kh i x (pow_ne_zero 4 (Ox _)) f.en,Qg i x (Ox _)] at low
  unfold m at low
  omega
 have H:D.gj 1≠0:=by intro z;apply g;simp[GF,z]
 have rn:S.R≠0:=by intro z;apply g;simp[GF,z]
 have U:v4 i x (D.gj 1)=0/\v4 i x S.R=0:=by
  have lo:=FM i x (D.gj 1)
  have yr:=FM i x S.R
  by_contra n
  apply g
  exact((a4 i x (D.gj 1)).mul ((a4 i x S.R).pow 2)).weaken (by omega)
 have qx:v4 i x f.q=v4 i x f.Δ+v4 i x f.q1:=by rw[f.qd,Kh i x f.dn f.q1n]
 have qz:v4 i x f.q1=0:=by
  by_contra n
  have hq:GF i x f.q (v4 i x f.Δ+1):=fun _=>by omega
  apply b
  refine⟨?_,hq⟩
  have G:f.Δ∣f.r:=by
   apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
   rw[f.dd,f.r2,(uuj S).2.2]
   exact dvd_mul_right _ _
  have u:GF i x f.r (v4 i x f.Δ):=fun M=>agM i x M G
  have h:D.gj 2*f.r^2+D.gj 0*f.q^2=D.gj 1*f.p^2:=by
   rw[f.p2,f.q2,f.r2,derivative_mul,derivative_mul,derivative_mul]
   linear_combination (D.gj 2*D.gj 0*(D.gj 1).derivative)*CharTwo.two_eq_zero (R:=K[X])
  have v:=(((a4 i x (D.gj 2)).mul (u.pow 2)).weaken
    (by omega:2*v4 i x f.Δ+2<=v4 i x (D.gj 2)+(2:ℕ)*v4 i x f.Δ)).add
    (((PY i x (D.gj 0)).mul (hq.pow 2)).weaken (by omega))
  rw[h] at v
  intro k
  have l:=v (mul_ne_zero H (pow_ne_zero 2 k))
  rw[Kh i x H (pow_ne_zero 2 k),Qg i x k] at l
  omega
 have vz:v4 i x f.B=0:=by
  have O:f.q*S.R=f.Δ*loc (ueL S)*loc (off S)*f.B+f.p*delta S:=by
   rw[<-f.by0,add_comm (f.p*delta S),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have Q:=FM i x f.B
  by_contra n
  have r:=((((a4 i x f.Δ).mul (PY i x (loc (ueL S)))).mul (PY i x (loc (off S)))).mul
    (a4 i x f.B)).weaken (by omega:v4 i x f.Δ+1<=v4 i x f.Δ+0+0+v4 i x f.B)
  have t:=(r.add (((PY i x f.p).mul (a4 i x (delta S))).weaken (by omega)))
  rw[<-O] at t
  have L:=t (mul_ne_zero f.qn rn)
  rw[Kh i x f.qn rn] at L
  omega
 have y:=f.Kn C
 have kd:=f.vk i x y
 have w:=congrArg (v4 i x) (f.KC C)
 rw[Kh i x (mul_ne_zero f.dn f.cn) y,Kh i x f.dn f.cn,
  Kh i x (mul_ne_zero (mul_ne_zero (mul_ne_zero f.γn D.GV) (Ox _)) f.Bn) C,
  Kh i x (mul_ne_zero (mul_ne_zero f.γn D.GV) (Ox _)) f.Bn,
  Kh i x (mul_ne_zero f.γn D.GV) (Ox _),Kh i x f.γn D.GV,aUp] at w
 have V:=cPH i x y (show f.K0.derivative=0 from ukK _)
 omega
lemma gzj (i:K →+* F) (x:F):
    2*v4 i x (D.gj 2)-2<=v4 i x f.E:=by
 by_cases l:0<v4 i x (loc (ueL S))
 case neg=>
  have h:=f.bO7 i x
  have:=aCu i x S
  have:=FM i x jF
  omega
 obtain⟨j,hj,hx⟩:=ax7 i x l
 have B:2<=D.k j:=(Finset.mem_filter.mp hj).2
 let ℓ:=X-C (BinaryIRSProfile.domain j)
 have p:ℓ≠0:=X_sub_C_ne_zero _
 have t:0<v4 i x ℓ:=by
  apply(aol i x p).mpr
  rw[hx,aDC];simp[ℓ]
 have b (n:ℕ) (g:K[X]) (d:ℓ^n∣g):GF i x g (n:ℤ):=by
  intro q
  have:=agM i x q d
  rw[Qg i x p] at this
  exact(le_mul_of_one_le_right (Int.natCast_nonneg n) t).trans this
 have v:GF i x (S.R+delta S*C (D.y j)) 1:=by
  intro u
  have c:=uvu S (Finset.mem_filter.mp hj).1
  have h:0<v4 i x (S.R+delta S*C (D.y j)):=by
   apply(aol i x u).mpr
   rw[hx,aDC,eval_add,eval_mul,eval_C,c]
   simp[delta,CharTwo.add_self_eq_zero]
  omega
 have e:=b 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-3)).trans (ujA.ul2 (D:=D) j))
 have w:=b 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-1)).trans (blJ D j))
 let a:=jF*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have m:op (D.gj 2) f.κ a=loc (ueL S)^4*f.E:=f.ei3 (D.y j)
 have o:op (D.gj 2) f.κ a≠0:=by rw[m];exact mul_ne_zero (pow_ne_zero _ (Ox _)) f.en
 have r:a≠0:=by intro z;simp[z,op] at o
 have L:=aCu i x S
 have J:=ar3 i x
 have G:=FM i x (loc (low D))
 have H:=FM i x (loc (off S))
 have s:GF i x a (v4 i x jF+3):=(a4 i x jF).mul
   (((e.mul (v.pow 2)).weaken (by omega)).add ((w.mul (PY i x _)).weaken (by omega)))
 have c:=s r
 have A:=vop i x (D.gj 2) f.κ a o
 rw[m,Kh i x (pow_ne_zero 4 (Ox _)) f.en,Qg i x (Ox _)] at A
 omega
omit f in
private lemma iUO {a c e h j k n l:ℤ}
 (v:0<=a) (w:0<=c) (y:0<=e) (x:0<=k) (z:0<=h) (A:0<=j)
 (o:n=0\/(l=1/\n=1)) (B:0<=l)
 (C:2*a-2+n<=e) (cap:a+l<=h+c)
 (h0:h%2=0) (jj:0<j->1<j) (s:0<k->1<k)
 (p:n=0->a=2->e=2->c=0->k=0->False)
 (u:min (2*h) (n+2*j)<=a+e/\(2*h≠n+2*j->a+e=min (2*h) (n+2*j))):
 3*a<=2*e+3*c+k:=by
 by_cases q:4<=a
 ·omega
 by_cases f:a=2
 ·by_contra! r
  exact p (by omega) f (by omega) (by omega) (by omega)
 have b:a=0\/a=1\/a=2\/a=3:=by omega
 have d:h=0\/h=2\/4<=h:=by omega
 by_cases t:2*h=n+2*j
 ·rcases b with g|g|g|g<;>rcases d with m|m|m<;>omega
 have:=u.2 t
 rcases b with g|g|g|g<;>rcases d with m|m|m<;>omega
private lemma jbN (i:K →+* F) (x:F) (o:f.C0.derivative≠0)
    (u:D.gj 2*loc (low D)∣f.H*f.C0):
    3*v4 i x (D.gj 2)+16*v4 i x (loc (Frame.ueZ D))<=
      3*(if x∈uy2 i D then 1 else 0:ℤ)+3*v4 i x f.C0+2*v4 i x f.E+v4 i x f.C0.derivative:=by
 have cn:=FM i x f.C0
 have en:=FM i x f.E
 have s:=FM i x (D.gj 2)
 have t:=FM i x f.C0.derivative
 have v:=FM i x (loc (low D))
 have N:=FM i x jF
 have P:=ar3 i x
 by_cases a:0<v4 i x (loc (Frame.ueZ D))
 ·have w:=f.en6 i x a
  have C:=f.hWJ i x a
  have p:=fxY i x a
  obtain⟨nt,tt⟩:=Frame.ukH i x a
  have y:v4 i x (loc (low D))=0:=by
   obtain⟨j,hj,hx⟩:=ax7 i x a
   by_contra q
   obtain⟨k,hk,xx⟩:=ax7 i x (A:=low D) (by omega)
   have L:k=j:=BinaryIRSProfile.domain.injective (i.injective (xx.symm.trans hx))
   subst k
   have:=(Finset.mem_filter.mp hj).2
   have:=(Finset.mem_filter.mp hk).2
   omega
  rw[if_pos (u7m i x nt y p)]
  omega
 by_cases d:v4 i x jF=1/\v4 i x (loc (low D))=0
 ·have h:=f.gzj i x
  by_cases g:1<=v4 i x (D.gj 2)
  ·rw[if_pos (u7m i x d.1 d.2 g)]
   omega
  split<;>omega
 have e:=a1B i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en)
   (pow_ne_zero 2 f.Hn) (mul_ne_zero aat (pow_ne_zero 2 f.Jn)) f.Hsq
 rw[Kh i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en,
    Kh i x (C_ne_zero.mpr f.mn) D.GV,aUp,zero_add,Qg i x f.Hn,
    Kh i x aat (pow_ne_zero 2 f.Jn),Qg i x f.Jn] at e
 norm_num at e
 have b:=agM i x (mul_ne_zero f.Hn f.cn) u
 rw[Kh i x D.GV (Ox _),Kh i x f.Hn f.cn] at b
 have G:=aCu i x S
 have O:=FM i x (loc (off S))
 have M:=FM i x (loc (ueL S))
 have Q:=f.bO7 i x
 have c:v4 i x f.H%2=0:=by
  obtain⟨r,h⟩:=(uiP _).mp f.ekc
  have B:r≠0:=by intro z;have m:=f.Hn;rw[h,z,zero_pow (by decide:(2:ℕ)≠0)] at m;exact m rfl
  rw[h,Qg i x B]
  omega
 have l:=iUO s cn en t (FM i x f.H) (FM i x f.J) (n:=v4 i x jF)
   (by omega) v (by omega) b c (cPH i x f.Jn f.jd)
   (cPH i x o (ukK _)) (f.hXQ i x o) ⟨min_le_iff.mpr e.1,e.2⟩
 split<;>omega
private lemma jUU (i:K →+* F) (l:f.C0.derivative≠0) (j:D.gj 2*loc (low D)∣f.H*f.C0):
   3*(D.gj 2).natDegree+16*D.n3<=
    3*(ac7 D).card+4*f.C0.natDegree+2*f.E.natDegree:=by
 let roots (p:K[X]):Finset F:=(p.map i).roots.toFinset
 let s:=roots (D.gj 2)∪roots (denominator (D.gj 2))∪roots (loc (low D))∪roots (loc (Frame.ueZ D))
 have a:roots (D.gj 2)⊆s:=fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
 have n:roots (denominator (D.gj 2))⊆s:=fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
 have o:roots (loc (low D))⊆s:=fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h)
 have b:roots (loc (Frame.ueZ D))⊆s:=Finset.subset_union_right
 have t:(∑ x∈s,(if x∈uy2 i D then 1 else 0:ℤ))<=(ac7 D).card:=by
  rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have m:(s.filter fun x=>x∈uy2 i D)⊆uy2 i D:=fun _ k=>(Finset.mem_filter.mp k).2
  have u:=Finset.card_le_card m
  have r:(uy2 i D).card<=(ac7 D).card:=Finset.card_image_le
  omega
 have g:=Finset.sum_le_sum (s:=s) (fun x _=>f.jbN i x l j)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,am7 i (D.gj 2) s a,
  am7 i (loc (Frame.ueZ D)) s b,Frame.urk] at g
 have c:=ajY i f.C0 s
 have e:=ajY i f.E s
 have d:=ajY i f.C0.derivative s
 have q:=Polynomial.natDegree_derivative_le f.C0
 omega
lemma iAI (i:K →+* F) (a:f.C0.derivative≠0):
  2*2097166+16*D.n3<=11*cost D+16*(D.n0+D.n1)+3*(ac7 D).card:=by
 have c:D.gj 2*loc (low D)∣f.H*f.C0:=by
  refine⟨loc (off S)^2*f.Δ*f.B*f.C0.derivative,?_⟩
  apply mul_left_cancel₀ f.γn
  rw[<-mul_assoc (C f.γ) f.H,f.HK a,<-f.dd]
  linear_combination (loc (off S))^2*f.Δ*(f.KC a)
 have b:=f.jUU i a c
 have cd:=f.cd
 have l:(loc (low D)).natDegree=D.n0+D.n1:=by rw[ada,awS]
 have e:=f.cap.high
 have syz:=f.cap.syz
 have raw:=f.cap.raw
 have slack:=f.slack
 have d:=(afM D).1
 omega
end DF
end
section
open ucb
lemma iB9 {a b:I->K} {q:ℕ} {f:ucZ.Model a b q}
  {z:K} {P:K[X]} {Az:Finset I} (d:Hz f z P Az)
  (cap: ∀ i,d.D.k i<=3) (charge:uc1.charge f<299640):
  (ac7 d.D).card<=299639:=by
 have c:ac7 d.D⊆uc1.exceptions f∪uc1.forced f:=by
  intro i e
  obtain⟨hb,ha⟩:=(Finset.mem_filter.mp e).2
  have g:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact(d.slopeFibre i).mp ((co8 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 have:=(Finset.card_le_card c).trans (Finset.card_union_le _ _)
 unfold uc1.charge at charge
 omega
lemma l29 (D:kA) (κ:K[X]) (b:D.gj 1=0)
  (sh:cost D+2*(D.n0+D.n1)<537681)
  (m:hasseDeriv 2 jF=κ*jF.derivative) (l:κ.natDegree<=0):
  op (D.gj 2) κ (jF*D.gj 0)=0:=by
 by_contra j
 let T:=ugY D
 have g (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^4 ∣
   op (D.gj 2) κ (jF*D.gj 0):=by
  have d:2<=D.k i:=(Finset.mem_filter.mp hi).2
  have h:=u42 (D.gj 2) (D.gj 1) (D.gj 0) 1 (C (D.y i)) jF κ m
   (by simp) (BinaryIRSProfile.domain i) (D.y i) (ujw i) (by simp)
   (by simp[b]) ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (blJ D i))
  simpa [b] using h
 have f:=utE T BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective _ j (fun _=>4) g
 simp only[Finset.sum_const,smul_eq_mul,T,uk0] at f
 have n:=ccd (D.gj 2) κ (jF*D.gj 0) (cost D) (2097152+(D.gj 0).natDegree)
  (afM D).1 l (by exact natDegree_mul_le.trans (by rw[UZ]))
 have c:=(afM D).2.2
 have a:=D.asJ
 have e:=D.hBF
 norm_num[wY,N] at c a e
 unfold cost at *
 norm_num[wY] at *
 omega
lemma hAM (S:pX D) (κ:K[X]) (a:D.gj 1=0)
  (sh:cost D+2*(D.n0+D.n1)<537681)
  (c:hasseDeriv 2 jF=κ*jF.derivative) (b:κ.natDegree<=0):
  atw S κ=0:=by
 unfold atw
 rw[a,zero_mul,zero_add,<-mul_assoc,mul_comm (jF*D.gj 0),
  ukk _ _ _ _ (RA _) (by rw[ulk,uif];simp),
  l29 D κ a sh c b,mul_zero]
lemma l7M (e:upf D) (S:pX D) (p0:S.P0=0) (κ:K[X])
  (sh:1000*cost D+1278*(D.n0+D.n1)<=319555000+1210*D.n3)
  (j:1000*cost D+1266*(D.n0+D.n1)<=319953000+1186*D.n3)
  (c:1000*cost D+1275*(D.n0+D.n1)<=319678000+1200*D.n3)
  (b:cost D+2*(D.n0+D.n1)<537681) (g:2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1)->((ac7 D).card+2*D.n3<=299639/\962698*cost D+1283490*(D.n0+D.n1)+135650*(ac7 D).card<=332517884818+1010960*D.n3 /\
    932403*cost D+1200595*(D.n0+D.n1)+47809*(ac7 D).card<=301932633084+1104227*D.n3 /\
    945591*cost D+1241726*(D.n0+D.n1)+71386*(ac7 D).card<=310848071840+1098115*D.n3 /\
    945881*cost D+1244463*(D.n0+D.n1)+71490*(ac7 D).card+23969*(aUY D).card<=310955352844+1125444*D.n3))
  (l:hasseDeriv 2 jF=κ*jF.derivative) (k:κ.natDegree<=0):
  atw S κ=0:=by
 by_cases d:D.gj 1=0
 ·exact hAM S κ d b l k
 obtain⟨p,q,r,qn,p2,q2,r2⟩:=cLN d b
 by_contra h
 obtain⟨f⟩:=lRk S p q r κ p0 p2 q2 r2 sh j l k h
 have m:f.q≠0:=by
  intro z
  apply djc d b
  rw[<-f.q2,z,zero_pow (by decide)]
 obtain⟨a⟩:=f.l9H e d m
 apply a.iXj (algebraMap K (AlgebraicClosure K)) (by rw[ada,awS];exact_mod_cast c)
 apply g
 have n:=f.cap.syz
 have high:=f.cap.high
 have raw:=f.cap.raw
 rw[ada,awS] at n raw
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
open ucb
open ucg (count)
attribute [local irreducible] jF
section
lemma i8t (D:kA) (c:upf D)
  (sh:1000*cost D+1278*(D.n0+D.n1)<=319555000+1210*D.n3)
  (k:1000*cost D+1266*(D.n0+D.n1)<=319953000+1186*D.n3)
  (a:1000*cost D+1275*(D.n0+D.n1)<=319678000+1200*D.n3)
  (b:cost D+2*(D.n0+D.n1)<537681) (l:2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1)->((ac7 D).card+2*D.n3<=299639/\962698*cost D+1283490*(D.n0+D.n1)+135650*(ac7 D).card<=332517884818+1010960*D.n3 /\
    932403*cost D+1200595*(D.n0+D.n1)+47809*(ac7 D).card<=301932633084+1104227*D.n3 /\
    945591*cost D+1241726*(D.n0+D.n1)+71386*(ac7 D).card<=310848071840+1098115*D.n3 /\
    945881*cost D+1244463*(D.n0+D.n1)+71490*(ac7 D).card+23969*(aUY D).card<=310955352844+1125444*D.n3)):
  utS D:=by
 intro S
 by_cases j:u1W S
 ·exact Or.inl j
 obtain⟨κ,kd,mh⟩:=u7l
 have d:atw S κ=0->u1W S:=fun h=>⟨κ,kd,mh,h⟩
 by_cases o:S.P0=0
 ·exact Or.inl (d (l7M c S o κ sh k a b l mh kd))
 by_cases e:D.gj 1=0
 ·exact Or.inl (d (hAM S κ e b mh kd))
 obtain⟨p,q,r,qn,p2,q2,r2⟩:=cLN e b
 by_cases t:atw S κ=0
 ·exact Or.inl (d t)
 obtain⟨f⟩:=gb0 c S p q r κ o p2 q2 r2 e qn sh a k mh kd t
 refine Or.inr ⟨o,?_,e,j⟩
 intro s
 unfold u9a at s
 have coeff:C (jF.coeff 1)=C f.μ:=ue4.1.symm.trans f.md
 rw[coeff,<-f.q2] at s
 have u:(f.q*loc (low D))^2=C f.μ*D.gj 2*f.m:=by
  apply mul_left_cancel₀ aat
  linear_combination -(loc (low D))^2*s+C f.μ*D.gj 2*f.mm
 have n:jF*f.g^2=0:=by linear_combination u-f.qq
 exact mul_ne_zero aat (pow_ne_zero _ f.gn) n
open Ef (tM)
open udj (regular)
lemma mKZ {a b:I->K} {q:ℕ} {f:ucZ.Model a b q}
  {z:K} {P:K[X]} {Az:Finset I} (d:Hz f z P Az)
  (cap: ∀ i,d.D.k i<=3):
  (ac7 d.D).card<=tM f+count f.k 3:=by
 have c:ac7 d.D⊆uc1.exceptions f∪uc1.forced f:=by
  intro i j
  obtain⟨hb,ha⟩:=(Finset.mem_filter.mp j).2
  have l:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact(d.slopeFibre i).mp ((co8 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 have:=(Finset.card_le_card c).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have g:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at g
 have m:tM f=B.card-(regular f).card:=rfl
 change (ac7 d.D).card<=(uc1.exceptions f).card+count f.k 3 at this
 omega
open Fa in
noncomputable def a9u {a b:I->K} {q:ℕ} (f:ucZ.Model a b q):Finset I:=
 (uc1.exceptions f).filter fun i =>
  (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 \/
  (taylor (ubx.linePow a b q i) (GU (f.F.coeff 0) (BinaryIRSProfile.domain i))).coeff 4=0
lemma hXO {a b:I->K} {q:ℕ} {f:ucZ.Model a b q}
  {z:K} {P:K[X]} {Az:Finset I} (d:Hz f z P Az)
  (cap: ∀ i,d.D.k i<=3):
  (aUY d.D).card<=(a9u f).card+count f.k 3:=by
 have c:aUY d.D⊆a9u f∪uc1.forced f:=by
  intro i e
  obtain⟨tag,kO⟩:=Finset.mem_filter.mp e
  obtain⟨hb,ha⟩:=(Finset.mem_filter.mp tag).2
  have g:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩,?_⟩)
   ·exact(d.slopeFibre i).mp ((co8 (D:=d.D) i (by omega)
     (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
   ·exact kO.imp (d.oddStable i 3 (.inl rfl)).mp (d.shift4Stable72 i).mp
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 exact(Finset.card_le_card c).trans (Finset.card_union_le _ _)
lemma l4X {h l:I->K} {q:ℕ} {f:ucZ.Model h l q}
  (charge:uc1.charge f<299640)
  (m:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (g:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=319953000+1186*count f.k 3)
  (o:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=319678000+1200*count f.k 3)
  (v:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (c:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) ->
   (962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(tM f+count f.k 3)<=332517884818+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(tM f+count f.k 3)<=301932633084+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(tM f+count f.k 3)<=310848071840+1098115*count f.k 3 /\
    945881*(f.WF-5242874)+1244463*(count f.k 0+count f.k 1)+71490*(tM f+count f.k 3)+23969*(ubQ.ub2.a9u f).card<=310955352844+1101475*count f.k 3))
  {z:K} {P:K[X]} {Az:Finset I} (d:Hz f z P Az)
  (cap: ∀ i,d.D.k i<=3) (b:upf d.D):utS d.D:=by
 have t: ∀i,f.k i<=3:=fun i=>d.orders ▸ cap i
 have a:=ucg.ueQ d t
 refine i8t _ b ?_ ?_ ?_ ?_ ?_
 ·rw[cost,d.weight,a.1,a.2.1,a.2.2.2]
  norm_num[wY];omega
 ·rw[cost,d.weight,a.1,a.2.1,a.2.2.2]
  norm_num[wY];omega
 ·rw[cost,d.weight,a.1,a.2.1,a.2.2.2]
  norm_num[wY];omega
 ·rw[cost,d.weight,a.1,a.2.1]
  norm_num[wY];omega
 ·intro j
  have w:=mKZ d cap
  have n:=hXO d cap
  let B:=Finset.univ.filter (fun i:I=>f.k i=2)
  have p:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
  have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
   unfold B uc1.exceptions
   rw[Finset.filter_filter]
  have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
   unfold B regular
   rw[Finset.filter_filter]
  rw[e,r] at p
  have u:tM f=B.card-(regular f).card:=rfl
  change (uc1.exceptions f).card+3*count f.k 3<299640 at charge
  rw[cost,d.weight,a.1,a.2.1,a.2.2.2] at j
  norm_num[wY] at j
  specialize c (by omega)
  rw[cost,d.weight,a.1,a.2.1,a.2.2.2]
  norm_num[wY];omega
end
namespace DF
variable {S:pX D}
variable {F:Type*} [Field F] [CharP F 2] (f:DF S) (i:K →+* F) (x:F)
lemma dr4:
 v4 i x (D.gj 2)-v4 i x (D.gj 2)%2<=v4 i x f.E:=by
 have n:=ar3 i x
 have N:=aCu i x S
 have P:=FM i x (loc (low D))
 have T:=FM i x (loc (off S))
 have Q:=FM i x f.E
 suffices b:2*v4 i x (D.gj 2)-2<=v4 i x f.E by omega
 by_cases c:0<v4 i x (loc (ueL S))
 ·obtain⟨j,hj,hx⟩:=ax7 i x c
  obtain⟨mem,jk⟩:=Finset.mem_filter.mp hj
  have e:=uvu S mem
  have M:GF i x (S.R+delta S*C (D.y j)) 1:=by
   intro nz
   have L:0<v4 i x (S.R+delta S*C (D.y j)):=by
    apply(aol i x nz).mpr
    rw[hx,aDC,eval_add,eval_mul,eval_C,e]
    simp[delta,CharTwo.add_self_eq_zero]
   omega
  let ℓ:=X-C (BinaryIRSProfile.domain j)
  have s:ℓ≠0:=X_sub_C_ne_zero _
  have H:0<v4 i x ℓ:=by
   apply(aol i x s).mpr
   rw[hx,aDC];simp[ℓ]
  have a (n:ℕ) (g:K[X]) (d:ℓ^n∣g):GF i x g (n:ℤ):=by
   intro w
   have h:=agM i x w d
   rw[Qg i x s] at h
   exact(le_mul_of_one_le_right (Int.natCast_nonneg n) H).trans h
  have u:=a 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-1)).trans (blJ D j))
  have v:=a 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j))
  let J:=jF*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
  have o:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.ei3 (D.y j)
  have q:op (D.gj 2) f.κ J≠0:=by rw[o];exact mul_ne_zero (pow_ne_zero _ (Ox _)) f.en
  have B:J≠0:=by intro z;simp[z,op] at q
  have G:GF i x J 4:=by
   have l:=v.mul (M.pow 2)
   have m:=u.mul ((PY i x (delta S)).pow 2)
   norm_num at l m
   exact((a4 i x jF).mul (l.add m)).weaken (by omega)
  have O:=G B
  have t:=vop i x (D.gj 2) f.κ J q
  rw[o,Kh i x (pow_ne_zero _ (Ox _)) f.en,Qg i x (Ox _)] at t
  norm_num at t
  omega
 have nz:=mul_ne_zero (pow_ne_zero 4 (Ox (ueL S))) f.en
 have A:atw S f.κ≠0:=f.oe ▸ nz
 let J:=jF*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have r:2*v4 i x (D.gj 2)-2+v4 i x J<=v4 i x (atw S f.κ):=vop i x (D.gj 2) f.κ J A
 have:=FM i x J
 rw[f.oe,Kh i x (pow_ne_zero _ (Ox _)) f.en,Qg i x (Ox _)] at r
 norm_num at r
 omega
include f in
lemma f9o:
 (cost D:ℤ)-(denominator (D.gj 2)).natDegree+2097166+8*(D.n3:ℤ)<=
  7*cost D+8*((D.n0:ℤ)+D.n1):=by
 let j:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map j).roots.toFinset
 have a:=unq j (D.gj 2) D.GV M Finset.Subset.rfl
 have c:(∑x∈M,v4 j x (D.gj 2)%2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  rw[a,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have h:=(Finset.sum_le_sum (s:=M) (fun x _=>f.dr4 j x)).trans (ajY j f.E M)
 rw[Finset.sum_sub_distrib,c,am7 j _ M Finset.Subset.rfl] at h
 have g:=(afM D).1
 have b:=f.slack
 have d:=f.cap.syz
 have e:(loc (low D)).natDegree=D.n0+D.n1:=by rw[ada,awS]
 omega
private lemma l8i {a κ J g:K[X]} (b:g^2∣a) (c:g^6∣J):
    g^10∣op a κ J:=by
 obtain⟨u,rfl⟩:=b
 obtain⟨w,rfl⟩:=c
 rw[show g^6*w=g^2*(g^4*w) by ring,ujV.u0w,
    ukk _ _ _ _ (ufG _) (uku _)]
 exact⟨op u κ w,by ring⟩
private lemma hO9 {p:K[X]} (c:p≠0) (y:K) (b:x=i y)
  (m:ℕ) (a:(m:ℤ)<=v4 i x p):(X-C y)^m∣p:=by
 apply(le_rootMultiplicity_iff c).mp
 rw[eq_rootMultiplicity_map i.injective,<-b]
 unfold v4 mult at a
 exact Int.ofNat_le.mp a
lemma fk8:
 v4 i x (D.gj 2)-v4 i x (D.gj 2)%2+3*v4 i x (loc (Frame.ueZ D))<=v4 i x f.E:=by
 by_cases d:0<v4 i x (loc (Frame.ueZ D))
 case neg=>have h:=f.dr4 i x;omega
 obtain⟨vn,vt⟩:=Frame.ukH i x d
 have A:=f.co2 i x d
 have q:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero aat f.m0)
 obtain⟨j,hj,hx⟩:=ax7 i x d
 obtain⟨r,c,b,a⟩:=Frame.u5U (S:=S) i x q j hx (Finset.mem_filter.mp hj).2
 let J:=jF*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have n:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.ei3 (D.y j)
 have k:op (D.gj 2) f.κ J≠0:=by
  rw[n];exact mul_ne_zero (pow_ne_zero _ (Ox _)) f.en
 have o:J≠0:=by intro z;simp[z,op] at k
 have B:=FM i x (loc (low D))
 have G:=FM i x (loc (off S))
 have H:=FM i x (loc (ueL S))
 have N:=aCu i x S
 have L:4+2*v4 i x (loc (ueL S))<=v4 i x J:=by
  have p:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have s:=c.mul ((PY i x (delta S)).pow 2)
  have u:=((a4 i x jF).mul ((p.weaken (min_le_left _ _)).add (s.weaken (min_le_right _ _)))) o
  unfold J
  norm_num at u
  omega
 have M:=vop i x (D.gj 2) f.κ J k
 have l:=congrArg (v4 i x) n
 rw[Kh i x (pow_ne_zero _ (Ox _)) f.en,Qg i x (Ox _)] at l
 norm_num at l
 by_cases e:v4 i x (D.gj 2)=2/\v4 i x (loc (ueL S))=1
 case neg=>omega
 let g:=X-C (BinaryIRSProfile.domain j)
 have m:g≠0:=X_sub_C_ne_zero _
 have v:0<v4 i x g:=by
  apply(aol i x m).mpr
  rw[hx,aDC];simp[g]
 have t:g^10∣op (D.gj 2) f.κ J:=l8i
  (hO9 i x D.GV _ hx 2 (by omega))
  (hO9 i x o _ hx 6 (by omega))
 have w:=agM i x k t
 rw[Qg i x m] at w
 norm_num at w
 omega
include f in
lemma cxp:
 (cost D:ℤ)-(denominator (D.gj 2)).natDegree+2097166+11*(D.n3:ℤ)<=
  7*cost D+8*((D.n0:ℤ)+D.n1):=by
 let j:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map j).roots.toFinset∪((loc (Frame.ueZ D)).map j).roots.toFinset
 have a:=unq j (D.gj 2) D.GV M Finset.subset_union_left
 have c:(∑x∈M,v4 j x (D.gj 2)%2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  rw[a,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have h:=(Finset.sum_le_sum (s:=M) (fun x _=>f.fk8 j x)).trans (ajY j f.E M)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,c,am7 j _ M Finset.subset_union_left,
   <- Finset.mul_sum,am7 j _ M Finset.subset_union_right,Frame.urk] at h
 have g:=(afM D).1
 have b:=f.slack
 have d:=f.cap.syz
 have e:(loc (low D)).natDegree=D.n0+D.n1:=by rw[ada,awS]
 omega
end DF
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitAbSpread60
section UnitGroupOfFourthMatrixJets47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
set_option maxHeartbeats 850000
noncomputable def Mt (q:ℕ) (z:K):K[X]:=C (z^q)^2
noncomputable def ugz (x a b c d:K[X]):K[X]:=a+x*b+x^2*c+x^3*d
lemma uoh {q:ℕ} (b:q=1\/q=2) {y z:K} (h:y≠z):
  IsUnit (Mt q y-Mt q z):=by
 rw[Mt,Mt,<- map_pow,<- map_pow,<- map_sub,isUnit_C,isUnit_iff_ne_zero,sub_ne_zero]
 intro a
 have e:y^q=z^q:=frobenius_inj K 2 (by simpa only[frobenius_def] using a)
 rcases b with rfl|rfl
 ·exact h (by simpa only[pow_one] using e)
 exact h (frobenius_inj K 2 (by simpa only[frobenius_def] using e))
lemma fwW (q:ℕ) (z:K):Mt q z=C ((z^q)^2):=(map_pow _ _ _).symm
lemma upZ (q:ℕ) (z:K):(Mt q z).natDegree=0:=by
 rw[fwW,natDegree_C]
lemma hH6 {q:ℕ} (t:q=1\/q=2) {S:Finset K} (E:4<=S.card)
  (P:K[X]->Prop) (e: ∀{u v},P u->P v->P (u-v))
  (g: ∀(x:K[X]) {u},x.natDegree=0->P u->P (x*u))
  (h: ∀ {x u},IsUnit x->P (x*u)->P u)
  {a b c d:K[X]} (f: ∀ z∈S,P (ugz (Mt q z) a b c d)):
  P a/\P b/\P c/\P d:=by
 obtain⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have s: ∀ z∈S.erase i,P (b+Mt q i*c+(Mt q i)^2*d+
   Mt q z*(c+Mt q i*d)+(Mt q z)^2*d):=by
  intro z w
  obtain⟨n,m⟩:=Finset.mem_erase.mp w
  apply h (uoh t n)
  convert e (f z m) (f i hi) using 1
  unfold ugz
  ring
 have D:=Finset.card_erase_of_mem hi
 obtain⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have r: ∀ z∈(S.erase i).erase j,P (c+Mt q i*d+Mt q j*d+Mt q z*d):=by
  intro z w
  obtain⟨n,m⟩:=Finset.mem_erase.mp w
  apply h (uoh t n)
  convert e (s z m) (s j hj) using 1
  ring
 have C:=Finset.card_erase_of_mem hj
 obtain⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase j).card)
 have B:=Finset.card_erase_of_mem hk
 obtain⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<(((S.erase i).erase j).erase k).card)
 obtain⟨n,m⟩:=Finset.mem_erase.mp hl
 have A:P d:=by
  apply h (uoh t n)
  convert e (r l m) (r k hk) using 1
  ring
 have o: ∀ z,P (Mt q z*d):=fun z=>g _ (upZ q z) A
 have p:P c:=by
  convert e (e (e (r k hk) (o k)) (o j)) (o i) using 1
  ring
 have y:P b:=by
  convert e (e (e (e (e (s j hj) (g _ (upZ q j) (o j)))
   (g _ (upZ q j) (o i))) (g _ (upZ q j) p))
   (g _ (upZ q i) (o i))) (g _ (upZ q i) p) using 1
  ring
 refine⟨?_,y,p,A⟩
 convert e (e (e (f i hi) (g _ (upZ q i) y))
  (g _ (upZ q i) (g _ (upZ q i) p)))
  (g _ (upZ q i) (g _ (upZ q i) (o i))) using 1
 unfold ugz
 ring
lemma u4A {q:ℕ} (e:q=1\/q=2) {S:Finset K} (g:4<=S.card)
  {M a b c d:K[X]} (f: ∀ z∈S,M∣ugz (Mt q z) a b c d):
  M∣a/\M∣b/\M∣c/\M∣d:=
 hH6 e g (fun u=>M∣u) (fun u v=>dvd_sub u v)
  (fun x _ _ h=>dvd_mul_of_dvd_right h x) (fun n=>n.dvd_mul_left.mp) f
lemma uwj {q:ℕ} (j:q=1\/q=2) {S:Finset K} (k:4<=S.card)
  {n:ℕ} {a b c d:K[X]} (f: ∀z∈S,(ugz (Mt q z) a b c d).natDegree<=n):
  a.natDegree<=n/\b.natDegree<=n/\c.natDegree<=n/\d.natDegree<=n:=by
 refine hH6 j k (fun u=>u.natDegree<=n)
  (fun{u v} e hv=>(natDegree_sub_le u v).trans (max_le e hv)) ?_ ?_ f
 ·intro x u g e
  exact(natDegree_mul_le.trans (by omega):(x*u).natDegree<=n)
 ·intro x u g e
  by_cases h:u=0
  ·simp[h]
  rw[natDegree_mul g.ne_zero h] at e
  omega
private lemma fpI {q:ℕ} (b:q=1\/q=2) {S:Finset K}
  (i:K) (F:K->K[X]):
  ∃ G:K->K[X],∀ z∈S.erase i,F i+(Mt q z-Mt q i)*G z=F z:=by
 have e: ∀ z,∃ v:K[X],z∈S.erase i->F i+(Mt q z-Mt q i)*v=F z:=by
  intro z
  by_cases h:z∈S.erase i
  ·obtain⟨v,hv⟩:=(show Mt q z-Mt q i∣F z-F i from (uoh b (Finset.mem_erase.mp h).1).dvd)
   exact⟨v,fun _=>by rw[<-hv];abel⟩
  exact⟨0,fun a=>(h a).elim⟩
 choose G h using e
 exact⟨G,h⟩
lemma lt9 {q:ℕ} (g:q=1\/q=2) {S:Finset K} (w:4<=S.card) (F:K->K[X]):
  ∃ a b c d:K[X],∃ U⊆S,4<=U.card/\∀ z∈U,ugz (Mt q z) a b c d=F z:=by
 obtain⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have v:=Finset.card_erase_of_mem hi
 obtain⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have u:=Finset.card_erase_of_mem hj
 obtain⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase j).card)
 have t:=Finset.card_erase_of_mem hk
 obtain⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<(((S.erase i).erase j).erase k).card)
 obtain⟨G,hg⟩:=fpI (S:=S) g i F
 obtain⟨H,hh⟩:=fpI (S:=S.erase i) g j G
 obtain⟨J,hu⟩:=fpI (S:=(S.erase i).erase j) g k H
 simp only[Finset.mem_erase] at hj hk hl
 let c:=H k-Mt q k*J l
 let a:=G j-Mt q j*c
 let b:=c-Mt q j*J l
 refine⟨F i-Mt q i*a,a-Mt q i*b,b-Mt q i*J l,J l,{i,j,k,l},?_,?_,?_⟩
 ·intro z e
  simp only[Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with h|h|h|h<;>subst z
  exact hi
  exact hj.2
  exact hk.2.2
  exact hl.2.2.2
 ·have m:=Ne.symm hj.1
  have n:=Ne.symm hk.2.1
  have o:=Ne.symm hl.2.2.1
  have p:=Ne.symm hk.1
  have r:=Ne.symm hl.2.1
  have s:=Ne.symm hl.1
  simp[m,n,o,p,r,s]
 intro z e
 have f:ugz (Mt q z) (F i-Mt q i*a) (a-Mt q i*b) (b-Mt q i*J l) (J l) =
   F i+(Mt q z-Mt q i)*(G j+(Mt q z-Mt q j)*(H k+(Mt q z-Mt q k)*J l)):=by
  unfold ugz a b c
  ring
 rw[f]
 simp only[Finset.mem_insert,Finset.mem_singleton] at e
 rcases e with h|h|h|h<;>subst z
 ·simp
 ·simp only[sub_self,zero_mul,add_zero]
  exact hg _ (Finset.mem_erase.mpr hj)
 ·rw[sub_self,zero_mul,add_zero,hh _ (by simpa only[Finset.mem_erase] using hk)]
  exact hg _ (Finset.mem_erase.mpr hk.2)
 ·rw[hu _ (by simpa only[Finset.mem_erase] using hl),
   hh _ (by simpa only[Finset.mem_erase] using hl.2)]
  exact hg _ (Finset.mem_erase.mpr hl.2.2)
end
section
open ubi ubw
private lemma iMl (D:kA):
  D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
 have a:D.F.natDegree<=1:=by
  unfold F
  refine(natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
  dsimp only[Function.comp_apply]
  have j:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine natDegree_mul_le.trans ?_
  have g:(cC (D.f_coord e)).natDegree=0:=by unfold cC;simp
  have h:(ucS (A:=Fld) e.1).natDegree<=e.1.1+e.1.2.1:=by
   unfold ucS cR cY cX
   refine natDegree_mul_le.trans ?_
   have f:((C X^2:ContactPoly Fld)^e.1.2.2.1).natDegree=0:=by
    rw[<- map_pow,<- map_pow,natDegree_C]
   rw[f,add_zero]
   refine natDegree_mul_le.trans ?_
   have d:((C (C X)^2:ContactPoly Fld)^e.1.2.2.2).natDegree=0:=by
    rw[<- map_pow,<- map_pow,natDegree_C]
   rw[d,add_zero]
   refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
   refine natDegree_pow_le.trans ?_
   have b:(C X+C (C X)*X:ContactPoly Fld).natDegree<=1:=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
   simpa only[mul_one] using (Nat.mul_le_mul_left e.1.2.1 b)
  omega
 have c:evalContact D.F D.P=0:=by unfold F;exact D.hFvan
 rw[hDK.hJC D.F a] at c
 rw[mul_comm D.P.derivative];unfold f0 f1;exact c
lemma cY0 (D:kA):
  D.f1.eval D.P=D.gj 2*D.P^4+D.gj 1*D.P^2+D.gj 0:=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[eval_add,eval_mul,eval_C,eval_X]
 ring
lemma jWR (S:pX D):(S.UP*D.f1.eval D.P).derivative=0:=by
 have a (j:Fin 3):(S.UP*D.gj j).derivative=
   delta S*((D.Pj j).comp (X^2)+D.P*(D.Bj j).comp (X^2)+D.P.derivative*D.gj j):=by
  rw[UP,add_mul,mul_comm S.R,derivative_add,uk2,derivative_mul,
    derivative_mul,uif,ulj]
  unfold delta;ring
 have b:=iMl D
 rw[D.uwq,Fin.sum_univ_three,cY0] at b
 norm_num[eval_add,eval_mul,eval_C,eval_X] at b
 rw[cY0,mul_add,mul_add,<-mul_assoc,<-mul_assoc S.UP,
   derivative_add,derivative_add,derivative_mul,ufG,a,
   derivative_mul,RA,a,a]
 linear_combination delta S*b
noncomputable def bnq (S:pX D):=ueL S∩D.Az
structure auR (S:pX D) where
 L0:K[X]
 T0:K[X]
 ln:L0≠0
 tn:T0≠0
 lu:S.UP=loc (bnq S)*L0
 tf:D.f1.eval D.P=loc (bnq S)^3*T0
 ltflat:(L0*T0).derivative=0
 ld:(loc (bnq S)).natDegree+L0.natDegree<=(delta S).natDegree+wY+aoO S
 td:3*(loc (bnq S)).natDegree+T0.natDegree<=4*wY+cost D
lemma umv (S:pX D):Nonempty (auR S):=by
 have g:loc (bnq S)∣S.UP:=by
  rw[<-pow_one (loc (bnq S))]
  apply umV
  intro j h
  obtain⟨u,a⟩:=Finset.mem_inter.mp h
  rw[pow_one]
  exact S.hIq j a (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).2
 have l:loc (bnq S)^3∣D.f1.eval D.P:=by
  apply umV
  intro j h
  obtain⟨u,a⟩:=Finset.mem_inter.mp h
  have:=(Finset.mem_filter.mp u).2
  exact(pow_dvd_pow _ (by omega:3<=2*D.k j-1)).trans (D.cpb j a)
 obtain⟨L0,hL⟩:=g
 obtain⟨T0,hT⟩:=l
 have b:=Ox (bnq S)
 have d:=right_ne_zero_of_mul (show loc (bnq S)*L0≠0 by rw[<-hL];exact S.dxw)
 have f:=right_ne_zero_of_mul (show loc (bnq S)^3*T0≠0 by rw[<-hT];exact D.u0K)
 refine⟨⟨L0,T0,d,f,hL,hT,?_,?_,?_⟩⟩
 ·have c:=jWR S
  rw[hL,hT,show loc (bnq S)*L0*(loc (bnq S)^3*T0)=loc (bnq S)^4*(L0*T0) by ring,
    derivative_mul,ufG,zero_mul,zero_add] at c
  exact(mul_eq_zero.mp c).resolve_left (pow_ne_zero _ b)
 ·have e:=S.l4L
  rw[hL,natDegree_mul b d] at e
  unfold delta aoO;unfold delta
  rw[ujX];omega
 ·have e:=D.cMR
  rw[hT,natDegree_mul (pow_ne_zero _ b) f,natDegree_pow] at e
  have:=D.hWF_lo
  unfold cost;norm_num[wY] at *;omega
end
section
set_option maxHeartbeats 650000
open ucb
structure ubr (S:Finset K) (q:ℕ) where
 a:K->K[X]
 b:K->K[X]
 c:K->K[X]
 H:K[X]
 Y0:K[X]
 Y1:K[X]
 hn:H≠0
 hd:1975069<=H.natDegree
 hu:H.natDegree<=2097152
 hs:Squarefree H
 an: ∀ z∈S,a z≠0
 ad: ∀ z∈S,(a z).natDegree<=382597
 bd: ∀ z∈S,(b z).natDegree<=382597
 cd: ∀ z∈S,(c z).natDegree<=4576897
 cf: ∀z∈S,(c z).natDegree<=2479745+H.natDegree
 fit: ∀ z∈S,H^3∣c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2
 support: ∀ z∈S,(a z).natDegree+1714555<=H.natDegree
 noRoot: ∀ z∈S,∀ N T:K[X],T≠0->a z*N^4+H*b z*T^2*N^2+c z*T^4=0->False
 roots52:K[X]
 rootRows52:∀z∈S,roots52∣a z/\roots52^2∣b z /\
  (a z).natDegree<=(min 329778 (319555+21*roots52.natDegree/100))+roots52.natDegree/\(b z).natDegree<=(min 329778 (319555+21*roots52.natDegree/100))+roots52.natDegree
 support53:∀z∈S,(a z).natDegree+2097152<=(min 329778 (319555+21*roots52.natDegree/100))+roots52.natDegree+H.natDegree
 cf60:∀z∈S,(c z).natDegree<=2097148+(min 329778 (319555+21*roots52.natDegree/100))+roots52.natDegree+H.natDegree
 rootsHigh64:∀ z∈S,roots52∣H
 fit67:∀z∈S,H^3*roots52^2∣c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2
 tight70:∀z∈S,0<=2097152-H.natDegree->
  (a z).natDegree+2097152<=min ((686392-(2097152-H.natDegree))/2) ((319555000-278*(2097152-H.natDegree)+210*roots52.natDegree)/1000)+roots52.natDegree+H.natDegree /\
  (c z).natDegree<=2097148+min ((686392-(2097152-H.natDegree))/2) ((319555000-278*(2097152-H.natDegree)+210*roots52.natDegree)/1000)+roots52.natDegree+H.natDegree /\
  (b z).natDegree<=min ((686392-(2097152-H.natDegree))/2) ((319555000-278*(2097152-H.natDegree)+210*roots52.natDegree)/1000)+roots52.natDegree
namespace ubr
variable {S:Finset K} {q:ℕ} (f:ubr S q)
def aAR:Prop:=
 ∃ U V R T:K[X],(U≠0\/V≠0\/R≠0\/T≠0) /\
  ∀ z∈S,f.a z*(U+C (z^q)^4*V)=f.b z*(R+C (z^q)^2*T)
def Linear:Prop:=
 ∃ U V R:K[X],R≠0/\∀ z∈S,f.a z*(U+C (z^q)^2*V)=f.b z*R
end ubr
end
section
set_option maxHeartbeats 850000
namespace ubr
section
lemma bAR {p:K[X]} (a:p≠0):IsUnit p↔p.natDegree=0:=by
 rw[isUnit_iff_degree_eq_zero,degree_eq_natDegree a]
 simp
lemma ehu (a b:K[X]) (e:a≠0\/b≠0):
  ∃ c A B:K[X],c≠0/\a=c*A/\b=c*B/\IsCoprime A B:=by
 let c:=EuclideanDomain.gcd a b
 obtain⟨A,hA⟩:c∣a:=EuclideanDomain.gcd_dvd_left ..
 obtain⟨B,hB⟩:c∣b:=EuclideanDomain.gcd_dvd_right ..
 have d:c≠0:=by
  intro z
  rw[z,zero_mul] at hA hB
  exact e.elim (fun h=>h hA) (fun h=>h hB)
 refine⟨c,A,B,d,hA,hB,EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
 apply mul_left_cancel₀ d
 rw[mul_one]
 calc
  _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by
   linear_combination -(EuclideanDomain.gcdA a b)*hA-(EuclideanDomain.gcdB a b)*hB
  _=c:=(EuclideanDomain.gcd_eq_gcd_ab a b).symm
lemma fwe {S:Finset K} (M:K[X]) (l:M≠0) (d:K->K[X])
  (q: ∀z∈S,d z∣M)
  (g: ∀ p:K[X],¬IsUnit p->(S.filter fun z=>p∣d z).card<=3):
  ∑ z∈S,(d z).natDegree<=3*M.natDegree:=by
 by_cases u:IsUnit M
 ·have y: ∑ z∈S,(d z).natDegree=0:=Finset.sum_eq_zero fun z a=>by
   have n:=isUnit_of_dvd_unit (q z a) u
   exact(bAR n.ne_zero).mp n
  omega
 obtain⟨p,hp,c,mc⟩:=WfDvdMonoid.exists_irreducible_factor u l
 have k:=hp.ne_zero
 have m:c≠0:=right_ne_zero_of_mul (mc ▸ l:p*c≠0)
 have B:0< p.natDegree:=Nat.pos_of_ne_zero (mt (bAR k).mpr hp.not_isUnit)
 have A:M.natDegree=p.natDegree+c.natDegree:=by rw[mc,natDegree_mul k m]
 have f: ∀z∈S,∃ v:K[X],v∣c/\v∣d z /\
   (d z).natDegree=v.natDegree+(if p∣d z then p.natDegree else 0):=by
  intro z a
  have b:=q z a
  have o:=ne_zero_of_dvd_ne_zero l b
  rw[mc] at b
  by_cases h:p∣d z
  ·obtain⟨v,hv⟩:=h
   rw[hv] at b o
   refine⟨v,(mul_dvd_mul_iff_left k).mp b,hv ▸ dvd_mul_left _ _,?_⟩
   rw[ite_eq_left (show p∣d z from ⟨v,hv⟩),hv,natDegree_mul k (right_ne_zero_of_mul o)]
   omega
  ·have j:=(hp.coprime_iff_not_dvd.mpr h).symm
   exact⟨d z,j.dvd_of_dvd_mul_left b,dvd_refl _,by rw[ite_eq_right h,Nat.add_zero]⟩
 choose! e ed ed' he using f
 have s: ∀ t:K[X],¬IsUnit t->(S.filter fun z=>t∣e z).card<=3:=by
  intro t w
  apply le_trans _ (g t w)
  apply Finset.card_le_card
  intro z a
  obtain⟨a,he'⟩:=Finset.mem_filter.mp a
  exact Finset.mem_filter.mpr ⟨a,he'.trans (ed' z a)⟩
 have r:=fwe (S:=S) c m e ed s
 rw[Finset.sum_congr rfl he,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.sum_const,
   smul_eq_mul]
 have x:=Nat.mul_le_mul_right p.natDegree (g p hp.not_isUnit)
 omega
termination_by M.natDegree
decreasing_by omega
lemma hBa {S:Finset K} {M:K[X]} (c:M≠0) (d:K->K[X])
  (b: ∀z∈S,d z∣M)
  (a: ∀ p:K[X],¬IsUnit p->(S.filter fun z=>p∣d z).card<=3):
  S.card<=(S.filter fun z=>IsUnit (d z)).card+3*M.natDegree:=by
 have e:(S.filter fun z=> ¬IsUnit (d z)).card<=3*M.natDegree:=by
  apply le_trans _ (fwe M c d b a)
  have f (z:K) (hz:z∈S):
    (if ¬IsUnit (d z) then 1 else 0)<=(d z).natDegree:=by
   split
   ·rename_i h
    have:=mt (bAR (ne_zero_of_dvd_ne_zero c (b z hz))).mpr h
    omega
   exact Nat.zero_le _
  simpa only[Finset.sum_boole,Nat.cast_id] using Finset.sum_le_sum f
 have:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=>IsUnit (d z))
 omega
end
section
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable def as9 (x R T:K[X]):=R+x*T
noncomputable def aEr (x U V W:K[X]):=U+x*V+x^2*W
noncomputable def bgF (R T U V W:K[X]):=T^2*U-R*T*V+R^2*W
lemma hRL (x R T U V W:K[X]):
  bgF R T U V W=T^2*aEr x U V W+as9 x R T*((R-x*T)*W-T*V):=by
 unfold as9 aEr bgF
 ring
structure bAn (lin:Prop) (R T U V W:K[X]):Prop where
 active: ∀z∈S,as9 (Mt q z) R T≠0
 rel: ∀z∈S,f.a z*aEr (Mt q z) U V W=f.b z*as9 (Mt q z) R T
 low:lin->T=0/\W=0
 high: ¬lin->V=0/\bgF R T U V W≠0
def ehn (R T U V W:K[X]):Prop:=
 ∀d:K[X],d∣R->d∣T->d∣U->d∣V->d∣W->IsUnit d
variable {f} {R T U V W:K[X]} {lin:Prop}
lemma ehm {R T U V W:K[X]} (s:bAn f lin R T U V W) (p:4<=S.card):
  ∃ r t u v w:K[X],bAn f lin r t u v w/\ehn r t u v w:=by
 by_cases g:ehn R T U V W
 ·exact⟨R,T,U,V,W,s,g⟩
 unfold ehn at g
 push Not at g
 obtain⟨d,⟨r,rfl⟩,⟨t,rfl⟩,⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,nd⟩:=g
 have k (x:K[X]):as9 x (d*r) (d*t)=d*as9 x r t:=by unfold as9;ring
 have o (x:K[X]):aEr x (d*u) (d*v) (d*w)=d*aEr x u v w:=by unfold aEr;ring
 obtain⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have c:d≠0:=by
  have:=s.active i hi
  rw[k] at this
  exact left_ne_zero_of_mul this
 have m:bAn f lin r t u v w:=by
  constructor
  ·intro z l
   have:=s.active z l
   rw[k] at this
   exact right_ne_zero_of_mul this
  ·intro z l
   have e:=s.rel z l
   rw[k,o,mul_left_comm,mul_left_comm (f.b z)] at e
   exact mul_left_cancel₀ c e
  ·intro h
   obtain⟨a,b⟩:=s.low h
   exact⟨(mul_eq_zero.mp a).resolve_left c,(mul_eq_zero.mp b).resolve_left c⟩
  ·intro h
   obtain⟨a,b⟩:=s.high h
   refine⟨(mul_eq_zero.mp a).resolve_left c,fun z=>b ?_⟩
   calc
    _=d^3*bgF r t u v w:=by unfold bgF;ring
    _=0:=by rw[z,mul_zero]
 have A:0< d.natDegree:=Nat.pos_of_ne_zero (mt (bAR c).mpr nd)
 have q:max r.natDegree t.natDegree < max (d*r).natDegree (d*t).natDegree:=by
  by_cases j:r=0
  ·have y:t≠0:=by
    intro z
    have:=m.active i hi
    simp[as9,j,z] at this
   rw[j,natDegree_zero,natDegree_mul c y]
   omega
  by_cases n:t=0
  ·rw[n,natDegree_zero,natDegree_mul c j]
   omega
  rw[natDegree_mul c j,natDegree_mul c n]
  omega
 exact ehm m p
termination_by max R.natDegree T.natDegree
decreasing_by subst_vars;exact q
lemma bAn.control (s:bAn f lin R T U V W) (t:q=1\/q=2) (u:4<=S.card):
  ∃ M:K[X],M≠0/\M.natDegree<=382597+3*max R.natDegree T.natDegree /\
   ∀z∈S,∀d:K[X],d∣as9 (Mt q z) R T->d∣aEr (Mt q z) U V W->d∣M:=by
 by_cases l:lin
 ·obtain⟨ht,_⟩:=s.low l
  obtain⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
  have h:=s.active i hi
  rw[as9,ht,mul_zero,add_zero] at h
  refine⟨R,h,by omega,?_⟩
  intro z c d a b
  simpa only[as9,ht,mul_zero,add_zero] using a
 obtain⟨v,n⟩:=s.high l
 let k:=382597+max R.natDegree T.natDegree
 have e (z:K) (c:z∈S):
   (ugz (Mt q z) U V W 0).natDegree<=k:=by
  have g:(as9 (Mt q z) R T).natDegree<=max R.natDegree T.natDegree:=by
   unfold as9
   apply(natDegree_add_le _ _).trans
   exact max_le_max le_rfl (by rw[fwW];exact natDegree_C_mul_le _ _)
  have r:(f.a z*aEr (Mt q z) U V W).natDegree<=k:=by
   rw[s.rel z c]
   exact natDegree_mul_le.trans (Nat.add_le_add (f.bd z c) g)
  rw[ugz,mul_zero,add_zero]
  change (aEr (Mt q z) U V W).natDegree<=k
  by_cases j:aEr (Mt q z) U V W=0
  ·simp[j]
  rw[natDegree_mul (f.an z c) j] at r
  omega
 obtain⟨bu,_,bw,_⟩:=uwj t u e
 refine⟨bgF R T U V W,n,?_,?_⟩
 ·rw[bgF,v,mul_zero,sub_zero]
  have m:=natDegree_mul_le (p:=T^2) (q:=U)
  have o:=natDegree_mul_le (p:=R^2) (q:=W)
  rw[natDegree_pow] at m o
  dsimp[k] at bu bw
  exact(natDegree_add_le _ _).trans (by omega)
 ·intro z c d a b
  rw[hRL (Mt q z)]
  exact dvd_add (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_left a _)
end
section
lemma u8j (a b E D:K[X]) (c:a≠0) (g:E≠0) (h:a*D=b*E):
  ∃ n d:K[X],n≠0/\d≠0/\n*E=d*a/\n*D=d*b/\IsCoprime d n/\d∣E/\d∣D:=by
 obtain⟨m,n,d,mn,h1,h2,XA⟩:=ehu a E (Or.inl c)
 have f:d≠0:=right_ne_zero_of_mul (h2 ▸ g:m*d≠0)
 have j:n≠0:=right_ne_zero_of_mul (h1 ▸ c:m*n≠0)
 have e:n*D=d*b:=by
  apply mul_left_cancel₀ mn
  rw[<-mul_assoc,<-mul_assoc,<-h1,<-h2,h,mul_comm]
 exact⟨n,d,j,f,by rw[h1,h2];ring,e,XA.symm,by rw[h2];exact dvd_mul_left _ _,
  XA.symm.dvd_of_dvd_mul_left ⟨b,e⟩⟩
lemma cLq {a b E D n d:K[X]} (c:IsUnit d) (e:n*E=d*a) (r:n*D=d*b):
  ∃ v:K[X],a=v*E/\b=v*D:=by
 obtain⟨v,hv⟩:=(show d∣n from c.dvd)
 rw[hv,mul_assoc] at e r
 exact⟨v,((c.mul_right_inj).mp e).symm,((c.mul_right_inj).mp r).symm⟩
variable {S:Finset K} {q:ℕ} {f:ubr S q}
variable {R T U V W:K[X]} {lin:Prop}
lemma bAn.many (s:bAn f lin R T U V W) (C:q=1\/q=2) (N:100000000<=S.card)
  (x:ehn R T U V W):
  ∃ Xs⊆S,S.card<=Xs.card+4591164 /\
   ∀z∈Xs,∃ v:K[X],f.a z=v*as9 (Mt q z) R T/\f.b z=v*aEr (Mt q z) U V W:=by
 obtain⟨M,mn,md,mf⟩:=s.control C (by omega)
 have y (z:K) (c:z∈S):=u8j _ _ _ _ (f.an z c) (s.active z c) (s.rel z c)
 choose! n d nn dn left right XA da db using y
 have u (z:K) (c:z∈S):=mf z c (d z) (da z c) (db z c)
 have w (p:K[X]) (np: ¬IsUnit p):(S.filter fun z=>p∣d z).card<=3:=by
  by_contra! h
  let B:=S.filter fun z=>p∣d z
  have e (z:K) (c:z∈B):p∣ugz (Mt q z) R T 0 0:=by
   obtain⟨i,j⟩:=Finset.mem_filter.mp c
   simpa only[ugz,as9,mul_zero,add_zero] using j.trans (da z i)
  have v (z:K) (c:z∈B):p∣ugz (Mt q z) U V W 0:=by
   obtain⟨i,j⟩:=Finset.mem_filter.mp c
   simpa only[ugz,aEr,mul_zero,add_zero] using j.trans (db z i)
  have E:4<=B.card:=h
  obtain⟨i,j,_⟩:=u4A C E e
  obtain⟨k,l,m,_⟩:=u4A C E v
  exact np (x p i j k l m)
 have L:=fwe M mn d u w
 let k:=3*M.natDegree/99999997
 let A:=S.filter fun z=>(d z).natDegree<=k
 have J:4<=A.card:=by
  by_contra! O
  let B:=S.filter fun z=> ¬(d z).natDegree<=k
  have H:A.card+B.card=S.card:=Finset.card_filter_add_card_filter_not ..
  have D:99999997*(k+1)<=3*M.natDegree:=calc
   _<=B.card*(k+1):=Nat.mul_le_mul_right _ (by omega)
   _ = ∑ _z∈B,(k+1):=by rw[Finset.sum_const,smul_eq_mul]
   _ <= ∑ z∈B,(d z).natDegree:=by
    apply Finset.sum_le_sum
    intro z c
    exact Nat.lt_of_not_ge (Finset.mem_filter.mp c).2
   _ <= ∑ z∈S,(d z).natDegree:=Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
   _<=3*M.natDegree:=L
  unfold k at D
  omega
 have g (z:K) (c:z∈A):
   (ugz (Mt q z) R T 0 0).natDegree<=k+382597:=by
  obtain⟨i,j⟩:=Finset.mem_filter.mp c
  have G:(n z*as9 (Mt q z) R T).natDegree<=k+382597:=by
   rw[left z i]
   exact natDegree_mul_le.trans (Nat.add_le_add j (f.ad z i))
  rw[natDegree_mul (nn z i) (s.active z i)] at G
  simp only[ugz,mul_zero,add_zero]
  unfold as9 at G
  omega
 obtain⟨r,t,_⟩:=uwj C J g
 have o:3*M.natDegree<=4591164:=by unfold k at r t;omega
 refine⟨_,Finset.filter_subset (fun z=>IsUnit (d z)) S,
  (hBa mn d u w).trans (Nat.add_le_add_left o _),?_⟩
 intro z c
 obtain⟨i,j⟩:=Finset.mem_filter.mp c
 exact cLq j (left z i) (right z i)
end
section
lemma lua {q:ℕ} (e:q=1\/q=2) {S:Finset K} (g:4<=S.card)
  {M a b c d:K[X]} (f: ∀z∈S,M∣ugz (Mt q z) a b c d) (x:K[X]):
  M∣ugz x a b c d:=by
 obtain⟨i,j,k,l⟩:=u4A e g f
 exact dvd_add (dvd_add (dvd_add i (dvd_mul_of_dvd_right j _)) (dvd_mul_of_dvd_right k _))
  (dvd_mul_of_dvd_right l _)
lemma luM (q:ℕ) (z:K) {a b c d:K[X]} {n:ℕ}
  (e:a.natDegree<=n) (bd:b.natDegree<=n) (h:c.natDegree<=n) (k:d.natDegree<=n):
  (ugz (Mt q z) a b c d).natDegree<=n:=by
 have j:=upZ q z
 have l:=natDegree_mul_le (p:=Mt q z) (q:=b)
 have f:=natDegree_mul_le (p:=Mt q z^2) (q:=c)
 have g:=natDegree_mul_le (p:=Mt q z^3) (q:=d)
 rw[natDegree_pow] at f g
 exact(natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le e (by omega)))
   (by omega))) (by omega))
lemma mfb {H zz:K[X]} (a:1975069<=H.natDegree)
  (zd:zz.natDegree<=3627536+(H.natDegree-1714555)+H.natDegree) (h:H^3∣zz):zz=0:=by
 by_contra n
 have:=natDegree_le_of_dvd h n
 rw[natDegree_pow] at this
 omega
lemma l0m (x a b c d g p r u v:K[X]):
  ugz x a b c d+g*ugz x p r u v =
  ugz x (a+g*p) (b+g*r) (c+g*u) (d+g*v):=by
 unfold ugz
 ring
lemma hH8 (x a b c d g:K[X]):
  ugz x (g*a) (g*b) (g*c) (g*d)=g*ugz x a b c d:=by
 unfold ugz
 ring
lemma glh {q:ℕ} (f:q=1\/q=2) {S:Finset K} (h:4<=S.card)
  {H g a b c d p r u v:K[X]}
  (e: ∀z∈S,H^3∣ugz (Mt q z) a b c d+g*ugz (Mt q z) p r u v)
  (x:K[X]):H^3∣ugz x a b c d+g*ugz x p r u v:=by
 simp only[l0m] at e ⊢
 exact lua f h e x
def u9t (H p r u v g a b c d:K[X]):Prop:=
 g≠0/\g.natDegree<=4*(H.natDegree-1714555) /\
 a.natDegree<=3627536+H.natDegree/\b.natDegree<=3627536+H.natDegree/\c.natDegree<=3627536+H.natDegree/\d.natDegree<=3627536+H.natDegree /\
 ∀ x:K[X],H^3∣ugz x a b c d+g*ugz x p r u v
variable {S:Finset K} {q:ℕ} {f:ubr S q} {J:Finset K} {h:K->K[X]} {p r u v:K[X]}
lemma l3h (n:q=1\/q=2) (s:J⊆S) (B:4<=J.card)
  (A: ∀ z∈J,h z≠0) (x: ∀ z∈J,(h z).natDegree<=f.H.natDegree-1714555)
  (m: ∀ z∈J,f.H^3∣f.c z+h z*ugz (Mt q z) p r u v):
  ∃ g a b c d:K[X],u9t f.H p r u v g a b c d:=by
 obtain⟨L,lj,lc⟩:=Finset.exists_subset_card_eq B
 let g:= ∏ z∈L,h z
 let j:=fun z:K=> ∏ y∈L.erase z,h y
 have t (U:Finset K) (sub:U⊆J):(∏ i∈U,h i).natDegree<=U.card*(f.H.natDegree-1714555):=by
  apply(natDegree_prod_le U h).trans
  have d:=Finset.sum_le_sum (s:=U) (f:=fun i=>(h i).natDegree) (g:=fun _=>f.H.natDegree-1714555)
   (fun z k=>x z (sub k))
  rw[Finset.sum_const,smul_eq_mul] at d
  exact d
 obtain⟨a,b,c,d,T,tl,tc,sol⟩:=lt9 n (le_of_eq lc.symm) (fun z=>j z*f.c z)
 have l (z:K) (k:z∈T):(ugz (Mt q z) a b c d).natDegree<=3627536+f.H.natDegree:=by
  rw[sol z k]
  have o:=t (L.erase z) ((Finset.erase_subset z L).trans lj)
  rw[Finset.card_erase_of_mem (tl k),lc] at o
  have e:=f.hu
  exact(natDegree_mul_le.trans (Nat.add_le_add o (f.cf z (s (lj (tl k)))))).trans (by omega)
 obtain⟨ad,bd,cd,dd⟩:=uwj n tc l
 refine⟨g,a,b,c,d,Finset.prod_ne_zero_iff.mpr (fun z k=>A z (lj k)),
  ?_,ad,bd,cd,dd,?_⟩
 ·have:=t L lj
  rw[lc] at this
  exact this
 apply glh n tc
 intro z k
 have w:g=j z*h z:=(Finset.prod_erase_mul L h (tl k)).symm
 rw[sol z k,w,mul_assoc,<-mul_add]
 exact dvd_mul_of_dvd_right (m z (lj (tl k))) _
lemma u0o {g a:K[X]} {n:ℕ} (c:g≠0) (h:(g*a).natDegree<=n):
  a.natDegree<=n:=by
 by_cases b:a=0
 ·simp[b]
 rw[natDegree_mul c b] at h
 omega
lemma u9t.identity {g a b c d:K[X]} (t:u9t f.H p r u v g a b c d)
  {z:K} (k:z∈S) {h:K[X]} (hd:h.natDegree<=f.H.natDegree-1714555)
  (j:f.H^3∣f.c z+h*ugz (Mt q z) p r u v):
  g*f.c z=h*ugz (Mt q z) a b c d:=by
 obtain⟨_,gd,ad,bd,cd,dd,et⟩:=t
 apply sub_eq_zero.mp
 have e:=f.hu
 apply mfb f.hd
 ·exact(natDegree_sub_le _ _).trans (max_le
   ((natDegree_mul_le.trans (Nat.add_le_add gd (f.cf z k))).trans (by omega))
   ((natDegree_mul_le.trans (Nat.add_le_add hd (luM q z ad bd cd dd))).trans (by omega)))
 convert dvd_sub (dvd_mul_of_dvd_right j g) (dvd_mul_of_dvd_right (et (Mt q z)) h) using 1
 ring
end
section
variable {S:Finset K} {q:ℕ} {f:ubr S q} {J:Finset K} {h:K->K[X]} {p r u v:K[X]}
lemma lNb (T:q=1\/q=2) (s:J⊆S) (hs:4<=J.card)
  (hn: ∀ z∈J,h z≠0) (hd: ∀ z∈J,(h z).natDegree<=f.H.natDegree-1714555)
  (D: ∀ z∈J,f.H^3∣f.c z+h z*ugz (Mt q z) p r u v):
  ∃ g a b c d:K[X],u9t f.H p r u v g a b c d /\
   ∃ L⊆J,J.card<=L.card+4591164/\∀ z∈L,∃ w:K[X],
    h z=w*g/\f.c z=w*ugz (Mt q z) a b c d:=by
 obtain⟨g₀,a₀,b₀,c₀,d₀,t₀⟩:=l3h T s hs hn hd D
 let P:=fun k:ℕ=> ∃g a b c d:K[X],u9t f.H p r u v g a b c d/\g.natDegree=k
 have W: ∃k,P k:=⟨_,_,_,_,_,_,t₀,rfl⟩
 obtain⟨g,a,b,c,d,tk,gd⟩:=Nat.find_spec W
 have Q:=tk.1
 have rc (z:K) (t:z∈J):=ehu (h z) g (Or.inr Q)
 choose! l n m ln lh lg co using rc
 have E (z:K) (t:z∈J):m z∣g:=by rw[lg z t];exact dvd_mul_left _ _
 have A (z:K) (t:z∈J):
   m z*f.c z=n z*ugz (Mt q z) a b c d:=by
  have e:=u9t.identity tk (s t) (hd z t) (D z t)
  rw[lg z t,lh z t,mul_assoc,mul_assoc] at e
  exact mul_left_cancel₀ (ln z t) e
 have R (e:K[X]) (no: ¬IsUnit e):(J.filter fun z=>e∣m z).card<=3:=by
  by_contra! U
  let B:=J.filter fun z=>e∣m z
  have V:4<=B.card:=U
  obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< B.card)
  obtain⟨i,j⟩:=Finset.mem_filter.mp hy
  obtain⟨G,eq⟩:=j.trans (E y i)
  have C:e≠0:=left_ne_zero_of_mul (eq ▸ Q:e*G≠0)
  have nn:G≠0:=right_ne_zero_of_mul (eq ▸ Q:e*G≠0)
  have hc (z:K) (t:z∈B):e∣ugz (Mt q z) a b c d:=by
   obtain⟨t,zv⟩:=Finset.mem_filter.mp t
   exact zv.trans ((co z t).symm.dvd_of_dvd_mul_left ⟨f.c z,(A z t).symm⟩)
  obtain⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc'⟩,⟨d',hd'⟩⟩:=u4A T V hc
  have M:P G.natDegree:=by
   obtain⟨_,gm,am,bm,cm,dm,tk'⟩:=tk
   rw[eq] at gm;rw[ha] at am;rw[hb] at bm;rw[hc'] at cm;rw[hd'] at dm
   refine⟨G,a',b',c',d',⟨nn,u0o C gm,u0o C am,u0o C bm,
    u0o C cm,u0o C dm,?_⟩,rfl⟩
   apply glh T V
   intro z t
   obtain⟨t,zv⟩:=Finset.mem_filter.mp t
   obtain⟨m',hh⟩:=zv
   have N:=A z t
   rw[ha,hb,hc',hd',hH8,hh,mul_assoc,mul_left_comm (n z)] at N
   have O:=mul_left_cancel₀ C N
   have g':G=l z*m':=by
    apply mul_left_cancel₀ C
    rw[<-eq,lg z t,hh,mul_left_comm]
   have h':(n z)*(ugz (Mt q z) a' b' c' d'+G*ugz (Mt q z) p r u v) =
     m'*(f.c z+h z*ugz (Mt q z) p r u v):=by
    rw[mul_add,<-O,g',lh z t]
    ring
   have F:=dvd_mul_of_dvd_right (D z t) m'
   rw[<-h'] at F
   have f2:=tk' (Mt q z)
   rw[eq,ha,hb,hc',hd',hH8,mul_assoc,<-mul_add] at f2
   obtain⟨i',j',cj⟩:=co z t
   rw[hh] at cj
   have cp:IsCoprime (n z) e:=⟨i',j'*m',by rw[<-cj];ring⟩
   obtain⟨α,β,o⟩:=cp
   convert dvd_add (dvd_mul_of_dvd_right F α) (dvd_mul_of_dvd_right f2 β) using 1
   linear_combination -(ugz (Mt q z) a' b' c' d'+G*ugz (Mt q z) p r u v)*o
  have hl:=Nat.find_min' W M
  have ed:0< e.natDegree:=Nat.pos_of_ne_zero (mt (bAR C).mpr no)
  rw[eq,natDegree_mul C nn] at gd
  omega
 have nb:=hBa Q m E R
 have wa:=tk.2.1
 have x:=f.hu
 refine⟨g,a,b,c,d,tk,_,Finset.filter_subset (fun z=>IsUnit (m z)) J,by omega,?_⟩
 intro z t
 obtain⟨t,hu⟩:=Finset.mem_filter.mp t
 exact cLq hu (by rw[lh z t,lg z t];ring:n z*g=m z*h z) (A z t).symm
end
section
variable {S:Finset K} {q:ℕ} (f:ubr S q)
structure cek (lin:Prop) where
 R:K[X]
 T:K[X]
 U:K[X]
 V:K[X]
 W:K[X]
 c₀:K[X]
 c₁:K[X]
 c₂:K[X]
 c₃:K[X]
 I₀:Finset K
 sub:I₀⊆S
 card:S.card<=I₀.card+9182328
 low:lin->T=0/\W=0
 high: ¬lin->V=0/\bgF R T U V W≠0
 active: ∀z∈I₀,as9 (Mt q z) R T≠0
 factor: ∀z∈I₀,∃h:K[X],f.a z=h*as9 (Mt q z) R T/\f.b z=h*aEr (Mt q z) U V W /\
  f.c z=h*ugz (Mt q z) c₀ c₁ c₂ c₃
 aed: ∀ z:K,f.H^3∣ugz (Mt q z) c₀ c₁ c₂ c₃+
  as9 (Mt q z) R T*(f.Y0+C (z^q)*f.Y1)^4+
  f.H*aEr (Mt q z) U V W*(f.Y0+C (z^q)*f.Y1)^2
 rd:R.natDegree<=382597
 td:T.natDegree<=382597
 ud:U.natDegree<=382597
 vd:V.natDegree<=382597
 wd:W.natDegree<=382597
 c0d:c₀.natDegree<=4576897
 c1d:c₁.natDegree<=4576897
 c2d:c₂.natDegree<=4576897
 c3d:c₃.natDegree<=4576897
 c0f:c₀.natDegree<=2479745+f.H.natDegree
 c1f:c₁.natDegree<=2479745+f.H.natDegree
 c2f:c₂.natDegree<=2479745+f.H.natDegree
 c3f:c₃.natDegree<=2479745+f.H.natDegree
lemma fqL (x a b H R T U V W:K[X]):
  as9 (x^2) R T*(a+x*b)^4+H*aEr (x^2) U V W*(a+x*b)^2 =
  ugz (x^2) (R*a^4+H*U*a^2) (T*a^4+H*(U*b^2+V*a^2))
   (R*b^4+H*(V*b^2+W*a^2)) (T*b^4+H*W*b^2):=by
 rw[show (a+x*b)^4=((a+x*b)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
 unfold as9 aEr ugz
 ring
variable {f} {R T U V W:K[X]} {lin:Prop}
lemma bAn.pack (s:bAn f lin R T U V W) (A:q=1\/q=2) (hs:100000000<=S.card):
  Nonempty (cek f lin):=by
 obtain⟨r,t,u,v,w,l,pr⟩:=ehm s (by omega)
 obtain⟨J,sub,sz,hh⟩:=l.many A hs pr
 choose! h ha hb using hh
 have hn (z:K) (k:z∈J):h z≠0:=by
  have e:=f.an z (sub k)
  rw[ha z k] at e
  exact left_ne_zero_of_mul e
 have F (z:K) (k:z∈J):(h z).natDegree<=f.H.natDegree-1714555:=by
  have e:(f.a z).natDegree<=f.H.natDegree-1714555:=by have:=f.support z (sub k);omega
  rw[ha z k,mul_comm (h z)] at e
  exact u0o (l.active z (sub k)) e
 have fit (z:K) (k:z∈J):
   f.H^3∣f.c z+h z*ugz (Mt q z)
    (r*f.Y0^4+f.H*u*f.Y0^2) (t*f.Y0^4+f.H*(u*f.Y1^2+v*f.Y0^2))
    (r*f.Y1^4+f.H*(v*f.Y1^2+w*f.Y0^2)) (t*f.Y1^4+f.H*w*f.Y1^2):=by
  unfold Mt
  rw[<-fqL]
  have e:=f.fit z (sub k)
  rw[ha z k,hb z k] at e
  unfold Mt at e
  convert e using 1
  ring
 obtain⟨g,a,b,c,d,tk,L,lj,ln,cp⟩:=lNb A sub (by omega) hn F fit
 have Q:=tk.1
 have p:4<=L.card:=by omega
 have o: ∀z∈L,∃j:K[X],f.a z=j*as9 (Mt q z) (g*r) (g*t) /\
   f.b z=j*aEr (Mt q z) (g*u) (g*v) (g*w)/\f.c z=j*ugz (Mt q z) a b c d:=by
  intro z k
  obtain⟨i,hi,ci⟩:=cp z k
  refine⟨i,?_,?_,ci⟩
  ·rw[ha z (lj k),hi];unfold as9;ring
  ·rw[hb z (lj k),hi];unfold aEr;ring
 have E (z:K) (k:z∈L):
   (ugz (Mt q z) (g*r) (g*t) 0 0).natDegree<=382597 /\
   (ugz (Mt q z) (g*u) (g*v) (g*w) 0).natDegree<=382597 /\
   (ugz (Mt q z) a b c d).natDegree<=4576897 /\
   (ugz (Mt q z) a b c d).natDegree<=2479745+f.H.natDegree:=by
  obtain⟨i,x,y,z'⟩:=o z k
  have m:=sub (lj k)
  have D:=f.an z m
  have M:=f.ad z m
  have N:=f.bd z m
  have O:=f.cd z m
  have B:=f.cf z m
  rw[x] at D M
  rw[y] at N
  rw[z'] at O B
  have G:=left_ne_zero_of_mul D
  refine⟨?_,?_,u0o G O,u0o G B⟩
  ·simpa only[ugz,as9,mul_zero,add_zero] using u0o G M
  ·simpa only[ugz,aEr,mul_zero,add_zero] using u0o G N
 obtain⟨ra,ta,_⟩:=uwj A p (fun z k=>(E z k).1)
 obtain⟨ua,va,wa,_⟩:=uwj A p (fun z k=>(E z k).2.1)
 obtain⟨ad,bd,cd,dd⟩:=uwj A p (fun z k=>(E z k).2.2.1)
 obtain⟨af,bf,cf,df⟩:=uwj A p (fun z k=>(E z k).2.2.2)
 refine⟨g*r,g*t,g*u,g*v,g*w,a,b,c,d,L,lj.trans sub,by omega,?_,?_,?_,o,?_,
  ra,ta,ua,va,wa,ad,bd,cd,dd,af,bf,cf,df⟩
 ·intro j;obtain⟨e₁,e₂⟩:=l.low j
  rw[e₁,e₂,mul_zero];exact⟨rfl,rfl⟩
 ·intro j;obtain⟨e₁,e₂⟩:=l.high j
  refine⟨by rw[e₁,mul_zero],?_⟩
  have P:bgF (g*r) (g*t) (g*u) (g*v) (g*w)=g^3*bgF r t u v w:=by unfold bgF;ring
  rw[P];exact mul_ne_zero (pow_ne_zero _ Q) e₂
 ·intro z k
  obtain⟨j,e,_⟩:=o z k
  have n:=f.an z (sub (lj k))
  rw[e] at n
  exact right_ne_zero_of_mul n
 ·intro z
  have m:=tk.2.2.2.2.2.2 (C (z^q)^2)
  rw[<-fqL] at m
  unfold Mt
  convert m using 1
  unfold as9 aEr
  ring
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
section
noncomputable def row (z:K):Fin 4->K[X]:=
 ![f.a z,C (z^q)^4*f.a z,f.b z,C (z^q)^2*f.b z]
private lemma cam (A:Matrix (Fin 4) (Fin 4) K[X]) (i:Fin 4) (r:Fin 4->K[X]):
  (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
lemma iCF (g: ¬f.aAR) (A:Matrix (Fin 4) (Fin 4) K[X])
  (a:A.det≠0) (i:Fin 4): ∃ z∈S,(A.updateRow i (f.row z)).det≠0:=by
 let L:=A.transpose.adjugate i
 have c:L 0≠0\/L 1≠0\/L 2≠0\/L 3≠0:=by
  by_contra! h
  apply a
  have e:=cam A i (A i)
  rw[Matrix.updateRow_eq_self] at e
  rw[e]
  change L ⬝ᵥ A i=0
  simp[dotProduct,Fin.sum_univ_four,h]
 by_contra! h
 apply g
 refine⟨L 0,L 1,L 2,L 3,c,?_⟩
 intro z d
 have e:=h z d
 rw[cam] at e
 change L ⬝ᵥ f.row z=0 at e
 simp[dotProduct,Fin.sum_univ_four,row,-map_pow] at e
 linear_combination e-f.b z*(L 2+C (z^q)^2*L 3)*CharTwo.two_eq_zero (R:=K[X])
lemma cpd (d: ¬f.aAR):
  ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0/\∀ i,∃ z∈S,A i=f.row z:=by
 have a (m:ℕ) (hm:m<=4):
   ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0 /\
    ∀ i:Fin 4,i.val< m -> ∃ z∈S,A i=f.row z:=by
  induction m with
  | zero=>exact⟨1,by rw[Matrix.det_one];exact one_ne_zero,fun i b=>by omega⟩
  | succ m ih=>
   obtain⟨A,an,QZ⟩:=ih (by omega)
   let j:Fin 4:=⟨m,hm⟩
   obtain⟨z,hz,n⟩:=f.iCF d A an j
   refine⟨_,n,?_⟩
   intro i b
   by_cases h:i=j
   ·subst i
    exact⟨z,hz,Matrix.updateRow_self⟩
   ·have c:i.val< m:=by
     have:i.val≠m:=fun e=>h (Fin.ext e)
     omega
    obtain⟨y,hy,e⟩:=QZ i c
    exact⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
 obtain⟨A,n,e⟩:=a 4 le_rfl
 exact⟨A,n,fun i=>e i i.isLt⟩
end
section
lemma a2b (A:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4->ℕ)
  (a: ∀ i j,(A i j).natDegree<=k j):
  A.det.natDegree<=∑ j,k j:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 exact(natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _=>a (σ i) i)
lemma uAsg (h:ℕ) (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4->K[X])
  (a: ∀ i j,(A i j).natDegree<=382597)
  (b: ∀ i,(B i).natDegree<=2479745+h):
  A.det.natDegree<=1530388/\∀ j,(A.cramer B j).natDegree<=3627536+h:=by
 constructor
 ·exact(a2b A (fun _=>382597) a).trans (by decide)
 intro j
 rw[Matrix.cramer_apply]
 apply(a2b _ (fun i=>if i=j then 2479745+h else 382597) ?_).trans
 ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
 intro i l
 by_cases e:l=j
 ·subst l
  rw[ite_eq_left rfl,Matrix.updateCol_self]
  exact b i
 rw[ite_eq_right e,Matrix.updateCol_ne e]
 exact a i l
lemma epO (z:K) (b:z∈S) (i:Fin 4):
  (f.row z i).natDegree<=382597:=by
 have a (n:ℕ) {p:K[X]} (d:p.natDegree<=382597):
   (C (z^q)^n*p).natDegree<=382597:=by
  apply natDegree_mul_le.trans
  rw[<-map_pow,natDegree_C,zero_add]
  exact d
 fin_cases i
 ·exact f.ad z b
 ·exact a 4 (f.ad z b)
 ·exact f.bd z b
 ·exact a 2 (f.bd z b)
noncomputable def target:Fin 4->K[X]:= ![f.Y0^4,f.Y1^4,f.H*f.Y0^2,f.H*f.Y1^2]
lemma iYC (z:K) (a:z∈S):
  f.H^3∣f.c z+f.row z ⬝ᵥ f.target:=by
 have e:=f.fit z a
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
 convert e using 1
 simp[row,target,dotProduct,Fin.sum_univ_four]
 ring
lemma mlB (z:K) (a:z∈S):
  f.H^3*f.roots52^2∣f.c z+f.row z ⬝ᵥ f.target:=by
 have e:=f.fit67 z a
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
 convert e using 1
 simp[row,target,dotProduct,Fin.sum_univ_four]
 ring
lemma iyE (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4->K[X])
  (h: ∀ i,f.H^3∣B i+A i ⬝ᵥ f.target):
  ∀ j,f.H^3∣A.cramer B j+A.det*f.target j:=by
 have a:A.cramer B+A.det • f.target=A.adjugate *ᵥ (B+A *ᵥ f.target):=by
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,
   Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 intro j
 change f.H^3∣(A.cramer B+A.det • f.target) j
 rw[a]
 change f.H^3∣∑ i,A.adjugate j i*(B i+A i ⬝ᵥ f.target)
 apply Finset.dvd_sum
 intro i _
 exact dvd_mul_of_dvd_right (h i) _
end
section
noncomputable def recv:Fin 2->K[X]:= ![f.Y0,f.Y1]
structure TD where
 D:K[X]
 dn:D≠0
 dd:D.natDegree<=1530388
 detSupport78:D.natDegree+4194304<=1530388+2*f.H.natDegree
 U:Fin 2->K[X]
 V:Fin 2->K[X]
 u:Fin 2->K[X]
 v:Fin 2->K[X]
 ud: ∀ i,(U i).natDegree<=3627536
 vd: ∀ i,(V i).natDegree<=5724688
 sharpU: ∀ i,(U i).natDegree+4194304<=3627536+2*f.H.natDegree
 sharpV: ∀ i,(V i).natDegree<=3627536+f.H.natDegree
 ui: ∀ i,U i=D*(f.recv i)^2+f.H^2*u i
 vi: ∀ i,V i=D*(f.recv i)^4+f.H^3*v i
private lemma gzw (p D y:K[X]) (h:f.H^3∣p+D*y^4):
  ∃ v,p=D*y^4+f.H^3*v:=by
 obtain⟨v,e⟩:=h
 exact⟨v,by rw[<-e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]⟩
private lemma gzu (p D y:K[X]) (h:f.H^3∣p+D*(f.H*y^2))
  (d:p.natDegree+4194304<=3627536+3*f.H.natDegree):
  ∃ U u,U=D*y^2+f.H^2*u/\U.natDegree+4194304<=3627536+2*f.H.natDegree /\
   f.H*U=p/\p+D*(f.H*y^2)=f.H^3*u:=by
 obtain⟨u,e⟩:=h
 let U:=D*y^2+f.H^2*u
 have E:f.H*U=p:=by
  unfold U
  linear_combination -e+D*f.H*y^2*CharTwo.two_eq_zero (R:=K[X])
 refine⟨U,u,rfl,?_,E,e⟩
 have b:=f.hd
 by_cases n:U=0
 ·rw[n,natDegree_zero];omega
 rw[<-E,natDegree_mul f.hn n] at d
 omega
private lemma hHX (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4->K) (d:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (B:Fin 4->K[X]) (g:∀i,f.H^3*f.roots52^2∣B i+A i ⬝ᵥ f.target)
  (j:Fin 4) (p:j=2\/j=3) (u:K[X]) (o:A.cramer B j+A.det*f.target j=f.H^3*u):
  f.roots52^6∣u:=by
 let b:=B+A *ᵥ f.target
 have l:A.cramer b=A.cramer B+A.det • f.target:=by
  unfold b
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have h (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact(f.rootRows52 _ (d i)).1
 have k (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (d i)).1 (C ((z i)^q)^4)
 have m (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact(f.rootRows52 _ (d i)).2.1
 have n (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (d i)).2.1 (C ((z i)^q)^2)
 have c:f.H^3*f.roots52^6∣A.cramer b j:=by
  rw[Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four]
  have a (i:Fin 4):f.H^3*f.roots52^2∣b i:=g i
  rcases p with rfl|rfl
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠2),
     Matrix.updateCol_ne (by decide:(1:Fin 4)≠2),Matrix.updateCol_self,
     Matrix.updateCol_ne (by decide:(3:Fin 4)≠2),
     show f.H^3*f.roots52^6=f.roots52*f.roots52*(f.H^3*f.roots52^2)*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (h _) (k _)) (a _)) (n _)
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠3),
     Matrix.updateCol_ne (by decide:(1:Fin 4)≠3),
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠3),Matrix.updateCol_self,
     show f.H^3*f.roots52^6=f.roots52*f.roots52*f.roots52^2*(f.H^3*f.roots52^2) by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (h _) (k _)) (m _)) (a _)
 rw[l] at c
 change f.H^3*f.roots52^6∣A.cramer B j+A.det*f.target j at c
 rw[o] at c
 obtain⟨q,hq⟩:=c
 rw[mul_assoc] at hq
 exact⟨q,mul_left_cancel₀ (pow_ne_zero 3 f.hn) hq⟩
private lemma hHY (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4->K) (d:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (B:Fin 4->K[X]) (g:∀i,f.H^3∣B i+A i ⬝ᵥ f.target)
  (j:Fin 4) (p:j=0\/j=1) (u:K[X]) (o:A.cramer B j+A.det*f.target j=f.H^3*u):
  f.roots52^5∣u:=by
 let b:=B+A *ᵥ f.target
 have l:A.cramer b=A.cramer B+A.det • f.target:=by
  unfold b
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have m (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact(f.rootRows52 _ (d i)).1
 have n (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (d i)).1 (C ((z i)^q)^4)
 have h (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact(f.rootRows52 _ (d i)).2.1
 have k (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (d i)).2.1 (C ((z i)^q)^2)
 have c:f.H^3*f.roots52^5∣A.cramer b j:=by
  rw[Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four]
  have a (i:Fin 4):f.H^3∣b i:=g i
  rcases p with rfl|rfl
  ·rw[Matrix.updateCol_self,Matrix.updateCol_ne (by decide:(1:Fin 4)≠0),
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠0),Matrix.updateCol_ne (by decide:(3:Fin 4)≠0),
     show f.H^3*f.roots52^5=f.H^3*f.roots52*f.roots52^2*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (a _) (n _)) (h _)) (k _)
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠1),Matrix.updateCol_self,
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠1),Matrix.updateCol_ne (by decide:(3:Fin 4)≠1),
     show f.H^3*f.roots52^5=f.roots52*f.H^3*f.roots52^2*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (m _) (a _)) (h _)) (k _)
 rw[l] at c
 change f.H^3*f.roots52^5∣A.cramer B j+A.det*f.target j at c
 rw[o] at c
 obtain⟨q,hq⟩:=c
 rw[mul_assoc] at hq
 exact⟨q,mul_left_cancel₀ (pow_ne_zero 3 f.hn) hq⟩
private lemma lvp (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4->K) (a:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (bd:∀ i j,(A i j).natDegree<=382597)
  (b:∀ i j,j=0\/j=1->(A i j).natDegree<=f.H.natDegree-1714555):
  f.roots52^6∣A.det:=by
 have c (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact(f.rootRows52 _ (a i)).1
 have d (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (a i)).1 (C ((z i)^q)^4)
 have g (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact(f.rootRows52 _ (a i)).2.1
 have h (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (a i)).2.1 (C ((z i)^q)^2)
 rw[Matrix.det_apply',show f.roots52^6=f.roots52*f.roots52*f.roots52^2*f.roots52^2 by ring]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[Fin.prod_univ_four]
 exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (c _) (d _)) (g _)) (h _)
private lemma hIA (A:Matrix (Fin 4) (Fin 4) K[X]) (r s:ℕ)
  (bd:∀ i j,(A i j).natDegree<=s)
  (a:∀ i j,j=0\/j=1->(A i j).natDegree<=r):
  A.det.natDegree<=r+r+s+s:=by
 have w:∀ i j,(A i j).natDegree<=(![r,r,s,s]:Fin 4->ℕ) j:=by
  intro i j
  fin_cases j
  ·exact a _ _ (.inl rfl)
  ·exact a _ _ (.inr rfl)
  ·exact bd _ _
  ·exact bd _ _
 have h:=a2b A _ w
 simpa [Fin.sum_univ_four] using h
lemma hU8 (A:Matrix (Fin 4) (Fin 4) K[X])
  (bd:∀ i j,(A i j).natDegree<=382597)
  (a:∀ i j,j=0\/j=1->(A i j).natDegree<=f.H.natDegree-1714555):
  A.det.natDegree+4194304<=1530388+2*f.H.natDegree:=by
 have b:=hIA A _ _ bd a
 have hd:=f.hd
 omega
private lemma lvr (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4->K) (d:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (bd:∀ i j,(A i j).natDegree<=382597)
  (g:∀ i j,j=0\/j=1->(A i j).natDegree<=f.H.natDegree-1714555):
  A.det.natDegree+4194304<=4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree:=by
 have w:∀ i j,(A i j).natDegree<=(min 329778 (319555+21*f.roots52.natDegree/100))+f.roots52.natDegree:=by
  intro i j
  obtain⟨_,_,a,b⟩:=f.rootRows52 _ (d i)
  rw[e i]
  fin_cases j
  ·exact a
  ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact a)
  ·exact b
  ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact b)
 have c (i j:Fin 4) (u:j=0\/j=1):(A i j).natDegree<=
   (min 329778 (319555+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree-2097152:=by
  have h:=(f.support53 _ (d i))
  rw[e i]
  rcases u with rfl|rfl
  ·change (f.a (z i)).natDegree<=_;omega
  change (C ((z i)^q)^4*f.a (z i)).natDegree<=_
  apply natDegree_mul_le.trans
  rw[<-map_pow,natDegree_C,zero_add]
  omega
 have b:=hIA A _ _ w c
 have:=f.hd
 omega
structure TD.bgS {S:Finset K} {q:ℕ} {f:ubr S q} (s:f.TD):Prop where
 triple52:f.roots52^6∣s.D
 narrow52:s.D.natDegree+4194304<=1530388+2*f.H.natDegree
 local52:s.D.natDegree+4194304<=4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree
 vroot64:∀i,f.roots52^5∣s.v i
 uroot53:∀i,f.roots52^6∣s.u i
 udeg53:∀i,(s.U i).natDegree+4194304<=2097148+4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree
 vdeg60:∀i,(s.V i).natDegree<=2097148+4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+f.H.natDegree
lemma jcn (J: ¬f.aAR):∃s:f.TD,s.bgS:=by
 obtain⟨A,an,rows⟩:=f.cpd J
 choose z hz e using rows
 let B:Fin 4->K[X]:=fun i=>f.c (z i)
 have u: ∀ i j,(A i j).natDegree<=382597:=by
  intro i j
  rw[e i]
  exact f.epO _ (hz i) _
 have t: ∀ i,f.H^3∣B i+A i ⬝ᵥ f.target:=by
  intro i
  rw[e i]
  exact f.iYC _ (hz i)
 have g:∀i,f.H^3*f.roots52^2∣B i+A i ⬝ᵥ f.target:=by
  intro i
  rw[e i]
  exact f.mlB _ (hz i)
 have n (i j:Fin 4) (low:j=0\/j=1):
   (A i j).natDegree<=f.H.natDegree-1714555:=by
  have G:=f.support (z i) (hz i)
  rw[e i]
  rcases low with rfl|rfl
  ·change (f.a (z i)).natDegree<=_
   omega
  ·change (C ((z i)^q)^4*f.a (z i)).natDegree<=_
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
   omega
 have D (j:Fin 4) (hi:j=2\/j=3):
   (A.cramer B j).natDegree+4194304<=3627536+3*f.H.natDegree:=by
  let d:Fin 4->ℕ:=fun l=>if l=j then 2479745+f.H.natDegree
   else if l=0\/l=1 then f.H.natDegree-1714555 else 382597
  have x (i l:Fin 4):((A.updateCol j B) i l).natDegree<=d l:=by
   by_cases k:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact(f.cf _ (hz i)).trans (by simp[d])
   rw[Matrix.updateCol_ne k]
   dsimp only[d]
   rw[ite_eq_right k]
   split
   ·exact n _ _ (by assumption)
   ·exact u _ _
  rw[Matrix.cramer_apply]
  have v:=a2b _ d x
  have hd:=f.hd
  rcases hi with rfl|rfl<;>simp[d,Fin.sum_univ_four] at v<;>omega
 have p (j:Fin 4) (hi:j=2\/j=3) (U:K[X]) (k:f.H*U=A.cramer B j):
   U.natDegree+4194304<=2097148+4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree:=by
  let m:=(min 329778 (319555+21*f.roots52.natDegree/100))+f.roots52.natDegree
  let d:Fin 4->ℕ:=fun l=>if l=j then 2097148+(min 329778 (319555+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree
   else if l=0\/l=1 then f.H.natDegree+m-2097152 else m
  have x (i l:Fin 4):((A.updateCol j B) i l).natDegree<=d l:=by
   by_cases k:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact(f.cf60 _ (hz i)).trans (by simp[d])
   rw[Matrix.updateCol_ne k,e i]
   have y:(f.a (z i)).natDegree<=f.H.natDegree+m-2097152:=by
    have:=f.support53 _ (hz i)
    unfold m
    omega
   have w:(f.b (z i)).natDegree<=m:=(f.rootRows52 _ (hz i)).2.2.2
   dsimp only[d]
   rw[ite_eq_right k]
   fin_cases l<;>simp[row,-map_pow]
   ·exact y
   ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact y)
   ·exact w
   ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact w)
  have hd:=f.hd
  by_cases E:U=0
  ·rw[E,natDegree_zero];omega
  rw[Matrix.cramer_apply] at k
  have v:=a2b _ d x
  rw[<-k,natDegree_mul f.hn E] at v
  rcases hi with rfl|rfl<;>simp[d,m,Fin.sum_univ_four] at v<;>omega
 have r (j:Fin 4):(A.cramer B j).natDegree<=2097148+4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+f.H.natDegree:=by
  rw[Matrix.cramer_apply]
  apply(a2b _ (fun i=>if i=j then 2097148+(min 329778 (319555+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree else (min 329778 (319555+21*f.roots52.natDegree/100))+f.roots52.natDegree) ?_).trans
  ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
  intro i l
  by_cases k:l=j
  ·subst l
   rw[ite_eq_left rfl,Matrix.updateCol_self]
   exact f.cf60 _ (hz i)
  rw[ite_eq_right k,Matrix.updateCol_ne k,e i]
  have a:=(f.rootRows52 _ (hz i)).2.2.1
  have b:=(f.rootRows52 _ (hz i)).2.2.2
  fin_cases l<;>simp[row,-map_pow]
  ·exact a
  ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact a)
  ·exact b
  ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact b)
 have h:=uAsg f.H.natDegree A B u (fun i=>f.cf _ (hz i))
 have o:=f.iyE A B t
 obtain⟨v0,vh0⟩:=f.gzw _ _ f.Y0 (o 0)
 obtain⟨v1,vh1⟩:=f.gzw _ _ f.Y1 (o 1)
 obtain⟨U0,u0,uh0,ud0,ue0,coord0⟩:=f.gzu _ _ f.Y0 (o 2) (D 2 (.inl rfl))
 obtain⟨U1,u1,uh1,ud1,ue1,coord1⟩:=f.gzu _ _ f.Y1 (o 3) (D 3 (.inr rfl))
 have v:=And.intro (f.lvp A z hz e u n)
  (And.intro (f.hU8 A u n) (f.lvr A z hz e u n))
 refine⟨⟨A.det,an,h.1,v.2.1,![U0,U1],![A.cramer B 0,A.cramer B 1],![u0,u1],![v0,v1],?_,?_,?_,?_,?_,?_⟩ ,⟨v.1,v.2.1,v.2.2,?_,?_,?_,?_⟩⟩
 ·intro i
  have hu:=f.hu
  fin_cases i
  ·change U0.natDegree<=3627536;omega
  ·change U1.natDegree<=3627536;omega
 ·intro i;fin_cases i
  ·exact(h.2 0).trans (Nat.add_le_add_left f.hu _)
  ·exact(h.2 1).trans (Nat.add_le_add_left f.hu _)
 ·intro i;fin_cases i
  ·exact ud0
  ·exact ud1
 ·intro i;fin_cases i
  ·exact h.2 0
  ·exact h.2 1
 ·intro i;fin_cases i
  ·exact uh0
  ·exact uh1
 ·intro i;fin_cases i
  ·exact vh0
  ·exact vh1
 ·intro i;fin_cases i
  ·apply f.hHY A z hz e B t 0 (.inl rfl) v0
   change A.cramer B 0+A.det*f.Y0^4=f.H^3*v0
   rw[vh0,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  ·apply f.hHY A z hz e B t 1 (.inr rfl) v1
   change A.cramer B 1+A.det*f.Y1^4=f.H^3*v1
   rw[vh1,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
 ·intro i;fin_cases i
  ·exact f.hHX A z hz e B g 2 (.inl rfl) u0 coord0
  ·exact f.hHX A z hz e B g 3 (.inr rfl) u1 coord1
 ·intro i;fin_cases i
  ·exact p 2 (.inl rfl) U0 ue0
  ·exact p 3 (.inr rfl) U1 ue1
 ·intro i;fin_cases i
  ·exact r 0
  ·exact r 1
end
noncomputable section
namespace TD
variable {f} (s:f.TD)
section
def part (A:Fin 2->K[X]) (t:K[X]):=A 0+t*A 1
lemma bO1 {A:Fin 2->K[X]} {n:ℕ} (d: ∀ i,(A i).natDegree<=n)
  (z:K) (k:ℕ):(part A (C z^k)).natDegree<=n:=by
 refine(natDegree_add_le _ _).trans (max_le (d 0) (natDegree_mul_le.trans ?_))
 rw[<-map_pow,natDegree_C,zero_add]
 exact d 1
lemma dIb (x:K[X]):
  part s.U (x^2)=s.D*(f.Y0+x*f.Y1)^2+f.H^2*part s.u (x^2):=by
 rw[part,s.ui,s.ui,add_pow_char _ _ 2]
 simp[recv,part]
 ring
lemma eDv (x:K[X]):
  part s.V (x^4)=s.D*(f.Y0+x*f.Y1)^4+f.H^3*part s.v (x^4):=by
 rw[part,s.vi,s.vi,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 simp[recv,part]
 ring
lemma bQt (z:K) (j:z∈S):
  f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)=s.D*f.c z /\
  s.D∣f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2):=by
 obtain⟨J,fit⟩:=f.fit z j
 let R:=f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)
 let r:=f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2)
 have e:R+s.D*f.c z=f.H^3*(r+s.D*J):=by
  unfold R r
  rw[s.dIb,s.eDv]
  linear_combination s.D*fit
 have E:r+s.D*J=0:=by
  by_contra n
  have d:=congrArg natDegree e
  rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
  have g:(f.a z).natDegree<=f.H.natDegree-1714555:=by have:=f.support z j;omega
  have h (i:Fin 2):(s.U i).natDegree<=3627536+2*f.H.natDegree-4194304:=by have:=s.sharpU i;omega
  have l:=s.detSupport78
  have k:=f.hd
  have m:R.natDegree<3*f.H.natDegree:=by
   refine lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le_max
    (natDegree_mul_le.trans (Nat.add_le_add g (bO1 s.sharpV (z^q) 4)))
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add (le_refl f.H.natDegree) (f.bd _ j))) (bO1 h (z^q) 2))))) (max_lt (by omega) (by omega))
  have o:(R+s.D*f.c z).natDegree<3*f.H.natDegree:=by
   refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt m (lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add (le_refl s.D.natDegree) (f.cf z j))) ?_))
   omega
  have:=f.hd
  have:=f.hu
  omega
 rw[E,mul_zero] at e
 constructor
 ·change R=s.D*f.c z
  linear_combination e-s.D*f.c z*CharTwo.two_eq_zero (R:=K[X])
 ·change s.D∣r
  exact⟨J,by linear_combination E-s.D*J*CharTwo.two_eq_zero (R:=K[X])⟩
end
section
def W (i:Fin 2):=f.H*(s.u i)^2+s.D*s.v i
def T (i:Fin 2):=(s.D*s.u i).derivative
lemma cjp (i:Fin 2):
  f.H^3*s.W i=(s.U i)^2+s.D*s.V i:=by
 rw[W,s.ui,s.vi,add_pow_char _ _ 2]
 linear_combination -s.D^2*(f.recv i)^4*CharTwo.two_eq_zero (R:=K[X])
lemma cjo (i:Fin 2):
  f.H^2*s.T i=(s.D*s.U i).derivative:=by
 rw[s.ui,show s.D*(s.D*(f.recv i)^2+f.H^2*s.u i)=
   (s.D*f.recv i)^2+f.H^2*(s.D*s.u i) by ring,derivative_add,RA,
   derivative_mul,RA,zero_mul,zero_add,zero_add]
 rfl
lemma f7g (i:Fin 2):(s.T i).derivative=0:=ukK _
lemma uAow (a:s.bgS) (i:Fin 2):(s.W i).natDegree<=8*(min 329778 (319555+21*f.roots52.natDegree/100))+8*f.roots52.natDegree-2097156:=by
 by_cases n:s.W i=0
 ·simp[n]
 have d:=congrArg natDegree (s.cjp i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have c:=a.udeg53 i
 have g:=f.hu
 have e:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have:=a.vdeg60 i
 have:=a.local52
 omega
lemma giN (i:Fin 2) (n:s.T i≠0):
  (s.T i).natDegree+566769<=s.D.natDegree:=by
 have d:=congrArg natDegree (s.cjo i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have a:=s.sharpU i
 have c:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
lemma u9s (a:s.bgS) (i:Fin 2) (n:s.T i≠0):
  (s.T i).natDegree+2097157<=s.D.natDegree+4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree:=by
 have d:=congrArg natDegree (s.cjo i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have c:=a.udeg53 i
 have e:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
lemma fw4 (a:s.bgS) (i:Fin 2):f.roots52^12∣s.T i:=by
 have b:(f.roots52^12).derivative=0:=by
  rw[show (12:ℕ)=6*2 from rfl,pow_mul,RA]
 have v:f.roots52^12∣s.D*s.u i:=by
  rw[show f.roots52^12=f.roots52^6*f.roots52^6 by ring]
  exact mul_dvd_mul a.triple52 (a.uroot53 i)
 obtain⟨p,e⟩:=v
 rw[T,e,derivative_mul,b,zero_mul,zero_add]
 exact dvd_mul_right _ _
lemma mku (a:s.bgS) (i j:Fin 2):
  s.W i*(s.T j)^2=s.W j*(s.T i)^2 \/
   ∃r:K[X],r≠0/\s.W i*(s.T j)^2+s.W j*(s.T i)^2=s.D*r /\
    f.roots52^29∣r/\EuclideanDomain.gcd s.D (s.D.derivative^2)*f.roots52^17∣r /\
    r.natDegree+6291470<=20*(319555+21*f.roots52.natDegree/100)+20*f.roots52.natDegree /\
    r.natDegree+6291470<=s.D.natDegree+16*(319555+21*f.roots52.natDegree/100)+16*f.roots52.natDegree /\
    f.roots52.natDegree<=20757:=by
 by_cases B:s.W i*(s.T j)^2=s.W j*(s.T i)^2
 ·exact Or.inl B
 right
 have c:s.W i*(s.T j)^2+s.W j*(s.T i)^2≠0:=by
  intro S
  apply B
  exact(eq_neg_of_add_eq_zero_left S).trans (CharTwo.neg_eq _)
 let V:=s.v i*(s.T j)^2+s.v j*(s.T i)^2+
  f.H*s.D*((s.u i)^2*(s.u j).derivative^2+(s.u j)^2*(s.u i).derivative^2)
 have q:s.W i*(s.T j)^2+s.W j*(s.T i)^2=s.D*V:=by
  unfold V W T
  rw[derivative_mul,derivative_mul,add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination f.H*(s.u i)^2*(s.u j)^2*s.D.derivative^2*CharTwo.two_eq_zero (R:=K[X])
 have Q (k:Fin 2):f.roots52^24∣(s.T k)^2:=by
  rw[show (24:ℕ)=12*2 from rfl,pow_mul]
  exact pow_dvd_pow_of_dvd (s.fw4 a k) 2
 have g (k l:Fin 2):f.roots52^24∣(s.u k)^2*(s.u l).derivative^2:=by
  obtain⟨p,hp⟩:=a.uroot53 k
  obtain⟨q,hq⟩:=a.uroot53 l
  have t:(f.roots52^6).derivative=0:=by
   rw[show (6:ℕ)=3*2 from rfl,pow_mul,RA]
  rw[hp,hq,derivative_mul,t,zero_mul,zero_add]
  exact⟨p^2*q.derivative^2,by ring⟩
 have o (k l:Fin 2):f.roots52^29∣s.v k*(s.T l)^2:=by
  rw[show f.roots52^29=f.roots52^5*f.roots52^24 by ring]
  exact mul_dvd_mul (a.vroot64 k) (Q l)
 have J:f.roots52^29∣V:=by
  unfold V
  apply dvd_add (dvd_add (o i j) (o j i))
  rw[show f.roots52^29=f.roots52^5*f.roots52^24 by ring]
  exact mul_dvd_mul (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:(5:ℕ)<=6)).trans a.triple52) _) (dvd_add (g i j) (g j i))
 have z:V≠0:=right_ne_zero_of_mul (q ▸ c:s.D*V≠0)
 let G:=EuclideanDomain.gcd s.D (s.D.derivative^2)
 have C:G∣s.D:=EuclideanDomain.gcd_dvd_left _ _
 have M (k:Fin 2):G*f.roots52^12∣(s.T k)^2:=by
  obtain⟨p,hp⟩:=a.uroot53 k
  have t:(f.roots52^6).derivative=0:=by
   rw[show (6:ℕ)=3*2 by decide,pow_mul,RA]
  rw[T,derivative_mul,hp,derivative_mul,t,zero_mul,zero_add,add_pow_char _ _ 2,mul_pow,mul_pow s.D]
  have E (P:K[X]):f.roots52^12∣(f.roots52^6*P)^2:=by
   rw[mul_pow,<-pow_mul]
   exact dvd_mul_right _ _
  exact dvd_add (mul_dvd_mul (EuclideanDomain.gcd_dvd_right _ _) (E p)) (mul_dvd_mul (dvd_pow C (by decide)) (E _))
 have N:G*f.roots52^17∣V:=by
  have L (k l:Fin 2):G*f.roots52^17∣s.v k*(s.T l)^2:=by
   rw[mul_comm (s.v k),show G*f.roots52^17=G*f.roots52^12*f.roots52^5 by ring]
   exact mul_dvd_mul (M l) (a.vroot64 k)
  have h:f.roots52^17∣f.roots52^24:=pow_dvd_pow _ (by decide)
  exact dvd_add (dvd_add (L i j) (L j i))
   (mul_dvd_mul (dvd_mul_of_dvd_right C _) (h.trans (dvd_add (g i j) (g j i))))
 refine⟨V,z,q,J,N,?_⟩
 let u:=f.roots52.natDegree
 let m:=min 329778 (319555+21*u/100)+u
 have b (x y:Fin 2) (n:s.W x*(s.T y)^2≠0):
    (s.W x*(s.T y)^2).natDegree+6291470<=2*s.D.natDegree+16*m:=by
   have O:s.T y≠0:=by intro e;apply n;simp[e]
   have d:=natDegree_mul_le (p:=s.W x) (q:=(s.T y)^2)
   rw[natDegree_pow] at d
   have:=s.u9s a y O
   have:=s.uAow a x
   unfold m u
   omega
 have d:(s.D*V).natDegree+6291470<=2*s.D.natDegree+16*m:=by
  rw[<-q]
  by_cases e:s.W i*(s.T j)^2=0
  ·rw[e,zero_add] at c ⊢
   exact b _ _ c
  by_cases A:s.W j*(s.T i)^2=0
  ·rw[A,add_zero] at c ⊢
   exact b _ _ c
  have:=b i j e
  have:=b j i A
  have:=natDegree_add_le (s.W i*(s.T j)^2) (s.W j*(s.T i)^2)
  omega
 rw[natDegree_mul s.dn z] at d
 have w:=natDegree_le_of_dvd J z
 rw[natDegree_pow] at w
 have F:=a.local52
 have U:=f.hu
 unfold m u at d
 omega
end
end TD
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthMatrixJets47
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200
private lemma hyV {D G R S A B:K[X]}
 (h:D∣R+A) (k:D∣S+B) (g:D∣G*R) (l:D∣G*S):
 D^2∣G*(R*S-A*B):=by
 obtain⟨x,hx⟩:=h
 obtain⟨y,hy⟩:=k
 obtain⟨u,hu⟩:=g
 obtain⟨v,hv⟩:=l
 refine⟨x*v+y*u-G*x*y,?_⟩
 linear_combination -G*B*hx-G*(D*x-R)*hy+D*y*hu+D*x*hv
private lemma lqY {D G L M R S a b c d k l m n U i j x y:K[X]}
 (h:D∣L*(i*j)+a*b*U*k) (t:D∣M*(x*y)+c*d*U*l)
 (p:D∣R*(i*x)+a*c*U*m) (q:D∣S*(j*y)+b*d*U*n)
 (g:D∣G*L) (f:D∣G*M) (u:D∣G*R) (v:D∣G*S)
 (z:IsCoprime D i) (C:IsCoprime D j) (E:IsCoprime D x) (H:IsCoprime D y):
 D^2∣G*(L*M*(m*n)-R*S*(k*l)):=by
 have o {A B:K[X]} (e:D∣G*A):D∣G*(A*B):=by
  rw[<-mul_assoc]
  exact dvd_mul_of_dvd_left e _
 have w:=(z.mul_right C).mul_right (E.mul_right H)
 apply w.pow_left.dvd_of_dvd_mul_right
 obtain⟨r,er⟩:=hyV h t (o g) (o f)
 obtain⟨s,es⟩:=hyV p q (o u) (o v)
 refine⟨r*(m*n)-s*(k*l),?_⟩
 linear_combination (m*n)*er-(k*l)*es
private lemma i9o {D G c L M R S a b:K[X]} (d:D≠0) (e:G≠0) (f:Squarefree G)
 (base:D^2∣G*(L*M*a-R*S*b)) (l:D*c^9∣G*L) (m:D*c^9∣G*M) (r:D*c^9∣G*R) (s:D*c^9∣G*S):
 D^2*c^17∣G*(L*M*a-R*S*b):=by
 have ext:D^2*c^18∣G*(G*(L*M*a-R*S*b)):=by
  rw[show D^2*c^18=D*c^9*(D*c^9) by ring,
    show G*(G*(L*M*a-R*S*b))=G*L*(G*M)*a-G*R*(G*S)*b by ring]
  exact dvd_sub (dvd_mul_of_dvd_left (mul_dvd_mul l m) _) (dvd_mul_of_dvd_left (mul_dvd_mul r s) _)
 obtain⟨q,eq⟩:=base
 rw[eq,mul_left_comm G] at ext
 obtain⟨u,hu⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 2 d)).mp ext
 have g:G∣c*u:=by
  apply(f.dvd_pow_iff_dvd (by decide:(18:ℕ)≠0)).mp
  rw[mul_pow]
  exact(show G∣c^18*u by rw[<-hu];exact dvd_mul_right _ _).trans
   (mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
 obtain⟨y,hy⟩:=g
 have h:q=c^17*y:=by
  apply mul_left_cancel₀ e
  calc
   _=c^18*u:=hu
   _=c^17*(c*u):=by ring
   _=G*(c^17*y):=by rw[hy];ring
 rw[eq,h,<-mul_assoc]
 exact dvd_mul_right _ _
lemma lRb {F D G L M R S a b c d k l m n U i j x y:K[X]}
 (h:D∣L*(i*j)+a*b*U*k) (t:D∣M*(x*y)+c*d*U*l)
 (p:D∣R*(i*x)+a*c*U*m) (q:D∣S*(j*y)+b*d*U*n)
 (g:D∣G*L) (f:D∣G*M) (u:D∣G*R) (v:D∣G*S)
 (Q:IsCoprime D i) (T:IsCoprime D j) (V:IsCoprime D x) (W:IsCoprime D y)
 (e:D≠0) (H:F≠0) (s:G≠0) (P:Squarefree G)
 (J:D*F^9∣G*L) (N:D*F^9∣G*M) (O:D*F^9∣G*R) (w:D*F^9∣G*S)
 (dg:G.natDegree<=229642)
 (dl:L.natDegree+2097157<=D.natDegree+6*(319555+21*F.natDegree/100+F.natDegree))
 (dm:M.natDegree+2097157<=D.natDegree+6*(319555+21*F.natDegree/100+F.natDegree))
 (dr:R.natDegree+2097157<=D.natDegree+6*(319555+21*F.natDegree/100+F.natDegree))
 (ds:S.natDegree+2097157<=D.natDegree+6*(319555+21*F.natDegree/100+F.natDegree))
 (dk:k.natDegree=0) (C:l.natDegree=0) (E:m.natDegree=0) (dn:n.natDegree=0):
 L*M*(m*n)=R*S*(k*l):=by
 have B:=lqY h t p q g f u v Q T V W
 by_contra r
 have o:=i9o e s P B J N O w
 have z:=natDegree_le_of_dvd o (mul_ne_zero s (sub_ne_zero.mpr r))
 rw[natDegree_mul (pow_ne_zero 2 e) (pow_ne_zero 17 H),natDegree_pow,natDegree_pow,natDegree_mul s (sub_ne_zero.mpr r)] at z
 have ab:=natDegree_mul_le (p:=L) (q:=M)
 have ac:=natDegree_mul_le (p:=R) (q:=S)
 have mn:=natDegree_mul_le (p:=m) (q:=n)
 have kl:=natDegree_mul_le (p:=k) (q:=l)
 have lm:=natDegree_mul_le (p:=L*M) (q:=m*n)
 have rs:=natDegree_mul_le (p:=R*S) (q:=k*l)
 have A:=natDegree_sub_le (L*M*(m*n)) (R*S*(k*l))
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
lemma l8m {a b A B D u v w U g r t z y j f:K[X]}
 (C:j=(D*u).derivative) (x:f=(D*U).derivative)
 (o:D∣a*(v+z^2*w)+b*u) (l:D∣A*(v+y^2*w)+B*U)
 (G:j=g*(r+z*t)) (E:f=g*(r+y*t)):
 D∣(b*A*f+B*a*j)*((r+z*t)*(r+y*t))+
   a*A*(D.derivative*(v*t^2+w*r^2))*(z^2+y^2):=by
 obtain⟨p,pa⟩:=o
 obtain⟨q,pA⟩:=l
 have h {a b m n T p:K[X]} (e:T=(D*m).derivative) (d:a*n+b*m=D*p):
    b*T+a*D.derivative*n=D*(b*m.derivative+D.derivative*p):=by
  rw[e,derivative_mul]
  linear_combination D.derivative*d
 have s:=h C pa
 have S:=h x pA
 have c:j*(r+y*t)=f*(r+z*t):=by rw[G,E];ring
 have k:(v+z^2*w)*(r+y*t)^2+(v+y^2*w)*(r+z*t)^2=(v*t^2+w*r^2)*(z^2+y^2):=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination (v*r^2+w*z^2*y^2*t^2)*CharTwo.two_eq_zero (R:=K[X])
 refine⟨A*(r+y*t)^2*(b*u.derivative+D.derivative*p)+a*(r+z*t)^2*(B*U.derivative+D.derivative*q),?_⟩
 linear_combination A*(r+y*t)^2*s+a*(r+z*t)^2*S+(B*a*(r+z*t)-b*A*(r+y*t))*c-a*A*D.derivative*k
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
private lemma mgq {q:ℕ} (h:q=1\/q=2) {S:Finset K} (o:5<=S.card)
  {M a b c d e:K[X]}
  (f:∀z∈S,M∣ugz (Mt q z) a b c d+(Mt q z)^4*e):
  M∣b/\M∣d:=by
 obtain⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 let x:=Mt q i
 have k:4<=(S.erase i).card:=by rw[Finset.card_erase_of_mem hi];omega
 have w:∀z∈S.erase i,M∣ugz (Mt q z) (b+x*c+x^2*d+x^3*e) (c+x*d+x^2*e) (d+x*e) e:=by
  intro z l
  obtain⟨n,m⟩:=Finset.mem_erase.mp l
  apply(uoh h n).dvd_mul_left.mp
  convert dvd_sub (f z m) (f i hi) using 1
  unfold ugz x
  ring
 obtain⟨b0,c0,d0,e0⟩:=u4A h k w
 have g:M∣d:=(dvd_add_left (dvd_mul_of_dvd_right e0 x)).mp d0
 have j:M∣c:=(dvd_add_left (dvd_mul_of_dvd_right g x)).mp ((dvd_add_left (dvd_mul_of_dvd_right e0 _)).mp c0)
 exact⟨(dvd_add_left (dvd_mul_of_dvd_right j x)).mp ((dvd_add_left (dvd_mul_of_dvd_right g _)).mp
  ((dvd_add_left (dvd_mul_of_dvd_right e0 _)).mp b0)),g⟩
lemma jRJ {q:ℕ} (c:q=1\/q=2) {S:Finset K} (d:5<=S.card)
  {M r t u w v j E B F G:K[X]}
  (h:∀z∈S,M∣(r+Mt q z*t)*(u+Mt q z*w)*(E+(Mt q z)^2*B)+
    (v+(Mt q z)^2*j)*(F+(Mt q z)^2*G)):
  ∀x:K[X],M∣(r*w+t*u)*(E+x^2*B):=by
 have f:∀z∈S,M∣ugz (Mt q z) (r*u*E+v*F) ((r*w+t*u)*E)
   (t*w*E+r*u*B+v*G+j*F) ((r*w+t*u)*B)+(Mt q z)^4*(t*w*B+j*G):=by
  intro z e
  convert h z e using 1
  unfold ugz
  ring
 obtain⟨a,b⟩:=mgq c d f
 intro x
 rw[mul_add,mul_left_comm _ (x^2)]
 exact dvd_add a (dvd_mul_of_dvd_right b _)
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
noncomputable def aqt (r t:K[X]) (q:ℕ) (i:K):=r+Mt q i*t
noncomputable def aCV (q:ℕ) (i j:K):=(Mt q i)^2+(Mt q j)^2
noncomputable def uoR (a b:K->K[X]) (r t:K[X]) (q:ℕ) (i j:K):=
 b i*a j*aqt r t q j+b j*a i*aqt r t q i
lemma fqS {q:ℕ} (a:q=1\/q=2) {i j:K} (e:i≠j):IsUnit (aCV q i j):=by
 have h:=(uoh a e).pow 2
 rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2] at h
 exact h
private lemma jjv {M x u v r a b A B C₀ f:K[X]} (c:IsCoprime M a)
 (d:M∣a*v+b*u) (h:(b*A+B*a*r)*x=(b*C₀+f*a*r)):
 M∣r*u*(B*x-f)+v*(C₀-A*x):=by
 apply c.dvd_of_dvd_mul_left
 obtain⟨m,e⟩:=d
 refine⟨m*(C₀-A*x),?_⟩
 linear_combination u*h+(C₀-A*x)*e
lemma mgK {q:ℕ} (n:q=1\/q=2) {S:Finset K} (N:5<=S.card)
 {a b:K->K[X]} {r t u w v j M:K[X]}
 (H:∀z∈S,IsCoprime M (a z))
 (rows:∀z∈S,M∣a z*(v+(Mt q z)^2*j)+b z*aqt u w q z)
 (i k l:K) (O:i≠k) (P:i≠l)
 (C:IsCoprime M (b i)) (D:IsCoprime M (uoR a b r t q k l))
 (e:∀z∈S,uoR a b r t q z i*uoR a b r t q k l*(aCV q z k*aCV q i l)=
   uoR a b r t q z k*uoR a b r t q i l*(aCV q z i*aCV q k l)):
 M∣r*w+t*u:=by
 let h:=uoR a b r t q k l*aCV q i l
 let g:=uoR a b r t q i l*aCV q k l
 let A:=a i*aqt r t q i
 let B:=a k*aqt r t q k
 let E:=b i*h*(Mt q k)^2-b k*g*(Mt q i)^2
 let c:=b i*h-b k*g
 let F:=B*g*(Mt q i)^2-A*h*(Mt q k)^2
 let G:=B*g-A*h
 have f:∀z∈S,M∣aqt r t q z*aqt u w q z*(E+(Mt q z)^2*c)+
   (v+(Mt q z)^2*j)*(F+(Mt q z)^2*G):=by
  intro z o
  have p:(b z*A+b i*a z*aqt r t q z)*(h*aCV q z k)=
    b z*(B*(g*aCV q z i))+b k*(g*aCV q z i)*a z*aqt r t q z:=by
   have L:=e z o
   unfold h g A B uoR at *
   linear_combination L
  have d:=jjv (H z o) (rows z o) p
  convert d using 1
  unfold E c F G aCV
  ring
 have s:=jRJ (M:=M) (r:=r) (t:=t) (u:=u) (w:=w) (v:=v) (j:=j)
   (E:=E) (B:=c) (F:=F) (G:=G) n N f (Mt q i)
 have J:E+(Mt q i)^2*c=b i*h*aCV q i k:=by
  unfold E c aCV
  linear_combination -(b k*g*(Mt q i)^2)*CharTwo.two_eq_zero (R:=K[X])
 rw[J] at s
 have m {x:K[X]} (h:IsUnit x):IsCoprime M x:=by
  obtain⟨y,hy⟩:=h.exists_right_inv
  exact⟨0,y,by rw[zero_mul,zero_add,mul_comm,hy]⟩
 exact((C.mul_right (D.mul_right (m (fqS n P)))).mul_right (m (fqS n O))).dvd_of_dvd_mul_right s
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
lemma l6L {D p:K[X]} {e:ℕ} (E:p^(e+1)∣D)
 {q:ℕ} (V:q=1\/q=2) {S:Finset K} (hs:5<=S.card)
 {a b:K->K[X]} {r t u w v j H:K[X]}
 (J:Prime p)
 (L:∀z∈S,¬p∣a z)
 (rows:∀z∈S,D∣a z*(v+(Mt q z)^2*j)+b z*aqt u w q z)
 (raw:D∣D.derivative*(r*w+t*u))
 (B:H*(r*w+t*u)^2+D*(v*t^2+j*r^2)=0)
 (s:∀z∈S,∀i∈S,∀k∈S,∀l∈S,
  uoR a b r t q z i*uoR a b r t q k l*(aCV q z k*aCV q i l)=
   uoR a b r t q z k*uoR a b r t q i l*(aCV q z i*aCV q k l)):
 p^(e+1)∣D.derivative*(v*t^2+j*r^2):=by
 by_contra f
 have pw:p^e∣D.derivative:=by simpa using pow_sub_one_dvd_derivative_of_pow_dvd E
 have W:p∣D:=(dvd_pow_self p (by omega:e+1≠0)).trans E
 have A:¬p∣v*t^2+j*r^2:=fun z=>f (by rw[pow_succ];exact mul_dvd_mul pw z)
 have O:p∣r*w+t*u:=by
  by_contra hn
  have F:IsCoprime (p^(e+1)) (r*w+t*u):=(J.irreducible.coprime_iff_not_dvd.mpr hn).pow_left
  exact f (dvd_mul_of_dvd_left (F.dvd_of_dvd_mul_right (E.trans raw)) _)
 have o (i:K) (hi:i∈S) (k:K) (hk:k∈S) (ne:i≠k):
    ¬p∣uoR a b r t q i k:=by
  intro N
  let x:=Mt q i
  let y:=Mt q k
  have G:p∣aqt u w q k*aqt r t q i+aqt u w q i*aqt r t q k:=by
   obtain⟨m,hm⟩:=O
   refine⟨m*(x+y),?_⟩
   unfold aqt
   change (u+y*w)*(r+x*t)+(u+x*w)*(r+y*t)=_
   linear_combination (x+y)*hm+(u*r+x*y*w*t)*CharTwo.two_eq_zero (R:=K[X])
  have P:p∣b i*aqt u w q i*(aqt r t q k)^2*a k+
    b k*aqt u w q k*(aqt r t q i)^2*a i:=by
   obtain⟨d,de⟩:=N
   obtain⟨m,me⟩:=G
   unfold uoR at de
   refine⟨d*aqt u w q i*aqt r t q k+m*b k*a i*aqt r t q i,?_⟩
   linear_combination aqt u w q i*aqt r t q k*de+b k*a i*aqt r t q i*me-
      (b k*a i*aqt r t q i*aqt u w q i*aqt r t q k)*CharTwo.two_eq_zero (R:=K[X])
  have U:p∣a i*a k*((v+x^2*j)*(aqt r t q k)^2+(v+y^2*j)*(aqt r t q i)^2):=by
   obtain⟨d,de⟩:=W.trans (rows i hi)
   obtain⟨g,ge⟩:=W.trans (rows k hk)
   obtain⟨m,me⟩:=P
   refine⟨d*a k*(aqt r t q k)^2+g*a i*(aqt r t q i)^2-m,?_⟩
   unfold x y
   linear_combination a k*(aqt r t q k)^2*de+a i*(aqt r t q i)^2*ge-me
  have eq:(v+x^2*j)*(aqt r t q k)^2+(v+y^2*j)*(aqt r t q i)^2=
      aCV q i k*(v*t^2+j*r^2):=by
   unfold aqt aCV
   rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
   unfold x y
   linear_combination (v*r^2+j*(Mt q i)^2*(Mt q k)^2*t^2)*CharTwo.two_eq_zero (R:=K[X])
  rw[eq] at U
  exact A ((fqS V ne).dvd_mul_left.mp ((J.dvd_or_dvd U).resolve_left
   (fun d=>(J.dvd_or_dvd d).elim (L i hi) (L k hk))))
 obtain⟨i,hi,bi⟩:∃i∈S,¬p∣b i:=by
  by_contra! h
  obtain⟨i,hi⟩:=Finset.card_pos.mp (by omega:0<S.card)
  have c:=Finset.card_erase_of_mem hi
  obtain⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
  obtain⟨n,m⟩:=Finset.mem_erase.mp hk
  exact o k m i hi n (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h k m) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h i hi) _) _))
 have c:=Finset.card_erase_of_mem hi
 obtain⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have d:=Finset.card_erase_of_mem hk
 obtain⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase k).card)
 obtain⟨ki,ks⟩:=Finset.mem_erase.mp hk
 obtain⟨lk,ml⟩:=Finset.mem_erase.mp hl
 obtain⟨li,ls⟩:=Finset.mem_erase.mp ml
 have M {y:K[X]} (n:¬p∣y):IsCoprime (p^(e+1)) y:=(J.irreducible.coprime_iff_not_dvd.mpr n).pow_left
 have dd:=mgK V hs (fun z C=>M (L z C)) (fun z C=>E.trans (rows z C))
    i k l ki.symm li.symm (M bi) (M (o k ks l ls lk.symm)) (fun z C=>s z C i hi k ks l ls)
 have Q (x:K[X]):(x^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm,CharTwo.add_self_eq_zero]
 have T:=congrArg derivative B
 rw[derivative_add,derivative_mul,Q,mul_zero,add_zero,derivative_mul,derivative_zero] at T
 apply f
 rw[show D.derivative*(v*t^2+j*r^2)=-(H.derivative*(r*w+t*u)^2+D*(v*t^2+j*r^2).derivative) by linear_combination T]
 exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right (dvd_pow dd (by decide)) _) (dvd_mul_of_dvd_left E _))
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 180000
set_option maxRecDepth 6400
lemma hO8 (S:Finset K) (a:K->K[X]) (D:K[X]) (o:D≠0):
 ∃ U⊆S,S.card<=U.card+4*D.natDegree /\
  ∀p:K[X],Prime p->p∣D->∀z∈U,¬p∣a z->5<=(S.filter fun i=>¬p∣a i).card:=by
 by_cases h:IsUnit D
 ·refine⟨S,Finset.Subset.rfl,by omega,?_⟩
  intro p f g
  exact False.elim (f.not_dvd_one (g.trans (h.dvd)))
 obtain⟨w,hw,c,dc⟩:=WfDvdMonoid.exists_irreducible_factor h o
 have l:c≠0:=by intro n;apply o;rw[dc,n,mul_zero]
 have d:D.natDegree=w.natDegree+c.natDegree:=by rw[dc,natDegree_mul hw.ne_zero l]
 have v:0<w.natDegree:=hw.natDegree_pos
 have y:c.natDegree<D.natDegree:=by omega
 obtain⟨T,ts,sz,pr⟩:=hO8 S a c l
 let b:=S.filter fun i=>¬w∣a i
 let E:=if b.card<5 then b else ∅
 have card:E.card<=4:=by unfold E;split_ifs<;>first | omega | simp
 refine⟨T\E,(Finset.sdiff_subset).trans ts,?_,?_⟩
 ·have:=Finset.card_le_card_sdiff_add_card (s:=T) (t:=E)
  omega
 intro p f g z r n
 obtain⟨m,k⟩:=Finset.mem_sdiff.mp r
 rw[dc] at g
 rcases f.dvd_or_dvd g with j|u
 ·have x:w∣p:=((f.irreducible.dvd_symm hw j))
  have q:b=(S.filter fun i=>¬p∣a i):=by
   ext i
   simp only[b,Finset.mem_filter]
   exact and_congr_right' (not_congr ⟨j.trans,x.trans⟩)
  rw[<-q]
  by_contra! h
  apply k
  rw[show E=b by simp[E,h]]
  exact Finset.mem_filter.mpr ⟨ts m,fun e=>n (j.trans e)⟩
 ·exact pr p f u z m n
termination_by D.natDegree
lemma eiD {D:K[X]} (x:D≠0) {q:ℕ} (E:q=1\/q=2)
 {S:Finset K} {a b:K->K[X]} {r t u w v j H:K[X]}
 (rows:∀z∈S,D∣a z*(v+(Mt q z)^2*j)+b z*aqt u w q z)
 (raw:D∣D.derivative*(r*w+t*u))
 (g:H*(r*w+t*u)^2+D*(v*t^2+j*r^2)=0)
 (d:∀z∈S,∀i∈S,∀k∈S,∀l∈S,
  uoR a b r t q z i*uoR a b r t q k l*(aCV q z k*aCV q i l)=
   uoR a b r t q z k*uoR a b r t q i l*(aCV q z i*aCV q k l))
 {z y:K} {L:K[X]} (N:IsCoprime D (aqt r t q z)) (O:IsCoprime D (aqt r t q y))
 (J:∀p:K[X],Prime p->p∣D->¬p∣a z->5<=(S.filter fun i=>¬p∣a i).card)
 (o:D∣L*(aqt r t q z*aqt r t q y)+a z*a y*(D.derivative*(v*t^2+j*r^2))*aCV q z y):
 D∣L:=by
 apply(N.mul_right O).dvd_of_dvd_mul_right
 apply(dvd_add_left _).mp o
 apply dvd_mul_of_dvd_left
 apply(UniqueFactorizationMonoid.dvd_iff_emultiplicity_le x).mpr
 intro p s
 apply ENat.forall_natCast_le_iff_le.mp
 intro n
 rw[<-pow_dvd_iff_le_emultiplicity,<-pow_dvd_iff_le_emultiplicity]
 intro m
 cases n with
 | zero=>simp
 | succ e=>
  by_cases f:p∣a z
  ·have h:p^e∣D.derivative:=by simpa using pow_sub_one_dvd_derivative_of_pow_dvd m
   rw[pow_succ']
   exact mul_dvd_mul (dvd_mul_of_dvd_left f _) (dvd_mul_of_dvd_left h _)
  have M:=J p s ((dvd_pow_self p (by omega:e+1≠0)).trans m) f
  have c:=Finset.filter_subset (fun i=>¬p∣a i) S
  apply dvd_mul_of_dvd_right
  exact l6L m E M s (fun _ h=>(Finset.mem_filter.mp h).2) (fun i h=>rows i (c h)) raw g
   (fun z G i A k B l C=>d z (c G) i (c A) k (c B) l (c C))
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
def ukr (A:P₂) (d:ℕ):Prop:=∀n,(A.coeff n).natDegree<=d
lemma ukr.add {A B:P₂} {d:ℕ} (a:ukr A d) (b:ukr B d):ukr (A+B) d:=by
 intro n
 rw[coeff_add]
 exact(natDegree_add_le _ _).trans (max_le (a _) (b _))
lemma ukr.mul {A B:P₂} {d e:ℕ} (a:ukr A d) (b:ukr B e):ukr (A*B) (d+e):=by
 intro n
 rw[coeff_mul]
 exact natDegree_sum_le_of_forall_le _ _ (fun i _=>natDegree_mul_le.trans (Nat.add_le_add (a _) (b _)))
lemma ukr.const {a:P₁} {d:ℕ} (h:a.natDegree<=d):ukr (C a) d:=by
 intro n
 rw[coeff_C]
 split_ifs<;>simp_all
lemma ukr.bWF {A:P₂} {d:ℕ} (a:ukr A d) (k:ℕ):ukr (A*X^k) d:=by
 intro n
 by_cases h:k<=n
 ·obtain⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
  rw[add_comm,coeff_mul_X_pow]
  exact a _
 rw[coeff_mul_X_pow' (A) k n]
 simp[h]
lemma ukr.diff {A:P₂} {d:ℕ} (a:ukr A d):ukr A.derivative d:=by
 intro n
 rw[coeff_derivative]
 have g:(↑(n+1):P₁).natDegree=0:=by simp
 exact natDegree_mul_le.trans (by simpa using a (n+1))
lemma ukr.reduce {A:P₂} {d:ℕ} (a:ukr A d) {k:ℕ} (h:k≠0):
 ukr (contract k A) d:=by
 intro n
 rw[coeff_contract h]
 exact a _
lemma ukr.vanish {A:P₂} {d:ℕ} (a:ukr A d) {D:P₁}
 (h:C D∣A) (e:d<D.natDegree):A=0:=by
 apply Polynomial.ext
 intro n
 rw[coeff_zero]
 by_contra b
 exact(not_lt_of_ge (natDegree_le_of_dvd ((C_dvd_iff_dvd_coeff _ _).mp h n) b)) ((a n).trans_lt e)
lemma hO1 {r t:P₁} (_cop:IsCoprime r t) (g:t≠0)
 {A:P₂} {m:ℕ} (d:ukr A m) (n:A≠0) (h:C t*X+C r∣A):
 r.natDegree<=m/\t.natDegree<=m:=by
 obtain⟨B,b⟩:=h
 have f:B≠0:=by intro j;apply n;rw[b,j,mul_zero]
 have a:A.leadingCoeff.natDegree<=m:=d _
 have c:A.trailingCoeff.natDegree<=m:=d _
 have k:(C t*X+C r).leadingCoeff=t:=by
  rw[leadingCoeff,natDegree_add_C,natDegree_mul (C_ne_zero.mpr g) X_ne_zero]
  simp
 rw[b,leadingCoeff_mul,k] at a
 refine⟨?_,(natDegree_le_of_dvd (dvd_mul_right _ _) (mul_ne_zero g (mt leadingCoeff_eq_zero.mp f))).trans a⟩
 by_cases e:r=0
 ·simp[e]
 have l:(C t*X+C r).trailingCoeff=r:=by
  rw[trailingCoeff_eq_coeff_zero (by simpa using e)]
  simp
 rw[b,trailingCoeff_mul,l] at c
 exact(natDegree_le_of_dvd (dvd_mul_right _ _) (mul_ne_zero e (mt trailingCoeff_eq_zero.mp f))).trans c
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
lemma lkf {A B:P₂} {D d e u v:P₁} {m h:ℕ}
 (a:ukr A m) (b:ukr B m) (du:u.natDegree<=h) (j:v.natDegree<=h)
 (n:2*m+h<D.natDegree)
 (g:C D∣A*(C d+X^2*C e)+B*(C v*X+C u)):
 A*B*C v+(A*B.derivative-A.derivative*B)*(C v*X+C u)=0:=by
 have l:ukr (C v*X+C u) h:=by
  exact(show ukr (C v*X) h by simpa using (ukr.const j).bWF 1).add (.const du)
 have c:ukr (A*B.derivative-A.derivative*B) (m+m):=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  exact(a.mul b.diff).add (a.diff.mul b)
 apply((a.mul b).mul (.const j) |>.add (c.mul l)).vanish (D:=D) _ (by omega)
 obtain⟨R,f⟩:=g
 have k:=congrArg derivative f
 have zero:derivative (X^2:P₂)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative X),CharTwo.add_self_eq_zero]
 rw[derivative_add,derivative_mul,derivative_add,derivative_C,derivative_mul,zero,derivative_C,
   zero_mul,mul_zero,zero_add,zero_add,mul_zero,add_zero,derivative_mul,derivative_add,
   derivative_mul,derivative_C,derivative_X,derivative_C,zero_mul,mul_one,zero_add,add_zero,
   derivative_mul,derivative_C,zero_mul,zero_add] at k
 refine⟨A*R.derivative-A.derivative*R,?_⟩
 linear_combination A*k-A.derivative*f
lemma lu2 {A B:P₂} {r t g:P₁} {m:ℕ} (o:g≠0) (e:t≠0)
 (c:IsCoprime r t) (a:ukr A m) (b:ukr B m) (k:A≠0) (l:B≠0)
 (f:A*B*C (g*t)+(A*B.derivative-A.derivative*B)*(C (g*t)*X+C (g*r))=0):
 r.natDegree<=m/\t.natDegree<=m:=by
 have j:=irreducible_C_mul_X_add_C e c.symm.isRelPrime
 have p:C g≠0:=C_ne_zero.mpr o
 have n:C t*X+C r∣A*B*C t:=by
  refine⟨-(A*B.derivative-A.derivative*B),?_⟩
  apply mul_left_cancel₀ p
  rw[map_mul,map_mul] at f
  linear_combination f
 have q:¬C t*X+C r∣C t:=by
  intro h
  have d:=natDegree_le_of_dvd h (C_ne_zero.mpr e)
  rw[natDegree_add_C,natDegree_mul (C_ne_zero.mpr e) X_ne_zero,natDegree_C,natDegree_X] at d
  omega
 rcases j.prime.dvd_or_dvd ((j.prime.dvd_or_dvd n).resolve_right q) with h|h
 ·exact hO1 c e a k h
 ·exact hO1 c e b l h
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
private lemma hJY {A:P₂} (n:A≠0) {k:ℕ} (b:k≠0):
 ∃ j:ℕ,contract k (A*X^j)≠0:=by
 let j:=A.natDegree*(k-1)
 refine⟨j,?_⟩
 intro h
 have w:=congrArg (fun z:P₂=>z.coeff A.natDegree) h
 have a:A.natDegree*k=A.natDegree+j:=by
  unfold j
  conv=>lhs;rw[show k=1+(k-1) by omega,Nat.mul_add,Nat.mul_one]
 rw[coeff_contract b,a,coeff_mul_X_pow,coeff_zero] at w
 exact(mt leadingCoeff_eq_zero.mp n) w
private lemma lOn {A B:P₂} {m k:ℕ} (a:ukr A m) (b:ukr B m) (d:A≠0) (e:B≠0) (c:k≠0):
 ∃w:P₂,ukr (A*w) m/\ukr (B*w) m/\contract k (A*w)≠0/\contract k (B*w)≠0:=by
 obtain⟨i,hi⟩:=hJY d c
 obtain⟨j,hj⟩:=hJY e c
 by_cases h:contract k (B*X^i)=0
 ·by_cases u:contract k (A*X^j)=0
  ·refine⟨X^i+X^j,?_,?_,?_,?_⟩
   ·rw[mul_add];exact(a.bWF i).add (a.bWF j)
   ·rw[mul_add];exact(b.bWF i).add (b.bWF j)
   ·rw[mul_add,contract_add c,u,add_zero];exact hi
   ·rw[mul_add,contract_add c,h,zero_add];exact hj
  exact⟨X^j,a.bWF j,b.bWF j,u,hj⟩
 exact⟨X^i,a.bWF i,b.bWF i,hi,h⟩
lemma lLe {A B:P₂} {D d e u v r t g:P₁} {m h k:ℕ}
 (a:ukr A m) (b:ukr B m) (l:A≠0) (n:B≠0) (c:k≠0)
 (du:u.natDegree<=h) (o:v.natDegree<=h) (s:2*m+h<D.natDegree)
 (q:g≠0) (x:t≠0) (f:IsCoprime r t) (y:u=g*r) (E:v=g*t)
 (j:C D∣A*(C d+(X^k)^2*C e)+B*(C v*X^k+C u)):
 r.natDegree<=m/\t.natDegree<=m:=by
 obtain⟨w,wa,wb,na,nb⟩:=lOn a b l n c
 have p:C D∣contract k (A*w)*(C d+X^2*C e)+contract k (B*w)*(C v*X+C u):=by
  obtain⟨R,eq⟩:=j
  refine⟨contract k (R*w),?_⟩
  have h:=(congrArg (contract k) (show
    A*w*expand P₁ k (C d+X^2*C e)+B*w*expand P₁ k (C v*X+C u)=R*w*expand P₁ k (C D) from by
     simp only[map_add,map_mul,map_pow,expand_X,expand_C]
     linear_combination w*eq))
  rw[contract_add c,contract_mul_expand c,contract_mul_expand c,contract_mul_expand c,mul_comm (contract k (R*w))] at h
  exact h
 have z:=lkf (wa.reduce c) (wb.reduce c) du o s p
 rw[y,E] at z
 exact lu2 q x f (wa.reduce c) (wb.reduce c) na nb z
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 300000
set_option maxRecDepth 6200
noncomputable section
def a9y (T:Finset K) (a:K->P₁):P₂:=
 ∑z∈T,(Lagrange.basis T id z).map C*C (a z)
lemma hOu (T:Finset K) (a:K->P₁):
 (a9y T a).natDegree<=T.card-1:=by
 unfold a9y
 apply natDegree_sum_le_of_forall_le
 intro z b
 apply natDegree_mul_le.trans
 rw[natDegree_C,add_zero]
 exact natDegree_map_le.trans ((Lagrange.natDegree_basis Function.injective_id.injOn b).le)
lemma l9q {T:Finset K} {a:K->P₁} {d:ℕ} (b:∀z∈T,(a z).natDegree<=d):
 ukr (a9y T a) d:=by
 intro j
 rw[a9y,finsetSum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro z c
 rw[coeff_mul_C,coeff_map]
 exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact b _ c)
lemma hOv (T:Finset K) (a:K->P₁) (x:K):
 (a9y T a).eval (C x)=∑ z∈T,C ((Lagrange.basis T id z).eval x)*a z:=by
 simp only[a9y,eval_finsetSum,eval_mul,eval_map,eval₂_at_apply,eval_C]
lemma l9p {T:Finset K} {A:P₂} {D:P₁} (a:A.natDegree<T.card)
 (val:∀z∈T,D∣A.eval (C z)):C D∣A:=by
 let J:=fun x:K=>A.eval (C x)
 have b:A=a9y T J:=by
  apply eq_of_natDegree_lt_card_of_eval_eq A _ (f:=fun z:T=>C z.val)
    (fun _ _ h=>Subtype.ext (C_injective h))
  ·intro z
   rw[hOv,Finset.sum_eq_single_of_mem z.val z.property]
   ·have e:=Lagrange.eval_basis_self (v:=id) Function.injective_id.injOn z.property
    simp only[id_eq] at e
    rw[e,map_one,one_mul]
   ·intro w d n
    have e:=Lagrange.eval_basis_of_ne (v:=id) n z.property
    simp only[id_eq] at e
    rw[e,map_zero,zero_mul]
  rw[Fintype.card_coe]
  have:=hOu T J
  omega
 rw[b,a9y]
 apply Finset.dvd_sum
 exact fun z c=>dvd_mul_of_dvd_right (_root_.map_dvd C (val _ c)) _
def ueG (S:Finset K) (m:ℕ) (u:K->K[X]):Prop:=
 ∀ n:ℕ,∃ p:K[X],p.natDegree<=m/\∀z∈S,(u z).coeff n=p.eval z
namespace ueG
variable {u v:K->K[X]} {i j:ℕ}
lemma fuy {S:Finset K} (e:ueG S i u) {T:Finset K} (c:T⊆S) (b:i< T.card)
  (t:K) (d:t∈S):
  u t = ∑ z∈T,C ((Lagrange.basis T id z).eval t)*(u z):=by
 apply Polynomial.ext
 intro n
 obtain⟨p,pd,pe⟩:=e n
 have a:=Lagrange.eq_interpolate (s:=T) (v:=id) (f:=p)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast pd.trans_lt b))
 have h:=congrArg (fun p:K[X]=>p.eval t) a
 simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id_eq] at h
 simp only[finsetSum_coeff,coeff_C_mul,pe t d]
 rw[h]
 exact Finset.sum_congr rfl fun z g=>by rw[pe z (c g),mul_comm]
end ueG
lemma fus {S:Finset K} (d:85<=S.card) {a:K->P₁} {H:P₁} (c:H≠0)
  (j:ueG S 84 (fun z=>H*a z)) {m:ℕ} (bd:∀z∈S,(a z).natDegree<=m) (g:∀z∈S,a z≠0):
 ∃A:P₂,A≠0/\ukr A m/\A.natDegree<=84/\∀z∈S,A.eval (C z)=a z:=by
 obtain⟨T,ts,tc⟩:=Finset.exists_subset_card_eq d
 have f:∀z∈S,(a9y T a).eval (C z)=a z:=by
  intro z b
  apply mul_left_cancel₀ c
  rw[hOv,Finset.mul_sum]
  refine Eq.trans ?_ (j.fuy ts (by omega) z b).symm
  exact Finset.sum_congr rfl fun w k=>by ring
 have h:=hOu T a
 refine⟨a9y T a,?_,l9q (fun _ b=>bd _ (ts b)),by omega,f⟩
 obtain⟨z,b⟩:=Finset.card_pos.mp (by omega:0<S.card)
 intro e
 have:=f z b
 rw[e,eval_zero] at this
 exact g z b this.symm
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
lemma lSF {D R g F:P₁} (k:EuclideanDomain.gcd D (D.derivative^2)*F^17∣R)
 (r:F^6∣D) (o:g^2*F^11∣D*R) (j:R≠0) (l:D≠0) (m:g≠0):2*g.natDegree+28*F.natDegree<=2*R.natDegree:=by
 have p:EuclideanDomain.gcd D (D.derivative^2)∣R:=dvd_of_mul_right_dvd k
 have d:F≠0:=by intro h;rw[h,zero_pow (by decide:(17:ℕ)≠0),mul_zero] at k;exact j (zero_dvd_iff.mp k)
 let i:=algebraMap K (AlgebraicClosure K)
 let S:=(g.map i).roots.toFinset∪(F.map i).roots.toFinset
 have a (x:AlgebraicClosure K):2*v4 i x g+28*v4 i x F<=2*v4 i x R:=by
  have add:=agM i x j k
  have n:=ne_zero_of_dvd_ne_zero j p
  rw[Kh i x n (pow_ne_zero _ d),Qg i x d] at add
  have t:=FM i x F
  have u:=FM i x (EuclideanDomain.gcd D (D.derivative^2))
  have b:=agM i x (mul_ne_zero l j) o
  rw[Kh i x (pow_ne_zero _ m) (pow_ne_zero _ d),Qg i x m,Qg i x d,Kh i x l j] at b
  have v:=FM i x R
  have c:=agM i x l r
  rw[Qg i x d] at c
  by_cases y:v4 i x D<=1
  ·omega
  have f:GF i x (D.derivative^2) (v4 i x D):=
    ((a4 i x D).deriv.pow 2).weaken (by norm_num;omega)
  have e:GF i x (EuclideanDomain.gcd D (D.derivative^2)) (v4 i x D):=by
   rw[EuclideanDomain.gcd_eq_gcd_ab]
   exact((a4 i x D).mul (PY i x _)).weaken (by omega) |>.add
     ((f.mul (PY i x _)).weaken (by omega))
  have w:=e n
  omega
 have q:=Finset.sum_le_sum (s:=S) (fun x _=>a x)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum,am7 i g S Finset.subset_union_left,am7 i F S Finset.subset_union_right] at q
 have:=ajY i R S
 omega
lemma fwc (d t m w r g x y u v:ℕ)
 (e:d<=4*m)
 (cap:m<=319555+21*t/100+t)
 (f:t<=20757) (j:t<=m)
 (n:29*t<=r)
 (c:r+6291470<=d+16*(319555+21*t/100)+16*t)
 (a:w<=8*m-2097156)
 (b:2*g+28*t<=2*r)
 (EV:d+r<=w+2*max x y)
 (h:x<=g+u) (dy:y<=g+v)
 (k:x<=d+4*m-2097157) (l:y<=d+4*m-2097157):
  2*m+max x y<d/\m-t<max u v:=by
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 270000
set_option maxRecDepth 6200
noncomputable section
private lemma fH2 {S:Finset K} {a:K->P₁} {H F:P₁} {m:ℕ}
 (o:F≠0) (q:ueG S 84 (fun z=>H*a z))
 (j:∀z∈S,(a z).natDegree<=m) (k:∀z∈S,a z≠0) (l:∀z∈S,F∣a z):
 ∃b:K->P₁,(∀z∈S,a z=F*b z)/\ueG S 84 (fun z=>H*F*b z) /\
  (∀z∈S,(b z).natDegree<=m-F.natDegree)/\(∀z∈S,b z≠0):=by
 have f:∀z∈S,∃b:P₁,a z=F*b:=l
 choose! b eq using f
 have g (z:K) (c:z∈S):b z≠0:=by
  have h:=k z c
  rw[eq z c] at h
  exact right_ne_zero_of_mul h
 refine⟨b,eq,?_,?_,g⟩
 ·intro n
  obtain⟨p,d,e⟩:=q n
  refine⟨p,d,?_⟩
  intro z c
  change (H*F*b z).coeff n=p.eval z
  rw[mul_assoc,<-eq z c]
  exact e z c
 ·intro z c
  have h:=j z c
  rw[eq z c,natDegree_mul o (g z c)] at h
  omega
lemma mE2 {S:Finset K} {q:ℕ} (hq:q=1\/q=2) (hs:100<=S.card)
 {a b:K->P₁} {H D d e u v g r t:P₁} (P:H≠0)
 (R:ueG S 84 a) (U:ueG S 84 (fun z=>H*b z))
 {m:ℕ} (w:∀z∈S,(a z).natDegree<=m) (bd:∀z∈S,(b z).natDegree<=m)
 (y:∀z∈S,a z≠0) (G:∀z∈S,b z≠0)
 {F:P₁} (c:F≠0) (N:F∣D) (s:D≠0) (fm:F.natDegree<=m)
 (L:∀z∈S,F∣a z) (M:∀z∈S,F∣b z)
 (Q:2*m+max u.natDegree v.natDegree<D.natDegree)
 (O:g≠0) (V:t≠0) (j:IsCoprime r t) (W:u=g*r) (i:v=g*t)
 (p:∀z∈S,D∣a z*(d+(Mt q z)^2*e)+b z*(u+Mt q z*v)):
 r.natDegree<=m-F.natDegree/\t.natDegree<=m-F.natDegree:=by
 have o:ueG S 84 (fun z=>1*a z):=by simpa using R
 obtain⟨aa,ea,pa',ad',an'⟩:=fH2 c o w y L
 obtain⟨bb,eb,pb',bd',bn'⟩:=fH2 c U bd G M
 obtain⟨E,ed⟩:=N
 have J:E≠0:=by rw[ed] at s;exact right_ne_zero_of_mul s
 have n:2*(m-F.natDegree)+max u.natDegree v.natDegree<E.natDegree:=by
  rw[ed,natDegree_mul c J] at Q
  omega
 obtain⟨A,na,ta,da,va⟩:=fus (by omega:85<=S.card) (mul_ne_zero one_ne_zero c) pa' ad' an'
 obtain⟨B,nb,tb,db,vb⟩:=fus (by omega:85<=S.card) (mul_ne_zero P c) pb' bd' bn'
 apply lLe (D:=E) (d:=d) (e:=e) ta tb na nb (k:=q*2) (by omega) (le_max_left _ _) (le_max_right _ _) n O V j W i
 apply l9p (T:=S)
 ·have x:((X:P₂)^(q*2)).natDegree=q*2:=by simp
  have xd:((X^(q*2):P₂)^2).natDegree=2*(q*2):=by rw[natDegree_pow,x]
  have l:(C d+(X^(q*2):P₂)^2*C e).natDegree<=8:=by
   apply(natDegree_add_le _ _).trans
   apply max_le (by simp)
   apply natDegree_mul_le.trans
   rw[xd,natDegree_C];omega
  have r:(C v*(X^(q*2):P₂)+C u).natDegree<=4:=by
   apply(natDegree_add_le _ _).trans
   apply max_le _ (by simp)
   apply natDegree_mul_le.trans
   rw[x,natDegree_C];omega
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  ·exact lt_of_le_of_lt natDegree_mul_le (by omega)
  ·exact lt_of_le_of_lt natDegree_mul_le (by omega)
 ·intro z f
  simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X,va z f,vb z f]
  rw[show (C z:P₁)^(q*2)=Mt q z by rw[pow_mul,<-map_pow,Mt],mul_comm v,add_comm _ u]
  have h:=p z f
  rw[ed,ea z f,eb z f,mul_assoc F,mul_assoc F,<-mul_add] at h
  exact(mul_dvd_mul_iff_left c).mp h
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.TD
section UnitPackOfFourthVAB47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace TD
variable {f} (s:f.TD)
section
private lemma dDm {D L A B:K[X]} (a:D∣A*L) (b:D∣B*L):
  D∣EuclideanDomain.gcd A B*L:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm A,mul_right_comm B]
 exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
private lemma ed3 {D M:K[X]} (h:D∣M^2*D.derivative):D∣M*D.derivative:=by
 obtain⟨a,e⟩:=h
 have h:=congrArg derivative e
 rw[derivative_mul,RA,ukK,zero_mul,mul_zero,zero_add,derivative_mul] at h
 have d:D∣D.derivative*a:=by
  exact⟨-a.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left h.symm⟩
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow,sq D,sq D.derivative,<-mul_assoc,e,mul_assoc,mul_comm a]
 exact mul_dvd_mul_left _ d
private lemma fzc {D G L x A B:K[X]} (h:D∣G*L) (a:x∣G)
  (e:L=x^9*(D.derivative*A+D*B)):D*x^9∣G*L:=by
 obtain⟨u,rfl⟩:=a
 rw[e,mul_add,mul_add] at h ⊢
 have d:D∣x*u*(x^9*(D.derivative*A)):=by
  exact(dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right D B) _) _)).mp h
 have t:D∣x*u*A*D.derivative:=by
  apply ed3
  apply ed3
  apply ed3
  apply ed3
  exact d.trans ⟨x^6*u^15*A^15,by ring⟩
 apply dvd_add
 ·convert mul_dvd_mul t (dvd_refl (x^9)) using 1
  ring
 exact⟨x*u*B,by ring⟩
lemma charge (a:s.bgS) (l:26220<f.roots52.natDegree) (U:f.roots52∣f.H) (i:Fin 2) (n:s.T i≠0) (L:K[X]) (h:s.D∣f.H*L)
  (d:s.D∣s.D.derivative^2*L)
  (v:∃ A B:K[X],L=f.roots52^9*(s.D.derivative*A+s.D*B)) (bound:L.natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 329778 (319555+21*f.roots52.natDegree/100))):L=0:=by
 let G:=EuclideanDomain.gcd f.H (EuclideanDomain.gcd s.D (s.D.derivative^2))
 have g:s.D∣G*L:=dDm h (dDm (dvd_mul_right _ _) d)
 have S:f.roots52∣G:=by
  have R:f.roots52∣s.D:=(dvd_pow_self _ (by decide:(6:ℕ)≠0)).trans a.triple52
  have m:f.roots52∣s.D.derivative:=by
   obtain⟨u,hu⟩:=a.triple52
   have Q:(f.roots52^6).derivative=0:=by
    rw[show (6:ℕ)=3*2 from rfl,pow_mul,RA]
   rw[hu,derivative_mul,Q,zero_mul,zero_add]
   exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  exact EuclideanDomain.dvd_gcd U (EuclideanDomain.dvd_gcd R (dvd_pow m (by decide)))
 have k:Squarefree G:=f.hs.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
 have o:G∣EuclideanDomain.gcd s.D (s.D.derivative^2):=EuclideanDomain.gcd_dvd_right _ _
 have x:G∣s.D:=o.trans (EuclideanDomain.gcd_dvd_left _ _)
 have y:G∣s.D.derivative:=(k.dvd_pow_iff_dvd (by decide:2≠0)).mp
   (o.trans (EuclideanDomain.gcd_dvd_right _ _))
 have E:G∣s.T i:=by
  rw[T,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left y _) (dvd_mul_of_dvd_left x _)
 obtain⟨r,e⟩:=(uiP _).mp (s.f7g i)
 have C:G∣r:=(k.dvd_pow_iff_dvd (by decide:2≠0)).mp (e ▸ E)
 have N:r≠0:=by intro b;rw[e,b,zero_pow (by decide:2≠0)] at n;exact n rfl
 by_contra p
 have P:=s.fw4 a i
 have O:f.roots52^6∣r:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e]
  exact P
 obtain⟨w,rwq⟩:=O
 have q:f.roots52^6*w≠0:=rwq ▸ N
 have j:=right_ne_zero_of_mul q
 have c:f.roots52≠0:=by
  intro z
  apply q
  rw[z,zero_pow (by decide:(6:ℕ)≠0),zero_mul]
 have J:G∣f.roots52*w:=by
  apply(k.dvd_pow_iff_dvd (by decide:6≠0)).mp
  rw[mul_pow]
  exact C.trans (by rw[rwq];exact mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
 obtain⟨A,B,ab⟩:=v
 have b:=natDegree_le_of_dvd ((fzc g S ab).trans (mul_dvd_mul_right J L)) (mul_ne_zero (mul_ne_zero c j) p)
 rw[natDegree_mul (mul_ne_zero c j) p,natDegree_mul c j,natDegree_mul s.dn (pow_ne_zero _ c),natDegree_pow] at b
 have M:=congrArg natDegree rwq
 rw[natDegree_mul (pow_ne_zero _ c) j,natDegree_pow] at M
 have t:=s.u9s a i n
 rw[e,natDegree_pow] at t
 have:=a.local52
 have:=f.hu
 omega
end
section
private lemma fOO {a b D u v c:K[X]}
  (e:c=(D*u).derivative) (d:D∣a*v+b*u):
  D∣b*c+a*D.derivative*v:=by
 obtain⟨r,h⟩:=d
 refine⟨b*u.derivative+D.derivative*r,?_⟩
 rw[e,derivative_mul]
 linear_combination D.derivative*h
private lemma fTP {D L r R a A H u v:K[X]} (k:K[X])
  (b:IsCoprime D (r*R))
  (h:H*u^2+D*v=0)
  (d:D∣L*(r*R)+a*A*D.derivative*v)
  (m:D∣k*u^2):
  D∣k*L:=by
 have E:=congrArg derivative h
 rw[derivative_add,derivative_mul,RA,mul_zero,add_zero,derivative_mul,
   derivative_zero] at E
 obtain⟨x,xe⟩:=d
 obtain⟨y,ye⟩:=m
 apply b.dvd_of_dvd_mul_right
 refine⟨k*x+k*a*A*v.derivative+a*A*H.derivative*y,?_⟩
 linear_combination k*xe-k*a*A*E+a*A*H.derivative*ye
lemma fTQ {a b A B D H u v U V c f r R:K[X]}
  (n:c=(D*u).derivative) (k:f=(D*U).derivative)
  (du:D∣a*v+b*u) (o:D∣A*V+B*U)
  (t:c*R=f*r)
  (w:(H*u^2+D*v)*R^2=(H*U^2+D*V)*r^2)
  (j:IsCoprime D r) (g:IsCoprime D R):
  D∣H*(b*A*f+B*a*c)/\D∣D.derivative^2*(b*A*f+B*a*c):=by
 let L:=b*A*f+B*a*c
 let x:=u*R+U*r
 let y:=v*R^2+V*r^2
 have h:H*x^2+D*y=0:=by
  unfold x y
  rw[add_pow_char _ _ 2]
  linear_combination w+(H*U^2+D*V)*r^2*CharTwo.two_eq_zero (R:=K[X])
 have d:D∣L*(r*R)+a*A*D.derivative*y:=by
  obtain⟨l,e⟩:=fOO n du
  obtain⟨m,e'⟩:=fOO k o
  refine⟨A*R^2*l+a*r^2*m,?_⟩
  unfold L y
  linear_combination A*R^2*e+a*r^2*e'+(B*a*r-b*A*R)*t
 have q:D∣H*x^2:=⟨-y,by linear_combination h⟩
 have s:D∣D.derivative*x:=by
  refine⟨-(u.derivative*R+U.derivative*r),?_⟩
  rw[n,k,derivative_mul,derivative_mul] at t
  unfold x
  linear_combination t+(D.derivative*U+D*U.derivative)*r*CharTwo.two_eq_zero (R:=K[X])
 have p:D∣D.derivative^2*x^2:=by
  rw[<-mul_pow]
  exact dvd_pow s (by decide)
 exact⟨fTP H (j.mul_right g) h d q,fTP _ (j.mul_right g) h d p⟩
end
section
lemma bcR {A B:K[X]} (n:A≠0\/B≠0):
  ∃ g r t:K[X],g≠0/\IsCoprime r t/\A=g*r/\B=g*t:=by
 let g:=EuclideanDomain.gcd A B
 have a:g∣A:=EuclideanDomain.gcd_dvd_left _ _
 have b:g∣B:=EuclideanDomain.gcd_dvd_right _ _
 have c:g≠0:=by
  intro e
  rw[e,zero_dvd_iff] at a b
  exact n.elim (fun h=>h a) (fun h=>h b)
 obtain⟨r,re⟩:=a
 obtain⟨t,te⟩:=b
 refine⟨g,r,t,c,?_,re,te⟩
 refine⟨EuclideanDomain.gcdA A B,EuclideanDomain.gcdB A B,?_⟩
 apply mul_left_cancel₀ c
 have h:g=A*EuclideanDomain.gcdA A B+B*EuclideanDomain.gcdB A B:=
  EuclideanDomain.gcd_eq_gcd_ab _ _
 calc
  _=g*r*EuclideanDomain.gcdA A B+g*t*EuclideanDomain.gcdB A B:=by ring
  _=_:=by rw[<-re,<-te,<-h,mul_one]
lemma fpG {r t:K[X]} (b:IsCoprime r t)
  {x y:K[X]} (h:IsUnit (x-y)):IsCoprime (r+x*t) (r+y*t):=by
 let g:=EuclideanDomain.gcd (r+x*t) (r+y*t)
 have c:g∣r+x*t:=EuclideanDomain.gcd_dvd_left _ _
 have j:g∣r+y*t:=EuclideanDomain.gcd_dvd_right _ _
 have f:g∣t:=by
  have d:g∣(x-y)*t:=by
   rw[show (x-y)*t=(r+x*t)-(r+y*t) by ring]
   exact dvd_sub c j
  exact d.trans (by
   obtain⟨a,e⟩:=h.exists_right_inv
   exact⟨a,by rw[mul_right_comm,e,one_mul]⟩)
 have k:g∣r:=by
  simpa only[add_sub_cancel_right] using dvd_sub c (dvd_mul_of_dvd_right f x)
 exact EuclideanDomain.gcd_isUnit_iff.mp (b.isUnit_of_dvd' k f)
lemma ee9 {D r t:K[X]} (l:D≠0) (f:IsCoprime r t)
  (p:q=1\/q=2) (S:Finset K):
  ∃ U⊆S,S.card<=U.card+D.natDegree/\∀ z∈U,IsCoprime D (r+Mt q z*t):=by
 classical
 let F:K->K[X]:=fun z=>r+Mt q z*t
 let G:K->K[X]:=fun z=>EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have m (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have n (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have o (z:K):G z≠0:=by
  intro e
  have:=m z
  rw[e] at this
  exact l (zero_dvd_iff.mp this)
 have k (z:K) (j:z∈E):1<=(G z).natDegree:=by
  by_contra! h
  apply(Finset.mem_filter.mp j).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (o z),show (G z).natDegree=0 by omega]
  rfl
 have g:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=>m z)
  intro z _ y _ h
  exact IsCoprime.mono (n z) (n y) (fpG f (uoh p h))
 have d:=natDegree_le_of_dvd g l
 rw[natDegree_prod _ _ (fun z _=>o z)] at d
 have c:=(Finset.sum_le_sum k).trans d
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at c
 refine⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) c)
 intro z j
 obtain⟨a,b⟩:=Finset.mem_sdiff.mp j
 exact by_contra fun h=>b (Finset.mem_filter.mpr ⟨a,h⟩)
lemma lV1 {D r t:K[X]} (m:D≠0) (g:IsCoprime r t)
  (u:q=1\/q=2) (S:Finset K):
  ∃ U⊆S,S.card<=U.card+D.natDegree/\∀ z∈U,IsCoprime D (r+(Mt q z)^2*t):=by
 classical
 let F:K->K[X]:=fun z=>r+(Mt q z)^2*t
 let G:K->K[X]:=fun z=>EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have n (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have o (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have p (z:K):G z≠0:=by
  intro e
  have:=n z
  rw[e] at this
  exact m (zero_dvd_iff.mp this)
 have l (z:K) (k:z∈E):1<=(G z).natDegree:=by
  by_contra! h
  apply(Finset.mem_filter.mp k).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (p z),show (G z).natDegree=0 by omega]
  rfl
 have j:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=>n z)
  intro z _ y _ h
  have f:IsUnit ((Mt q z)^2-(Mt q y)^2):=by
   have s:(Mt q z-Mt q y)^2=(Mt q z)^2-(Mt q y)^2:=by
    simpa using (sub_pow_char_pow (Mt q z) (Mt q y) 1:_^(2^1:ℕ)=_)
   rw[<-s]
   exact(uoh u h).pow 2
  exact IsCoprime.mono (o z) (o y) (fpG g f)
 have d:=natDegree_le_of_dvd j m
 rw[natDegree_prod _ _ (fun z _=>p z)] at d
 have c:=(Finset.sum_le_sum l).trans d
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at c
 refine⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) c)
 intro z k
 obtain⟨a,b⟩:=Finset.mem_sdiff.mp k
 exact by_contra fun h=>b (Finset.mem_filter.mpr ⟨a,h⟩)
end
section
def tz (z:K):=part s.T (Mt q z)
def wz (z:K):=part s.W (Mt q z^2)
def uz (z:K):=part s.u (Mt q z)
def vz (z:K):=part s.v (Mt q z^2)
lemma bJU (z:K):s.tz z=(s.D*s.uz z).derivative:=by
 rw[tz,uz,part,part,T,T,mul_add,mul_left_comm s.D (Mt q z),
  derivative_add,derivative_mul (f:=Mt q z),Mt,RA,zero_mul,zero_add]
lemma cBZ (z:K):s.wz z=f.H*(s.uz z)^2+s.D*s.vz z:=by
 rw[wz,uz,vz,part,part,part,W,W,add_pow_char _ _ 2]
 ring
lemma aXf (z:K) (c:z∈S):
  s.D∣f.a z*s.vz z+f.b z*s.uz z:=by
 rw[vz,uz,Mt,<-pow_mul]
 exact(s.bQt z c).2
lemma i1t (a:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2) (z y:K):s.wz z*(s.tz y)^2=s.wz y*(s.tz z)^2:=by
 unfold wz tz part
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination ((Mt q y)^2-(Mt q z)^2)*a
lemma fRr (a:s.bgS) (i:Fin 2) (n:s.T i≠0) (z:K):
  (s.tz z).natDegree+2097157<=s.D.natDegree+4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree:=by
 have t:=s.u9s a i n
 have d (k:Fin 2):(s.T k).natDegree<=s.D.natDegree+4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree-2097157:=by
  by_cases h:s.T k=0
  ·simp[h]
  have:=s.u9s a k h
  omega
 have h:(s.tz z).natDegree<=s.D.natDegree+4*(min 329778 (319555+21*f.roots52.natDegree/100))+4*f.roots52.natDegree-2097157:=bO1 d (z^q) 2
 omega
section
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
lemma lgP (c:s.bgS) (hq:q=1\/q=2) (hs:100<=S.card)
 (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z))
 (O:∀z∈S,f.b z≠0):s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2:=by
 by_contra p
 obtain⟨R,rn,eq,vd,gd,_b,hi,low⟩:=(s.mku c 0 1).resolve_left p
 have o:s.T 0≠0\/s.T 1≠0:=by
  by_contra! h
  apply p
  simp[h.1,h.2]
 obtain⟨g,r,t,gn,XA,ur,vt⟩:=bcR o
 have L (k:Fin 2):f.roots52^11∣s.W k:=by
  unfold W
  apply dvd_add
  ·have d:=pow_dvd_pow_of_dvd (c.uroot53 k) 2
   rw[<-pow_mul] at d
   exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:(11:ℕ)<=6*2)).trans d) _
  ·rw[show f.roots52^11=f.roots52^6*f.roots52^5 by ring]
   exact mul_dvd_mul c.triple52 (c.vroot64 k)
 have B:g^2*f.roots52^11∣s.D*R:=by
  rw[<-eq,ur,vt,mul_pow,mul_pow,mul_comm (g^2)]
  exact dvd_add (mul_dvd_mul (L 0) (dvd_mul_right _ _)) (mul_dvd_mul (L 1) (dvd_mul_right _ _))
 have n:=lSF gd c.triple52 B rn s.dn gn
 let m:=min 329778 (319555+21*f.roots52.natDegree/100)+f.roots52.natDegree
 have A:s.D.natDegree<=4*m:=by
  have:=c.local52
  have:=f.hu
  unfold m
  omega
 have w:m<=319555+21*f.roots52.natDegree/100+f.roots52.natDegree:=Nat.add_le_add_right (min_le_right _ _) _
 have G:=natDegree_le_of_dvd vd rn
 rw[natDegree_pow] at G
 have J (k:Fin 2):(s.T k).natDegree<=s.D.natDegree+4*m-2097157:=by
  by_cases z:s.T k=0
  ·simp[z]
  have:=s.u9s c k z
  unfold m
  omega
 have u:s.D.natDegree+R.natDegree<=8*m-2097156+2*max (s.T 0).natDegree (s.T 1).natDegree:=by
  rw[<-natDegree_mul s.dn rn,<-eq]
  have h (i j:Fin 2):(s.W i*(s.T j)^2).natDegree<=8*m-2097156+2*(s.T j).natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   unfold m
   have:=s.uAow c i
   omega
  apply(natDegree_add_le _ _).trans
  have:=h 0 1
  have:=h 1 0
  omega
 have Q:(s.T 0).natDegree<=g.natDegree+r.natDegree:=by rw[ur];exact natDegree_mul_le
 have U:(s.T 1).natDegree<=g.natDegree+t.natDegree:=by rw[vt];exact natDegree_mul_le
 obtain⟨lt,im⟩:=fwc _ _ _ _ _ _ _ _ _ _ A w low (Nat.le_add_left _ _) G hi (le_refl _) n u Q U (J 0) (J 1)
 have tn:t≠0:=by
  intro z
  rw[z,natDegree_zero] at im
  rw[z] at XA
  have uu:=XA.isUnit_of_dvd (dvd_zero _)
  have P:=natDegree_le_of_dvd (uu.dvd:r∣(1:P₁)) one_ne_zero
  rw[natDegree_one] at P
  omega
 have M (z:K) (hz:z∈S):(f.a z).natDegree<=m:=(f.rootRows52 z hz).2.2.1
 have N (z:K) (hz:z∈S):(f.b z).natDegree<=m:=(f.rootRows52 z hz).2.2.2
 have C (z:K) (hz:z∈S):s.D∣f.a z*(s.D.derivative*s.v 0+(Mt q z)^2*(s.D.derivative*s.v 1))+
   f.b z*(s.T 0+Mt q z*s.T 1):=by
  obtain⟨l,h⟩:=s.aXf z hz
  refine⟨f.b z*(s.uz z).derivative+s.D.derivative*l,?_⟩
  have e:=s.bJU z
  rw[derivative_mul] at e
  unfold tz part at e
  unfold vz part at h
  linear_combination s.D.derivative*h+f.b z*e
 have E:f.roots52∣s.D:=(dvd_pow_self _ (by decide:(6:ℕ)≠0)).trans c.triple52
 have fn:=ne_zero_of_dvd_ne_zero s.dn E
 have V (z:K) (hz:z∈S):f.roots52∣f.a z:=(f.rootRows52 z hz).1
 have F (z:K) (hz:z∈S):f.roots52∣f.b z:=
  (dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans (f.rootRows52 z hz).2.1
 obtain⟨x,y⟩:=mE2 hq hs f.hn pa pb M N f.an O fn E s.dn
  (Nat.le_add_left _ _) V F lt gn tn XA ur vt C
 exact not_lt_of_ge (max_le x y) im
noncomputable def cMS:=EuclideanDomain.gcd f.H (EuclideanDomain.gcd s.D (s.D.derivative^2))
lemma mrn (a:s.bgS) (i:Fin 2) (n:s.T i≠0)
 (t:f.roots52.natDegree<=26220):s.cMS≠0/\s.cMS.natDegree<=229642:=by
 let G:=s.cMS
 have d:Squarefree G:=f.hs.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
 have j:G∣EuclideanDomain.gcd s.D (s.D.derivative^2):=EuclideanDomain.gcd_dvd_right _ _
 have h:G∣s.D:=j.trans (EuclideanDomain.gcd_dvd_left _ _)
 have l:G∣s.D.derivative:=(d.dvd_pow_iff_dvd (by decide:2≠0)).mp
   (j.trans (EuclideanDomain.gcd_dvd_right _ _))
 have p:G∣s.T i:=by
  rw[T,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left l _) (dvd_mul_of_dvd_left h _)
 obtain⟨r,e⟩:=(uiP _).mp (s.f7g i)
 have o:G∣r:=(d.dvd_pow_iff_dvd (by decide:2≠0)).mp (e ▸ p)
 have v:r≠0:=by intro b;rw[e,b,zero_pow (by decide:2≠0)] at n;exact n rfl
 have y:=s.fw4 a i
 have x:f.roots52^6∣r:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e]
  exact y
 obtain⟨w,rwq⟩:=x
 have k:f.roots52^6*w≠0:=rwq ▸ v
 have g:=right_ne_zero_of_mul k
 have c:f.roots52≠0:=by
  intro z
  apply k
  rw[z,zero_pow (by decide:(6:ℕ)≠0),zero_mul]
 have q:G∣f.roots52*w:=by
  apply(d.dvd_pow_iff_dvd (by decide:6≠0)).mp
  rw[mul_pow]
  exact o.trans (by rw[rwq];exact mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
 have m:=natDegree_le_of_dvd q (mul_ne_zero c g)
 rw[natDegree_mul c g] at m
 have u:=congrArg natDegree rwq
 rw[natDegree_mul (pow_ne_zero _ c) g,natDegree_pow] at u
 have A:=s.u9s a i n
 rw[e,natDegree_pow] at A
 have:=a.local52
 have:=f.hu
 exact⟨ne_zero_of_dvd_ne_zero s.dn h,by change G.natDegree<=229642;omega⟩
noncomputable def btL (z y:K):=f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z
lemma hOz (c:s.bgS) (i:Fin 2) (n:s.T i≠0)
 (j:f.roots52.natDegree<=26220) (z y:K) (g:z∈S) (e:y∈S):
 (s.btL z y).natDegree+2097157<=s.D.natDegree+6*(319555+21*f.roots52.natDegree/100+f.roots52.natDegree):=by
 have h:(f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z).natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 329778 (319555+21*f.roots52.natDegree/100)):=by
  have d (a b:K) (ha:a∈S) (hb:b∈S):
    (f.b a*f.a b*s.tz b).natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 329778 (319555+21*f.roots52.natDegree/100)):=by
   have m:=natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add (f.rootRows52 _ ha).2.2.2 (f.rootRows52 _ hb).2.2.1))
     (le_refl (s.tz b).natDegree))
   have:=s.fRr c i n b
   omega
  have u:=d z y g e
  have v:=d y z e g
  have b:=natDegree_add_le (f.b z*f.a y*s.tz y) (f.b y*f.a z*s.tz z)
  omega
 unfold btL
 omega
lemma mrm (z y:K) (j:z∈S) (h:y∈S) {g r R:K[X]}
  (k:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2)
  (e:g≠0) (b:s.tz z=g*r) (a:s.tz y=g*R)
  (d:IsCoprime s.D r) (c:IsCoprime s.D R):
  s.D∣s.cMS*s.btL z y:=by
 have wz:s.wz z*(s.tz y)^2=s.wz y*(s.tz z)^2:=by
  unfold wz tz part
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination ((Mt q y)^2-(Mt q z)^2)*k
 have l:(f.H*(s.uz z)^2+s.D*s.vz z)*R^2=(f.H*(s.uz y)^2+s.D*s.vz y)*r^2:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 e)
  rw[<-s.cBZ,<-s.cBZ,mul_assoc,mul_assoc,mul_comm (R^2),mul_comm (r^2),
   <-mul_pow,<-mul_pow,<-b,<-a]
  exact wz
 have p:=fTQ (s.bJU z) (s.bJU y) (s.aXf z j) (s.aXf y h)
  (show s.tz z*R=s.tz y*r by rw[b,a];ring) l d c
 exact dDm p.1 (dDm (dvd_mul_right _ _) p.2)
lemma gbe {g r t:K[X]} (b:g≠0) (e:s.T 0=g*r) (h:s.T 1=g*t)
  (a:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2):
  s.D∣s.D.derivative*(r*s.u 1+t*s.u 0) /\
  f.H*(r*s.u 1+t*s.u 0)^2+s.D*(s.v 0*t^2+s.v 1*r^2)=0:=by
 constructor
 ·have d:s.T 0*t=s.T 1*r:=by rw[e,h];ring
  rw[T,T,derivative_mul,derivative_mul] at d
  refine⟨-((s.u 0).derivative*t+(s.u 1).derivative*r),?_⟩
  linear_combination d+((s.D.derivative*s.u 1+s.D*(s.u 1).derivative)*r)*CharTwo.two_eq_zero (R:=K[X])
 ·rw[e,h,mul_pow,mul_pow] at a
  have w:s.W 0*t^2=s.W 1*r^2:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 b)
   linear_combination a
  unfold W at w
  rw[add_pow_char _ _ 2]
  linear_combination w+((f.H*(s.u 1)^2+s.D*s.v 1)*r^2)*CharTwo.two_eq_zero (R:=K[X])
lemma hOA {g r t:K[X]} (b:∀z,s.tz z=g*aqt r t q z)
 (z y:K) (d:z∈S) (c:y∈S):
 s.D∣s.btL z y*(aqt r t q z*aqt r t q y)+
   f.a z*f.a y*(s.D.derivative*(s.v 0*t^2+s.v 1*r^2))*aCV q z y:=
 l8m (s.bJU z) (s.bJU y) (v:=s.v 0) (w:=s.v 1) (z:=Mt q z) (y:=Mt q y)
  (s.aXf z d) (s.aXf y c) (b z) (b y)
private lemma eeR (q:ℕ) (z y:K):(aCV q z y).natDegree=0:=by
 unfold aCV
 have h:=natDegree_add_le ((Mt q z)^2) ((Mt q y)^2)
 rw[natDegree_pow,natDegree_pow,upZ,upZ] at h
 omega
private lemma iOx (e:s.bgS) (z y:K) (h:z∈S) (g:y∈S):
  ∃ A B:K[X],s.btL z y=f.roots52^9*(s.D.derivative*A+s.D*B):=by
 unfold btL
 obtain⟨a,ea⟩:f.roots52^3∣f.b z*f.a y:=by
  rw[pow_succ]
  exact mul_dvd_mul (f.rootRows52 z h).2.1 (f.rootRows52 y g).1
 obtain⟨b,eb⟩:f.roots52^3∣f.b y*f.a z:=by
  rw[pow_succ]
  exact mul_dvd_mul (f.rootRows52 y g).2.1 (f.rootRows52 z h).1
 have uz (k:K):f.roots52^6∣s.uz k:=by
  exact dvd_add (e.uroot53 0) (dvd_mul_of_dvd_right (e.uroot53 1) _)
 obtain⟨c,ec⟩:=uz y
 obtain⟨d,ed⟩:=uz z
 refine⟨a*c+b*d,a*c.derivative+b*d.derivative,?_⟩
 rw[ea,eb,s.bJU,s.bJU,ec,ed]
 have j:(f.roots52^6).derivative=0:=by
  rw[show (6:ℕ)=3*2 from rfl,pow_mul,RA]
 simp only[derivative_mul,j,zero_mul,zero_add]
 ring
lemma flm (l:s.bgS) (i:Fin 2) (n:s.T i≠0)
 (J:f.roots52.natDegree<=26220) (R:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2)
 {g r t:K[X]} (N:g≠0) (L:∀z,s.tz z=g*aqt r t q z)
 {U:Finset K} (k:U⊆S) (H:∀z∈U,IsCoprime s.D (aqt r t q z))
 (z:K) (m:z∈U) (y:K) (o:y∈U) (x:K) (C:x∈U) (w:K) (v:w∈U):
 uoR f.a f.b r t q z y*uoR f.a f.b r t q x w*(aCV q z x*aCV q y w)=
 uoR f.a f.b r t q z x*uoR f.a f.b r t q y w*(aCV q z y*aCV q x w):=by
 have p (a b:K) (ha:a∈U) (hb:b∈U):s.D∣s.cMS*s.btL a b:=
  s.mrm a b (k ha) (k hb) R N (L a) (L b) (H a ha) (H b hb)
 have E (a b:K) (ha:a∈U) (hb:b∈U):=s.hOA L a b (k ha) (k hb)
 have j (a b:K) (ha:a∈U) (hb:b∈U):=s.hOz l i n J a b (k ha) (k hb)
 obtain⟨fn,fd⟩:=s.mrn l i n J
 let G:=s.cMS
 have P:Squarefree G:=f.hs.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
 have O:f.roots52∣G:=by
  have V:f.roots52∣s.D:=(dvd_pow_self _ (by decide:(6:ℕ)≠0)).trans l.triple52
  have M:f.roots52∣s.D.derivative:=by
   obtain⟨u,hu⟩:=l.triple52
   have Q:(f.roots52^6).derivative=0:=by
    rw[show (6:ℕ)=3*2 from rfl,pow_mul,RA]
   rw[hu,derivative_mul,Q,zero_mul,zero_add]
   exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  exact EuclideanDomain.dvd_gcd (f.rootsHigh64 z (k m)) (EuclideanDomain.dvd_gcd V (dvd_pow M (by decide)))
 have F:f.roots52≠0:=ne_zero_of_dvd_ne_zero fn O
 have d (z y:K) (m:z∈U) (o:y∈U):s.D*f.roots52^9∣G*s.btL z y:=by
  obtain⟨A,B,e⟩:=s.iOx l z y (k m) (k o)
  exact fzc (p z y m o) O e
 have h:=lRb (E z y m o) (E x w C v) (E z x m C) (E y w o v)
   (p z y m o) (p x w C v) (p z x m C) (p y w o v)
   (H z m) (H y o) (H x C) (H w v) s.dn F fn P
   (d z y m o) (d x w C v) (d z x m C) (d y w o v) fd
   (j z y m o) (j x w C v) (j z x m C) (j y w o v)
   (eeR _ _ _) (eeR _ _ _) (eeR _ _ _) (eeR _ _ _)
 have c (a b:K):s.btL a b=g*uoR f.a f.b r t q a b:=by
  rw[btL,L,L,uoR];ring
 rw[c,c,c,c] at h
 apply mul_left_cancel₀ (pow_ne_zero 2 N)
 linear_combination h
lemma l1D (c:s.bgS) (L:q=1\/q=2) (Q:10000000000<=S.card)
 (i:Fin 2) (n:s.T i≠0) (x:f.roots52.natDegree<=26220) (M:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2):
 ∃U⊆S,100000000<=U.card/\∃A B R:K[X],R≠0/\∀z∈U,f.a z*(A+C (z^q)^2*B)=f.b z*R:=by
 have l:s.T 0≠0\/s.T 1≠0:=by
  fin_cases i
  ·exact Or.inl n
  ·exact Or.inr n
 obtain⟨g,r,t,gn,XA,e,e'⟩:=bcR l
 have J (z:K):s.tz z=g*aqt r t q z:=by rw[tz,part,e,e',aqt];ring
 obtain⟨U,sub,large,cr⟩:=ee9 s.dn XA L S
 obtain⟨V,vs,size,pr⟩:=hO8 U f.a s.D s.dn
 have P:=s.dd
 obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<V.card)
 have O:s.tz y≠0:=by
  rw[J]
  apply mul_ne_zero gn
  intro h
  have d:=cr y (vs hy)
  change IsCoprime s.D (aqt r t q y) at d
  rw[h] at d
  have a:=d.isUnit_of_dvd (dvd_zero _)
  have b:=natDegree_le_of_dvd (a.dvd:s.D∣(1:K[X])) one_ne_zero
  rw[natDegree_one] at b
  have:=s.giN i n
  omega
 refine⟨V,vs.trans sub,by omega,f.b y*s.T 0,f.b y*s.T 1,f.a y*s.tz y,
  mul_ne_zero (f.an _ (sub (vs hy))) O,?_⟩
 intro z m
 have G (k:K) (hk:k∈U):s.D∣f.a k*(s.v 0+(Mt q k)^2*s.v 1)+f.b k*aqt (s.u 0) (s.u 1) q k:=
   s.aXf _ (sub hk)
 obtain⟨d,h⟩:=s.gbe gn e e' M
 have j:=s.flm c i n x M gn J sub cr
 have dvd:s.D∣s.btL z y:=eiD s.dn L G d h j (cr z (vs m)) (cr y (vs hy))
  (fun p a b=>pr p a b z m) (s.hOA J z y (sub (vs m)) (sub (vs hy)))
 have zero:s.btL z y=0:=by
  by_contra o
  have E:s.D∣f.roots52*s.btL z y:=dvd_mul_of_dvd_right dvd _
  obtain⟨A,B,e⟩:=s.iOx c z y (sub (vs m)) (sub (vs hy))
  have H:=ne_zero_of_dvd_ne_zero f.hn (f.rootsHigh64 z (sub (vs m)))
  have N:=natDegree_le_of_dvd (fzc E (dvd_refl f.roots52) e) (mul_ne_zero H o)
  rw[natDegree_mul H o,natDegree_mul s.dn (pow_ne_zero _ H),natDegree_pow] at N
  have:=s.hOz c i n x z y (sub (vs m)) (sub (vs hy))
  omega
 have w:=(eq_neg_of_add_eq_zero_left (show f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z=0 from zero)).trans (CharTwo.neg_eq _)
 unfold tz part Mt at w ⊢
 linear_combination -w
end
lemma l9z (c:s.bgS) (e:26220<f.roots52.natDegree) (x:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2) (i:Fin 2) (n:s.T i≠0)
  (z y:K) (h:z∈S) (j:y∈S) {g r R:K[X]}
  (w:g≠0) (o:s.tz z=g*r) (l:s.tz y=g*R)
  (t:IsCoprime s.D r) (q:IsCoprime s.D R):
  f.b z*f.a y*s.tz y=f.b y*f.a z*s.tz z:=by
 have A:(f.H*(s.uz z)^2+s.D*s.vz z)*R^2=(f.H*(s.uz y)^2+s.D*s.vz y)*r^2:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 w)
  rw[<-s.cBZ,<-s.cBZ,mul_assoc,mul_assoc,mul_comm (R^2),mul_comm (r^2),
    <-mul_pow,<-mul_pow,<-o,<-l]
  exact s.i1t x z y
 have p:=fTQ (s.bJU z) (s.bJU y) (s.aXf z h) (s.aXf y j)
  (show s.tz z*R=s.tz y*r by rw[o,l];ring) A t q
 have k:(f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z).natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 329778 (319555+21*f.roots52.natDegree/100)):=by
  have d (a b:K) (ha:a∈S) (hb:b∈S):
    (f.b a*f.a b*s.tz b).natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 329778 (319555+21*f.roots52.natDegree/100)):=by
   have m:=natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add (f.rootRows52 _ ha).2.2.2 (f.rootRows52 _ hb).2.2.1))
     (le_refl (s.tz b).natDegree))
   have:=s.fRr c i n b
   omega
  have u:=d z y h j
  have v:=d y z j h
  have b:=natDegree_add_le (f.b z*f.a y*s.tz y) (f.b y*f.a z*s.tz z)
  omega
 refine(eq_neg_of_add_eq_zero_left (s.charge c e (f.rootsHigh64 z h) i n _ p.1 p.2 (s.iOx c z y h j) k)).trans (CharTwo.neg_eq _)
end
end TD
end
section
def restrict {U:Finset K} (d:U⊆S):ubr U q:=
 ⟨f.a,f.b,f.c,f.H,f.Y0,f.Y1,f.hn,f.hd,f.hu,f.hs,
  fun z e=>f.an z (d e),fun z e=>f.ad z (d e),
  fun z e=>f.bd z (d e),fun z e=>f.cd z (d e),
  fun z e=>f.cf z (d e),fun z e=>f.fit z (d e),fun z e=>f.support z (d e),fun z e=>f.noRoot z (d e),
  f.roots52,fun z e=>f.rootRows52 z (d e),fun z e=>f.support53 z (d e),fun z e=>f.cf60 z (d e),fun z e=>f.rootsHigh64 z (d e),fun z e=>f.fit67 z (d e),fun z e=>f.tight70 z (d e)⟩
namespace TD
variable {f} (s:f.TD)
lemma l0L (j:s.bgS) (l:q=1\/q=2) (x:10000000000<=S.card)
  (A:ueG S 84 f.a) (B:ueG S 84 (fun z=>f.H*f.b z))
  (v:∀z∈S,f.b z≠0)
  (i:Fin 2) (n:s.T i≠0):
  ∃ U:Finset K,∃ sub:U⊆S,100000000<=U.card/\(f.restrict sub).Linear:=by
 have u:=s.lgP j l (by omega) A B v
 by_cases m:f.roots52.natDegree<=26220
 ·obtain⟨U,sub,sz,z⟩:=s.l1D j l x i n m u
  exact⟨U,sub,sz,z⟩
 have c:26220<f.roots52.natDegree:=by omega
 have k:s.T 0≠0\/s.T 1≠0:=by
  fin_cases i
  ·exact Or.inl n
  ·exact Or.inr n
 obtain⟨g,r,t,gn,XA,e,e'⟩:=bcR k
 have o (z:K):s.tz z=g*(r+Mt q z*t):=by
  rw[tz,part,e,e'];ring
 obtain⟨U,sub,large,cr⟩:=ee9 s.dn XA l S
 have E:=s.dd
 obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have C:s.tz y≠0:=by
  rw[o]
  apply mul_ne_zero gn
  intro h
  have d:=cr y hy
  rw[h] at d
  have a:=d.isUnit_of_dvd (dvd_zero _)
  have b:=natDegree_le_of_dvd (a.dvd:s.D∣(1:K[X])) one_ne_zero
  rw[natDegree_one] at b
  have:=s.giN i n
  omega
 refine⟨U,sub,by omega,f.b y*s.T 0,f.b y*s.T 1,f.a y*s.tz y,
  mul_ne_zero (f.an _ (sub hy)) C,?_⟩
 intro z p
 change f.a z*(f.b y*s.T 0+Mt q z*(f.b y*s.T 1))=f.b z*(f.a y*s.tz y)
 have w:=s.l9z j c u i n z y (sub p) (sub hy) gn (o z) (o y) (cr z p) (cr y hy)
 unfold tz part at w
 rw[tz,part]
 linear_combination -w
end TD
end
section
noncomputable def msg (z:K):=f.Y0+C (z^q)*f.Y1
structure abH where
 l:K[X]
 hl:f.H*l=jF
 ld:l.natDegree<=122083
 P:K->K[X]
 J:K->K[X]
 pd: ∀ z∈S,(P z).natDegree<=1048575
 jd: ∀ z∈S,f.H.natDegree<=(J z).natDegree+620731
 jh: ∀ z∈S,J z∣f.H
 jy: ∀ z∈S,J z∣P z+f.msg z
 fp: ∀ z∈S,J z^3∣f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z
 fn: ∀ z∈S,f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z≠0
 M0:K->K[X]
 M1:K->K[X]
 M2:K->K[X]
 md0: ∀ z∈S,(M0 z).natDegree<=5625471
 md1: ∀ z∈S,(M1 z).natDegree<=3528321
 md2: ∀ z∈S,(M2 z).natDegree<=1431171
 flat0: ∀ z∈S,(M0 z).derivative=0
 flat1: ∀ z∈S,(M1 z).derivative=0
 flat2: ∀ z∈S,(M2 z).derivative=0
 m1: ∀ z∈S,f.H^2∣M1 z+(f.H*f.b z*f.msg z).derivative
 m0: ∀ z∈S,f.H^4∣M0 z+M1 z*(f.msg z)^2+M2 z*(f.msg z)^4+
   ((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z).derivative
 tight54: ∀ z∈S,(M0 z).natDegree+(2097152-f.H.natDegree)<=5625471 /\
  (M1 z).natDegree+(2097152-f.H.natDegree)<=3528321 /\
  (M2 z).natDegree+(2097152-f.H.natDegree)<=1431171
 lowCore72: ∀ x∈S,94000+(denominator (f.a x)).natDegree <
   (f.a x).natDegree+(2097152-f.H.natDegree) -> ∀ z∈S,
  (M0 z).natDegree+(2097152-f.H.natDegree)<=5584945 /\
  (M1 z).natDegree+(2097152-f.H.natDegree)<=3487795 /\
  (M2 z).natDegree+(2097152-f.H.natDegree)<=1390645
def abH.restrict {f:ubr S q} (r:f.abH) {U:Finset K} (a:U⊆S):
  (f.restrict a).abH:=
 ⟨r.l,r.hl,r.ld,r.P,r.J,fun z b=>r.pd z (a b),fun z b=>r.jd z (a b),
  fun z b=>r.jh z (a b),fun z b=>r.jy z (a b),fun z b=>r.fp z (a b),
  fun z b=>r.fn z (a b),r.M0,r.M1,r.M2,fun z b=>r.md0 z (a b),
  fun z b=>r.md1 z (a b),fun z b=>r.md2 z (a b),
  fun z b=>r.flat0 z (a b),fun z b=>r.flat1 z (a b),
  fun z b=>r.flat2 z (a b),fun z b=>r.m1 z (a b),fun z b=>r.m0 z (a b),fun z b=>r.tight54 z (a b),
  fun x d c z b=>r.lowCore72 x (a d) c z (a b)⟩
end
section
private lemma hIr {x p:K[X]} (f:x.derivative=0) (h:x∣p):x∣p.derivative:=by
 obtain⟨r,e⟩:=h
 rw[e,derivative_mul,f,zero_mul,zero_add]
 exact dvd_mul_right _ _
lemma aNt {x y Yp a b c p0 p1 p2:K[X]} (dy:x∣Yp-y)
  (base:x^3∣a*y^4+b*y^2+c) (e:x∣b)
  (d:x^2∣p1+(b*y).derivative)
  (EV:x^4∣p0+p1*y^2+p2*y^4+((a*y^4+b*y^2+c)*y).derivative):
  x^3∣c+a*Yp^4+b*Yp^2/\x^2∣p1+(b*Yp).derivative /\
  x^4∣p0+p1*Yp^2+p2*Yp^4+((a*Yp^4+b*Yp^2+c)*Yp).derivative:=by
 let w:=Yp-y
 have f:Yp=y+w:=by unfold w;ring
 have k:x^2∣w^2:=pow_dvd_pow_of_dvd dy _
 have l:x^4∣w^4:=pow_dvd_pow_of_dvd dy _
 have g:x^2∣(b*w).derivative:=
  hIr (RA _) (by rw[sq];exact mul_dvd_mul e dy)
 have j:a*Yp^4+b*Yp^2+c=a*y^4+b*y^2+c+a*w^4+b*w^2:=by
  rw[f,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 refine⟨?_,?_,?_⟩
 ·rw[show c+a*Yp^4+b*Yp^2=a*Yp^4+b*Yp^2+c by ring,j]
  exact dvd_add (dvd_add base (dvd_mul_of_dvd_right
    ((pow_dvd_pow x (by decide:3<=4)).trans l) _)) (by rw[pow_succ' x 2];exact mul_dvd_mul e k)
 ·rw[f,mul_add,derivative_add,<-add_assoc]
  exact dvd_add d g
 have o:x^4∣((a*y^4+b*y^2+c)*w).derivative:=
  hIr (ufG _) (by rw[pow_succ x 3];exact mul_dvd_mul base dy)
 have m:x^4∣(p2+(a*Yp).derivative)*w^4:=dvd_mul_of_dvd_right l _
 have n:x^4∣(p1+(b*y).derivative+(b*w).derivative)*w^2:=by
  rw[show (4:ℕ)=2+2 from rfl,pow_add]
  exact mul_dvd_mul (dvd_add d g) k
 have h:=dvd_add (dvd_add (dvd_add EV o) m) n
 convert h using 1
 rw[j,f,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 rw[show (2:ℕ)^2=4 from rfl]
 simp only[derivative_add,derivative_mul,RA,ufG,
  zero_mul,mul_zero,zero_add,add_zero]
 ring
end
section
noncomputable def Mi (D:kA) (i:Fin 3):=(D.Pj i).comp (X^2)
lemma ftn (D:kA) (i:I) (e:2<=D.k i) (Yp:K[X])
  (d:Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 /\
  (X-C (BinaryIRSProfile.domain i))^2∣Mi D 1+(D.gj 1*Yp).derivative /\
  (X-C (BinaryIRSProfile.domain i))^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
    ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative:=by
 let x:=BinaryIRSProfile.domain i
 let π:=X-C x
 let y:=D.y i
 have a:π∣Yp-C y:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_sub,eval_C,d,sub_self])
 have b:π∣D.gj 1:=dvd_iff_isRoot.mpr (upT i e)
 have c:π^3∣D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0:=
  (pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (blJ D i)
 apply aNt a c b
 ·have u:π^2∣(D.ahV y 1).comp (X^2):=(u03 _ x 1).mpr
   ((pow_dvd_pow _ (show 1<=D.k i-(1:Fin 3).val by norm_num;omega)).trans (D.upQ i 1).1)
  convert u using 1
  rw[derivative_mul,derivative_C,mul_zero,add_zero,ulj]
  simp[ahV,Bsh,Mi,y]
  ring
 ·have u:π^4∣(D.ahV y 0).comp (X^2):=(u03 _ x 2).mpr
   ((pow_dvd_pow _ (show 2<=D.k i-(0:Fin 3).val by norm_num;omega)).trans (D.upQ i 0).1)
  convert u using 1
  simp only[derivative_mul,derivative_add,ufG,RA,
   derivative_C,mul_zero,add_zero,ulj]
  simp[ahV,Bsh,Mi,y]
  ring
lemma cpr (A:Finset I):Squarefree (loc A):=by
 intro x a
 obtain⟨r,h⟩:=a
 have b:loc A∣(x*r)^2:=⟨r,by rw[h];ring⟩
 obtain⟨p,hp⟩:=gai _ _ b
 have n:x*r≠0:=by
  intro e
  apply Ox A
  rw[h,mul_assoc,e,mul_zero]
 have e:x*p=1:=by
  apply mul_left_cancel₀ n
  rw[mul_one,show x*r*(x*p)=loc A*p by rw[h];ring]
  exact hp.symm
 exact⟨⟨x,p,e,by rw[mul_comm,e]⟩,rfl⟩
end
section
def bju:Prop:= ∀z∈S,160072<=(denominator (f.a z)).natDegree
lemma bju.restrict {f:ubr S q} (w:f.bju) {U:Finset K} (a:U⊆S):
 (f.restrict a).bju:=fun z b=>w z (a b)
end
section
def axo:Prop:= ∀z∈S,160072<=(denominator (f.a z)).natDegree
lemma axo.restrict {f:ubr S q} (w:f.axo) {U:Finset K} (a:U⊆S):
 (f.restrict a).axo:=fun z b=>w z (a b)
def i2X:Prop:=
 ∀ (T:Finset K),T⊆S->85<=T.card -> ∀ A:K[X],
  (∀z∈T,A∣f.a z) -> ∀z∈S,A∣f.a z
def u9c (D:kA):Prop:=
 1000000*cost D+2434298*D.n0+1217079*D.n1<=
   297478000000+1122903*D.n3+74742*(denominator (D.gj 2)).natDegree /\
 1000*cost D+1266*(D.n0+D.n1)<=319953000+1186*D.n3 /\
 (4*cost D+5*(D.n0+D.n1)<=1048577+(denominator (D.gj 2)).natDegree \/
 (∀u:K[X],u∣D.gj 2->u∣D.gj 1->IsCoprime u jF->
    2*u.natDegree+2*(denominator (D.gj 2)).natDegree+14*D.n3+2097168<=10*cost D+8*(D.n0+D.n1)) /\
 1000000*cost D+2378381*D.n0+1189100*D.n1<=295279000000+1098466*D.n3+78933*(denominator (D.gj 2)).natDegree /\
 (8*cost D+10*(D.n0+D.n1)<=2097154+2*(denominator (D.gj 2)).natDegree+5*D.n3 \/
 ∃ (E n:K[X]) (k:ℕ),E≠0/\n≠0/\jF*n^2=D.gj 1*loc (low D)^2*E /\
  (loc (Frame.ueZ D))^k∣E /\
   8*cost D+9*(D.n0+D.n1)+E.natDegree<=2097154+2*(denominator (D.gj 2)).natDegree+5*D.n3+k*D.n3))
def atD:Prop:=f.bju/\f.i2X/\∃ r:f.abH,∀z∈S,f.b z≠0 /\
 ∃ D:kA,∃ _s:pX D,
  f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0/\f.H=loc (ugY D) /\
  (cost D+(D.n0+D.n1)<=382597/\(100*cost D+200*(D.n0+D.n1)<=40506382/\250*cost D+493*(D.n0+D.n1)<=100600818) /\
   (4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1150145+(denominator (D.gj 2)).natDegree /\
     (4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1048577+(denominator (D.gj 2)).natDegree \/
       16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3555731+7*(denominator (D.gj 2)).natDegree))/\
   1000*cost D+1278*(2*D.n0+D.n1)<=319555000+1210*D.n3/\
   cost D+(D.n0+D.n1)<=122083+(denominator (D.gj 2)).natDegree /\
   u9c D/\f.roots52.natDegree=D.n3/\
   924707*cost D+2460846*D.n0+1230349*D.n1<=298224000000+1146553*D.n3)/\D.n0+D.n1<=122083 /\
  r.M0 z=Mi D 0/\r.M1 z=Mi D 1/\r.M2 z=Mi D 2/\D.a3=D.n3/\
  ∀y∈S,(f.c y).natDegree<=cost D+4194300
lemma atD.restrict {f:ubr S q} (h:f.atD) {U:Finset K} (g:U⊆S):
  (f.restrict g).atD:=by
 obtain⟨aIp,seed,r,afX⟩:=h
 refine⟨aIp.restrict g,?_,r.restrict g,?_⟩
 ·intro T t n A j z p
  exact seed T (Finset.Subset.trans t g) n A j z (g p)
 intro z p
 obtain⟨a,D,s,b,c,d,e,k,l,m,n,o,f3,ac⟩:=afX z (g p)
 exact⟨a,D,s,b,c,d,e,k,l,m,n,o,f3,fun y u=>ac y (g u)⟩
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 850000
namespace ubr
namespace V47
abbrev Vec:=Bool->K[X]
abbrev Mat:=Bool->Bool->K[X]
def ht (p:Vec):ℕ:=max (p false).natDegree (p true).natDegree
def prim (p:Vec):Prop:=IsCoprime (p false) (p true)
noncomputable def det (p d:Vec):=p true*d false+p false*d true
noncomputable def sq (p:Vec):Vec:=fun i=>p i^2
noncomputable def col (M:Mat) (j:Bool):Vec:=fun i=>M i j
noncomputable def atx (p:Vec) (x:K[X]):K[X]:=p false+x*p true
lemma aRu (p:Vec) (i:Bool):(p i).natDegree<=ht p:=by
 cases i
 ·exact le_max_left ..
 ·exact le_max_right ..
lemma cAn {p:Vec} {n:ℕ} (h: ∀ i,(p i).natDegree<=n):ht p<=n:=
 max_le (h false) (h true)
lemma ach (p:Vec): ∃ i,(p i).natDegree=ht p:=by
 unfold ht
 rcases le_total (p false).natDegree (p true).natDegree with h|h
 ·exact⟨true,(max_eq_right h).symm⟩
 ·exact⟨false,(max_eq_left h).symm⟩
lemma prim.akD {p:Vec} (a:prim p): ∃ i,p i≠0/\(p i).natDegree=ht p:=by
 obtain⟨i,h⟩:=ach p
 by_cases n:p i≠0
 ·exact⟨i,n,h⟩
 have c:ht p=0:=by rw[<-h,not_ne_iff.mp n,natDegree_zero]
 have b: ∃ k,p k≠0:=by
  by_contra! d
  obtain⟨s,t,e⟩:=a
  simp[d] at e
 obtain⟨k,y⟩:=b
 exact⟨k,y,le_antisymm (aRu _ _) (by rw[c];omega)⟩
lemma dLX (p:Vec):ht (sq p)=2*ht p:=by
 unfold ht sq
 simp only[natDegree_pow]
 omega
lemma prim.dtq {p:Vec} (a:prim p):prim (sq p):=by
 exact IsCoprime.pow a
lemma prim.remove {p:Vec} (a:prim p) {z u:K[X]}
  (h: ∀ i,z∣p i*u):z∣u:=by
 obtain⟨s,t,e⟩:=a
 have f:=dvd_add (dvd_mul_of_dvd_right (h false) s) (dvd_mul_of_dvd_right (h true) t)
 rw[<-mul_assoc,<-mul_assoc,<-add_mul,e,one_mul] at f
 exact f
lemma prim.factor {p d:Vec} (b:prim p) (e:det p d=0):
  ∃ r:K[X],∀ i,d i=p i*r:=by
 obtain⟨s,t,one⟩:=b
 have a:p true*d false=p false*d true:=by
  unfold det at e
  simpa [CharTwo.sub_eq_add] using sub_eq_zero.mp (show p true*d false-p false*d true=0 by rw[CharTwo.sub_eq_add];exact e)
 refine⟨s*d false+t*d true,?_⟩
 rintro(_|_)
 ·linear_combination -(d false)*one+t*a
 ·linear_combination -(d true)*one-s*a
lemma prim.reduced (p:Vec) (f:p false≠0\/p true≠0):
  ∃ e:K[X],∃ r:Vec,e≠0/\(∀i,p i=e*r i)/\prim r/\e.natDegree+ht r=ht p:=by
 obtain⟨e,a,b,en,af,at',XA⟩:=ehu _ _ f
 let r:Vec:=fun i=>if i then b else a
 have c (i:Bool):p i=e*r i:=by cases i;exact af;exact at'
 have d:prim r:=XA
 obtain⟨i,ni,hi⟩:=d.akD
 refine⟨e,r,en,c,d,le_antisymm ?_ (cAn ?_)⟩
 ·rw[<-hi,<-natDegree_mul en ni,<-c]
  exact aRu _ _
 ·intro j
  rw[c]
  exact natDegree_mul_le.trans (Nat.add_le_add_left (aRu _ _) _)
lemma bG6 (p d:Vec):(det p d).natDegree<=ht p+ht d:=by
 unfold det
 apply(natDegree_add_le _ _).trans
 exact max_le (natDegree_mul_le.trans (Nat.add_le_add (aRu _ _) (aRu _ _)))
  (natDegree_mul_le.trans (Nat.add_le_add (aRu _ _) (aRu _ _)))
end V47
section
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
section
noncomputable def aKb (f:ubr S q):Vec:=fun i=>if i then f.Y1 else f.Y0
noncomputable def ePg (t:cek f False):Mat:=
 fun i j=>if i then (if j then t.c₃ else t.c₂) else (if j then t.c₁ else t.c₀)
structure aNA (f:ubr S q) where
 t:cek f False
 e:K[X]
 g:K[X]
 p:Vec
 d:Vec
 en:e≠0
 gn:g≠0
 pp:prim p
 dd:prim d
 tf:t.R=e*p false
 tt:t.T=e*p true
 gf:t.U=g*d false
 gt:t.W=g*d true
 vt:t.V=0
 pe:e.natDegree+ht p<=382597
 dg:g.natDegree+ht d<=382597
 nz:det (V47.sq p) d≠0
 LS: ∀i j,f.H^3∣ePg t i j+e*p j*(aKb f i)^4+f.H*(g*d i)*(aKb f j)^2
lemma cek.jRg (t:cek f False) (h:q=1\/q=2) (k:4<=S.card):
  ∀ i j,f.H^3∣ePg t i j+(if j then t.T else t.R)*(aKb f i)^4+
   f.H*(if i then t.W else t.U)*(aKb f j)^2:=by
 have v:=(t.high id).1
 have g (z:K) (_:z∈S):
   f.H^3∣ugz (Mt q z)
    (t.c₀+t.R*f.Y0^4+f.H*t.U*f.Y0^2) (t.c₁+t.T*f.Y0^4+f.H*t.U*f.Y1^2)
    (t.c₂+t.R*f.Y1^4+f.H*t.W*f.Y0^2) (t.c₃+t.T*f.Y1^4+f.H*t.W*f.Y1^2):=by
  have e:=t.aed z
  rw[add_assoc,Mt,fqL,v] at e
  convert e using 1
  unfold ugz Mt
  ring
 obtain⟨a,b,c,d⟩:=u4A h k g
 rintro(_|_) (_|_)
 ·exact a
 ·exact b
 ·exact c
 ·exact d
lemma cek.TF (t:cek f False) (m:q=1\/q=2) (n:4<=S.card):
  Nonempty (aNA f):=by
 let r:Vec:=fun i=>if i then t.T else t.R
 let u:Vec:=fun i=>if i then t.W else t.U
 obtain⟨vt,akD⟩:=t.high id
 unfold bgF at akD
 rw[vt,mul_zero,sub_zero] at akD
 have o:r false≠0\/r true≠0:=by
  change t.R≠0\/t.T≠0
  by_contra! h
  simp[h.1,h.2] at akD
 have s:u false≠0\/u true≠0:=by
  change t.U≠0\/t.W≠0
  by_contra! h
  simp[h.1,h.2] at akD
 obtain⟨e,p,en,ep,cp,pe⟩:=prim.reduced r o
 obtain⟨g,d,gn,gd,cd,dg⟩:=prim.reduced u s
 have a:t.R=e*p false:=ep false
 have b:t.T=e*p true:=ep true
 have c:t.U=g*d false:=gd false
 have k:t.W=g*d true:=gd true
 refine⟨t,e,g,p,d,en,gn,cp,cd,a,b,c,k,vt,?_,?_,?_,?_⟩
 ·rw[pe]
  exact max_le t.rd t.td
 ·rw[dg]
  exact max_le t.ud t.wd
 ·intro l
  apply akD
  rw[a,b,c,k]
  unfold det V47.sq at l
  linear_combination e^2*g*l
 ·intro i j
  rw[<-ep,<-gd]
  exact t.jRg m n i j
namespace aNA
variable (a:aNA f)
noncomputable def M:Mat:=ePg a.t
lemma cd (i j:Bool):(a.M i j).natDegree<=4576897:=by
 cases i<;>cases j
 ·exact a.t.c0d
 ·exact a.t.c1d
 ·exact a.t.c2d
 ·exact a.t.c3d
lemma cf (i j:Bool):(a.M i j).natDegree<=2479745+f.H.natDegree:=by
 cases i<;>cases j
 ·exact a.t.c0f
 ·exact a.t.c1f
 ·exact a.t.c2f
 ·exact a.t.c3f
lemma fTV (n:100000000<=S.card)
  (N:Vec) (T:K[X]) (m:T≠0)
  (b: ∀i j,T^4*a.M i j+a.e*a.p j*(N i)^4+f.H*(a.g*a.d i)*T^2*(N j)^2=0):
  False:=by
 have:=a.t.card
 obtain⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< a.t.I₀.card)
 obtain⟨g,ha,hb,hc⟩:=a.t.factor z hz
 have c:=b false false
 have k:=b false true
 have h:=b true false
 have l:=b true true
 change T^4*a.t.c₀+_+_=0 at c
 change T^4*a.t.c₁+_+_=0 at k
 change T^4*a.t.c₂+_+_=0 at h
 change T^4*a.t.c₃+_+_=0 at l
 let x:=C (z^q)
 apply f.noRoot z (a.t.sub hz) (N false+x*N true) T m
 rw[ha,hb,hc,a.tf,a.tt,a.gf,a.gt,a.vt,
  show (N false+x*N true)^4=((N false+x*N true)^2)^2 by ring,
  add_pow_char _ _ 2,add_pow_char _ _ 2]
 change g*as9 (x^2) _ _*_+f.H*(g*aEr (x^2) _ _ _)*_*_+g*ugz (x^2) _ _ _ _*_=0
 unfold as9 aEr ugz
 linear_combination g*c+g*x^2*k+g*x^4*h+g*x^6*l
end aNA
end
namespace aNA
variable (a:aNA f)
section
noncomputable def O:Vec:=fun i=>det a.p (a.M i)
noncomputable def B:K[X]:=det a.p (V47.sq (aKb f))
lemma oh (i:Bool):f.H^3∣a.O i+f.H*a.g*a.d i*a.B:=by
 obtain⟨l,h⟩:=a.LS i false
 obtain⟨r,k⟩:=a.LS i true
 refine⟨a.p true*l+a.p false*r,?_⟩
 unfold O B det V47.sq M
 linear_combination a.p true*h+a.p false*k -
  a.e*a.p false*a.p true*(aKb f i)^4*CharTwo.two_eq_zero (R:=K[X])
lemma od:ht a.O<=ht a.p+2479745+f.H.natDegree:=by
 apply cAn
 intro i
 have h:=(bG6 a.p (a.M i)).trans (Nat.add_le_add_left (cAn (a.cf i)) _)
 unfold O
 omega
lemma dz:det a.d a.O=0:=by
 have b:f.H^3∣det a.d a.O:=by
  obtain⟨l,h⟩:=a.oh false
  obtain⟨r,k⟩:=a.oh true
  refine⟨a.d true*l+a.d false*r,?_⟩
  unfold det
  linear_combination a.d true*h+a.d false*k-
   a.d true*a.d false*f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
 by_contra n
 have c:=natDegree_le_of_dvd b n
 rw[natDegree_pow] at c
 have:=bG6 a.d a.O
 have:=f.hd
 have:=a.pe
 have:=a.dg
 have:=a.od
 omega
structure acd where
 L:K[X]
 err:K[X]
 rel: ∀ i,a.O i=f.H*a.d i*L
 low:L=a.g*a.B+f.H^2*err
 ld:L.natDegree+ht a.d<=2479745+ht a.p
lemma link:Nonempty a.acd:=by
 obtain⟨r,rr⟩:=a.dd.factor a.dz
 have d:f.H^3∣r+f.H*a.g*a.B:=by
  apply a.dd.remove
  intro i
  convert a.oh i using 1
  rw[rr];ring
 obtain⟨s,hs⟩:=d
 let L:=a.g*a.B+f.H^2*s
 have c:r=f.H*L:=by
  unfold L
  linear_combination hs-f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
 have b (i:Bool):a.O i=f.H*a.d i*L:=by rw[rr,c];ring
 refine⟨L,s,b,rfl,?_⟩
 by_cases zero:L=0
 ·rw[zero,natDegree_zero]
  have:=a.dg
  omega
 obtain⟨i,ni,n⟩:=a.dd.akD
 have u:=(aRu a.O i).trans a.od
 rw[b,natDegree_mul (mul_ne_zero f.hn ni) zero,natDegree_mul f.hn ni,n] at u
 omega
end
section
lemma iWi (h:(a.p false*a.p true).derivative=0):
  ∀i,(a.p i).derivative=0:=by
 have d:det a.p (fun i=>(a.p i).derivative)=0:=by
  unfold det
  rw[derivative_mul,mul_comm (a.p false).derivative] at h
  exact h
 obtain⟨r,rr⟩:=a.pp.factor d
 intro i
 have v:a.p i∣(a.p i).derivative:=⟨r,rr i⟩
 by_cases z:(a.p i).natDegree=0
 ·exact derivative_of_natDegree_zero z
 exact by_contra (fun b=>(natDegree_derivative_lt z).not_ge (natDegree_le_of_dvd v b))
lemma cQD {F:Type*} [Field F] [CharP F 2] {h p e:F[X]} (a:e≠0) (j:h≠0) (k:p≠0)
  (r:p.derivative=0):
  (denominator (h*e*p)).natDegree+p.natDegree<=(h*e*p).natDegree /\
  (denominator (h*e*p)).natDegree<=h.natDegree+(denominator e).natDegree:=by
 let G (x:F[X]):=EuclideanDomain.gcd x x.derivative
 have q {x:F[X]} (n:x≠0):G x≠0:=by
  intro z
  have d:G x∣x:=EuclideanDomain.gcd_dvd_left ..
  exact n (by simpa [z] using d)
 have f {x:F[X]} (n:x≠0):
   (G x).natDegree+(denominator x).natDegree=x.natDegree:=by
  let g:=EuclideanDomain.gcd x x.derivative
  have l:g∣x:=EuclideanDomain.gcd_dvd_left _ _
  have m:g≠0:=fun z=>n (by simpa [z] using l)
  have b:g*denominator x=x:=EuclideanDomain.mul_div_cancel' m l
  change g.natDegree+_=_
  rw[<-natDegree_mul m (uta x n).1,b]
 have c:G e*p∣G (h*e*p):=by
  apply EuclideanDomain.dvd_gcd
  ·exact mul_dvd_mul (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h) (dvd_refl _)
  rw[derivative_mul,r,mul_zero,add_zero,derivative_mul]
  exact mul_dvd_mul (dvd_add
   (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h.derivative)
   (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right e e.derivative) h)) (dvd_refl _)
 have o:=mul_ne_zero (mul_ne_zero j a) k
 have g:=natDegree_le_of_dvd c (q o)
 rw[natDegree_mul (q a) k] at g
 have s:=f o
 have t:=f a
 rw[natDegree_mul (mul_ne_zero j a) k,natDegree_mul j a] at s ⊢
 omega
lemma a2h (z:K) (j:z∈a.t.I₀):
  ∃ h:K[X],f.a z=h*a.e*atx a.p (Mt q z) /\
  f.b z=h*a.g*atx a.d ((Mt q z)^2) /\
  f.c z=h*ugz (Mt q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃:=by
 obtain⟨h,ha,hb,hc⟩:=a.t.factor z j
 refine⟨h,?_,?_,hc⟩
 ·rw[ha,a.tf,a.tt];unfold as9 atx;ring
 ·rw[hb,a.gf,a.gt,a.vt];unfold aEr atx;ring
lemma eqK (p:Vec) {n:ℕ} (a:q=1\/q=2) {J:Finset K}
  (b:4<=J.card) (h: ∀z∈J,(atx p (Mt q z)).natDegree<=n):
  ht p<=n:=by
 have c (z:K) (hz:z∈J):
   (ugz (Mt q z) (p false) (p true) 0 0).natDegree<=n:=by
  simpa [ugz,atx] using h z hz
 obtain⟨d,e,_⟩:=uwj a b c
 exact max_le d e
lemma jaR (b: ∀i,(a.p i).derivative=0) (e:f.axo)
  (o:q=1\/q=2) (u:100000000<=S.card)
  {k c ℓ:ℕ} (g:∀ z∈S,(f.a z).natDegree+ℓ<=k)
  (j:∀ z∈S,c<=(denominator (f.a z)).natDegree) (l:4*k+ℓ<=1150145+c):
  ht a.p<=167482:=by
 have:=a.t.card
 apply eqK _ o (by omega:4<=a.t.I₀.card)
 intro z d
 obtain⟨h,ha,_⟩:=a.a2h z d
 have an:=f.an z (a.t.sub d)
 have m:=g z (a.t.sub d)
 have s:=j z (a.t.sub d)
 have r:=e z (a.t.sub d)
 rw[ha] at an m r s
 have n:(atx a.p (Mt q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (upZ q z),b,b]
  ring
 have:=(cQD a.en (left_ne_zero_of_mul (left_ne_zero_of_mul an))
   (right_ne_zero_of_mul an) n).1
 omega
end
end aNA
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
namespace DF
variable {S:pX D} (f:DF S)
noncomputable def akY {F:Type*} [Field F] (a:F[X]):=EuclideanDomain.gcd a a.derivative
lemma unP {F:Type*} [Field F] [CharP F 2] (a:F[X]) (c:a≠0):
  (denominator a).natDegree+(akY a).natDegree=a.natDegree:=by
 have b:akY a∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 have g:akY a≠0:=by intro h;rw[h] at b;exact c (zero_dvd_iff.mp b)
 have d:=(uta _ c).1
 have e:akY a*denominator a=a:=EuclideanDomain.mul_div_cancel' g b
 rw[<-natDegree_mul d g,mul_comm,e]
include f in
lemma u4d (b:¬ uwT D):
  137681<=(denominator (D.gj 2)).natDegree /\
  (akY (D.gj 2)).natDegree<=96157/\f.E.natDegree<=158457 /\
  (loc (low D)).natDegree<=141675/\D.n3<=52819/\cost D<=382597/\137681<=cost D /\
  (akY (D.gj 2)).natDegree+2*f.E.natDegree<=325536 /\
  2*(akY (D.gj 2)).natDegree+f.E.natDegree+4*(loc (low D)).natDegree<=566699:=by
 have g:=unP _ D.GV
 have a:=(afM D).1
 have k:=f.cap.short
 have h:=f.width63
 have j:=f.cap.high
 have m:=f.cap.syz
 have l:=f.slack
 have e:=f.cxp
 have d:(loc (low D)).natDegree=D.n0+D.n1:=by rw[ada,awS]
 have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have low:=D.hWF_lo
  change 5242875<=D.W_F+1 at low
  change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
  omega
 unfold uwT at b
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
include f in
lemma lWR (b:¬ uwT D) (u:ℕ)
  (n:3*u<=(akY (D.gj 2)).natDegree+f.E.natDegree)
  (o:4*u<=(akY (D.gj 2)).natDegree+2*f.E.natDegree):
  u<=64105/\28*u+2*f.E.natDegree<=1987243:=by
 have g:=unP _ D.GV
 have a:=(afM D).1
 have k:=f.cap.short
 have h:=f.width63
 have j:=f.cap.high
 have m:=f.cap.syz
 have l:=f.slack
 have e:=f.cxp
 have d:(loc (low D)).natDegree=D.n0+D.n1:=by rw[ada,awS]
 have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have low:=D.hWF_lo
  change 5242875<=D.W_F+1 at low
  change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
  omega
 unfold uwT at b
 constructor<;>lia
include f in
lemma hDD:
  cost D+2*(loc (low D)).natDegree+f.E.natDegree<=541053 /\
  2*cost D+3*(loc (low D)).natDegree<=765193 /\
  cost D+(loc (low D)).natDegree<=382597:=by
 have c:=f.cap.short
 have a:=f.width63
 have b:=f.cap.high
 have d:=f.cap.syz
 have h:=f.cap.raw
 constructor
 ·omega
 constructor<;>omega
end DF
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ}
structure cx7 (f:ubr S q) (cap den mid:ℕ) where
 r:f.abH
 ad:∀z∈S,(f.a z).natDegree+r.l.natDegree<=cap
 bd:∀z∈S,(f.b z).natDegree<=cap
 cd:∀z∈S,(f.c z).natDegree+r.l.natDegree<=4194300+cap
 wd:∀z∈S,den<=(denominator (f.a z)).natDegree
 md:∀z∈S,mid<=(f.b z).natDegree
 ld:cap=382597->r.l.natDegree<=122083
end ubr
end
section
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
namespace aNA
variable (a:aNA f)
section
lemma bOY (p:Vec) {J:Finset K} (c:q=1\/q=2) (f:4<=J.card)
  (b:Bool):∃z∈J,ht p<=(atx p (if b then (Mt q z)^2 else Mt q z)).natDegree:=by
 by_contra! e
 obtain⟨z,a⟩:=Finset.card_pos.mp (by omega:0< J.card)
 have:=e z a
 have g:ht p<=ht p-1:=by
  cases b
  ·exact eqK p c f fun z a=>by have y:=e z a;simp at y;omega
  have d (z:K) (a:z∈J):
   (ugz (Mt q z) (p false) 0 (p true) 0).natDegree<=ht p-1:=by
   have l:(atx p (Mt q z^2)).natDegree<ht p:=e z a
   simpa [ugz,atx] using (show (atx p (Mt q z^2)).natDegree<=ht p-1 by omega)
  obtain⟨u,_,v,_⟩:=uwj c f d
  exact max_le u v
 omega
variable {k den mid:ℕ} (p:f.cx7 k den mid)
end
section
variable {k den mid:ℕ} (p:f.cx7 k den mid)
lemma i6g:(denominator a.e).natDegree<=a.e.natDegree:=by
 simpa using (cQD a.en (one_ne_zero:(1:K[X])≠0)
  (one_ne_zero:(1:K[X])≠0) derivative_one).1
lemma exS (r:Vec) {x:K[X]} (deg:x.natDegree=0):
  (atx r x).natDegree<=ht r:=by
 apply(natDegree_add_le _ _).trans
 apply max_le (aRu _ _)
 apply natDegree_mul_le.trans
 rw[deg,zero_add];exact aRu _ _
lemma eyO (b:∀i,(a.p i).derivative=0)
  (o:q=1\/q=2) (v:100000000<=S.card):
  a.e.natDegree+ht a.p+p.r.l.natDegree<=k/\den+ht a.p+p.r.l.natDegree<=k /\
  den+a.e.natDegree+ht a.p+p.r.l.natDegree<=k+(denominator a.e).natDegree /\
  mid+a.e.natDegree+ht a.p+p.r.l.natDegree<=k+a.g.natDegree+ht a.d:=by
 have:=a.t.card
 obtain⟨z,hz,hp⟩:=bOY a.p o (by omega:4<=a.t.I₀.card) false
 change ht a.p<=(atx a.p (Mt q z)).natDegree at hp
 obtain⟨h,ha,hb,_⟩:=a.a2h z hz
 have an:=f.an z (a.t.sub hz)
 have ad:=p.ad z (a.t.sub hz)
 have wd:=p.wd z (a.t.sub hz)
 have md:=p.md z (a.t.sub hz)
 rw[ha] at an ad wd
 have n:(atx a.p (Mt q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (upZ q z),b,b]
  ring
 have c:=left_ne_zero_of_mul (left_ne_zero_of_mul an)
 have j:=right_ne_zero_of_mul an
 obtain⟨m,r⟩:=cQD a.en c j n
 rw[natDegree_mul (mul_ne_zero c a.en) j,natDegree_mul c a.en] at ad m
 rw[hb] at md
 have u:=exS a.d (show ((Mt q z)^2).natDegree=0 by rw[natDegree_pow,upZ])
 have s:=md.trans natDegree_mul_le
 rw[natDegree_mul c a.gn] at s
 omega
include p in
lemma f1N (c:∀i,(a.p i).derivative=0)
  (n:q=1\/q=2) (s:100000000<=S.card) (o:∀z∈S,f.b z≠0):
  a.g.natDegree+ht a.d<=k/\den+a.g.natDegree+ht a.d<=k+(denominator a.e).natDegree:=by
 have:=a.t.card
 obtain⟨z,hz,hp⟩:=bOY a.d n (by omega:4<=a.t.I₀.card) true
 change ht a.d<=(atx a.d ((Mt q z)^2)).natDegree at hp
 obtain⟨h,ha,hb,_⟩:=a.a2h z hz
 have an:=f.an z (a.t.sub hz)
 have bd:=p.bd z (a.t.sub hz)
 have wd:=p.wd z (a.t.sub hz)
 have md:=p.md z (a.t.sub hz)
 have l:f.b z≠0:=o z (a.t.sub hz)
 rw[ha] at an wd
 rw[hb] at l bd
 have m:(atx a.p (Mt q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (upZ q z),c,c]
  ring
 have j:=left_ne_zero_of_mul (left_ne_zero_of_mul an)
 have r:=right_ne_zero_of_mul an
 have:=(cQD a.en j r m).2
 rw[natDegree_mul (mul_ne_zero j a.gn) (right_ne_zero_of_mul l),natDegree_mul j a.gn] at bd
 omega
