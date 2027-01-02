import ProximityPrize.SubmissionBinaryLower.JGrid53
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section UnitJMass52
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open Fq
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
noncomputable section
namespace ukN
variable {F:Type} [Field F]
section
def abh:List BF64:=[iU 14420655465752952238,iU 4710471732561905925,iU 10831700162888645672,iU 12520946048692256141,iU 6499741950313146293,iU 3163616784797158899,iU 8108592117424070881]
def abF:List BF64:=[iU 5350820038331330747,iU 8613978429838502255,iU 14261670969345297925,iU 12254737762656960975,iU 10182419844843396460,iU 17961042017278059423,iU 17727181491632236913,iU 1]
lemma split(η:BF64 →+* F) [CharP F 2]:
  linear η Kl=linear η abh+(linear η abF)^128:=by
 have h:Kl=plus abh (shift 7 abF):=by decide+kernel
 rw[show (128:ℕ)=2^7 by decide,ujc,h]
 unfold linear
 rw[afO]
def aLB(f:F[X]):Prop:=aa5 f/\f.natDegree<=128
private lemma bits{f:F[X]}(d:aLB f){n:ℕ}(c:f.coeff n≠0):
  n<=8\/n=16\/n=32\/n=64\/n=128:=by
 by_cases h:n<=8
 ·exact .inl h
 have e:n<=128:=(le_natDegree_of_ne_zero c).trans d.2
 obtain⟨i,rfl⟩:=d.1 n oT c
 have a:4<=i:=by
  by_contra! t
  have w:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i<=3 by omega)
  omega
 have b:i<=7:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp e
 interval_cases i<;>decide
private lemma factor{p q:F[X]}{m:ℕ}(h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw[coeff_mul] at h
 obtain⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private lemma wh{p q:F[X]}(d:aLB p)(e:aLB q)
  (i j:ℕ)(g:i=16/\j=32\/i=16/\j=64\/i=32/\j=64):
  (p*q).coeff (i+j)=p.coeff i*q.coeff j+p.coeff j*q.coeff i:=by
 let s:Finset (ℕ×ℕ):={(i,j),(j,i)}
 have b:s⊆Finset.antidiagonal (i+j):=by
  intro z a
  simp only[s,Finset.mem_insert,Finset.mem_singleton] at a
  rcases a with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only;omega
 rw[coeff_mul,<-Finset.sum_subset b]
 ·simp[s,show i≠j by omega]
 rintro⟨u,v⟩ a outside
 have f:u+v=i+j:=Finset.mem_antidiagonal.mp a
 simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra c
 have:=bits d (left_ne_zero_of_mul c:p.coeff u≠0)
 have:=bits e (right_ne_zero_of_mul c:q.coeff v≠0)
 lia
private lemma wB{p q r:F[X]}(f:aLB p)(g:aLB q)(l:aLB r):
  (p*q*r).coeff 112=
   (p.coeff 16*q.coeff 32+p.coeff 32*q.coeff 16)*r.coeff 64+
   ((p.coeff 16*q.coeff 64+p.coeff 64*q.coeff 16)*r.coeff 32+
   (p.coeff 32*q.coeff 64+p.coeff 64*q.coeff 32)*r.coeff 16):=by
 let s:Finset (ℕ×ℕ):={(48,64),(80,32),(96,16)}
 have h:s⊆Finset.antidiagonal 112:=by
  intro z d
  simp only[s,Finset.mem_insert,Finset.mem_singleton] at d
  rcases d with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset h]
 ·have a:(p*q).coeff 48=_:=wh f g 16 32 oQ
  have b:(p*q).coeff 80=_:=wh f g 16 64 oQ
  have c:(p*q).coeff 96=_:=wh f g 32 64 oQ
  simp[s,a,b,c]
 rintro⟨u,v⟩ d outside
 have t:u+v=112:=Finset.mem_antidiagonal.mp d
 simp only[s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra k
 obtain⟨i,j,e,hi,hj⟩:=factor (left_ne_zero_of_mul k:(p*q).coeff u≠0)
 have m:=bits f hi
 have n:=bits g hj
 have o:=bits l (right_ne_zero_of_mul k:r.coeff v≠0)
 omega
lemma f3D[CharP F 2](η:BF64 →+* F):aLB (linear η abF):=
 ⟨ueW η _,ujC η _ 7 oQ⟩
lemma fSw[CharP F 2](η:BF64 →+* F):aLB (linear η abh):=
 ⟨ueW η _,ujC η _ 7 oQ⟩
lemma f2j[CharP F 2](η:BF64 →+* F):aLB (linear η Cz):=
 ⟨ueW η _,ujC η _ 7 oQ⟩
private def wo(a b c:List BF64):BF64:=
 (Gg a 4*Gg b 5+Gg a 5*Gg b 4)*Gg c 6+
 ((Gg a 4*Gg b 6+Gg a 6*Gg b 4)*Gg c 5+
  (Gg a 5*Gg b 6+Gg a 6*Gg b 5)*Gg c 4)
lemma nonzero[CharP F 2](η:BF64 →+* F):
  (linear η abF*linear η abh*linear η Cz).coeff 112≠0:=by
 rw[wB (f3D η) (fSw η) (f2j η),
  show (16:ℕ)=2^4 by decide,show (32:ℕ)=2^5 by decide,show (64:ℕ)=2^6 by decide]
 simp only[uek,<-map_mul,<-map_add]
 exact(map_ne_zero η).mpr (show wo abF abh Cz≠0 by unfold wo;simp only[<- Ts.aqJ];decide+kernel)
variable [CharP F 2]
private lemma wp{a b:F[X]}(c:a.natDegree<=4){j:ℕ}
  (d:(a*b^128).coeff j≠0):∃ k:ℕ,128*k<=j/\j<=128*k+4:=by
 obtain⟨u,v,e,hu,hv⟩:=factor d
 obtain⟨k,hk,_⟩:=uiL b 7 v hv
 have h:u<=4:=(le_natDegree_of_ne_zero hu).trans c
 refine⟨k,?_⟩
 norm_num at hk
 omega
private lemma wa{a p q:F[X]}(d:a.natDegree<=4)(f:aLB p)(g:aLB q)
  (b:F[X])(n:ℕ)(s:n<=4):
  (a*b^128*(p*q)).coeff (129*n+112)=0:=by
 by_contra l
 obtain⟨j,k,e,hj,hk⟩:=factor l
 obtain⟨i,lo,hi⟩:=wp d hj
 obtain⟨x,y,hxy,hx,hy⟩:=factor hk
 have r:=bits f hx
 have c:=bits g hy
 have m:i<=n:=by omega
 have o:x+y<=256:=by omega
 have h:i=n\/i+1=n:=by omega
 rcases h with rfl|rfl<;>omega
private lemma wi{a p q r:F[X]}(g:a.natDegree<=4)(b:a≠0)
  (l:aLB p)(m:aLB q)(n:aLB r)(s:(p*q*r).coeff 112≠0):
  (a*a^128*(p*q*r)).coeff (129*a.natDegree+112)≠0:=by
 have f:(a*a^128).natDegree=129*a.natDegree:=by
  rw[natDegree_mul b (pow_ne_zero _ b),natDegree_pow]
  omega
 rw[coeff_mul,Finset.sum_eq_single (129*a.natDegree,112)]
 ·exact mul_ne_zero (show (a*a^128).coeff (129*a.natDegree)≠0 by rw[<-f];exact leadingCoeff_ne_zero.mpr (mul_ne_zero b (pow_ne_zero _ b))) s
 ·rintro⟨j,k⟩ mem outside
  have e:j+k=129*a.natDegree+112:=Finset.mem_antidiagonal.mp mem
  by_contra h
  obtain⟨i,lo,c⟩:=wp g (left_ne_zero_of_mul h:(a*a^128).coeff j≠0)
  obtain⟨u,v,huv,hu,hv⟩:=factor (right_ne_zero_of_mul h:(p*q*r).coeff k≠0)
  obtain⟨x,y,hxy,hx,hy⟩:=factor hu
  have A:=bits l hx
  have d:=bits m hy
  have z:=bits n hv
  have t:i<=a.natDegree:=by omega
  have w:x+y+v<=384:=by omega
  have o:i=a.natDegree\/i+1=a.natDegree\/i+2=a.natDegree:=by omega
  apply outside
  rw[Prod.mk.injEq]
  rcases o with c|c|c<;>omega
 ·intro h
  exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
lemma en4{a b c d p q r:F[X]}
  (h:a.natDegree<=4)(s:b.natDegree<=4)(l:c.natDegree<=4)(t:d.natDegree<=4)
  (u:a≠0)(j:aLB p)(m:aLB q)(k:aLB r)(x:(p*q*r).coeff 112≠0)
  (v:((a*p+c)*q+(b*p+d))*(a^128*r+b^128)=(a*p+c)*(c^128*r+d^128)):False:=by
 have g:aLB (1:F[X]):=by
  refine⟨?_,by simp⟩
  intro n o w
  exact False.elim (w (coeff_eq_zero_of_natDegree_lt (by simpa using o)))
 have e:a*a^128*(p*q*r)+a*b^128*(p*q)+c*a^128*(q*r)+c*b^128*(q*1)+
   b*a^128*(p*r)+b*b^128*(p*1)+d*a^128*(r*1)+d*b^128*(1*1)=
   a*c^128*(p*r)+a*d^128*(p*1)+c*c^128*(r*1)+c*d^128*(1*1):=by
  linear_combination v
 have z:=congrArg (fun f:F[X]=>f.coeff (129*a.natDegree+112)) e
 simp only[coeff_add,wa h j m b _ h,wa l m k a _ h,
  wa l m g b _ h,wa s j k a _ h,wa s j g b _ h,
  wa t k g a _ h,wa t g g b _ h,wa h j k c _ h,
  wa h j g d _ h,wa l k g c _ h,wa l g g d _ h,add_zero] at z
 exact wi h u j m k x z
lemma lXD{b c d p q r:F[X]}
  (a:b.natDegree<=4)(j:c.natDegree<=4)(m:d.natDegree<=4)
  (k:b≠0)(n:aLB p)(g:aLB q)(h:aLB r)(o:(p*q*r).coeff 112≠0)
  (u:q.natDegree<=64)(v:r.natDegree<=64)
  (l:(c*q+(b*p+d))*b^128=c*(c^128*r+d^128)):False:=by
 have s:aLB (q^2):=⟨g.1.ad4 1,by rw[natDegree_pow];omega⟩
 have t:aLB (r^2):=⟨h.1.ad4 1,by rw[natDegree_pow];omega⟩
 have e:b*b^128*(p*q*r)+c*b^128*(q^2*r)+d*b^128*(q*r)=
   c*c^128*(q*r^2)+c*d^128*(q*r):=by
  linear_combination q*r*l
 have z:=congrArg (fun f:F[X]=>f.coeff (129*b.natDegree+112)) e
 simp only[coeff_add,wa j s h b _ a,wa m g h b _ a,
  wa j g t c _ a,wa j g h d _ a,add_zero] at z
 exact wi a k n g h o z
end
section
open uoI
variable [CharP F 2]
private lemma wj(i:ℕ)(p q:F[X]):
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
private lemma wt[PerfectRing F 2](i:ℕ)(p:F[X]):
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
private lemma wc[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=wt i p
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
private lemma wk{A B W p h a b w:F[X]}{i:ℕ}
  (_dA:A.natDegree<=600)(v:B.natDegree<=600)(x:W.natDegree<=2048)(j:h.natDegree=128)
  (e:A*h^128+B=W*p^128)
  (l:residue 128 i A=Polynomial.X^i*a^128)(m:residue 128 i B=Polynomial.X^i*b^128)
  (n:residue 128 i W=Polynomial.X^i*w^128)
  (db:128*b.natDegree<=B.natDegree)(y:128*w.natDegree<=W.natDegree):
  a*h+b=w*p/\w^128*A=W*a^128/\w^128*B=W*b^128:=by
 have k:=congrArg (residue 128 i) e
 rw[residue_add,wj,wj,l,m,n,mul_assoc,mul_assoc,<-mul_add] at k
 have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) k
 have r:a*h+b=w*p:=by
  have q:(a*h+b)^(2^7)=(w*p)^(2^7):=by
   rw[add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   exact s
  have z:(a*h+b-w*p)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7,q,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
 have d:(w^128*A-W*a^128)*h^128=W*b^128-w^128*B:=by
  linear_combination w^128*e-W*s
 have t:w^128*A=W*a^128:=by
  by_contra o
  have c:h≠0:=by intro u;rw[u,natDegree_zero] at j;omega
  have g:16384<=((w^128*A-W*a^128)*h^128).natDegree:=by
   rw[natDegree_mul (sub_ne_zero.mpr o) (pow_ne_zero _ c),natDegree_pow,j]
   omega
  rw[d] at g
  have f:(W*b^128-w^128*B).natDegree<=2648:=by
   apply(natDegree_sub_le _ _).trans
   apply max_le
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   omega
  omega
 rw[t,sub_self,zero_mul] at d
 exact⟨r,t,(sub_eq_zero.mp d.symm).symm⟩
private lemma ws[PerfectRing F 2]
  {A B C₀ D W p e y h l:F[X]}
  (x:A.natDegree<=600)(C:B.natDegree<=600)(G:C₀.natDegree<=600)(H:D.natDegree<=600)
  (q:W.natDegree<=2048)(r:h.natDegree=128)(O:A≠0\/B≠0)(N:W≠0)
  (j:A*h^128+C₀=W*e^128)(k:B*h^128+D=W*p^128)
  (n:(e*y+p)*(A*l+B)=e*(C₀*l+D))
  (sh:aLB h)(v:aLB y)(u:aLB l)(t:(h*y*l).coeff 112≠0)
  (dy:y.natDegree<=64)(I:l.natDegree<=64):False:=by
 let T:=if A=0 then B else A
 have J:T≠0:=by unfold T;split<;>tauto
 let i:=T.natDegree%128
 obtain⟨a,ea,da⟩:=wc i A
 obtain⟨b,eb,db⟩:=wc i B
 obtain⟨c,ec,dc⟩:=wc i C₀
 obtain⟨d,ed,dd⟩:=wc i D
 obtain⟨w,ew,dw⟩:=wc i W
 have f:a≠0\/b≠0:=by
  by_contra! z
  have o:T.coeff T.natDegree≠0:=leadingCoeff_ne_zero.mpr J
  have s:(residue 128 i T).coeff T.natDegree=T.coeff T.natDegree:=by
   rw[coeff_residue,ite_eq_left rfl]
  have M:residue 128 i T=0:=by
   unfold T
   split
   ·rw[eb,z.2,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
   rw[ea,z.1,zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  rw[M,coeff_zero] at s
  exact o s.symm
 obtain⟨x₁,x₂,x₃⟩:=wk x G q r j ea ec ew dc dw
 obtain⟨y₁,y₂,y₃⟩:=wk C H q r k eb ed ew dd dw
 have g:((a*h+c)*y+(b*h+d))*(a^128*l+b^128)=(a*h+c)*(c^128*l+d^128):=by
  rw[x₁,y₁]
  apply mul_left_cancel₀ N
  linear_combination w*w^128*n-w*(e*y+p)*l*x₂-w*(e*y+p)*y₂+w*e*l*x₃+w*e*y₃
 by_cases m:a=0
 ·simp only[m,zero_pow (by decide:(128:ℕ)≠0),zero_mul,zero_add] at g
  exact lXD (b:=b) (c:=c) (d:=d) oT oT oT
   (f.resolve_left (not_not.mpr m)) sh v u t dy I g
 exact en4 (a:=a) (b:=b) (c:=c) (d:=d) oT oT oT
  oT m sh v u t g
lemma cNF[PerfectRing F 2](η:BF64 →+* F)
  {A B C₀ D W p e U:F[X]}
  (o:A.natDegree<=435)(u:B.natDegree<=435)(v:C₀.natDegree<=435)(x:D.natDegree<=435)
  (r:15808<=U.natDegree)(m:W≠0)
  (b:A*linear η Kl+C₀=W*e^128)(a:B*linear η Kl+D=W*U)
  (q:U=linear η Cz*e^128+p^128)(j:p*B=e*D):False:=by
 have C:W.natDegree<=2048:=by
  have k:U≠0:=by intro n;rw[n,natDegree_zero] at r;omega
  have c:(B*linear η Kl+D).natDegree<=435+16384:=by
   apply(natDegree_add_le _ _).trans
   exact max_le (natDegree_mul_le.trans (Nat.add_le_add u (ujC η Kl 14
    oQ))) oT
  rw[a,natDegree_mul m k] at c
  omega
 let y:=linear η abh
 let h:=linear η abF
 let l:=linear η Cz
 have g:y.natDegree<=64:=ujC η abh 6 oQ
 have G:h.natDegree=128:=Kt η abF 7 oQ (by decide+kernel)
 have c:l.natDegree<=64:=ujC η Cz 6 oQ
 have d:(B-A*l).natDegree<=499:=(natDegree_sub_le _ _).trans (max_le oT
  (natDegree_mul_le.trans (Nat.add_le_add o c)))
 have w:(C₀+A*y).natDegree<=499:=(natDegree_add_le _ _).trans (max_le oT
  (natDegree_mul_le.trans (Nat.add_le_add o g)))
 have f:(D-C₀*l+(B-A*l)*y).natDegree<=600:=by
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le oT ?_)) ?_
  ·exact natDegree_mul_le.trans ((Nat.add_le_add v c).trans oQ)
  exact natDegree_mul_le.trans ((Nat.add_le_add d g).trans oQ)
 have s:A≠0\/B-A*l≠0:=by
  by_contra! z
  have k:U≠0:=by intro n;rw[n,natDegree_zero] at r;omega
  have t:B=0:=by simpa [z.1] using z.2
  rw[t,zero_mul,zero_add] at a
  rw[a,natDegree_mul m k] at x
  omega
 rw[split η] at b a
 change A*(y+h^128)+C₀=W*e^128 at b
 change B*(y+h^128)+D=W*U at a
 change U=l*e^128+p^128 at q
 rw[q] at a
 apply ws (A:=A) (B:=B-A*l) (C₀:=C₀+A*y) (D:=D-C₀*l+(B-A*l)*y)
  (e:=e) (p:=p) oT oT oT f C G s m
  _ _ _ (f3D η) (fSw η) (f2j η) (nonzero η) g c
 ·linear_combination b
 ·linear_combination a-l*b
 linear_combination j
end
section
variable {S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η Kl
local notation "Lo" => linear η Cz
attribute [local irreducible] linear
private lemma wv(f:Frame S 128 16384 Hi Lo p)
  (b:S.e.natDegree<=145)(c:p.natDegree<=145):
  GQ S 1 0 145 Hi/\GQ S 1 0 145 1:=by
 constructor
 ·refine⟨OX S.e*C Hi-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   refine max_le (natDegree_mul_le.trans ?_) ((aev _).trans c)
   rw[natDegree_C,add_zero]
   exact(aev _).trans b
  intro R _ _ σ x y nil a d g
  rw[f.ej,eval₂_add,eval₂_mul] at a
  rw[map_sub,map_mul,ajZ,ajZ,ats,pow_zero,one_mul,pow_one]
  change S.e.eval₂ σ x*(Hi).eval₂ σ (x+y)=_
  rw[f.high R σ x y]
  linear_combination a
 refine⟨OX S.e,(aev _).trans b,?_⟩
 intro R _ _ σ x y nil a d g
 rw[map_one,mul_one,pow_one,pow_zero,one_mul,ajZ]
private lemma wN[CharP F 2](f:Frame S 128 16384 Hi Lo p)
  (d:S.e.natDegree<=145)(g:p.natDegree<=145)
  (m: ¬ Pb S ((16819+S.U.natDegree)/3)){B D W:F[X]}(b:B.natDegree<=435)(c:D.natDegree<=435)
  (a:B*Hi+D=W*S.U):p*B=S.e*D:=by
 by_contra n
 apply m
 refine⟨1,by decide,p*B-S.e*D,sub_ne_zero.mpr n,?_,?_⟩
 ·apply(natDegree_sub_le _ _).trans_lt
  apply max_lt
  ·exact natDegree_mul_le.trans_lt ((Nat.add_le_add g b).trans_lt oT)
  exact natDegree_mul_le.trans_lt ((Nat.add_le_add d c).trans_lt oT)
 intro R _ _ σ x y nil h j o
 rw[pow_one] at nil
 have z:p*B-S.e*D=S.J*B-S.e*W*S.U:=by rw[f.ej];linear_combination -S.e*a
 rw[nil,add_zero,z,map_sub,map_mul,map_mul]
 have l:(eval₂RingHom σ x) S.J=0:=h
 have k:(eval₂RingHom σ x) S.U=0:=j
 rw[l,k,zero_mul,mul_zero,sub_zero]
variable [CharP F 2] [PerfectRing F 2]
private lemma wu(f:Frame S 128 16384 Hi Lo p)
  (y:15808<=S.U.natDegree)(x:S.e.natDegree<=145)(v:p.natDegree<=145)
  (C: ¬ Pb S ((16819+S.U.natDegree)/3)){A B C₀ D:F[X]}
  (t:A.natDegree<=435)(m:B.natDegree<=435)(n:C₀.natDegree<=435)(k:D.natDegree<=435)
  (o:(A*Hi+C₀)*S.U=(B*Hi+D)*S.e^S.ℓ):A=0/\B=0/\C₀=0/\D=0:=by
 have w:S.e^S.ℓ∣A*Hi+C₀:=f.redU.symm.dvd_of_dvd_mul_right ⟨B*Hi+D,by rw[o,mul_comm]⟩
 obtain⟨W,hw⟩:=w
 rw[mul_comm (S.e^S.ℓ)] at hw
 have j:B*Hi+D=W*S.U:=by
  apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
  rw[<-o,hw]
  ring
 have l:(Hi).natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
 have q:Hi≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 by_cases r:W=0
 ·have g (a c:F[X])(dc:c.natDegree<=435)(he:a*Hi+c=0):a=0/\c=0:=by
   by_cases h:a=0
   ·exact⟨h,by simpa [h] using he⟩
   have u:c.natDegree<(a*Hi).natDegree:=by rw[natDegree_mul h q,l];omega
   have s:=(natDegree_add_eq_left_of_natDegree_lt u)
   rw[he,natDegree_zero,natDegree_mul h q,l] at s
   omega
  rw[r,zero_mul] at hw j
  obtain⟨a,c⟩:=g A C₀ n hw
  obtain⟨b,d⟩:=g B D k j
  exact⟨a,b,c,d⟩
 rw[f.len] at hw
 exact False.elim (cNF η t m n k y r hw j
  (by rw[f.eu,f.len]) (wN η f x v C m k j))
private lemma wr(f:Frame S 128 16384 Hi Lo p)
  (o:15808<=S.U.natDegree)(m:S.e.natDegree<=145)(k:p.natDegree<=145)
  (q: ¬ Pb S ((16819+S.U.natDegree)/3))
  (w:Bool×Bool×Fin (435+1)->F)(n:w≠0):
  (∑ i,C (w i)*aIM Hi 1 S.U (S.e^S.ℓ) 435 i)≠0:=by
 let r (i j:Bool):=row (fun t=>w (i,j,t))
 let g (i:Bool):= ∑ j,pick S.U (S.e^S.ℓ) j*r i j
 have l:(∑ i,C (w i)*aIM Hi 1 S.U (S.e^S.ℓ) 435 i)=∑ i,pick Hi 1 i*g i:=by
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
  unfold aIM
  ring
 rw[l]
 intro z
 simp only[g,Fintype.sum_bool,pick,ite_true,Bool.false_eq_true,ite_false] at z
 have h (i j:Bool):(r i j).natDegree<=435:=arF _
 obtain⟨a,b,c,d⟩:=wu η f o m k q (h true true)
  (show (-(r true false)).natDegree<=435 by rw[natDegree_neg];exact h _ _)
  (h false true)
  (show (-(r false false)).natDegree<=435 by rw[natDegree_neg];exact h _ _)
  (by linear_combination z)
 have s:∀ i j,r i j=0:=by
  rintro(_|_) (_|_)
  ·exact neg_eq_zero.mp d
  ·exact c
  ·exact neg_eq_zero.mp b
  exact a
 apply n
 funext ⟨i,j,t⟩
 exact row_zero _ (s i j) t
lemma u8E(f:Frame S 128 16384 Hi Lo p)
  (m:15808<=S.U.natDegree)(l:S.U.natDegree<=18560):Pb S ((16819+S.U.natDegree)/3):=by
 have t:=f.top
 have d:S.e.natDegree<=145:=by omega
 have g:p.natDegree<=145:=by omega
 obtain⟨ph,po⟩:=wv η f d g
 have j:(Hi).natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
 by_contra h
 obtain⟨_,_,pu,pe⟩:=f.pack le_rfl
 let P:=aIM Hi 1 S.U (S.e^S.ℓ) 435
 have k (z):GQ S 1 S.ℓ (145+435) (P z):=by
  have a:GQ S 1 0 145 (pick Hi 1 z.1):=by unfold pick;split;exact ph;exact po
  have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pe
  simpa [P,aIM] using ((a.mul b).shift z.2.2.val).raise
   (show 145+0+z.2.2.val<=145+435 by omega)
 have top (z):(P z).natDegree<=16384+S.U.natDegree+435:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   apply Nat.add_le_add
   ·unfold pick
    split
    ·exact j.le
    simp
   unfold pick
   split
   ·exact le_rfl
   rw[natDegree_pow,f.len]
   omega
  rw[natDegree_X_pow];omega
 have c:(145+435+1)*3<Fintype.card (Bool×Bool×Fin (435+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  decide
 obtain⟨q,hq,dq,jS⟩:=atq S P 1 S.ℓ (145+435) 3 _ k top
  (wr η f oT d g h) (by rw[f.len];decide) c
 exact h ⟨3,by decide,q,hq,by omega,jS⟩
end
end ukN
end
end DE
namespace DE
open Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open Fq
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
private def wb:List BF64:=[iU 8579163616932992086,iU 14201539980197455030,iU 380895073862046077,iU 15005724791827166294]
private lemma wq:acv η 6 wb (linear η aeK)=1:=by
 rw[ui0,show dot 6 wb aeK=1 by decide+kernel,map_one]
private lemma wn:acv η 6 wb ((linear η aeN)^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 wb (shift 0 aeN)=0 by decide+kernel,map_zero]
private lemma wC:acv η 6 wb ((linear η aeN)^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 wb (shift 1 aeN)=0 by decide+kernel,map_zero]
private def we:List BF64:=[iU 12896990603122257228,iU 9652093818385525639]
private lemma wM:acv η 6 we (linear η aoc)=1:=by
 rw[ui0,show dot 6 we aoc=1 by decide+kernel,map_one]
private lemma wD:acv η 6 we ((linear η apf)^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 we (shift 0 apf)=0 by decide+kernel,map_zero]
private lemma wE(f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  {d c:ℕ}(n:S.e.natDegree=d)(k:d+max d p.natDegree<=c)(r:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64<=V/\V<=512/\abG S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have o:(linear η aeK).natDegree<=2048:=ujC η aeK 11 oQ
 have j:=f.start (ueW η aeK) o (wq η) 2
 have h:=f.reduce (ueW η aeN) dt 1 oQ
  (wC η) 1024 j oQ oQ (by
   intro m q b
   exact⟨by omega,axy 10 m oT b⟩)
 have g:=f.reduce (ueW η aeN) dt 0 oQ
  (wn η) 512 h oQ oQ (by
   intro m q b
   exact⟨by omega,axy 9 m oT b⟩)
 obtain⟨V,l,u,_,a⟩:=f.finish n k r oQ g
 exact⟨V,l,u,a⟩
private lemma wF(f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  {d c:ℕ}(j:S.e.natDegree=d)(h:d+max d p.natDegree<=c)(o:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+2048):
  ∃ V:ℕ,64<=V/\V<=1024/\abG S 1 (1*1024) c (d+1*(1024*d)) V:=by
 have k:(linear η aeK).natDegree<=2048:=ujC η aeK 11 oQ
 have g:=f.start (ueW η aeK) k (wq η) 1
 have b:=f.reduce (ueW η aeN) dt 0 oQ
  (wn η) 1024 g oQ oQ (by
   intro m q n
   exact⟨by omega,axy 10 m oT n⟩)
 obtain⟨V,l,u,_,a⟩:=f.finish j h o oQ b
 exact⟨V,l,u,a⟩
private lemma wG(f:Frame S 2048 1024 (linear η aoc) (linear η apf) p)
  {d c:ℕ}(j:S.e.natDegree=d)(h:d+max d p.natDegree<=c)(o:p.natDegree<64)
  (dt:S.U.natDegree=2048*S.e.natDegree+1024):
  ∃ V:ℕ,64<=V/\V<=512/\abG S 1 (1*2048) c (d+1*(2048*d)) V:=by
 have k:(linear η aoc).natDegree<=1024:=ujC η aoc 10 oQ
 have g:=f.start (ueW η aoc) k (wM η) 1
 have b:=f.reduce (ueW η apf) dt 0 oQ
  (wD η) 512 g oQ oQ (by
   intro m q n
   exact⟨by omega,axy 9 m oT n⟩)
 obtain⟨V,l,u,_,a⟩:=f.finish j h o oQ b
 exact⟨V,l,u,a⟩
private lemma wH(f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (dy:S.U.natDegree=1536):Pb S 460:=by
 have t:=f.top
 have c:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 have d:S.U.natDegree=1024*S.e.natDegree+512:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl d c
 obtain⟨V,lV,uV,w⟩:=hJX η f rfl c oT d
 apply FU u v w 8 3 1 63 56 _ oQ
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private lemma wI(f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (dy:S.U.natDegree=2048):Pb S 640:=by
 have t:=f.top
 by_cases h:S.e.natDegree=0
 ·obtain⟨r,hr,q,hq,dq,uq⟩:=dHI η f h oT
  exact⟨r,hr,q,hq,by omega,uq⟩
 have d:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
 have g:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl g d
 obtain⟨V,lV,uV,w⟩:=wE η f rfl d oT g
 by_cases c:V<=319
 ·apply FU u v w 5 1 2 63 27 _ oQ
   (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have b:k.val=0\/k.val=1\/k.val=2:=by omega
   have a:k'.val=0\/k'.val=1\/k'.val=2:=by omega
   rcases b with b|b|b<;>rcases a with a|a|a<;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply FU u v w 11 1 1 319 43 _ oQ
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
omit [CharP F 2] in
private lemma wJ(f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (dy:S.U.natDegree=2560):Pb S 810:=by
 have t:=f.top
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
 have b:S.U.natDegree=1024*S.e.natDegree+512:=by lia
 obtain⟨u,v⟩:=f.ae1 rfl b a
 apply FU u v (flat S) 5 3 0 511 23 _ oQ
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>lia
 ·omega
 ·decide
private lemma wK(f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (dy:S.U.natDegree=3072):Pb S 1250:=by
 have t:=f.top
 by_cases z:S.e.natDegree=0
 ·have b:S.e.natDegree+max S.e.natDegree p.natDegree<=3:=by omega
  have c:S.U.natDegree=1024*S.e.natDegree+3072:=by omega
  obtain⟨u,v⟩:=f.ae1 rfl c b
  apply FU u v (flat S) 2 6 0 1023 20 _ oQ
   (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>lia
  ·omega
  ·decide
 by_cases g:S.e.natDegree=1
 ·have b:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by omega
  have c:S.U.natDegree=1024*S.e.natDegree+2048:=by omega
  obtain⟨u,v⟩:=f.ae1 rfl c b
  obtain⟨V,lV,uV,w⟩:=wF η f rfl b oT c
  apply FU u (flat S) w 2 0 1 63 5 _ oQ
   (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have d:k.val=0\/k.val=1:=by omega
   have a:k'.val=0\/k'.val=1:=by omega
   rcases d with d|d<;>rcases a with a|a<;>
    simp only[d,a] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 have b:S.e.natDegree+max S.e.natDegree p.natDegree<=5:=by omega
 have c:S.U.natDegree=1024*S.e.natDegree+1024:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl c b
 apply FU u v (flat S) 8 1 0 1023 17 _ oQ
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private lemma wL(f:Frame S 2048 1024 (linear η aoc) (linear η apf) p)
  (dy:S.U.natDegree=3072):Pb S 635:=by
 have t:=f.top
 have d:S.e.natDegree+max S.e.natDegree p.natDegree<=2:=by omega
 have g:S.U.natDegree=2048*S.e.natDegree+1024:=by omega
 obtain⟨u,v⟩:=f.ae1 rfl g d
 obtain⟨V,lV,uV,w⟩:=wG η f rfl d oT g
 by_cases c:V<=319
 ·apply FU u (flat S) w 12 0 2 63 27 _ oQ
   (by rw[f.len];decide)
  ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have b:k.val=0\/k.val=1\/k.val=2:=by omega
   have a:k'.val=0\/k'.val=1\/k'.val=2:=by omega
   rcases b with b|b|b<;>rcases a with a|a|a<;>
    simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply FU u (flat S) w 15 0 1 319 29 _ oQ
  (by rw[f.len];decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have b:k.val=0\/k.val=1:=by omega
  have a:k'.val=0\/k'.val=1:=by omega
  rcases b with b|b<;>rcases a with a|a<;>
   simp only[b,a] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
end
structure i1Q (H z y m:ℤ):Prop extends dD7 H z y m where
 level32_52:H=32->15808<=y->16768<=y\/16000+4*z<=y\/m<=11800
 level128_52:H=128->(y<=4352->2*m<=680+y)/\(4608<=y->5376<=y\/2*m<=520+y)
 level64_52:H=64->(y<=8576->3*m<=8448+y->6*m+z<=3*y+11880)/\(548864+16*z<=67*y->9216<=y\/3*m<=8900+y)
 level256_52:H=256->(y=1536->m<=460)/\(y=2048->m<=640)/\(y=2560->m<=810)/\
  (3072<=y->3584<=y\/m<=1250)
 level512_52:H=512->3072<=y->4096<=y\/m<=635
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
private lemma wd(j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
lemma i41(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(o:J≠0)(m:e≠0)
  (n:A.tA B=J^(2^j))(l:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  i1Q ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Sw (A.tA B) U b):=by
 intro U
 refine⟨cU9 A B j J e o m n l num b,?_,?_,?_,?_,?_⟩
 ·intro g v
  have r:j=5:=wd _ 5 g
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 5 J e o m n l num b Cz Kl 16384
   oQ (Kt emb Cz 6 unQ.1 unQ.2) aHq
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases y:16768<=(U.natDegree:ℤ)
  ·exact .inl y
  right
  by_cases u:16000+4*(B.den.natDegree:ℤ)<=U.natDegree
  ·exact .inl u
  have w:=bound _ (f.witness (ukN.u8E emb f oT oT))
  exact .inr oT
 ·intro g
  have r:j=7:=wd _ 7 g
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 7 J e o m n l num b Qm Os 4096
   oQ (Kt emb Qm 8 uqC.1 uqC.2) aRl
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  constructor
  ·intro z
   have x:=bound _ (f.witness (unp emb f ((S.U.natDegree+680)/2) (.inl oT)))
   omega
  intro v
  by_cases d:5376<=(U.natDegree:ℤ)
  ·exact .inl d
  right
  have x:=bound _ (f.witness (unp emb f ((S.U.natDegree+520)/2) (.inr oT)))
  omega
 ·intro g
  have r:j=6:=wd _ 6 g
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 6 J e o m n l num b Ih FY 8192
   oQ (Kt emb Ih 7 ujt.1 ujt.2) aLI
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  constructor
  ·intro v D
   by_cases top:S.U.natDegree<=6528
   ·have x:=bound _ (f.witness (lKc emb f top))
    omega
   have G:6656<=S.U.natDegree:=by omega
   omega
  intro v
  by_cases d:9216<=(U.natDegree:ℤ)
  ·exact .inl d
  right
  have x:=bound _ (f.witness (lKb emb f oT oT))
  omega
 ·intro g
  have r:j=8:=wd _ 8 g
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 8 J e o m n l num b aeN aeK 2048
   oQ (Kt emb aeN 9 u4D.1 u4D.2) cxY
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  refine⟨?_,?_,?_,?_⟩
  ·intro h
   exact bound _ (f.witness (wH emb f oT))
  ·intro h
   exact bound _ (f.witness (wI emb f oT))
  ·intro h
   exact bound _ (f.witness (wJ emb f oT))
  intro k
  by_cases c:3584<=(U.natDegree:ℤ)
  ·exact .inl c
  exact .inr (bound _ (f.witness (wK emb f oT)))
 ·intro g k
  have r:j=9:=wd _ 9 g
  subst j
  obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 9 J e o m n l num b apf aoc 1024
   oQ (Kt emb apf 10 u4E.1 u4E.2) cxZ
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases c:4096<=(U.natDegree:ℤ)
  ·exact .inl c
  exact .inr (bound _ (f.witness (wL emb f oT)))
end
end ProximityPrize.SubmissionBinaryLower.DE
end UnitJMass52
section UnitJPaint65
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma factor{p q:F[X]}{m:ℕ}(h:(p*q).coeff m≠0):
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw[coeff_mul] at h
 obtain⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
lemma bits{p:F[X]}(c:aa5 p){n:ℕ}(b:p.coeff n≠0)(d:n<128):
  n<=2\/n=4\/n=8\/n=16\/n=32\/n=64:=by
 by_cases a:n<=2
 ·exact .inl a
 obtain⟨i,rfl⟩:=c n oT b
 have k:i<=6:=by
  by_contra! h
  have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 7<=i by omega)
  omega
 interval_cases i<;>omega
lemma QB(p:F[X])(r j:ℕ):
  (p^(2^j)).coeff (r*2^j)=(p.coeff r)^(2^j):=by
 have c:p=∑n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 conv=>lhs;rw[c,sum_pow_char_pow,finsetSum_coeff]
 rw[Finset.sum_eq_single r]
 ·rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
 ·intro x _ d
  have b:x*2^j≠r*2^j:=fun h=>d (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne b.symm]
 intro h
 have z:p.coeff r=0:=by by_contra a;exact h (mem_support_iff.mpr a)
 rw[z,map_zero,zero_pow (by positivity),coeff_zero]
private lemma ww{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 20=
 (a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,4),(4,16)}
 have d:t⊆Finset.antidiagonal 20:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=20:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
private lemma wy{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 36=
 (a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,4),(4,32)}
 have d:t⊆Finset.antidiagonal 36:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=36:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
private lemma wl{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 68=
 (a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,4),(4,64)}
 have d:t⊆Finset.antidiagonal 68:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=68:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
private lemma wx{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 24=
 (a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16):=by
 let t:Finset (ℕ×ℕ):={(16,8),(8,16)}
 have d:t⊆Finset.antidiagonal 24:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=24:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
private lemma wz{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 40=
 (a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,8),(8,32)}
 have d:t⊆Finset.antidiagonal 40:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=40:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
private lemma wm{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 72=
 (a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,8),(8,64)}
 have d:t⊆Finset.antidiagonal 72:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=72:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
private lemma wA{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 48=
 (a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32):=by
 let t:Finset (ℕ×ℕ):={(32,16),(16,32)}
 have d:t⊆Finset.antidiagonal 48:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=48:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
private lemma wf{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 80=
 (a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,16),(16,64)}
 have d:t⊆Finset.antidiagonal 80:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=80:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
private lemma wg{a b:F[X]}(f:aa5 a)(g:aa5 b):
 (a*b).coeff 96=
 (a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(64,32),(32,64)}
 have d:t⊆Finset.antidiagonal 96:=by
  intro z c
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at c
  rcases c with rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset d]
 ·simp[add_assoc,t]
 rintro⟨u,v⟩ c outside
 have k:u+v=96:=Finset.mem_antidiagonal.mp c
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra e
 have l:=bits g (right_ne_zero_of_mul e:b.coeff v≠0) oT
 have h:(a).coeff u≠0:=left_ne_zero_of_mul e
 have j:=bits f h oT
 omega
lemma diT{a b c:F[X]}(e:aa5 a)(f:aa5 b)(j:aa5 c):
 (a*b*c).coeff 112=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 16+(a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 16+a.coeff 16*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,16),(80,32),(48,64)}
 have g:t⊆Finset.antidiagonal 112:=by
  intro z d
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at d
  rcases d with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset g]
 ·simp[add_assoc,t,wg e f,wf e f,wA e f]
 rintro⟨u,v⟩ d outside
 have n:u+v=112:=Finset.mem_antidiagonal.mp d
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra h
 have o:=bits j (right_ne_zero_of_mul h:c.coeff v≠0) oT
 have k:(a*b).coeff u≠0:=left_ne_zero_of_mul h
 obtain⟨r,s,eq1,hr,hs⟩:=factor k
 have l:=bits f hs oT
 have m:=bits e hr oT
 omega
lemma diS{a b c:F[X]}(e:aa5 a)(f:aa5 b)(j:aa5 c):
 (a*b*c).coeff 104=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 8+a.coeff 8*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,8),(72,32),(40,64)}
 have g:t⊆Finset.antidiagonal 104:=by
  intro z d
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at d
  rcases d with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset g]
 ·simp[add_assoc,t,wg e f,wm e f,wz e f]
 rintro⟨u,v⟩ d outside
 have n:u+v=104:=Finset.mem_antidiagonal.mp d
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra h
 have o:=bits j (right_ne_zero_of_mul h:c.coeff v≠0) oT
 have k:(a*b).coeff u≠0:=left_ne_zero_of_mul h
 obtain⟨r,s,eq1,hr,hs⟩:=factor k
 have l:=bits f hs oT
 have m:=bits e hr oT
 omega
lemma cVF{a b c:F[X]}(e:aa5 a)(f:aa5 b)(j:aa5 c):
 (a*b*c).coeff 88=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 8+(a.coeff 64*b.coeff 8+a.coeff 8*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 8+a.coeff 8*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,8),(72,16),(24,64)}
 have g:t⊆Finset.antidiagonal 88:=by
  intro z d
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at d
  rcases d with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset g]
 ·simp[add_assoc,t,wf e f,wm e f,wx e f]
 rintro⟨u,v⟩ d outside
 have n:u+v=88:=Finset.mem_antidiagonal.mp d
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra h
 have o:=bits j (right_ne_zero_of_mul h:c.coeff v≠0) oT
 have k:(a*b).coeff u≠0:=left_ne_zero_of_mul h
 obtain⟨r,s,eq1,hr,hs⟩:=factor k
 have l:=bits f hs oT
 have m:=bits e hr oT
 omega
lemma diR{a b c:F[X]}(e:aa5 a)(f:aa5 b)(j:aa5 c):
 (a*b*c).coeff 100=
 ((a.coeff 64*b.coeff 32+a.coeff 32*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 32+(a.coeff 32*b.coeff 4+a.coeff 4*b.coeff 32)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(96,4),(68,32),(36,64)}
 have g:t⊆Finset.antidiagonal 100:=by
  intro z d
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at d
  rcases d with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset g]
 ·simp[add_assoc,t,wg e f,wl e f,wy e f]
 rintro⟨u,v⟩ d outside
 have n:u+v=100:=Finset.mem_antidiagonal.mp d
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra h
 have o:=bits j (right_ne_zero_of_mul h:c.coeff v≠0) oT
 have k:(a*b).coeff u≠0:=left_ne_zero_of_mul h
 obtain⟨r,s,eq1,hr,hs⟩:=factor k
 have l:=bits f hs oT
 have m:=bits e hr oT
 omega
lemma cVE{a b c:F[X]}(e:aa5 a)(f:aa5 b)(j:aa5 c):
 (a*b*c).coeff 84=
 ((a.coeff 64*b.coeff 16+a.coeff 16*b.coeff 64)*c.coeff 4+(a.coeff 64*b.coeff 4+a.coeff 4*b.coeff 64)*c.coeff 16+(a.coeff 16*b.coeff 4+a.coeff 4*b.coeff 16)*c.coeff 64):=by
 let t:Finset (ℕ×ℕ):={(80,4),(68,16),(20,64)}
 have g:t⊆Finset.antidiagonal 84:=by
  intro z d
  simp only[t,Finset.mem_insert,Finset.mem_singleton] at d
  rcases d with rfl|rfl|rfl<;>apply Finset.mem_antidiagonal.mpr<;>decide
 rw[coeff_mul,<-Finset.sum_subset g]
 ·simp[add_assoc,t,wf e f,wl e f,ww e f]
 rintro⟨u,v⟩ d outside
 have n:u+v=84:=Finset.mem_antidiagonal.mp d
 simp only[t,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at outside
 by_contra h
 have o:=bits j (right_ne_zero_of_mul h:c.coeff v≠0) oT
 have k:(a*b).coeff u≠0:=left_ne_zero_of_mul h
 obtain⟨r,s,eq1,hr,hs⟩:=factor k
 have l:=bits f hs oT
 have m:=bits e hr oT
 omega
