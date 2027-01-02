import ProximityPrize.SubmissionBinaryLower.ShiftPack73
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.DE.uxY
open Fq Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η Os
local notation "Lo" => linear η Qm
local notation "xx" => (Polynomial.X:F[X])
private lemma cAl:(Hi).natDegree=4096:=
 Kt η Os 12 (by decide) (by decide+kernel)
private lemma gap:(Hi-xx^4096).natDegree<=2048:=by
 have le:(Hi-xx^4096).natDegree<=4096:=
  (natDegree_sub_le _ _).trans (max_le (cAl η).le (by rw[natDegree_X_pow]))
 by_contra! h
 have d:Hi-xx^4096≠0:=by intro a;rw[a,natDegree_zero] at h;omega
 have c:(Hi-xx^4096).coeff (Hi-xx^4096).natDegree≠0:=leadingCoeff_ne_zero.mpr d
 generalize (Hi-xx^4096).natDegree=n at c le h
 by_cases e:n=4096
 ·subst n
  apply c
  rw[coeff_sub,coeff_X_pow_self,show (4096:ℕ)=2^12 by decide,uek,
   show Gg Os 12=1 by decide+kernel,map_one,sub_self]
 rw[coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero] at c
 obtain⟨j,rfl⟩:=usv η Os n c
 by_cases a:j<=11
 ·have b:2^j<=2048:=Nat.pow_le_pow_right (by decide:0<2) a
  omega
 have b:4096<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 12<=j by omega)
 omega
private lemma residual(n:ℕ):
 ((Hi)^(n+1)-xx^(4096*(n+1))).natDegree<=4096*n+2048:=by
 induction n with
 | zero=>simpa using gap η
 | succ n ih=>
  let u:=Hi
  rw[show (Hi)^(n+1+1)-xx^(4096*(n+1+1))=
        ((Hi)^(n+1)-xx^(4096*(n+1)))*Hi+xx^(4096*(n+1))*(Hi-xx^4096) by
          rw[pow_succ (Hi) (n+1),Nat.mul_succ 4096 (n+1),pow_add];ring]
  apply(natDegree_add_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  ·rw[cAl η];omega
  ·rw[natDegree_X_pow]
   have:=gap η
   omega
private lemma jmd(f:Frame S 512 4096 Hi Lo p)(n:ℕ)(a:F)
 (e:(p+C a*(xx^(4*(n+1))*S.e)).natDegree=S.e.natDegree+4*n+3):
 (S.U^2+C (-(a^1024))*((S.e^512)^2*(Hi)^(n+1))).natDegree=
    1024*S.e.natDegree+(4096*n+3072):=by
 let b:=p+C a*(xx^(4*(n+1))*S.e)
 let r:=(Hi)^(n+1)-xx^(4096*(n+1))
 let w:=(Lo)^2-C (a^1024)*r
 have c:(Lo).natDegree<=256:=ujC η Qm 8 (by decide)
 have g:w.natDegree<=4096*n+2048:=by
  apply(natDegree_sub_le _ _).trans
  refine max_le (by rw[natDegree_pow];omega) ((natDegree_C_mul_le _ _).trans (residual η n))
 have d:S.U^2+C (-(a^1024))*((S.e^512)^2*(Hi)^(n+1))=b^1024+(S.e^512)^2*w:=by
  unfold b w r
  rw[f.eu,f.len,add_pow_char _ _ 2,show (1024:ℕ)=2^10 by decide,
     add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow,<-map_pow,<-pow_mul,<-pow_mul]
  rw[<-pow_mul xx,show 4*(n+1)*2^10=4096*(n+1) by omega]
  rw[map_neg]
  rw[show (512:ℕ)*2=2^10 by decide]
  ring_nf;rw[CharTwo.two_eq_zero (R:=F[X]),mul_zero,add_zero]
 rw[d,natDegree_add_eq_left_of_natDegree_lt]
 ·unfold b;rw[natDegree_pow,e];omega
 ·apply lt_of_le_of_lt natDegree_mul_le
  unfold b
  rw[natDegree_pow,natDegree_pow,natDegree_pow,e]
  omega
private lemma iM3{c:ℕ}(f:Frame S 512 4096 Hi Lo p)
 (b:max S.e.natDegree p.natDegree<=c):
 GQ S 1 0 c 1/\GQ S 1 0 c Hi:=by
 let h:=Hi
 have d:GQ S 1 0 c (1:F[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans b),?_⟩
  intro R _ _ σ x y nil a j k
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have g:GQ S 1 0 c h:=by
  refine⟨OX S.e*C h-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ b
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil a j k
  rw[f.ej,eval₂_add,eval₂_mul] at a
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination a
 exact⟨d,g⟩
lemma esa(f:Frame S 512 4096 Hi Lo p)(n:ℕ)(a:F)
 (e:(p+C a*(xx^(4*(n+1))*S.e)).natDegree=S.e.natDegree+4*n+3)
 (c:ℕ)(q:max S.e.natDegree p.natDegree<=c):
 abG S (n+1) (2*512) ((n+1)*c) (1024*S.e.natDegree) (4096*n+3072):=by
 obtain⟨l,h⟩:=iM3 η f q
 obtain⟨_,_,u,w⟩:=f.pack le_rfl
 rw[f.len] at u w
 have k:=h.pow (n+1)
 have d:=l.pow (n+1)
 simp only[mul_zero,one_pow,mul_one] at k d
 have j:=(w.pow 2).mul d
 have o:=(u.pow 2).mul d
 have m:=(w.pow 2).mul k
 simp only[mul_zero,mul_one,zero_add,add_zero] at j o m
 have g:=o.add (m.scale (-(a^1024)))
 have b:=jmd η f n a e
 refine⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),?_,j⟩,⟨_,?_,b,g⟩⟩
 ·rw[natDegree_pow,natDegree_pow];omega
 ·intro r
  rw[r,natDegree_zero] at b
  omega
