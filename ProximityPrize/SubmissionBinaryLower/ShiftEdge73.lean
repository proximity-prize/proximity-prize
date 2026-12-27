import ProximityPrize.SubmissionBinaryLower.ShiftPack73
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Shift73
open B6444Field Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
local notation "xx" => (Polynomial.X:F[X])
private theorem highD : (Hi).natDegree=4096:=
 linear_degree η high7 12 (by decide) (by decide +kernel)

private theorem gap : (Hi-xx^4096).natDegree≤2048:=by
 have le:(Hi-xx^4096).natDegree≤4096:=
  (natDegree_sub_le _ _).trans (max_le (highD η).le (by rw[natDegree_X_pow]))
 by_contra! h
 have hn:Hi-xx^4096≠0:=by intro a;rw[a,natDegree_zero] at h;omega
 have nz:(Hi-xx^4096).coeff (Hi-xx^4096).natDegree≠0:=leadingCoeff_ne_zero.mpr hn
 generalize (Hi-xx^4096).natDegree=n at nz le h
 by_cases eq:n=4096
 ·subst n
  apply nz
  rw[coeff_sub,coeff_X_pow_self,show (4096:ℕ)=2^12 by decide,coeff_linear,
   show atIndex high7 12=1 by decide +kernel,map_one,sub_self]
 rw[coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero] at nz
 obtain ⟨j,rfl⟩:=linear_shape η high7 n nz
 by_cases a:j≤11
 ·have b:2^j≤2048:=Nat.pow_le_pow_right (by decide:0<2) a
  omega
 have b:4096≤2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 12≤j by omega)
 omega

private theorem residual (n:ℕ):
 ((Hi)^(n+1)-xx^(4096*(n+1))).natDegree≤4096*n+2048:=by
 induction n with
 | zero=>simpa using gap η
 | succ n ih=>
  let u:=Hi
  rw[show (Hi)^(n+1+1)-xx^(4096*(n+1+1))=
        ((Hi)^(n+1)-xx^(4096*(n+1)))*Hi+xx^(4096*(n+1))*(Hi-xx^4096) by
          rw[pow_succ (Hi) (n+1),Nat.mul_succ 4096 (n+1),pow_add]; ring]
  apply (natDegree_add_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  ·rw[highD η];omega
  ·rw[natDegree_X_pow]
   have:=gap η
   omega
private theorem edgeD (f:Frame S 512 4096 Hi Lo p) (n:ℕ) (a:F)
 (e:(p+C a*(xx^(4*(n+1))*S.e)).natDegree=S.e.natDegree+4*n+3):
 (S.U^2+C (-(a^1024))*((S.e^512)^2*(Hi)^(n+1))).natDegree=
    1024*S.e.natDegree+(4096*n+3072):=by
 let b:=p+C a*(xx^(4*(n+1))*S.e)
 let r:=(Hi)^(n+1)-xx^(4096*(n+1))
 let w:=(Lo)^2-C (a^1024)*r
 have hlow:(Lo).natDegree≤256:=linear_degree_le η low7 8 (by decide)
 have hw:w.natDegree≤4096*n+2048:=by
  apply (natDegree_sub_le _ _).trans
  refine max_le (by rw[natDegree_pow];omega) ((natDegree_C_mul_le _ _).trans (residual η n))
 have eq:S.U^2+C (-(a^1024))*((S.e^512)^2*(Hi)^(n+1))=b^1024+(S.e^512)^2*w:=by
  unfold b w r
  rw[f.eu,f.len,add_pow_char _ _ 2,show (1024:ℕ)=2^10 by decide,
     add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow,←map_pow,←pow_mul,←pow_mul]
  rw[←pow_mul xx,show 4*(n+1)*2^10=4096*(n+1) by omega]
  rw[map_neg]
  rw[show (512:ℕ)*2=2^10 by decide]
  ring_nf;rw[CharTwo.two_eq_zero (R:=F[X]),mul_zero,add_zero]
 rw[eq,natDegree_add_eq_left_of_natDegree_lt]
 ·unfold b;rw[natDegree_pow,e];omega
 ·apply lt_of_le_of_lt natDegree_mul_le
  unfold b
  rw[natDegree_pow,natDegree_pow,natDegree_pow,e]
  omega
private theorem highPack {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree≤c):
 Packed S 1 0 c 1 ∧ Packed S 1 0 c Hi:=by
 let h:=Hi
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination hJ
 exact ⟨e0,e1⟩
private theorem axisHi {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree≤c):Axis S 1 0 c 0 4096:=by
 obtain ⟨a,b⟩:=highPack η f cc
 have d:=highD η
 exact ⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨Hi,by intro e;rw[e,natDegree_zero] at d;omega,d,b⟩⟩
theorem edgeAxis (f:Frame S 512 4096 Hi Lo p) (n:ℕ) (a:F)
 (e:(p+C a*(xx^(4*(n+1))*S.e)).natDegree=S.e.natDegree+4*n+3)
 (c:ℕ) (cc:max S.e.natDegree p.natDegree≤c):
 Axis S (n+1) (2*512) ((n+1)*c) (1024*S.e.natDegree) (4096*n+3072):=by
 obtain ⟨l,h⟩:=highPack η f cc
 obtain ⟨_,_,u,w⟩:=f.pack le_rfl
 rw[f.len] at u w
 have hi:=h.pow (n+1)
 have lo:=l.pow (n+1)
 simp only[mul_zero,one_pow,mul_one] at hi lo
 have ep:=(w.pow 2).mul lo
 have up:=(u.pow 2).mul lo
 have hp:=(w.pow 2).mul hi
 simp only[mul_zero,mul_one,zero_add,add_zero] at ep up hp
 have top:=up.add (hp.scale (-(a^1024)))
 have deg:=edgeD η f n a e
 refine ⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),?_,ep⟩,⟨_,?_,deg,top⟩⟩
 ·rw[natDegree_pow,natDegree_pow];omega
 ·intro he
  rw[he,natDegree_zero] at deg
  omega
