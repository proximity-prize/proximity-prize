import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7Residual
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarSecant6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.flQ
lemma hSx(a b c d:ℤ)(N:ℕ):
  6 * ∑ j∈Finset.range N,(a-b*j)*(c-d*j)=
   6*a*c*N-3*(a*d+b*c)*N*(N-1)+b*d*(N-1)*N*(2*N-1):=by
 induction N with
 | zero=>simp
 | succ N ih=>
   rw[Finset.sum_range_succ,mul_add,ih]
   push_cast
   ring
end ProximityPrize.SubmissionBinaryLower.flQ
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace flM
open uwY
lemma hSu(s q e:ℕ)(g:q*s<=e):
  6*((aM1 s q e).card:ℤ)=
   3*s*(s+1)*(e+1)-q*s*(s-1)*(s+1):=by
 rw[lkA,Nat.cast_sum]
 have f: ∀ b∈Finset.range s,
   (((s-b)*(e+1-q*b):ℕ):ℤ)=
    ((s:ℤ)-1*b)*((e:ℤ)+1-q*b):=by
  intro b d
  have a:b<=s:=Nat.le_of_lt (Finset.mem_range.mp d)
  have c:q*b<=e+1:=(Nat.mul_le_mul_left q a).trans (by omega)
  rw[Nat.cast_mul,Nat.cast_sub a,Nat.cast_sub c]
  push_cast
  ring
 rw[Finset.sum_congr rfl f,flQ.hSx]
 ring
def u40(s q d μ e:ℕ):ℤ:=
 6*μ*s*e+3*((d:ℤ)-q*μ)*s^2 +
  6*μ*s+3*d*s+3*d*μ^2+3*q*s*μ^2
lemma hBn(s q d μ e:ℕ)(b:μ<=s)(j:q*s+d<=e):
  6*((aM1 s q e).card:ℤ) -
   6*((aM1 (s-μ) q (e-d)).card:ℤ)<=u40 s q d μ e:=by
 have f:d<=e:=by omega
 have a:q*(s-μ)<=e-d:=by
  have c:=Nat.mul_le_mul_left q (Nat.sub_le s μ)
  omega
 rw[hSu s q e (by omega),hSu (s-μ) q (e-d) a]
 rw[Nat.cast_sub b,Nat.cast_sub f]
 have g:(0:ℤ)<=(μ:ℤ)*(μ-1):=by
  cases μ with
  | zero=>norm_num
  | succ μ=>
    rw[Nat.cast_succ,add_sub_cancel_right]
    positivity
 have k:(0:ℤ)<=(μ:ℤ)*(μ-1)*(3*(e+1)+q*(μ+1)):=
  mul_nonneg g (by positivity)
 have h:(0:ℤ)<=6*(d:ℤ)*s*μ+3*d*μ +
   (μ:ℤ)*(μ-1)*(3*(e+1)+q*(μ+1)):=by positivity
 apply le_of_sub_nonneg
 convert h using 1<;>unfold u40<;>ring
end flM
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hD6
open Polynomial ufW Fa ukO uwY ut7
 u9i flM
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
private lemma fz3(R:Tri)(x:F)(y:F[X]):
  ad8 R x y=aLz (Polynomial.C x) y R:=by
 induction R using Polynomial.induction_on' with
 | add p q hp hq=>
   simp only[ad8,Polynomial.Bivariate.shift,Polynomial.add_comp,Polynomial.map_add,map_add] at hp hq ⊢
   rw[hp,hq]
 | monomial a p=>
   simp only[ad8,Polynomial.Bivariate.shift,aLz,RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.coe_mapRingHom,
    Polynomial.taylorAlgHom_apply,Polynomial.taylor_apply,
    Polynomial.monomial_comp,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
   rfl
lemma fpX(R:Tri)(J:R≠0)(D W q e h d:ℕ)
  (v:ah1 0 q 1 d R)(t:d<=e)
  (x:ι->F)(y:ι->F[X])(I: ∀ i,(y i).natDegree<=q)(s:ι->ℕ)
  (u:(∑ i,(aM1 (s i) q e).card)<(aF8 D W q e h).card +
   ∑ i,(aM1 (s i-Da R (x i) (y i)) q (e-d)).card):
  ∃ (H:Tri)(G:ι->Tri),H≠0 /\
   Fe.Gl.tG H D<=W/\H.natDegree<h /\
   ah1 0 q 1 e H/\∀ i,ahY (H+R*G i) (x i) (y i) (s i):=by
 classical
 let C:ι->Finset (ℕ×ℕ×ℕ):=fun i=>
  aM1 (s i-Da R (x i) (y i)) q (e-d)
 let T:ι->Finset (ℕ×ℕ×ℕ):=fun i=>aM1 (s i) q e
 have k: ∀ i,ah1 0 q 1 d (ad8 R (x i) (y i)):=
  fun i=>uw4 R (x i) (y i) q d v (I i)
 have p: ∀ i (c:C i->F),
   a6r (T i) (ad8 R (x i) (y i)*aHy (C i) c)=0->c=0:=by
  intro i c z
  apply lqz (ad8 R (x i) (y i))
   ((u4k R (x i) (y i)).not.mpr J) (s i) q d (e-d)
   (k i) (C i) (T i) ?_ ?_ ?_ c z
  ·rintro⟨a,b,l⟩ hp
   exact((di2 _ q (e-d) a b l).mp hp).1
  ·rintro⟨a,b,l⟩ hp
   exact((di2 _ q (e-d) a b l).mp hp).2
  ·intro a b l o w
   apply(di2 (s i) q e a b l).mpr
   exact⟨o,by simpa [Nat.add_sub_of_le t] using w⟩
 obtain⟨c,g,z,hg⟩:=lNp R (aF8 D W q e h) C T x y u p
 let H:=aHy (aF8 D W q e h) c
 let f:ι->Tri:=fun i=>aHy (C i) (g i)
 let G:ι->Tri:=fun i=>aLz (-(Polynomial.C (x i))) (-(y i)) (f i)
 have E:H≠0:=by
  intro L
  apply z
  apply eiz (aF8 D W q e h)
  simpa [H] using L
 have j:=fng D W q e h E (u6f (aF8 D W q e h) c)
 refine⟨H,G,E,j.1,j.2.1,j.2.2, ?_⟩
 intro i
 have n:ah1 0 q 1 (e-d) (f i):=by
  apply fwO (u6f (C i) (g i))
  rintro⟨a,b,l⟩ hp
  simpa using ((di2 _ q (e-d) a b l).mp hp).2
 have B:ah1 0 q 1 e (ad8 R (x i) (y i)*f i):=by
  simpa [Nat.add_sub_of_le t] using (k i).mul n
 have K:=l7d (ad8 H (x i) (y i)+ad8 R (x i) (y i)*f i)
  (s i) q e (iCL (uw4 H (x i) (y i) q e j.2.2 (I i)) B) (hg i)
 have m:ad8 (G i) (x i) (y i)=f i:=by
  rw[fz3]
  exact fvL (Polynomial.C (x i)) (y i) (f i)
 have A:ad8 (H+R*G i) (x i) (y i)=
   ad8 H (x i) (y i)+ad8 R (x i) (y i)*f i:=by
  have r:ad8 (H+R*G i) (x i) (y i)=ad8 H (x i) (y i)+ad8 (R*G i) (x i) (y i):=by
   simp only[fz3,map_add]
  rw[r,hzD,m]
 intro a b o
 rw[A]
 exact K a b o
end hD6
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace upF
open Polynomial ufW Fa ukO flN uwY
 ut7 hD6 BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
lemma uwg(R:Tri)(q e:ℕ)(b:ah1 0 q 1 e R)(j a:ℕ):
  ((R.coeff j).coeff a).natDegree<=e:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro l d
 by_contra c
 have h:=b a j l c
 omega
lemma hN2(R:Tri)(P:F[X])(z:F)(D w:ℕ)
  (h:wd R D<=w)(g:P.natDegree<=D)(f:axs R P z≠0)
  (ω:ι ↪ F)(y:ι->F[X])(A:Finset ι)(μ:ι->ℕ)
  (c: ∀ i∈A,ahY R (ω i) (y i) (μ i))
  (a: ∀ i∈A,P.eval (ω i)=(y i).eval z):
  0<=(w:ℤ)-D - ∑ i∈A,((μ i-1:ℕ):ℤ):=by
 classical
 have d:=(hIs R P z D w h g).resolve_left f
 have b: ∀ i∈A,μ i-1<=(axs R P z).rootMultiplicity (ω i):=by
  intro i e
  apply dh9 (Polynomial.derivative R) (ω i) z (y i) P (μ i-1)
  ·exact l7S R (ω i) (y i) (μ i) (c i e)
  ·exact a i e
  ·exact f
 have j: ∑ i∈A,(μ i-1)<=(axs R P z).natDegree:=by
  calc
   _ <= ∑ i∈A,(axs R P z).rootMultiplicity (ω i):=Finset.sum_le_sum b
   _<=_:=uiw.uzU _ ω A
 have k: ∑ i∈A,((μ i-1:ℕ):ℤ)<=(axs R P z).natDegree:=by
  exact_mod_cast j
 omega
variable [Fintype ι]
lemma frq(R:Tri)(g:Irreducible R)
  (D w W q e d m:ℕ)(j:wd R D<=w)(f:ah1 0 q 1 d R)(k:d<=e)
  (ω:ι ↪ F)(y:ι->F[X])(u: ∀ i,(y i).natDegree<=q)(s:ι->ℕ)
  (h:(∑ i,(aM1 (s i) q e).card)<(aF8 D W q e R.natDegree).card +
   ∑ i,(aM1 (s i-Da R (ω i) (y i)) q (e-d)).card)
  (S:Finset F)(P:F->F[X])(A:F->Finset ι)(r:F->ℕ)
  (n: ∀ z∈S,(P z).natDegree<=D)
  (a: ∀ z∈S,triEval R z (P z)=0)
  (b: ∀ z∈S,axs R (P z) z≠0)
  (t: ∀ z∈S,r z<=m+1)
  (l: ∀ z∈S,∀ i∈A z,1<=Da R (ω i) (y i))
  (c: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)
  (o: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ i∈A z,((Da R (ω i) (y i)-1:ℕ):ℤ)) <
    (∑ i∈A z,(s i:ℤ))-W):
  ∑ z∈S,r z<=(R.natDegree-1)*d+R.natDegree*e:=by
 obtain⟨H,G,hH,hHw,hHdeg,hHyz,chb⟩:=
  fpX R g.ne_zero D W q e R.natDegree d f k ω y u s h
 have p:=hD9.fwg R H g hH hHdeg D w W d e m j hHw
  (uwg R q d f) (uwg H q e hHyz)
  ω y (fun i=>Da R (ω i) (y i)) s G S P A r n a b t l
  (fun _ _ i _=>djl R (ω i) (y i))
  (fun _ _ i _=>chb i) c o
 exact p.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)
end upF
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace hEf
open Polynomial ufW Fa ukO ecy ecz
 upF uwY u9l hCK BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
lemma fwg(R H:Tri)(E:Irreducible R)
  (M:H≠0)(n:H.natDegree<R.natDegree)
  (D w W d e m s:ℕ)(I:wd R D<=w)(G:wd H D<=W)
  (t: ∀ j a,((R.coeff j).coeff a).natDegree<=d)
  (q: ∀ j a,((H.coeff j).coeff a).natDegree<=e)
  (ω:ι ↪ F)(y:ι->F[X])(μ:ι->ℕ)(i:ι)
  (v:dy8 R H (ω i) (y i) s)
  (S:Finset F)(P:F->F[X])(A:F->Finset ι)(r:F->ℕ)
  (N: ∀ z∈S,(P z).natDegree<=D)
  (f: ∀ z∈S,triEval R z (P z)=0)
  (g: ∀ z∈S,axs R (P z) z≠0)
  (L: ∀ z∈S,r z<=m+1)
  (J: ∀ z∈S,∀ j∈A z,1<=μ j)
  (u: ∀ z∈S,∀ j∈A z,ahY R (ω j) (y j) (μ j))
  (h: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (l: ∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (Q: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ j∈A z,((μ j-1:ℕ):ℤ))<(s:ℤ)-W):
  ∑ z∈S,r z<=H.natDegree*d+R.natDegree*e:=by
 classical
 apply hTo R H E M n d e t q S P r m f g L
 intro z k ρ K
 have p:ρ<=m:=by have:=L z k;omega
 have C:i ∉ A z:=fun C=>l z k (h z k i C)
 let c:ι->ℕ:=fun j=>if j=i then s else 2*ρ*(μ j-1)
 apply hGq R H (P z) z D w W m ρ I G (N z k)
  ω (insert i (A z)) c
 ·intro j o
  rcases Finset.mem_insert.mp o with B | o
  ·subst j
   simp only[c,if_true]
   exact mLE R H (ω i) z (P z) (y i) s m ρ v (l z k)
    (f z k) p
  ·have x:j≠i:=fun B=>C (B ▸ o)
   simp only[c,if_neg x]
   simpa only[zero_add] using hTK R H (ω j) z (P z) (y j) (μ j) 0 m ρ
    (J z k j o) p (u z k j o) (fun a b O=>by omega)
    (h z k j o) (f z k) (g z k)
 ·rw[Finset.sum_insert C]
  have B: ∑ j∈A z,(c j:ℤ)=
    ∑ j∈A z,(2*(ρ:ℤ)*((μ j-1:ℕ):ℤ)):=by
   apply Finset.sum_congr rfl
   intro j o
   have x:j≠i:=fun B=>C (B ▸ o)
   simp[c,x]
  rw[B,<- Finset.mul_sum]
  simp only[c,if_true]
  have T:=Q z k ρ K
  nlinarith
end hEf
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace urO
open uwY flM
lemma l6y(s q d μ e:ℕ)(g:q*s+d<=e):
  6*((aM1 s q e).card:ℤ) -
   6*((aM1 (s-μ) q (e-d)).card:ℤ)<=u40 s q d μ e:=by
 by_cases c:μ<=s
 ·exact hBn s q d μ e c g
 have b:s<=μ:=by omega
 have f:=hBn s q d s e le_rfl g
 have a:(aM1 (s-μ) q (e-d)).card=0:=by
  simp[aM1,box,Nat.sub_eq_zero_of_le b]
 have j:(aM1 (s-s) q (e-d)).card=0:=by simp[aM1,box]
 rw[a,Nat.cast_zero,mul_zero,sub_zero]
 rw[j,Nat.cast_zero,mul_zero,sub_zero] at f
 apply f.trans
 apply le_of_sub_nonneg
 have h:(0:ℤ)<=((μ:ℤ)-s) *
   (6*s*e+3*d*(μ+s)+3*q*s*μ+6*s):=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast b)) (by positivity)
 convert h using 1<;>unfold u40<;>ring
def aBG(q d E σ μ:ℕ):ℤ:=
 6*μ*σ*E+3*((d:ℤ)-q*μ)*σ^2
def epr(q d σ μ:ℕ):ℕ:=
 6*μ*σ+3*d*σ+3*q*σ*μ^2
def enV(d μ:ℕ):ℕ:=3*d*μ^2
lemma l6x(T q d E σ μ:ℕ):
  u40 (T*σ) q d μ (T*E)=
   (T:ℤ)^2*aBG q d E σ μ+T*epr q d σ μ+enV d μ:=by
 unfold u40 aBG epr enV
 push_cast
 ring
lemma hJK(A:ℤ)(L B C T₀:ℕ)(e:A<L):
  ∃ T:ℕ,T₀<=T/\0<T /\
   (T:ℤ)^2*A+T*B+C<(T:ℤ)^2*L:=by
 let T:=T₀+B+C+1
 have f:(0:ℤ)<T:=by dsimp[T];positivity
 have d:(B:ℤ)+C<T:=by dsimp[T];push_cast;omega
 have g:(C:ℤ)<=T*C:=by
  have b:(1:ℤ)<=T:=by omega
  simpa using mul_le_mul_of_nonneg_right b (Nat.cast_nonneg C)
 have c:(T:ℤ)*B+C<T^2:=by
  have h:=mul_lt_mul_of_pos_left d f
  nlinarith
 have a:A+1<=(L:ℤ):=by omega
 refine⟨T,by dsimp[T];omega,by dsimp[T];omega, ?_⟩
 calc
  (T:ℤ)^2*A+T*B+C<T^2*A+T^2:=by linarith
  _=T^2*(A+1):=by ring
  _<=T^2*L:=mul_le_mul_of_nonneg_left a (sq_nonneg _)
lemma fpY{ι:Type*} [Fintype ι]
  (D q d h U E T₀:ℕ)(σ μ:ι->ℕ)(o:0<U)(m:0<E)
  (l: ∀ i,q*σ i<E)
  (a:(∑ i,aBG q d E (σ i) (μ i))<6*(h:ℤ)*U*E):
  ∃ T:ℕ,T₀<=T/\0<T/\d<=T*E /\
   (∑ i,(aM1 (T*σ i) q (T*E)).card) <
    (aF8 D (T*U) q (T*E) h).card +
     ∑ i,(aM1 (T*σ i-μ i) q (T*E-d)).card:=by
 classical
 let A:ℤ:= ∑ i,aBG q d E (σ i) (μ i)
 let L:ℕ:=6*h*U*E
 let B:ℕ:= ∑ i,epr q d (σ i) (μ i)
 let C:ℕ:= ∑ i,enV d (μ i)
 let K:ℕ:=6*h*h*(D*E+q*U)
 have f:A<(L:ℤ):=by simpa [A,L] using a
 obtain⟨T,hT,hTpos,hgap⟩:=hJK A L (B+K) C
  (T₀+h*D+q*h+d+1) f
 have j:h*D<=T*U:=by
  have e:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt o)
  omega
 have g:q*h<=T*E:=by
  have e:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt m)
  omega
 have k:d<=T*E:=by
  have e:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt m)
  omega
 have p: ∀ i,q*(T*σ i)+d<=T*E:=by
  intro i
  calc
   q*(T*σ i)+d<=q*(T*σ i)+T:=Nat.add_le_add_left (by omega) _
   _=T*(q*σ i+1):=by ring
   _<=T*E:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt (l i))
 have c:(∑ i,u40 (T*σ i) q d (μ i) (T*E))=
   (T:ℤ)^2*A+T*B+C:=by
  simp only[l6x,Finset.sum_add_distrib,<- Finset.mul_sum,A,B,C,
   Nat.cast_sum]
 have b:6*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ)=
   (T:ℤ)^2*L-T*K+6*q*(h:ℤ)^3*D:=by
  rw[Nat.cast_sub j,Nat.cast_sub g]
  dsimp[L,K]
  push_cast
  ring
 have n:(∑ i,u40 (T*σ i) q d (μ i) (T*E)) <
   6*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ):=by
  rw[c,b]
  have s:(0:ℤ)<=6*q*(h:ℤ)^3*D:=by positivity
  push_cast at hgap
  have e:(T:ℤ)*((B:ℤ)+(K:ℤ))=(T:ℤ)*(B:ℤ)+(T:ℤ)*(K:ℤ):=mul_add _ _ _
  linarith only[hgap,s,e]
 refine⟨T,by omega,hTpos,k, ?_⟩
 have r:=Finset.sum_le_sum fun i (_:i∈(Finset.univ:Finset ι))=>
  l6y (T*σ i) q d (μ i) (T*E) (p i)
 simp only[Finset.sum_sub_distrib,<- Finset.mul_sum] at r
 have u:(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ) <=
   (aF8 D (T*U) q (T*E) h).card:=by
  exact_mod_cast hE8 D (T*U) q (T*E) h
 have t:(∑ i,((aM1 (T*σ i) q (T*E)).card:ℤ)) <
   (aF8 D (T*U) q (T*E) h).card +
    ∑ i,((aM1 (T*σ i-μ i) q (T*E-d)).card:ℤ):=by
  linarith
 exact_mod_cast t
end urO
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace umQ
open Polynomial ufW Fa ukO upF urO
 BCHKSSubstitutionVanish
lemma hRX(n b:ℤ)(C T a ρ:ℕ)(o:0<=n)(k:0<b)
  (h:0<C)(j:0<T)(f:2*(a:ℤ)*n<=C*b)(e:ρ<T*a):
  2*(ρ:ℤ)*n<T*C*b:=by
 by_cases d:n=0
 ·rw[d,mul_zero]
  positivity
 have g:0<n:=by omega
 have c:(ρ:ℤ)<T*a:=by exact_mod_cast e
 have m:=mul_lt_mul_of_pos_right c (show 0<2*n by positivity)
 have l:=mul_le_mul_of_nonneg_left f (Nat.cast_nonneg T)
 nlinarith
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
noncomputable def axu (R:Tri)(ω:ι ↪ F)(y:ι->F[X])
  (A:Finset ι)(w D:ℕ):ℤ:=
 (w:ℤ)-D - ∑ i∈A,((Da R (ω i) (y i)-1:ℕ):ℤ)
def a66(σ:ι->ℕ)(A:Finset ι)(U:ℕ):ℤ:=(∑ i∈A,(σ i:ℤ))-U
lemma cpz(R:Tri)(r:Irreducible R)
  (D w q d U E C:ℕ)(o:wd R D<=w)(p:ah1 0 q 1 d R)
  (ω:ι ↪ F)(y:ι->F[X])(O: ∀ i,(y i).natDegree<=q)(σ:ι->ℕ)
  (M:0<U)(K:0<E)(t:0<C)(H: ∀ i,q*σ i<E)
  (l:(∑ i,aBG q d E (σ i) (Da R (ω i) (y i))) <
   6*(R.natDegree:ℤ)*U*E)
  (S:Finset F)(P:F->F[X])(A:F->Finset ι)(a:F->ℕ)
  (I: ∀ z∈S,(P z).natDegree<=D)
  (g: ∀ z∈S,triEval R z (P z)=0)
  (b: ∀ z∈S,axs R (P z) z≠0)
  (x: ∀ z∈S,∀ i∈A z,1<=Da R (ω i) (y i))
  (c: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)
  (N: ∀ z∈S,0<a66 σ (A z) U)
  (h: ∀ z∈S,2*(a z:ℤ)*axu R ω y (A z) w D <=
   C*a66 σ (A z) U):
  ∑ z∈S,a z<=R.natDegree*C*E:=by
 classical
 let μ:ι->ℕ:=fun i=>Da R (ω i) (y i)
 have v: ∀ i,q*(C*σ i)<C*E:=by
  intro i
  simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left (H i) t
 have e:(∑ i,aBG q d (C*E) (C*σ i) (μ i)) <
   6*(R.natDegree:ℤ)*(C*U)*(C*E):=by
  have k: ∀ i,aBG q d (C*E) (C*σ i) (μ i)=
    (C:ℤ)^2*aBG q d E (σ i) (μ i):=by
   intro i
   unfold aBG
   push_cast
   ring
  rw[Finset.sum_congr rfl (fun i _=>k i),<- Finset.mul_sum]
  have J:=mul_lt_mul_of_pos_left l (show 0<(C:ℤ)^2 by positivity)
  convert J using 1<;>push_cast<;>ring
 let B:=(R.natDegree-1)*d
 obtain⟨T,hTB,hT,hde,hdim⟩:=fpY D q d R.natDegree
  (C*U) (C*E) (B+1) (fun i=>C*σ i) μ
  (Nat.mul_pos t M) (Nat.mul_pos t K) v e
 let m:=T * ∑ z∈S,a z
 have L: ∀ z∈S,0<=axu R ω y (A z) w D:=by
  intro z j
  exact hN2 R (P z) z D w o (I z j) (b z j) ω y (A z) μ
   (fun i _=>djl R (ω i) (y i)) (c z j)
 have u:=frq R r D w (T*(C*U)) q (T*(C*E)) d m
  o p hde ω y O (fun i=>T*(C*σ i)) hdim S P A (fun z=>T*a z)
  I g b (fun z j=> ?_) x c (fun z j ρ G=> ?_)
 ·rw[<- Finset.mul_sum] at u
  change T*(∑ z∈S,a z)<=B+R.natDegree*(T*(C*E)) at u
  rw[show R.natDegree*(T*(C*E))=T*(R.natDegree*C*E) by ring] at u
  by_contra Q
  have n:R.natDegree*C*E+1 <= ∑ z∈S,a z:=by omega
  have s:=Nat.mul_le_mul_left T n
  rw[Nat.mul_add,Nat.mul_one] at s
  omega
 ·have f:a z <= ∑ z∈S,a z:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) j
  have J:=Nat.mul_le_mul_left T f
  dsimp[m]
  omega
 ·have k:(∑ i∈A z,((T*(C*σ i):ℕ):ℤ))-(T*(C*U):ℕ)=
    (T:ℤ)*C*a66 σ (A z) U:=by
   unfold a66
   simp only[Nat.cast_mul,<- Finset.mul_sum]
   ring
  rw[k]
  exact hRX (axu R ω y (A z) w D) (a66 σ (A z) U)
   C T (a z) ρ (L z j) (N z j) t hT (h z j) G
end umQ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hEc
open uwY
end hEc
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace lgq
open Polynomial ufW Fa ukO upF umQ
 hEc BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
end lgq
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hEe
open Polynomial Fa u9l
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma lNw(R:Tri)(a:Irreducible R)(g:1<=R.natDegree)
  (x:F)(y:F[X]):
  ∃ (ν:ℕ)(R'':Polynomial (Polynomial F)),ν<=R.natDegree /\
   (ad8 R x y).map (Polynomial.constantCoeff (R:=Polynomial F))=
    Polynomial.X^ν*R''/\R''.coeff 0≠0:=by
 let Q:=(ad8 R x y).map (Polynomial.constantCoeff (R:=Polynomial F))
 have c:Q=(GU R x).comp (Polynomial.X+Polynomial.C y):=by
  refine Polynomial.ext_iff.2 fun b=> ?_
  simpa [Q,Polynomial.coeff_zero_eq_eval_zero] using dii R x y b
 have e:Q≠0:=by
  rw[c]
  exact comp_X_add_C_ne_zero_iff.mpr (fpU a g x)
 have f:Polynomial.X^Q.natTrailingDegree∣Q:=
  Polynomial.X_pow_dvd_iff.mpr (fun _ h=>Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h)
 obtain⟨R'',hR''⟩:=f
 refine⟨Q.natTrailingDegree,R'', ?_,hR'', ?_⟩
 ·exact Q.natTrailingDegree_le_natDegree.trans
   (Polynomial.natDegree_map_le.trans (egk R x y))
 ·have j:=Polynomial.coeff_natTrailingDegree_ne_zero.mpr e
  have d:=congrArg (fun G:Polynomial (Polynomial F)=>G.coeff Q.natTrailingDegree) hR''
  simp only[Polynomial.coeff_X_pow_mul',le_refl,if_true,Nat.sub_self] at d
  rwa [<- d]
end hEe
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9m
def bE7(h q d μ:ℕ):ℕ:=2*h*d/(h-μ)+2*q*h+1
lemma lKz(h q d μ:ℕ)(a:μ<h):
  2*h*d<(h-μ)*bE7 h q d μ:=by
 have b:=Nat.lt_mul_div_succ (2*h*d) (Nat.sub_pos_of_lt a)
 exact b.trans_le (Nat.mul_le_mul_left _ (by unfold bE7;omega))
lemma lew(h q d μ:ℕ):q*(2*h)<bE7 h q d μ:=by
 calc
  q*(2*h)=2*q*h:=by ring
  _<=2*h*d/(h-μ)+2*q*h:=Nat.le_add_left _ _
  _<bE7 h q d μ:=Nat.lt_succ_self _
lemma leu(h q d μ:ℕ)(e:0<h)(a:μ<h):
  urO.aBG q d (bE7 h q d μ) (2*h) μ <
   6*(h:ℤ)*(h+μ)*bE7 h q d μ:=by
 have c:2*(h:ℤ)*d<((h:ℤ)-μ)*bE7 h q d μ:=by
  have b:=lKz h q d μ a
  zify [a.le] at b
  exact b
 have f:=mul_lt_mul_of_pos_left c (show 0<6*(h:ℤ) by positivity)
 unfold urO.aBG
 push_cast
 have g:(0:ℤ)<=12*h^2*q*μ:=by positivity
 nlinarith
lemma lKA(h q d μ:ℕ)(a:q*h<=d)(b:1<=d):
  (h-μ)*bE7 h q d μ<=5*h*d:=by
 have f:=Nat.mul_div_le (2*h*d) (h-μ)
 have e:h-μ<=h:=Nat.sub_le _ _
 have g:=Nat.mul_le_mul e a
 have c:=Nat.mul_le_mul_left h b
 unfold bE7
 nlinarith
end u9m
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hEd
open Polynomial ufW Fa ukO umQ
 u9m BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
lemma l2R(R:Tri)(f:Irreducible R)(L:1<=R.natDegree)
  (D w q d C:ℕ)(J:1<=d)(r:q*R.natDegree<=d)(G:0<C)
  (p:wd R D<=w)(m:ah1 0 q 1 d R)
  (ω:ι ↪ F)(y:ι->F[X])(Q: ∀ j,(y j).natDegree<=q)(i:ι)
  (S:Finset F)(P:F->F[X])(A:F->Finset ι)(τ:F->ℕ)
  (H: ∀ z∈S,(P z).natDegree<=D)
  (b: ∀ z∈S,triEval R z (P z)=0)
  (c: ∀ z∈S,axs R (P z) z≠0)
  (u: ∀ z∈S,∀ j∈A z,1<=Da R (ω j) (y j))
  (e: ∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (M: ∀ z∈S,i∈A z)
  (x: ∀ z∈S,2*(τ z:ℤ)*axu R ω y (A z) w D<=C):
  ∑ z∈S,τ z*(R.natDegree-Da R (ω i) (y i))^2 <=
   5*C*R.natDegree^2*d:=by
 classical
 let h:=R.natDegree
 let μ:=Da R (ω i) (y i)
 change∑z∈S,τ z*(h-μ)^2<=5*C*h^2*d
 have n:μ<=h:=uy0 f L (ω i) (y i)
 by_cases g:μ=h
 ·simp[g]
 have a:μ<h:=by omega
 let σ:ι->ℕ:=fun j=>if j=i then 2*h else 0
 let U:=h+μ
 let E:=bE7 h q d μ
 have v: ∀ j,q*σ j<E:=by
  intro j
  by_cases o:j=i
  ·simpa [σ,o] using lew h q d μ
  ·simp only[σ,if_neg o,Nat.mul_zero]
   exact Nat.succ_pos _
 have k:(∑ j,urO.aBG q d E (σ j) (Da R (ω j) (y j))) <
   6*(h:ℤ)*U*E:=by
  have K:(∑ j,urO.aBG q d E (σ j) (Da R (ω j) (y j)))=
    urO.aBG q d E (2*h) μ:=by
   have t: ∀ j,urO.aBG q d E (σ j) (Da R (ω j) (y j))=
     if j=i then urO.aBG q d E (2*h) μ else 0:=by
    intro j
    by_cases o:j=i<;>simp[σ,o,μ,urO.aBG]
   simp_rw[t]
   simp
  rw[K]
  exact leu h q d μ (by omega) a
 have B: ∀ z∈S,a66 σ (A z) U=(h-μ:ℕ):=by
  intro z l
  have O: ∑ j∈A z,σ j=2*h:=by simp[σ,M z l]
  have s: ∑ j∈A z,(σ j:ℤ)=2*h:=by exact_mod_cast O
  unfold a66
  rw[s,Nat.cast_sub n]
  dsimp[U]
  push_cast
  ring
 have I:=umQ.cpz R f D w q d U E (C*(h-μ)) p m
  ω y Q σ (by dsimp[U,h];omega) (by exact Nat.succ_pos _)
  (Nat.mul_pos G (Nat.sub_pos_of_lt a)) v k S P A
  (fun z=>τ z*(h-μ)^2) H b c u e (fun z l=> ?_) (fun z l=> ?_)
 ·have N:=lKA h q d μ r J
  apply I.trans
  calc
   h*(C*(h-μ))*E=(C*h)*((h-μ)*E):=by ring
   _<=(C*h)*(5*h*d):=Nat.mul_le_mul_left _ N
   _=_:=by ring
 ·rw[B z l]
  exact_mod_cast Nat.sub_pos_of_lt a
 ·rw[B z l]
  have t:=mul_le_mul_of_nonneg_right (x z l)
   (show 0<=((h-μ:ℕ):ℤ)^2 by positivity)
  push_cast
  nlinarith only[t]
end hEd
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uoM
open Polynomial ufW Fa ukO umQ
 hEd BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
noncomputable def mass (h:ℕ)(μ:ι->ℕ)(A:Finset ι):ℕ:=by
 classical
 exact∑i,if i∈A then (h-μ i)^2 else μ i^2
lemma les(R:Tri)(g:Irreducible R)(t:1<=R.natDegree)
  (D w q d:ℕ)(s:1<=d)(m:q*R.natDegree<=d)
  (k:wd R D<=w)(f:ah1 0 q 1 d R)
  (ω:ι ↪ F)(y:ι->F[X])(C: ∀ j,(y j).natDegree<=q)
  (z:F)(P:F[X])(A:Finset ι)(r:P.natDegree<=D)
  (b:triEval R z P=0)(c:axs R P z≠0)
  (n: ∀ j∈A,1<=Da R (ω j) (y j))
  (e: ∀ j∈A,P.eval (ω j)=(y j).eval z)
  (i:ι)(u:i∈A)(a:Da R (ω i) (y i)<R.natDegree):
  0<axu R ω y A w D:=by
 classical
 by_contra x
 have l:axu R ω y A w D<=0:=le_of_not_gt x
 let M:=5*R.natDegree^2*d+1
 have o:=l2R R g t D w q d 1 s m (by norm_num) k f ω y C i
  ({z}:Finset F) (fun _=>P) (fun _=>A) (fun _=>M)
  (fun _ _=>r) (fun v h=>by simpa [Finset.mem_singleton.mp h] using b)
  (fun v h=>by simpa [Finset.mem_singleton.mp h] using c) (fun _ _=>n)
  (fun v h=>by simpa [Finset.mem_singleton.mp h] using e)
  (fun _ _=>u) (fun _ _=> ?_)
 ·simp only[Finset.sum_singleton,mul_one] at o
  have B:1<=(R.natDegree-Da R (ω i) (y i))^2:=by
   have E:=Nat.sub_pos_of_lt a
   nlinarith
  have p:=Nat.mul_le_mul_left M B
  dsimp[M] at o p
  nlinarith
 ·have p:=mul_nonpos_of_nonneg_of_nonpos (show 0<=2*(M:ℤ) by positivity) l
  omega
end uoM
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u6A
open uoM
variable {ι:Type*} [Fintype ι]
lemma ekM(h:ℕ)(μ:ι->ℕ)(A:Finset ι)(a: ∀ i,μ i<=h):
  (mass h μ A:ℤ)=(h:ℤ)^2*A.card-2*h*(∑ i∈A,(μ i:ℤ)) +
   ∑ i,(μ i:ℤ)^2:=by
 classical
 have c: ∀ i,((if i∈A then (h-μ i)^2 else μ i^2:ℕ):ℤ)=
   (if i∈A then (h:ℤ)^2-2*h*μ i else 0)+(μ i:ℤ)^2:=by
  intro i
  by_cases b:i∈A
  ·simp only[if_pos b,Nat.cast_pow,Nat.cast_sub (a i)]
   ring
  ·simp[b]
 simp only[mass,Nat.cast_sum,c,Finset.sum_add_distrib,Finset.sum_ite_mem,
  Finset.univ_inter,Finset.sum_const_zero,add_zero,Finset.sum_sub_distrib,
  Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum]
 ring
lemma cN0(μ:ι->ℕ)(A:Finset ι)(w D:ℕ)
  (a: ∀ i∈A,1<=μ i):
  (w:ℤ)-D - ∑ i∈A,((μ i-1:ℕ):ℤ)=
   (w:ℤ)-D-(∑ i∈A,(μ i:ℤ))+A.card:=by
 have b:(∑ i∈A,((μ i-1:ℕ):ℤ))=(∑ i∈A,(μ i:ℤ))-A.card:=by
  calc
   _= ∑ i∈A,((μ i:ℤ)-1):=Finset.sum_congr rfl (fun i c=>by
     simp[Nat.cast_sub (a i c)])
   _=_:=by simp[Finset.sum_sub_distrib]
 rw[b]
 ring
end u6A
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace lgr
open Polynomial ufW Fa ukO umQ
 uoM BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
end lgr
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9k
open urO
def parameter(h q Q β:ℕ):ℕ:=8*h*Q/β+4*q*h+1
lemma l9K(h q Q β:ℕ):0<parameter h q Q β:=by
 exact Nat.succ_pos _
lemma l9L(h q Q β:ℕ):q*(4*h)<parameter h q Q β:=by
 calc
  q*(4*h)=4*q*h:=by ring
  _<=8*h*Q/β+4*q*h:=Nat.le_add_left _ _
  _<parameter h q Q β:=Nat.lt_succ_self _
lemma l9J(h q Q β:ℕ)(a:0<β):8*h*Q<β*parameter h q Q β:=by
 have b:=Nat.mod_lt (8*h*Q) a
 calc
  8*h*Q=β*(8*h*Q/β)+(8*h*Q) % β:=(Nat.div_add_mod _ _).symm
  _<β*(8*h*Q/β)+β:=Nat.add_lt_add_left b _
  _=β*(8*h*Q/β+1):=by ring
  _<=β*parameter h q Q β:=Nat.mul_le_mul_left β (by unfold parameter;omega)
lemma lZ2{ι:Type*} [Fintype ι](h q d Q β:ℕ)(μ:ι->ℕ)
  (g:0<h)(b:0<β)
  (e:(Q:ℤ)= ∑ i,((d:ℤ)-q*μ i)):
  (∑ i,aBG q d (parameter h q Q β) (4*h) (μ i)) <
   6*(h:ℤ)*(4*(∑ i,μ i)+β)*parameter h q Q β:=by
 let E:=parameter h q Q β
 have a: ∀ i,aBG q d E (4*h) (μ i)=
   24*(h:ℤ)*E*μ i+48*(h:ℤ)^2*((d:ℤ)-q*μ i):=by
  intro i
  unfold aBG
  push_cast
  ring
 change (∑ i,aBG q d E (4*h) (μ i))<_
 rw[Finset.sum_congr rfl (fun i _=>a i),Finset.sum_add_distrib,
  <- Finset.mul_sum,<- Finset.mul_sum,<- e]
 have f:8*(h:ℤ)*Q<β*E:=by exact_mod_cast l9J h q Q β b
 have c:=mul_lt_mul_of_pos_left f (show 0<6*(h:ℤ) by positivity)
 push_cast
 nlinarith
end u9k
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ecg
open Polynomial ufW Fa ukO umQ u9k
 BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
lemma flD(R:Tri)(b:R≠0)(q d:ℕ)(e:ah1 0 q 1 d R):
  q*R.natDegree<=d:=by
 have c:R.coeff R.natDegree≠0:=by simpa using Polynomial.leadingCoeff_ne_zero.mpr b
 obtain⟨a,ha⟩:=Polynomial.nonempty_support_iff.mpr c
 obtain⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
 have h:=e a R.natDegree l (Polynomial.mem_support_iff.mp hl)
 omega
end ecg
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace urq
open Polynomial ufW Fa unf ut7 upF
 BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma l0o(R:Tri)(x:F)(y:F[X])(q d:ℕ)
  (a:ah1 0 q 1 d R)(b:y.natDegree<=q):(bsN R x y).natDegree<=d:=by
 rw[hyY]
 exact uwg _ q d (uw4 R x y q d a b) 0 0
lemma hCZ(R:Tri)(j:R≠0)(q d n:ℕ)(l:ah1 0 q 1 d R)
  (k:Fintype.card ι<=n)(ω:ι ↪ F)(y:ι->F[X])(m: ∀ i,(y i).natDegree<=q)
  (S:Finset F)(P:F->F[X])(A:F->Finset ι)
  (a: ∀ z∈S,triEval R z (P z)=0)
  (c: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z):
  (S.filter fun z=> ¬ A z⊆lam ω y R).card<=n*d:=by
 classical
 have f:=mJo ω y R j d
  (fun i=>l0o R (ω i) (y i) q d l (m i)) S P A a c
 have e:(S.filter fun z=> ¬ A z⊆lam ω y R).card <=
   ∑ z∈S,(A z \ lam ω y R).card:=by
  rw[Finset.card_filter]
  apply Finset.sum_le_sum
  intro z _
  by_cases h:A z⊆lam ω y R
  ·simp[h]
  ·have g:(A z \ lam ω y R).Nonempty:=Finset.sdiff_nonempty.mpr h
   simpa [h] using (Finset.card_pos.mpr g:0<(A z \ lam ω y R).card)
 have b:(Finset.univ \ lam ω y R).card<=n:=(Finset.card_le_univ _).trans k
 exact e.trans (f.trans (Nat.mul_le_mul_right d b))
end urq
namespace hD7
variable {ι:Type*} [Fintype ι]
end hD7
namespace urp
open Polynomial ufW ukO upF uoN
 BCHKSSubstitutionVanish
variable {F:Type} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma lvh(R:Tri)(q d:ℕ)(e:ah1 0 q 1 d R):
  ah1 0 q 1 d (Polynomial.derivative R):=by
 intro a b l c
 have f:c3 (Polynomial.derivative R) a b l=c3 R a (b+1) l*((b:F)+1):=by
  unfold c3
  rw[Polynomial.coeff_derivative]
  rw[show ((b:Polynomial (Polynomial F))+1)=
   Polynomial.C (Polynomial.C ((b:F)+1)) by simp]
  rw[Polynomial.coeff_mul_C,Polynomial.coeff_mul_C]
 rw[f] at c
 have h:=e a (b+1) l (left_ne_zero_of_mul c)
 nlinarith
lemma lve(R:Tri)(w:ℕ)(a: ∀ j,(R.coeff j).natDegree<=w)(j:ℕ):
  ((Polynomial.derivative R).coeff j).natDegree<=w:=by
 rw[Polynomial.coeff_derivative]
 calc
  (R.coeff (j+1)*((j:Polynomial (Polynomial F))+1)).natDegree <=
    (R.coeff (j+1)).natDegree+((j:Polynomial (Polynomial F))+1).natDegree:=
   Polynomial.natDegree_mul_le
  _<=w+0:=by
   apply Nat.add_le_add (a (j+1))
   rw[show ((j:Polynomial (Polynomial F))+1)=
    Polynomial.C ((j:Polynomial F)+1) by simp]
   simp
  _=w:=by omega
variable [Fintype F] [DecidableEq F]
lemma hCX(R:Tri)(f:Irreducible R)(p:0<R.natDegree)
  (g:Polynomial.derivative R≠0)(D w q d:ℕ)
  (h:Fe.Gl.tG R D<=w)(b:ah1 0 q 1 d R)
  (m:2*R.natDegree*w<Fintype.card F)
  (S:Finset F)(P:F->F[X])(a: ∀ z∈S,triEval R z (P z)=0):
  (S.filter fun z=>axs R (P z) z=0).card<=2*R.natDegree*d:=by
 have e:(Polynomial.derivative R).natDegree<R.natDegree:=
  Polynomial.natDegree_derivative_lt (by omega)
 have c: ¬ R∣Polynomial.derivative R:=by
  intro o
  have r:=Polynomial.natDegree_le_of_dvd o g
  omega
 have l: ∀ j,(R.coeff j).natDegree<=w:=
  fun j=>(u32 R D j).trans h
 have n:=ed5 R (Polynomial.derivative R) f p c d d w
  (uwg R q d b)
  (uwg _ q d (lvh R q d b))
  l (lve R w l) ?_
  (S.filter fun z=>axs R (P z) z=0) P (fun z k=> ?_)
 ·calc
   _<=(Polynomial.derivative R).natDegree*d+R.natDegree*d:=n
   _<=R.natDegree*d+R.natDegree*d:=
    Nat.add_le_add_right (Nat.mul_le_mul_right d (Nat.le_of_lt e)) _
   _=_:=by ring
 ·calc
   ((Polynomial.derivative R).natDegree+R.natDegree)*w<=(2*R.natDegree)*w:=
    Nat.mul_le_mul_right w (by omega)
   _<_:=m
 ·obtain⟨k,hzero⟩:=Finset.mem_filter.mp k
  exact⟨a z k,hzero⟩
end urp
namespace urs
open Polynomial ufW Fa unf ukO
 urq urp BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
noncomputable def bsx (R:Tri)(ω:ι ↪ F)(y:ι->F[X]):Finset ι:=
 Finset.univ.filter fun i=>Da R (ω i) (y i)=R.natDegree
end urs
namespace lgp
open Polynomial ufW Fa unf uiw ukO
 hD7 urq urp BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
end lgp
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace urr
open Polynomial ufW Fa uiw
section CoefficientMap
variable {A B:Type*} [CommRing A] [CommRing B]
lemma hUt(f:A →+* B)(a:Function.Injective f)
  (R:Polynomial (Polynomial A))(D:ℕ):
  Fe.Gl.tG (R.map (Polynomial.mapRingHom f)) D=
   Fe.Gl.tG R D:=by
 unfold Fe.Gl.tG
 rw[Polynomial.support_map_of_injective R (Polynomial.map_injective _ a)]
 apply Finset.sup_congr rfl
 intro j _
 rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.natDegree_map_eq_of_injective a]
lemma fUq(f:A →+* B)(h:Function.Injective f)
  (R:Polynomial (Polynomial A))(g:R≠0):
  api (R.map (Polynomial.mapRingHom f))=api R:=by
 have c:R.map (Polynomial.mapRingHom f)≠0:=
  (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ h)).mpr g
 apply le_antisymm
 ·apply(u7c g).mpr
  intro a b d
  have e:=(u7c c).mp le_rfl a b d
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom] at e
  apply h
  simpa using e
 ·apply(u7c c).mpr
  intro a b d
  have e:=(u7c g).mp le_rfl a b d
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,e,map_zero]
lemma fRb(f:A →+* B)(R:Polynomial (Polynomial A))(x y:A):
  (Polynomial.Bivariate.shift R x y).map (Polynomial.mapRingHom f)=
   Polynomial.Bivariate.shift (R.map (Polynomial.mapRingHom f)) (f x) (f y):=by
 have a: ∀ p:Polynomial A,(p.comp (Polynomial.X+Polynomial.C x)).map f=
   (p.map f).comp (Polynomial.X+Polynomial.C (f x)):=by
  intro p
  rw[Polynomial.map_comp]
  simp
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>
   simpa [Polynomial.Bivariate.shift] using congrArg₂ (· + ·) hR hS
 | monomial j p=>
   simp[Polynomial.Bivariate.shift,Polynomial.monomial_comp,a]
end CoefficientMap
section Frobenius
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def bse:Tri →+* Tri:=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.expand F 2).toRingHom)
lemma fuz(R:Tri):bse (aID R)=R^2:=by
 have a:bse.comp aID=frobenius Tri 2:=by
  ext c<;>simp[bse,aID,frobenius_def]
 simpa [frobenius_def] using RingHom.congr_fun a R
lemma lRP{R:Tri}(a:R≠0):aID R≠0:=by
 intro b
 have h:=fuz R
 rw[b,map_zero] at h
 exact pow_ne_zero 2 a h.symm
lemma hDr(R:Tri)(a:R≠0)(D:ℕ):
  Fe.Gl.tG (aID R) D=
   2*Fe.Gl.tG R D:=by
 have b:Function.Injective ((Polynomial.expand F 2).toRingHom:F[X]->F[X]):=
  Polynomial.expand_injective (by norm_num)
 rw[<- hUt (Polynomial.expand F 2).toRingHom b (aID R) D]
 change Fe.Gl.tG (bse (aID R)) D=_
 rw[fuz,fwS R a D 2]
lemma hDb(R:Tri)(q d:ℕ)
  (f:ah1 0 q 1 d (aID R)):ah1 0 (2*q) 1 d R:=by
 intro a b l e
 have c:c3 (aID R) (a*2) (b*2) l≠0:=by
  unfold c3
  rw[lpf,Polynomial.coeff_map]
  exact fun g=>e (by simpa [c3] using g)
 have h:=f (a*2) (b*2) l c
 nlinarith
lemma flC(R:Tri)(c:R≠0)(x:F)(y:F[X]):
  Da (aID R) x y=2*Da R x (Polynomial.expand F 2 y):=by
 let f:F[X] →+* F[X]:=(Polynomial.expand F 2).toRingHom
 have d:Function.Injective f:=Polynomial.expand_injective (by norm_num)
 have b:(ad8 (aID R) x y).map (Polynomial.mapRingHom f)=
   ad8 (R^2) x (Polynomial.expand F 2 y):=by
  change (Polynomial.Bivariate.shift (aID R) (Polynomial.C x) y).map
   (Polynomial.mapRingHom f)=_
  rw[fRb]
  have e:f (Polynomial.C x)=Polynomial.C x:=by simp[f]
  rw[e]
  change ad8 (bse (aID R)) x (Polynomial.expand F 2 y)=_
  rw[fuz]
 have a:=fUq f d (ad8 (aID R) x y)
  ((u4k _ x y).not.mpr (lRP c))
 rw[b] at a
 change Da (R^2) x (Polynomial.expand F 2 y)=Da (aID R) x y at a
 rw[dig c] at a
 exact a.symm
end Frobenius
end urr
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace flq
open Polynomial ufW Fa ukO upF ecg
 urr
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [PerfectRing F 2]
 [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
local notation "ev" => BCHKSSubstitutionVanish.triEval
lemma hDE(R:Tri)(e:R≠0)(q d:ℕ)(h:0<q)
  (c:ah1 0 q 1 d R):Fe.YZ.uiM R 1<=2*d:=by
 have k:=flD R e q d c
 have l:R.natDegree<=d:=by
  have m:=Nat.mul_le_mul_right R.natDegree (Nat.succ_le_of_lt h)
  nlinarith
 unfold Fe.YZ.uiM
 apply Finset.sup_le
 intro j f
 have g:j<=R.natDegree:=Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp f)
 have b:Polynomial.Bivariate.degreeX (R.coeff j)<=d:=by
  unfold Polynomial.Bivariate.degreeX
  apply Finset.sup_le
  intro a _
  exact uwg R q d c j a
 omega
end flq
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace k4c
open Polynomial ufW Fa ukO urr urs
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [PerfectRing F 2]
 [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
local notation "ev" => BCHKSSubstitutionVanish.triEval
lemma k4j(R:Tri)(a:R≠0)(ω:ι ↪ F)(y:ι->F[X]):
  bsx (aID R) ω y=bsx R ω (fun i=>Polynomial.expand F 2 (y i)):=by
 ext i
 simp only[bsx,Finset.mem_filter,Finset.mem_univ,true_and,
  ecq,flC R a]
 omega
