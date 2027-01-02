import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 600000
set_option maxRecDepth 1024
namespace ProximityPrize.SubmissionBinaryLower
namespace lY
open Polynomial ubi ubw umb
open ubl
open ubx (A)
open NQ Og u3W
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
noncomputable def bmI (p:Fld[X]):Fld[X]:=
 p.map (byZ Fld).symm.toRingHom
lemma drx(p:Fld[X]):(bmI p)^2=p.comp (X^2):=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>
   have d:(2:Fld[X])=0:=CharTwo.two_eq_zero
   unfold bmI at ha hb ⊢
   rw[Polynomial.map_add,add_comp,<- ha,<- hb]
   calc
    (a.map _+b.map _)^2=a.map _^2+2*a.map _*b.map _+b.map _^2:=by ring
    _=a.map _^2+b.map _^2:=by rw[d];ring
 | monomial n c=>
   unfold bmI
   rw[map_monomial,monomial_comp,monomial_pow]
   change (monomial (n*2)) (((byZ Fld).symm c)^2)=C c*(X^2)^n
   rw[dik,<- pow_mul,mul_comm 2 n,C_mul_X_pow_eq_monomial]
lemma hSY(p:Fld[X]):bmI p=0↔p=0:=by
 unfold bmI
 exact Polynomial.map_eq_zero_iff (byZ Fld).symm.injective
lemma l4R(p:Fld[X]):(bmI p).natDegree=p.natDegree:=by
 unfold bmI
 exact Polynomial.natDegree_map_eq_of_injective (byZ Fld).symm.injective p
lemma utY{R:Type*} [CommRing R](p:R[X])(n:ℕ):
  (p.comp (X^2)).coeff (2*n)=p.coeff n:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>rw[add_comp,coeff_add,coeff_add,ha,hb]
 | monomial m c=>
   rw[monomial_comp,<- pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
   by_cases h:m=n
   ·subst h;simp
   ·have d:2*m≠2*n:=by omega
    simp[h,d]
lemma uvd{R:Type*} [CommRing R](p:R[X])(n:ℕ):
  (p.comp (X^2)).coeff (2*n+1)=0:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>rw[add_comp,coeff_add,ha,hb,add_zero]
 | monomial m c=>
   rw[monomial_comp,<- pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
   have h:2*m≠2*n+1:=by omega
   simp[h]
lemma uhb{R:Type*} [CommRing R](p:R[X]):p.comp (X^2)=0↔p=0:=by
 constructor
 ·intro h;ext n
  have:=congrArg (fun q:R[X]=>q.coeff (2*n)) h
  rw[utY,coeff_zero] at this
  exact this
 ·rintro rfl;simp
lemma ujX{R:Type*} [CommRing R] [IsDomain R](p:R[X]):
  (p.comp (X^2)).natDegree=2*p.natDegree:=by
 rw[natDegree_comp,natDegree_X_pow,mul_comm]
lemma u6U{R:Type*} [CommRing R](A B:R[X])(n:ℕ):
  (A.comp (X^2)+X*B.comp (X^2)).coeff n =
   if n % 2=0 then A.coeff (n/2) else B.coeff (n/2):=by
 rw[coeff_add]
 by_cases h:n % 2=0
 ·simp only[h, ↓reduceIte]
  have a:n=2*(n/2):=by omega
  conv_lhs=>rw[a]
  rw[utY]
  cases h0:n/2 with
  | zero=>simp
  | succ m=>
    have b:2*(m+1)=(2*m+1)+1:=by omega
    rw[b,coeff_X_mul,uvd,add_zero]
 ·simp only[h, ↓reduceIte]
  have a:n=2*(n/2)+1:=by omega
  conv_lhs=>rw[a]
  rw[uvd,zero_add,coeff_X_mul,utY]
lemma lM2{R:Type*} [CommRing R](A B:R[X]):
  A.comp (X^2)+X*B.comp (X^2)=0↔A=0/\B=0:=by
 constructor
 ·intro h
  constructor<;>ext n
  ·have:=congrArg (fun q:R[X]=>q.coeff (2*n)) h
   rw[u6U,coeff_zero] at this
   have b:(2*n) % 2=0:=by omega
   have a:(2*n)/2=n:=by omega
   simpa [b,a] using this
  ·have:=congrArg (fun q:R[X]=>q.coeff (2*n+1)) h
   rw[u6U,coeff_zero] at this
   have b: ¬ (2*n+1) % 2=0:=by omega
   have a:(2*n+1)/2=n:=by omega
   simpa [b,a] using this
 ·rintro⟨rfl,rfl⟩;simp
lemma m1e{R:Type*} [CommRing R](A B:R[X])(a:B≠0):
  2*B.natDegree+1<=(A.comp (X^2)+X*B.comp (X^2)).natDegree:=by
 apply le_natDegree_of_ne_zero
 rw[u6U]
 have c: ¬ (2*B.natDegree+1) % 2=0:=by omega
 have b:(2*B.natDegree+1)/2=B.natDegree:=by omega
 simp only[c,b, ↓reduceIte]
 exact leadingCoeff_ne_zero.mpr a
open Classical in
lemma egV{R:Type*} [CommRing R] [IsDomain R](A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).natDegree <=
   max (2*A.natDegree) (if B=0 then 0 else 2*B.natDegree+1):=by
 refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·rw[ujX];exact le_max_left _ _
 ·by_cases a:B=0
  ·simp[a]
  ·simp only[a, ↓reduceIte]
   have b:B.comp (X^2)≠0:=mt (uhb B).mp a
   rw[natDegree_X_mul b,ujX];exact le_max_right _ _
lemma uwl{R:Type*} [CommRing R] [CharP R 2](p:R[X]):
  (p.comp (X^2)).derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_zero]
 by_cases h:(n+1) % 2=0
 ·have a:((n:R)+1)=0:=by
   have b:n+1=2*((n+1)/2):=by omega
   have c:(2:R)=0:=CharTwo.two_eq_zero
   calc
    (n:R)+1=((n+1:ℕ):R):=by push_cast;rfl
    _=((2*((n+1)/2):ℕ):R):=congrArg Nat.cast b
    _=(2:R)*(((n+1)/2:ℕ):R):=by push_cast;rfl
    _=0:=by rw[c,zero_mul]
  rw[a,mul_zero]
 ·have d:n+1=2*((n+1)/2)+1:=by omega
  rw[d,uvd,zero_mul]
lemma fpP{R:Type*} [CommRing R] [CharP R 2](A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).derivative=B.comp (X^2):=by
 rw[derivative_add,uwl,zero_add,derivative_mul,derivative_X,one_mul,
  uwl,mul_zero,add_zero]
noncomputable def bGo {F:Type*} [Semiring F](p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k))
noncomputable def cTP {F:Type*} [Semiring F](p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k+1))
lemma lp3{F:Type*} [Semiring F](p:F[X])(k:ℕ):
  (bGo p).coeff k=p.coeff (2*k):=by
 unfold bGo;rw[udi]
 by_cases c:k<p.natDegree/2+1
 ·rw[Finset.sum_eq_single k]
  ·simp
  ·intro m _ b;simp[coeff_monomial,b]
  ·intro a;exact absurd (Finset.mem_range.mpr c) a
 ·rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m d
  have:=Finset.mem_range.mp d
  simp[coeff_monomial,show m≠k by omega]
lemma lp7{F:Type*} [Semiring F](p:F[X])(k:ℕ):
  (cTP p).coeff k=p.coeff (2*k+1):=by
 unfold cTP;rw[udi]
 by_cases c:k<p.natDegree/2+1
 ·rw[Finset.sum_eq_single k]
  ·simp
  ·intro m _ b;simp[coeff_monomial,b]
  ·intro a;exact absurd (Finset.mem_range.mpr c) a
 ·rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m d
  have:=Finset.mem_range.mp d
  simp[coeff_monomial,show m≠k by omega]
lemma hJH{R:Type*} [CommRing R](p:R[X]):
  (bGo p).comp (X^2)+X*(cTP p).comp (X^2)=p:=by
 ext n
 rw[u6U,lp3,lp7]
 split_ifs with h
 ·rw[show 2*(n/2)=n by omega]
 ·rw[show 2*(n/2)+1=n by omega]
lemma uiP(p:Fld[X]):p.derivative=0↔∃ q:Fld[X],p=q^2:=by
 constructor
 ·intro d
  have a:cTP p=0:=by
   have b:=congrArg Polynomial.derivative (hJH p)
   rw[fpP,d] at b
   exact(uhb (cTP p)).mp b
  refine⟨bmI (bGo p), ?_⟩
  rw[drx]
  have c:=hJH p
  rw[a,zero_comp,mul_zero,add_zero] at c
  exact c.symm
 ·rintro⟨q,rfl⟩
  rw[sq,derivative_mul,show q.derivative*q+q*q.derivative=q.derivative*q+q.derivative*q by ring]
  exact CharTwo.add_self_eq_zero _
end
section
lemma utE{ι:Type*}{F:Type*} [Field F]
  (S:Finset ι)(f:ι->F)(g:Function.Injective f)
  (p:F[X])(k:p≠0)(m:ι->ℕ)
  (c: ∀ i∈S,(X-C (f i))^m i∣p):
  ∑ i∈S,m i<=p.natDegree:=by
 have a:(∏ i∈S,(X-C (f i))^m i)∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ d
   apply IsCoprime.pow
   have e:f j-f i≠0:=sub_ne_zero.mpr (fun h=>d (g h.symm))
   refine⟨C (f j-f i)⁻¹,-C (f j-f i)⁻¹, ?_⟩
   calc
    C (f j-f i)⁻¹*(X-C (f i)) + -C (f j-f i)⁻¹*(X-C (f j))
     = C (f j-f i)⁻¹*C (f j-f i):=by rw[map_sub];ring
    _=1:=by rw[<- map_mul,inv_mul_cancel₀ e,map_one]
  ·exact c
 have b:(∏ i∈S,(X-C (f i))^m i).natDegree = ∑ i∈S,m i:=by
  rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
  apply Finset.sum_congr rfl;intro i _
  rw[natDegree_pow (X-C (f i)) (m i),natDegree_X_sub_C,mul_one]
 rw[<- b]
 exact natDegree_le_of_dvd a k
lemma hIR:Function.Injective (fun i:Idx=>BinaryIRSProfile.domain i^2):=by
 intro i j h
 have a:frobenius Fld 2 (BinaryIRSProfile.domain i)=frobenius Fld 2 (BinaryIRSProfile.domain j):=by
  simpa [frobenius_def] using h
 exact BinaryIRSProfile.domain.injective (frobenius_inj Fld 2 a)
lemma u03(p:Fld[X])(x:Fld)(m:ℕ):
  (X-C x)^(2*m)∣p.comp (X^2)↔(X-C (x^2))^m∣p:=by
 have h:(X-C x:Fld[X])^2=X^2-C (x^2):=by
  have l:(2:Fld[X])=0:=CharTwo.two_eq_zero
  calc
   (X-C x:Fld[X])^2=X^2-2*X*C x+C x^2:=by ring
   _=X^2+C (x^2):=by rw[l,map_pow];ring
   _=X^2-C (x^2):=by rw[sub_eq_add_neg,CharTwo.neg_eq]
 constructor
 ·rintro⟨q,hq⟩
  have g:(X-C x)^m∣bmI p:=by
   by_cases s:p=0
   ·simp[s,bmI]
   ·have e:bmI p≠0:=mt (hSY p).mp s
    rw[<- le_rootMultiplicity_iff e]
    have o:=(le_rootMultiplicity_iff (pow_ne_zero 2 e)).mpr
     (by rw[drx];exact⟨q,hq⟩)
    rw[sq,rootMultiplicity_mul (mul_ne_zero e e)] at o
    omega
  rcases g with ⟨r,t⟩
  have d:=congrArg (· ^ 2) t
  rw[drx,mul_pow,<- pow_mul,mul_comm m 2,pow_mul,h] at d
  have n: ∀ j:Fld[X],j^2=(j.map (frobenius Fld 2)).comp (X^2):=fun j=>by
   induction j using Polynomial.induction_on' with
   | add a b ha hb=>
     have l:(2:Fld[X])=0:=CharTwo.two_eq_zero
     rw[Polynomial.map_add,add_comp,<- ha,<- hb]
     calc
      (a+b)^2=a^2+2*a*b+b^2:=by ring
      _=a^2+b^2:=by rw[l];ring
   | monomial k c=>
     rw[map_monomial,monomial_comp,monomial_pow,<- pow_mul,mul_comm 2 k,
      C_mul_X_pow_eq_monomial,frobenius_def]
  rw[n r] at d
  refine⟨r.map (frobenius Fld 2), ?_⟩
  have f:p.comp (X^2)=((X-C (x^2))^m*r.map (frobenius Fld 2)).comp (X^2):=by
   rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp];exact d
  exact sub_eq_zero.mp ((uhb _).mp (by rw[sub_comp,f,sub_self]))
 ·rintro⟨q,rfl⟩
  refine⟨q.comp (X^2), ?_⟩
  rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,<- h,<- pow_mul]
lemma uum{F:Type*} [Field F](p:F[X])(a:F)(m:ℕ)
  (h: ∀ i < m,(p.comp (C a+X)).coeff i=0):
  (X-C a)^m∣p:=by
 have d:X^m∣p.comp (C a+X):=X_pow_dvd_iff.mpr h
 rcases d with ⟨q,c⟩
 refine⟨q.comp (X-C a), ?_⟩
 have b:=congrArg (fun f:F[X]=>f.comp (X-C a)) c
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,X_comp,C_comp,add_sub_cancel,comp_X] at b
 exact b
lemma u5V{F:Type*} [Field F](p:F[X])(a:F)(m:ℕ)
  (h:(X-C a)^m∣p):
  ∀ i < m,(p.comp (C a+X)).coeff i=0:=by
 rcases h with ⟨q,rfl⟩
 rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_left]
 exact X_pow_dvd_iff.mp (dvd_mul_right _ _)
section QuadResultant
variable {K:Type*} [Field K] [CharP K 2]
lemma hPb(b c a:K)(D:a≠0):
  let L:=AlgebraicClosure K
  let ι:K →+* L:=algebraMap K L
  ∃ (r1 r2 α β:L),
   α^2=r1/\β^2=r2 /\
   r1+r2=ι c/ι a/\r1*r2=ι b/ι a /\
   (C b+C c*X+C a*X^2).map ι=C (ι a)*(X-C r1)*(X-C r2) /\
   ((C b+C c*X+C a*X^2).comp (X^2)).map ι =
    C (ι a)*((X-C α)^2*(X-C β)^2):=by
 intro L ι
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have H:(2:L)=0:=CharTwo.two_eq_zero
 have E: ∀ u:L,-u=u:=CharTwo.neg_eq
 have d:ι a≠0:=(map_ne_zero ι).mpr D
 set G:L[X]:=(C b+C c*X+C a*X^2).map ι
 have g:G=C (ι b)+C (ι c)*X+C (ι a)*X^2:=by
  simp[G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have s:G.degree≠0:=by
  have e:G.natDegree=2:=by
   apply le_antisymm
   ·rw[g]
    refine(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
     (natDegree_C_mul_le _ _ |>.trans (by simp)))) (natDegree_C_mul_le _ _ |>.trans (by simp)))
   ·apply le_natDegree_of_ne_zero
    rw[g];simp[coeff_C,coeff_X,coeff_X_pow,d]
  rw[degree_eq_natDegree (by intro w;rw[w,natDegree_zero] at e;omega),e]
  norm_num
 obtain⟨r1,hr1⟩:=IsAlgClosed.exists_root G s
 have j:ι b+ι c*r1+ι a*r1^2=0:=by
  have h:=hr1;rw[IsRoot.def,g] at h;simpa using h
 set r2:L:=ι c/ι a+r1
 have k:r1+r2=ι c/ι a:=by
  dsimp[r2]
  calc
   r1+(ι c/ι a+r1)=ι c/ι a+(r1+r1):=by ring
   _=ι c/ι a:=by rw[CharTwo.add_self_eq_zero,add_zero]
 have f:r1*r2=ι b/ι a:=by
  have z:ι a*(r1*r2)=ι c*r1+ι a*r1^2:=by
   dsimp[r2];field_simp[d]
  have A:ι c*r1+ι a*r1^2=ι b:=by
   have:=congrArg (·+ι b) j
   calc
    ι c*r1+ι a*r1^2
     = (ι b+ι c*r1+ι a*r1^2)+ι b:=by
      rw[show (ι b+ι c*r1+ι a*r1^2)+ι b=(ι b+ι b)+(ι c*r1+ι a*r1^2) by ring,
       CharTwo.add_self_eq_zero,zero_add]
    _=0+ι b:=by rw[j]
    _=ι b:=zero_add _
  rw[eq_div_iff d,mul_comm,z,A]
 have m:(X^2-C r1:L[X]).degree≠0:=by
  have e:(X^2-C r1:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro w;rw[w,natDegree_zero] at e;omega),e];norm_num
 have n:(X^2-C r2:L[X]).degree≠0:=by
  have e:(X^2-C r2:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro w;rw[w,natDegree_zero] at e;omega),e];norm_num
 obtain⟨α,hα⟩:=IsAlgClosed.exists_root (X^2-C r1:L[X]) m
 obtain⟨β,hβ⟩:=IsAlgClosed.exists_root (X^2-C r2:L[X]) n
 have q:α^2=r1:=sub_eq_zero.mp (by simpa [IsRoot.def] using hα)
 have r:β^2=r2:=sub_eq_zero.mp (by simpa [IsRoot.def] using hβ)
 have l:G=C (ι a)*(X-C r1)*(X-C r2):=by
  rw[g]
  have z:ι a*(r1+r2)=ι c:=by rw[k,mul_div_cancel₀ _ d]
  have A:ι a*(r1*r2)=ι b:=by rw[f,mul_div_cancel₀ _ d]
  calc
   C (ι b)+C (ι c)*X+C (ι a)*X^2
    = C (ι a*(r1*r2))+C (ι a*(r1+r2))*X+C (ι a)*X^2:=by rw[z,A]
   _=C (ι a)*(X^2+C (r1+r2)*X+C (r1*r2)):=by simp only[map_mul,map_add];ring
   _=C (ι a)*(X-C r1)*(X-C r2):=by
     have x: ∀ p:L[X],-p=p:=CharTwo.neg_eq
     simp only[sub_eq_add_neg,x,map_add,map_mul];ring
 have o:((C b+C c*X+C a*X^2).comp (X^2)).map ι =
   C (ι a)*((X-C α)^2*(X-C β)^2):=by
  have t:((C b+C c*X+C a*X^2).comp (X^2)).map ι=G.comp (X^2):=by
   simp[G,Polynomial.map_comp]
  rw[t,l]
  simp only[mul_comp,C_comp,sub_comp,X_comp]
  have y: ∀ u:L,(X-C u:L[X])^2=X^2-C (u^2):=fun u=>by
   have B:(2:L[X])=0:=CharTwo.two_eq_zero
   have v: ∀ p:L[X],-p=p:=CharTwo.neg_eq
   simp only[sub_eq_add_neg,v]
   calc
    (X+C u:L[X])^2=X^2+2*X*C u+C u^2:=by ring
    _=X^2+C (u^2):=by rw[B,map_pow];ring
  rw[<- q,<- r,<- y α,<- y β];ring
 exact⟨r1,r2,α,β,q,r,k,f,l,o⟩
lemma lm8(E O:K[X])(v w j s:K)(t:j≠0)
  (J:E.natDegree<=2)(D:O.natDegree<=2):
  let G:K[X]:=C v+C w*X+C j*X^2
  s^4*Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4 =
   Polynomial.resultant (C (s^2)*E^2+X*(G+C s*O)^2) G 5 2:=by
 intro G
 let L:=AlgebraicClosure K
 let ι:K →+* L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have l:(-1:L)=1:=by rw[CharTwo.neg_eq]
 obtain⟨r1,r2,α,β,hα2,hβ2,_,_,hGfac,hG2fac⟩:=hPb v w j t
 apply ι.injective
 rw[map_mul,map_pow,<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 set a:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 set ΨL:L[X]:=(C (s^2)*E^2+X*(G+C s*O)^2).map ι
 have c:a.natDegree<=5:=by
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·rw[ujX];omega
  ·refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 have d:ΨL.natDegree<=5:=by
  have k:G.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  have B:(G+C s*O).natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le k ((natDegree_C_mul_le _ _).trans D))
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·exact(natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  ·have I:(X:K[X]).natDegree<=1:=natDegree_X_le
   have x:((G+C s*O)^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
 rw[show (G.comp (X^2)).map ι=C (ι j)*((X-C α)^2*(X-C β)^2) from hG2fac]
 rw[show G.map ι=C (ι j)*((X-C r1)*(X-C r2)) by rw[hGfac];ring]
 have g:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have h:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have e:(X-C r1:L[X]).natDegree=1:=natDegree_X_sub_C r1
 have f:(X-C r2:L[X]).natDegree=1:=natDegree_X_sub_C r2
 rw[Polynomial.resultant_C_mul_right,Polynomial.resultant_C_mul_right]
 conv_lhs=>
  rw[show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 c]
 conv_rhs=>
  rw[show (2:ℕ)=(X-C r1:L[X]).natDegree+(X-C r2:L[X]).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 d]
 rw[g,h,e,f,
  Polynomial.resultant_X_sub_C_pow_right a α 5 2 c,
  Polynomial.resultant_X_sub_C_pow_right a β 5 2 c,
  Polynomial.resultant_X_sub_C_right ΨL 5 r1 d,
  Polynomial.resultant_X_sub_C_right ΨL 5 r2 d,l]
 simp only[one_pow,one_mul]
 have b: ∀ (u r:L),u^2=r->(G.map ι).eval r=0 ->
   (ι s)^2*(a.eval u)^2=ΨL.eval r:=by
  intro u r y H
  have o:a.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
   simp only[a,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
    Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,y]
  have p:ΨL.eval r=(ι s)^2*((E.map ι).eval r)^2+r*((G.map ι).eval r+ι s*(O.map ι).eval r)^2:=by
   simp only[ΨL,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_pow]
  rw[o,p,H,zero_add]
  have q:(2:L)=0:=CharTwo.two_eq_zero
  calc
   (ι s)^2*((E.map ι).eval r+u*(O.map ι).eval r)^2
    = (ι s)^2*(((E.map ι).eval r)^2+2*(E.map ι).eval r*(u*(O.map ι).eval r) +
      u^2*((O.map ι).eval r)^2):=by ring
   _=(ι s)^2*((E.map ι).eval r)^2+r*(ι s*(O.map ι).eval r)^2:=by
     rw[q,y];ring
 have m:(G.map ι).eval r1=0:=by rw[hGfac];simp
 have n:(G.map ι).eval r2=0:=by rw[hGfac];simp
 have z:=b α r1 hα2 m
 have A:=b β r2 hβ2 n
 calc
  ι s^4*(ι j^5*(a.eval α^2*a.eval β^2))
   = ι j^5*((ι s^2*a.eval α^2)*(ι s^2*a.eval β^2)):=by ring
  _=ι j^5*(ΨL.eval r1*ΨL.eval r2):=by rw[z,A]
private lemma fIw{R:Type*} [CommRing R](a b c:R):
  (C a+C b*X+C c*X^2).natDegree<=2:=
 (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
  (max_le (by rw[natDegree_C];exact Nat.zero_le _) ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide)))))
  ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)))
private lemma icL{R:Type*} [CommRing R] [CharP R 2]
  (p c b a g h j q s t d e f u r:R)
  (x:u^2=r)(k:(q+a*d)+(s+a*e)*r+(t+a*f)*r^2=0)
  (m:p*g+c*q+b*d=0)(n:p*h+c*s+b*e=0)(o:p*j+c*t+b*f=0):
  p^2*((g+h*r+j*r^2)+u*(d+e*r+f*r^2))^2 =
  (p^2*r+(b+a*c)^2)*(d+e*r+f*r^2)^2:=by
 have v:(2:R)=0:=CharTwo.two_eq_zero
 have w:p*(g+h*r+j*r^2)=(b+a*c)*(d+e*r+f*r^2):=by
  linear_combination m+r*n+r^2*o-c*k-b*(d+e*r+f*r^2)*v
 have l:p*((g+h*r+j*r^2)+u*(d+e*r+f*r^2))=(p*u+(b+a*c))*(d+e*r+f*r^2):=by
  rw[mul_add,w];ring
 calc p^2*((g+h*r+j*r^2)+u*(d+e*r+f*r^2))^2
   = (p*((g+h*r+j*r^2)+u*(d+e*r+f*r^2)))^2:=by ring
 _=((p*u+(b+a*c))*(d+e*r+f*r^2))^2:=by rw[l]
 _=(p^2*r+(b+a*c)^2)*(d+e*r+f*r^2)^2:=by
   rw[mul_pow];congr 1;linear_combination p^2*x+p*u*(b+a*c)*v
private lemma itG{R:Type*} [CommRing R] [CharP R 2]
  (p a A B v c d b g h q o n:R)
  (h1:(v+a*b)*(g+h)=B+a*d)(h2:(v+a*b)*(g*h)=A+a*c)
  (y:p*q=v*d+B*b)(x:p*o=v*c+A*b)(w:p*n=B*c+A*d):
  (v+a*b)^2*(c+d*g+b*g^2)*(c+d*h+b*h^2)=p^2*(o^2+q*n):=by
 set m:=A+a*c;set r:=B+a*d;set e:=v+a*b
 have j:(2:R)=0:=CharTwo.two_eq_zero
 have l:e^2*(g^2+h^2)=r^2:=by
  linear_combination (e*(g+h)+r)*h1-e^2*g*h*j
 have u:e*d+r*b=p*q:=by linear_combination -y+a*d*b*j
 have t:e*c+m*b=p*o:=by linear_combination -x+a*c*b*j
 have s:r*c+m*d=p*n:=by linear_combination -w+a*c*d*j
 have z:e^2*(c+d*g+b*g^2)*(c+d*h+b*h^2) =
   (e*c+m*b)^2+(e*d+r*b)*(r*c+m*d):=by
  have f:e^2*(g*h*(g+h))=m*r:=by linear_combination e*(g+h)*h2+m*h1
  have k:e^2*(g*h)^2=m^2:=by linear_combination (e*(g*h)+m)*h2
  linear_combination e*c*d*h1+c*b*l+e*d^2*h2+d*b*f+b^2*k-e*m*c*b*j
 rw[z,t,u,s];ring
lemma lm9
  (M N P y z s k l j p c b d q o n:K)
  (hp:p≠0)(U:s+d*j≠0)
  (H:p*M+c*y+b*k=0)
  (I:p*N+c*z+b*l=0)
  (J:p*P+c*s+b*j=0)
  (S:p*q=s*l+z*j)
  (R:p*o=s*k+y*j)
  (Q:p*n=z*k+y*l):
  let t:=y+d*k
  let v:=z+d*l
  let e:=s+d*j
  let a:=b+d*c
  let E:K[X]:=C M+C N*X+C P*X^2
  let O:K[X]:=C k+C l*X+C j*X^2
  let G:K[X]:=C t+C v*X+C e*X^2
  Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4 =
   (p^4*t+p^2*a^2*v+a^4*e)*(o^2+q*n)^2:=by
 intro t v e a E O G
 let L:=AlgebraicClosure K
 let ι:K →+* L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have wi:(2:L)=0:=CharTwo.two_eq_zero
 have A:(-1:L)=1:=by rw[CharTwo.neg_eq]
 have wg:ι p≠0:=by simp[hp]
 have m:ι e≠0:=(map_ne_zero ι).mpr U
 obtain⟨r1,r2,α,β,hα2,hβ2,hr_sum,hr_prod,hGfac,hG2fac⟩:=hPb t v e U
 apply ι.injective
 rw[<- Polynomial.resultant_map_map]
 set f:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 have h:f.natDegree<=5:=by
  have hE:E.natDegree<=2:=fIw M N P
  have hO:O.natDegree<=2:=fIw k l j
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·rw[ujX];omega
  ·refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 rw[show (G.comp (X^2)).map ι=C (ι e)*((X-C α)^2*(X-C β)^2) from hG2fac]
 have w:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have x:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 rw[Polynomial.resultant_C_mul_right,
  show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
  Polynomial.resultant_mul_right _ _ _ 5 h,w,x,
  Polynomial.resultant_X_sub_C_pow_right f α 5 2 h,
  Polynomial.resultant_X_sub_C_pow_right f β 5 2 h,A]
 simp only[one_pow,one_mul]
 have g: ∀ (u r:L),u^2=r->(G.map ι).eval r=0 ->
   (ι p)^2*(f.eval u)^2=((ι p)^2*r+(ι a)^2)*((O.map ι).eval r)^2:=by
  intro u r hu hr
  have wa:(ι y+ι d*ι k)+(ι z+ι d*ι l)*r+(ι s+ι d*ι j)*r^2=0:=by
   simpa [G,t,v,e,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using hr
  have T:f.eval u=(ι M+ι N*r+ι P*r^2)+u*(ι k+ι l*r+ι j*r^2):=by
   simp only[f,E,O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
    Polynomial.map_comp,Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_C,eval_comp,eval_pow,hu]
  have wd:(O.map ι).eval r=ι k+ι l*r+ι j*r^2:=by
   simp only[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  have wh:ι a=ι b+ι d*ι c:=by simp only[a,map_add,map_mul]
  rw[T,wd,wh]
  exact icL (ι p) (ι c) (ι b) (ι d) (ι M) (ι N) (ι P) (ι y) (ι z) (ι s)
   (ι k) (ι l) (ι j) u r hu wa
   (by simpa only[map_add,map_mul,map_zero] using congrArg ι H)
   (by simpa only[map_add,map_mul,map_zero] using congrArg ι I)
   (by simpa only[map_add,map_mul,map_zero] using congrArg ι J)
 have B:(G.map ι).eval r1=0:=by rw[hGfac];simp
 have D:(G.map ι).eval r2=0:=by rw[hGfac];simp
 have V:=g α r1 hα2 B
 have W:=g β r2 hβ2 D
 have we:ι e*((ι p)^2*r1+(ι a)^2)*((ι p)^2*r2+(ι a)^2) =
   (ι p)^4*ι t+(ι p)^2*(ι a)^2*ι v+(ι a)^4*ι e:=by
  have i:ι e*(r1+r2)=ι v:=by rw[hr_sum,mul_div_cancel₀ _ m]
  have F:ι e*(r1*r2)=ι t:=by rw[hr_prod,mul_div_cancel₀ _ m]
  linear_combination (ι p)^4*F+(ι p)^2*(ι a)^2*i
 have wf:(ι e)^2*(O.map ι).eval r1*(O.map ι).eval r2 =
   (ι p)^2*((ι o)^2+ι q*ι n):=by
  have i:(ι s+ι d*ι j)*(r1+r2)=ι z+ι d*ι l:=by
   have:=show ι e*(r1+r2)=ι v by rw[hr_sum,mul_div_cancel₀ _ m]
   simpa only[v,e,map_add,map_mul] using this
  have F:(ι s+ι d*ι j)*(r1*r2)=ι y+ι d*ι k:=by
   have:=show ι e*(r1*r2)=ι t by rw[hr_prod,mul_div_cancel₀ _ m]
   simpa only[t,e,map_add,map_mul] using this
  have wb:(O.map ι).eval r1=ι k+ι l*r1+ι j*r1^2:=by
   simp only[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  have wc:(O.map ι).eval r2=ι k+ι l*r2+ι j*r2^2:=by
   simp only[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  rw[wb,wc,show ι e=ι s+ι d*ι j by simp only[e,map_add,map_mul]]
  exact itG (ι p) (ι d) (ι y) (ι z) (ι s) (ι k) (ι l) (ι j) r1 r2
   (ι q) (ι o) (ι n) i F
   (by simpa only[map_add,map_mul] using congrArg ι S)
   (by simpa only[map_add,map_mul] using congrArg ι R)
   (by simpa only[map_add,map_mul] using congrArg ι Q)
 apply mul_left_cancel₀ (pow_ne_zero 4 wg)
 simp only[map_mul,map_add,map_pow]
 calc
  ι p^4*(ι e^5*(f.eval α^2*f.eval β^2))
   = ι e^5*((ι p^2*f.eval α^2)*(ι p^2*f.eval β^2)):=by ring
  _=ι e^5*((((ι p)^2*r1+(ι a)^2)*((O.map ι).eval r1)^2) *
     (((ι p)^2*r2+(ι a)^2)*((O.map ι).eval r2)^2)):=by rw[V,W]
  _=(ι e*((ι p)^2*r1+(ι a)^2)*((ι p)^2*r2+(ι a)^2)) *
     ((ι e)^2*(O.map ι).eval r1*(O.map ι).eval r2)^2:=by ring
  _=((ι p)^4*ι t+(ι p)^2*(ι a)^2*ι v+(ι a)^4*ι e) *
     ((ι p)^2*((ι o)^2+ι q*ι n))^2:=by rw[we,wf]
  _=ι p^4*(((ι p)^4*ι t+(ι p)^2*(ι a)^2*ι v+(ι a)^4*ι e) *
     ((ι o)^2+ι q*ι n)^2):=by ring
end QuadResultant
lemma mkq{K:Type*} [Field K] [CharP K 2]
  (ι:Fld[X] →+* K)(s:Function.Injective ι)
  (c b n a Ψ:BiPoly Fld)
  (o:c.natDegree<=2)(r:b.natDegree<=2)(p:a.natDegree<=2)
  (d:a.coeff 2≠0)
  (f:a+C X*b=n)
  (k:Ψ=C (X^2)*c^2+X*n^2):
  X^4*Polynomial.resultant (c.comp (X^2)+X*b.comp (X^2)) (a.comp (X^2)) 5 4 =
   Polynomial.resultant Ψ a 5 2:=by
 apply s
 rw[map_mul,map_pow,<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 have g:a=C (a.coeff 0)+C (a.coeff 1)*X+C (a.coeff 2)*X^2:=by
  ext m;cases m with
  | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
  | succ m'=>cases m' with
   | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
   | succ m''=>cases m'' with
    | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
    | succ m'''=>
     rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p (by omega))]
     simp[coeff_C,coeff_X,coeff_X_pow]
 have t:=lm8 (c.map ι) (b.map ι)
  (ι (a.coeff 0)) (ι (a.coeff 1)) (ι (a.coeff 2)) (ι X)
  (by intro u;exact d (s (by rw[map_zero];exact u)))
  (natDegree_map_le.trans o) (natDegree_map_le.trans r)
 have q:a.map ι=C (ι (a.coeff 0))+C (ι (a.coeff 1))*X+C (ι (a.coeff 2))*X^2:=by
  conv_lhs=>rw[g]
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have h:(c.comp (X^2)+X*b.comp (X^2)).map ι =
   (c.map ι).comp (X^2)+X*(b.map ι).comp (X^2):=by
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow]
 have j:(a.comp (X^2)).map ι=(a.map ι).comp (X^2):=by
  simp[Polynomial.map_comp,Polynomial.map_pow]
 have l:Ψ.map ι=C ((ι X)^2)*(c.map ι)^2+X*(a.map ι+C (ι X)*b.map ι)^2:=by
  have e:n.map ι=a.map ι+C (ι X)*b.map ι:=by
   rw[<- f];simp[Polynomial.map_add,Polynomial.map_mul]
  rw[k,<- e];simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 rw[h,j,l,q]
 exact t
lemma lNv{K:Type*} [Field K]
  (ι:Fld[X] →+* K)(b:Function.Injective ι)
  (a: ∀ x:K,∃ n d:Fld[X],d≠0/\x*ι d=ι n)
  (M:Matrix (Fin 3) (Fin 3) Fld[X])(f:M.det=0):
  ∃ p0 c0 b0:Fld[X],
   (p0≠0\/c0≠0\/b0≠0) /\
   ∀ j:Fin 3,p0*M j 0+c0*M j 1+b0*M j 2=0:=by
 let w:Matrix (Fin 3) (Fin 3) K:=M.map ι
 have g:w.det=0:=by
  change (ι.mapMatrix M).det=0
  rw[<- RingHom.map_det,f,map_zero]
 obtain⟨v,hv_ne,hv_mul⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr g
 obtain⟨n0,d0,hd0_ne,hd0⟩:=a (v 0)
 obtain⟨n1,d1,hd1_ne,hd1⟩:=a (v 1)
 obtain⟨n2,d2,hd2_ne,hd2⟩:=a (v 2)
 set p0:Fld[X]:=n0*d1*d2
 set c0:Fld[X]:=d0*n1*d2
 set b0:Fld[X]:=d0*d1*n2
 refine⟨p0,c0,b0, ?_, ?_⟩
 ·by_contra c;push Not at c
  rcases c with ⟨u,p,o⟩
  apply hv_ne;ext r;fin_cases r
  ·have q:n0=0:=by
    rcases mul_eq_zero.mp u with h | h
    ·exact(mul_eq_zero.mp h).resolve_right hd1_ne
    ·exact absurd h hd2_ne
   rw[q,map_zero] at hd0
   exact(mul_eq_zero.mp hd0).resolve_right (fun h=>hd0_ne (b (by rw[map_zero];exact h)))
  ·have s:n1=0:=by
    rcases mul_eq_zero.mp p with h | h
    ·exact(mul_eq_zero.mp h).resolve_left hd0_ne
    ·exact absurd h hd2_ne
   rw[s,map_zero] at hd1
   exact(mul_eq_zero.mp hd1).resolve_right (fun h=>hd1_ne (b (by rw[map_zero];exact h)))
  ·have t:n2=0:=by
    rcases mul_eq_zero.mp o with h | h
    ·exact absurd h (mul_ne_zero hd0_ne hd1_ne)
    ·exact h
   rw[t,map_zero] at hd2
   exact(mul_eq_zero.mp hd2).resolve_right (fun h=>hd2_ne (b (by rw[map_zero];exact h)))
 ·intro j
  apply b;rw[map_zero,map_add,map_add,map_mul ι p0,map_mul ι c0,map_mul ι b0]
  have e:=congrFun hv_mul j
  simp only[Matrix.mulVec,dotProduct,Fin.sum_univ_three,w,Matrix.map_apply,Pi.zero_apply] at e
  have y:=congrArg (· * (ι d0*ι d1*ι d2)) e
  rw[zero_mul] at y
  have k:ι p0=v 0*(ι d0*ι d1*ι d2):=by dsimp[p0];simp only[map_mul];rw[<- hd0];ring
  have l:ι c0=v 1*(ι d0*ι d1*ι d2):=by dsimp[c0];simp only[map_mul];rw[<- hd1];ring
  have m:ι b0=v 2*(ι d0*ι d1*ι d2):=by dsimp[b0];simp only[map_mul];rw[<- hd2];ring
  rw[k,l,m]
  linear_combination y
lemma efT{K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]}(h: ∀ d:K[X],d∣a->d∣b->IsUnit d):IsCoprime a b:=by
 have e:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain⟨u,hu'⟩:=e
 have c:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw[<- hu'] at c
 refine⟨EuclideanDomain.gcdA a b*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:K[X]ˣ), ?_⟩
 calc
  EuclideanDomain.gcdA a b * ↑u⁻¹*a+EuclideanDomain.gcdB a b * ↑u⁻¹*b
   = (a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b) * ↑u⁻¹:=by ring
  _=↑u * ↑u⁻¹:=by rw[<- c]
  _=1:=Units.mul_inv u
end
section
lemma lsd{K:Type*} [Field K] [DecidableEq K]
  {p0 f e:K[X]}(k:p0≠0\/f≠0\/e≠0):
  ∃ g p c b:K[X],
   g≠0/\p0=g*p/\f=g*c/\e=g*b /\
   (p≠0\/c≠0\/b≠0)/\(∀ d:K[X],d∣p->d∣c->d∣b->IsUnit d):=by
 obtain⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd p0 (EuclideanDomain.gcd f e):=⟨_,rfl⟩
 have a:g≠0:=by
  intro l
  rw[hg_eq] at l
  have B:=EuclideanDomain.gcd_eq_zero_iff.mp l
  have C:=EuclideanDomain.gcd_eq_zero_iff.mp B.2
  rcases k with h | h | h
  ·exact h B.1
  ·exact h C.1
  ·exact h C.2
 have o:g∣p0:=by rw[hg_eq];exact EuclideanDomain.gcd_dvd_left p0 (EuclideanDomain.gcd f e)
 have n:g∣f:=by rw[hg_eq];exact(EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd f e)).trans (EuclideanDomain.gcd_dvd_left f e)
 have m:g∣e:=by rw[hg_eq];exact(EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd f e)).trans (EuclideanDomain.gcd_dvd_right f e)
 rcases o with ⟨p,s⟩
 rcases n with ⟨c,r⟩
 rcases m with ⟨b,q⟩
 refine⟨g,p,c,b,a,s,r,q, ?_, ?_⟩
 ·rcases k with h | h | h
  ·left;intro A;rw[A,mul_zero] at s;exact h s
  ·right;left;intro v;rw[v,mul_zero] at r;exact h r
  ·right;right;intro t;rw[t,mul_zero] at q;exact h q
 ·intro d y x w
  have j:g*d∣g:=by
   conv_rhs=>rw[hg_eq]
   apply EuclideanDomain.dvd_gcd
   ·rw[s];exact mul_dvd_mul_left g y
   ·apply EuclideanDomain.dvd_gcd
    ·rw[r];exact mul_dvd_mul_left g x
    ·rw[q];exact mul_dvd_mul_left g w
  rcases j with ⟨u,D⟩
  have z:d*u=1:=mul_left_cancel₀ a (by
   calc
    g*(d*u)=g*d*u:=by ring
    _=g:=D.symm
    _=g*1:=(mul_one g).symm)
  exact isUnit_iff_exists_inv.mpr ⟨u,z⟩
lemma lcl{K:Type*} [Field K] [DecidableEq K]
  {p c b N r s:K[X]}(y:p≠0)
  (q: ∀ d:K[X],d∣p->d∣c->d∣b->IsUnit d)
  (w:p*r=c*N)(v:p*s=b*N):p∣N:=by
 obtain⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd p N:=⟨_,rfl⟩
 have e:g≠0:=fun x=>y (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ x)).1
 rcases(hg_eq ▸ EuclideanDomain.gcd_dvd_left p N) with ⟨j,h⟩
 rcases(hg_eq ▸ EuclideanDomain.gcd_dvd_right p N) with ⟨f,k⟩
 have a:IsCoprime j f:=by
  have o:g=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=
   hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab p N)
  refine⟨EuclideanDomain.gcdA p N,EuclideanDomain.gcdB p N, ?_⟩
  apply mul_left_cancel₀ e
  calc
   g*(EuclideanDomain.gcdA p N*j+EuclideanDomain.gcdB p N*f)
    = (g*j)*EuclideanDomain.gcdA p N+(g*f)*EuclideanDomain.gcdB p N:=by ring
   _=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=by rw[<- h,<- k]
   _=g:=o.symm
   _=g*1:=(mul_one g).symm
 have m:j∣c:=by
  have t:j∣c*f:=by
   refine⟨r, ?_⟩
   apply mul_left_cancel₀ e
   calc
    g*(c*f)=c*(g*f):=by ring
    _=c*N:=by rw[<- k]
    _=p*r:=w.symm
    _=g*(j*r):=by rw[h];ring
  exact a.dvd_of_dvd_mul_right t
 have l:j∣b:=by
  have t:j∣b*f:=by
   refine⟨s, ?_⟩
   apply mul_left_cancel₀ e
   calc
    g*(b*f)=b*(g*f):=by ring
    _=b*N:=by rw[<- k]
    _=p*s:=v.symm
    _=g*(j*s):=by rw[h];ring
  exact a.dvd_of_dvd_mul_right t
 have n:IsUnit j:=q j ⟨g,by rw[h,mul_comm]⟩ m l
 obtain⟨u,hu⟩:=n
 refine⟨(u⁻¹:K[X]ˣ)*f, ?_⟩
 calc
  N=g*f:=k
  _=g*(↑u * ↑u⁻¹)*f:=by rw[Units.mul_inv,mul_one]
  _=(g * ↑u)*(↑u⁻¹*f):=by ring
  _=p*(↑u⁻¹*f):=by rw[hu,<- h]
lemma lck{K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]}(h:a^2∣b^2):a∣b:=by
 by_cases n:a=0
 ·subst n;simp at h;rw[h]
 ·obtain⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd a b:=⟨_,rfl⟩
  have d:g≠0:=fun o=>n (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ o)).1
  rcases(hg_eq ▸ EuclideanDomain.gcd_dvd_left a b) with ⟨e,f⟩
  rcases(hg_eq ▸ EuclideanDomain.gcd_dvd_right a b) with ⟨c,j⟩
  have l:IsCoprime e c:=by
   have k:g=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=
    hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab a b)
   refine⟨EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b, ?_⟩
   apply mul_left_cancel₀ d
   calc
    g*(EuclideanDomain.gcdA a b*e+EuclideanDomain.gcdB a b*c)
     = (g*e)*EuclideanDomain.gcdA a b+(g*c)*EuclideanDomain.gcdB a b:=by ring
    _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by rw[<- f,<- j]
    _=g:=k.symm
    _=g*1:=(mul_one g).symm
  have m:e^2∣c^2:=by
   rcases h with ⟨w,q⟩
   refine⟨w,mul_left_cancel₀ (pow_ne_zero 2 d) ?_⟩
   calc
    g^2*c^2=(g*c)^2:=by ring
    _=b^2:=by rw[<- j]
    _=a^2*w:=q
    _=(g*e)^2*w:=by rw[f]
    _=g^2*(e^2*w):=by ring
  have p:IsUnit e:=l.pow_right.isUnit_of_dvd' dvd_rfl ((dvd_pow_self e (by norm_num)).trans m)
  obtain⟨u,hu'⟩:=p
  refine⟨(u⁻¹:K[X]ˣ)*c, ?_⟩
  calc
   b=g*c:=j
   _=g*(↑u * ↑u⁻¹)*c:=by rw[Units.mul_inv,mul_one]
   _=(g * ↑u)*(↑u⁻¹*c):=by ring
   _=a*(↑u⁻¹*c):=by rw[hu',<- f]
private lemma elr{R S:Type*} [CommRing R] [CommRing S](ι:R →+* S)(a b c:R):
  ((C a+C b*X+C c*X^2).comp (X^2)).map ι=(C (ι a)+C (ι b)*X+C (ι c)*X^2).comp (X^2):=by
 simp only[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_C,Polynomial.map_X]
lemma mKI{K:Type*} [Field K] [CharP K 2]
  (ι:Fld[X] →+* K)(v:Function.Injective ι)
  (w x y k l j f g e p c b o n m:Fld[X])
  (hp:p≠0)(W:j.comp (X^2)+X*e.comp (X^2)≠0)
  (s:p*w+c*k+b*f=0)
  (t:p*x+c*l+b*g=0)
  (u:p*y+c*j+b*e=0)
  (G:p*o=j*g+l*e)
  (E:p*n=j*f+k*e)
  (D:p*m=l*f+k*g):
  let z:=k.comp (X^2)+X*f.comp (X^2)
  let A:=l.comp (X^2)+X*g.comp (X^2)
  let B:=j.comp (X^2)+X*e.comp (X^2)
  let R:=b.comp (X^2)+X*c.comp (X^2)
  let J:BiPoly Fld:=
   (C (w.comp (X^2))+C (x.comp (X^2))*X+C (y.comp (X^2))*X^2).comp (X^2) +
   X*(C (f.comp (X^2))+C (g.comp (X^2))*X+C (e.comp (X^2))*X^2).comp (X^2)
  let L:BiPoly Fld:=(C z+C A*X+C B*X^2).comp (X^2)
  Polynomial.resultant J L 5 4 =
   (p.comp (X^2)^4*z+p.comp (X^2)^2*R^2*A+R^4*B) *
   ((n^2+o*m).comp (X^2))^2:=by
 intro z A B R J L
 apply v
 rw[<- Polynomial.resultant_map_map]
 have r:ι (p.comp (X^2))≠0:=fun V=>
  hp ((uhb p).mp (v (by rw[map_zero];exact V)))
 have q:ι (j.comp (X^2))+ι X*ι (e.comp (X^2))≠0:=by
  intro V;apply W;apply v
  rw[map_add,map_mul,map_zero];exact V
 have a: ∀ U T P:Fld[X],p*U+c*T+b*P=0 ->
   ι (p.comp (X^2))*ι (U.comp (X^2))+ι (c.comp (X^2))*ι (T.comp (X^2)) +
   ι (b.comp (X^2))*ι (P.comp (X^2))=0:=fun U T P h=>by
  rw[<- map_mul,<- map_mul,<- map_mul,<- map_add,<- map_add,<- mul_comp,<- mul_comp,<- mul_comp,
   <- add_comp,<- add_comp,h,zero_comp,map_zero]
 have d: ∀ Q N S O M:Fld[X],p*M=Q*O+S*N ->
   ι (p.comp (X^2))*ι (M.comp (X^2)) =
   ι (Q.comp (X^2))*ι (O.comp (X^2))+ι (S.comp (X^2))*ι (N.comp (X^2)):=fun Q N S O M F=>by
  rw[<- map_mul,<- map_mul,<- map_mul,<- map_add,<- mul_comp,<- mul_comp,<- mul_comp,<- add_comp,F]
 have i:=lm9
  (ι (w.comp (X^2))) (ι (x.comp (X^2))) (ι (y.comp (X^2)))
  (ι (k.comp (X^2))) (ι (l.comp (X^2))) (ι (j.comp (X^2)))
  (ι (f.comp (X^2))) (ι (g.comp (X^2))) (ι (e.comp (X^2)))
  (ι (p.comp (X^2))) (ι (c.comp (X^2))) (ι (b.comp (X^2))) (ι X)
  (ι (o.comp (X^2))) (ι (n.comp (X^2))) (ι (m.comp (X^2)))
  r q
  (a w k f s) (a x l g t) (a y j e u)
  (d j e l g o G) (d j e k f n E) (d l g k f m D)
 have H:J.map ι =
   (C (ι (w.comp (X^2)))+C (ι (x.comp (X^2)))*X+C (ι (y.comp (X^2)))*X^2).comp (X^2) +
   X*(C (ι (f.comp (X^2)))+C (ι (g.comp (X^2)))*X+C (ι (e.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[J]
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,elr,elr]
 have I:L.map ι =
   (C (ι (k.comp (X^2))+ι X*ι (f.comp (X^2))) +
    C (ι (l.comp (X^2))+ι X*ι (g.comp (X^2)))*X +
    C (ι (j.comp (X^2))+ι X*ι (e.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[L,z,A,B]
  rw[elr]
  simp only[map_add,map_mul]
 rw[H,I,i]
 simp only[z,A,B,R,add_comp,mul_comp,pow_comp,map_add,map_mul,map_pow]
lemma mm7{R:Type*} [CommRing R] [CharP R 2]
  (p c b x y t u N G H M B C w k l v E D:R)
  (s:p*v=C*k+B*l)(r:c*v=H*k+G*l)(A:b*v=H*B+G*C)
  (L:p*E=C*w+M*l)(J:c*E=H*w+N*l)(Q:b*E=H*M+N*C)
  (K:p*D=B*w+M*k)(I:c*D=G*w+N*k)(P:b*D=G*M+N*B):
  let m:=w+t*k+u*l
  let a:=N+t*G+u*H+y*m
  let d:=G+y*k
  let e:=H+y*l
  let g:=M+t*B+u*C+x*m
  let h:=B+x*k
  let j:=C+x*l
  let z:=b+x*c+y*p
  let o:=E+t*v
  let n:=D+u*v
  (p*v=j*k+h*l /\
   c*v=e*k+d*l /\
   z*v=e*h+d*j) /\
  (p*o=j*m+g*l /\
   c*o=e*m+a*l /\
   z*o=e*g+a*j) /\
  (p*n=h*m+g*k /\
   c*n=d*m+a*k /\
   z*n=d*g+a*h):=by
 intro m a d e g h j z o n
 have q: ∀ f:R,f+f=0:=CharTwo.add_self_eq_zero
 dsimp only[m,a,d,e,g,h,j,z,o,n]
 refine⟨⟨?_, ?_, ?_⟩,⟨?_, ?_, ?_⟩,⟨?_, ?_, ?_⟩⟩
 ·linear_combination s-q (x*l*k)
 ·linear_combination r-q (y*l*k)
 ·linear_combination A+x*r+y*s-q (x*y*l*k)
 ·linear_combination L+t*s-q (u*C*l)-q (x*l*(w+t*k+u*l))
 ·linear_combination J+t*r-q (u*H*l)-q (y*l*(w+t*k+u*l))
 ·linear_combination Q+x*J+y*L+t*(A+x*r+y*s) -
   q (u*H*C)-q (x*u*H*l)-q (y*u*C*l) -
   q (x*y*l*(w+t*k+u*l))
 ·have O:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination K+u*s -
   (t*B*k+x*k*(w+t*k+u*l))*O
 ·have O:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination I+u*r -
   (t*G*k+y*k*(w+t*k+u*l))*O
 ·have O:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination P+x*I+y*K +
   u*(A+x*r+y*s) -
   (t*G*B+x*t*G*k+y*t*B*k +
    x*y*k*(w+t*k+u*l))*O
structure kA where
 W_F:ℕ
 hWF_lo:5*wY<=W_F+1
 hWF_hi:W_F+1<6*wY
 f_coord:KerDIdx wY W_F 1->Fld
 y:Idx->Fld
 k:Idx->ℕ
 hvan: ∀ i:Idx,
  twOrdGE (∑ e:KerDIdx wY W_F 1,locC (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i)
 P:Fld[X]
 hPdeg:P.natDegree<=wY
 Az:Finset Idx
 hAz_card:A<=Az.card
 hagree: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i
 hFvan:evalContact (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1) P=0
 hf1_deg:((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree=4
 hRes_ne:Polynomial.resultant
   ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0)
   ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1) 5 4≠0
namespace kA
variable (D:kA)
noncomputable def F:ContactPoly Fld:=
 ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1
noncomputable def f0:BiPoly Fld:=D.F.coeff 0
noncomputable def f1:BiPoly Fld:=D.F.coeff 1
noncomputable def ResY:Fld[X]:=Polynomial.resultant D.f0 D.f1 5 4
lemma aJU(_:kA):0<wY:=by norm_num[wY]
noncomputable def Pj (j:Fin 3):Fld[X]:=
 ∑ e:KerDIdx wY D.W_F 1,
  if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def Cj (j:Fin 3):Fld[X]:=
 ∑ e:KerDIdx wY D.W_F 1,
  if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def Bj (j:Fin 3):Fld[X]:=
 ∑ e:KerDIdx wY D.W_F 1,
  if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def gj (j:Fin 3):Fld[X]:=
 (D.Cj j).comp (X^2)+X*(D.Bj j).comp (X^2)
lemma eez(e:KerDIdx wY D.W_F 1):e.1.2.2.1<3:=by
 have d:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 have b:=D.hWF_hi
 have c:1<=wY:=by norm_num[wY]
 have a:2*e.1.2.2.1*wY<=D.W_F:=by omega
 nlinarith only[a,b,c]
lemma erV(j:Fin 3)(a:ℕ):
  (D.Pj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Pj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with b c<;>simp_all [coeff_monomial]
lemma erU(j:Fin 3)(a:ℕ):
  (D.Cj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Cj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with b c<;>simp_all [coeff_monomial]
lemma bOR(j:Fin 3)(a:ℕ):
  (D.Bj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Bj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with b c<;>simp_all [coeff_monomial]
attribute [irreducible] Pj Cj Bj
lemma ulA(j:Fin 3):2*(D.Pj j).natDegree<=D.W_F-2*j.val*wY:=by
 by_cases b:D.Pj j=0
 ·simp[b]
 ·have a:(D.Pj j).coeff (D.Pj j).natDegree≠0:=leadingCoeff_ne_zero.mpr b
  rw[erV] at a
  obtain⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a
  split_ifs at he with k
  ·have c:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases k with ⟨d,f,g,h⟩
   rw[d,f,g,h] at c
   simp only[zero_mul,zero_add] at c
   omega
  ·exact absurd rfl he
lemma uu1(j:Fin 3):
  2*(D.Cj j).natDegree<=D.W_F+1-(2*j.val+1)*wY:=by
 by_cases d:D.Cj j=0
 ·simp[d]
 ·have a:(D.Cj j).coeff (D.Cj j).natDegree≠0:=leadingCoeff_ne_zero.mpr d
  rw[erU] at a
  obtain⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a
  split_ifs at he with m
  ·have n:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases m with ⟨g,h,k,l⟩
   rw[g,h,k,l] at n
   have f:1<=wY:=by norm_num[wY]
   have b:1<=(2*j.val+1)*wY:=by nlinarith only[f]
   have c:1*(wY-1)+0*wY+2*j.val*wY=(2*j.val+1)*wY-1:=by
    zify [f,b];ring
   omega
  ·exact absurd rfl he
lemma utJ(j:Fin 3):
  2*(D.Bj j).natDegree<=D.W_F-(2*j.val+1)*wY:=by
 by_cases b:D.Bj j=0
 ·simp[b]
 ·have a:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr b
  rw[bOR] at a
  obtain⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a
  split_ifs at he with k
  ·have c:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases k with ⟨d,f,g,h⟩
   rw[d,f,g,h] at c
   simp only[zero_mul,zero_add] at c
   have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
   omega
  ·exact absurd rfl he
lemma eeN(b:D.Bj 2≠0):5*wY<=D.W_F:=by
 have a:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr b
 rw[bOR] at a
 obtain⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a
 split_ifs at he with j
 ·have c:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases j with ⟨d,f,g,h⟩
  rw[d,f,g,h] at c
  simp only[Fin.val_two,zero_mul,zero_add] at c
  omega
 ·exact absurd rfl he
lemma uh3(j:Fin 3):
  (D.gj j).natDegree<=D.W_F+1-(2*j.val+1)*wY:=by
 have g:=D.uu1 j
 have h:=D.utJ j
 have a:=egV (D.Cj j) (D.Bj j)
 change (D.gj j).natDegree<=_ at a
 have o:(2*j.val+1)*wY<=D.W_F+1:=by
  have d:=D.hWF_lo;have f:=j.isLt;nlinarith only[d,f]
 by_cases c:D.Bj j=0
 ·simp only[c, ↓reduceIte] at a;omega
 ·simp only[c, ↓reduceIte] at a
  have k:(2*j.val+1)*wY<=D.W_F:=by
   have b:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr c
   rw[bOR] at b
   obtain⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero b
   split_ifs at he with n
   ·have l:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases n with ⟨g,h,a,m⟩
    rw[g,h,a,m] at l
    simp only[zero_mul,zero_add] at l
    have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
    omega
   ·exact absurd rfl he
  omega
lemma uwq:
  D.f0 = ∑ j:Fin 3,(C ((D.Pj j).comp (X^2))*X^(2*j.val) +
   C ((D.Bj j).comp (X^2))*X^(2*j.val+1)):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have z:(D.f0.coeff m).coeff i=((D.F.coeff 0).coeff m).coeff i:=rfl
 rw[z,show D.F = ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1 from rfl,
  uha D.aJU]
 rw[udi,udi]
 simp_rw[coeff_add,coeff_C_mul_X_pow]
 by_cases c:m % 2=0/\i % 2=0
 ·simp only[c,and_self, ↓reduceIte]
  have f:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i +
    (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i)) =
    if hm3:m/2<3 then (D.Pj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
   by_cases hm3:m/2<3
   ·rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
    ·have q:m=2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
     have k:m≠2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
     rw[if_pos q,if_neg k,coeff_zero,add_zero]
     have p:i=2*(i/2):=by omega
     conv_lhs=>rw[p]
     rw[utY]
    ·intro j _ b
     have n:m≠2*j.val:=by intro h;apply b;ext;dsimp;have:=c.1;omega
     have o:m≠2*j.val+1:=by have:=c.1;omega
     rw[if_neg n,if_neg o,coeff_zero,add_zero]
    ·intro h;exact absurd (Finset.mem_univ _) h
   ·rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
    have n:m≠2*j.val:=by have:=j.isLt;omega
    have o:m≠2*j.val+1:=by have:=c.1;omega
    rw[if_neg n,if_neg o,coeff_zero,add_zero]
  rw[f]
  split_ifs with a hm3
  ·rw[erV,Finset.sum_eq_single ⟨(0,0,m/2,i/2),a⟩]
   ·simp
   ·intro e _ b
    split_ifs with g
    ·exfalso;apply b;apply Subtype.ext
     rcases e with ⟨⟨v,w,t,s⟩,_⟩;simp at g;rcases g with ⟨rfl,rfl,rfl,rfl⟩;rfl
    ·rfl
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·exfalso;exact hm3 (D.eez ⟨(0,0,m/2,i/2),a⟩)
  ·rw[erV];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with g
   ·exfalso;apply a
    rcases e with ⟨⟨v,w,t,s⟩,u⟩;simp at g;rcases g with ⟨rfl,rfl,rfl,rfl⟩;exact u
   ·rfl
  ·rfl
 ·simp only[c, ↓reduceIte]
  by_cases d:m % 2=1/\i % 2=0
  ·simp only[d,and_self, ↓reduceIte]
   have f:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i +
     (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i)) =
     if hm3:m/2<3 then (D.Bj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
    by_cases hm3:m/2<3
    ·rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
     ·have q:m=2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
      have k:m≠2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
      rw[if_neg k,if_pos q,coeff_zero,zero_add]
      have p:i=2*(i/2):=by omega
      conv_lhs=>rw[p]
      rw[utY]
     ·intro j _ b
      have n:m≠2*j.val:=by have:=d.1;omega
      have o:m≠2*j.val+1:=by intro h;apply b;ext;dsimp;have:=d.1;omega
      rw[if_neg n,if_neg o,coeff_zero,add_zero]
     ·intro h;exact absurd (Finset.mem_univ _) h
    ·rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
     have n:m≠2*j.val:=by have:=d.1;omega
     have o:m≠2*j.val+1:=by have:=j.isLt;omega
     rw[if_neg n,if_neg o,coeff_zero,add_zero]
   rw[f]
   split_ifs with a hm3
   ·rw[bOR,Finset.sum_eq_single ⟨(0,1,m/2,i/2),a⟩]
    ·simp
    ·intro e _ b
     split_ifs with g
     ·exfalso;apply b;apply Subtype.ext
      rcases e with ⟨⟨v,w,t,s⟩,_⟩;simp at g;rcases g with ⟨rfl,rfl,rfl,rfl⟩;rfl
     ·rfl
    ·intro h;exact absurd (Finset.mem_univ _) h
   ·exfalso;exact hm3 (D.eez ⟨(0,1,m/2,i/2),a⟩)
   ·rw[bOR];symm;apply Finset.sum_eq_zero;intro e _
    split_ifs with g
    ·exfalso;apply a
     rcases e with ⟨⟨v,w,t,s⟩,u⟩;simp at g;rcases g with ⟨rfl,rfl,rfl,rfl⟩;exact u
    ·rfl
   ·rfl
  ·simp only[d, ↓reduceIte]
   have r:i % 2=1:=by omega
   have l: ¬ (0<(0:ℕ)):=by omega
   simp only[l,and_false, ↓reduceIte]
   symm;apply Finset.sum_eq_zero;intro j _
   have x:(if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    ·rw[show i=2*(i/2)+1 by omega,uvd]
    ·simp
   have y:(if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    ·rw[show i=2*(i/2)+1 by omega,uvd]
    ·simp
   rw[x,y,add_zero]
lemma umE:D.f1 = ∑ j:Fin 3,C (D.gj j)*X^(2*j.val):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have w:(D.f1.coeff m).coeff i=((D.F.coeff 1).coeff m).coeff i:=rfl
 rw[w,show D.F = ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1 from rfl,
  uha D.aJU]
 rw[udi,udi]
 simp_rw[coeff_C_mul_X_pow]
 have n:(∑ j:Fin 3,(if m=2*j.val then D.gj j else 0).coeff i) =
   if hm:m % 2=0/\m/2<3 then
    (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
   else 0:=by
  by_cases hm:m % 2=0/\m/2<3
  ·rw[dif_pos hm,Finset.sum_eq_single ⟨m/2,hm.2⟩]
   ·have t:m=2*(⟨m/2,hm.2⟩:Fin 3).val:=by dsimp;omega
    rw[if_pos t]
    exact u6U (D.Cj ⟨m/2,hm.2⟩) (D.Bj ⟨m/2,hm.2⟩) i
   ·intro j _ f
    have q:m≠2*j.val:=by intro h;apply f;ext;dsimp;have:=hm.1;omega
    rw[if_neg q,coeff_zero]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·rw[dif_neg hm];apply Finset.sum_eq_zero;intro j _
   have q:m≠2*j.val:=by have:=j.isLt;omega
   rw[if_neg q,coeff_zero]
 rw[n]
 by_cases g:m % 2=0/\i % 2=0
 ·simp only[g,and_self, ↓reduceIte]
  split_ifs with a hm
  ·rw[erU,Finset.sum_eq_single ⟨(1,0,m/2,i/2),a⟩]
   ·simp
   ·intro e _ f
    split_ifs with c
    ·exfalso;apply f;apply Subtype.ext
     rcases e with ⟨⟨u,v,p,o⟩,_⟩;simp at c;rcases c with ⟨rfl,rfl,rfl,rfl⟩;rfl
    ·rfl
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·exfalso;exact hm ⟨trivial,D.eez ⟨(1,0,m/2,i/2),a⟩⟩
  ·rw[erU];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with c
   ·exfalso;apply a
    rcases e with ⟨⟨u,v,p,o⟩,r⟩;simp at c;rcases c with ⟨rfl,rfl,rfl,rfl⟩;exact r
   ·rfl
  ·rfl
 ·simp only[g, ↓reduceIte]
  by_cases l:m % 2=1/\i % 2=0
  ·have b: ¬ (m % 2=0/\m/2<3):=by omega
   rw[dif_neg b]
   simp only[l,and_self, ↓reduceIte]
   split_ifs with a
   ·exfalso
    have hm:=(uew wY D.W_F 1 D.aJU 1 1 (m/2) (i/2)).mp a
    omega
   ·rfl
  ·simp only[l, ↓reduceIte]
   by_cases k:m % 2=0/\i % 2=1/\0<(1:ℕ)
   ·have s:i % 2≠0:=by omega
    have d:(if hm:m % 2=0/\m/2<3 then
      (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
      else 0)=if hm:m % 2=0/\m/2<3 then (D.Bj ⟨m/2,hm.2⟩).coeff (i/2) else 0:=by
     split_ifs<;>first | exact absurd ‹_› s | rfl
    rw[d]
    simp only[k,and_self, ↓reduceIte,Nat.sub_self]
    split_ifs with a hm
    ·rw[bOR,Finset.sum_eq_single ⟨(0,1,m/2,i/2),a⟩]
     ·simp
     ·intro e _ f
      split_ifs with c
      ·exfalso;apply f;apply Subtype.ext
       rcases e with ⟨⟨u,v,p,o⟩,_⟩;simp at c;rcases c with ⟨rfl,rfl,rfl,rfl⟩;rfl
      ·rfl
     ·intro h;exact absurd (Finset.mem_univ _) h
    ·exfalso;exact hm ⟨trivial,D.eez ⟨(0,1,m/2,i/2),a⟩⟩
    ·rw[bOR];symm;apply Finset.sum_eq_zero;intro e _
     split_ifs with c
     ·exfalso;apply a
      rcases e with ⟨⟨u,v,p,o⟩,r⟩;simp at c;rcases c with ⟨rfl,rfl,rfl,rfl⟩;exact r
     ·rfl
    ·rfl
   ·have b: ¬ (m % 2=0/\m/2<3):=by omega
    rw[dif_neg b]
    simp only[k, ↓reduceIte]
lemma uvp(j:Fin 3):D.f0.coeff (2*j.val)=(D.Pj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
 ·intro m _ a
  have b:2*j.val≠2*m.val:=by intro h;apply a;ext;omega
  have c:2*j.val≠2*m.val+1:=by omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg b,if_neg c,add_zero]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma uqE(j:Fin 3):D.f0.coeff (2*j.val+1)=(D.Bj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
 ·intro m _ a
  have b:2*j.val+1≠2*m.val:=by omega
  have c:2*j.val+1≠2*m.val+1:=by intro h;apply a;ext;omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg b,if_neg c,add_zero]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma ukh(j:Fin 3):D.f1.coeff (2*j.val)=D.gj j:=by
 rw[D.umE,udi,Finset.sum_eq_single j]
 ·rw[coeff_C_mul_X_pow,if_pos rfl]
 ·intro m _ a
  have b:2*j.val≠2*m.val:=by intro h;apply a;ext;omega
  rw[coeff_C_mul_X_pow,if_neg b]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma co6(m:ℕ)(a:m % 2=1):D.f1.coeff m=0:=by
 rw[D.umE,udi]
 apply Finset.sum_eq_zero;intro j _
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
lemma uj0:D.f0.natDegree<=5:=by
 rw[D.uwq]
 refine(natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply]
 have a:=j.isLt
 refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·exact(natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
 ·exact(natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
lemma uhq:D.f1.natDegree=4:=D.hf1_deg
lemma GV:D.gj 2≠0:=by
 have a:=D.ukh 2
 change D.f1.coeff 4=D.gj 2 at a
 rw[<- a,<- D.uhq]
 exact leadingCoeff_ne_zero.mpr (by intro b;have c:=D.uhq;rw[b,natDegree_zero] at c;omega)
private lemma icK{A:Type*} [CommRing A] [CharP A 2]{wY W s:ℕ}(d:0<wY)(c:KerDIdx wY W s->A):
  (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).natDegree<=s:=
 ((upr (by omega) _).mpr ⟨c,rfl,fun n f=>by
  funext ⟨⟨k,r,b,a⟩,he⟩
  have o:=((uew wY W s d k r b a).mp he).1
  rcases(show r=0\/r=1 by omega) with rfl|rfl
  ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b)).coeff (2*a)) f.symm
   rw[uha d,uha d] at h;simpa [he] using h
  ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) f.symm
   rw[uha d,uha d] at h
   have g:(2*b+1)%2=1:=by omega
   have j:(2*a)%2=0:=by omega
   have l:(2*b+1)/2=b:=by omega
   have m:(2*a)/2=a:=by omega
   simpa [g,j,l,m,he] using h⟩).2.1
lemma u0K:D.f1.eval D.P≠0:=by
 intro b
 have e:D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
  have c:D.F.natDegree<=1:=icK D.aJU D.f_coord
  have d:D.F=C D.f0+C D.f1*X:=by
   apply Polynomial.ext;intro m;cases m with
   | zero=>simp[f0,f1]
   | succ m'=>cases m' with
    | zero=>simp[f0,f1]
    | succ m''=>
     rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt c (by omega))]
     simp[coeff_C,coeff_mul_X]
  have f:=D.hFvan
  change evalContact D.F D.P=0 at f
  rw[d] at f
  simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at f
  simpa [mul_comm] using f
 rw[b,mul_zero,add_zero] at e
 let ι:Fld[X] →+* RatFunc Fld:=algebraMap Fld[X] (RatFunc Fld)
 have a:ι D.ResY=0:=by
  unfold ResY;rw[<- Polynomial.resultant_map_map]
  exact uoN.u7K
   (natDegree_map_le.trans D.uj0)
   (natDegree_map_le.trans (le_of_eq D.uhq))
   (by omega)
   (by rw[Polynomial.eval_map_apply,e,map_zero])
   (by rw[Polynomial.eval_map_apply,b,map_zero])
 exact D.hRes_ne (IsFractionRing.injective Fld[X] (RatFunc Fld) (by change ι D.ResY=ι 0;rw[a,map_zero]))
lemma aQX:D.ResY≠0:=D.hRes_ne
lemma unm(i:Idx):
  ave (BinaryIRSProfile.domain i) (D.y i) D.f0 (2*D.k i-1) /\
  ave (BinaryIRSProfile.domain i) (D.y i) D.f1 (2*D.k i-1):=
 dh7 D.aJU (BinaryIRSProfile.domain i) (D.y i) D.f_coord (D.hvan i)
attribute [irreducible] F f0 f1
end kA
end
namespace kA
variable (D:kA)
section
lemma cMR:(D.f1.eval D.P).natDegree<=D.W_F-wY+1:=by
 have a:D.f1.eval D.P = ∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
  rw[D.umE];exact map_sum (Polynomial.evalRingHom D.P) _ _
 rw[a]
 refine(natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply]
 rw[eval_mul,eval_C,eval_pow,eval_X]
 have b:(D.gj j*D.P^(2*j.val)).natDegree<=(D.gj j).natDegree+(D.P^(2*j.val)).natDegree:=
  natDegree_mul_le
 have c:(D.P^(2*j.val)).natDegree<=(2*j.val)*D.P.natDegree:=natDegree_pow_le
 have d:=D.uh3 j
 have:=D.hPdeg;have:=D.hWF_lo;have:=j.isLt
 have:(2*j.val+1)*wY=2*j.val*wY+wY:=by ring
 have f:2*j.val*D.P.natDegree<=2*j.val*wY:=Nat.mul_le_mul_left _ D.hPdeg
 have g:(2*j.val+1)*wY<=5*wY:=Nat.mul_le_mul_right wY (by omega)
 have e:1<=wY:=by norm_num[wY]
 omega
lemma di5:
  D.ResY.natDegree<=8*D.W_F-20*wY+4+(D.gj 2).natDegree:=by
 classical
 have we:5*wY<=D.W_F+1:=D.hWF_lo
 have o: ∀ m,D.f0.coeff m≠0->(D.f0.coeff m).natDegree+m*wY<=D.W_F:=by
  intro m M
  have wj:m<6:=by
   by_contra h;exact M (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt D.uj0 (by omega)))
  have t:m=0\/m=1\/m=2\/m=3\/m=4\/m=5:=by omega
  rcases t with rfl | rfl | rfl | rfl | rfl | rfl
  ·have:=D.uvp 0;simp at this;rw[this,ujX]
   have:=D.ulA 0;simp at this;omega
  ·have:=D.uqE 0;simp at this;rw[this,ujX]
   have:=D.utJ 0;simp at this
   have:wY<=D.W_F:=by have:=D.hWF_lo;have:=D.aJU;omega
   omega
  ·have:=D.uvp 1;simp at this;rw[this,ujX]
   have:=D.ulA 1;simp at this
   have:2*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.aJU;omega
   omega
  ·have:=D.uqE 1;simp at this;rw[this,ujX]
   have:=D.utJ 1;simp at this
   have:3*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.aJU;omega
   omega
  ·have:=D.uvp 2;simp at this;rw[this,ujX]
   have:=D.ulA 2;simp at this
   have:4*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.aJU;omega
   omega
  ·have:=D.uqE 2;simp at this;rw[this,ujX]
   have wa:D.Bj 2≠0:=by rw[this] at M;exact mt (uhb _).mpr M
   have U:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr wa
   rw[bOR] at U
   obtain⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero U
   split_ifs at he with L
   ·have G:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases L with ⟨h1,h2,h3,h4⟩
    rw[h1,h2,h3,h4] at G
    simp only[Fin.val_two,zero_mul,zero_add,one_mul] at G
    omega
   ·exact absurd rfl he
 have q: ∀ m,D.f1.coeff m≠0->(D.f1.coeff m).natDegree+(m+1)*wY<=D.W_F+1:=by
  intro m M
  have wi:m<5:=by
   by_contra h;exact M (coeff_eq_zero_of_natDegree_lt (by rw[D.uhq];omega))
  have t:m=0\/m=1\/m=2\/m=3\/m=4:=by omega
  rcases t with rfl | rfl | rfl | rfl | rfl
  ·have:=D.ukh 0;simp at this;rw[this];have:=D.uh3 0;simp at this;omega
  ·exact absurd (D.co6 1 rfl) M
  ·have:=D.ukh 1;simp at this;rw[this];have:=D.uh3 1;simp at this;omega
  ·exact absurd (D.co6 3 rfl) M
  ·have:=D.ukh 2;simp at this;rw[this];have:=D.uh3 2;simp at this;omega
 have s:D.f0.coeff 5≠0->(D.f0.coeff 5).natDegree+1<=(D.gj 2).natDegree:=by
  intro h5
  have Q:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
  rw[Q] at h5 ⊢
  have R:D.Bj 2≠0:=mt (uhb _).mpr h5
  rw[ujX]
  exact m1e (D.Cj 2) (D.Bj 2) R
 unfold ResY;rw[Polynomial.resultant,Matrix.det_apply]
 refine(natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
 dsimp only[Function.comp_apply]
 have E: ∀ (u:ℤˣ)(p:Fld[X]),(u • p).natDegree<=p.natDegree:=fun u p=>by
  rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
 refine(E _ _).trans ?_
 by_cases d: ∃ j:Fin 9,Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j=0
 ·obtain⟨j,hj⟩:=d
  rw[Finset.prod_eq_zero (f:=fun i=>Polynomial.sylvester D.f0 D.f1 5 4 (σ i) i) (Finset.mem_univ j) hj,
   natDegree_zero];exact Nat.zero_le _
 ·push Not at d
  let g:Fin 5->ℕ:=fun a=>(σ (Fin.castAdd 4 a)).val-a.val
  let l:Fin 4->ℕ:=fun r=>(σ (Fin.natAdd 5 r)).val-r.val
  have b:
   (∀ a:Fin 5,a.val<=(σ (Fin.castAdd 4 a)).val /\
    (σ (Fin.castAdd 4 a)).val<=a.val+4 /\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.castAdd 4 a)) (Fin.castAdd 4 a)=D.f1.coeff (g a)) /\
   (∀ r:Fin 4,r.val<=(σ (Fin.natAdd 5 r)).val /\
    (σ (Fin.natAdd 5 r)).val<=r.val+5 /\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.natAdd 5 r)) (Fin.natAdd 5 r)=D.f0.coeff (l r)):=by
   constructor
   ·intro a;have w:=d (Fin.castAdd 4 a)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at w ⊢
    split_ifs at w ⊢ with L
    ·exact⟨L.1,L.2,rfl⟩
    ·exact absurd rfl w
   ·intro r;have w:=d (Fin.natAdd 5 r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at w ⊢
    split_ifs at w ⊢ with L
    ·exact⟨L.1,L.2,rfl⟩
    ·exact absurd rfl w
  have wh:(∑ r:Fin 4,l r)+(∑ a:Fin 5,g a)=20:=by
   have wb:=Equiv.sum_comp σ (fun k:Fin 9=>k.val)
   have wf: ∑ k:Fin (5+4),(σ k).val =
     (∑ a:Fin 5,(σ (Fin.castAdd 4 a)).val)+(∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val):=
    Fin.sum_univ_add (fun k:Fin (5+4)=>(σ k).val)
   have wg: ∑ k:Fin (5+4),k.val =
     (∑ a:Fin 5,a.val)+(∑ r:Fin 4,(5+r.val)):=by
    rw[Fin.sum_univ_add (fun k:Fin (5+4)=>k.val)];rfl
   have hG:(∑ a:Fin 5,g a)+(∑ a:Fin 5,a.val) = ∑ a:Fin 5,(σ (Fin.castAdd 4 a)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro a _
    have:=(b.1 a).1;dsimp[g];omega
   have hF:(∑ r:Fin 4,l r)+(∑ r:Fin 4,r.val) = ∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have:=(b.2 r).1;dsimp[l];omega
   have h5: ∑ r:Fin 4,(5+r.val)=20 + ∑ r:Fin 4,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin];simp
   omega
  have N:(∏ j:Fin (5+4),Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j).natDegree <=
    (∑ a:Fin 5,(D.f1.coeff (g a)).natDegree)+(∑ r:Fin 4,(D.f0.coeff (l r)).natDegree):=by
   rw[Fin.prod_univ_add (f:=fun j:Fin (5+4)=>Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j)]
   refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
   ·refine(natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro a _;rw[(b.1 a).2.2]
   ·refine(natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(b.2 r).2.2]
  let F:Fin (5+4):=σ.symm ⟨8,by omega⟩
  have c:(σ F).val=8:=by simp[F]
  have z:F=Fin.castAdd 4 ⟨4,by omega⟩\/F=Fin.natAdd 5 ⟨3,by omega⟩:=by
   generalize hj8_def:F=k at c
   induction k using Fin.addCases with
   | left a=>
     left;congr 1;ext;dsimp only
     have h2:=(b.1 a).2.1;rw[c] at h2;have:=a.isLt;omega
   | right r=>
     right;congr 1;ext;dsimp only
     have h2:=(b.2 r).2.1;rw[c] at h2;have:=r.isLt;omega
  have y: ∀ a:Fin 5,D.f1.coeff (g a)≠0:=fun a=>by
   rw[<- (b.1 a).2.2];exact d (Fin.castAdd 4 a)
  have n: ∀ r:Fin 4,D.f0.coeff (l r)≠0:=fun r=>by
   rw[<- (b.2 r).2.2];exact d (Fin.natAdd 5 r)
  rcases z with S | T
  ·
   have A:g ⟨4,by omega⟩=4:=by
    show (σ (Fin.castAdd 4 ⟨4,by omega⟩)).val-4=4
    rw[<- S,c]
   have v:(D.f1.coeff (g ⟨4,by omega⟩)).natDegree=(D.gj 2).natDegree:=by
    have h4:D.f1.coeff 4=D.gj 2:=D.ukh 2
    rw[A,h4]
   have K:(∑ a∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),((D.f1.coeff (g a)).natDegree+(g a+1)*wY)) <=
     4*(D.W_F+1):=by
    calc
     _ <= ∑ _r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.W_F+1):=
       Finset.sum_le_sum fun a _=>q (g a) (y a)
     _=4*(D.W_F+1):=by simp
   have B:(∑ r:Fin 4,((D.f0.coeff (l r)).natDegree+l r*wY))<=4*D.W_F:=by
    calc
     _ <= ∑ _r:Fin 4,D.W_F:=Finset.sum_le_sum fun r _=>o (l r) (n r)
     _=4*D.W_F:=by simp
   rw[Finset.sum_add_distrib] at K B
   have P: ∑ a:Fin 5,(D.f1.coeff (g a)).natDegree =
     (D.gj 2).natDegree + ∑ a∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.f1.coeff (g a)).natDegree:=by
    rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),v]
   have I: ∑ a∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(g a+1)*wY =
     ((∑ a:Fin 5,g a)-4+4)*wY:=by
    rw[<- Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
     Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have W: ∑ a:Fin 5,g a=4 + ∑ a∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),g a:=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),A]
    congr 1;omega
   rw[<- Finset.sum_mul] at B
   have C:((∑ a:Fin 5,g a)-4+4)*wY+(∑ r:Fin 4,l r)*wY=20*wY:=by
    have wc:4 <= ∑ a:Fin 5,g a:=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),A];omega
    rw[<- Nat.add_mul];congr 1;omega
   omega
  ·
   have x:l ⟨3,by omega⟩=5:=by
    show (σ (Fin.natAdd 5 ⟨3,by omega⟩)).val-3=5
    rw[<- T,c]
   have J:(D.f0.coeff (l ⟨3,by omega⟩)).natDegree+1<=(D.gj 2).natDegree:=by
    rw[x];exact s (by rw[<- x];exact n ⟨3,by omega⟩)
   have K:(∑ a:Fin 5,((D.f1.coeff (g a)).natDegree+(g a+1)*wY))<=5*(D.W_F+1):=by
    calc
     _ <= ∑ _r':Fin 5,(D.W_F+1):=Finset.sum_le_sum fun a _=>q (g a) (y a)
     _=5*(D.W_F+1):=by simp
   have B:(∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),((D.f0.coeff (l r)).natDegree+l r*wY)) <=
     3*D.W_F:=by
    calc
     _ <= ∑ _r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),D.W_F:=
       Finset.sum_le_sum fun r _=>o (l r) (n r)
     _=3*D.W_F:=by simp
   rw[Finset.sum_add_distrib] at K B
   have O: ∑ r:Fin 4,(D.f0.coeff (l r)).natDegree =
     (D.f0.coeff (l ⟨3,by omega⟩)).natDegree +
      ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),(D.f0.coeff (l r)).natDegree:=by
    rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4))]
   have V: ∑ a:Fin 5,(g a+1)*wY=((∑ a:Fin 5,g a)+5)*wY:=by
    rw[<- Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    simp
   have H: ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),l r*wY =
     ((∑ r:Fin 4,l r)-5)*wY:=by
    rw[<- Finset.sum_mul]
    have W: ∑ r:Fin 4,l r=5 + ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),l r:=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),x]
    congr 1;omega
   have C:((∑ a:Fin 5,g a)+5)*wY+((∑ r:Fin 4,l r)-5)*wY=20*wY:=by
    have wd:5 <= ∑ r:Fin 4,l r:=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),x];omega
    rw[<- Nat.add_mul];congr 1;omega
   omega
lemma cLK:D.ResY.natDegree<=9*D.W_F-25*wY+5:=by
 have a:=D.di5
 have b:=D.uh3 2
 have c:=D.hWF_lo
 omega
noncomputable def Bsh (y0:Fld)(j:Fin 3):Fld[X]:=
 match j.val with
 | 0=>D.Bj 0+C (y0^2)*D.Bj 1+C (y0^4)*D.Bj 2
 | 1=>D.Bj 1
 | _=>D.Bj 2
noncomputable def ahV (y0:Fld)(j:Fin 3):Fld[X]:=
 match j.val with
 | 0=>D.Pj 0+C (y0^2)*D.Pj 1+C (y0^4)*D.Pj 2+C y0*D.Bsh y0 0
 | 1=>D.Pj 1+C y0*D.Bsh y0 1
 | _=>D.Pj 2+C y0*D.Bsh y0 2
noncomputable def axF (x0 y0:Fld)(j:Fin 3):Fld[X]:=
 match j.val with
 | 0=>D.Cj 0+C (y0^2)*D.Cj 1+C (y0^4)*D.Cj 2+C x0*D.Bsh y0 0
 | 1=>D.Cj 1+C x0*D.Bsh y0 1
 | _=>D.Cj 2+C x0*D.Bsh y0 2
lemma uwD(x0 y0:Fld):
  tU x0 y0 D.f0 =
   ∑ j:Fin 3,(C (((D.ahV y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val) +
    C (((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val+1)):=by
 have f:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have d:(2:BiPoly Fld)=0:=CharTwo.two_eq_zero
 have e:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[f,map_pow];ring
 have a: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=>by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,e,add_comp,C_comp,X_comp]
 have c:(C (C y0)+X:BiPoly Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:BiPoly Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[d,map_pow,map_pow];ring
 have b:(C (C y0)+X:BiPoly Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:BiPoly Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[c]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[d,<- map_pow,<- map_pow];ring_nf
 rw[D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
  uwC,ukZ,aLu,uoE,bcU,a]
 simp only[ahV,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[show (C (C y0)+X:BiPoly Fld)^3=(C (C y0)+X)*(C (C y0)+X)^2 by ring,
   show (C (C y0)+X:BiPoly Fld)^5=(C (C y0)+X)*(C (C y0)+X)^4 by ring,
   c,b]
 generalize C (((D.Pj 0).comp (C (x0^2)+X)).comp (X^2))=p0
 generalize C (((D.Pj 1).comp (C (x0^2)+X)).comp (X^2))=p1
 generalize C (((D.Pj 2).comp (C (x0^2)+X)).comp (X^2))=p2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
lemma u22(x0 y0:Fld):
  tU x0 y0 D.f1 =
   ∑ j:Fin 3,C (((D.axF x0 y0 j).comp (C (x0^2)+X)).comp (X^2) +
    X*((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val):=by
 have f:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have d:(2:BiPoly Fld)=0:=CharTwo.two_eq_zero
 have e:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[f,map_pow];ring
 have a: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=>by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,e,add_comp,C_comp,X_comp]
 have c:(C (C y0)+X:BiPoly Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:BiPoly Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[d,map_pow,map_pow];ring
 have b:(C (C y0)+X:BiPoly Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:BiPoly Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[c]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[d,<- map_pow,<- map_pow];ring_nf
 rw[D.umE,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[gj,Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
  uwC,ukZ,aLu,uoE,bcU,
  add_comp,mul_comp,X_comp,a,map_add,map_mul]
 simp only[axF,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[c,b]
 generalize C (((D.Cj 0).comp (C (x0^2)+X)).comp (X^2))=c0
 generalize C (((D.Cj 1).comp (C (x0^2)+X)).comp (X^2))=c1
 generalize C (((D.Cj 2).comp (C (x0^2)+X)).comp (X^2))=c2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
lemma upQ(i:Idx)(j:Fin 3):
  let f:Fld:=BinaryIRSProfile.domain i^2
  (X-C f)^(D.k i-j.val)∣D.ahV (D.y i) j /\
  (X-C f)^(D.k i-j.val)∣D.axF (BinaryIRSProfile.domain i) (D.y i) j /\
  (X-C f)^(D.k i-1-j.val)∣D.Bsh (D.y i) j:=by
 intro f
 set l:=BinaryIRSProfile.domain i
 set g:=D.y i
 have⟨hm0,hm1⟩:=D.unm i
 have b: ∀ a,((tU l g D.f0).coeff (2*j.val)).coeff (2*a) =
   ((D.ahV g j).comp (C f+X)).coeff a:=by
  intro a;rw[D.uwD l g,udi,Finset.sum_eq_single j]
  ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
   exact utY _ a
  ·intro m _ e
   have n:2*j.val≠2*m.val:=by intro h;apply e;ext;omega
   have o:2*j.val≠2*m.val+1:=by omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg n,if_neg o,add_zero]
  ·intro h;exact absurd (Finset.mem_univ _) h
 have c: ∀ a,((tU l g D.f0).coeff (2*j.val+1)).coeff (2*a) =
   ((D.Bsh g j).comp (C f+X)).coeff a:=by
  intro a;rw[D.uwD l g,udi,Finset.sum_eq_single j]
  ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
   exact utY _ a
  ·intro m _ e
   have n:2*j.val+1≠2*m.val:=by omega
   have o:2*j.val+1≠2*m.val+1:=by intro h;apply e;ext;omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg n,if_neg o,add_zero]
  ·intro h;exact absurd (Finset.mem_univ _) h
 have d: ∀ a,((tU l g D.f1).coeff (2*j.val)).coeff (2*a) =
   ((D.axF l g j).comp (C f+X)).coeff a:=by
  intro a;rw[D.u22 l g,udi,Finset.sum_eq_single j]
  ·rw[coeff_C_mul_X_pow,if_pos rfl,u6U]
   have r:(2*a) % 2=0:=by omega
   have q:(2*a)/2=a:=by omega
   simp only[r,q, ↓reduceIte]
   rfl
  ·intro m _ e
   have n:2*j.val≠2*m.val:=by intro h;apply e;ext;omega
   rw[coeff_C_mul_X_pow,if_neg n]
  ·intro h;exact absurd (Finset.mem_univ _) h
 refine⟨uum _ f _ fun a p=> ?_,
     uum _ f _ fun a p=> ?_,
     uum _ f _ fun a p=> ?_⟩
 ·rw[<- b a];exact hm0 (2*a) (2*j.val) (by omega)
 ·rw[<- d a];exact hm1 (2*a) (2*j.val) (by omega)
 ·rw[<- c a];exact hm0 (2*a) (2*j.val+1) (by omega)
lemma utB(i:Idx):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-5)∣D.gj 2:=by
 have⟨_,hA1,hB⟩:=D.upQ i 2
 set a:=BinaryIRSProfile.domain i
 set c:=D.y i
 have d:D.gj 2=(D.axF a c 2).comp (X^2)+(X-C a)*(D.Bsh c 2).comp (X^2):=by
  simp only[gj,axF,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,sub_eq_add_neg,CharTwo.neg_eq]
  have f:C a*(D.Bj 2).comp (X^2)+C a*(D.Bj 2).comp (X^2)=0:=CharTwo.add_self_eq_zero _
  linear_combination -f
 rw[d]
 apply dvd_add
 ·refine(pow_dvd_pow (X-C a) (show 2*D.k i-5<=2*(D.k i-2) by omega)).trans ?_
  exact(u03 _ a _).mpr hA1
 ·by_cases e:3<=D.k i
  ·have b:2*D.k i-5=1+2*(D.k i-1-2):=by omega
   rw[b,pow_add,pow_one]
   exact mul_dvd_mul dvd_rfl ((u03 _ a _).mpr hB)
  ·have:2*D.k i-5=0:=by omega
   rw[this,pow_zero];exact one_dvd _
lemma cpb(i:Idx)(m:i∈D.Az):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval D.P:=by
 set c:=BinaryIRSProfile.domain i
 set d:=D.y i
 have e:D.P.eval c=d:=D.hagree i m
 have⟨_,hm1⟩:=D.unm i
 apply uum _ c _
 have l:(D.f1.eval D.P).comp (C c+X) =
   (tU c d D.f1).eval (D.P.comp (C c+X)-C d):=by
  unfold tU
  rw[Polynomial.eval_comp,eval_add,eval_C,eval_X,add_sub_cancel]
  exact(Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C c+X)) (x:=D.P) (p:=D.f1)).symm
 rw[l]
 have a:X∣(D.P.comp (C c+X)-C d):=by
  rw[X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,
   coeff_C_zero,e,sub_self]
 set Q:=D.P.comp (C c+X)-C d
 have b:X^(2*D.k i-1)∣(tU c d D.f1).eval Q:=by
  rw[eval_eq_sum_range]
  apply Finset.dvd_sum;intro j _
  have h:X^(2*D.k i-1-j)∣(tU c d D.f1).coeff j:=by
   simpa only[one_mul] using (u6K c d D.f1 (2*D.k i-1)).mp hm1 j
  have g:X^j∣Q^j:=pow_dvd_pow_of_dvd a j
  exact(pow_dvd_pow X (show 2*D.k i-1<=(2*D.k i-1-j)+j by omega)).trans
   (by rw[pow_add];exact mul_dvd_mul h g)
 exact X_pow_dvd_iff.mp b
def u05(k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 1 else if k=2 then 11 else 29+18*(k-3)
def cL6(k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 4 else if k=2 then 16 else 34+18*(k-3)
private lemma fCb{R:Type*} [CommRing R] [CharP R 2](p:Polynomial R)(c:p.natDegree<=2):
  p^2 = ∑ j:Fin 3,C ((p.coeff j.val)^2)*X^(2*j.val):=by
 have b:(2:Polynomial R)=0:=CharTwo.two_eq_zero
 have a:p=C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2:=by
  ext m;cases m with
  | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
  | succ m'=>cases m' with
   | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
   | succ m''=>cases m'' with
    | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
    | succ m'''=>rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt c (by omega))];simp[coeff_C,coeff_X,coeff_X_pow]
 rw[Fin.sum_univ_three];conv_lhs=>rw[a]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,map_pow]
 linear_combination (C (p.coeff 0)*C (p.coeff 1)*X+C (p.coeff 0)*C (p.coeff 2)*X^2+C (p.coeff 1)*C (p.coeff 2)*X^3)*b
private lemma dvi{R:Type*} [CommRing R](f:Fin 3->R)(j:Fin 3):
  (∑ m:Fin 3,C (f m)*X^m.val).coeff j.val=f j:=by
 rw[udi,Finset.sum_eq_single j]
 ·simp[coeff_C_mul_X_pow]
 ·intro m _ a;rw[coeff_C_mul_X_pow,if_neg (fun h=>a (Fin.ext h.symm))]
 ·intro h;exact absurd (Finset.mem_univ _) h
private lemma emf{p:Fld[X]}{a:Fld}{n:ℕ}(h:(X-C a)^n∣p):
  X^(2*n)∣(p.comp (C a+X)).comp (X^2):=by
 rcases X_pow_dvd_iff.mpr (u5V _ a _ h) with ⟨q,b⟩
 refine⟨q.comp (X^2),?_⟩
 rw[b,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
private lemma fAs{p:Fld[X]}{a:Fld}{n:ℕ}(h:(X-C a)^n∣p):
  X^(4*n)∣((p.comp (C a+X)).comp (X^2))^2:=by
 rw[show 4*n=2*n*2 by omega,pow_mul]
 exact pow_dvd_pow_of_dvd (emf h) 2
private lemma ief(k c:ℕ):
  ((u3n 5 (4*k+2) 2 (2*k-1+c) 2).take (5*2)).sum<=20:=by
 have e: ∀ x∈u3n 5 (4*k+2) 2 (2*k-1+c) 2,x<=2:=by
  intro x g;unfold u3n at g
  have d:=(List.mergeSort_perm _ (fun a b:ℕ=>decide (a>=b))).mem_iff.mp g
  simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at d
  rcases d with ⟨p,_,_,rfl⟩ | ⟨q,_,_,rfl⟩<;>unfold ayi<;>omega
 have f: ∀ (l:List ℕ)(n:ℕ),(∀ x∈l,x<=2)->(l.take n).sum<=2*n:=by
  intro l;induction l with
  | nil=>intro n _;simp
  | cons a t ih=>
   intro n h;cases n with
   | zero=>simp
   | succ n'=>
    simp only[List.take_succ_cons,List.sum_cons]
    have m:=h a (by simp)
    have o:=ih n' (fun y j=>h y (by simp[j]));omega
 exact f _ 10 e
lemma lKG(i:Idx)(c:ℕ)(hu:c<=1)
  (l: ∀ j:Fin 3,(X-C (BinaryIRSProfile.domain i^2))^(D.k i-(1-c)-j.val)∣D.Bsh (D.y i) j):
  (X-C (BinaryIRSProfile.domain i))^(if c=0 then u05 (D.k i) else cL6 (D.k i))∣D.ResY:=by
 set d:=BinaryIRSProfile.domain i
 set f:=D.y i
 set s:=d^2
 set k:=D.k i
 by_cases Q:k=0
 ·simp[Q,u05,cL6]
 have o:Polynomial.resultant (tU d f D.f0) (tU d f D.f1) 5 4 =
   D.ResY.comp (C d+X):=
  u8a d f D.f0 D.f1 5 4 D.uj0 (le_of_eq D.uhq)
 suffices hX:X^(if c=0 then u05 k else cL6 k) ∣
   Polynomial.resultant (tU d f D.f0) (tU d f D.f1) 5 4 by
  rw[o] at hX
  exact uum D.ResY d _ (X_pow_dvd_iff.mp hX)
 by_cases R:k=1
 ·
  have h1:ug0 5 (1+c) 4 (1+c)=if c=0 then 1 else 4:=by
   rcases(show c=0\/c=1 by omega) with rfl | rfl<;>decide
  have F:ave d f D.f0 (1+c):=by
   intro a b V
   rw[D.uwD d f,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
   have hA:(if b=2*j.val then ((D.ahV f j).comp (C s+X)).comp (X^2) else 0).coeff a=0:=by
    split_ifs with hb
    ·by_cases ha:a % 2=0
     ·rw[show a=2*(a/2) by omega,utY]
      exact u5V _ s _ (D.upQ i j).1 (a/2) (by omega)
     ·rw[show a=2*(a/2)+1 by omega,uvd]
    ·simp
   have hB:(if b=2*j.val+1 then ((D.Bsh f j).comp (C s+X)).comp (X^2) else 0).coeff a=0:=by
    split_ifs with hb
    ·by_cases ha:a % 2=0
     ·rw[show a=2*(a/2) by omega,utY]
      exact u5V _ s _ (l j) (a/2) (by omega)
     ·rw[show a=2*(a/2)+1 by omega,uvd]
    ·simp
   rw[hA,hB,add_zero]
  have wa:ave d f D.f1 (1+c):=by
   intro a b V
   rw[D.u22 d f,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_C_mul_X_pow]
   split_ifs with hb
   ·rw[u6U]
    split_ifs with ha
    ·exact u5V _ s _ (D.upQ i j).2.1 (a/2) (by omega)
    ·exact u5V _ s _ (l j) (a/2) (by omega)
   ·simp
  have hd:=djv d f D.f0 D.f1 5 (1+c) 4 (1+c)
   F wa D.uj0 (le_of_eq D.uhq)
  rw[h1] at hd
  simpa [R,u05,cL6] using hd
 ·
  have we:2<=k:=by omega
  let t:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.ahV f j).comp (C s+X)).comp (X^2))*X^j.val
  let n:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.Bsh f j).comp (C s+X)).comp (X^2))*X^j.val
  let g:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.axF d f j).comp (C s+X)).comp (X^2))*X^j.val
  let e:BiPoly Fld:=g+C X*n
  have N:tU d f D.f0=t.comp (X^2)+X*n.comp (X^2):=by
   rw[D.uwD d f]
   simp only[t,n,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,zero_add]
   ring
  have z:tU d f D.f1=e.comp (X^2):=by
   rw[D.u22 d f]
   simp only[e,g,n,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,map_add,map_mul]
   ring
  have E:t.natDegree<=2:=by
   refine(natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact(natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have G:n.natDegree<=2:=by
   refine(natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact(natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have w:g.natDegree<=2:=by
   refine(natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact(natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have u:e.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le w ((natDegree_C_mul_le _ _).trans G))
  let Ψ:BiPoly Fld:=C (X^2)*t^2+X*g^2
  have K:e+C X*n=g:=by
   dsimp only[e]
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have I:X^4*Polynomial.resultant (tU d f D.f0) (tU d f D.f1) 5 4 =
    Polynomial.resultant Ψ e 5 2:=by
   have v:e.coeff 2≠0:=by
    have h2:e.coeff 2=(D.gj 2).comp (C d+X):=by
     have h:=congrArg (fun p:BiPoly Fld=>p.coeff 4) z
     have hL:(tU d f D.f1).coeff 4=(D.gj 2).comp (C d+X):=by
      rw[D.u22 d f,udi,Finset.sum_eq_single (2:Fin 3)]
      ·simp only[coeff_C_mul_X_pow,Fin.val_two, ↓reduceIte]
       have T:(2:Fld[X])=0:=CharTwo.two_eq_zero
       have S:(C d+X:Fld[X])^2=C (d^2)+X^2:=by
        calc
         (C d+X:Fld[X])^2=C d^2+2*C d*X+X^2:=by ring
         _=C (d^2)+X^2:=by rw[T,map_pow];ring
       have M: ∀ q:Fld[X],(q.comp (X^2)).comp (C d+X)=(q.comp (C (d^2)+X)).comp (X^2):=fun q=>by
        rw[comp_assoc,comp_assoc,pow_comp,X_comp,S,add_comp,C_comp,X_comp]
       simp only[gj,axF,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,X_comp,M,s]
       ring
      ·intro j _ wb;have:4≠2*j.val:=by have:=j.isLt;intro he;apply wb;ext;omega
       rw[coeff_C_mul_X_pow,if_neg this]
      ·intro h;exact absurd (Finset.mem_univ _) h
     rw[hL] at h
     have hR:(e.comp (X^2)).coeff 4=e.coeff 2:=utY e 2
     rw[hR] at h;exact h.symm
    rw[h2];intro h0;apply D.GV
    have hb:=congrArg (fun p:Fld[X]=>p.comp (X-C d)) h0
    simp only[comp_assoc,add_comp,X_comp,C_comp,add_sub_cancel,comp_X,zero_comp] at hb
    exact hb
   haveI:CharP (RatFunc Fld) 2:=
    charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
   rw[N,z]
   exact mkq (algebraMap Fld[X] (RatFunc Fld))
    (IsFractionRing.injective Fld[X] (RatFunc Fld)) t n g e Ψ E G u v K rfl
  have J: ∀ r,X^(4*k+2-2*r)∣Ψ.coeff r:=by
   intro r
   have B: ∀ j:Fin 3,t.coeff j.val=((D.ahV f j).comp (C s+X)).comp (X^2):=
    fun j=>dvi (fun m=>((D.ahV f m).comp (C s+X)).comp (X^2)) j
   have A: ∀ j:Fin 3,g.coeff j.val=((D.axF d f j).comp (C s+X)).comp (X^2):=
    fun j=>dvi (fun m=>((D.axF d f m).comp (C s+X)).comp (X^2)) j
   dsimp only[Ψ]
   rw[fCb t E,fCb g w,coeff_add,coeff_C_mul,udi,Finset.mul_sum]
   apply dvd_add
   ·apply Finset.dvd_sum;intro j _
    rw[coeff_C_mul_X_pow]
    split_ifs with hr
    ·subst hr;rw[B j]
     exact(pow_dvd_pow X (show 4*k+2-2*(2*j.val)<=2+4*(k-j.val) by omega)).trans
      (by rw[pow_add];exact mul_dvd_mul dvd_rfl (fAs (D.upQ i j).1))
    ·rw[mul_zero];exact dvd_zero _
   ·cases r with
    | zero=>simp
    | succ r'=>
      rw[coeff_X_mul,udi]
      apply Finset.dvd_sum;intro j _
      rw[coeff_C_mul_X_pow]
      split_ifs with hr
      ·subst hr;rw[A j]
       exact(pow_dvd_pow X (show 4*k+2-2*(2*j.val+1)<=4*(k-j.val) by omega)).trans
        (fAs (D.upQ i j).2.1)
      ·exact dvd_zero _
  have L: ∀ r,X^(2*k-1+c-2*r)∣e.coeff r:=by
   intro r
   by_cases wc:r<3
   ·let j:Fin 3:=⟨r,wc⟩
    have U:e.coeff r=((D.axF d f j).comp (C s+X)).comp (X^2) +
      X*((D.Bsh f j).comp (C s+X)).comp (X^2):=by
     dsimp only[e,g,n];rw[coeff_add,coeff_C_mul]
     rw[show r=j.val from rfl,dvi,dvi]
    rw[U];apply dvd_add
    ·exact(pow_dvd_pow X (show 2*k-1+c-2*r<=2*(k-r) by omega)).trans
      (emf (D.upQ i j).2.1)
    ·exact(pow_dvd_pow X (show 2*k-1+c-2*r<=1+2*(k-(1-c)-r) by omega)).trans
      (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl (emf (l j)))
   ·rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt u (by omega))];exact dvd_zero _
  have O:Ψ.natDegree<=5:=by
   refine(natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))) ?_)
   have wf:(X:BiPoly Fld).natDegree<=1:=natDegree_X_le
   have wd:(g^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
  have x:=ehj (X:Fld[X]) Ψ e 5 (4*k+2) 2 (2*k-1+c) 2
   O u J L
  rw[<- I] at x
  have P:((u3n 5 (4*k+2) 2 (2*k-1+c) 2).take (5*2)).sum<=20:=ief k c
  have W:4+(if c=0 then u05 k else cL6 k) <=
    uk7 5 (4*k+2) 2 (2*k-1+c) 2:=by
   unfold uk7
   simp only[show (5:ℕ)≠0 by omega,show (2:ℕ)≠0 by omega, ↓reduceIte]
   rcases(show c=0\/c=1 by omega) with rfl | rfl<;>
    (simp only[u05,cL6,Q,R, ↓reduceIte];split_ifs<;>omega)
  have H:=(pow_dvd_pow (X:Fld[X]) W).trans x
  rw[pow_add] at H
  exact(mul_dvd_mul_iff_left (pow_ne_zero 4 X_ne_zero)).mp H
end
section
lemma fuQ(i:Idx):
  (X-C (BinaryIRSProfile.domain i))^u05 (D.k i)∣D.ResY:=by
 simpa using D.lKG i 0 (by omega) fun j=>(D.upQ i j).2.2
noncomputable def n0 (D:kA):ℕ:=(Finset.univ.filter fun i:Idx=>D.k i=0).card
noncomputable def n1 (D:kA):ℕ:=(Finset.univ.filter fun i:Idx=>D.k i=1).card
noncomputable def n2 (D:kA):ℕ:=(Finset.univ.filter fun i:Idx=>D.k i=2).card
noncomputable def n3 (D:kA):ℕ:=(Finset.univ.filter fun i:Idx=>3<=D.k i).card
noncomputable def nt (D:kA):ℕ:= ∑ i:Idx,(D.k i-3)
noncomputable def a0 (D:kA):ℕ:=(D.Az.filter fun i:Idx=>D.k i=0).card
noncomputable def a1 (D:kA):ℕ:=(D.Az.filter fun i:Idx=>D.k i=1).card
noncomputable def a2 (D:kA):ℕ:=(D.Az.filter fun i:Idx=>D.k i=2).card
noncomputable def a3 (D:kA):ℕ:=(D.Az.filter fun i:Idx=>3<=D.k i).card
attribute [irreducible] n0 n1 n2 n3 nt a0 a1 a2 a3
end
section
lemma asJ:D.n0+D.n1+D.n2+D.n3=N:=by
 have a: ∀ S:Finset Idx,
   (S.filter fun i=>D.k i=0).card+(S.filter fun i=>D.k i=1).card +
   (S.filter fun i=>D.k i=2).card+(S.filter fun i=>3<=D.k i).card=S.card:=by
  intro S
  have b: ∑ _i∈S,(1:ℕ) =
    (∑ i∈S,if D.k i=0 then 1 else 0)+(∑ i∈S,if D.k i=1 then 1 else 0) +
    (∑ i∈S,if D.k i=2 then 1 else 0)+(∑ i∈S,if 3<=D.k i then 1 else 0):=by
   rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  simp only[Finset.sum_const,smul_eq_mul,mul_one,<- Finset.card_filter] at b
  exact b.symm
 unfold n0 n1 n2 n3
 exact(a Finset.univ).trans BinaryIRSProfile.card_index
lemma u9z:D.a0+D.a1+D.a2+D.a3=D.Az.card:=by
 have a: ∑ i∈D.Az,(1:ℕ) =
   (∑ i∈D.Az,if D.k i=0 then 1 else 0)+(∑ i∈D.Az,if D.k i=1 then 1 else 0) +
   (∑ i∈D.Az,if D.k i=2 then 1 else 0)+(∑ i∈D.Az,if 3<=D.k i then 1 else 0):=by
  rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
 simp only[Finset.sum_const,smul_eq_mul,mul_one,<- Finset.card_filter] at a
 unfold a0 a1 a2 a3;exact a.symm
lemma cxh:D.a0<=D.n0/\D.a1<=D.n1/\D.a2<=D.n2/\D.a3<=D.n3:=by
 unfold a0 a1 a2 a3 n0 n1 n2 n3
 refine⟨Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))⟩
lemma fmT:D.a1+3*D.a2+5*D.a3<=D.W_F-wY+1:=by
 have b:D.a1+3*D.a2+5*D.a3 <= ∑ i∈D.Az,(2*D.k i-1):=by
  have a:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3<=D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[a];apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 exact b.trans ((utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.f1.eval D.P) D.u0K _ D.cpb).trans D.cMR)
lemma hBF:D.n3+2*D.nt<=D.W_F+1-5*wY:=by
 have c:D.n3+2*D.nt = ∑ i:Idx,(2*D.k i-5):=by
  have a: ∀ S:Finset Idx,
    (S.filter fun i=>3<=D.k i).card+2 * ∑ i∈S,(D.k i-3) = ∑ i∈S,(2*D.k i-5):=by
   intro S
   have b:(S.filter fun i=>3<=D.k i).card+2 * ∑ i∈S,(D.k i-3) =
     ∑ i∈S,((if 3<=D.k i then 1 else 0)+2*(D.k i-3)):=by
    rw[Finset.sum_add_distrib,<- Finset.mul_sum]
    simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   rw[b];apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  unfold n3 nt;exact a Finset.univ
 rw[c]
 exact(utE Finset.univ BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.gj 2) D.GV _ (fun i _=>D.utB i)).trans (D.uh3 2)
end
section
noncomputable def ccA:Matrix (Fin 3) (Fin 3) Fld[X]:=
 Matrix.of fun j c=>match c.val with | 0=>D.Pj j | 1=>D.Cj j | _=>D.Bj j
noncomputable def bbc:Fld[X]:=D.ccA.det
end
section
lemma m1f:2*D.bbc.natDegree<=3*D.W_F-8*wY+1:=by
 have k:D.bbc =
   D.Pj 0*D.Cj 1*D.Bj 2+D.Cj 0*D.Bj 1*D.Pj 2+D.Bj 0*D.Pj 1*D.Cj 2 +
   D.Pj 2*D.Cj 1*D.Bj 0+D.Cj 2*D.Bj 1*D.Pj 0+D.Bj 2*D.Pj 1*D.Cj 0:=by
  unfold bbc ccA;rw[Matrix.det_fin_three]
  simp only[Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring
 have A:=D.hWF_lo
 have c: ∀ (g h f:Fin 3),g.val+h.val+f.val=3 ->
   2*(D.Pj g*D.Cj h*D.Bj f).natDegree<=3*D.W_F-8*wY+1:=by
  intro g h f w
  have J:=D.ulA g
  have I:=D.uu1 h
  have C:=D.utJ f
  have E:(D.Pj g*D.Cj h*D.Bj f).natDegree<=(D.Pj g).natDegree+(D.Cj h).natDegree+(D.Bj f).natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have s:=g.isLt;have t:=h.isLt;have u:=f.isLt
  have n:2*g.val*wY+(2*h.val+1)*wY+(2*f.val+1)*wY=8*wY:=by
   have B:2*g.val+(2*h.val+1)+(2*f.val+1)=8:=by omega
   calc
    2*g.val*wY+(2*h.val+1)*wY+(2*f.val+1)*wY
     = (2*g.val+(2*h.val+1)+(2*f.val+1))*wY:=by ring
    _=8*wY:=by rw[B]
  have p:2*g.val*wY<=D.W_F:=by
   have o:2*g.val*wY<=4*wY:=Nat.mul_le_mul_right wY (by omega)
   have G:1<=wY:=by norm_num[wY]
   omega
  have q:(2*h.val+1)*wY<=D.W_F+1:=
   (Nat.mul_le_mul_right wY (show 2*h.val+1<=5 by omega)).trans A
  by_cases j:D.Bj f=0
  ·simp[j]
  ·have r:(2*f.val+1)*wY<=D.W_F:=by
    have l:(D.Bj f).coeff (D.Bj f).natDegree≠0:=leadingCoeff_ne_zero.mpr j
    rw[bOR] at l
    obtain⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero l
    split_ifs at he with m
    ·have v:=(uew wY D.W_F 1 D.aJU e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
     rcases m with ⟨x,y,z,o⟩
     rw[x,y,z,o] at v
     simp only[zero_mul,zero_add] at v
     have:1*wY+2*f.val*wY=(2*f.val+1)*wY:=by ring
     omega
    ·exact absurd rfl he
   omega
 rw[k]
 have d: ∀ a b:Fld[X],2*a.natDegree<=3*D.W_F-8*wY+1 ->
   2*b.natDegree<=3*D.W_F-8*wY+1->2*(a+b).natDegree<=3*D.W_F-8*wY+1:=fun a b H C=>by
  have:=natDegree_add_le a b;omega
 apply d;apply d;apply d;apply d;apply d
 ·exact c 0 1 2 rfl
 ·rw[show D.Cj 0*D.Bj 1*D.Pj 2=D.Pj 2*D.Cj 0*D.Bj 1 by ring];exact c 2 0 1 rfl
 ·rw[show D.Bj 0*D.Pj 1*D.Cj 2=D.Pj 1*D.Cj 2*D.Bj 0 by ring];exact c 1 2 0 rfl
 ·exact c 2 1 0 rfl
 ·rw[show D.Cj 2*D.Bj 1*D.Pj 0=D.Pj 0*D.Cj 2*D.Bj 1 by ring];exact c 0 2 1 rfl
 ·rw[show D.Bj 2*D.Pj 1*D.Cj 0=D.Pj 1*D.Cj 0*D.Bj 2 by ring];exact c 1 0 2 rfl
def a2u(k:ℕ):ℕ:=
 if k<=1 then 0 else if k=2 then 2 else 5+3*(k-3)
end
section
private lemma iiQ{R:Type*} [CommRing R] [CharP R 2]
  (t p q s n o r l m x y u v:R):
  let j:=r+u*l+v*m
  let c:=t+u*p+v*q+y*j
  let d:=p+y*l
  let e:=q+y*m
  let f:=s+u*n+v*o+x*j
  let g:=n+x*l
  let h:=o+x*m
  t*n*m+s*l*q+r*p*o+q*n*r+o*l*t+m*p*s =
  c*g*m+f*l*e+j*d*h+e*g*j+h*l*c+m*d*f:=by
 intro j c d e f g h
 have k:∀ a b:R,a+b=a-b:=fun a b=>by rw[sub_eq_add_neg,CharTwo.neg_eq]
 rw[k (t*n*m+s*l*q+r*p*o) (q*n*r),k _ (o*l*t),k _ (m*p*s)]
 rw[k (c*g*m+f*l*e+j*d*h) (e*g*j),
  k _ (h*l*c),k _ (m*d*f)]
 dsimp only[j,c,d,e,f,g,h];ring
lemma lKH(i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^a2u (D.k i)∣D.bbc:=by
 set c:=BinaryIRSProfile.domain i
 set a:=D.y i
 set m:=c^2
 have d:D.bbc =
   D.ahV a 0*D.axF c a 1*D.Bsh a 2+D.axF c a 0*D.Bsh a 1*D.ahV a 2 +
   D.Bsh a 0*D.ahV a 1*D.axF c a 2+D.ahV a 2*D.axF c a 1*D.Bsh a 0 +
   D.axF c a 2*D.Bsh a 1*D.ahV a 0+D.Bsh a 2*D.ahV a 1*D.axF c a 0:=by
  have e:D.bbc =
    D.Pj 0*D.Cj 1*D.Bj 2+D.Cj 0*D.Bj 1*D.Pj 2+D.Bj 0*D.Pj 1*D.Cj 2 +
    D.Pj 2*D.Cj 1*D.Bj 0+D.Cj 2*D.Bj 1*D.Pj 0+D.Bj 2*D.Pj 1*D.Cj 0:=by
   unfold bbc ccA;rw[Matrix.det_fin_three]
   simp only[Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq];ring
  rw[e]
  exact iiQ (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2)
   (D.Bj 0) (D.Bj 1) (D.Bj 2) (C c) (C a) (C (a^2)) (C (a^4))
 rw[d]
 have b: ∀ (f g h:Fin 3),f.val+g.val+h.val=3 ->
   (X-C m)^a2u (D.k i)∣D.ahV a f*D.axF c a g*D.Bsh a h:=by
  intro f g h l
  have n:=(D.upQ i f).1
  have o:=(D.upQ i g).2.1
  have p:=(D.upQ i h).2.2
  have j:a2u (D.k i)<=(D.k i-f.val)+(D.k i-g.val)+(D.k i-1-h.val):=by
   unfold a2u;split_ifs<;>omega
  exact(pow_dvd_pow (X-C m) j).trans (by rw[pow_add,pow_add];exact mul_dvd_mul (mul_dvd_mul n o) p)
 apply dvd_add;apply dvd_add;apply dvd_add;apply dvd_add;apply dvd_add
 ·exact b 0 1 2 rfl
 ·rw[show D.axF c a 0*D.Bsh a 1*D.ahV a 2=D.ahV a 2*D.axF c a 0*D.Bsh a 1 by ring]
  exact b 2 0 1 rfl
 ·rw[show D.Bsh a 0*D.ahV a 1*D.axF c a 2=D.ahV a 1*D.axF c a 2*D.Bsh a 0 by ring]
  exact b 1 2 0 rfl
 ·exact b 2 1 0 rfl
 ·rw[show D.axF c a 2*D.Bsh a 1*D.ahV a 0=D.ahV a 0*D.axF c a 2*D.Bsh a 1 by ring]
  exact b 0 2 1 rfl
 ·rw[show D.Bsh a 2*D.ahV a 1*D.axF c a 0=D.ahV a 1*D.axF c a 0*D.Bsh a 2 by ring]
  exact b 1 0 2 rfl
end
section
lemma lNm(a:D.bbc=0):
  ∃ p c b:Fld[X],
   (p≠0\/c≠0\/b≠0) /\
   (∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d) /\
   (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0):=by
 obtain⟨p0,c0,b0,hne0,hsyzM⟩:=lNv
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (fun x=>by
   obtain⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors Fld[X]) x
   exact⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩)
  D.ccA a
 have e: ∀ j:Fin 3,p0*D.Pj j+c0*D.Cj j+b0*D.Bj j=0:=fun j=>by
  simpa [ccA] using hsyzM j
 obtain⟨g,p,c,b,hg_ne,hp,hc,hb,hne,hcop⟩:=lsd hne0
 refine⟨p,c,b,hne,hcop,fun j=> ?_⟩
 apply mul_left_cancel₀ hg_ne
 rw[mul_zero]
 calc
  g*(p*D.Pj j+c*D.Cj j+b*D.Bj j)
   = (g*p)*D.Pj j+(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
  _=p0*D.Pj j+c0*D.Cj j+b0*D.Bj j:=by rw[<- hp,<- hc,<- hb]
  _=0:=e j
end
end kA
namespace kA
variable (D:kA)
end kA
def cPt(D:kA):Prop:=
 ∃ p c b:Fld[X],
  p≠0/\(∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d) /\
  (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) /\
  p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
structure pX (D:kA) where
 p:Fld[X]
 c:Fld[X]
 b:Fld[X]
 hp:p≠0
 hcop: ∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d
 hsyz: ∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0
 hUP_ne:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)≠0
namespace pX
variable {D:kA}(S:pX D)
noncomputable def R:Fld[X]:=S.b.comp (X^2)+X*S.c.comp (X^2)
noncomputable def q:Fld[X]:=S.b^2+X*S.c^2
noncomputable def UP:Fld[X]:=S.p.comp (X^2)*D.P+S.R
lemma jiR:S.UP=S.p.comp (X^2)*D.P+S.b.comp (X^2)+X*S.c.comp (X^2):=by
 unfold UP R;ring
lemma dxw:S.UP≠0:=by rw[S.jiR];exact S.hUP_ne
lemma cLZ:S.q.comp (X^2)=S.R^2:=by
 unfold q R
 have a:(2:Fld[X])=0:=CharTwo.two_eq_zero
 rw[add_comp,pow_comp,mul_comp,X_comp,pow_comp]
 calc
  S.b.comp (X^2)^2+X^2*S.c.comp (X^2)^2
   = S.b.comp (X^2)^2+2*S.b.comp (X^2)*(X*S.c.comp (X^2))+(X*S.c.comp (X^2))^2:=by
    rw[a];ring
  _=(S.b.comp (X^2)+X*S.c.comp (X^2))^2:=by ring
lemma l4L:S.UP.natDegree<=max (2*S.p.natDegree+wY) S.R.natDegree:=by
 unfold UP
 refine(natDegree_add_le _ _).trans (max_le_max ?_ le_rfl)
 refine natDegree_mul_le.trans ?_
 rw[ujX]
 have:=D.hPdeg
 omega
lemma bsd(a b:Fin 3):
  ∃ M:Fld[X],
   S.p*M=D.Cj a*D.Bj b+D.Cj b*D.Bj a /\
   S.c*M=D.Pj a*D.Bj b+D.Pj b*D.Bj a /\
   S.b*M=D.Pj a*D.Cj b+D.Pj b*D.Cj a:=by
 have f:=S.hsyz a
 have g:=S.hsyz b
 set N:Fld[X]:=D.Cj a*D.Bj b+D.Cj b*D.Bj a
 have m:S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a)=S.c*N:=by
  have n:=congrArg (· * D.Bj b) f
  have o:=congrArg (· * D.Bj a) g
  have e:=congrArg₂ (· + ·) n o
  simp only[zero_mul,add_zero] at e
  have k:=CharTwo.add_self_eq_zero (S.b*D.Bj a*D.Bj b)
  have h:=CharTwo.add_self_eq_zero (S.c*N)
  dsimp[N] at h ⊢
  have d:=congrArg (·+S.c*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) e
  rw[zero_add] at d
  linear_combination d-k-h
 have l:S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a)=S.b*N:=by
  have n:=congrArg (· * D.Cj b) f
  have o:=congrArg (· * D.Cj a) g
  have e:=congrArg₂ (· + ·) n o
  simp only[zero_mul,add_zero] at e
  have k:=CharTwo.add_self_eq_zero (S.c*D.Cj a*D.Cj b)
  have h:=CharTwo.add_self_eq_zero (S.b*N)
  dsimp[N] at h ⊢
  have d:=congrArg (·+S.b*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) e
  rw[zero_add] at d
  linear_combination d-k-h
 have j:S.p∣N:=lcl S.hp S.hcop m l
 rcases j with ⟨M,q⟩
 refine⟨M,q.symm, ?_, ?_⟩
 ·apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.c*M)=S.c*(S.p*M):=by ring
   _=S.c*N:=by rw[<- q]
   _=S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a):=m.symm
 ·apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.b*M)=S.b*(S.p*M):=by ring
   _=S.b*N:=by rw[<- q]
   _=S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a):=l.symm
noncomputable def M21:Fld[X]:=Classical.choose (S.bsd 2 1)
noncomputable def M20:Fld[X]:=Classical.choose (S.bsd 2 0)
noncomputable def M10:Fld[X]:=Classical.choose (S.bsd 1 0)
lemma u2d:S.p*S.M21=D.Cj 2*D.Bj 1+D.Cj 1*D.Bj 2:=(Classical.choose_spec (S.bsd 2 1)).1
lemma ed2:S.c*S.M21=D.Pj 2*D.Bj 1+D.Pj 1*D.Bj 2:=(Classical.choose_spec (S.bsd 2 1)).2.1
lemma ede:S.b*S.M21=D.Pj 2*D.Cj 1+D.Pj 1*D.Cj 2:=(Classical.choose_spec (S.bsd 2 1)).2.2
lemma u5B:S.p*S.M20=D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2:=(Classical.choose_spec (S.bsd 2 0)).1
lemma fno:S.c*S.M20=D.Pj 2*D.Bj 0+D.Pj 0*D.Bj 2:=(Classical.choose_spec (S.bsd 2 0)).2.1
lemma fnj:S.b*S.M20=D.Pj 2*D.Cj 0+D.Pj 0*D.Cj 2:=(Classical.choose_spec (S.bsd 2 0)).2.2
lemma u5A:S.p*S.M10=D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1:=(Classical.choose_spec (S.bsd 1 0)).1
lemma ed1:S.c*S.M10=D.Pj 1*D.Bj 0+D.Pj 0*D.Bj 1:=(Classical.choose_spec (S.bsd 1 0)).2.1
lemma edd:S.b*S.M10=D.Pj 1*D.Cj 0+D.Pj 0*D.Cj 1:=(Classical.choose_spec (S.bsd 1 0)).2.2
lemma m1i:2*(S.p*S.M21).natDegree<=2*D.W_F-8*wY+1:=by
 rw[S.u2d]
 have g:=D.uu1 2;have d:=D.utJ 1
 have f:=D.uu1 1;have e:=D.utJ 2
 have k:=D.hWF_lo;have l:=D.aJU
 have h:2*(D.Cj 2*D.Bj 1).natDegree<=2*D.W_F-8*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 1);omega
 have j:2*(D.Cj 1*D.Bj 2).natDegree<=2*D.W_F-8*wY+1:=by
  by_cases a:D.Bj 2=0
  ·simp[a]
  ·have b:=D.eeN a
   have:=natDegree_mul_le (p:=D.Cj 1) (q:=D.Bj 2);omega
 have c:=natDegree_add_le (D.Cj 2*D.Bj 1) (D.Cj 1*D.Bj 2)
 omega
lemma m1h:2*(S.p*S.M20).natDegree<=2*D.W_F-6*wY+1:=by
 rw[S.u5B]
 have g:=D.uu1 2;have d:=D.utJ 0
 have f:=D.uu1 0;have e:=D.utJ 2
 have k:=D.hWF_lo;have l:=D.aJU
 have h:2*(D.Cj 2*D.Bj 0).natDegree<=2*D.W_F-6*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 0);omega
 have j:2*(D.Cj 0*D.Bj 2).natDegree<=2*D.W_F-6*wY+1:=by
  by_cases a:D.Bj 2=0
  ·simp[a]
  ·have b:=D.eeN a
   have:=natDegree_mul_le (p:=D.Cj 0) (q:=D.Bj 2);omega
 have c:=natDegree_add_le (D.Cj 2*D.Bj 0) (D.Cj 0*D.Bj 2)
 omega
lemma m1g:2*(S.p*S.M10).natDegree<=2*D.W_F-4*wY+1:=by
 rw[S.u5A]
 have d:=D.uu1 1;have a:=D.utJ 0
 have c:=D.uu1 0;have b:=D.utJ 1
 have g:=D.hWF_lo;have h:=D.aJU
 have f:(D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1).natDegree <=
   max ((D.Cj 1).natDegree+(D.Bj 0).natDegree) ((D.Cj 0).natDegree+(D.Bj 1).natDegree):=
  (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have e:(D.Cj 1).natDegree+(D.Bj 0).natDegree<=D.W_F-2*wY /\
   (D.Cj 0).natDegree+(D.Bj 1).natDegree<=D.W_F-2*wY:=by omega
 omega
lemma l4J:(S.R*S.M21.comp (X^2)).natDegree<=2*D.W_F-7*wY+1:=by
 have d:S.R*S.M21.comp (X^2) =
   (S.b*S.M21).comp (X^2)+X*(S.c*S.M21).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[d]
 have n:=D.ulA 2;have m:=D.ulA 1
 have k:=D.uu1 1;have l:=D.uu1 2
 have h:=D.utJ 1;have j:=D.utJ 2
 have v:=D.hWF_lo;have w:=D.aJU
 have o:2*(S.b*S.M21).natDegree<=2*D.W_F-7*wY+1:=by
  rw[S.ede]
  have u:=(natDegree_add_le (D.Pj 2*D.Cj 1) (D.Pj 1*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have r:2*(S.c*S.M21).natDegree<=2*D.W_F-7*wY:=by
  rw[S.ed2]
  have s:2*(D.Pj 2*D.Bj 1).natDegree<=2*D.W_F-7*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 1);omega
  have t:2*(D.Pj 1*D.Bj 2).natDegree<=2*D.W_F-7*wY:=by
   by_cases a:D.Bj 2=0
   ·simp[a]
   ·have f:=D.eeN a
    have:=natDegree_mul_le (p:=D.Pj 1) (q:=D.Bj 2);omega
  have g:=natDegree_add_le (D.Pj 2*D.Bj 1) (D.Pj 1*D.Bj 2)
  omega
 have e:=egV (S.b*S.M21) (S.c*S.M21)
 split_ifs at e<;>omega
lemma l4I:(S.R*S.M20.comp (X^2)).natDegree<=2*D.W_F-5*wY+1:=by
 have d:S.R*S.M20.comp (X^2) =
   (S.b*S.M20).comp (X^2)+X*(S.c*S.M20).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[d]
 have n:=D.ulA 2;have m:=D.ulA 0
 have k:=D.uu1 0;have l:=D.uu1 2
 have h:=D.utJ 0;have j:=D.utJ 2
 have v:=D.hWF_lo;have w:=D.aJU
 have o:2*(S.b*S.M20).natDegree<=2*D.W_F-5*wY+1:=by
  rw[S.fnj]
  have u:=(natDegree_add_le (D.Pj 2*D.Cj 0) (D.Pj 0*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have r:2*(S.c*S.M20).natDegree<=2*D.W_F-5*wY:=by
  rw[S.fno]
  have s:2*(D.Pj 2*D.Bj 0).natDegree<=2*D.W_F-5*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 0);omega
  have t:2*(D.Pj 0*D.Bj 2).natDegree<=2*D.W_F-5*wY:=by
   by_cases a:D.Bj 2=0
   ·simp[a]
   ·have f:=D.eeN a
    have:=natDegree_mul_le (p:=D.Pj 0) (q:=D.Bj 2);omega
  have g:=natDegree_add_le (D.Pj 2*D.Bj 0) (D.Pj 0*D.Bj 2)
  omega
 have e:=egV (S.b*S.M20) (S.c*S.M20)
 split_ifs at e<;>omega
lemma l4H:(S.R*S.M10.comp (X^2)).natDegree<=2*D.W_F-3*wY+1:=by
 have a:S.R*S.M10.comp (X^2) =
   (S.b*S.M10).comp (X^2)+X*(S.c*S.M10).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[a]
 have l:=D.ulA 1;have k:=D.ulA 0
 have h:=D.uu1 0;have j:=D.uu1 1
 have f:=D.utJ 0;have g:=D.utJ 1
 have o:=D.hWF_lo;have p:=D.aJU
 have m:2*(S.b*S.M10).natDegree<=2*D.W_F-3*wY+1:=by
  rw[S.edd]
  have e:=(natDegree_add_le (D.Pj 1*D.Cj 0) (D.Pj 0*D.Cj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have n:2*(S.c*S.M10).natDegree<=2*D.W_F-3*wY:=by
  rw[S.ed1]
  have e:=(natDegree_add_le (D.Pj 1*D.Bj 0) (D.Pj 0*D.Bj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have d:=egV (S.b*S.M10) (S.c*S.M10)
 split_ifs at d<;>omega
noncomputable def H1:Fld[X]:=
 S.p.comp (X^2)^4*D.gj 0+S.p.comp (X^2)^2*S.R^2*D.gj 1+S.R^4*D.gj 2
noncomputable def Q2:Fld[X]:=S.M20^2+S.M21*S.M10
noncomputable def P0:Fld[X]:=S.p^4*S.M10+S.q^2*S.M21
lemma edi:D.ResY=S.H1*(S.Q2.comp (X^2))^2:=by
 have a:D.f0 =
   (C ((D.Pj 0).comp (X^2))+C ((D.Pj 1).comp (X^2))*X+C ((D.Pj 2).comp (X^2))*X^2).comp (X^2) +
   X*(C ((D.Bj 0).comp (X^2))+C ((D.Bj 1).comp (X^2))*X+C ((D.Bj 2).comp (X^2))*X^2).comp (X^2):=by
  rw[D.uwq,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
   add_comp,mul_comp,C_comp,X_comp,pow_comp]
  ring
 have d:D.f1=(C (D.gj 0)+C (D.gj 1)*X+C (D.gj 2)*X^2).comp (X^2):=by
  rw[D.umE,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
   add_comp,mul_comp,C_comp,X_comp,pow_comp]
  ring
 haveI:CharP (RatFunc Fld) 2:=
  charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
 have e:=mKI
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.p S.c S.b S.M21 S.M20 S.M10 S.hp D.GV
  (S.hsyz 0) (S.hsyz 1) (S.hsyz 2) S.u2d S.u5B S.u5A
 unfold kA.ResY H1 Q2 R
 rw[a,d]
 exact e
lemma lfZ:S.H1≠0:=by
 intro a;apply D.aQX;rw[S.edi,a,zero_mul]
lemma ut9:S.Q2≠0:=by
 intro a;apply D.aQX;rw[S.edi,a,zero_comp,zero_pow (by norm_num),mul_zero]
lemma fwE:2*S.p.natDegree+S.Q2.natDegree<=2*D.W_F-6*wY:=by
 have b:S.p^2*S.Q2=(S.p*S.M20)^2+(S.p*S.M21)*(S.p*S.M10):=by unfold Q2;ring
 have a:(S.p^2*S.Q2).natDegree=2*S.p.natDegree+S.Q2.natDegree:=by
  rw[natDegree_mul (pow_ne_zero 2 S.hp) S.ut9,natDegree_pow]
 rw[<- a,b]
 have d:=S.m1h
 have e:=S.m1i
 have c:=S.m1g
 have f:=D.hWF_lo;have g:=D.aJU
 refine(natDegree_add_le _ _).trans (max_le (natDegree_pow_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
noncomputable def D2:Fld[X]:=EuclideanDomain.gcd S.p S.q
noncomputable def D1:Fld[X]:=bmI S.D2
lemma hDR:S.D2∣S.p:=EuclideanDomain.gcd_dvd_left S.p S.q
lemma ecY:S.D2∣S.q:=EuclideanDomain.gcd_dvd_right S.p S.q
lemma uzu:S.D2≠0:=fun a=>S.hp (EuclideanDomain.gcd_eq_zero_iff.mp a).1
lemma dgT:S.D1≠0:=mt (hSY S.D2).mp S.uzu
lemma bAU:S.D1^2=S.D2.comp (X^2):=drx S.D2
lemma lfw:S.D1.natDegree=S.D2.natDegree:=l4R S.D2
lemma mhc:S.q.derivative=S.c^2:=by
 unfold q
 have a: ∀ f:Fld[X],(f^2).derivative=0:=fun f=>(uiP (f^2)).mpr ⟨f,rfl⟩
 rw[derivative_add,a S.b,zero_add,derivative_mul,derivative_X,one_mul,a S.c,mul_zero,add_zero]
lemma fmi:IsCoprime S.D2 S.c:=by
 refine efT fun d a k=> ?_
 by_contra n
 have m:d≠0:=fun o=>S.uzu (zero_dvd_iff.mp (o ▸ a))
 obtain⟨π,hπ_irr,hπ_dvd⟩:=WfDvdMonoid.exists_irreducible_factor n m
 have h:π∣S.p:=hπ_dvd.trans (a.trans S.hDR)
 have e:π∣S.c:=hπ_dvd.trans k
 have j:π∣S.q:=hπ_dvd.trans (a.trans S.ecY)
 have f:π∣S.b^2:=by
  have l:S.b^2=S.q+X*S.c^2:=by
   unfold q;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[l]
  exact dvd_add j (dvd_mul_of_dvd_right (dvd_pow e (by norm_num)) X)
 have g:π∣S.b:=hπ_irr.prime.dvd_of_dvd_pow f
 exact hπ_irr.not_isUnit (S.hcop π h e g)
lemma lfx:IsCoprime S.D2 S.q.derivative:=by
 rw[S.mhc];exact S.fmi.pow_right
end pX
namespace pX
variable {D:kA}(S:pX D)
section
lemma lfy:IsCoprime S.D2 (S.q/S.D2):=by
 refine efT fun d a b=> ?_
 have e:d∣S.q.derivative:=by
  have c:d^2∣S.q:=by
   rw[sq,<- EuclideanDomain.mul_div_cancel' S.uzu S.ecY]
   exact mul_dvd_mul a b
  rcases c with ⟨w,g⟩
  have f:(d^2).derivative=0:=(uiP (d^2)).mpr ⟨d,rfl⟩
  rw[g,derivative_mul,f,zero_mul,zero_add]
  exact dvd_mul_of_dvd_left ⟨d,sq d⟩ w.derivative
 exact S.lfx.isUnit_of_dvd' a e
lemma lcj{a b:Fld[X]}(h:a^2∣b^2):a∣b:=
 lck h
lemma fmh:S.D1∣S.R:=by
 apply lcj
 rw[S.bAU,<- S.cLZ]
 rcases S.ecY with ⟨w,a⟩
 exact⟨w.comp (X^2),by rw[a,mul_comp]⟩
lemma lfv:IsCoprime S.D1 (S.c.comp (X^2)):=by
 rcases S.fmi with ⟨u,v,b⟩
 refine⟨u.comp (X^2)*S.D1,v.comp (X^2), ?_⟩
 have a:=congrArg (fun f:Fld[X]=>f.comp (X^2)) b
 simp only[add_comp,mul_comp,one_comp] at a
 rw[<- S.bAU] at a
 calc
  u.comp (X^2)*S.D1*S.D1+v.comp (X^2)*S.c.comp (X^2)
   = u.comp (X^2)*S.D1^2+v.comp (X^2)*S.c.comp (X^2):=by ring
  _=1:=a
noncomputable def aUT (i:Idx):Fld:=
 S.p.eval (BinaryIRSProfile.domain i^2)*D.y i+S.R.eval (BinaryIRSProfile.domain i)
def arQ(i:Idx):Prop:=S.aUT i=0
lemma iuM(i:Idx)(a:i∈D.Az):
  S.UP.eval (BinaryIRSProfile.domain i)=S.aUT i:=by
 unfold UP aUT
 rw[eval_add,eval_mul,eval_comp,eval_pow,eval_X,D.hagree i a]
lemma hIq(i:Idx)(b:i∈D.Az)(a:S.arQ i):
  X-C (BinaryIRSProfile.domain i)∣S.UP:=by
 rw[dvd_iff_isRoot,IsRoot,S.iuM i b];exact a
noncomputable def Ush (x0 y0:Fld):Fld[X]:=S.b+C x0*S.c+C y0*S.p
lemma iKi(x0 y0:Fld):
  (S.Ush x0 y0).eval (x0^2)=S.p.eval (x0^2)*y0+S.R.eval x0:=by
 unfold Ush R
 simp only[eval_add,eval_mul,eval_C,eval_comp,eval_pow,eval_X]
 ring
noncomputable def bRp (y0:Fld):Fld[X]:=S.M20+C (y0^2)*S.M21
noncomputable def bnM (y0:Fld):Fld[X]:=S.M10+C (y0^4)*S.M21
lemma fxR(x0 y0:Fld):
  (S.p*S.M21=D.axF x0 y0 2*D.Bsh y0 1+D.axF x0 y0 1*D.Bsh y0 2 /\
   S.c*S.M21=D.ahV y0 2*D.Bsh y0 1+D.ahV y0 1*D.Bsh y0 2 /\
   S.Ush x0 y0*S.M21=D.ahV y0 2*D.axF x0 y0 1+D.ahV y0 1*D.axF x0 y0 2) /\
  (S.p*S.bRp y0=D.axF x0 y0 2*D.Bsh y0 0+D.axF x0 y0 0*D.Bsh y0 2 /\
   S.c*S.bRp y0=D.ahV y0 2*D.Bsh y0 0+D.ahV y0 0*D.Bsh y0 2 /\
   S.Ush x0 y0*S.bRp y0=D.ahV y0 2*D.axF x0 y0 0+D.ahV y0 0*D.axF x0 y0 2) /\
  (S.p*S.bnM y0=D.axF x0 y0 1*D.Bsh y0 0+D.axF x0 y0 0*D.Bsh y0 1 /\
   S.c*S.bnM y0=D.ahV y0 1*D.Bsh y0 0+D.ahV y0 0*D.Bsh y0 1 /\
   S.Ush x0 y0*S.bnM y0=D.ahV y0 1*D.axF x0 y0 0+D.ahV y0 0*D.axF x0 y0 1):=
 mm7 S.p S.c S.b (C x0) (C y0) (C (y0^2)) (C (y0^4))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.M21 S.M20 S.M10
  S.u2d S.ed2 S.ede S.u5B S.fno S.fnj S.u5A S.ed1 S.edd
lemma cNl{x0 y0 a:Fld}{m:ℕ}{M:Fld[X]}
  (r:(X-C a)^m∣S.p*M)(q:(X-C a)^m∣S.c*M)
  (s:(X-C a)^m∣S.Ush x0 y0*M):(X-C a)^m∣M:=by
 have n:S.p.eval a≠0\/S.c.eval a≠0\/(S.Ush x0 y0).eval a≠0:=by
  by_contra d;push Not at d
  have j:X-C a∣S.p:=dvd_iff_isRoot.mpr d.1
  have f:X-C a∣S.c:=dvd_iff_isRoot.mpr d.2.1
  have l:X-C a∣S.Ush x0 y0:=dvd_iff_isRoot.mpr d.2.2
  have k:X-C a∣S.b:=by
   have e:S.b=S.Ush x0 y0+C x0*S.c+C y0*S.p:=by
    unfold Ush
    have t:=CharTwo.add_self_eq_zero (C x0*S.c)
    have u:=CharTwo.add_self_eq_zero (C y0*S.p)
    linear_combination -t-u
   rw[e];exact dvd_add (dvd_add l (dvd_mul_of_dvd_right f _)) (dvd_mul_of_dvd_right j _)
  have o:=S.hcop (X-C a) j f k
  have g:=natDegree_eq_zero_of_isUnit o
  rw[natDegree_X_sub_C] at g;omega
 rcases n with h | h | h
 ·exact((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left r
 ·exact((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left q
 ·exact((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left s
lemma egq(i:Idx):
  let j:Fld:=BinaryIRSProfile.domain i^2
  let k:=D.k i
  ((X-C j)^(2*k-4)∣S.M21 /\
   (X-C j)^(if k<=1 then 0 else 2*k-3)∣S.bRp (D.y i) /\
   (X-C j)^(if k<=1 then 0 else 2*k-2)∣S.bnM (D.y i)) /\
  (¬ S.arQ i ->
   (X-C j)^(if k<=1 then 0 else 2*k-3)∣S.M21 /\
   (X-C j)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.bRp (D.y i) /\
   (X-C j)^(if k=0 then 0 else 2*k-1)∣S.bnM (D.y i)):=by
 intro j k
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have d:=D.upQ i 0
 have e:=D.upQ i 1
 have h:=D.upQ i 2
 have⟨⟨hp21,hc21,hu21⟩,⟨hp20,hc20,hu20⟩,⟨hp10,hc10,hu10⟩⟩:=S.fxR x0 y0
 have l: ¬ S.arQ i -> ∀ m:ℕ,IsCoprime ((X-C j)^m) (S.Ush x0 y0):=fun q m=>by
  apply IsCoprime.pow_left
  have s:(S.Ush x0 y0).eval j≠0:=by rw[S.iKi];exact q
  exact(Polynomial.irreducible_X_sub_C j).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp s)
 have c: ∀ {a b m:ℕ}{f g:Fld[X]},m<=a+b ->
   (X-C j)^a∣f->(X-C j)^b∣g->(X-C j)^m∣f*g:=fun r t u=>
  (pow_dvd_pow (X-C j) r).trans (by rw[pow_add];exact mul_dvd_mul t u)
 have p:(X-C j)^(if k<=1 then 0 else 2*k-3)∣S.Ush x0 y0*S.M21:=by
  rw[hu21];exact dvd_add (c (by split_ifs<;>omega) h.1 e.2.1)
   (c (by split_ifs<;>omega) e.1 h.2.1)
 have o:(X-C j)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.Ush x0 y0*S.bRp y0:=by
  rw[hu20];exact dvd_add (c (by split_ifs<;>omega) h.1 d.2.1)
   (c (by split_ifs<;>omega) d.1 h.2.1)
 have n:(X-C j)^(if k=0 then 0 else 2*k-1)∣S.Ush x0 y0*S.bnM y0:=by
  rw[hu10];exact dvd_add (c (by split_ifs<;>omega) e.1 d.2.1)
   (c (by split_ifs<;>omega) d.1 e.2.1)
 refine⟨⟨?_, ?_, ?_⟩,fun q=>⟨(l q _).dvd_of_dvd_mul_left p,
  (l q _).dvd_of_dvd_mul_left o,(l q _).dvd_of_dvd_mul_left n⟩⟩
 ·apply S.cNl (x0:=x0) (y0:=y0)
  ·rw[hp21];exact dvd_add (c (by omega) h.2.1 e.2.2) (c (by omega) e.2.1 h.2.2)
  ·rw[hc21];exact dvd_add (c (by omega) h.1 e.2.2) (c (by omega) e.1 h.2.2)
  ·exact(pow_dvd_pow (X-C j) (by split_ifs<;>omega)).trans p
 ·apply S.cNl (x0:=x0) (y0:=y0)
  ·rw[hp20];exact dvd_add (c (by split_ifs<;>omega) h.2.1 d.2.2)
    (c (by split_ifs<;>omega) d.2.1 h.2.2)
  ·rw[hc20];exact dvd_add (c (by split_ifs<;>omega) h.1 d.2.2)
    (c (by split_ifs<;>omega) d.1 h.2.2)
  ·exact(pow_dvd_pow (X-C j) (by split_ifs<;>omega)).trans o
 ·apply S.cNl (x0:=x0) (y0:=y0)
  ·rw[hp10];exact dvd_add (c (by split_ifs<;>omega) e.2.1 d.2.2)
    (c (by split_ifs<;>omega) d.2.1 e.2.2)
  ·rw[hc10];exact dvd_add (c (by split_ifs<;>omega) e.1 d.2.2)
    (c (by split_ifs<;>omega) d.1 e.2.2)
  ·exact(pow_dvd_pow (X-C j) (by split_ifs<;>omega)).trans n
lemma fw3(y0:Fld):S.Q2=(S.bRp y0)^2+S.M21*S.bnM y0:=by
 unfold Q2 bRp bnM
 have b:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have c:=CharTwo.add_self_eq_zero (C (y0^4)*S.M21^2)
 have a:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<- map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.M20^2+S.M21*S.M10
   = S.M20^2+2*S.M20*(C (y0^2)*S.M21)+C (y0^2)^2*S.M21^2 +
    S.M21*S.M10+C (y0^4)*S.M21^2:=by rw[b,a];linear_combination -c
  _=(S.M20+C (y0^2)*S.M21)^2+S.M21*(S.M10+C (y0^4)*S.M21):=by ring
lemma hD5(y0:Fld):
  S.P0=S.p^4*S.bnM y0+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by
 unfold P0 bnM
 have b:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have c:=CharTwo.add_self_eq_zero (C (y0^4)*S.p^4*S.M21)
 have a:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<- map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.p^4*S.M10+S.q^2*S.M21
   = S.p^4*S.M10+C (y0^4)*S.p^4*S.M21 +
    (S.q^2+2*S.q*(C (y0^2)*S.p^2)+C (y0^2)^2*S.p^4)*S.M21:=by
     rw[b,a];linear_combination -c
  _=S.p^4*(S.M10+C (y0^4)*S.M21)+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by ring
lemma dsD(i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 4*D.k i-6)∣S.Q2:=by
 rw[S.fw3 (D.y i)]
 have⟨lJ,tV,rR⟩:=(S.egq i).1
 apply dvd_add
 ·refine(pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6) <=
    2*(if D.k i<=1 then 0 else 2*D.k i-3) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i<=1 then 0 else 2*D.k i-3)=(if D.k i<=1 then 0 else 2*D.k i-3)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd tV 2
 ·refine(pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6) <=
    (2*D.k i-4)+(if D.k i<=1 then 0 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul lJ rR
lemma cNa(i:Idx)(a: ¬ S.arQ i):
  (X-C (BinaryIRSProfile.domain i^2)) ^
   (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)∣S.Q2:=by
 rw[S.fw3 (D.y i)]
 have⟨lJ,tV,rR⟩:=(S.egq i).2 a
 apply dvd_add
 ·refine(pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4) <=
    2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) =
    (if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd tV 2
 ·refine(pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4) <=
    (if D.k i<=1 then 0 else 2*D.k i-3)+(if D.k i=0 then 0 else 2*D.k i-1) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul lJ rR
lemma lKE(i:Idx)(g:S.arQ i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-2)∣S.P0:=by
 set b:=BinaryIRSProfile.domain i
 set e:=D.y i
 set d:=b^2
 rw[S.hD5 e]
 have⟨lJ,_,rR⟩:=(S.egq i).1
 have c:X-C d∣S.q+C (e^2)*S.p^2:=by
  rw[dvd_iff_isRoot,IsRoot,eval_add,eval_mul,eval_C,eval_pow]
  have a:S.q.eval d=S.R.eval b^2:=by
   have h:=congrArg (Polynomial.eval b) S.cLZ
   simpa [eval_comp,eval_pow,eval_X] using h
  rw[a]
  have f:(2:Fld)=0:=CharTwo.two_eq_zero
  calc
   S.R.eval b^2+e^2*S.p.eval d^2
    = (S.p.eval d*e+S.R.eval b)^2-2*(S.p.eval d*e)*S.R.eval b:=by ring
   _=S.aUT i^2:=by rw[f];unfold aUT;ring
   _=0:=by rw[g];ring
 apply dvd_add
 ·exact dvd_mul_of_dvd_right rR _
 ·exact(pow_dvd_pow _ (show (if D.k i<=1 then 0 else 2*D.k i-2)<=2+(2*D.k i-4) by split_ifs<;>omega)).trans
   (by rw[pow_add];exact mul_dvd_mul (pow_dvd_pow_of_dvd c 2) lJ)
lemma lKF(i:Idx)(a: ¬ S.arQ i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-3)∣S.P0:=by
 rw[S.hD5 (D.y i)]
 have⟨lJ,_,rR⟩:=(S.egq i).2 a
 apply dvd_add
 ·exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by split_ifs<;>omega)).trans rR) _
 ·exact dvd_mul_of_dvd_right lJ _
noncomputable def n1U:ℕ:=by
 classical exact(Finset.univ.filter fun i:Idx=>D.k i=1/\S.arQ i).card
noncomputable def n2U:ℕ:=by
 classical exact(Finset.univ.filter fun i:Idx=>D.k i=2/\S.arQ i).card
noncomputable def n3U:ℕ:=by
 classical exact(Finset.univ.filter fun i:Idx=>3<=D.k i/\S.arQ i).card
noncomputable def ntU:ℕ:=by
 classical exact∑i:Idx,if S.arQ i then D.k i-3 else 0
noncomputable def a1U:ℕ:=by
 classical exact(D.Az.filter fun i:Idx=>D.k i=1/\S.arQ i).card
noncomputable def a2U:ℕ:=by
 classical exact(D.Az.filter fun i:Idx=>D.k i=2/\S.arQ i).card
noncomputable def a3U:ℕ:=by
 classical exact(D.Az.filter fun i:Idx=>3<=D.k i/\S.arQ i).card
attribute [irreducible] n1U n2U n3U ntU a1U a2U a3U
lemma cOw:
  S.n1U<=D.n1/\S.n2U<=D.n2/\S.n3U<=D.n3/\S.ntU<=D.nt /\
  S.a1U<=S.n1U/\S.a2U<=S.n2U/\S.a3U<=S.n3U /\
  S.a1U<=D.a1/\S.a2U<=D.a2/\S.a3U<=D.a3 /\
  D.a1+S.n1U<=D.n1+S.a1U/\D.a2+S.n2U<=D.n2+S.a2U/\D.a3+S.n3U<=D.n3+S.a3U:=by
 classical
 have b: ∀ (U:Finset Idx)(c:D.Az⊆U)(p q:Idx->Prop) [DecidablePred p] [DecidablePred q],
   (D.Az.filter fun i=>p i/\q i).card<=(U.filter fun i=>p i/\q i).card /\
   (D.Az.filter fun i=>p i/\q i).card<=(D.Az.filter p).card /\
   (U.filter fun i=>p i/\q i).card<=(U.filter p).card /\
   (D.Az.filter p).card+(U.filter fun i=>p i/\q i).card <=
    (U.filter p).card+(D.Az.filter fun i=>p i/\q i).card:=by
  intro U c p q _ _
  have s:(D.Az.filter fun i=>p i/\q i)⊆(U.filter fun i=>p i/\q i):=
   Finset.filter_subset_filter _ c
  have n:(D.Az.filter fun i=>p i/\q i)⊆(D.Az.filter p):=fun i a=>by
   simp only[Finset.mem_filter] at a ⊢;exact⟨a.1,a.2.1⟩
  have o:(U.filter fun i=>p i/\q i)⊆(U.filter p):=fun i a=>by
   simp only[Finset.mem_filter] at a ⊢;exact⟨a.1,a.2.1⟩
  have t:(D.Az.filter p).card-(D.Az.filter fun i=>p i/\q i).card <=
    (U.filter p).card-(U.filter fun i=>p i/\q i).card:=by
   have m:(D.Az.filter p) \ (D.Az.filter fun i=>p i/\q i) ⊆
     (U.filter p) \ (U.filter fun i=>p i/\q i):=fun i a=>by
    simp only[Finset.mem_sdiff,Finset.mem_filter] at a ⊢
    exact⟨⟨c a.1.1,a.1.2⟩,fun h=>a.2 ⟨a.1.1,h.2⟩⟩
   have r:=Finset.card_le_card m
   rw[Finset.card_sdiff_of_subset n,Finset.card_sdiff_of_subset o] at r
   exact r
  have g:=Finset.card_le_card n
  have j:=Finset.card_le_card o
  exact⟨Finset.card_le_card s,g,j,by omega⟩
 have d:=b Finset.univ (Finset.subset_univ _) (fun i=>D.k i=1) S.arQ
 have e:=b Finset.univ (Finset.subset_univ _) (fun i=>D.k i=2) S.arQ
 have f:=b Finset.univ (Finset.subset_univ _) (fun i=>3<=D.k i) S.arQ
 have l:S.ntU<=D.nt:=by
  unfold ntU kA.nt
  apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 unfold n1U n2U n3U a1U a2U a3U kA.n1 kA.n2 kA.n3 kA.a1 kA.a2 kA.a3
 refine⟨?_, ?_, ?_,l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·exact d.2.2.1
 ·exact e.2.2.1
 ·exact f.2.2.1
 ·exact d.1
 ·exact e.1
 ·exact f.1
 ·exact d.2.1
 ·exact e.2.1
 ·exact f.2.1
 ·exact d.2.2.2
 ·exact e.2.2.2
 ·exact f.2.2.2
end
section
private lemma itF(k:ℕ)(u:Prop) [Decidable u]:
  (if k=1 then 1 else 0)+(if k=2 then 4 else 0)+(if 3<=k then 8 else 0)+4*(k-3) =
  (if u then (if k<=1 then 0 else 4*k-6) else (if k=0 then 0 else if k=1 then 1 else 4*k-4)) +
  (if k=1/\u then 1 else 0)+(if k=2/\u then 2 else 0)+(if 3<=k/\u then 2 else 0):=by
 by_cases a:u
 ·rcases k with _|_|_|k<;>simp[a]<;>omega
 ·rcases k with _|_|_|k<;>simp[a]<;>omega
lemma edf:
  (D.n1-S.n1U)+(4*D.n2-2*S.n2U)+(8*D.n3-2*S.n3U)+4*D.nt<=S.Q2.natDegree:=by
 classical
 have b: ∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i^2)) ^
    (if S.arQ i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))∣S.Q2:=fun i _=>by
  by_cases d:S.arQ i
  ·simp only[d, ↓reduceIte];exact S.dsD i
  ·simp only[d, ↓reduceIte];exact S.cNa i d
 have j:=utE Finset.univ (fun i:Idx=>BinaryIRSProfile.domain i^2)
  hIR S.Q2 S.ut9 _ b
 have c: ∀ a:Finset Idx,
   (a.filter fun i=>D.k i=1).card+4*(a.filter fun i=>D.k i=2).card +
   8*(a.filter fun i=>3<=D.k i).card+4 * ∑ i∈a,(D.k i-3) =
   (∑ i∈a,(if S.arQ i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
   (a.filter fun i=>D.k i=1/\S.arQ i).card +
   2*(a.filter fun i=>D.k i=2/\S.arQ i).card +
   2*(a.filter fun i=>3<=D.k i/\S.arQ i).card:=by
  intro a
  have f:(a.filter fun i=>D.k i=1).card+4*(a.filter fun i=>D.k i=2).card +
    8*(a.filter fun i=>3<=D.k i).card+4 * ∑ i∈a,(D.k i-3) =
    ∑ i∈a,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 4 else 0) +
     (if 3<=D.k i then 8 else 0)+4*(D.k i-3)):=by
   simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  have g:(∑ i∈a,(if S.arQ i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
    (a.filter fun i=>D.k i=1/\S.arQ i).card +
    2*(a.filter fun i=>D.k i=2/\S.arQ i).card +
    2*(a.filter fun i=>3<=D.k i/\S.arQ i).card =
    ∑ i∈a,((if S.arQ i then (if D.k i<=1 then 0 else 4*D.k i-6)
      else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)) +
     (if D.k i=1/\S.arQ i then 1 else 0)+(if D.k i=2/\S.arQ i then 2 else 0) +
     (if 3<=D.k i/\S.arQ i then 2 else 0)):=by
   simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  rw[f,g];apply Finset.sum_congr rfl;intro i _
  exact itF (D.k i) (S.arQ i)
 have h:D.n1+4*D.n2+8*D.n3+4*D.nt =
   (∑ i:Idx,(if S.arQ i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
   S.n1U+2*S.n2U+2*S.n3U:=by
  unfold n1U n2U n3U kA.n1 kA.n2 kA.n3 kA.nt
  exact c Finset.univ
 have e:=S.cOw
 have:=e.1;have:=e.2.1;have:=e.2.2.1
 omega
