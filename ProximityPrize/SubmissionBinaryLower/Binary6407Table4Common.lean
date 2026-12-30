import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 600000
set_option maxRecDepth 1024
namespace ProximityPrize.SubmissionBinaryLower
namespace ubY
open Polynomial ubi ubw umb
open ubl
open ubx (A)
open ucn udo u3W
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
noncomputable def sqrtPoly (p:Fld[X]):Fld[X]:=
 p.map (frobEquiv Fld).symm.toRingHom
lemma uAPp (p:Fld[X]):(sqrtPoly p)^2=p.comp (X^2):=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>
   have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
   unfold sqrtPoly at ha hb ⊢
   rw[Polynomial.map_add,add_comp,<- ha,<- hb]
   calc
    (a.map _+b.map _)^2=a.map _^2+2*a.map _*b.map _+b.map _^2:=by ring
    _=a.map _^2+b.map _^2:=by rw[h2];ring
 | monomial n c=>
   unfold sqrtPoly
   rw[map_monomial,monomial_comp,monomial_pow]
   change (monomial (n*2)) (((frobEquiv Fld).symm c)^2)=C c*(X^2)^n
   rw[uAFI,<- pow_mul,mul_comm 2 n,C_mul_X_pow_eq_monomial]
lemma uBOM (p:Fld[X]):sqrtPoly p=0↔p=0:=by
 unfold sqrtPoly;exact Polynomial.map_eq_zero_iff (frobEquiv Fld).symm.injective
lemma uCZM (p:Fld[X]):(sqrtPoly p).natDegree=p.natDegree:=by
 unfold sqrtPoly;exact Polynomial.natDegree_map_eq_of_injective (frobEquiv Fld).symm.injective p
lemma utY {R:Type*} [CommRing R](p:R[X])(n:ℕ):
  (p.comp (X^2)).coeff (2*n)=p.coeff n:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw[add_comp,coeff_add,coeff_add,ha,hb]
 | monomial m c=>
   rw[monomial_comp,<- pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
   by_cases h:m=n
   .subst h;simp
   .have h2:2*m≠2*n:=by omega
    simp[h,h2]
lemma uvd {R:Type*} [CommRing R](p:R[X])(n:ℕ):
  (p.comp (X^2)).coeff (2*n+1)=0:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw[add_comp,coeff_add,ha,hb,add_zero]
 | monomial m c=>
   rw[monomial_comp,<- pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial];have h:2*m≠2*n+1:=by omega
   simp[h]
lemma uhb {R:Type*} [CommRing R](p:R[X]):p.comp (X^2)=0↔p=0:=by
 constructor
 .intro h;ext n
  have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
  rw[utY,coeff_zero] at this;exact this
 .rintro rfl;simp
lemma ujX {R:Type*} [CommRing R] [IsDomain R](p:R[X]):
  (p.comp (X^2)).natDegree=2*p.natDegree:=by
 rw[natDegree_comp,natDegree_X_pow,mul_comm]
lemma u6U {R:Type*} [CommRing R](A B:R[X])(n:ℕ):
  (A.comp (X^2)+X*B.comp (X^2)).coeff n =
   if n % 2=0 then A.coeff (n/2) else B.coeff (n/2):=by
 rw[coeff_add]
 by_cases h:n % 2=0
 .simp only[h,↓reduceIte]
  have a:n=2*(n/2):=by omega
  conv_lhs=> rw[a]
  rw[utY]
  cases h0:n/2 with
  | zero=> simp
  | succ m=>
    have h1:2*(m+1)=(2*m+1)+1:=by omega
    rw[h1,coeff_X_mul,uvd,add_zero]
 .simp only[h,↓reduceIte]
  have a:n=2*(n/2)+1:=by omega
  conv_lhs=> rw[a]
  rw[uvd,zero_add,coeff_X_mul,utY]
lemma uCBH {R:Type*} [CommRing R](A B:R[X]):
  A.comp (X^2)+X*B.comp (X^2)=0↔A=0/\B=0:=by
 constructor
 .intro h
  constructor<;>ext n
  .have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
   rw[u6U,coeff_zero] at this;have b:(2*n) % 2=0:=by omega
   have a:(2*n)/2=n:=by omega
   simpa [b,a] using this
  .have:=congrArg (fun q:R[X]=> q.coeff (2*n+1)) h
   rw[u6U,coeff_zero] at this;have b: ¬ (2*n+1) % 2=0:=by omega
   have a:(2*n+1)/2=n:=by omega
   simpa [b,a] using this
 .rintro ⟨rfl,rfl⟩;simp
lemma uDzC {R:Type*} [CommRing R](A B:R[X])(a:B≠0):
  2*B.natDegree+1<=(A.comp (X^2)+X*B.comp (X^2)).natDegree:=by
 apply le_natDegree_of_ne_zero;rw[u6U];have c: ¬ (2*B.natDegree+1) % 2=0:=by omega
 have b:(2*B.natDegree+1)/2=B.natDegree:=by omega
 simp only[c,b,↓reduceIte];exact leadingCoeff_ne_zero.mpr a
open Classical in
lemma uAVZ {R:Type*} [CommRing R] [IsDomain R](A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).natDegree <=
   max (2*A.natDegree) (if B=0 then 0 else 2*B.natDegree+1):=by
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 .rw[ujX];exact le_max_left _ _
 .by_cases a:B=0
  .simp[a]
  .simp only[a,↓reduceIte]
   have b:B.comp (X^2)≠0:=mt (uhb B).mp a;rw[natDegree_X_mul b,ujX];exact le_max_right _ _
lemma uwl {R:Type*} [CommRing R] [CharP R 2](p:R[X]):
  (p.comp (X^2)).derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_zero]
 by_cases h:(n+1) % 2=0
 .have a:((n:R)+1)=0:=by
   have b:n+1=2*((n+1)/2):=by omega
   have h2:(2:R)=0:=CharTwo.two_eq_zero
   calc
    (n:R)+1=((n+1:ℕ):R):=by push_cast;rfl
    _=((2*((n+1)/2):ℕ):R):=congrArg Nat.cast b
    _=(2:R)*(((n+1)/2:ℕ):R):=by push_cast;rfl
    _=0:=by rw[h2,zero_mul]
  rw[a,mul_zero]
 .have c:n+1=2*((n+1)/2)+1:=by omega
  rw[c,uvd,zero_mul]
lemma uAcx {R:Type*} [CommRing R] [CharP R 2](A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).derivative=B.comp (X^2):=by
 rw[derivative_add,uwl,zero_add,derivative_mul,derivative_X,one_mul,
  uwl,mul_zero,add_zero]
noncomputable def evenPart {F:Type*} [Semiring F](p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k))
noncomputable def oddPart {F:Type*} [Semiring F](p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k+1))
lemma uBeA {F:Type*} [Semiring F](p:F[X])(k:ℕ):
  (evenPart p).coeff k=p.coeff (2*k):=by
 unfold evenPart;rw[udi]
 by_cases b:k<p.natDegree/2+1
 .rw[Finset.sum_eq_single k]
  .simp
  .intro m _ hne;simp[coeff_monomial,hne]
  .intro a;exact absurd (Finset.mem_range.mpr b) a
 .rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m hm
  have:=Finset.mem_range.mp hm;simp[coeff_monomial,show m≠k by omega]
lemma uBeF {F:Type*} [Semiring F](p:F[X])(k:ℕ):
  (oddPart p).coeff k=p.coeff (2*k+1):=by
 unfold oddPart;rw[udi]
 by_cases b:k<p.natDegree/2+1
 .rw[Finset.sum_eq_single k]
  .simp
  .intro m _ hne;simp[coeff_monomial,hne]
  .intro a;exact absurd (Finset.mem_range.mpr b) a
 .rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m hm
  have:=Finset.mem_range.mp hm;simp[coeff_monomial,show m≠k by omega]
lemma uAuV {R:Type*} [CommRing R](p:R[X]):
  (evenPart p).comp (X^2)+X*(oddPart p).comp (X^2)=p:=by
 ext n;rw[u6U,uBeA,uBeF];split_ifs with h
 .rw[show 2*(n/2)=n by omega]
 .rw[show 2*(n/2)+1=n by omega]
lemma uiP (p:Fld[X]):p.derivative=0↔∃ q:Fld[X],p=q^2:=by
 constructor
 .intro b
  have a:oddPart p=0:=by
   have h1:=congrArg Polynomial.derivative (uAuV p);rw[uAcx,b] at h1;exact (uhb (oddPart p)).mp h1
  refine ⟨sqrtPoly (evenPart p),?_⟩;rw[uAPp];have h2:=uAuV p;rw[a,zero_comp,mul_zero,add_zero] at h2;exact h2.symm
 .rintro ⟨q,rfl⟩
  rw[sq,derivative_mul,show q.derivative*q+q*q.derivative=q.derivative*q+q.derivative*q by ring]
  exact CharTwo.add_self_eq_zero _
end
section
lemma utE {ι:Type*} {F:Type*} [Field F](S:Finset ι)(f:ι->F)(e:Function.Injective f)(p:F[X])(g:p≠0)(m:ι->ℕ)(c: ∀ i∈S,(X-C (f i))^m i∣p):
  ∑ i∈S,m i<=p.natDegree:=by
 have a:(∏ i∈S,(X-C (f i))^m i)∣p:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ hij
   apply IsCoprime.pow
   have d:f j-f i≠0:=sub_ne_zero.mpr (fun h=> hij (e h.symm))
   refine ⟨C (f j-f i)⁻¹,-C (f j-f i)⁻¹,?_⟩
   calc
    C (f j-f i)⁻¹*(X-C (f i)) + -C (f j-f i)⁻¹*(X-C (f j))
     = C (f j-f i)⁻¹*C (f j-f i):=by rw[map_sub];ring
    _=1:=by rw[<- map_mul,inv_mul_cancel₀ d,map_one]
  .exact c
 have b:(∏ i∈S,(X-C (f i))^m i).natDegree = ∑ i∈S,m i:=by
  rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))]
  apply Finset.sum_congr rfl;intro i _
  rw[natDegree_pow (X-C (f i)) (m i),natDegree_X_sub_C,mul_one]
 rw[<- b]
 exact natDegree_le_of_dvd a g
lemma uAtb:Function.Injective (fun i:Idx=> BinaryIRSProfile.domain i^2):=by
 intro i j h
 have a:frobenius Fld 2 (BinaryIRSProfile.domain i)=frobenius Fld 2 (BinaryIRSProfile.domain j):=by
  simpa [frobenius_def] using h
 exact BinaryIRSProfile.domain.injective (frobenius_inj Fld 2 a)
lemma u03 (p:Fld[X])(x:Fld)(m:ℕ):
  (X-C x)^(2*m)∣p.comp (X^2)↔(X-C (x^2))^m∣p:=by
 have f:(X-C x:Fld[X])^2=X^2-C (x^2):=by
  have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
  calc
   (X-C x:Fld[X])^2=X^2-2*X*C x+C x^2:=by ring
   _=X^2+C (x^2):=by rw[h2,map_pow];ring
   _=X^2-C (x^2):=by rw[sub_eq_add_neg,CharTwo.neg_eq]
 constructor
 .rintro ⟨q,hq⟩
  have i:(X-C x)^m∣sqrtPoly p:=by
   by_cases g:p=0
   .simp[g,sqrtPoly]
   .have d:sqrtPoly p≠0:=mt (uBOM p).mp g
    rw[<- le_rootMultiplicity_iff d]
    have l:=(le_rootMultiplicity_iff (pow_ne_zero 2 d)).mpr
     (by rw[uAPp];exact ⟨q,hq⟩)
    rw[sq,rootMultiplicity_mul (mul_ne_zero d d)] at l
    omega
  rcases i with ⟨r,hr⟩
  have e:=congrArg (· ^ 2) hr
  rw[uAPp,mul_pow,<- pow_mul,mul_comm m 2,pow_mul,f] at e
  have j: ∀ r0:Fld[X],r0^2=(r0.map (frobenius Fld 2)).comp (X^2):=fun r0=> by
   induction r0 using Polynomial.induction_on' with
   | add a b ha hb=>
     have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
     rw[Polynomial.map_add,add_comp,<- ha,<- hb]
     calc
      (a+b)^2=a^2+2*a*b+b^2:=by ring
      _=a^2+b^2:=by rw[h2];ring
   | monomial k c=>
     rw[map_monomial,monomial_comp,monomial_pow,<- pow_mul,mul_comm 2 k,
      C_mul_X_pow_eq_monomial,frobenius_def]
  rw[j r] at e
  refine ⟨r.map (frobenius Fld 2),?_⟩
  have h:p.comp (X^2)=((X-C (x^2))^m*r.map (frobenius Fld 2)).comp (X^2):=by
   rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp];exact e
  exact sub_eq_zero.mp ((uhb _).mp (by rw[sub_comp,h,sub_self]))
 .rintro ⟨q,rfl⟩
  refine ⟨q.comp (X^2),?_⟩
  rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,<- f,<- pow_mul]
lemma uum {F:Type*} [Field F](p:F[X])(a:F)(m:ℕ)(h: ∀ i < m,(p.comp (C a+X)).coeff i=0):
  (X-C a)^m∣p:=by
 have c:X^m∣p.comp (C a+X):=X_pow_dvd_iff.mpr h;rcases c with ⟨q,hq⟩;refine ⟨q.comp (X-C a),?_⟩;have b:=congrArg (fun f:F[X]=> f.comp (X-C a)) hq
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,X_comp,C_comp,add_sub_cancel,comp_X] at b;exact b
lemma u5V {F:Type*} [Field F](p:F[X])(a:F)(m:ℕ)(h:(X-C a)^m∣p):
  ∀ i < m,(p.comp (C a+X)).coeff i=0:=by
 rcases h with ⟨q,rfl⟩;rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_left];exact X_pow_dvd_iff.mp (dvd_mul_right _ _)
section QuadResultant
variable {K:Type*} [Field K] [CharP K 2]
lemma uBCW (b c a:K)(x:a≠0):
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
 have z:(2:L)=0:=CharTwo.two_eq_zero
 have y: ∀ u:L,-u=u:=CharTwo.neg_eq
 have e:ι a≠0:=(map_ne_zero ι).mpr x
 set G:L[X]:=(C b+C c*X+C a*X^2).map ι
 have f:G=C (ι b)+C (ι c)*X+C (ι a)*X^2:=by
  simp[G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have s:G.degree≠0:=by
  have d:G.natDegree=2:=by
   apply le_antisymm
   .rw[f]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
     (natDegree_C_mul_le _ _ |>.trans (by simp)))) (natDegree_C_mul_le _ _ |>.trans (by simp)))
   .apply le_natDegree_of_ne_zero
    rw[f];simp[coeff_C,coeff_X,coeff_X_pow,e]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at d;omega),d]
  norm_num
 obtain ⟨r1,hr1⟩:=IsAlgClosed.exists_root G s
 have i:ι b+ι c*r1+ι a*r1^2=0:=by
  have h:=hr1;rw[IsRoot.def,f] at h;simpa using h
 set r2:L:=ι c/ι a+r1
 have j:r1+r2=ι c/ι a:=by
  dsimp[r2]
  calc
   r1+(ι c/ι a+r1)=ι c/ι a+(r1+r1):=by ring
   _=ι c/ι a:=by rw[CharTwo.add_self_eq_zero,add_zero]
 have g:r1*r2=ι b/ι a:=by
  have h1:ι a*(r1*r2)=ι c*r1+ι a*r1^2:=by
   dsimp[r2];field_simp[e]
  have h2:ι c*r1+ι a*r1^2=ι b:=by
   have:=congrArg (·+ι b) i
   calc
    ι c*r1+ι a*r1^2
     = (ι b+ι c*r1+ι a*r1^2)+ι b:=by
      rw[show (ι b+ι c*r1+ι a*r1^2)+ι b=(ι b+ι b)+(ι c*r1+ι a*r1^2) by ring,
       CharTwo.add_self_eq_zero,zero_add]
    _=0+ι b:=by rw[i]
    _=ι b:=zero_add _
  rw[eq_div_iff e,mul_comm,h1,h2]
 have o:(X^2-C r1:L[X]).degree≠0:=by
  have d:(X^2-C r1:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at d;omega),d];norm_num
 have q:(X^2-C r2:L[X]).degree≠0:=by
  have d:(X^2-C r2:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at d;omega),d];norm_num
 obtain ⟨α,hα⟩:=IsAlgClosed.exists_root (X^2-C r1:L[X]) o
 obtain ⟨β,hβ⟩:=IsAlgClosed.exists_root (X^2-C r2:L[X]) q
 have l:α^2=r1:=sub_eq_zero.mp (by simpa [IsRoot.def] using hα)
 have m:β^2=r2:=sub_eq_zero.mp (by simpa [IsRoot.def] using hβ)
 have k:G=C (ι a)*(X-C r1)*(X-C r2):=by
  rw[f]
  have h1:ι a*(r1+r2)=ι c:=by rw[j,mul_div_cancel₀ _ e]
  have h2:ι a*(r1*r2)=ι b:=by rw[g,mul_div_cancel₀ _ e]
  calc
   C (ι b)+C (ι c)*X+C (ι a)*X^2
    = C (ι a*(r1*r2))+C (ι a*(r1+r2))*X+C (ι a)*X^2:=by rw[h1,h2]
   _=C (ι a)*(X^2+C (r1+r2)*X+C (r1*r2)):=by simp only[map_mul,map_add];ring
   _=C (ι a)*(X-C r1)*(X-C r2):=by
     have hneg: ∀ p:L[X],-p=p:=CharTwo.neg_eq
     simp only[sub_eq_add_neg,hneg,map_add,map_mul];ring
 have r:((C b+C c*X+C a*X^2).comp (X^2)).map ι =
   C (ι a)*((X-C α)^2*(X-C β)^2):=by
  have t:((C b+C c*X+C a*X^2).comp (X^2)).map ι=G.comp (X^2):=by
   simp[G,Polynomial.map_comp]
  rw[t,k]
  simp only[mul_comp,C_comp,sub_comp,X_comp]
  have n: ∀ u:L,(X-C u:L[X])^2=X^2-C (u^2):=fun u=> by
   have w:(2:L[X])=0:=CharTwo.two_eq_zero
   have v: ∀ p:L[X],-p=p:=CharTwo.neg_eq
   simp only[sub_eq_add_neg,v]
   calc
    (X+C u:L[X])^2=X^2+2*X*C u+C u^2:=by ring
    _=X^2+C (u^2):=by rw[w,map_pow];ring
  rw[<- l,<- m,<- n α,<- n β];ring
 exact ⟨r1,r2,α,β,l,m,j,g,k,r⟩
lemma uBb2 (E O:K[X])(e f a s:K)(t:a≠0)(z:E.natDegree<=2)(v:O.natDegree<=2):
  let G:K[X]:=C e+C f*X+C a*X^2
  s^4*Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4 =
   Polynomial.resultant (C (s^2)*E^2+X*(G+C s*O)^2) G 5 2:=by
 intro G
 let L:=AlgebraicClosure K
 let ι:K →+* L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have l:(-1:L)=1:=by rw[CharTwo.neg_eq]
 obtain ⟨r1,r2,α,β,hα2,hβ2,_,_,hGfac,hG2fac⟩:=uBCW e f a t
 apply ι.injective
 rw[map_mul,map_pow,<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 set f0L:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 set ΨL:L[X]:=(C (s^2)*E^2+X*(G+C s*O)^2).map ι
 have b:f0L.natDegree<=5:=by
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  .rw[ujX];omega
  .refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 have c:ΨL.natDegree<=5:=by
  have k:G.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  have x:(G+C s*O).natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le k ((natDegree_C_mul_le _ _).trans v))
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  .exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  .have y:(X:K[X]).natDegree<=1:=natDegree_X_le
   have w:((G+C s*O)^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
 rw[show (G.comp (X^2)).map ι=C (ι a)*((X-C α)^2*(X-C β)^2) from hG2fac]
 rw[show G.map ι=C (ι a)*((X-C r1)*(X-C r2)) by rw[hGfac];ring]
 have i:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have j:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have g:(X-C r1:L[X]).natDegree=1:=natDegree_X_sub_C r1
 have h:(X-C r2:L[X]).natDegree=1:=natDegree_X_sub_C r2
 rw[Polynomial.resultant_C_mul_right,Polynomial.resultant_C_mul_right]
 conv_lhs=>
  rw[show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 b]
 conv_rhs=>
  rw[show (2:ℕ)=(X-C r1:L[X]).natDegree+(X-C r2:L[X]).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 c]
 rw[i,j,g,h,
  Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 b,
  Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 b,
  Polynomial.resultant_X_sub_C_right ΨL 5 r1 c,
  Polynomial.resultant_X_sub_C_right ΨL 5 r2 c,l]
 simp only[one_pow,one_mul]
 have d: ∀ (u r:L),u^2=r->(G.map ι).eval r=0 ->
   (ι s)^2*(f0L.eval u)^2=ΨL.eval r:=by
  intro u r hu hr
  have o:f0L.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
   simp only[f0L,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
    Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,hu]
  have p:ΨL.eval r=(ι s)^2*((E.map ι).eval r)^2+r*((G.map ι).eval r+ι s*(O.map ι).eval r)^2:=by
   simp only[ΨL,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_pow]
  rw[o,p,hr,zero_add]
  have q:(2:L)=0:=CharTwo.two_eq_zero
  calc
   (ι s)^2*((E.map ι).eval r+u*(O.map ι).eval r)^2
    = (ι s)^2*(((E.map ι).eval r)^2+2*(E.map ι).eval r*(u*(O.map ι).eval r) +
      u^2*((O.map ι).eval r)^2):=by ring
   _=(ι s)^2*((E.map ι).eval r)^2+r*(ι s*(O.map ι).eval r)^2:=by
     rw[q,hu];ring
 have m:(G.map ι).eval r1=0:=by rw[hGfac];simp
 have n:(G.map ι).eval r2=0:=by rw[hGfac];simp
 have h1:=d α r1 hα2 m
 have h2:=d β r2 hβ2 n
 calc
  ι s^4*(ι a^5*(f0L.eval α^2*f0L.eval β^2))
   = ι a^5*((ι s^2*f0L.eval α^2)*(ι s^2*f0L.eval β^2)):=by ring
  _=ι a^5*(ΨL.eval r1*ΨL.eval r2):=by rw[h1,h2]
lemma uBb3
  (P0 P1 P2 k l j e f a p c b i o n m:K)(hp:p≠0)(ac:j+i*a≠0)(aq:p*P0+c*k+b*e=0)(ar:p*P1+c*l+b*f=0)(au:p*P2+c*j+b*a=0)(ax:p*o=j*f+l*a)(aw:p*n=j*e+k*a)(av:p*m=l*e+k*f):
  let g:=k+i*e
  let h:=l+i*f
  let g2:=j+i*a
  let d:=b+i*c
  let E:K[X]:=C P0+C P1*X+C P2*X^2
  let O:K[X]:=C e+C f*X+C a*X^2
  let G:K[X]:=C g+C h*X+C g2*X^2
  Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4 =
   (p^4*g+p^2*d^2*h+d^4*g2)*(n^2+o*m)^2:=by
 intro g h g2 d E O G
 let L:=AlgebraicClosure K
 let ι:K →+* L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have x:(2:L)=0:=CharTwo.two_eq_zero
 have an:(-1:L)=1:=by rw[CharTwo.neg_eq]
 have aJ:ι p≠0:=by simp[hp]
 have v:ι g2≠0:=(map_ne_zero ι).mpr ac
 obtain ⟨r1,r2,α,β,hα2,hβ2,hr_sum,hr_prod,hGfac,hG2fac⟩:=uBCW g h g2 ac
 apply ι.injective
 rw[<- Polynomial.resultant_map_map]
 set f0L:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 have w:f0L.natDegree<=5:=by
  have hE:E.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  have hO:O.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  .rw[ujX];omega
  .refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 rw[show (G.comp (X^2)).map ι=C (ι g2)*((X-C α)^2*(X-C β)^2) from hG2fac]
 have ah:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have ai:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 rw[Polynomial.resultant_C_mul_right,
  show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
  Polynomial.resultant_mul_right _ _ _ 5 w,ah,ai,
  Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 w,
  Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 w,an]
 simp only[one_pow,one_mul]
 have aa: ∀ (u r:L),u^2=r->(G.map ι).eval r=0 ->
   (ι p)^2*(f0L.eval u)^2=((ι p)^2*r+(ι d)^2)*((O.map ι).eval r)^2:=by
  intro u r hu hr
  have aE:ι g+ι h*r+ι g2*r^2=0:=by
   simpa [G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using hr
  have aj:ι p*(E.map ι).eval r=ι c*(ι g+ι h*r+ι g2*r^2)+ι d*(O.map ι).eval r:=by
   have aK:ι p*ι P0=ι c*ι k+ι b*ι e:=by
    have:=congrArg ι aq;simp only[map_add,map_mul,map_zero] at this
    have q:=congrArg (·+(ι c*ι k+ι b*ι e)) this
    have s:(ι c*ι k+ι b*ι e)+(ι c*ι k+ι b*ι e)=0:=CharTwo.add_self_eq_zero _
    linear_combination q-s
   have aL:ι p*ι P1=ι c*ι l+ι b*ι f:=by
    have:=congrArg ι ar;simp only[map_add,map_mul,map_zero] at this
    have q:=congrArg (·+(ι c*ι l+ι b*ι f)) this
    have s:(ι c*ι l+ι b*ι f)+(ι c*ι l+ι b*ι f)=0:=CharTwo.add_self_eq_zero _
    linear_combination q-s
   have aM:ι p*ι P2=ι c*ι j+ι b*ι a:=by
    have:=congrArg ι au;simp only[map_add,map_mul,map_zero] at this
    have q:=congrArg (·+(ι c*ι j+ι b*ι a)) this
    have s:(ι c*ι j+ι b*ι a)+(ι c*ι j+ι b*ι a)=0:=CharTwo.add_self_eq_zero _
    linear_combination q-s
   simp only[E,O,g,h,g2,d,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_add,map_mul]
   have y: ∀ t:L,t+t=0:=CharTwo.add_self_eq_zero
   have aO:ι c*ι i*ι e+ι c*ι i*ι e=0:=y _
   have z:ι c*ι i*ι f*r+ι c*ι i*ι f*r=0:=y _
   have ad:ι c*ι i*ι a*r^2+ι c*ι i*ι a*r^2=0:=y _
   linear_combination aK+r*aL+r^2*aM-aO-z-ad
  have aB:ι p*f0L.eval u=(ι p*u+ι d)*(O.map ι).eval r:=by
   have az:f0L.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
    simp only[f0L,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
     Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,hu]
   rw[az,mul_add,aj,aE,mul_zero,zero_add];ring
  have aN:(ι p*u+ι d)^2=(ι p)^2*r+(ι d)^2:=by
   calc
    (ι p*u+ι d)^2=(ι p)^2*u^2+2*(ι p*u)*ι d+(ι d)^2:=by ring
    _=(ι p)^2*r+(ι d)^2:=by rw[x,hu];ring
  calc
   (ι p)^2*(f0L.eval u)^2=(ι p*f0L.eval u)^2:=by ring
   _=((ι p*u+ι d)*(O.map ι).eval r)^2:=by rw[aB]
   _=((ι p)^2*r+(ι d)^2)*((O.map ι).eval r)^2:=by rw[mul_pow,aN]
 have ao:(G.map ι).eval r1=0:=by rw[hGfac];simp
 have ap:(G.map ι).eval r2=0:=by rw[hGfac];simp
 have aC:=aa α r1 hα2 ao
 have aD:=aa β r2 hβ2 ap
 have aH:ι g2*((ι p)^2*r1+(ι d)^2)*((ι p)^2*r2+(ι d)^2) =
   (ι p)^4*ι g+(ι p)^2*(ι d)^2*ι h+(ι d)^4*ι g2:=by
  have h1:ι g2*(r1+r2)=ι h:=by rw[hr_sum,mul_div_cancel₀ _ v]
  have h2:ι g2*(r1*r2)=ι g:=by rw[hr_prod,mul_div_cancel₀ _ v]
  linear_combination (ι p)^4*h2+(ι p)^2*(ι d)^2*h1
 have aI:(ι g2)^2*(O.map ι).eval r1*(O.map ι).eval r2 =
   (ι p)^2*((ι n)^2+ι o*ι m):=by
  have h1:ι g2*(r1+r2)=ι h:=by rw[hr_sum,mul_div_cancel₀ _ v]
  have h2:ι g2*(r1*r2)=ι g:=by rw[hr_prod,mul_div_cancel₀ _ v]
  have ag:(ι g2)^2*(r1^2+r2^2)=(ι h)^2:=by
   have:(r1+r2)^2=r1^2+r2^2:=by
    calc
     (r1+r2)^2=r1^2+2*r1*r2+r2^2:=by ring
     _=r1^2+r2^2:=by rw[x];ring
   calc
    (ι g2)^2*(r1^2+r2^2)=(ι g2*(r1+r2))^2:=by rw[mul_pow,this]
    _=(ι h)^2:=by rw[h1]
  have aF:(O.map ι).eval r1=ι e+ι f*r1+ι a*r1^2:=by
   simp[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have aG:(O.map ι).eval r2=ι e+ι f*r2+ι a*r2^2:=by
   simp[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have am:ι g2*ι f+ι h*ι a=ι p*ι o:=by
   have:=congrArg ι ax;simp only[map_add,map_mul] at this
   simp only[h,g2,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι i*ι a*ι f)
   linear_combination -this+hz
  have al:ι g2*ι e+ι g*ι a=ι p*ι n:=by
   have:=congrArg ι aw;simp only[map_add,map_mul] at this
   simp only[g,g2,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι i*ι a*ι e)
   linear_combination -this+hz
  have ak:ι h*ι e+ι g*ι f=ι p*ι m:=by
   have:=congrArg ι av;simp only[map_add,map_mul] at this
   simp only[g,h,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι i*ι f*ι e)
   linear_combination -this+hz
  rw[aF,aG]
  have ay:(ι g2)^2*(ι e+ι f*r1+ι a*r1^2)*(ι e+ι f*r2+ι a*r2^2) =
    (ι g2*ι e+ι g*ι a)^2+(ι g2*ι f+ι h*ι a)*(ι h*ι e+ι g*ι f):=by
   have ab: ∀ t:L,2*t=0:=fun t=> by rw[x,zero_mul]
   have z:=ab (ι g2*ι g*ι e*ι a)
   have ad:=ab (ι g2*ι h*ι g*ι f*ι a)
   have ae:(ι g2)^2*(r1*r2*(r1+r2))=ι g*ι h:=by
    calc
     (ι g2)^2*(r1*r2*(r1+r2))=(ι g2*(r1*r2))*(ι g2*(r1+r2)):=by ring
     _=ι g*ι h:=by rw[h2,h1]
   have af:(ι g2)^2*(r1*r2)^2=(ι g)^2:=by
    calc
     (ι g2)^2*(r1*r2)^2=(ι g2*(r1*r2))^2:=by ring
     _=(ι g)^2:=by rw[h2]
   have aA:(ι g2)^2*(ι e+ι f*r1+ι a*r1^2)*(ι e+ι f*r2+ι a*r2^2) =
     (ι g2)^2*(ι e)^2+ι g2*ι e*ι f*(ι g2*(r1+r2)) +
     ι e*ι a*((ι g2)^2*(r1^2+r2^2))+ι g2*(ι f)^2*(ι g2*(r1*r2)) +
     ι f*ι a*((ι g2)^2*(r1*r2*(r1+r2)))+(ι a)^2*((ι g2)^2*(r1*r2)^2):=by ring
   rw[aA,h1,h2,ag,ae,af]
   linear_combination -z
  rw[ay,al,am,ak];ring
 apply mul_left_cancel₀ (pow_ne_zero 4 aJ)
 simp only[map_mul,map_add,map_pow]
 calc
  ι p^4*(ι g2^5*(f0L.eval α^2*f0L.eval β^2))
   = ι g2^5*((ι p^2*f0L.eval α^2)*(ι p^2*f0L.eval β^2)):=by ring
  _=ι g2^5*((((ι p)^2*r1+(ι d)^2)*((O.map ι).eval r1)^2) *
     (((ι p)^2*r2+(ι d)^2)*((O.map ι).eval r2)^2)):=by rw[aC,aD]
  _=(ι g2*((ι p)^2*r1+(ι d)^2)*((ι p)^2*r2+(ι d)^2)) *
     ((ι g2)^2*(O.map ι).eval r1*(O.map ι).eval r2)^2:=by ring
  _=((ι p)^4*ι g+(ι p)^2*(ι d)^2*ι h+(ι d)^4*ι g2) *
     ((ι p)^2*((ι n)^2+ι o*ι m))^2:=by rw[aH,aI]
  _=ι p^4*(((ι p)^4*ι g+(ι p)^2*(ι d)^2*ι h+(ι d)^4*ι g2) *
     ((ι n)^2+ι o*ι m)^2):=by ring
end QuadResultant
lemma uDHX {K:Type*} [Field K] [CharP K 2](ι:Fld[X] →+* K)(a:Function.Injective ι)(Esh Osh A1s Gsh Ψ:BiPoly Fld)(j:Esh.natDegree<=2)(n:Osh.natDegree<=2)(k:Gsh.natDegree<=2)(b:Gsh.coeff 2≠0)(d:Gsh+C X*Osh=A1s)(h:Ψ=C (X^2)*Esh^2+X*A1s^2):
  X^4*Polynomial.resultant (Esh.comp (X^2)+X*Osh.comp (X^2)) (Gsh.comp (X^2)) 5 4 =
   Polynomial.resultant Ψ Gsh 5 2:=by
 apply a;rw[map_mul,map_pow,<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 have e:Gsh=C (Gsh.coeff 0)+C (Gsh.coeff 1)*X+C (Gsh.coeff 2)*X^2:=by
  ext m;cases m with
  | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
  | succ m'=> cases m' with
   | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
   | succ m''=> cases m'' with
    | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
    | succ m'''=>
      rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt k (by omega))]
      simp[coeff_C,coeff_X,coeff_X_pow]
 have o:=uBb2 (Esh.map ι) (Osh.map ι)
  (ι (Gsh.coeff 0)) (ι (Gsh.coeff 1)) (ι (Gsh.coeff 2)) (ι X)
  (by intro h0;exact b (a (by rw[map_zero];exact h0)))
  (natDegree_map_le.trans j) (natDegree_map_le.trans n)
 have l:Gsh.map ι=C (ι (Gsh.coeff 0))+C (ι (Gsh.coeff 1))*X+C (ι (Gsh.coeff 2))*X^2:=by
  conv_lhs=> rw[e]
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have f:(Esh.comp (X^2)+X*Osh.comp (X^2)).map ι =
   (Esh.map ι).comp (X^2)+X*(Osh.map ι).comp (X^2):=by
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow]
 have g:(Gsh.comp (X^2)).map ι=(Gsh.map ι).comp (X^2):=by
  simp[Polynomial.map_comp,Polynomial.map_pow]
 have i:Ψ.map ι=C ((ι X)^2)*(Esh.map ι)^2+X*(Gsh.map ι+C (ι X)*Osh.map ι)^2:=by
  have c:A1s.map ι=Gsh.map ι+C (ι X)*Osh.map ι:=by
   rw[<- d];simp[Polynomial.map_add,Polynomial.map_mul]
  rw[h,<- c];simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 rw[f,g,i,l];exact o
lemma uCBm {K:Type*} [Field K](ι:Fld[X] →+* K)(a:Function.Injective ι)(b: ∀ x:K,∃ n d:Fld[X],d≠0/\x*ι d=ι n)(M:Matrix (Fin 3) (Fin 3) Fld[X])(g:M.det=0):
  ∃ p0 c0 b0:Fld[X],
   (p0≠0\/c0≠0\/b0≠0) /\
   ∀ j:Fin 3,p0*M j 0+c0*M j 1+b0*M j 2=0:=by
 let e:Matrix (Fin 3) (Fin 3) K:=M.map ι
 have i:e.det=0:=by
  change (ι.mapMatrix M).det=0
  rw[<- RingHom.map_det,g,map_zero]
 obtain ⟨v,hv_ne,hv_mul⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr i
 obtain ⟨n0,d0,hd0_ne,hd0⟩:=b (v 0)
 obtain ⟨n1,d1,hd1_ne,hd1⟩:=b (v 1)
 obtain ⟨n2,d2,hd2_ne,hd2⟩:=b (v 2)
 set p0:Fld[X]:=n0*d1*d2
 set c0:Fld[X]:=d0*n1*d2
 set b0:Fld[X]:=d0*d1*n2
 refine ⟨p0,c0,b0,?_,?_⟩
 .by_contra hall;push Not at hall
  rcases hall with ⟨hp0,hc0,hb0⟩
  apply hv_ne;ext r;fin_cases r
  .have o:n0=0:=by
    rcases mul_eq_zero.mp hp0 with h | h
    .exact (mul_eq_zero.mp h).resolve_right hd1_ne
    .exact absurd h hd2_ne
   rw[o,map_zero] at hd0
   exact (mul_eq_zero.mp hd0).resolve_right (fun h=> hd0_ne (a (by rw[map_zero];exact h)))
  .have p:n1=0:=by
    rcases mul_eq_zero.mp hc0 with h | h
    .exact (mul_eq_zero.mp h).resolve_left hd0_ne
    .exact absurd h hd2_ne
   rw[p,map_zero] at hd1
   exact (mul_eq_zero.mp hd1).resolve_right (fun h=> hd1_ne (a (by rw[map_zero];exact h)))
  .have q:n2=0:=by
    rcases mul_eq_zero.mp hb0 with h | h
    .exact absurd h (mul_ne_zero hd0_ne hd1_ne)
    .exact h
   rw[q,map_zero] at hd2
   exact (mul_eq_zero.mp hd2).resolve_right (fun h=> hd2_ne (a (by rw[map_zero];exact h)))
 .intro j
  apply a;rw[map_zero,map_add,map_add,map_mul ι p0,map_mul ι c0,map_mul ι b0]
  have c:=congrFun hv_mul j
  simp only[Matrix.mulVec,dotProduct,Fin.sum_univ_three,e,Matrix.map_apply,Pi.zero_apply] at c
  have f:=congrArg (· * (ι d0*ι d1*ι d2)) c
  rw[zero_mul] at f
  have k:ι p0=v 0*(ι d0*ι d1*ι d2):=by dsimp[p0];simp only[map_mul];rw[<- hd0];ring
  have l:ι c0=v 1*(ι d0*ι d1*ι d2):=by dsimp[c0];simp only[map_mul];rw[<- hd1];ring
  have m:ι b0=v 2*(ι d0*ι d1*ι d2):=by dsimp[b0];simp only[map_mul];rw[<- hd2];ring
  rw[k,l,m]
  linear_combination f
lemma uAUT {K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]}(h: ∀ d:K[X],d∣a→d∣b->IsUnit d):IsCoprime a b:=by
 have e:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain ⟨u,hu'⟩:=e
 have c:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw[<- hu'] at c
 refine ⟨EuclideanDomain.gcdA a b*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:K[X]ˣ),?_⟩
 calc
  EuclideanDomain.gcdA a b * ↑u⁻¹*a+EuclideanDomain.gcdB a b * ↑u⁻¹*b
   = (a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b) * ↑u⁻¹:=by ring
  _=↑u * ↑u⁻¹:=by rw[<- c]
  _=1:=Units.mul_inv u
end
section
lemma uBht {K:Type*} [Field K] [DecidableEq K]
  {p0 e a:K[X]}(i:p0≠0\/e≠0\/a≠0):
  ∃ g p c b:K[X],
   g≠0/\p0=g*p/\e=g*c/\a=g*b /\
   (p≠0\/c≠0\/b≠0)/\(∀ d:K[X],d∣p→d∣c→d∣b->IsUnit d):=by
 obtain ⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd p0 (EuclideanDomain.gcd e a):=⟨_,rfl⟩
 have f:g≠0:=by
  intro j
  rw[hg_eq] at j
  have h1:=EuclideanDomain.gcd_eq_zero_iff.mp j
  have h2:=EuclideanDomain.gcd_eq_zero_iff.mp h1.2
  rcases i with h | h | h
  .exact h h1.1
  .exact h h2.1
  .exact h h2.2
 have n:g∣p0:=by rw[hg_eq];exact EuclideanDomain.gcd_dvd_left p0 (EuclideanDomain.gcd e a)
 have m:g∣e:=by rw[hg_eq];exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd e a)).trans (EuclideanDomain.gcd_dvd_left e a)
 have l:g∣a:=by rw[hg_eq];exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd e a)).trans (EuclideanDomain.gcd_dvd_right e a)
 rcases n with ⟨p,hp⟩
 rcases m with ⟨c,hc⟩
 rcases l with ⟨b,hb⟩
 refine ⟨g,p,c,b,f,hp,hc,hb,?_,?_⟩
 .rcases i with h | h | h
  .left;intro s;rw[s,mul_zero] at hp;exact h hp
  .right;left;intro q;rw[q,mul_zero] at hc;exact h hc
  .right;right;intro o;rw[o,mul_zero] at hb;exact h hb
 .intro d hdp hdc hdb
  have k:g*d∣g:=by
   conv_rhs=> rw[hg_eq]
   apply EuclideanDomain.dvd_gcd
   .rw[hp];exact mul_dvd_mul_left g hdp
   .apply EuclideanDomain.dvd_gcd
    .rw[hc];exact mul_dvd_mul_left g hdc
    .rw[hb];exact mul_dvd_mul_left g hdb
  rcases k with ⟨u,hu⟩
  have r:d*u=1:=mul_left_cancel₀ f (by
   calc
    g*(d*u)=g*d*u:=by ring
    _=g:=hu.symm
    _=g*1:=(mul_one g).symm)
  exact isUnit_iff_exists_inv.mpr ⟨u,r⟩
lemma uB7p {K:Type*} [Field K] [DecidableEq K]
  {p c b N a e:K[X]}(q:p≠0)(m: ∀ d:K[X],d∣p→d∣c→d∣b->IsUnit d)(o:p*a=c*N)(n:p*e=b*N):p∣N:=by
 obtain ⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd p N:=⟨_,rfl⟩
 have f:g≠0:=fun h0=> q (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
 rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left p N) with ⟨p',hp'⟩
 rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right p N) with ⟨N',hN'⟩
 have i:IsCoprime p' N':=by
  have l:g=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=
   hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab p N)
  refine ⟨EuclideanDomain.gcdA p N,EuclideanDomain.gcdB p N,?_⟩
  apply mul_left_cancel₀ f
  calc
   g*(EuclideanDomain.gcdA p N*p'+EuclideanDomain.gcdB p N*N')
    = (g*p')*EuclideanDomain.gcdA p N+(g*N')*EuclideanDomain.gcdB p N:=by ring
   _=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=by rw[<- hp',<- hN']
   _=g:=l.symm
   _=g*1:=(mul_one g).symm
 have hp'_c:p'∣c:=by
  have h:p'∣c*N':=by
   refine ⟨a,?_⟩
   apply mul_left_cancel₀ f
   calc
    g*(c*N')=c*(g*N'):=by ring
    _=c*N:=by rw[<- hN']
    _=p*a:=o.symm
    _=g*(p'*a):=by rw[hp'];ring
  exact i.dvd_of_dvd_mul_right h
 have j:p'∣b:=by
  have h:p'∣b*N':=by
   refine ⟨e,?_⟩
   apply mul_left_cancel₀ f
   calc
    g*(b*N')=b*(g*N'):=by ring
    _=b*N:=by rw[<- hN']
    _=p*e:=n.symm
    _=g*(p'*e):=by rw[hp'];ring
  exact i.dvd_of_dvd_mul_right h
 have k:IsUnit p':=m p' ⟨g,by rw[hp',mul_comm]⟩ hp'_c j
 obtain ⟨u,hu⟩:=k
 refine ⟨(u⁻¹:K[X]ˣ)*N',?_⟩
 calc
  N=g*N':=hN'
  _=g*(↑u * ↑u⁻¹)*N':=by rw[Units.mul_inv,mul_one]
  _=(g * ↑u)*(↑u⁻¹*N'):=by ring
  _=p*(↑u⁻¹*N'):=by rw[hu,<- hp']
lemma uB7o {K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]}(h:a^2∣b^2):a∣b:=by
 by_cases d:a=0
 .subst d;simp at h;rw[h]
 .obtain ⟨g,hg_eq⟩: ∃ g:K[X],g=EuclideanDomain.gcd a b:=⟨_,rfl⟩
  have c:g≠0:=fun h0=> d (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left a b) with ⟨a',ha'⟩
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right a b) with ⟨b',hb'⟩
  have f:IsCoprime a' b':=by
   have e:g=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=
    hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab a b)
   refine ⟨EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
   apply mul_left_cancel₀ c
   calc
    g*(EuclideanDomain.gcdA a b*a'+EuclideanDomain.gcdB a b*b')
     = (g*a')*EuclideanDomain.gcdA a b+(g*b')*EuclideanDomain.gcdB a b:=by ring
    _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by rw[<- ha',<- hb']
    _=g:=e.symm
    _=g*1:=(mul_one g).symm
  have i:a'^2∣b'^2:=by
   rcases h with ⟨w,hw⟩
   refine ⟨w,mul_left_cancel₀ (pow_ne_zero 2 c) ?_⟩
   calc
    g^2*b'^2=(g*b')^2:=by ring
    _=b^2:=by rw[<- hb']
    _=a^2*w:=hw
    _=(g*a')^2*w:=by rw[ha']
    _=g^2*(a'^2*w):=by ring
  have j:IsUnit a':=f.pow_right.isUnit_of_dvd' dvd_rfl ((dvd_pow_self a' (by norm_num)).trans i)
  obtain ⟨u,hu'⟩:=j
  refine ⟨(u⁻¹:K[X]ˣ)*b',?_⟩
  calc
   b=g*b':=hb'
   _=g*(↑u * ↑u⁻¹)*b':=by rw[Units.mul_inv,mul_one]
   _=(g * ↑u)*(↑u⁻¹*b'):=by ring
   _=a*(↑u⁻¹*b'):=by rw[hu',<- ha']
lemma uDhU {K:Type*} [Field K] [CharP K 2](ι:Fld[X] →+* K)(x:Function.Injective ι)(j k l g i f d e a p c b r q o:Fld[X])(hp:p≠0)(ai:f.comp (X^2)+X*a.comp (X^2)≠0)(aa:p*j+c*g+b*d=0)(ab:p*k+c*i+b*e=0)(ac:p*l+c*f+b*a=0)(af:p*r=f*e+i*a)(ae:p*q=f*d+g*a)(ad:p*o=i*d+g*e):
  let m:=g.comp (X^2)+X*d.comp (X^2);let n:=i.comp (X^2)+X*e.comp (X^2);let g2:=f.comp (X^2)+X*a.comp (X^2);let R:=b.comp (X^2)+X*c.comp (X^2)
  let s:BiPoly Fld:=
   (C (j.comp (X^2))+C (k.comp (X^2))*X+C (l.comp (X^2))*X^2).comp (X^2) +
   X*(C (d.comp (X^2))+C (e.comp (X^2))*X+C (a.comp (X^2))*X^2).comp (X^2)
  let t:BiPoly Fld:=(C m+C n*X+C g2*X^2).comp (X^2)
  Polynomial.resultant s t 5 4 =
   (p.comp (X^2)^4*m+p.comp (X^2)^2*R^2*n+R^4*g2) *
   ((q^2+r*o).comp (X^2))^2:=by
 intro m n g2 R s t;apply x;rw[<- Polynomial.resultant_map_map]
 have z:ι (p.comp (X^2))≠0:=fun h0=>
  hp ((uhb p).mp (x (by rw[map_zero];exact h0)))
 have y:ι (f.comp (X^2))+ι X*ι (a.comp (X^2))≠0:=by
  intro h0;apply ai;apply x
  rw[map_add,map_mul,map_zero];exact h0
 have v: ∀ Pj Cj Bj:Fld[X],p*Pj+c*Cj+b*Bj=0 ->
   ι (p.comp (X^2))*ι (Pj.comp (X^2))+ι (c.comp (X^2))*ι (Cj.comp (X^2)) +
   ι (b.comp (X^2))*ι (Bj.comp (X^2))=0:=fun Pj Cj Bj h=> by
  rw[<- map_mul,<- map_mul,<- map_mul,<- map_add,<- map_add,<- mul_comp,<- mul_comp,<- mul_comp,
   <- add_comp,<- add_comp,h,zero_comp,map_zero]
 have w: ∀ Ca Ba Cb Bb M:Fld[X],p*M=Ca*Bb+Cb*Ba ->
   ι (p.comp (X^2))*ι (M.comp (X^2)) =
   ι (Ca.comp (X^2))*ι (Bb.comp (X^2))+ι (Cb.comp (X^2))*ι (Ba.comp (X^2)):=fun Ca Ba Cb Bb M hM=> by
  rw[<- map_mul,<- map_mul,<- map_mul,<- map_add,<- mul_comp,<- mul_comp,<- mul_comp,<- add_comp,hM]
 have aj:=uBb3
  (ι (j.comp (X^2))) (ι (k.comp (X^2))) (ι (l.comp (X^2)))
  (ι (g.comp (X^2))) (ι (i.comp (X^2))) (ι (f.comp (X^2)))
  (ι (d.comp (X^2))) (ι (e.comp (X^2))) (ι (a.comp (X^2)))
  (ι (p.comp (X^2))) (ι (c.comp (X^2))) (ι (b.comp (X^2))) (ι X)
  (ι (r.comp (X^2))) (ι (q.comp (X^2))) (ι (o.comp (X^2)))
  z y
  (v j g d aa) (v k i e ab) (v l f a ac)
  (w f a i e r af) (w f a g d q ae) (w i e g d o ad)
 have ag:s.map ι =
   (C (ι (j.comp (X^2)))+C (ι (k.comp (X^2)))*X+C (ι (l.comp (X^2)))*X^2).comp (X^2) +
   X*(C (ι (d.comp (X^2)))+C (ι (e.comp (X^2)))*X+C (ι (a.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[s]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
 have ah:t.map ι =
   (C (ι (g.comp (X^2))+ι X*ι (d.comp (X^2))) +
    C (ι (i.comp (X^2))+ι X*ι (e.comp (X^2)))*X +
    C (ι (f.comp (X^2))+ι X*ι (a.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[t,m,n,g2]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X,map_add,map_mul]
 rw[ag,ah,aj];simp only[m,n,g2,R,add_comp,mul_comp,pow_comp,map_add,map_mul,map_pow]
lemma uDLm {R:Type*} [CommRing R] [CharP R 2](p c b x y e g P0 l m C0 j k i a d o af ae:R)(aa:p*o=k*a+j*d)(z:c*o=m*a+l*d)(ag:b*o=m*j+l*k)(ak:p*af=k*i+C0*d)(ai:c*af=m*i+P0*d)(am:b*af=m*C0+P0*k)(aj:p*ae=j*i+C0*a)(ah:c*ae=l*i+P0*a)(al:b*ae=l*C0+P0*j):
  let n:=i+e*a+g*d;let q:=P0+e*l+g*m+y*n;let r:=l+y*a;let s:=m+y*d;let t:=C0+e*j+g*k+x*n;let v:=j+x*a;let w:=k+x*d;let ad:=b+x*c+y*p;let ac:=af+e*o;let ab:=ae+g*o
  (p*o=w*a+v*d /\
   c*o=s*a+r*d /\
   ad*o=s*v+r*w) /\
  (p*ac=w*n+t*d /\
   c*ac=s*n+q*d /\
   ad*ac=s*t+q*w) /\
  (p*ab=v*n+t*a /\
   c*ab=r*n+q*a /\
   ad*ab=r*t+q*v):=by
 intro n q r s t v w ad ac ab;have h: ∀ f:R,f+f=0:=CharTwo.add_self_eq_zero;dsimp only[n,q,r,s,t,v,w,ad,ac,ab];refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
 .linear_combination aa-h (x*d*a)
 .linear_combination z-h (y*d*a)
 .linear_combination ag+x*z+y*aa-h (x*y*d*a)
 .linear_combination ak+e*aa-h (g*k*d)-h (x*d*(i+e*a+g*d))
 .linear_combination ai+e*z-h (g*m*d)-h (y*d*(i+e*a+g*d))
 .linear_combination am+x*ai+y*ak+e*(ag+x*z+y*aa) -
   h (g*m*k)-h (x*g*m*d)-h (y*g*k*d) -
   h (x*y*d*(i+e*a+g*d))
 .have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination aj+g*aa -
   (e*j*a+x*a*(i+e*a+g*d))*h2
 .have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination ah+g*z -
   (e*l*a+y*a*(i+e*a+g*d))*h2
 .have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination al+x*ah+y*aj +
   g*(ag+x*z+y*aa) -
   (e*l*j+x*e*l*a+y*e*j*a +
    x*y*a*(i+e*a+g*d))*h2
structure ubN where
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
namespace ubN
variable (D:ubN)
noncomputable def F:ContactPoly Fld:=
 ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1
noncomputable def f0:BiPoly Fld:=D.F.coeff 0
noncomputable def f1:BiPoly Fld:=D.F.coeff 1
noncomputable def ResY:Fld[X]:=Polynomial.resultant D.f0 D.f1 5 4
lemma hwY_pos (_:ubN):0<wY:=by norm_num[wY]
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
lemma uATB (e:KerDIdx wY D.W_F 1):e.1.2.2.1<3:=by
 have c:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2;have b:=D.hWF_hi;have hw:1<=wY:=by norm_num[wY]
 have a:2*e.1.2.2.1*wY<=D.W_F:=by omega
 nlinarith only[a,b,hw]
lemma coeff_Pj (j:Fin 3)(a:ℕ):
  (D.Pj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Pj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
lemma coeff_Cj (j:Fin 3)(a:ℕ):
  (D.Cj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Cj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
lemma coeff_Bj (j:Fin 3)(a:ℕ):
  (D.Bj j).coeff a = ∑ e:KerDIdx wY D.W_F 1,
   if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Bj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
attribute [irreducible] Pj Cj Bj
lemma ulA (j:Fin 3):2*(D.Pj j).natDegree<=D.W_F-2*j.val*wY:=by
 by_cases h0:D.Pj j=0
 .simp[h0]
 .have a:(D.Pj j).coeff (D.Pj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[coeff_Pj] at a;obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a;split_ifs at he with hc
  .have b:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩;rw[h1,h2,h3,h4] at b;simp only[zero_mul,zero_add] at b;omega
  .exact absurd rfl he
lemma uu1 (j:Fin 3):
  2*(D.Cj j).natDegree<=D.W_F+1-(2*j.val+1)*wY:=by
 by_cases h0:D.Cj j=0
 .simp[h0]
 .have a:(D.Cj j).coeff (D.Cj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[coeff_Cj] at a;obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a;split_ifs at he with hc
  .have c:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩;rw[h1,h2,h3,h4] at c;have hw:1<=wY:=by norm_num[wY]
   have b:1<=(2*j.val+1)*wY:=by nlinarith only[hw]
   have d:1*(wY-1)+0*wY+2*j.val*wY=(2*j.val+1)*wY-1:=by
    zify [hw,b];ring
   omega
  .exact absurd rfl he
lemma utJ (j:Fin 3):
  2*(D.Bj j).natDegree<=D.W_F-(2*j.val+1)*wY:=by
 by_cases h0:D.Bj j=0
 .simp[h0]
 .have a:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[coeff_Bj] at a;obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a;split_ifs at he with hc
  .have b:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩;rw[h1,h2,h3,h4] at b;simp only[zero_mul,zero_add] at b;have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
   omega
  .exact absurd rfl he
lemma uATV (c:D.Bj 2≠0):5*wY<=D.W_F:=by
 have a:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr c;rw[coeff_Bj] at a;obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a;split_ifs at he with hc
 .have b:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases hc with ⟨h1,h2,h3,h4⟩;rw[h1,h2,h3,h4] at b;simp only[Fin.val_two,zero_mul,zero_add] at b;omega
 .exact absurd rfl he
lemma uh3 (j:Fin 3):
  (D.gj j).natDegree<=D.W_F+1-(2*j.val+1)*wY:=by
 have h1:=D.uu1 j;have h2:=D.utJ j;have h3:=uAVZ (D.Cj j) (D.Bj j);change (D.gj j).natDegree<=_ at h3
 have h:(2*j.val+1)*wY<=D.W_F+1:=by
  have d:=D.hWF_lo;have f:=j.isLt;nlinarith only[d,f]
 by_cases a:D.Bj j=0
 .simp only[a,↓reduceIte] at h3;omega
 .simp only[a,↓reduceIte] at h3
  have g:(2*j.val+1)*wY<=D.W_F:=by
   have b:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr a;rw[coeff_Bj] at b;obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero b;split_ifs at he with hc
   .have c:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1,h2,h3,h4⟩;rw[h1,h2,h3,h4] at c;simp only[zero_mul,zero_add] at c;have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
    omega
   .exact absurd rfl he
  omega
lemma uwq:
  D.f0 = ∑ j:Fin 3,(C ((D.Pj j).comp (X^2))*X^(2*j.val) +
   C ((D.Bj j).comp (X^2))*X^(2*j.val+1)):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have n:(D.f0.coeff m).coeff i=((D.F.coeff 0).coeff m).coeff i:=rfl
 rw[n,show D.F = ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1 from rfl,
  uha D.hwY_pos]
 rw[udi,udi]
 simp_rw[coeff_add,coeff_C_mul_X_pow]
 by_cases a:m % 2=0/\i % 2=0
 .simp only[a,and_self,↓reduceIte]
  have b:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i +
    (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i)) =
    if hm3:m/2<3 then (D.Pj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
   by_cases hm3:m/2<3
   .rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
    .have f:m=2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
     have c:m≠2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
     rw[if_pos f,if_neg c,coeff_zero,add_zero];have d:i=2*(i/2):=by omega
     conv_lhs=> rw[d]
     rw[utY]
    .intro j _ hne
     have h1:m≠2*j.val:=by intro h;apply hne;ext;dsimp;have:=a.1;omega
     have h2:m≠2*j.val+1:=by have:=a.1;omega
     rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
    .intro h;exact absurd (Finset.mem_univ _) h
   .rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
    have h1:m≠2*j.val:=by have:=j.isLt;omega
    have h2:m≠2*j.val+1:=by have:=a.1;omega
    rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
  rw[b];split_ifs with hmem hm3
  .rw[coeff_Pj,Finset.sum_eq_single ⟨(0,0,m/2,i/2),hmem⟩]
   .simp
   .intro e _ hne
    split_ifs with hc
    .exfalso;apply hne;apply Subtype.ext
     rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
    .rfl
   .intro h;exact absurd (Finset.mem_univ _) h
  .exfalso;exact hm3 (D.uATB ⟨(0,0,m/2,i/2),hmem⟩)
  .rw[coeff_Pj];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with hc
   .exfalso;apply hmem
    rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
   .rfl
  .rfl
 .simp only[a,↓reduceIte]
  by_cases h10:m % 2=1/\i % 2=0
  .simp only[h10,and_self,↓reduceIte]
   have b:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i +
     (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i)) =
     if hm3:m/2<3 then (D.Bj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
    by_cases hm3:m/2<3
    .rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
     .have f:m=2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
      have c:m≠2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
      rw[if_neg c,if_pos f,coeff_zero,zero_add];have d:i=2*(i/2):=by omega
      conv_lhs=> rw[d]
      rw[utY]
     .intro j _ hne
      have h1:m≠2*j.val:=by have:=h10.1;omega
      have h2:m≠2*j.val+1:=by intro h;apply hne;ext;dsimp;have:=h10.1;omega
      rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
     .intro h;exact absurd (Finset.mem_univ _) h
    .rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
     have h1:m≠2*j.val:=by have:=h10.1;omega
     have h2:m≠2*j.val+1:=by have:=j.isLt;omega
     rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
   rw[b];split_ifs with hmem hm3
   .rw[coeff_Bj,Finset.sum_eq_single ⟨(0,1,m/2,i/2),hmem⟩]
    .simp
    .intro e _ hne
     split_ifs with hc
     .exfalso;apply hne;apply Subtype.ext
      rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
     .rfl
    .intro h;exact absurd (Finset.mem_univ _) h
   .exfalso;exact hm3 (D.uATB ⟨(0,1,m/2,i/2),hmem⟩)
   .rw[coeff_Bj];symm;apply Finset.sum_eq_zero;intro e _
    split_ifs with hc
    .exfalso;apply hmem
     rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
    .rfl
   .rfl
  .simp only[h10,↓reduceIte]
   have o:i % 2=1:=by omega
   have g: ¬ (0<(0:ℕ)):=by omega
   simp only[g,and_false,↓reduceIte]
   symm;apply Finset.sum_eq_zero;intro j _
   have k:(if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    .rw[show i=2*(i/2)+1 by omega,uvd]
    .simp
   have l:(if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    .rw[show i=2*(i/2)+1 by omega,uvd]
    .simp
   rw[k,l,add_zero]
lemma umE:D.f1 = ∑ j:Fin 3,C (D.gj j)*X^(2*j.val):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have l:(D.f1.coeff m).coeff i=((D.F.coeff 1).coeff m).coeff i:=rfl
 rw[l,show D.F = ∑ e:KerDIdx wY D.W_F 1,cC (D.f_coord e)*ucS e.1 from rfl,
  uha D.hwY_pos]
 rw[udi,udi]
 simp_rw[coeff_C_mul_X_pow]
 have f:(∑ j:Fin 3,(if m=2*j.val then D.gj j else 0).coeff i) =
   if hm:m % 2=0/\m/2<3 then
    (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
   else 0:=by
  by_cases hm:m % 2=0/\m/2<3
  .rw[dif_pos hm,Finset.sum_eq_single ⟨m/2,hm.2⟩]
   .have k:m=2*(⟨m/2,hm.2⟩:Fin 3).val:=by dsimp;omega
    rw[if_pos k];exact u6U (D.Cj ⟨m/2,hm.2⟩) (D.Bj ⟨m/2,hm.2⟩) i
   .intro j _ hne
    have h1:m≠2*j.val:=by intro h;apply hne;ext;dsimp;have:=hm.1;omega
    rw[if_neg h1,coeff_zero]
   .intro h;exact absurd (Finset.mem_univ _) h
  .rw[dif_neg hm];apply Finset.sum_eq_zero;intro j _
   have h1:m≠2*j.val:=by have:=j.isLt;omega
   rw[if_neg h1,coeff_zero]
 rw[f]
 by_cases b:m % 2=0/\i % 2=0
 .simp only[b,and_self,↓reduceIte]
  split_ifs with hmem hm
  .rw[coeff_Cj,Finset.sum_eq_single ⟨(1,0,m/2,i/2),hmem⟩]
   .simp
   .intro e _ hne
    split_ifs with hc
    .exfalso;apply hne;apply Subtype.ext
     rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
    .rfl
   .intro h;exact absurd (Finset.mem_univ _) h
  .exfalso;exact hm ⟨trivial,D.uATB ⟨(1,0,m/2,i/2),hmem⟩⟩
  .rw[coeff_Cj];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with hc
   .exfalso;apply hmem
    rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
   .rfl
  .rfl
 .simp only[b,↓reduceIte]
  by_cases h10:m % 2=1/\i % 2=0
  .have a: ¬ (m % 2=0/\m/2<3):=by omega
   rw[dif_neg a];simp only[h10,and_self,↓reduceIte];split_ifs with hmem
   .exfalso
    have hm:=(uew wY D.W_F 1 D.hwY_pos 1 1 (m/2) (i/2)).mp hmem;omega
   .rfl
  .simp only[h10,↓reduceIte]
   by_cases c:m % 2=0/\i % 2=1/\0<(1:ℕ)
   .have g:i % 2≠0:=by omega
    have d:(if hm:m % 2=0/\m/2<3 then
      (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
      else 0)=if hm:m % 2=0/\m/2<3 then (D.Bj ⟨m/2,hm.2⟩).coeff (i/2) else 0:=by
     split_ifs<;>first | exact absurd ‹_› g | rfl
    rw[d];simp only[c,and_self,↓reduceIte,Nat.sub_self];split_ifs with hmem hm
    .rw[coeff_Bj,Finset.sum_eq_single ⟨(0,1,m/2,i/2),hmem⟩]
     .simp
     .intro e _ hne
      split_ifs with hc
      .exfalso;apply hne;apply Subtype.ext
       rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
      .rfl
     .intro h;exact absurd (Finset.mem_univ _) h
    .exfalso;exact hm ⟨trivial,D.uATB ⟨(0,1,m/2,i/2),hmem⟩⟩
    .rw[coeff_Bj];symm;apply Finset.sum_eq_zero;intro e _
     split_ifs with hc
     .exfalso;apply hmem
      rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
     .rfl
    .rfl
   .have a: ¬ (m % 2=0/\m/2<3):=by omega
    rw[dif_neg a];simp only[c,↓reduceIte]
lemma uvp (j:Fin 3):D.f0.coeff (2*j.val)=(D.Pj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 .rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
 .intro m _ hne
  have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
  have h2:2*j.val≠2*m.val+1:=by omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
 .intro h;exact absurd (Finset.mem_univ _) h
lemma uqE (j:Fin 3):D.f0.coeff (2*j.val+1)=(D.Bj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 .rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
 .intro m _ hne
  have h1:2*j.val+1≠2*m.val:=by omega
  have h2:2*j.val+1≠2*m.val+1:=by intro h;apply hne;ext;omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
 .intro h;exact absurd (Finset.mem_univ _) h
lemma ukh (j:Fin 3):D.f1.coeff (2*j.val)=D.gj j:=by
 rw[D.umE,udi,Finset.sum_eq_single j]
 .rw[coeff_C_mul_X_pow,if_pos rfl]
 .intro m _ hne
  have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
  rw[coeff_C_mul_X_pow,if_neg h1]
 .intro h;exact absurd (Finset.mem_univ _) h
lemma uAAj (m:ℕ)(a:m % 2=1):D.f1.coeff m=0:=by
 rw[D.umE,udi];apply Finset.sum_eq_zero;intro j _
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
lemma uj0:D.f0.natDegree<=5:=by
 rw[D.uwq];refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply];have a:=j.isLt;refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 .exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
 .exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
lemma uhq:D.f1.natDegree=4:=D.hf1_deg
lemma ucc:D.gj 2≠0:=by
 have h4:=D.ukh 2;change D.f1.coeff 4=D.gj 2 at h4;rw[<- h4,<- D.uhq];exact leadingCoeff_ne_zero.mpr (by intro h0;have a:=D.uhq;rw[h0,natDegree_zero] at a;omega)
lemma u0K:D.f1.eval D.P≠0:=by
 intro b
 have c:D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
  have f:D.F.natDegree<=1:=by
   unfold F;refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
   dsimp only[Function.comp_apply];have j:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2;refine natDegree_mul_le.trans ?_;have h1:(cC (D.f_coord e)).natDegree=0:=by unfold cC;simp
   have h2:(ucS (A:=Fld) e.1).natDegree<=e.1.1+e.1.2.1:=by
    unfold ucS cR cY cX;refine natDegree_mul_le.trans ?_
    have h:((C X^2:ContactPoly Fld)^e.1.2.2.1).natDegree=0:=by
     rw[<- map_pow,<- map_pow,natDegree_C]
    rw[h,add_zero];refine natDegree_mul_le.trans ?_
    have ha:((C (C X)^2:ContactPoly Fld)^e.1.2.2.2).natDegree=0:=by
     rw[<- map_pow,<- map_pow,natDegree_C]
    rw[ha,add_zero];refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_);refine natDegree_pow_le.trans ?_
    have i:(C X+C (C X)*X:ContactPoly Fld).natDegree<=1:=
     (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    nlinarith
   omega
  have g:D.F=C D.f0+C D.f1*X:=by
   apply Polynomial.ext;intro m;cases m with
   | zero=> simp[f0,f1]
   | succ m'=> cases m' with
    | zero=> simp[f0,f1]
    | succ m''=>
      rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt f (by omega))]
      simp[coeff_C,coeff_mul_X]
  have a:=D.hFvan;change evalContact D.F D.P=0 at a;rw[g] at a
  simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at a
  simpa [mul_comm] using a
 rw[b,mul_zero,add_zero] at c;let ι:Fld[X] →+* RatFunc Fld:=algebraMap Fld[X] (RatFunc Fld)
 have d:ι D.ResY=0:=by
  unfold ResY;rw[<- Polynomial.resultant_map_map]
  exact uoN.u7K
   (natDegree_map_le.trans D.uj0)
   (natDegree_map_le.trans (le_of_eq D.uhq))
   (by omega)
   (by rw[Polynomial.eval_map_apply,c,map_zero])
   (by rw[Polynomial.eval_map_apply,b,map_zero])
 exact D.hRes_ne (IsFractionRing.injective Fld[X] (RatFunc Fld) (by change ι D.ResY=ι 0;rw[d,map_zero]))
lemma ResY_ne_zero:D.ResY≠0:=D.hRes_ne
lemma unm (i:Idx):
  biMultGE (BinaryIRSProfile.domain i) (D.y i) D.f0 (2*D.k i-1) /\
  biMultGE (BinaryIRSProfile.domain i) (D.y i) D.f1 (2*D.k i-1):=
 uAF0 D.hwY_pos (BinaryIRSProfile.domain i) (D.y i) D.f_coord (D.hvan i)
attribute [irreducible] F f0 f1
end ubN
end
namespace ubN
variable (D:ubN)
section
lemma uAGb:(D.f1.eval D.P).natDegree<=D.W_F-wY+1:=by
 have a:D.f1.eval D.P = ∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
  rw[D.umE];exact map_sum (Polynomial.evalRingHom D.P) _ _
 rw[a];refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply];rw[eval_mul,eval_C,eval_pow,eval_X]
 have b:(D.gj j*D.P^(2*j.val)).natDegree<=(D.gj j).natDegree+(D.P^(2*j.val)).natDegree:=
  natDegree_mul_le
 have c:(D.P^(2*j.val)).natDegree<=(2*j.val)*D.P.natDegree:=natDegree_pow_le;have d:=D.uh3 j;have:=D.hPdeg;have:=D.hWF_lo;have:=j.isLt
 have:(2*j.val+1)*wY=2*j.val*wY+wY:=by ring
 have h1:2*j.val*D.P.natDegree<=2*j.val*wY:=Nat.mul_le_mul_left _ D.hPdeg;have h5:(2*j.val+1)*wY<=5*wY:=Nat.mul_le_mul_right wY (by omega)
 have e:1<=wY:=by norm_num[wY]
 omega
lemma uAGZ:
  D.ResY.natDegree<=8*D.W_F-20*wY+4+(D.gj 2).natDegree:=by
 classical
 have ax:5*wY<=D.W_F+1:=D.hWF_lo
 have x: ∀ m,D.f0.coeff m≠0->(D.f0.coeff m).natDegree+m*wY<=D.W_F:=by
  intro m hm
  have aC:m<6:=by
   by_contra h;exact hm (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt D.uj0 (by omega)))
  have t:m=0\/m=1\/m=2\/m=3\/m=4\/m=5:=by omega
  rcases t with rfl | rfl | rfl | rfl | rfl | rfl
  .have:=D.uvp 0;simp at this;rw[this,ujX]
   have:=D.ulA 0;simp at this;omega
  .have:=D.uqE 0;simp at this;rw[this,ujX]
   have:=D.utJ 0;simp at this
   have:wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  .have:=D.uvp 1;simp at this;rw[this,ujX]
   have:=D.ulA 1;simp at this
   have:2*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  .have:=D.uqE 1;simp at this;rw[this,ujX]
   have:=D.utJ 1;simp at this
   have:3*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  .have:=D.uvp 2;simp at this;rw[this,ujX]
   have:=D.ulA 2;simp at this
   have:4*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  .have:=D.uqE 2;simp at this;rw[this,ujX]
   have ak:D.Bj 2≠0:=by rw[this] at hm;exact mt (uhb _).mpr hm
   have ab:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr ak
   rw[coeff_Bj] at ab
   obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero ab
   split_ifs at he with hc
   .have aa:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1,h2,h3,h4⟩
    rw[h1,h2,h3,h4] at aa
    simp only[Fin.val_two,zero_mul,zero_add,one_mul] at aa
    omega
   .exact absurd rfl he
 have y: ∀ m,D.f1.coeff m≠0->(D.f1.coeff m).natDegree+(m+1)*wY<=D.W_F+1:=by
  intro m hm
  have aB:m<5:=by
   by_contra h;exact hm (coeff_eq_zero_of_natDegree_lt (by rw[D.uhq];omega))
  have t:m=0\/m=1\/m=2\/m=3\/m=4:=by omega
  rcases t with rfl | rfl | rfl | rfl | rfl
  .have:=D.ukh 0;simp at this;rw[this];have:=D.uh3 0;simp at this;omega
  .exact absurd (D.uAAj 1 rfl) hm
  .have:=D.ukh 1;simp at this;rw[this];have:=D.uh3 1;simp at this;omega
  .exact absurd (D.uAAj 3 rfl) hm
  .have:=D.ukh 2;simp at this;rw[this];have:=D.uh3 2;simp at this;omega
 have ac:D.f0.coeff 5≠0->(D.f0.coeff 5).natDegree+1<=(D.gj 2).natDegree:=by
  intro h5
  have ah:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
  rw[ah] at h5 ⊢
  have ai:D.Bj 2≠0:=mt (uhb _).mpr h5
  rw[ujX]
  exact uDzC (D.Cj 2) (D.Bj 2) ai
 unfold ResY;rw[Polynomial.resultant,Matrix.det_apply]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
 dsimp only[Function.comp_apply]
 have ag: ∀ (u:ℤˣ) (p:Fld[X]),(u • p).natDegree<=p.natDegree:=fun u p=> by
  rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
 refine (ag _ _).trans ?_
 by_cases g: ∃ j:Fin 9,Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j=0
 .obtain ⟨j,hj⟩:=g
  rw[Finset.prod_eq_zero (f:=fun i=> Polynomial.sylvester D.f0 D.f1 5 4 (σ i) i) (Finset.mem_univ j) hj,
   natDegree_zero];exact Nat.zero_le _
 .push Not at g
  let a:Fin 5->ℕ:=fun r'=> (σ (Fin.castAdd 4 r')).val-r'.val
  let b:Fin 4->ℕ:=fun r=> (σ (Fin.natAdd 5 r)).val-r.val
  have c:
   (∀ r':Fin 5,r'.val<=(σ (Fin.castAdd 4 r')).val /\
    (σ (Fin.castAdd 4 r')).val<=r'.val+4 /\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.castAdd 4 r')) (Fin.castAdd 4 r')=D.f1.coeff (a r')) /\
   (∀ r:Fin 4,r.val<=(σ (Fin.natAdd 5 r)).val /\
    (σ (Fin.natAdd 5 r)).val<=r.val+5 /\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.natAdd 5 r)) (Fin.natAdd 5 r)=D.f0.coeff (b r)):=by
   constructor
   .intro r';have d:=g (Fin.castAdd 4 r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at d ⊢
    split_ifs at d ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl d
   .intro r;have d:=g (Fin.natAdd 5 r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at d ⊢
    split_ifs at d ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl d
  have aA:(∑ r:Fin 4,b r)+(∑ r':Fin 5,a r')=20:=by
   have au:=Equiv.sum_comp σ (fun k:Fin 9=> k.val)
   have ay: ∑ k:Fin (5+4),(σ k).val =
     (∑ r':Fin 5,(σ (Fin.castAdd 4 r')).val)+(∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val):=
    Fin.sum_univ_add (fun k:Fin (5+4)=> (σ k).val)
   have az: ∑ k:Fin (5+4),k.val =
     (∑ r':Fin 5,r'.val)+(∑ r:Fin 4,(5+r.val)):=by
    rw[Fin.sum_univ_add (fun k:Fin (5+4)=> k.val)];rfl
   have hG:(∑ r':Fin 5,a r')+(∑ r':Fin 5,r'.val) = ∑ r':Fin 5,(σ (Fin.castAdd 4 r')).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r' _
    have:=(c.1 r').1;dsimp[a];omega
   have hF:(∑ r:Fin 4,b r)+(∑ r:Fin 4,r.val) = ∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have:=(c.2 r).1;dsimp[b];omega
   have h5: ∑ r:Fin 4,(5+r.val)=20 + ∑ r:Fin 4,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin];simp
   omega
  have ao:(∏ j:Fin (5+4),Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j).natDegree <=
    (∑ r':Fin 5,(D.f1.coeff (a r')).natDegree)+(∑ r:Fin 4,(D.f0.coeff (b r)).natDegree):=by
   rw[Fin.prod_univ_add (f:=fun j:Fin (5+4)=> Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j)]
   refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
   .refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r' _;rw[(c.1 r').2.2]
   .refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(c.2 r).2.2]
  let n:Fin (5+4):=σ.symm ⟨8,by omega⟩
  have l:(σ n).val=8:=by simp[n]
  have ae:n=Fin.castAdd 4 ⟨4,by omega⟩\/n=Fin.natAdd 5 ⟨3,by omega⟩:=by
   generalize ar:n=k at l
   induction k using Fin.addCases with
   | left r'=>
     left;congr 1;ext;dsimp only
     have h2:=(c.1 r').2.1;rw[l] at h2;have:=r'.isLt;omega
   | right r=>
     right;congr 1;ext;dsimp only
     have h2:=(c.2 r).2.1;rw[l] at h2;have:=r.isLt;omega
  have z: ∀ r':Fin 5,D.f1.coeff (a r')≠0:=fun r'=> by
   rw[<- (c.1 r').2.2];exact g (Fin.castAdd 4 r')
  have s: ∀ r:Fin 4,D.f0.coeff (b r)≠0:=fun r=> by
   rw[<- (c.2 r).2.2];exact g (Fin.natAdd 5 r)
  rcases ae with hj8L | hj8R
  ·
   have v:a ⟨4,by omega⟩=4:=by
    show (σ (Fin.castAdd 4 ⟨4,by omega⟩)).val-4=4
    rw[<- hj8L,l]
   have ad:(D.f1.coeff (a ⟨4,by omega⟩)).natDegree=(D.gj 2).natDegree:=by
    have h4:D.f1.coeff 4=D.gj 2:=D.ukh 2
    rw[v,h4]
   have w:(∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),((D.f1.coeff (a r')).natDegree+(a r'+1)*wY)) <=
     4*(D.W_F+1):=by
    calc
     _ <= ∑ _r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.W_F+1):=
       Finset.sum_le_sum fun r' _=> y (a r') (z r')
     _=4*(D.W_F+1):=by simp
   have q:(∑ r:Fin 4,((D.f0.coeff (b r)).natDegree+b r*wY))<=4*D.W_F:=by
    calc
     _ <= ∑ _r:Fin 4,D.W_F:=Finset.sum_le_sum fun r _=> x (b r) (s r)
     _=4*D.W_F:=by simp
   rw[Finset.sum_add_distrib] at w q
   have aq: ∑ r':Fin 5,(D.f1.coeff (a r')).natDegree =
     (D.gj 2).natDegree + ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.f1.coeff (a r')).natDegree:=by
    rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),ad]
   have am: ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(a r'+1)*wY =
     ((∑ r':Fin 5,a r')-4+4)*wY:=by
    rw[<- Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
     Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have aj: ∑ r':Fin 5,a r'=4 + ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),a r':=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),v]
    congr 1;omega
   rw[<- Finset.sum_mul] at q
   have af:((∑ r':Fin 5,a r')-4+4)*wY+(∑ r:Fin 4,b r)*wY=20*wY:=by
    have av:4 <= ∑ r':Fin 5,a r':=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),v];omega
    rw[<- Nat.add_mul];congr 1;omega
   omega
  ·
   have o:b ⟨3,by omega⟩=5:=by
    show (σ (Fin.natAdd 5 ⟨3,by omega⟩)).val-3=5
    rw[<- hj8R,l]
   have an:(D.f0.coeff (b ⟨3,by omega⟩)).natDegree+1<=(D.gj 2).natDegree:=by
    rw[o];exact ac (by rw[<- o];exact s ⟨3,by omega⟩)
   have w:(∑ r':Fin 5,((D.f1.coeff (a r')).natDegree+(a r'+1)*wY))<=5*(D.W_F+1):=by
    calc
     _ <= ∑ _r':Fin 5,(D.W_F+1):=Finset.sum_le_sum fun r' _=> y (a r') (z r')
     _=5*(D.W_F+1):=by simp
   have q:(∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),((D.f0.coeff (b r)).natDegree+b r*wY)) <=
     3*D.W_F:=by
    calc
     _ <= ∑ _r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),D.W_F:=
       Finset.sum_le_sum fun r _=> x (b r) (s r)
     _=3*D.W_F:=by simp
   rw[Finset.sum_add_distrib] at w q
   have ap: ∑ r:Fin 4,(D.f0.coeff (b r)).natDegree =
     (D.f0.coeff (b ⟨3,by omega⟩)).natDegree +
      ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),(D.f0.coeff (b r)).natDegree:=by
    rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4))]
   have hsum_jr: ∑ r':Fin 5,(a r'+1)*wY=((∑ r':Fin 5,a r')+5)*wY:=by
    rw[<- Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    simp
   have al: ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),b r*wY =
     ((∑ r:Fin 4,b r)-5)*wY:=by
    rw[<- Finset.sum_mul]
    have aj: ∑ r:Fin 4,b r=5 + ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),b r:=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),o]
    congr 1;omega
   have af:((∑ r':Fin 5,a r')+5)*wY+((∑ r:Fin 4,b r)-5)*wY=20*wY:=by
    have aw:5 <= ∑ r:Fin 4,b r:=by
     rw[<- Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),o];omega
    rw[<- Nat.add_mul];congr 1;omega
   omega
lemma uABI:D.ResY.natDegree<=9*D.W_F-25*wY+5:=by
 have h1:=D.uAGZ;have h2:=D.uh3 2;have h5:=D.hWF_lo;omega
noncomputable def Bsh (y0:Fld)(j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Bj 0+C (y0^2)*D.Bj 1+C (y0^4)*D.Bj 2
 | 1=> D.Bj 1
 | _=> D.Bj 2
noncomputable def A0sh (y0:Fld)(j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Pj 0+C (y0^2)*D.Pj 1+C (y0^4)*D.Pj 2+C y0*D.Bsh y0 0
 | 1=> D.Pj 1+C y0*D.Bsh y0 1
 | _=> D.Pj 2+C y0*D.Bsh y0 2
noncomputable def A1sh (x0 y0:Fld)(j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Cj 0+C (y0^2)*D.Cj 1+C (y0^4)*D.Cj 2+C x0*D.Bsh y0 0
 | 1=> D.Cj 1+C x0*D.Bsh y0 1
 | _=> D.Cj 2+C x0*D.Bsh y0 2
lemma uwD (x0 y0:Fld):
  shiftBi x0 y0 D.f0 =
   ∑ j:Fin 3,(C (((D.A0sh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val) +
    C (((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val+1)):=by
 have f:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have b:(2:BiPoly Fld)=0:=CharTwo.two_eq_zero
 have e:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[f,map_pow];ring
 have c: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,e,add_comp,C_comp,X_comp]
 have a:(C (C y0)+X:BiPoly Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:BiPoly Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[b,map_pow,map_pow];ring
 have d:(C (C y0)+X:BiPoly Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:BiPoly Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[a]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[b,<- map_pow,<- map_pow];ring_nf
 rw[D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
  uwC,ukZ,shiftBi_C,uoE,shiftBi_X,c]
 simp only[A0sh,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[show (C (C y0)+X:BiPoly Fld)^3=(C (C y0)+X)*(C (C y0)+X)^2 by ring,
   show (C (C y0)+X:BiPoly Fld)^5=(C (C y0)+X)*(C (C y0)+X)^4 by ring,
   a,d]
 generalize C (((D.Pj 0).comp (C (x0^2)+X)).comp (X^2))=p0
 generalize C (((D.Pj 1).comp (C (x0^2)+X)).comp (X^2))=p1
 generalize C (((D.Pj 2).comp (C (x0^2)+X)).comp (X^2))=p2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
lemma u22 (x0 y0:Fld):
  shiftBi x0 y0 D.f1 =
   ∑ j:Fin 3,C (((D.A1sh x0 y0 j).comp (C (x0^2)+X)).comp (X^2) +
    X*((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val):=by
 have f:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have b:(2:BiPoly Fld)=0:=CharTwo.two_eq_zero
 have e:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[f,map_pow];ring
 have c: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,e,add_comp,C_comp,X_comp]
 have a:(C (C y0)+X:BiPoly Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:BiPoly Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[b,map_pow,map_pow];ring
 have d:(C (C y0)+X:BiPoly Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:BiPoly Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[a]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[b,<- map_pow,<- map_pow];ring_nf
 rw[D.umE,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[gj,Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
  uwC,ukZ,shiftBi_C,uoE,shiftBi_X,
  add_comp,mul_comp,X_comp,c,map_add,map_mul]
 simp only[A1sh,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[a,d]
 generalize C (((D.Cj 0).comp (C (x0^2)+X)).comp (X^2))=c0
 generalize C (((D.Cj 1).comp (C (x0^2)+X)).comp (X^2))=c1
 generalize C (((D.Cj 2).comp (C (x0^2)+X)).comp (X^2))=c2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
lemma upQ (i:Idx)(j:Fin 3):
  let b:Fld:=BinaryIRSProfile.domain i^2
  (X-C b)^(D.k i-j.val)∣D.A0sh (D.y i) j /\
  (X-C b)^(D.k i-j.val)∣D.A1sh (BinaryIRSProfile.domain i) (D.y i) j /\
  (X-C b)^(D.k i-1-j.val)∣D.Bsh (D.y i) j:=by
 intro b
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have ⟨hm0,hm1⟩:=D.unm i
 have c: ∀ a,((shiftBi x0 y0 D.f0).coeff (2*j.val)).coeff (2*a) =
   ((D.A0sh y0 j).comp (C b+X)).coeff a:=by
  intro a;rw[D.uwD x0 y0,udi,Finset.sum_eq_single j]
  .rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
   exact utY _ a
  .intro m _ hne
   have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
   have h2:2*j.val≠2*m.val+1:=by omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
  .intro h;exact absurd (Finset.mem_univ _) h
 have d: ∀ a,((shiftBi x0 y0 D.f0).coeff (2*j.val+1)).coeff (2*a) =
   ((D.Bsh y0 j).comp (C b+X)).coeff a:=by
  intro a;rw[D.uwD x0 y0,udi,Finset.sum_eq_single j]
  .rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
   exact utY _ a
  .intro m _ hne
   have h1:2*j.val+1≠2*m.val:=by omega
   have h2:2*j.val+1≠2*m.val+1:=by intro h;apply hne;ext;omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
  .intro h;exact absurd (Finset.mem_univ _) h
 have e: ∀ a,((shiftBi x0 y0 D.f1).coeff (2*j.val)).coeff (2*a) =
   ((D.A1sh x0 y0 j).comp (C b+X)).coeff a:=by
  intro a;rw[D.u22 x0 y0,udi,Finset.sum_eq_single j]
  .rw[coeff_C_mul_X_pow,if_pos rfl,u6U]
   have hm:(2*a) % 2=0:=by omega
   have f:(2*a)/2=a:=by omega
   simp only[hm,f,↓reduceIte]
   rfl
  .intro m _ hne
   have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
   rw[coeff_C_mul_X_pow,if_neg h1]
  .intro h;exact absurd (Finset.mem_univ _) h
 refine ⟨uum _ b _ fun a ha=> ?_,
     uum _ b _ fun a ha=> ?_,
     uum _ b _ fun a ha=> ?_⟩
 .rw[<- c a];exact hm0 (2*a) (2*j.val) (by omega)
 .rw[<- e a];exact hm1 (2*a) (2*j.val) (by omega)
 .rw[<- d a];exact hm0 (2*a) (2*j.val+1) (by omega)
lemma utB (i:Idx):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-5)∣D.gj 2:=by
 have ⟨_,hA1,hB⟩:=D.upQ i 2
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have b:D.gj 2=(D.A1sh x0 y0 2).comp (X^2)+(X-C x0)*(D.Bsh y0 2).comp (X^2):=by
  simp only[gj,A1sh,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,sub_eq_add_neg,CharTwo.neg_eq];have c:C x0*(D.Bj 2).comp (X^2)+C x0*(D.Bj 2).comp (X^2)=0:=CharTwo.add_self_eq_zero _;linear_combination -c
 rw[b];apply dvd_add
 .refine (pow_dvd_pow (X-C x0) (show 2*D.k i-5<=2*(D.k i-2) by omega)).trans ?_
  exact (u03 _ x0 _).mpr hA1
 .by_cases d:3<=D.k i
  .have a:2*D.k i-5=1+2*(D.k i-1-2):=by omega
   rw[a,pow_add,pow_one];exact mul_dvd_mul dvd_rfl ((u03 _ x0 _).mpr hB)
  .have:2*D.k i-5=0:=by omega
   rw[this,pow_zero];exact one_dvd _
lemma uABc (i:Idx)(h:i∈D.Az):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval D.P:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have c:D.P.eval x0=y0:=D.hagree i h;have ⟨_,hm1⟩:=D.unm i;apply uum _ x0 _
 have g:(D.f1.eval D.P).comp (C x0+X) =
   (shiftBi x0 y0 D.f1).eval (D.P.comp (C x0+X)-C y0):=by
  unfold shiftBi;rw[Polynomial.eval_comp,eval_add,eval_C,eval_X,add_sub_cancel];exact (Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C x0+X)) (x:=D.P) (p:=D.f1)).symm
 rw[g]
 have a:X∣(D.P.comp (C x0+X)-C y0):=by
  rw[X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,
   coeff_C_zero,c,sub_self]
 set Q:=D.P.comp (C x0+X)-C y0
 have b:X^(2*D.k i-1)∣(shiftBi x0 y0 D.f1).eval Q:=by
  rw[eval_eq_sum_range];apply Finset.dvd_sum;intro j _
  have e:X^(2*D.k i-1-j)∣(shiftBi x0 y0 D.f1).coeff j:=by
   simpa only [one_mul] using (u6K x0 y0 D.f1 (2*D.k i-1)).mp hm1 j
  have d:X^j∣Q^j:=pow_dvd_pow_of_dvd a j
  exact (pow_dvd_pow X (show 2*D.k i-1<=(2*D.k i-1-j)+j by omega)).trans
   (by rw[pow_add];exact mul_dvd_mul e d)
 exact X_pow_dvd_iff.mp b
def u05 (k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 1 else if k=2 then 11 else 29+18*(k-3)
def uABp (k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 4 else if k=2 then 16 else 34+18*(k-3)
lemma uC8f (i:Idx)(uBonus:ℕ)(hu:uBonus<=1)(v: ∀ j:Fin 3,(X-C (BinaryIRSProfile.domain i^2))^(D.k i-(1-uBonus)-j.val)∣D.Bsh (D.y i) j):
  (X-C (BinaryIRSProfile.domain i))^(if uBonus=0 then u05 (D.k i) else uABp (D.k i))∣D.ResY:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 set k:=D.k i
 by_cases ai:k=0
 .simp[ai,u05,uABp]
 have ak:Polynomial.resultant (shiftBi x0 y0 D.f0) (shiftBi x0 y0 D.f1) 5 4 =
   D.ResY.comp (C x0+X):=
  u8a x0 y0 D.f0 D.f1 5 4 D.uj0 (le_of_eq D.uhq)
 suffices hX:X^(if uBonus=0 then u05 k else uABp k) ∣
   Polynomial.resultant (shiftBi x0 y0 D.f0) (shiftBi x0 y0 D.f1) 5 4 by
  rw[ak] at hX
  exact uum D.ResY x0 _ (X_pow_dvd_iff.mp hX)
 by_cases aj:k=1
 ·
  have h1:ug0 5 (1+uBonus) 4 (1+uBonus)=if uBonus=0 then 1 else 4:=by
   rcases (show uBonus=0\/uBonus=1 by omega) with rfl | rfl<;>decide
  have aF:biMultGE x0 y0 D.f0 (1+uBonus):=by
   intro a b hab
   rw[D.uwD x0 y0,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
   have hA:(if b=2*j.val then ((D.A0sh y0 j).comp (C t0+X)).comp (X^2) else 0).coeff a=0:=by
    split_ifs with hb
    .by_cases ha:a % 2=0
     .rw[show a=2*(a/2) by omega,utY]
      exact u5V _ t0 _ (D.upQ i j).1 (a/2) (by omega)
     .rw[show a=2*(a/2)+1 by omega,uvd]
    .simp
   have hB:(if b=2*j.val+1 then ((D.Bsh y0 j).comp (C t0+X)).comp (X^2) else 0).coeff a=0:=by
    split_ifs with hb
    .by_cases ha:a % 2=0
     .rw[show a=2*(a/2) by omega,utY]
      exact u5V _ t0 _ (v j) (a/2) (by omega)
     .rw[show a=2*(a/2)+1 by omega,uvd]
    .simp
   rw[hA,hB,add_zero]
  have aG:biMultGE x0 y0 D.f1 (1+uBonus):=by
   intro a b hab
   rw[D.u22 x0 y0,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_C_mul_X_pow]
   split_ifs with hb
   .rw[u6U]
    split_ifs with ha
    .exact u5V _ t0 _ (D.upQ i j).2.1 (a/2) (by omega)
    .exact u5V _ t0 _ (v j) (a/2) (by omega)
   .simp
  have s:=uAHM x0 y0 D.f0 D.f1 5 (1+uBonus) 4 (1+uBonus)
   aF aG D.uj0 (le_of_eq D.uhq)
  rw[h1] at s
  simpa [aj,u05,uABp] using s
 ·
  have aK:2<=k:=by omega
  let f:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.A0sh y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let g:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.Bsh y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let d:BiPoly Fld:=
   ∑ j:Fin 3,C (((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let c:BiPoly Fld:=d+C X*g
  have av:shiftBi x0 y0 D.f0=f.comp (X^2)+X*g.comp (X^2):=by
   rw[D.uwD x0 y0]
   simp only[f,g,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,zero_add]
   ring
  have ad:shiftBi x0 y0 D.f1=c.comp (X^2):=by
   rw[D.u22 x0 y0]
   simp only[c,d,g,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,map_add,map_mul]
   ring
  have ae:f.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have af:g.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have ab:d.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have w:c.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ab ((natDegree_C_mul_le _ _).trans af))
  let Ψ:BiPoly Fld:=C (X^2)*f^2+X*d^2
  have aq:c+C X*g=d:=by
   dsimp only[c]
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ao:X^4*Polynomial.resultant (shiftBi x0 y0 D.f0) (shiftBi x0 y0 D.f1) 5 4 =
    Polynomial.resultant Ψ c 5 2:=by
   have al:c.coeff 2≠0:=by
    have h2:c.coeff 2=(D.gj 2).comp (C x0+X):=by
     have h:=congrArg (fun p:BiPoly Fld=> p.coeff 4) ad
     have hL:(shiftBi x0 y0 D.f1).coeff 4=(D.gj 2).comp (C x0+X):=by
      rw[D.u22 x0 y0,udi,Finset.sum_eq_single (2:Fin 3)]
      .simp only[coeff_C_mul_X_pow,Fin.val_two,↓reduceIte]
       have aC:(2:Fld[X])=0:=CharTwo.two_eq_zero
       have az:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
        calc
         (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
         _=C (x0^2)+X^2:=by rw[aC,map_pow];ring
       have au: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
        rw[comp_assoc,comp_assoc,pow_comp,X_comp,az,add_comp,C_comp,X_comp]
       simp only[gj,A1sh,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,X_comp,au,t0]
       ring
      .intro j _ hne;have:4≠2*j.val:=by have:=j.isLt;intro he;apply hne;ext;omega
       rw[coeff_C_mul_X_pow,if_neg this]
      .intro h;exact absurd (Finset.mem_univ _) h
     rw[hL] at h
     have hR:(c.comp (X^2)).coeff 4=c.coeff 2:=utY c 2
     rw[hR] at h;exact h.symm
    rw[h2];intro h0;apply D.ucc
    have hb:=congrArg (fun p:Fld[X]=> p.comp (X-C x0)) h0
    simp only[comp_assoc,add_comp,X_comp,C_comp,add_sub_cancel,comp_X,zero_comp] at hb
    exact hb
   haveI:CharP (RatFunc Fld) 2:=
    charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
   rw[av,ad]
   exact uDHX (algebraMap Fld[X] (RatFunc Fld))
    (IsFractionRing.injective Fld[X] (RatFunc Fld)) f g d c Ψ ae af w al aq rfl
  have ap: ∀ r,X^(4*k+2-2*r)∣Ψ.coeff r:=by
   intro r
   have aB:(2:BiPoly Fld)=0:=CharTwo.two_eq_zero
   have aa: ∀ (p:BiPoly Fld),p.natDegree<=2 ->
     p^2 = ∑ j:Fin 3,C ((p.coeff j.val)^2)*X^(2*j.val):=by
    intro p hp
    have ay:p=C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2:=by
     ext m;cases m with
     | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
     | succ m'=> cases m' with
      | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
      | succ m''=> cases m'' with
       | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
       | succ m'''=>
         rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
         simp[coeff_C,coeff_X,coeff_X_pow]
    rw[Fin.sum_univ_three]
    conv_lhs=> rw[ay]
    simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,map_pow]
    calc
     (C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2)^2
      = C (p.coeff 0)^2+C (p.coeff 1)^2*X^2+C (p.coeff 2)^2*X^4 +
       2*(C (p.coeff 0)*C (p.coeff 1)*X+C (p.coeff 0)*C (p.coeff 2)*X^2 +
          C (p.coeff 1)*C (p.coeff 2)*X^3):=by ring
     _=C (p.coeff 0)^2+C (p.coeff 1)^2*X^2+C (p.coeff 2)^2*X^4:=by rw[aB];ring
   have an: ∀ j:Fin 3,f.coeff j.val=((D.A0sh y0 j).comp (C t0+X)).comp (X^2):=by
    intro j;dsimp only[f];rw[udi,Finset.sum_eq_single j]
    .simp[coeff_C_mul_X_pow]
    .intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
    .intro h;exact absurd (Finset.mem_univ _) h
   have am: ∀ j:Fin 3,d.coeff j.val=((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
    intro j;dsimp only[d];rw[udi,Finset.sum_eq_single j]
    .simp[coeff_C_mul_X_pow]
    .intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
    .intro h;exact absurd (Finset.mem_univ _) h
   dsimp only[Ψ]
   rw[aa f ae,aa d ab,coeff_add,coeff_C_mul,udi,Finset.mul_sum]
   apply dvd_add
   .apply Finset.dvd_sum;intro j _
    rw[coeff_C_mul_X_pow]
    split_ifs with hr
    .subst hr
     have s:=(D.upQ i j).1
     have e:X^(k-j.val)∣(D.A0sh y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ s)
     have o:X^(2*(k-j.val))∣((D.A0sh y0 j).comp (C t0+X)).comp (X^2):=by
      rcases e with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
     have z:X^(4*(k-j.val))∣(((D.A0sh y0 j).comp (C t0+X)).comp (X^2))^2:=by
      rw[show 4*(k-j.val)=2*(k-j.val)*2 by ring,pow_mul]
      exact pow_dvd_pow_of_dvd o 2
     rw[an j]
     exact (pow_dvd_pow X (show 4*k+2-2*(2*j.val)<=2+4*(k-j.val) by omega)).trans
      (by rw[pow_add];exact mul_dvd_mul dvd_rfl z)
    .rw[mul_zero];exact dvd_zero _
   .cases r with
    | zero=> simp
    | succ r'=>
      rw[coeff_X_mul,udi]
      apply Finset.dvd_sum;intro j _
      rw[coeff_C_mul_X_pow]
      split_ifs with hr
      .subst hr
       have s:=(D.upQ i j).2.1
       have e:X^(k-j.val)∣(D.A1sh x0 y0 j).comp (C t0+X):=
        X_pow_dvd_iff.mpr (u5V _ t0 _ s)
       have o:X^(2*(k-j.val))∣((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
        rcases e with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
        rw[hq,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
       have z:X^(4*(k-j.val))∣(((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2))^2:=by
        rw[show 4*(k-j.val)=2*(k-j.val)*2 by ring,pow_mul]
        exact pow_dvd_pow_of_dvd o 2
       rw[am j]
       exact (pow_dvd_pow X (show 4*k+2-2*(2*j.val+1)<=4*(k-j.val) by omega)).trans z
      .exact dvd_zero _
  have ar: ∀ r,X^(2*k-1+uBonus-2*r)∣c.coeff r:=by
   intro r
   by_cases aH:r<3
   .let j:Fin 3:=⟨r,aH⟩
    have aD:c.coeff r=((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2) +
      X*((D.Bsh y0 j).comp (C t0+X)).comp (X^2):=by
     dsimp only[c,d,g];rw[coeff_add,coeff_C_mul,udi,udi,
      Finset.sum_eq_single j,Finset.sum_eq_single j]
     .simp[coeff_C_mul_X_pow,j]
     .intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
     .intro h;exact absurd (Finset.mem_univ _) h
     .intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
     .intro h;exact absurd (Finset.mem_univ _) h
    rw[aD]
    apply dvd_add
    .have e:X^(k-r)∣(D.A1sh x0 y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ (D.upQ i j).2.1)
     have o:X^(2*(k-r))∣((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
      rcases e with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
     exact (pow_dvd_pow X (show 2*k-1+uBonus-2*r<=2*(k-r) by omega)).trans o
    .have e:X^(k-(1-uBonus)-r)∣(D.Bsh y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ (v j))
     have o:X^(2*(k-(1-uBonus)-r))∣((D.Bsh y0 j).comp (C t0+X)).comp (X^2):=by
      rcases e with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<- pow_mul,mul_comm]
     exact (pow_dvd_pow X (show 2*k-1+uBonus-2*r<=1+2*(k-(1-uBonus)-r) by omega)).trans
      (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl o)
   .rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt w (by omega))];exact dvd_zero _
  have aw:Ψ.natDegree<=5:=by
   refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))) ?_)
   have aL:(X:BiPoly Fld).natDegree<=1:=natDegree_X_le
   have aJ:(d^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
  have ac:=uAWO (X:Fld[X]) Ψ c 5 (4*k+2) 2 (2*k-1+uBonus) 2
   aw w ap ar
  rw[<- ao] at ac
  have aI:((u3n 5 (4*k+2) 2 (2*k-1+uBonus) 2).take (5*2)).sum<=20:=by
   have ax: ∀ x∈u3n 5 (4*k+2) 2 (2*k-1+uBonus) 2,x<=2:=by
    intro x e
    unfold u3n at e
    have ah:=(List.mergeSort_perm _ (fun a b:ℕ=> decide (a>=b))).mem_iff.mp e
    simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at ah
    rcases ah with ⟨i',_,_,rfl⟩ | ⟨j',_,_,rfl⟩<;>unfold stepGain<;>omega
   have aA: ∀ (l:List ℕ) (n:ℕ),(∀ x∈l,x<=2)->(l.take n).sum<=2*n:=by
    intro l;induction l with
    | nil=> intro n _;simp
    | cons a t ih=>
      intro n h
      cases n with
      | zero=> simp
      | succ n'=>
        simp only[List.take_succ_cons,List.sum_cons]
        have ha:=h a (by simp)
        have ht:=ih n' (fun y hy=> h y (by simp[hy]))
        omega
   exact aA _ 10 ax
  have aE:4+(if uBonus=0 then u05 k else uABp k) <=
    uk7 5 (4*k+2) 2 (2*k-1+uBonus) 2:=by
   unfold uk7
   simp only[show (5:ℕ)≠0 by omega,show (2:ℕ)≠0 by omega,↓reduceIte]
   rcases (show uBonus=0\/uBonus=1 by omega) with rfl | rfl <;>
    (simp only[u05,uABp,ai,aj,↓reduceIte];split_ifs<;>omega)
  have ag:=(pow_dvd_pow (X:Fld[X]) aE).trans ac
  rw[pow_add] at ag
  exact (mul_dvd_mul_iff_left (pow_ne_zero 4 X_ne_zero)).mp ag
end
section
lemma uAkS (i:Idx):
  (X-C (BinaryIRSProfile.domain i))^u05 (D.k i)∣D.ResY:=by
 simpa using D.uC8f i 0 (by omega) fun j=> (D.upQ i j).2.2
noncomputable def n0 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=0).card
noncomputable def n1 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=1).card
noncomputable def n2 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=2).card
noncomputable def n3 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> 3<=D.k i).card
noncomputable def nt (D:ubN):ℕ:=∑ i:Idx,(D.k i-3)
noncomputable def a0 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=0).card
noncomputable def a1 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=1).card
noncomputable def a2 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=2).card
noncomputable def a3 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> 3<=D.k i).card
attribute [irreducible] n0 n1 n2 n3 nt a0 a1 a2 a3
end
section
lemma n_sum_eq_N:D.n0+D.n1+D.n2+D.n3=N:=by
 have a: ∀ S:Finset Idx,
   (S.filter fun i=> D.k i=0).card+(S.filter fun i=> D.k i=1).card +
   (S.filter fun i=> D.k i=2).card+(S.filter fun i=> 3<=D.k i).card=S.card:=by
  intro S
  have h1: ∑ _i∈S,(1:ℕ) =
    (∑ i∈S,if D.k i=0 then 1 else 0)+(∑ i∈S,if D.k i=1 then 1 else 0) +
    (∑ i∈S,if D.k i=2 then 1 else 0)+(∑ i∈S,if 3<=D.k i then 1 else 0):=by
   rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  simp only[Finset.sum_const,smul_eq_mul,mul_one,<- Finset.card_filter] at h1;exact h1.symm
 unfold n0 n1 n2 n3;exact (a Finset.univ).trans BinaryIRSProfile.card_index
lemma u9z:D.a0+D.a1+D.a2+D.a3=D.Az.card:=by
 have h1: ∑ i∈D.Az,(1:ℕ) =
   (∑ i∈D.Az,if D.k i=0 then 1 else 0)+(∑ i∈D.Az,if D.k i=1 then 1 else 0) +
   (∑ i∈D.Az,if D.k i=2 then 1 else 0)+(∑ i∈D.Az,if 3<=D.k i then 1 else 0):=by
  rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
 simp only[Finset.sum_const,smul_eq_mul,mul_one,<- Finset.card_filter] at h1;unfold a0 a1 a2 a3;exact h1.symm
lemma a_le_n:D.a0<=D.n0/\D.a1<=D.n1/\D.a2<=D.n2/\D.a3<=D.n3:=by
 unfold a0 a1 a2 a3 n0 n1 n2 n3
 refine ⟨Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))⟩
lemma uAZT:D.a1+3*D.a2+5*D.a3<=D.W_F-wY+1:=by
 have b:D.a1+3*D.a2+5*D.a3 <= ∑ i∈D.Az,(2*D.k i-1):=by
  have a:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3<=D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib];simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one];unfold a1 a2 a3;ring
  rw[a];apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 exact b.trans ((utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.f1.eval D.P) D.u0K _ D.uABc).trans D.uAGb)
lemma uA9K:D.n3+2*D.nt<=D.W_F+1-5*wY:=by
 have c:D.n3+2*D.nt = ∑ i:Idx,(2*D.k i-5):=by
  have a: ∀ S:Finset Idx,
    (S.filter fun i=> 3<=D.k i).card+2 * ∑ i∈S,(D.k i-3) = ∑ i∈S,(2*D.k i-5):=by
   intro S
   have b:(S.filter fun i=> 3<=D.k i).card+2 * ∑ i∈S,(D.k i-3) =
     ∑ i∈S,((if 3<=D.k i then 1 else 0)+2*(D.k i-3)):=by
    rw[Finset.sum_add_distrib,<- Finset.mul_sum];simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   rw[b];apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  unfold n3 nt;exact a Finset.univ
 rw[c]
 exact (utE Finset.univ BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.gj 2) D.ucc _ (fun i _=> D.utB i)).trans (D.uh3 2)
end
section
noncomputable def coeffMat:Matrix (Fin 3) (Fin 3) Fld[X]:=
 Matrix.of fun j c=> match c.val with | 0=> D.Pj j | 1=> D.Cj j | _=> D.Bj j
noncomputable def detM:Fld[X]:=D.coeffMat.det
end
section
lemma uDzD:2*D.detM.natDegree<=3*D.W_F-8*wY+1:=by
 have i:D.detM =
   D.Pj 0*D.Cj 1*D.Bj 2+D.Cj 0*D.Bj 1*D.Pj 2+D.Bj 0*D.Pj 1*D.Cj 2 +
   D.Pj 2*D.Cj 1*D.Bj 0+D.Cj 2*D.Bj 1*D.Pj 0+D.Bj 2*D.Pj 1*D.Cj 0:=by
  unfold detM coeffMat;rw[Matrix.det_fin_three]
  simp only[Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring
 have h5:=D.hWF_lo
 have c: ∀ (j0 j1 j2:Fin 3),j0.val+j1.val+j2.val=3 ->
   2*(D.Pj j0*D.Cj j1*D.Bj j2).natDegree<=3*D.W_F-8*wY+1:=by
  intro j0 j1 j2 hsum
  have v:=D.ulA j0
  have t:=D.uu1 j1
  have j:=D.utJ j2
  have r:(D.Pj j0*D.Cj j1*D.Bj j2).natDegree<=(D.Pj j0).natDegree+(D.Cj j1).natDegree+(D.Bj j2).natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have o:=j0.isLt;have p:=j1.isLt;have q:=j2.isLt
  have k:2*j0.val*wY+(2*j1.val+1)*wY+(2*j2.val+1)*wY=8*wY:=by
   have h8:2*j0.val+(2*j1.val+1)+(2*j2.val+1)=8:=by omega
   calc
    2*j0.val*wY+(2*j1.val+1)*wY+(2*j2.val+1)*wY
     = (2*j0.val+(2*j1.val+1)+(2*j2.val+1))*wY:=by ring
    _=8*wY:=by rw[h8]
  have l:2*j0.val*wY<=D.W_F:=by
   have h4:2*j0.val*wY<=4*wY:=Nat.mul_le_mul_right wY (by omega)
   have s:1<=wY:=by norm_num[wY]
   omega
  have m:(2*j1.val+1)*wY<=D.W_F+1:=
   (Nat.mul_le_mul_right wY (show 2*j1.val+1<=5 by omega)).trans h5
  by_cases f:D.Bj j2=0
  .simp[f]
  .have n:(2*j2.val+1)*wY<=D.W_F:=by
    have g:(D.Bj j2).coeff (D.Bj j2).natDegree≠0:=leadingCoeff_ne_zero.mpr f
    rw[coeff_Bj] at g
    obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero g
    split_ifs at he with hc'
    .have h:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
     rcases hc' with ⟨h1,h2,h3,h4⟩
     rw[h1,h2,h3,h4] at h
     simp only[zero_mul,zero_add] at h
     have:1*wY+2*j2.val*wY=(2*j2.val+1)*wY:=by ring
     omega
    .exact absurd rfl he
   omega
 rw[i]
 have d: ∀ a b:Fld[X],2*a.natDegree<=3*D.W_F-8*wY+1 ->
   2*b.natDegree<=3*D.W_F-8*wY+1->2*(a+b).natDegree<=3*D.W_F-8*wY+1:=fun a b ha j=> by
  have:=natDegree_add_le a b;omega
 apply d;apply d;apply d;apply d;apply d
 .exact c 0 1 2 rfl
 .rw[show D.Cj 0*D.Bj 1*D.Pj 2=D.Pj 2*D.Cj 0*D.Bj 1 by ring];exact c 2 0 1 rfl
 .rw[show D.Bj 0*D.Pj 1*D.Cj 2=D.Pj 1*D.Cj 2*D.Bj 0 by ring];exact c 1 2 0 rfl
 .exact c 2 1 0 rfl
 .rw[show D.Cj 2*D.Bj 1*D.Pj 0=D.Pj 0*D.Cj 2*D.Bj 1 by ring];exact c 0 2 1 rfl
 .rw[show D.Bj 2*D.Pj 1*D.Cj 0=D.Pj 1*D.Cj 0*D.Bj 2 by ring];exact c 1 0 2 rfl
def detOrd (k:ℕ):ℕ:=
 if k<=1 then 0 else if k=2 then 2 else 5+3*(k-3)
end
section
lemma uC8g (i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^detOrd (D.k i)∣D.detM:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 have e:D.detM =
   D.A0sh y0 0*D.A1sh x0 y0 1*D.Bsh y0 2+D.A1sh x0 y0 0*D.Bsh y0 1*D.A0sh y0 2 +
   D.Bsh y0 0*D.A0sh y0 1*D.A1sh x0 y0 2+D.A0sh y0 2*D.A1sh x0 y0 1*D.Bsh y0 0 +
   D.A1sh x0 y0 2*D.Bsh y0 1*D.A0sh y0 0+D.Bsh y0 2*D.A0sh y0 1*D.A1sh x0 y0 0:=by
  let L:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun r c=>
    match r.val,c.val with
    | 0,0=> 1 | 0,1=> C (y0^2) | 0,2=> C (y0^4)
    | 1,1=> 1 | 2,2=> 1 | _,_=> 0
  let R:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun r c=>
    match r.val,c.val with
    | 0,0=> 1 | 1,1=> 1 | 2,0=> C y0 | 2,1=> C x0 | 2,2=> 1 | _,_=> 0
  let d:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun j c=>
    match c.val with
    | 0=> D.Pj j+C y0*D.Bj j
    | 1=> D.Cj j+C x0*D.Bj j
    | _=> D.Bj j
  let b:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun j c=> match c.val with | 0=> D.A0sh y0 j | 1=> D.A1sh x0 y0 j | _=> D.Bsh y0 j
  have m:d=D.coeffMat*R:=by
   ext j c;rw[Matrix.mul_apply,Fin.sum_univ_three]
   fin_cases c <;>
    (simp only[d,R,coeffMat,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
     mul_one,mul_zero,add_zero,zero_add];try ring)
  have l:b=L*d:=by
   ext j c;rw[Matrix.mul_apply,Fin.sum_univ_three]
   fin_cases j<;>fin_cases c <;>
    (simp only[b,L,d,A0sh,A1sh,Bsh,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
     mul_one,mul_zero,add_zero,zero_add,one_mul,zero_mul];try ring)
  have g:L.det=1:=by
   rw[Matrix.det_fin_three];simp only[L,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two];ring
  have h:R.det=1:=by
   rw[Matrix.det_fin_three];simp only[R,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two];ring
  have f:D.detM=b.det:=by
   rw[l,m,Matrix.det_mul,Matrix.det_mul,g,h,one_mul,mul_one];rfl
  rw[f,Matrix.det_fin_three];simp only[b,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq];ring
 rw[e]
 have a: ∀ (j0 j1 j2:Fin 3),j0.val+j1.val+j2.val=3 ->
   (X-C t0)^detOrd (D.k i)∣D.A0sh y0 j0*D.A1sh x0 y0 j1*D.Bsh y0 j2:=by
  intro j0 j1 j2 hsum;have h0:=(D.upQ i j0).1;have h1:=(D.upQ i j1).2.1;have h2:=(D.upQ i j2).2.2
  have n:detOrd (D.k i)<=(D.k i-j0.val)+(D.k i-j1.val)+(D.k i-1-j2.val):=by
   unfold detOrd;split_ifs<;>omega
  exact (pow_dvd_pow (X-C t0) n).trans (by rw[pow_add,pow_add];exact mul_dvd_mul (mul_dvd_mul h0 h1) h2)
 apply dvd_add;apply dvd_add;apply dvd_add;apply dvd_add;apply dvd_add
 .exact a 0 1 2 rfl
 .rw[show D.A1sh x0 y0 0*D.Bsh y0 1*D.A0sh y0 2=D.A0sh y0 2*D.A1sh x0 y0 0*D.Bsh y0 1 by ring]
  exact a 2 0 1 rfl
 .rw[show D.Bsh y0 0*D.A0sh y0 1*D.A1sh x0 y0 2=D.A0sh y0 1*D.A1sh x0 y0 2*D.Bsh y0 0 by ring]
  exact a 1 2 0 rfl
 .exact a 2 1 0 rfl
 .rw[show D.A1sh x0 y0 2*D.Bsh y0 1*D.A0sh y0 0=D.A0sh y0 0*D.A1sh x0 y0 2*D.Bsh y0 1 by ring]
  exact a 0 2 1 rfl
 .rw[show D.Bsh y0 2*D.A0sh y0 1*D.A1sh x0 y0 0=D.A0sh y0 1*D.A1sh x0 y0 0*D.Bsh y0 2 by ring]
  exact a 1 0 2 rfl
end
section
lemma uCBc (a:D.detM=0):
  ∃ p c b:Fld[X],
   (p≠0\/c≠0\/b≠0) /\
   (∀ d:Fld[X],d∣p→d∣c→d∣b->IsUnit d) /\
   (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0):=by
 obtain ⟨p0,c0,b0,hne0,hsyzM⟩:=uCBm
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (fun x=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors Fld[X]) x
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩)
  D.coeffMat a
 have e: ∀ j:Fin 3,p0*D.Pj j+c0*D.Cj j+b0*D.Bj j=0:=fun j=> by
  simpa [coeffMat] using hsyzM j
 obtain ⟨g,p,c,b,hg_ne,hp,hc,hb,hne,hcop⟩:=uBht hne0
 refine ⟨p,c,b,hne,hcop,fun j=> ?_⟩
 apply mul_left_cancel₀ hg_ne
 rw[mul_zero]
 calc
  g*(p*D.Pj j+c*D.Cj j+b*D.Bj j)
   = (g*p)*D.Pj j+(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
  _=p0*D.Pj j+c0*D.Cj j+b0*D.Bj j:=by rw[<- hp,<- hc,<- hb]
  _=0:=e j
end
end ubN
namespace ubN
variable (D:ubN)
end ubN
def EscapeUZero (D:ubN):Prop:=
 ∃ p c b:Fld[X],
  p≠0/\(∀ d:Fld[X],d∣p→d∣c→d∣b->IsUnit d) /\
  (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) /\
  p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
structure ubh (D:ubN) where
 p:Fld[X]
 c:Fld[X]
 b:Fld[X]
 hp:p≠0
 hcop: ∀ d:Fld[X],d∣p→d∣c→d∣b->IsUnit d
 hsyz: ∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0
 hUP_ne:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)≠0
namespace ubh
variable {D:ubN}(S:ubh D)
noncomputable def R:Fld[X]:=S.b.comp (X^2)+X*S.c.comp (X^2)
noncomputable def q:Fld[X]:=S.b^2+X*S.c^2
noncomputable def UP:Fld[X]:=S.p.comp (X^2)*D.P+S.R
lemma UP_eq:S.UP=S.p.comp (X^2)*D.P+S.b.comp (X^2)+X*S.c.comp (X^2):=by unfold UP R;ring
lemma UP_ne_zero:S.UP≠0:=by rw[S.UP_eq];exact S.hUP_ne
lemma uABh:S.q.comp (X^2)=S.R^2:=by
 unfold q R
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 rw[add_comp,pow_comp,mul_comp,X_comp,pow_comp]
 calc
  S.b.comp (X^2)^2+X^2*S.c.comp (X^2)^2
   = S.b.comp (X^2)^2+2*S.b.comp (X^2)*(X*S.c.comp (X^2))+(X*S.c.comp (X^2))^2:=by
    rw[h2];ring
  _=(S.b.comp (X^2)+X*S.c.comp (X^2))^2:=by ring
lemma uCZF:S.UP.natDegree<=max (2*S.p.natDegree+wY) S.R.natDegree:=by
 unfold UP;refine (natDegree_add_le _ _).trans (max_le_max ?_ le_rfl);refine natDegree_mul_le.trans ?_;rw[ujX];have:=D.hPdeg;omega
lemma minorExists (a b:Fin 3):
  ∃ M:Fld[X],
   S.p*M=D.Cj a*D.Bj b+D.Cj b*D.Bj a /\
   S.c*M=D.Pj a*D.Bj b+D.Pj b*D.Bj a /\
   S.b*M=D.Pj a*D.Cj b+D.Pj b*D.Cj a:=by
 have h:=S.hsyz a
 have i:=S.hsyz b
 set N:Fld[X]:=D.Cj a*D.Bj b+D.Cj b*D.Bj a
 have k:S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a)=S.c*N:=by
  have h1:=congrArg (· * D.Bj b) h
  have h2:=congrArg (· * D.Bj a) i
  have e:=congrArg₂ (· + ·) h1 h2
  simp only[zero_mul,add_zero] at e
  have g:=CharTwo.add_self_eq_zero (S.b*D.Bj a*D.Bj b)
  have f:=CharTwo.add_self_eq_zero (S.c*N)
  dsimp[N] at f ⊢
  have d:=congrArg (·+S.c*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) e
  rw[zero_add] at d
  linear_combination d - g-f
 have j:S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a)=S.b*N:=by
  have h1:=congrArg (· * D.Cj b) h
  have h2:=congrArg (· * D.Cj a) i
  have e:=congrArg₂ (· + ·) h1 h2
  simp only[zero_mul,add_zero] at e
  have g:=CharTwo.add_self_eq_zero (S.c*D.Cj a*D.Cj b)
  have f:=CharTwo.add_self_eq_zero (S.b*N)
  dsimp[N] at f ⊢
  have d:=congrArg (·+S.b*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) e
  rw[zero_add] at d
  linear_combination d - g-f
 have l:S.p∣N:=uB7p S.hp S.hcop k j
 rcases l with ⟨M,hM⟩
 refine ⟨M,hM.symm,?_,?_⟩
 .apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.c*M)=S.c*(S.p*M):=by ring
   _=S.c*N:=by rw[<- hM]
   _=S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a):=k.symm
 .apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.b*M)=S.b*(S.p*M):=by ring
   _=S.b*N:=by rw[<- hM]
   _=S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a):=j.symm
noncomputable def M21:Fld[X]:=Classical.choose (S.minorExists 2 1)
noncomputable def M20:Fld[X]:=Classical.choose (S.minorExists 2 0)
noncomputable def M10:Fld[X]:=Classical.choose (S.minorExists 1 0)
lemma u2d:S.p*S.M21=D.Cj 2*D.Bj 1+D.Cj 1*D.Bj 2:=(Classical.choose_spec (S.minorExists 2 1)).1
lemma uASL:S.c*S.M21=D.Pj 2*D.Bj 1+D.Pj 1*D.Bj 2:=(Classical.choose_spec (S.minorExists 2 1)).2.1
lemma uAR9:S.b*S.M21=D.Pj 2*D.Cj 1+D.Pj 1*D.Cj 2:=(Classical.choose_spec (S.minorExists 2 1)).2.2
lemma u5B:S.p*S.M20=D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2:=(Classical.choose_spec (S.minorExists 2 0)).1
lemma uAaD:S.c*S.M20=D.Pj 2*D.Bj 0+D.Pj 0*D.Bj 2:=(Classical.choose_spec (S.minorExists 2 0)).2.1
lemma uAZu:S.b*S.M20=D.Pj 2*D.Cj 0+D.Pj 0*D.Cj 2:=(Classical.choose_spec (S.minorExists 2 0)).2.2
lemma u5A:S.p*S.M10=D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1:=(Classical.choose_spec (S.minorExists 1 0)).1
lemma uASK:S.c*S.M10=D.Pj 1*D.Bj 0+D.Pj 0*D.Bj 1:=(Classical.choose_spec (S.minorExists 1 0)).2.1
lemma uAR8:S.b*S.M10=D.Pj 1*D.Cj 0+D.Pj 0*D.Cj 1:=(Classical.choose_spec (S.minorExists 1 0)).2.2
lemma uDzG:2*(S.p*S.M21).natDegree<=2*D.W_F-8*wY+1:=by
 rw[S.u2d];have g:=D.uu1 2;have d:=D.utJ 1
 have f:=D.uu1 1;have e:=D.utJ 2
 have h5:=D.hWF_lo;have j:=D.hwY_pos
 have h:2*(D.Cj 2*D.Bj 1).natDegree<=2*D.W_F-8*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 1);omega
 have i:2*(D.Cj 1*D.Bj 2).natDegree<=2*D.W_F-8*wY+1:=by
  by_cases a:D.Bj 2=0
  .simp[a]
  .have b:=D.uATV a
   have:=natDegree_mul_le (p:=D.Cj 1) (q:=D.Bj 2);omega
 have c:=natDegree_add_le (D.Cj 2*D.Bj 1) (D.Cj 1*D.Bj 2);omega
lemma uDzF:2*(S.p*S.M20).natDegree<=2*D.W_F-6*wY+1:=by
 rw[S.u5B];have g:=D.uu1 2;have d:=D.utJ 0
 have f:=D.uu1 0;have e:=D.utJ 2
 have h5:=D.hWF_lo;have j:=D.hwY_pos
 have h:2*(D.Cj 2*D.Bj 0).natDegree<=2*D.W_F-6*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 0);omega
 have i:2*(D.Cj 0*D.Bj 2).natDegree<=2*D.W_F-6*wY+1:=by
  by_cases a:D.Bj 2=0
  .simp[a]
  .have b:=D.uATV a
   have:=natDegree_mul_le (p:=D.Cj 0) (q:=D.Bj 2);omega
 have c:=natDegree_add_le (D.Cj 2*D.Bj 0) (D.Cj 0*D.Bj 2);omega
lemma uDzE:2*(S.p*S.M10).natDegree<=2*D.W_F-4*wY+1:=by
 rw[S.u5A];have d:=D.uu1 1;have a:=D.utJ 0
 have c:=D.uu1 0;have b:=D.utJ 1
 have h5:=D.hWF_lo;have f:=D.hwY_pos
 have h1:(D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1).natDegree <=
   max ((D.Cj 1).natDegree+(D.Bj 0).natDegree) ((D.Cj 0).natDegree+(D.Bj 1).natDegree):=
  (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have e:(D.Cj 1).natDegree+(D.Bj 0).natDegree<=D.W_F-2*wY /\
   (D.Cj 0).natDegree+(D.Bj 1).natDegree<=D.W_F-2*wY:=by omega
 omega
lemma uCZD:(S.R*S.M21.comp (X^2)).natDegree<=2*D.W_F-7*wY+1:=by
 have d:S.R*S.M21.comp (X^2) =
   (S.b*S.M21).comp (X^2)+X*(S.c*S.M21).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[d];have m:=D.ulA 2;have l:=D.ulA 1
 have j:=D.uu1 1;have k:=D.uu1 2
 have h:=D.utJ 1;have i:=D.utJ 2
 have h5:=D.hWF_lo;have t:=D.hwY_pos
 have n:2*(S.b*S.M21).natDegree<=2*D.W_F-7*wY+1:=by
  rw[S.uAR9];have h1:=(natDegree_add_le (D.Pj 2*D.Cj 1) (D.Pj 1*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le);omega
 have o:2*(S.c*S.M21).natDegree<=2*D.W_F-7*wY:=by
  rw[S.uASL]
  have r:2*(D.Pj 2*D.Bj 1).natDegree<=2*D.W_F-7*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 1);omega
  have s:2*(D.Pj 1*D.Bj 2).natDegree<=2*D.W_F-7*wY:=by
   by_cases a:D.Bj 2=0
   .simp[a]
   .have f:=D.uATV a
    have:=natDegree_mul_le (p:=D.Pj 1) (q:=D.Bj 2);omega
  have g:=natDegree_add_le (D.Pj 2*D.Bj 1) (D.Pj 1*D.Bj 2);omega
 have e:=uAVZ (S.b*S.M21) (S.c*S.M21);split_ifs at e<;>omega
lemma uCZC:(S.R*S.M20.comp (X^2)).natDegree<=2*D.W_F-5*wY+1:=by
 have d:S.R*S.M20.comp (X^2) =
   (S.b*S.M20).comp (X^2)+X*(S.c*S.M20).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[d];have m:=D.ulA 2;have l:=D.ulA 0
 have j:=D.uu1 0;have k:=D.uu1 2
 have h:=D.utJ 0;have i:=D.utJ 2
 have h5:=D.hWF_lo;have t:=D.hwY_pos
 have n:2*(S.b*S.M20).natDegree<=2*D.W_F-5*wY+1:=by
  rw[S.uAZu];have h1:=(natDegree_add_le (D.Pj 2*D.Cj 0) (D.Pj 0*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le);omega
 have o:2*(S.c*S.M20).natDegree<=2*D.W_F-5*wY:=by
  rw[S.uAaD]
  have r:2*(D.Pj 2*D.Bj 0).natDegree<=2*D.W_F-5*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 0);omega
  have s:2*(D.Pj 0*D.Bj 2).natDegree<=2*D.W_F-5*wY:=by
   by_cases a:D.Bj 2=0
   .simp[a]
   .have f:=D.uATV a
    have:=natDegree_mul_le (p:=D.Pj 0) (q:=D.Bj 2);omega
  have g:=natDegree_add_le (D.Pj 2*D.Bj 0) (D.Pj 0*D.Bj 2);omega
 have e:=uAVZ (S.b*S.M20) (S.c*S.M20);split_ifs at e<;>omega
lemma uCZB:(S.R*S.M10.comp (X^2)).natDegree<=2*D.W_F-3*wY+1:=by
 have a:S.R*S.M10.comp (X^2) =
   (S.b*S.M10).comp (X^2)+X*(S.c*S.M10).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[a];have j:=D.ulA 1;have i:=D.ulA 0
 have g:=D.uu1 0;have h:=D.uu1 1
 have e:=D.utJ 0;have f:=D.utJ 1
 have h5:=D.hWF_lo;have m:=D.hwY_pos
 have k:2*(S.b*S.M10).natDegree<=2*D.W_F-3*wY+1:=by
  rw[S.uAR8];have h1:=(natDegree_add_le (D.Pj 1*D.Cj 0) (D.Pj 0*D.Cj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le);omega
 have l:2*(S.c*S.M10).natDegree<=2*D.W_F-3*wY:=by
  rw[S.uASK];have h1:=(natDegree_add_le (D.Pj 1*D.Bj 0) (D.Pj 0*D.Bj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le);omega
 have d:=uAVZ (S.b*S.M10) (S.c*S.M10);split_ifs at d<;>omega
noncomputable def H1:Fld[X]:=
 S.p.comp (X^2)^4*D.gj 0+S.p.comp (X^2)^2*S.R^2*D.gj 1+S.R^4*D.gj 2
noncomputable def Q2:Fld[X]:=S.M20^2+S.M21*S.M10
noncomputable def P0:Fld[X]:=S.p^4*S.M10+S.q^2*S.M21
lemma uARD:D.ResY=S.H1*(S.Q2.comp (X^2))^2:=by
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
 have e:=uDhU
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.p S.c S.b S.M21 S.M20 S.M10 S.hp D.ucc
  (S.hsyz 0) (S.hsyz 1) (S.hsyz 2) S.u2d S.u5B S.u5A
 unfold ubN.ResY H1 Q2 R;rw[a,d];exact e
lemma uBRp:S.H1≠0:=by intro h0;apply D.ResY_ne_zero;rw[S.uARD,h0,zero_mul]
lemma ut9:S.Q2≠0:=by intro h0;apply D.ResY_ne_zero;rw[S.uARD,h0,zero_comp,zero_pow (by norm_num),mul_zero]
lemma uAnA:2*S.p.natDegree+S.Q2.natDegree<=2*D.W_F-6*wY:=by
 have b:S.p^2*S.Q2=(S.p*S.M20)^2+(S.p*S.M21)*(S.p*S.M10):=by unfold Q2;ring
 have a:(S.p^2*S.Q2).natDegree=2*S.p.natDegree+S.Q2.natDegree:=by
  rw[natDegree_mul (pow_ne_zero 2 S.hp) S.ut9,natDegree_pow]
 rw[<- a,b];have h20:=S.uDzF;have h21:=S.uDzG;have h10:=S.uDzE;have h5:=D.hWF_lo;have c:=D.hwY_pos
 refine (natDegree_add_le _ _).trans (max_le (natDegree_pow_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
noncomputable def D2:Fld[X]:=EuclideanDomain.gcd S.p S.q
noncomputable def D1:Fld[X]:=sqrtPoly S.D2
lemma uAnz:S.D2∣S.p:=EuclideanDomain.gcd_dvd_left S.p S.q
lemma uAQn:S.D2∣S.q:=EuclideanDomain.gcd_dvd_right S.p S.q
lemma uzu:S.D2≠0:=fun h0=> S.hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
lemma uAC8:S.D1≠0:=mt (uBOM S.D2).mp S.uzu
lemma D1_sq:S.D1^2=S.D2.comp (X^2):=uAPp S.D2
lemma uBRE:S.D1.natDegree=S.D2.natDegree:=uCZM S.D2
lemma uDAy:S.q.derivative=S.c^2:=by
 unfold q;have a: ∀ f:Fld[X],(f^2).derivative=0:=fun f=> (uiP (f^2)).mpr ⟨f,rfl⟩
 rw[derivative_add,a S.b,zero_add,derivative_mul,derivative_X,one_mul,a S.c,mul_zero,add_zero]
lemma uAYg:IsCoprime S.D2 S.c:=by
 refine uAUT fun d hd_D2 hd_c=> ?_
 by_contra hnu
 have i:d≠0:=fun h0=> S.uzu (zero_dvd_iff.mp (h0 ▸ hd_D2))
 obtain ⟨π,hπ_irr,hπ_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnu i;have f:π∣S.p:=hπ_dvd.trans (hd_D2.trans S.uAnz);have a:π∣S.c:=hπ_dvd.trans hd_c;have g:π∣S.q:=hπ_dvd.trans (hd_D2.trans S.uAQn)
 have e:π∣S.b^2:=by
  have h:S.b^2=S.q+X*S.c^2:=by
   unfold q;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[h];exact dvd_add g (dvd_mul_of_dvd_right (dvd_pow a (by norm_num)) X)
 have hπ_b:π∣S.b:=hπ_irr.prime.dvd_of_dvd_pow e;exact hπ_irr.not_isUnit (S.hcop π f a hπ_b)
lemma uBRF:IsCoprime S.D2 S.q.derivative:=by rw[S.uDAy];exact S.uAYg.pow_right
end ubh
namespace ubh
variable {D:ubN}(S:ubh D)
section
lemma uBRG:IsCoprime S.D2 (S.q/S.D2):=by
 refine uAUT fun d hd_D2 hd_qdiv=> ?_
 have b:d∣S.q.derivative:=by
  have a:d^2∣S.q:=by
   rw[sq,<- EuclideanDomain.mul_div_cancel' S.uzu S.uAQn];exact mul_dvd_mul hd_D2 hd_qdiv
  rcases a with ⟨w,hw⟩;have c:(d^2).derivative=0:=(uiP (d^2)).mpr ⟨d,rfl⟩;rw[hw,derivative_mul,c,zero_mul,zero_add];exact dvd_mul_of_dvd_left ⟨d,sq d⟩ w.derivative
 exact S.uBRF.isUnit_of_dvd' hd_D2 b
lemma uB7n {a b:Fld[X]}(h:a^2∣b^2):a∣b:=
 uB7o h
lemma uAYf:S.D1∣S.R:=by
 apply uB7n;rw[S.D1_sq,<- S.uABh];rcases S.uAQn with ⟨w,hw⟩;exact ⟨w.comp (X^2),by rw[hw,mul_comp]⟩
lemma uBRD:IsCoprime S.D1 (S.c.comp (X^2)):=by
 rcases S.uAYg with ⟨u,v,huv⟩
 refine ⟨u.comp (X^2)*S.D1,v.comp (X^2),?_⟩
 have a:=congrArg (fun f:Fld[X]=> f.comp (X^2)) huv
 simp only[add_comp,mul_comp,one_comp] at a
 rw[<- S.D1_sq] at a
 calc
  u.comp (X^2)*S.D1*S.D1+v.comp (X^2)*S.c.comp (X^2)
   = u.comp (X^2)*S.D1^2+v.comp (X^2)*S.c.comp (X^2):=by ring
  _=1:=a
noncomputable def U_eval (i:Idx):Fld:=
 S.p.eval (BinaryIRSProfile.domain i^2)*D.y i+S.R.eval (BinaryIRSProfile.domain i)
def isU0 (i:Idx):Prop:=S.U_eval i=0
lemma UP_eval_eq (i:Idx)(a:i∈D.Az):
  S.UP.eval (BinaryIRSProfile.domain i)=S.U_eval i:=by
 unfold UP U_eval;rw[eval_add,eval_mul,eval_comp,eval_pow,eval_X,D.hagree i a]
lemma uAt9 (i:Idx)(b:i∈D.Az)(a:S.isU0 i):
  X-C (BinaryIRSProfile.domain i)∣S.UP:=by
 rw[dvd_iff_isRoot,IsRoot,S.UP_eval_eq i b];exact a
noncomputable def Ush (x0 y0:Fld):Fld[X]:=S.b+C x0*S.c+C y0*S.p
lemma Ush_eval (x0 y0:Fld):
  (S.Ush x0 y0).eval (x0^2)=S.p.eval (x0^2)*y0+S.R.eval x0:=by
 unfold Ush R;simp only[eval_add,eval_mul,eval_C,eval_comp,eval_pow,eval_X];ring
noncomputable def M20sh (y0:Fld):Fld[X]:=S.M20+C (y0^2)*S.M21
noncomputable def M10sh (y0:Fld):Fld[X]:=S.M10+C (y0^4)*S.M21
lemma uBGC (x0 y0:Fld):
  (S.p*S.M21=D.A1sh x0 y0 2*D.Bsh y0 1+D.A1sh x0 y0 1*D.Bsh y0 2 /\
   S.c*S.M21=D.A0sh y0 2*D.Bsh y0 1+D.A0sh y0 1*D.Bsh y0 2 /\
   S.Ush x0 y0*S.M21=D.A0sh y0 2*D.A1sh x0 y0 1+D.A0sh y0 1*D.A1sh x0 y0 2) /\
  (S.p*S.M20sh y0=D.A1sh x0 y0 2*D.Bsh y0 0+D.A1sh x0 y0 0*D.Bsh y0 2 /\
   S.c*S.M20sh y0=D.A0sh y0 2*D.Bsh y0 0+D.A0sh y0 0*D.Bsh y0 2 /\
   S.Ush x0 y0*S.M20sh y0=D.A0sh y0 2*D.A1sh x0 y0 0+D.A0sh y0 0*D.A1sh x0 y0 2) /\
  (S.p*S.M10sh y0=D.A1sh x0 y0 1*D.Bsh y0 0+D.A1sh x0 y0 0*D.Bsh y0 1 /\
   S.c*S.M10sh y0=D.A0sh y0 1*D.Bsh y0 0+D.A0sh y0 0*D.Bsh y0 1 /\
   S.Ush x0 y0*S.M10sh y0=D.A0sh y0 1*D.A1sh x0 y0 0+D.A0sh y0 0*D.A1sh x0 y0 1):=
 uDLm S.p S.c S.b (C x0) (C y0) (C (y0^2)) (C (y0^4))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.M21 S.M20 S.M10
  S.u2d S.uASL S.uAR9 S.u5B S.uAaD S.uAZu S.u5A S.uASK S.uAR8
lemma uAkT {x0 y0 a:Fld} {m:ℕ} {M:Fld[X]}(o:(X-C a)^m∣S.p*M)(n:(X-C a)^m∣S.c*M)(q:(X-C a)^m∣S.Ush x0 y0*M):(X-C a)^m∣M:=by
 have k:S.p.eval a≠0\/S.c.eval a≠0\/(S.Ush x0 y0).eval a≠0:=by
  by_contra hall;push Not at hall
  have e:X-C a∣S.p:=dvd_iff_isRoot.mpr hall.1;have d:X-C a∣S.c:=dvd_iff_isRoot.mpr hall.2.1;have j:X-C a∣S.Ush x0 y0:=dvd_iff_isRoot.mpr hall.2.2
  have i:X-C a∣S.b:=by
   have f:S.b=S.Ush x0 y0+C x0*S.c+C y0*S.p:=by
    unfold Ush;have r:=CharTwo.add_self_eq_zero (C x0*S.c);have s:=CharTwo.add_self_eq_zero (C y0*S.p);linear_combination -r-s
   rw[f];exact dvd_add (dvd_add j (dvd_mul_of_dvd_right d _)) (dvd_mul_of_dvd_right e _)
  have l:=S.hcop (X-C a) e d i;have g:=natDegree_eq_zero_of_isUnit l;rw[natDegree_X_sub_C] at g;omega
 rcases k with h | h | h
 .exact ((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left o
 .exact ((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left n
 .exact ((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left q
lemma uAUp (i:Idx):
  let c:Fld:=BinaryIRSProfile.domain i^2;let k:=D.k i
  ((X-C c)^(2*k-4)∣S.M21 /\
   (X-C c)^(if k<=1 then 0 else 2*k-3)∣S.M20sh (D.y i) /\
   (X-C c)^(if k<=1 then 0 else 2*k-2)∣S.M10sh (D.y i)) /\
  (¬ S.isU0 i ->
   (X-C c)^(if k<=1 then 0 else 2*k-3)∣S.M21 /\
   (X-C c)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.M20sh (D.y i) /\
   (X-C c)^(if k=0 then 0 else 2*k-1)∣S.M10sh (D.y i)):=by
 intro c k
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have e:=D.upQ i 0;have h:=D.upQ i 1;have j:=D.upQ i 2;have ⟨⟨hp21,hc21,hu21⟩,⟨hp20,hc20,hu20⟩,⟨hp10,hc10,hu10⟩⟩:=S.uBGC x0 y0
 have l: ¬ S.isU0 i -> ∀ m:ℕ,IsCoprime ((X-C c)^m) (S.Ush x0 y0):=fun hU m=> by
  apply IsCoprime.pow_left;have q:(S.Ush x0 y0).eval c≠0:=by rw[S.Ush_eval];exact hU
  exact (Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp q)
 have d: ∀ {a b m:ℕ} {f g:Fld[X]},m<=a+b ->
   (X-C c)^a∣f->(X-C c)^b∣g->(X-C c)^m∣f*g:=fun hle hf hg=>
  (pow_dvd_pow (X-C c) hle).trans (by rw[pow_add];exact mul_dvd_mul hf hg)
 have p:(X-C c)^(if k<=1 then 0 else 2*k-3)∣S.Ush x0 y0*S.M21:=by
  rw[hu21];exact dvd_add (d (by split_ifs<;>omega) j.1 h.2.1)
   (d (by split_ifs<;>omega) h.1 j.2.1)
 have o:(X-C c)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.Ush x0 y0*S.M20sh y0:=by
  rw[hu20];exact dvd_add (d (by split_ifs<;>omega) j.1 e.2.1)
   (d (by split_ifs<;>omega) e.1 j.2.1)
 have n:(X-C c)^(if k=0 then 0 else 2*k-1)∣S.Ush x0 y0*S.M10sh y0:=by
  rw[hu10];exact dvd_add (d (by split_ifs<;>omega) h.1 e.2.1)
   (d (by split_ifs<;>omega) e.1 h.2.1)
 refine ⟨⟨?_,?_,?_⟩,fun hU=> ⟨(l hU _).dvd_of_dvd_mul_left p,
  (l hU _).dvd_of_dvd_mul_left o,(l hU _).dvd_of_dvd_mul_left n⟩⟩
 .apply S.uAkT (x0:=x0) (y0:=y0)
  .rw[hp21];exact dvd_add (d (by omega) j.2.1 h.2.2) (d (by omega) h.2.1 j.2.2)
  .rw[hc21];exact dvd_add (d (by omega) j.1 h.2.2) (d (by omega) h.1 j.2.2)
  .exact (pow_dvd_pow (X-C c) (by split_ifs<;>omega)).trans p
 .apply S.uAkT (x0:=x0) (y0:=y0)
  .rw[hp20];exact dvd_add (d (by split_ifs<;>omega) j.2.1 e.2.2)
    (d (by split_ifs<;>omega) e.2.1 j.2.2)
  .rw[hc20];exact dvd_add (d (by split_ifs<;>omega) j.1 e.2.2)
    (d (by split_ifs<;>omega) e.1 j.2.2)
  .exact (pow_dvd_pow (X-C c) (by split_ifs<;>omega)).trans o
 .apply S.uAkT (x0:=x0) (y0:=y0)
  .rw[hp10];exact dvd_add (d (by split_ifs<;>omega) h.2.1 e.2.2)
    (d (by split_ifs<;>omega) e.2.1 h.2.2)
  .rw[hc10];exact dvd_add (d (by split_ifs<;>omega) h.1 e.2.2)
    (d (by split_ifs<;>omega) e.1 h.2.2)
  .exact (pow_dvd_pow (X-C c) (by split_ifs<;>omega)).trans n
lemma uAoh (y0:Fld):S.Q2=(S.M20sh y0)^2+S.M21*S.M10sh y0:=by
 unfold Q2 M20sh M10sh
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have b:=CharTwo.add_self_eq_zero (C (y0^4)*S.M21^2)
 have a:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<- map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.M20^2+S.M21*S.M10
   = S.M20^2+2*S.M20*(C (y0^2)*S.M21)+C (y0^2)^2*S.M21^2 +
    S.M21*S.M10+C (y0^4)*S.M21^2:=by rw[h2,a];linear_combination -b
  _=(S.M20+C (y0^2)*S.M21)^2+S.M21*(S.M10+C (y0^4)*S.M21):=by ring
lemma uAoG (y0:Fld):
  S.P0=S.p^4*S.M10sh y0+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by
 unfold P0 M10sh
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have b:=CharTwo.add_self_eq_zero (C (y0^4)*S.p^4*S.M21)
 have a:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<- map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.p^4*S.M10+S.q^2*S.M21
   = S.p^4*S.M10+C (y0^4)*S.p^4*S.M21 +
    (S.q^2+2*S.q*(C (y0^2)*S.p^2)+C (y0^2)^2*S.p^4)*S.M21:=by
     rw[h2,a];linear_combination -b
  _=S.p^4*(S.M10+C (y0^4)*S.M21)+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by ring
lemma uAkR (i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 4*D.k i-6)∣S.Q2:=by
 rw[S.uAoh (D.y i)];have ⟨h21,h20,h10⟩:=(S.uAUp i).1;apply dvd_add
 .refine (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6) <=
    2*(if D.k i<=1 then 0 else 2*D.k i-3) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i<=1 then 0 else 2*D.k i-3)=(if D.k i<=1 then 0 else 2*D.k i-3)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd h20 2
 .refine (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6) <=
    (2*D.k i-4)+(if D.k i<=1 then 0 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul h21 h10
lemma uAWN (i:Idx)(a: ¬ S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2)) ^
   (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)∣S.Q2:=by
 rw[S.uAoh (D.y i)];have ⟨h21,h20,h10⟩:=(S.uAUp i).2 a;apply dvd_add
 .refine (pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4) <=
    2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) =
    (if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd h20 2
 .refine (pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4) <=
    (if D.k i<=1 then 0 else 2*D.k i-3)+(if D.k i=0 then 0 else 2*D.k i-1) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul h21 h10
lemma uC8d (i:Idx)(c:S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-2)∣S.P0:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 rw[S.uAoG y0]
 have ⟨h21,_,h10⟩:=(S.uAUp i).1
 have b:X-C t0∣S.q+C (y0^2)*S.p^2:=by
  rw[dvd_iff_isRoot,IsRoot,eval_add,eval_mul,eval_C,eval_pow]
  have a:S.q.eval t0=S.R.eval x0^2:=by
   have h:=congrArg (Polynomial.eval x0) S.uABh
   simpa [eval_comp,eval_pow,eval_X] using h
  rw[a]
  have h2:(2:Fld)=0:=CharTwo.two_eq_zero
  calc
   S.R.eval x0^2+y0^2*S.p.eval t0^2
    = (S.p.eval t0*y0+S.R.eval x0)^2-2*(S.p.eval t0*y0)*S.R.eval x0:=by ring
   _=S.U_eval i^2:=by rw[h2];unfold U_eval;ring
   _=0:=by rw[c];ring
 apply dvd_add
 .exact dvd_mul_of_dvd_right h10 _
 .exact (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 2*D.k i-2)<=2+(2*D.k i-4) by split_ifs<;>omega)).trans
   (by rw[pow_add];exact mul_dvd_mul (pow_dvd_pow_of_dvd b 2) h21)
lemma uC8e (i:Idx)(a: ¬ S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-3)∣S.P0:=by
 rw[S.uAoG (D.y i)];have ⟨h21,_,h10⟩:=(S.uAUp i).2 a;apply dvd_add
 .exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by split_ifs<;>omega)).trans h10) _
 .exact dvd_mul_of_dvd_right h21 _
noncomputable def n1U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=> D.k i=1/\S.isU0 i).card
noncomputable def n2U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=> D.k i=2/\S.isU0 i).card
noncomputable def n3U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=> 3<=D.k i/\S.isU0 i).card
noncomputable def ntU:ℕ:=by
 classical exact ∑ i:Idx,if S.isU0 i then D.k i-3 else 0
noncomputable def a1U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=> D.k i=1/\S.isU0 i).card
noncomputable def a2U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=> D.k i=2/\S.isU0 i).card
noncomputable def a3U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=> 3<=D.k i/\S.isU0 i).card
attribute [irreducible] n1U n2U n3U ntU a1U a2U a3U
lemma U_counts_ineqs:
  S.n1U<=D.n1/\S.n2U<=D.n2/\S.n3U<=D.n3/\S.ntU<=D.nt /\
  S.a1U<=S.n1U/\S.a2U<=S.n2U/\S.a3U<=S.n3U /\
  S.a1U<=D.a1/\S.a2U<=D.a2/\S.a3U<=D.a3 /\
  D.a1+S.n1U<=D.n1+S.a1U/\D.a2+S.n2U<=D.n2+S.a2U/\D.a3+S.n3U<=D.n3+S.a3U:=by
 classical
 have c: ∀ (U:Finset Idx) (hAU:D.Az ⊆ U) (p q:Idx->Prop) [DecidablePred p] [DecidablePred q],
   (D.Az.filter fun i=> p i/\q i).card<=(U.filter fun i=> p i/\q i).card /\
   (D.Az.filter fun i=> p i/\q i).card<=(D.Az.filter p).card /\
   (U.filter fun i=> p i/\q i).card<=(U.filter p).card /\
   (D.Az.filter p).card+(U.filter fun i=> p i/\q i).card <=
    (U.filter p).card+(D.Az.filter fun i=> p i/\q i).card:=by
  intro U hAU p q _ _
  have h1:(D.Az.filter fun i=> p i/\q i) ⊆ (U.filter fun i=> p i/\q i):=
   Finset.filter_subset_filter _ hAU
  have h2:(D.Az.filter fun i=> p i/\q i) ⊆ (D.Az.filter p):=fun i hi=> by
   simp only[Finset.mem_filter] at hi ⊢;exact ⟨hi.1,hi.2.1⟩
  have h3:(U.filter fun i=> p i/\q i) ⊆ (U.filter p):=fun i hi=> by
   simp only[Finset.mem_filter] at hi ⊢;exact ⟨hi.1,hi.2.1⟩
  have h4:(D.Az.filter p).card-(D.Az.filter fun i=> p i/\q i).card <=
    (U.filter p).card-(U.filter fun i=> p i/\q i).card:=by
   have j:(D.Az.filter p) \ (D.Az.filter fun i=> p i/\q i) ⊆
     (U.filter p) \ (U.filter fun i=> p i/\q i):=fun i hi=> by
    simp only[Finset.mem_sdiff,Finset.mem_filter] at hi ⊢;exact ⟨⟨hAU hi.1.1,hi.1.2⟩,fun h=> hi.2 ⟨hi.1.1,h.2⟩⟩
   have d:=Finset.card_le_card j;rw[Finset.card_sdiff_of_subset h2,Finset.card_sdiff_of_subset h3] at d;exact d
  have e:=Finset.card_le_card h2;have f:=Finset.card_le_card h3;exact ⟨Finset.card_le_card h1,e,f,by omega⟩
 have s1:=c Finset.univ (Finset.subset_univ _) (fun i=> D.k i=1) S.isU0
 have a:=c Finset.univ (Finset.subset_univ _) (fun i=> D.k i=2) S.isU0
 have b:=c Finset.univ (Finset.subset_univ _) (fun i=> 3<=D.k i) S.isU0
 have g:S.ntU<=D.nt:=by
  unfold ntU ubN.nt;apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 unfold n1U n2U n3U a1U a2U a3U ubN.n1 ubN.n2 ubN.n3 ubN.a1 ubN.a2 ubN.a3;refine ⟨?_,?_,?_,g,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact s1.2.2.1
 .exact a.2.2.1
 .exact b.2.2.1
 .exact s1.1
 .exact a.1
 .exact b.1
 .exact s1.2.1
 .exact a.2.1
 .exact b.2.1
 .exact s1.2.2.2
 .exact a.2.2.2
 .exact b.2.2.2
end
section
lemma uARA:
  (D.n1-S.n1U)+(4*D.n2-2*S.n2U)+(8*D.n3-2*S.n3U)+4*D.nt<=S.Q2.natDegree:=by
 classical
 have c: ∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i^2)) ^
    (if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))∣S.Q2:=fun i _=> by
  by_cases a:S.isU0 i
  .simp only[a,↓reduceIte];exact S.uAkR i
  .simp only[a,↓reduceIte];exact S.uAWN i a
 have h:=utE Finset.univ (fun i:Idx=> BinaryIRSProfile.domain i^2)
  uAtb S.Q2 S.ut9 _ c
 have d: ∀ S0:Finset Idx,
   (S0.filter fun i=> D.k i=1).card+4*(S0.filter fun i=> D.k i=2).card +
   8*(S0.filter fun i=> 3<=D.k i).card+4 * ∑ i∈S0,(D.k i-3) =
   (∑ i∈S0,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
   (S0.filter fun i=> D.k i=1/\S.isU0 i).card +
   2*(S0.filter fun i=> D.k i=2/\S.isU0 i).card +
   2*(S0.filter fun i=> 3<=D.k i/\S.isU0 i).card:=by
  intro S0
  have e:(S0.filter fun i=> D.k i=1).card+4*(S0.filter fun i=> D.k i=2).card +
    8*(S0.filter fun i=> 3<=D.k i).card+4 * ∑ i∈S0,(D.k i-3) =
    ∑ i∈S0,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 4 else 0) +
     (if 3<=D.k i then 8 else 0)+4*(D.k i-3)):=by
   simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  have f:(∑ i∈S0,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
    (S0.filter fun i=> D.k i=1/\S.isU0 i).card +
    2*(S0.filter fun i=> D.k i=2/\S.isU0 i).card +
    2*(S0.filter fun i=> 3<=D.k i/\S.isU0 i).card =
    ∑ i∈S0,((if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
      else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)) +
     (if D.k i=1/\S.isU0 i then 1 else 0)+(if D.k i=2/\S.isU0 i then 2 else 0) +
     (if 3<=D.k i/\S.isU0 i then 2 else 0)):=by
   simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  rw[e,f];apply Finset.sum_congr rfl;intro i _
  by_cases a:S.isU0 i<;>simp only[a,and_true,and_false,↓reduceIte]<;>split_ifs<;>omega
 have g:D.n1+4*D.n2+8*D.n3+4*D.nt =
   (∑ i:Idx,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
   S.n1U+2*S.n2U+2*S.n3U:=by
  unfold n1U n2U n3U ubN.n1 ubN.n2 ubN.n3 ubN.nt;exact d Finset.univ
 have b:=S.U_counts_ineqs;have:=b.1;have:=b.2.1;have:=b.2.2.1
 omega
