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
noncomputable def DaJ (p:Fld[X]):Fld[X]:=
 p.map (Dzn Fld).symm.toRingHom
lemma HCf (p:Fld[X]):(DaJ p)^2=p.comp (X^2):=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>
   have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
   unfold DaJ at ha hb ⊢
   rw[Polynomial.map_add,add_comp,<-ha,<-hb]
   calc
    (a.map _+b.map _)^2=a.map _^2+2*a.map _*b.map _+b.map _^2:=by ring
    _=a.map _^2+b.map _^2:=by rw[h2];ring
 | monomial n c=>
   unfold DaJ
   rw[map_monomial,monomial_comp,monomial_pow]
   change (monomial (n*2)) (((Dzn Fld).symm c)^2)=C c*(X^2)^n
   rw[G2c,<-pow_mul,mul_comm 2 n,C_mul_X_pow_eq_monomial]
lemma M5n (p:Fld[X]):DaJ p=0↔p=0:=by
 unfold DaJ
 exact Polynomial.map_eq_zero_iff (Dzn Fld).symm.injective
lemma SRv (p:Fld[X]):(DaJ p).natDegree=p.natDegree:=by
 unfold DaJ
 exact Polynomial.natDegree_map_eq_of_injective (Dzn Fld).symm.injective p
lemma utY {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n)=p.coeff n:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>rw[add_comp,coeff_add,coeff_add,ha,hb]
 | monomial m c=>
   rw[monomial_comp,<-pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
   by_cases h:m=n
   .subst h;simp
   .have h2:2*m≠2*n:=by omega
    simp[h,h2]
lemma uvd {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n+1)=0:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>rw[add_comp,coeff_add,ha,hb,add_zero]
 | monomial m c=>
   rw[monomial_comp,<-pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
   have h:2*m≠2*n+1:=by omega
   simp[h]
lemma uhb {R:Type*} [CommRing R] (p:R[X]):p.comp (X^2)=0↔p=0:=by
 constructor
 .intro h;ext n
  have:=congrArg (fun q:R[X]=>q.coeff (2*n)) h
  rw[utY,coeff_zero] at this
  exact this
 .rintro rfl;simp
lemma ujX {R:Type*} [CommRing R] [IsDomain R] (p:R[X]):
  (p.comp (X^2)).natDegree=2*p.natDegree:=by
 rw[natDegree_comp,natDegree_X_pow,mul_comm]
lemma u6U {R:Type*} [CommRing R] (A B:R[X]) (n:ℕ):
  (A.comp (X^2)+X*B.comp (X^2)).coeff n=
   if n % 2=0 then A.coeff (n/2) else B.coeff (n/2):=by
 rw[coeff_add]
 by_cases h:n % 2=0
 .simp only[h,↓reduceIte]
  have hn:n=2*(n/2):=by omega
  conv_lhs=>rw[hn]
  rw[utY]
  cases h0:n/2 with
  | zero=>simp
  | succ m=>
    have h1:2*(m+1)=(2*m+1)+1:=by omega
    rw[h1,coeff_X_mul,uvd,add_zero]
 .simp only[h,↓reduceIte]
  have hn:n=2*(n/2)+1:=by omega
  conv_lhs=>rw[hn]
  rw[uvd,zero_add,coeff_X_mul,utY]
lemma SB4 {R:Type*} [CommRing R] (A B:R[X]):
  A.comp (X^2)+X*B.comp (X^2)=0↔A=0/\B=0:=by
 constructor
 .intro h
  constructor<;>ext n
  .have:=congrArg (fun q:R[X]=>q.coeff (2*n)) h
   rw[u6U,coeff_zero] at this
   have hm:(2*n) % 2=0:=by omega
   have hd:(2*n)/2=n:=by omega
   simpa [hm,hd] using this
  .have:=congrArg (fun q:R[X]=>q.coeff (2*n+1)) h
   rw[u6U,coeff_zero] at this
   have hm:¬ (2*n+1) % 2=0:=by omega
   have hd:(2*n+1)/2=n:=by omega
   simpa [hm,hd] using this
 .rintro ⟨rfl,rfl⟩;simp
lemma S7x {R:Type*} [CommRing R] (A B:R[X]) (hB:B≠0):
  2*B.natDegree+1<=(A.comp (X^2)+X*B.comp (X^2)).natDegree:=by
 apply le_natDegree_of_ne_zero
 rw[u6U]
 have hm:¬ (2*B.natDegree+1) % 2=0:=by omega
 have hd:(2*B.natDegree+1)/2=B.natDegree:=by omega
 simp only[hm,hd,↓reduceIte]
 exact leadingCoeff_ne_zero.mpr hB
open Classical in
lemma ICl {R:Type*} [CommRing R] [IsDomain R] (A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).natDegree<=
   max (2*A.natDegree) (if B=0 then 0 else 2*B.natDegree+1):=by
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 .rw[ujX];exact le_max_left _ _
 .by_cases hB:B=0
  .simp[hB]
  .simp only[hB,↓reduceIte]
   have UA:B.comp (X^2)≠0:=mt (uhb B).mp hB
   rw[natDegree_X_mul UA,ujX];exact le_max_right _ _
lemma uwl {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p.comp (X^2)).derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_zero]
 by_cases h:(n+1) % 2=0
 .have BHC:((n:R)+1)=0:=by
   have hdiv:n+1=2*((n+1)/2):=by omega
   have h2:(2:R)=0:=CharTwo.two_eq_zero
   calc
    (n:R)+1=((n+1:ℕ):R):=by push_cast;rfl
    _=((2*((n+1)/2):ℕ):R):=congrArg Nat.cast hdiv
    _=(2:R)*(((n+1)/2:ℕ):R):=by push_cast;rfl
    _=0:=by rw[h2,zero_mul]
  rw[BHC,mul_zero]
 .have hn:n+1=2*((n+1)/2)+1:=by omega
  rw[hn,uvd,zero_mul]
lemma Jlm {R:Type*} [CommRing R] [CharP R 2] (A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).derivative=B.comp (X^2):=by
 rw[derivative_add,uwl,zero_add,derivative_mul,derivative_X,one_mul,
  uwl,mul_zero,add_zero]
noncomputable def EGz {F:Type*} [Semiring F] (p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k))
noncomputable def GWv {F:Type*} [Semiring F] (p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k+1))
lemma RpN {F:Type*} [Semiring F] (p:F[X]) (k:ℕ):
  (EGz p).coeff k=p.coeff (2*k):=by
 unfold EGz;rw[udi]
 by_cases hk:k<p.natDegree/2+1
 .rw[Finset.sum_eq_single k]
  .simp
  .intro m _ UA;simp[coeff_monomial,UA]
  .intro hnot;exact absurd (Finset.mem_range.mpr hk) hnot
 .rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m hm
  have:=Finset.mem_range.mp hm
  simp[coeff_monomial,show m≠k by omega]
lemma RpQ {F:Type*} [Semiring F] (p:F[X]) (k:ℕ):
  (GWv p).coeff k=p.coeff (2*k+1):=by
 unfold GWv;rw[udi]
 by_cases hk:k<p.natDegree/2+1
 .rw[Finset.sum_eq_single k]
  .simp
  .intro m _ UA;simp[coeff_monomial,UA]
  .intro hnot;exact absurd (Finset.mem_range.mpr hk) hnot
 .rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m hm
  have:=Finset.mem_range.mp hm
  simp[coeff_monomial,show m≠k by omega]
lemma Mxp {R:Type*} [CommRing R] (p:R[X]):
  (EGz p).comp (X^2)+X*(GWv p).comp (X^2)=p:=by
 ext n
 rw[u6U,RpN,RpQ]
 split_ifs with h
 .rw[show 2*(n/2)=n by omega]
 .rw[show 2*(n/2)+1=n by omega]
lemma uiP (p:Fld[X]):p.derivative=0↔∃ q:Fld[X],p=q^2:=by
 constructor
 .intro hd
  have A1z:GWv p=0:=by
   have h1:=congrArg Polynomial.derivative (Mxp p)
   rw[Jlm,hd] at h1
   exact (uhb (GWv p)).mp h1
  refine ⟨DaJ (EGz p),?_⟩
  rw[HCf]
  have h2:=Mxp p
  rw[A1z,zero_comp,mul_zero,add_zero] at h2
  exact h2.symm
 .rintro ⟨q,rfl⟩
  rw[sq,derivative_mul,show q.derivative*q+q*q.derivative=q.derivative*q+q.derivative*q by ring]
  exact CharTwo.add_self_eq_zero _
end
section
theorem utE {ι:Type*} {F:Type*} [Field F]
  (S:Finset ι) (f:ι->F) (hf:Function.Injective f)
  (p:F[X]) (hp:p≠0) (m:ι->ℕ)
  (AuL:∀ i∈S,(X-C (f i))^m i∣p):
  ∑ i∈S,m i<=p.natDegree:=by
 have BCl:(∏ i∈S,(X-C (f i))^m i)∣p:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ hij
   apply IsCoprime.pow
   have UA:f j-f i≠0:=sub_ne_zero.mpr (fun h=>hij (hf h.symm))
   refine ⟨C (f j-f i)⁻¹,-C (f j-f i)⁻¹,?_⟩
   calc
    C (f j-f i)⁻¹*(X-C (f i))+ -C (f j-f i)⁻¹*(X-C (f j))
     =C (f j-f i)⁻¹*C (f j-f i):=by rw[map_sub];ring
    _=1:=by rw[<-map_mul,inv_mul_cancel₀ UA,map_one]
  .exact AuL
 have AOH:(∏ i∈S,(X-C (f i))^m i).natDegree=∑ i∈S,m i:=by
  rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
  apply Finset.sum_congr rfl;intro i _
  rw[natDegree_pow (X-C (f i)) (m i),natDegree_X_sub_C,mul_one]
 rw[<-AOH]
 exact natDegree_le_of_dvd BCl hp
lemma Mw4:Function.Injective (fun i:Idx=>BinaryIRSProfile.domain i^2):=by
 intro i j h
 have Ud:frobenius Fld 2 (BinaryIRSProfile.domain i)=frobenius Fld 2 (BinaryIRSProfile.domain j):=by
  simpa [frobenius_def] using h
 exact BinaryIRSProfile.domain.injective (frobenius_inj Fld 2 Ud)
lemma u03 (p:Fld[X]) (x:Fld) (m:ℕ):
  (X-C x)^(2*m)∣p.comp (X^2)↔(X-C (x^2))^m∣p:=by
 have hsq:(X-C x:Fld[X])^2=X^2-C (x^2):=by
  have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
  calc
   (X-C x:Fld[X])^2=X^2-2*X*C x+C x^2:=by ring
   _=X^2+C (x^2):=by rw[h2,map_pow];ring
   _=X^2-C (x^2):=by rw[sub_eq_add_neg,CharTwo.neg_eq]
 constructor
 .rintro ⟨q,hq⟩
  have Iuj:(X-C x)^m∣DaJ p:=by
   by_cases hp:p=0
   .simp[hp,DaJ]
   .have MZ:DaJ p≠0:=mt (M5n p).mp hp
    rw[<-le_rootMultiplicity_iff MZ]
    have hrm:=(le_rootMultiplicity_iff (pow_ne_zero 2 MZ)).mpr
     (by rw[HCf];exact ⟨q,hq⟩)
    rw[sq,rootMultiplicity_mul (mul_ne_zero MZ MZ)] at hrm
    omega
  rcases Iuj with ⟨r,hr⟩
  have N6:=congrArg (· ^ 2) hr
  rw[HCf,mul_pow,<-pow_mul,mul_comm m 2,pow_mul,hsq] at N6
  have h2r:∀ r0:Fld[X],r0^2=(r0.map (frobenius Fld 2)).comp (X^2):=fun r0=>by
   induction r0 using Polynomial.induction_on' with
   | add a b ha hb=>
     have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
     rw[Polynomial.map_add,add_comp,<-ha,<-hb]
     calc
      (a+b)^2=a^2+2*a*b+b^2:=by ring
      _=a^2+b^2:=by rw[h2];ring
   | monomial k c=>
     rw[map_monomial,monomial_comp,monomial_pow,<-pow_mul,mul_comm 2 k,
      C_mul_X_pow_eq_monomial,frobenius_def]
  rw[h2r r] at N6
  refine ⟨r.map (frobenius Fld 2),?_⟩
  have hcomp:p.comp (X^2)=((X-C (x^2))^m*r.map (frobenius Fld 2)).comp (X^2):=by
   rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp];exact N6
  exact sub_eq_zero.mp ((uhb _).mp (by rw[sub_comp,hcomp,sub_self]))
 .rintro ⟨q,rfl⟩
  refine ⟨q.comp (X^2),?_⟩
  rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,<-hsq,<-pow_mul]
lemma uum {F:Type*} [Field F] (p:F[X]) (a:F) (m:ℕ)
  (h:∀ i<m,(p.comp (C a+X)).coeff i=0):
  (X-C a)^m∣p:=by
 have hx:X^m∣p.comp (C a+X):=X_pow_dvd_iff.mpr h
 rcases hx with ⟨q,hq⟩
 refine ⟨q.comp (X-C a),?_⟩
 have hb:=congrArg (fun f:F[X]=>f.comp (X-C a)) hq
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,X_comp,C_comp,add_sub_cancel,comp_X] at hb
 exact hb
lemma u5V {F:Type*} [Field F] (p:F[X]) (a:F) (m:ℕ)
  (h:(X-C a)^m∣p):
  ∀ i<m,(p.comp (C a+X)).coeff i=0:=by
 rcases h with ⟨q,rfl⟩
 rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_left]
 exact X_pow_dvd_iff.mp (dvd_mul_right _ _)
section QuadResultant
variable {K:Type*} [Field K] [CharP K 2]
lemma M2e (g0 g1 g2:K) (hg2:g2≠0):
  let L:=AlgebraicClosure K
  let ι:K→+*L:=algebraMap K L
  ∃ (r1 r2 α β:L),
   α^2=r1/\β^2=r2/\
   r1+r2=ι g1/ι g2/\r1*r2=ι g0/ι g2/\
   (C g0+C g1*X+C g2*X^2).map ι=C (ι g2)*(X-C r1)*(X-C r2)/\
   ((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι=
    C (ι g2)*((X-C α)^2*(X-C β)^2):=by
 intro L ι
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have LP:(2:L)=0:=CharTwo.two_eq_zero
 have Y5:∀ u:L,-u=u:=CharTwo.neg_eq
 have K7:ι g2≠0:=(map_ne_zero ι).mpr hg2
 set G:L[X]:=(C g0+C g1*X+C g2*X^2).map ι
 have EzT:G=C (ι g0)+C (ι g1)*X+C (ι g2)*X^2:=by
  simp[G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have CyX:G.degree≠0:=by
  have hnd:G.natDegree=2:=by
   apply le_antisymm
   .rw[EzT]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
     (natDegree_C_mul_le _ _ |>.trans (by simp)))) (natDegree_C_mul_le _ _ |>.trans (by simp)))
   .apply le_natDegree_of_ne_zero
    rw[EzT];simp[coeff_C,coeff_X,coeff_X_pow,K7]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at hnd;omega),hnd]
  norm_num
 obtain ⟨r1,hr1⟩:=IsAlgClosed.exists_root G CyX
 have Po:ι g0+ι g1*r1+ι g2*r1^2=0:=by
  have h:=hr1;rw[IsRoot.def,EzT] at h;simpa using h
 set r2:L:=ι g1/ι g2+r1
 have Lq:r1+r2=ι g1/ι g2:=by
  dsimp[r2]
  calc
   r1+(ι g1/ι g2+r1)=ι g1/ι g2+(r1+r1):=by ring
   _=ι g1/ι g2:=by rw[CharTwo.add_self_eq_zero,add_zero]
 have Lg:r1*r2=ι g0/ι g2:=by
  have h1:ι g2*(r1*r2)=ι g1*r1+ι g2*r1^2:=by
   dsimp[r2];field_simp[K7]
  have h2:ι g1*r1+ι g2*r1^2=ι g0:=by
   have:=congrArg (·+ι g0) Po
   calc
    ι g1*r1+ι g2*r1^2
     =(ι g0+ι g1*r1+ι g2*r1^2)+ι g0:=by
      rw[show (ι g0+ι g1*r1+ι g2*r1^2)+ι g0=(ι g0+ι g0)+(ι g1*r1+ι g2*r1^2) by ring,
       CharTwo.add_self_eq_zero,zero_add]
    _=0+ι g0:=by rw[Po]
    _=ι g0:=zero_add _
  rw[eq_div_iff K7,mul_comm,h1,h2]
 have SW:(X^2-C r1:L[X]).degree≠0:=by
  have hnd:(X^2-C r1:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at hnd;omega),hnd];norm_num
 have Sm:(X^2-C r2:L[X]).degree≠0:=by
  have hnd:(X^2-C r2:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at hnd;omega),hnd];norm_num
 obtain ⟨α,hα⟩:=IsAlgClosed.exists_root (X^2-C r1:L[X]) SW
 obtain ⟨β,hβ⟩:=IsAlgClosed.exists_root (X^2-C r2:L[X]) Sm
 have LI:α^2=r1:=sub_eq_zero.mp (by simpa [IsRoot.def] using hα)
 have LL:β^2=r2:=sub_eq_zero.mp (by simpa [IsRoot.def] using hβ)
 have K8:G=C (ι g2)*(X-C r1)*(X-C r2):=by
  rw[EzT]
  have h1:ι g2*(r1+r2)=ι g1:=by rw[Lq,mul_div_cancel₀ _ K7]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[Lg,mul_div_cancel₀ _ K7]
  calc
   C (ι g0)+C (ι g1)*X+C (ι g2)*X^2
    =C (ι g2*(r1*r2))+C (ι g2*(r1+r2))*X+C (ι g2)*X^2:=by rw[h1,h2]
   _=C (ι g2)*(X^2+C (r1+r2)*X+C (r1*r2)):=by simp only[map_mul,map_add];ring
   _=C (ι g2)*(X-C r1)*(X-C r2):=by
     have Aum:∀ p:L[X],-p=p:=CharTwo.neg_eq
     simp only[sub_eq_add_neg,Aum,map_add,map_mul];ring
 have Ln:((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι=
   C (ι g2)*((X-C α)^2*(X-C β)^2):=by
  have hcomp:((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι=G.comp (X^2):=by
   simp[G,Polynomial.map_comp]
  rw[hcomp,K8]
  simp only[mul_comp,C_comp,sub_comp,X_comp]
  have hsq:∀ u:L,(X-C u:L[X])^2=X^2-C (u^2):=fun u=>by
   have h2p:(2:L[X])=0:=CharTwo.two_eq_zero
   have Ue:∀ p:L[X],-p=p:=CharTwo.neg_eq
   simp only[sub_eq_add_neg,Ue]
   calc
    (X+C u:L[X])^2=X^2+2*X*C u+C u^2:=by ring
    _=X^2+C (u^2):=by rw[h2p,map_pow];ring
  rw[<-LI,<-LL,<-hsq α,<-hsq β];ring
 exact ⟨r1,r2,α,β,LI,LL,Lq,Lg,K8,Ln⟩
theorem Rmv (E O:K[X]) (g0 g1 g2 s:K) (hg2:g2≠0)
  (hE:E.natDegree<=2) (hO:O.natDegree<=2):
  let G:K[X]:=C g0+C g1*X+C g2*X^2
  s^4*Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4=
   Polynomial.resultant (C (s^2)*E^2+X*(G+C s*O)^2) G 5 2:=by
 intro G
 let L:=AlgebraicClosure K
 let ι:K→+*L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have Dbq:(-1:L)=1:=by rw[CharTwo.neg_eq]
 obtain ⟨r1,r2,α,β,LI,LL,_,_,K8,Ln⟩:=M2e g0 g1 g2 hg2
 apply ι.injective
 rw[map_mul,map_pow,<-Polynomial.resultant_map_map,<-Polynomial.resultant_map_map]
 set f0L:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 set ΨL:L[X]:=(C (s^2)*E^2+X*(G+C s*O)^2).map ι
 have Kj:f0L.natDegree<=5:=by
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  .rw[ujX];omega
  .refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 have Fo7:ΨL.natDegree<=5:=by
  have CyX:G.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  have YN:(G+C s*O).natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le CyX ((natDegree_C_mul_le _ _).trans hO))
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  .exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  .have hx1:(X:K[X]).natDegree<=1:=natDegree_X_le
   have Vq:((G+C s*O)^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
 rw[show (G.comp (X^2)).map ι=C (ι g2)*((X-C α)^2*(X-C β)^2) from Ln]
 rw[show G.map ι=C (ι g2)*((X-C r1)*(X-C r2)) by rw[K8];ring]
 have N1:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have N2:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have T4:(X-C r1:L[X]).natDegree=1:=natDegree_X_sub_C r1
 have T7:(X-C r2:L[X]).natDegree=1:=natDegree_X_sub_C r2
 rw[Polynomial.resultant_C_mul_right,Polynomial.resultant_C_mul_right]
 conv_lhs=>
  rw[show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 Kj]
 conv_rhs=>
  rw[show (2:ℕ)=(X-C r1:L[X]).natDegree+(X-C r2:L[X]).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 Fo7]
 rw[N1,N2,T4,T7,
  Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 Kj,
  Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 Kj,
  Polynomial.resultant_X_sub_C_right ΨL 5 r1 Fo7,
  Polynomial.resultant_X_sub_C_right ΨL 5 r2 Fo7,Dbq]
 simp only[one_pow,one_mul]
 have P6:∀ (u r:L),u^2=r->(G.map ι).eval r=0 ->
   (ι s)^2*(f0L.eval u)^2=ΨL.eval r:=by
  intro u r hu hr
  have O0:f0L.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
   simp only[f0L,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
    Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,hu]
  have Vv:ΨL.eval r=(ι s)^2*((E.map ι).eval r)^2+r*((G.map ι).eval r+ι s*(O.map ι).eval r)^2:=by
   simp only[ΨL,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_pow]
  rw[O0,Vv,hr,zero_add]
  have LP:(2:L)=0:=CharTwo.two_eq_zero
  calc
   (ι s)^2*((E.map ι).eval r+u*(O.map ι).eval r)^2
    =(ι s)^2*(((E.map ι).eval r)^2+2*(E.map ι).eval r*(u*(O.map ι).eval r)+
      u^2*((O.map ι).eval r)^2):=by ring
   _=(ι s)^2*((E.map ι).eval r)^2+r*(ι s*(O.map ι).eval r)^2:=by
     rw[LP,hu];ring
 have N9:(G.map ι).eval r1=0:=by rw[K8];simp
 have NL:(G.map ι).eval r2=0:=by rw[K8];simp
 have h1:=P6 α r1 LI N9
 have h2:=P6 β r2 LL NL
 calc
  ι s^4*(ι g2^5*(f0L.eval α^2*f0L.eval β^2))
   =ι g2^5*((ι s^2*f0L.eval α^2)*(ι s^2*f0L.eval β^2)):=by ring
  _=ι g2^5*(ΨL.eval r1*ΨL.eval r2):=by rw[h1,h2]
theorem Rmw
  (P0 P1 P2 C0 C1 C2 B0 B1 B2 p c b xVar M21 M20 M10:K)
  (hp:p≠0) (hg2:C2+xVar*B2≠0)
  (Lw:p*P0+c*C0+b*B0=0)
  (Nn:p*P1+c*C1+b*B1=0)
  (Nr:p*P2+c*C2+b*B2=0)
  (EzV:p*M21=C2*B1+C1*B2)
  (Nt:p*M20=C2*B0+C0*B2)
  (Gpq:p*M10=C1*B0+C0*B1):
  let g0:=C0+xVar*B0
  let g1:=C1+xVar*B1
  let g2:=C2+xVar*B2
  let BtL:=b+xVar*c
  let E:K[X]:=C P0+C P1*X+C P2*X^2
  let O:K[X]:=C B0+C B1*X+C B2*X^2
  let G:K[X]:=C g0+C g1*X+C g2*X^2
  Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4=
   (p^4*g0+p^2*BtL^2*g1+BtL^4*g2)*(M20^2+M21*M10)^2:=by
 intro g0 g1 g2 BtL E O G
 let L:=AlgebraicClosure K
 let ι:K→+*L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have LP:(2:L)=0:=CharTwo.two_eq_zero
 have Dbq:(-1:L)=1:=by rw[CharTwo.neg_eq]
 have XX:ι p≠0:=by simp[hp]
 have K7:ι g2≠0:=(map_ne_zero ι).mpr hg2
 obtain ⟨r1,r2,α,β,LI,LL,Lq,Lg,K8,Ln⟩:=M2e g0 g1 g2 hg2
 apply ι.injective
 rw[<-Polynomial.resultant_map_map]
 set f0L:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 have Kj:f0L.natDegree<=5:=by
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
 rw[show (G.comp (X^2)).map ι=C (ι g2)*((X-C α)^2*(X-C β)^2) from Ln]
 have N1:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have N2:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 rw[Polynomial.resultant_C_mul_right,
  show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
  Polynomial.resultant_mul_right _ _ _ 5 Kj,N1,N2,
  Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 Kj,
  Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 Kj,Dbq]
 simp only[one_pow,one_mul]
 have P7:∀ (u r:L),u^2=r->(G.map ι).eval r=0 ->
   (ι p)^2*(f0L.eval u)^2=((ι p)^2*r+(ι BtL)^2)*((O.map ι).eval r)^2:=by
  intro u r hu hr
  have Wd:ι g0+ι g1*r+ι g2*r^2=0:=by
   simpa [G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using hr
  have U4:ι p*(E.map ι).eval r=ι c*(ι g0+ι g1*r+ι g2*r^2)+ι BtL*(O.map ι).eval r:=by
   have hs0:ι p*ι P0=ι c*ι C0+ι b*ι B0:=by
    have:=congrArg ι Lw;simp only[map_add,map_mul,map_zero] at this
    have AyQ:=congrArg (·+(ι c*ι C0+ι b*ι B0)) this
    have M8:(ι c*ι C0+ι b*ι B0)+(ι c*ι C0+ι b*ι B0)=0:=CharTwo.add_self_eq_zero _
    linear_combination AyQ-M8
   have hs1:ι p*ι P1=ι c*ι C1+ι b*ι B1:=by
    have:=congrArg ι Nn;simp only[map_add,map_mul,map_zero] at this
    have AyQ:=congrArg (·+(ι c*ι C1+ι b*ι B1)) this
    have M8:(ι c*ι C1+ι b*ι B1)+(ι c*ι C1+ι b*ι B1)=0:=CharTwo.add_self_eq_zero _
    linear_combination AyQ-M8
   have hs2:ι p*ι P2=ι c*ι C2+ι b*ι B2:=by
    have:=congrArg ι Nr;simp only[map_add,map_mul,map_zero] at this
    have AyQ:=congrArg (·+(ι c*ι C2+ι b*ι B2)) this
    have M8:(ι c*ι C2+ι b*ι B2)+(ι c*ι C2+ι b*ι B2)=0:=CharTwo.add_self_eq_zero _
    linear_combination AyQ-M8
   simp only[E,O,g0,g1,g2,BtL,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_add,map_mul]
   have On:∀ t:L,t+t=0:=CharTwo.add_self_eq_zero
   have hz0:ι c*ι xVar*ι B0+ι c*ι xVar*ι B0=0:=On _
   have hz1:ι c*ι xVar*ι B1*r+ι c*ι xVar*ι B1*r=0:=On _
   have hz2:ι c*ι xVar*ι B2*r^2+ι c*ι xVar*ι B2*r^2=0:=On _
   linear_combination hs0+r*hs1+r^2*hs2-hz0-hz1-hz2
  have V3:ι p*f0L.eval u=(ι p*u+ι BtL)*(O.map ι).eval r:=by
   have O0:f0L.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
    simp only[f0L,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
     Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,hu]
   rw[O0,mul_add,U4,Wd,mul_zero,zero_add];ring
  have hsq:(ι p*u+ι BtL)^2=(ι p)^2*r+(ι BtL)^2:=by
   calc
    (ι p*u+ι BtL)^2=(ι p)^2*u^2+2*(ι p*u)*ι BtL+(ι BtL)^2:=by ring
    _=(ι p)^2*r+(ι BtL)^2:=by rw[LP,hu];ring
  calc
   (ι p)^2*(f0L.eval u)^2=(ι p*f0L.eval u)^2:=by ring
   _=((ι p*u+ι BtL)*(O.map ι).eval r)^2:=by rw[V3]
   _=((ι p)^2*r+(ι BtL)^2)*((O.map ι).eval r)^2:=by rw[mul_pow,hsq]
 have N9:(G.map ι).eval r1=0:=by rw[K8];simp
 have NL:(G.map ι).eval r2=0:=by rw[K8];simp
 have DeV:=P7 α r1 LI N9
 have Vn:=P7 β r2 LL NL
 have Wl:ι g2*((ι p)^2*r1+(ι BtL)^2)*((ι p)^2*r2+(ι BtL)^2)=
   (ι p)^4*ι g0+(ι p)^2*(ι BtL)^2*ι g1+(ι BtL)^4*ι g2:=by
  have h1:ι g2*(r1+r2)=ι g1:=by rw[Lq,mul_div_cancel₀ _ K7]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[Lg,mul_div_cancel₀ _ K7]
  linear_combination (ι p)^4*h2+(ι p)^2*(ι BtL)^2*h1
 have X3:(ι g2)^2*(O.map ι).eval r1*(O.map ι).eval r2=
   (ι p)^2*((ι M20)^2+ι M21*ι M10):=by
  have h1:ι g2*(r1+r2)=ι g1:=by rw[Lq,mul_div_cancel₀ _ K7]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[Lg,mul_div_cancel₀ _ K7]
  have M9:(ι g2)^2*(r1^2+r2^2)=(ι g1)^2:=by
   have:(r1+r2)^2=r1^2+r2^2:=by
    calc
     (r1+r2)^2=r1^2+2*r1*r2+r2^2:=by ring
     _=r1^2+r2^2:=by rw[LP];ring
   calc
    (ι g2)^2*(r1^2+r2^2)=(ι g2*(r1+r2))^2:=by rw[mul_pow,this]
    _=(ι g1)^2:=by rw[h1]
  have Wf:(O.map ι).eval r1=ι B0+ι B1*r1+ι B2*r1^2:=by
   simp[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have Wg:(O.map ι).eval r2=ι B0+ι B1*r2+ι B2*r2^2:=by
   simp[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have UD:ι g2*ι B1+ι g1*ι B2=ι p*ι M21:=by
   have:=congrArg ι EzV;simp only[map_add,map_mul] at this
   simp only[g1,g2,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B2*ι B1)
   linear_combination -this+hz
  have U7:ι g2*ι B0+ι g0*ι B2=ι p*ι M20:=by
   have:=congrArg ι Nt;simp only[map_add,map_mul] at this
   simp only[g0,g2,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B2*ι B0)
   linear_combination -this+hz
  have U6:ι g1*ι B0+ι g0*ι B1=ι p*ι M10:=by
   have:=congrArg ι Gpq;simp only[map_add,map_mul] at this
   simp only[g0,g1,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B1*ι B0)
   linear_combination -this+hz
  rw[Wf,Wg]
  have DSz:(ι g2)^2*(ι B0+ι B1*r1+ι B2*r1^2)*(ι B0+ι B1*r2+ι B2*r2^2)=
    (ι g2*ι B0+ι g0*ι B2)^2+(ι g2*ι B1+ι g1*ι B2)*(ι g1*ι B0+ι g0*ι B1):=by
   have h2m:∀ t:L,2*t=0:=fun t=>by rw[LP,zero_mul]
   have hz1:=h2m (ι g2*ι g0*ι B0*ι B2)
   have hz2:=h2m (ι g2*ι g1*ι g0*ι B1*ι B2)
   have Rd:(ι g2)^2*(r1*r2*(r1+r2))=ι g0*ι g1:=by
    calc
     (ι g2)^2*(r1*r2*(r1+r2))=(ι g2*(r1*r2))*(ι g2*(r1+r2)):=by ring
     _=ι g0*ι g1:=by rw[h2,h1]
   have SE:(ι g2)^2*(r1*r2)^2=(ι g0)^2:=by
    calc
     (ι g2)^2*(r1*r2)^2=(ι g2*(r1*r2))^2:=by ring
     _=(ι g0)^2:=by rw[h2]
   have Drq:(ι g2)^2*(ι B0+ι B1*r1+ι B2*r1^2)*(ι B0+ι B1*r2+ι B2*r2^2)=
     (ι g2)^2*(ι B0)^2+ι g2*ι B0*ι B1*(ι g2*(r1+r2))+
     ι B0*ι B2*((ι g2)^2*(r1^2+r2^2))+ι g2*(ι B1)^2*(ι g2*(r1*r2))+
     ι B1*ι B2*((ι g2)^2*(r1*r2*(r1+r2)))+(ι B2)^2*((ι g2)^2*(r1*r2)^2):=by ring
   rw[Drq,h1,h2,M9,Rd,SE]
   linear_combination -hz1
  rw[DSz,U7,UD,U6];ring
 apply mul_left_cancel₀ (pow_ne_zero 4 XX)
 simp only[map_mul,map_add,map_pow]
 calc
  ι p^4*(ι g2^5*(f0L.eval α^2*f0L.eval β^2))
   =ι g2^5*((ι p^2*f0L.eval α^2)*(ι p^2*f0L.eval β^2)):=by ring
  _=ι g2^5*((((ι p)^2*r1+(ι BtL)^2)*((O.map ι).eval r1)^2)*
     (((ι p)^2*r2+(ι BtL)^2)*((O.map ι).eval r2)^2)):=by rw[DeV,Vn]
  _=(ι g2*((ι p)^2*r1+(ι BtL)^2)*((ι p)^2*r2+(ι BtL)^2))*
     ((ι g2)^2*(O.map ι).eval r1*(O.map ι).eval r2)^2:=by ring
  _=((ι p)^4*ι g0+(ι p)^2*(ι BtL)^2*ι g1+(ι BtL)^4*ι g2)*
     ((ι p)^2*((ι M20)^2+ι M21*ι M10))^2:=by rw[Wl,X3]
  _=ι p^4*(((ι p)^4*ι g0+(ι p)^2*(ι BtL)^2*ι g1+(ι BtL)^4*ι g2)*
     ((ι M20)^2+ι M21*ι M10)^2):=by ring
end QuadResultant
lemma SjZ {K:Type*} [Field K] [CharP K 2]
  (ι:Fld[X]→+*K) (hι:Function.Injective ι)
  (K5 K4 K6 K2 Ψ:Nd Fld)
  (MM:K5.natDegree<=2) (MN:K4.natDegree<=2) (CyX:K2.natDegree<=2)
  (Md:K2.coeff 2≠0)
  (Mx:K2+C X*K4=K6)
  (To:Ψ=C (X^2)*K5^2+X*K6^2):
  X^4*Polynomial.resultant (K5.comp (X^2)+X*K4.comp (X^2)) (K2.comp (X^2)) 5 4=
   Polynomial.resultant Ψ K2 5 2:=by
 apply hι
 rw[map_mul,map_pow,<-Polynomial.resultant_map_map,<-Polynomial.resultant_map_map]
 have Sq:K2=C (K2.coeff 0)+C (K2.coeff 1)*X+C (K2.coeff 2)*X^2:=by
  ext m;cases m with
  | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
  | succ m'=>cases m' with
   | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
   | succ m''=>cases m'' with
    | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
    | succ m'''=>
      rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt CyX (by omega))]
      simp[coeff_C,coeff_X,coeff_X_pow]
 have hid:=Rmv (K5.map ι) (K4.map ι)
  (ι (K2.coeff 0)) (ι (K2.coeff 1)) (ι (K2.coeff 2)) (ι X)
  (by intro h0;exact Md (hι (by rw[map_zero];exact h0)))
  (natDegree_map_le.trans MM) (natDegree_map_le.trans MN)
 have Gb5:K2.map ι=C (ι (K2.coeff 0))+C (ι (K2.coeff 1))*X+C (ι (K2.coeff 2))*X^2:=by
  conv_lhs=>rw[Sq]
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have TR:(K5.comp (X^2)+X*K4.comp (X^2)).map ι=
   (K5.map ι).comp (X^2)+X*(K4.map ι).comp (X^2):=by
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow]
 have TT:(K2.comp (X^2)).map ι=(K2.map ι).comp (X^2):=by
  simp[Polynomial.map_comp,Polynomial.map_pow]
 have Tq:Ψ.map ι=C ((ι X)^2)*(K5.map ι)^2+X*(K2.map ι+C (ι X)*K4.map ι)^2:=by
  have Sn:K6.map ι=K2.map ι+C (ι X)*K4.map ι:=by
   rw[<-Mx];simp[Polynomial.map_add,Polynomial.map_mul]
  rw[To,<-Sn];simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 rw[TR,TT,Tq,Gb5]
 exact hid
lemma SCV {K:Type*} [Field K]
  (ι:Fld[X]→+*K) (hι:Function.Injective ι)
  (FKX:∀ x:K,∃ n d:Fld[X],d≠0/\x*ι d=ι n)
  (M:Matrix (Fin 3) (Fin 3) Fld[X]) (N7:M.det=0):
  ∃ p0 c0 b0:Fld[X],
   (p0≠0\/c0≠0\/b0≠0)/\
   ∀ j:Fin 3,p0*M j 0+c0*M j 1+b0*M j 2=0:=by
 let MK:Matrix (Fin 3) (Fin 3) K:=M.map ι
 have Ua:MK.det=0:=by
  change (ι.mapMatrix M).det=0
  rw[<-RingHom.map_det,N7,map_zero]
 obtain ⟨v,hv_ne,hv_mul⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr Ua
 obtain ⟨n0,d0,hd0_ne,hd0⟩:=FKX (v 0)
 obtain ⟨n1,d1,HaA,hd1⟩:=FKX (v 1)
 obtain ⟨n2,d2,hd2_ne,hd2⟩:=FKX (v 2)
 set p0:Fld[X]:=n0*d1*d2
 set c0:Fld[X]:=d0*n1*d2
 set b0:Fld[X]:=d0*d1*n2
 refine ⟨p0,c0,b0,?_,?_⟩
 .by_contra A3f;push Not at A3f
  rcases A3f with ⟨hp0,hc0,hb0⟩
  apply hv_ne;ext r;fin_cases r
  .have Sf:n0=0:=by
    rcases mul_eq_zero.mp hp0 with h | h
    .exact (mul_eq_zero.mp h).resolve_right HaA
    .exact absurd h hd2_ne
   rw[Sf,map_zero] at hd0
   exact (mul_eq_zero.mp hd0).resolve_right (fun h=>hd0_ne (hι (by rw[map_zero];exact h)))
  .have TI:n1=0:=by
    rcases mul_eq_zero.mp hc0 with h | h
    .exact (mul_eq_zero.mp h).resolve_left hd0_ne
    .exact absurd h hd2_ne
   rw[TI,map_zero] at hd1
   exact (mul_eq_zero.mp hd1).resolve_right (fun h=>HaA (hι (by rw[map_zero];exact h)))
  .have hn2:n2=0:=by
    rcases mul_eq_zero.mp hb0 with h | h
    .exact absurd h (mul_ne_zero hd0_ne HaA)
    .exact h
   rw[hn2,map_zero] at hd2
   exact (mul_eq_zero.mp hd2).resolve_right (fun h=>hd2_ne (hι (by rw[map_zero];exact h)))
 .intro j
  apply hι;rw[map_zero,map_add,map_add,map_mul ι p0,map_mul ι c0,map_mul ι b0]
  have B6i:=congrFun hv_mul j
  simp only[Matrix.mulVec,dotProduct,Fin.sum_univ_three,MK,Matrix.map_apply,Pi.zero_apply] at B6i
  have hm:=congrArg (·*(ι d0*ι d1*ι d2)) B6i
  rw[zero_mul] at hm
  have h0':ι p0=v 0*(ι d0*ι d1*ι d2):=by dsimp[p0];simp only[map_mul];rw[<-hd0];ring
  have h1':ι c0=v 1*(ι d0*ι d1*ι d2):=by dsimp[c0];simp only[map_mul];rw[<-hd1];ring
  have h2':ι b0=v 2*(ι d0*ι d1*ι d2):=by dsimp[b0];simp only[map_mul];rw[<-hd2];ring
  rw[h0',h1',h2']
  linear_combination hm
lemma IB1 {K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]} (h:∀ d:K[X],d∣a→d∣b->IsUnit d):IsCoprime a b:=by
 have hu:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain ⟨u,hu'⟩:=hu
 have CAi:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw[<-hu'] at CAi
 refine ⟨EuclideanDomain.gcdA a b*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:K[X]ˣ),?_⟩
 calc
  EuclideanDomain.gcdA a b*↑u⁻¹*a+EuclideanDomain.gcdB a b*↑u⁻¹*b
   =(a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b)*↑u⁻¹:=by ring
  _=↑u*↑u⁻¹:=by rw[<-CAi]
  _=1:=Units.mul_inv u
end
section
lemma Rqw {K:Type*} [Field K] [DecidableEq K]
  {p0 c0 b0:K[X]} (DS0:p0≠0\/c0≠0\/b0≠0):
  ∃ g p c b:K[X],
   g≠0/\p0=g*p/\c0=g*c/\b0=g*b/\
   (p≠0\/c≠0\/b≠0)/\(∀ d:K[X],d∣p→d∣c→d∣b->IsUnit d):=by
 obtain ⟨g,hg_eq⟩:∃ g:K[X],g=EuclideanDomain.gcd p0 (EuclideanDomain.gcd c0 b0):=⟨_,rfl⟩
 have BML:g≠0:=by
  intro hg0
  rw[hg_eq] at hg0
  have h1:=EuclideanDomain.gcd_eq_zero_iff.mp hg0
  have h2:=EuclideanDomain.gcd_eq_zero_iff.mp h1.2
  rcases DS0 with h | h | h
  .exact h h1.1
  .exact h h2.1
  .exact h h2.2
 have V2:g∣p0:=by rw[hg_eq];exact EuclideanDomain.gcd_dvd_left p0 (EuclideanDomain.gcd c0 b0)
 have Gpy:g∣c0:=by rw[hg_eq];exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd c0 b0)).trans (EuclideanDomain.gcd_dvd_left c0 b0)
 have V1:g∣b0:=by rw[hg_eq];exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd c0 b0)).trans (EuclideanDomain.gcd_dvd_right c0 b0)
 rcases V2 with ⟨p,hp⟩
 rcases Gpy with ⟨c,hc⟩
 rcases V1 with ⟨b,hb⟩
 refine ⟨g,p,c,b,BML,hp,hc,hb,?_,?_⟩
 .rcases DS0 with h | h | h
  .left;intro hp0;rw[hp0,mul_zero] at hp;exact h hp
  .right;left;intro hc0;rw[hc0,mul_zero] at hc;exact h hc
  .right;right;intro hb0;rw[hb0,mul_zero] at hb;exact h hb
 .intro d hdp hdc hdb
  have T2:g*d∣g:=by
   conv_rhs=>rw[hg_eq]
   apply EuclideanDomain.dvd_gcd
   .rw[hp];exact mul_dvd_mul_left g hdp
   .apply EuclideanDomain.dvd_gcd
    .rw[hc];exact mul_dvd_mul_left g hdc
    .rw[hb];exact mul_dvd_mul_left g hdb
  rcases T2 with ⟨u,hu⟩
  have hdu:d*u=1:=mul_left_cancel₀ BML (by
   calc
    g*(d*u)=g*d*u:=by ring
    _=g:=hu.symm
    _=g*1:=(mul_one g).symm)
  exact isUnit_iff_exists_inv.mpr ⟨u,hdu⟩
lemma ReF {K:Type*} [Field K] [DecidableEq K]
  {p c b N X1 X2:K[X]} (hp:p≠0)
  (BHW:∀ d:K[X],d∣p→d∣c→d∣b->IsUnit d)
  (hpc:p*X1=c*N) (hpb:p*X2=b*N):p∣N:=by
 obtain ⟨g,hg_eq⟩:∃ g:K[X],g=EuclideanDomain.gcd p N:=⟨_,rfl⟩
 have BML:g≠0:=fun h0=>hp (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
 rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left p N) with ⟨p',hp'⟩
 rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right p N) with ⟨N',hN'⟩
 have P9:IsCoprime p' N':=by
  have CAi:g=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=
   hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab p N)
  refine ⟨EuclideanDomain.gcdA p N,EuclideanDomain.gcdB p N,?_⟩
  apply mul_left_cancel₀ BML
  calc
   g*(EuclideanDomain.gcdA p N*p'+EuclideanDomain.gcdB p N*N')
    =(g*p')*EuclideanDomain.gcdA p N+(g*N')*EuclideanDomain.gcdB p N:=by ring
   _=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=by rw[<-hp',<-hN']
   _=g:=CAi.symm
   _=g*1:=(mul_one g).symm
 have Uh:p'∣c:=by
  have hd:p'∣c*N':=by
   refine ⟨X1,?_⟩
   apply mul_left_cancel₀ BML
   calc
    g*(c*N')=c*(g*N'):=by ring
    _=c*N:=by rw[<-hN']
    _=p*X1:=hpc.symm
    _=g*(p'*X1):=by rw[hp'];ring
  exact P9.dvd_of_dvd_mul_right hd
 have Ug:p'∣b:=by
  have hd:p'∣b*N':=by
   refine ⟨X2,?_⟩
   apply mul_left_cancel₀ BML
   calc
    g*(b*N')=b*(g*N'):=by ring
    _=b*N:=by rw[<-hN']
    _=p*X2:=hpb.symm
    _=g*(p'*X2):=by rw[hp'];ring
  exact P9.dvd_of_dvd_mul_right hd
 have Uj:IsUnit p':=BHW p' ⟨g,by rw[hp',mul_comm]⟩ Uh Ug
 obtain ⟨u,hu⟩:=Uj
 refine ⟨(u⁻¹:K[X]ˣ)*N',?_⟩
 calc
  N=g*N':=hN'
  _=g*(↑u*↑u⁻¹)*N':=by rw[Units.mul_inv,mul_one]
  _=(g*↑u)*(↑u⁻¹*N'):=by ring
  _=p*(↑u⁻¹*N'):=by rw[hu,<-hp']
lemma ReE {K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]} (h:a^2∣b^2):a∣b:=by
 by_cases ha:a=0
 .subst ha;simp at h;rw[h]
 .obtain ⟨g,hg_eq⟩:∃ g:K[X],g=EuclideanDomain.gcd a b:=⟨_,rfl⟩
  have BML:g≠0:=fun h0=>ha (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left a b) with ⟨a',ha'⟩
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right a b) with ⟨b',hb'⟩
  have BHW:IsCoprime a' b':=by
   have CAi:g=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=
    hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab a b)
   refine ⟨EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
   apply mul_left_cancel₀ BML
   calc
    g*(EuclideanDomain.gcdA a b*a'+EuclideanDomain.gcdB a b*b')
     =(g*a')*EuclideanDomain.gcdA a b+(g*b')*EuclideanDomain.gcdB a b:=by ring
    _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by rw[<-ha',<-hb']
    _=g:=CAi.symm
    _=g*1:=(mul_one g).symm
  have hd2:a'^2∣b'^2:=by
   rcases h with ⟨w,hw⟩
   refine ⟨w,mul_left_cancel₀ (pow_ne_zero 2 BML) ?_⟩
   calc
    g^2*b'^2=(g*b')^2:=by ring
    _=b^2:=by rw[<-hb']
    _=a^2*w:=hw
    _=(g*a')^2*w:=by rw[ha']
    _=g^2*(a'^2*w):=by ring
  have hu:IsUnit a':=BHW.pow_right.isUnit_of_dvd' dvd_rfl ((dvd_pow_self a' (by norm_num)).trans hd2)
  obtain ⟨u,hu'⟩:=hu
  refine ⟨(u⁻¹:K[X]ˣ)*b',?_⟩
  calc
   b=g*b':=hb'
   _=g*(↑u*↑u⁻¹)*b':=by rw[Units.mul_inv,mul_one]
   _=(g*↑u)*(↑u⁻¹*b'):=by ring
   _=a*(↑u⁻¹*b'):=by rw[hu',<-ha']
lemma S1p {K:Type*} [Field K] [CharP K 2]
  (ι:Fld[X]→+*K) (hι:Function.Injective ι)
  (P0 P1 P2 C0 C1 C2 B0 B1 B2 p c b M21 M20 M10:Fld[X])
  (hp:p≠0) (hg2:C2.comp (X^2)+X*B2.comp (X^2)≠0)
  (Lw:p*P0+c*C0+b*B0=0)
  (Nn:p*P1+c*C1+b*B1=0)
  (Nr:p*P2+c*C2+b*B2=0)
  (EzV:p*M21=C2*B1+C1*B2)
  (Nt:p*M20=C2*B0+C0*B2)
  (Gpq:p*M10=C1*B0+C0*B1):
  let g0:=C0.comp (X^2)+X*B0.comp (X^2)
  let g1:=C1.comp (X^2)+X*B1.comp (X^2)
  let g2:=C2.comp (X^2)+X*B2.comp (X^2)
  let R:=b.comp (X^2)+X*c.comp (X^2)
  let f0:Nd Fld:=
   (C (P0.comp (X^2))+C (P1.comp (X^2))*X+C (P2.comp (X^2))*X^2).comp (X^2)+
   X*(C (B0.comp (X^2))+C (B1.comp (X^2))*X+C (B2.comp (X^2))*X^2).comp (X^2)
  let f1:Nd Fld:=(C g0+C g1*X+C g2*X^2).comp (X^2)
  Polynomial.resultant f0 f1 5 4=
   (p.comp (X^2)^4*g0+p.comp (X^2)^2*R^2*g1+R^4*g2)*
   ((M20^2+M21*M10).comp (X^2))^2:=by
 intro g0 g1 g2 R f0 f1
 apply hι
 rw[<-Polynomial.resultant_map_map]
 have Bu4:ι (p.comp (X^2))≠0:=fun h0=>
  hp ((uhb p).mp (hι (by rw[map_zero];exact h0)))
 have Td:ι (C2.comp (X^2))+ι X*ι (B2.comp (X^2))≠0:=by
  intro h0;apply hg2;apply hι
  rw[map_add,map_mul,map_zero];exact h0
 have Mo:∀ Pj Cj Bj:Fld[X],p*Pj+c*Cj+b*Bj=0 ->
   ι (p.comp (X^2))*ι (Pj.comp (X^2))+ι (c.comp (X^2))*ι (Cj.comp (X^2))+
   ι (b.comp (X^2))*ι (Bj.comp (X^2))=0:=fun Pj Cj Bj h=>by
  rw[<-map_mul,<-map_mul,<-map_mul,<-map_add,<-map_add,<-mul_comp,<-mul_comp,<-mul_comp,
   <-add_comp,<-add_comp,h,zero_comp,map_zero]
 have Mp:∀ Ca Ba Cb Bb M:Fld[X],p*M=Ca*Bb+Cb*Ba ->
   ι (p.comp (X^2))*ι (M.comp (X^2))=
   ι (Ca.comp (X^2))*ι (Bb.comp (X^2))+ι (Cb.comp (X^2))*ι (Ba.comp (X^2)):=fun Ca Ba Cb Bb M hM=>by
  rw[<-map_mul,<-map_mul,<-map_mul,<-map_add,<-mul_comp,<-mul_comp,<-mul_comp,<-add_comp,hM]
 have hid:=Rmw
  (ι (P0.comp (X^2))) (ι (P1.comp (X^2))) (ι (P2.comp (X^2)))
  (ι (C0.comp (X^2))) (ι (C1.comp (X^2))) (ι (C2.comp (X^2)))
  (ι (B0.comp (X^2))) (ι (B1.comp (X^2))) (ι (B2.comp (X^2)))
  (ι (p.comp (X^2))) (ι (c.comp (X^2))) (ι (b.comp (X^2))) (ι X)
  (ι (M21.comp (X^2))) (ι (M20.comp (X^2))) (ι (M10.comp (X^2)))
  Bu4 Td
  (Mo P0 C0 B0 Lw) (Mo P1 C1 B1 Nn) (Mo P2 C2 B2 Nr)
  (Mp C2 B2 C1 B1 M21 EzV) (Mp C2 B2 C0 B0 M20 Nt) (Mp C1 B1 C0 B0 M10 Gpq)
 have Ut:f0.map ι=
   (C (ι (P0.comp (X^2)))+C (ι (P1.comp (X^2)))*X+C (ι (P2.comp (X^2)))*X^2).comp (X^2)+
   X*(C (ι (B0.comp (X^2)))+C (ι (B1.comp (X^2)))*X+C (ι (B2.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[f0]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
 have Uv:f1.map ι=
   (C (ι (C0.comp (X^2))+ι X*ι (B0.comp (X^2)))+
    C (ι (C1.comp (X^2))+ι X*ι (B1.comp (X^2)))*X+
    C (ι (C2.comp (X^2))+ι X*ι (B2.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[f1,g0,g1,g2]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X,map_add,map_mul]
 rw[Ut,Uv,hid]
 simp only[g0,g1,g2,R,add_comp,mul_comp,pow_comp,map_add,map_mul,map_pow]
lemma SlP {R:Type*} [CommRing R] [CharP R 2]
  (p c b x y y2 y4 P0 P1 P2 C0 C1 C2 B0 B1 B2 M21 M20 M10:R)
  (EMz:p*M21=C2*B1+C1*B2) (EMv:c*M21=P2*B1+P1*B2) (Nz:b*M21=P2*C1+P1*C2)
  (F1t:p*M20=C2*B0+C0*B2) (F1o:c*M20=P2*B0+P0*B2) (Us:b*M20=P2*C0+P0*C2)
  (F1s:p*M10=C1*B0+C0*B1) (EMu:c*M10=P1*B0+P0*B1) (Ur:b*M10=P1*C0+P0*C1):
  let K9:=B0+y2*B1+y4*B2
  let L5:=P0+y2*P1+y4*P2+y*K9
  let L6:=P1+y*B1
  let L7:=P2+y*B2
  let L8:=C0+y2*C1+y4*C2+x*K9
  let L9:=C1+x*B1
  let LC:=C2+x*B2
  let Ush:=b+x*c+y*p
  let DFR:=M20+y2*M21
  let CjB:=M10+y4*M21
  (p*M21=LC*B1+L9*B2/\
   c*M21=L7*B1+L6*B2/\
   Ush*M21=L7*L9+L6*LC)/\
  (p*DFR=LC*K9+L8*B2/\
   c*DFR=L7*K9+L5*B2/\
   Ush*DFR=L7*L8+L5*LC)/\
  (p*CjB=L9*K9+L8*B1/\
   c*CjB=L6*K9+L5*B1/\
   Ush*CjB=L6*L8+L5*L9):=by
 intro K9 L5 L6 L7 L8 L9 LC Ush DFR CjB
 have h2z:∀ f:R,f+f=0:=CharTwo.add_self_eq_zero
 dsimp only[K9,L5,L6,L7,L8,L9,LC,Ush,DFR,CjB]
 refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
 .linear_combination EMz-h2z (x*B2*B1)
 .linear_combination EMv-h2z (y*B2*B1)
 .linear_combination Nz+x*EMv+y*EMz-h2z (x*y*B2*B1)
 .linear_combination F1t+y2*EMz-h2z (y4*C2*B2)-h2z (x*B2*(B0+y2*B1+y4*B2))
 .linear_combination F1o+y2*EMv-h2z (y4*P2*B2)-h2z (y*B2*(B0+y2*B1+y4*B2))
 .linear_combination Us+x*F1o+y*F1t+y2*(Nz+x*EMv+y*EMz) -
   h2z (y4*P2*C2)-h2z (x*y4*P2*B2)-h2z (y*y4*C2*B2) -
   h2z (x*y*B2*(B0+y2*B1+y4*B2))
 .have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination F1s+y4*EMz -
   (y2*C1*B1+x*B1*(B0+y2*B1+y4*B2))*h2
 .have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination EMu+y4*EMv -
   (y2*P1*B1+y*B1*(B0+y2*B1+y4*B2))*h2
 .have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination Ur+x*EMu+y*F1s+
   y4*(Nz+x*EMv+y*EMz) -
   (y2*P1*C1+x*y2*P1*B1+y*y2*C1*B1+
    x*y*B1*(B0+y2*B1+y4*B2))*h2
structure Mt where
 Mg:ℕ
 ARc:5*wY<=Mg+1
 ByD:Mg+1<6*wY
 WZ:UK wY Mg 1->Fld
 y:Idx->Fld
 k:Idx->ℕ
 Amv:∀ i:Idx,
  AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i)
 P:Fld[X]
 Azg:P.natDegree<=wY
 Az:Finset Idx
 A5a:A<=Az.card
 BSG:∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i
 A1m:ABm (∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1) P=0
 GWb:((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1).natDegree=4
 FnF:Polynomial.resultant
   ((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 0)
   ((∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1) 5 4≠0
namespace Mt
variable (D:Mt)
noncomputable def F:Wa Fld:=
 ∑ e:UK wY D.Mg 1,cC (D.WZ e)*ucS e.1
noncomputable def f0:Nd Fld:=D.F.coeff 0
noncomputable def f1:Nd Fld:=D.F.coeff 1
noncomputable def APd:Fld[X]:=Polynomial.resultant D.f0 D.f1 5 4
lemma Brg (_:Mt):0<wY:=by norm_num[wY]
noncomputable def Pj (j:Fin 3):Fld[X]:=
 ∑ e:UK wY D.Mg 1,
  if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.WZ e) else 0
noncomputable def Cj (j:Fin 3):Fld[X]:=
 ∑ e:UK wY D.Mg 1,
  if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.WZ e) else 0
noncomputable def Bj (j:Fin 3):Fld[X]:=
 ∑ e:UK wY D.Mg 1,
  if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.WZ e) else 0
noncomputable def gj (j:Fin 3):Fld[X]:=
 (D.Cj j).comp (X^2)+X*(D.Bj j).comp (X^2)
lemma IBO (e:UK wY D.Mg 1):e.1.2.2.1<3:=by
 have hm:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 have hhi:=D.ByD
 have hw:1<=wY:=by norm_num[wY]
 have W2:2*e.1.2.2.1*wY<=D.Mg:=by omega
 nlinarith only[W2,hhi,hw]
lemma IeG (j:Fin 3) (a:ℕ):
  (D.Pj j).coeff a=∑ e:UK wY D.Mg 1,
   if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.WZ e else 0:=by
 unfold Pj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
lemma IeF (j:Fin 3) (a:ℕ):
  (D.Cj j).coeff a=∑ e:UK wY D.Mg 1,
   if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.WZ e else 0:=by
 unfold Cj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
lemma EWb (j:Fin 3) (a:ℕ):
  (D.Bj j).coeff a=∑ e:UK wY D.Mg 1,
   if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.WZ e else 0:=by
 unfold Bj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
attribute [irreducible] Pj Cj Bj
lemma ulA (j:Fin 3):2*(D.Pj j).natDegree<=D.Mg-2*j.val*wY:=by
 by_cases h0:D.Pj j=0
 .simp[h0]
 .have hnz:(D.Pj j).coeff (D.Pj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[IeG] at hnz
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at he with hc
  .have hm:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   simp only[zero_mul,zero_add] at hm
   omega
  .exact absurd rfl he
lemma uu1 (j:Fin 3):
  2*(D.Cj j).natDegree<=D.Mg+1-(2*j.val+1)*wY:=by
 by_cases h0:D.Cj j=0
 .simp[h0]
 .have hnz:(D.Cj j).coeff (D.Cj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[IeF] at hnz
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at he with hc
  .have hm:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   have hw:1<=wY:=by norm_num[wY]
   have W1:1<=(2*j.val+1)*wY:=by nlinarith only[hw]
   have Bmh:1*(wY-1)+0*wY+2*j.val*wY=(2*j.val+1)*wY-1:=by
    zify [hw,W1];ring
   omega
  .exact absurd rfl he
lemma utJ (j:Fin 3):
  2*(D.Bj j).natDegree<=D.Mg-(2*j.val+1)*wY:=by
 by_cases h0:D.Bj j=0
 .simp[h0]
 .have hnz:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[EWb] at hnz
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at he with hc
  .have hm:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   simp only[zero_mul,zero_add] at hm
   have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
   omega
  .exact absurd rfl he
lemma IBY (hB2:D.Bj 2≠0):5*wY<=D.Mg:=by
 have hnz:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr hB2
 rw[EWb] at hnz
 obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
 split_ifs at he with hc
 .have hm:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases hc with ⟨h1,h2,h3,h4⟩
  rw[h1,h2,h3,h4] at hm
  simp only[Fin.val_two,zero_mul,zero_add] at hm
  omega
 .exact absurd rfl he
lemma uh3 (j:Fin 3):
  (D.gj j).natDegree<=D.Mg+1-(2*j.val+1)*wY:=by
 have h1:=D.uu1 j
 have h2:=D.utJ j
 have h3:=ICl (D.Cj j) (D.Bj j)
 change (D.gj j).natDegree<=_ at h3
 have hle:(2*j.val+1)*wY<=D.Mg+1:=by
  have hlo:=D.ARc;have hlt:=j.isLt;nlinarith only[hlo,hlt]
 by_cases hB:D.Bj j=0
 .simp only[hB,↓reduceIte] at h3;omega
 .simp only[hB,↓reduceIte] at h3
  have Hr4:(2*j.val+1)*wY<=D.Mg:=by
   have hnz:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr hB
   rw[EWb] at hnz
   obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   split_ifs at he with hc
   .have hm:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1,h2,h3,h4⟩
    rw[h1,h2,h3,h4] at hm
    simp only[zero_mul,zero_add] at hm
    have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
    omega
   .exact absurd rfl he
  omega
lemma uwq:
  D.f0=∑ j:Fin 3,(C ((D.Pj j).comp (X^2))*X^(2*j.val)+
   C ((D.Bj j).comp (X^2))*X^(2*j.val+1)):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have hL:(D.f0.coeff m).coeff i=((D.F.coeff 0).coeff m).coeff i:=rfl
 rw[hL,show D.F=∑ e:UK wY D.Mg 1,cC (D.WZ e)*ucS e.1 from rfl,
  uha D.Brg]
 rw[udi,udi]
 simp_rw[coeff_add,coeff_C_mul_X_pow]
 by_cases h00:m % 2=0/\i % 2=0
 .simp only[h00,and_self,↓reduceIte]
  have C1L:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i+
    (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i))=
    if hm3:m/2<3 then (D.Pj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
   by_cases hm3:m/2<3
   .rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
    .have hm2:m=2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
     have BZW:m≠2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
     rw[if_pos hm2,if_neg BZW,coeff_zero,add_zero]
     have hi2:i=2*(i/2):=by omega
     conv_lhs=>rw[hi2]
     rw[utY]
    .intro j _ UA
     have h1:m≠2*j.val:=by intro h;apply UA;ext;dsimp;have:=h00.1;omega
     have h2:m≠2*j.val+1:=by have:=h00.1;omega
     rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
    .intro h;exact absurd (Finset.mem_univ _) h
   .rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
    have h1:m≠2*j.val:=by have:=j.isLt;omega
    have h2:m≠2*j.val+1:=by have:=h00.1;omega
    rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
  rw[C1L]
  split_ifs with AEr hm3
  .rw[IeG,Finset.sum_eq_single ⟨(0,0,m/2,i/2),AEr⟩]
   .simp
   .intro e _ UA
    split_ifs with hc
    .exfalso;apply UA;apply Subtype.ext
     rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
    .rfl
   .intro h;exact absurd (Finset.mem_univ _) h
  .exfalso;exact hm3 (D.IBO ⟨(0,0,m/2,i/2),AEr⟩)
  .rw[IeG];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with hc
   .exfalso;apply AEr
    rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
   .rfl
  .rfl
 .simp only[h00,↓reduceIte]
  by_cases TD:m % 2=1/\i % 2=0
  .simp only[TD,and_self,↓reduceIte]
   have C1L:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i+
     (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i))=
     if hm3:m/2<3 then (D.Bj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
    by_cases hm3:m/2<3
    .rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
     .have hm2:m=2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
      have BZW:m≠2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
      rw[if_neg BZW,if_pos hm2,coeff_zero,zero_add]
      have hi2:i=2*(i/2):=by omega
      conv_lhs=>rw[hi2]
      rw[utY]
     .intro j _ UA
      have h1:m≠2*j.val:=by have:=TD.1;omega
      have h2:m≠2*j.val+1:=by intro h;apply UA;ext;dsimp;have:=TD.1;omega
      rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
     .intro h;exact absurd (Finset.mem_univ _) h
    .rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
     have h1:m≠2*j.val:=by have:=TD.1;omega
     have h2:m≠2*j.val+1:=by have:=j.isLt;omega
     rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
   rw[C1L]
   split_ifs with AEr hm3
   .rw[EWb,Finset.sum_eq_single ⟨(0,1,m/2,i/2),AEr⟩]
    .simp
    .intro e _ UA
     split_ifs with hc
     .exfalso;apply UA;apply Subtype.ext
      rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
     .rfl
    .intro h;exact absurd (Finset.mem_univ _) h
   .exfalso;exact hm3 (D.IBO ⟨(0,1,m/2,i/2),AEr⟩)
   .rw[EWb];symm;apply Finset.sum_eq_zero;intro e _
    split_ifs with hc
    .exfalso;apply AEr
     rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
    .rfl
   .rfl
  .simp only[TD,↓reduceIte]
   have O1j:i % 2=1:=by omega
   have U1:¬ (0<(0:ℕ)):=by omega
   simp only[U1,and_false,↓reduceIte]
   symm;apply Finset.sum_eq_zero;intro j _
   have hA:(if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    .rw[show i=2*(i/2)+1 by omega,uvd]
    .simp
   have hB:(if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    .rw[show i=2*(i/2)+1 by omega,uvd]
    .simp
   rw[hA,hB,add_zero]
lemma umE:D.f1=∑ j:Fin 3,C (D.gj j)*X^(2*j.val):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have hL:(D.f1.coeff m).coeff i=((D.F.coeff 1).coeff m).coeff i:=rfl
 rw[hL,show D.F=∑ e:UK wY D.Mg 1,cC (D.WZ e)*ucS e.1 from rfl,
  uha D.Brg]
 rw[udi,udi]
 simp_rw[coeff_C_mul_X_pow]
 have C1L:(∑ j:Fin 3,(if m=2*j.val then D.gj j else 0).coeff i)=
   if hm:m % 2=0/\m/2<3 then
    (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
   else 0:=by
  by_cases hm:m % 2=0/\m/2<3
  .rw[dif_pos hm,Finset.sum_eq_single ⟨m/2,hm.2⟩]
   .have hm2:m=2*(⟨m/2,hm.2⟩:Fin 3).val:=by dsimp;omega
    rw[if_pos hm2]
    exact u6U (D.Cj ⟨m/2,hm.2⟩) (D.Bj ⟨m/2,hm.2⟩) i
   .intro j _ UA
    have h1:m≠2*j.val:=by intro h;apply UA;ext;dsimp;have:=hm.1;omega
    rw[if_neg h1,coeff_zero]
   .intro h;exact absurd (Finset.mem_univ _) h
  .rw[dif_neg hm];apply Finset.sum_eq_zero;intro j _
   have h1:m≠2*j.val:=by have:=j.isLt;omega
   rw[if_neg h1,coeff_zero]
 rw[C1L]
 by_cases h00:m % 2=0/\i % 2=0
 .simp only[h00,and_self,↓reduceIte]
  split_ifs with AEr hm
  .rw[IeF,Finset.sum_eq_single ⟨(1,0,m/2,i/2),AEr⟩]
   .simp
   .intro e _ UA
    split_ifs with hc
    .exfalso;apply UA;apply Subtype.ext
     rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
    .rfl
   .intro h;exact absurd (Finset.mem_univ _) h
  .exfalso;exact hm ⟨trivial,D.IBO ⟨(1,0,m/2,i/2),AEr⟩⟩
  .rw[IeF];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with hc
   .exfalso;apply AEr
    rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
   .rfl
  .rfl
 .simp only[h00,↓reduceIte]
  by_cases TD:m % 2=1/\i % 2=0
  .have N8:¬ (m % 2=0/\m/2<3):=by omega
   rw[dif_neg N8]
   simp only[TD,and_self,↓reduceIte]
   split_ifs with AEr
   .exfalso
    have hm:=(uew wY D.Mg 1 D.Brg 1 1 (m/2) (i/2)).mp AEr
    omega
   .rfl
  .simp only[TD,↓reduceIte]
   by_cases h01:m % 2=0/\i % 2=1/\0<(1:ℕ)
   .have hi0:i % 2≠0:=by omega
    have S5:(if hm:m % 2=0/\m/2<3 then
      (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
      else 0)=if hm:m % 2=0/\m/2<3 then (D.Bj ⟨m/2,hm.2⟩).coeff (i/2) else 0:=by
     split_ifs<;>first | exact absurd ‹_› hi0 | rfl
    rw[S5]
    simp only[h01,and_self,↓reduceIte,Nat.sub_self]
    split_ifs with AEr hm
    .rw[EWb,Finset.sum_eq_single ⟨(0,1,m/2,i/2),AEr⟩]
     .simp
     .intro e _ UA
      split_ifs with hc
      .exfalso;apply UA;apply Subtype.ext
       rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
      .rfl
     .intro h;exact absurd (Finset.mem_univ _) h
    .exfalso;exact hm ⟨trivial,D.IBO ⟨(0,1,m/2,i/2),AEr⟩⟩
    .rw[EWb];symm;apply Finset.sum_eq_zero;intro e _
     split_ifs with hc
     .exfalso;apply AEr
      rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
     .rfl
    .rfl
   .have N8:¬ (m % 2=0/\m/2<3):=by omega
    rw[dif_neg N8]
    simp only[h01,↓reduceIte]
lemma uvp (j:Fin 3):D.f0.coeff (2*j.val)=(D.Pj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 .rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
 .intro m _ UA
  have h1:2*j.val≠2*m.val:=by intro h;apply UA;ext;omega
  have h2:2*j.val≠2*m.val+1:=by omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
 .intro h;exact absurd (Finset.mem_univ _) h
lemma uqE (j:Fin 3):D.f0.coeff (2*j.val+1)=(D.Bj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 .rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
 .intro m _ UA
  have h1:2*j.val+1≠2*m.val:=by omega
  have h2:2*j.val+1≠2*m.val+1:=by intro h;apply UA;ext;omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
 .intro h;exact absurd (Finset.mem_univ _) h
lemma ukh (j:Fin 3):D.f1.coeff (2*j.val)=D.gj j:=by
 rw[D.umE,udi,Finset.sum_eq_single j]
 .rw[coeff_C_mul_X_pow,if_pos rfl]
 .intro m _ UA
  have h1:2*j.val≠2*m.val:=by intro h;apply UA;ext;omega
  rw[coeff_C_mul_X_pow,if_neg h1]
 .intro h;exact absurd (Finset.mem_univ _) h
lemma F9m (m:ℕ) (hm:m % 2=1):D.f1.coeff m=0:=by
 rw[D.umE,udi]
 apply Finset.sum_eq_zero;intro j _
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
lemma uj0:D.f0.natDegree<=5:=by
 rw[D.uwq]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=>?_)
 dsimp only[Function.comp_apply]
 have hj:=j.isLt
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 .exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
 .exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
lemma uhq:D.f1.natDegree=4:=D.GWb
lemma ucc:D.gj 2≠0:=by
 have h4:=D.ukh 2
 change D.f1.coeff 4=D.gj 2 at h4
 rw[<-h4,<-D.uhq]
 exact leadingCoeff_ne_zero.mpr (by intro h0;have hd:=D.uhq;rw[h0,natDegree_zero] at hd;omega)
lemma u0K:D.f1.eval D.P≠0:=by
 intro hf10
 have hF0:D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
  have Bhf:D.F.natDegree<=1:=by
   unfold F
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>?_)
   dsimp only[Function.comp_apply]
   have hm:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   refine natDegree_mul_le.trans ?_
   have h1:(cC (D.WZ e)).natDegree=0:=by unfold cC;simp
   have h2:(ucS (A:=Fld) e.1).natDegree<=e.1.1+e.1.2.1:=by
    unfold ucS cR cY cX
    refine natDegree_mul_le.trans ?_
    have hb:((C X^2:Wa Fld)^e.1.2.2.1).natDegree=0:=by
     rw[<-map_pow,<-map_pow,natDegree_C]
    rw[hb,add_zero]
    refine natDegree_mul_le.trans ?_
    have ha:((C (C X)^2:Wa Fld)^e.1.2.2.2).natDegree=0:=by
     rw[<-map_pow,<-map_pow,natDegree_C]
    rw[ha,add_zero]
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
    refine natDegree_pow_le.trans ?_
    have ASi:(C X+C (C X)*X:Wa Fld).natDegree<=1:=
     (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    nlinarith
   omega
  have EZq:D.F=C D.f0+C D.f1*X:=by
   apply Polynomial.ext;intro m;cases m with
   | zero=>simp[f0,f1]
   | succ m'=>cases m' with
    | zero=>simp[f0,f1]
    | succ m''=>
      rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Bhf (by omega))]
      simp[coeff_C,coeff_mul_X]
  have hv:=D.A1m
  change ABm D.F D.P=0 at hv
  rw[EZq] at hv
  simp only[ABm,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
  simpa [mul_comm] using hv
 rw[hf10,mul_zero,add_zero] at hF0
 let ι:Fld[X]→+*RatFunc Fld:=algebraMap Fld[X] (RatFunc Fld)
 have Sz:ι D.APd=0:=by
  unfold APd;rw[<-Polynomial.resultant_map_map]
  exact uoN.u7K
   (natDegree_map_le.trans D.uj0)
   (natDegree_map_le.trans (le_of_eq D.uhq))
   (by omega)
   (by rw[Polynomial.eval_map_apply,hF0,map_zero])
   (by rw[Polynomial.eval_map_apply,hf10,map_zero])
 exact D.FnF (IsFractionRing.injective Fld[X] (RatFunc Fld) (by change ι D.APd=ι 0;rw[Sz,map_zero]))
lemma CLi:D.APd≠0:=D.FnF
lemma unm (i:Idx):
  BR8 (BinaryIRSProfile.domain i) (D.y i) D.f0 (2*D.k i-1)/\
  BR8 (BinaryIRSProfile.domain i) (D.y i) D.f1 (2*D.k i-1):=
 G2T D.Brg (BinaryIRSProfile.domain i) (D.y i) D.WZ (D.Amv i)
attribute [irreducible] F f0 f1
end Mt
end
namespace Mt
variable (D:Mt)
section
lemma G3H:(D.f1.eval D.P).natDegree<=D.Mg-wY+1:=by
 have FnK:D.f1.eval D.P=∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
  rw[D.umE];exact map_sum (Polynomial.evalRingHom D.P) _ _
 rw[FnK]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=>?_)
 dsimp only[Function.comp_apply]
 rw[eval_mul,eval_C,eval_pow,eval_X]
 have hmul:(D.gj j*D.P^(2*j.val)).natDegree<=(D.gj j).natDegree+(D.P^(2*j.val)).natDegree:=
  natDegree_mul_le
 have BUH:(D.P^(2*j.val)).natDegree<=(2*j.val)*D.P.natDegree:=natDegree_pow_le
 have YT:=D.uh3 j
 have:=D.Azg;have:=D.ARc;have:=j.isLt
 have:(2*j.val+1)*wY=2*j.val*wY+wY:=by ring
 have h1:2*j.val*D.P.natDegree<=2*j.val*wY:=Nat.mul_le_mul_left _ D.Azg
 have h5:(2*j.val+1)*wY<=5*wY:=Nat.mul_le_mul_right wY (by omega)
 have hw1:1<=wY:=by norm_num[wY]
 omega
theorem G3F:
  D.APd.natDegree<=8*D.Mg-20*wY+4+(D.gj 2).natDegree:=by
 classical
 have Y7:5*wY<=D.Mg+1:=D.ARc
 have P8:∀ m,D.f0.coeff m≠0->(D.f0.coeff m).natDegree+m*wY<=D.Mg:=by
  intro m hm
  have YZ:m<6:=by
   by_contra h;exact hm (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt D.uj0 (by omega)))
  have ATR:m=0\/m=1\/m=2\/m=3\/m=4\/m=5:=by omega
  rcases ATR with rfl | rfl | rfl | rfl | rfl | rfl
  .have:=D.uvp 0;simp at this;rw[this,ujX]
   have:=D.ulA 0;simp at this;omega
  .have:=D.uqE 0;simp at this;rw[this,ujX]
   have:=D.utJ 0;simp at this
   have:wY<=D.Mg:=by have:=D.ARc;have:=D.Brg;omega
   omega
  .have:=D.uvp 1;simp at this;rw[this,ujX]
   have:=D.ulA 1;simp at this
   have:2*wY<=D.Mg:=by have:=D.ARc;have:=D.Brg;omega
   omega
  .have:=D.uqE 1;simp at this;rw[this,ujX]
   have:=D.utJ 1;simp at this
   have:3*wY<=D.Mg:=by have:=D.ARc;have:=D.Brg;omega
   omega
  .have:=D.uvp 2;simp at this;rw[this,ujX]
   have:=D.ulA 2;simp at this
   have:4*wY<=D.Mg:=by have:=D.ARc;have:=D.Brg;omega
   omega
  .have:=D.uqE 2;simp at this;rw[this,ujX]
   have hB2:D.Bj 2≠0:=by rw[this] at hm;exact mt (uhb _).mpr hm
   have hnz:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr hB2
   rw[EWb] at hnz
   obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
   split_ifs at he with hc
   .have AEr:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1,h2,h3,h4⟩
    rw[h1,h2,h3,h4] at AEr
    simp only[Fin.val_two,zero_mul,zero_add,one_mul] at AEr
    omega
   .exact absurd rfl he
 have GWb:∀ m,D.f1.coeff m≠0->(D.f1.coeff m).natDegree+(m+1)*wY<=D.Mg+1:=by
  intro m hm
  have YY:m<5:=by
   by_contra h;exact hm (coeff_eq_zero_of_natDegree_lt (by rw[D.uhq];omega))
  have ATR:m=0\/m=1\/m=2\/m=3\/m=4:=by omega
  rcases ATR with rfl | rfl | rfl | rfl | rfl
  .have:=D.ukh 0;simp at this;rw[this];have:=D.uh3 0;simp at this;omega
  .exact absurd (D.F9m 1 rfl) hm
  .have:=D.ukh 1;simp at this;rw[this];have:=D.uh3 1;simp at this;omega
  .exact absurd (D.F9m 3 rfl) hm
  .have:=D.ukh 2;simp at this;rw[this];have:=D.uh3 2;simp at this;omega
 have Qv:D.f0.coeff 5≠0->(D.f0.coeff 5).natDegree+1<=(D.gj 2).natDegree:=by
  intro h5
  have Uo:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
  rw[Uo] at h5 ⊢
  have Up:D.Bj 2≠0:=mt (uhb _).mpr h5
  rw[ujX]
  exact S7x (D.Cj 2) (D.Bj 2) Up
 unfold APd;rw[Polynomial.resultant,Matrix.det_apply]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=>?_)
 dsimp only[Function.comp_apply]
 have Tf:∀ (u:ℤˣ) (p:Fld[X]),(u • p).natDegree<=p.natDegree:=fun u p=>by
  rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
 refine (Tf _ _).trans ?_
 by_cases hzero:∃ j:Fin 9,Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j=0
 .obtain ⟨j,hj⟩:=hzero
  rw[Finset.prod_eq_zero (f:=fun i=>Polynomial.sylvester D.f0 D.f1 5 4 (σ i) i) (Finset.mem_univ j) hj,
   natDegree_zero];exact Nat.zero_le _
 .push Not at hzero
  let jr:Fin 5->ℕ:=fun r'=>(σ (Fin.castAdd 4 r')).val-r'.val
  let ir:Fin 4->ℕ:=fun r=>(σ (Fin.natAdd 5 r)).val-r.val
  have BTk:
   (∀ r':Fin 5,r'.val<=(σ (Fin.castAdd 4 r')).val/\
    (σ (Fin.castAdd 4 r')).val<=r'.val+4/\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.castAdd 4 r')) (Fin.castAdd 4 r')=D.f1.coeff (jr r'))/\
   (∀ r:Fin 4,r.val<=(σ (Fin.natAdd 5 r)).val/\
    (σ (Fin.natAdd 5 r)).val<=r.val+5/\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.natAdd 5 r)) (Fin.natAdd 5 r)=D.f0.coeff (ir r)):=by
   constructor
   .intro r';have UA:=hzero (Fin.castAdd 4 r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at UA ⊢
    split_ifs at UA ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl UA
   .intro r;have UA:=hzero (Fin.natAdd 5 r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at UA ⊢
    split_ifs at UA ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl UA
  have ACa:(∑ r:Fin 4,ir r)+(∑ r':Fin 5,jr r')=20:=by
   have C7T:=Equiv.sum_comp σ (fun k:Fin 9=>k.val)
   have YD:∑ k:Fin (5+4),(σ k).val=
     (∑ r':Fin 5,(σ (Fin.castAdd 4 r')).val)+(∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val):=
    Fin.sum_univ_add (fun k:Fin (5+4)=>(σ k).val)
   have YE:∑ k:Fin (5+4),k.val=
     (∑ r':Fin 5,r'.val)+(∑ r:Fin 4,(5+r.val)):=by
    rw[Fin.sum_univ_add (fun k:Fin (5+4)=>k.val)];rfl
   have hG:(∑ r':Fin 5,jr r')+(∑ r':Fin 5,r'.val)=∑ r':Fin 5,(σ (Fin.castAdd 4 r')).val:=by
    rw[<-Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r' _
    have:=(BTk.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin 4,ir r)+(∑ r:Fin 4,r.val)=∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val:=by
    rw[<-Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have:=(BTk.2 r).1;dsimp[ir];omega
   have h5:∑ r:Fin 4,(5+r.val)=20+∑ r:Fin 4,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin];simp
   omega
  have Oi0:(∏ j:Fin (5+4),Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j).natDegree<=
    (∑ r':Fin 5,(D.f1.coeff (jr r')).natDegree)+(∑ r:Fin 4,(D.f0.coeff (ir r)).natDegree):=by
   rw[Fin.prod_univ_add (f:=fun j:Fin (5+4)=>Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j)]
   refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
   .refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r' _;rw[(BTk.1 r').2.2]
   .refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(BTk.2 r).2.2]
  let j8:Fin (5+4):=σ.symm ⟨8,by omega⟩
  have LR:(σ j8).val=8:=by simp[j8]
  have Re:j8=Fin.castAdd 4 ⟨4,by omega⟩\/j8=Fin.natAdd 5 ⟨3,by omega⟩:=by
   generalize hj8_def:j8=k at LR
   induction k using Fin.addCases with
   | left r'=>
     left;congr 1;ext;dsimp only
     have h2:=(BTk.1 r').2.1;rw[LR] at h2;have:=r'.isLt;omega
   | right r=>
     right;congr 1;ext;dsimp only
     have h2:=(BTk.2 r).2.1;rw[LR] at h2;have:=r.isLt;omega
  have Pn:∀ r':Fin 5,D.f1.coeff (jr r')≠0:=fun r'=>by
   rw[<-(BTk.1 r').2.2];exact hzero (Fin.castAdd 4 r')
  have N4:∀ r:Fin 4,D.f0.coeff (ir r)≠0:=fun r=>by
   rw[<-(BTk.2 r).2.2];exact hzero (Fin.natAdd 5 r)
  rcases Re with hj8L | hj8R
  ·
   have O2:jr ⟨4,by omega⟩=4:=by
    show (σ (Fin.castAdd 4 ⟨4,by omega⟩)).val-4=4
    rw[<-hj8L,LR]
   have RK:(D.f1.coeff (jr ⟨4,by omega⟩)).natDegree=(D.gj 2).natDegree:=by
    have h4:D.f1.coeff 4=D.gj 2:=D.ukh 2
    rw[O2,h4]
   have hS1:(∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),((D.f1.coeff (jr r')).natDegree+(jr r'+1)*wY))<=
     4*(D.Mg+1):=by
    calc
     _<=∑ _r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.Mg+1):=
       Finset.sum_le_sum fun r' _=>GWb (jr r') (Pn r')
     _=4*(D.Mg+1):=by simp
   have hS0:(∑ r:Fin 4,((D.f0.coeff (ir r)).natDegree+ir r*wY))<=4*D.Mg:=by
    calc
     _<=∑ _r:Fin 4,D.Mg:=Finset.sum_le_sum fun r _=>P8 (ir r) (N4 r)
     _=4*D.Mg:=by simp
   rw[Finset.sum_add_distrib] at hS1 hS0
   have Xx:∑ r':Fin 5,(D.f1.coeff (jr r')).natDegree=
     (D.gj 2).natDegree+∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.f1.coeff (jr r')).natDegree:=by
    rw[<-Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),RK]
   have Xf:∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(jr r'+1)*wY=
     ((∑ r':Fin 5,jr r')-4+4)*wY:=by
    rw[<-Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
     Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have Bko:∑ r':Fin 5,jr r'=4+∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),jr r':=by
     rw[<-Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),O2]
    congr 1;omega
   rw[<-Finset.sum_mul] at hS0
   have Te:((∑ r':Fin 5,jr r')-4+4)*wY+(∑ r:Fin 4,ir r)*wY=20*wY:=by
    have Gpm:4<=∑ r':Fin 5,jr r':=by
     rw[<-Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),O2];omega
    rw[<-Nat.add_mul];congr 1;omega
   omega
  ·
   have MT:ir ⟨3,by omega⟩=5:=by
    show (σ (Fin.natAdd 5 ⟨3,by omega⟩)).val-3=5
    rw[<-hj8R,LR]
   have Xs:(D.f0.coeff (ir ⟨3,by omega⟩)).natDegree+1<=(D.gj 2).natDegree:=by
    rw[MT];exact Qv (by rw[<-MT];exact N4 ⟨3,by omega⟩)
   have hS1:(∑ r':Fin 5,((D.f1.coeff (jr r')).natDegree+(jr r'+1)*wY))<=5*(D.Mg+1):=by
    calc
     _<=∑ _r':Fin 5,(D.Mg+1):=Finset.sum_le_sum fun r' _=>GWb (jr r') (Pn r')
     _=5*(D.Mg+1):=by simp
   have hS0:(∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),((D.f0.coeff (ir r)).natDegree+ir r*wY))<=
     3*D.Mg:=by
    calc
     _<=∑ _r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),D.Mg:=
       Finset.sum_le_sum fun r _=>P8 (ir r) (N4 r)
     _=3*D.Mg:=by simp
   rw[Finset.sum_add_distrib] at hS1 hS0
   have Xv:∑ r:Fin 4,(D.f0.coeff (ir r)).natDegree=
     (D.f0.coeff (ir ⟨3,by omega⟩)).natDegree+
      ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),(D.f0.coeff (ir r)).natDegree:=by
    rw[<-Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4))]
   have Xz:∑ r':Fin 5,(jr r'+1)*wY=((∑ r':Fin 5,jr r')+5)*wY:=by
    rw[<-Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    simp
   have Xb:∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),ir r*wY=
     ((∑ r:Fin 4,ir r)-5)*wY:=by
    rw[<-Finset.sum_mul]
    have Bko:∑ r:Fin 4,ir r=5+∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),ir r:=by
     rw[<-Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),MT]
    congr 1;omega
   have Te:((∑ r':Fin 5,jr r')+5)*wY+((∑ r:Fin 4,ir r)-5)*wY=20*wY:=by
    have MP:5<=∑ r:Fin 4,ir r:=by
     rw[<-Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),MT];omega
    rw[<-Nat.add_mul];congr 1;omega
   omega
theorem GAD:D.APd.natDegree<=9*D.Mg-25*wY+5:=by
 have h1:=D.G3F
 have h2:=D.uh3 2
 have h5:=D.ARc
 omega
noncomputable def Bsh (y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=>D.Bj 0+C (y0^2)*D.Bj 1+C (y0^4)*D.Bj 2
 | 1=>D.Bj 1
 | _=>D.Bj 2
noncomputable def AlS (y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=>D.Pj 0+C (y0^2)*D.Pj 1+C (y0^4)*D.Pj 2+C y0*D.Bsh y0 0
 | 1=>D.Pj 1+C y0*D.Bsh y0 1
 | _=>D.Pj 2+C y0*D.Bsh y0 2
noncomputable def BPI (x0 y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=>D.Cj 0+C (y0^2)*D.Cj 1+C (y0^4)*D.Cj 2+C x0*D.Bsh y0 0
 | 1=>D.Cj 1+C x0*D.Bsh y0 1
 | _=>D.Cj 2+C x0*D.Bsh y0 2
lemma uwD (x0 y0:Fld):
  VZ x0 y0 D.f0=
   ∑ j:Fin 3,(C (((D.AlS y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val)+
    C (((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val+1)):=by
 have h2F:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have h2B:(2:Nd Fld)=0:=CharTwo.two_eq_zero
 have Lx:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[h2F,map_pow];ring
 have Lo:∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=>by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,Lx,add_comp,C_comp,X_comp]
 have M5:(C (C y0)+X:Nd Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:Nd Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[h2B,map_pow,map_pow];ring
 have N5:(C (C y0)+X:Nd Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:Nd Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[M5]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[h2B,<-map_pow,<-map_pow];ring_nf
 rw[D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
  uwC,ukZ,B05,uoE,C6E,Lo]
 simp only[AlS,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[show (C (C y0)+X:Nd Fld)^3=(C (C y0)+X)*(C (C y0)+X)^2 by ring,
   show (C (C y0)+X:Nd Fld)^5=(C (C y0)+X)*(C (C y0)+X)^4 by ring,
   M5,N5]
 generalize C (((D.Pj 0).comp (C (x0^2)+X)).comp (X^2))=p0
 generalize C (((D.Pj 1).comp (C (x0^2)+X)).comp (X^2))=p1
 generalize C (((D.Pj 2).comp (C (x0^2)+X)).comp (X^2))=p2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
lemma u22 (x0 y0:Fld):
  VZ x0 y0 D.f1=
   ∑ j:Fin 3,C (((D.BPI x0 y0 j).comp (C (x0^2)+X)).comp (X^2)+
    X*((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val):=by
 have h2F:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have h2B:(2:Nd Fld)=0:=CharTwo.two_eq_zero
 have Lx:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[h2F,map_pow];ring
 have Lo:∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=>by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,Lx,add_comp,C_comp,X_comp]
 have M5:(C (C y0)+X:Nd Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:Nd Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[h2B,map_pow,map_pow];ring
 have N5:(C (C y0)+X:Nd Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:Nd Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[M5]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[h2B,<-map_pow,<-map_pow];ring_nf
 rw[D.umE,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[gj,Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
  uwC,ukZ,B05,uoE,C6E,
  add_comp,mul_comp,X_comp,Lo,map_add,map_mul]
 simp only[BPI,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[M5,N5]
 generalize C (((D.Cj 0).comp (C (x0^2)+X)).comp (X^2))=c0
 generalize C (((D.Cj 1).comp (C (x0^2)+X)).comp (X^2))=c1
 generalize C (((D.Cj 2).comp (C (x0^2)+X)).comp (X^2))=c2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
theorem upQ (i:Idx) (j:Fin 3):
  let t0:Fld:=BinaryIRSProfile.domain i^2
  (X-C t0)^(D.k i-j.val)∣D.AlS (D.y i) j/\
  (X-C t0)^(D.k i-j.val)∣D.BPI (BinaryIRSProfile.domain i) (D.y i) j/\
  (X-C t0)^(D.k i-1-j.val)∣D.Bsh (D.y i) j:=by
 intro t0
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have ⟨hm0,hm1⟩:=D.unm i
 have Q8:∀ a,((VZ x0 y0 D.f0).coeff (2*j.val)).coeff (2*a)=
   ((D.AlS y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.uwD x0 y0,udi,Finset.sum_eq_single j]
  .rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
   exact utY _ a
  .intro m _ UA
   have h1:2*j.val≠2*m.val:=by intro h;apply UA;ext;omega
   have h2:2*j.val≠2*m.val+1:=by omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
  .intro h;exact absurd (Finset.mem_univ _) h
 have Q9:∀ a,((VZ x0 y0 D.f0).coeff (2*j.val+1)).coeff (2*a)=
   ((D.Bsh y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.uwD x0 y0,udi,Finset.sum_eq_single j]
  .rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
   exact utY _ a
  .intro m _ UA
   have h1:2*j.val+1≠2*m.val:=by omega
   have h2:2*j.val+1≠2*m.val+1:=by intro h;apply UA;ext;omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
  .intro h;exact absurd (Finset.mem_univ _) h
 have QL:∀ a,((VZ x0 y0 D.f1).coeff (2*j.val)).coeff (2*a)=
   ((D.BPI x0 y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.u22 x0 y0,udi,Finset.sum_eq_single j]
  .rw[coeff_C_mul_X_pow,if_pos rfl,u6U]
   have hm:(2*a) % 2=0:=by omega
   have hd:(2*a)/2=a:=by omega
   simp only[hm,hd,↓reduceIte]
   rfl
  .intro m _ UA
   have h1:2*j.val≠2*m.val:=by intro h;apply UA;ext;omega
   rw[coeff_C_mul_X_pow,if_neg h1]
  .intro h;exact absurd (Finset.mem_univ _) h
 refine ⟨uum _ t0 _ fun a ha=>?_,
     uum _ t0 _ fun a ha=>?_,
     uum _ t0 _ fun a ha=>?_⟩
 .rw[<-Q8 a];exact hm0 (2*a) (2*j.val) (by omega)
 .rw[<-QL a];exact hm1 (2*a) (2*j.val) (by omega)
 .rw[<-Q9 a];exact hm0 (2*a) (2*j.val+1) (by omega)
lemma utB (i:Idx):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-5)∣D.gj 2:=by
 have ⟨_,hA1,hB⟩:=D.upQ i 2
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have hg:D.gj 2=(D.BPI x0 y0 2).comp (X^2)+(X-C x0)*(D.Bsh y0 2).comp (X^2):=by
  simp only[gj,BPI,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,sub_eq_add_neg,CharTwo.neg_eq]
  have hx:C x0*(D.Bj 2).comp (X^2)+C x0*(D.Bj 2).comp (X^2)=0:=CharTwo.add_self_eq_zero _
  linear_combination -hx
 rw[hg]
 apply dvd_add
 .refine (pow_dvd_pow (X-C x0) (show 2*D.k i-5<=2*(D.k i-2) by omega)).trans ?_
  exact (u03 _ x0 _).mpr hA1
 .by_cases hk3:3<=D.k i
  .have DSz:2*D.k i-5=1+2*(D.k i-1-2):=by omega
   rw[DSz,pow_add,pow_one]
   exact mul_dvd_mul dvd_rfl ((u03 _ x0 _).mpr hB)
  .have:2*D.k i-5=0:=by omega
   rw[this,pow_zero];exact one_dvd _
lemma GAP (i:Idx) (hi:i∈D.Az):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval D.P:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have hP0:D.P.eval x0=y0:=D.BSG i hi
 have ⟨_,hm1⟩:=D.unm i
 apply uum _ x0 _
 have hsh:(D.f1.eval D.P).comp (C x0+X)=
   (VZ x0 y0 D.f1).eval (D.P.comp (C x0+X)-C y0):=by
  unfold VZ
  rw[Polynomial.eval_comp,eval_add,eval_C,eval_X,add_sub_cancel]
  exact (Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C x0+X)) (x:=D.P) (p:=D.f1)).symm
 rw[hsh]
 have Rh:X∣(D.P.comp (C x0+X)-C y0):=by
  rw[X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,
   coeff_C_zero,hP0,sub_self]
 set Q:=D.P.comp (C x0+X)-C y0
 have Rt:X^(2*D.k i-1)∣(VZ x0 y0 D.f1).eval Q:=by
  rw[eval_eq_sum_range]
  apply Finset.dvd_sum;intro j _
  have hcj:X^(2*D.k i-1-j)∣(VZ x0 y0 D.f1).coeff j:=by
   simpa only [one_mul] using (u6K x0 y0 D.f1 (2*D.k i-1)).mp hm1 j
  have hQj:X^j∣Q^j:=pow_dvd_pow_of_dvd Rh j
  exact (pow_dvd_pow X (show 2*D.k i-1<=(2*D.k i-1-j)+j by omega)).trans
   (by rw[pow_add];exact mul_dvd_mul hcj hQj)
 exact X_pow_dvd_iff.mp Rt
def u05 (k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 1 else if k=2 then 11 else 29+18*(k-3)
def GAa (k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 4 else if k=2 then 16 else 34+18*(k-3)
theorem SAA (i:Idx) (K3:ℕ) (hu:K3<=1)
  (Mr:∀ j:Fin 3,(X-C (BinaryIRSProfile.domain i^2))^(D.k i-(1-K3)-j.val)∣D.Bsh (D.y i) j):
  (X-C (BinaryIRSProfile.domain i))^(if K3=0 then u05 (D.k i) else GAa (D.k i))∣D.APd:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 set k:=D.k i
 by_cases hk0:k=0
 .simp[hk0,u05,GAa]
 have Qn:Polynomial.resultant (VZ x0 y0 D.f0) (VZ x0 y0 D.f1) 5 4=
   D.APd.comp (C x0+X):=
  u8a x0 y0 D.f0 D.f1 5 4 D.uj0 (le_of_eq D.uhq)
 suffices hX:X^(if K3=0 then u05 k else GAa k)∣
   Polynomial.resultant (VZ x0 y0 D.f0) (VZ x0 y0 D.f1) 5 4 by
  rw[Qn] at hX
  exact uum D.APd x0 _ (X_pow_dvd_iff.mp hX)
 by_cases hk1:k=1
 ·
  have h1:ug0 5 (1+K3) 4 (1+K3)=if K3=0 then 1 else 4:=by
   rcases (show K3=0\/K3=1 by omega) with rfl | rfl<;>decide
  have hm0:BR8 x0 y0 D.f0 (1+K3):=by
   intro a b hab
   rw[D.uwD x0 y0,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
   have hA:(if b=2*j.val then ((D.AlS y0 j).comp (C t0+X)).comp (X^2) else 0).coeff a=0:=by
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
      exact u5V _ t0 _ (Mr j) (a/2) (by omega)
     .rw[show a=2*(a/2)+1 by omega,uvd]
    .simp
   rw[hA,hB,add_zero]
  have hm1:BR8 x0 y0 D.f1 (1+K3):=by
   intro a b hab
   rw[D.u22 x0 y0,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_C_mul_X_pow]
   split_ifs with hb
   .rw[u6U]
    split_ifs with ha
    .exact u5V _ t0 _ (D.upQ i j).2.1 (a/2) (by omega)
    .exact u5V _ t0 _ (Mr j) (a/2) (by omega)
   .simp
  have hd:=G3n x0 y0 D.f0 D.f1 5 (1+K3) 4 (1+K3)
   hm0 hm1 D.uj0 (le_of_eq D.uhq)
  rw[h1] at hd
  simpa [hk1,u05,GAa] using hd
 ·
  have hk2:2<=k:=by omega
  let K5:Nd Fld:=
   ∑ j:Fin 3,C (((D.AlS y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let K4:Nd Fld:=
   ∑ j:Fin 3,C (((D.Bsh y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let K6:Nd Fld:=
   ∑ j:Fin 3,C (((D.BPI x0 y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let K2:Nd Fld:=K6+C X*K4
  have TH:VZ x0 y0 D.f0=K5.comp (X^2)+X*K4.comp (X^2):=by
   rw[D.uwD x0 y0]
   simp only[K5,K4,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,zero_add]
   ring
  have Pe:VZ x0 y0 D.f1=K2.comp (X^2):=by
   rw[D.u22 x0 y0]
   simp only[K2,K6,K4,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,map_add,map_mul]
   ring
  have MM:K5.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=>?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have MN:K4.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=>?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have PL:K6.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=>?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have CyX:K2.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le PL ((natDegree_C_mul_le _ _).trans MN))
  let Ψ:Nd Fld:=C (X^2)*K5^2+X*K6^2
  have Mx:K2+C X*K4=K6:=by
   dsimp only[K2]
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have SF:X^4*Polynomial.resultant (VZ x0 y0 D.f0) (VZ x0 y0 D.f1) 5 4=
    Polynomial.resultant Ψ K2 5 2:=by
   have Md:K2.coeff 2≠0:=by
    have h2:K2.coeff 2=(D.gj 2).comp (C x0+X):=by
     have h:=congrArg (fun p:Nd Fld=>p.coeff 4) Pe
     have hL:(VZ x0 y0 D.f1).coeff 4=(D.gj 2).comp (C x0+X):=by
      rw[D.u22 x0 y0,udi,Finset.sum_eq_single (2:Fin 3)]
      .simp only[coeff_C_mul_X_pow,Fin.val_two,↓reduceIte]
       have h2F:(2:Fld[X])=0:=CharTwo.two_eq_zero
       have Lx:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
        calc
         (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
         _=C (x0^2)+X^2:=by rw[h2F,map_pow];ring
       have Lo:∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=>by
        rw[comp_assoc,comp_assoc,pow_comp,X_comp,Lx,add_comp,C_comp,X_comp]
       simp only[gj,BPI,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,X_comp,Lo,t0]
       ring
      .intro j _ UA;have:4≠2*j.val:=by have:=j.isLt;intro he;apply UA;ext;omega
       rw[coeff_C_mul_X_pow,if_neg this]
      .intro h;exact absurd (Finset.mem_univ _) h
     rw[hL] at h
     have hR:(K2.comp (X^2)).coeff 4=K2.coeff 2:=utY K2 2
     rw[hR] at h;exact h.symm
    rw[h2];intro h0;apply D.ucc
    have hb:=congrArg (fun p:Fld[X]=>p.comp (X-C x0)) h0
    simp only[comp_assoc,add_comp,X_comp,C_comp,add_sub_cancel,comp_X,zero_comp] at hb
    exact hb
   haveI:CharP (RatFunc Fld) 2:=
    charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
   rw[TH,Pe]
   exact SjZ (algebraMap Fld[X] (RatFunc Fld))
    (IsFractionRing.injective Fld[X] (RatFunc Fld)) K5 K4 K6 K2 Ψ MM MN CyX Md Mx rfl
  have SS:∀ r,X^(4*k+2-2*r)∣Ψ.coeff r:=by
   intro r
   have h2B:(2:Nd Fld)=0:=CharTwo.two_eq_zero
   have M9:∀ (p:Nd Fld),p.natDegree<=2 ->
     p^2=∑ j:Fin 3,C ((p.coeff j.val)^2)*X^(2*j.val):=by
    intro p hp
    have DSz:p=C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2:=by
     ext m;cases m with
     | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
     | succ m'=>cases m' with
      | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
      | succ m''=>cases m'' with
       | zero=>simp[coeff_C,coeff_X,coeff_X_pow]
       | succ m'''=>
         rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
         simp[coeff_C,coeff_X,coeff_X_pow]
    rw[Fin.sum_univ_three]
    conv_lhs=>rw[DSz]
    simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,map_pow]
    calc
     (C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2)^2
      =C (p.coeff 0)^2+C (p.coeff 1)^2*X^2+C (p.coeff 2)^2*X^4+
       2*(C (p.coeff 0)*C (p.coeff 1)*X+C (p.coeff 0)*C (p.coeff 2)*X^2+
          C (p.coeff 1)*C (p.coeff 2)*X^3):=by ring
     _=C (p.coeff 0)^2+C (p.coeff 1)^2*X^2+C (p.coeff 2)^2*X^4:=by rw[h2B];ring
   have Rv:∀ j:Fin 3,K5.coeff j.val=((D.AlS y0 j).comp (C t0+X)).comp (X^2):=by
    intro j;dsimp only[K5];rw[udi,Finset.sum_eq_single j]
    .simp[coeff_C_mul_X_pow]
    .intro m _ UA;rw[coeff_C_mul_X_pow,if_neg (fun h=>UA (Fin.ext h.symm))]
    .intro h;exact absurd (Finset.mem_univ _) h
   have Rf:∀ j:Fin 3,K6.coeff j.val=((D.BPI x0 y0 j).comp (C t0+X)).comp (X^2):=by
    intro j;dsimp only[K6];rw[udi,Finset.sum_eq_single j]
    .simp[coeff_C_mul_X_pow]
    .intro m _ UA;rw[coeff_C_mul_X_pow,if_neg (fun h=>UA (Fin.ext h.symm))]
    .intro h;exact absurd (Finset.mem_univ _) h
   dsimp only[Ψ]
   rw[M9 K5 MM,M9 K6 PL,coeff_add,coeff_C_mul,udi,Finset.mul_sum]
   apply dvd_add
   .apply Finset.dvd_sum;intro j _
    rw[coeff_C_mul_X_pow]
    split_ifs with hr
    .subst hr
     have hd:=(D.upQ i j).1
     have hx:X^(k-j.val)∣(D.AlS y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ hd)
     have hx2:X^(2*(k-j.val))∣((D.AlS y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<-pow_mul,mul_comm]
     have hx4:X^(4*(k-j.val))∣(((D.AlS y0 j).comp (C t0+X)).comp (X^2))^2:=by
      rw[show 4*(k-j.val)=2*(k-j.val)*2 by ring,pow_mul]
      exact pow_dvd_pow_of_dvd hx2 2
     rw[Rv j]
     exact (pow_dvd_pow X (show 4*k+2-2*(2*j.val)<=2+4*(k-j.val) by omega)).trans
      (by rw[pow_add];exact mul_dvd_mul dvd_rfl hx4)
    .rw[mul_zero];exact dvd_zero _
   .cases r with
    | zero=>simp
    | succ r'=>
      rw[coeff_X_mul,udi]
      apply Finset.dvd_sum;intro j _
      rw[coeff_C_mul_X_pow]
      split_ifs with hr
      .subst hr
       have hd:=(D.upQ i j).2.1
       have hx:X^(k-j.val)∣(D.BPI x0 y0 j).comp (C t0+X):=
        X_pow_dvd_iff.mpr (u5V _ t0 _ hd)
       have hx2:X^(2*(k-j.val))∣((D.BPI x0 y0 j).comp (C t0+X)).comp (X^2):=by
        rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
        rw[hq,mul_comp,pow_comp,X_comp,<-pow_mul,mul_comm]
       have hx4:X^(4*(k-j.val))∣(((D.BPI x0 y0 j).comp (C t0+X)).comp (X^2))^2:=by
        rw[show 4*(k-j.val)=2*(k-j.val)*2 by ring,pow_mul]
        exact pow_dvd_pow_of_dvd hx2 2
       rw[Rf j]
       exact (pow_dvd_pow X (show 4*k+2-2*(2*j.val+1)<=4*(k-j.val) by omega)).trans hx4
      .exact dvd_zero _
  have Su:∀ r,X^(2*k-1+K3-2*r)∣K2.coeff r:=by
   intro r
   by_cases hr3:r<3
   .let j:Fin 3:=⟨r,hr3⟩
    have WC:K2.coeff r=((D.BPI x0 y0 j).comp (C t0+X)).comp (X^2)+
      X*((D.Bsh y0 j).comp (C t0+X)).comp (X^2):=by
     dsimp only[K2,K6,K4];rw[coeff_add,coeff_C_mul,udi,udi,
      Finset.sum_eq_single j,Finset.sum_eq_single j]
     .simp[coeff_C_mul_X_pow,j]
     .intro m _ UA;rw[coeff_C_mul_X_pow,if_neg (fun h=>UA (Fin.ext h.symm))]
     .intro h;exact absurd (Finset.mem_univ _) h
     .intro m _ UA;rw[coeff_C_mul_X_pow,if_neg (fun h=>UA (Fin.ext h.symm))]
     .intro h;exact absurd (Finset.mem_univ _) h
    rw[WC]
    apply dvd_add
    .have hx:X^(k-r)∣(D.BPI x0 y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ (D.upQ i j).2.1)
     have hx2:X^(2*(k-r))∣((D.BPI x0 y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<-pow_mul,mul_comm]
     exact (pow_dvd_pow X (show 2*k-1+K3-2*r<=2*(k-r) by omega)).trans hx2
    .have hx:X^(k-(1-K3)-r)∣(D.Bsh y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (u5V _ t0 _ (Mr j))
     have hx2:X^(2*(k-(1-K3)-r))∣((D.Bsh y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,<-pow_mul,mul_comm]
     exact (pow_dvd_pow X (show 2*k-1+K3-2*r<=1+2*(k-(1-K3)-r) by omega)).trans
      (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hx2)
   .rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt CyX (by omega))];exact dvd_zero _
  have Fo7:Ψ.natDegree<=5:=by
   refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))) ?_)
   have hx1:(X:Nd Fld).natDegree<=1:=natDegree_X_le
   have Vq:(K6^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
  have PR:=IDD (X:Fld[X]) Ψ K2 5 (4*k+2) 2 (2*k-1+K3) 2
   Fo7 CyX SS Su
  rw[<-SF] at PR
  have Xy:((u3n 5 (4*k+2) 2 (2*k-1+K3) 2).take (5*2)).sum<=20:=by
   have UE:∀ x∈u3n 5 (4*k+2) 2 (2*k-1+K3) 2,x<=2:=by
    intro x hx
    unfold u3n at hx
    have AEr:=(List.mergeSort_perm _ (fun a b:ℕ=>decide (a>=b))).mem_iff.mp hx
    simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at AEr
    rcases AEr with ⟨i',_,_,rfl⟩ | ⟨j',_,_,rfl⟩<;>unfold Ba3<;>omega
   have AQ2:∀ (l:List ℕ) (n:ℕ),(∀ x∈l,x<=2)->(l.take n).sum<=2*n:=by
    intro l;induction l with
    | nil=>intro n _;simp
    | cons a t ih=>
      intro n h
      cases n with
      | zero=>simp
      | succ n'=>
        simp only[List.take_succ_cons,List.sum_cons]
        have ha:=h a (by simp)
        have ht:=ih n' (fun y hy=>h y (by simp[hy]))
        omega
   exact AQ2 _ 10 UE
  have hge:4+(if K3=0 then u05 k else GAa k)<=
    uk7 5 (4*k+2) 2 (2*k-1+K3) 2:=by
   unfold uk7
   simp only[show (5:ℕ)≠0 by omega,show (2:ℕ)≠0 by omega,↓reduceIte]
   rcases (show K3=0\/K3=1 by omega) with rfl | rfl<;>
    (simp only[u05,GAa,hk0,hk1,↓reduceIte];split_ifs<;>omega)
  have Doe:=(pow_dvd_pow (X:Fld[X]) hge).trans PR
  rw[pow_add] at Doe
  exact (mul_dvd_mul_iff_left (pow_ne_zero 4 X_ne_zero)).mp Doe
end
section
theorem Jqo (i:Idx):
  (X-C (BinaryIRSProfile.domain i))^u05 (D.k i)∣D.APd:=by
 simpa using D.SAA i 0 (by omega) fun j=>(D.upQ i j).2.2
noncomputable def n0 (D:Mt):ℕ:=(Finset.univ.filter fun i:Idx=>D.k i=0).card
noncomputable def n1 (D:Mt):ℕ:=(Finset.univ.filter fun i:Idx=>D.k i=1).card
noncomputable def n2 (D:Mt):ℕ:=(Finset.univ.filter fun i:Idx=>D.k i=2).card
noncomputable def n3 (D:Mt):ℕ:=(Finset.univ.filter fun i:Idx=>3<=D.k i).card
noncomputable def nt (D:Mt):ℕ:=∑ i:Idx,(D.k i-3)
noncomputable def a0 (D:Mt):ℕ:=(D.Az.filter fun i:Idx=>D.k i=0).card
noncomputable def a1 (D:Mt):ℕ:=(D.Az.filter fun i:Idx=>D.k i=1).card
noncomputable def a2 (D:Mt):ℕ:=(D.Az.filter fun i:Idx=>D.k i=2).card
noncomputable def a3 (D:Mt):ℕ:=(D.Az.filter fun i:Idx=>3<=D.k i).card
attribute [irreducible] n0 n1 n2 n3 nt a0 a1 a2 a3
end
section
lemma BMA:D.n0+D.n1+D.n2+D.n3=N:=by
 have DIf:∀ S:Finset Idx,
   (S.filter fun i=>D.k i=0).card+(S.filter fun i=>D.k i=1).card+
   (S.filter fun i=>D.k i=2).card+(S.filter fun i=>3<=D.k i).card=S.card:=by
  intro S
  have h1:∑ _i∈S,(1:ℕ)=
    (∑ i∈S,if D.k i=0 then 1 else 0)+(∑ i∈S,if D.k i=1 then 1 else 0)+
    (∑ i∈S,if D.k i=2 then 1 else 0)+(∑ i∈S,if 3<=D.k i then 1 else 0):=by
   rw[<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  simp only[Finset.sum_const,smul_eq_mul,mul_one,<-Finset.card_filter] at h1
  exact h1.symm
 unfold n0 n1 n2 n3
 exact (DIf Finset.univ).trans BinaryIRSProfile.card_index
lemma u9z:D.a0+D.a1+D.a2+D.a3=D.Az.card:=by
 have h1:∑ i∈D.Az,(1:ℕ)=
   (∑ i∈D.Az,if D.k i=0 then 1 else 0)+(∑ i∈D.Az,if D.k i=1 then 1 else 0)+
   (∑ i∈D.Az,if D.k i=2 then 1 else 0)+(∑ i∈D.Az,if 3<=D.k i then 1 else 0):=by
  rw[<-Finset.sum_add_distrib,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
 simp only[Finset.sum_const,smul_eq_mul,mul_one,<-Finset.card_filter] at h1
 unfold a0 a1 a2 a3;exact h1.symm
lemma Foi:D.a0<=D.n0/\D.a1<=D.n1/\D.a2<=D.n2/\D.a3<=D.n3:=by
 unfold a0 a1 a2 a3 n0 n1 n2 n3
 refine ⟨Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))⟩
lemma Jin:D.a1+3*D.a2+5*D.a3<=D.Mg-wY+1:=by
 have ACa:D.a1+3*D.a2+5*D.a3<=∑ i∈D.Az,(2*D.k i-1):=by
  have Ahi:D.a1+3*D.a2+5*D.a3=
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3<=D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[Ahi];apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 exact ACa.trans ((utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.f1.eval D.P) D.u0K _ D.GAP).trans D.G3H)
lemma Mrr:D.n3+2*D.nt<=D.Mg+1-5*wY:=by
 have ACa:D.n3+2*D.nt=∑ i:Idx,(2*D.k i-5):=by
  have DIf:∀ S:Finset Idx,
    (S.filter fun i=>3<=D.k i).card+2*∑ i∈S,(D.k i-3)=∑ i∈S,(2*D.k i-5):=by
   intro S
   have Ahi:(S.filter fun i=>3<=D.k i).card+2*∑ i∈S,(D.k i-3)=
     ∑ i∈S,((if 3<=D.k i then 1 else 0)+2*(D.k i-3)):=by
    rw[Finset.sum_add_distrib,<-Finset.mul_sum]
    simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   rw[Ahi];apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  unfold n3 nt;exact DIf Finset.univ
 rw[ACa]
 exact (utE Finset.univ BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.gj 2) D.ucc _ (fun i _=>D.utB i)).trans (D.uh3 2)
end
section
noncomputable def EqK:Matrix (Fin 3) (Fin 3) Fld[X]:=
 Matrix.of fun j c=>match c.val with | 0=>D.Pj j | 1=>D.Cj j | _=>D.Bj j
noncomputable def DIL:Fld[X]:=D.EqK.det
end
section
lemma S7y:2*D.DIL.natDegree<=3*D.Mg-8*wY+1:=by
 have CfD:D.DIL=
   D.Pj 0*D.Cj 1*D.Bj 2+D.Cj 0*D.Bj 1*D.Pj 2+D.Bj 0*D.Pj 1*D.Cj 2+
   D.Pj 2*D.Cj 1*D.Bj 0+D.Cj 2*D.Bj 1*D.Pj 0+D.Bj 2*D.Pj 1*D.Cj 0:=by
  unfold DIL EqK;rw[Matrix.det_fin_three]
  simp only[Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring
 have h5:=D.ARc
 have Axc:∀ (j0 j1 j2:Fin 3),j0.val+j1.val+j2.val=3 ->
   2*(D.Pj j0*D.Cj j1*D.Bj j2).natDegree<=3*D.Mg-8*wY+1:=by
  intro j0 j1 j2 ACa
  have hp:=D.ulA j0
  have hc:=D.uu1 j1
  have hb:=D.utJ j2
  have hnd:(D.Pj j0*D.Cj j1*D.Bj j2).natDegree<=(D.Pj j0).natDegree+(D.Cj j1).natDegree+(D.Bj j2).natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have F1r:=j0.isLt;have EeG:=j1.isLt;have Cle:=j2.isLt
  have Y6:2*j0.val*wY+(2*j1.val+1)*wY+(2*j2.val+1)*wY=8*wY:=by
   have h8:2*j0.val+(2*j1.val+1)+(2*j2.val+1)=8:=by omega
   calc
    2*j0.val*wY+(2*j1.val+1)*wY+(2*j2.val+1)*wY
     =(2*j0.val+(2*j1.val+1)+(2*j2.val+1))*wY:=by ring
    _=8*wY:=by rw[h8]
  have Hr3:2*j0.val*wY<=D.Mg:=by
   have h4:2*j0.val*wY<=4*wY:=Nat.mul_le_mul_right wY (by omega)
   have hw1:1<=wY:=by norm_num[wY]
   omega
  have B6h:(2*j1.val+1)*wY<=D.Mg+1:=
   (Nat.mul_le_mul_right wY (show 2*j1.val+1<=5 by omega)).trans h5
  by_cases hB0:D.Bj j2=0
  .simp[hB0]
  .have CfE:(2*j2.val+1)*wY<=D.Mg:=by
    have hnz:(D.Bj j2).coeff (D.Bj j2).natDegree≠0:=leadingCoeff_ne_zero.mpr hB0
    rw[EWb] at hnz
    obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
    split_ifs at he with hc'
    .have hm:=(uew wY D.Mg 1 D.Brg e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
     rcases hc' with ⟨h1,h2,h3,h4⟩
     rw[h1,h2,h3,h4] at hm
     simp only[zero_mul,zero_add] at hm
     have:1*wY+2*j2.val*wY=(2*j2.val+1)*wY:=by ring
     omega
    .exact absurd rfl he
   omega
 rw[CfD]
 have CfF:∀ a b:Fld[X],2*a.natDegree<=3*D.Mg-8*wY+1 ->
   2*b.natDegree<=3*D.Mg-8*wY+1->2*(a+b).natDegree<=3*D.Mg-8*wY+1:=fun a b ha hb=>by
  have:=natDegree_add_le a b;omega
 apply CfF;apply CfF;apply CfF;apply CfF;apply CfF
 .exact Axc 0 1 2 rfl
 .rw[show D.Cj 0*D.Bj 1*D.Pj 2=D.Pj 2*D.Cj 0*D.Bj 1 by ring];exact Axc 2 0 1 rfl
 .rw[show D.Bj 0*D.Pj 1*D.Cj 2=D.Pj 1*D.Cj 2*D.Bj 0 by ring];exact Axc 1 2 0 rfl
 .exact Axc 2 1 0 rfl
 .rw[show D.Cj 2*D.Bj 1*D.Pj 0=D.Pj 0*D.Cj 2*D.Bj 1 by ring];exact Axc 0 2 1 rfl
 .rw[show D.Bj 2*D.Pj 1*D.Cj 0=D.Pj 1*D.Cj 0*D.Bj 2 by ring];exact Axc 1 0 2 rfl
def CWu (k:ℕ):ℕ:=
 if k<=1 then 0 else if k=2 then 2 else 5+3*(k-3)
end
section
lemma SAB (i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^CWu (D.k i)∣D.DIL:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 have S3:D.DIL=
   D.AlS y0 0*D.BPI x0 y0 1*D.Bsh y0 2+D.BPI x0 y0 0*D.Bsh y0 1*D.AlS y0 2+
   D.Bsh y0 0*D.AlS y0 1*D.BPI x0 y0 2+D.AlS y0 2*D.BPI x0 y0 1*D.Bsh y0 0+
   D.BPI x0 y0 2*D.Bsh y0 1*D.AlS y0 0+D.Bsh y0 2*D.AlS y0 1*D.BPI x0 y0 0:=by
  let L:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun r c=>
    match r.val,c.val with
    | 0,0=>1 | 0,1=>C (y0^2) | 0,2=>C (y0^4)
    | 1,1=>1 | 2,2=>1 | _,_=>0
  let R:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun r c=>
    match r.val,c.val with
    | 0,0=>1 | 1,1=>1 | 2,0=>C y0 | 2,1=>C x0 | 2,2=>1 | _,_=>0
  let M1:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun j c=>
    match c.val with
    | 0=>D.Pj j+C y0*D.Bj j
    | 1=>D.Cj j+C x0*D.Bj j
    | _=>D.Bj j
  let Mc:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun j c=>match c.val with | 0=>D.AlS y0 j | 1=>D.BPI x0 y0 j | _=>D.Bsh y0 j
  have hM1:M1=D.EqK*R:=by
   ext j c;rw[Matrix.mul_apply,Fin.sum_univ_three]
   fin_cases c<;>
    (simp only[M1,R,EqK,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
     mul_one,mul_zero,add_zero,zero_add];try ring)
  have Uq:Mc=L*M1:=by
   ext j c;rw[Matrix.mul_apply,Fin.sum_univ_three]
   fin_cases j<;>fin_cases c<;>
    (simp only[Mc,L,M1,AlS,BPI,Bsh,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
     mul_one,mul_zero,add_zero,zero_add,one_mul,zero_mul];try ring)
  have Ub:L.det=1:=by
   rw[Matrix.det_fin_three]
   simp only[L,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two];ring
  have Uc:R.det=1:=by
   rw[Matrix.det_fin_three]
   simp only[R,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two];ring
  have T8:D.DIL=Mc.det:=by
   rw[Uq,hM1,Matrix.det_mul,Matrix.det_mul,Ub,Uc,one_mul,mul_one];rfl
  rw[T8,Matrix.det_fin_three]
  simp only[Mc,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring
 rw[S3]
 have Axc:∀ (j0 j1 j2:Fin 3),j0.val+j1.val+j2.val=3 ->
   (X-C t0)^CWu (D.k i)∣D.AlS y0 j0*D.BPI x0 y0 j1*D.Bsh y0 j2:=by
  intro j0 j1 j2 ACa
  have h0:=(D.upQ i j0).1
  have h1:=(D.upQ i j1).2.1
  have h2:=(D.upQ i j2).2.2
  have hle:CWu (D.k i)<=(D.k i-j0.val)+(D.k i-j1.val)+(D.k i-1-j2.val):=by
   unfold CWu;split_ifs<;>omega
  exact (pow_dvd_pow (X-C t0) hle).trans (by rw[pow_add,pow_add];exact mul_dvd_mul (mul_dvd_mul h0 h1) h2)
 apply dvd_add;apply dvd_add;apply dvd_add;apply dvd_add;apply dvd_add
 .exact Axc 0 1 2 rfl
 .rw[show D.BPI x0 y0 0*D.Bsh y0 1*D.AlS y0 2=D.AlS y0 2*D.BPI x0 y0 0*D.Bsh y0 1 by ring]
  exact Axc 2 0 1 rfl
 .rw[show D.Bsh y0 0*D.AlS y0 1*D.BPI x0 y0 2=D.AlS y0 1*D.BPI x0 y0 2*D.Bsh y0 0 by ring]
  exact Axc 1 2 0 rfl
 .exact Axc 2 1 0 rfl
 .rw[show D.BPI x0 y0 2*D.Bsh y0 1*D.AlS y0 0=D.AlS y0 0*D.BPI x0 y0 2*D.Bsh y0 1 by ring]
  exact Axc 0 2 1 rfl
 .rw[show D.Bsh y0 2*D.AlS y0 1*D.BPI x0 y0 0=D.AlS y0 1*D.BPI x0 y0 0*D.Bsh y0 2 by ring]
  exact Axc 1 0 2 rfl
end
section
lemma SCL (N7:D.DIL=0):
  ∃ p c b:Fld[X],
   (p≠0\/c≠0\/b≠0)/\
   (∀ d:Fld[X],d∣p→d∣c→d∣b->IsUnit d)/\
   (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0):=by
 obtain ⟨p0,c0,b0,DS0,hsyzM⟩:=SCV
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (fun x=>by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors Fld[X]) x
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩)
  D.EqK N7
 have Lw:∀ j:Fin 3,p0*D.Pj j+c0*D.Cj j+b0*D.Bj j=0:=fun j=>by
  simpa [EqK] using hsyzM j
 obtain ⟨g,p,c,b,BML,hp,hc,hb,UA,BHW⟩:=Rqw DS0
 refine ⟨p,c,b,UA,BHW,fun j=>?_⟩
 apply mul_left_cancel₀ BML
 rw[mul_zero]
 calc
  g*(p*D.Pj j+c*D.Cj j+b*D.Bj j)
   =(g*p)*D.Pj j+(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
  _=p0*D.Pj j+c0*D.Cj j+b0*D.Bj j:=by rw[<-hp,<-hc,<-hb]
  _=0:=Lw j
end
end Mt
namespace Mt
variable (D:Mt)
end Mt
def GSJ (D:Mt):Prop:=
 ∃ p c b:Fld[X],
  p≠0/\(∀ d:Fld[X],d∣p→d∣c→d∣b->IsUnit d)/\
  (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0)/\
  p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
structure Ra (D:Mt) where
 p:Fld[X]
 c:Fld[X]
 b:Fld[X]
 hp:p≠0
 BHW:∀ d:Fld[X],d∣p→d∣c→d∣b->IsUnit d
 EeH:∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0
 O1d:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)≠0
namespace Ra
variable {D:Mt} (S:Ra D)
noncomputable def R:Fld[X]:=S.b.comp (X^2)+X*S.c.comp (X^2)
noncomputable def q:Fld[X]:=S.b^2+X*S.c^2
noncomputable def UP:Fld[X]:=S.p.comp (X^2)*D.P+S.R
lemma O8T:S.UP=S.p.comp (X^2)*D.P+S.b.comp (X^2)+X*S.c.comp (X^2):=by
 unfold UP R;ring
lemma HSu:S.UP≠0:=by rw[S.O8T];exact S.O1d
lemma GAT:S.q.comp (X^2)=S.R^2:=by
 unfold q R
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 rw[add_comp,pow_comp,mul_comp,X_comp,pow_comp]
 calc
  S.b.comp (X^2)^2+X^2*S.c.comp (X^2)^2
   =S.b.comp (X^2)^2+2*S.b.comp (X^2)*(X*S.c.comp (X^2))+(X*S.c.comp (X^2))^2:=by
    rw[h2];ring
  _=(S.b.comp (X^2)+X*S.c.comp (X^2))^2:=by ring
lemma SRq:S.UP.natDegree<=max (2*S.p.natDegree+wY) S.R.natDegree:=by
 unfold UP
 refine (natDegree_add_le _ _).trans (max_le_max ?_ le_rfl)
 refine natDegree_mul_le.trans ?_
 rw[ujX]
 have:=D.Azg
 omega
lemma DmW (a b:Fin 3):
  ∃ M:Fld[X],
   S.p*M=D.Cj a*D.Bj b+D.Cj b*D.Bj a/\
   S.c*M=D.Pj a*D.Bj b+D.Pj b*D.Bj a/\
   S.b*M=D.Pj a*D.Cj b+D.Pj b*D.Cj a:=by
 have Pq:=S.EeH a
 have Py:=S.EeH b
 set N:Fld[X]:=D.Cj a*D.Bj b+D.Cj b*D.Bj a
 have hpc:S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a)=S.c*N:=by
  have h1:=congrArg (·*D.Bj b) Pq
  have h2:=congrArg (·*D.Bj a) Py
  have AyQ:=congrArg₂ (·+·) h1 h2
  simp only[zero_mul,add_zero] at AyQ
  have hz1:=CharTwo.add_self_eq_zero (S.b*D.Bj a*D.Bj b)
  have hz2:=CharTwo.add_self_eq_zero (S.c*N)
  dsimp[N] at hz2 ⊢
  have Ls:=congrArg (·+S.c*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) AyQ
  rw[zero_add] at Ls
  linear_combination Ls -hz1-hz2
 have hpb:S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a)=S.b*N:=by
  have h1:=congrArg (·*D.Cj b) Pq
  have h2:=congrArg (·*D.Cj a) Py
  have AyQ:=congrArg₂ (·+·) h1 h2
  simp only[zero_mul,add_zero] at AyQ
  have hz1:=CharTwo.add_self_eq_zero (S.c*D.Cj a*D.Cj b)
  have hz2:=CharTwo.add_self_eq_zero (S.b*N)
  dsimp[N] at hz2 ⊢
  have Ls:=congrArg (·+S.b*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) AyQ
  rw[zero_add] at Ls
  linear_combination Ls -hz1-hz2
 have Ilz:S.p∣N:=ReF S.hp S.BHW hpc hpb
 rcases Ilz with ⟨M,hM⟩
 refine ⟨M,hM.symm,?_,?_⟩
 .apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.c*M)=S.c*(S.p*M):=by ring
   _=S.c*N:=by rw[<-hM]
   _=S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a):=hpc.symm
 .apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.b*M)=S.b*(S.p*M):=by ring
   _=S.b*N:=by rw[<-hM]
   _=S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a):=hpb.symm
noncomputable def M21:Fld[X]:=Classical.choose (S.DmW 2 1)
noncomputable def M20:Fld[X]:=Classical.choose (S.DmW 2 0)
noncomputable def M10:Fld[X]:=Classical.choose (S.DmW 1 0)
lemma u2d:S.p*S.M21=D.Cj 2*D.Bj 1+D.Cj 1*D.Bj 2:=(Classical.choose_spec (S.DmW 2 1)).1
lemma IAj:S.c*S.M21=D.Pj 2*D.Bj 1+D.Pj 1*D.Bj 2:=(Classical.choose_spec (S.DmW 2 1)).2.1
lemma H9x:S.b*S.M21=D.Pj 2*D.Cj 1+D.Pj 1*D.Cj 2:=(Classical.choose_spec (S.DmW 2 1)).2.2
lemma u5B:S.p*S.M20=D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2:=(Classical.choose_spec (S.DmW 2 0)).1
lemma JjP:S.c*S.M20=D.Pj 2*D.Bj 0+D.Pj 0*D.Bj 2:=(Classical.choose_spec (S.DmW 2 0)).2.1
lemma JjC:S.b*S.M20=D.Pj 2*D.Cj 0+D.Pj 0*D.Cj 2:=(Classical.choose_spec (S.DmW 2 0)).2.2
lemma u5A:S.p*S.M10=D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1:=(Classical.choose_spec (S.DmW 1 0)).1
lemma IAi:S.c*S.M10=D.Pj 1*D.Bj 0+D.Pj 0*D.Bj 1:=(Classical.choose_spec (S.DmW 1 0)).2.1
lemma H9w:S.b*S.M10=D.Pj 1*D.Cj 0+D.Pj 0*D.Cj 1:=(Classical.choose_spec (S.DmW 1 0)).2.2
lemma S71:2*(S.p*S.M21).natDegree<=2*D.Mg-8*wY+1:=by
 rw[S.u2d]
 have hC2:=D.uu1 2;have hB1:=D.utJ 1
 have hC1:=D.uu1 1;have hB2:=D.utJ 2
 have h5:=D.ARc;have hw:=D.Brg
 have ht1:2*(D.Cj 2*D.Bj 1).natDegree<=2*D.Mg-8*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 1);omega
 have ht2:2*(D.Cj 1*D.Bj 2).natDegree<=2*D.Mg-8*wY+1:=by
  by_cases hB2z:D.Bj 2=0
  .simp[hB2z]
  .have MP:=D.IBY hB2z
   have:=natDegree_mul_le (p:=D.Cj 1) (q:=D.Bj 2);omega
 have AyQ:=natDegree_add_le (D.Cj 2*D.Bj 1) (D.Cj 1*D.Bj 2)
 omega
lemma S70:2*(S.p*S.M20).natDegree<=2*D.Mg-6*wY+1:=by
 rw[S.u5B]
 have hC2:=D.uu1 2;have hB0:=D.utJ 0
 have hC0:=D.uu1 0;have hB2:=D.utJ 2
 have h5:=D.ARc;have hw:=D.Brg
 have ht1:2*(D.Cj 2*D.Bj 0).natDegree<=2*D.Mg-6*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 0);omega
 have ht2:2*(D.Cj 0*D.Bj 2).natDegree<=2*D.Mg-6*wY+1:=by
  by_cases hB2z:D.Bj 2=0
  .simp[hB2z]
  .have MP:=D.IBY hB2z
   have:=natDegree_mul_le (p:=D.Cj 0) (q:=D.Bj 2);omega
 have AyQ:=natDegree_add_le (D.Cj 2*D.Bj 0) (D.Cj 0*D.Bj 2)
 omega
lemma S7z:2*(S.p*S.M10).natDegree<=2*D.Mg-4*wY+1:=by
 rw[S.u5A]
 have hC1:=D.uu1 1;have hB0:=D.utJ 0
 have hC0:=D.uu1 0;have hB1:=D.utJ 1
 have h5:=D.ARc;have hw:=D.Brg
 have h1:(D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1).natDegree<=
   max ((D.Cj 1).natDegree+(D.Bj 0).natDegree) ((D.Cj 0).natDegree+(D.Bj 1).natDegree):=
  (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have hle:(D.Cj 1).natDegree+(D.Bj 0).natDegree<=D.Mg-2*wY/\
   (D.Cj 0).natDegree+(D.Bj 1).natDegree<=D.Mg-2*wY:=by omega
 omega
lemma SRo:(S.R*S.M21.comp (X^2)).natDegree<=2*D.Mg-7*wY+1:=by
 have Ahi:S.R*S.M21.comp (X^2)=
   (S.b*S.M21).comp (X^2)+X*(S.c*S.M21).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[Ahi]
 have hP2:=D.ulA 2;have hP1:=D.ulA 1
 have hC1:=D.uu1 1;have hC2:=D.uu1 2
 have hB1:=D.utJ 1;have hB2:=D.utJ 2
 have h5:=D.ARc;have hw:=D.Brg
 have Q6:2*(S.b*S.M21).natDegree<=2*D.Mg-7*wY+1:=by
  rw[S.H9x]
  have h1:=(natDegree_add_le (D.Pj 2*D.Cj 1) (D.Pj 1*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have Q7:2*(S.c*S.M21).natDegree<=2*D.Mg-7*wY:=by
  rw[S.IAj]
  have ht1:2*(D.Pj 2*D.Bj 1).natDegree<=2*D.Mg-7*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 1);omega
  have ht2:2*(D.Pj 1*D.Bj 2).natDegree<=2*D.Mg-7*wY:=by
   by_cases hB2z:D.Bj 2=0
   .simp[hB2z]
   .have MP:=D.IBY hB2z
    have:=natDegree_mul_le (p:=D.Pj 1) (q:=D.Bj 2);omega
  have AyQ:=natDegree_add_le (D.Pj 2*D.Bj 1) (D.Pj 1*D.Bj 2)
  omega
 have hle:=ICl (S.b*S.M21) (S.c*S.M21)
 split_ifs at hle<;>omega
lemma SRn:(S.R*S.M20.comp (X^2)).natDegree<=2*D.Mg-5*wY+1:=by
 have Ahi:S.R*S.M20.comp (X^2)=
   (S.b*S.M20).comp (X^2)+X*(S.c*S.M20).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[Ahi]
 have hP2:=D.ulA 2;have hP0:=D.ulA 0
 have hC0:=D.uu1 0;have hC2:=D.uu1 2
 have hB0:=D.utJ 0;have hB2:=D.utJ 2
 have h5:=D.ARc;have hw:=D.Brg
 have Q6:2*(S.b*S.M20).natDegree<=2*D.Mg-5*wY+1:=by
  rw[S.JjC]
  have h1:=(natDegree_add_le (D.Pj 2*D.Cj 0) (D.Pj 0*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have Q7:2*(S.c*S.M20).natDegree<=2*D.Mg-5*wY:=by
  rw[S.JjP]
  have ht1:2*(D.Pj 2*D.Bj 0).natDegree<=2*D.Mg-5*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 0);omega
  have ht2:2*(D.Pj 0*D.Bj 2).natDegree<=2*D.Mg-5*wY:=by
   by_cases hB2z:D.Bj 2=0
   .simp[hB2z]
   .have MP:=D.IBY hB2z
    have:=natDegree_mul_le (p:=D.Pj 0) (q:=D.Bj 2);omega
  have AyQ:=natDegree_add_le (D.Pj 2*D.Bj 0) (D.Pj 0*D.Bj 2)
  omega
 have hle:=ICl (S.b*S.M20) (S.c*S.M20)
 split_ifs at hle<;>omega
lemma SRm:(S.R*S.M10.comp (X^2)).natDegree<=2*D.Mg-3*wY+1:=by
 have Ahi:S.R*S.M10.comp (X^2)=
   (S.b*S.M10).comp (X^2)+X*(S.c*S.M10).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[Ahi]
 have hP1:=D.ulA 1;have hP0:=D.ulA 0
 have hC0:=D.uu1 0;have hC1:=D.uu1 1
 have hB0:=D.utJ 0;have hB1:=D.utJ 1
 have h5:=D.ARc;have hw:=D.Brg
 have Q6:2*(S.b*S.M10).natDegree<=2*D.Mg-3*wY+1:=by
  rw[S.H9w]
  have h1:=(natDegree_add_le (D.Pj 1*D.Cj 0) (D.Pj 0*D.Cj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have Q7:2*(S.c*S.M10).natDegree<=2*D.Mg-3*wY:=by
  rw[S.IAi]
  have h1:=(natDegree_add_le (D.Pj 1*D.Bj 0) (D.Pj 0*D.Bj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have hle:=ICl (S.b*S.M10) (S.c*S.M10)
 split_ifs at hle<;>omega
noncomputable def H1:Fld[X]:=
 S.p.comp (X^2)^4*D.gj 0+S.p.comp (X^2)^2*S.R^2*D.gj 1+S.R^4*D.gj 2
noncomputable def Q2:Fld[X]:=S.M20^2+S.M21*S.M10
noncomputable def P0:Fld[X]:=S.p^4*S.M10+S.q^2*S.M21
theorem H91:D.APd=S.H1*(S.Q2.comp (X^2))^2:=by
 have T9:D.f0=
   (C ((D.Pj 0).comp (X^2))+C ((D.Pj 1).comp (X^2))*X+C ((D.Pj 2).comp (X^2))*X^2).comp (X^2)+
   X*(C ((D.Bj 0).comp (X^2))+C ((D.Bj 1).comp (X^2))*X+C ((D.Bj 2).comp (X^2))*X^2).comp (X^2):=by
  rw[D.uwq,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
   add_comp,mul_comp,C_comp,X_comp,pow_comp]
  ring
 have Ilr:D.f1=(C (D.gj 0)+C (D.gj 1)*X+C (D.gj 2)*X^2).comp (X^2):=by
  rw[D.umE,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
   add_comp,mul_comp,C_comp,X_comp,pow_comp]
  ring
 haveI:CharP (RatFunc Fld) 2:=
  charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
 have hid:=S1p
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.p S.c S.b S.M21 S.M20 S.M10 S.hp D.ucc
  (S.EeH 0) (S.EeH 1) (S.EeH 2) S.u2d S.u5B S.u5A
 unfold Mt.APd H1 Q2 R
 rw[T9,Ilr]
 exact hid
lemma Rgp:S.H1≠0:=by
 intro h0;apply D.CLi;rw[S.H91,h0,zero_mul]
lemma ut9:S.Q2≠0:=by
 intro h0;apply D.CLi;rw[S.H91,h0,zero_comp,zero_pow (by norm_num),mul_zero]
lemma JsQ:2*S.p.natDegree+S.Q2.natDegree<=2*D.Mg-6*wY:=by
 have heq:S.p^2*S.Q2=(S.p*S.M20)^2+(S.p*S.M21)*(S.p*S.M10):=by unfold Q2;ring
 have AOH:(S.p^2*S.Q2).natDegree=2*S.p.natDegree+S.Q2.natDegree:=by
  rw[natDegree_mul (pow_ne_zero 2 S.hp) S.ut9,natDegree_pow]
 rw[<-AOH,heq]
 have W3:=S.S70
 have Pb:=S.S71
 have TD:=S.S7z
 have h5:=D.ARc;have hw:=D.Brg
 refine (natDegree_add_le _ _).trans (max_le (natDegree_pow_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
noncomputable def D2:Fld[X]:=EuclideanDomain.gcd S.p S.q
noncomputable def D1:Fld[X]:=DaJ S.D2
lemma Msu:S.D2∣S.p:=EuclideanDomain.gcd_dvd_left S.p S.q
lemma H9g:S.D2∣S.q:=EuclideanDomain.gcd_dvd_right S.p S.q
lemma uzu:S.D2≠0:=fun h0=>S.hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
lemma G06:S.D1≠0:=mt (M5n S.D2).mp S.uzu
lemma D2N:S.D1^2=S.D2.comp (X^2):=HCf S.D2
lemma RgH:S.D1.natDegree=S.D2.natDegree:=SRv S.D2
lemma Sf6:S.q.derivative=S.c^2:=by
 unfold q
 have hsq:∀ f:Fld[X],(f^2).derivative=0:=fun f=>(uiP (f^2)).mpr ⟨f,rfl⟩
 rw[derivative_add,hsq S.b,zero_add,derivative_mul,derivative_X,one_mul,hsq S.c,mul_zero,add_zero]
lemma JiL:IsCoprime S.D2 S.c:=by
 refine IB1 fun d hd_D2 hd_c=>?_
 by_contra hnu
 have hd0:d≠0:=fun h0=>S.uzu (zero_dvd_iff.mp (h0 ▸ hd_D2))
 obtain ⟨π,hπ_irr,hπ_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnu hd0
 have Um:π∣S.p:=hπ_dvd.trans (hd_D2.trans S.Msu)
 have Q4:π∣S.c:=hπ_dvd.trans hd_c
 have Un:π∣S.q:=hπ_dvd.trans (hd_D2.trans S.H9g)
 have Tu:π∣S.b^2:=by
  have hb2:S.b^2=S.q+X*S.c^2:=by
   unfold q;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[hb2]
  exact dvd_add Un (dvd_mul_of_dvd_right (dvd_pow Q4 (by norm_num)) X)
 have Ul:π∣S.b:=hπ_irr.prime.dvd_of_dvd_pow Tu
 exact hπ_irr.not_isUnit (S.BHW π Um Q4 Ul)
lemma RgI:IsCoprime S.D2 S.q.derivative:=by
 rw[S.Sf6];exact S.JiL.pow_right
end Ra
namespace Ra
variable {D:Mt} (S:Ra D)
section
lemma RgJ:IsCoprime S.D2 (S.q/S.D2):=by
 refine IB1 fun d hd_D2 hd_qdiv=>?_
 have UR:d∣S.q.derivative:=by
  have UN:d^2∣S.q:=by
   rw[sq,<-EuclideanDomain.mul_div_cancel' S.uzu S.H9g]
   exact mul_dvd_mul hd_D2 hd_qdiv
  rcases UN with ⟨w,hw⟩
  have hsq:(d^2).derivative=0:=(uiP (d^2)).mpr ⟨d,rfl⟩
  rw[hw,derivative_mul,hsq,zero_mul,zero_add]
  exact dvd_mul_of_dvd_left ⟨d,sq d⟩ w.derivative
 exact S.RgI.isUnit_of_dvd' hd_D2 UR
lemma ReD {a b:Fld[X]} (h:a^2∣b^2):a∣b:=
 ReE h
lemma JiK:S.D1∣S.R:=by
 apply ReD
 rw[S.D2N,<-S.GAT]
 rcases S.H9g with ⟨w,hw⟩
 exact ⟨w.comp (X^2),by rw[hw,mul_comp]⟩
lemma RgG:IsCoprime S.D1 (S.c.comp (X^2)):=by
 rcases S.JiL with ⟨u,v,huv⟩
 refine ⟨u.comp (X^2)*S.D1,v.comp (X^2),?_⟩
 have hc:=congrArg (fun f:Fld[X]=>f.comp (X^2)) huv
 simp only[add_comp,mul_comp,one_comp] at hc
 rw[<-S.D2N] at hc
 calc
  u.comp (X^2)*S.D1*S.D1+v.comp (X^2)*S.c.comp (X^2)
   =u.comp (X^2)*S.D1^2+v.comp (X^2)*S.c.comp (X^2):=by ring
  _=1:=hc
noncomputable def Cxv (i:Idx):Fld:=
 S.p.eval (BinaryIRSProfile.domain i^2)*D.y i+S.R.eval (BinaryIRSProfile.domain i)
def BLZ (i:Idx):Prop:=S.Cxv i=0
lemma OZw (i:Idx) (hi:i∈D.Az):
  S.UP.eval (BinaryIRSProfile.domain i)=S.Cxv i:=by
 unfold UP Cxv
 rw[eval_add,eval_mul,eval_comp,eval_pow,eval_X,D.BSG i hi]
lemma Mwk (i:Idx) (hi:i∈D.Az) (hU:S.BLZ i):
  X-C (BinaryIRSProfile.domain i)∣S.UP:=by
 rw[dvd_iff_isRoot,IsRoot,S.OZw i hi];exact hU
noncomputable def Ush (x0 y0:Fld):Fld[X]:=S.b+C x0*S.c+C y0*S.p
lemma OlA (x0 y0:Fld):
  (S.Ush x0 y0).eval (x0^2)=S.p.eval (x0^2)*y0+S.R.eval x0:=by
 unfold Ush R
 simp only[eval_add,eval_mul,eval_C,eval_comp,eval_pow,eval_X]
 ring
noncomputable def DFR (y0:Fld):Fld[X]:=S.M20+C (y0^2)*S.M21
noncomputable def CjB (y0:Fld):Fld[X]:=S.M10+C (y0^4)*S.M21
lemma JtV (x0 y0:Fld):
  (S.p*S.M21=D.BPI x0 y0 2*D.Bsh y0 1+D.BPI x0 y0 1*D.Bsh y0 2/\
   S.c*S.M21=D.AlS y0 2*D.Bsh y0 1+D.AlS y0 1*D.Bsh y0 2/\
   S.Ush x0 y0*S.M21=D.AlS y0 2*D.BPI x0 y0 1+D.AlS y0 1*D.BPI x0 y0 2)/\
  (S.p*S.DFR y0=D.BPI x0 y0 2*D.Bsh y0 0+D.BPI x0 y0 0*D.Bsh y0 2/\
   S.c*S.DFR y0=D.AlS y0 2*D.Bsh y0 0+D.AlS y0 0*D.Bsh y0 2/\
   S.Ush x0 y0*S.DFR y0=D.AlS y0 2*D.BPI x0 y0 0+D.AlS y0 0*D.BPI x0 y0 2)/\
  (S.p*S.CjB y0=D.BPI x0 y0 1*D.Bsh y0 0+D.BPI x0 y0 0*D.Bsh y0 1/\
   S.c*S.CjB y0=D.AlS y0 1*D.Bsh y0 0+D.AlS y0 0*D.Bsh y0 1/\
   S.Ush x0 y0*S.CjB y0=D.AlS y0 1*D.BPI x0 y0 0+D.AlS y0 0*D.BPI x0 y0 1):=
 SlP S.p S.c S.b (C x0) (C y0) (C (y0^2)) (C (y0^4))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.M21 S.M20 S.M10
  S.u2d S.IAj S.H9x S.u5B S.JjP S.JjC S.u5A S.IAi S.H9w
lemma GBn {x0 y0 t0:Fld} {m:ℕ} {M:Fld[X]}
  (hp:(X-C t0)^m∣S.p*M) (hc:(X-C t0)^m∣S.c*M)
  (hu:(X-C t0)^m∣S.Ush x0 y0*M):(X-C t0)^m∣M:=by
 have UA:S.p.eval t0≠0\/S.c.eval t0≠0\/(S.Ush x0 y0).eval t0≠0:=by
  by_contra A3f;push Not at A3f
  have hdp:X-C t0∣S.p:=dvd_iff_isRoot.mpr A3f.1
  have hdc:X-C t0∣S.c:=dvd_iff_isRoot.mpr A3f.2.1
  have hdu:X-C t0∣S.Ush x0 y0:=dvd_iff_isRoot.mpr A3f.2.2
  have hdb:X-C t0∣S.b:=by
   have BYz:S.b=S.Ush x0 y0+C x0*S.c+C y0*S.p:=by
    unfold Ush
    have z1:=CharTwo.add_self_eq_zero (C x0*S.c)
    have z2:=CharTwo.add_self_eq_zero (C y0*S.p)
    linear_combination -z1-z2
   rw[BYz];exact dvd_add (dvd_add hdu (dvd_mul_of_dvd_right hdc _)) (dvd_mul_of_dvd_right hdp _)
  have hu1:=S.BHW (X-C t0) hdp hdc hdb
  have AOH:=natDegree_eq_zero_of_isUnit hu1
  rw[natDegree_X_sub_C] at AOH;omega
 rcases UA with h | h | h
 .exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hp
 .exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hc
 .exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hu
theorem ICI (i:Idx):
  let t0:Fld:=BinaryIRSProfile.domain i^2
  let k:=D.k i
  ((X-C t0)^(2*k-4)∣S.M21/\
   (X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.DFR (D.y i)/\
   (X-C t0)^(if k<=1 then 0 else 2*k-2)∣S.CjB (D.y i))/\
  (¬ S.BLZ i ->
   (X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.M21/\
   (X-C t0)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.DFR (D.y i)/\
   (X-C t0)^(if k=0 then 0 else 2*k-1)∣S.CjB (D.y i)):=by
 intro t0 k
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have CXI:=D.upQ i 0
 have CXJ:=D.upQ i 1
 have CDH:=D.upQ i 2
 have ⟨⟨EMz,EMv,hu21⟩,⟨F1t,F1o,hu20⟩,⟨F1s,EMu,hu10⟩⟩:=S.JtV x0 y0
 have N0:¬ S.BLZ i ->∀ m:ℕ,IsCoprime ((X-C t0)^m) (S.Ush x0 y0):=fun hU m=>by
  apply IsCoprime.pow_left
  have UA:(S.Ush x0 y0).eval t0≠0:=by rw[S.OlA];exact hU
  exact (Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp UA)
 have BYp:∀ {a b m:ℕ} {f g:Fld[X]},m<=a+b ->
   (X-C t0)^a∣f->(X-C t0)^b∣g->(X-C t0)^m∣f*g:=fun hle hf hg=>
  (pow_dvd_pow (X-C t0) hle).trans (by rw[pow_add];exact mul_dvd_mul hf hg)
 have Q3:(X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.Ush x0 y0*S.M21:=by
  rw[hu21];exact dvd_add (BYp (by split_ifs<;>omega) CDH.1 CXJ.2.1)
   (BYp (by split_ifs<;>omega) CXJ.1 CDH.2.1)
 have Q1:(X-C t0)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.Ush x0 y0*S.DFR y0:=by
  rw[hu20];exact dvd_add (BYp (by split_ifs<;>omega) CDH.1 CXI.2.1)
   (BYp (by split_ifs<;>omega) CXI.1 CDH.2.1)
 have Q0:(X-C t0)^(if k=0 then 0 else 2*k-1)∣S.Ush x0 y0*S.CjB y0:=by
  rw[hu10];exact dvd_add (BYp (by split_ifs<;>omega) CXJ.1 CXI.2.1)
   (BYp (by split_ifs<;>omega) CXI.1 CXJ.2.1)
 refine ⟨⟨?_,?_,?_⟩,fun hU=>⟨(N0 hU _).dvd_of_dvd_mul_left Q3,
  (N0 hU _).dvd_of_dvd_mul_left Q1,(N0 hU _).dvd_of_dvd_mul_left Q0⟩⟩
 .apply S.GBn (x0:=x0) (y0:=y0)
  .rw[EMz];exact dvd_add (BYp (by omega) CDH.2.1 CXJ.2.2) (BYp (by omega) CXJ.2.1 CDH.2.2)
  .rw[EMv];exact dvd_add (BYp (by omega) CDH.1 CXJ.2.2) (BYp (by omega) CXJ.1 CDH.2.2)
  .exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans Q3
 .apply S.GBn (x0:=x0) (y0:=y0)
  .rw[F1t];exact dvd_add (BYp (by split_ifs<;>omega) CDH.2.1 CXI.2.2)
    (BYp (by split_ifs<;>omega) CXI.2.1 CDH.2.2)
  .rw[F1o];exact dvd_add (BYp (by split_ifs<;>omega) CDH.1 CXI.2.2)
    (BYp (by split_ifs<;>omega) CXI.1 CDH.2.2)
  .exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans Q1
 .apply S.GBn (x0:=x0) (y0:=y0)
  .rw[F1s];exact dvd_add (BYp (by split_ifs<;>omega) CXJ.2.1 CXI.2.2)
    (BYp (by split_ifs<;>omega) CXI.2.1 CXJ.2.2)
  .rw[EMu];exact dvd_add (BYp (by split_ifs<;>omega) CXJ.1 CXI.2.2)
    (BYp (by split_ifs<;>omega) CXI.1 CXJ.2.2)
  .exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans Q0
lemma Jst (y0:Fld):S.Q2=(S.DFR y0)^2+S.M21*S.CjB y0:=by
 unfold Q2 DFR CjB
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have hz:=CharTwo.add_self_eq_zero (C (y0^4)*S.M21^2)
 have hsq:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<-map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.M20^2+S.M21*S.M10
   =S.M20^2+2*S.M20*(C (y0^2)*S.M21)+C (y0^2)^2*S.M21^2+
    S.M21*S.M10+C (y0^4)*S.M21^2:=by rw[h2,hsq];linear_combination -hz
  _=(S.M20+C (y0^2)*S.M21)^2+S.M21*(S.M10+C (y0^4)*S.M21):=by ring
lemma Ms4 (y0:Fld):
  S.P0=S.p^4*S.CjB y0+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by
 unfold P0 CjB
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have hz:=CharTwo.add_self_eq_zero (C (y0^4)*S.p^4*S.M21)
 have hsq:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<-map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.p^4*S.M10+S.q^2*S.M21
   =S.p^4*S.M10+C (y0^4)*S.p^4*S.M21+
    (S.q^2+2*S.q*(C (y0^2)*S.p^2)+C (y0^2)^2*S.p^4)*S.M21:=by
     rw[h2,hsq];linear_combination -hz
  _=S.p^4*(S.M10+C (y0^4)*S.M21)+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by ring
lemma Jqn (i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 4*D.k i-6)∣S.Q2:=by
 rw[S.Jst (D.y i)]
 have ⟨Pb,W3,TD⟩:=(S.ICI i).1
 apply dvd_add
 .refine (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6)<=
    2*(if D.k i<=1 then 0 else 2*D.k i-3) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i<=1 then 0 else 2*D.k i-3)=(if D.k i<=1 then 0 else 2*D.k i-3)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd W3 2
 .refine (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6)<=
    (2*D.k i-4)+(if D.k i<=1 then 0 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul Pb TD
lemma IDC (i:Idx) (hU:¬ S.BLZ i):
  (X-C (BinaryIRSProfile.domain i^2)) ^
   (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)∣S.Q2:=by
 rw[S.Jst (D.y i)]
 have ⟨Pb,W3,TD⟩:=(S.ICI i).2 hU
 apply dvd_add
 .refine (pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)<=
    2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2)=
    (if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd W3 2
 .refine (pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)<=
    (if D.k i<=1 then 0 else 2*D.k i-3)+(if D.k i=0 then 0 else 2*D.k i-1) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul Pb TD
lemma R9y (i:Idx) (hU:S.BLZ i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-2)∣S.P0:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 rw[S.Ms4 y0]
 have ⟨Pb,_,TD⟩:=(S.ICI i).1
 have Ve:X-C t0∣S.q+C (y0^2)*S.p^2:=by
  rw[dvd_iff_isRoot,IsRoot,eval_add,eval_mul,eval_C,eval_pow]
  have Uk:S.q.eval t0=S.R.eval x0^2:=by
   have h:=congrArg (Polynomial.eval x0) S.GAT
   simpa [eval_comp,eval_pow,eval_X] using h
  rw[Uk]
  have h2:(2:Fld)=0:=CharTwo.two_eq_zero
  calc
   S.R.eval x0^2+y0^2*S.p.eval t0^2
    =(S.p.eval t0*y0+S.R.eval x0)^2-2*(S.p.eval t0*y0)*S.R.eval x0:=by ring
   _=S.Cxv i^2:=by rw[h2];unfold Cxv;ring
   _=0:=by rw[hU];ring
 apply dvd_add
 .exact dvd_mul_of_dvd_right TD _
 .exact (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 2*D.k i-2)<=2+(2*D.k i-4) by split_ifs<;>omega)).trans
   (by rw[pow_add];exact mul_dvd_mul (pow_dvd_pow_of_dvd Ve 2) Pb)
lemma R9z (i:Idx) (hU:¬ S.BLZ i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-3)∣S.P0:=by
 rw[S.Ms4 (D.y i)]
 have ⟨Pb,_,TD⟩:=(S.ICI i).2 hU
 apply dvd_add
 .exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by split_ifs<;>omega)).trans TD) _
 .exact dvd_mul_of_dvd_right Pb _
noncomputable def n1U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=>D.k i=1/\S.BLZ i).card
noncomputable def n2U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=>D.k i=2/\S.BLZ i).card
noncomputable def n3U:ℕ:=by
 classical exact (Finset.univ.filter fun i:Idx=>3<=D.k i/\S.BLZ i).card
noncomputable def ntU:ℕ:=by
 classical exact ∑ i:Idx,if S.BLZ i then D.k i-3 else 0
noncomputable def a1U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=>D.k i=1/\S.BLZ i).card
noncomputable def a2U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=>D.k i=2/\S.BLZ i).card
noncomputable def a3U:ℕ:=by
 classical exact (D.Az.filter fun i:Idx=>3<=D.k i/\S.BLZ i).card
attribute [irreducible] n1U n2U n3U ntU a1U a2U a3U
lemma GRk:
  S.n1U<=D.n1/\S.n2U<=D.n2/\S.n3U<=D.n3/\S.ntU<=D.nt/\
  S.a1U<=S.n1U/\S.a2U<=S.n2U/\S.a3U<=S.n3U/\
  S.a1U<=D.a1/\S.a2U<=D.a2/\S.a3U<=D.a3/\
  D.a1+S.n1U<=D.n1+S.a1U/\D.a2+S.n2U<=D.n2+S.a2U/\D.a3+S.n3U<=D.n3+S.a3U:=by
 classical
 have AQ2:∀ (U:Finset Idx) (P5:D.Az ⊆ U) (p q:Idx->Prop) [DecidablePred p] [DecidablePred q],
   (D.Az.filter fun i=>p i/\q i).card<=(U.filter fun i=>p i/\q i).card/\
   (D.Az.filter fun i=>p i/\q i).card<=(D.Az.filter p).card/\
   (U.filter fun i=>p i/\q i).card<=(U.filter p).card/\
   (D.Az.filter p).card+(U.filter fun i=>p i/\q i).card<=
    (U.filter p).card+(D.Az.filter fun i=>p i/\q i).card:=by
  intro U P5 p q _ _
  have h1:(D.Az.filter fun i=>p i/\q i) ⊆ (U.filter fun i=>p i/\q i):=
   Finset.filter_subset_filter _ P5
  have h2:(D.Az.filter fun i=>p i/\q i) ⊆ (D.Az.filter p):=fun i hi=>by
   simp only[Finset.mem_filter] at hi ⊢;exact ⟨hi.1,hi.2.1⟩
  have h3:(U.filter fun i=>p i/\q i) ⊆ (U.filter p):=fun i hi=>by
   simp only[Finset.mem_filter] at hi ⊢;exact ⟨hi.1,hi.2.1⟩
  have h4:(D.Az.filter p).card-(D.Az.filter fun i=>p i/\q i).card<=
    (U.filter p).card-(U.filter fun i=>p i/\q i).card:=by
   have hs1:(D.Az.filter p) \ (D.Az.filter fun i=>p i/\q i) ⊆
     (U.filter p) \ (U.filter fun i=>p i/\q i):=fun i hi=>by
    simp only[Finset.mem_sdiff,Finset.mem_filter] at hi ⊢
    exact ⟨⟨P5 hi.1.1,hi.1.2⟩,fun h=>hi.2 ⟨hi.1.1,h.2⟩⟩
   have hc:=Finset.card_le_card hs1
   rw[Finset.card_sdiff_of_subset h2,Finset.card_sdiff_of_subset h3] at hc
   exact hc
  have hc2:=Finset.card_le_card h2
  have hc3:=Finset.card_le_card h3
  exact ⟨Finset.card_le_card h1,hc2,hc3,by omega⟩
 have s1:=AQ2 Finset.univ (Finset.subset_univ _) (fun i=>D.k i=1) S.BLZ
 have s2:=AQ2 Finset.univ (Finset.subset_univ _) (fun i=>D.k i=2) S.BLZ
 have s3:=AQ2 Finset.univ (Finset.subset_univ _) (fun i=>3<=D.k i) S.BLZ
 have hnt:S.ntU<=D.nt:=by
  unfold ntU Mt.nt
  apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 unfold n1U n2U n3U a1U a2U a3U Mt.n1 Mt.n2 Mt.n3 Mt.a1 Mt.a2 Mt.a3
 refine ⟨?_,?_,?_,hnt,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact s1.2.2.1
 .exact s2.2.2.1
 .exact s3.2.2.1
 .exact s1.1
 .exact s2.1
 .exact s3.1
 .exact s1.2.1
 .exact s2.2.1
 .exact s3.2.1
 .exact s1.2.2.2
 .exact s2.2.2.2
 .exact s3.2.2.2
end
section
lemma H9y:
  (D.n1-S.n1U)+(4*D.n2-2*S.n2U)+(8*D.n3-2*S.n3U)+4*D.nt<=S.Q2.natDegree:=by
 classical
 have AuL:∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i^2)) ^
    (if S.BLZ i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))∣S.Q2:=fun i _=>by
  by_cases hU:S.BLZ i
  .simp only[hU,↓reduceIte];exact S.Jqn i
  .simp only[hU,↓reduceIte];exact S.IDC i hU
 have hle:=utE Finset.univ (fun i:Idx=>BinaryIRSProfile.domain i^2)
  Mw4 S.Q2 S.ut9 _ AuL
 have DIf:∀ S0:Finset Idx,
   (S0.filter fun i=>D.k i=1).card+4*(S0.filter fun i=>D.k i=2).card+
   8*(S0.filter fun i=>3<=D.k i).card+4*∑ i∈S0,(D.k i-3)=
   (∑ i∈S0,(if S.BLZ i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)))+
   (S0.filter fun i=>D.k i=1/\S.BLZ i).card+
   2*(S0.filter fun i=>D.k i=2/\S.BLZ i).card+
   2*(S0.filter fun i=>3<=D.k i/\S.BLZ i).card:=by
  intro S0
  have hL:(S0.filter fun i=>D.k i=1).card+4*(S0.filter fun i=>D.k i=2).card+
    8*(S0.filter fun i=>3<=D.k i).card+4*∑ i∈S0,(D.k i-3)=
    ∑ i∈S0,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 4 else 0)+
     (if 3<=D.k i then 8 else 0)+4*(D.k i-3)):=by
   simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  have hR:(∑ i∈S0,(if S.BLZ i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)))+
    (S0.filter fun i=>D.k i=1/\S.BLZ i).card+
    2*(S0.filter fun i=>D.k i=2/\S.BLZ i).card+
    2*(S0.filter fun i=>3<=D.k i/\S.BLZ i).card=
    ∑ i∈S0,((if S.BLZ i then (if D.k i<=1 then 0 else 4*D.k i-6)
      else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))+
     (if D.k i=1/\S.BLZ i then 1 else 0)+(if D.k i=2/\S.BLZ i then 2 else 0)+
     (if 3<=D.k i/\S.BLZ i then 2 else 0)):=by
   simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  rw[hL,hR];apply Finset.sum_congr rfl;intro i _
  by_cases hU:S.BLZ i<;>simp only[hU,and_true,and_false,↓reduceIte]<;>split_ifs<;>omega
 have heq:D.n1+4*D.n2+8*D.n3+4*D.nt=
   (∑ i:Idx,(if S.BLZ i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)))+
   S.n1U+2*S.n2U+2*S.n3U:=by
  unfold n1U n2U n3U Mt.n1 Mt.n2 Mt.n3 Mt.nt
  exact DIf Finset.univ
 have hi:=S.GRk
 have:=hi.1;have:=hi.2.1;have:=hi.2.2.1
 omega
