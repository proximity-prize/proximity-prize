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
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
noncomputable def kv6 (p:Fld[X]):Fld[X]:=
 p.map (YMG Fld).symm.toRingHom
lemma kvb (p:Fld[X]):(kv6 p)^2=p.comp (X^2):=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>
   have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
   unfold kv6 at ha hb ⊢
   rw[Polynomial.map_add,add_comp,← ha,← hb]
   calc
    (a.map _+b.map _)^2=a.map _^2+2*a.map _*b.map _+b.map _^2:=by ring
    _=a.map _^2+b.map _^2:=by rw[h2];ring
 | monomial n c=>
   unfold kv6
   rw[map_monomial,monomial_comp,monomial_pow]
   change (monomial (n*2)) (((YMG Fld).symm c)^2)=C c*(X^2)^n
   rw[YN0,← pow_mul,mul_comm 2 n,C_mul_X_pow_eq_monomial]
lemma kR (p:Fld[X]):kv6 p=0↔p=0:=by
 unfold kv6
 exact Polynomial.map_eq_zero_iff (YMG Fld).symm.injective
lemma kU (p:Fld[X]):(kv6 p).natDegree=p.natDegree:=by
 unfold kv6
 exact Polynomial.natDegree_map_eq_of_injective (YMG Fld).symm.injective p
lemma utY {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n)=p.coeff n:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw[add_comp,coeff_add,coeff_add,ha,hb]
 | monomial m c=>
   rw[monomial_comp,← pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
   by_cases h:m=n
   ·subst h;simp
   ·have h2:2*m≠2*n:=by omega
    simp[h,h2]
lemma uvd {R:Type*} [CommRing R] (p:R[X]) (n:ℕ):
  (p.comp (X^2)).coeff (2*n+1)=0:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=> rw[add_comp,coeff_add,ha,hb,add_zero]
 | monomial m c=>
   rw[monomial_comp,← pow_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
   have h:2*m≠2*n+1:=by omega
   simp[h]
lemma uhb {R:Type*} [CommRing R] (p:R[X]):p.comp (X^2)=0↔p=0:=by
 constructor
 ·intro h;ext n
  have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
  rw[utY,coeff_zero] at this
  exact this
 ·rintro rfl;simp
lemma ujX {R:Type*} [CommRing R] [IsDomain R] (p:R[X]):
  (p.comp (X^2)).natDegree=2*p.natDegree:=by
 rw[natDegree_comp,natDegree_X_pow,mul_comm]
lemma kQ {R:Type*} [CommRing R] (A B:R[X]) (n:ℕ):
  (A.comp (X^2)+X*B.comp (X^2)).coeff n =
   if n % 2=0 then A.coeff (n/2) else B.coeff (n/2):=by
 rw[coeff_add]
 by_cases h:n % 2=0
 ·simp only[h,↓reduceIte]
  have hn:n=2*(n/2):=by omega
  conv_lhs=> rw[hn]
  rw[utY]
  cases h0:n/2 with
  | zero=> simp
  | succ m=>
    have h1:2*(m+1)=(2*m+1)+1:=by omega
    rw[h1,coeff_X_mul,uvd,add_zero]
 ·simp only[h,↓reduceIte]
  have hn:n=2*(n/2)+1:=by omega
  conv_lhs=> rw[hn]
  rw[uvd,zero_add,coeff_X_mul,utY]
lemma kvg {R:Type*} [CommRing R] (A B:R[X]):
  A.comp (X^2)+X*B.comp (X^2)=0↔A=0/\B=0:=by
 constructor
 ·intro h
  constructor<;>ext n
  ·have:=congrArg (fun q:R[X]=> q.coeff (2*n)) h
   rw[kQ,coeff_zero] at this
   have hm:(2*n) % 2=0:=by omega
   have hd:(2*n)/2=n:=by omega
   simpa [hm,hd] using this
  ·have:=congrArg (fun q:R[X]=> q.coeff (2*n+1)) h
   rw[kQ,coeff_zero] at this
   have hm: ¬ (2*n+1) % 2=0:=by omega
   have hd:(2*n+1)/2=n:=by omega
   simpa [hm,hd] using this
 ·rintro ⟨rfl,rfl⟩;simp
lemma kW {R:Type*} [CommRing R] (A B:R[X]) (hB:B≠0):
  2*B.natDegree+1<=(A.comp (X^2)+X*B.comp (X^2)).natDegree:=by
 apply le_natDegree_of_ne_zero
 rw[kQ]
 have hm: ¬ (2*B.natDegree+1) % 2=0:=by omega
 have hd:(2*B.natDegree+1)/2=B.natDegree:=by omega
 simp only[hm,hd,↓reduceIte]
 exact leadingCoeff_ne_zero.mpr hB
open Classical in
lemma kM {R:Type*} [CommRing R] [IsDomain R] (A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).natDegree<=
   max (2*A.natDegree) (if B=0 then 0 else 2*B.natDegree+1):=by
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·rw[ujX];exact le_max_left _ _
 ·by_cases hB:B=0
  ·simp[hB]
  ·simp only[hB,↓reduceIte]
   have a7:B.comp (X^2)≠0:=mt (uhb B).mp hB
   rw[natDegree_X_mul a7,ujX];exact le_max_right _ _
lemma uwl {R:Type*} [CommRing R] [CharP R 2] (p:R[X]):
  (p.comp (X^2)).derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_zero]
 by_cases h:(n+1) % 2=0
 ·have a7:((n:R)+1)=0:=by
   have hdiv:n+1=2*((n+1)/2):=by omega
   have h2:(2:R)=0:=CharTwo.two_eq_zero
   calc
    (n:R)+1=((n+1:ℕ):R):=by push_cast;rfl
    _=((2*((n+1)/2):ℕ):R):=congrArg Nat.cast hdiv
    _=(2:R)*(((n+1)/2:ℕ):R):=by push_cast;rfl
    _=0:=by rw[h2,zero_mul]
  rw[a7,mul_zero]
 ·have hn:n+1=2*((n+1)/2)+1:=by omega
  rw[hn,uvd,zero_mul]
lemma kve {R:Type*} [CommRing R] [CharP R 2] (A B:R[X]):
  (A.comp (X^2)+X*B.comp (X^2)).derivative=B.comp (X^2):=by
 rw[derivative_add,uwl,zero_add,derivative_mul,derivative_X,one_mul,
  uwl,mul_zero,add_zero]
noncomputable def evenPart {F:Type*} [Semiring F] (p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k))
noncomputable def kH {F:Type*} [Semiring F] (p:F[X]):F[X]:=
 ∑ k∈Finset.range (p.natDegree/2+1),monomial k (p.coeff (2*k+1))
lemma kX {F:Type*} [Semiring F] (p:F[X]) (k:ℕ):
  (evenPart p).coeff k=p.coeff (2*k):=by
 unfold evenPart;rw[udi]
 by_cases hk:k<p.natDegree/2+1
 ·rw[Finset.sum_eq_single k]
  ·simp
  ·intro m _ hne;simp[coeff_monomial,hne]
  ·intro hnot;exact absurd (Finset.mem_range.mpr hk) hnot
 ·rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m hm
  have:=Finset.mem_range.mp hm
  simp[coeff_monomial,show m≠k by omega]
lemma kY {F:Type*} [Semiring F] (p:F[X]) (k:ℕ):
  (kH p).coeff k=p.coeff (2*k+1):=by
 unfold kH;rw[udi]
 by_cases hk:k<p.natDegree/2+1
 ·rw[Finset.sum_eq_single k]
  ·simp
  ·intro m _ hne;simp[coeff_monomial,hne]
  ·intro hnot;exact absurd (Finset.mem_range.mpr hk) hnot
 ·rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  apply Finset.sum_eq_zero;intro m hm
  have:=Finset.mem_range.mp hm
  simp[coeff_monomial,show m≠k by omega]
lemma kS {R:Type*} [CommRing R] (p:R[X]):
  (evenPart p).comp (X^2)+X*(kH p).comp (X^2)=p:=by
 ext n
 rw[kQ,kX,kY]
 split_ifs with h
 ·rw[show 2*(n/2)=n by omega]
 ·rw[show 2*(n/2)+1=n by omega]
lemma uiP (p:Fld[X]):p.derivative=0↔∃ q:Fld[X],p=q^2:=by
 constructor
 ·intro hd
  have hodd:kH p=0:=by
   have h1:=congrArg Polynomial.derivative (kS p)
   rw[kve,hd] at h1
   exact (uhb (kH p)).mp h1
  refine ⟨kv6 (evenPart p),?_⟩
  rw[kvb]
  have h2:=kS p
  rw[hodd,zero_comp,mul_zero,add_zero] at h2
  exact h2.symm
 ·rintro ⟨q,rfl⟩
  rw[sq,derivative_mul,show q.derivative*q+q*q.derivative=q.derivative*q+q.derivative*q by ring]
  exact CharTwo.add_self_eq_zero _
end
section
theorem utE {ι:Type*} {F:Type*} [Field F]
  (S:Finset ι) (f:ι->F) (hf:Function.Injective f)
  (p:F[X]) (hp:p≠0) (m:ι->ℕ)
  (a8: ∀ i∈S,(X-C (f i))^m i∣p):
  ∑ i∈S,m i<=p.natDegree:=by
 have a7:(∏ i∈S,(X-C (f i))^m i)∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ hij
   apply IsCoprime.pow
   have a9:f j-f i≠0:=sub_ne_zero.mpr (fun h=> hij (hf h.symm))
   refine ⟨C (f j-f i)⁻¹,-C (f j-f i)⁻¹,?_⟩
   calc
    C (f j-f i)⁻¹*(X-C (f i)) + -C (f j-f i)⁻¹*(X-C (f j))
     = C (f j-f i)⁻¹*C (f j-f i):=by rw[map_sub];ring
    _=1:=by rw[← map_mul,inv_mul_cancel₀ a9,map_one]
  ·exact a8
 have hdeg:(∏ i∈S,(X-C (f i))^m i).natDegree = ∑ i∈S,m i:=by
  rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))]
  apply Finset.sum_congr rfl;intro i _
  rw[natDegree_pow (X-C (f i)) (m i),natDegree_X_sub_C,mul_one]
 rw[← hdeg]
 exact natDegree_le_of_dvd a7 hp
lemma kvf:Function.Injective (fun i:Idx=> BinaryIRSProfile.domain i^2):=by
 intro i j h
 have a7:frobenius Fld 2 (BinaryIRSProfile.domain i)=frobenius Fld 2 (BinaryIRSProfile.domain j):=by
  simpa [frobenius_def] using h
 exact BinaryIRSProfile.domain.injective (frobenius_inj Fld 2 a7)
lemma u03 (p:Fld[X]) (x:Fld) (m:ℕ):
  (X-C x)^(2*m)∣p.comp (X^2)↔(X-C (x^2))^m∣p:=by
 have hsq:(X-C x:Fld[X])^2=X^2-C (x^2):=by
  have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
  calc
   (X-C x:Fld[X])^2=X^2-2*X*C x+C x^2:=by ring
   _=X^2+C (x^2):=by rw[h2,map_pow];ring
   _=X^2-C (x^2):=by rw[sub_eq_add_neg,CharTwo.neg_eq]
 constructor
 ·rintro ⟨q,hq⟩
  have a9:(X-C x)^m∣kv6 p:=by
   by_cases hp:p=0
   ·simp[hp,kv6]
   ·have a8:kv6 p≠0:=mt (kR p).mp hp
    rw[← le_rootMultiplicity_iff a8]
    have ai:=(le_rootMultiplicity_iff (pow_ne_zero 2 a8)).mpr
     (by rw[kvb];exact ⟨q,hq⟩)
    rw[sq,rootMultiplicity_mul (mul_ne_zero a8 a8)] at ai
    omega
  rcases a9 with ⟨r,hr⟩
  have a7:=congrArg (· ^ 2) hr
  rw[kvb,mul_pow,← pow_mul,mul_comm m 2,pow_mul,hsq] at a7
  have aj: ∀ r0:Fld[X],r0^2=(r0.map (frobenius Fld 2)).comp (X^2):=fun r0=> by
   induction r0 using Polynomial.induction_on' with
   | add a b ha hb=>
     have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
     rw[Polynomial.map_add,add_comp,← ha,← hb]
     calc
      (a+b)^2=a^2+2*a*b+b^2:=by ring
      _=a^2+b^2:=by rw[h2];ring
   | monomial k c=>
     rw[map_monomial,monomial_comp,monomial_pow,← pow_mul,mul_comm 2 k,
      C_mul_X_pow_eq_monomial,frobenius_def]
  rw[aj r] at a7
  refine ⟨r.map (frobenius Fld 2),?_⟩
  have ab:p.comp (X^2)=((X-C (x^2))^m*r.map (frobenius Fld 2)).comp (X^2):=by
   rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp];exact a7
  exact sub_eq_zero.mp ((uhb _).mp (by rw[sub_comp,ab,sub_self]))
 ·rintro ⟨q,rfl⟩
  refine ⟨q.comp (X^2),?_⟩
  rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,← hsq,← pow_mul]
lemma uum {F:Type*} [Field F] (p:F[X]) (a:F) (m:ℕ)
  (h: ∀ i < m,(p.comp (C a+X)).coeff i=0):
  (X-C a)^m∣p:=by
 have hx:X^m∣p.comp (C a+X):=X_pow_dvd_iff.mpr h
 rcases hx with ⟨q,hq⟩
 refine ⟨q.comp (X-C a),?_⟩
 have hb:=congrArg (fun f:F[X]=> f.comp (X-C a)) hq
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,X_comp,C_comp,add_sub_cancel,comp_X] at hb
 exact hb
lemma kO {F:Type*} [Field F] (p:F[X]) (a:F) (m:ℕ)
  (h:(X-C a)^m∣p):
  ∀ i < m,(p.comp (C a+X)).coeff i=0:=by
 rcases h with ⟨q,rfl⟩
 rw[mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_left]
 exact X_pow_dvd_iff.mp (dvd_mul_right _ _)
section QuadResultant
variable {K:Type*} [Field K] [CharP K 2]
lemma kT (g0 g1 g2:K) (av:g2≠0):
  let L:=AlgebraicClosure K
  let ι:K →+* L:=algebraMap K L
  ∃ (r1 r2 α β:L),
   α^2=r1/\β^2=r2/\
   r1+r2=ι g1/ι g2/\r1*r2=ι g0/ι g2/\
   (C g0+C g1*X+C g2*X^2).map ι=C (ι g2)*(X-C r1)*(X-C r2)/\
   ((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι =
    C (ι g2)*((X-C α)^2*(X-C β)^2):=by
 intro L ι
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have h2L:(2:L)=0:=CharTwo.two_eq_zero
 have hnegL: ∀ u:L,-u=u:=CharTwo.neg_eq
 have a7:ι g2≠0:=(map_ne_zero ι).mpr av
 set G:L[X]:=(C g0+C g1*X+C g2*X^2).map ι
 have aj:G=C (ι g0)+C (ι g1)*X+C (ι g2)*X^2:=by
  simp[G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have ap:G.degree≠0:=by
  have a8:G.natDegree=2:=by
   apply le_antisymm
   ·rw[aj]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
     (natDegree_C_mul_le _ _ |>.trans (by simp)))) (natDegree_C_mul_le _ _ |>.trans (by simp)))
   ·apply le_natDegree_of_ne_zero
    rw[aj];simp[coeff_C,coeff_X,coeff_X_pow,a7]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at a8;omega),a8]
  norm_num
 obtain ⟨r1,aq⟩:=IsAlgClosed.exists_root G ap
 have ab:ι g0+ι g1*r1+ι g2*r1^2=0:=by
  have h:=aq;rw[IsRoot.def,aj] at h;simpa using h
 set r2:L:=ι g1/ι g2+r1
 have ai:r1+r2=ι g1/ι g2:=by
  dsimp[r2]
  calc
   r1+(ι g1/ι g2+r1)=ι g1/ι g2+(r1+r1):=by ring
   _=ι g1/ι g2:=by rw[CharTwo.add_self_eq_zero,add_zero]
 have a9:r1*r2=ι g0/ι g2:=by
  have h1:ι g2*(r1*r2)=ι g1*r1+ι g2*r1^2:=by
   dsimp[r2];field_simp[a7]
  have h2:ι g1*r1+ι g2*r1^2=ι g0:=by
   have:=congrArg (·+ι g0) ab
   calc
    ι g1*r1+ι g2*r1^2
     = (ι g0+ι g1*r1+ι g2*r1^2)+ι g0:=by
      rw[show (ι g0+ι g1*r1+ι g2*r1^2)+ι g0=(ι g0+ι g0)+(ι g1*r1+ι g2*r1^2) by ring,
       CharTwo.add_self_eq_zero,zero_add]
    _=0+ι g0:=by rw[ab]
    _=ι g0:=zero_add _
  rw[eq_div_iff a7,mul_comm,h1,h2]
 have hα_deg:(X^2-C r1:L[X]).degree≠0:=by
  have a8:(X^2-C r1:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at a8;omega),a8];norm_num
 have hβ_deg:(X^2-C r2:L[X]).degree≠0:=by
  have a8:(X^2-C r2:L[X]).natDegree=2:=by
   rw[natDegree_sub_C,natDegree_X_pow]
  rw[degree_eq_natDegree (by intro h0;rw[h0,natDegree_zero] at a8;omega),a8];norm_num
 obtain ⟨α,hα⟩:=IsAlgClosed.exists_root (X^2-C r1:L[X]) hα_deg
 obtain ⟨β,hβ⟩:=IsAlgClosed.exists_root (X^2-C r2:L[X]) hβ_deg
 have hα2:α^2=r1:=sub_eq_zero.mp (by simpa [IsRoot.def] using hα)
 have hβ2:β^2=r2:=sub_eq_zero.mp (by simpa [IsRoot.def] using hβ)
 have ak:G=C (ι g2)*(X-C r1)*(X-C r2):=by
  rw[aj]
  have h1:ι g2*(r1+r2)=ι g1:=by rw[ai,mul_div_cancel₀ _ a7]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[a9,mul_div_cancel₀ _ a7]
  calc
   C (ι g0)+C (ι g1)*X+C (ι g2)*X^2
    = C (ι g2*(r1*r2))+C (ι g2*(r1+r2))*X+C (ι g2)*X^2:=by rw[h1,h2]
   _=C (ι g2)*(X^2+C (r1+r2)*X+C (r1*r2)):=by simp only[map_mul,map_add];ring
   _=C (ι g2)*(X-C r1)*(X-C r2):=by
     have hneg: ∀ p:L[X],-p=p:=CharTwo.neg_eq
     simp only[sub_eq_add_neg,hneg,map_add,map_mul];ring
 have al:((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι =
   C (ι g2)*((X-C α)^2*(X-C β)^2):=by
  have ao:((C g0+C g1*X+C g2*X^2).comp (X^2)).map ι=G.comp (X^2):=by
   simp[G,Polynomial.map_comp]
  rw[ao,ak]
  simp only[mul_comp,C_comp,sub_comp,X_comp]
  have hsq: ∀ u:L,(X-C u:L[X])^2=X^2-C (u^2):=fun u=> by
   have aw:(2:L[X])=0:=CharTwo.two_eq_zero
   have am: ∀ p:L[X],-p=p:=CharTwo.neg_eq
   simp only[sub_eq_add_neg,am]
   calc
    (X+C u:L[X])^2=X^2+2*X*C u+C u^2:=by ring
    _=X^2+C (u^2):=by rw[aw,map_pow];ring
  rw[← hα2,← hβ2,← hsq α,← hsq β];ring
 exact ⟨r1,r2,α,β,hα2,hβ2,ai,a9,ak,al⟩
theorem kZ (E O:K[X]) (g0 g1 g2 s:K) (av:g2≠0)
  (hE:E.natDegree<=2) (hO:O.natDegree<=2):
  let G:K[X]:=C g0+C g1*X+C g2*X^2
  s^4*Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4 =
   Polynomial.resultant (C (s^2)*E^2+X*(G+C s*O)^2) G 5 2:=by
 intro G
 let L:=AlgebraicClosure K
 let ι:K →+* L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have ak:(-1:L)=1:=by rw[CharTwo.neg_eq]
 obtain ⟨r1,r2,α,β,hα2,hβ2,_,_,a9,ai⟩:=kT g0 g1 g2 av
 apply ι.injective
 rw[map_mul,map_pow,← Polynomial.resultant_map_map,← Polynomial.resultant_map_map]
 set f0L:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 set ΨL:L[X]:=(C (s^2)*E^2+X*(G+C s*O)^2).map ι
 have a8:f0L.natDegree<=5:=by
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·rw[ujX];omega
  ·refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 have hΨdeg:ΨL.natDegree<=5:=by
  have ao:G.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  have hGO:(G+C s*O).natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ao ((natDegree_C_mul_le _ _).trans hO))
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  ·have hx1:(X:K[X]).natDegree<=1:=natDegree_X_le
   have hsq4:((G+C s*O)^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
 rw[show (G.comp (X^2)).map ι=C (ι g2)*((X-C α)^2*(X-C β)^2) from ai]
 rw[show G.map ι=C (ι g2)*((X-C r1)*(X-C r2)) by rw[a9];ring]
 have hdegα:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have hdegβ:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have aj:(X-C r1:L[X]).natDegree=1:=natDegree_X_sub_C r1
 have ab:(X-C r2:L[X]).natDegree=1:=natDegree_X_sub_C r2
 rw[Polynomial.resultant_C_mul_right,Polynomial.resultant_C_mul_right]
 conv_lhs=>
  rw[show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 a8]
 conv_rhs=>
  rw[show (2:ℕ)=(X-C r1:L[X]).natDegree+(X-C r2:L[X]).natDegree by omega,
   Polynomial.resultant_mul_right _ _ _ 5 hΨdeg]
 rw[hdegα,hdegβ,aj,ab,
  Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 a8,
  Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 a8,
  Polynomial.resultant_X_sub_C_right ΨL 5 r1 hΨdeg,
  Polynomial.resultant_X_sub_C_right ΨL 5 r2 hΨdeg,ak]
 simp only[one_pow,one_mul]
 have a7: ∀ (u r:L),u^2=r->(G.map ι).eval r=0 →
   (ι s)^2*(f0L.eval u)^2=ΨL.eval r:=by
  intro u r hu hr
  have ap:f0L.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
   simp only[f0L,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
    Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,hu]
  have hΨr:ΨL.eval r=(ι s)^2*((E.map ι).eval r)^2+r*((G.map ι).eval r+ι s*(O.map ι).eval r)^2:=by
   simp only[ΨL,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_pow]
  rw[ap,hΨr,hr,zero_add]
  have aq:(2:L)=0:=CharTwo.two_eq_zero
  calc
   (ι s)^2*((E.map ι).eval r+u*(O.map ι).eval r)^2
    = (ι s)^2*(((E.map ι).eval r)^2+2*(E.map ι).eval r*(u*(O.map ι).eval r) +
      u^2*((O.map ι).eval r)^2):=by ring
   _=(ι s)^2*((E.map ι).eval r)^2+r*(ι s*(O.map ι).eval r)^2:=by
     rw[aq,hu];ring
 have al:(G.map ι).eval r1=0:=by rw[a9];simp
 have am:(G.map ι).eval r2=0:=by rw[a9];simp
 have h1:=a7 α r1 hα2 al
 have h2:=a7 β r2 hβ2 am
 calc
  ι s^4*(ι g2^5*(f0L.eval α^2*f0L.eval β^2))
   = ι g2^5*((ι s^2*f0L.eval α^2)*(ι s^2*f0L.eval β^2)):=by ring
  _=ι g2^5*(ΨL.eval r1*ΨL.eval r2):=by rw[h1,h2]
theorem k_
  (P0 P1 P2 C0 C1 C2 B0 B1 B2 p c b xVar M21 M20 M10:K)
  (hp:p≠0) (aS:C2+xVar*B2≠0)
  (aK:p*P0+c*C0+b*B0=0)
  (aI:p*P1+c*C1+b*B1=0)
  (aJ:p*P2+c*C2+b*B2=0)
  (aO:p*M21=C2*B1+C1*B2)
  (aM:p*M20=C2*B0+C0*B2)
  (aL:p*M10=C1*B0+C0*B1):
  let g0:=C0+xVar*B0
  let g1:=C1+xVar*B1
  let g2:=C2+xVar*B2
  let rVal:=b+xVar*c
  let E:K[X]:=C P0+C P1*X+C P2*X^2
  let O:K[X]:=C B0+C B1*X+C B2*X^2
  let G:K[X]:=C g0+C g1*X+C g2*X^2
  Polynomial.resultant (E.comp (X^2)+X*O.comp (X^2)) (G.comp (X^2)) 5 4 =
   (p^4*g0+p^2*rVal^2*g1+rVal^4*g2)*(M20^2+M21*M10)^2:=by
 intro g0 g1 g2 rVal E O G
 let L:=AlgebraicClosure K
 let ι:K →+* L:=algebraMap K L
 haveI:CharP L 2:=charP_of_injective_algebraMap ι.injective 2
 have aq:(2:L)=0:=CharTwo.two_eq_zero
 have aG:(-1:L)=1:=by rw[CharTwo.neg_eq]
 have bj:ι p≠0:=by simp[hp]
 have aj:ι g2≠0:=(map_ne_zero ι).mpr aS
 obtain ⟨r1,r2,α,β,hα2,hβ2,ai,a9,ao,ap⟩:=kT g0 g1 g2 aS
 apply ι.injective
 rw[← Polynomial.resultant_map_map]
 set f0L:L[X]:=(E.comp (X^2)+X*O.comp (X^2)).map ι
 have a8:f0L.natDegree<=5:=by
  have hE:E.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  have hO:O.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
    (natDegree_C_mul_le _ _ |>.trans (by simp)))
  refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  ·rw[ujX];omega
  ·refine natDegree_mul_le.trans ?_;rw[natDegree_X,ujX];omega
 rw[show (G.comp (X^2)).map ι=C (ι g2)*((X-C α)^2*(X-C β)^2) from ap]
 have hdegα:((X-C α:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 have hdegβ:((X-C β:L[X])^2).natDegree=2:=by rw[natDegree_pow,natDegree_X_sub_C]
 rw[Polynomial.resultant_C_mul_right,
  show (4:ℕ)=((X-C α:L[X])^2).natDegree+((X-C β:L[X])^2).natDegree by omega,
  Polynomial.resultant_mul_right _ _ _ 5 a8,hdegα,hdegβ,
  Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 a8,
  Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 a8,aG]
 simp only[one_pow,one_mul]
 have a7: ∀ (u r:L),u^2=r->(G.map ι).eval r=0 →
   (ι p)^2*(f0L.eval u)^2=((ι p)^2*r+(ι rVal)^2)*((O.map ι).eval r)^2:=by
  intro u r hu hr
  have aZ:ι g0+ι g1*r+ι g2*r^2=0:=by
   simpa [G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow] using hr
  have aF:ι p*(E.map ι).eval r=ι c*(ι g0+ι g1*r+ι g2*r^2)+ι rVal*(O.map ι).eval r:=by
   have aY:ι p*ι P0=ι c*ι C0+ι b*ι B0:=by
    have:=congrArg ι aK;simp only[map_add,map_mul,map_zero] at this
    have hadd:=congrArg (·+(ι c*ι C0+ι b*ι B0)) this
    have ak:(ι c*ι C0+ι b*ι B0)+(ι c*ι C0+ι b*ι B0)=0:=CharTwo.add_self_eq_zero _
    linear_combination hadd-ak
   have aX:ι p*ι P1=ι c*ι C1+ι b*ι B1:=by
    have:=congrArg ι aI;simp only[map_add,map_mul,map_zero] at this
    have hadd:=congrArg (·+(ι c*ι C1+ι b*ι B1)) this
    have ak:(ι c*ι C1+ι b*ι B1)+(ι c*ι C1+ι b*ι B1)=0:=CharTwo.add_self_eq_zero _
    linear_combination hadd-ak
   have ba:ι p*ι P2=ι c*ι C2+ι b*ι B2:=by
    have:=congrArg ι aJ;simp only[map_add,map_mul,map_zero] at this
    have hadd:=congrArg (·+(ι c*ι C2+ι b*ι B2)) this
    have ak:(ι c*ι C2+ι b*ι B2)+(ι c*ι C2+ι b*ι B2)=0:=CharTwo.add_self_eq_zero _
    linear_combination hadd-ak
   simp only[E,O,g0,g1,g2,rVal,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,map_add,map_mul]
   have aw: ∀ t:L,t+t=0:=CharTwo.add_self_eq_zero
   have bf:ι c*ι xVar*ι B0+ι c*ι xVar*ι B0=0:=aw _
   have aH:ι c*ι xVar*ι B1*r+ι c*ι xVar*ι B1*r=0:=aw _
   have aV:ι c*ι xVar*ι B2*r^2+ι c*ι xVar*ι B2*r^2=0:=aw _
   linear_combination aY+r*aX+r^2*ba-bf-aH-aV
  have aW:ι p*f0L.eval u=(ι p*u+ι rVal)*(O.map ι).eval r:=by
   have aU:f0L.eval u=(E.map ι).eval r+u*(O.map ι).eval r:=by
    simp only[f0L,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_comp,
     Polynomial.map_pow,eval_add,eval_mul,eval_X,eval_comp,eval_pow,hu]
   rw[aU,mul_add,aF,aZ,mul_zero,zero_add];ring
  have hsq:(ι p*u+ι rVal)^2=(ι p)^2*r+(ι rVal)^2:=by
   calc
    (ι p*u+ι rVal)^2=(ι p)^2*u^2+2*(ι p*u)*ι rVal+(ι rVal)^2:=by ring
    _=(ι p)^2*r+(ι rVal)^2:=by rw[aq,hu];ring
  calc
   (ι p)^2*(f0L.eval u)^2=(ι p*f0L.eval u)^2:=by ring
   _=((ι p*u+ι rVal)*(O.map ι).eval r)^2:=by rw[aW]
   _=((ι p)^2*r+(ι rVal)^2)*((O.map ι).eval r)^2:=by rw[mul_pow,hsq]
 have aB:(G.map ι).eval r1=0:=by rw[ao];simp
 have aC:(G.map ι).eval r2=0:=by rw[ao];simp
 have aN:=a7 α r1 hα2 aB
 have aP:=a7 β r2 hβ2 aC
 have b7:ι g2*((ι p)^2*r1+(ι rVal)^2)*((ι p)^2*r2+(ι rVal)^2) =
   (ι p)^4*ι g0+(ι p)^2*(ι rVal)^2*ι g1+(ι rVal)^4*ι g2:=by
  have h1:ι g2*(r1+r2)=ι g1:=by rw[ai,mul_div_cancel₀ _ aj]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[a9,mul_div_cancel₀ _ aj]
  linear_combination (ι p)^4*h2+(ι p)^2*(ι rVal)^2*h1
 have b9:(ι g2)^2*(O.map ι).eval r1*(O.map ι).eval r2 =
   (ι p)^2*((ι M20)^2+ι M21*ι M10):=by
  have h1:ι g2*(r1+r2)=ι g1:=by rw[ai,mul_div_cancel₀ _ aj]
  have h2:ι g2*(r1*r2)=ι g0:=by rw[a9,mul_div_cancel₀ _ aj]
  have am:(ι g2)^2*(r1^2+r2^2)=(ι g1)^2:=by
   have:(r1+r2)^2=r1^2+r2^2:=by
    calc
     (r1+r2)^2=r1^2+2*r1*r2+r2^2:=by ring
     _=r1^2+r2^2:=by rw[aq];ring
   calc
    (ι g2)^2*(r1^2+r2^2)=(ι g2*(r1+r2))^2:=by rw[mul_pow,this]
    _=(ι g1)^2:=by rw[h1]
  have a_:(O.map ι).eval r1=ι B0+ι B1*r1+ι B2*r1^2:=by
   simp[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have be:(O.map ι).eval r2=ι B0+ι B1*r2+ι B2*r2^2:=by
   simp[O,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have aD:ι g2*ι B1+ι g1*ι B2=ι p*ι M21:=by
   have:=congrArg ι aO;simp only[map_add,map_mul] at this
   simp only[g1,g2,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B2*ι B1)
   linear_combination -this+hz
  have aA:ι g2*ι B0+ι g0*ι B2=ι p*ι M20:=by
   have:=congrArg ι aM;simp only[map_add,map_mul] at this
   simp only[g0,g2,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B2*ι B0)
   linear_combination -this+hz
  have av:ι g1*ι B0+ι g0*ι B1=ι p*ι M10:=by
   have:=congrArg ι aL;simp only[map_add,map_mul] at this
   simp only[g0,g1,map_add,map_mul]
   have hz:=CharTwo.add_self_eq_zero (ι xVar*ι B1*ι B0)
   linear_combination -this+hz
  rw[a_,be]
  have aQ:(ι g2)^2*(ι B0+ι B1*r1+ι B2*r1^2)*(ι B0+ι B1*r2+ι B2*r2^2) =
    (ι g2*ι B0+ι g0*ι B2)^2+(ι g2*ι B1+ι g1*ι B2)*(ι g1*ι B0+ι g0*ι B1):=by
   have aT: ∀ t:L,2*t=0:=fun t=> by rw[aq,zero_mul]
   have aH:=aT (ι g2*ι g0*ι B0*ι B2)
   have aV:=aT (ι g2*ι g1*ι g0*ι B1*ι B2)
   have ab:(ι g2)^2*(r1*r2*(r1+r2))=ι g0*ι g1:=by
    calc
     (ι g2)^2*(r1*r2*(r1+r2))=(ι g2*(r1*r2))*(ι g2*(r1+r2)):=by ring
     _=ι g0*ι g1:=by rw[h2,h1]
   have al:(ι g2)^2*(r1*r2)^2=(ι g0)^2:=by
    calc
     (ι g2)^2*(r1*r2)^2=(ι g2*(r1*r2))^2:=by ring
     _=(ι g0)^2:=by rw[h2]
   have aR:(ι g2)^2*(ι B0+ι B1*r1+ι B2*r1^2)*(ι B0+ι B1*r2+ι B2*r2^2) =
     (ι g2)^2*(ι B0)^2+ι g2*ι B0*ι B1*(ι g2*(r1+r2)) +
     ι B0*ι B2*((ι g2)^2*(r1^2+r2^2))+ι g2*(ι B1)^2*(ι g2*(r1*r2)) +
     ι B1*ι B2*((ι g2)^2*(r1*r2*(r1+r2)))+(ι B2)^2*((ι g2)^2*(r1*r2)^2):=by ring
   rw[aR,h1,h2,am,ab,al]
   linear_combination -aH
  rw[aQ,aA,aD,av];ring
 apply mul_left_cancel₀ (pow_ne_zero 4 bj)
 simp only[map_mul,map_add,map_pow]
 calc
  ι p^4*(ι g2^5*(f0L.eval α^2*f0L.eval β^2))
   = ι g2^5*((ι p^2*f0L.eval α^2)*(ι p^2*f0L.eval β^2)):=by ring
  _=ι g2^5*((((ι p)^2*r1+(ι rVal)^2)*((O.map ι).eval r1)^2) *
     (((ι p)^2*r2+(ι rVal)^2)*((O.map ι).eval r2)^2)):=by rw[aN,aP]
  _=(ι g2*((ι p)^2*r1+(ι rVal)^2)*((ι p)^2*r2+(ι rVal)^2)) *
     ((ι g2)^2*(O.map ι).eval r1*(O.map ι).eval r2)^2:=by ring
  _=((ι p)^4*ι g0+(ι p)^2*(ι rVal)^2*ι g1+(ι rVal)^4*ι g2) *
     ((ι p)^2*((ι M20)^2+ι M21*ι M10))^2:=by rw[b7,b9]
  _=ι p^4*(((ι p)^4*ι g0+(ι p)^2*(ι rVal)^2*ι g1+(ι rVal)^4*ι g2) *
     ((ι M20)^2+ι M21*ι M10)^2):=by ring
end QuadResultant
lemma lA {K:Type*} [Field K] [CharP K 2]
  (ι:Fld[X] →+* K) (hι:Function.Injective ι)
  (Esh Osh A1s Gsh Ψ:Jas Fld)
  (ak:Esh.natDegree<=2) (al:Osh.natDegree<=2) (am:Gsh.natDegree<=2)
  (a7:Gsh.coeff 2≠0)
  (a8:Gsh+C X*Osh=A1s)
  (hΨ_eq:Ψ=C (X^2)*Esh^2+X*A1s^2):
  X^4*Polynomial.resultant (Esh.comp (X^2)+X*Osh.comp (X^2)) (Gsh.comp (X^2)) 5 4 =
   Polynomial.resultant Ψ Gsh 5 2:=by
 apply hι
 rw[map_mul,map_pow,← Polynomial.resultant_map_map,← Polynomial.resultant_map_map]
 have ai:Gsh=C (Gsh.coeff 0)+C (Gsh.coeff 1)*X+C (Gsh.coeff 2)*X^2:=by
  ext m;cases m with
  | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
  | succ m'=> cases m' with
   | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
   | succ m''=> cases m'' with
    | zero=> simp[coeff_C,coeff_X,coeff_X_pow]
    | succ m'''=>
      rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt am (by omega))]
      simp[coeff_C,coeff_X,coeff_X_pow]
 have ap:=kZ (Esh.map ι) (Osh.map ι)
  (ι (Gsh.coeff 0)) (ι (Gsh.coeff 1)) (ι (Gsh.coeff 2)) (ι X)
  (by intro h0;exact a7 (hι (by rw[map_zero];exact h0)))
  (natDegree_map_le.trans ak) (natDegree_map_le.trans al)
 have ao:Gsh.map ι=C (ι (Gsh.coeff 0))+C (ι (Gsh.coeff 1))*X+C (ι (Gsh.coeff 2))*X^2:=by
  conv_lhs=> rw[ai]
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 have ab:(Esh.comp (X^2)+X*Osh.comp (X^2)).map ι =
   (Esh.map ι).comp (X^2)+X*(Osh.map ι).comp (X^2):=by
  simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow]
 have a9:(Gsh.comp (X^2)).map ι=(Gsh.map ι).comp (X^2):=by
  simp[Polynomial.map_comp,Polynomial.map_pow]
 have hΨmap:Ψ.map ι=C ((ι X)^2)*(Esh.map ι)^2+X*(Gsh.map ι+C (ι X)*Osh.map ι)^2:=by
  have aj:A1s.map ι=Gsh.map ι+C (ι X)*Osh.map ι:=by
   rw[← a8];simp[Polynomial.map_add,Polynomial.map_mul]
  rw[hΨ_eq,← aj];simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
 rw[ab,a9,hΨmap,ao]
 exact ap
lemma lB {K:Type*} [Field K]
  (ι:Fld[X] →+* K) (hι:Function.Injective ι)
  (ab: ∀ x:K,∃ n d:Fld[X],d≠0/\x*ι d=ι n)
  (M:Matrix (Fin 3) (Fin 3) Fld[X]) (al:M.det=0):
  ∃ p0 c0 b0:Fld[X],
   (p0≠0\/c0≠0\/b0≠0)/\
   ∀ j:Fin 3,p0*M j 0+c0*M j 1+b0*M j 2=0:=by
 let MK:Matrix (Fin 3) (Fin 3) K:=M.map ι
 have aq:MK.det=0:=by
  change (ι.mapMatrix M).det=0
  rw[← RingHom.map_det,al,map_zero]
 obtain ⟨v,ao,ai⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr aq
 obtain ⟨n0,d0,a9,am⟩:=ab (v 0)
 obtain ⟨n1,d1,a7,ak⟩:=ab (v 1)
 obtain ⟨n2,d2,a8,ap⟩:=ab (v 2)
 set p0:Fld[X]:=n0*d1*d2
 set c0:Fld[X]:=d0*n1*d2
 set b0:Fld[X]:=d0*d1*n2
 refine ⟨p0,c0,b0,?_,?_⟩
 ·by_contra hall;push Not at hall
  rcases hall with ⟨hp0,hc0,hb0⟩
  apply ao;ext r;fin_cases r
  ·have av:n0=0:=by
    rcases mul_eq_zero.mp hp0 with h|h
    ·exact (mul_eq_zero.mp h).resolve_right a7
    ·exact absurd h a8
   rw[av,map_zero] at am
   exact (mul_eq_zero.mp am).resolve_right (fun h=> a9 (hι (by rw[map_zero];exact h)))
  ·have aw:n1=0:=by
    rcases mul_eq_zero.mp hc0 with h|h
    ·exact (mul_eq_zero.mp h).resolve_left a9
    ·exact absurd h a8
   rw[aw,map_zero] at ak
   exact (mul_eq_zero.mp ak).resolve_right (fun h=> a7 (hι (by rw[map_zero];exact h)))
  ·have aA:n2=0:=by
    rcases mul_eq_zero.mp hb0 with h|h
    ·exact absurd h (mul_ne_zero a9 a7)
    ·exact h
   rw[aA,map_zero] at ap
   exact (mul_eq_zero.mp ap).resolve_right (fun h=> a8 (hι (by rw[map_zero];exact h)))
 ·intro j
  apply hι;rw[map_zero,map_add,map_add,map_mul ι p0,map_mul ι c0,map_mul ι b0]
  have aj:=congrFun ai j
  simp only[Matrix.mulVec,dotProduct,Fin.sum_univ_three,MK,Matrix.map_apply,Pi.zero_apply] at aj
  have hm:=congrArg (· * (ι d0*ι d1*ι d2)) aj
  rw[zero_mul] at hm
  have h0':ι p0=v 0*(ι d0*ι d1*ι d2):=by dsimp[p0];simp only[map_mul];rw[← am];ring
  have h1':ι c0=v 1*(ι d0*ι d1*ι d2):=by dsimp[c0];simp only[map_mul];rw[← ak];ring
  have h2':ι b0=v 2*(ι d0*ι d1*ι d2):=by dsimp[b0];simp only[map_mul];rw[← ap];ring
  rw[h0',h1',h2']
  linear_combination hm
lemma uAUT {K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]} (h: ∀ d:K[X],d∣a->d∣b->IsUnit d):IsCoprime a b:=by
 have hu:=h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
 obtain ⟨u,hu'⟩:=hu
 have a7:=EuclideanDomain.gcd_eq_gcd_ab a b
 rw[← hu'] at a7
 refine ⟨EuclideanDomain.gcdA a b*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:K[X]ˣ),?_⟩
 calc
  EuclideanDomain.gcdA a b * ↑u⁻¹*a+EuclideanDomain.gcdB a b * ↑u⁻¹*b
   = (a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b) * ↑u⁻¹:=by ring
  _=↑u * ↑u⁻¹:=by rw[← a7]
  _=1:=Units.mul_inv u
end
section
lemma lC {K:Type*} [Field K] [DecidableEq K]
  {p0 c0 b0:K[X]} (ab:p0≠0\/c0≠0\/b0≠0):
  ∃ g p c b:K[X],
   g≠0/\p0=g*p/\c0=g*c/\b0=g*b/\
   (p≠0\/c≠0\/b≠0)/\(∀ d:K[X],d∣p->d∣c->d∣b->IsUnit d):=by
 obtain ⟨g,a7⟩: ∃ g:K[X],g=EuclideanDomain.gcd p0 (EuclideanDomain.gcd c0 b0):=⟨_,rfl⟩
 have a8:g≠0:=by
  intro hg0
  rw[a7] at hg0
  have h1:=EuclideanDomain.gcd_eq_zero_iff.mp hg0
  have h2:=EuclideanDomain.gcd_eq_zero_iff.mp h1.2
  rcases ab with h|h | h
  ·exact h h1.1
  ·exact h h2.1
  ·exact h h2.2
 have ai:g∣p0:=by rw[a7];exact EuclideanDomain.gcd_dvd_left p0 (EuclideanDomain.gcd c0 b0)
 have aj:g∣c0:=by rw[a7];exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd c0 b0)).trans (EuclideanDomain.gcd_dvd_left c0 b0)
 have ak:g∣b0:=by rw[a7];exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd c0 b0)).trans (EuclideanDomain.gcd_dvd_right c0 b0)
 rcases ai with ⟨p,hp⟩
 rcases aj with ⟨c,hc⟩
 rcases ak with ⟨b,hb⟩
 refine ⟨g,p,c,b,a8,hp,hc,hb,?_,?_⟩
 ·rcases ab with h|h | h
  ·left;intro hp0;rw[hp0,mul_zero] at hp;exact h hp
  ·right;left;intro hc0;rw[hc0,mul_zero] at hc;exact h hc
  ·right;right;intro hb0;rw[hb0,mul_zero] at hb;exact h hb
 ·intro d hdp hdc hdb
  have a9:g*d∣g:=by
   conv_rhs=> rw[a7]
   apply EuclideanDomain.dvd_gcd
   ·rw[hp];exact mul_dvd_mul_left g hdp
   ·apply EuclideanDomain.dvd_gcd
    ·rw[hc];exact mul_dvd_mul_left g hdc
    ·rw[hb];exact mul_dvd_mul_left g hdb
  rcases a9 with ⟨u,hu⟩
  have al:d*u=1:=mul_left_cancel₀ a8 (by
   calc
    g*(d*u)=g*d*u:=by ring
    _=g:=hu.symm
    _=g*1:=(mul_one g).symm)
  exact isUnit_iff_exists_inv.mpr ⟨u,al⟩
lemma lD {K:Type*} [Field K] [DecidableEq K]
  {p c b N X1 X2:K[X]} (hp:p≠0)
  (hcop: ∀ d:K[X],d∣p->d∣c->d∣b->IsUnit d)
  (ai:p*X1=c*N) (ab:p*X2=b*N):p∣N:=by
 obtain ⟨g,a7⟩: ∃ g:K[X],g=EuclideanDomain.gcd p N:=⟨_,rfl⟩
 have a8:g≠0:=fun h0=> hp (EuclideanDomain.gcd_eq_zero_iff.mp (a7 ▸ h0)).1
 rcases (a7 ▸ EuclideanDomain.gcd_dvd_left p N) with ⟨p',hp'⟩
 rcases (a7 ▸ EuclideanDomain.gcd_dvd_right p N) with ⟨N',hN'⟩
 have hp'_cop:IsCoprime p' N':=by
  have a9:g=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=
   a7.trans (EuclideanDomain.gcd_eq_gcd_ab p N)
  refine ⟨EuclideanDomain.gcdA p N,EuclideanDomain.gcdB p N,?_⟩
  apply mul_left_cancel₀ a8
  calc
   g*(EuclideanDomain.gcdA p N*p'+EuclideanDomain.gcdB p N*N')
    = (g*p')*EuclideanDomain.gcdA p N+(g*N')*EuclideanDomain.gcdB p N:=by ring
   _=p*EuclideanDomain.gcdA p N+N*EuclideanDomain.gcdB p N:=by rw[← hp',← hN']
   _=g:=a9.symm
   _=g*1:=(mul_one g).symm
 have hp'_c:p'∣c:=by
  have hd:p'∣c*N':=by
   refine ⟨X1,?_⟩
   apply mul_left_cancel₀ a8
   calc
    g*(c*N')=c*(g*N'):=by ring
    _=c*N:=by rw[← hN']
    _=p*X1:=ai.symm
    _=g*(p'*X1):=by rw[hp'];ring
  exact hp'_cop.dvd_of_dvd_mul_right hd
 have hp'_b:p'∣b:=by
  have hd:p'∣b*N':=by
   refine ⟨X2,?_⟩
   apply mul_left_cancel₀ a8
   calc
    g*(b*N')=b*(g*N'):=by ring
    _=b*N:=by rw[← hN']
    _=p*X2:=ab.symm
    _=g*(p'*X2):=by rw[hp'];ring
  exact hp'_cop.dvd_of_dvd_mul_right hd
 have hp'_u:IsUnit p':=hcop p' ⟨g,by rw[hp',mul_comm]⟩ hp'_c hp'_b
 obtain ⟨u,hu⟩:=hp'_u
 refine ⟨(u⁻¹:K[X]ˣ)*N',?_⟩
 calc
  N=g*N':=hN'
  _=g*(↑u * ↑u⁻¹)*N':=by rw[Units.mul_inv,mul_one]
  _=(g * ↑u)*(↑u⁻¹*N'):=by ring
  _=p*(↑u⁻¹*N'):=by rw[hu,← hp']
lemma lE {K:Type*} [Field K] [DecidableEq K]
  {a b:K[X]} (h:a^2∣b^2):a∣b:=by
 by_cases ha:a=0
 ·subst ha;simp at h;rw[h]
 ·obtain ⟨g,a7⟩: ∃ g:K[X],g=EuclideanDomain.gcd a b:=⟨_,rfl⟩
  have a8:g≠0:=fun h0=> ha (EuclideanDomain.gcd_eq_zero_iff.mp (a7 ▸ h0)).1
  rcases (a7 ▸ EuclideanDomain.gcd_dvd_left a b) with ⟨a',ha'⟩
  rcases (a7 ▸ EuclideanDomain.gcd_dvd_right a b) with ⟨b',hb'⟩
  have hcop:IsCoprime a' b':=by
   have a9:g=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=
    a7.trans (EuclideanDomain.gcd_eq_gcd_ab a b)
   refine ⟨EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
   apply mul_left_cancel₀ a8
   calc
    g*(EuclideanDomain.gcdA a b*a'+EuclideanDomain.gcdB a b*b')
     = (g*a')*EuclideanDomain.gcdA a b+(g*b')*EuclideanDomain.gcdB a b:=by ring
    _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by rw[← ha',← hb']
    _=g:=a9.symm
    _=g*1:=(mul_one g).symm
  have ab:a'^2∣b'^2:=by
   rcases h with ⟨w,hw⟩
   refine ⟨w,mul_left_cancel₀ (pow_ne_zero 2 a8) ?_⟩
   calc
    g^2*b'^2=(g*b')^2:=by ring
    _=b^2:=by rw[← hb']
    _=a^2*w:=hw
    _=(g*a')^2*w:=by rw[ha']
    _=g^2*(a'^2*w):=by ring
  have hu:IsUnit a':=hcop.pow_right.isUnit_of_dvd' dvd_rfl ((dvd_pow_self a' (by norm_num)).trans ab)
  obtain ⟨u,hu'⟩:=hu
  refine ⟨(u⁻¹:K[X]ˣ)*b',?_⟩
  calc
   b=g*b':=hb'
   _=g*(↑u * ↑u⁻¹)*b':=by rw[Units.mul_inv,mul_one]
   _=(g * ↑u)*(↑u⁻¹*b'):=by ring
   _=a*(↑u⁻¹*b'):=by rw[hu',← ha']
lemma lF {K:Type*} [Field K] [CharP K 2]
  (ι:Fld[X] →+* K) (hι:Function.Injective ι)
  (P0 P1 P2 C0 C1 C2 B0 B1 B2 p c b M21 M20 M10:Fld[X])
  (hp:p≠0) (av:C2.comp (X^2)+X*B2.comp (X^2)≠0)
  (ai:p*P0+c*C0+b*B0=0)
  (aj:p*P1+c*C1+b*B1=0)
  (ak:p*P2+c*C2+b*B2=0)
  (aq:p*M21=C2*B1+C1*B2)
  (ap:p*M20=C2*B0+C0*B2)
  (am:p*M10=C1*B0+C0*B1):
  let g0:=C0.comp (X^2)+X*B0.comp (X^2)
  let g1:=C1.comp (X^2)+X*B1.comp (X^2)
  let g2:=C2.comp (X^2)+X*B2.comp (X^2)
  let R:=b.comp (X^2)+X*c.comp (X^2)
  let f0:Jas Fld:=
   (C (P0.comp (X^2))+C (P1.comp (X^2))*X+C (P2.comp (X^2))*X^2).comp (X^2) +
   X*(C (B0.comp (X^2))+C (B1.comp (X^2))*X+C (B2.comp (X^2))*X^2).comp (X^2)
  let f1:Jas Fld:=(C g0+C g1*X+C g2*X^2).comp (X^2)
  Polynomial.resultant f0 f1 5 4 =
   (p.comp (X^2)^4*g0+p.comp (X^2)^2*R^2*g1+R^4*g2) *
   ((M20^2+M21*M10).comp (X^2))^2:=by
 intro g0 g1 g2 R f0 f1
 apply hι
 rw[← Polynomial.resultant_map_map]
 have ab:ι (p.comp (X^2))≠0:=fun h0=>
  hp ((uhb p).mp (hι (by rw[map_zero];exact h0)))
 have a9:ι (C2.comp (X^2))+ι X*ι (B2.comp (X^2))≠0:=by
  intro h0;apply av;apply hι
  rw[map_add,map_mul,map_zero];exact h0
 have a7: ∀ Pj Cj Bj:Fld[X],p*Pj+c*Cj+b*Bj=0 →
   ι (p.comp (X^2))*ι (Pj.comp (X^2))+ι (c.comp (X^2))*ι (Cj.comp (X^2)) +
   ι (b.comp (X^2))*ι (Bj.comp (X^2))=0:=fun Pj Cj Bj h=> by
  rw[← map_mul,← map_mul,← map_mul,← map_add,← map_add,← mul_comp,← mul_comp,← mul_comp,
   ← add_comp,← add_comp,h,zero_comp,map_zero]
 have a8: ∀ Ca Ba Cb Bb M:Fld[X],p*M=Ca*Bb+Cb*Ba →
   ι (p.comp (X^2))*ι (M.comp (X^2)) =
   ι (Ca.comp (X^2))*ι (Bb.comp (X^2))+ι (Cb.comp (X^2))*ι (Ba.comp (X^2)):=fun Ca Ba Cb Bb M hM=> by
  rw[← map_mul,← map_mul,← map_mul,← map_add,← mul_comp,← mul_comp,← mul_comp,← add_comp,hM]
 have aw:=k_
  (ι (P0.comp (X^2))) (ι (P1.comp (X^2))) (ι (P2.comp (X^2)))
  (ι (C0.comp (X^2))) (ι (C1.comp (X^2))) (ι (C2.comp (X^2)))
  (ι (B0.comp (X^2))) (ι (B1.comp (X^2))) (ι (B2.comp (X^2)))
  (ι (p.comp (X^2))) (ι (c.comp (X^2))) (ι (b.comp (X^2))) (ι X)
  (ι (M21.comp (X^2))) (ι (M20.comp (X^2))) (ι (M10.comp (X^2)))
  ab a9
  (a7 P0 C0 B0 ai) (a7 P1 C1 B1 aj) (a7 P2 C2 B2 ak)
  (a8 C2 B2 C1 B1 M21 aq) (a8 C2 B2 C0 B0 M20 ap) (a8 C1 B1 C0 B0 M10 am)
 have al:f0.map ι =
   (C (ι (P0.comp (X^2)))+C (ι (P1.comp (X^2)))*X+C (ι (P2.comp (X^2)))*X^2).comp (X^2) +
   X*(C (ι (B0.comp (X^2)))+C (ι (B1.comp (X^2)))*X+C (ι (B2.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[f0]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X]
 have ao:f1.map ι =
   (C (ι (C0.comp (X^2))+ι X*ι (B0.comp (X^2))) +
    C (ι (C1.comp (X^2))+ι X*ι (B1.comp (X^2)))*X +
    C (ι (C2.comp (X^2))+ι X*ι (B2.comp (X^2)))*X^2).comp (X^2):=by
  dsimp only[f1,g0,g1,g2]
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_pow,
   Polynomial.map_C,Polynomial.map_X,map_add,map_mul]
 rw[al,ao,aw]
 simp only[g0,g1,g2,R,add_comp,mul_comp,pow_comp,map_add,map_mul,map_pow]
lemma lG {R:Type*} [CommRing R] [CharP R 2]
  (p c b x y y2 y4 P0 P1 P2 C0 C1 C2 B0 B1 B2 M21 M20 M10:R)
  (ao:p*M21=C2*B1+C1*B2) (am:c*M21=P2*B1+P1*B2) (ap:b*M21=P2*C1+P1*C2)
  (aq:p*M20=C2*B0+C0*B2) (av:c*M20=P2*B0+P0*B2) (aC:b*M20=P2*C0+P0*C2)
  (aA:p*M10=C1*B0+C0*B1) (aw:c*M10=P1*B0+P0*B1) (aB:b*M10=P1*C0+P0*C1):
  let ak:=B0+y2*B1+y4*B2
  let ai:=P0+y2*P1+y4*P2+y*ak
  let a8:=P1+y*B1
  let ab:=P2+y*B2
  let a9:=C0+y2*C1+y4*C2+x*ak
  let a7:=C1+x*B1
  let aj:=C2+x*B2
  let Ush:=b+x*c+y*p
  let M20sh:=M20+y2*M21
  let M10sh:=M10+y4*M21
  (p*M21=aj*B1+a7*B2/\
   c*M21=ab*B1+a8*B2/\
   Ush*M21=ab*a7+a8*aj)/\
  (p*M20sh=aj*ak+a9*B2/\
   c*M20sh=ab*ak+ai*B2/\
   Ush*M20sh=ab*a9+ai*aj)/\
  (p*M10sh=a7*ak+a9*B1/\
   c*M10sh=a8*ak+ai*B1/\
   Ush*M10sh=a8*a9+ai*a7):=by
 intro ak ai a8 ab a9 a7 aj Ush M20sh M10sh
 have al: ∀ f:R,f+f=0:=CharTwo.add_self_eq_zero
 dsimp only[ak,ai,a8,ab,a9,a7,aj,Ush,M20sh,M10sh]
 refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
 ·linear_combination ao-al (x*B2*B1)
 ·linear_combination am-al (y*B2*B1)
 ·linear_combination ap+x*am+y*ao-al (x*y*B2*B1)
 ·linear_combination aq+y2*ao-al (y4*C2*B2)-al (x*B2*(B0+y2*B1+y4*B2))
 ·linear_combination av+y2*am-al (y4*P2*B2)-al (y*B2*(B0+y2*B1+y4*B2))
 ·linear_combination aC+x*av+y*aq+y2*(ap+x*am+y*ao) -
   al (y4*P2*C2)-al (x*y4*P2*B2)-al (y*y4*C2*B2) -
   al (x*y*B2*(B0+y2*B1+y4*B2))
 ·have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination aA+y4*ao -
   (y2*C1*B1+x*B1*(B0+y2*B1+y4*B2))*h2
 ·have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination aw+y4*am -
   (y2*P1*B1+y*B1*(B0+y2*B1+y4*B2))*h2
 ·have h2:(2:R)=0:=CharTwo.two_eq_zero
  linear_combination aB+x*aw+y*aA +
   y4*(ap+x*am+y*ao) -
   (y2*P1*C1+x*y2*P1*B1+y*y2*C1*B1 +
    x*y*B1*(B0+y2*B1+y4*B2))*h2
structure ubN where
 W_F:ℕ
 hWF_lo:5*wY<=W_F+1
 hWF_hi:W_F+1<6*wY
 f_coord:Jsx wY W_F 1->Fld
 y:Idx->Fld
 k:Idx->ℕ
 hvan: ∀ i:Idx,
  JsG (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i)
 P:Fld[X]
 hPdeg:P.natDegree<=wY
 Az:Finset Idx
 hAz_card:A<=Az.card
 hagree: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i
 hFvan:Jsy (∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1) P=0
 hf1_deg:((∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree=4
 hRes_ne:Polynomial.resultant
   ((∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0)
   ((∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1) 5 4≠0
namespace ubN
variable (D:ubN)
noncomputable def F:Jf9 Fld:=
 ∑ e:Jsx wY D.W_F 1,cC (D.f_coord e)*ucS e.1
noncomputable def f0:Jas Fld:=D.F.coeff 0
noncomputable def f1:Jas Fld:=D.F.coeff 1
noncomputable def ResY:Fld[X]:=Polynomial.resultant D.f0 D.f1 5 4
lemma hwY_pos (_:ubN):0<wY:=by norm_num[wY]
noncomputable def Pj (j:Fin 3):Fld[X]:=
 ∑ e:Jsx wY D.W_F 1,
  if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def Cj (j:Fin 3):Fld[X]:=
 ∑ e:Jsx wY D.W_F 1,
  if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def Bj (j:Fin 3):Fld[X]:=
 ∑ e:Jsx wY D.W_F 1,
  if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val then monomial e.1.2.2.2 (D.f_coord e) else 0
noncomputable def gj (j:Fin 3):Fld[X]:=
 (D.Cj j).comp (X^2)+X*(D.Bj j).comp (X^2)
lemma uATB (e:Jsx wY D.W_F 1):e.1.2.2.1<3:=by
 have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 have hhi:=D.hWF_hi
 have hw:1<=wY:=by norm_num[wY]
 have:2*e.1.2.2.1*wY<=D.W_F:=by omega
 nlinarith
lemma kI (j:Fin 3) (a:ℕ):
  (D.Pj j).coeff a = ∑ e:Jsx wY D.W_F 1,
   if e.1.1=0/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Pj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
lemma kJ (j:Fin 3) (a:ℕ):
  (D.Cj j).coeff a = ∑ e:Jsx wY D.W_F 1,
   if e.1.1=1/\e.1.2.1=0/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Cj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
lemma kG (j:Fin 3) (a:ℕ):
  (D.Bj j).coeff a = ∑ e:Jsx wY D.W_F 1,
   if e.1.1=0/\e.1.2.1=1/\e.1.2.2.1=j.val/\e.1.2.2.2=a then D.f_coord e else 0:=by
 unfold Bj;rw[udi];apply Finset.sum_congr rfl;intro e _
 split_ifs with h1 h2<;>simp_all [coeff_monomial]
attribute [irreducible] Pj Cj Bj
lemma ulA (j:Fin 3):2*(D.Pj j).natDegree<=D.W_F-2*j.val*wY:=by
 by_cases h0:D.Pj j=0
 ·simp[h0]
 ·have a7:(D.Pj j).coeff (D.Pj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[kI] at a7
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a7
  split_ifs at he with hc
  ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   simp only[zero_mul,zero_add] at hm
   omega
  ·exact absurd rfl he
lemma uu1 (j:Fin 3):
  2*(D.Cj j).natDegree<=D.W_F+1-(2*j.val+1)*wY:=by
 by_cases h0:D.Cj j=0
 ·simp[h0]
 ·have a7:(D.Cj j).coeff (D.Cj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[kJ] at a7
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a7
  split_ifs at he with hc
  ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   have hw:1<=wY:=by norm_num[wY]
   have a8:1<=(2*j.val+1)*wY:=by nlinarith
   have hcost:1*(wY-1)+0*wY+2*j.val*wY=(2*j.val+1)*wY-1:=by
    zify [hw,a8];ring
   omega
  ·exact absurd rfl he
lemma utJ (j:Fin 3):
  2*(D.Bj j).natDegree<=D.W_F-(2*j.val+1)*wY:=by
 by_cases h0:D.Bj j=0
 ·simp[h0]
 ·have a7:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr h0
  rw[kG] at a7
  obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a7
  split_ifs at he with hc
  ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   rcases hc with ⟨h1,h2,h3,h4⟩
   rw[h1,h2,h3,h4] at hm
   simp only[zero_mul,zero_add] at hm
   have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
   omega
  ·exact absurd rfl he
lemma uATV (a8:D.Bj 2≠0):5*wY<=D.W_F:=by
 have a7:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr a8
 rw[kG] at a7
 obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a7
 split_ifs at he with hc
 ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases hc with ⟨h1,h2,h3,h4⟩
  rw[h1,h2,h3,h4] at hm
  simp only[Fin.val_two,zero_mul,zero_add] at hm
  omega
 ·exact absurd rfl he
lemma uh3 (j:Fin 3):
  (D.gj j).natDegree<=D.W_F+1-(2*j.val+1)*wY:=by
 have h1:=D.uu1 j
 have h2:=D.utJ j
 have h3:=kM (D.Cj j) (D.Bj j)
 change (D.gj j).natDegree<=_ at h3
 have hle:(2*j.val+1)*wY<=D.W_F+1:=by
  have:=D.hWF_lo;have:=j.isLt;nlinarith
 by_cases hB:D.Bj j=0
 ·simp only[hB,↓reduceIte] at h3;omega
 ·simp only[hB,↓reduceIte] at h3
  have hleB:(2*j.val+1)*wY<=D.W_F:=by
   have a7:(D.Bj j).coeff (D.Bj j).natDegree≠0:=leadingCoeff_ne_zero.mpr hB
   rw[kG] at a7
   obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a7
   split_ifs at he with hc
   ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1,h2,h3,h4⟩
    rw[h1,h2,h3,h4] at hm
    simp only[zero_mul,zero_add] at hm
    have:1*wY+2*j.val*wY=(2*j.val+1)*wY:=by ring
    omega
   ·exact absurd rfl he
  omega
lemma uwq:
  D.f0 = ∑ j:Fin 3,(C ((D.Pj j).comp (X^2))*X^(2*j.val) +
   C ((D.Bj j).comp (X^2))*X^(2*j.val+1)):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have hL:(D.f0.coeff m).coeff i=((D.F.coeff 0).coeff m).coeff i:=rfl
 rw[hL,show D.F = ∑ e:Jsx wY D.W_F 1,cC (D.f_coord e)*ucS e.1 from rfl,
  uha D.hwY_pos]
 rw[udi,udi]
 simp_rw[coeff_add,coeff_C_mul_X_pow]
 by_cases h00:m % 2=0/\i % 2=0
 ·simp only[h00,and_self,↓reduceIte]
  have a8:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i +
    (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i)) =
    if hm3:m/2<3 then (D.Pj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
   by_cases hm3:m/2<3
   ·rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
    ·have a9:m=2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
     have a7:m≠2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
     rw[if_pos a9,if_neg a7,coeff_zero,add_zero]
     have ai:i=2*(i/2):=by omega
     conv_lhs=> rw[ai]
     rw[utY]
    ·intro j _ hne
     have h1:m≠2*j.val:=by intro h;apply hne;ext;dsimp;have:=h00.1;omega
     have h2:m≠2*j.val+1:=by have:=h00.1;omega
     rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
    ·intro h;exact absurd (Finset.mem_univ _) h
   ·rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
    have h1:m≠2*j.val:=by have:=j.isLt;omega
    have h2:m≠2*j.val+1:=by have:=h00.1;omega
    rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
  rw[a8]
  split_ifs with hmem hm3
  ·rw[kI,Finset.sum_eq_single ⟨(0,0,m/2,i/2),hmem⟩]
   ·simp
   ·intro e _ hne
    split_ifs with hc
    ·exfalso;apply hne;apply Subtype.ext
     rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
    ·rfl
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·exfalso;exact hm3 (D.uATB ⟨(0,0,m/2,i/2),hmem⟩)
  ·rw[kI];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with hc
   ·exfalso;apply hmem
    rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
   ·rfl
  ·rfl
 ·simp only[h00,↓reduceIte]
  by_cases h10:m % 2=1/\i % 2=0
  ·simp only[h10,and_self,↓reduceIte]
   have a8:(∑ j:Fin 3,((if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i +
     (if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i)) =
     if hm3:m/2<3 then (D.Bj ⟨m/2,hm3⟩).coeff (i/2) else 0:=by
    by_cases hm3:m/2<3
    ·rw[dif_pos hm3,Finset.sum_eq_single ⟨m/2,hm3⟩]
     ·have a9:m=2*(⟨m/2,hm3⟩:Fin 3).val+1:=by dsimp;omega
      have a7:m≠2*(⟨m/2,hm3⟩:Fin 3).val:=by dsimp;omega
      rw[if_neg a7,if_pos a9,coeff_zero,zero_add]
      have ai:i=2*(i/2):=by omega
      conv_lhs=> rw[ai]
      rw[utY]
     ·intro j _ hne
      have h1:m≠2*j.val:=by have:=h10.1;omega
      have h2:m≠2*j.val+1:=by intro h;apply hne;ext;dsimp;have:=h10.1;omega
      rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
     ·intro h;exact absurd (Finset.mem_univ _) h
    ·rw[dif_neg hm3];apply Finset.sum_eq_zero;intro j _
     have h1:m≠2*j.val:=by have:=h10.1;omega
     have h2:m≠2*j.val+1:=by have:=j.isLt;omega
     rw[if_neg h1,if_neg h2,coeff_zero,add_zero]
   rw[a8]
   split_ifs with hmem hm3
   ·rw[kG,Finset.sum_eq_single ⟨(0,1,m/2,i/2),hmem⟩]
    ·simp
    ·intro e _ hne
     split_ifs with hc
     ·exfalso;apply hne;apply Subtype.ext
      rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
     ·rfl
    ·intro h;exact absurd (Finset.mem_univ _) h
   ·exfalso;exact hm3 (D.uATB ⟨(0,1,m/2,i/2),hmem⟩)
   ·rw[kG];symm;apply Finset.sum_eq_zero;intro e _
    split_ifs with hc
    ·exfalso;apply hmem
     rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
    ·rfl
   ·rfl
  ·simp only[h10,↓reduceIte]
   have hi_odd:i % 2=1:=by omega
   have ab: ¬ (0<(0:ℕ)):=by omega
   simp only[ab,and_false,↓reduceIte]
   symm;apply Finset.sum_eq_zero;intro j _
   have hA:(if m=2*j.val then (D.Pj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    ·rw[show i=2*(i/2)+1 by omega,uvd]
    ·simp
   have hB:(if m=2*j.val+1 then (D.Bj j).comp (X^2) else 0).coeff i=0:=by
    split_ifs
    ·rw[show i=2*(i/2)+1 by omega,uvd]
    ·simp
   rw[hA,hB,add_zero]
lemma umE:D.f1 = ∑ j:Fin 3,C (D.gj j)*X^(2*j.val):=by
 apply Polynomial.ext;intro m
 apply Polynomial.ext;intro i
 have hL:(D.f1.coeff m).coeff i=((D.F.coeff 1).coeff m).coeff i:=rfl
 rw[hL,show D.F = ∑ e:Jsx wY D.W_F 1,cC (D.f_coord e)*ucS e.1 from rfl,
  uha D.hwY_pos]
 rw[udi,udi]
 simp_rw[coeff_C_mul_X_pow]
 have a9:(∑ j:Fin 3,(if m=2*j.val then D.gj j else 0).coeff i) =
   if hm:m % 2=0/\m/2<3 then
    (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
   else 0:=by
  by_cases hm:m % 2=0/\m/2<3
  ·rw[dif_pos hm,Finset.sum_eq_single ⟨m/2,hm.2⟩]
   ·have ai:m=2*(⟨m/2,hm.2⟩:Fin 3).val:=by dsimp;omega
    rw[if_pos ai]
    exact kQ (D.Cj ⟨m/2,hm.2⟩) (D.Bj ⟨m/2,hm.2⟩) i
   ·intro j _ hne
    have h1:m≠2*j.val:=by intro h;apply hne;ext;dsimp;have:=hm.1;omega
    rw[if_neg h1,coeff_zero]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·rw[dif_neg hm];apply Finset.sum_eq_zero;intro j _
   have h1:m≠2*j.val:=by have:=j.isLt;omega
   rw[if_neg h1,coeff_zero]
 rw[a9]
 by_cases h00:m % 2=0/\i % 2=0
 ·simp only[h00,and_self,↓reduceIte]
  split_ifs with hmem hm
  ·rw[kJ,Finset.sum_eq_single ⟨(1,0,m/2,i/2),hmem⟩]
   ·simp
   ·intro e _ hne
    split_ifs with hc
    ·exfalso;apply hne;apply Subtype.ext
     rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
    ·rfl
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·exfalso;exact hm ⟨trivial,D.uATB ⟨(1,0,m/2,i/2),hmem⟩⟩
  ·rw[kJ];symm;apply Finset.sum_eq_zero;intro e _
   split_ifs with hc
   ·exfalso;apply hmem
    rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
   ·rfl
  ·rfl
 ·simp only[h00,↓reduceIte]
  by_cases h10:m % 2=1/\i % 2=0
  ·have a7: ¬ (m % 2=0/\m/2<3):=by omega
   rw[dif_neg a7]
   simp only[h10,and_self,↓reduceIte]
   split_ifs with hmem
   ·exfalso
    have hm:=(uew wY D.W_F 1 D.hwY_pos 1 1 (m/2) (i/2)).mp hmem
    omega
   ·rfl
  ·simp only[h10,↓reduceIte]
   by_cases h01:m % 2=0/\i % 2=1/\0<(1:ℕ)
   ·have ab:i % 2≠0:=by omega
    have a8:(if hm:m % 2=0/\m/2<3 then
      (if i % 2=0 then (D.Cj ⟨m/2,hm.2⟩).coeff (i/2) else (D.Bj ⟨m/2,hm.2⟩).coeff (i/2))
      else 0)=if hm:m % 2=0/\m/2<3 then (D.Bj ⟨m/2,hm.2⟩).coeff (i/2) else 0:=by
     split_ifs<;>first|exact absurd ‹_› ab|rfl
    rw[a8]
    simp only[h01,and_self,↓reduceIte,Nat.sub_self]
    split_ifs with hmem hm
    ·rw[kG,Finset.sum_eq_single ⟨(0,1,m/2,i/2),hmem⟩]
     ·simp
     ·intro e _ hne
      split_ifs with hc
      ·exfalso;apply hne;apply Subtype.ext
       rcases e with ⟨⟨k1,r1,b1,a1⟩,_⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;rfl
      ·rfl
     ·intro h;exact absurd (Finset.mem_univ _) h
    ·exfalso;exact hm ⟨trivial,D.uATB ⟨(0,1,m/2,i/2),hmem⟩⟩
    ·rw[kG];symm;apply Finset.sum_eq_zero;intro e _
     split_ifs with hc
     ·exfalso;apply hmem
      rcases e with ⟨⟨k1,r1,b1,a1⟩,he⟩;simp at hc;rcases hc with ⟨rfl,rfl,rfl,rfl⟩;exact he
     ·rfl
    ·rfl
   ·have a7: ¬ (m % 2=0/\m/2<3):=by omega
    rw[dif_neg a7]
    simp only[h01,↓reduceIte]
lemma uvp (j:Fin 3):D.f0.coeff (2*j.val)=(D.Pj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
 ·intro m _ hne
  have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
  have h2:2*j.val≠2*m.val+1:=by omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma uqE (j:Fin 3):D.f0.coeff (2*j.val+1)=(D.Bj j).comp (X^2):=by
 rw[D.uwq,udi,Finset.sum_eq_single j]
 ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
 ·intro m _ hne
  have h1:2*j.val+1≠2*m.val:=by omega
  have h2:2*j.val+1≠2*m.val+1:=by intro h;apply hne;ext;omega
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma ukh (j:Fin 3):D.f1.coeff (2*j.val)=D.gj j:=by
 rw[D.umE,udi,Finset.sum_eq_single j]
 ·rw[coeff_C_mul_X_pow,if_pos rfl]
 ·intro m _ hne
  have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
  rw[coeff_C_mul_X_pow,if_neg h1]
 ·intro h;exact absurd (Finset.mem_univ _) h
lemma uAAj (m:ℕ) (hm:m % 2=1):D.f1.coeff m=0:=by
 rw[D.umE,udi]
 apply Finset.sum_eq_zero;intro j _
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
lemma uj0:D.f0.natDegree<=5:=by
 rw[D.uwq]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply]
 have hj:=j.isLt
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
 ·exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by omega))
lemma uhq:D.f1.natDegree=4:=D.hf1_deg
lemma ucc:D.gj 2≠0:=by
 have h4:=D.ukh 2
 change D.f1.coeff 4=D.gj 2 at h4
 rw[← h4,← D.uhq]
 exact leadingCoeff_ne_zero.mpr (by intro h0;have hd:=D.uhq;rw[h0,natDegree_zero] at hd;omega)
lemma u0K:D.f1.eval D.P≠0:=by
 intro hf10
 have a9:D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
  have a7:D.F.natDegree<=1:=by
   unfold F
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
   dsimp only[Function.comp_apply]
   have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   refine natDegree_mul_le.trans ?_
   have h1:(cC (D.f_coord e)).natDegree=0:=by unfold cC;simp
   have h2:(ucS (A:=Fld) e.1).natDegree<=e.1.1+e.1.2.1:=by
    unfold ucS cR cY cX
    refine natDegree_mul_le.trans ?_
    have hb:((C X^2:Jf9 Fld)^e.1.2.2.1).natDegree=0:=by
     rw[← map_pow,← map_pow,natDegree_C]
    rw[hb,add_zero]
    refine natDegree_mul_le.trans ?_
    have ha:((C (C X)^2:Jf9 Fld)^e.1.2.2.2).natDegree=0:=by
     rw[← map_pow,← map_pow,natDegree_C]
    rw[ha,add_zero]
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
    refine natDegree_pow_le.trans ?_
    have hlin:(C X+C (C X)*X:Jf9 Fld).natDegree<=1:=
     (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    nlinarith
   omega
  have a8:D.F=C D.f0+C D.f1*X:=by
   apply Polynomial.ext;intro m;cases m with
   | zero=> simp[f0,f1]
   | succ m'=> cases m' with
    | zero=> simp[f0,f1]
    | succ m''=>
      rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt a7 (by omega))]
      simp[coeff_C,coeff_mul_X]
  have hv:=D.hFvan
  change Jsy D.F D.P=0 at hv
  rw[a8] at hv
  simp only[Jsy,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
  simpa [mul_comm] using hv
 rw[hf10,mul_zero,add_zero] at a9
 let ι:Fld[X] →+* RatFunc Fld:=algebraMap Fld[X] (RatFunc Fld)
 have hRes0':ι D.ResY=0:=by
  unfold ResY;rw[← Polynomial.resultant_map_map]
  exact uoN.u7K
   (natDegree_map_le.trans D.uj0)
   (natDegree_map_le.trans (le_of_eq D.uhq))
   (by omega)
   (by rw[Polynomial.eval_map_apply,a9,map_zero])
   (by rw[Polynomial.eval_map_apply,hf10,map_zero])
 exact D.hRes_ne (IsFractionRing.injective Fld[X] (RatFunc Fld) (by change ι D.ResY=ι 0;rw[hRes0',map_zero]))
lemma ResY_ne_zero:D.ResY≠0:=D.hRes_ne
lemma unm (i:Idx):
  YL2 (BinaryIRSProfile.domain i) (D.y i) D.f0 (2*D.k i-1)/\
  YL2 (BinaryIRSProfile.domain i) (D.y i) D.f1 (2*D.k i-1):=
 YMZ D.hwY_pos (BinaryIRSProfile.domain i) (D.y i) D.f_coord (D.hvan i)
attribute [irreducible] F f0 f1
end ubN
end
namespace ubN
variable (D:ubN)
section
lemma uAGb:(D.f1.eval D.P).natDegree<=D.W_F-wY+1:=by
 have a7:D.f1.eval D.P = ∑ j:Fin 3,(C (D.gj j)*X^(2*j.val)).eval D.P:=by
  rw[D.umE];exact map_sum (Polynomial.evalRingHom D.P) _ _
 rw[a7]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
 dsimp only[Function.comp_apply]
 rw[eval_mul,eval_C,eval_pow,eval_X]
 have hmul:(D.gj j*D.P^(2*j.val)).natDegree<=(D.gj j).natDegree+(D.P^(2*j.val)).natDegree:=
  natDegree_mul_le
 have hpow:(D.P^(2*j.val)).natDegree<=(2*j.val)*D.P.natDegree:=natDegree_pow_le
 have hgj:=D.uh3 j
 have:=D.hPdeg;have:=D.hWF_lo;have:=j.isLt
 have:(2*j.val+1)*wY=2*j.val*wY+wY:=by ring
 have h1:2*j.val*D.P.natDegree<=2*j.val*wY:=Nat.mul_le_mul_left _ D.hPdeg
 have h5:(2*j.val+1)*wY<=5*wY:=Nat.mul_le_mul_right wY (by omega)
 have hw1:1<=wY:=by norm_num[wY]
 omega
theorem uAGZ:
  D.ResY.natDegree<=8*D.W_F-20*wY+4+(D.gj 2).natDegree:=by
 classical
 have hWF5:5*wY<=D.W_F+1:=D.hWF_lo
 have ab: ∀ m,D.f0.coeff m≠0->(D.f0.coeff m).natDegree+m*wY<=D.W_F:=by
  intro m hm
  have hm6:m<6:=by
   by_contra h;exact hm (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt D.uj0 (by omega)))
  have ak:m=0\/m=1\/m=2\/m=3\/m=4\/m=5:=by omega
  rcases ak with rfl|rfl|rfl|rfl|rfl|rfl
  ·have:=D.uvp 0;simp at this;rw[this,ujX]
   have:=D.ulA 0;simp at this;omega
  ·have:=D.uqE 0;simp at this;rw[this,ujX]
   have:=D.utJ 0;simp at this
   have:wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  ·have:=D.uvp 1;simp at this;rw[this,ujX]
   have:=D.ulA 1;simp at this
   have:2*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  ·have:=D.uqE 1;simp at this;rw[this,ujX]
   have:=D.utJ 1;simp at this
   have:3*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  ·have:=D.uvp 2;simp at this;rw[this,ujX]
   have:=D.ulA 2;simp at this
   have:4*wY<=D.W_F:=by have:=D.hWF_lo;have:=D.hwY_pos;omega
   omega
  ·have:=D.uqE 2;simp at this;rw[this,ujX]
   have aP:D.Bj 2≠0:=by rw[this] at hm;exact mt (uhb _).mpr hm
   have aO:(D.Bj 2).coeff (D.Bj 2).natDegree≠0:=leadingCoeff_ne_zero.mpr aP
   rw[kG] at aO
   obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero aO
   split_ifs at he with hc
   ·have aB:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
    rcases hc with ⟨h1,h2,h3,h4⟩
    rw[h1,h2,h3,h4] at aB
    simp only[Fin.val_two,zero_mul,zero_add,one_mul] at aB
    omega
   ·exact absurd rfl he
 have hf1_deg: ∀ m,D.f1.coeff m≠0->(D.f1.coeff m).natDegree+(m+1)*wY<=D.W_F+1:=by
  intro m hm
  have hm5:m<5:=by
   by_contra h;exact hm (coeff_eq_zero_of_natDegree_lt (by rw[D.uhq];omega))
  have ak:m=0\/m=1\/m=2\/m=3\/m=4:=by omega
  rcases ak with rfl|rfl|rfl|rfl|rfl
  ·have:=D.ukh 0;simp at this;rw[this];have:=D.uh3 0;simp at this;omega
  ·exact absurd (D.uAAj 1 rfl) hm
  ·have:=D.ukh 1;simp at this;rw[this];have:=D.uh3 1;simp at this;omega
  ·exact absurd (D.uAAj 3 rfl) hm
  ·have:=D.ukh 2;simp at this;rw[this];have:=D.uh3 2;simp at this;omega
 have aj:D.f0.coeff 5≠0->(D.f0.coeff 5).natDegree+1<=(D.gj 2).natDegree:=by
  intro h5
  have aK:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
  rw[aK] at h5 ⊢
  have aL:D.Bj 2≠0:=mt (uhb _).mpr h5
  rw[ujX]
  exact kW (D.Cj 2) (D.Bj 2) aL
 unfold ResY;rw[Polynomial.resultant,Matrix.det_apply]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
 dsimp only[Function.comp_apply]
 have aw: ∀ (u:ℤˣ) (p:Fld[X]),(u • p).natDegree<=p.natDegree:=fun u p=> by
  rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl|rfl<;>simp
 refine (aw _ _).trans ?_
 by_cases hzero: ∃ j:Fin 9,Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j=0
 ·obtain ⟨j,hj⟩:=hzero
  rw[Finset.prod_eq_zero (f:=fun i=> Polynomial.sylvester D.f0 D.f1 5 4 (σ i) i) (Finset.mem_univ j) hj,
   natDegree_zero];exact Nat.zero_le _
 ·push Not at hzero
  let jr:Fin 5->ℕ:=fun r'=> (σ (Fin.castAdd 4 r')).val-r'.val
  let ir:Fin 4->ℕ:=fun r=> (σ (Fin.natAdd 5 r)).val-r.val
  have a7:
   (∀ r':Fin 5,r'.val<=(σ (Fin.castAdd 4 r')).val/\
    (σ (Fin.castAdd 4 r')).val<=r'.val+4/\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.castAdd 4 r')) (Fin.castAdd 4 r')=D.f1.coeff (jr r'))/\
   (∀ r:Fin 4,r.val<=(σ (Fin.natAdd 5 r)).val/\
    (σ (Fin.natAdd 5 r)).val<=r.val+5/\
    Polynomial.sylvester D.f0 D.f1 5 4 (σ (Fin.natAdd 5 r)) (Fin.natAdd 5 r)=D.f0.coeff (ir r)):=by
   constructor
   ·intro r';have al:=hzero (Fin.castAdd 4 r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at al ⊢
    split_ifs at al ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl al
   ·intro r;have al:=hzero (Fin.natAdd 5 r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at al ⊢
    split_ifs at al ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl al
  have hsum:(∑ r:Fin 4,ir r)+(∑ r':Fin 5,jr r')=20:=by
   have hperm:=Equiv.sum_comp σ (fun k:Fin 9=> k.val)
   have hsp1: ∑ k:Fin (5+4),(σ k).val =
     (∑ r':Fin 5,(σ (Fin.castAdd 4 r')).val)+(∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val):=
    Fin.sum_univ_add (fun k:Fin (5+4)=> (σ k).val)
   have hsp2: ∑ k:Fin (5+4),k.val =
     (∑ r':Fin 5,r'.val)+(∑ r:Fin 4,(5+r.val)):=by
    rw[Fin.sum_univ_add (fun k:Fin (5+4)=> k.val)];rfl
   have hG:(∑ r':Fin 5,jr r')+(∑ r':Fin 5,r'.val) = ∑ r':Fin 5,(σ (Fin.castAdd 4 r')).val:=by
    rw[← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r' _
    have:=(a7.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin 4,ir r)+(∑ r:Fin 4,r.val) = ∑ r:Fin 4,(σ (Fin.natAdd 5 r)).val:=by
    rw[← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have:=(a7.2 r).1;dsimp[ir];omega
   have h5: ∑ r:Fin 4,(5+r.val)=20 + ∑ r:Fin 4,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin];simp
   omega
  have hprod_deg:(∏ j:Fin (5+4),Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j).natDegree<=
    (∑ r':Fin 5,(D.f1.coeff (jr r')).natDegree)+(∑ r:Fin 4,(D.f0.coeff (ir r)).natDegree):=by
   rw[Fin.prod_univ_add (f:=fun j:Fin (5+4)=> Polynomial.sylvester D.f0 D.f1 5 4 (σ j) j)]
   refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
   ·refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r' _;rw[(a7.1 r').2.2]
   ·refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(a7.2 r).2.2]
  let j8:Fin (5+4):=σ.symm ⟨8,by omega⟩
  have a8:(σ j8).val=8:=by simp[j8]
  have ap:j8=Fin.castAdd 4 ⟨4,by omega⟩\/j8=Fin.natAdd 5 ⟨3,by omega⟩:=by
   generalize hj8_def:j8=k at a8
   induction k using Fin.addCases with
   | left r'=>
     left;congr 1;ext;dsimp only
     have h2:=(a7.1 r').2.1;rw[a8] at h2;have:=r'.isLt;omega
   | right r=>
     right;congr 1;ext;dsimp only
     have h2:=(a7.2 r).2.1;rw[a8] at h2;have:=r.isLt;omega
  have ao: ∀ r':Fin 5,D.f1.coeff (jr r')≠0:=fun r'=> by
   rw[← (a7.1 r').2.2];exact hzero (Fin.castAdd 4 r')
  have a9: ∀ r:Fin 4,D.f0.coeff (ir r)≠0:=fun r=> by
   rw[← (a7.2 r).2.2];exact hzero (Fin.natAdd 5 r)
  rcases ap with hj8L|hj8R
  ·
   have aq:jr ⟨4,by omega⟩=4:=by
    show (σ (Fin.castAdd 4 ⟨4,by omega⟩)).val-4=4
    rw[← hj8L,a8]
   have ai:(D.f1.coeff (jr ⟨4,by omega⟩)).natDegree=(D.gj 2).natDegree:=by
    have h4:D.f1.coeff 4=D.gj 2:=D.ukh 2
    rw[aq,h4]
   have aG:(∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),((D.f1.coeff (jr r')).natDegree+(jr r'+1)*wY))<=
     4*(D.W_F+1):=by
    calc
     _<= ∑ _r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.W_F+1):=
       Finset.sum_le_sum fun r' _=> hf1_deg (jr r') (ao r')
     _=4*(D.W_F+1):=by simp
   have av:(∑ r:Fin 4,((D.f0.coeff (ir r)).natDegree+ir r*wY))<=4*D.W_F:=by
    calc
     _<= ∑ _r:Fin 4,D.W_F:=Finset.sum_le_sum fun r _=> ab (ir r) (a9 r)
     _=4*D.W_F:=by simp
   rw[Finset.sum_add_distrib] at aG av
   have hsum_er1: ∑ r':Fin 5,(D.f1.coeff (jr r')).natDegree =
     (D.gj 2).natDegree + ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(D.f1.coeff (jr r')).natDegree:=by
    rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),ai]
   have hsum_jr_er: ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),(jr r'+1)*wY =
     ((∑ r':Fin 5,jr r')-4+4)*wY:=by
    rw[← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
     Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have aM: ∑ r':Fin 5,jr r'=4 + ∑ r'∈Finset.univ.erase (⟨4,by omega⟩:Fin 5),jr r':=by
     rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),aq]
    congr 1;omega
   rw[← Finset.sum_mul] at av
   have aA:((∑ r':Fin 5,jr r')-4+4)*wY+(∑ r:Fin 4,ir r)*wY=20*wY:=by
    have h4le:4<= ∑ r':Fin 5,jr r':=by
     rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨4,by omega⟩:Fin 5)),aq];omega
    rw[← Nat.add_mul];congr 1;omega
   omega
  ·
   have am:ir ⟨3,by omega⟩=5:=by
    show (σ (Fin.natAdd 5 ⟨3,by omega⟩)).val-3=5
    rw[← hj8R,a8]
   have hB2_entry:(D.f0.coeff (ir ⟨3,by omega⟩)).natDegree+1<=(D.gj 2).natDegree:=by
    rw[am];exact aj (by rw[← am];exact a9 ⟨3,by omega⟩)
   have aG:(∑ r':Fin 5,((D.f1.coeff (jr r')).natDegree+(jr r'+1)*wY))<=5*(D.W_F+1):=by
    calc
     _<= ∑ _r':Fin 5,(D.W_F+1):=Finset.sum_le_sum fun r' _=> hf1_deg (jr r') (ao r')
     _=5*(D.W_F+1):=by simp
   have av:(∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),((D.f0.coeff (ir r)).natDegree+ir r*wY))<=
     3*D.W_F:=by
    calc
     _<= ∑ _r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),D.W_F:=
       Finset.sum_le_sum fun r _=> ab (ir r) (a9 r)
     _=3*D.W_F:=by simp
   rw[Finset.sum_add_distrib] at aG av
   have hsum_er0: ∑ r:Fin 4,(D.f0.coeff (ir r)).natDegree =
     (D.f0.coeff (ir ⟨3,by omega⟩)).natDegree +
      ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),(D.f0.coeff (ir r)).natDegree:=by
    rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4))]
   have hsum_jr: ∑ r':Fin 5,(jr r'+1)*wY=((∑ r':Fin 5,jr r')+5)*wY:=by
    rw[← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    simp
   have hsum_ir_er: ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),ir r*wY =
     ((∑ r:Fin 4,ir r)-5)*wY:=by
    rw[← Finset.sum_mul]
    have aM: ∑ r:Fin 4,ir r=5 + ∑ r∈Finset.univ.erase (⟨3,by omega⟩:Fin 4),ir r:=by
     rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),am]
    congr 1;omega
   have aA:((∑ r':Fin 5,jr r')+5)*wY+((∑ r:Fin 4,ir r)-5)*wY=20*wY:=by
    have h5le:5<= ∑ r:Fin 4,ir r:=by
     rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨3,by omega⟩:Fin 4)),am];omega
    rw[← Nat.add_mul];congr 1;omega
   omega
theorem uABI:D.ResY.natDegree<=9*D.W_F-25*wY+5:=by
 have h1:=D.uAGZ
 have h2:=D.uh3 2
 have h5:=D.hWF_lo
 omega
noncomputable def Bsh (y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Bj 0+C (y0^2)*D.Bj 1+C (y0^4)*D.Bj 2
 | 1=> D.Bj 1
 | _=> D.Bj 2
noncomputable def A0sh (y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Pj 0+C (y0^2)*D.Pj 1+C (y0^4)*D.Pj 2+C y0*D.Bsh y0 0
 | 1=> D.Pj 1+C y0*D.Bsh y0 1
 | _=> D.Pj 2+C y0*D.Bsh y0 2
noncomputable def A1sh (x0 y0:Fld) (j:Fin 3):Fld[X]:=
 match j.val with
 | 0=> D.Cj 0+C (y0^2)*D.Cj 1+C (y0^4)*D.Cj 2+C x0*D.Bsh y0 0
 | 1=> D.Cj 1+C x0*D.Bsh y0 1
 | _=> D.Cj 2+C x0*D.Bsh y0 2
lemma uwD (x0 y0:Fld):
  YKV x0 y0 D.f0 =
   ∑ j:Fin 3,(C (((D.A0sh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val) +
    C (((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val+1)):=by
 have aj:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have ab:(2:Jas Fld)=0:=CharTwo.two_eq_zero
 have ai:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[aj,map_pow];ring
 have a8: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,ai,add_comp,C_comp,X_comp]
 have a9:(C (C y0)+X:Jas Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:Jas Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[ab,map_pow,map_pow];ring
 have a7:(C (C y0)+X:Jas Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:Jas Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[a9]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[ab,← map_pow,← map_pow];ring_nf
 rw[D.uwq,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
  uwC,ukZ,YMv,uoE,YMy,a8]
 simp only[A0sh,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[show (C (C y0)+X:Jas Fld)^3=(C (C y0)+X)*(C (C y0)+X)^2 by ring,
   show (C (C y0)+X:Jas Fld)^5=(C (C y0)+X)*(C (C y0)+X)^4 by ring,
   a9,a7]
 generalize C (((D.Pj 0).comp (C (x0^2)+X)).comp (X^2))=p0
 generalize C (((D.Pj 1).comp (C (x0^2)+X)).comp (X^2))=p1
 generalize C (((D.Pj 2).comp (C (x0^2)+X)).comp (X^2))=p2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
lemma u22 (x0 y0:Fld):
  YKV x0 y0 D.f1 =
   ∑ j:Fin 3,C (((D.A1sh x0 y0 j).comp (C (x0^2)+X)).comp (X^2) +
    X*((D.Bsh y0 j).comp (C (x0^2)+X)).comp (X^2))*X^(2*j.val):=by
 have aj:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have ab:(2:Jas Fld)=0:=CharTwo.two_eq_zero
 have ai:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
  calc
   (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
   _=C (x0^2)+X^2:=by rw[aj,map_pow];ring
 have a8: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
  rw[comp_assoc,comp_assoc,pow_comp,X_comp,ai,add_comp,C_comp,X_comp]
 have a9:(C (C y0)+X:Jas Fld)^2=C (C (y0^2))+X^2:=by
  calc
   (C (C y0)+X:Jas Fld)^2=C (C y0)^2+2*C (C y0)*X+X^2:=by ring
   _=C (C (y0^2))+X^2:=by rw[ab,map_pow,map_pow];ring
 have a7:(C (C y0)+X:Jas Fld)^4=C (C (y0^4))+X^4:=by
  calc
   (C (C y0)+X:Jas Fld)^4=((C (C y0)+X)^2)^2:=by ring
   _=(C (C (y0^2))+X^2)^2:=by rw[a9]
   _=C (C (y0^2))^2+2*C (C (y0^2))*X^2+(X^2)^2:=by ring
   _=C (C (y0^4))+X^4:=by rw[ab,← map_pow,← map_pow];ring_nf
 rw[D.umE,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[gj,Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
  uwC,ukZ,YMv,uoE,YMy,
  add_comp,mul_comp,X_comp,a8,map_add,map_mul]
 simp only[A1sh,Bsh,Fin.val_zero,Fin.val_one,Fin.val_two,add_comp,mul_comp,C_comp,map_add,map_mul]
 rw[a9,a7]
 generalize C (((D.Cj 0).comp (C (x0^2)+X)).comp (X^2))=c0
 generalize C (((D.Cj 1).comp (C (x0^2)+X)).comp (X^2))=c1
 generalize C (((D.Cj 2).comp (C (x0^2)+X)).comp (X^2))=c2
 generalize C (((D.Bj 0).comp (C (x0^2)+X)).comp (X^2))=b0
 generalize C (((D.Bj 1).comp (C (x0^2)+X)).comp (X^2))=b1
 generalize C (((D.Bj 2).comp (C (x0^2)+X)).comp (X^2))=b2
 ring
theorem upQ (i:Idx) (j:Fin 3):
  let t0:Fld:=BinaryIRSProfile.domain i^2
  (X-C t0)^(D.k i-j.val)∣D.A0sh (D.y i) j/\
  (X-C t0)^(D.k i-j.val)∣D.A1sh (BinaryIRSProfile.domain i) (D.y i) j/\
  (X-C t0)^(D.k i-1-j.val)∣D.Bsh (D.y i) j:=by
 intro t0
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have ⟨hm0,hm1⟩:=D.unm i
 have a9: ∀ a,((YKV x0 y0 D.f0).coeff (2*j.val)).coeff (2*a) =
   ((D.A0sh y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.uwD x0 y0,udi,Finset.sum_eq_single j]
  ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_pos rfl,if_neg (by omega),add_zero]
   exact utY _ a
  ·intro m _ hne
   have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
   have h2:2*j.val≠2*m.val+1:=by omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
  ·intro h;exact absurd (Finset.mem_univ _) h
 have a8: ∀ a,((YKV x0 y0 D.f0).coeff (2*j.val+1)).coeff (2*a) =
   ((D.Bsh y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.uwD x0 y0,udi,Finset.sum_eq_single j]
  ·rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),if_pos rfl,zero_add]
   exact utY _ a
  ·intro m _ hne
   have h1:2*j.val+1≠2*m.val:=by omega
   have h2:2*j.val+1≠2*m.val+1:=by intro h;apply hne;ext;omega
   rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,add_zero]
  ·intro h;exact absurd (Finset.mem_univ _) h
 have a7: ∀ a,((YKV x0 y0 D.f1).coeff (2*j.val)).coeff (2*a) =
   ((D.A1sh x0 y0 j).comp (C t0+X)).coeff a:=by
  intro a;rw[D.u22 x0 y0,udi,Finset.sum_eq_single j]
  ·rw[coeff_C_mul_X_pow,if_pos rfl,kQ]
   have hm:(2*a) % 2=0:=by omega
   have hd:(2*a)/2=a:=by omega
   simp only[hm,hd,↓reduceIte]
   rfl
  ·intro m _ hne
   have h1:2*j.val≠2*m.val:=by intro h;apply hne;ext;omega
   rw[coeff_C_mul_X_pow,if_neg h1]
  ·intro h;exact absurd (Finset.mem_univ _) h
 refine ⟨uum _ t0 _ fun a ha=> ?_,
     uum _ t0 _ fun a ha=> ?_,
     uum _ t0 _ fun a ha=> ?_⟩
 ·rw[← a9 a];exact hm0 (2*a) (2*j.val) (by omega)
 ·rw[← a7 a];exact hm1 (2*a) (2*j.val) (by omega)
 ·rw[← a8 a];exact hm0 (2*a) (2*j.val+1) (by omega)
lemma utB (i:Idx):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-5)∣D.gj 2:=by
 have ⟨_,hA1,hB⟩:=D.upQ i 2
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have hg:D.gj 2=(D.A1sh x0 y0 2).comp (X^2)+(X-C x0)*(D.Bsh y0 2).comp (X^2):=by
  simp only[gj,A1sh,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,sub_eq_add_neg,CharTwo.neg_eq]
  have hx:C x0*(D.Bj 2).comp (X^2)+C x0*(D.Bj 2).comp (X^2)=0:=CharTwo.add_self_eq_zero _
  linear_combination -hx
 rw[hg]
 apply dvd_add
 ·refine (pow_dvd_pow (X-C x0) (show 2*D.k i-5<=2*(D.k i-2) by omega)).trans ?_
  exact (u03 _ x0 _).mpr hA1
 ·by_cases hk3:3<=D.k i
  ·have a7:2*D.k i-5=1+2*(D.k i-1-2):=by omega
   rw[a7,pow_add,pow_one]
   exact mul_dvd_mul dvd_rfl ((u03 _ x0 _).mpr hB)
  ·have:2*D.k i-5=0:=by omega
   rw[this,pow_zero];exact one_dvd _
lemma uABc (i:Idx) (hi:i∈D.Az):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.f1.eval D.P:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have ai:D.P.eval x0=y0:=D.hagree i hi
 have ⟨_,hm1⟩:=D.unm i
 apply uum _ x0 _
 have aj:(D.f1.eval D.P).comp (C x0+X) =
   (YKV x0 y0 D.f1).eval (D.P.comp (C x0+X)-C y0):=by
  unfold YKV
  rw[Polynomial.eval_comp,eval_add,eval_C,eval_X,add_sub_cancel]
  exact (Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C x0+X)) (x:=D.P) (p:=D.f1)).symm
 rw[aj]
 have a7:X∣(D.P.comp (C x0+X)-C y0):=by
  rw[X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,
   coeff_C_zero,ai,sub_self]
 set Q:=D.P.comp (C x0+X)-C y0
 have a8:X^(2*D.k i-1)∣(YKV x0 y0 D.f1).eval Q:=by
  rw[eval_eq_sum_range]
  apply Finset.dvd_sum;intro j _
  have a9:X^(2*D.k i-1-j)∣(YKV x0 y0 D.f1).coeff j:=by
   simpa only [one_mul] using (u6K x0 y0 D.f1 (2*D.k i-1)).mp hm1 j
  have ab:X^j∣Q^j:=pow_dvd_pow_of_dvd a7 j
  exact (pow_dvd_pow X (show 2*D.k i-1<=(2*D.k i-1-j)+j by omega)).trans
   (by rw[pow_add];exact mul_dvd_mul a9 ab)
 exact X_pow_dvd_iff.mp a8
def u05 (k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 1 else if k=2 then 11 else 29+18*(k-3)
def kK (k:ℕ):ℕ:=
 if k=0 then 0 else if k=1 then 4 else if k=2 then 16 else 34+18*(k-3)
theorem uC8f (i:Idx) (uBonus:ℕ) (hu:uBonus<=1)
  (a8: ∀ j:Fin 3,(X-C (BinaryIRSProfile.domain i^2))^(D.k i-(1-uBonus)-j.val)∣D.Bsh (D.y i) j):
  (X-C (BinaryIRSProfile.domain i))^(if uBonus=0 then u05 (D.k i) else kK (D.k i))∣D.ResY:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 set k:=D.k i
 by_cases hk0:k=0
 ·simp[hk0,u05,kK]
 have ab:Polynomial.resultant (YKV x0 y0 D.f0) (YKV x0 y0 D.f1) 5 4 =
   D.ResY.comp (C x0+X):=
  u8a x0 y0 D.f0 D.f1 5 4 D.uj0 (le_of_eq D.uhq)
 suffices hX:X^(if uBonus=0 then u05 k else kK k) ∣
   Polynomial.resultant (YKV x0 y0 D.f0) (YKV x0 y0 D.f1) 5 4 by
  rw[ab] at hX
  exact uum D.ResY x0 _ (X_pow_dvd_iff.mp hX)
 by_cases hk1:k=1
 ·
  have h1:ug0 5 (1+uBonus) 4 (1+uBonus)=if uBonus=0 then 1 else 4:=by
   rcases (show uBonus=0\/uBonus=1 by omega) with rfl|rfl<;>decide
  have aQ:YL2 x0 y0 D.f0 (1+uBonus):=by
   intro a b hab
   rw[D.uwD x0 y0,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
   have hA:(if b=2*j.val then ((D.A0sh y0 j).comp (C t0+X)).comp (X^2) else 0).coeff a=0:=by
    split_ifs with hb
    ·by_cases ha:a % 2=0
     ·rw[show a=2*(a/2) by omega,utY]
      exact kO _ t0 _ (D.upQ i j).1 (a/2) (by omega)
     ·rw[show a=2*(a/2)+1 by omega,uvd]
    ·simp
   have hB:(if b=2*j.val+1 then ((D.Bsh y0 j).comp (C t0+X)).comp (X^2) else 0).coeff a=0:=by
    split_ifs with hb
    ·by_cases ha:a % 2=0
     ·rw[show a=2*(a/2) by omega,utY]
      exact kO _ t0 _ (a8 j) (a/2) (by omega)
     ·rw[show a=2*(a/2)+1 by omega,uvd]
    ·simp
   rw[hA,hB,add_zero]
  have aR:YL2 x0 y0 D.f1 (1+uBonus):=by
   intro a b hab
   rw[D.u22 x0 y0,udi,udi]
   apply Finset.sum_eq_zero;intro j _
   rw[coeff_C_mul_X_pow]
   split_ifs with hb
   ·rw[kQ]
    split_ifs with ha
    ·exact kO _ t0 _ (D.upQ i j).2.1 (a/2) (by omega)
    ·exact kO _ t0 _ (a8 j) (a/2) (by omega)
   ·simp
  have hd:=YMY x0 y0 D.f0 D.f1 5 (1+uBonus) 4 (1+uBonus)
   aQ aR D.uj0 (le_of_eq D.uhq)
  rw[h1] at hd
  simpa [hk1,u05,kK] using hd
 ·
  have hk2:2<=k:=by omega
  let Esh:Jas Fld:=
   ∑ j:Fin 3,C (((D.A0sh y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let Osh:Jas Fld:=
   ∑ j:Fin 3,C (((D.Bsh y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let a7:Jas Fld:=
   ∑ j:Fin 3,C (((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2))*X^j.val
  let Gsh:Jas Fld:=a7+C X*Osh
  have aG:YKV x0 y0 D.f0=Esh.comp (X^2)+X*Osh.comp (X^2):=by
   rw[D.uwD x0 y0]
   simp only[Esh,Osh,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,zero_add]
   ring
  have am:YKV x0 y0 D.f1=Gsh.comp (X^2):=by
   rw[D.u22 x0 y0]
   simp only[Gsh,a7,Osh,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    add_comp,mul_comp,C_comp,pow_comp,X_comp,pow_zero,pow_one,mul_zero,mul_one,map_add,map_mul]
   ring
  have aw:Esh.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have aA:Osh.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have al:a7.natDegree<=2:=by
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have:=j.isLt;omega))
  have aj:Gsh.natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le al ((natDegree_C_mul_le _ _).trans aA))
  let Ψ:Jas Fld:=C (X^2)*Esh^2+X*a7^2
  have aD:Gsh+C X*Osh=a7:=by
   dsimp only[Gsh]
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have av:X^4*Polynomial.resultant (YKV x0 y0 D.f0) (YKV x0 y0 D.f1) 5 4 =
    Polynomial.resultant Ψ Gsh 5 2:=by
   have ai:Gsh.coeff 2≠0:=by
    have h2:Gsh.coeff 2=(D.gj 2).comp (C x0+X):=by
     have h:=congrArg (fun p:Jas Fld=> p.coeff 4) am
     have hL:(YKV x0 y0 D.f1).coeff 4=(D.gj 2).comp (C x0+X):=by
      rw[D.u22 x0 y0,udi,Finset.sum_eq_single (2:Fin 3)]
      ·simp only[coeff_C_mul_X_pow,Fin.val_two,↓reduceIte]
       have aO:(2:Fld[X])=0:=CharTwo.two_eq_zero
       have aL:(C x0+X:Fld[X])^2=C (x0^2)+X^2:=by
        calc
         (C x0+X:Fld[X])^2=C x0^2+2*C x0*X+X^2:=by ring
         _=C (x0^2)+X^2:=by rw[aO,map_pow];ring
       have aC: ∀ q:Fld[X],(q.comp (X^2)).comp (C x0+X)=(q.comp (C (x0^2)+X)).comp (X^2):=fun q=> by
        rw[comp_assoc,comp_assoc,pow_comp,X_comp,aL,add_comp,C_comp,X_comp]
       simp only[gj,A1sh,Bsh,Fin.val_two,add_comp,mul_comp,C_comp,X_comp,aC,t0]
       ring
      ·intro j _ hne;have:4≠2*j.val:=by have:=j.isLt;intro he;apply hne;ext;omega
       rw[coeff_C_mul_X_pow,if_neg this]
      ·intro h;exact absurd (Finset.mem_univ _) h
     rw[hL] at h
     have hR:(Gsh.comp (X^2)).coeff 4=Gsh.coeff 2:=utY Gsh 2
     rw[hR] at h;exact h.symm
    rw[h2];intro h0;apply D.ucc
    have hb:=congrArg (fun p:Fld[X]=> p.comp (X-C x0)) h0
    simp only[comp_assoc,add_comp,X_comp,C_comp,add_sub_cancel,comp_X,zero_comp] at hb
    exact hb
   haveI:CharP (RatFunc Fld) 2:=
    charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
   rw[aG,am]
   exact lA (algebraMap Fld[X] (RatFunc Fld))
    (IsFractionRing.injective Fld[X] (RatFunc Fld)) Esh Osh a7 Gsh Ψ aw aA aj ai aD rfl
  have hΨ_ord: ∀ r,X^(4*k+2-2*r)∣Ψ.coeff r:=by
   intro r
   have aP:(2:Jas Fld)=0:=CharTwo.two_eq_zero
   have a9: ∀ (p:Jas Fld),p.natDegree<=2 →
     p^2 = ∑ j:Fin 3,C ((p.coeff j.val)^2)*X^(2*j.val):=by
    intro p hp
    have aM:p=C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2:=by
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
    conv_lhs=> rw[aM]
    simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,map_pow]
    calc
     (C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2)^2
      = C (p.coeff 0)^2+C (p.coeff 1)^2*X^2+C (p.coeff 2)^2*X^4 +
       2*(C (p.coeff 0)*C (p.coeff 1)*X+C (p.coeff 0)*C (p.coeff 2)*X^2 +
          C (p.coeff 1)*C (p.coeff 2)*X^3):=by ring
     _=C (p.coeff 0)^2+C (p.coeff 1)^2*X^2+C (p.coeff 2)^2*X^4:=by rw[aP];ring
   have aB: ∀ j:Fin 3,Esh.coeff j.val=((D.A0sh y0 j).comp (C t0+X)).comp (X^2):=by
    intro j;dsimp only[Esh];rw[udi,Finset.sum_eq_single j]
    ·simp[coeff_C_mul_X_pow]
    ·intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
    ·intro h;exact absurd (Finset.mem_univ _) h
   have ap: ∀ j:Fin 3,a7.coeff j.val=((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
    intro j;dsimp only[a7];rw[udi,Finset.sum_eq_single j]
    ·simp[coeff_C_mul_X_pow]
    ·intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
    ·intro h;exact absurd (Finset.mem_univ _) h
   dsimp only[Ψ]
   rw[a9 Esh aw,a9 a7 al,coeff_add,coeff_C_mul,udi,Finset.mul_sum]
   apply dvd_add
   ·apply Finset.dvd_sum;intro j _
    rw[coeff_C_mul_X_pow]
    split_ifs with hr
    ·subst hr
     have hd:=(D.upQ i j).1
     have hx:X^(k-j.val)∣(D.A0sh y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (kO _ t0 _ hd)
     have ak:X^(2*(k-j.val))∣((D.A0sh y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,← pow_mul,mul_comm]
     have aJ:X^(4*(k-j.val))∣(((D.A0sh y0 j).comp (C t0+X)).comp (X^2))^2:=by
      rw[show 4*(k-j.val)=2*(k-j.val)*2 by ring,pow_mul]
      exact pow_dvd_pow_of_dvd ak 2
     rw[aB j]
     exact (pow_dvd_pow X (show 4*k+2-2*(2*j.val)<=2+4*(k-j.val) by omega)).trans
      (by rw[pow_add];exact mul_dvd_mul dvd_rfl aJ)
    ·rw[mul_zero];exact dvd_zero _
   ·cases r with
    | zero=> simp
    | succ r'=>
      rw[coeff_X_mul,udi]
      apply Finset.dvd_sum;intro j _
      rw[coeff_C_mul_X_pow]
      split_ifs with hr
      ·subst hr
       have hd:=(D.upQ i j).2.1
       have hx:X^(k-j.val)∣(D.A1sh x0 y0 j).comp (C t0+X):=
        X_pow_dvd_iff.mpr (kO _ t0 _ hd)
       have ak:X^(2*(k-j.val))∣((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
        rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
        rw[hq,mul_comp,pow_comp,X_comp,← pow_mul,mul_comm]
       have aJ:X^(4*(k-j.val))∣(((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2))^2:=by
        rw[show 4*(k-j.val)=2*(k-j.val)*2 by ring,pow_mul]
        exact pow_dvd_pow_of_dvd ak 2
       rw[ap j]
       exact (pow_dvd_pow X (show 4*k+2-2*(2*j.val+1)<=4*(k-j.val) by omega)).trans aJ
      ·exact dvd_zero _
  have aF: ∀ r,X^(2*k-1+uBonus-2*r)∣Gsh.coeff r:=by
   intro r
   by_cases hr3:r<3
   ·let j:Fin 3:=⟨r,hr3⟩
    have aN:Gsh.coeff r=((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2) +
      X*((D.Bsh y0 j).comp (C t0+X)).comp (X^2):=by
     dsimp only[Gsh,a7,Osh];rw[coeff_add,coeff_C_mul,udi,udi,
      Finset.sum_eq_single j,Finset.sum_eq_single j]
     ·simp[coeff_C_mul_X_pow,j]
     ·intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
     ·intro h;exact absurd (Finset.mem_univ _) h
     ·intro m _ hne;rw[coeff_C_mul_X_pow,if_neg (fun h=> hne (Fin.ext h.symm))]
     ·intro h;exact absurd (Finset.mem_univ _) h
    rw[aN]
    apply dvd_add
    ·have hx:X^(k-r)∣(D.A1sh x0 y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (kO _ t0 _ (D.upQ i j).2.1)
     have ak:X^(2*(k-r))∣((D.A1sh x0 y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,← pow_mul,mul_comm]
     exact (pow_dvd_pow X (show 2*k-1+uBonus-2*r<=2*(k-r) by omega)).trans ak
    ·have hx:X^(k-(1-uBonus)-r)∣(D.Bsh y0 j).comp (C t0+X):=
      X_pow_dvd_iff.mpr (kO _ t0 _ (a8 j))
     have ak:X^(2*(k-(1-uBonus)-r))∣((D.Bsh y0 j).comp (C t0+X)).comp (X^2):=by
      rcases hx with ⟨q,hq⟩;refine ⟨q.comp (X^2),?_⟩
      rw[hq,mul_comp,pow_comp,X_comp,← pow_mul,mul_comm]
     exact (pow_dvd_pow X (show 2*k-1+uBonus-2*r<=1+2*(k-(1-uBonus)-r) by omega)).trans
      (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl ak)
   ·rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt aj (by omega))];exact dvd_zero _
  have hΨdeg:Ψ.natDegree<=5:=by
   refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))) ?_)
   have hx1:(X:Jas Fld).natDegree<=1:=natDegree_X_le
   have hsq4:(a7^2).natDegree<=4:=natDegree_pow_le.trans (by omega)
   exact natDegree_mul_le.trans (by omega)
  have ao:=YN1 (X:Fld[X]) Ψ Gsh 5 (4*k+2) 2 (2*k-1+uBonus) 2
   hΨdeg aj hΨ_ord aF
  rw[← av] at ao
  have htake_le:((u3n 5 (4*k+2) 2 (2*k-1+uBonus) 2).take (5*2)).sum<=20:=by
   have aI: ∀ x∈u3n 5 (4*k+2) 2 (2*k-1+uBonus) 2,x<=2:=by
    intro x hx
    unfold u3n at hx
    have aH:=(List.mergeSort_perm _ (fun a b:ℕ=> decide (a>=b))).mem_iff.mp hx
    simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at aH
    rcases aH with ⟨i',_,_,rfl⟩|⟨j',_,_,rfl⟩<;>unfold YMu<;>omega
   have hsub: ∀ (l:List ℕ) (n:ℕ),(∀ x∈l,x<=2)->(l.take n).sum<=2*n:=by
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
   exact hsub _ 10 aI
  have aS:4+(if uBonus=0 then u05 k else kK k)<=
    uk7 5 (4*k+2) 2 (2*k-1+uBonus) 2:=by
   unfold uk7
   simp only[show (5:ℕ)≠0 by omega,show (2:ℕ)≠0 by omega,↓reduceIte]
   rcases (show uBonus=0\/uBonus=1 by omega) with rfl|rfl <;>
    (simp only[u05,kK,hk0,hk1,↓reduceIte];split_ifs<;>omega)
  have aq:=(pow_dvd_pow (X:Fld[X]) aS).trans ao
  rw[pow_add] at aq
  exact (mul_dvd_mul_iff_left (pow_ne_zero 4 X_ne_zero)).mp aq
end
section
theorem uAkS (i:Idx):
  (X-C (BinaryIRSProfile.domain i))^u05 (D.k i)∣D.ResY:=by
 simpa using D.uC8f i 0 (by omega) fun j=> (D.upQ i j).2.2
noncomputable def n0 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=0).card
noncomputable def n1 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=1).card
noncomputable def n2 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> D.k i=2).card
noncomputable def n3 (D:ubN):ℕ:=(Finset.univ.filter fun i:Idx=> 3<=D.k i).card
noncomputable def nt (D:ubN):ℕ:= ∑ i:Idx,(D.k i-3)
noncomputable def a0 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=0).card
noncomputable def a1 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=1).card
noncomputable def a2 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> D.k i=2).card
noncomputable def a3 (D:ubN):ℕ:=(D.Az.filter fun i:Idx=> 3<=D.k i).card
attribute [irreducible] n0 n1 n2 n3 nt a0 a1 a2 a3
end
section
lemma n_sum_eq_N:D.n0+D.n1+D.n2+D.n3=N:=by
 have a7: ∀ S:Finset Idx,
   (S.filter fun i=> D.k i=0).card+(S.filter fun i=> D.k i=1).card +
   (S.filter fun i=> D.k i=2).card+(S.filter fun i=> 3<=D.k i).card=S.card:=by
  intro S
  have h1: ∑ _i∈S,(1:ℕ) =
    (∑ i∈S,if D.k i=0 then 1 else 0)+(∑ i∈S,if D.k i=1 then 1 else 0) +
    (∑ i∈S,if D.k i=2 then 1 else 0)+(∑ i∈S,if 3<=D.k i then 1 else 0):=by
   rw[← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  simp only[Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter] at h1
  exact h1.symm
 unfold n0 n1 n2 n3
 exact (a7 Finset.univ).trans BinaryIRSProfile.card_index
lemma u9z:D.a0+D.a1+D.a2+D.a3=D.Az.card:=by
 have h1: ∑ i∈D.Az,(1:ℕ) =
   (∑ i∈D.Az,if D.k i=0 then 1 else 0)+(∑ i∈D.Az,if D.k i=1 then 1 else 0) +
   (∑ i∈D.Az,if D.k i=2 then 1 else 0)+(∑ i∈D.Az,if 3<=D.k i then 1 else 0):=by
  rw[← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
 simp only[Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter] at h1
 unfold a0 a1 a2 a3;exact h1.symm
lemma a_le_n:D.a0<=D.n0/\D.a1<=D.n1/\D.a2<=D.n2/\D.a3<=D.n3:=by
 unfold a0 a1 a2 a3 n0 n1 n2 n3
 refine ⟨Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)),
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))⟩
lemma uAZT:D.a1+3*D.a2+5*D.a3<=D.W_F-wY+1:=by
 have a7:D.a1+3*D.a2+5*D.a3<= ∑ i∈D.Az,(2*D.k i-1):=by
  have a8:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3<=D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[a8];apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 exact a7.trans ((utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.f1.eval D.P) D.u0K _ D.uABc).trans D.uAGb)
lemma uA9K:D.n3+2*D.nt<=D.W_F+1-5*wY:=by
 have a7:D.n3+2*D.nt = ∑ i:Idx,(2*D.k i-5):=by
  have a8: ∀ S:Finset Idx,
    (S.filter fun i=> 3<=D.k i).card+2 * ∑ i∈S,(D.k i-3) = ∑ i∈S,(2*D.k i-5):=by
   intro S
   have a9:(S.filter fun i=> 3<=D.k i).card+2 * ∑ i∈S,(D.k i-3) =
     ∑ i∈S,((if 3<=D.k i then 1 else 0)+2*(D.k i-3)):=by
    rw[Finset.sum_add_distrib,← Finset.mul_sum]
    simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   rw[a9];apply Finset.sum_congr rfl;intro i _;split_ifs<;>omega
  unfold n3 nt;exact a8 Finset.univ
 rw[a7]
 exact (utE Finset.univ BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  (D.gj 2) D.ucc _ (fun i _=> D.utB i)).trans (D.uh3 2)
end
section
noncomputable def coeffMat:Matrix (Fin 3) (Fin 3) Fld[X]:=
 Matrix.of fun j c=> match c.val with|0=> D.Pj j|1=> D.Cj j|_=> D.Bj j
noncomputable def detM:Fld[X]:=D.coeffMat.det
end
section
lemma uDzD:2*D.detM.natDegree<=3*D.W_F-8*wY+1:=by
 have a8:D.detM =
   D.Pj 0*D.Cj 1*D.Bj 2+D.Cj 0*D.Bj 1*D.Pj 2+D.Bj 0*D.Pj 1*D.Cj 2 +
   D.Pj 2*D.Cj 1*D.Bj 0+D.Cj 2*D.Bj 1*D.Pj 0+D.Bj 2*D.Pj 1*D.Cj 0:=by
  unfold detM coeffMat;rw[Matrix.det_fin_three]
  simp only[Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring
 have h5:=D.hWF_lo
 have a7: ∀ (j0 j1 j2:Fin 3),j0.val+j1.val+j2.val=3 →
   2*(D.Pj j0*D.Cj j1*D.Bj j2).natDegree<=3*D.W_F-8*wY+1:=by
  intro j0 j1 j2 hsum
  have hp:=D.ulA j0
  have hc:=D.uu1 j1
  have hb:=D.utJ j2
  have hnd:(D.Pj j0*D.Cj j1*D.Bj j2).natDegree<=(D.Pj j0).natDegree+(D.Cj j1).natDegree+(D.Bj j2).natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have hlt0:=j0.isLt;have hlt1:=j1.isLt;have hlt2:=j2.isLt
  have hsumw:2*j0.val*wY+(2*j1.val+1)*wY+(2*j2.val+1)*wY=8*wY:=by
   have h8:2*j0.val+(2*j1.val+1)+(2*j2.val+1)=8:=by omega
   calc
    2*j0.val*wY+(2*j1.val+1)*wY+(2*j2.val+1)*wY
     = (2*j0.val+(2*j1.val+1)+(2*j2.val+1))*wY:=by ring
    _=8*wY:=by rw[h8]
  have hle0:2*j0.val*wY<=D.W_F:=by
   have h4:2*j0.val*wY<=4*wY:=Nat.mul_le_mul_right wY (by omega)
   have hw1:1<=wY:=by norm_num[wY]
   omega
  have hle1:(2*j1.val+1)*wY<=D.W_F+1:=
   (Nat.mul_le_mul_right wY (show 2*j1.val+1<=5 by omega)).trans h5
  by_cases hB0:D.Bj j2=0
  ·simp[hB0]
  ·have hle2:(2*j2.val+1)*wY<=D.W_F:=by
    have a9:(D.Bj j2).coeff (D.Bj j2).natDegree≠0:=leadingCoeff_ne_zero.mpr hB0
    rw[kG] at a9
    obtain ⟨e,_,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero a9
    split_ifs at he with hc'
    ·have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
     rcases hc' with ⟨h1,h2,h3,h4⟩
     rw[h1,h2,h3,h4] at hm
     simp only[zero_mul,zero_add] at hm
     have:1*wY+2*j2.val*wY=(2*j2.val+1)*wY:=by ring
     omega
    ·exact absurd rfl he
   omega
 rw[a8]
 have ab: ∀ a b:Fld[X],2*a.natDegree<=3*D.W_F-8*wY+1 →
   2*b.natDegree<=3*D.W_F-8*wY+1->2*(a+b).natDegree<=3*D.W_F-8*wY+1:=fun a b ha hb=> by
  have:=natDegree_add_le a b;omega
 repeat apply ab
 ·exact a7 0 1 2 rfl
 ·rw[show D.Cj 0*D.Bj 1*D.Pj 2=D.Pj 2*D.Cj 0*D.Bj 1 by ring];exact a7 2 0 1 rfl
 ·rw[show D.Bj 0*D.Pj 1*D.Cj 2=D.Pj 1*D.Cj 2*D.Bj 0 by ring];exact a7 1 2 0 rfl
 ·exact a7 2 1 0 rfl
 ·rw[show D.Cj 2*D.Bj 1*D.Pj 0=D.Pj 0*D.Cj 2*D.Bj 1 by ring];exact a7 0 2 1 rfl
 ·rw[show D.Bj 2*D.Pj 1*D.Cj 0=D.Pj 1*D.Cj 0*D.Bj 2 by ring];exact a7 1 0 2 rfl
def kuU (k:ℕ):ℕ:=
 if k<=1 then 0 else if k=2 then 2 else 5+3*(k-3)
end
section
lemma uC8g (i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^kuU (D.k i)∣D.detM:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 have a8:D.detM =
   D.A0sh y0 0*D.A1sh x0 y0 1*D.Bsh y0 2+D.A1sh x0 y0 0*D.Bsh y0 1*D.A0sh y0 2 +
   D.Bsh y0 0*D.A0sh y0 1*D.A1sh x0 y0 2+D.A0sh y0 2*D.A1sh x0 y0 1*D.Bsh y0 0 +
   D.A1sh x0 y0 2*D.Bsh y0 1*D.A0sh y0 0+D.Bsh y0 2*D.A0sh y0 1*D.A1sh x0 y0 0:=by
  let L:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun r c=>
    match r.val,c.val with
    | 0,0=> 1|0,1=> C (y0^2)|0,2=> C (y0^4)
    | 1,1=> 1|2,2=> 1|_,_=> 0
  let R:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun r c=>
    match r.val,c.val with
    | 0,0=> 1|1,1=> 1|2,0=> C y0|2,1=> C x0|2,2=> 1|_,_=> 0
  let M1:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun j c=>
    match c.val with
    | 0=> D.Pj j+C y0*D.Bj j
    | 1=> D.Cj j+C x0*D.Bj j
    | _=> D.Bj j
  let Msh:Matrix (Fin 3) (Fin 3) Fld[X]:=
   Matrix.of fun j c=> match c.val with|0=> D.A0sh y0 j|1=> D.A1sh x0 y0 j|_=> D.Bsh y0 j
  have al:M1=D.coeffMat*R:=by
   ext j c;rw[Matrix.mul_apply,Fin.sum_univ_three]
   fin_cases c <;>
    (simp only[M1,R,coeffMat,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
     mul_one,mul_zero,add_zero,zero_add];try ring)
  have aj:Msh=L*M1:=by
   ext j c;rw[Matrix.mul_apply,Fin.sum_univ_three]
   fin_cases j<;>fin_cases c <;>
    (simp only[Msh,L,M1,A0sh,A1sh,Bsh,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,
     mul_one,mul_zero,add_zero,zero_add,one_mul,zero_mul];try ring)
  have ai:L.det=1:=by
   rw[Matrix.det_fin_three]
   simp only[L,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two];ring
  have ab:R.det=1:=by
   rw[Matrix.det_fin_three]
   simp only[R,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two];ring
  have a9:D.detM=Msh.det:=by
   rw[aj,al,Matrix.det_mul,Matrix.det_mul,ai,ab,one_mul,mul_one];rfl
  rw[a9,Matrix.det_fin_three]
  simp only[Msh,Matrix.of_apply,Fin.val_zero,Fin.val_one,Fin.val_two,sub_eq_add_neg,CharTwo.neg_eq]
  ring
 rw[a8]
 have a7: ∀ (j0 j1 j2:Fin 3),j0.val+j1.val+j2.val=3 →
   (X-C t0)^kuU (D.k i)∣D.A0sh y0 j0*D.A1sh x0 y0 j1*D.Bsh y0 j2:=by
  intro j0 j1 j2 hsum
  have h0:=(D.upQ i j0).1
  have h1:=(D.upQ i j1).2.1
  have h2:=(D.upQ i j2).2.2
  have ak:kuU (D.k i)<=(D.k i-j0.val)+(D.k i-j1.val)+(D.k i-1-j2.val):=by
   unfold kuU;split_ifs<;>omega
  exact (pow_dvd_pow (X-C t0) ak).trans (by rw[pow_add,pow_add];exact mul_dvd_mul (mul_dvd_mul h0 h1) h2)
 repeat apply dvd_add
 ·exact a7 0 1 2 rfl
 ·rw[show D.A1sh x0 y0 0*D.Bsh y0 1*D.A0sh y0 2=D.A0sh y0 2*D.A1sh x0 y0 0*D.Bsh y0 1 by ring]
  exact a7 2 0 1 rfl
 ·rw[show D.Bsh y0 0*D.A0sh y0 1*D.A1sh x0 y0 2=D.A0sh y0 1*D.A1sh x0 y0 2*D.Bsh y0 0 by ring]
  exact a7 1 2 0 rfl
 ·exact a7 2 1 0 rfl
 ·rw[show D.A1sh x0 y0 2*D.Bsh y0 1*D.A0sh y0 0=D.A0sh y0 0*D.A1sh x0 y0 2*D.Bsh y0 1 by ring]
  exact a7 0 2 1 rfl
 ·rw[show D.Bsh y0 2*D.A0sh y0 1*D.A1sh x0 y0 0=D.A0sh y0 1*D.A1sh x0 y0 0*D.Bsh y0 2 by ring]
  exact a7 1 0 2 rfl
end
section
lemma uCBc (a8:D.detM=0):
  ∃ p c b:Fld[X],
   (p≠0\/c≠0\/b≠0)/\
   (∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d)/\
   (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0):=by
 obtain ⟨p0,c0,b0,ai,a7⟩:=lB
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (fun x=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors Fld[X]) x
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩)
  D.coeffMat a8
 have ab: ∀ j:Fin 3,p0*D.Pj j+c0*D.Cj j+b0*D.Bj j=0:=fun j=> by
  simpa [coeffMat] using a7 j
 obtain ⟨g,p,c,b,a9,hp,hc,hb,aj,hcop⟩:=lC ai
 refine ⟨p,c,b,aj,hcop,fun j=> ?_⟩
 apply mul_left_cancel₀ a9
 rw[mul_zero]
 calc
  g*(p*D.Pj j+c*D.Cj j+b*D.Bj j)
   = (g*p)*D.Pj j+(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
  _=p0*D.Pj j+c0*D.Cj j+b0*D.Bj j:=by rw[← hp,← hc,← hb]
  _=0:=ab j
end
end ubN
namespace ubN
variable (D:ubN)
end ubN
def kv8 (D:ubN):Prop:=
 ∃ p c b:Fld[X],
  p≠0/\(∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d)/\
  (∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0)/\
  p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
structure ubh (D:ubN) where
 p:Fld[X]
 c:Fld[X]
 b:Fld[X]
 hp:p≠0
 hcop: ∀ d:Fld[X],d∣p->d∣c->d∣b->IsUnit d
 hsyz: ∀ j:Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0
 hUP_ne:p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)≠0
namespace ubh
variable {D:ubN} (S:ubh D)
noncomputable def R:Fld[X]:=S.b.comp (X^2)+X*S.c.comp (X^2)
noncomputable def q:Fld[X]:=S.b^2+X*S.c^2
noncomputable def UP:Fld[X]:=S.p.comp (X^2)*D.P+S.R
lemma UP_eq:S.UP=S.p.comp (X^2)*D.P+S.b.comp (X^2)+X*S.c.comp (X^2):=by
 unfold UP R;ring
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
 unfold UP
 refine (natDegree_add_le _ _).trans (max_le_max ?_ le_rfl)
 refine natDegree_mul_le.trans ?_
 rw[ujX]
 have:=D.hPdeg
 omega
lemma minorExists (a b:Fin 3):
  ∃ M:Fld[X],
   S.p*M=D.Cj a*D.Bj b+D.Cj b*D.Bj a/\
   S.c*M=D.Pj a*D.Bj b+D.Pj b*D.Bj a/\
   S.b*M=D.Pj a*D.Cj b+D.Pj b*D.Cj a:=by
 have a8:=S.hsyz a
 have a7:=S.hsyz b
 set N:Fld[X]:=D.Cj a*D.Bj b+D.Cj b*D.Bj a
 have ak:S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a)=S.c*N:=by
  have h1:=congrArg (· * D.Bj b) a8
  have h2:=congrArg (· * D.Bj a) a7
  have hadd:=congrArg₂ (· + ·) h1 h2
  simp only[zero_mul,add_zero] at hadd
  have ai:=CharTwo.add_self_eq_zero (S.b*D.Bj a*D.Bj b)
  have a9:=CharTwo.add_self_eq_zero (S.c*N)
  dsimp[N] at a9 ⊢
  have hadd':=congrArg (·+S.c*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) hadd
  rw[zero_add] at hadd'
  linear_combination hadd' - ai-a9
 have aj:S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a)=S.b*N:=by
  have h1:=congrArg (· * D.Cj b) a8
  have h2:=congrArg (· * D.Cj a) a7
  have hadd:=congrArg₂ (· + ·) h1 h2
  simp only[zero_mul,add_zero] at hadd
  have ai:=CharTwo.add_self_eq_zero (S.c*D.Cj a*D.Cj b)
  have a9:=CharTwo.add_self_eq_zero (S.b*N)
  dsimp[N] at a9 ⊢
  have hadd':=congrArg (·+S.b*(D.Cj a*D.Bj b+D.Cj b*D.Bj a)) hadd
  rw[zero_add] at hadd'
  linear_combination hadd' - ai-a9
 have ab:S.p∣N:=lD S.hp S.hcop ak aj
 rcases ab with ⟨M,hM⟩
 refine ⟨M,hM.symm,?_,?_⟩
 ·apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.c*M)=S.c*(S.p*M):=by ring
   _=S.c*N:=by rw[← hM]
   _=S.p*(D.Pj a*D.Bj b+D.Pj b*D.Bj a):=ak.symm
 ·apply mul_left_cancel₀ S.hp
  calc
   S.p*(S.b*M)=S.b*(S.p*M):=by ring
   _=S.b*N:=by rw[← hM]
   _=S.p*(D.Pj a*D.Cj b+D.Pj b*D.Cj a):=aj.symm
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
 rw[S.u2d]
 have hC2:=D.uu1 2;have hB1:=D.utJ 1
 have hC1:=D.uu1 1;have hB2:=D.utJ 2
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have ht1:2*(D.Cj 2*D.Bj 1).natDegree<=2*D.W_F-8*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 1);omega
 have ht2:2*(D.Cj 1*D.Bj 2).natDegree<=2*D.W_F-8*wY+1:=by
  by_cases hB2z:D.Bj 2=0
  ·simp[hB2z]
  ·have h5le:=D.uATV hB2z
   have:=natDegree_mul_le (p:=D.Cj 1) (q:=D.Bj 2);omega
 have hadd:=natDegree_add_le (D.Cj 2*D.Bj 1) (D.Cj 1*D.Bj 2)
 omega
lemma uDzF:2*(S.p*S.M20).natDegree<=2*D.W_F-6*wY+1:=by
 rw[S.u5B]
 have hC2:=D.uu1 2;have hB0:=D.utJ 0
 have hC0:=D.uu1 0;have hB2:=D.utJ 2
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have ht1:2*(D.Cj 2*D.Bj 0).natDegree<=2*D.W_F-6*wY+1:=by
  have:=natDegree_mul_le (p:=D.Cj 2) (q:=D.Bj 0);omega
 have ht2:2*(D.Cj 0*D.Bj 2).natDegree<=2*D.W_F-6*wY+1:=by
  by_cases hB2z:D.Bj 2=0
  ·simp[hB2z]
  ·have h5le:=D.uATV hB2z
   have:=natDegree_mul_le (p:=D.Cj 0) (q:=D.Bj 2);omega
 have hadd:=natDegree_add_le (D.Cj 2*D.Bj 0) (D.Cj 0*D.Bj 2)
 omega
lemma uDzE:2*(S.p*S.M10).natDegree<=2*D.W_F-4*wY+1:=by
 rw[S.u5A]
 have hC1:=D.uu1 1;have hB0:=D.utJ 0
 have hC0:=D.uu1 0;have hB1:=D.utJ 1
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have h1:(D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1).natDegree<=
   max ((D.Cj 1).natDegree+(D.Bj 0).natDegree) ((D.Cj 0).natDegree+(D.Bj 1).natDegree):=
  (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have hle:(D.Cj 1).natDegree+(D.Bj 0).natDegree<=D.W_F-2*wY/\
   (D.Cj 0).natDegree+(D.Bj 1).natDegree<=D.W_F-2*wY:=by omega
 omega
lemma uCZD:(S.R*S.M21.comp (X^2)).natDegree<=2*D.W_F-7*wY+1:=by
 have a7:S.R*S.M21.comp (X^2) =
   (S.b*S.M21).comp (X^2)+X*(S.c*S.M21).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[a7]
 have hP2:=D.ulA 2;have hP1:=D.ulA 1
 have hC1:=D.uu1 1;have hC2:=D.uu1 2
 have hB1:=D.utJ 1;have hB2:=D.utJ 2
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have hbM:2*(S.b*S.M21).natDegree<=2*D.W_F-7*wY+1:=by
  rw[S.uAR9]
  have h1:=(natDegree_add_le (D.Pj 2*D.Cj 1) (D.Pj 1*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have hcM:2*(S.c*S.M21).natDegree<=2*D.W_F-7*wY:=by
  rw[S.uASL]
  have ht1:2*(D.Pj 2*D.Bj 1).natDegree<=2*D.W_F-7*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 1);omega
  have ht2:2*(D.Pj 1*D.Bj 2).natDegree<=2*D.W_F-7*wY:=by
   by_cases hB2z:D.Bj 2=0
   ·simp[hB2z]
   ·have h5le:=D.uATV hB2z
    have:=natDegree_mul_le (p:=D.Pj 1) (q:=D.Bj 2);omega
  have hadd:=natDegree_add_le (D.Pj 2*D.Bj 1) (D.Pj 1*D.Bj 2)
  omega
 have a8:=kM (S.b*S.M21) (S.c*S.M21)
 split_ifs at a8<;>omega
lemma uCZC:(S.R*S.M20.comp (X^2)).natDegree<=2*D.W_F-5*wY+1:=by
 have a7:S.R*S.M20.comp (X^2) =
   (S.b*S.M20).comp (X^2)+X*(S.c*S.M20).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[a7]
 have hP2:=D.ulA 2;have hP0:=D.ulA 0
 have hC0:=D.uu1 0;have hC2:=D.uu1 2
 have hB0:=D.utJ 0;have hB2:=D.utJ 2
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have hbM:2*(S.b*S.M20).natDegree<=2*D.W_F-5*wY+1:=by
  rw[S.uAZu]
  have h1:=(natDegree_add_le (D.Pj 2*D.Cj 0) (D.Pj 0*D.Cj 2)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have hcM:2*(S.c*S.M20).natDegree<=2*D.W_F-5*wY:=by
  rw[S.uAaD]
  have ht1:2*(D.Pj 2*D.Bj 0).natDegree<=2*D.W_F-5*wY:=by
   have:=natDegree_mul_le (p:=D.Pj 2) (q:=D.Bj 0);omega
  have ht2:2*(D.Pj 0*D.Bj 2).natDegree<=2*D.W_F-5*wY:=by
   by_cases hB2z:D.Bj 2=0
   ·simp[hB2z]
   ·have h5le:=D.uATV hB2z
    have:=natDegree_mul_le (p:=D.Pj 0) (q:=D.Bj 2);omega
  have hadd:=natDegree_add_le (D.Pj 2*D.Bj 0) (D.Pj 0*D.Bj 2)
  omega
 have a8:=kM (S.b*S.M20) (S.c*S.M20)
 split_ifs at a8<;>omega
lemma uCZB:(S.R*S.M10.comp (X^2)).natDegree<=2*D.W_F-3*wY+1:=by
 have a7:S.R*S.M10.comp (X^2) =
   (S.b*S.M10).comp (X^2)+X*(S.c*S.M10).comp (X^2):=by
  unfold R;rw[mul_comp,mul_comp];ring
 rw[a7]
 have hP1:=D.ulA 1;have hP0:=D.ulA 0
 have hC0:=D.uu1 0;have hC1:=D.uu1 1
 have hB0:=D.utJ 0;have hB1:=D.utJ 1
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 have hbM:2*(S.b*S.M10).natDegree<=2*D.W_F-3*wY+1:=by
  rw[S.uAR8]
  have h1:=(natDegree_add_le (D.Pj 1*D.Cj 0) (D.Pj 0*D.Cj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have hcM:2*(S.c*S.M10).natDegree<=2*D.W_F-3*wY:=by
  rw[S.uASK]
  have h1:=(natDegree_add_le (D.Pj 1*D.Bj 0) (D.Pj 0*D.Bj 1)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have a8:=kM (S.b*S.M10) (S.c*S.M10)
 split_ifs at a8<;>omega
noncomputable def H1:Fld[X]:=
 S.p.comp (X^2)^4*D.gj 0+S.p.comp (X^2)^2*S.R^2*D.gj 1+S.R^4*D.gj 2
noncomputable def Q2:Fld[X]:=S.M20^2+S.M21*S.M10
noncomputable def P0:Fld[X]:=S.p^4*S.M10+S.q^2*S.M21
theorem uARD:D.ResY=S.H1*(S.Q2.comp (X^2))^2:=by
 have a8:D.f0 =
   (C ((D.Pj 0).comp (X^2))+C ((D.Pj 1).comp (X^2))*X+C ((D.Pj 2).comp (X^2))*X^2).comp (X^2) +
   X*(C ((D.Bj 0).comp (X^2))+C ((D.Bj 1).comp (X^2))*X+C ((D.Bj 2).comp (X^2))*X^2).comp (X^2):=by
  rw[D.uwq,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,zero_add,pow_one,
   add_comp,mul_comp,C_comp,X_comp,pow_comp]
  ring
 have a7:D.f1=(C (D.gj 0)+C (D.gj 1)*X+C (D.gj 2)*X^2).comp (X^2):=by
  rw[D.umE,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,mul_zero,pow_zero,mul_one,
   add_comp,mul_comp,C_comp,X_comp,pow_comp]
  ring
 haveI:CharP (RatFunc Fld) 2:=
  charP_of_injective_algebraMap (IsFractionRing.injective Fld[X] (RatFunc Fld)) 2
 have a9:=lF
  (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.p S.c S.b S.M21 S.M20 S.M10 S.hp D.ucc
  (S.hsyz 0) (S.hsyz 1) (S.hsyz 2) S.u2d S.u5B S.u5A
 unfold ubN.ResY H1 Q2 R
 rw[a8,a7]
 exact a9
lemma uBRp:S.H1≠0:=by
 intro h0;apply D.ResY_ne_zero;rw[S.uARD,h0,zero_mul]
lemma ut9:S.Q2≠0:=by
 intro h0;apply D.ResY_ne_zero;rw[S.uARD,h0,zero_comp,zero_pow (by norm_num),mul_zero]
lemma uAnA:2*S.p.natDegree+S.Q2.natDegree<=2*D.W_F-6*wY:=by
 have a7:S.p^2*S.Q2=(S.p*S.M20)^2+(S.p*S.M21)*(S.p*S.M10):=by unfold Q2;ring
 have hdeg:(S.p^2*S.Q2).natDegree=2*S.p.natDegree+S.Q2.natDegree:=by
  rw[natDegree_mul (pow_ne_zero 2 S.hp) S.ut9,natDegree_pow]
 rw[← hdeg,a7]
 have h20:=S.uDzF
 have h21:=S.uDzG
 have h10:=S.uDzE
 have h5:=D.hWF_lo;have hw:=D.hwY_pos
 refine (natDegree_add_le _ _).trans (max_le (natDegree_pow_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
noncomputable def D2:Fld[X]:=EuclideanDomain.gcd S.p S.q
noncomputable def D1:Fld[X]:=kv6 S.D2
lemma uAnz:S.D2∣S.p:=EuclideanDomain.gcd_dvd_left S.p S.q
lemma uAQn:S.D2∣S.q:=EuclideanDomain.gcd_dvd_right S.p S.q
lemma uzu:S.D2≠0:=fun h0=> S.hp (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
lemma uAC8:S.D1≠0:=mt (kR S.D2).mp S.uzu
lemma D1_sq:S.D1^2=S.D2.comp (X^2):=kvb S.D2
lemma uBRE:S.D1.natDegree=S.D2.natDegree:=kU S.D2
lemma uDAy:S.q.derivative=S.c^2:=by
 unfold q
 have hsq: ∀ f:Fld[X],(f^2).derivative=0:=fun f=> (uiP (f^2)).mpr ⟨f,rfl⟩
 rw[derivative_add,hsq S.b,zero_add,derivative_mul,derivative_X,one_mul,hsq S.c,mul_zero,add_zero]
lemma uAYg:IsCoprime S.D2 S.c:=by
 refine uAUT fun d hd_D2 hd_c=> ?_
 by_contra hnu
 have a8:d≠0:=fun h0=> S.uzu (zero_dvd_iff.mp (h0 ▸ hd_D2))
 obtain ⟨π,hπ_irr,hπ_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnu a8
 have hπ_p:π∣S.p:=hπ_dvd.trans (hd_D2.trans S.uAnz)
 have hπ_c:π∣S.c:=hπ_dvd.trans hd_c
 have hπ_q:π∣S.q:=hπ_dvd.trans (hd_D2.trans S.uAQn)
 have hπ_b2:π∣S.b^2:=by
  have a7:S.b^2=S.q+X*S.c^2:=by
   unfold q;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[a7]
  exact dvd_add hπ_q (dvd_mul_of_dvd_right (dvd_pow hπ_c (by norm_num)) X)
 have hπ_b:π∣S.b:=hπ_irr.prime.dvd_of_dvd_pow hπ_b2
 exact hπ_irr.not_isUnit (S.hcop π hπ_p hπ_c hπ_b)
lemma uBRF:IsCoprime S.D2 S.q.derivative:=by
 rw[S.uDAy];exact S.uAYg.pow_right
end ubh
namespace ubh
variable {D:ubN} (S:ubh D)
section
lemma uBRG:IsCoprime S.D2 (S.q/S.D2):=by
 refine uAUT fun d hd_D2 hd_qdiv=> ?_
 have hd_q':d∣S.q.derivative:=by
  have a7:d^2∣S.q:=by
   rw[sq,← EuclideanDomain.mul_div_cancel' S.uzu S.uAQn]
   exact mul_dvd_mul hd_D2 hd_qdiv
  rcases a7 with ⟨w,hw⟩
  have hsq:(d^2).derivative=0:=(uiP (d^2)).mpr ⟨d,rfl⟩
  rw[hw,derivative_mul,hsq,zero_mul,zero_add]
  exact dvd_mul_of_dvd_left ⟨d,sq d⟩ w.derivative
 exact S.uBRF.isUnit_of_dvd' hd_D2 hd_q'
lemma lH {a b:Fld[X]} (h:a^2∣b^2):a∣b:=
 lE h
lemma uAYf:S.D1∣S.R:=by
 apply lH
 rw[S.D1_sq,← S.uABh]
 rcases S.uAQn with ⟨w,hw⟩
 exact ⟨w.comp (X^2),by rw[hw,mul_comp]⟩
lemma uBRD:IsCoprime S.D1 (S.c.comp (X^2)):=by
 rcases S.uAYg with ⟨u,v,huv⟩
 refine ⟨u.comp (X^2)*S.D1,v.comp (X^2),?_⟩
 have hc:=congrArg (fun f:Fld[X]=> f.comp (X^2)) huv
 simp only[add_comp,mul_comp,one_comp] at hc
 rw[← S.D1_sq] at hc
 calc
  u.comp (X^2)*S.D1*S.D1+v.comp (X^2)*S.c.comp (X^2)
   = u.comp (X^2)*S.D1^2+v.comp (X^2)*S.c.comp (X^2):=by ring
  _=1:=hc
noncomputable def U_eval (i:Idx):Fld:=
 S.p.eval (BinaryIRSProfile.domain i^2)*D.y i+S.R.eval (BinaryIRSProfile.domain i)
def isU0 (i:Idx):Prop:=S.U_eval i=0
lemma UP_eval_eq (i:Idx) (hi:i∈D.Az):
  S.UP.eval (BinaryIRSProfile.domain i)=S.U_eval i:=by
 unfold UP U_eval
 rw[eval_add,eval_mul,eval_comp,eval_pow,eval_X,D.hagree i hi]
lemma uAt9 (i:Idx) (hi:i∈D.Az) (hU:S.isU0 i):
  X-C (BinaryIRSProfile.domain i)∣S.UP:=by
 rw[dvd_iff_isRoot,IsRoot,S.UP_eval_eq i hi];exact hU
noncomputable def Ush (x0 y0:Fld):Fld[X]:=S.b+C x0*S.c+C y0*S.p
lemma Ush_eval (x0 y0:Fld):
  (S.Ush x0 y0).eval (x0^2)=S.p.eval (x0^2)*y0+S.R.eval x0:=by
 unfold Ush R
 simp only[eval_add,eval_mul,eval_C,eval_comp,eval_pow,eval_X]
 ring
noncomputable def M20sh (y0:Fld):Fld[X]:=S.M20+C (y0^2)*S.M21
noncomputable def M10sh (y0:Fld):Fld[X]:=S.M10+C (y0^4)*S.M21
lemma uBGC (x0 y0:Fld):
  (S.p*S.M21=D.A1sh x0 y0 2*D.Bsh y0 1+D.A1sh x0 y0 1*D.Bsh y0 2/\
   S.c*S.M21=D.A0sh y0 2*D.Bsh y0 1+D.A0sh y0 1*D.Bsh y0 2/\
   S.Ush x0 y0*S.M21=D.A0sh y0 2*D.A1sh x0 y0 1+D.A0sh y0 1*D.A1sh x0 y0 2)/\
  (S.p*S.M20sh y0=D.A1sh x0 y0 2*D.Bsh y0 0+D.A1sh x0 y0 0*D.Bsh y0 2/\
   S.c*S.M20sh y0=D.A0sh y0 2*D.Bsh y0 0+D.A0sh y0 0*D.Bsh y0 2/\
   S.Ush x0 y0*S.M20sh y0=D.A0sh y0 2*D.A1sh x0 y0 0+D.A0sh y0 0*D.A1sh x0 y0 2)/\
  (S.p*S.M10sh y0=D.A1sh x0 y0 1*D.Bsh y0 0+D.A1sh x0 y0 0*D.Bsh y0 1/\
   S.c*S.M10sh y0=D.A0sh y0 1*D.Bsh y0 0+D.A0sh y0 0*D.Bsh y0 1/\
   S.Ush x0 y0*S.M10sh y0=D.A0sh y0 1*D.A1sh x0 y0 0+D.A0sh y0 0*D.A1sh x0 y0 1):=
 lG S.p S.c S.b (C x0) (C y0) (C (y0^2)) (C (y0^4))
  (D.Pj 0) (D.Pj 1) (D.Pj 2) (D.Cj 0) (D.Cj 1) (D.Cj 2) (D.Bj 0) (D.Bj 1) (D.Bj 2)
  S.M21 S.M20 S.M10
  S.u2d S.uASL S.uAR9 S.u5B S.uAaD S.uAZu S.u5A S.uASK S.uAR8
lemma uAkT {x0 y0 t0:Fld} {m:ℕ} {M:Fld[X]}
  (hp:(X-C t0)^m∣S.p*M) (hc:(X-C t0)^m∣S.c*M)
  (hu:(X-C t0)^m∣S.Ush x0 y0*M):(X-C t0)^m∣M:=by
 have ai:S.p.eval t0≠0\/S.c.eval t0≠0\/(S.Ush x0 y0).eval t0≠0:=by
  by_contra hall;push Not at hall
  have a8:X-C t0∣S.p:=dvd_iff_isRoot.mpr hall.1
  have a9:X-C t0∣S.c:=dvd_iff_isRoot.mpr hall.2.1
  have ab:X-C t0∣S.Ush x0 y0:=dvd_iff_isRoot.mpr hall.2.2
  have aj:X-C t0∣S.b:=by
   have a7:S.b=S.Ush x0 y0+C x0*S.c+C y0*S.p:=by
    unfold Ush
    have z1:=CharTwo.add_self_eq_zero (C x0*S.c)
    have z2:=CharTwo.add_self_eq_zero (C y0*S.p)
    linear_combination -z1-z2
   rw[a7];exact dvd_add (dvd_add ab (dvd_mul_of_dvd_right a9 _)) (dvd_mul_of_dvd_right a8 _)
  have ak:=S.hcop (X-C t0) a8 a9 aj
  have hdeg:=natDegree_eq_zero_of_isUnit ak
  rw[natDegree_X_sub_C] at hdeg;omega
 rcases ai with h|h | h
 ·exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hp
 ·exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hc
 ·exact ((Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)).pow_left.dvd_of_dvd_mul_left hu
theorem uAUp (i:Idx):
  let t0:Fld:=BinaryIRSProfile.domain i^2
  let k:=D.k i
  ((X-C t0)^(2*k-4)∣S.M21/\
   (X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.M20sh (D.y i)/\
   (X-C t0)^(if k<=1 then 0 else 2*k-2)∣S.M10sh (D.y i))/\
  (¬ S.isU0 i →
   (X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.M21/\
   (X-C t0)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.M20sh (D.y i)/\
   (X-C t0)^(if k=0 then 0 else 2*k-1)∣S.M10sh (D.y i)):=by
 intro t0 k
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 have a9:=D.upQ i 0
 have a8:=D.upQ i 1
 have ab:=D.upQ i 2
 have ⟨⟨hp21,hc21,hu21⟩,⟨hp20,hc20,hu20⟩,⟨hp10,hc10,hu10⟩⟩:=S.uBGC x0 y0
 have ai: ¬ S.isU0 i-> ∀ m:ℕ,IsCoprime ((X-C t0)^m) (S.Ush x0 y0):=fun hU m=> by
  apply IsCoprime.pow_left
  have am:(S.Ush x0 y0).eval t0≠0:=by rw[S.Ush_eval];exact hU
  exact (Polynomial.irreducible_X_sub_C t0).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp am)
 have a7: ∀ {a b m:ℕ} {f g:Fld[X]},m<=a+b →
   (X-C t0)^a∣f->(X-C t0)^b∣g->(X-C t0)^m∣f*g:=fun hle hf hg=>
  (pow_dvd_pow (X-C t0) hle).trans (by rw[pow_add];exact mul_dvd_mul hf hg)
 have ak:(X-C t0)^(if k<=1 then 0 else 2*k-3)∣S.Ush x0 y0*S.M21:=by
  rw[hu21];exact dvd_add (a7 (by split_ifs<;>omega) ab.1 a8.2.1)
   (a7 (by split_ifs<;>omega) a8.1 ab.2.1)
 have aj:(X-C t0)^(if k=0 then 0 else if k=1 then 1 else 2*k-2)∣S.Ush x0 y0*S.M20sh y0:=by
  rw[hu20];exact dvd_add (a7 (by split_ifs<;>omega) ab.1 a9.2.1)
   (a7 (by split_ifs<;>omega) a9.1 ab.2.1)
 have al:(X-C t0)^(if k=0 then 0 else 2*k-1)∣S.Ush x0 y0*S.M10sh y0:=by
  rw[hu10];exact dvd_add (a7 (by split_ifs<;>omega) a8.1 a9.2.1)
   (a7 (by split_ifs<;>omega) a9.1 a8.2.1)
 refine ⟨⟨?_,?_,?_⟩,fun hU=> ⟨(ai hU _).dvd_of_dvd_mul_left ak,
  (ai hU _).dvd_of_dvd_mul_left aj,(ai hU _).dvd_of_dvd_mul_left al⟩⟩
 ·apply S.uAkT (x0:=x0) (y0:=y0)
  ·rw[hp21];exact dvd_add (a7 (by omega) ab.2.1 a8.2.2) (a7 (by omega) a8.2.1 ab.2.2)
  ·rw[hc21];exact dvd_add (a7 (by omega) ab.1 a8.2.2) (a7 (by omega) a8.1 ab.2.2)
  ·exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans ak
 ·apply S.uAkT (x0:=x0) (y0:=y0)
  ·rw[hp20];exact dvd_add (a7 (by split_ifs<;>omega) ab.2.1 a9.2.2)
    (a7 (by split_ifs<;>omega) a9.2.1 ab.2.2)
  ·rw[hc20];exact dvd_add (a7 (by split_ifs<;>omega) ab.1 a9.2.2)
    (a7 (by split_ifs<;>omega) a9.1 ab.2.2)
  ·exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans aj
 ·apply S.uAkT (x0:=x0) (y0:=y0)
  ·rw[hp10];exact dvd_add (a7 (by split_ifs<;>omega) a8.2.1 a9.2.2)
    (a7 (by split_ifs<;>omega) a9.2.1 a8.2.2)
  ·rw[hc10];exact dvd_add (a7 (by split_ifs<;>omega) a8.1 a9.2.2)
    (a7 (by split_ifs<;>omega) a9.1 a8.2.2)
  ·exact (pow_dvd_pow (X-C t0) (by split_ifs<;>omega)).trans al
lemma uAoh (y0:Fld):S.Q2=(S.M20sh y0)^2+S.M21*S.M10sh y0:=by
 unfold Q2 M20sh M10sh
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have hz:=CharTwo.add_self_eq_zero (C (y0^4)*S.M21^2)
 have hsq:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[← map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.M20^2+S.M21*S.M10
   = S.M20^2+2*S.M20*(C (y0^2)*S.M21)+C (y0^2)^2*S.M21^2 +
    S.M21*S.M10+C (y0^4)*S.M21^2:=by rw[h2,hsq];linear_combination -hz
  _=(S.M20+C (y0^2)*S.M21)^2+S.M21*(S.M10+C (y0^4)*S.M21):=by ring
lemma uAoG (y0:Fld):
  S.P0=S.p^4*S.M10sh y0+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by
 unfold P0 M10sh
 have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
 have hz:=CharTwo.add_self_eq_zero (C (y0^4)*S.p^4*S.M21)
 have hsq:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[← map_pow,show (y0^2)^2=y0^4 by ring]
 calc
  S.p^4*S.M10+S.q^2*S.M21
   = S.p^4*S.M10+C (y0^4)*S.p^4*S.M21 +
    (S.q^2+2*S.q*(C (y0^2)*S.p^2)+C (y0^2)^2*S.p^4)*S.M21:=by
     rw[h2,hsq];linear_combination -hz
  _=S.p^4*(S.M10+C (y0^4)*S.M21)+(S.q+C (y0^2)*S.p^2)^2*S.M21:=by ring
lemma uAkR (i:Idx):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 4*D.k i-6)∣S.Q2:=by
 rw[S.uAoh (D.y i)]
 have ⟨h21,h20,h10⟩:=(S.uAUp i).1
 apply dvd_add
 ·refine (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6)<=
    2*(if D.k i<=1 then 0 else 2*D.k i-3) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i<=1 then 0 else 2*D.k i-3)=(if D.k i<=1 then 0 else 2*D.k i-3)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd h20 2
 ·refine (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 4*D.k i-6)<=
    (2*D.k i-4)+(if D.k i<=1 then 0 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul h21 h10
lemma uAWN (i:Idx) (hU: ¬ S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2)) ^
   (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)∣S.Q2:=by
 rw[S.uAoh (D.y i)]
 have ⟨h21,h20,h10⟩:=(S.uAUp i).2 hU
 apply dvd_add
 ·refine (pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)<=
    2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) by split_ifs<;>omega)).trans ?_
  rw[show 2*(if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2) =
    (if D.k i=0 then 0 else if D.k i=1 then 1 else 2*D.k i-2)*2 by ring,pow_mul]
  exact pow_dvd_pow_of_dvd h20 2
 ·refine (pow_dvd_pow _ (show (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4)<=
    (if D.k i<=1 then 0 else 2*D.k i-3)+(if D.k i=0 then 0 else 2*D.k i-1) by split_ifs<;>omega)).trans ?_
  rw[pow_add];exact mul_dvd_mul h21 h10
lemma uC8d (i:Idx) (hU:S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-2)∣S.P0:=by
 set x0:=BinaryIRSProfile.domain i
 set y0:=D.y i
 set t0:=x0^2
 rw[S.uAoG y0]
 have ⟨h21,_,h10⟩:=(S.uAUp i).1
 have a8:X-C t0∣S.q+C (y0^2)*S.p^2:=by
  rw[dvd_iff_isRoot,IsRoot,eval_add,eval_mul,eval_C,eval_pow]
  have a7:S.q.eval t0=S.R.eval x0^2:=by
   have h:=congrArg (Polynomial.eval x0) S.uABh
   simpa [eval_comp,eval_pow,eval_X] using h
  rw[a7]
  have h2:(2:Fld)=0:=CharTwo.two_eq_zero
  calc
   S.R.eval x0^2+y0^2*S.p.eval t0^2
    = (S.p.eval t0*y0+S.R.eval x0)^2-2*(S.p.eval t0*y0)*S.R.eval x0:=by ring
   _=S.U_eval i^2:=by rw[h2];unfold U_eval;ring
   _=0:=by rw[hU];ring
 apply dvd_add
 ·exact dvd_mul_of_dvd_right h10 _
 ·exact (pow_dvd_pow _ (show (if D.k i<=1 then 0 else 2*D.k i-2)<=2+(2*D.k i-4) by split_ifs<;>omega)).trans
   (by rw[pow_add];exact mul_dvd_mul (pow_dvd_pow_of_dvd a8 2) h21)
lemma uC8e (i:Idx) (hU: ¬ S.isU0 i):
  (X-C (BinaryIRSProfile.domain i^2))^(if D.k i<=1 then 0 else 2*D.k i-3)∣S.P0:=by
 rw[S.uAoG (D.y i)]
 have ⟨h21,_,h10⟩:=(S.uAUp i).2 hU
 apply dvd_add
 ·exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by split_ifs<;>omega)).trans h10) _
 ·exact dvd_mul_of_dvd_right h21 _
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
  S.n1U<=D.n1/\S.n2U<=D.n2/\S.n3U<=D.n3/\S.ntU<=D.nt/\
  S.a1U<=S.n1U/\S.a2U<=S.n2U/\S.a3U<=S.n3U/\
  S.a1U<=D.a1/\S.a2U<=D.a2/\S.a3U<=D.a3/\
  D.a1+S.n1U<=D.n1+S.a1U/\D.a2+S.n2U<=D.n2+S.a2U/\D.a3+S.n3U<=D.n3+S.a3U:=by
 classical
 have hsub: ∀ (U:Finset Idx) (a7:D.Az ⊆ U) (p q:Idx->Prop) [DecidablePred p] [DecidablePred q],
   (D.Az.filter fun i=> p i/\q i).card<=(U.filter fun i=> p i/\q i).card/\
   (D.Az.filter fun i=> p i/\q i).card<=(D.Az.filter p).card/\
   (U.filter fun i=> p i/\q i).card<=(U.filter p).card/\
   (D.Az.filter p).card+(U.filter fun i=> p i/\q i).card<=
    (U.filter p).card+(D.Az.filter fun i=> p i/\q i).card:=by
  intro U a7 p q _ _
  have h1:(D.Az.filter fun i=> p i/\q i) ⊆ (U.filter fun i=> p i/\q i):=
   Finset.filter_subset_filter _ a7
  have h2:(D.Az.filter fun i=> p i/\q i) ⊆ (D.Az.filter p):=fun i hi=> by
   simp only[Finset.mem_filter] at hi ⊢;exact ⟨hi.1,hi.2.1⟩
  have h3:(U.filter fun i=> p i/\q i) ⊆ (U.filter p):=fun i hi=> by
   simp only[Finset.mem_filter] at hi ⊢;exact ⟨hi.1,hi.2.1⟩
  have h4:(D.Az.filter p).card-(D.Az.filter fun i=> p i/\q i).card<=
    (U.filter p).card-(U.filter fun i=> p i/\q i).card:=by
   have a8:(D.Az.filter p) \ (D.Az.filter fun i=> p i/\q i) ⊆
     (U.filter p) \ (U.filter fun i=> p i/\q i):=fun i hi=> by
    simp only[Finset.mem_sdiff,Finset.mem_filter] at hi ⊢
    exact ⟨⟨a7 hi.1.1,hi.1.2⟩,fun h=> hi.2 ⟨hi.1.1,h.2⟩⟩
   have hc:=Finset.card_le_card a8
   rw[Finset.card_sdiff_of_subset h2,Finset.card_sdiff_of_subset h3] at hc
   exact hc
  have ab:=Finset.card_le_card h2
  have a9:=Finset.card_le_card h3
  exact ⟨Finset.card_le_card h1,ab,a9,by omega⟩
 have s1:=hsub Finset.univ (Finset.subset_univ _) (fun i=> D.k i=1) S.isU0
 have s2:=hsub Finset.univ (Finset.subset_univ _) (fun i=> D.k i=2) S.isU0
 have s3:=hsub Finset.univ (Finset.subset_univ _) (fun i=> 3<=D.k i) S.isU0
 have ai:S.ntU<=D.nt:=by
  unfold ntU ubN.nt
  apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 unfold n1U n2U n3U a1U a2U a3U ubN.n1 ubN.n2 ubN.n3 ubN.a1 ubN.a2 ubN.a3
 refine ⟨?_,?_,?_,ai,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact s1.2.2.1
 ·exact s2.2.2.1
 ·exact s3.2.2.1
 ·exact s1.1
 ·exact s2.1
 ·exact s3.1
 ·exact s1.2.1
 ·exact s2.2.1
 ·exact s3.2.1
 ·exact s1.2.2.2
 ·exact s2.2.2.2
 ·exact s3.2.2.2
end
section
lemma uARA:
  (D.n1-S.n1U)+(4*D.n2-2*S.n2U)+(8*D.n3-2*S.n3U)+4*D.nt<=S.Q2.natDegree:=by
 classical
 have a8: ∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i^2)) ^
    (if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))∣S.Q2:=fun i _=> by
  by_cases hU:S.isU0 i
  ·simp only[hU,↓reduceIte];exact S.uAkR i
  ·simp only[hU,↓reduceIte];exact S.uAWN i hU
 have hle:=utE Finset.univ (fun i:Idx=> BinaryIRSProfile.domain i^2)
  kvf S.Q2 S.ut9 _ a8
 have a7: ∀ S0:Finset Idx,
   (S0.filter fun i=> D.k i=1).card+4*(S0.filter fun i=> D.k i=2).card +
   8*(S0.filter fun i=> 3<=D.k i).card+4 * ∑ i∈S0,(D.k i-3) =
   (∑ i∈S0,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
   (S0.filter fun i=> D.k i=1/\S.isU0 i).card +
   2*(S0.filter fun i=> D.k i=2/\S.isU0 i).card +
   2*(S0.filter fun i=> 3<=D.k i/\S.isU0 i).card:=by
  intro S0
  have hL:(S0.filter fun i=> D.k i=1).card+4*(S0.filter fun i=> D.k i=2).card +
    8*(S0.filter fun i=> 3<=D.k i).card+4 * ∑ i∈S0,(D.k i-3) =
    ∑ i∈S0,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 4 else 0) +
     (if 3<=D.k i then 8 else 0)+4*(D.k i-3)):=by
   simp only[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,smul_eq_mul,mul_one];ring
  have hR:(∑ i∈S0,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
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
  rw[hL,hR];apply Finset.sum_congr rfl;intro i _
  by_cases hU:S.isU0 i<;>simp only[hU,and_true,and_false,↓reduceIte]<;>split_ifs<;>omega
 have heq:D.n1+4*D.n2+8*D.n3+4*D.nt =
   (∑ i:Idx,(if S.isU0 i then (if D.k i<=1 then 0 else 4*D.k i-6)
     else (if D.k i=0 then 0 else if D.k i=1 then 1 else 4*D.k i-4))) +
   S.n1U+2*S.n2U+2*S.n3U:=by
  unfold n1U n2U n3U ubN.n1 ubN.n2 ubN.n3 ubN.nt
  exact a7 Finset.univ
 have hi:=S.U_counts_ineqs
 have:=hi.1;have:=hi.2.1;have:=hi.2.2.1
 omega
