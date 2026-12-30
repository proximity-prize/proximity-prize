import Mathlib.FieldTheory.IsAlgClosed.Basic
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 800000
namespace ProximityPrize.SubmissionBinaryLower
namespace uAYI
open Polynomial
section Char2Hasse
variable {E:Type*} [Field E] [CharP E 2]
noncomputable def CHN (k:ℕ) (p:E[X]):E[X]:=
 ∑ i∈p.support,C ((Nat.choose i k:E)*p.coeff i)*Polynomial.X ^ (i-k)
omit [CharP E 2] in
private lemma P6 {ι:Type*} (s:Finset ι) (f:ι ->E[X]) (n:ℕ):
  (∑ i∈s,f i).coeff n=∑ i∈s,(f i).coeff n:=by
 simp
lemma F9S (k:ℕ) (p:E[X]) (n:ℕ):
  (CHN k p).coeff n=(Nat.choose (n+k) k:E)*p.coeff (n+k):=by
 classical
 unfold CHN
 rw[P6]
 by_cases AEr:n+k∈p.support
 .rw[Finset.sum_eq_single (n+k)]
  .rw[coeff_C_mul_X_pow];simp
  .intro i _ UA
   rw[coeff_C_mul_X_pow]
   split_ifs with h
   .by_cases hik:k<=i
    .omega
    .have hch:Nat.choose i k=0:=Nat.choose_eq_zero_of_lt (by omega)
     simp[hch]
   .rfl
  .intro hnot;exact absurd AEr hnot
 .have hp0:p.coeff (n+k)=0:=by simpa [mem_support_iff] using AEr
  rw[hp0,mul_zero]
  apply Finset.sum_eq_zero
  intro i hi
  rw[coeff_C_mul_X_pow]
  split_ifs with h
  .by_cases hik:k<=i
   .have heq:i=n+k:=by omega
    subst heq;exact absurd hi AEr
   .have hch:Nat.choose i k=0:=Nat.choose_eq_zero_of_lt (by omega)
    simp[hch]
  .rfl
lemma M1T (p:E[X]):CHN 1 p=p.derivative:=by
 ext n;simp[F9S,coeff_derivative,Nat.choose_one_right,mul_comm]
lemma HTb (k:ℕ) (p q:E[X]):CHN k (p+q)=CHN k p+CHN k q:=by
 ext n;simp[F9S,mul_add]
end Char2Hasse
inductive MtC where
 | out | k0 | k1U | k2noU | k2U | k2U_mL | k2U_mb | k3U | k3U_mL | k3U_mb
 deriving DecidableEq
namespace MtC
end MtC
section Char2HasseExt
variable {E:Type*} [Field E] [CharP E 2]
lemma SLL (p q:E[X]):
  CHN 2 (p*q)=CHN 2 p*q+p.derivative*q.derivative+p*CHN 2 q:=by
 induction p using Polynomial.induction_on' with
 | add p1 p2 hp1 hp2=>
   simp only[add_mul,HTb,derivative_add,hp1,hp2];ring
 | monomial a ca=>
   induction q using Polynomial.induction_on' with
   | add q1 q2 hq1 hq2=>
     simp only[mul_add,HTb,derivative_add,hq1,hq2];ring
   | monomial b cb=>
     ext n
     rw[monomial_mul_monomial,F9S,coeff_add,coeff_add,coeff_monomial]
     have K8:∀ (k d:ℕ) (c:E),
       CHN k (monomial d c)=monomial (d-k) ((Nat.choose d k:E)*c):=by
      intro k d c;ext m
      rw[F9S,coeff_monomial,coeff_monomial]
      by_cases hkd:k<=d
      .by_cases h:m=d-k
       .subst h;rw[Nat.sub_add_cancel hkd];simp[mul_comm]
       .have:m+k≠d:=by omega
        simp[Ne.symm h,Ne.symm this]
      .have hch:Nat.choose d k=0:=Nat.choose_eq_zero_of_lt (by omega)
       have:m+k≠d:=by omega
       simp[hch,Ne.symm this]
     rw[K8 2 a ca,K8 2 b cb,<-M1T,<-M1T,
      K8 1 a ca,K8 1 b cb,monomial_mul_monomial,monomial_mul_monomial,
      monomial_mul_monomial,coeff_monomial,coeff_monomial,coeff_monomial]
     simp only[Finsupp.single_apply]
     by_cases hnab:a+b=n+2
     .have O0:Nat.choose (a+b) 2=Nat.choose a 2+a*b+Nat.choose b 2:=by
       rw[Nat.choose_two_right,Nat.choose_two_right,Nat.choose_two_right]
       have L6:∀ m:ℕ,2∣m*(m-1):=fun m=>by
        cases m with
        | zero=>simp
        | succ k=>
          simp only[Nat.add_sub_cancel]
          rw[mul_comm];exact even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
       obtain ⟨u,hu⟩:=L6 a
       obtain ⟨v,hv⟩:=L6 b
       obtain ⟨w,hw⟩:=L6 (a+b)
       have ASi:2*w=2*u+2*(a*b)+2*v:=by
        rw[<-hu,<-hv,<-hw];cases a<;>cases b<;>simp<;>ring
       rw[hu,hv,hw,Nat.mul_div_right _ (by norm_num),Nat.mul_div_right _ (by norm_num),
        Nat.mul_div_right _ (by norm_num)]
       omega
      have BHC:((Nat.choose (a+b) 2:ℕ):E)=
        (Nat.choose a 2:E)+(a:E)*(b:E)+(Nat.choose b 2:E):=by
       rw[O0];push_cast;ring
      rw[<-hnab,BHC];simp only[↓reduceIte]
      have hA:(if a-2+b=n then (Nat.choose a 2:E)*ca*cb else 0)=
        (Nat.choose a 2:E)*ca*cb:=by
       by_cases ha2:2<=a
       .simp[show a-2+b=n by omega]
       .have:Nat.choose a 2=0:=Nat.choose_eq_zero_of_lt (by omega)
        simp[this]
      have hB:(if a-1+(b-1)=n then (Nat.choose a 1:E)*ca*((Nat.choose b 1:E)*cb) else 0)=
        (a:E)*(b:E)*(ca*cb):=by
       by_cases hab1:1<=a/\1<=b
       .simp only[show a-1+(b-1)=n by omega,↓reduceIte,Nat.choose_one_right];ring
       .rcases not_and_or.mp hab1 with ha0 | hb0
        .have ha':a=0:=by omega
         subst ha';simp
        .have hb':b=0:=by omega
         subst hb';simp
      have hC:(if a+(b-2)=n then ca*((Nat.choose b 2:E)*cb) else 0)=
        (Nat.choose b 2:E)*(ca*cb):=by
       by_cases hb2:2<=b
       .simp only[show a+(b-2)=n by omega,↓reduceIte];ring
       .have:Nat.choose b 2=0:=Nat.choose_eq_zero_of_lt (by omega)
        simp[this]
      rw[hA,hB,hC];ring
     .simp only[hnab,↓reduceIte,mul_zero]
      have hA:(if a-2+b=n then (Nat.choose a 2:E)*ca*cb else 0)=0:=by
       by_cases ha2:2<=a
       .simp[show a-2+b≠n by omega]
       .have:Nat.choose a 2=0:=Nat.choose_eq_zero_of_lt (by omega);simp[this]
      have hB:(if a-1+(b-1)=n then (Nat.choose a 1:E)*ca*((Nat.choose b 1:E)*cb) else 0)=0:=by
       by_cases hab1:1<=a/\1<=b
       .simp[show a-1+(b-1)≠n by omega]
       .rcases not_and_or.mp hab1 with ha0 | hb0
        .have ha':a=0:=by omega
         subst ha';simp
        .have hb':b=0:=by omega
         subst hb';simp
      have hC:(if a+(b-2)=n then ca*((Nat.choose b 2:E)*cb) else 0)=0:=by
       by_cases hb2:2<=b
       .simp[show a+(b-2)≠n by omega]
       .have:Nat.choose b 2=0:=Nat.choose_eq_zero_of_lt (by omega);simp[this]
      rw[hA,hB,hC,add_zero,add_zero]
lemma Jje (p:E[X]):p+p=0:=by
 ext n;simp[CharTwo.add_self_eq_zero]
lemma ur4 (p:E[X]):(p ^ 2).derivative=0:=by
 rw[sq,derivative_mul,mul_comm p.derivative p,Jje]
lemma Rnl (p:E[X]):(p ^ 4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by rfl,pow_mul,ur4]
lemma Rmu (p:E[X]):CHN 2 (p ^ 2)=p.derivative ^ 2:=by
 rw[sq,SLL]
 calc
  CHN 2 p*p+p.derivative*p.derivative+p*CHN 2 p
   =(p*CHN 2 p+p*CHN 2 p)+p.derivative ^ 2:=by ring
  _=p.derivative ^ 2:=by rw[Jje,zero_add]
lemma Rnm (p:E[X]):CHN 2 (p ^ 4)=0:=by
 rw[show (4:ℕ)=2*2 by rfl,pow_mul,Rmu,ur4,zero_pow (by norm_num)]
lemma Rnk (p q:E[X]):(p+q) ^ 4=p ^ 4+q ^ 4:=by
 have h2:∀ a b:E[X],(a+b) ^ 2=a ^ 2+b ^ 2:=fun a b=>by
  calc
   (a+b) ^ 2=a ^ 2+(a*b+a*b)+b ^ 2:=by ring
   _=a ^ 2+b ^ 2:=by rw[Jje,add_zero]
 rw[show (4:ℕ)=2*2 by rfl,pow_mul,h2,h2,<-pow_mul,<-pow_mul]
end Char2HasseExt
end uAYI
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uu7
open ubl
open ubx (A)
open Polynomial ubi ubw umb
open ucn udo u3W uAYI ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
lemma SCQ (tail:Fld[X]) (L7:∀ n,tail.coeff n≠0->4∣n):
  ∃ L:Fld[X],L^4=tail:=by
 let LC:Fld->Fld:=fun a=>(Dzn Fld).symm ((Dzn Fld).symm a)
 have P5:∀ a:Fld,(LC a)^4=a:=fun a=>by
  dsimp[LC]
  rw[show (4:ℕ)=2*2 by rfl,pow_mul,G2c,G2c]
 let L:Fld[X]:=∑ k∈Finset.range (tail.natDegree/4+1),monomial k (LC (tail.coeff (4*k)))
 refine ⟨L,?_⟩
 have Mx:∀ (s:Finset ℕ) (g:ℕ->Fld),
   (∑ k∈s,monomial k (g k))^4=∑ k∈s,monomial (4*k) ((g k)^4):=by
  intro s g
  induction s using Finset.induction_on with
  | empty=>simp only[Finset.sum_empty,zero_pow (by norm_num:4≠0)]
  | insert a s ha ih=>
    rw[Finset.sum_insert ha,Rnk,ih,Finset.sum_insert ha,monomial_pow,mul_comm a 4]
 dsimp only[L];rw[Mx]
 apply Polynomial.ext;intro n
 rw[udi]
 by_cases h4:4∣n
 .obtain ⟨q,rfl⟩:=h4
  by_cases hq:q<tail.natDegree/4+1
  .rw[Finset.sum_eq_single q]
   .rw[coeff_monomial,Finsupp.single_eq_same,P5]
   .intro k _ UA;rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
   .intro h;exact absurd (Finset.mem_range.mpr hq) h
  .rw[coeff_eq_zero_of_natDegree_lt (by omega)]
   apply Finset.sum_eq_zero;intro k hk
   have:=Finset.mem_range.mp hk
   rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
 .have h0:tail.coeff n=0:=by by_contra h;exact h4 (L7 n h)
  rw[h0]
  apply Finset.sum_eq_zero;intro k _
  rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
theorem FDW:
  ∃ (c0 c1:Fld) (L:Fld[X]),
   c0≠0/\
   LY=C c0*X+C c1*X^2+L^4/\
   LY.natDegree=N/\
   4*L.natDegree=N/\
   LY≠0/\
   LY.derivative=C c0/\
   CHN 2 LY=C c1/\
   (∀ i:Idx,LY.rootMultiplicity (BinaryIRSProfile.domain i)=1)/\
   (∀ a:AlgebraicClosure Fld,
    (LY.map (algebraMap Fld (AlgebraicClosure Fld))).eval a=0↔
     ∃ i:Idx,a=algebraMap Fld (AlgebraicClosure Fld) (BinaryIRSProfile.domain i)):=by
 obtain ⟨c0,c1,hc0,L7⟩:=OLn
 obtain ⟨L,hL4⟩:=SCQ (LY-C c0*X-C c1*X^2) L7
 have L5:LY=C c0*X+C c1*X^2+L^4:=by
  rw[hL4];ring
 have Mo:LY.Monic:=by
  unfold LY;exact Polynomial.monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have Lg:LY≠0:=Mo.ne_zero
 have Kj:LY.natDegree=N:=by
  unfold LY
  rw[natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)]
  simp only[natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
   BinaryIRSProfile.card_index]
  rfl
 have N2:4*L.natDegree=N:=by
  have Cle:(C c0*X+C c1*X^2:Fld[X]).natDegree<=2:=
   (natDegree_add_le _ _).trans (max_le (((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega))
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)))
  have N0:(LY-C c0*X-C c1*X^2).natDegree=N:=by
   have P9:2<N:=by norm_num[N]
   have Ahi:LY-C c0*X-C c1*X^2=LY-(C c0*X+C c1*X^2):=by ring
   rw[Ahi,sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_neg,Kj];omega),Kj]
  rw[<-natDegree_pow,hL4,N0]
 have hd1:LY.derivative=C c0:=by
  rw[L5,derivative_add,derivative_add,derivative_mul,derivative_C,zero_mul,zero_add,
   derivative_X,mul_one,derivative_mul,derivative_C,zero_mul,zero_add,
   ur4,mul_zero,add_zero,Rnl,add_zero]
 have hd2:CHN 2 LY=C c1:=by
  rw[L5,HTb,HTb,Rnm,add_zero]
  have h1:CHN 2 (C c0*X)=0:=by
   apply Polynomial.ext;intro n;rw[F9S,coeff_C_mul,coeff_X,if_neg (by omega),mul_zero,mul_zero,coeff_zero]
  have h2:CHN 2 (C c1*X^2)=C c1:=by
   apply Polynomial.ext;intro n;rw[F9S,coeff_C_mul,coeff_X_pow,coeff_C]
   cases n with
   | zero=>simp only[zero_add,↓reduceIte,mul_one,one_mul,Nat.choose_self,Nat.cast_one]
   | succ m=>simp only[show m+1+2≠2 by omega,↓reduceIte,mul_zero,zero_mul,Nat.succ_ne_zero]
  rw[h1,h2,zero_add]
 have N5:∀ i:Idx,LY.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
  intro i
  have C1O:LY=(X-C (BinaryIRSProfile.domain i))*
    ∏ j∈Finset.univ.erase i,(X-C (BinaryIRSProfile.domain j)):=by
   unfold LY;exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have Mp:(∏ j∈Finset.univ.erase i,(X-C (BinaryIRSProfile.domain j))).eval
    (BinaryIRSProfile.domain i)≠0:=by
   rw[eval_prod];apply Finset.prod_ne_zero_iff.mpr;intro j hj
   rw[eval_sub,eval_X,eval_C,sub_ne_zero]
   intro heq;exact (Finset.mem_erase.mp hj).1 (BinaryIRSProfile.domain.injective heq).symm
  have LP:(∏ j∈Finset.univ.erase i,(X-C (BinaryIRSProfile.domain j))).rootMultiplicity
    (BinaryIRSProfile.domain i)=0:=
   rootMultiplicity_eq_zero_iff.mpr (fun hr=>absurd hr Mp)
  generalize ∏ j∈Finset.univ.erase i,(X-C (BinaryIRSProfile.domain j))=ADd at C1O LP
  have Ie2:(X-C (BinaryIRSProfile.domain i))*ADd≠0:=C1O ▸ Lg
  rw[C1O,rootMultiplicity_mul Ie2,rootMultiplicity_X_sub_C,if_pos rfl,LP,add_zero]
 have Mr:∀ a:AlgebraicClosure Fld,
   (LY.map (algebraMap Fld (AlgebraicClosure Fld))).eval a=0↔
    ∃ i:Idx,a=algebraMap Fld (AlgebraicClosure Fld) (BinaryIRSProfile.domain i):=by
  intro a
  unfold LY
  rw[Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff]
  simp[sub_eq_zero]
 exact ⟨c0,c1,L,hc0,L5,Kj,N2,Lg,hd1,hd2,N5,Mr⟩
end uu7
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024
namespace ProximityPrize.SubmissionBinaryLower
namespace u1R
open ubl
open ubx (A)
open Polynomial ubi ubw umb
open ucn udo u3W uAYI ubY uu7
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
structure usi {D:Mt} (S:Ra D) where
 p1:Fld[X]
 q1:Fld[X]
 K1:Fld[X]
 AlU:Fld[X]
 P1s:Fld[X]
 C1s:Fld[X]
 B1s:Fld[X]
 CM8:Fld[X]
 M0s:Fld[X]
 g2t:Fld[X]
 R1:Fld[X]
 Dnx:S.p=S.D2*p1
 EYV:S.q=S.D2*q1
 GYc:p1≠0
 Ib6:IsCoprime p1 q1
 Ib3:IsCoprime S.D2 q1
 Cxy:K1≠0
 EqS:AlU≠0
 DeO:D.Pj 1=K1*P1s
 DSu:D.Cj 1=K1*C1s
 C9f:D.Bj 1=K1*B1s
 IdK:∀ d:Fld[X],d∣P1s→d∣C1s→d∣B1s->IsUnit d
 EG2:S.M21=S.D2^2*p1^4*K1*AlU
 EW0:S.M10=q1^2*K1*AlU
 GU3:S.M20=AlU*CM8
 Oni:M0s=CM8+S.D2*p1^2*q1*K1
 HW9:M0s≠0
 Onl:g2t=C1s.comp (X^2)+X*B1s.comp (X^2)
 GWe:D.gj 1=K1.comp (X^2)*g2t
 GWV:S.Q2=(AlU*M0s)^2
 HZ6:S.R=S.D1*R1
 LXL:R1^2=q1.comp (X^2)
 GYf:D.Cj 2*B1s+C1s*D.Bj 2=S.p*(S.D2^2*p1^4*AlU)
 Ie1:S.D2.comp (X^2)^2*p1.comp (X^2)^4*D.gj 0+
   CM8.comp (X^2)*g2t+q1.comp (X^2)^2*D.gj 2=0
 GWT:S.H1=S.D1^4*M0s.comp (X^2)*g2t
 GWf:g2t≠0
 GYV:D.gj 1≠0
 IdF:D.APd=S.D1^4*AlU.comp (X^2)^4*M0s.comp (X^2)^5*g2t
 LFy:S.D1∣g2t
 LHR:(g2t*D.gj 2).derivative=S.D1^6*p1.comp (X^2)^5*AlU.comp (X^2)
 LIl:∀ y0:Fld,
   let K2:=S.p.comp (X^2)*C y0+S.R
   let K3:=S.D1*p1.comp (X^2)*C y0+R1
   M0s.comp (X^2)*g2t+
    S.D1^4*p1.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
    p1.comp (X^2)^2*K2^2*D.gj 1=D.gj 2*K3^4
 LFz:∀ y0:Fld,
   S.c*(q1+C (y0^2)*S.D2*p1^2)^2*AlU=
    D.AlS y0 0*B1s+(P1s+C y0*B1s)*D.Bsh y0 0
noncomputable def GAB {D:Mt} (S:Ra D)
  (hP0:S.P0=0) (EzV:S.M21≠0):usi S:=by
 let p1:Fld[X]:=S.p/S.D2
 let q1:Fld[X]:=S.q/S.D2
 have Dnx:S.p=S.D2*p1:=(EuclideanDomain.mul_div_cancel' S.uzu S.Msu).symm
 have EYV:S.q=S.D2*q1:=(EuclideanDomain.mul_div_cancel' S.uzu S.H9g).symm
 have GYc:p1≠0:=by intro h0;rw[h0,mul_zero] at Dnx;exact S.hp Dnx
 have Ib6:IsCoprime p1 q1:=by
  have CAi:=EuclideanDomain.gcd_eq_gcd_ab S.p S.q
  refine ⟨EuclideanDomain.gcdA S.p S.q,EuclideanDomain.gcdB S.p S.q,?_⟩
  apply mul_left_cancel₀ S.uzu
  calc
   S.D2*(EuclideanDomain.gcdA S.p S.q*p1+EuclideanDomain.gcdB S.p S.q*q1)
    =(S.D2*p1)*EuclideanDomain.gcdA S.p S.q+(S.D2*q1)*EuclideanDomain.gcdB S.p S.q:=by ring
   _=S.p*EuclideanDomain.gcdA S.p S.q+S.q*EuclideanDomain.gcdB S.p S.q:=by rw[<-Dnx,<-EYV]
   _=S.D2:=CAi.symm
   _=S.D2*1:=(mul_one S.D2).symm
 have Ib3:IsCoprime S.D2 q1:=S.RgJ
 have LL:IsCoprime (S.D2^2*p1^4) (q1^2):=
  (Ib3.pow_left.mul_left Ib6.pow_left).pow_right
 have Lq:S.D2^2*p1^4*S.M10=q1^2*S.M21:=by
  have h:=hP0;unfold Ra.P0 at h
  have AyQ:=congrArg (·+S.q^2*S.M21) h
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add,Dnx,EYV] at AyQ
  apply mul_left_cancel₀ (pow_ne_zero 2 S.uzu)
  calc
   S.D2^2*(S.D2^2*p1^4*S.M10)=(S.D2*p1)^4*S.M10:=by ring
   _=(S.D2*q1)^2*S.M21:=AyQ
   _=S.D2^2*(q1^2*S.M21):=by ring
 have M8:∃ K:Fld[X],S.M21=S.D2^2*p1^4*K:=
  LL.dvd_of_dvd_mul_left ⟨S.M10,Lq.symm⟩
 let K:Fld[X]:=Classical.choose M8
 have K6:S.M21=S.D2^2*p1^4*K:=Classical.choose_spec M8
 have Nn:K≠0:=by intro h0;rw[h0,mul_zero] at K6;exact EzV K6
 have Lw:S.M10=q1^2*K:=by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 S.uzu) (pow_ne_zero 4 GYc))
  rw[Lq,K6];ring
 let K1:Fld[X]:=EuclideanDomain.gcd (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))
 have K5:K1=EuclideanDomain.gcd (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1)):=rfl
 have Cxy:K1≠0:=by
  intro h0;rw[K5] at h0
  have h1:=EuclideanDomain.gcd_eq_zero_iff.mp h0
  have h2:=EuclideanDomain.gcd_eq_zero_iff.mp h1.2
  have hm:=S.u2d;rw[h2.1,h2.2,mul_zero,zero_mul,add_zero] at hm
  exact mul_ne_zero S.hp EzV hm
 have Ls:K1∣D.Pj 1:=by rw[K5];exact EuclideanDomain.gcd_dvd_left (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))
 have Lo:K1∣D.Cj 1:=by rw[K5];exact (EuclideanDomain.gcd_dvd_right (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))).trans (EuclideanDomain.gcd_dvd_left (D.Cj 1) (D.Bj 1))
 have Ln:K1∣D.Bj 1:=by rw[K5];exact (EuclideanDomain.gcd_dvd_right (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))).trans (EuclideanDomain.gcd_dvd_right (D.Cj 1) (D.Bj 1))
 let P1s:=Classical.choose Ls
 let C1s:=Classical.choose Lo
 let B1s:=Classical.choose Ln
 have DeO:D.Pj 1=K1*P1s:=Classical.choose_spec Ls
 have DSu:D.Cj 1=K1*C1s:=Classical.choose_spec Lo
 have C9f:D.Bj 1=K1*B1s:=Classical.choose_spec Ln
 have IdK:∀ d:Fld[X],d∣P1s→d∣C1s→d∣B1s->IsUnit d:=by
  intro d h1 h2 h3
  have hd:K1*d∣K1:=by
   conv_rhs=>rw[K5]
   apply EuclideanDomain.dvd_gcd
   .rw[DeO];exact mul_dvd_mul_left K1 h1
   .apply EuclideanDomain.dvd_gcd
    .rw[DSu];exact mul_dvd_mul_left K1 h2
    .rw[C9f];exact mul_dvd_mul_left K1 h3
  rcases hd with ⟨u,hu⟩
  exact isUnit_iff_exists_inv.mpr ⟨u,mul_left_cancel₀ Cxy (by calc K1*(d*u)=K1*d*u:=by ring
   _=K1:=hu.symm
   _=K1*1:=(mul_one K1).symm)⟩
 have K9:∀ {a W:Fld[X]},a∣S.p*W→a∣S.c*W→a∣S.b*W→a∣W:=by
  intro a W h1 h2 h3
  by_cases ha:a=0
  .subst ha;simp at h1;exact ⟨0,by rw[mul_zero];exact h1.resolve_left S.hp⟩
  .obtain ⟨g,hg_eq⟩:∃ g:Fld[X],g=EuclideanDomain.gcd a W:=⟨_,rfl⟩
   have BML:g≠0:=fun h0=>ha (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
   rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left a W) with ⟨a',ha'⟩
   rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right a W) with ⟨W',hW'⟩
   have BHW:IsCoprime a' W':=by
    have CAi:g=a*EuclideanDomain.gcdA a W+W*EuclideanDomain.gcdB a W:=
     hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab a W)
    refine ⟨EuclideanDomain.gcdA a W,EuclideanDomain.gcdB a W,?_⟩
    apply mul_left_cancel₀ BML
    calc
     g*(EuclideanDomain.gcdA a W*a'+EuclideanDomain.gcdB a W*W')
      =(g*a')*EuclideanDomain.gcdA a W+(g*W')*EuclideanDomain.gcdB a W:=by ring
     _=a*EuclideanDomain.gcdA a W+W*EuclideanDomain.gcdB a W:=by rw[<-ha',<-hW']
     _=g:=CAi.symm
     _=g*1:=(mul_one g).symm
   have K4:∀ {y:Fld[X]},a∣y*W->a'∣y:=fun {y} hy=>by
    rcases hy with ⟨w,hw⟩
    exact BHW.dvd_of_dvd_mul_right ⟨w,mul_left_cancel₀ BML (by calc g*(y*W')=y*(g*W'):=by ring
     _=y*W:=by rw[<-hW']
     _=a*w:=hw
     _=g*(a'*w):=by rw[ha'];ring)⟩
   obtain ⟨u,hu'⟩:=S.BHW a' (K4 h1) (K4 h2) (K4 h3)
   refine ⟨(u⁻¹:Fld[X]ˣ)*W',?_⟩
   calc
    W=g*W':=hW'
    _=g*(↑u*↑u⁻¹)*W':=by rw[Units.mul_inv,mul_one]
    _=(g*↑u)*(↑u⁻¹*W'):=by ring
    _=a*(↑u⁻¹*W'):=by rw[hu',<-ha']
 have Md:K1∣S.M21:=K9
  (by rw[S.u2d,DSu,C9f];exact ⟨D.Cj 2*B1s+C1s*D.Bj 2,by ring⟩)
  (by rw[S.IAj,DeO,C9f];exact ⟨D.Pj 2*B1s+P1s*D.Bj 2,by ring⟩)
  (by rw[S.H9x,DeO,DSu];exact ⟨D.Pj 2*C1s+P1s*D.Cj 2,by ring⟩)
 have Mc:K1∣S.M10:=K9
  (by rw[S.u5A,DSu,C9f];exact ⟨C1s*D.Bj 0+D.Cj 0*B1s,by ring⟩)
  (by rw[S.IAi,DeO,C9f];exact ⟨P1s*D.Bj 0+D.Pj 0*B1s,by ring⟩)
  (by rw[S.H9w,DeO,DSu];exact ⟨P1s*D.Cj 0+D.Pj 0*C1s,by ring⟩)
 have LR:K1∣K:=by
  rcases LL with ⟨u,v,huv⟩
  have h1:K1∣u*S.M21+v*S.M10:=dvd_add (dvd_mul_of_dvd_right Md u) (dvd_mul_of_dvd_right Mc v)
  rw[K6,Lw,show u*(S.D2^2*p1^4*K)+v*(q1^2*K)=
   (u*(S.D2^2*p1^4)+v*q1^2)*K by ring,huv,one_mul] at h1
  exact h1
 let AlU:=Classical.choose LR
 have K7:K=K1*AlU:=Classical.choose_spec LR
 have EqS:AlU≠0:=by intro h0;rw[h0,mul_zero] at K7;exact Nn K7
 have EG2:S.M21=S.D2^2*p1^4*K1*AlU:=by rw[K6,K7];ring
 have EW0:S.M10=q1^2*K1*AlU:=by rw[Lw,K7];ring
 have GYf:D.Cj 2*B1s+C1s*D.Bj 2=S.p*(S.D2^2*p1^4*AlU):=
  mul_left_cancel₀ Cxy (by calc K1*(D.Cj 2*B1s+C1s*D.Bj 2)=D.Cj 2*(K1*B1s)+(K1*C1s)*D.Bj 2:=by ring
   _=S.p*S.M21:=by rw[<-C9f,<-DSu,<-S.u2d]
   _=K1*(S.p*(S.D2^2*p1^4*AlU)):=by rw[EG2];ring)
 have N9:D.Pj 2*B1s+P1s*D.Bj 2=S.c*(S.D2^2*p1^4*AlU):=
  mul_left_cancel₀ Cxy (by calc K1*(D.Pj 2*B1s+P1s*D.Bj 2)=D.Pj 2*(K1*B1s)+(K1*P1s)*D.Bj 2:=by ring
   _=S.c*S.M21:=by rw[<-C9f,<-DeO,<-S.IAj]
   _=K1*(S.c*(S.D2^2*p1^4*AlU)):=by rw[EG2];ring)
 have N8:D.Pj 2*C1s+P1s*D.Cj 2=S.b*(S.D2^2*p1^4*AlU):=
  mul_left_cancel₀ Cxy (by calc K1*(D.Pj 2*C1s+P1s*D.Cj 2)=D.Pj 2*(K1*C1s)+(K1*P1s)*D.Cj 2:=by ring
   _=S.b*S.M21:=by rw[<-DSu,<-DeO,<-S.H9x]
   _=K1*(S.b*(S.D2^2*p1^4*AlU)):=by rw[EG2];ring)
 have Lx:C1s*D.Bj 0+D.Cj 0*B1s=S.p*(q1^2*AlU):=
  mul_left_cancel₀ Cxy (by calc K1*(C1s*D.Bj 0+D.Cj 0*B1s)=(K1*C1s)*D.Bj 0+D.Cj 0*(K1*B1s):=by ring
   _=S.p*S.M10:=by rw[<-C9f,<-DSu,<-S.u5A]
   _=K1*(S.p*(q1^2*AlU)):=by rw[EW0];ring)
 have N7:P1s*D.Bj 0+D.Pj 0*B1s=S.c*(q1^2*AlU):=
  mul_left_cancel₀ Cxy (by calc K1*(P1s*D.Bj 0+D.Pj 0*B1s)=(K1*P1s)*D.Bj 0+D.Pj 0*(K1*B1s):=by ring
   _=S.c*S.M10:=by rw[<-C9f,<-DeO,<-S.IAi]
   _=K1*(S.c*(q1^2*AlU)):=by rw[EW0];ring)
 have N6:P1s*D.Cj 0+D.Pj 0*C1s=S.b*(q1^2*AlU):=
  mul_left_cancel₀ Cxy (by calc K1*(P1s*D.Cj 0+D.Pj 0*C1s)=(K1*P1s)*D.Cj 0+D.Pj 0*(K1*C1s):=by ring
   _=S.b*S.M10:=by rw[<-DSu,<-DeO,<-S.H9w]
   _=K1*(S.b*(q1^2*AlU)):=by rw[EW0];ring)
 have M5:S.p*P1s+S.c*C1s+S.b*B1s=0:=
  mul_left_cancel₀ Cxy (by calc K1*(S.p*P1s+S.c*C1s+S.b*B1s)
    =S.p*(K1*P1s)+S.c*(K1*C1s)+S.b*(K1*B1s):=by ring
   _=0:=by rw[<-DeO,<-DSu,<-C9f];exact S.EeH 1
   _=K1*0:=(mul_zero K1).symm)
 have LI:AlU∣S.M20:=by
  have hC:AlU∣C1s*S.M20:=by
   refine ⟨D.Cj 2*q1^2+D.Cj 0*(S.D2^2*p1^4),mul_left_cancel₀ S.hp ?_⟩
   have hz:=CharTwo.add_self_eq_zero (D.Cj 2*D.Cj 0*B1s)
   calc
    S.p*(C1s*S.M20)=C1s*(S.p*S.M20):=by ring
    _=C1s*(D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2):=by rw[S.u5B]
    _=D.Cj 2*(C1s*D.Bj 0+D.Cj 0*B1s)+D.Cj 0*(D.Cj 2*B1s+C1s*D.Bj 2):=by linear_combination -hz
    _=S.p*(AlU*(D.Cj 2*q1^2+D.Cj 0*(S.D2^2*p1^4))):=by rw[Lx,GYf];ring
  have hB:AlU∣B1s*S.M20:=by
   refine ⟨D.Bj 2*q1^2+D.Bj 0*(S.D2^2*p1^4),mul_left_cancel₀ S.hp ?_⟩
   have hz:=CharTwo.add_self_eq_zero (C1s*D.Bj 2*D.Bj 0)
   calc
    S.p*(B1s*S.M20)=B1s*(S.p*S.M20):=by ring
    _=B1s*(D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2):=by rw[S.u5B]
    _=D.Bj 0*(D.Cj 2*B1s+C1s*D.Bj 2)+D.Bj 2*(C1s*D.Bj 0+D.Cj 0*B1s):=by linear_combination -hz
    _=S.p*(AlU*(D.Bj 2*q1^2+D.Bj 0*(S.D2^2*p1^4))):=by rw[Lx,GYf];ring
  have hP:AlU∣P1s*S.M20:=by
   apply K9
   .have P8:S.p*P1s=S.c*C1s+S.b*B1s:=by
     have AyQ:=congrArg (·+(S.c*C1s+S.b*B1s)) M5
     have hz:=CharTwo.add_self_eq_zero (S.c*C1s+S.b*B1s)
     linear_combination AyQ-hz
    rw[<-mul_assoc,P8,add_mul,mul_assoc,mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right hC S.c) (dvd_mul_of_dvd_right hB S.b)
   .refine ⟨S.c*(D.Pj 2*q1^2+D.Pj 0*(S.D2^2*p1^4)),?_⟩
    have hz:=CharTwo.add_self_eq_zero (D.Pj 2*D.Pj 0*B1s)
    calc
     S.c*(P1s*S.M20)=P1s*(S.c*S.M20):=by ring
     _=P1s*(D.Pj 2*D.Bj 0+D.Pj 0*D.Bj 2):=by rw[S.JjP]
     _=D.Pj 2*(P1s*D.Bj 0+D.Pj 0*B1s)+D.Pj 0*(D.Pj 2*B1s+P1s*D.Bj 2):=by linear_combination -hz
     _=AlU*(S.c*(D.Pj 2*q1^2+D.Pj 0*(S.D2^2*p1^4))):=by rw[N7,N9];ring
   .refine ⟨S.b*(D.Pj 2*q1^2+D.Pj 0*(S.D2^2*p1^4)),?_⟩
    have hz:=CharTwo.add_self_eq_zero (D.Pj 2*D.Pj 0*C1s)
    calc
     S.b*(P1s*S.M20)=P1s*(S.b*S.M20):=by ring
     _=P1s*(D.Pj 2*D.Cj 0+D.Pj 0*D.Cj 2):=by rw[S.JjC]
     _=D.Pj 2*(P1s*D.Cj 0+D.Pj 0*C1s)+D.Pj 0*(D.Pj 2*C1s+P1s*D.Cj 2):=by linear_combination -hz
     _=AlU*(S.b*(D.Pj 2*q1^2+D.Pj 0*(S.D2^2*p1^4))):=by rw[N6,N8];ring
  obtain ⟨g,hg_eq⟩:∃ g:Fld[X],g=EuclideanDomain.gcd AlU S.M20:=⟨_,rfl⟩
  have BML:g≠0:=fun h0=>EqS (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left AlU S.M20) with ⟨L',hL'⟩
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right AlU S.M20) with ⟨M',hM'⟩
  have BHW:IsCoprime L' M':=by
   have CAi:g=AlU*EuclideanDomain.gcdA AlU S.M20+S.M20*EuclideanDomain.gcdB AlU S.M20:=
    hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab AlU S.M20)
   refine ⟨EuclideanDomain.gcdA AlU S.M20,EuclideanDomain.gcdB AlU S.M20,?_⟩
   apply mul_left_cancel₀ BML
   calc
    g*(EuclideanDomain.gcdA AlU S.M20*L'+EuclideanDomain.gcdB AlU S.M20*M')
     =(g*L')*EuclideanDomain.gcdA AlU S.M20+(g*M')*EuclideanDomain.gcdB AlU S.M20:=by ring
    _=AlU*EuclideanDomain.gcdA AlU S.M20+S.M20*EuclideanDomain.gcdB AlU S.M20:=by rw[<-hL',<-hM']
    _=g:=CAi.symm
    _=g*1:=(mul_one g).symm
  have K4:∀ {y:Fld[X]},AlU∣y*S.M20->L'∣y:=fun {y} hy=>by
   rcases hy with ⟨w,hw⟩
   exact BHW.dvd_of_dvd_mul_right ⟨w,mul_left_cancel₀ BML (by calc g*(y*M')=y*(g*M'):=by ring
    _=y*S.M20:=by rw[<-hM']
    _=AlU*w:=hw
    _=g*(L'*w):=by rw[hL'];ring)⟩
  obtain ⟨u,hu⟩:=IdK L' (K4 hP) (K4 hC) (K4 hB)
  refine ⟨(u⁻¹:Fld[X]ˣ)*M',?_⟩
  calc
   S.M20=g*M':=hM'
   _=g*(↑u*↑u⁻¹)*M':=by rw[Units.mul_inv,mul_one]
   _=(g*↑u)*(↑u⁻¹*M'):=by ring
   _=AlU*(↑u⁻¹*M'):=by rw[hu,<-hL']
 let CM8:=Classical.choose LI
 have GU3:S.M20=AlU*CM8:=Classical.choose_spec LI
 let M0s:Fld[X]:=CM8+S.D2*p1^2*q1*K1
 let g2t:Fld[X]:=C1s.comp (X^2)+X*B1s.comp (X^2)
 have GWe:D.gj 1=K1.comp (X^2)*g2t:=by
  unfold Mt.gj;dsimp[g2t];rw[DSu,C9f,mul_comp,mul_comp];ring
 have GWV:S.Q2=(AlU*M0s)^2:=by
  unfold Ra.Q2;dsimp[M0s];rw[GU3,EG2,EW0]
  have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
  calc
   (AlU*CM8)^2+S.D2^2*p1^4*K1*AlU*(q1^2*K1*AlU)
    =(AlU*CM8)^2+2*(AlU*CM8)*(AlU*(S.D2*p1^2*q1*K1))+
      (AlU*(S.D2*p1^2*q1*K1))^2:=by rw[h2];ring
   _=(AlU*(CM8+S.D2*p1^2*q1*K1))^2:=by ring
 have HW9:M0s≠0:=by
  intro h0;apply S.ut9;rw[GWV,h0,mul_zero,zero_pow (by norm_num)]
 let R1:Fld[X]:=Classical.choose S.JiK
 have HZ6:S.R=S.D1*R1:=Classical.choose_spec S.JiK
 have LXL:R1^2=q1.comp (X^2):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 S.G06)
  calc
   S.D1^2*R1^2=(S.D1*R1)^2:=by ring
   _=S.R^2:=by rw[<-HZ6]
   _=S.q.comp (X^2):=S.GAT.symm
   _=S.D2.comp (X^2)*q1.comp (X^2):=by rw[EYV,mul_comp]
   _=S.D1^2*q1.comp (X^2):=by rw[S.D2N]
 have Ie1:S.D2.comp (X^2)^2*p1.comp (X^2)^4*D.gj 0+
   CM8.comp (X^2)*g2t+q1.comp (X^2)^2*D.gj 2=0:=by
  have hC0:S.D2^2*p1^4*D.Cj 0+CM8*C1s+q1^2*D.Cj 2=0:=by
   apply mul_left_cancel₀ (mul_ne_zero S.hp (mul_ne_zero Cxy EqS))
   rw[mul_zero]
   have hz1:=CharTwo.add_self_eq_zero (D.Cj 2*D.Cj 0*D.Bj 1)
   have hz2:=CharTwo.add_self_eq_zero (D.Cj 1*D.Cj 0*D.Bj 2)
   have hz3:=CharTwo.add_self_eq_zero (D.Cj 2*D.Cj 1*D.Bj 0)
   calc
    S.p*(K1*AlU)*(S.D2^2*p1^4*D.Cj 0+CM8*C1s+q1^2*D.Cj 2)
     =(S.p*(S.D2^2*p1^4*K1*AlU))*D.Cj 0+
      (S.p*(AlU*CM8))*(K1*C1s)+(S.p*(q1^2*K1*AlU))*D.Cj 2:=by ring
    _=(S.p*S.M21)*D.Cj 0+(S.p*S.M20)*D.Cj 1+(S.p*S.M10)*D.Cj 2:=by
      rw[<-EG2,<-GU3,<-DSu,<-EW0]
    _=(D.Cj 2*D.Bj 1+D.Cj 1*D.Bj 2)*D.Cj 0+
      (D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2)*D.Cj 1+
      (D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1)*D.Cj 2:=by
      rw[S.u2d,S.u5B,S.u5A]
    _=0:=by linear_combination hz1+hz2+hz3
  have hB0:S.D2^2*p1^4*D.Bj 0+CM8*B1s+q1^2*D.Bj 2=0:=by
   apply mul_left_cancel₀ (mul_ne_zero S.hp (mul_ne_zero Cxy EqS))
   rw[mul_zero]
   have hz1:=CharTwo.add_self_eq_zero (D.Cj 2*D.Bj 1*D.Bj 0)
   have hz2:=CharTwo.add_self_eq_zero (D.Cj 1*D.Bj 2*D.Bj 0)
   have hz3:=CharTwo.add_self_eq_zero (D.Cj 0*D.Bj 2*D.Bj 1)
   calc
    S.p*(K1*AlU)*(S.D2^2*p1^4*D.Bj 0+CM8*B1s+q1^2*D.Bj 2)
     =(S.p*(S.D2^2*p1^4*K1*AlU))*D.Bj 0+
      (S.p*(AlU*CM8))*(K1*B1s)+(S.p*(q1^2*K1*AlU))*D.Bj 2:=by ring
    _=(S.p*S.M21)*D.Bj 0+(S.p*S.M20)*D.Bj 1+(S.p*S.M10)*D.Bj 2:=by
      rw[<-EG2,<-GU3,<-C9f,<-EW0]
    _=(D.Cj 2*D.Bj 1+D.Cj 1*D.Bj 2)*D.Bj 0+
      (D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2)*D.Bj 1+
      (D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1)*D.Bj 2:=by
      rw[S.u2d,S.u5B,S.u5A]
    _=0:=by linear_combination hz1+hz2+hz3
  have MT:=congrArg (fun f:Fld[X]=>f.comp (X^2)) hC0
  have MP:=congrArg (fun f:Fld[X]=>f.comp (X^2)) hB0
  simp only[add_comp,mul_comp,pow_comp,zero_comp] at MT MP
  unfold Mt.gj;dsimp[g2t]
  linear_combination MT+X*MP
 have GWT:S.H1=S.D1^4*M0s.comp (X^2)*g2t:=by
  unfold Ra.H1
  have L9:S.p.comp (X^2)=S.D1^2*p1.comp (X^2):=by
   rw[Dnx,mul_comp,<-S.D2N]
  have MN:S.R^2=S.D1^2*q1.comp (X^2):=by
   rw[<-S.GAT,EYV,mul_comp,<-S.D2N]
  have Nr:S.R^4=S.D1^4*q1.comp (X^2)^2:=by
   calc
    S.R^4=(S.R^2)^2:=by ring
    _=(S.D1^2*q1.comp (X^2))^2:=by rw[MN]
    _=S.D1^4*q1.comp (X^2)^2:=by ring
  have On:S.D1^4*p1.comp (X^2)^4*D.gj 0+q1.comp (X^2)^2*D.gj 2=
    CM8.comp (X^2)*g2t:=by
   have hpl:=Ie1
   rw[<-S.D2N] at hpl
   have AyQ:=congrArg (·+CM8.comp (X^2)*g2t) hpl
   have hz:=CharTwo.add_self_eq_zero (CM8.comp (X^2)*g2t)
   linear_combination AyQ-hz
  rw[L9,MN,Nr,GWe]
  dsimp[M0s];simp only[add_comp,mul_comp,pow_comp,<-S.D2N]
  calc
   (S.D1^2*p1.comp (X^2))^4*D.gj 0+
     (S.D1^2*p1.comp (X^2))^2*(S.D1^2*q1.comp (X^2))*(K1.comp (X^2)*g2t)+
     S.D1^4*q1.comp (X^2)^2*D.gj 2
    =S.D1^4*(S.D1^4*p1.comp (X^2)^4*D.gj 0+q1.comp (X^2)^2*D.gj 2)+
     S.D1^4*(S.D1^2*p1.comp (X^2)^2*q1.comp (X^2)*K1.comp (X^2))*g2t:=by ring
   _=S.D1^4*(CM8.comp (X^2)*g2t)+
     S.D1^4*(S.D1^2*p1.comp (X^2)^2*q1.comp (X^2)*K1.comp (X^2))*g2t:=by rw[On]
   _=S.D1^4*(CM8.comp (X^2)+S.D1^2*p1.comp (X^2)^2*q1.comp (X^2)*K1.comp (X^2))*g2t:=by ring
 have GWf:g2t≠0:=by intro h0;apply S.Rgp;rw[GWT,h0,mul_zero]
 have GYV:D.gj 1≠0:=by
  rw[GWe];exact mul_ne_zero (mt (uhb K1).mp Cxy) GWf
 have IdF:D.APd=S.D1^4*AlU.comp (X^2)^4*M0s.comp (X^2)^5*g2t:=by
  rw[S.H91,GWT,GWV,pow_comp,mul_comp];ring
 have LFy:S.D1∣g2t:=by
  have heq:S.c.comp (X^2)*g2t=
    S.p.comp (X^2)*P1s.comp (X^2)+S.R*B1s.comp (X^2):=by
   have hc:=congrArg (fun f:Fld[X]=>f.comp (X^2)) M5
   simp only[add_comp,mul_comp,zero_comp] at hc
   have AyQ:=congrArg (·+S.c.comp (X^2)*C1s.comp (X^2)) hc
   have hz:=CharTwo.add_self_eq_zero (S.c.comp (X^2)*C1s.comp (X^2))
   dsimp[g2t];unfold Ra.R
   linear_combination -AyQ+hz
  have hd:S.D1∣S.c.comp (X^2)*g2t:=by
   rw[heq];apply dvd_add
   .exact ⟨S.D1*p1.comp (X^2)*P1s.comp (X^2),by rw[Dnx,mul_comp,<-S.D2N];ring⟩
   .exact dvd_mul_of_dvd_left S.JiK _
  exact S.RgG.dvd_of_dvd_mul_left hd
 have LHR:(g2t*D.gj 2).derivative=S.D1^6*p1.comp (X^2)^5*AlU.comp (X^2):=by
  have Nt:g2t.derivative=B1s.comp (X^2):=by dsimp[g2t];exact Jlm C1s B1s
  have O2:(D.gj 2).derivative=(D.Bj 2).comp (X^2):=by
   unfold Mt.gj;exact Jlm (D.Cj 2) (D.Bj 2)
  rw[derivative_mul,Nt,O2]
  have hz:=CharTwo.add_self_eq_zero (X*B1s.comp (X^2)*(D.Bj 2).comp (X^2))
  have hc:=congrArg (fun f:Fld[X]=>f.comp (X^2)) GYf
  simp only[add_comp,mul_comp,pow_comp] at hc
  rw[Dnx,mul_comp,<-S.D2N] at hc
  calc
   B1s.comp (X^2)*D.gj 2+g2t*(D.Bj 2).comp (X^2)
    =(D.Cj 2).comp (X^2)*B1s.comp (X^2)+C1s.comp (X^2)*(D.Bj 2).comp (X^2):=by
     unfold Mt.gj;dsimp[g2t];linear_combination hz
   _=S.D1^2*p1.comp (X^2)*((S.D1^2)^2*p1.comp (X^2)^4*AlU.comp (X^2)):=hc
   _=S.D1^6*p1.comp (X^2)^5*AlU.comp (X^2):=by ring
 have LIl:∀ y0:Fld,
   let K2:=S.p.comp (X^2)*C y0+S.R
   let K3:=S.D1*p1.comp (X^2)*C y0+R1
   M0s.comp (X^2)*g2t+
    S.D1^4*p1.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
    p1.comp (X^2)^2*K2^2*D.gj 1=D.gj 2*K3^4:=by
  intro y0 K2 K3
  have MM:K2=S.D1*K3:=by
   dsimp[K2,K3];rw[Dnx,mul_comp,<-S.D2N,HZ6];ring
  have N1:S.H1=
    S.p.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
    S.p.comp (X^2)^2*K2^2*D.gj 1+K2^4*D.gj 2:=by
   have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
   have hR:S.R=K2+S.p.comp (X^2)*C y0:=by
    dsimp[K2];rw[add_assoc,add_comm S.R,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
   have MZ:S.R^2=K2^2+S.p.comp (X^2)^2*C (y0^2):=by
    rw[hR];calc (K2+S.p.comp (X^2)*C y0)^2
      =K2^2+2*K2*(S.p.comp (X^2)*C y0)+S.p.comp (X^2)^2*C y0^2:=by ring
     _=K2^2+S.p.comp (X^2)^2*C (y0^2):=by rw[h2,<-map_pow];ring
   have P7:S.R^4=K2^4+S.p.comp (X^2)^4*C (y0^4):=by
    calc
     S.R^4=(S.R^2)^2:=by ring
     _=(K2^2+S.p.comp (X^2)^2*C (y0^2))^2:=by rw[MZ]
     _=K2^4+2*K2^2*(S.p.comp (X^2)^2*C (y0^2))+
        S.p.comp (X^2)^4*C (y0^2)^2:=by ring
     _=K2^4+S.p.comp (X^2)^4*C (y0^4):=by
        rw[h2,<-map_pow,show (y0^2)^2=y0^4 by ring];ring
   unfold Ra.H1;rw[MZ,P7];ring
  have hEq:=GWT.symm.trans N1
  have AyQ:=congrArg (·+(S.p.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
    S.p.comp (X^2)^2*K2^2*D.gj 1)) hEq
  have hz:=CharTwo.add_self_eq_zero
   (S.p.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
    S.p.comp (X^2)^2*K2^2*D.gj 1)
  have L9:S.p.comp (X^2)=S.D1^2*p1.comp (X^2):=by
   rw[Dnx,mul_comp,<-S.D2N]
  apply mul_left_cancel₀ (pow_ne_zero 4 S.G06)
  rw[L9,MM] at AyQ hz
  rw[show ((S.D1^2*p1.comp (X^2))^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
   (S.D1^2*p1.comp (X^2))^2*(S.D1*K3)^2*D.gj 1+(S.D1*K3)^4*D.gj 2)+
   ((S.D1^2*p1.comp (X^2))^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
   (S.D1^2*p1.comp (X^2))^2*(S.D1*K3)^2*D.gj 1)=
   (((S.D1^2*p1.comp (X^2))^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
   (S.D1^2*p1.comp (X^2))^2*(S.D1*K3)^2*D.gj 1)+
   ((S.D1^2*p1.comp (X^2))^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2)+
   (S.D1^2*p1.comp (X^2))^2*(S.D1*K3)^2*D.gj 1))+(S.D1*K3)^4*D.gj 2 by ring,
   hz,zero_add] at AyQ
  rw[MM]
  linear_combination AyQ
 have LFz:∀ y0:Fld,
   S.c*(q1+C (y0^2)*S.D2*p1^2)^2*AlU=
    D.AlS y0 0*B1s+(P1s+C y0*B1s)*D.Bsh y0 0:=by
  intro y0
  have N4:S.CjB y0=(q1+C (y0^2)*S.D2*p1^2)^2*K1*AlU:=by
   unfold Ra.CjB;rw[EW0,EG2]
   have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
   have hsq:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[<-map_pow,show (y0^2)^2=y0^4 by ring]
   calc
    q1^2*K1*AlU+C (y0^4)*(S.D2^2*p1^4*K1*AlU)
     =(q1^2+2*q1*(C (y0^2)*S.D2*p1^2)+C (y0^2)^2*S.D2^2*p1^4)*K1*AlU:=by
      rw[h2,hsq];ring
    _=(q1+C (y0^2)*S.D2*p1^2)^2*K1*AlU:=by ring
  have EMu:=(S.JtV 0 y0).2.2.2.1
  rw[N4] at EMu
  have NL:D.AlS y0 1=K1*(P1s+C y0*B1s):=by
   simp only[Mt.AlS,Mt.Bsh,Fin.val_one];rw[DeO,C9f];ring
  have Nz:D.Bsh y0 1=K1*B1s:=by
   simp only[Mt.Bsh,Fin.val_one];exact C9f
  rw[NL,Nz] at EMu
  apply mul_left_cancel₀ Cxy
  linear_combination EMu
 exact {
  p1,q1,K1,AlU,P1s,C1s,B1s,CM8,M0s,g2t,R1,
  Dnx,EYV,GYc,Ib6,Ib3,
  Cxy,EqS,DeO,DSu,C9f,IdK,
  EG2,EW0,GU3,Oni:=rfl,HW9,
  Onl:=rfl,GWe,GWV,HZ6,LXL,
  GYf,Ie1,GWT,GWf,GYV,IdF,
  LFy,LHR,LIl,LFz
 }
namespace usi
variable {D:Mt} {S:Ra D} (K:usi S)
end usi
end
namespace usi
variable {D:Mt} {S:Ra D} (K:usi S)
section
lemma SRt:(D.gj 1).natDegree=2*K.K1.natDegree+K.g2t.natDegree:=by
 rw[K.GWe,natDegree_mul (mt (uhb K.K1).mp K.Cxy) K.GWf,ujX]
lemma SRp:
  D.APd.natDegree=4*S.D1.natDegree+8*K.AlU.natDegree+10*K.M0s.natDegree+K.g2t.natDegree:=by
 have L8:=mt (uhb K.AlU).mp K.EqS
 have M9:=mt (uhb K.M0s).mp K.HW9
 rw[K.IdF,
  natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 S.G06) (pow_ne_zero 4 L8)) (pow_ne_zero 5 M9)) K.GWf,
  natDegree_mul (mul_ne_zero (pow_ne_zero 4 S.G06) (pow_ne_zero 4 L8)) (pow_ne_zero 5 M9),
  natDegree_mul (pow_ne_zero 4 S.G06) (pow_ne_zero 4 L8),
  natDegree_pow,natDegree_pow,natDegree_pow,ujX,ujX]
 ring
end
end usi
namespace usi
variable {D:Mt} {S:Ra D} (K:usi S)
end usi
namespace usi
variable {D:Mt} {S:Ra D} (K:usi S)
end usi
namespace usi
variable {D:Mt} {S:Ra D} (K:usi S)
