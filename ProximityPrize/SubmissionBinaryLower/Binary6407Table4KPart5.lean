import Mathlib.FieldTheory.IsAlgClosed.Basic
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option linter.all false




set_option Elab.async false
section
set_option maxHeartbeats 800000
namespace ProximityPrize.SubmissionBinaryLower
namespace B6401Char2ODE
open Polynomial
section Char2Hasse
variable {E:Type*} [Field E] [CharP E 2]
noncomputable def hasse (k:ℕ) (p:E[X]):E[X] :=
 ∑ i∈p.support,C ((Nat.choose i k:E)*p.coeff i)*Polynomial.X ^ (i-k)
omit [CharP E 2] in
private lemma coeff_finset_sum_E {ι:Type*} (s:Finset ι) (f:ι → E[X]) (n:ℕ) :
  (∑ i∈s,f i).coeff n = ∑ i∈s,(f i).coeff n:=by
 simp
lemma coeff_hasse (k:ℕ) (p:E[X]) (n:ℕ) :
  (hasse k p).coeff n=(Nat.choose (n+k) k:E)*p.coeff (n+k):=by
 classical
 unfold hasse
 rw[coeff_finset_sum_E]
 by_cases hmem:n+k∈p.support
 ·rw[Finset.sum_eq_single (n+k)]
  ·rw[coeff_C_mul_X_pow]; simp
  ·intro i _ hne
   rw[coeff_C_mul_X_pow]
   split_ifs with h
   ·by_cases hik:k ≤ i
    ·omega
    ·have hch:Nat.choose i k=0:=Nat.choose_eq_zero_of_lt (by omega)
     simp[hch]
   ·rfl
  ·intro hnot; exact absurd hmem hnot
 ·have hp0:p.coeff (n+k)=0:=by simpa [mem_support_iff] using hmem
  rw[hp0,mul_zero]
  apply Finset.sum_eq_zero
  intro i hi
  rw[coeff_C_mul_X_pow]
  split_ifs with h
  ·by_cases hik:k ≤ i
   ·have heq:i=n+k:=by omega
    subst heq; exact absurd hi hmem
   ·have hch:Nat.choose i k=0:=Nat.choose_eq_zero_of_lt (by omega)
    simp[hch]
  ·rfl
lemma hasse_one_eq_derivative (p:E[X]):hasse 1 p=p.derivative:=by
 ext n; simp[coeff_hasse,coeff_derivative,Nat.choose_one_right,mul_comm]
lemma hasse_add (k:ℕ) (p q:E[X]):hasse k (p+q)=hasse k p+hasse k q:=by
 ext n; simp[coeff_hasse,mul_add]
end Char2Hasse
inductive Step15Pt where
 | out | k0 | k1U | k2noU | k2U | k2U_mL | k2U_mb | k3U | k3U_mL | k3U_mb
 deriving DecidableEq
namespace Step15Pt
end Step15Pt
section Char2HasseExt
variable {E:Type*} [Field E] [CharP E 2]
lemma hasse_two_mul (p q:E[X]) :
  hasse 2 (p*q)=hasse 2 p*q+p.derivative*q.derivative+p*hasse 2 q:=by
 induction p using Polynomial.induction_on' with
 | add p1 p2 hp1 hp2 =>
   simp only[add_mul,hasse_add,derivative_add,hp1,hp2]; ring
 | monomial a ca =>
   induction q using Polynomial.induction_on' with
   | add q1 q2 hq1 hq2 =>
     simp only[mul_add,hasse_add,derivative_add,hq1,hq2]; ring
   | monomial b cb =>
     ext n
     rw[monomial_mul_monomial,coeff_hasse,coeff_add,coeff_add,coeff_monomial]
     have hmon_h:∀ (k d:ℕ) (c:E),
       hasse k (monomial d c)=monomial (d-k) ((Nat.choose d k:E)*c):=by
      intro k d c; ext m
      rw[coeff_hasse,coeff_monomial,coeff_monomial]
      by_cases hkd:k≤d
      ·by_cases h:m=d-k
       ·subst h; rw[Nat.sub_add_cancel hkd]; simp[mul_comm]
       ·have:m+k≠d:=by omega
        simp[Ne.symm h,Ne.symm this]
      ·have hch:Nat.choose d k=0:=Nat.choose_eq_zero_of_lt (by omega)
       have:m+k≠d:=by omega
       simp[hch,Ne.symm this]
     rw[hmon_h 2 a ca,hmon_h 2 b cb,← hasse_one_eq_derivative,← hasse_one_eq_derivative,
      hmon_h 1 a ca,hmon_h 1 b cb,monomial_mul_monomial,monomial_mul_monomial,
      monomial_mul_monomial,coeff_monomial,coeff_monomial,coeff_monomial]
     simp only[Finsupp.single_apply]
     by_cases hnab:a+b=n+2
     ·have hch2:Nat.choose (a+b) 2=Nat.choose a 2+a*b+Nat.choose b 2:=by
       rw[Nat.choose_two_right,Nat.choose_two_right,Nat.choose_two_right]
       have h2dvd:∀ m:ℕ,2∣m*(m-1):=fun m => by
        cases m with
        | zero => simp
        | succ k =>
          simp only[Nat.add_sub_cancel]
          rw[mul_comm]; exact even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
       obtain ⟨u,hu⟩:=h2dvd a
       obtain ⟨v,hv⟩:=h2dvd b
       obtain ⟨w,hw⟩:=h2dvd (a+b)
       have hlin:2*w=2*u+2*(a*b)+2*v:=by
        rw[← hu,← hv,← hw]; cases a<;>cases b<;>simp<;>ring
       rw[hu,hv,hw,Nat.mul_div_right _ (by norm_num),Nat.mul_div_right _ (by norm_num),
        Nat.mul_div_right _ (by norm_num)]
       omega
      have hcast:((Nat.choose (a+b) 2:ℕ):E) =
        (Nat.choose a 2:E)+(a:E)*(b:E)+(Nat.choose b 2:E):=by
       rw[hch2]; push_cast; ring
      rw[← hnab,hcast]; simp only[↓reduceIte]
      have hA:(if a-2+b=n then (Nat.choose a 2:E)*ca*cb else 0) =
        (Nat.choose a 2:E)*ca*cb:=by
       by_cases ha2:2≤a
       ·simp[show a-2+b=n by omega]
       ·have:Nat.choose a 2=0:=Nat.choose_eq_zero_of_lt (by omega)
        simp[this]
      have hB:(if a-1+(b-1)=n then (Nat.choose a 1:E)*ca*((Nat.choose b 1:E)*cb) else 0) =
        (a:E)*(b:E)*(ca*cb):=by
       by_cases hab1:1≤a∧1≤b
       ·simp only[show a-1+(b-1)=n by omega, ↓reduceIte,Nat.choose_one_right]; ring
       ·rcases not_and_or.mp hab1 with ha0 | hb0
        ·have ha':a=0:=by omega
         subst ha'; simp
        ·have hb':b=0:=by omega
         subst hb'; simp
      have hC:(if a+(b-2)=n then ca*((Nat.choose b 2:E)*cb) else 0) =
        (Nat.choose b 2:E)*(ca*cb):=by
       by_cases hb2:2≤b
       ·simp only[show a+(b-2)=n by omega, ↓reduceIte]; ring
       ·have:Nat.choose b 2=0:=Nat.choose_eq_zero_of_lt (by omega)
        simp[this]
      rw[hA,hB,hC]; ring
     ·simp only[hnab, ↓reduceIte,mul_zero]
      have hA:(if a-2+b=n then (Nat.choose a 2:E)*ca*cb else 0)=0:=by
       by_cases ha2:2≤a
       ·simp[show a-2+b≠n by omega]
       ·have:Nat.choose a 2=0:=Nat.choose_eq_zero_of_lt (by omega); simp[this]
      have hB:(if a-1+(b-1)=n then (Nat.choose a 1:E)*ca*((Nat.choose b 1:E)*cb) else 0)=0:=by
       by_cases hab1:1≤a∧1≤b
       ·simp[show a-1+(b-1)≠n by omega]
       ·rcases not_and_or.mp hab1 with ha0 | hb0
        ·have ha':a=0:=by omega
         subst ha'; simp
        ·have hb':b=0:=by omega
         subst hb'; simp
      have hC:(if a+(b-2)=n then ca*((Nat.choose b 2:E)*cb) else 0)=0:=by
       by_cases hb2:2≤b
       ·simp[show a+(b-2)≠n by omega]
       ·have:Nat.choose b 2=0:=Nat.choose_eq_zero_of_lt (by omega); simp[this]
      rw[hA,hB,hC,add_zero,add_zero]
lemma char2_add_self (p:E[X]):p+p=0:=by
 ext n; simp[CharTwo.add_self_eq_zero]
lemma char2_derivative_sq (p:E[X]):(p ^ 2).derivative=0:=by
 rw[sq,derivative_mul,mul_comm p.derivative p,char2_add_self]
lemma char2_derivative_pow_four (p:E[X]):(p ^ 4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by rfl,pow_mul,char2_derivative_sq]
lemma char2_hasse_two_sq (p:E[X]):hasse 2 (p ^ 2)=p.derivative ^ 2:=by
 rw[sq,hasse_two_mul]
 calc
  hasse 2 p*p+p.derivative*p.derivative+p*hasse 2 p
   = (p*hasse 2 p+p*hasse 2 p)+p.derivative ^ 2:=by ring
  _=p.derivative ^ 2:=by rw[char2_add_self,zero_add]
lemma char2_hasse_two_pow_four (p:E[X]):hasse 2 (p ^ 4)=0:=by
 rw[show (4:ℕ)=2*2 by rfl,pow_mul,char2_hasse_two_sq,char2_derivative_sq,zero_pow (by norm_num)]
lemma char2_add_pow_four (p q:E[X]):(p+q) ^ 4=p ^ 4+q ^ 4:=by
 have h2:∀ a b:E[X],(a+b) ^ 2=a ^ 2+b ^ 2:=fun a b => by
  calc
   (a+b) ^ 2=a ^ 2+(a*b+a*b)+b ^ 2:=by ring
   _=a ^ 2+b ^ 2:=by rw[char2_add_self,add_zero]
 rw[show (4:ℕ)=2*2 by rfl,pow_mul,h2,h2,← pow_mul,← pow_mul]
end Char2HasseExt
end B6401Char2ODE
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4NonK
open B6401Params
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
lemma exists_fourth_root_poly (tail:Fld[X]) (h4dvd: ∀ n,tail.coeff n≠0→4∣n):
  ∃ L:Fld[X],L^4=tail:=by
 let rt4:Fld→Fld:=fun a=> (frobEquiv Fld).symm ((frobEquiv Fld).symm a)
 have hrt4: ∀ a:Fld,(rt4 a)^4=a:=fun a=> by
  dsimp[rt4]
  rw[show (4:ℕ)=2*2 by rfl,pow_mul,frobEquiv_symm_sq,frobEquiv_symm_sq]
 let L:Fld[X]:= ∑ k∈Finset.range (tail.natDegree/4+1),monomial k (rt4 (tail.coeff (4*k)))
 refine ⟨L, ?_⟩
 have hpow4_sum: ∀ (s:Finset ℕ) (g:ℕ→Fld),
   (∑ k∈s,monomial k (g k))^4 = ∑ k∈s,monomial (4*k) ((g k)^4):=by
  intro s g
  induction s using Finset.induction_on with
  | empty=> simp only[Finset.sum_empty,zero_pow (by norm_num:4≠0)]
  | insert a s ha ih=>
    rw[Finset.sum_insert ha,char2_add_pow_four,ih,Finset.sum_insert ha,monomial_pow,mul_comm a 4]
 dsimp only[L];rw[hpow4_sum]
 apply Polynomial.ext;intro n
 rw[finset_sum_coeff]
 by_cases h4:4∣n
 ·obtain ⟨q,rfl⟩:=h4
  by_cases hq:q<tail.natDegree/4+1
  ·rw[Finset.sum_eq_single q]
   ·rw[coeff_monomial,Finsupp.single_eq_same,hrt4]
   ·intro k _ hne;rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
   ·intro h;exact absurd (Finset.mem_range.mpr hq) h
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega)]
   apply Finset.sum_eq_zero;intro k hk
   have:=Finset.mem_range.mp hk
   rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
 ·have h0:tail.coeff n=0:=by by_contra h;exact h4 (h4dvd n h)
  rw[h0]
  apply Finset.sum_eq_zero;intro k _
  rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
theorem Ndom_decomp:
  ∃ (c0 c1:Fld) (L:Fld[X]),
   c0≠0 ∧
   Ndom=C c0*X+C c1*X^2+L^4 ∧
   Ndom.natDegree=N ∧
   4*L.natDegree=N ∧
   Ndom≠0 ∧
   Ndom.derivative=C c0 ∧
   hasse 2 Ndom=C c1 ∧
   (∀ i:Idx,Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1) ∧
   (∀ a:AlgebraicClosure Fld,
    (Ndom.map (algebraMap Fld (AlgebraicClosure Fld))).eval a=0 ↔
     ∃ i:Idx,a=algebraMap Fld (AlgebraicClosure Fld) (BinaryIRSProfile.domain i)):=by
 obtain ⟨c0,c1,hc0,h4dvd⟩:=Ndom_structure
 obtain ⟨L,hL4⟩:=exists_fourth_root_poly (Ndom-C c0*X-C c1*X^2) h4dvd
 have hNdom_eq:Ndom=C c0*X+C c1*X^2+L^4:=by
  rw[hL4];ring
 have hNdom_monic:Ndom.Monic:=by
  unfold Ndom;exact Polynomial.monic_prod_of_monic _ _ fun i _=> monic_X_sub_C _
 have hNdom_ne:Ndom≠0:=hNdom_monic.ne_zero
 have hNdom_deg:Ndom.natDegree=N:=by
  unfold Ndom
  rw[natDegree_prod_of_monic _ _ (fun i _=> monic_X_sub_C _)]
  simp only[natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
   BinaryIRSProfile.card_index]
  rfl
 have hL4_deg:4*L.natDegree=N:=by
  have hlt2:(C c0*X+C c1*X^2:Fld[X]).natDegree≤2:=
   (natDegree_add_le _ _).trans (max_le (((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega))
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2)))
  have htail_deg:(Ndom-C c0*X-C c1*X^2).natDegree=N:=by
   have hNgt:2<N:=by norm_num[N]
   have hrew:Ndom-C c0*X-C c1*X^2=Ndom-(C c0*X+C c1*X^2):=by ring
   rw[hrew,sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_neg,hNdom_deg];omega),hNdom_deg]
  rw[← natDegree_pow,hL4,htail_deg]
 have hd1:Ndom.derivative=C c0:=by
  rw[hNdom_eq,derivative_add,derivative_add,derivative_mul,derivative_C,zero_mul,zero_add,
   derivative_X,mul_one,derivative_mul,derivative_C,zero_mul,zero_add,
   char2_derivative_sq,mul_zero,add_zero,char2_derivative_pow_four,add_zero]
 have hd2:hasse 2 Ndom=C c1:=by
  rw[hNdom_eq,hasse_add,hasse_add,char2_hasse_two_pow_four,add_zero]
  have h1:hasse 2 (C c0*X)=0:=by
   apply Polynomial.ext;intro n;rw[coeff_hasse,coeff_C_mul,coeff_X,if_neg (by omega),mul_zero,mul_zero,coeff_zero]
  have h2:hasse 2 (C c1*X^2)=C c1:=by
   apply Polynomial.ext;intro n;rw[coeff_hasse,coeff_C_mul,coeff_X_pow,coeff_C]
   cases n with
   | zero=> simp only[zero_add, ↓reduceIte,mul_one,one_mul,Nat.choose_self,Nat.cast_one]
   | succ m=> simp only[show m+1+2≠2 by omega, ↓reduceIte,mul_zero,zero_mul,Nat.succ_ne_zero]
  rw[h1,h2,zero_add]
 have hmult1: ∀ i:Idx,Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
  intro i
  have hfac:Ndom=(X-C (BinaryIRSProfile.domain i)) *
    ∏ j∈Finset.univ.erase i,(X-C (BinaryIRSProfile.domain j)):=by
   unfold Ndom;exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hrest_eval:(∏ j∈Finset.univ.erase i,(X-C (BinaryIRSProfile.domain j))).eval
    (BinaryIRSProfile.domain i)≠0:=by
   rw[eval_prod];apply Finset.prod_ne_zero_iff.mpr;intro j hj
   rw[eval_sub,eval_X,eval_C,sub_ne_zero]
   intro heq;exact (Finset.mem_erase.mp hj).1 (BinaryIRSProfile.domain.injective heq).symm
  have hrest_mult:(∏ j∈Finset.univ.erase i,(X-C (BinaryIRSProfile.domain j))).rootMultiplicity
    (BinaryIRSProfile.domain i)=0:=
   rootMultiplicity_eq_zero_iff.mpr (fun hr=> absurd hr hrest_eval)
  generalize ∏ j∈Finset.univ.erase i,(X-C (BinaryIRSProfile.domain j))=rest at hfac hrest_mult
  have hprod_ne:(X-C (BinaryIRSProfile.domain i))*rest≠0:=hfac ▸ hNdom_ne
  rw[hfac,rootMultiplicity_mul hprod_ne,rootMultiplicity_X_sub_C,if_pos rfl,hrest_mult,add_zero]
 have heval_iff: ∀ a:AlgebraicClosure Fld,
   (Ndom.map (algebraMap Fld (AlgebraicClosure Fld))).eval a=0 ↔
    ∃ i:Idx,a=algebraMap Fld (AlgebraicClosure Fld) (BinaryIRSProfile.domain i):=by
  intro a
  unfold Ndom
  rw[Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff]
  simp[sub_eq_zero]
 exact ⟨c0,c1,L,hc0,hNdom_eq,hNdom_deg,hL4_deg,hNdom_ne,hd1,hd2,hmult1,heval_iff⟩
end B6407Table4NonK
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4K
open B6401Params
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
section
structure KerD45KData {D:KerD45Data} (S:KerD45Syzygy D) where
 p1:Fld[X]
 q1:Fld[X]
 K1:Fld[X]
 Lam1:Fld[X]
 P1s:Fld[X]
 C1s:Fld[X]
 B1s:Fld[X]
 M20s:Fld[X]
 M0s:Fld[X]
 g2t:Fld[X]
 R1:Fld[X]
 hp_fac:S.p=S.D2*p1
 hq_fac:S.q=S.D2*q1
 hp1_ne:p1≠0
 hp1_q1_cop:IsCoprime p1 q1
 hD2_q1_cop:IsCoprime S.D2 q1
 hK1_ne:K1≠0
 hLam1_ne:Lam1≠0
 hP1s:D.Pj 1=K1*P1s
 hC1s:D.Cj 1=K1*C1s
 hB1s:D.Bj 1=K1*B1s
 hstar_cop: ∀ d:Fld[X],d∣P1s→d∣C1s→d∣B1s→IsUnit d
 hM21_fac:S.M21=S.D2^2*p1^4*K1*Lam1
 hM10_fac:S.M10=q1^2*K1*Lam1
 hM20_fac:S.M20=Lam1*M20s
 hM0s_def:M0s=M20s+S.D2*p1^2*q1*K1
 hM0s_ne:M0s≠0
 hg2t_def:g2t=C1s.comp (X^2)+X*B1s.comp (X^2)
 hg1_fac:D.gj 1=K1.comp (X^2)*g2t
 hQ2_fac:S.Q2=(Lam1*M0s)^2
 hR_fac:S.R=S.D1*R1
 hR1_sq:R1^2=q1.comp (X^2)
 hr21_p:D.Cj 2*B1s+C1s*D.Bj 2=S.p*(S.D2^2*p1^4*Lam1)
 hplucker:S.D2.comp (X^2)^2*p1.comp (X^2)^4*D.gj 0 +
   M20s.comp (X^2)*g2t+q1.comp (X^2)^2*D.gj 2=0
 hH1_fac:S.H1=S.D1^4*M0s.comp (X^2)*g2t
 hg2t_ne:g2t≠0
 hg1_ne:D.gj 1≠0
 hResY_fac:D.ResY=S.D1^4*Lam1.comp (X^2)^4*M0s.comp (X^2)^5*g2t
 hD1_dvd_g2t:S.D1∣g2t
 hwr_g2t_g2:(g2t*D.gj 2).derivative=S.D1^6*p1.comp (X^2)^5*Lam1.comp (X^2)
 h4term_y0: ∀ y0:Fld,
   let Uy0:=S.p.comp (X^2)*C y0+S.R
   let U1_y0:=S.D1*p1.comp (X^2)*C y0+R1
   M0s.comp (X^2)*g2t +
    S.D1^4*p1.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
    p1.comp (X^2)^2*Uy0^2*D.gj 1=D.gj 2*U1_y0^4
 hLam1_d2_id: ∀ y0:Fld,
   S.c*(q1+C (y0^2)*S.D2*p1^2)^2*Lam1 =
    D.A0sh y0 0*B1s+(P1s+C y0*B1s)*D.Bsh y0 0
noncomputable def mkKerD45KData {D:KerD45Data} (S:KerD45Syzygy D)
  (hP0:S.P0=0) (hM21:S.M21≠0):KerD45KData S:=by
 let p1:Fld[X]:=S.p/S.D2
 let q1:Fld[X]:=S.q/S.D2
 have hp_fac:S.p=S.D2*p1:=(EuclideanDomain.mul_div_cancel' S.D2_ne_zero S.D2_dvd_p).symm
 have hq_fac:S.q=S.D2*q1:=(EuclideanDomain.mul_div_cancel' S.D2_ne_zero S.D2_dvd_q).symm
 have hp1_ne:p1≠0:=by intro h0;rw[h0,mul_zero] at hp_fac;exact S.hp hp_fac
 have hp1_q1_cop:IsCoprime p1 q1:=by
  have hbez:=EuclideanDomain.gcd_eq_gcd_ab S.p S.q
  refine ⟨EuclideanDomain.gcdA S.p S.q,EuclideanDomain.gcdB S.p S.q, ?_⟩
  apply mul_left_cancel₀ S.D2_ne_zero
  calc
   S.D2*(EuclideanDomain.gcdA S.p S.q*p1+EuclideanDomain.gcdB S.p S.q*q1)
    = (S.D2*p1)*EuclideanDomain.gcdA S.p S.q+(S.D2*q1)*EuclideanDomain.gcdB S.p S.q:=by ring
   _=S.p*EuclideanDomain.gcdA S.p S.q+S.q*EuclideanDomain.gcdB S.p S.q:=by rw[← hp_fac,← hq_fac]
   _=S.D2:=hbez.symm
   _=S.D2*1:=(mul_one S.D2).symm
 have hD2_q1_cop:IsCoprime S.D2 q1:=S.D2_coprime_q_div_D2
 have hD2p1_q1_cop:IsCoprime (S.D2^2*p1^4) (q1^2):=
  (hD2_q1_cop.pow_left.mul_left hp1_q1_cop.pow_left).pow_right
 have hP0_red:S.D2^2*p1^4*S.M10=q1^2*S.M21:=by
  have h:=hP0;unfold KerD45Syzygy.P0 at h
  have hadd:=congrArg (·+S.q^2*S.M21) h
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add,hp_fac,hq_fac] at hadd
  apply mul_left_cancel₀ (pow_ne_zero 2 S.D2_ne_zero)
  calc
   S.D2^2*(S.D2^2*p1^4*S.M10)=(S.D2*p1)^4*S.M10:=by ring
   _=(S.D2*q1)^2*S.M21:=hadd
   _=S.D2^2*(q1^2*S.M21):=by ring
 have hK_ex: ∃ K:Fld[X],S.M21=S.D2^2*p1^4*K:=
  hD2p1_q1_cop.dvd_of_dvd_mul_left ⟨S.M10,hP0_red.symm⟩
 let K:Fld[X]:=Classical.choose hK_ex
 have hM21_K:S.M21=S.D2^2*p1^4*K:=Classical.choose_spec hK_ex
 have hK_ne:K≠0:=by intro h0;rw[h0,mul_zero] at hM21_K;exact hM21 hM21_K
 have hM10_K:S.M10=q1^2*K:=by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 S.D2_ne_zero) (pow_ne_zero 4 hp1_ne))
  rw[hP0_red,hM21_K];ring
 let K1:Fld[X]:=EuclideanDomain.gcd (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))
 have hK1_eq:K1=EuclideanDomain.gcd (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1)):=rfl
 have hK1_ne:K1≠0:=by
  intro h0;rw[hK1_eq] at h0
  have h1:=EuclideanDomain.gcd_eq_zero_iff.mp h0
  have h2:=EuclideanDomain.gcd_eq_zero_iff.mp h1.2
  have hm:=S.p_mul_M21;rw[h2.1,h2.2,mul_zero,zero_mul,add_zero] at hm
  exact mul_ne_zero S.hp hM21 hm
 have hP1s_ex:K1∣D.Pj 1:=by rw[hK1_eq];exact EuclideanDomain.gcd_dvd_left (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))
 have hC1s_ex:K1∣D.Cj 1:=by rw[hK1_eq];exact (EuclideanDomain.gcd_dvd_right (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))).trans (EuclideanDomain.gcd_dvd_left (D.Cj 1) (D.Bj 1))
 have hB1s_ex:K1∣D.Bj 1:=by rw[hK1_eq];exact (EuclideanDomain.gcd_dvd_right (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))).trans (EuclideanDomain.gcd_dvd_right (D.Cj 1) (D.Bj 1))
 let P1s:=Classical.choose hP1s_ex
 let C1s:=Classical.choose hC1s_ex
 let B1s:=Classical.choose hB1s_ex
 have hP1s:D.Pj 1=K1*P1s:=Classical.choose_spec hP1s_ex
 have hC1s:D.Cj 1=K1*C1s:=Classical.choose_spec hC1s_ex
 have hB1s:D.Bj 1=K1*B1s:=Classical.choose_spec hB1s_ex
 have hstar_cop: ∀ d:Fld[X],d∣P1s→d∣C1s→d∣B1s→IsUnit d:=by
  intro d h1 h2 h3
  have hd:K1*d∣K1:=by
   conv_rhs=> rw[hK1_eq]
   apply EuclideanDomain.dvd_gcd
   ·rw[hP1s];exact mul_dvd_mul_left K1 h1
   ·apply EuclideanDomain.dvd_gcd
    ·rw[hC1s];exact mul_dvd_mul_left K1 h2
    ·rw[hB1s];exact mul_dvd_mul_left K1 h3
  rcases hd with ⟨u,hu⟩
  exact isUnit_iff_exists_inv.mpr ⟨u,mul_left_cancel₀ hK1_ne (by calc K1*(d*u)=K1*d*u:=by ring
   _=K1:=hu.symm
   _=K1*1:=(mul_one K1).symm)⟩
 have hdvd_of_pcb: ∀ {a W:Fld[X]},a∣S.p*W→a∣S.c*W→a∣S.b*W→a∣W:=by
  intro a W h1 h2 h3
  by_cases ha:a=0
  ·subst ha;simp at h1;exact ⟨0,by rw[mul_zero];exact h1.resolve_left S.hp⟩
  ·obtain ⟨g,hg_eq⟩: ∃ g:Fld[X],g=EuclideanDomain.gcd a W:=⟨_,rfl⟩
   have hg_ne:g≠0:=fun h0=> ha (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
   rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left a W) with ⟨a',ha'⟩
   rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right a W) with ⟨W',hW'⟩
   have hcop:IsCoprime a' W':=by
    have hbez:g=a*EuclideanDomain.gcdA a W+W*EuclideanDomain.gcdB a W:=
     hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab a W)
    refine ⟨EuclideanDomain.gcdA a W,EuclideanDomain.gcdB a W, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc
     g*(EuclideanDomain.gcdA a W*a'+EuclideanDomain.gcdB a W*W')
      = (g*a')*EuclideanDomain.gcdA a W+(g*W')*EuclideanDomain.gcdB a W:=by ring
     _=a*EuclideanDomain.gcdA a W+W*EuclideanDomain.gcdB a W:=by rw[← ha',← hW']
     _=g:=hbez.symm
     _=g*1:=(mul_one g).symm
   have hd_one: ∀ {y:Fld[X]},a∣y*W→a'∣y:=fun {y} hy=> by
    rcases hy with ⟨w,hw⟩
    exact hcop.dvd_of_dvd_mul_right ⟨w,mul_left_cancel₀ hg_ne (by calc g*(y*W')=y*(g*W'):=by ring
     _=y*W:=by rw[← hW']
     _=a*w:=hw
     _=g*(a'*w):=by rw[ha'];ring)⟩
   obtain ⟨u,hu'⟩:=S.hcop a' (hd_one h1) (hd_one h2) (hd_one h3)
   refine ⟨(u⁻¹:Fld[X]ˣ)*W', ?_⟩
   calc
    W=g*W':=hW'
    _=g*(↑u * ↑u⁻¹)*W':=by rw[Units.mul_inv,mul_one]
    _=(g * ↑u)*(↑u⁻¹*W'):=by ring
    _=a*(↑u⁻¹*W'):=by rw[hu',← ha']
 have hK1_dvd_M21:K1∣S.M21:=hdvd_of_pcb
  (by rw[S.p_mul_M21,hC1s,hB1s];exact ⟨D.Cj 2*B1s+C1s*D.Bj 2,by ring⟩)
  (by rw[S.c_mul_M21,hP1s,hB1s];exact ⟨D.Pj 2*B1s+P1s*D.Bj 2,by ring⟩)
  (by rw[S.b_mul_M21,hP1s,hC1s];exact ⟨D.Pj 2*C1s+P1s*D.Cj 2,by ring⟩)
 have hK1_dvd_M10:K1∣S.M10:=hdvd_of_pcb
  (by rw[S.p_mul_M10,hC1s,hB1s];exact ⟨C1s*D.Bj 0+D.Cj 0*B1s,by ring⟩)
  (by rw[S.c_mul_M10,hP1s,hB1s];exact ⟨P1s*D.Bj 0+D.Pj 0*B1s,by ring⟩)
  (by rw[S.b_mul_M10,hP1s,hC1s];exact ⟨P1s*D.Cj 0+D.Pj 0*C1s,by ring⟩)
 have hK1_dvd_K:K1∣K:=by
  rcases hD2p1_q1_cop with ⟨u,v,huv⟩
  have h1:K1∣u*S.M21+v*S.M10:=dvd_add (dvd_mul_of_dvd_right hK1_dvd_M21 u) (dvd_mul_of_dvd_right hK1_dvd_M10 v)
  rw[hM21_K,hM10_K,show u*(S.D2^2*p1^4*K)+v*(q1^2*K) =
   (u*(S.D2^2*p1^4)+v*q1^2)*K by ring,huv,one_mul] at h1
  exact h1
 let Lam1:=Classical.choose hK1_dvd_K
 have hK_fac:K=K1*Lam1:=Classical.choose_spec hK1_dvd_K
 have hLam1_ne:Lam1≠0:=by intro h0;rw[h0,mul_zero] at hK_fac;exact hK_ne hK_fac
 have hM21_fac:S.M21=S.D2^2*p1^4*K1*Lam1:=by rw[hM21_K,hK_fac];ring
 have hM10_fac:S.M10=q1^2*K1*Lam1:=by rw[hM10_K,hK_fac];ring
 have hr21_p:D.Cj 2*B1s+C1s*D.Bj 2=S.p*(S.D2^2*p1^4*Lam1):=
  mul_left_cancel₀ hK1_ne (by calc K1*(D.Cj 2*B1s+C1s*D.Bj 2)=D.Cj 2*(K1*B1s)+(K1*C1s)*D.Bj 2:=by ring
   _=S.p*S.M21:=by rw[← hB1s,← hC1s,← S.p_mul_M21]
   _=K1*(S.p*(S.D2^2*p1^4*Lam1)):=by rw[hM21_fac];ring)
 have hr21_c:D.Pj 2*B1s+P1s*D.Bj 2=S.c*(S.D2^2*p1^4*Lam1):=
  mul_left_cancel₀ hK1_ne (by calc K1*(D.Pj 2*B1s+P1s*D.Bj 2)=D.Pj 2*(K1*B1s)+(K1*P1s)*D.Bj 2:=by ring
   _=S.c*S.M21:=by rw[← hB1s,← hP1s,← S.c_mul_M21]
   _=K1*(S.c*(S.D2^2*p1^4*Lam1)):=by rw[hM21_fac];ring)
 have hr21_b:D.Pj 2*C1s+P1s*D.Cj 2=S.b*(S.D2^2*p1^4*Lam1):=
  mul_left_cancel₀ hK1_ne (by calc K1*(D.Pj 2*C1s+P1s*D.Cj 2)=D.Pj 2*(K1*C1s)+(K1*P1s)*D.Cj 2:=by ring
   _=S.b*S.M21:=by rw[← hC1s,← hP1s,← S.b_mul_M21]
   _=K1*(S.b*(S.D2^2*p1^4*Lam1)):=by rw[hM21_fac];ring)
 have hr10_p:C1s*D.Bj 0+D.Cj 0*B1s=S.p*(q1^2*Lam1):=
  mul_left_cancel₀ hK1_ne (by calc K1*(C1s*D.Bj 0+D.Cj 0*B1s)=(K1*C1s)*D.Bj 0+D.Cj 0*(K1*B1s):=by ring
   _=S.p*S.M10:=by rw[← hB1s,← hC1s,← S.p_mul_M10]
   _=K1*(S.p*(q1^2*Lam1)):=by rw[hM10_fac];ring)
 have hr10_c:P1s*D.Bj 0+D.Pj 0*B1s=S.c*(q1^2*Lam1):=
  mul_left_cancel₀ hK1_ne (by calc K1*(P1s*D.Bj 0+D.Pj 0*B1s)=(K1*P1s)*D.Bj 0+D.Pj 0*(K1*B1s):=by ring
   _=S.c*S.M10:=by rw[← hB1s,← hP1s,← S.c_mul_M10]
   _=K1*(S.c*(q1^2*Lam1)):=by rw[hM10_fac];ring)
 have hr10_b:P1s*D.Cj 0+D.Pj 0*C1s=S.b*(q1^2*Lam1):=
  mul_left_cancel₀ hK1_ne (by calc K1*(P1s*D.Cj 0+D.Pj 0*C1s)=(K1*P1s)*D.Cj 0+D.Pj 0*(K1*C1s):=by ring
   _=S.b*S.M10:=by rw[← hC1s,← hP1s,← S.b_mul_M10]
   _=K1*(S.b*(q1^2*Lam1)):=by rw[hM10_fac];ring)
 have hsyz1s:S.p*P1s+S.c*C1s+S.b*B1s=0:=
  mul_left_cancel₀ hK1_ne (by calc K1*(S.p*P1s+S.c*C1s+S.b*B1s)
    = S.p*(K1*P1s)+S.c*(K1*C1s)+S.b*(K1*B1s):=by ring
   _=0:=by rw[← hP1s,← hC1s,← hB1s];exact S.hsyz 1
   _=K1*0:=(mul_zero K1).symm)
 have hLam1_dvd_M20:Lam1∣S.M20:=by
  have hC:Lam1∣C1s*S.M20:=by
   refine ⟨D.Cj 2*q1^2+D.Cj 0*(S.D2^2*p1^4),mul_left_cancel₀ S.hp ?_⟩
   have hz:=CharTwo.add_self_eq_zero (D.Cj 2*D.Cj 0*B1s)
   calc
    S.p*(C1s*S.M20)=C1s*(S.p*S.M20):=by ring
    _=C1s*(D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2):=by rw[S.p_mul_M20]
    _=D.Cj 2*(C1s*D.Bj 0+D.Cj 0*B1s)+D.Cj 0*(D.Cj 2*B1s+C1s*D.Bj 2):=by linear_combination -hz
    _=S.p*(Lam1*(D.Cj 2*q1^2+D.Cj 0*(S.D2^2*p1^4))):=by rw[hr10_p,hr21_p];ring
  have hB:Lam1∣B1s*S.M20:=by
   refine ⟨D.Bj 2*q1^2+D.Bj 0*(S.D2^2*p1^4),mul_left_cancel₀ S.hp ?_⟩
   have hz:=CharTwo.add_self_eq_zero (C1s*D.Bj 2*D.Bj 0)
   calc
    S.p*(B1s*S.M20)=B1s*(S.p*S.M20):=by ring
    _=B1s*(D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2):=by rw[S.p_mul_M20]
    _=D.Bj 0*(D.Cj 2*B1s+C1s*D.Bj 2)+D.Bj 2*(C1s*D.Bj 0+D.Cj 0*B1s):=by linear_combination -hz
    _=S.p*(Lam1*(D.Bj 2*q1^2+D.Bj 0*(S.D2^2*p1^4))):=by rw[hr10_p,hr21_p];ring
  have hP:Lam1∣P1s*S.M20:=by
   apply hdvd_of_pcb
   ·have hpP:S.p*P1s=S.c*C1s+S.b*B1s:=by
     have hadd:=congrArg (·+(S.c*C1s+S.b*B1s)) hsyz1s
     have hz:=CharTwo.add_self_eq_zero (S.c*C1s+S.b*B1s)
     linear_combination hadd-hz
    rw[← mul_assoc,hpP,add_mul,mul_assoc,mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right hC S.c) (dvd_mul_of_dvd_right hB S.b)
   ·refine ⟨S.c*(D.Pj 2*q1^2+D.Pj 0*(S.D2^2*p1^4)), ?_⟩
    have hz:=CharTwo.add_self_eq_zero (D.Pj 2*D.Pj 0*B1s)
    calc
     S.c*(P1s*S.M20)=P1s*(S.c*S.M20):=by ring
     _=P1s*(D.Pj 2*D.Bj 0+D.Pj 0*D.Bj 2):=by rw[S.c_mul_M20]
     _=D.Pj 2*(P1s*D.Bj 0+D.Pj 0*B1s)+D.Pj 0*(D.Pj 2*B1s+P1s*D.Bj 2):=by linear_combination -hz
     _=Lam1*(S.c*(D.Pj 2*q1^2+D.Pj 0*(S.D2^2*p1^4))):=by rw[hr10_c,hr21_c];ring
   ·refine ⟨S.b*(D.Pj 2*q1^2+D.Pj 0*(S.D2^2*p1^4)), ?_⟩
    have hz:=CharTwo.add_self_eq_zero (D.Pj 2*D.Pj 0*C1s)
    calc
     S.b*(P1s*S.M20)=P1s*(S.b*S.M20):=by ring
     _=P1s*(D.Pj 2*D.Cj 0+D.Pj 0*D.Cj 2):=by rw[S.b_mul_M20]
     _=D.Pj 2*(P1s*D.Cj 0+D.Pj 0*C1s)+D.Pj 0*(D.Pj 2*C1s+P1s*D.Cj 2):=by linear_combination -hz
     _=Lam1*(S.b*(D.Pj 2*q1^2+D.Pj 0*(S.D2^2*p1^4))):=by rw[hr10_b,hr21_b];ring
  obtain ⟨g,hg_eq⟩: ∃ g:Fld[X],g=EuclideanDomain.gcd Lam1 S.M20:=⟨_,rfl⟩
  have hg_ne:g≠0:=fun h0=> hLam1_ne (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left Lam1 S.M20) with ⟨L',hL'⟩
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right Lam1 S.M20) with ⟨M',hM'⟩
  have hcop:IsCoprime L' M':=by
   have hbez:g=Lam1*EuclideanDomain.gcdA Lam1 S.M20+S.M20*EuclideanDomain.gcdB Lam1 S.M20:=
    hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab Lam1 S.M20)
   refine ⟨EuclideanDomain.gcdA Lam1 S.M20,EuclideanDomain.gcdB Lam1 S.M20, ?_⟩
   apply mul_left_cancel₀ hg_ne
   calc
    g*(EuclideanDomain.gcdA Lam1 S.M20*L'+EuclideanDomain.gcdB Lam1 S.M20*M')
     = (g*L')*EuclideanDomain.gcdA Lam1 S.M20+(g*M')*EuclideanDomain.gcdB Lam1 S.M20:=by ring
    _=Lam1*EuclideanDomain.gcdA Lam1 S.M20+S.M20*EuclideanDomain.gcdB Lam1 S.M20:=by rw[← hL',← hM']
    _=g:=hbez.symm
    _=g*1:=(mul_one g).symm
  have hd_one: ∀ {y:Fld[X]},Lam1∣y*S.M20→L'∣y:=fun {y} hy=> by
   rcases hy with ⟨w,hw⟩
   exact hcop.dvd_of_dvd_mul_right ⟨w,mul_left_cancel₀ hg_ne (by calc g*(y*M')=y*(g*M'):=by ring
    _=y*S.M20:=by rw[← hM']
    _=Lam1*w:=hw
    _=g*(L'*w):=by rw[hL'];ring)⟩
  obtain ⟨u,hu⟩:=hstar_cop L' (hd_one hP) (hd_one hC) (hd_one hB)
  refine ⟨(u⁻¹:Fld[X]ˣ)*M', ?_⟩
  calc
   S.M20=g*M':=hM'
   _=g*(↑u * ↑u⁻¹)*M':=by rw[Units.mul_inv,mul_one]
   _=(g * ↑u)*(↑u⁻¹*M'):=by ring
   _=Lam1*(↑u⁻¹*M'):=by rw[hu,← hL']
 let M20s:=Classical.choose hLam1_dvd_M20
 have hM20_fac:S.M20=Lam1*M20s:=Classical.choose_spec hLam1_dvd_M20
 let M0s:Fld[X]:=M20s+S.D2*p1^2*q1*K1
 let g2t:Fld[X]:=C1s.comp (X^2)+X*B1s.comp (X^2)
 have hg1_fac:D.gj 1=K1.comp (X^2)*g2t:=by
  unfold KerD45Data.gj;dsimp[g2t];rw[hC1s,hB1s,mul_comp,mul_comp];ring
 have hQ2_fac:S.Q2=(Lam1*M0s)^2:=by
  unfold KerD45Syzygy.Q2;dsimp[M0s];rw[hM20_fac,hM21_fac,hM10_fac]
  have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
  calc
   (Lam1*M20s)^2+S.D2^2*p1^4*K1*Lam1*(q1^2*K1*Lam1)
    = (Lam1*M20s)^2+2*(Lam1*M20s)*(Lam1*(S.D2*p1^2*q1*K1)) +
      (Lam1*(S.D2*p1^2*q1*K1))^2:=by rw[h2];ring
   _=(Lam1*(M20s+S.D2*p1^2*q1*K1))^2:=by ring
 have hM0s_ne:M0s≠0:=by
  intro h0;apply S.Q2_ne_zero;rw[hQ2_fac,h0,mul_zero,zero_pow (by norm_num)]
 let R1:Fld[X]:=Classical.choose S.D1_dvd_R
 have hR_fac:S.R=S.D1*R1:=Classical.choose_spec S.D1_dvd_R
 have hR1_sq:R1^2=q1.comp (X^2):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 S.D1_ne_zero)
  calc
   S.D1^2*R1^2=(S.D1*R1)^2:=by ring
   _=S.R^2:=by rw[← hR_fac]
   _=S.q.comp (X^2):=S.q_comp_X_sq.symm
   _=S.D2.comp (X^2)*q1.comp (X^2):=by rw[hq_fac,mul_comp]
   _=S.D1^2*q1.comp (X^2):=by rw[S.D1_sq]
 have hplucker:S.D2.comp (X^2)^2*p1.comp (X^2)^4*D.gj 0 +
   M20s.comp (X^2)*g2t+q1.comp (X^2)^2*D.gj 2=0:=by
  have hC0:S.D2^2*p1^4*D.Cj 0+M20s*C1s+q1^2*D.Cj 2=0:=by
   apply mul_left_cancel₀ (mul_ne_zero S.hp (mul_ne_zero hK1_ne hLam1_ne))
   rw[mul_zero]
   have hz1:=CharTwo.add_self_eq_zero (D.Cj 2*D.Cj 0*D.Bj 1)
   have hz2:=CharTwo.add_self_eq_zero (D.Cj 1*D.Cj 0*D.Bj 2)
   have hz3:=CharTwo.add_self_eq_zero (D.Cj 2*D.Cj 1*D.Bj 0)
   calc
    S.p*(K1*Lam1)*(S.D2^2*p1^4*D.Cj 0+M20s*C1s+q1^2*D.Cj 2)
     = (S.p*(S.D2^2*p1^4*K1*Lam1))*D.Cj 0 +
      (S.p*(Lam1*M20s))*(K1*C1s)+(S.p*(q1^2*K1*Lam1))*D.Cj 2:=by ring
    _=(S.p*S.M21)*D.Cj 0+(S.p*S.M20)*D.Cj 1+(S.p*S.M10)*D.Cj 2:=by
      rw[← hM21_fac,← hM20_fac,← hC1s,← hM10_fac]
    _=(D.Cj 2*D.Bj 1+D.Cj 1*D.Bj 2)*D.Cj 0 +
      (D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2)*D.Cj 1 +
      (D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1)*D.Cj 2:=by
      rw[S.p_mul_M21,S.p_mul_M20,S.p_mul_M10]
    _=0:=by linear_combination hz1+hz2+hz3
  have hB0:S.D2^2*p1^4*D.Bj 0+M20s*B1s+q1^2*D.Bj 2=0:=by
   apply mul_left_cancel₀ (mul_ne_zero S.hp (mul_ne_zero hK1_ne hLam1_ne))
   rw[mul_zero]
   have hz1:=CharTwo.add_self_eq_zero (D.Cj 2*D.Bj 1*D.Bj 0)
   have hz2:=CharTwo.add_self_eq_zero (D.Cj 1*D.Bj 2*D.Bj 0)
   have hz3:=CharTwo.add_self_eq_zero (D.Cj 0*D.Bj 2*D.Bj 1)
   calc
    S.p*(K1*Lam1)*(S.D2^2*p1^4*D.Bj 0+M20s*B1s+q1^2*D.Bj 2)
     = (S.p*(S.D2^2*p1^4*K1*Lam1))*D.Bj 0 +
      (S.p*(Lam1*M20s))*(K1*B1s)+(S.p*(q1^2*K1*Lam1))*D.Bj 2:=by ring
    _=(S.p*S.M21)*D.Bj 0+(S.p*S.M20)*D.Bj 1+(S.p*S.M10)*D.Bj 2:=by
      rw[← hM21_fac,← hM20_fac,← hB1s,← hM10_fac]
    _=(D.Cj 2*D.Bj 1+D.Cj 1*D.Bj 2)*D.Bj 0 +
      (D.Cj 2*D.Bj 0+D.Cj 0*D.Bj 2)*D.Bj 1 +
      (D.Cj 1*D.Bj 0+D.Cj 0*D.Bj 1)*D.Bj 2:=by
      rw[S.p_mul_M21,S.p_mul_M20,S.p_mul_M10]
    _=0:=by linear_combination hz1+hz2+hz3
  have hCc:=congrArg (fun f:Fld[X]=> f.comp (X^2)) hC0
  have hBc:=congrArg (fun f:Fld[X]=> f.comp (X^2)) hB0
  simp only[add_comp,mul_comp,pow_comp,zero_comp] at hCc hBc
  unfold KerD45Data.gj;dsimp[g2t]
  linear_combination hCc+X*hBc
 have hH1_fac:S.H1=S.D1^4*M0s.comp (X^2)*g2t:=by
  unfold KerD45Syzygy.H1
  have hp_c:S.p.comp (X^2)=S.D1^2*p1.comp (X^2):=by
   rw[hp_fac,mul_comp,← S.D1_sq]
  have hR_c:S.R^2=S.D1^2*q1.comp (X^2):=by
   rw[← S.q_comp_X_sq,hq_fac,mul_comp,← S.D1_sq]
  have hR4_c:S.R^4=S.D1^4*q1.comp (X^2)^2:=by
   calc
    S.R^4=(S.R^2)^2:=by ring
    _=(S.D1^2*q1.comp (X^2))^2:=by rw[hR_c]
    _=S.D1^4*q1.comp (X^2)^2:=by ring
  have hpl':S.D1^4*p1.comp (X^2)^4*D.gj 0+q1.comp (X^2)^2*D.gj 2 =
    M20s.comp (X^2)*g2t:=by
   have hpl:=hplucker
   rw[← S.D1_sq] at hpl
   have hadd:=congrArg (·+M20s.comp (X^2)*g2t) hpl
   have hz:=CharTwo.add_self_eq_zero (M20s.comp (X^2)*g2t)
   linear_combination hadd-hz
  rw[hp_c,hR_c,hR4_c,hg1_fac]
  dsimp[M0s];simp only[add_comp,mul_comp,pow_comp,← S.D1_sq]
  calc
   (S.D1^2*p1.comp (X^2))^4*D.gj 0 +
     (S.D1^2*p1.comp (X^2))^2*(S.D1^2*q1.comp (X^2))*(K1.comp (X^2)*g2t) +
     S.D1^4*q1.comp (X^2)^2*D.gj 2
    = S.D1^4*(S.D1^4*p1.comp (X^2)^4*D.gj 0+q1.comp (X^2)^2*D.gj 2) +
     S.D1^4*(S.D1^2*p1.comp (X^2)^2*q1.comp (X^2)*K1.comp (X^2))*g2t:=by ring
   _=S.D1^4*(M20s.comp (X^2)*g2t) +
     S.D1^4*(S.D1^2*p1.comp (X^2)^2*q1.comp (X^2)*K1.comp (X^2))*g2t:=by rw[hpl']
   _=S.D1^4*(M20s.comp (X^2)+S.D1^2*p1.comp (X^2)^2*q1.comp (X^2)*K1.comp (X^2))*g2t:=by ring
 have hg2t_ne:g2t≠0:=by intro h0;apply S.H1_ne_zero;rw[hH1_fac,h0,mul_zero]
 have hg1_ne:D.gj 1≠0:=by
  rw[hg1_fac];exact mul_ne_zero (mt (comp_X_sq_eq_zero_iff K1).mp hK1_ne) hg2t_ne
 have hResY_fac:D.ResY=S.D1^4*Lam1.comp (X^2)^4*M0s.comp (X^2)^5*g2t:=by
  rw[S.ResY_eq_H1_mul_Q2_sq,hH1_fac,hQ2_fac,pow_comp,mul_comp];ring
 have hD1_dvd_g2t:S.D1∣g2t:=by
  have heq:S.c.comp (X^2)*g2t =
    S.p.comp (X^2)*P1s.comp (X^2)+S.R*B1s.comp (X^2):=by
   have hc:=congrArg (fun f:Fld[X]=> f.comp (X^2)) hsyz1s
   simp only[add_comp,mul_comp,zero_comp] at hc
   have hadd:=congrArg (·+S.c.comp (X^2)*C1s.comp (X^2)) hc
   have hz:=CharTwo.add_self_eq_zero (S.c.comp (X^2)*C1s.comp (X^2))
   dsimp[g2t];unfold KerD45Syzygy.R
   linear_combination -hadd+hz
  have hd:S.D1∣S.c.comp (X^2)*g2t:=by
   rw[heq];apply dvd_add
   ·exact ⟨S.D1*p1.comp (X^2)*P1s.comp (X^2),by rw[hp_fac,mul_comp,← S.D1_sq];ring⟩
   ·exact dvd_mul_of_dvd_left S.D1_dvd_R _
  exact S.D1_coprime_c_comp_X_sq.dvd_of_dvd_mul_left hd
 have hwr_g2t_g2:(g2t*D.gj 2).derivative=S.D1^6*p1.comp (X^2)^5*Lam1.comp (X^2):=by
  have hg2t':g2t.derivative=B1s.comp (X^2):=by dsimp[g2t];exact derivative_even_odd_char2 C1s B1s
  have hg2':(D.gj 2).derivative=(D.Bj 2).comp (X^2):=by
   unfold KerD45Data.gj;exact derivative_even_odd_char2 (D.Cj 2) (D.Bj 2)
  rw[derivative_mul,hg2t',hg2']
  have hz:=CharTwo.add_self_eq_zero (X*B1s.comp (X^2)*(D.Bj 2).comp (X^2))
  have hc:=congrArg (fun f:Fld[X]=> f.comp (X^2)) hr21_p
  simp only[add_comp,mul_comp,pow_comp] at hc
  rw[hp_fac,mul_comp,← S.D1_sq] at hc
  calc
   B1s.comp (X^2)*D.gj 2+g2t*(D.Bj 2).comp (X^2)
    = (D.Cj 2).comp (X^2)*B1s.comp (X^2)+C1s.comp (X^2)*(D.Bj 2).comp (X^2):=by
     unfold KerD45Data.gj;dsimp[g2t];linear_combination hz
   _=S.D1^2*p1.comp (X^2)*((S.D1^2)^2*p1.comp (X^2)^4*Lam1.comp (X^2)):=hc
   _=S.D1^6*p1.comp (X^2)^5*Lam1.comp (X^2):=by ring
 have h4term_y0: ∀ y0:Fld,
   let Uy0:=S.p.comp (X^2)*C y0+S.R
   let U1_y0:=S.D1*p1.comp (X^2)*C y0+R1
   M0s.comp (X^2)*g2t +
    S.D1^4*p1.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
    p1.comp (X^2)^2*Uy0^2*D.gj 1=D.gj 2*U1_y0^4:=by
  intro y0 Uy0 U1_y0
  have hUfac:Uy0=S.D1*U1_y0:=by
   dsimp[Uy0,U1_y0];rw[hp_fac,mul_comp,← S.D1_sq,hR_fac];ring
  have hH1_rew:S.H1 =
    S.p.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
    S.p.comp (X^2)^2*Uy0^2*D.gj 1+Uy0^4*D.gj 2:=by
   have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
   have hR:S.R=Uy0+S.p.comp (X^2)*C y0:=by
    dsimp[Uy0];rw[add_assoc,add_comm S.R,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
   have hR2:S.R^2=Uy0^2+S.p.comp (X^2)^2*C (y0^2):=by
    rw[hR];calc (Uy0+S.p.comp (X^2)*C y0)^2
      = Uy0^2+2*Uy0*(S.p.comp (X^2)*C y0)+S.p.comp (X^2)^2*C y0^2:=by ring
     _=Uy0^2+S.p.comp (X^2)^2*C (y0^2):=by rw[h2,← map_pow];ring
   have hR4:S.R^4=Uy0^4+S.p.comp (X^2)^4*C (y0^4):=by
    calc
     S.R^4=(S.R^2)^2:=by ring
     _=(Uy0^2+S.p.comp (X^2)^2*C (y0^2))^2:=by rw[hR2]
     _=Uy0^4+2*Uy0^2*(S.p.comp (X^2)^2*C (y0^2)) +
        S.p.comp (X^2)^4*C (y0^2)^2:=by ring
     _=Uy0^4+S.p.comp (X^2)^4*C (y0^4):=by
        rw[h2,← map_pow,show (y0^2)^2=y0^4 by ring];ring
   unfold KerD45Syzygy.H1;rw[hR2,hR4];ring
  have hEq:=hH1_fac.symm.trans hH1_rew
  have hadd:=congrArg (·+(S.p.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
    S.p.comp (X^2)^2*Uy0^2*D.gj 1)) hEq
  have hz:=CharTwo.add_self_eq_zero
   (S.p.comp (X^2)^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
    S.p.comp (X^2)^2*Uy0^2*D.gj 1)
  have hp_c:S.p.comp (X^2)=S.D1^2*p1.comp (X^2):=by
   rw[hp_fac,mul_comp,← S.D1_sq]
  apply mul_left_cancel₀ (pow_ne_zero 4 S.D1_ne_zero)
  rw[hp_c,hUfac] at hadd hz
  rw[show ((S.D1^2*p1.comp (X^2))^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
   (S.D1^2*p1.comp (X^2))^2*(S.D1*U1_y0)^2*D.gj 1+(S.D1*U1_y0)^4*D.gj 2) +
   ((S.D1^2*p1.comp (X^2))^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
   (S.D1^2*p1.comp (X^2))^2*(S.D1*U1_y0)^2*D.gj 1) =
   (((S.D1^2*p1.comp (X^2))^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
   (S.D1^2*p1.comp (X^2))^2*(S.D1*U1_y0)^2*D.gj 1) +
   ((S.D1^2*p1.comp (X^2))^4*(D.gj 0+C (y0^2)*D.gj 1+C (y0^4)*D.gj 2) +
   (S.D1^2*p1.comp (X^2))^2*(S.D1*U1_y0)^2*D.gj 1))+(S.D1*U1_y0)^4*D.gj 2 by ring,
   hz,zero_add] at hadd
  rw[hUfac]
  linear_combination hadd
 have hLam1_d2_id: ∀ y0:Fld,
   S.c*(q1+C (y0^2)*S.D2*p1^2)^2*Lam1 =
    D.A0sh y0 0*B1s+(P1s+C y0*B1s)*D.Bsh y0 0:=by
  intro y0
  have hM10sh:S.M10sh y0=(q1+C (y0^2)*S.D2*p1^2)^2*K1*Lam1:=by
   unfold KerD45Syzygy.M10sh;rw[hM10_fac,hM21_fac]
   have h2:(2:Fld[X])=0:=CharTwo.two_eq_zero
   have hsq:C (y0^2)^2=(C (y0^4):Fld[X]):=by rw[← map_pow,show (y0^2)^2=y0^4 by ring]
   calc
    q1^2*K1*Lam1+C (y0^4)*(S.D2^2*p1^4*K1*Lam1)
     = (q1^2+2*q1*(C (y0^2)*S.D2*p1^2)+C (y0^2)^2*S.D2^2*p1^4)*K1*Lam1:=by
      rw[h2,hsq];ring
    _=(q1+C (y0^2)*S.D2*p1^2)^2*K1*Lam1:=by ring
  have hc10:=(S.shifted_minor_identities 0 y0).2.2.2.1
  rw[hM10sh] at hc10
  have hA0_1:D.A0sh y0 1=K1*(P1s+C y0*B1s):=by
   simp only[KerD45Data.A0sh,KerD45Data.Bsh,Fin.val_one];rw[hP1s,hB1s];ring
  have hB_1:D.Bsh y0 1=K1*B1s:=by
   simp only[KerD45Data.Bsh,Fin.val_one];exact hB1s
  rw[hA0_1,hB_1] at hc10
  apply mul_left_cancel₀ hK1_ne
  linear_combination hc10
 exact {
  p1,q1,K1,Lam1,P1s,C1s,B1s,M20s,M0s,g2t,R1,
  hp_fac,hq_fac,hp1_ne,hp1_q1_cop,hD2_q1_cop,
  hK1_ne,hLam1_ne,hP1s,hC1s,hB1s,hstar_cop,
  hM21_fac,hM10_fac,hM20_fac,hM0s_def:=rfl,hM0s_ne,
  hg2t_def:=rfl,hg1_fac,hQ2_fac,hR_fac,hR1_sq,
  hr21_p,hplucker,hH1_fac,hg2t_ne,hg1_ne,hResY_fac,
  hD1_dvd_g2t,hwr_g2t_g2,h4term_y0,hLam1_d2_id
 }
namespace KerD45KData
variable {D:KerD45Data} {S:KerD45Syzygy D} (K:KerD45KData S)
end KerD45KData
end
namespace KerD45KData
variable {D:KerD45Data} {S:KerD45Syzygy D} (K:KerD45KData S)
section
lemma natDegree_g1_eq:(D.gj 1).natDegree=2*K.K1.natDegree+K.g2t.natDegree:=by
 rw[K.hg1_fac,natDegree_mul (mt (comp_X_sq_eq_zero_iff K.K1).mp K.hK1_ne) K.hg2t_ne,natDegree_comp_X_sq]
lemma natDegree_ResY_eq:
  D.ResY.natDegree=4*S.D1.natDegree+8*K.Lam1.natDegree+10*K.M0s.natDegree+K.g2t.natDegree:=by
 have hL_ne:=mt (comp_X_sq_eq_zero_iff K.Lam1).mp K.hLam1_ne
 have hM_ne:=mt (comp_X_sq_eq_zero_iff K.M0s).mp K.hM0s_ne
 rw[K.hResY_fac,
  natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 S.D1_ne_zero) (pow_ne_zero 4 hL_ne)) (pow_ne_zero 5 hM_ne)) K.hg2t_ne,
  natDegree_mul (mul_ne_zero (pow_ne_zero 4 S.D1_ne_zero) (pow_ne_zero 4 hL_ne)) (pow_ne_zero 5 hM_ne),
  natDegree_mul (pow_ne_zero 4 S.D1_ne_zero) (pow_ne_zero 4 hL_ne),
  natDegree_pow,natDegree_pow,natDegree_pow,natDegree_comp_X_sq,natDegree_comp_X_sq]
 ring
end
end KerD45KData
namespace KerD45KData
variable {D:KerD45Data} {S:KerD45Syzygy D} (K:KerD45KData S)
end KerD45KData
namespace KerD45KData
variable {D:KerD45Data} {S:KerD45Syzygy D} (K:KerD45KData S)
end KerD45KData
namespace KerD45KData
variable {D:KerD45Data} {S:KerD45Syzygy D} (K:KerD45KData S)
