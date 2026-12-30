import ProximityPrize.SubmissionBinaryLower.P64Charging
import ProximityPrize.Benchmark.BinaryTargetLower
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
namespace unz
open Polynomial ucV BCHKSSubstitutionVanish
open ProximityPrize.Benchmark
local notation "Fld" => ProximityPrize.Benchmark.BinaryIRSProfile.Field
local notation "Idx" => ProximityPrize.Benchmark.BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
def CHc (W:ℕ):ℕ:=∑ j∈Finset.range (W/1048575+1),(W-1048575*j+1)
end unz
section
open scoped BigOperators
namespace P64GS
set_option linter.constructorNameAsVariable false
structure GT2 where
 n:ℕ
 k:ℕ
 m:Fin n→ℕ
 DX:ℕ
 DY:ℕ
 DZ:ℕ
 MDx:∀ i,m i≤DZ
 Lda:DY≤DZ
 O1a:0<DZ
section Generic
variable (p:GT2)
abbrev VarIndex:=Σ j:Fin p.DY,Fin (p.DX-p.k*(j:ℕ)) × Fin (p.DZ-(j:ℕ))
abbrev EGt:=Σ i:Fin p.n,Σ t:Fin (p.m i),Fin (p.m i-(t:ℕ)) × Fin (p.DZ-(t:ℕ))
variable {p}
private noncomputable def K2 {F:Type} [Field F]
  (x y:Polynomial F) (s t d:ℕ):
  Polynomial (Polynomial (Polynomial F))→ₗ[F] F where
 toFun Q:=((((Polynomial.Bivariate.shift Q x y).coeff t).coeff s).coeff d)
 map_add' Q R:=by simp[Polynomial.Bivariate.shift]
 map_smul' a Q:=by simp[Polynomial.Bivariate.shift]
private theorem K5 {α α' β β':Type} {a:α} {a':α'} {b:β} {b':β'}
  (ha:a ≍ a') (hb:b ≍ b'):(a,b) ≍ (a',b'):=by
 cases ha
 cases hb
 rfl
noncomputable def DnZ {F:Type} [Field F]:
  ((VarIndex p)→F)→ₗ[F] Polynomial (Polynomial (Polynomial F)):=
 Finsupp.linearCombination F (fun q:(VarIndex p)=>
  Polynomial.monomial (q.1:ℕ)
   (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))) ∘ₗ
  (Finsupp.linearEquivFunOnFinite F F (VarIndex p)).symm.toLinearMap
noncomputable def IaW {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (Kc Kl:Fin p.n→F):
  ((VarIndex p)→F)→ₗ[F] ((EGt p)→F):=
 LinearMap.pi (fun q=>
  K2
   (Polynomial.C (ω q.1))
   (Polynomial.C (Kc q.1)+Polynomial.X*Polynomial.C (Kl q.1))
   (q.2.2.1:ℕ) (q.2.1:ℕ) (q.2.2.2:ℕ) ∘ₗ DnZ)
open scoped BigOperators in
theorem M2G {F:Type} [Field F] (c:(VarIndex p)→F):
  DnZ c=∑ q:(VarIndex p),c q •
   Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)):=by
 unfold DnZ
 rw[Finsupp.linearCombination_eq_fintype_linearCombination,
  Fintype.linearCombination_apply]
open scoped BigOperators in
theorem Jqj {F:Type} [Field F] (c:(VarIndex p)→F) (a j:ℕ):
  ((DnZ c).coeff j).coeff a=
   ∑ q:(VarIndex p),if (q.1:ℕ)=j∧(q.2.1:ℕ)=a then
    Polynomial.monomial (q.2.2:ℕ) (c q) else 0:=by
 classical
 rw[M2G,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro q hq
 by_cases hj:(q.1:ℕ)=j
 ·by_cases ha:(q.2.1:ℕ)=a
  ·simp[hj,ha,Polynomial.smul_monomial]
  ·simp[hj,ha,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
 ·simp[hj,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
open scoped BigOperators in
theorem R9s {F:Type} [Field F] (c:(VarIndex p)→F) (q:(VarIndex p)):
  ((((DnZ c).coeff (q.1:ℕ)).coeff (q.2.1:ℕ)).coeff (q.2.2:ℕ))=c q:=by
 classical
 rw[Jqj]
 change (∑ r∈Finset.univ,(if (r.1:ℕ)=(q.1:ℕ)∧
   (r.2.1:ℕ)=(q.2.1:ℕ) then
   Polynomial.monomial (r.2.2:ℕ) (c r) else 0)).coeff (q.2.2:ℕ)=c q
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single q]
 ·simp
 ·intro r hr hrq
  by_cases he:(r.1:ℕ)=(q.1:ℕ)∧(r.2.1:ℕ)=(q.2.1:ℕ)
  ·have hh:(r.2.2:ℕ)≠(q.2.2:ℕ):=by
    intro hh
    apply hrq
    apply Sigma.ext (Fin.ext he.1)
    apply K5
    ·apply (Fin.heq_ext_iff (congrArg
      (fun z:Fin p.DY=>p.DX-p.k*(z:ℕ)) (Fin.ext he.1))).mpr
     exact he.2
    ·apply (Fin.heq_ext_iff (congrArg
      (fun z:Fin p.DY=>p.DZ-(z:ℕ)) (Fin.ext he.1))).mpr
     exact hh
   rw[if_pos he]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg hh]
  ·simp[he]
 ·simp
theorem R9t {F:Type} [Field F] (c:(VarIndex p)→F) (hc:c≠0):
  DnZ c≠0:=by
 intro hQ
 apply hc
 funext q
 have h:=R9s c q
 rw[hQ] at h
 simpa using h.symm
structure LEz {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (Kc Kl:Fin p.n→F) where
 c:(VarIndex p)→F
 LII:c≠0
 constraints:IaW ω Kc Kl c=0
theorem SCT {F:Type} [Field F]
  (AeP:Fintype.card (EGt p)<Fintype.card (VarIndex p))
  (ω:Fin p.n ↪ F) (Kc Kl:Fin p.n→F):Nonempty (LEz ω Kc Kl):=by
 have K4:Module.finrank F ((EGt p)→F)<Module.finrank F ((VarIndex p)→F):=by
  simpa only [Module.finrank_fintype_fun_eq_card] using AeP
 have C9k:LinearMap.ker (IaW ω Kc Kl) ≠ ⊥:=
  LinearMap.ker_ne_bot_of_finrank_lt K4
 obtain ⟨c,hc,hc0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot C9k
 exact ⟨{ c:=c,LII:=hc0,constraints:=hc}⟩
private theorem K9 {F:Type} [Field F]
  (a h:ℕ) (x:F) (s:ℕ):
  (((Polynomial.monomial a (Polynomial.monomial h 1):
   Polynomial (Polynomial F)).comp
    (Polynomial.X+Polynomial.C (Polynomial.C x))).coeff s)=
   Polynomial.monomial h (x^(a-s)*(a.choose s:F)):=by
 rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_add_C_pow]
 rw[← Polynomial.C_eq_natCast]
 rw[← map_pow,← map_mul,Polynomial.monomial_mul_C,one_mul]
private theorem Kj {F:Type} [Field F]
  (x y₀ AQK:F):
  Polynomial.map
   (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x)))
   (Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)))=
   Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)):=by
 simp[Polynomial.coe_compRingHom_apply]
private theorem K3 {F:Type} [Field F] (q:(VarIndex p))
  (x y₀ AQK:F) (s t:ℕ):
  ((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)).coeff t).coeff s=
  Polynomial.monomial (q.2.2:ℕ)
   (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)*
    ((q.1:ℕ).choose t:F))*
   (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)^((q.1:ℕ)-t):=by
 classical
 unfold Polynomial.Bivariate.shift
 rw[Polynomial.monomial_comp,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,Kj]
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]
 rw[← Polynomial.C_eq_natCast]
 rw[← map_pow,← map_mul,Polynomial.coeff_mul_C]
 rw[Polynomial.coe_compRingHom_apply,K9]
 rw[← Polynomial.C_eq_natCast]
 calc
  Polynomial.monomial (q.2.2:ℕ)
    (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F))*
    ((Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)^((q.1:ℕ)-t)*
     Polynomial.C ((q.1:ℕ).choose t:F))=
   (Polynomial.monomial (q.2.2:ℕ)
    (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F))*
     Polynomial.C ((q.1:ℕ).choose t:F))*
    (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)^((q.1:ℕ)-t):=by ring
  _=_:=by rw[Polynomial.monomial_mul_C]
private theorem K7 {F:Type} [Field F] (q:(VarIndex p))
  (x y₀ AQK:F) (s t:ℕ):
  (((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)).coeff t).coeff s).natDegree≤
   (q.2.2:ℕ)+((q.1:ℕ)-t):=by
 rw[K3]
 have hL:(Polynomial.C y₀+Polynomial.X*Polynomial.C AQK).natDegree≤1:=by
  rw[show Polynomial.C y₀+Polynomial.X*Polynomial.C AQK=
   Polynomial.C AQK*Polynomial.X+Polynomial.C y₀ by ring]
  exact Polynomial.natDegree_linear_le
 have BUH:=Polynomial.natDegree_pow_le_of_le ((q.1:ℕ)-t) hL
 have Fr6:=Polynomial.natDegree_monomial_le
  (m:=(q.2.2:ℕ))
  (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)*((q.1:ℕ).choose t:F))
 calc
  _≤(Polynomial.monomial (q.2.2:ℕ)
     (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)*
      ((q.1:ℕ).choose t:F))).natDegree+
    ((Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)^((q.1:ℕ)-t)).natDegree:=
   Polynomial.natDegree_mul_le
  _≤(q.2.2:ℕ)+((q.1:ℕ)-t):=by
   exact add_le_add Fr6 (by simpa only [mul_one] using BUH)
open scoped BigOperators in
private theorem L6 {F:Type} [Field F] (c:(VarIndex p)→F)
  (x y:Polynomial F) (s t:ℕ):
  ((Polynomial.Bivariate.shift (DnZ c) x y).coeff t).coeff s=
   ∑ q:(VarIndex p),c q •
    ((Polynomial.Bivariate.shift
     (Polynomial.monomial (q.1:ℕ)
      (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
     x y).coeff t).coeff s:=by
 ext d
 change K2 x y s t d (DnZ c)=_
 rw[M2G,map_sum]
 simp only[map_smul]
 change (∑ q:(VarIndex p),c q • K2 x y s t d
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))))=_
 rw[Polynomial.finsetSum_coeff]
 rfl
private theorem K8 (q:(VarIndex p)):(q.2.2:ℕ)+(q.1:ℕ)<p.DZ:=by
 have h:=q.2.2.isLt
 omega
private theorem L7 {F:Type} [Field F] (c:(VarIndex p)→F)
  (x y₀ AQK:F) (s t:ℕ) (ht:t<p.DZ):
  (((Polynomial.Bivariate.shift (DnZ c)
   (Polynomial.C x)
   (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)).coeff t).coeff s).natDegree<
   p.DZ-t:=by
 rw[L6]
 show (∑ q:(VarIndex p),c q •
   ((Polynomial.Bivariate.shift
    (Polynomial.monomial (q.1:ℕ)
     (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
    (Polynomial.C x)
    (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)).coeff t).coeff s).natDegree<p.DZ-t
 have LC:t<p.DZ:=ht
 apply lt_of_le_of_lt
 ·show _≤p.DZ-t-1
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro q hq
  by_cases htj:t≤(q.1:ℕ)
  ·calc
    _≤(((Polynomial.Bivariate.shift
      (Polynomial.monomial (q.1:ℕ)
       (Polynomial.monomial (q.2.1:ℕ)
        (Polynomial.monomial (q.2.2:ℕ) 1)))
      (Polynomial.C x)
      (Polynomial.C y₀+Polynomial.X*Polynomial.C AQK)).coeff t).coeff s).natDegree:=
     Polynomial.natDegree_smul_le _ _
    _≤(q.2.2:ℕ)+((q.1:ℕ)-t):=
     K7 q x y₀ AQK s t
    _≤p.DZ-t-1:=by
     have ACa:=K8 q
     omega
  ·have L8:(q.1:ℕ)<t:=by omega
   rw[K3]
   have K6:(q.1:ℕ).choose t=0:=Nat.choose_eq_zero_of_lt L8
   rw[K6]
   simp
 ·omega
theorem Rqb {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (Kc Kl:Fin p.n→F) (c:(VarIndex p)→F) (q:(EGt p)):
  IaW ω Kc Kl c q=
   ((((Polynomial.Bivariate.shift (DnZ c)
    (Polynomial.C (ω q.1))
    (Polynomial.C (Kc q.1)+Polynomial.X*Polynomial.C (Kl q.1))).coeff
     (q.2.1:ℕ)).coeff (q.2.2.1:ℕ)).coeff (q.2.2.2:ℕ)):=by
 rfl
private theorem L5 {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (Kc Kl:Fin p.n→F) (w:LEz ω Kc Kl):
  ∀ i s t,s+t<p.m i→
   ((Polynomial.Bivariate.shift (DnZ w.c)
    (Polynomial.C (ω i))
    (Polynomial.C (Kc i)+Polynomial.X*Polynomial.C (Kl i))).coeff t).coeff s=0:=by
 intro i s t hst
 apply Polynomial.ext
 intro d
 by_cases hd:d<p.DZ-t
 ·let ft:Fin (p.m i):=⟨t,by omega⟩
  have hs:s<p.m i-(ft:ℕ):=by
   apply Nat.lt_sub_of_add_lt
   simpa [ft] using hst
  let q:(EGt p):=
   ⟨i,⟨ft,⟨⟨s,hs⟩,⟨d,by simpa [ft] using hd⟩⟩⟩⟩
  have hzero:=congrFun w.constraints q
  simp only[Pi.zero_apply] at hzero
  rw[Rqb] at hzero
  exact hzero
 ·have AOH:=L7 w.c (ω i) (Kc i) (Kl i) s t
    (by have:=p.MDx i;omega)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le AOH (by omega))
theorem SCS {F:Type} [Field F]
  (AeP:Fintype.card (EGt p)<Fintype.card (VarIndex p))
  (ω:Fin p.n ↪ F) (Kc Kl:Fin p.n→F):
  ∃ Q:Polynomial (Polynomial (Polynomial F)),
   Q≠0∧
   (∀ i s t,s+t<p.m i→
    ((Polynomial.Bivariate.shift Q
     (Polynomial.C (ω i))
     (Polynomial.C (Kc i)+Polynomial.X*Polynomial.C (Kl i))).coeff t).coeff s=0)∧
   (∀ j a,((Q.coeff j).coeff a)≠0→
    j<p.DY∧a+p.k*j<p.DX∧((Q.coeff j).coeff a).natDegree+j<p.DZ):=by
 obtain ⟨w⟩:=SCT AeP ω Kc Kl
 refine ⟨DnZ w.c,R9t w.c w.LII,L5 ω Kc Kl w,?_⟩
 intro j a A2R
 have hex:∃ q:(VarIndex p),(q.1:ℕ)=j∧(q.2.1:ℕ)=a:=by
  by_contra hn
  apply A2R
  rw[Jqj]
  apply Finset.sum_eq_zero
  intro q hq
  rw[if_neg]
  exact fun he=>hn ⟨q,he⟩
 obtain ⟨q,hj,ha⟩:=hex
 have MDw:j<p.DY:=by simpa [← hj] using q.1.isLt
 have Csy:a+p.k*j<p.DX:=by
  have h:=q.2.1.isLt
  rw[← hj,← ha]
  omega
 refine ⟨MDw,Csy,?_⟩
 rw[Jqj]
 have L9:j<p.DZ:=by have:=p.Lda;omega
 have LI:(∑ r:(VarIndex p),
   if (r.1:ℕ)=j∧(r.2.1:ℕ)=a then
    Polynomial.monomial (r.2.2:ℕ) (w.c r) else 0).natDegree≤p.DZ-j-1:=by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r hr
  by_cases he:(r.1:ℕ)=j∧(r.2.1:ℕ)=a
  ·rw[if_pos he]
   apply (Polynomial.natDegree_monomial_le (w.c r)).trans
   have hh:=r.2.2.isLt
   rw[← he.1]
   omega
  ·rw[if_neg he]
   simp only[Polynomial.natDegree_zero]
   omega
 omega
theorem RlE (p:GT2):
  Fintype.card (VarIndex p)=∑ j∈Finset.range p.DY,(p.DX-p.k*j)*(p.DZ-j):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=>(p.DX-p.k*j)*(p.DZ-j)) p.DY
theorem Rk7 (p:GT2):
  Fintype.card (EGt p)=
   ∑ i:Fin p.n,∑ t∈Finset.range (p.m i),(p.m i-t)*(p.DZ-t):=by
 rw[Fintype.card_sigma]
 refine Finset.sum_congr rfl fun i _=>?_
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun t=>(p.m i-t)*(p.DZ-t)) (p.m i)
