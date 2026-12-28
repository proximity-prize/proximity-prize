import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.P64Charging
import ProximityPrize.Benchmark.BinaryTargetLower
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Ordinary.Equation
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.PowerToLine
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.LineToAffine
import ArkLib.Data.Polynomial.ResultantDegree
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.uwN
open ubl ubi
open scoped BigOperators
def vquotLbQ (W d m s:ℕ) (c:ℚ):ℚ:=
 ((udw wY W s:ℚ)-uqX wY ((W:ℚ)-c*(wY:ℚ)) (s-d)) /
  ((N:ℚ)*(m:ℚ)*(m:ℚ))
theorem u9G (W d m s:ℕ) (hm:0 < m) {cLo cHi c:ℚ}
  (hlo:cLo≤c) (hhi:c≤cHi) (hlt:cLo<cHi):
  let t:=(c-cLo)/(cHi-cLo)
  (1-t)*vquotLbQ W d m s cLo+t*vquotLbQ W d m s cHi≤vquotLbQ W d m s c:=by
 intro t
 have hden:(0:ℚ)<cHi-cLo:=sub_pos.mpr hlt
 have ht0:0≤t:=div_nonneg (sub_nonneg.mpr hlo) hden.le
 have ht1:t≤1:=(div_le_one hden).mpr (sub_le_sub_right hhi cLo)
 have hW_eq:((W:ℕ):ℚ)-c*(wY:ℚ) =
   (1-t)*(((W:ℕ):ℚ)-cLo*(wY:ℚ)) +
   t*(((W:ℕ):ℚ)-cHi*(wY:ℚ)):=by
  have hc:c=(1-t)*cLo+t*cHi:=by
   dsimp[t];field_simp[hden.ne'];ring
  conv_lhs=> rw[hc]
  ring
 have hconv:=uD08 wY (s-d) (by norm_num[wY])
  (((W:ℕ):ℚ)-cLo*(wY:ℚ))
  (((W:ℕ):ℚ)-cHi*(wY:ℚ)) t ht0 ht1
 rw[← hW_eq] at hconv
 have hNm2:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have hN:(0:ℚ)<N:=by norm_num[N]
  have hmQ:(0:ℚ) < m:=by exact_mod_cast hm
  positivity
 unfold vquotLbQ
 rw[show (1-t)*(((udw wY (W) s:ℚ) -
    uqX wY (((W:ℕ):ℚ)-cLo*(wY:ℚ)) (s-d)) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ))) +
   t*(((udw wY (W) s:ℚ) -
    uqX wY (((W:ℕ):ℚ)-cHi*(wY:ℚ)) (s-d)) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ))) =
   ((udw wY (W) s:ℚ) -
    ((1-t)*uqX wY (((W:ℕ):ℚ)-cLo*(wY:ℚ)) (s-d) +
     t*uqX wY (((W:ℕ):ℚ)-cHi*(wY:ℚ)) (s-d))) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)) by ring]
 exact div_le_div_of_nonneg_right (by linarith) hNm2.le
theorem uAQA (W d m s W_F:ℕ) (hm:0 < m) (hW:W_F≤W)
  {c:ℚ} (hc:c*(wY:ℚ)≤(W_F:ℚ)):
  vquotLbQ W d m s c ≤
   ((udw wY W s:ℚ)-udw wY (W-W_F) (s-d)) /
   ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 have hNm2:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have hN:(0:ℚ)<N:=by norm_num[N]
  have hmQ:(0:ℚ) < m:=by exact_mod_cast hm
  positivity
 have hwYpos:0<wY:=by norm_num[wY]
 have hsub_le:((W-W_F:ℕ):ℚ)≤((W:ℕ):ℚ)-c*(wY:ℚ):=by
  rw[Nat.cast_sub hW];linarith
 have hup:(udw wY (W-W_F) (s-d):ℚ) ≤
   uqX wY (((W:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
  uD07 wY (W-W_F) (s-d)
   (((W:ℕ):ℚ)-c*(wY:ℚ)) hwYpos hsub_le
 unfold vquotLbQ
 exact div_le_div_of_nonneg_right (sub_le_sub_left hup _) hNm2.le
end ProximityPrize.SubmissionBinaryLower.uwN
end
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace unz
open Polynomial ucV BCHKSSubstitutionVanish
open ProximityPrize.Benchmark
local notation "Fld" => ProximityPrize.Benchmark.BinaryIRSProfile.Field
local notation "Idx" => ProximityPrize.Benchmark.BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
def Mbox (W:ℕ):ℕ:= ∑ j∈Finset.range (W/1048575+1),(W-1048575*j+1)
end unz
section
open scoped BigOperators
namespace P64GS
set_option linter.constructorNameAsVariable false
structure GSParams where
 n:ℕ
 k:ℕ
 m:Fin n→ℕ
 DX:ℕ
 DY:ℕ
 DZ:ℕ
 hmDZ: ∀ i,m i≤DZ
 hDYDZ:DY≤DZ
 hDZpos:0<DZ
section Generic
variable (p:GSParams)
abbrev VarIndex:=Σ j:Fin p.DY,Fin (p.DX-p.k*(j:ℕ)) × Fin (p.DZ-(j:ℕ))
abbrev ConIndex:=Σ i:Fin p.n,Σ t:Fin (p.m i),Fin (p.m i-(t:ℕ)) × Fin (p.DZ-(t:ℕ))
variable {p}
private noncomputable def evalConstraint {F:Type} [Field F]
  (x y:Polynomial F) (s t d:ℕ):
  Polynomial (Polynomial (Polynomial F)) →ₗ[F] F where
 toFun Q:=((((Polynomial.Bivariate.shift Q x y).coeff t).coeff s).coeff d)
 map_add' Q R:=by simp[Polynomial.Bivariate.shift]
 map_smul' a Q:=by simp[Polynomial.Bivariate.shift]
private theorem prod_heq {α α' β β':Type} {a:α} {a':α'} {b:β} {b':β'}
  (ha:a ≍ a') (hb:b ≍ b'):(a,b) ≍ (a',b'):=by
 cases ha
 cases hb
 rfl
noncomputable def polyMap {F:Type} [Field F]:
  ((VarIndex p)→F) →ₗ[F] Polynomial (Polynomial (Polynomial F)):=
 Finsupp.linearCombination F (fun q:(VarIndex p)=>
  Polynomial.monomial (q.1:ℕ)
   (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))) ∘ₗ
  (Finsupp.linearEquivFunOnFinite F F (VarIndex p)).symm.toLinearMap
noncomputable def constraintMap {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n→F):
  ((VarIndex p)→F) →ₗ[F] ((ConIndex p)→F):=
 LinearMap.pi (fun q=>
  evalConstraint
   (Polynomial.C (ω q.1))
   (Polynomial.C (u₀ q.1)+Polynomial.X*Polynomial.C (u₁ q.1))
   (q.2.2.1:ℕ) (q.2.1:ℕ) (q.2.2.2:ℕ) ∘ₗ polyMap)
open scoped BigOperators in
theorem uBB0 {F:Type} [Field F] (c:(VarIndex p)→F):
  polyMap c = ∑ q:(VarIndex p),c q •
   Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)):=by
 unfold polyMap
 rw[Finsupp.linearCombination_eq_fintype_linearCombination,
  Fintype.linearCombination_apply]
open scoped BigOperators in
theorem uAkN {F:Type} [Field F] (c:(VarIndex p)→F) (a j:ℕ):
  ((polyMap c).coeff j).coeff a =
   ∑ q:(VarIndex p),if (q.1:ℕ)=j∧(q.2.1:ℕ)=a then
    Polynomial.monomial (q.2.2:ℕ) (c q) else 0:=by
 classical
 rw[uBB0,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro q hq
 by_cases hj:(q.1:ℕ)=j
 ·by_cases ha:(q.2.1:ℕ)=a
  ·simp[hj,ha,Polynomial.smul_monomial]
  ·simp[hj,ha,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
 ·simp[hj,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
open scoped BigOperators in
theorem uC8U {F:Type} [Field F] (c:(VarIndex p)→F) (q:(VarIndex p)):
  ((((polyMap c).coeff (q.1:ℕ)).coeff (q.2.1:ℕ)).coeff (q.2.2:ℕ))=c q:=by
 classical
 rw[uAkN]
 change (∑ r∈Finset.univ,(if (r.1:ℕ)=(q.1:ℕ) ∧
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
    apply prod_heq
    ·apply (Fin.heq_ext_iff (congrArg
      (fun z:Fin p.DY=> p.DX-p.k*(z:ℕ)) (Fin.ext he.1))).mpr
     exact he.2
    ·apply (Fin.heq_ext_iff (congrArg
      (fun z:Fin p.DY=> p.DZ-(z:ℕ)) (Fin.ext he.1))).mpr
     exact hh
   rw[if_pos he]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg hh]
  ·simp[he]
 ·simp
theorem uC8V {F:Type} [Field F] (c:(VarIndex p)→F) (hc:c≠0):
  polyMap c≠0:=by
 intro hQ
 apply hc
 funext q
 have h:=uC8U c q
 rw[hQ] at h
 simpa using h.symm
structure KernelWitness {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n→F) where
 c:(VarIndex p)→F
 c_ne_zero:c≠0
 constraints:constraintMap ω u₀ u₁ c=0
theorem uCBk {F:Type} [Field F]
  (hcard:Fintype.card (ConIndex p)<Fintype.card (VarIndex p))
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n→F):Nonempty (KernelWitness ω u₀ u₁):=by
 have hfinrank:Module.finrank F ((ConIndex p)→F)<Module.finrank F ((VarIndex p)→F):=by
  simpa only [Module.finrank_fintype_fun_eq_card] using hcard
 have hker:LinearMap.ker (constraintMap ω u₀ u₁) ≠ ⊥ :=
  LinearMap.ker_ne_bot_of_finrank_lt hfinrank
 obtain ⟨c,hc,hc0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
 exact ⟨{ c:=c,c_ne_zero:=hc0,constraints:=hc }⟩
private theorem uCOW {F:Type} [Field F]
  (a h:ℕ) (x:F) (s:ℕ):
  (((Polynomial.monomial a (Polynomial.monomial h 1):
   Polynomial (Polynomial F)).comp
    (Polynomial.X+Polynomial.C (Polynomial.C x))).coeff s) =
   Polynomial.monomial h (x^(a-s)*(a.choose s:F)):=by
 rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_add_C_pow]
 rw[← Polynomial.C_eq_natCast]
 rw[← map_pow,← map_mul,Polynomial.monomial_mul_C,one_mul]
private theorem uCdP {F:Type} [Field F]
  (x y₀ y₁:F):
  Polynomial.map
   (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x)))
   (Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁))) =
   Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)):=by
 simp[Polynomial.coe_compRingHom_apply]
private theorem uApk {F:Type} [Field F] (q:(VarIndex p))
  (x y₀ y₁:F) (s t:ℕ):
  ((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s =
  Polynomial.monomial (q.2.2:ℕ)
   (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F) *
    ((q.1:ℕ).choose t:F)) *
   (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)^((q.1:ℕ)-t):=by
 classical
 unfold Polynomial.Bivariate.shift
 rw[Polynomial.monomial_comp,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,uCdP]
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]
 rw[← Polynomial.C_eq_natCast]
 rw[← map_pow,← map_mul,Polynomial.coeff_mul_C]
 rw[Polynomial.coe_compRingHom_apply,uCOW]
 rw[← Polynomial.C_eq_natCast]
 calc
  Polynomial.monomial (q.2.2:ℕ)
    (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)) *
    ((Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)^((q.1:ℕ)-t) *
     Polynomial.C ((q.1:ℕ).choose t:F)) =
   (Polynomial.monomial (q.2.2:ℕ)
    (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)) *
     Polynomial.C ((q.1:ℕ).choose t:F)) *
    (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)^((q.1:ℕ)-t):=by ring
  _=_:=by rw[Polynomial.monomial_mul_C]
private theorem uBU1 {F:Type} [Field F] (q:(VarIndex p))
  (x y₀ y₁:F) (s t:ℕ):
  (((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s).natDegree ≤
   (q.2.2:ℕ)+((q.1:ℕ)-t):=by
 rw[uApk]
 have hL:(Polynomial.C y₀+Polynomial.X*Polynomial.C y₁).natDegree≤1:=by
  rw[show Polynomial.C y₀+Polynomial.X*Polynomial.C y₁ =
   Polynomial.C y₁*Polynomial.X+Polynomial.C y₀ by ring]
  exact Polynomial.natDegree_linear_le
 have hpow:=Polynomial.natDegree_pow_le_of_le ((q.1:ℕ)-t) hL
 have hmono:=Polynomial.natDegree_monomial_le
  (m:=(q.2.2:ℕ))
  (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)*((q.1:ℕ).choose t:F))
 calc
  _≤(Polynomial.monomial (q.2.2:ℕ)
     (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F) *
      ((q.1:ℕ).choose t:F))).natDegree +
    ((Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)^((q.1:ℕ)-t)).natDegree:=
   Polynomial.natDegree_mul_le
  _≤(q.2.2:ℕ)+((q.1:ℕ)-t):=by
   exact add_le_add hmono (by simpa only [mul_one] using hpow)
open scoped BigOperators in
private theorem uDLS {F:Type} [Field F] (c:(VarIndex p)→F)
  (x y:Polynomial F) (s t:ℕ):
  ((Polynomial.Bivariate.shift (polyMap c) x y).coeff t).coeff s =
   ∑ q:(VarIndex p),c q •
    ((Polynomial.Bivariate.shift
     (Polynomial.monomial (q.1:ℕ)
      (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
     x y).coeff t).coeff s:=by
 ext d
 change evalConstraint x y s t d (polyMap c)=_
 rw[uBB0,map_sum]
 simp only[map_smul]
 change (∑ q:(VarIndex p),c q • evalConstraint x y s t d
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))))=_
 rw[Polynomial.finsetSum_coeff]
 rfl
private theorem uCOI (q:(VarIndex p)):(q.2.2:ℕ)+(q.1:ℕ)<p.DZ:=by
 have h:=q.2.2.isLt
 omega
private theorem uDLT {F:Type} [Field F] (c:(VarIndex p)→F)
  (x y₀ y₁:F) (s t:ℕ) (ht:t<p.DZ):
  (((Polynomial.Bivariate.shift (polyMap c)
   (Polynomial.C x)
   (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s).natDegree <
   p.DZ-t:=by
 rw[uDLS]
 show (∑ q:(VarIndex p),c q •
   ((Polynomial.Bivariate.shift
    (Polynomial.monomial (q.1:ℕ)
     (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
    (Polynomial.C x)
    (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s).natDegree<p.DZ-t
 have htDZ:t<p.DZ:=ht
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
      (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s).natDegree:=
     Polynomial.natDegree_smul_le _ _
    _≤(q.2.2:ℕ)+((q.1:ℕ)-t):=
     uBU1 q x y₀ y₁ s t
    _≤p.DZ-t-1:=by
     have hsum:=uCOI q
     omega
  ·have hjt:(q.1:ℕ)<t:=by omega
   rw[uApk]
   have hchoose:(q.1:ℕ).choose t=0:=Nat.choose_eq_zero_of_lt hjt
   rw[hchoose]
   simp
 ·omega
theorem uBhM {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n→F) (c:(VarIndex p)→F) (q:(ConIndex p)):
  constraintMap ω u₀ u₁ c q =
   ((((Polynomial.Bivariate.shift (polyMap c)
    (Polynomial.C (ω q.1))
    (Polynomial.C (u₀ q.1)+Polynomial.X*Polynomial.C (u₁ q.1))).coeff
     (q.2.1:ℕ)).coeff (q.2.2.1:ℕ)).coeff (q.2.2.2:ℕ)):=by
 rfl
private theorem uD1r {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n→F) (w:KernelWitness ω u₀ u₁):
  ∀ i s t,s+t<p.m i →
   ((Polynomial.Bivariate.shift (polyMap w.c)
    (Polynomial.C (ω i))
    (Polynomial.C (u₀ i)+Polynomial.X*Polynomial.C (u₁ i))).coeff t).coeff s=0:=by
 intro i s t hst
 apply Polynomial.ext
 intro d
 by_cases hd:d<p.DZ-t
 ·let ft:Fin (p.m i):=⟨t,by omega⟩
  have hs:s<p.m i-(ft:ℕ):=by
   apply Nat.lt_sub_of_add_lt
   simpa [ft] using hst
  let q:(ConIndex p):=
   ⟨i,⟨ft,⟨⟨s,hs⟩,⟨d,by simpa [ft] using hd⟩⟩⟩⟩
  have hzero:=congrFun w.constraints q
  simp only[Pi.zero_apply] at hzero
  rw[uBhM] at hzero
  exact hzero
 ·have hdeg:=uDLT w.c (ω i) (u₀ i) (u₁ i) s t
    (by have:=p.hmDZ i;omega)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (by omega))
theorem uCBj {F:Type} [Field F]
  (hcard:Fintype.card (ConIndex p)<Fintype.card (VarIndex p))
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n→F):
  ∃ Q:Polynomial (Polynomial (Polynomial F)),
   Q≠0 ∧
   (∀ i s t,s+t<p.m i →
    ((Polynomial.Bivariate.shift Q
     (Polynomial.C (ω i))
     (Polynomial.C (u₀ i)+Polynomial.X*Polynomial.C (u₁ i))).coeff t).coeff s=0) ∧
   (∀ j a,((Q.coeff j).coeff a)≠0 →
    j<p.DY∧a+p.k*j<p.DX∧((Q.coeff j).coeff a).natDegree+j<p.DZ):=by
 obtain ⟨w⟩:=uCBk hcard ω u₀ u₁
 refine ⟨polyMap w.c,uC8V w.c w.c_ne_zero,uD1r ω u₀ u₁ w, ?_⟩
 intro j a hcoeff
 have hex: ∃ q:(VarIndex p),(q.1:ℕ)=j∧(q.2.1:ℕ)=a:=by
  by_contra hn
  apply hcoeff
  rw[uAkN]
  apply Finset.sum_eq_zero
  intro q hq
  rw[if_neg]
  exact fun he=> hn ⟨q,he⟩
 obtain ⟨q,hj,ha⟩:=hex
 have hjlt:j<p.DY:=by simpa [← hj] using q.1.isLt
 have halt:a+p.k*j<p.DX:=by
  have h:=q.2.1.isLt
  rw[← hj,← ha]
  omega
 refine ⟨hjlt,halt, ?_⟩
 rw[uAkN]
 have hjDZ:j<p.DZ:=by have:=p.hDYDZ;omega
 have hzle:(∑ r:(VarIndex p),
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
theorem uBXb (p:GSParams):
  Fintype.card (VarIndex p) = ∑ j∈Finset.range p.DY,(p.DX-p.k*j)*(p.DZ-j):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=> (p.DX-p.k*j)*(p.DZ-j)) p.DY
theorem uBXQ (p:GSParams):
  Fintype.card (ConIndex p) =
   ∑ i:Fin p.n, ∑ t∈Finset.range (p.m i),(p.m i-t)*(p.DZ-t):=by
 rw[Fintype.card_sigma]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun t=> (p.m i-t)*(p.DZ-t)) (p.m i)
end Generic
end P64GS
end
end ProximityPrize.SubmissionBinaryLower
end
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ukA
open Polynomial MvPolynomial PolynomialDifferential ReedSolomon
open CoreDefinitions ProximityGap ToyProblem
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubi
open scoped BigOperators NNReal Polynomial
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
noncomputable def uep {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F)) (z:F):
  BiPoly F:=
 Φ.map (Polynomial.mapRingHom (evalRingHom z))
noncomputable def ulR {F:Type*} [CommRing F]:
  BiPoly (Polynomial F) →+* DifferentialPolynomial (Polynomial F) 0:=
 eval₂RingHom
  (eval₂RingHom MvPolynomial.C (MvPolynomial.X none))
  (MvPolynomial.X (some 0))
lemma uAap {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F))
  (m:Option (Fin 1) →₀ ℕ):
  (ulR Φ).coeff m=(Φ.coeff (m (some 0))).coeff (m none):=by
 classical
 let a:=m none
 let b:=m (some 0)
 have hm_eq:m=Finsupp.single none a+Finsupp.single (some 0) b:=by
  ext x
  rcases x with _ | x
  ·simp[a]
  ·fin_cases x;simp[b]
 have hsum:ulR Φ =
   ∑ j∈Φ.support, ∑ i∈(Φ.coeff j).support,
    MvPolynomial.monomial (Finsupp.single none i+Finsupp.single (some 0) j)
     ((Φ.coeff j).coeff i):=by
  unfold ulR
  change Polynomial.eval₂ _ _ Φ=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl;intro j _
  change Polynomial.eval₂ _ _ (Φ.coeff j)*_=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  rw[MvPolynomial.monomial_eq,Finsupp.prod_add_index']
  ·simp[Finsupp.prod_single_index,mul_assoc]
  ·intro _;simp
  ·intro _ _ _;rw[pow_add]
 rw[hsum,MvPolynomial.coeff_sum]
 simp_rw[MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 have hfin_eq: ∀ j i,
   (Finsupp.single (none:Option (Fin 1)) i+Finsupp.single (some 0) j=m)↔(j=b∧i=a):=by
  intro j i
  constructor
  ·intro h
   have h1:=congrArg (fun f:Option (Fin 1) →₀ ℕ=> f (some 0)) h
   have h2:=congrArg (fun f:Option (Fin 1) →₀ ℕ=> f none) h
   simp only[Finsupp.add_apply,Finsupp.single_apply,reduceCtorEq, ↓reduceIte,zero_add,add_zero] at h1 h2
   exact ⟨h1,h2⟩
  ·rintro ⟨rfl,rfl⟩;exact hm_eq.symm
 simp_rw[hfin_eq]
 by_cases hb:b∈Φ.support
 ·rw[Finset.sum_eq_single b]
  ·by_cases ha:a∈(Φ.coeff b).support
   ·rw[Finset.sum_eq_single a]
    ·simp[a,b]
    ·intro i _ hne;simp[hne]
    ·intro h;exact absurd ha h
   ·have h0:(Φ.coeff b).coeff a=0:=by simpa [Polynomial.mem_support_iff] using ha
    rw[h0]
    apply Finset.sum_eq_zero;intro i hi
    have hne:i≠a:=fun h=> ha (h ▸ hi)
    simp[hne]
  ·intro j _ hne
   apply Finset.sum_eq_zero;intro i _;simp[hne]
  ·intro h;exact absurd hb h
 ·have h0:Φ.coeff b=0:=by simpa [Polynomial.mem_support_iff] using hb
  rw[h0,Polynomial.coeff_zero]
  apply Finset.sum_eq_zero;intro j hj
  apply Finset.sum_eq_zero;intro i _
  have hne:j≠b:=fun h=> hb (h ▸ hj)
  simp[hne]
lemma uAZ8 {F:Type*} [CommRing F] {Φ:BiPoly (Polynomial F)} (hΦ:Φ≠0):
  ulR Φ≠0:=by
 intro h0
 apply hΦ
 apply Polynomial.ext;intro j
 apply Polynomial.ext;intro i
 have hm:=congrArg (fun p:DifferentialPolynomial (Polynomial F) 0=>
  p.coeff (Finsupp.single none i+Finsupp.single (some 0) j)) h0
 rw[uAap] at hm
 simpa using hm
lemma uAcu {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F)):
  (ulR Φ).degreeOf (some 0)≤Φ.natDegree:=by
 rw[MvPolynomial.degreeOf_eq_sup]
 apply Finset.sup_le
 intro m hm
 have hne:(ulR Φ).coeff m≠0:=MvPolynomial.mem_support_iff.mp hm
 rw[uAap] at hne
 have hne_j:Φ.coeff (m (some 0))≠0:=fun h=> hne (by simp[h])
 exact le_natDegree_of_ne_zero hne_j
lemma uAan {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F))
  {H:ℕ} (hH: ∀ j i,((Φ.coeff j).coeff i).natDegree≤H):
  MvPolynomial.CoeffNatDegreeLE (ulR Φ) H:=by
 intro m
 rw[uAap]
 exact hH (m (some 0)) (m none)
theorem uAc9 {F:Type*} [CommRing F]
  (Φ:BiPoly (Polynomial F)) (z:F) (P:Polynomial F):
  differentialSpecialization (challengeSpecialization (ulR Φ) z) P =
   (uep Φ z).eval P:=by
 induction Φ using Polynomial.induction_on' with
 | add p q hp hq=>
   have h1:ulR (p+q)=ulR p+ulR q:=map_add _ _ _
   have h2:uep (p+q) z=uep p z+uep q z:=by
    unfold uep;simp[Polynomial.map_add]
   rw[h1,h2,Polynomial.eval_add]
   change differentialSpecializationHom P
    (MvPolynomial.map (Polynomial.aeval z).toRingHom (ulR p+ulR q))=_
   rw[map_add,map_add]
   exact congrArg₂ (· + ·) hp hq
 | monomial j a=>
   induction a using Polynomial.induction_on' with
   | add r s hr hs=>
     have h1:Polynomial.monomial j (r+s)=Polynomial.monomial j r+Polynomial.monomial j s:=
      map_add (Polynomial.monomial j) r s
     rw[h1]
     have hm1:ulR (Polynomial.monomial j r+Polynomial.monomial j s) =
       ulR (Polynomial.monomial j r)+ulR (Polynomial.monomial j s):=map_add _ _ _
     have hm2:uep (Polynomial.monomial j r+Polynomial.monomial j s) z =
       uep (Polynomial.monomial j r) z+uep (Polynomial.monomial j s) z:=by
      unfold uep;simp[Polynomial.map_add]
     rw[hm1,hm2,Polynomial.eval_add]
     change differentialSpecializationHom P
      (MvPolynomial.map (Polynomial.aeval z).toRingHom
       (ulR (Polynomial.monomial j r)+ulR (Polynomial.monomial j s)))=_
     rw[map_add,map_add]
     exact congrArg₂ (· + ·) hr hs
   | monomial i c=>
     have hLHS:ulR (Polynomial.monomial j (Polynomial.monomial i c)) =
       MvPolynomial.C c*MvPolynomial.X none^i*MvPolynomial.X (some 0)^j:=by
      unfold ulR
      change Polynomial.eval₂ _ _ (Polynomial.monomial j (Polynomial.monomial i c))=_
      rw[Polynomial.eval₂_monomial]
      change Polynomial.eval₂ _ _ (Polynomial.monomial i c)*_=_
      rw[Polynomial.eval₂_monomial]
     have hRHS:(uep (Polynomial.monomial j (Polynomial.monomial i c)) z).eval P =
       (Polynomial.C (c.eval z)*Polynomial.X^i)*P^j:=by
      unfold uep
      rw[Polynomial.map_monomial]
      change (Polynomial.monomial j (Polynomial.map (Polynomial.evalRingHom z) (Polynomial.monomial i c))).eval P=_
      rw[Polynomial.map_monomial,Polynomial.eval_monomial,
       Polynomial.coe_evalRingHom,← Polynomial.C_mul_X_pow_eq_monomial]
     rw[hLHS,hRHS]
     simp[challengeSpecialization,differentialSpecialization,differentialSpecializationHom]
noncomputable abbrev SquaredCode:
  Set (Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld):=
 Code.interleavedCodeSet (κ:=Fin 2)
  (BinaryIRSProfile.code:Set (Idx→Fin BinaryIRSProfile.interleaving→Fld))
lemma uCZQ {m q t:ℕ} (hm:0 < m) (hq:m*2^t≤q):
  (m:ENNReal)/(q:ENNReal)≤1/2^t:=by
 have hm0:(m:ENNReal)≠0:=by exact_mod_cast hm.ne'
 have hmtop:(m:ENNReal) ≠ ⊤ :=ENNReal.natCast_ne_top m
 have hqE:((m*2^t:ℕ):ENNReal)≤(q:ENNReal):=by exact_mod_cast hq
 have hcast:((m*2^t:ℕ):ENNReal)=(m:ENNReal)*2^t:=by push_cast;ring
 calc
  (m:ENNReal)/(q:ENNReal)
   ≤ (m:ENNReal)/((m*2^t:ℕ):ENNReal):=ENNReal.div_le_div_left hqE _
  _=(m:ENNReal)/((m:ENNReal)*2^t):=by rw[hcast]
  _=(m:ENNReal)*1/((m:ENNReal)*2^t):=by rw[mul_one]
  _=1/2^t:=ENNReal.mul_div_mul_left 1 (2^t) hm0 hmtop
end ukA
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.uzr
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped NNReal
set_option maxRecDepth 65536
set_option exponentiation.threshold 14000
abbrev numerator:ℕ:=79382143
abbrev denominator:ℕ:=268435456
abbrev agreement:ℕ:=1476980
noncomputable abbrev radius:=claimedRadius numerator denominator
theorem admissible:radius∈Set.Ioo (0:ℝ≥0) BinaryIRSProfile.minRelativeDistance:=by
 norm_num[radius,claimedRadius,BinaryIRSProfile.minRelativeDistance]
theorem uBTO {n:ℕ} (h:(Fintype.card BinaryIRSProfile.Index:ℝ)*(1-(radius:ℝ))≤n):
  agreement≤n:=by
 rw[BinaryIRSProfile.card_index] at h
 have h':(1476979:ℝ)<(2097152:ℝ)*(1-(radius:ℝ)):=by
  norm_num[radius,claimedRadius]
 exact_mod_cast h'.trans_le h
/-- Eliminate a common positive denominator before taking the last power. -/
private theorem uBCu (x y a b t n : ℕ) (hb : 0 < b)
    (h : x * b ≤ y * a) (k : a ^ n * t ≤ b ^ n) :
    x ^ n * t ≤ y ^ n := by
  have h₁ := Nat.pow_le_pow_left h n
  rw [Nat.mul_pow, Nat.mul_pow] at h₁
  apply Nat.le_of_mul_le_mul_right (c := b ^ n) _ (Nat.pow_pos hb)
  calc
    x ^ n * t * b ^ n = x ^ n * b ^ n * t := Nat.mul_right_comm _ _ _
    _ ≤ y ^ n * a ^ n * t := Nat.mul_le_mul_right _ h₁
    _ = y ^ n * (a ^ n * t) := Nat.mul_assoc _ _ _
    _ ≤ y ^ n * b ^ n := Nat.mul_le_mul_left _ k

private theorem uDKW (p q a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : p ^ 16 * 2 ^ 8 * b ≤ q ^ 16 * a)
    (k : a ^ 25 * 2 ^ 2 * d ≤ b ^ 25 * c)
    (l : c ^ 32 * 2 ^ 10 ≤ d ^ 32) :
    p ^ 12800 * 2 ^ 6474 ≤ q ^ 12800 := by
  have hk := uBCu (a ^ 25 * 2 ^ 2) (b ^ 25) c d (2 ^ 10) 32 hd k l
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul] at hk
  have hp := uBCu (p ^ 16 * 2 ^ 8) (q ^ 16) a b (2 ^ 74) 800 hb h hk
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul] at hp
  exact hp

private theorem uCPG:
  (189053313:ℕ)^12800*2^6474≤(268435456:ℕ)^12800:=
  uDKW 189053313 268435456 58617947 62500000 805053339 1000000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem uDKX {p q k:ℕ} (hq:0<q)
  (hbound:p^12800*2^k≤q^12800):
  ((p:ℝ≥0)/q)^128≤(2:ℝ≥0)^(-((k:ℝ)/100)):=by
 have hv:(0:ℝ≥0)<q:=by exact_mod_cast hq
 refine le_of_pow_le_pow_left₀ (n:=100) (by decide) zero_le ?_
 rw[← pow_mul,← NNReal.rpow_natCast ((2:ℝ≥0)^(-((k:ℝ)/100))) 100,
   ← NNReal.rpow_mul,show -((k:ℝ)/100)*(↑(100:ℕ):ℝ) = -(k:ℝ) by push_cast;ring,
   NNReal.rpow_neg (2:ℝ≥0) (k:ℝ),NNReal.rpow_natCast,inv_eq_one_div,div_pow,
   div_le_div_iff₀ (pow_pos hv _) (pow_pos (by norm_num) _),one_mul]
 exact_mod_cast hbound
theorem score:(1-radius)^BinaryIRSProfile.repetitions≤claimedError 6474:=by
 have hsmall:radius≤1:=by
  change (79382143:ℝ≥0)/268435456≤1
  rw[div_le_iff₀ (by positivity)]
  norm_num
 have hr:1-radius=(189053313:ℝ≥0)/268435456:=by
  apply NNReal.eq
  rw[NNReal.coe_sub hsmall]
  norm_num[radius,claimedRadius]
 rw[hr]
 exact uDKX (p:=189053313) (q:=268435456) (k:=6474) (by decide) uCPG
end ProximityPrize.SubmissionBinaryLower.uzr
/-! The final protocol bridge at the 64.74-bit radius `79,382,143 / 2^28`,
following PR 694's scalar projection argument. The two hypotheses are the
line exact-agreement bound and the scalar-list bound at `A = 1,476,980`. -/
namespace ProximityPrize.SubmissionBinaryLower.uAnq
open Polynomial MvPolynomial PolynomialDifferential ReedSolomon CoreDefinitions ProximityGap ToyProblem
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ukA
open scoped BigOperators NNReal Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
private abbrev A:ℕ:=uzr.agreement
private abbrev radNum:ℕ:=uzr.numerator
private abbrev radDen:ℕ:=uzr.denominator
private noncomputable abbrev radius:ℝ≥0:=uzr.radius
def ScalarListBound (L:ℕ):Prop:=
 ∀ (u:Idx→Fld) (T:Finset (Polynomial Fld)),
  (∀ p∈T,p.natDegree≤wY ∧
   A≤(Finset.univ.filter fun i:Idx=> p.eval (BinaryIRSProfile.domain i)=u i).card) →
  T.card≤L
private lemma uDKx {F ι α:Type*} [Field F] [Fintype F]
  [Fintype ι] [Nonempty ι] (T':Finset α) (P:α→ι→Polynomial F)
  (hsep: ∀ c1∈T',∀ c2∈T',c1≠c2 → ∃ ab:ι,P c1 ab≠P c2 ab)
  (hsmall:T'.card*(T'.card-1)<Fintype.card F):
  ∃ w:ι→F,Set.InjOn (fun c=> ∑ ab:ι,Polynomial.C (w ab)*P c ab) (T':Set α):=by
 classical
 let W:=ι→F
 let badPair (c1 c2:α):Finset W:=
  Finset.univ.filter fun w:W=>
   (∑ ab:ι,Polynomial.C (w ab)*P c1 ab)=(∑ ab:ι,Polynomial.C (w ab)*P c2 ab)
 have hbad_card: ∀ c1∈T',∀ c2∈T',c1≠c2 →
   (badPair c1 c2).card*Fintype.card F≤Fintype.card W:=by
  intro c1 hc1 c2 hc2 hne
  obtain ⟨ab0,hab0⟩:=hsep c1 hc1 c2 hc2 hne
  let proj:W→({ ab:ι // ab≠ab0 }→F):=fun w x=> w x.1
  have hinj:Set.InjOn proj (badPair c1 c2:Set W):=by
   intro w1 hw1 w2 hw2 hproj
   have h1:(∑ ab:ι,Polynomial.C (w1 ab)*(P c1 ab-P c2 ab))=0:=by
    have hm:=(Finset.mem_filter.mp (Finset.mem_coe.mp hw1)).2
    simp_rw[mul_sub];rw[Finset.sum_sub_distrib,sub_eq_zero];exact hm
   have h2:(∑ ab:ι,Polynomial.C (w2 ab)*(P c1 ab-P c2 ab))=0:=by
    have hm:=(Finset.mem_filter.mp (Finset.mem_coe.mp hw2)).2
    simp_rw[mul_sub];rw[Finset.sum_sub_distrib,sub_eq_zero];exact hm
   have hdiff:(∑ ab:ι,Polynomial.C (w1 ab-w2 ab)*(P c1 ab-P c2 ab))=0:=by
    simp_rw[map_sub,sub_mul];rw[Finset.sum_sub_distrib,h1,h2,sub_self]
   rw[Finset.sum_eq_single ab0] at hdiff
   ·have hzero:=(mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab0)
    have hw0:w1 ab0=w2 ab0:=sub_eq_zero.mp (Polynomial.C_eq_zero.mp hzero)
    funext ab
    by_cases h:ab=ab0
    ·rw[h,hw0]
    ·exact congrFun hproj ⟨ab,h⟩
   ·intro ab _ hne_ab
    have heq:w1 ab=w2 ab:=congrFun hproj ⟨ab,hne_ab⟩
    rw[heq,sub_self,map_zero,zero_mul]
   ·intro h;exact absurd (Finset.mem_univ _) h
  have hle:=Finset.card_le_card_of_injOn proj (fun _ _=> Finset.mem_univ _) hinj
  have hcardW:Fintype.card W=Fintype.card ({ ab:ι // ab≠ab0 }→F)*Fintype.card F:=by
   simp only[W,Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_unique]
   have hpos:1≤Fintype.card ι:=Fintype.card_pos
   rw[← pow_succ,Nat.sub_add_cancel hpos]
  rw[hcardW]
  exact Nat.mul_le_mul_right _ (by simpa only [Finset.card_univ] using hle)
 let pairs:=(T' ×ˢ T').filter fun p=> p.1≠p.2
 have hpairs_card:pairs.card≤T'.card*(T'.card-1):=by
  have h1:pairs.card+T'.card=(T' ×ˢ T').card:=by
   have hdisj:Disjoint pairs ((T' ×ˢ T').filter fun p=> p.1=p.2):=by
    rw[Finset.disjoint_left];intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
   have hunion:pairs ∪ ((T' ×ˢ T').filter fun p=> p.1=p.2)=T' ×ˢ T':=by
    ext p;simp only[pairs,Finset.mem_union,Finset.mem_filter]
    by_cases he:p.1=p.2<;>simp[he]
   have hdiag:((T' ×ˢ T').filter fun p=> p.1=p.2).card=T'.card:=by
    rw[show ((T' ×ˢ T').filter fun p=> p.1=p.2)=T'.image (fun c=> (c,c)) from by
     ext ⟨a,b⟩;simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_image,Prod.mk.injEq]
     constructor
     ·rintro ⟨⟨ha,_⟩,rfl⟩;exact ⟨a,ha,rfl,rfl⟩
     ·rintro ⟨c,hc,rfl,rfl⟩;exact ⟨⟨hc,hc⟩,rfl⟩]
    exact Finset.card_image_of_injective _ (fun _ _ h=> (Prod.mk.inj h).1)
   rw[← hdiag,← Finset.card_union_of_disjoint hdisj,hunion]
  rw[Finset.card_product] at h1
  cases hT:T'.card with
  | zero=> rw[hT] at h1;omega
  | succ k=> rw[hT] at h1;simp only[Nat.add_sub_cancel];nlinarith
 let allBad:=pairs.biUnion fun p=> badPair p.1 p.2
 have hallBad_lt:allBad.card<Fintype.card W:=by
  have h1:allBad.card*Fintype.card F≤pairs.card*Fintype.card W:=by
   calc
    allBad.card*Fintype.card F
     ≤ (∑ p∈pairs,(badPair p.1 p.2).card)*Fintype.card F:=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p∈pairs,(badPair p.1 p.2).card*Fintype.card F:=Finset.sum_mul _ _ _
    _ ≤ ∑ _p∈pairs,Fintype.card W:=Finset.sum_le_sum fun p hp=> by
      have hmem:=Finset.mem_filter.mp hp
      have hprod:=Finset.mem_product.mp hmem.1
      exact hbad_card p.1 hprod.1 p.2 hprod.2 hmem.2
    _=pairs.card*Fintype.card W:=by simp
  have hWpos:0<Fintype.card W:=Fintype.card_pos
  have h2:pairs.card*Fintype.card W<Fintype.card F*Fintype.card W:=
   Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hpairs_card hsmall) hWpos
  have h3:allBad.card*Fintype.card F<Fintype.card W*Fintype.card F:=by linarith
  exact Nat.lt_of_mul_lt_mul_right h3
 have hex_w: ∃ w:W,w ∉ allBad:=by
  by_contra hall;push Not at hall
  have hsub:(Finset.univ:Finset W) ⊆ allBad:=fun w _=> hall w
  have:=Finset.card_le_card hsub
  rw[Finset.card_univ] at this
  omega
 obtain ⟨w,hw⟩:=hex_w
 refine ⟨w,fun c1 hc1 c2 hc2 heq=> ?_⟩
 by_contra hne
 apply hw
 exact Finset.mem_biUnion.mpr ⟨(c1,c2),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc1,hc2⟩,hne⟩,
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩⟩
theorem uCR1 {L:ℕ} (hScalar:ScalarListBound L)
  (hLsmall:(L+1)*L<Fintype.card Fld):
  Code.Lambda SquaredCode (radius:ℝ)≤(L:ℕ∞):=by
 classical
 apply Code.Lambda_le_of_forall_finset_card_le
 intro received T hT
 by_contra hgt
 push Not at hgt
 obtain ⟨T',hT'sub,hT'card⟩:=Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
 have hpoly: ∀ c∈T',∀ (a:Fin 2) (b:Fin BinaryIRSProfile.interleaving),
   ∃ p:Polynomial Fld,p.natDegree≤wY∧∀ i:Idx,p.eval (BinaryIRSProfile.domain i)=c i a b:=by
  intro c hc a b
  have hmem:c∈SquaredCode:=(Code.mem_closeCodewordsRel_iff.mp (hT c (hT'sub hc))).1
  have hrow:(fun i=> c i a)∈(BinaryIRSProfile.code:Set _):=hmem a
  change (fun i=> c i a)∈ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
   BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving at hrow
  have hbase:(fun i=> c i a b)∈ReedSolomon.code BinaryIRSProfile.domain BinaryIRSProfile.baseDimension:=by
   rw[← BinaryIRSProfile.totalDimension_div_interleaving]
   exact hrow b
  rw[ReedSolomon.mem_code_iff_exists_polynomial] at hbase
  obtain ⟨p,hpdeg,hpeq⟩:=hbase
  refine ⟨p, ?_, ?_⟩
  ·by_cases hp0:p=0
   ·simp[hp0]
   ·have hlt:p.natDegree<BinaryIRSProfile.baseDimension:=
     (Polynomial.natDegree_lt_iff_degree_lt hp0).2 hpdeg
    norm_num[BinaryIRSProfile.baseDimension,wY] at hlt ⊢;omega
  ·intro i
   have:=congrFun hpeq i
   simpa [ReedSolomon.evalOnPoints] using this.symm
 let P (c:Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld)
   (ab:Fin 2 × Fin BinaryIRSProfile.interleaving):Polynomial Fld:=
  if hc:c∈T' then Classical.choose (hpoly c hc ab.1 ab.2) else 0
 have hPspec: ∀ c∈T',∀ (ab:Fin 2 × Fin BinaryIRSProfile.interleaving),(P c ab).natDegree≤wY ∧
   ∀ i:Idx,(P c ab).eval (BinaryIRSProfile.domain i)=c i ab.1 ab.2:=by
  intro c hc ab;simp only[P,dite_eq_left,hc];exact Classical.choose_spec (hpoly c hc ab.1 ab.2)
 have hsep: ∀ c1∈T',∀ c2∈T',c1≠c2 →
   ∃ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,P c1 ab≠P c2 ab:=by
  intro c1 hc1 c2 hc2 hne
  by_contra hall;push Not at hall
  apply hne;funext i a b
  rw[← (hPspec c1 hc1 (a,b)).2 i,← (hPspec c2 hc2 (a,b)).2 i,hall (a,b)]
 have hsmall:T'.card*(T'.card-1)<Fintype.card Fld:=by
  rw[hT'card,Nat.succ_eq_add_one,Nat.add_sub_cancel];exact hLsmall
 have:Nonempty (Fin 2 × Fin BinaryIRSProfile.interleaving):=⟨(0,⟨0,by norm_num[BinaryIRSProfile.interleaving]⟩)⟩
 obtain ⟨w,hinj_comb⟩:=uDKx T' P hsep hsmall
 let u_w:Idx→Fld:=fun i=> ∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,w ab*received i ab.1 ab.2
 let comb (c:Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld):Polynomial Fld:=
  ∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,Polynomial.C (w ab)*P c ab
 let Qset:Finset (Polynomial Fld):=T'.image comb
 have hQcard:Qset.card=L+1:=by
  rw[Finset.card_image_of_injOn hinj_comb,hT'card]
 have hQok: ∀ q∈Qset,q.natDegree≤wY ∧
   A≤(Finset.univ.filter fun i:Idx=> q.eval (BinaryIRSProfile.domain i)=u_w i).card:=by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨c,hcT',rfl⟩
  refine ⟨?_, ?_⟩
  ·refine (natDegree_sum_le _ _).trans (Finset.sup_le fun ab _=> ?_)
   exact (natDegree_C_mul_le _ _).trans (hPspec c hcT' ab).1
  ·have hdist:=(Code.mem_closeCodewordsRel_iff.mp (hT c (hT'sub hcT'))).2
   rw[Code.relHammingDist_coe,BinaryIRSProfile.card_index] at hdist
   have hge_agree:A≤(Finset.univ.filter fun i:Idx=> c i=received i).card:=by
    have hsum:=Code.agree_add_hammingDist (u:=received) (v:=c)
    rw[BinaryIRSProfile.card_index] at hsum
    have hrad:((radius:ℝ≥0):ℝ)=(radNum:ℝ)/(radDen:ℝ):=by
     simp[radius,uzr.radius,claimedRadius,radNum,radDen]
    rw[hrad] at hdist
    have hd_le:(hammingDist received c:ℝ)≤(N:ℝ)*((radNum:ℝ)/(radDen:ℝ)):=by
     rw[div_le_iff₀ (by norm_num)] at hdist
     rw[show ((2097152:ℕ):ℝ)=(N:ℝ) by norm_num[N],mul_comm] at hdist
     exact hdist
    have hd_nat:hammingDist received c≤620172:=by
     have:(N:ℝ)*((radNum:ℝ)/(radDen:ℝ))<620173:=by
      norm_num[N,radNum,radDen]
     have:hammingDist received c<620173:=by exact_mod_cast (lt_of_le_of_lt hd_le this)
     omega
    have hcard_ag:(Finset.univ.filter fun i:Idx=> c i=received i).card =
      2097152-hammingDist received c:=by
     have:(Finset.univ.filter fun i:Idx=> received i=c i).card+hammingDist received c=2097152:=by
      simpa [Code.agree] using hsum
     have heq:(Finset.univ.filter fun i:Idx=> c i=received i) =
       (Finset.univ.filter fun i:Idx=> received i=c i):=by
      ext i;simp[eq_comm]
     rw[heq];omega
    rw[hcard_ag];norm_num[A];omega
   refine hge_agree.trans (Finset.card_le_card fun i hi=> ?_)
   simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
   dsimp[comb,u_w]
   change (evalRingHom (BinaryIRSProfile.domain i))
    (∑ ab:Fin 2 × Fin BinaryIRSProfile.interleaving,Polynomial.C (w ab)*P c ab)=_
   rw[map_sum]
   apply Finset.sum_congr rfl;intro ab _
   change (Polynomial.C (w ab)*P c ab).eval (BinaryIRSProfile.domain i)=_
   rw[Polynomial.eval_mul,Polynomial.eval_C,(hPspec c hcT' ab).2 i,hi]
 have hle:=hScalar u_w Qset hQok
 omega
theorem uDAZ {mcaCap listCap:ℕ}
  (hpos:0 < mcaCap+listCap)
  (hbudget:mcaCap+listCap≤2^64)
  (hLine:LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ))
  (hList:ScalarListBound listCap):
  ProtocolClaim 6474 radNum radDen where
 admissible:=uzr.admissible
 reduction:=by
  have hLsmall:(listCap+1)*listCap<Fintype.card Fld:=by
   rw[show Fintype.card Fld=2^(192:ℕ) from BF64.card_ext3]
   have hle:listCap≤2^64:=by omega
   nlinarith
  have hthresh:A ≤ ⌈(Fintype.card Idx:ℝ)*(1-(radius:ℝ))⌉₊ :=uzr.uBTO (Nat.le_ceil _)
  have hmca:mcaError (AffineLineGenerator Fld) BinaryIRSProfile.code (radius:ℝ) ≤
    (mcaCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
   calc
    _≤mcaError (AffineLineGenerator Fld) BinaryIRSProfile.baseCode (radius:ℝ):=by
      simpa [BinaryIRSProfile.code,BinaryIRSProfile.baseCode,
       ReedSolomon.Interleaved.irsCode,BinaryIRSProfile.totalDimension_div_interleaving] using
       (ProximityGap.mcaError_interleaved_le BinaryIRSProfile.baseCode
        BinaryIRSProfile.interleaving radius (by norm_num[BinaryIRSProfile.interleaving]))
    _≤ENNReal.ofReal ((mcaCap:ℝ)/(Fintype.card Fld:ℝ)):=by
      have hk:BinaryIRSProfile.baseDimension=wY+1:=by norm_num[BinaryIRSProfile.baseDimension,wY]
      simpa [BinaryIRSProfile.baseCode,hk] using
       mcaError_affineLine_le_of_exactAgreement BinaryIRSProfile.domain (mcaCap:ℝ) hLine (radius:ℝ) hthresh
    _=(mcaCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
      rw[ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
       ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  have hLambdaNat:(Code.Lambda SquaredCode (radius:ℝ)).toNat≤listCap:=
   ENat.toNat_le_of_le_natCast (uCR1 hList hLsmall)
  have hListE:
    ((Code.Lambda SquaredCode (radius:ℝ)).toNat:ENNReal)/(Fintype.card Fld:ENNReal) ≤
     (listCap:ENNReal)/(Fintype.card Fld:ENNReal):=
   ENNReal.div_le_div_right (by exact_mod_cast hLambdaNat) _
  have hcert:ToyProblem.certifiedGammaError BinaryIRSProfile.code radius ≤
    (1:ℝ≥0)/2^(128:ℕ):=by
   rw[← ENNReal.coe_le_coe,coe_certifiedGammaError]
   push_cast
   calc
    mcaError (AffineLineGenerator Fld) BinaryIRSProfile.code (radius:ℝ) +
      ((Code.Lambda
       ((BinaryIRSProfile.code ^⋈ (Fin 2):
        ModuleCode Idx Fld (Fin 2→Fin BinaryIRSProfile.interleaving→Fld)):
        Set (Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld))
       (radius:ℝ)).toNat:ENNReal)/(Fintype.card Fld:ENNReal)
     ≤ (mcaCap:ENNReal)/(Fintype.card Fld:ENNReal) +
      (listCap:ENNReal)/(Fintype.card Fld:ENNReal):=by
       apply add_le_add hmca;simpa [SquaredCode] using hListE
    _=((mcaCap+listCap:ℕ):ENNReal)/(Fintype.card Fld:ENNReal):=by
       rw[← ENNReal.add_div];push_cast;rfl
    _≤(1:ENNReal)/2^(128:ℕ):=by
       apply uCZQ hpos
       rw[show Fintype.card Fld=2^(192:ℕ) from BF64.card_ext3]
       calc
        (mcaCap+listCap)*2^128≤2^64*2^128:=Nat.mul_le_mul_right _ hbudget
        _=2^192:=by norm_num
  have hred:ToyProblem.certifiedGammaError BinaryIRSProfile.code radius≤reductionTarget:=
   hcert.trans (by norm_num[reductionTarget,ProximityGap.prizeThreshold,div_le_iff₀])
  have hr:claimedRadius radNum radDen=radius:=rfl
  have hc:ReedSolomon.Interleaved.irsCode BinaryIRSProfile.domain
    BinaryIRSProfile.totalDimension BinaryIRSProfile.interleaving=BinaryIRSProfile.code:=rfl
  rw[ToyProblem.Impl.IRS.certifiedGammaError,hr,hc]
  exact hred
 score:=uzr.score
end ProximityPrize.SubmissionBinaryLower.uAnq
end
section
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uoN
open Polynomial BCHKSSubstitutionVanish usk
section Helpers
variable {F:Type} [Field F]
noncomputable def urG (Q:Polynomial (Polynomial (Polynomial F))) (x₀:F):
  Polynomial (Polynomial F):=
 Polynomial.map (Polynomial.evalRingHom (Polynomial.C x₀)) Q
noncomputable def biEval (H:Polynomial (Polynomial F)) (y z:F):F:=
 Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom z) H)
lemma uCA0 (A:Polynomial (Polynomial F)) (x z:F):
  Polynomial.eval x (Polynomial.map (Polynomial.evalRingHom z) A) =
   Polynomial.eval z (Polynomial.eval (Polynomial.C x) A):=by
 induction A using Polynomial.induction_on' with
 | add A B hA hB=> simp[hA,hB]
 | monomial n a=> simp[Polynomial.map_monomial,Polynomial.eval_monomial]
lemma uAEs (Q:Polynomial (Polynomial (Polynomial F)))
  (P:Polynomial F) (x₀ z:F):
  Polynomial.eval x₀ (triEval Q z P) =
   biEval (urG Q x₀) (Polynomial.eval x₀ P) z:=by
 induction Q using Polynomial.induction_on' with
 | add Q R hQ hR=>
   calc
    Polynomial.eval x₀ (triEval (Q+R) z P) =
      Polynomial.eval x₀ (triEval Q z P) +
       Polynomial.eval x₀ (triEval R z P):=by simp[triEval,specializeZ]
    _=biEval (urG Q x₀) (Polynomial.eval x₀ P) z +
       biEval (urG R x₀) (Polynomial.eval x₀ P) z:=by rw[hQ,hR]
    _=biEval (urG (Q+R) x₀) (Polynomial.eval x₀ P) z:=by
       simp[urG,biEval]
 | monomial n A=>
   simp[triEval,specializeZ,urG,biEval,Polynomial.map_monomial,
    Polynomial.eval_monomial,uCA0]
theorem uAGa (c:Polynomial (Polynomial F)) (x:F) (D:ℕ)
  (h: ∀ a,(c.coeff a).natDegree≤D):(c.eval (Polynomial.C x)).natDegree≤D:=by
 rw[Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro a _
 rw[← Polynomial.C_pow]
 exact (Polynomial.natDegree_mul_le).trans (by simpa using h a)
theorem uCBa [Fintype F] (p:Polynomial (RatFunc F)) (hne:p≠0)
  (hdeg:p.natDegree<Fintype.card F):
  ∃ x₀:F,Polynomial.eval (algebraMap F (RatFunc F) x₀) p≠0:=by
 by_contra hgood
 push Not at hgood
 exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
  p (FaithfulSMul.algebraMap_injective F (RatFunc F)) hgood hdeg)
theorem u7K {P H:F[X]} {m n:ℕ} {y:F}
  (hPdeg:P.natDegree≤m) (hHdeg:H.natDegree≤n)
  (hsize:0 < m+n) (hP:P.eval y=0) (hH:H.eval y=0):
  Polynomial.resultant P H m n=0:=by
 by_cases hne:P≠0∨H≠0
 ·have hstd:Polynomial.resultant P H=0:=by
   rw[Polynomial.resultant_eq_zero_iff]
   refine ⟨hne, ?_⟩
   rintro ⟨a,b,hab⟩
   have heval:=congrArg (fun q:F[X]=> q.eval y) hab
   simp[Polynomial.eval_add,Polynomial.eval_mul,hP,hH] at heval
  have hm:P.natDegree+(m-P.natDegree)=m:=Nat.add_sub_of_le hPdeg
  have hn:H.natDegree+(n-H.natDegree)=n:=Nat.add_sub_of_le hHdeg
  rw[← hm,← hn,Polynomial.resultant_add_left_deg]
  ·rw[Polynomial.resultant_add_right_deg]
   ·simp[hstd]
   ·exact le_rfl
  ·exact le_rfl
 ·push Not at hne
  rcases hne with ⟨rfl,rfl⟩
  rcases m with _ | m<;>rcases n with _ | n<;>simp_all
end Helpers
section LemmaR
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
theorem uASO (R G:Polynomial (Polynomial (Polynomial F)))
  (hirr:Irreducible R) (hpos:0<R.natDegree) (hndvd: ¬ R∣G)
  (DZR DZG DX:ℕ)
  (hZR: ∀ j a,((R.coeff j).coeff a).natDegree≤DZR)
  (hZG: ∀ j a,((G.coeff j).coeff a).natDegree≤DZG)
  (hXR: ∀ j,(R.coeff j).natDegree≤DX) (hXG: ∀ j,(G.coeff j).natDegree≤DX)
  (hF:(G.natDegree+R.natDegree)*DX<Fintype.card F)
  (S:Finset F) (P:F→Polynomial F)
  (hvan: ∀ z∈S,triEval R z (P z)=0∧triEval G z (P z)=0):
  S.card≤G.natDegree*DZR+R.natDegree*DZG:=by
 classical
 let m:=R.natDegree
 let n:=G.natDegree
 have hprim:R.IsPrimitive:=hirr.isPrimitive (by omega)
 let A:=Polynomial (Polynomial F)
 let K:=FractionRing A
 have hinj:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 let RK:K[X]:=R.map (algebraMap A K)
 let GK:K[X]:=G.map (algebraMap A K)
 have hirrK:Irreducible RK:=hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
 have hnotK: ¬ RK∣GK:=fun h=> hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
 have hcop:IsCoprime RK GK:=by
  by_contra hnot
  exact hnotK ((hirrK.dvd_iff_not_isCoprime).2 hnot)
 have hresK:RK.resultant GK≠0:=Polynomial.resultant_ne_zero RK GK hcop
 have hRKdeg:RK.natDegree=m:=Polynomial.natDegree_map_eq_of_injective hinj R
 have hGKdeg:GK.natDegree=n:=Polynomial.natDegree_map_eq_of_injective hinj G
 have hRes:Polynomial.resultant R G m n≠0:=by
  intro hz
  apply hresK
  have hmap:=Polynomial.resultant_map_map R G m n (algebraMap A K)
  rw[hz,map_zero] at hmap
  change RK.resultant GK RK.natDegree GK.natDegree=0
  rw[hRKdeg,hGKdeg]
  exact hmap
 have hResdeg:(Polynomial.resultant R G m n).natDegree≤n*DX+m*DX:=
  Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R G m n DX DX hXR hXG
 let g:Polynomial F →+* RatFunc F:=algebraMap _ _
 have hg:Function.Injective g:=IsFractionRing.injective _ _
 have hpne:(Polynomial.resultant R G m n).map g≠0:=(Polynomial.map_ne_zero_iff hg).mpr hRes
 have hpdeg:((Polynomial.resultant R G m n).map g).natDegree<Fintype.card F:=by
  rw[Polynomial.natDegree_map_eq_of_injective hg]
  calc
   _≤n*DX+m*DX:=hResdeg
   _=(n+m)*DX:=by ring
   _<_:=hF
 obtain ⟨x₁,hx₁⟩:=uCBa _ hpne hpdeg
 let Res₁:Polynomial F:=(Polynomial.resultant R G m n).eval (Polynomial.C x₁)
 have hRes₁:Res₁≠0:=by
  intro hz
  apply hx₁
  rw[← Polynomial.eval₂_eq_eval_map]
  have heq:g (Polynomial.C x₁)=algebraMap F (RatFunc F) x₁:=by simp[g]
  rw[← heq,Polynomial.eval₂_hom]
  change g Res₁=0
  rw[hz,map_zero]
 have hRes₁eq:Res₁=Polynomial.resultant (urG R x₁) (urG G x₁) m n:=by
  simp only[Res₁,urG]
  rw[← Polynomial.coe_evalRingHom,← Polynomial.resultant_map_map]
 have hZR': ∀ j,((urG R x₁).coeff j).natDegree≤DZR:=by
  intro j
  simp only[urG,Polynomial.coeff_map,Polynomial.coe_evalRingHom]
  exact uAGa _ x₁ DZR (hZR j)
 have hZG': ∀ j,((urG G x₁).coeff j).natDegree≤DZG:=by
  intro j
  simp only[urG,Polynomial.coeff_map,Polynomial.coe_evalRingHom]
  exact uAGa _ x₁ DZG (hZG j)
 have hRes₁deg:Res₁.natDegree≤n*DZR+m*DZG:=by
  rw[hRes₁eq]
  exact Polynomial.natDegree_resultant_le_of_coeff_natDegree_le _ _ m n DZR DZG hZR' hZG'
 have hroot: ∀ z∈S,Res₁.eval z=0:=by
  intro z hz
  rw[hRes₁eq,← Polynomial.coe_evalRingHom,← Polynomial.resultant_map_map]
  apply u7K (y:=(P z).eval x₁)
  ·exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  ·exact Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  ·omega
  ·have h:=uAEs R (P z) x₁ z
   rw[(hvan z hz).1] at h
   simpa [biEval] using h.symm
  ·have h:=uAEs G (P z) x₁ z
   rw[(hvan z hz).2] at h
   simpa [biEval] using h.symm
 calc
  S.card≤Res₁.roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z hz
    rw[Multiset.mem_toFinset,Polynomial.mem_roots hRes₁]
    exact hroot z hz
  _≤Res₁.roots.card:=Multiset.toFinset_card_le _
  _≤Res₁.natDegree:=Polynomial.card_roots' _
  _≤n*DZR+m*DZG:=hRes₁deg
end LemmaR
section Pairs
variable {F:Type} [Field F] [Fintype F] [DecidableEq F] [NormalizationMonoid F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
omit [Fintype F] in
theorem uDdB (Q R:Tri) (hR:R∈factors Q)
  (h0:R.natDegree=0) (z:F) (P:F[X]) (hRz:triEval R z P=0):
  specializeZ Q z=0:=by
 have hRC:R=C (R.coeff 0):=eq_C_of_natDegree_eq_zero h0
 have hspec:specializeZ R z=0:=by
  have:triEval R z P=Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0):=by
   rw[hRC]
   simp[triEval,specializeZ]
  rw[this] at hRz
  rw[hRC]
  simp[specializeZ,hRz]
 obtain ⟨c,hc⟩:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α:=Tri)
  (Multiset.mem_toFinset.mp hR)
 rw[hc,← uAXQ,map_mul,uAXQ,hspec,zero_mul]
omit [Fintype F] in
theorem uCbx (Q R G:Tri) (hR:R∈factors Q) (hG:G∈factors Q) (hne:R≠G):
  ¬ R∣G:=by
 intro hdvd
 have hR':=Multiset.mem_toFinset.mp hR
 have hG':=Multiset.mem_toFinset.mp hG
 have hRi:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R hR').irreducible
 have hGi:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) G hG').irreducible
 have h:=normalize_eq_normalize hdvd (hRi.dvd_symm hGi hdvd)
 rw[UniqueFactorizationMonoid.normalize_normalized_factor (α:=Tri) R hR',
  UniqueFactorizationMonoid.normalize_normalized_factor (α:=Tri) G hG'] at h
 exact hne h
omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma uASg (R:Tri) (j a:ℕ):
  ((R.coeff j).coeff a).natDegree≤ucT.YZ.uiM R 1:=by
 by_cases hj:R.coeff j=0
 ·simp[hj]
 ·have h1:=ucT.YZ.ukg R 1 j hj
  have h2:=Polynomial.Bivariate.coeff_natDegree_le_degreeX (R.coeff j) a
  omega
omit [Fintype F] [DecidableEq F] [NormalizationMonoid F] in
lemma u32 (R:Tri) (k j:ℕ):
  (R.coeff j).natDegree≤ucT.Weighted.ubm R k:=by
 by_cases hj:R.coeff j=0
 ·simp[hj]
 ·have:=ucT.Weighted.ukg R k j hj
  omega
noncomputable def pairSet (Q:Tri) (S:Finset F) (P:F→F[X]) (e:Tri × Tri):Finset F:=
 (casePair Q S P).filter fun z=> triEval e.1 z (P z)=0∧triEval e.2 z (P z)=0
theorem uBXO (Q:Tri) (hQ:Q≠0) (k:ℕ)
  (hF:2*Q.natDegree*ucT.Weighted.ubm Q k<Fintype.card F)
  (S:Finset F) (P:F→F[X]):
  (casePair Q S P).card≤Q.natDegree*ucT.YZ.uiM Q 1:=by
 classical
 set s:=factors Q
 set hR:Tri→ℕ:=fun R=> R.natDegree
 set dR:Tri→ℕ:=fun R=> ucT.YZ.uiM R 1
 set wQ:=ucT.Weighted.ubm Q k
 have hhle: ∀ R∈s,hR R≤Q.natDegree:=fun R hR'=>
  (Finset.single_le_sum (f:=hR) (fun _ _=> Nat.zero_le _) hR').trans (uAmb Q hQ)
 have hwle: ∀ R∈s,ucT.Weighted.ubm R k≤wQ:=fun R hR'=>
  (Finset.single_le_sum (f:=fun R=> ucT.Weighted.ubm R k)
   (fun _ _=> Nat.zero_le _) hR').trans (uDhC Q hQ k)
 have hpair: ∀ e∈s.offDiag,(pairSet Q S P e).card≤hR e.2*dR e.1+hR e.1*dR e.2:=by
  rintro ⟨R,G⟩ he
  rw[Finset.mem_offDiag] at he
  obtain ⟨hRs,hGs,hne⟩:=he
  by_cases h0:R.natDegree=0
  ·have:pairSet Q S P (R,G) = ∅ :=by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    simp only[pairSet,casePair,Finset.mem_filter] at hz
    exact hz.1.2.1 (uDdB Q R hRs h0 z (P z) hz.2.1)
   simp[this]
  have hirr:=(UniqueFactorizationMonoid.prime_of_normalized_factor (α:=Tri) R
   (Multiset.mem_toFinset.mp hRs)).irreducible
  apply uASO R G hirr (by omega) (uCbx Q R G hRs hGs hne) _ _ wQ
   (uASg R) (uASg G)
   (fun j=> (u32 R k j).trans (hwle R hRs))
   (fun j=> (u32 G k j).trans (hwle G hGs))
  ·have h1:=hhle R hRs
   have h2:=hhle G hGs
   calc
    (G.natDegree+R.natDegree)*wQ≤(2*Q.natDegree)*wQ:=
      Nat.mul_le_mul_right _ (by simp only[hR] at h1 h2;omega)
    _<_:=hF
  ·intro z hz
   simp only[pairSet,Finset.mem_filter] at hz
   exact hz.2
 have hdouble:2*(casePair Q S P).card ≤ ∑ e∈s.offDiag,(pairSet Q S P e).card:=by
  have hcount: ∀ e∈s.offDiag,(pairSet Q S P e).card =
    ∑ z∈casePair Q S P,
     if triEval e.1 z (P z)=0∧triEval e.2 z (P z)=0 then 1 else 0:=by
   intro e _
   rw[pairSet,Finset.card_filter]
  rw[Finset.sum_congr rfl hcount,Finset.sum_comm,
   show 2*(casePair Q S P).card = ∑ z∈casePair Q S P,2 by simp[mul_comm]]
  apply Finset.sum_le_sum
  intro z hz
  rw[← Finset.card_filter]
  have hz':=hz
  simp only[casePair,Finset.mem_filter] at hz'
  obtain ⟨_,_,R,hRs,G,hGs,hne,hR0,hG0⟩:=hz'
  have hsub:({(R,G),(G,R)}:Finset (Tri × Tri)) ⊆
    s.offDiag.filter fun e=> triEval e.1 z (P z)=0∧triEval e.2 z (P z)=0:=by
   intro e he
   simp only[Finset.mem_insert,Finset.mem_singleton] at he
   rcases he with rfl | rfl
   ·simp only[Finset.mem_filter,Finset.mem_offDiag]
    exact ⟨⟨hRs,hGs,hne⟩,hR0,hG0⟩
   ·simp only[Finset.mem_filter,Finset.mem_offDiag]
    exact ⟨⟨hGs,hRs,Ne.symm hne⟩,hG0,hR0⟩
  have hcard:({(R,G),(G,R)}:Finset (Tri × Tri)).card=2:=by
   rw[Finset.card_pair]
   intro h
   exact hne (Prod.ext_iff.mp h).1
  rw[← hcard]
  exact Finset.card_le_card hsub
 have hsym: ∑ e∈s.offDiag,(hR e.2*dR e.1+hR e.1*dR e.2) =
   2 * ∑ e∈s.offDiag,hR e.2*dR e.1:=by
  rw[Finset.sum_add_distrib,two_mul]
  congr 1
  apply Finset.sum_nbij' Prod.swap Prod.swap
  ·intro e he
   simp only[Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at he ⊢
   exact ⟨he.2.1,he.1,fun h=> he.2.2 h.symm⟩
  ·intro e he
   simp only[Finset.mem_offDiag,Prod.fst_swap,Prod.snd_swap] at he ⊢
   exact ⟨he.2.1,he.1,fun h=> he.2.2 h.symm⟩
  ·intro e _;rfl
  ·intro e _;rfl
  ·intro e _;rfl
 have hoff: ∑ e∈s.offDiag,hR e.2*dR e.1≤(∑ R∈s,hR R) * ∑ R∈s,dR R:=by
  calc
   ∑ e∈s.offDiag,hR e.2*dR e.1 ≤ ∑ e∈s ×ˢ s,hR e.2*dR e.1:=
     Finset.sum_le_sum_of_subset_of_nonneg (fun e he=> by
      rw[Finset.mem_offDiag] at he
      exact Finset.mem_product.mpr ⟨he.1,he.2.1⟩) (by simp)
   _=(∑ R∈s,hR R) * ∑ R∈s,dR R:=by
     rw[Finset.sum_product]
     simp only[← Finset.sum_mul,← Finset.mul_sum]
 have hb:=Finset.sum_le_sum hpair
 have hmul:(∑ R∈s,hR R) * ∑ R∈s,dR R≤Q.natDegree*ucT.YZ.uiM Q 1:=
  Nat.mul_le_mul (uAmb Q hQ) (sum_yz_le Q hQ 1)
 rw[hsym] at hb
 omega
end Pairs
end uoN
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace unf
open Polynomial BCHKSSubstitutionVanish ucV uoN
section Line
variable {F:Type} [Field F]
noncomputable def lineEval (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  F[X]:=
 (urG G x).eval y
lemma uCAz (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]) (z:F):
  (lineEval G x y).eval z=biEval (urG G x) (y.eval z) z:=by
 unfold lineEval biEval
 rw[eval_map,← coe_evalRingHom,← Polynomial.eval₂_hom]
lemma uCSn (G:Polynomial (Polynomial (Polynomial F))) (x z:F) (y P:F[X])
  (h0:triEval G z P=0) (hmatch:P.eval x=y.eval z):(lineEval G x y).eval z=0:=by
 rw[uCAz,← hmatch,← uAEs,h0,eval_zero]
lemma uA26 (G:Polynomial (Polynomial (Polynomial F))) (x:F) (y:F[X]):
  lineEval G x y=((lineShift G x y).coeff 0).coeff 0:=by
 rw[uAF9,coeff_zero_eq_eval_zero,eval_comp]
 simp[lineEval,evalXAt,urG]
lemma uCSm {G:Polynomial (Polynomial (Polynomial F))} (hG:G≠0) (x:F)
  (y:F[X]):lineEval G x y=0↔0<lineOrd G x y:=by
 rw[uA26,← Nat.one_le_iff_ne_zero.trans (Nat.pos_iff_ne_zero.symm),
  ← ordGE_iff hG]
 constructor
 ·intro h a b hab
  have ha:a=0:=by omega
  have hb:b=0:=by omega
  subst ha hb
  exact h
 ·intro h
  exact h 0 0 (by omega)
end Line
section Counts
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
noncomputable def lam (ω:ι ↪ F) (y:ι→F[X]) (R:Polynomial (Polynomial (Polynomial F))):
  Finset ι:=
 Finset.univ.filter fun i=> 0<lineOrd R (ω i) (y i)
theorem uDg1 (ω:ι ↪ F) (y:ι→F[X])
  (R:Polynomial (Polynomial (Polynomial F))) (hR:R≠0) (d:ℕ)
  (hdeg: ∀ i,(lineEval R (ω i) (y i)).natDegree≤d) (Vs:Finset F) (P:F→F[X])
  (Az:F→Finset ι) (h0: ∀ z∈Vs,triEval R z (P z)=0)
  (hmatch: ∀ z∈Vs,∀ i∈Az z,(P z).eval (ω i)=(y i).eval z):
  ∑ z∈Vs,(Az z \ lam ω y R).card ≤
   (Finset.univ \ lam ω y R).card*d:=by
 classical
 have hdc: ∑ z∈Vs,(Az z \ lam ω y R).card =
   ∑ i∈Finset.univ \ lam ω y R,(Vs.filter fun z=> i∈Az z).card:=by
  have h1: ∀ z,(Az z \ lam ω y R).card =
    ∑ i∈Finset.univ \ lam ω y R,if i∈Az z then 1 else 0:=by
   intro z
   rw[← Finset.card_filter]
   congr 1
   ext i
   simp[and_comm]
  have h2: ∀ i,(Vs.filter fun z=> i∈Az z).card =
    ∑ z∈Vs,if i∈Az z then 1 else 0:=fun i=> Finset.card_filter _ _
  simp only[h1,h2]
  exact Finset.sum_comm
 rw[hdc,← smul_eq_mul]
 apply Finset.sum_le_card_nsmul
 intro i hi
 have hg:lineEval R (ω i) (y i)≠0:=by
  rw[Ne,uCSm hR]
  simpa [lam] using hi
 calc
  (Vs.filter fun z=> i∈Az z).card≤(lineEval R (ω i) (y i)).roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z hz
    rw[Finset.mem_filter] at hz
    rw[Multiset.mem_toFinset,mem_roots hg,IsRoot.def]
    exact uCSn R (ω i) z (y i) (P z) (h0 z hz.1) (hmatch z hz.1 i hz.2)
  _≤(lineEval R (ω i) (y i)).roots.card:=Multiset.toFinset_card_le _
  _≤(lineEval R (ω i) (y i)).natDegree:=card_roots' _
  _≤_:=hdeg i
end Counts
section FullLine
variable {F:Type} [Field F] [DecidableEq F]
theorem uCAu {R:Polynomial (Polynomial (Polynomial F))} (hirr:Irreducible R)
  (hpos:1≤R.natDegree) (x:F) (y:F[X]) (hfull:lineOrd R x y=R.natDegree):
  ∃ c:F[X],c≠0∧c.natDegree≤ucT.YZ.uiM R 1 ∧
   evalXAt R x=C c*((Polynomial.X:Polynomial (Polynomial F))-C y)^R.natDegree:=by
 have hR0:R≠0:=hirr.ne_zero
 have hE:evalXAt R x≠0:=uAd3 hirr hpos x
 set h:=R.natDegree
 set E':=(evalXAt R x).comp ((Polynomial.X:Polynomial (Polynomial F))+C y)
 have hord:=(ordGE_iff hR0 x y h).mpr hfull.ge
 have hE'deg:E'.natDegree≤h:=by
  simp only[E',natDegree_comp,natDegree_X_add_C,mul_one]
  exact natDegree_map_le
 have hE':E'=C (E'.coeff h)*(Polynomial.X:Polynomial (Polynomial F))^h:=by
  refine Polynomial.ext_iff.2 fun b=> ?_
  rw[coeff_C_mul_X_pow]
  split_ifs with hb
  ·rw[hb]
  ·rcases Nat.lt_or_gt_of_ne hb with hlt | hgt
   ·have:=hord 0 b (by omega)
    rwa [uAF9] at this
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
 have hEeq:evalXAt R x=C (E'.coeff h)*((Polynomial.X:Polynomial (Polynomial F))-C y)^h:=by
  have hinv:evalXAt R x=E'.comp ((Polynomial.X:Polynomial (Polynomial F))-C y):=by
   simp only[E',comp_assoc]
   simp
  rw[hinv,hE']
  simp[mul_comp]
 refine ⟨E'.coeff h, ?_, ?_,hEeq⟩
 ·intro h0
  apply hE
  rw[hEeq,h0]
  simp
 ·have hc:E'.coeff h=(evalXAt R x).coeff h:=by
   rw[hEeq,coeff_C_mul]
   have:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).coeff h=1:=by
    have hm:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).Monic:=(monic_X_sub_C y).pow h
    have hd:(((Polynomial.X:Polynomial (Polynomial F))-C y)^h).natDegree=h:=by
     rw[natDegree_pow,natDegree_X_sub_C,mul_one]
    have:=hm.coeff_natDegree
    rwa [hd] at this
   rw[this,mul_one]
  rw[hc]
  simp only[evalXAt,coeff_map,coe_evalRingHom]
  calc
   ((R.coeff h).eval (C x)).natDegree≤Polynomial.Bivariate.degreeX (R.coeff h):=
     uAGa _ x _
      (fun a=> Polynomial.Bivariate.coeff_natDegree_le_degreeX _ a)
   _≤ucT.YZ.uiM R 1:=by
     by_cases hj:R.coeff h=0
     ·simp[hj,Polynomial.Bivariate.degreeX]
     ·have:=ucT.YZ.ukg R 1 h hj
      omega
theorem uBXT {ι:Type} [DecidableEq ι] (ω:ι ↪ F) (y:ι→F[X])
  {R:Polynomial (Polynomial (Polynomial F))} (hirr:Irreducible R) (hpos:1≤R.natDegree)
  (i:ι) (hfull:lineOrd R (ω i) (y i)=R.natDegree) (Vs:Finset F) (P:F→F[X])
  (Az:F→Finset ι) (h0: ∀ z∈Vs,triEval R z (P z)=0)
  (hAz: ∀ z∈Vs,(P z).eval (ω i)=(y i).eval z→i∈Az z):
  (Vs.filter fun z=> i ∉ Az z).card≤ucT.YZ.uiM R 1:=by
 classical
 obtain ⟨c,hc0,hcdeg,hEeq⟩:=uCAu hirr hpos (ω i) (y i) hfull
 calc
  (Vs.filter fun z=> i ∉ Az z).card≤c.roots.toFinset.card:=by
    apply Finset.card_le_card
    intro z hz
    rw[Finset.mem_filter] at hz
    rw[Multiset.mem_toFinset,mem_roots hc0,IsRoot.def]
    by_contra hcz
    apply hz.2
    apply hAz z hz.1
    have h1:=uAEs R (P z) (ω i) z
    rw[h0 z hz.1,eval_zero] at h1
    have h2:urG R (ω i)=evalXAt R (ω i):=rfl
    rw[h2,hEeq] at h1
    simp only[biEval,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
     map_C,coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_sub,eval_X] at h1
    have:=(mul_eq_zero.mp h1.symm).resolve_left hcz
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp this)
  _≤c.roots.card:=Multiset.toFinset_card_le _
  _≤c.natDegree:=card_roots' _
  _≤_:=hcdeg
end FullLine
section DerivX
variable {A:Type*} [CommRing A]
noncomputable def dXPoly (f:Polynomial (Polynomial A)):Polynomial (Polynomial A):=
 ∑ j∈f.support,Polynomial.monomial j (Polynomial.derivative (f.coeff j))
@[simp] theorem coeff_dXPoly (f:Polynomial (Polynomial A)) (j:ℕ):
  (dXPoly f).coeff j=Polynomial.derivative (f.coeff j):=by
 classical
 simp only[dXPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases hj:j∈f.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro b _ hb
   simp[hb]
  ·intro h
   exact absurd hj h
 ·rw[Finset.sum_eq_zero]
  ·rw[Polynomial.notMem_support_iff.mp hj,Polynomial.derivative_zero]
  ·intro b hb
   have:b≠j:=fun h=> hj (h ▸ hb)
   simp[this]
theorem uA9O (f:Polynomial (Polynomial A)):
  (dXPoly f).natDegree≤f.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[coeff_dXPoly,Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj),
  Polynomial.derivative_zero]
theorem dXPoly_map {B:Type*} [CommRing B] (φ:A →+* B) (f:Polynomial (Polynomial A)):
  (dXPoly f).map (Polynomial.mapRingHom φ) =
   dXPoly (f.map (Polynomial.mapRingHom φ)):=by
 refine Polynomial.ext_iff.2 fun j=> ?_
 simp[Polynomial.coeff_map,Polynomial.derivative_map]
theorem uBlD
  (f:Polynomial (Polynomial A)) (P:Polynomial A) (hf:f.derivative=0):
  Polynomial.derivative (f.eval P)=(dXPoly f).eval P:=by
 rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_self f.natDegree),
  Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (uA9O f)
   (Nat.lt_succ_self f.natDegree)),
  Polynomial.derivative_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[Polynomial.derivative_mul,coeff_dXPoly]
 have hzero:f.coeff j*Polynomial.derivative (P^j)=0:=by
  cases j with
  | zero=> simp
  | succ i=>
   have h:=congrArg (fun g=> g.coeff i) hf
   simp only[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h
   rw[Polynomial.derivative_pow]
   calc
    f.coeff (i+1) *
      (Polynomial.C ((↑(i+1):A))*P^(i+1-1)*Polynomial.derivative P) =
     (f.coeff (i+1)*(↑i+1))*(P^(i+1-1)*Polynomial.derivative P):=by
      rw[Polynomial.C_eq_natCast]
      push_cast
      ring
    _=0:=by rw[h,zero_mul]
 rw[hzero,add_zero]
end DerivX
section Dead
variable {F:Type} [Field F] [Fintype F] [DecidableEq F]
theorem uBkr (R:Polynomial (Polynomial (Polynomial F)))
  (hX:dXPoly R≠0):
  Polynomial.Bivariate.degreeX (dXPoly R)<Polynomial.Bivariate.degreeX R:=by
 classical
 obtain ⟨j₀,hj₀⟩:=Polynomial.support_nonempty.mpr hX
 have hlt: ∀ j∈(dXPoly R).support,
   ((dXPoly R).coeff j).natDegree<Polynomial.Bivariate.degreeX R:=by
  intro j hj
  have hne:(dXPoly R).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  rw[coeff_dXPoly] at hne ⊢
  have hc:R.coeff j≠0:=by
   intro hz
   rw[hz,Polynomial.derivative_zero] at hne
   exact hne rfl
  have hdeg:(R.coeff j).natDegree≠0:=by
   intro hz
   apply hne
   rw[Polynomial.eq_C_of_natDegree_eq_zero hz,Polynomial.derivative_C]
  have h1:=Polynomial.natDegree_derivative_lt hdeg
  have h2:(R.coeff j).natDegree≤Polynomial.Bivariate.degreeX R:=by
   unfold Polynomial.Bivariate.degreeX
   exact Finset.le_sup (f:=fun n=> (R.coeff n).natDegree)
    (Polynomial.mem_support_iff.mpr hc)
  omega
 have hpos:0<Polynomial.Bivariate.degreeX R:=by
  have:=hlt j₀ hj₀
  omega
 unfold Polynomial.Bivariate.degreeX
 exact (Finset.sup_lt_iff (by exact hpos)).mpr hlt
theorem uCbw (R:Polynomial (Polynomial (Polynomial F)))
  (hX:dXPoly R≠0): ¬ R∣dXPoly R:=by
 rintro ⟨M,hM⟩
 have hR:R≠0:=by
  rintro rfl
  simp at hM
  exact hX hM
 have hM0:M≠0:=by
  rintro rfl
  simp at hM
  exact hX hM
 have hdeg:=Polynomial.Bivariate.degreeX_mul R M hR hM0
 rw[← hM] at hdeg
 have:=uBkr R hX
 omega
theorem uAaG (R:Polynomial (Polynomial (Polynomial F)))
  (hirr:Irreducible R) (hpos:0<R.natDegree) (hY:R.derivative=0)
  (hX:dXPoly R≠0) (DX:ℕ) (hXcap: ∀ j,(R.coeff j).natDegree≤DX)
  (hF:2*R.natDegree*DX<Fintype.card F) (S:Finset F) (P:F→Polynomial F)
  (hvan: ∀ z∈S,triEval R z (P z)=0):
  S.card≤2*R.natDegree*ucT.YZ.uiM R 1:=by
 classical
 have hvanD: ∀ z∈S,triEval (dXPoly R) z (P z)=0:=by
  intro z hz
  have h0:=hvan z hz
  have hRz:(R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))).derivative=0:=by
   rw[Polynomial.derivative_map,hY,Polynomial.map_zero]
  have hchain:=uBlD
   (R.map (Polynomial.mapRingHom (Polynomial.evalRingHom z))) (P z) hRz
  rw[← dXPoly_map] at hchain
  unfold triEval specializeZ at h0 ⊢
  rw[← hchain,h0,Polynomial.derivative_zero]
 have hZR: ∀ j a,((R.coeff j).coeff a).natDegree≤ucT.YZ.uiM R 1:=
  uASg R
 have hZD: ∀ j a,(((dXPoly R).coeff j).coeff a).natDegree ≤
   ucT.YZ.uiM R 1:=by
  intro j a
  rw[coeff_dXPoly,Polynomial.coeff_derivative]
  calc
   ((R.coeff j).coeff (a+1)*(↑a+1)).natDegree ≤
     ((R.coeff j).coeff (a+1)).natDegree+((↑a+1:Polynomial F)).natDegree:=
    Polynomial.natDegree_mul_le
   _≤ucT.YZ.uiM R 1+0:=by
    apply Nat.add_le_add (hZR j (a+1))
    rw[show ((↑a+1:Polynomial F))=Polynomial.C ((↑a+1:F)) by simp]
    simp
   _=_:=by simp
 have hXD: ∀ j,((dXPoly R).coeff j).natDegree≤DX:=by
  intro j
  rw[coeff_dXPoly]
  exact (Polynomial.natDegree_derivative_le _).trans (by have:=hXcap j;omega)
 have hnm:=uA9O R
 have hcard:=uASO R (dXPoly R) hirr hpos (uCbw R hX) _ _ DX hZR hZD
  hXcap hXD (by nlinarith) S P (fun z hz=> ⟨hvan z hz,hvanD z hz⟩)
 have:=Nat.mul_le_mul_right (ucT.YZ.uiM R 1) hnm
 nlinarith
end Dead
end unf
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uzz
open Polynomial ReedSolomon ReedSolomon.HiddenDerivative
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
lemma u4u {p:F[X]} {c D:ℕ} (h:p.degree<c) (hc:c≤D+1):
  p.natDegree≤D:=by
 by_cases hp:p=0
 ·simp[hp]
 ·have:=(natDegree_lt_iff_degree_lt hp).mpr h
  omega
end uzz
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u3e
open Polynomial BCHKSSubstitutionVanish ucV unf uzz uiw
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
noncomputable def lineOf (u₀ u₁:ι→F) (i:ι):F[X]:=
 (Polynomial.C (u₀ i):F[X])+Polynomial.X*Polynomial.C (u₁ i)
end u3e
end ProximityPrize.SubmissionBinaryLower
end
end
end
