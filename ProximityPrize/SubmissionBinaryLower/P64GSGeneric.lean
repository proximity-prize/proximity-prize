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
def Mbox (W:ℕ):ℕ:=∑ j∈Finset.range (W/1048575+1),(W-1048575*j+1)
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
private noncomputable def evalConstraint {F:Type} [Field F](x y:Polynomial F)(s t d:ℕ):
  Polynomial (Polynomial (Polynomial F)) →ₗ[F] F where
 toFun Q:=((((Polynomial.Bivariate.shift Q x y).coeff t).coeff s).coeff d)
 map_add' Q R:=by simp[Polynomial.Bivariate.shift]
 map_smul' a Q:=by simp[Polynomial.Bivariate.shift]
private lemma prod_heq {α α' β β':Type} {a:α} {c:α'} {b:β} {d:β'}(e:a ≍ c)(f:b ≍ d):(a,b) ≍ (c,d):=by
 cases e
 cases f
 rfl
noncomputable def polyMap {F:Type} [Field F]:
  ((VarIndex p)→F) →ₗ[F] Polynomial (Polynomial (Polynomial F)):=
 Finsupp.linearCombination F (fun q:(VarIndex p)=>
  Polynomial.monomial (q.1:ℕ)
   (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))) ∘ₗ
  (Finsupp.linearEquivFunOnFinite F F (VarIndex p)).symm.toLinearMap
noncomputable def constraintMap {F:Type} [Field F](ω:Fin p.n ↪ F)(u₀ u₁:Fin p.n→F):
  ((VarIndex p)→F) →ₗ[F] ((ConIndex p)→F):=
 LinearMap.pi (fun q=>
  evalConstraint
   (Polynomial.C (ω q.1))
   (Polynomial.C (u₀ q.1)+Polynomial.X*Polynomial.C (u₁ q.1))
   (q.2.2.1:ℕ) (q.2.1:ℕ) (q.2.2.2:ℕ) ∘ₗ polyMap)
open scoped BigOperators in
lemma uBB0 {F:Type} [Field F](c:(VarIndex p)→F):
  polyMap c = ∑ q:(VarIndex p),c q •
   Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)):=by
 unfold polyMap
 rw[Finsupp.linearCombination_eq_fintype_linearCombination,
  Fintype.linearCombination_apply]
open scoped BigOperators in
lemma uAkN {F:Type} [Field F](c:(VarIndex p)→F)(a j:ℕ):
  ((polyMap c).coeff j).coeff a =
   ∑ q:(VarIndex p),if (q.1:ℕ)=j∧(q.2.1:ℕ)=a then
    Polynomial.monomial (q.2.2:ℕ) (c q) else 0:=by
 classical
 rw[uBB0,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro q hq
 by_cases b:(q.1:ℕ)=j
 ·by_cases d:(q.2.1:ℕ)=a
  ·simp[b,d,Polynomial.smul_monomial]
  ·simp[b,d,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
 ·simp[b,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
open scoped BigOperators in
lemma uC8U {F:Type} [Field F](c:(VarIndex p)→F)(q:(VarIndex p)):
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
  ·have a:(r.2.2:ℕ)≠(q.2.2:ℕ):=by
    intro a
    apply hrq
    apply Sigma.ext (Fin.ext he.1)
    apply prod_heq
    ·apply (Fin.heq_ext_iff (congrArg
      (fun z:Fin p.DY=> p.DX-p.k*(z:ℕ)) (Fin.ext he.1))).mpr
     exact he.2
    ·apply (Fin.heq_ext_iff (congrArg
      (fun z:Fin p.DY=> p.DZ-(z:ℕ)) (Fin.ext he.1))).mpr
     exact a
   rw[if_pos he]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg a]
  ·simp[he]
 ·simp
lemma uC8V {F:Type} [Field F](c:(VarIndex p)→F)(b:c≠0):
  polyMap c≠0:=by
 intro a;apply b;funext q;have h:=uC8U c q;rw[a] at h;simpa using h.symm
structure KernelWitness {F:Type} [Field F](ω:Fin p.n ↪ F)(u₀ u₁:Fin p.n→F) where
 c:(VarIndex p)→F
 c_ne_zero:c≠0
 constraints:constraintMap ω u₀ u₁ c=0
lemma uCBk {F:Type} [Field F](b:Fintype.card (ConIndex p)<Fintype.card (VarIndex p))(ω:Fin p.n ↪ F)(u₀ u₁:Fin p.n→F):Nonempty (KernelWitness ω u₀ u₁):=by
 have a:Module.finrank F ((ConIndex p)→F)<Module.finrank F ((VarIndex p)→F):=by
  simpa only [Module.finrank_fintype_fun_eq_card] using b
 have d:LinearMap.ker (constraintMap ω u₀ u₁) ≠ ⊥ :=
  LinearMap.ker_ne_bot_of_finrank_lt a
 obtain ⟨c,hc,hc0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot d;exact ⟨{ c:=c,c_ne_zero:=hc0,constraints:=hc }⟩
private lemma uCOW {F:Type} [Field F](a h:ℕ)(x:F)(s:ℕ):
  (((Polynomial.monomial a (Polynomial.monomial h 1):
   Polynomial (Polynomial F)).comp
    (Polynomial.X+Polynomial.C (Polynomial.C x))).coeff s) =
   Polynomial.monomial h (x^(a-s)*(a.choose s:F)):=by
 rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_add_C_pow]
 rw[← Polynomial.C_eq_natCast];rw[← map_pow,← map_mul,Polynomial.monomial_mul_C,one_mul]
private lemma uCdP {F:Type} [Field F](x a b:F):
  Polynomial.map
   (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x)))
   (Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C a+Polynomial.X*Polynomial.C b))) =
   Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C a+Polynomial.X*Polynomial.C b)):=by
 simp[Polynomial.coe_compRingHom_apply]
private lemma uApk {F:Type} [Field F](q:(VarIndex p))(x a b:F)(s t:ℕ):
  ((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s =
  Polynomial.monomial (q.2.2:ℕ)
   (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F) *
    ((q.1:ℕ).choose t:F)) *
   (Polynomial.C a+Polynomial.X*Polynomial.C b)^((q.1:ℕ)-t):=by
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
    ((Polynomial.C a+Polynomial.X*Polynomial.C b)^((q.1:ℕ)-t) *
     Polynomial.C ((q.1:ℕ).choose t:F)) =
   (Polynomial.monomial (q.2.2:ℕ)
    (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)) *
     Polynomial.C ((q.1:ℕ).choose t:F)) *
    (Polynomial.C a+Polynomial.X*Polynomial.C b)^((q.1:ℕ)-t):=by ring
  _=_:=by rw[Polynomial.monomial_mul_C]
private lemma uBU1 {F:Type} [Field F](q:(VarIndex p))(x a b:F)(s t:ℕ):
  (((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s).natDegree ≤
   (q.2.2:ℕ)+((q.1:ℕ)-t):=by
 rw[uApk]
 have e:(Polynomial.C a+Polynomial.X*Polynomial.C b).natDegree≤1:=by
  rw[show Polynomial.C a+Polynomial.X*Polynomial.C b =
   Polynomial.C b*Polynomial.X+Polynomial.C a by ring]
  exact Polynomial.natDegree_linear_le
 have d:=Polynomial.natDegree_pow_le_of_le ((q.1:ℕ)-t) e
 have c:=Polynomial.natDegree_monomial_le
  (m:=(q.2.2:ℕ))
  (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)*((q.1:ℕ).choose t:F))
 calc
  _≤(Polynomial.monomial (q.2.2:ℕ)
     (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F) *
      ((q.1:ℕ).choose t:F))).natDegree +
    ((Polynomial.C a+Polynomial.X*Polynomial.C b)^((q.1:ℕ)-t)).natDegree:=
   Polynomial.natDegree_mul_le
  _≤(q.2.2:ℕ)+((q.1:ℕ)-t):=by
   exact add_le_add c (by simpa only [mul_one] using d)
open scoped BigOperators in
private lemma uDLS {F:Type} [Field F](c:(VarIndex p)→F)(x y:Polynomial F)(s t:ℕ):
  ((Polynomial.Bivariate.shift (polyMap c) x y).coeff t).coeff s =
   ∑ q:(VarIndex p),c q •
    ((Polynomial.Bivariate.shift
     (Polynomial.monomial (q.1:ℕ)
      (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
     x y).coeff t).coeff s:=by
 ext d;change evalConstraint x y s t d (polyMap c)=_;rw[uBB0,map_sum];simp only[map_smul]
 change (∑ q:(VarIndex p),c q • evalConstraint x y s t d
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))))=_
 rw[Polynomial.finsetSum_coeff]
 rfl
private lemma uCOI (q:(VarIndex p)):(q.2.2:ℕ)+(q.1:ℕ)<p.DZ:=by
 have h:=q.2.2.isLt;omega
private lemma uDLT {F:Type} [Field F](c:(VarIndex p)→F)(x a b:F)(s t:ℕ)(f:t<p.DZ):
  (((Polynomial.Bivariate.shift (polyMap c)
   (Polynomial.C x)
   (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s).natDegree <
   p.DZ-t:=by
 rw[uDLS]
 show (∑ q:(VarIndex p),c q •
   ((Polynomial.Bivariate.shift
    (Polynomial.monomial (q.1:ℕ)
     (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
    (Polynomial.C x)
    (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s).natDegree<p.DZ-t
 have h:t<p.DZ:=f
 apply lt_of_le_of_lt
 ·show _≤p.DZ-t-1
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro q hq
  by_cases i:t≤(q.1:ℕ)
  ·calc
    _≤(((Polynomial.Bivariate.shift
      (Polynomial.monomial (q.1:ℕ)
       (Polynomial.monomial (q.2.1:ℕ)
        (Polynomial.monomial (q.2.2:ℕ) 1)))
      (Polynomial.C x)
      (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s).natDegree:=
     Polynomial.natDegree_smul_le _ _
    _≤(q.2.2:ℕ)+((q.1:ℕ)-t):=
     uBU1 q x a b s t
    _≤p.DZ-t-1:=by
     have g:=uCOI q
     omega
  ·have e:(q.1:ℕ)<t:=by omega
   rw[uApk]
   have d:(q.1:ℕ).choose t=0:=Nat.choose_eq_zero_of_lt e
   rw[d]
   simp
 ·omega
lemma uBhM {F:Type} [Field F](ω:Fin p.n ↪ F)(u₀ u₁:Fin p.n→F)(c:(VarIndex p)→F)(q:(ConIndex p)):
  constraintMap ω u₀ u₁ c q =
   ((((Polynomial.Bivariate.shift (polyMap c)
    (Polynomial.C (ω q.1))
    (Polynomial.C (u₀ q.1)+Polynomial.X*Polynomial.C (u₁ q.1))).coeff
     (q.2.1:ℕ)).coeff (q.2.2.1:ℕ)).coeff (q.2.2.2:ℕ)):=by
 rfl
private lemma uD1r {F:Type} [Field F](ω:Fin p.n ↪ F)(u₀ u₁:Fin p.n→F)(w:KernelWitness ω u₀ u₁):
  ∀ i s t,s+t<p.m i →
   ((Polynomial.Bivariate.shift (polyMap w.c)
    (Polynomial.C (ω i))
    (Polynomial.C (u₀ i)+Polynomial.X*Polynomial.C (u₁ i))).coeff t).coeff s=0:=by
 intro i s t hst
 apply Polynomial.ext
 intro d
 by_cases e:d<p.DZ-t
 ·let ft:Fin (p.m i):=⟨t,by omega⟩
  have hs:s<p.m i-(ft:ℕ):=by
   apply Nat.lt_sub_of_add_lt
   simpa [ft] using hst
  let q:(ConIndex p):=
   ⟨i,⟨ft,⟨⟨s,hs⟩,⟨d,by simpa [ft] using e⟩⟩⟩⟩
  have a:=congrFun w.constraints q
  simp only[Pi.zero_apply] at a
  rw[uBhM] at a
  exact a
 ·have b:=uDLT w.c (ω i) (u₀ i) (u₁ i) s t
    (by have:=p.hmDZ i;omega)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le b (by omega))
lemma uCBj {F:Type} [Field F](b:Fintype.card (ConIndex p)<Fintype.card (VarIndex p))(ω:Fin p.n ↪ F)(u₀ u₁:Fin p.n→F):
  ∃ Q:Polynomial (Polynomial (Polynomial F)),
   Q≠0 ∧
   (∀ i s t,s+t<p.m i →
    ((Polynomial.Bivariate.shift Q
     (Polynomial.C (ω i))
     (Polynomial.C (u₀ i)+Polynomial.X*Polynomial.C (u₁ i))).coeff t).coeff s=0) ∧
   (∀ j a,((Q.coeff j).coeff a)≠0 →
    j<p.DY∧a+p.k*j<p.DX∧((Q.coeff j).coeff a).natDegree+j<p.DZ):=by
 obtain ⟨w⟩:=uCBk b ω u₀ u₁
 refine ⟨polyMap w.c,uC8V w.c w.c_ne_zero,uD1r ω u₀ u₁ w,?_⟩
 intro j a hcoeff
 have f: ∃ q:(VarIndex p),(q.1:ℕ)=j∧(q.2.1:ℕ)=a:=by
  by_contra hn
  apply hcoeff
  rw[uAkN]
  apply Finset.sum_eq_zero
  intro q hq
  rw[if_neg]
  exact fun he=> hn ⟨q,he⟩
 obtain ⟨q,hj,ha⟩:=f
 have e:j<p.DY:=by simpa [←hj] using q.1.isLt
 have d:a+p.k*j<p.DX:=by
  have h:=q.2.1.isLt
  rw[← hj,← ha]
  omega
 refine ⟨e,d,?_⟩
 rw[uAkN]
 have g:j<p.DZ:=by have:=p.hDYDZ;omega
 have l:(∑ r:(VarIndex p),
   if (r.1:ℕ)=j∧(r.2.1:ℕ)=a then
    Polynomial.monomial (r.2.2:ℕ) (w.c r) else 0).natDegree≤p.DZ-j-1:=by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r hr
  by_cases he:(r.1:ℕ)=j∧(r.2.1:ℕ)=a
  ·rw[if_pos he]
   apply (Polynomial.natDegree_monomial_le (w.c r)).trans
   have o:=r.2.2.isLt
   rw[← he.1]
   omega
  ·rw[if_neg he]
   simp only[Polynomial.natDegree_zero]
   omega
 omega
lemma uBXb (p:GSParams):
  Fintype.card (VarIndex p) = ∑ j∈Finset.range p.DY,(p.DX-p.k*j)*(p.DZ-j):=by
 rw[Fintype.card_sigma];simp only[Fintype.card_prod,Fintype.card_fin];exact Fin.sum_univ_eq_sum_range (fun j=> (p.DX-p.k*j)*(p.DZ-j)) p.DY
lemma uBXQ (p:GSParams):
  Fintype.card (ConIndex p) =
   ∑ i:Fin p.n,∑ t∈Finset.range (p.m i),(p.m i-t)*(p.DZ-t):=by
 rw[Fintype.card_sigma];refine Finset.sum_congr rfl fun i _=> ?_
 rw[Fintype.card_sigma];simp only[Fintype.card_prod,Fintype.card_fin];exact Fin.sum_univ_eq_sum_range (fun t=> (p.m i-t)*(p.DZ-t)) (p.m i)
