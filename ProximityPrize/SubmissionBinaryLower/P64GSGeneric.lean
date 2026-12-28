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
def kDY (W:ℕ):ℕ:= ∑ j∈Finset.range (W/1048575+1),(W-1048575*j+1)
end unz
section
open scoped BigOperators
namespace P64GS
set_option linter.constructorNameAsVariable false
structure GSParams where
 n:ℕ
 k:ℕ
 m:Fin n->ℕ
 DX:ℕ
 DY:ℕ
 DZ:ℕ
 hmDZ: ∀ i,m i<=DZ
 hDYDZ:DY<=DZ
 hDZpos:0<DZ
section Generic
variable (p:GSParams)
abbrev kDW:=Σ j:Fin p.DY,Fin (p.DX-p.k*(j:ℕ)) × Fin (p.DZ-(j:ℕ))
abbrev kDX:=Σ i:Fin p.n,Σ t:Fin (p.m i),Fin (p.m i-(t:ℕ)) × Fin (p.DZ-(t:ℕ))
variable {p}
private noncomputable def a7 {F:Type} [Field F]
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
noncomputable def qPv {F:Type} [Field F]:
  ((kDW p)->F) →ₗ[F] Polynomial (Polynomial (Polynomial F)):=
 Finsupp.linearCombination F (fun q:(kDW p)=>
  Polynomial.monomial (q.1:ℕ)
   (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))) ∘ₗ
  (Finsupp.linearEquivFunOnFinite F F (kDW p)).symm.toLinearMap
noncomputable def qPw {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n->F):
  ((kDW p)->F) →ₗ[F] ((kDX p)->F):=
 LinearMap.pi (fun q=>
  a7
   (Polynomial.C (ω q.1))
   (Polynomial.C (u₀ q.1)+Polynomial.X*Polynomial.C (u₁ q.1))
   (q.2.2.1:ℕ) (q.2.1:ℕ) (q.2.2.2:ℕ) ∘ₗ qPv)
open scoped BigOperators in
theorem qPy {F:Type} [Field F] (c:(kDW p)->F):
  qPv c = ∑ q:(kDW p),c q •
   Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)):=by
 unfold qPv
 rw[Finsupp.linearCombination_eq_fintype_linearCombination,
  Fintype.linearCombination_apply]
open scoped BigOperators in
theorem qPx {F:Type} [Field F] (c:(kDW p)->F) (a j:ℕ):
  ((qPv c).coeff j).coeff a =
   ∑ q:(kDW p),if (q.1:ℕ)=j/\(q.2.1:ℕ)=a then
    Polynomial.monomial (q.2.2:ℕ) (c q) else 0:=by
 classical
 rw[qPy,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro q hq
 by_cases hj:(q.1:ℕ)=j
 ·by_cases ha:(q.2.1:ℕ)=a
  ·simp[hj,ha,Polynomial.smul_monomial]
  ·simp[hj,ha,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
 ·simp[hj,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
open scoped BigOperators in
theorem qPz {F:Type} [Field F] (c:(kDW p)->F) (q:(kDW p)):
  ((((qPv c).coeff (q.1:ℕ)).coeff (q.2.1:ℕ)).coeff (q.2.2:ℕ))=c q:=by
 classical
 rw[qPx]
 change (∑ r∈Finset.univ,(if (r.1:ℕ)=(q.1:ℕ)/\
   (r.2.1:ℕ)=(q.2.1:ℕ) then
   Polynomial.monomial (r.2.2:ℕ) (c r) else 0)).coeff (q.2.2:ℕ)=c q
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single q]
 ·simp
 ·intro r hr hrq
  by_cases he:(r.1:ℕ)=(q.1:ℕ)/\(r.2.1:ℕ)=(q.2.1:ℕ)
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
theorem qPA {F:Type} [Field F] (c:(kDW p)->F) (hc:c≠0):
  qPv c≠0:=by
 intro hQ
 apply hc
 funext q
 have h:=qPz c q
 rw[hQ] at h
 simpa using h.symm
structure KernelWitness {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n->F) where
 c:(kDW p)->F
 c_ne_zero:c≠0
 constraints:qPw ω u₀ u₁ c=0
theorem qPB {F:Type} [Field F]
  (ap:Fintype.card (kDX p)<Fintype.card (kDW p))
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n->F):Nonempty (KernelWitness ω u₀ u₁):=by
 have ao:Module.finrank F ((kDX p)->F)<Module.finrank F ((kDW p)->F):=by
  simpa only [Module.finrank_fintype_fun_eq_card] using ap
 have aq:LinearMap.ker (qPw ω u₀ u₁) ≠ ⊥ :=
  LinearMap.ker_ne_bot_of_finrank_lt ao
 obtain ⟨c,hc,av⟩:=Submodule.exists_mem_ne_zero_of_ne_bot aq
 exact ⟨{ c:=c,c_ne_zero:=av,constraints:=hc }⟩
private theorem a9 {F:Type} [Field F]
  (a h:ℕ) (x:F) (s:ℕ):
  (((Polynomial.monomial a (Polynomial.monomial h 1):
   Polynomial (Polynomial F)).comp
    (Polynomial.X+Polynomial.C (Polynomial.C x))).coeff s) =
   Polynomial.monomial h (x^(a-s)*(a.choose s:F)):=by
 rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_add_C_pow]
 rw[← Polynomial.C_eq_natCast]
 rw[← map_pow,← map_mul,Polynomial.monomial_mul_C,one_mul]
private theorem ab {F:Type} [Field F]
  (x y₀ y₁:F):
  Polynomial.map
   (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x)))
   (Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁))) =
   Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)):=by
 simp[Polynomial.coe_compRingHom_apply]
private theorem a8 {F:Type} [Field F] (q:(kDW p))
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
  Polynomial.map_pow,ab]
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]
 rw[← Polynomial.C_eq_natCast]
 rw[← map_pow,← map_mul,Polynomial.coeff_mul_C]
 rw[Polynomial.coe_compRingHom_apply,a9]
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
private theorem ai {F:Type} [Field F] (q:(kDW p))
  (x y₀ y₁:F) (s t:ℕ):
  (((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s).natDegree<=
   (q.2.2:ℕ)+((q.1:ℕ)-t):=by
 rw[a8]
 have hL:(Polynomial.C y₀+Polynomial.X*Polynomial.C y₁).natDegree<=1:=by
  rw[show Polynomial.C y₀+Polynomial.X*Polynomial.C y₁ =
   Polynomial.C y₁*Polynomial.X+Polynomial.C y₀ by ring]
  exact Polynomial.natDegree_linear_le
 have ap:=Polynomial.natDegree_pow_le_of_le ((q.1:ℕ)-t) hL
 have ao:=Polynomial.natDegree_monomial_le
  (m:=(q.2.2:ℕ))
  (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)*((q.1:ℕ).choose t:F))
 calc
  _<=(Polynomial.monomial (q.2.2:ℕ)
     (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F) *
      ((q.1:ℕ).choose t:F))).natDegree +
    ((Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)^((q.1:ℕ)-t)).natDegree:=
   Polynomial.natDegree_mul_le
  _<=(q.2.2:ℕ)+((q.1:ℕ)-t):=by
   exact add_le_add ao (by simpa only [mul_one] using ap)
open scoped BigOperators in
private theorem aj {F:Type} [Field F] (c:(kDW p)->F)
  (x y:Polynomial F) (s t:ℕ):
  ((Polynomial.Bivariate.shift (qPv c) x y).coeff t).coeff s =
   ∑ q:(kDW p),c q •
    ((Polynomial.Bivariate.shift
     (Polynomial.monomial (q.1:ℕ)
      (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
     x y).coeff t).coeff s:=by
 ext d
 change a7 x y s t d (qPv c)=_
 rw[qPy,map_sum]
 simp only[map_smul]
 change (∑ q:(kDW p),c q • a7 x y s t d
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))))=_
 rw[Polynomial.finsetSum_coeff]
 rfl
private theorem ak (q:(kDW p)):(q.2.2:ℕ)+(q.1:ℕ)<p.DZ:=by
 have h:=q.2.2.isLt
 omega
private theorem al {F:Type} [Field F] (c:(kDW p)->F)
  (x y₀ y₁:F) (s t:ℕ) (ht:t<p.DZ):
  (((Polynomial.Bivariate.shift (qPv c)
   (Polynomial.C x)
   (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s).natDegree <
   p.DZ-t:=by
 rw[aj]
 show (∑ q:(kDW p),c q •
   ((Polynomial.Bivariate.shift
    (Polynomial.monomial (q.1:ℕ)
     (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
    (Polynomial.C x)
    (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s).natDegree<p.DZ-t
 have htDZ:t<p.DZ:=ht
 apply lt_of_le_of_lt
 ·show _<=p.DZ-t-1
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro q hq
  by_cases htj:t<=(q.1:ℕ)
  ·calc
    _<=(((Polynomial.Bivariate.shift
      (Polynomial.monomial (q.1:ℕ)
       (Polynomial.monomial (q.2.1:ℕ)
        (Polynomial.monomial (q.2.2:ℕ) 1)))
      (Polynomial.C x)
      (Polynomial.C y₀+Polynomial.X*Polynomial.C y₁)).coeff t).coeff s).natDegree:=
     Polynomial.natDegree_smul_le _ _
    _<=(q.2.2:ℕ)+((q.1:ℕ)-t):=
     ai q x y₀ y₁ s t
    _<=p.DZ-t-1:=by
     have hsum:=ak q
     omega
  ·have ap:(q.1:ℕ)<t:=by omega
   rw[a8]
   have ao:(q.1:ℕ).choose t=0:=Nat.choose_eq_zero_of_lt ap
   rw[ao]
   simp
 ·omega
theorem qPC {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n->F) (c:(kDW p)->F) (q:(kDX p)):
  qPw ω u₀ u₁ c q =
   ((((Polynomial.Bivariate.shift (qPv c)
    (Polynomial.C (ω q.1))
    (Polynomial.C (u₀ q.1)+Polynomial.X*Polynomial.C (u₁ q.1))).coeff
     (q.2.1:ℕ)).coeff (q.2.2.1:ℕ)).coeff (q.2.2.2:ℕ)):=by
 rfl
private theorem am {F:Type} [Field F]
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n->F) (w:KernelWitness ω u₀ u₁):
  ∀ i s t,s+t<p.m i →
   ((Polynomial.Bivariate.shift (qPv w.c)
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
  let q:(kDX p):=
   ⟨i,⟨ft,⟨⟨s,hs⟩,⟨d,by simpa [ft] using hd⟩⟩⟩⟩
  have ao:=congrFun w.constraints q
  simp only[Pi.zero_apply] at ao
  rw[qPC] at ao
  exact ao
 ·have hdeg:=al w.c (ω i) (u₀ i) (u₁ i) s t
    (by have:=p.hmDZ i;omega)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (by omega))
theorem kDZ {F:Type} [Field F]
  (ao:Fintype.card (kDX p)<Fintype.card (kDW p))
  (ω:Fin p.n ↪ F) (u₀ u₁:Fin p.n->F):
  ∃ Q:Polynomial (Polynomial (Polynomial F)),
   Q≠0/\
   (∀ i s t,s+t<p.m i →
    ((Polynomial.Bivariate.shift Q
     (Polynomial.C (ω i))
     (Polynomial.C (u₀ i)+Polynomial.X*Polynomial.C (u₁ i))).coeff t).coeff s=0)/\
   (∀ j a,((Q.coeff j).coeff a)≠0 →
    j<p.DY/\a+p.k*j<p.DX/\((Q.coeff j).coeff a).natDegree+j<p.DZ):=by
 obtain ⟨w⟩:=qPB ao ω u₀ u₁
 refine ⟨qPv w.c,qPA w.c w.c_ne_zero,am ω u₀ u₁ w,?_⟩
 intro j a hcoeff
 have hex: ∃ q:(kDW p),(q.1:ℕ)=j/\(q.2.1:ℕ)=a:=by
  by_contra hn
  apply hcoeff
  rw[qPx]
  apply Finset.sum_eq_zero
  intro q hq
  rw[if_neg]
  exact fun he=> hn ⟨q,he⟩
 obtain ⟨q,hj,ha⟩:=hex
 have aq:j<p.DY:=by simpa [← hj] using q.1.isLt
 have ap:a+p.k*j<p.DX:=by
  have h:=q.2.1.isLt
  rw[← hj,← ha]
  omega
 refine ⟨aq,ap,?_⟩
 rw[qPx]
 have hjDZ:j<p.DZ:=by have:=p.hDYDZ;omega
 have hzle:(∑ r:(kDW p),
   if (r.1:ℕ)=j/\(r.2.1:ℕ)=a then
    Polynomial.monomial (r.2.2:ℕ) (w.c r) else 0).natDegree<=p.DZ-j-1:=by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r hr
  by_cases he:(r.1:ℕ)=j/\(r.2.1:ℕ)=a
  ·rw[if_pos he]
   apply (Polynomial.natDegree_monomial_le (w.c r)).trans
   have hh:=r.2.2.isLt
   rw[← he.1]
   omega
  ·rw[if_neg he]
   simp only[Polynomial.natDegree_zero]
   omega
 omega
theorem kEa (p:GSParams):
  Fintype.card (kDW p) = ∑ j∈Finset.range p.DY,(p.DX-p.k*j)*(p.DZ-j):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=> (p.DX-p.k*j)*(p.DZ-j)) p.DY
theorem kEb (p:GSParams):
  Fintype.card (kDX p) =
   ∑ i:Fin p.n,∑ t∈Finset.range (p.m i),(p.m i-t)*(p.DZ-t):=by
 rw[Fintype.card_sigma]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun t=> (p.m i-t)*(p.DZ-t)) (p.m i)
