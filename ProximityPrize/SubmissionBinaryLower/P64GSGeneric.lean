import ProximityPrize.SubmissionBinaryLower.P64Charging
import ProximityPrize.Benchmark.BinaryTargetLower
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
namespace unz
open Polynomial Fa BCHKSSubstitutionVanish
open ProximityPrize.Benchmark
local notation "Fld" => ProximityPrize.Benchmark.BinaryIRSProfile.Field
local notation "Idx" => ProximityPrize.Benchmark.BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
def aPH(W:ℕ):ℕ:= ∑ j∈Finset.range (W/1048575+1),(W-1048575*j+1)
end unz
section
open scoped BigOperators
namespace cyN
set_option linter.constructorNameAsVariable false
structure cQ4 where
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
variable (p:cQ4)
abbrev VarIndex:=Σ j:Fin p.DY,Fin (p.DX-p.k*(j:ℕ))×Fin (p.DZ-(j:ℕ))
abbrev bGi:=Σ i:Fin p.n,Σ t:Fin (p.m i),Fin (p.m i-(t:ℕ))×Fin (p.DZ-(t:ℕ))
variable {p}
private noncomputable def emO {F:Type} [Field F]
  (x y:Polynomial F)(s t d:ℕ):
  Polynomial (Polynomial (Polynomial F))→ₗ[F] F where
 toFun Q:=((((Polynomial.Bivariate.shift Q x y).coeff t).coeff s).coeff d)
 map_add' Q R:=by simp[Polynomial.Bivariate.shift]
 map_smul' a Q:=by simp[Polynomial.Bivariate.shift]
private lemma iOm{α α' β β':Type}{a:α}{c:α'}{b:β}{d:β'}
  (e:a ≍ c)(f:b ≍ d):(a,b) ≍ (c,d):=by
 cases e
 cases f
 rfl
noncomputable def btf {F:Type} [Field F]:
  ((VarIndex p)->F)→ₗ[F] Polynomial (Polynomial (Polynomial F)):=
 Finsupp.linearCombination F (fun q:(VarIndex p)=>
  Polynomial.monomial (q.1:ℕ)
   (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))∘ₗ
  (Finsupp.linearEquivFunOnFinite F F (VarIndex p)).symm.toLinearMap
noncomputable def enl {F:Type} [Field F]
  (ω:Fin p.n ↪ F)(a b:Fin p.n->F):
  ((VarIndex p)->F)→ₗ[F] ((bGi p)->F):=
 LinearMap.pi (fun q=>
  emO
   (Polynomial.C (ω q.1))
   (Polynomial.C (a q.1)+Polynomial.X*Polynomial.C (b q.1))
   (q.2.2.1:ℕ) (q.2.1:ℕ) (q.2.2.2:ℕ)∘ₗ btf)
open scoped BigOperators in
lemma hOE{F:Type} [Field F](c:(VarIndex p)->F):
  btf c= ∑ q:(VarIndex p),c q •
   Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)):=by
 unfold btf
 rw[Finsupp.linearCombination_eq_fintype_linearCombination,
  Fintype.linearCombination_apply]
open scoped BigOperators in
lemma fuM{F:Type} [Field F](c:(VarIndex p)->F)(a j:ℕ):
  ((btf c).coeff j).coeff a=
   ∑ q:(VarIndex p),if (q.1:ℕ)=j/\(q.2.1:ℕ)=a then
    Polynomial.monomial (q.2.2:ℕ) (c q) else 0:=by
 classical
 rw[hOE,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro q e
 by_cases b:(q.1:ℕ)=j
 ·by_cases d:(q.2.1:ℕ)=a
  ·simp[b,d,Polynomial.smul_monomial]
  ·simp[b,d,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
 ·simp[b,Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply]
open scoped BigOperators in
lemma lKw{F:Type} [Field F](c:(VarIndex p)->F)(q:(VarIndex p)):
  ((((btf c).coeff (q.1:ℕ)).coeff (q.2.1:ℕ)).coeff (q.2.2:ℕ))=c q:=by
 classical
 rw[fuM]
 change (∑ r∈Finset.univ,(if (r.1:ℕ)=(q.1:ℕ) /\
   (r.2.1:ℕ)=(q.2.1:ℕ) then
   Polynomial.monomial (r.2.2:ℕ) (c r) else 0)).coeff (q.2.2:ℕ)=c q
 rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single q]
 ·simp
 ·intro r e d
  by_cases a:(r.1:ℕ)=(q.1:ℕ)/\(r.2.1:ℕ)=(q.2.1:ℕ)
  ·have b:(r.2.2:ℕ)≠(q.2.2:ℕ):=by
    intro b
    apply d
    apply Sigma.ext (Fin.ext a.1)
    apply iOm
    ·apply(Fin.heq_ext_iff (congrArg
      (fun z:Fin p.DY=>p.DX-p.k*(z:ℕ)) (Fin.ext a.1))).mpr
     exact a.2
    ·apply(Fin.heq_ext_iff (congrArg
      (fun z:Fin p.DY=>p.DZ-(z:ℕ)) (Fin.ext a.1))).mpr
     exact b
   rw[if_pos a]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg b]
  ·simp[a]
 ·simp
lemma lKx{F:Type} [Field F](c:(VarIndex p)->F)(b:c≠0):
  btf c≠0:=by
 intro a
 apply b
 funext q
 have h:=lKw c q
 rw[a] at h
 simpa using h.symm
structure fFN {F:Type} [Field F]
  (ω:Fin p.n ↪ F)(u₀ u₁:Fin p.n->F) where
 c:(VarIndex p)->F
 c_ne_zero:c≠0
 constraints:enl ω u₀ u₁ c=0
lemma lNt{F:Type} [Field F]
  (e:Fintype.card (bGi p)<Fintype.card (VarIndex p))
  (ω:Fin p.n ↪ F)(b d:Fin p.n->F):Nonempty (fFN ω b d):=by
 have a:Module.finrank F ((bGi p)->F)<Module.finrank F ((VarIndex p)->F):=by
  simpa only[Module.finrank_fintype_fun_eq_card] using e
 have f:LinearMap.ker (enl ω b d) ≠ ⊥ :=
  LinearMap.ker_ne_bot_of_finrank_lt a
 obtain⟨c,hc,hc0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot f
 exact⟨{c:=c,c_ne_zero:=hc0,constraints:=hc}⟩
private lemma lXU{F:Type} [Field F]
  (a h:ℕ)(x:F)(s:ℕ):
  (((Polynomial.monomial a (Polynomial.monomial h 1):
   Polynomial (Polynomial F)).comp
    (Polynomial.X+Polynomial.C (Polynomial.C x))).coeff s)=
   Polynomial.monomial h (x^(a-s)*(a.choose s:F)):=by
 rw[Polynomial.monomial_comp,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_add_C_pow]
 rw[<- Polynomial.C_eq_natCast]
 rw[<- map_pow,<- map_mul,Polynomial.monomial_mul_C,one_mul]
private lemma l8p{F:Type} [Field F]
  (x a b:F):
  Polynomial.map
   (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x)))
   (Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C a+Polynomial.X*Polynomial.C b)))=
   Polynomial.X+Polynomial.C
    (Polynomial.C (Polynomial.C a+Polynomial.X*Polynomial.C b)):=by
 simp[Polynomial.coe_compRingHom_apply]
private lemma hFb{F:Type} [Field F](q:(VarIndex p))
  (x a b:F)(s t:ℕ):
  ((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s=
  Polynomial.monomial (q.2.2:ℕ)
   (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F) *
    ((q.1:ℕ).choose t:F)) *
   (Polynomial.C a+Polynomial.X*Polynomial.C b)^((q.1:ℕ)-t):=by
 classical
 unfold Polynomial.Bivariate.shift
 rw[Polynomial.monomial_comp,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,l8p]
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]
 rw[<- Polynomial.C_eq_natCast]
 rw[<- map_pow,<- map_mul,Polynomial.coeff_mul_C]
 rw[Polynomial.coe_compRingHom_apply,lXU]
 rw[<- Polynomial.C_eq_natCast]
 calc
  Polynomial.monomial (q.2.2:ℕ)
    (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)) *
    ((Polynomial.C a+Polynomial.X*Polynomial.C b)^((q.1:ℕ)-t) *
     Polynomial.C ((q.1:ℕ).choose t:F))=
   (Polynomial.monomial (q.2.2:ℕ)
    (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)) *
     Polynomial.C ((q.1:ℕ).choose t:F)) *
    (Polynomial.C a+Polynomial.X*Polynomial.C b)^((q.1:ℕ)-t):=by ring
  _=_:=by rw[Polynomial.monomial_mul_C]
private lemma lhX{F:Type} [Field F](q:(VarIndex p))
  (x a b:F)(s t:ℕ):
  (((Polynomial.Bivariate.shift
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
   (Polynomial.C x)
   (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s).natDegree <=
   (q.2.2:ℕ)+((q.1:ℕ)-t):=by
 rw[hFb]
 have e:(Polynomial.C a+Polynomial.X*Polynomial.C b).natDegree<=1:=by
  rw[show Polynomial.C a+Polynomial.X*Polynomial.C b=
   Polynomial.C b*Polynomial.X+Polynomial.C a by ring]
  exact Polynomial.natDegree_linear_le
 have d:=Polynomial.natDegree_pow_le_of_le ((q.1:ℕ)-t) e
 have c:=Polynomial.natDegree_monomial_le
  (m:=(q.2.2:ℕ))
  (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F)*((q.1:ℕ).choose t:F))
 calc
  _<=(Polynomial.monomial (q.2.2:ℕ)
     (x^((q.2.1:ℕ)-s)*((q.2.1:ℕ).choose s:F) *
      ((q.1:ℕ).choose t:F))).natDegree +
    ((Polynomial.C a+Polynomial.X*Polynomial.C b)^((q.1:ℕ)-t)).natDegree:=
   Polynomial.natDegree_mul_le
  _<=(q.2.2:ℕ)+((q.1:ℕ)-t):=by
   exact add_le_add c (by simpa only[mul_one] using d)
open scoped BigOperators in
private lemma mmO{F:Type} [Field F](c:(VarIndex p)->F)
  (x y:Polynomial F)(s t:ℕ):
  ((Polynomial.Bivariate.shift (btf c) x y).coeff t).coeff s=
   ∑ q:(VarIndex p),c q •
    ((Polynomial.Bivariate.shift
     (Polynomial.monomial (q.1:ℕ)
      (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
     x y).coeff t).coeff s:=by
 ext d
 change emO x y s t d (btf c)=_
 rw[hOE,map_sum]
 simp only[map_smul]
 change (∑ q:(VarIndex p),c q • emO x y s t d
   (Polynomial.monomial (q.1:ℕ)
    (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1))))=_
 rw[Polynomial.finsetSum_coeff]
 rfl
private lemma lXH(q:(VarIndex p)):(q.2.2:ℕ)+(q.1:ℕ)<p.DZ:=by
 have h:=q.2.2.isLt
 omega
private lemma mmP{F:Type} [Field F](c:(VarIndex p)->F)
  (x a b:F)(s t:ℕ)(h:t<p.DZ):
  (((Polynomial.Bivariate.shift (btf c)
   (Polynomial.C x)
   (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s).natDegree <
   p.DZ-t:=by
 rw[mmO]
 show (∑ q:(VarIndex p),c q •
   ((Polynomial.Bivariate.shift
    (Polynomial.monomial (q.1:ℕ)
     (Polynomial.monomial (q.2.1:ℕ) (Polynomial.monomial (q.2.2:ℕ) 1)))
    (Polynomial.C x)
    (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s).natDegree<p.DZ-t
 have g:t<p.DZ:=h
 apply lt_of_le_of_lt
 ·show _<=p.DZ-t-1
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro q k
  by_cases j:t<=(q.1:ℕ)
  ·calc
    _<=(((Polynomial.Bivariate.shift
      (Polynomial.monomial (q.1:ℕ)
       (Polynomial.monomial (q.2.1:ℕ)
        (Polynomial.monomial (q.2.2:ℕ) 1)))
      (Polynomial.C x)
      (Polynomial.C a+Polynomial.X*Polynomial.C b)).coeff t).coeff s).natDegree:=
     Polynomial.natDegree_smul_le _ _
    _<=(q.2.2:ℕ)+((q.1:ℕ)-t):=
     lhX q x a b s t
    _<=p.DZ-t-1:=by
     have f:=lXH q
     omega
  ·have e:(q.1:ℕ)<t:=by omega
   rw[hFb]
   have d:(q.1:ℕ).choose t=0:=Nat.choose_eq_zero_of_lt e
   rw[d]
   simp
 ·omega
lemma lrK{F:Type} [Field F]
  (ω:Fin p.n ↪ F)(a b:Fin p.n->F)(c:(VarIndex p)->F)(q:(bGi p)):
  enl ω a b c q=
   ((((Polynomial.Bivariate.shift (btf c)
    (Polynomial.C (ω q.1))
    (Polynomial.C (a q.1)+Polynomial.X*Polynomial.C (b q.1))).coeff
     (q.2.1:ℕ)).coeff (q.2.2.1:ℕ)).coeff (q.2.2.2:ℕ)):=by
 rfl
private lemma mfY{F:Type} [Field F]
  (ω:Fin p.n ↪ F)(b e:Fin p.n->F)(w:fFN ω b e):
  ∀ i s t,s+t<p.m i ->
   ((Polynomial.Bivariate.shift (btf w.c)
    (Polynomial.C (ω i))
    (Polynomial.C (b i)+Polynomial.X*Polynomial.C (e i))).coeff t).coeff s=0:=by
 intro i s t h
 apply Polynomial.ext
 intro d
 by_cases j:d<p.DZ-t
 ·let g:Fin (p.m i):=⟨t,by omega⟩
  have k:s<p.m i-(g:ℕ):=by
   apply Nat.lt_sub_of_add_lt
   simpa [g] using h
  let q:(bGi p):=
   ⟨i,⟨g,⟨⟨s,k⟩,⟨d,by simpa [g] using j⟩⟩⟩⟩
  have a:=congrFun w.constraints q
  simp only[Pi.zero_apply] at a
  rw[lrK] at a
  exact a
 ·have f:=mmP w.c (ω i) (b i) (e i) s t
    (by have:=p.hmDZ i;omega)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le f (by omega))
lemma lNs{F:Type} [Field F]
  (f:Fintype.card (bGi p)<Fintype.card (VarIndex p))
  (ω:Fin p.n ↪ F)(b d:Fin p.n->F):
  ∃ Q:Polynomial (Polynomial (Polynomial F)),
   Q≠0 /\
   (∀ i s t,s+t<p.m i ->
    ((Polynomial.Bivariate.shift Q
     (Polynomial.C (ω i))
     (Polynomial.C (b i)+Polynomial.X*Polynomial.C (d i))).coeff t).coeff s=0) /\
   (∀ j a,((Q.coeff j).coeff a)≠0 ->
    j<p.DY/\a+p.k*j<p.DX/\((Q.coeff j).coeff a).natDegree+j<p.DZ):=by
 obtain⟨w⟩:=lNt f ω b d
 refine⟨btf w.c,lKx w.c w.c_ne_zero,mfY ω b d w, ?_⟩
 intro j a e
 have u: ∃ q:(VarIndex p),(q.1:ℕ)=j/\(q.2.1:ℕ)=a:=by
  by_contra y
  apply e
  rw[fuM]
  apply Finset.sum_eq_zero
  intro q A
  rw[if_neg]
  exact fun l=>y ⟨q,l⟩
 obtain⟨q,hj,ha⟩:=u
 have o:j<p.DY:=by simpa [<- hj] using q.1.isLt
 have g:a+p.k*j<p.DX:=by
  have h:=q.2.1.isLt
  rw[<- hj,<- ha]
  omega
 refine⟨o,g, ?_⟩
 rw[fuM]
 have v:j<p.DZ:=by have:=p.hDYDZ;omega
 have x:(∑ r:(VarIndex p),
   if (r.1:ℕ)=j/\(r.2.1:ℕ)=a then
    Polynomial.monomial (r.2.2:ℕ) (w.c r) else 0).natDegree<=p.DZ-j-1:=by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r B
  by_cases l:(r.1:ℕ)=j/\(r.2.1:ℕ)=a
  ·rw[if_pos l]
   apply(Polynomial.natDegree_monomial_le (w.c r)).trans
   have z:=r.2.2.isLt
   rw[<- l.1]
   omega
  ·rw[if_neg l]
   simp only[Polynomial.natDegree_zero]
   omega
 omega
lemma lkH(p:cQ4):
  Fintype.card (VarIndex p)= ∑ j∈Finset.range p.DY,(p.DX-p.k*j)*(p.DZ-j):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun j=>(p.DX-p.k*j)*(p.DZ-j)) p.DY
lemma lky(p:cQ4):
  Fintype.card (bGi p)=
   ∑ i:Fin p.n, ∑ t∈Finset.range (p.m i),(p.m i-t)*(p.DZ-t):=by
 rw[Fintype.card_sigma]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 exact Fin.sum_univ_eq_sum_range (fun t=>(p.m i-t)*(p.DZ-t)) (p.m i)
