import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.SubmissionLower.PricePages7114
import ProximityPrize.SubmissionLower.QuinticSupply
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
section
open Gauss MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Sextic

/-- Clear once at the smaller of the two available vertical degrees. -/
def clearing(d w j δ:ℕ):=min w (d+j+δ)
def width(d w j δ:ℕ):=min (w-2*j+(δ-j)) (d-j+2*δ)

theorem clearance{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w):
  2*j≤clearing d w j δ∧clearing d w j δ-2*j+(δ-j)≤width d w j δ:=by
 unfold clearing width
 omega

def increment(a b:ℕ):Fin 3→ℕ:= ![11,2*a,2*b]
def divisor(a b:ℕ):Fin 3→ℕ:= ![5,a,b]
def ceiling(d w A B a b:ℕ):Fin 3→ℕ:= ![d+5*w,A+a*w,B+b*w]

theorem size{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w)(A B a b:ℕ)(x:Fin 3):
  ceiling d (clearing d w j δ) A B a b x-j*increment a b x+(δ-j)*divisor a b x ≤
   ceiling (d-j) (width d w j δ) A B a b x:=by
 obtain⟨hle,hwid⟩:=clearance (δ:=δ) hj hw
 have one (n:ℕ):
   n*clearing d w j δ+(δ-j)*n≤j*(2*n)+n*width d w j δ:=by
  have hm:=Nat.mul_le_mul_left n hwid
  rw[Nat.mul_add,Nat.mul_sub] at hm
  have hs:=Nat.mul_le_mul_left n hle
  rw[mul_comm (δ-j),show j*(2*n)=n*(2*j) by ring]
  omega
 fin_cases x
 · simp[ceiling,increment,divisor]
   omega
 · simp[ceiling,increment,divisor]
   have hone:=one a
   have:=Nat.mul_le_mul_left a hle
   rw[show a*(2*j)=j*(2*a) by ring] at this
   omega
 · simp[ceiling,increment,divisor]
   have hone:=one b
   have:=Nat.mul_le_mul_left b hle
   rw[show b*(2*j)=j*(2*b) by ring] at this
   omega

/-- The two tag coordinates use a single base-p expansion. -/
theorem collapse_size{A B p:ℕ}(ha:A<p)(x:ℕ)(hb:B<x):
  A+p*B<p*x:=by
 have h:p*(B+1)≤p*x:=Nat.mul_le_mul_left p hb
 rw[Nat.mul_add,mul_one] at h
 omega

theorem excess{n τ C j k m cut:ℕ}(hc:0<C)
  (ht:n<τ*m+C*j)(hk:τ*cut+C*k≤n)(hj:j≤k):
  C*(k-j)<τ*(m-cut):=by
 rw[Nat.mul_sub,Nat.mul_sub]
 have hh:=Nat.mul_le_mul_left C hj
 omega

end Sextic
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
namespace Sextic

variable{L T:V₃}{Q F:R}{d w A B a b j δ U k:ℕ}

def atom(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ):=
 MvPolynomial.X 0^e 0*T^e 1*MvPolynomial.X 1^e 3*MvPolynomial.X 2^e 4*L^(U-(e 1+2*e 2))

def project(L T:V₃)(U:ℕ):R →ₗ[Ω] Polynomial V₃:=
 (MvPolynomial.basisMonomials (Fin 5) Ω).constr Ω fun e=>
  Polynomial.C (atom L T U e)*Polynomial.X^(e 2)

theorem monomial_project(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ)(c:Ω):
  project L T U (monomial e c) =
   Polynomial.C (C c*atom L T U e)*Polynomial.X^(e 2):=by
 have he:monomial e c=c•(monomial e 1:R):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 have h:project L T U (monomial e 1)=Polynomial.C (atom L T U e)*Polynomial.X^(e 2):=by
  simpa only[project,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 5) Ω).constr_basis Ω
    (fun e=>Polynomial.C (atom L T U e)*Polynomial.X^(e 2)) e
 rw[he,map_smul,h,Algebra.smul_def,map_mul,mul_assoc]
 rfl

theorem project_degree(L T:V₃)(U:ℕ)(Q:R):
  (project L T U Q).natDegree≤degreeOf 2 Q:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n hn
 conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 refine sum_eq_zero fun e he=> ?_
 rw[monomial_project,Polynomial.coeff_C_mul_X_pow]
 have h:e 2<n:=lt_of_le_of_lt (monomial_le_degreeOf 2 he) hn
 split<;>first | rfl | omega

def topSize(a b:ℕ):Fin 3→ℕ:= ![6,a,b]

theorem atom_bound{e:Fin 5 →₀ ℕ}(c:Ω)(x:Fin 3)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤topSize a b x)
  (he:e 0+e 1+e 2≤d)(hw:e 1+2*e 2≤U)(ha:e 3≤A)(hb:e 4≤B):
  degreeOf x (C c*atom L T U e)+e 2*increment a b x≤ceiling d U A B a b x:=by
 unfold atom
 refine(Nat.add_le_add ((degreeOf_mul_le x _ _).trans (Nat.add_le_add (degreeOf_C _ _).le
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
    (degreeOf_pow_le _ _ _) ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (ht x)))))
    (degreeOf_pow_le _ _ _))) (degreeOf_pow_le _ _ _)))
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hl x))))))) (le_refl _)).trans ?_
 · have hmul (n:ℕ):e 1*n+(U-(e 1+2*e 2))*n+e 2*(2*n)=n*U:=by
    rw[show e 2*(2*n)=(2*e 2)*n by ring,←Nat.add_mul,←Nat.add_mul,
     show e 1+(U-(e 1+2*e 2))+2*e 2=U by omega,mul_comm]
   have h₁:=hmul a
   have h₂:=hmul b
   fin_cases x<;>simp[degreeOf_X,divisor,topSize,increment,ceiling]<;>omega

theorem project_bound(hq:Dims Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤topSize a b x)
  (x:Fin 3)(n:ℕ)
  (hn:(project L T (clearing d w j δ) Q).coeff n≠0):
  degreeOf x ((project L T (clearing d w j δ) Q).coeff n)+n*increment a b x ≤
   ceiling d (clearing d w j δ) A B a b x:=by
 let U:=clearing d w j δ
 have formula:(project L T U Q).coeff n =
   ∑e∈Q.support,(project L T U (monomial e (Q.coeff e))).coeff n:=by
  conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 rw[formula] at hn ⊢
 have hterm (e:Fin 5 →₀ ℕ) (he:e∈Q.support):
   degreeOf x (C (Q.coeff e)*atom L T U e)+e 2*increment a b x≤ceiling d U A B a b x:=by
  obtain⟨h₁,h₂,h₃,h₄⟩:=hq e he
  have hz:=(monomial_le_degreeOf 2 he).trans hk
  exact atom_bound _ _ hl ht h₁ (le_min h₂ (by omega)) h₃ h₄
 obtain⟨e,he,he'⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 rw[monomial_project,Polynomial.coeff_C_mul_X_pow] at he'
 have hz:n=e 2:=by split at he'<;>first | contradiction | omega
 have hm:n*increment a b x≤ceiling d U A B a b x:=by
  rw[hz]
  exact le_trans (Nat.le_add_left _ _) (hterm _ he)
 refine(Nat.le_sub_iff_add_le hm).mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
 intro f hf
 rw[monomial_project,Polynomial.coeff_C_mul_X_pow]
 split
 · have h:f 2=n:=by omega
   have h':=hterm f hf
   rw[h] at h'
   exact Nat.le_sub_of_add_le h'
 simp

end Sextic
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
namespace Sextic
variable{F Q:R}{L T:V₃}{d w A B j δ U:ℕ}

def inject(F:R):V₃ →+* Root F:=(AdjoinRoot.of (plane F)).comp η

theorem inject_ne[Fact (Irreducible (plane F))](hl:L≠0):inject F L≠0:=by
 exact(map_ne_zero_iff (AdjoinRoot.of (plane F)) (AdjoinRoot.of (plane F)).injective).mpr
  ((map_ne_zero_iff η (IsFractionRing.injective V₃ Scalar)).mpr hl)

theorem vertical_var(F:R)(i:Fin 5):
  vertical F (MvPolynomial.X i)= ![Polynomial.C (inject F (MvPolynomial.X 0)),Polynomial.C (AdjoinRoot.root (plane F)),
   Polynomial.X,Polynomial.C (inject F (MvPolynomial.X 1)),Polynomial.C (inject F (MvPolynomial.X 2))] i:=by
 by_cases hi:i=2
 · subst i
   change (unpack 2 (MvPolynomial.X 2)).map (residue F)=Polynomial.X
   rw[unpack,aeval_X,if_pos rfl,Polynomial.map_X]
 rw[vertical_free _ (degreeOf_X_of_ne (Ne.symm hi))]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (MvPolynomial.X i)))=_
 rw[plane_X]
 fin_cases i<;>first | rfl | exact False.elim (hi rfl)

theorem vertical_const(F:R)(c:Ω):
  vertical F (C c)=Polynomial.C (inject F (C c)):=by
 rw[vertical_free _ (degreeOf_C ..)]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (algebraMap Ω R c)))=_
 rw[plane.commutes]
 change Polynomial.C (AdjoinRoot.of (plane F) (algebraMap Ω Scalar c))=_
 rw[IsScalarTower.algebraMap_apply Ω V₃ Scalar]
 rfl

theorem vertical_monomial(F:R)(e:Fin 5 →₀ ℕ)(c:Ω):
  vertical F (monomial e c) =
   Polynomial.C (inject F (C c)*inject F (MvPolynomial.X 0)^e 0*AdjoinRoot.root (plane F)^e 1 *
    inject F (MvPolynomial.X 1)^e 3*inject F (MvPolynomial.X 2)^e 4)*Polynomial.X^e 2:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_five]
 simp only[map_mul,map_pow,vertical_var,vertical_const,Matrix.cons_val_zero,
  Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ]
 ring

private theorem scalars{E:Type} [Field E](l t y:E)(hl:l≠0)(h:l*y=t)
  (r s:ℕ)(hs:r+2*s≤U):
  t^r*l^(U-(r+2*s))=l^U*y^r*((l^2)⁻¹)^s:=by
 have hh:l^U=l^(U-(r+2*s))*l^r*(l^2)^s:=by
  rw[←pow_mul,←pow_add,←pow_add,show U-(r+2*s)+r+2*s=U by omega]
 have hn:=pow_ne_zero s (pow_ne_zero 2 hl)
 rw[←h,hh,mul_pow,inv_pow]
 field_simp

theorem project_monomial_eq[Fact (Irreducible (plane F))]
  (e:Fin 5 →₀ ℕ)(c:Ω)(hl:L≠0)
  (hr:inject F L*AdjoinRoot.root (plane F)=inject F T)
  (hu:e 1+2*e 2≤U):
  ((project L T U (monomial e c)).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (inject F L^U) *
   (vertical F (monomial e c)).comp (Polynomial.C ((inject F L^2)⁻¹)*Polynomial.X):=by
 rw[monomial_project,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
  Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,vertical_monomial,
  Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
 change Polynomial.C (inject F (C c*atom L T U e))*Polynomial.X^(e 2)=_
 have key:=scalars _ _ _ (inject_ne hl) hr (e 1) (e 2) hu
 rw[atom]
 simp only[map_mul,map_pow,mul_pow]
 have h:=congrArg (Polynomial.C:Root F →+* Polynomial (Root F)) key
 simp only[map_mul,map_pow] at h
 linear_combination Polynomial.C (inject F (C c))*Polynomial.C (inject F (MvPolynomial.X 0))^e 0 *
  Polynomial.C (inject F (MvPolynomial.X 1))^e 3*Polynomial.C (inject F (MvPolynomial.X 2))^e 4*Polynomial.X^e 2*h

theorem project_eq[Fact (Irreducible (plane F))]
  (hq:Dims Q d w A B)(hk:degreeOf 2 Q≤j+δ)(hl:L≠0)
  (hr:inject F L*AdjoinRoot.root (plane F)=inject F T):
  ((project L T (clearing d w j δ) Q).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (inject F L^clearing d w j δ) *
   (vertical F Q).comp (Polynomial.C ((inject F L^2)⁻¹)*Polynomial.X):=by
 rw[as_sum Q,map_sum,Polynomial.map_sum,Polynomial.map_sum,map_sum,Polynomial.sum_comp,Finset.mul_sum]
 refine Finset.sum_congr rfl fun e he=>project_monomial_eq e _ hl hr ?_
 have h:=(hq e he).1
 have hz:=(monomial_le_degreeOf 2 he).trans hk
 exact le_min (hq e he).2.1 (by omega)

end Sextic
end
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
namespace Sextic
variable{F Q:R}{L T U W:V₃}{a b:ℕ}

def pull:R →ₐ[Ω] V₃:=
 aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 1,MvPolynomial.X 2]

lemma pull_eq(h₁:degreeOf 1 Q=0)(h₂:degreeOf 2 Q=0):
  rename baseSlots (pull Q)=Q:=by
 apply MvPolynomial.hom_congr_vars (f₁:=((rename baseSlots).comp pull).toRingHom)
  (f₂:=RingHom.id R) (p₁:=Q) _ _ rfl
 · ext c:1
   exact((rename baseSlots).comp pull).commutes c
 intro i hi _
 have hi':=mem_vars_iff_degreeOf_ne_zero.mp hi
 change rename baseSlots (pull (MvPolynomial.X i))=MvPolynomial.X i
 rw[pull,aeval_X]
 fin_cases i
 · exact rename_X _ 0
 · exact(hi' h₁).elim
 · exact(hi' h₂).elim
 · exact rename_X _ 1
 exact rename_X _ 2

theorem split_linear(h:Dims Q 6 1 a b):
  ∃L T:V₃,Q=rename baseSlots L*MvPolynomial.X 1+rename baseSlots T ∧
   (∀x,degreeOf x L≤divisor a b x)∧(∀x,degreeOf x T≤topSize a b x):=by
 let f:=unpack 1 Q
 let v:=fun i=>pull (f.coeff i)
 have hv (i):rename baseSlots (v i)=f.coeff i:=
  pull_eq (unpack_clean ..) (Nat.eq_zero_of_le_zero ((h.unpackV (i:=i)).bound.trans (by omega)))
 have hx:f.natDegree≤1:=(unpack_degree ..).trans
  (degreeOf_le_iff.mpr fun e he=>by have:=(h e he).2.1;omega)
 have dim (i:ℕ) (x:Fin 3):degreeOf x (v i)≤(![6-i,a,b]:Fin 3→ℕ) x:=by
  rw[←degreeOf_rename_of_injective base_inj,hv,degreeOf_le_iff]
  intro e he
  obtain⟨hd,_,ha,hb⟩:=h.unpackV (i:=i) e he
  fin_cases x
  · change e 0≤6-i
    omega
  · exact ha
  exact hb
 refine⟨v 1,v 0,?_,dim 1,dim 0⟩
 have hp:=congrArg (Polynomial.eval (MvPolynomial.X (1:Fin 5):R))
  (Polynomial.eq_X_add_C_of_natDegree_le_one hx)
 rw[hv,hv]
 simpa only[f,unpack_at,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
  Polynomial.eval_X] using hp

lemma residue_base(F:R)(v:V₃):
  residue F (rename baseSlots v)=inject F v:=by
 induction v using MvPolynomial.induction_on with
 | C c=>
  rw[rename_C]
  exact Polynomial.C_injective (by rw[←vertical_free _ (degreeOf_C ..),vertical_const])
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,map_mul,rename_X]
  congr 1
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X _))=_
  rw[plane_X]
  fin_cases i<;>rfl

lemma eval_base(z:Fin 5→Ω)(v:V₃):
  aeval z (rename baseSlots v)=aeval (basePoint z) v:=by
 have h:(aeval z).comp (rename (R:=Ω) baseSlots)=aeval (basePoint z):=by
  ext i:1
  rw[AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
  fin_cases i<;>rfl
 exact DFunLike.congr_fun h v

lemma pderiv1_base(v:V₃):pderiv 1 (rename baseSlots v)=0:=by
 induction v using MvPolynomial.induction_on with
 | C c=>rw[rename_C,pderiv_C]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,add_zero]
 | mul_X f i hf=>
  have h:baseSlots i≠1:=by fin_cases i<;>decide
  rw[map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne h,zero_mul,mul_zero,add_zero]

lemma base_lead(h:Q=rename baseSlots L*MvPolynomial.X 1+rename baseSlots T):
  pderiv 1 Q=rename baseSlots L:=by
 rw[h,map_add,pderiv_mul,pderiv_X_self,pderiv1_base,pderiv1_base]
 ring

lemma eq_root(hp:F∣Q)(h:Q=rename baseSlots L*MvPolynomial.X 1+rename baseSlots T):
  inject F L*AdjoinRoot.root (plane F)=inject F (-T):=by
 have he:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 have hh:=map_dvd (residue F) hp
 rw[he,zero_dvd_iff,h,map_add,map_mul,residue_base,residue_base] at hh
 rw[map_neg]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[plane_X]
  rfl
 exact eq_neg_of_add_eq_zero_left (by rw[←hx];exact hh)

end Sextic
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow Ruling
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Sextic
variable{F:R}{H:Raw}{G:Root F}{L T U W:V₃}{a b:ℕ}

/-- If the lifted plane is L Y₁ + T, its coefficient derivative is U Y₁ + W. -/
def numerator(L T U W:V₃):=
 T*L*U+T*L*pderiv 0 T-W*L^2-T^2*pderiv 0 L

lemma diff_top(ht:∀x,degreeOf x T≤topSize a b x)(x:Fin 3):
  degreeOf x (pderiv 0 T)≤divisor a b x:=by
 fin_cases x
 · have h:degreeOf 0 T≤6:=ht 0
   exact(degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_le_sub_right h 1)
 · exact(deriv_degree 1 0 T).trans (ht 1)
 exact(deriv_degree 2 0 T).trans (ht 2)

theorem numerator_bound(hl:∀x,degreeOf x L≤divisor a b x)
  (ht:∀x,degreeOf x T≤topSize a b x)
  (hu:∀x,degreeOf x U≤divisor a b x)(hw:∀x,degreeOf x W≤topSize a b x)(x:Fin 3):
  degreeOf x (numerator L T U W)≤degreeOf x L+increment a b x:=by
 have key:topSize a b x+divisor a b x=increment a b x:=by
  fin_cases x<;>simp[divisor,topSize,increment,two_mul]
 have hmid (v:V₃) (hv:degreeOf x v≤divisor a b x):
   degreeOf x (T*L*v)≤degreeOf x L+increment a b x:=by
  have hh:=degreeOf_mul_le x T L
  have:=ht x
  exact(degreeOf_mul_le x _ _).trans (by omega)
 refine(degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le
  ((degreeOf_add_le _ _ _).trans (max_le (hmid _ (hu x)) (hmid _ (diff_top ht x)))) ?_)) ?_)
 · have h₀:=hl x
   have h₁:=hw x
   have h₂:=degreeOf_pow_le x L 2
   exact(degreeOf_mul_le x _ _).trans (by omega)
 · by_cases h:degreeOf 0 L=0
   · have hz:pderiv 0 L=0:=
      pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
     simp[hz]
   have h₀:=ht x
   have h₁:=degreeOf_pow_le x T 2
   have h₂:=deriv_degree x 0 L
   have h₃:=degreeOf_pderiv_le_sub_one 0 L
   refine(degreeOf_mul_le x _ _).trans ?_
   fin_cases x<;>simp[topSize,increment] at h₀ h₁ h₂ ⊢<;>omega

lemma bottom_eq(h:includeRaw H=rename baseSlots L*MvPolynomial.X 1+rename baseSlots T):
  botH H=rename baseSlots (2*L):=by
 have he:botH H=2*pderiv 1 (includeRaw H):=by
  rw[botH,Flow.slope,map_mul,map_ofNat,includeRaw,pderiv_map]
 rw[he,base_lead h,map_mul,map_ofNat]

theorem numerator_eval[Fact (Irreducible (plane F))]
  (h:includeRaw H=rename baseSlots L*MvPolynomial.X 1+rename baseSlots T)
  (h':includeRaw (pderivX H)=rename baseSlots U*MvPolynomial.X 1+rename baseSlots W)
  (hr:inject F L*AdjoinRoot.root (plane F)=inject F (-T)):
  inject F (numerator L T U W)= -(inject F L^2*residue F (topH H)):=by
 have hd:topH H=includeRaw (pderivX H)+MvPolynomial.X 1*pderiv 0 (includeRaw H):=by
  rw[topH,drift,map_add,map_mul,show includeRaw (MvPolynomial.X 1)=MvPolynomial.X 1 from map_X ..,
   includeRaw,pderiv_map]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[plane_X]
  rfl
 have d₀ (v:V₃):pderiv 0 (rename baseSlots v)=rename baseSlots (pderiv 0 v):=
  pderiv_rename base_inj 0 v
 rw[hd,h',h,map_add (pderiv 0),pderiv_mul,d₀,d₀,pderiv_X_of_ne (by decide:(1:Fin 5)≠0)]
 rw[map_neg] at hr
 have he:inject F T= -(inject F L*AdjoinRoot.root (plane F)):=by rw[hr,neg_neg]
 simp only[numerator,map_mul,map_pow,map_sub,map_add,map_zero,residue_base,hx,he]
 ring

structure Data(F:R) [Fact (Irreducible (plane F))] (H:Raw) (G:Root F) (a b:ℕ) (L T den num:V₃):Prop where
 lead:L≠0
 live:den≠0
 cop:IsRelPrime den num
 root:inject F L*AdjoinRoot.root (plane F)=inject F T
 graph:(inject F L^2)⁻¹*AdjoinRoot.of (plane F) (η num/η den)=G
 regular:∀z,Regular F (jetH H) (botH H) z→aeval (basePoint z) den≠0
 lead_bound:∀x,degreeOf x L≤divisor a b x
 top_bound:∀x,degreeOf x T≤topSize a b x
 den_bound:∀x,degreeOf x den≤divisor a b x
 num_bound:∀x,degreeOf x num≤degreeOf x den+increment a b x

theorem rational_graph[Fact (Irreducible (plane F))]
  (law:Law F (jetH H) (topH H) (botH H) G)(hf:F∣includeRaw H)(hh:Flow.Fits H 6 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num:=by
 obtain⟨L,T,h,hl,ht⟩:=split_linear (dims_raw hh)
 have h':Flow.Fits (pderivX H) 6 1 a b:=fun e he=>hh e (support_pderivX_subset _ he)
 obtain⟨U,W,hs,hu,hw⟩:=split_linear (dims_raw h')
 have hr:=eq_root hf h
 have hn:=numerator_eval h hs hr
 have hb:=bottom_eq h
 have hd:=law.bottom_ne
 rw[hb,residue_base] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have hnum:=numerator_bound hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (numerator L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,residue_base] at hbal
   have h₀:inject F L≠0:=inject_ne hL
   have h₁:inject F den≠0:=inject_ne hde
   have h₂:inject F g≠0:=inject_ne hg
   rw[map_div₀]
   change (inject F L^2)⁻¹*(inject F num/inject F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,eval_base,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=hnum x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega

end Sextic
end
end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
open Gauss Polynomial Koala73.Geometry Atlas71.Multi
open MvPolynomial (degreeOf)
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private lemma unscale{E:Type} [Field E]{j:ℕ}{v t a b g:E}{Q H:Polynomial E}
  (hv:v≠0)(ht:t≠0)(he:a*t*g=b)
  (hp:C v*Q.comp (C t⁻¹*Polynomial.X)=(C a*Polynomial.X-C b)^j*H):
  (Polynomial.X-C g)^j∣Q:=by
 have h:=congrArg (fun p:Polynomial E=>p.comp (C t*Polynomial.X)) hp
 have hl:C a*(C t*Polynomial.X)-C b=C (a*t)*(Polynomial.X-C g):=by
  rw[←he,map_mul,map_mul]
  ring
 have hm:C t⁻¹*(C t*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
 rw[mul_comp,C_comp,comp_assoc,mul_comp,C_comp,X_comp,hm,comp_X,
  mul_comp,pow_comp,sub_comp,mul_comp,C_comp,X_comp,C_comp,hl,mul_pow] at h
 refine⟨C v⁻¹*C (a*t)^j*H.comp (C t*Polynomial.X),?_⟩
 have hn:C v≠0:=(map_ne_zero_iff _ C_injective).mpr hv
 apply mul_left_cancel₀ hn
 rw[h]
 have hc:C v*C v⁻¹=(1:Polynomial E):=by rw[←map_mul,mul_inv_cancel₀ hv,map_one]
 linear_combination -(Polynomial.X-C g)^j*C (a*t)^j*H.comp (C t*Polynomial.X)*hc

variable{F Q:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B j δ k:ℕ}

theorem Data.divides(g:Data F H G a b L T den num)
  (hq:Dims Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hz:∀i<k,JetVolume7111.Graph.jet den num i (project L T (clearing d w j δ) Q)=0):
  (Polynomial.X-C G)^k∣vertical F Q:=by
 obtain⟨M,hM⟩:=JetVolume7111.Graph.factor (P:=project L T (clearing d w j δ) Q)
  (j:=k) g.live g.cop hz
 have hp:=project_eq hq hk g.lead g.root
 simp only[hM,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,map_X] at hp
 have hl:inject F L≠0:=inject_ne g.lead
 have hc:inject F den*inject F L^2*G=inject F num:=by
  have hh:=g.graph
  rw[map_div₀] at hh
  change (inject F L^2)⁻¹*(inject F num/inject F den)=G at hh
  rw[←hh,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hl),mul_div_cancel₀ _ (inject_ne g.live)]
 exact unscale (pow_ne_zero _ hl) (pow_ne_zero _ hl) hc hp.symm

end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
namespace Sextic

def dims(d w A B a b k j:ℕ):=ceiling (d-j) (width d w j (k-j)) A B a b

def charge(d w A B a b k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=dims d w A B a b k j;
               ticket (r 0) (r 1+p*r 2) (s j)

theorem Data.slice{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hd:k≤d)(hw:2*k≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,Dims (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*width d w j (k-j)<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:PointPrice Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(dims d w A B a b k j 0))≤u j*m j)
  (hcut:∀j≤k,let r:=dims d w A B a b k j;
           JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+k))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤charge d w A B a b k p s:=by
 let P:=(project L T (min w (d+k))).comp Q
 have hp (v):(P v).natDegree≤k:=(project_degree _ _ _ (Q v)).trans (hk v)
 refine joint_slice (p:=p) (s:=s) (u:=u) (m:=m) g.live g.cop P hp (increment a b)
  (ceiling d (min w (d+k)) A B a b) (divisor a b) (dims d w A B a b k)
  g.den_bound g.num_bound ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,clearing,Nat.add_zero,Nat.zero_add] using
    project_bound (j:=0) (δ:=k) (hq v) (by simpa using hk v) g.lead_bound g.top_bound x l
 · intro j hj x
   have h:=size (δ:=k-j) (hj.trans hd) (by omega:2*j≤w) A B a b x
   rw[clearing,add_assoc d j _,Nat.add_sub_of_le hj] at h
   exact h
 intro j hj v hjets z hz
 have hk':degreeOf 2 (Q v)≤0+k:=by simpa using hk v
 obtain⟨M,hM⟩:=g.divides (j:=0) (δ:=k) (k:=j) (hq v) hk'
  (by simpa only[P,LinearMap.comp_apply,clearing,Nat.add_zero] using hjets)
 have hscale:=project_eq (j:=0) (δ:=k) (hq v) hk' g.lead g.root
 simp only[clearing,Nat.add_zero] at hscale
 obtain⟨q,heq,hwq⟩:=hon v
 rw[←heq] at hscale hM
 exact law.scaled_order (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
  (le_max_left (degreeOf 2 q) k) hM (hj.trans (le_max_right _ _))
  (hfact j hj) g.live g.lead ((hp v).trans (Nat.add_sub_of_le hj).symm.le)
  (le_min (by omega) (by omega):2*j≤ min w (d+k)) g.graph hscale

end Sextic
end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
section
structure Tray where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
 capD:ℕ
 capW:ℕ
def tray(F:R)(A B d₀ w₀:ℕ):Tray:=
 ⟨planeX F,planeY F,planeA F,planeB F,A,B,d₀,w₀⟩
def allowed(q:Tray)(i j:ℕ)(e:Vector5):Prop:=
 e 0+e 1+e 2+q.x*i+j≤q.capD ∧
 e 1+2*e 2+q.y*i+2*j≤q.capW ∧
 e 3+q.a*i<q.A∧e 4+q.b*i<q.B
def bin(q:Tray)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:Tray}{e:Vector5}
theorem mem_bin:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance bin_finite (q:Tray) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(box_good slots Ω q.capD q.capW ![q.A,q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω q.capD q.capW ![q.A,q.B])
 intro Q hQ
 rw[boxSpace,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=mem_bin.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤q.capD by omega,show e 1+2*e 2≤q.capW by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight(hn:Q≠0):
  Q∈bin q i j↔wt (jetF slots) Q+q.x*i+j≤q.capD ∧
   wt (idxF slots) Q+q.y*i+2*j≤q.capW ∧
   degreeOf 3 Q+q.a*i<q.A∧degreeOf 4 Q+q.b*i<q.B:=by
 rw[mem_bin]
 constructor
 · intro h
   have he:=support_nonempty.mpr hn
   obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ he (jetF slots)
   obtain⟨v,hv,ev⟩:=exists_mem_eq_sup _ he (idxF slots)
   obtain⟨s,hs,es⟩:=exists_mem_eq_sup _ he (fun e:Vector5=>e 3)
   obtain⟨t,ht,et⟩:=exists_mem_eq_sup _ he (fun e:Vector5=>e 4)
   rw[wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
   exact⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
 rintro ⟨hx,hy,ha,hb⟩ e he
 exact⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=jetF slots) he) _) _) hx,
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=idxF slots) he) _) _) hy,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem mul_bin(p:PlaneLaw P F d):
  F*Q∈bin (tray F A B d₀ w₀) i j↔Q∈bin (tray F A B d₀ w₀) (i+1) j:=by
 by_cases h:Q=0
 · simp[h]
 rw[mem_bin_weight (mul_ne_zero p.prime.ne_zero h),mem_bin_weight h,wt,wt,
  sup_weight_mul_field _ (jetF_add slots) p.prime.ne_zero h,
  sup_weight_mul_field _ (idxF_add slots) p.prime.ne_zero h,
  degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
 simp only[tray,planeX,planeA,planeB,wt,Nat.mul_succ]
 have hi:=p.index
 unfold wt at hi
 omega
end
section
variable{q:Tray}{e:Vector5}{U:System}

/- SexticSplit -/
section
def fringe(q:Tray)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
instance fringe_finite (q:Tray) (i j:ℕ):Module.Finite Ω (fringe q i j):=
 Submodule.finiteDimensional_of_le (show fringe q i j≤bin q i 0 from inf_le_left)
theorem low_degree(hn:Q≠0)(h:Q∈fringe q i j):degreeOf 2 Q<j:=by
 rw[degreeOf_eq_sup]
 obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e:Vector5=>e 2)
 rw[eu]
 exact(mem_restrictSupport_iff Ω).mp h.2 hu
theorem cut_disjoint(q:Tray)(i j:ℕ)(U:System):
  fringe q i j⊓times (MvPolynomial.X 2^j) U= ⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨h,Q,hQ,rfl⟩
 by_cases hn:MvPolynomial.X 2^j*Q=0
 · exact hn
 have he:=low_degree hn h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
  degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X,ite_eq_left rfl,mul_one] at he
 omega
theorem allowed_step:
  allowed q i 0 (e+Finsupp.single 2 j)↔allowed q i j e:=by
 simp[allowed]
 omega
theorem mono_bin(h:allowed q i j e)(c:Ω):monomial e c∈bin q i j:=by
 intro d hd
 have:=support_monomial_subset hd
 rwa[mem_singleton.mp this]
theorem split_jet(q:Tray)(i j:ℕ):
  fringe q i j⊔times (MvPolynomial.X 2^j) (bin q i j)=bin q i 0:=by
 apply le_antisymm
 · refine sup_le inf_le_left ?_
   rintro _ ⟨Q,hQ,rfl⟩
   rw[LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
   apply Submodule.sum_mem
   intro e he
   rw[mul_comm,←monomial_add_single]
   exact mono_bin (allowed_step.mpr (mem_bin.mp hQ e he)) _
 intro Q hQ
 rw[as_sum Q]
 apply Submodule.sum_mem
 intro e he
 have ha:=mem_bin.mp hQ e he
 by_cases hl:e 2<j
 · refine Submodule.mem_sup_left ⟨mono_bin ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
   intro d hd
   rwa[mem_singleton.mp (support_monomial_subset hd)]
 apply Submodule.mem_sup_right
 let e':=e-Finsupp.single 2 j
 have hd:e'+Finsupp.single 2 j=e:=tsub_add_cancel_of_le
  (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
 have h':allowed q i j e':=allowed_step.mp (by rwa[hd])
 refine⟨_,mono_bin h' (Q.coeff e),?_⟩
 rw[LinearMap.mulLeft_apply,mul_comm,←monomial_add_single,hd]
end

/- SexticRank -/
section
theorem success_le(p:PlaneLaw P F d)(hu:U≤bin (tray F A B d₀ w₀) 0 0)(i:ℕ):
  successive U F i≤bin (tray F A B d₀ w₀) i 0:=by
 induction i with
 | zero=>rwa[success_zero]
 | succ i ih=>exact fun _ h=>(mul_bin p).mp (ih (success_step.mp h))
end
end
end

/- IrisRadialMass -/
section
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
def ShelfBox(q:Tray)(i j:ℕ):=
 Shelf (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j)×Fin (q.A-q.a*i)×Fin (q.B-q.b*i)
instance (q:Tray) (i j:ℕ):Fintype (ShelfBox q i j):=by
 unfold ShelfBox;infer_instance
def toShelf(q:Tray)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set Vector5)):ShelfBox q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · omega
 omega
def ofShelf(q:Tray)(i j:ℕ)(z:ShelfBox q i j): ↥({e | allowed q i j e}:Set Vector5):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤q.capD∧v+2*w+q.y*i+2*j≤q.capW ∧
  a+q.a*i<q.A∧b+q.b*i<q.B
 dsimp only at hv hu
 omega
def shelfEquiv(q:Tray)(i j:ℕ):
  ↥({e | allowed q i j e}:Set Vector5) ≃ ShelfBox q i j where
 toFun:=toShelf q i j
 invFun:=ofShelf q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem bin_six(q:Tray)(i j:ℕ):
  6*finrank Ω (bin q i j)=jets6 (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i):=by
 let:=Fintype.ofEquiv _ (shelfEquiv q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (shelfEquiv q i j)]
 unfold ShelfBox
 rw[Fintype.card_prod,shelf_card,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,jets6_formula]
 ring
end
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
lemma take_left(S T U:System)(hd:S⊓T= ⊥)(hu:U≤S⊔T):
  ∃Q:U →ₗ[Ω] R, ∀v,Q v∈S∧(v:R)-Q v∈T:=by
 have pick (v:U):∃q:R,q∈S∧(v:R)-q∈T:=by
  obtain⟨q,hq,r,hr,he⟩:=Submodule.mem_sup.mp (hu v.property)
  exact⟨q,hq,by rw[←he,add_sub_cancel_left];exact hr⟩
 choose q hq hr using pick
 have unique (v:U) (r:R) (h:r∈S) (h':(v:R)-r∈T):q v=r:=by
  have hm:q v-r∈S⊓T:=
   ⟨S.sub_mem (hq v) h,by have ha:=T.sub_mem h' (hr v);rw[sub_sub_sub_cancel_left] at ha;exact ha⟩
  rw[hd,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm
 have add (x y:U):q (x+y)=q x+q y:=by
  apply unique _ _ (S.add_mem (hq x) (hq y))
  rw[Submodule.coe_add,add_sub_add_comm]
  exact T.add_mem (hr x) (hr y)
 have smul (c:Ω) (x:U):q (c•x)=c•q x:=by
  apply unique _ _ (S.smul_mem c (hq x))
  rw[Submodule.coe_smul_of_tower,←smul_sub]
  exact T.smul_mem c (hr x)
 exact⟨⟨⟨q,add⟩,smul⟩,fun v=>⟨hq v,hr v⟩⟩

variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i:ℕ}

theorem Data.project_kernel(g:Data F H G a b L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)
  {Q:R}(hq:Dims Q d w A B)(hk:degreeOf 2 Q≤k)
  (hz:project L T (min w (d+k)) Q=0):F∣Q:=by
 have hp:=project_eq (j:=0) (δ:=k) hq (by simpa using hk) g.lead g.root
 simp only[clearing,Nat.add_zero,hz,Polynomial.map_zero] at hp
 have hl:inject F L≠0:=inject_ne g.lead
 have hc:=(map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
  (pow_ne_zero (min w (d+k)) hl)
 have he:=(mul_eq_zero.mp hp.symm).resolve_left hc
 have eq:=congrArg (fun f:Polynomial (Root F)=>
  f.comp (Polynomial.C (inject F L^2)*Polynomial.X)) he
 have hm:Polynomial.C ((inject F L^2)⁻¹) *
   (Polynomial.C (inject F L^2)*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]
 simp only[Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,
  hm,Polynomial.comp_X,Polynomial.zero_comp] at eq
 exact vertical_dvd law.prime law.free law.balance.positive eq

lemma vertical_sub{v q:R}{V:System}(law:Law F (jetH H) (topH H) (botH H) G)
  (h:v-q∈times F V):vertical F v=vertical F q:=by
 obtain⟨r,_,hr⟩:=h
 change F*r=v-q at hr
 have hzero:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 rw[←sub_eq_zero,←map_sub,←hr,map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]

end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i j n d₀ w₀:ℕ}
variable{U:System}{P:Ideal R}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Data.kernel_bound(g:Data F H G a b L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)
  (S:System)[Module.Finite Ω S][Module.Finite Ω (successive U F (i+1))]
  (hs:S≤ successive U F i)
  (Q:S →ₗ[Ω] R)(hq:∀v,Dims (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (he:∀v:S,vertical F (v:R)=vertical F (Q v)):
  let φ:=(project L T (min w (d+k))).comp Q
  finrank Ω S≤finrank Ω (successive U F (i+1))+finrank Ω (LinearMap.range φ):=by
 let φ:=(project L T (min w (d+k))).comp Q
 have hc:(LinearMap.ker φ).map S.subtype≤times F (successive U F (i+1)):=by
  rintro _ ⟨v,hv,rfl⟩
  have hz:=g.project_kernel law (hq v) (hk v) (show φ v=0 from hv)
  have hv₀:vertical F (v:R)=0:=by
   obtain⟨r,hr⟩:=hz
   have hf:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
   rw[he,hr,map_mul,vertical_free _ law.free,hf,map_zero,zero_mul]
  obtain⟨q,hq'⟩:=vertical_dvd law.prime law.free law.balance.positive hv₀
  exact⟨q,success_step.mpr (by rw[←hq'];exact hs v.property),hq'.symm⟩
 have hu:=Submodule.finrank_mono hc
 rw[rank_times law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
  S.subtype_injective (LinearMap.ker φ)).finrank_eq] at hu
 change _≤_+finrank Ω (LinearMap.range φ)
 rw[←φ.finrank_range_add_finrank_ker,add_comm]
 exact Nat.add_le_add_right hu _

theorem step_bound(law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B d₀ w₀) 0 0)(i j:ℕ)(M:ℚ)
  (hcost:∀(S:System)[Module.Finite Ω S],S≤ successive U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈fringe (tray F A B d₀ w₀) i j) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (finrank Ω S:ℚ)≤finrank Ω (successive U F (i+1))+M):
  let q:=tray F A B d₀ w₀
  (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M:=by
 let q:=tray F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=fringe q i j⊔times F V
 let B₀:=bin q i 0
 have hi:=success_le l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (success_le l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔successive U F i≤B₀:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
  (cut_disjoint _ _ _ _)) bot_le
 let S:=T⊓successive U F i
 obtain⟨Q,hQ⟩:=take_left _ _ S h₇ inf_le_left
 have h₃:=hcost S inf_le_right Q (fun v=>(hQ v).1) (fun v=>vertical_sub law (hQ v).2)
 rw[h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
 dsimp only[V] at h₅
 rw[rank_times hw] at h₅
 have hdim:finrank Ω (successive U F i)+finrank Ω (bin q (i+1) j) ≤
   finrank Ω S+finrank Ω (bin q i j):=by
  dsimp only[S,T,B₀,V,q] at *
  omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M
 linarith only[hr,h₃]

end
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def Tray.depth(q:Tray)(i:ℕ):=q.capD-q.x*i
def Tray.room(q:Tray)(i:ℕ):=q.capW-q.y*i
def Tray.left(q:Tray)(i:ℕ):=q.A-q.a*i-1
def Tray.right(q:Tray)(i:ℕ):=q.B-q.b*i-1
def Tray.sizes(q:Tray)(i k j:ℕ):=
 dims (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b k j
def strip(q:Tray)(i j:ℕ):ℚ:=(finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)

/-- The numerical tests use only the tag and jet dimensions, the two lower
bounds on the tag orders, the common tangent weight and the point price. -/
structure Row(q:Tray) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.room i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,q.sizes i k j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes i k j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes i k j;
  JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)

variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:Tray}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}

def Row.pay(r:Row q i τ t c n p M μ):=
 charge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b r.k p r.s

lemma fringe_size{v:R}(hv:v∈fringe q i (k+1)):
  Dims v (q.depth i) (q.room i) (q.left i) (q.right i)∧degreeOf 2 v≤k:=by
 constructor
 · intro e he
   obtain⟨h₁,h₂,h₃,h₄⟩:=mem_bin.mp hv.1 e he
   unfold Tray.depth Tray.room Tray.left Tray.right
   omega
 rw[degreeOf_le_iff]
 intro e he
 exact Nat.le_of_lt_succ ((mem_restrictSupport_iff Ω).mp hv.2 he)

theorem Data.step(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v n)
  (r:Row (tray F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   strip (tray F A B d₀ w₀) i (r.k+1)+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (success_le l hU (i+1))
 refine step_bound law l hU i (r.k+1) r.pay ?_
 intro S inst hs Q hq hv
 have hd:=fun v=>(fringe_size (hq v)).1
 have hk:=fun v=>(fringe_size (hq v)).2
 have hproj:=g.slice law reg tag ht hc r.ht r.hd r.hw r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)

lemma empty_step(law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hU:U≤bin (tray F A B d₀ w₀) 0 0)(i:ℕ):
  (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   strip (tray F A B d₀ w₀) i 0:=by
 have hfin:=Submodule.finiteDimensional_of_le (success_le l hU (i+1))
 rw[←add_zero (strip _ _ _)]
 refine step_bound law l hU i 0 0 ?_
 intro S inst hs Q hq hv
 have hsub:S≤times F (successive U F (i+1)):=by
  intro f hf
  let v:S:=⟨f,hf⟩
  have h₀:Q v=0:=by
   by_contra hn
   exact Nat.not_lt_zero _ (low_degree hn (hq v))
  have hh:vertical F f=0:=(hv v).trans (by rw[h₀,map_zero])
  obtain⟨u,hu⟩:=vertical_dvd law.prime law.free law.balance.positive hh
  exact⟨u,success_step.mpr (by rw[←hu];exact hs hf),hu.symm⟩
 have h:=Submodule.finrank_mono hsub
 rw[rank_times law.prime.ne_zero] at h
 rw[add_zero]
 exact_mod_cast h

end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem bin_anti{i j k l:ℕ}(q:Tray)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine mem_bin.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=mem_bin.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega

lemma strip_nn(q:Tray)(i j:ℕ):0≤ strip q i j:=
 sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (bin_anti q (Nat.le_succ i) le_rfl)))

lemma bin_empty{q:Tray}{i j:ℕ}
  (h:q.capD<q.x*i+j∨q.capW<q.y*i+2*j∨q.A≤q.a*i∨q.B≤q.b*i):
  bin q i j= ⊥ := by
 refine le_bot_iff.mp ?_
 intro f hf
 rw[Submodule.mem_bot]
 by_contra hn
 obtain⟨e,he⟩:=support_nonempty.mpr hn
 obtain⟨h₀,h₁,h₂,h₃⟩:=mem_bin.mp hf e he
 omega

def limit(q:Tray)(i:ℕ):=min (q.depth i) (q.room i/2)

lemma strip_end(q:Tray)(i k:ℕ)(h:limit q i≤k):strip q i (k+1)=0:=by
 have he:bin q i (k+1)= ⊥ := by
  apply bin_empty
  unfold limit Tray.depth Tray.room at h
  omega
 have he':=le_bot_iff.mp ((bin_anti q (Nat.le_succ i) (le_refl (k+1))).trans_eq he)
 rw[strip,he,he',sub_self]

def pulse(a b n j:ℕ)(x:ℚ):ℚ:=
 if a+b*j≤n∧n<a+b*(j+1) then x else 0

lemma pulse_nn{x:ℚ}(hx:0≤x)(a b n j:ℕ):0≤pulse a b n j x:=by
 unfold pulse
 split<;>first | assumption | exact le_rfl

lemma pulse_sum{x:ℚ}(hx:0≤x)(a b N j:ℕ):
  (∑n∈range N,pulse a b n j x)≤b*x:=by
 unfold pulse
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hx
 have h:=card_le_card (show(range N).filter (fun n=>a+b*j≤n∧n<a+b*(j+1)) ⊆
   Ico (a+b*j) (a+b*(j+1)) from fun n hn=>mem_Ico.mpr (mem_filter.mp hn).2)
 rw[Nat.card_Ico] at h
 rw[Nat.mul_succ] at h ⊢
 omega

def course(a b N n:ℕ)(x:ℕ→ℚ):ℚ:= ∑j∈range N,pulse a b n j (x j)

lemma course_nn{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b n:ℕ):
  0≤course a b N n x:=
 sum_nonneg fun j hj=>pulse_nn (hx j (mem_range.mp hj)) _ _ _ _

lemma course_sum{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b H:ℕ):
  (∑n∈range H,course a b N n x)≤b * ∑j∈range N,x j:=by
 unfold course
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>pulse_sum (hx j (mem_range.mp hj)) a b H j

lemma course_le{a b n j N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)
  (hj:j<N)(hl:a+b*j≤n)(hu:n<a+b*(j+1)):x j≤course a b N n x:=by
 have hh:=single_le_sum (f:=fun t=>pulse a b n t (x t))
  (fun t ht=>pulse_nn (hx t (mem_range.mp ht)) _ _ _ _) (mem_range.mpr hj)
 exact le_trans (by simp[pulse,hl,hu]) hh

def upfront(q:Tray)(i a c n:ℕ):=
 pulse 0 a n 0 (strip q i 0)+course a c (limit q i) n (fun j=>strip q i (j+1))

lemma early{q:Tray}{i a c n:ℕ}(h:n<a):
  strip q i 0≤upfront q i a c n:=by
 unfold upfront
 have h₁:=course_nn (N:=limit q i) (x:=fun j=>strip q i (j+1))
  (fun _ _=>strip_nn _ _ _) a c n
 exact le_add_of_le_of_nonneg (by simp[pulse,h]) h₁

lemma late{q:Tray}{i a c n:ℕ}(hc:0<c)(h:a≤n):
  strip q i (min (limit q i) ((n-a)/c)+1)≤upfront q i a c n:=by
 unfold upfront
 refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,strip_end q i _ le_rfl]
   exact course_nn (fun _ _=>strip_nn _ _ _) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine course_le (fun _ _=>strip_nn _ _ _) (lt_of_not_ge h₀) ?_ ?_
 · have:=Nat.mul_div_le (n-a) c
   omega
 have ha:=Nat.mod_add_div (n-a) c
 have hb:=Nat.mod_lt (n-a) hc
 rw[Nat.mul_succ]
 omega

end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def start(i τ t cut:ℕ):=t*i+τ*cut

def residual(q:Tray)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1),course (start i τ t cut+c*j) τ R₀ n (B j)

structure Pricing(q:Tray) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:Row q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B

variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k cut R₀ I₀:ℕ}
variable{μ:ℚ}{q:Tray}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}

def amount(q:Tray)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 upfront q i (start i τ t cut) c n+residual q i τ t c cut R₀ n B

theorem Data.level(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,amount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i):=by
 have hs:=le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (successive U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 have pr:=hpay i (mem_range.mp hi')
 unfold amount
 by_cases h:n<start i τ t cut
 · refine(empty_step law l hU i).trans (le_add_of_le_of_nonneg (early h) ?_)
   exact sum_nonneg fun j hj=>
    course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(g.step law l reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact late hc₀ (le_of_not_gt h)

end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 17000
def rankBox(q:Tray)(i j:ℕ):=(finrank Ω (bin q i j):ℚ)

def volume(q:Tray)(i R₀:ℕ)(b:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1), ∑m∈range R₀,b j m

lemma amount_sum{q:Tray}{i τ t c cut p M R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℚ}
  (pr:Pricing q i τ t c cut p M R₀ μ b)(H₀:ℕ):
  (∑n∈range H₀,amount q i τ t c cut R₀ n b) ≤
   (start i τ t cut:ℚ)*strip q i 0 +
   c*(∑j∈range (limit q 0),strip q i (j+1))+τ*volume q i R₀ b:=by
 have hlim:limit q i≤limit q 0:=by unfold limit Tray.depth Tray.room;omega
 unfold amount upfront residual volume
 rw[sum_add_distrib,sum_add_distrib]
 refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
 · refine(course_sum (x:=fun j=>strip q i (j+1)) (N:=limit q i)
    (fun _ _=>strip_nn ..) _ _ _).trans ?_
   exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hlim) (fun _ _ _=>strip_nn ..)) (Nat.cast_nonneg _)
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>
  course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _

lemma tail_sum(q:Tray)(I₀ j:ℕ):
  ∑i∈range I₀,strip q i j≤rankBox q 0 j:=by
 change (∑i∈range I₀,(rankBox q i j-rankBox q (i+1) j))≤_
 rw[sum_range_sub']
 exact sub_le_self _ (Nat.cast_nonneg _)

lemma weighted_tail(q:Tray)(I₀:ℕ):
  ∑i∈range I₀,(i:ℚ)*strip q i 0≤ ∑i∈range I₀,rankBox q (i+1) 0:=by
 let f:=fun i=>rankBox q i 0
 have h: ∑i∈range I₀,(i:ℚ)*strip q i 0 =
   ∑i∈range I₀,((i:ℚ)*f i-((i+1:ℕ):ℚ)*f (i+1)+f (i+1)):=by
  apply sum_congr rfl
  intro i _
  change (i:ℚ)*(f i-f (i+1))=_
  push_cast
  ring
 rw[h,sum_add_distrib,sum_range_sub' (fun i=>(i:ℚ)*f i),Nat.cast_zero,zero_mul]
 exact add_le_of_nonpos_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

def bill(q:Tray)(τ t c cut I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℚ):=
 t*(∑i∈range I₀,rankBox q (i+1) 0)+(τ:ℚ)*cut*rankBox q 0 0 +
 c*(∑j∈range (limit q 0),rankBox q 0 (j+1))+τ * ∑i∈range I₀,volume q i R₀ (b i)

lemma charges_sum{q:Tray}{τ t c cut p M I₀ R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℕ→ℚ}
  (pr:∀i<I₀,Pricing q i τ t c cut p M R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀, ∑i∈range I₀,amount q i τ t c cut R₀ n (b i)) ≤
   bill q τ t c cut I₀ R₀ b:=by
 rw[sum_comm]
 refine(sum_le_sum (fun i hi=>amount_sum (pr i (mem_range.mp hi)) H₀)).trans ?_
 unfold bill start
 simp only[Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
 refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
 · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 rw[sum_comm]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _=>tail_sum ..) (Nat.cast_nonneg _)

theorem total{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)(graph:InGraph P F H)
  (hx:planeX F=6)(hy:planeY F=1)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b:=by
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g⟩:=rational_graph law graph.proportional h
 refine le_trans (sum_le_sum ?_) (charges_sum hpay H₀)
 intro n _
 exact g.level law l reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
end
end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{d:ℕ}{F Q J D N:R}{G:Root F}
variable{g:Decoders}{s:K}{t Γ:Finset K}{h:ℕ}
variable{H:Raw}
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
/-- Add the first label derivative to the exceptional equation, so that
removing the plane costs only two pole powers at every other point. -/
theorem sextic_nonsmooth_bound(q:PlaneLaw P F d)(p:InGraph P F H)(h:TwoLight P)
  (l:Law F (jetH H) (topH H) (botH H) G)
  (hx:planeX F=6)(hy:planeY F=1)
  (ha:0<planeA F)(ha':planeA F≤11000):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤8*(planeA F+p7000*planeB F)∧degreeOf 1 f≤43 ∧
   ∀z:Fin 5→Ω,z 4=z 3^p7000→aeval z F=0→aeval z (jetH H)=0 →
    ¬Smooth F (jetH H) (botH H) z→f∈thick ![z 3,z 0] 1:=by
 have hn:pderiv 3 F≠0:=by
  apply pderiv_ne_zero_of_natCast_ne_zero
  change (planeA F:Ω)≠0
  rw[Ne,CharP.cast_eq_zero_iff Ω p7000]
  exact fun hz=>(show planeA F<p7000 by unfold p7000;omega).not_ge (Nat.le_of_dvd ha hz)
 have hp:¬ F∣exceptionEq F (topH H) (botH H)*pderiv 3 F:=by
  intro hh
  have:=(l.prime.dvd_or_dvd hh).resolve_left (exception_proper q p h l)
  exact(partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain this hn)
 have he:=freeW_mul l.exception_free (deriv_free l.free 3)
 have hd:=l.exception_dims.mul ((dims_plane l.free).partial 3)
 rw[hx,hy] at hd
 obtain⟨f,hf,hb,ho⟩:=meet_polynomial l.prime l.free l.balance.positive l.balance.ordered
  he hp hd (by decide)
 have h₁:degreeOf 1 f≤8*planeA F:=(hb 1).trans_eq (by
  simp[widths,hy];ring)
 have h₂:degreeOf 2 f≤8*planeB F:=(hb 2).trans_eq (by
  simp[widths,hy];ring)
 obtain⟨h₀,hh,hy'⟩:=collapse_bounds hf (h₁.trans_lt (show 8*planeA F<p7000 by unfold p7000;omega))
 refine⟨_,h₀,hh.trans ?_,hy'.trans ((hb 0).trans_eq ?_),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)
 · simp[widths,hx,hy]
 intro z hz hx' hj he'
 apply collapse_order hz (ho z hx' ?_)
 rw[map_mul]
 by_cases hreg:Regular F (jetH H) (botH H) z
 · exact mul_eq_zero_of_right _ (by by_contra hs;exact he' ⟨hreg,hs⟩)
 exact mul_eq_zero_of_left (exception_zero p l hx' hj hreg) _

theorem sextic_nonsmooth_price{μ:ℚ}(price:PointPrice (pair g s) t μ)
  (hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆t)(q:PlaneLaw P F d)(p:InGraph P F H)
  (l:Law F (jetH H) (topH H) (botH H) G)(light:TwoLight P)
  (on₀:On g s P Γ)(nz:∀z∈Γ, ¬Smooth F (jetH H) (botH H) (point g s z))
  (hx:planeX F=6)(hy:planeY F=1)
  (ha:0<planeA F)(ha':planeA F≤11000)(hb:0<planeB F):
  (Γ.card:ℚ)≤5000*p7000*planeB F:=by
 obtain⟨f,hf,he,hd,hz⟩:=sextic_nonsmooth_bound q p light l hx hy ha ha'
 have hc:=repeat_bound (d:=43) (m:=1) (e:=8*(planeA F+p7000*planeB F))
  (u:=1/100) (pair_injective g s).injOn (restrict_price price hs) hμ (by decide) (by norm_num)
  (by simpa using hr) hf he hd
  (fun z he=>hz _ (seeds_eq g s z) (on₀ z he F q.mem) (on₀ z he (jetH H) p.graph.law) (nz z he))
 have hu:cost (1/100)≤9:=by norm_num[cost]
 have hk:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show(0:ℚ)≤43 by norm_num))
  (show(0:ℚ)≤8*((planeA F:ℚ)+p7000*planeB F) by positivity)
 have ha₁:(planeA F:ℚ)≤11000:=by exact_mod_cast ha'
 have hb₁:1≤(planeB F:ℚ):=by exact_mod_cast hb
 push_cast at hc
 norm_num[p7000] at hk hc ⊢
 linarith only[hk,hc,ha₁,hb₁]

end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,WOrd (jetWeights τ t c) (point g s z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+5000*p7000*planeB F:=by
 obtain⟨G,law⟩:=make_law l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
 let ok (z:K):=Smooth F (jetH H) (botH H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=sextic_nonsmooth_price hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law light (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤5000*p7000*planeB F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (jetH H) (botH H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l graph hx hy
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>seeds_eq g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Atlas71.Physical.Mixed
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71.Geo Iris71.Geo.Radial Iris71.Geo.Radial.Sextic
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Koala73.Geometry MvPolynomial Module Finset
open scoped Classical
variable{A B h i D₀ W₀ H₀ τ C₀ C₁:ℕ}{U:Submodule L Source2}{R₀:ℤ}
variable{g:Decoders}{w:K}{t:Finset K}
set_option maxHeartbeats 2300000
set_option maxRecDepth 19000
set_option maxHeartbeats 250000 in
private lemma coordinate_bound_six{F:R}{e:Vector5}(ha:0<A)(hb:0<B)
  (hc:e∈box slots D₀ W₀ ![A-1,B-1]):
  Sextic.allowed (Sextic.tray F A B D₀ W₀) 0 0 e:=by
 have ha':e 3≤A-1:=hc.2.2 0
 have hb':e 4≤B-1:=hc.2.2 1
 exact⟨hc.1,hc.2.1,lt_of_le_of_lt ha' (Nat.sub_lt ha Nat.one_pos),
  lt_of_le_of_lt hb' (Nat.sub_lt hb Nat.one_pos)⟩

set_option maxHeartbeats 250000 in
theorem bundle_box_six(F:R)(ha:0<A)(hb:0<B):
  bundle g w t A B D₀ W₀ τ C₀ C₁ i≤Sextic.bin (Sextic.tray F A B D₀ W₀) 0 0:=by
 apply le_trans (mixedSections_le D₀ W₀ slots ![A-1,B-1] (marks5 g w t) (jetWeights τ C₀ C₁) (i+1))
 apply restrictSupport_mono
 intro e he
 exact coordinate_bound_six (F:=F) ha hb he

end Atlas71.Physical.Mixed
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
section
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:Tray}
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
/-- One rank test for a fixed slice, independent of the remaining normal orders. -/
def PriceAt(μ:ℚ)(d e m M:ℕ)(pay:ℚ):Prop:=
 ∃u s:ℚ,0≤u∧u<1∧μ*((1-s^2)*d)≤u*m ∧
  JetVolume7111.Enhanced d e m s (cost u) M u∧ticket d e s≤pay

structure Table(q:Tray) (i τ c cut p M R₀:ℕ) (μ:ℚ) (b:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤b j m
 price:∀j k m:ℕ,j≤k→k≤limit q i→c*(k-j)<τ*(m+1) →
  let r:=q.sizes i k j
  r 1<p∧PriceAt μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m<R₀ then b j m else 0)

lemma pricing_time(hc:0<c)(hu:0<τ)(hx:start i τ t cut≤n)
  (hj:j≤ min (limit q i) ((n-start i τ t cut)/c)):
  let k:=min (limit q i) ((n-start i τ t cut)/c)
  let m:=(n-(start i τ t cut+c*j))/τ
  start i τ t cut+c*j+τ*m≤n∧n<start i τ t cut+c*j+τ*(m+1) ∧
   c*(k-j)<τ*(m+1)∧t*i+c*j+τ*(cut+m+1-1)<n+1:=by
 intro k m
 have hk:c*k≤n-start i τ t cut:=by
  rw[mul_comm];exact(Nat.le_div_iff_mul_le hc).mp (min_le_right _ _)
 have hj':c*j≤c*k:=Nat.mul_le_mul_left _ hj
 have hm:τ*m≤n-(start i τ t cut+c*j):=Nat.mul_div_le _ _
 have hm':n-(start i τ t cut+c*j)<τ*(m+1):=by
  rw[mul_comm τ (m+1)];exact(Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
 rw[Nat.mul_sub,Nat.add_sub_cancel,Nat.mul_add τ cut m]
 unfold start at *
 omega

theorem Table.pricing{b:ℕ→ℕ→ℚ}(tab:Table q i τ c cut p7000 M R₀ μ b)
  (hc:0<c)(hu:0<τ)(hw:q.capW<p7000)(t:ℕ):
  Pricing q i τ t c cut p7000 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=pricing_time (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.price j k (m j) hj hk (hh j hj).2.2.1
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold PriceAt at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.room i:=by unfold limit at hk;omega
 let row:Row q i τ t c (n+1) p7000 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>factorial_ne
   (by unfold Tray.room at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold Row.pay charge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact course_le hn' h (hh j hj').1 (hh j hj').2.1
 exact course_nn hn' _ _ _
end
section
variable{μ μ' u s v z x y:ℚ}{D E M d e m n p:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
/-- After the largest shift is reached a single zero-price test suffices
for the entire infinite tail. -/
private lemma continue_cut{a b L m n:ℚ}(ha:0≤a)(hL:0≤L)(hm:0< m)
  (hmn:m≤n)(hc:a+m*b<L*m^2):a+n*b<L*n^2:=by
 have hb:b<L*m:=by
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only[ha,hc]
 have ht:=mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hb.le)
 have hn:=mul_nonneg (mul_nonneg hL (hm.le.trans hmn)) (sub_nonneg.mpr hmn)
 linarith only[ht,hn,hc]

structure Voucher(μ:ℚ) (D E m M:ℕ) (v u s z:ℚ):Prop where
 positive:0< m
 lo:0≤ s
 hi:s≤1
 start:0≤u
 stop:u<1
 cost_le:cost u≤z
 small:μ*((1-s^2)*D)≤u*m
 test:((D:ℚ)*E*(1-s)*(z+2*s)+m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2 ∨
  (D:ℚ)*E*(1-s)*(z+1127/1000*s)+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2) ∨
  (u≤17/250∧0<s ∧
   (D:ℚ)*E*JetVolume7111.Third.factor s+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2)
 pay:ticket D E s≤v

lemma Voucher.apply(a:Voucher μ D E m M v u s z)(hn:m≤n)(hd:d≤D)(he:e≤E)
  (h0:0≤μ')(hμ:μ'≤μ):PriceAt μ' d e n M v:=by
 have hμ₀:=h0.trans hμ
 have hx:=a.lo
 have hy:=a.hi
 have hu:=a.start
 have hw:0≤1-s:=sub_nonneg.mpr hy
 have hw':0≤1-s^2:=by nlinarith
 have hz:0≤cost u:=le_trans (by norm_num:(0:ℚ)≤89/10) (le_max_left _ _)
 have hz':=hz.trans a.cost_le
 have hn':(m:ℚ)≤n:=Nat.cast_le.mpr hn
 have hd':(d:ℚ)≤D:=Nat.cast_le.mpr hd
 have he':(e:ℚ)≤E:=Nat.cast_le.mpr he
 refine⟨u,s,hu,a.stop,?_,?_,?_⟩
 · refine le_trans ?_ (a.small.trans (mul_le_mul_of_nonneg_left hn' hu))
   gcongr
 · have:=a.cost_le
   rcases a.test with (old|sharp)|⟨hsmall,hpos,cut⟩
   · left
     left
     refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' old)
     gcongr
   · refine Or.inl (Or.inr ⟨le_max_left _ _,hx,hy,?_⟩)
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at sharp
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' sharp)
     gcongr
   · refine Or.inr ⟨hsmall,hpos,hy,?_⟩
     have hf:0≤JetVolume7111.Third.factor s:=mul_nonneg hw (by nlinarith [sq_nonneg s])
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at cut
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' cut)
     gcongr
 · apply le_trans _ a.pay
   unfold ticket
   split
   · exact le_rfl
   gcongr
end
section
variable{D T m M p h l q K:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
def rate(p h:ℕ):ℚ:=((9988+n4bZ h:ℚ)*1000)/(129*p)
def units(D T l:ℕ):ℕ:=
 if l=0 then 0 else D*T*l*l+(T+1)*1024^2

/-- The angular parameters are on lattices of denominators 1024 and 10000.
The price checks are natural-number inequalities throughout. -/
structure Stamp(D T m M p h l q K:ℕ):Prop where
 positive:0< m
 power:D<p
 angle:l≤1024
 distance:q<10000
 floor:8900≤K
 ceil:10000*(4000*10000+4001*(10000-q))≤K*(10000-q)^2
 small:(9988+n4bZ h)*1000*D*(1024^2-l^2)*10000≤q*129*p*m*1024^2
 test:(D*T*(1024-l)*(K*1024+2000*l)+(T+1)*m*1000*1024^2<M*m*m*1000*1024^2 ∨
  D*T*(1024-l)*(K*1024+1127*l)+(T+1)*m*3000*1024^2<M*m*m*1000*1024^2) ∨
  (q≤680∧0<l ∧
   D*T*(1024-l)*(8900*1024^2+1000*l^2)+3*((T+1)*m*1000*1024^2)*1024 <
    M*m*m*1000*1024^2*1024+D*T*(1024-l)*(5200*l*1024))

lemma Stamp.cost_le(a:Stamp D T m M p h l q K):
  cost (q/10000)≤(K:ℚ)/1000:=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hf:(8900:ℚ)≤K:=by exact_mod_cast a.floor
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr a.ceil
 push_cast [Nat.cast_sub a.distance.le] at hc
 have hh:0<1-(q:ℚ)/10000:=by linarith
 unfold cost
 refine max_le (by linarith) ?_
 field_simp
 linarith only[hc]

lemma Stamp.smallness(a:Stamp D T m M p h l q K):
  rate p h*((1-((l:ℚ)/1024)^2)*D)≤(q:ℚ)/10000*m:=by
 have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr a.small
 have hs:l^2≤1048576:=Nat.pow_le_pow_left a.angle 2
 push_cast [Nat.cast_sub hs] at hh
 unfold rate
 field_simp
 linarith only[hh]

lemma Stamp.voucher(a:Stamp D T m M p h l q K):
  Voucher (rate p h) D (p*T) m (p*M) ((p:ℚ)*units D T l/1024^2) (q/10000) (l/1024) (K/1000):=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hD:(D:ℚ)+1≤p:=by exact_mod_cast a.power
 have hl:(l:ℚ)≤1024:=by exact_mod_cast a.angle
 refine⟨a.positive,by positivity,by linarith,by positivity,by linarith,a.cost_le,a.smallness,?_,?_⟩
 · have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
   have h₂:=mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℚ) m)
   rcases a.test with (ht|ht)|⟨hu,hs,ht⟩
   · left
     left
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · left
     right
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · have hq:(q:ℚ)≤680:=by exact_mod_cast hu
     have hs':(0:ℚ)<l:=by exact_mod_cast hs
     refine Or.inr ⟨by linarith,by positivity,?_⟩
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     unfold JetVolume7111.Third.factor
     push_cast
     linarith only[h₁,h₂]
 · unfold ticket units
   by_cases h:l=0
   · simp[h]
   simp only[div_eq_zero_iff,Nat.cast_eq_zero,h,false_or,OfNat.ofNat_ne_zero,ite_false]
   push_cast
   linarith only[hD]
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
section
variable{i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g:ℕ}{q:Tray}

/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def shift(τ₀ c₀ m:ℕ):=(τ₀*(m+1)-1)/c₀
def reach(q:Tray)(i j δ:ℕ):=
 width (q.depth i) (q.room i) j (min (limit q i-j) δ)
def tagCap(B lo hi i g:ℕ):=
 B+hi*(g-i)-lo*(i-g)
def jetCap(q:Tray)(i j δ:ℕ):=q.depth i-j+5*reach q i j δ

theorem shift_le(hratio:τ*c₀≤τ₀*c)(hc:0<c)(h₀:0<c₀)
  (ht:c*(k-j)<τ*(m+1)):k-j≤ shift τ₀ c₀ m:=by
 unfold shift
 apply(Nat.le_div_iff_mul_le h₀).mpr
 have hx:=Nat.mul_lt_mul_of_pos_right ht h₀
 have hy:=Nat.mul_le_mul_right (m+1) hratio
 have hz:(k-j)*c₀<τ₀*(m+1):=by
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only[hx,hy]
 omega

theorem tag_le{B:ℕ}(hl:lo≤b)(hu:b≤hi)(hi₀:i₀≤ i)
  (hB:b*i<B)(hg:g≤δ):
  B-b*i-1+b*g+1≤tagCap B lo hi i₀ δ:=by
 have h₁:=Nat.mul_le_mul_left b hi₀
 have h₂:=Nat.mul_le_mul_left b hg
 have hB':B-b*i-1+(b*i+1)=B:=by
  rw[Nat.sub_sub,Nat.sub_add_cancel hB]
 unfold tagCap
 by_cases h:i₀≤δ
 · have hh:=Nat.mul_le_mul_right (δ-i₀) hu
   rw[Nat.mul_sub] at hh
   rw[Nat.sub_eq_zero_of_le h,mul_zero]
   omega
 · have hh:=Nat.mul_le_mul_right (i₀-δ) hl
   have hx:=Nat.mul_le_mul_left b (by omega:δ≤ i₀)
   rw[Nat.mul_sub b] at hh
   rw[Nat.sub_eq_zero_of_le (by omega:δ≤ i₀),mul_zero,add_zero]
   apply Nat.le_sub_of_add_le
   omega

private lemma subtract_le{a b c d:ℕ}(h:a≤b)(k:c≤d):a-d≤b-c:=by omega

theorem sizes_le(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.capW+q.capW/2)≤p)(hb:q.b*i<q.B)
  (hi₀:i₀≤ i)(hj₀:j₀≤j)(hk:k≤limit q i)(hδ:k-j≤δ):
  let r:=q.sizes i k j
  r 1<p∧r 0≤jetCap q i₀ j₀ δ∧r 1+p*r 2≤p*tagCap q.B lo hi i₀ (reach q i₀ j₀ δ):=by
 have hw:q.room i≤q.room i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
 have hd:q.depth i≤q.depth i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
 let g:=width (q.depth i) (q.room i) j (k-j)
 have hlim:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
 have hk':k≤limit q i₀:=hk.trans hlim
 have hle:k-j≤ min (limit q i₀-j₀) δ:=le_min (subtract_le hk' hj₀) hδ
 have hg:g≤reach q i₀ j₀ δ:=by
  unfold g reach width
  exact min_le_min
   (Nat.add_le_add (subtract_le hw (Nat.mul_le_mul_left _ hj₀)) (subtract_le hle hj₀))
   (Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hle))
 have hg':g≤q.capW+q.capW/2:=by
  have hw':q.room i≤q.capW:=Nat.sub_le _ _
  have hk'':k≤q.capW/2:=(le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
  exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
   ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
 have hc:=Nat.mul_le_mul_left q.a hg'
 have ht:=tag_le hl hu hi₀ hb hg
 have hr:q.left i+q.a*g<p:=by unfold Tray.left;omega
 change q.left i+q.a*g<p∧q.depth i-j+5*g≤jetCap q i₀ j₀ δ ∧
  q.left i+q.a*g+p*(q.right i+q.b*g)≤_
 refine⟨hr,?_,?_⟩
 · exact Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hg)
 refine le_trans ?_ (Nat.mul_le_mul_left p ht)
 rw[Nat.mul_succ]
 unfold Tray.right
 omega

end

section
variable{i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h:ℕ}{q:Tray}{μ:ℚ}

def quoteUnits(p x:ℕ):ℚ:=(p:ℚ)*x/1024^2

/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers(q:Tray)(lo hi τ₀ c₀ cut p M h i j m v:ℕ):Prop:=
 ∃i₀ j₀ m₀ δ l u K:ℕ,i₀≤ i∧j₀≤j∧m₀≤ m ∧
  (shift τ₀ c₀ m≤δ∨limit q i₀-j₀≤δ) ∧
  let d:=jetCap q i₀ j₀ δ
  let e:=tagCap q.B lo hi i₀ (reach q i₀ j₀ δ)
  Stamp d e (cut+m₀+1) M p h l u K∧units d e l≤v

theorem of_cells(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.capW+q.capW/2)≤p)(hb:q.b*i<q.B)
  (hc₀:0<c₀)(hc:0<c)(ht:τ*c₀≤τ₀*c)
  (hm:0≤μ)(hr:μ≤rate p h)(b:ℕ→ℕ→ℕ)
  (hcell:∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p M h i j m
   (if m<R₀ then b j m else 0)):
  Table q i τ c cut p (p*M) R₀ μ (fun j m=>quoteUnits p (b j m)):=by
 refine⟨fun _ _ _ _=>by unfold quoteUnits;positivity,?_⟩
 intro j k m hj hk hcost
 obtain⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩:=hcell j (hj.trans hk) m
 have hs:k-j≤δ:=by
  rcases hδ with hδ|hδ
  · exact(shift_le ht hc hc₀ hcost).trans hδ
  · have hd:q.depth i≤q.depth i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
    have hw:q.room i≤q.room i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
    have hx:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
    omega
 obtain⟨hA,hD,hE⟩:=sizes_le hl hu ha ha' hb hi₀ hj₀ hk hs
 refine⟨hA,?_⟩
 obtain⟨u',s',hu',hl',ha'',hc',hpay⟩:=
  a.voucher.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
 refine⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hv
 have h₂:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  (by norm_num:(0:ℚ)≤1024^2)
 by_cases hh:m<R₀
 · simpa[hh,quoteUnits] using h₂
 simpa[hh] using h₂

end
end
end
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical
variable{q:Tray}{i j p I₀ R₀ τ t c cut:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def boxSix(q:Tray)(i j:ℕ):=
 jets6 (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i)
def driftSix(q:Tray)(I₀:ℕ):= ∑i∈range I₀,boxSix q (i+1) 0
def tailSix(q:Tray):= ∑j∈range (limit q 0),boxSix q 0 (j+1)
def sumUnits(q:Tray)(I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 ∑i∈range I₀, ∑j∈range (limit q i+1), ∑m∈range R₀,b i j m
def spending(q:Tray)(τ t c cut p I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 1024^2*(t*driftSix q I₀+τ*cut*boxSix q 0 0+c*tailSix q)+6*τ*p*sumUnits q I₀ R₀ b

lemma box_eq(q:Tray)(i j:ℕ):(boxSix q i j:ℚ)=6*rankBox q i j:=by
 unfold boxSix rankBox
 rw[←bin_six];push_cast;rfl

lemma charge_eq(b:ℕ→ℕ→ℕ→ℕ)(q:Tray)(I₀ R₀ p:ℕ):
  (p:ℚ)*sumUnits q I₀ R₀ b =
   1024^2 * ∑i∈range I₀,volume q i R₀ (fun j m=>quoteUnits p (b i j m)):=by
 unfold sumUnits volume quoteUnits
 push_cast
 simp only[Finset.mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun m _=> ?_
 ring

lemma spending_eq(b:ℕ→ℕ→ℕ→ℕ)(q:Tray)(τ t c cut p I₀ R₀:ℕ):
  (spending q τ t c cut p I₀ R₀ b:ℚ) =
  6*1024^2*bill q τ t c cut I₀ R₀ (fun i j m=>quoteUnits p (b i j m)):=by
 have h₁:(driftSix q I₀:ℚ)=6*∑i∈range I₀,rankBox q (i+1) 0:=by
  unfold driftSix
  simp only[Nat.cast_sum,box_eq,mul_sum]
 have h₂:(tailSix q:ℚ)=6*∑j∈range (limit q 0),rankBox q 0 (j+1):=by
  unfold tailSix
  simp only[Nat.cast_sum,box_eq,mul_sum]
 unfold spending bill
 push_cast
 rw[h₁,h₂,box_eq]
 linear_combination 6*(τ:ℚ)*charge_eq b q I₀ R₀ p

lemma surplus{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(spending q τ t c cut p I₀ R₀ b:ℤ)<6*1024^2*R):
  36*bill q τ t c cut I₀ R₀ (fun i j m=>quoteUnits p (b i j m))<(R:ℚ):=by
 have hh:36*(spending q τ t c cut p I₀ R₀ b:ℚ)<6*1024^2*(R:ℚ):=by exact_mod_cast h
 rw[spending_eq] at hh
 linarith only[hh]
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
structure Receipt(q:Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<6*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 motion:0<c
 ceiling:τ*c₀≤τ₀*c
 cost:p7000*M+5000*p7000*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*income S q.capD q.capW J (q.A-1) (q.B-1) h


end
end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1650000
set_option maxRecDepth 16000
section
open Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry ProximityPrize.Benchmark
open scoped Classical
variable{a:Page}{q:Tray}{D T m l i j i₀ j₀ n δ:ℕ}

theorem divUp_mul(x y:ℕ)(hy:0<y):x≤divUp x y*y:=by
 unfold divUp
 have h:=(Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
 rw[Nat.succ_mul] at h
 omega

theorem stamp_ok(hm:0< m)(ht:a.stampTest D T m l=true):
  ∃q K:ℕ,Stamp D T m a.M p7000 a.top l q K:=by
 let q:=divUp ((9988+n4bZ a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 simp only[stampTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨hd,hl⟩,hq⟩,ht⟩:=ht
 rw[or_comm] at ht
 refine⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
 · have hy:0<y:=Nat.sub_pos_of_lt hq
   exact le_trans (divUp_mul _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
 · have hx:=divUp_mul ((9988+n4bZ a.top)*1000*D*(1024^2-l^2)*10000)
    (129*2130706433*m*1024^2) (by positivity)
   change _≤q*129*2130706433*m*1024^2
   simpa only[q,mul_assoc] using hx
 · rcases ht with (h|h)|h
   · exact Or.inl (Or.inl h)
   · left
     right
     change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2)<a.M*m*m*1000*1024^2 at h
     linarith only[h]
   · exact Or.inr h

structure Matches(a:Page) (q:Tray):Prop where
 six:q.x=6
 linear:q.y=1
 total:q.capD=a.D
 room:q.capW=a.W
 tags:q.B=a.B

def cap(a:Page)(i:ℕ):=min (a.D-6*i) ((a.W-i)/2)
theorem Matches.max(h:a.Matches q)(i:ℕ):limit q i=a.cap i:=by
 simp only[limit,cap,Tray.depth,Tray.room,h.six,h.linear,h.total,h.room,one_mul]

def paysAt(a:Page)(q:Tray)(i j n v:ℕ):=
 Covers q a.lo a.hi a.τ a.c a.cut p7000 a.M a.top i j n v

theorem slot_ok(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(hm:m≤n)
  (hd:δ≤a.cap i₀-j₀)(hd':shift a.τ a.c n≤δ∨a.cap i₀-j₀≤δ)
  (ht:a.slot i₀ j₀ m δ l<reject):
  a.paysAt q i j n (a.slot i₀ j₀ m δ l):=by
 let x:=a.D-6*i₀-j₀
 let y:=a.W-i₀-2*j₀
 let g:=min (y+(δ-j₀)) (x+2*δ)
 let D:=x+5*g
 let T:=a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
 have hx:reach q i₀ j₀ δ=g:=by
  simp only[reach,h.max,min_eq_right hd,width,Tray.room,Tray.depth,h.total,h.room,h.six,h.linear,one_mul]
  rfl
 have hy:jetCap q i₀ j₀ δ=D:=by rw[jetCap,hx,Tray.depth,h.total,h.six]
 have hz:tagCap q.B a.lo a.hi i₀ (reach q i₀ j₀ δ)=T:=by rw[hx,h.tags];rfl
 have ht':a.stampTest D T (a.cut+m+1) l=true:=by
  change (if a.stampTest D T (a.cut+m+1) l then units D T l else reject)<reject at ht
  split at ht
  · assumption
  exact False.elim ((lt_irrefl reject) ht)
 obtain⟨u,K,hs⟩:=stamp_ok (Nat.succ_pos _) ht'
 refine⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw[h.max];exact hd',?_⟩
 dsimp only
 rw[hy,hz]
 refine⟨hs,?_⟩
 change units D T l≤ if a.stampTest D T (a.cut+m+1) l then units D T l else reject
 rw[ite_eq_left ht']

end

section
open Finset
open scoped Classical
variable{a:Page}{q:Tray}{i j i₀ j₀ m n u v:ℕ}
def length(a:Page):=144*a.step
def Paid(a:Page)(q:Tray)(i j m v:ℕ):Prop:=
 ∃b:ℕ→ℕ,(∑k∈range a.length,b k)≤v ∧
  ∀k,m≤k→a.paysAt q i j k (if k<a.length then b k else 0)

theorem paysAt.mono(h:a.paysAt q i j n u)(hu:u≤v):a.paysAt q i j n v:=by
 obtain⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩:=h
 exact⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩

theorem Paid.extend(h:a.Paid q i j (m+a.step) v)(hm:m+a.step≤a.length)
  (hs:∀k,m≤k→k< m+a.step→a.paysAt q i j k u):
  a.Paid q i j m (a.step*u+v):=by
 obtain⟨b,hb,hd⟩:=h
 let r:=fun k=>if k∈Ico m (m+a.step) then u else 0
 refine⟨fun k=>r k+b k,?_,?_⟩
 · rw[sum_add_distrib]
   refine Nat.add_le_add ?_ hb
   unfold r
   rw[←sum_filter]
   have hx:(range a.length).filter (fun k=>k∈Ico m (m+a.step))=Ico m (m+a.step):=by
    ext k
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   rw[hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
 intro k hk
 by_cases h:k< m+a.step
 · rw[ite_eq_left (h.trans_le hm)]
   apply(hs k hk h).mono
   dsimp only[r]
   rw[ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
   omega
 refine(hd k (by omega)).mono ?_
 split
 · exact Nat.le_add_left _ _
 · exact le_rfl

theorem scan_ok(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(ha:0<a.step)
  (f m z prior:ℕ)(hm:m+f*a.step≤a.length)
  (ht:a.scan i₀ j₀ f m z prior<reject):
  a.Paid q i j m (a.scan i₀ j₀ f m z prior):=by
 induction f generalizing m z prior with
 | zero=>rw[scan] at ht;exact False.elim ((lt_irrefl _) ht)
 | succ f ih=>
  let t:=a.cap i₀-j₀
  let δ:=min t ((a.τ*(m+a.step)-1)/a.c)
  rw[scan] at ht ⊢
  by_cases hz:z=1
  · simp only[hz,ite_true] at ht ⊢
    refine⟨fun _=>0,by simp,?_⟩
    intro k hk
    simp only[ite_self]
    have hy:=slot_ok h hi hj hk (le_rfl:t≤a.cap i₀-j₀) (Or.inr le_rfl) ht
    have he:a.slot i₀ j₀ m t 0=0:=by
     change a.slot i₀ j₀ m t 0<reject at ht
     simp only[slot,ite_true] at ht ⊢
     split at ht
     next hx=>simp only[hx,ite_true]
     exact False.elim ((lt_irrefl _) ht)
    rwa[he] at hy
  · simp only[hz,ite_false] at ht ⊢
    rw[Nat.succ_mul] at hm
    have hs:a.slot i₀ j₀ m δ (z%2048)<reject:=
     lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
    refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
     (by omega) ?_
    intro k hk hk'
    refine slot_ok h hi hj hk (min_le_left _ _) ?_ hs
    have hh:shift a.τ a.c k≤(a.τ*(m+a.step)-1)/a.c:=
     Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
    unfold cap
    omega
end
end
section
open Finset
open scoped Classical
section
variable{a:Page}{q:Tray}{i j x m v:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
def least(a:Page)(q:Tray)(i j:ℕ):=
 sInf {v | a.Paid q i j 0 v∨reject≤v}

theorem least_paid(h:a.least q i j<reject):a.Paid q i j 0 (a.least q i j):=by
 have hne:{v | a.Paid q i j 0 v∨reject≤v}.Nonempty:=⟨reject,Or.inr le_rfl⟩
 exact(show a.Paid q i j 0 (a.least q i j)∨reject≤a.least q i j from
  Nat.sInf_mem hne).resolve_right h.not_ge

theorem least_le(h:a.Matches q)(ha:0<a.step)(hi:i≤x){y:ℕ}(hj:j≤y)(z:ℕ):
  a.least q x y≤a.scan i j 144 0 z 0:=by
 apply Nat.sInf_le
 by_cases hn:a.scan i j 144 0 z 0<reject
 · exact Or.inl (scan_ok h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
 exact Or.inr (le_of_not_gt hn)

theorem take_part{n j r w u:ℕ}(f:ℕ→ℕ)(hn:n≤u)
  (h:∀y,j≤y→f y≤w):
  ∑y∈Ico j n,f y≤w*min r (u-j) + ∑y∈Ico (j+r) n,f y:=by
 by_cases hj:j≤n
 · let b:=min (j+r) n
   have hb:j≤b:=le_min (Nat.le_add_right _ _) hj
   have hc:b≤n:=min_le_right _ _
   rw[←sum_Ico_consecutive _ hb hc]
   apply Nat.add_le_add
   · calc
      _≤ ∑_∈Ico j b,w:=sum_le_sum fun _ hy=>h _ (mem_Ico.mp hy).1
      _=w*(b-j):=by rw[sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
      _≤_:=Nat.mul_le_mul_left w (by unfold b;omega)
   · by_cases ht:j+r≤n
     · simp[b,min_eq_left ht]
     simp[b,min_eq_right (le_of_not_ge ht)]
 · rw[Ico_eq_empty_of_le (by omega:n≤j),sum_empty]
   exact Nat.zero_le _

theorem cap_le(a:Page)(hi:i≤x):a.cap x≤a.cap i:=by
 unfold cap;omega

theorem row_ok(h:a.Matches q)(ha:0<a.step)(hi:i≤x)(w:List ℕ)(j:ℕ)
  (hr:a.row i j w<reject):
  (∑y∈Ico j (a.cap x+1),a.least q x y)*min a.di (a.stop-i)≤a.row i j w:=by
 induction w generalizing j with
 | nil=>
  rw[row] at hr ⊢
  split at hr
  next hh=>
   have hx:a.cap i<j:=hh
   rw[Ico_eq_empty_of_le (Nat.succ_le_of_lt ((cap_le a hi).trans_lt hx)),sum_empty,zero_mul]
   exact Nat.zero_le _
  exact False.elim ((lt_irrefl _) hr)
 | cons z zs ih=>
  rw[row] at hr ⊢
  have hh:=take_part (r:=a.dj) (a.least q x) (Nat.succ_le_succ (cap_le a hi))
   (fun y hy=>least_le h ha hi (j:=j) hy z)
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw[Nat.add_mul]
  exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
   (ih _ ((Nat.le_add_left _ _).trans_lt hr))

end
section
variable{a:Page}{q:Tray}{i j k u v:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
def line(a:Page)(q:Tray)(i:ℕ):= ∑y∈range (a.cap i+1),a.least q i y

theorem line_ok(h:a.Matches q)(ha:0<a.step)(w:List ℕ)(i:ℕ)
  (hr:a.row i 0 w<reject):
  ∑x∈Ico i (min a.stop (i+a.di)),a.line q x≤a.row i 0 w:=by
 let n:=min a.di (a.stop-i)
 have hn: #(Ico i (min a.stop (i+a.di)))=n:=by rw[Nat.card_Ico];unfold n;omega
 by_cases h₀:n=0
 · rw[card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
 apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
 rw[Finset.sum_mul]
 calc
  _≤ ∑_∈Ico i (min a.stop (i+a.di)),a.row i 0 w:=by
   apply sum_le_sum
   intro x hx
   have hh:=row_ok h ha (mem_Ico.mp hx).1 w 0 hr
   have he:Ico 0 (a.cap x+1)=range (a.cap x+1):=by ext;simp
   rw[he] at hh
   exact hh
  _=_:=by rw[sum_const,hn,smul_eq_mul,mul_comm]

theorem rows_ok(h:a.Matches q)(ha:0<a.step)(w:List (List ℕ))(i:ℕ)
  (hr:a.rows i w<reject):
  ∑x∈Ico i (min a.stop (i+a.di*w.length)),a.line q x≤a.rows i w:=by
 induction w generalizing i with
 | nil=>
  rw[List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
  exact Nat.zero_le _
 | cons w ws ih=>
  rw[rows] at hr ⊢
  have h₁:=line_ok h ha w i ((Nat.le_add_right _ _).trans_lt hr)
  have h₂:=ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
  rw[List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
  by_cases ht:i+a.di≤a.stop
  · rw[min_eq_right ht] at h₁
    rw[←sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
    exact Nat.add_le_add h₁ h₂
  · rw[min_eq_left (by omega:a.stop≤ i+a.di+a.di*ws.length)]
    rw[min_eq_left (by omega:a.stop≤ i+a.di)] at h₁
    exact h₁.trans (Nat.le_add_right _ _)

def Audit(a:Page)(i j v:ℕ):Prop:=
 i≤j∧ ∀q,a.Matches q→ ∑x∈Ico i j,a.line q x≤v

theorem gather(w:List (List ℕ))
  (ht:a.rows i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
  a.Audit i j v:=by
 obtain⟨h,hv,ha,hij,hj,hk⟩:=ht
 refine⟨hij,fun q hq=>le_trans ?_ ((rows_ok hq ha w i (h.trans_lt hv)).trans h)⟩
 apply sum_le_sum_of_subset
 intro x hx
 simp only[mem_Ico,lt_min_iff] at hx ⊢
 omega

theorem Audit.append(h:a.Audit i j u)(h':a.Audit j k v):a.Audit i k (u+v):=by
 refine⟨h.1.trans h'.1,fun q hq=> ?_⟩
 rw[←sum_Ico_consecutive _ h.1 h'.1]
 exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

theorem Stamped.audit(h:a.Stamped i j v):a.Audit i j v:=by
 induction h with
 | gather w ht=>exact Page.gather w ht
 | append _ _ hl hr=>exact hl.append hr

end
section
variable{a:Page}{q:Tray}{i j k u v I₀:ℕ}
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
theorem Audit.afford(h:a.Audit 0 a.stop v)(hv:v<reject)
  (hq:a.Matches q)(hi:I₀≤a.stop):
  ∃b:ℕ→ℕ→ℕ→ℕ,sumUnits q I₀ a.length b≤v ∧
   ∀i<I₀, ∀j≤limit q i, ∀m,a.paysAt q i j m (if m<a.length then b i j m else 0):=by
 have hh: ∑x∈range I₀,a.line q x≤v:=by
  refine le_trans ?_ (h.2 q hq)
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
 have paid (i:ℕ) (hi:i<I₀) (j:ℕ) (hj:j≤limit q i):
   a.Paid q i j 0 (a.least q i j):=by
  rw[hq.max] at hj
  have hx:a.line q i≤ ∑x∈range I₀,a.line q x:=
   single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hy:a.least q i j≤a.line q i:=
   single_le_sum (f:=a.least q i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact least_paid (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
 unfold Paid at paid
 choose! b hb hc using paid
 refine⟨b,?_,fun i hi j hj m=>hc i hi j hj m (Nat.zero_le _)⟩
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 unfold line
 rw[←hq.max]
 exact sum_le_sum fun j hj=>hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))

open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
structure Within(a:Page) (q:Tray) (τ c I₀ fee:ℕ):Prop where
 matchesTray:a.Matches q
 positive:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:a.lo≤q.b
 high:q.b≤a.hi
 bound:I₀≤a.stop
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<6*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<a.c
 motion:0<c
 ceiling:τ*a.c≤a.τ*c
 cost:p7000*a.M+5000*p7000*q.b≤fee*100000000000000

def totalSix(a:Page)(q:Tray)(τ t c I₀ v:ℕ):=
 1024^2*(t*driftSix q I₀+τ*a.cut*boxSix q 0 0+c*tailSix q)+6*τ*p7000*v

theorem Audit.receipt(ok:a.Audit 0 a.stop v)(hv:v<reject)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.totalSix q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*Atlas71.Physical.Mixed.income S q.capD q.capW J (q.A-1) (q.B-1) h):
  ∃b,Receipt q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.afford hv fit.matchesTray fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
  fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
 have hh:spending q τ (2*h) c a.cut p7000 I₀ a.length b≤a.totalSix q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
end
end Iris71.Geo.Radial.Sextic.Page
end
open Iris71.Geo.Radial.Quintic (drift depthTail blocks_eq)

namespace Iris71.Geo.Radial.Sextic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ

namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨6,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47284+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*r.x.bank r.J r.A r.p.B h -
  36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<6*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47284+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 p7000*r.p.M+5000*p7000*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5526∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178305+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1125):ℕ)∧0<r.margin r.p.top∧(if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1125)<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance

structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 6 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready

variable{r:Book}{a b h m:ℕ}

theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin Stock.bank
 ring

theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:(if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1125)≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1125):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1125):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1125):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1125):ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Sextic
namespace Iris71.Geo.Radial.Sextic.Book
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:(if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1125)≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.p.c+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*p7000) hb') (p7000*r.p.M)) hfee

end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 linarith only[hh,hx,hs]

theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact ok.audit.receipt hv (within ok w) (cash ok w)

end
end Iris71.Geo.Radial.Sextic.Book
namespace Iris71.Geo.Radial.Sextic.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable{l t s k f A B x y:ℕ}

theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'


def charge(a:ℕ):ℕ:=
 if a≤900 then 760 else if a≤3000 then 810 else if a≤6000 then 860 else 930

def Lane(l t s k:ℕ):Prop:=
 Row l t s k 760 1 900 1 24∧Row l t s k 810 901 3000 1 24 ∧
 Row l t s k 860 3001 6000 1 24∧Row l t s k 930 6001 11000 1 24

theorem Lane.find(u:Lane l t s k){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤24):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=charge a∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold charge
 split_ifs with r n q
 · exact u.1 a b ha r hb hb'
 · exact u.2.1 a b (by omega) n hb hb'
 · exact u.2.2.1 a b (by omega) q hb hb'
 · exact u.2.2.2 a b (by omega) ha' hb hb'

end Iris71.Geo.Radial.Sextic.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
section

/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<6*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
  (hsurplus:36*bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
   (income S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+5000*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>bundle_box_six F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
section

variable{τ₀ c₀ lo hi top fee:ℕ}
theorem subset_of_receipt(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 exact(of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
  hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char (2*h)
end
section

variable{book:Book}{m:ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end
end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Catalog
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
section
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(u:Lane l t j k)(cutoff:(if l=1000 then 1212 else if l=1468 then 1687 else 1125)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤24)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<charge (planeA F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by rw[h₀];exact cutoff,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=n4b1 hi
 unfold rate
 gcongr

end
section
variable{d h m:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
theorem weight_rate(h:ℕ):n5As h=rate p7000 h:=by
 unfold n5As rate
 norm_num[p7000]
<;>ring

theorem weight_ceiling(hu:h≤5526):n5As h*43≤1/100:=by
 have hx:(n4bZ h:ℚ)≤5526:=by exact_mod_cast (n4b0 h).trans hu
 unfold n5As
 norm_num[p7000]
 linarith

def Price6(g:Decoders)(s:K)(U₀:Finset K)(h m:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {Γ:Finset K} {d:ℕ},
  Γ⊆U₀→planeX F=6→planeY F=1→0<planeA F→planeA F≤80 →
  0<planeB F→planeB F≤24→On g s P Γ →
  PlaneLaw P F d→InGraph P F H→TwoLight P →
  Γ.card<charge (planeA F)*100000000000000

theorem Lane.components(u:Lane 1125 1211 883 0)
  (hl:1125≤h)(hu:h≤1211)(hm:m≤h)(hs:883≤ m)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C):
  Price6 g s U₀ h m:=by
 intro P F H Γ d hsub hx hy ha ha' hb hb' on₀ law graph light
 exact u.price (by norm_num;omega) hl hu hs hm (by omega) hx hy ha (by omega) hb hb' on₀
  (samples72 ch agree he (by omega) (by omega) hsub) (weight_nn72 h) (weight_ceiling (by omega))
  hsub ch agree he lif law graph light (weight_rate h).le
end
end Iris71.Geo.Radial.Sextic.Catalog
end
section
set_option autoImplicit false

-- Uniform estimates for the first price band
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Uniform
open ProximityPrize.Benchmark Atlas71.Physical Atlas71.Physical.Mixed

structure Receipt(q:Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<6*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 motion:0<c
 ceiling:τ*c₀≤τ₀*c
 cost:p7000*M+5000*p7000*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*principal S q.capD q.capW J (q.A-1) (q.B-1) h

variable{a:Page}{q:Tray}{h J S τ c fee I₀ v:ℕ}
theorem fromAudit(ok:a.Audit 0 a.stop v)(hv:v<Page.reject)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.totalSix q τ c c I₀ v:ℤ) <
   6*1024^2*Atlas71.Physical.Mixed.principal S q.capD q.capW J (q.A-1) (q.B-1) h):
  ∃b,Receipt q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.afford hv fit.matchesTray fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
  fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
 have hh:spending q τ c c a.cut p7000 I₀ a.length b≤a.totalSix q τ c c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Sextic.Uniform
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Uniform
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ

namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨6,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47236+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*gross r.x r.J r.A r.p.B h -
  36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<6*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47236+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 p7000*r.p.M+5000*p7000*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5526∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178305+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo 981:ℕ)∧0<r.margin r.p.top∧981<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance

structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 6 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready

variable{r:Book}{a b h m:ℕ}

theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin gross Stock.bank
 ring

theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:981≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo 981:ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo 981:ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo 981:ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo 981:ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Sextic.Uniform
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Uniform.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}

structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:981≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.p.c+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*p7000) hb') (p7000*r.p.M)) hfee

end Iris71.Geo.Radial.Sextic.Uniform.Book
end

section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Sextic.Uniform.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}

theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=gross_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  have h₅:0≤(r.p.c:ℤ)+3*((h:ℤ)-r.lo):=by omega
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 linarith only[hh,hx,hs]

theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact fromAudit ok.audit hv (within ok w) (cash ok w)

end Iris71.Geo.Radial.Sextic.Uniform.Book
end
end

namespace Iris71.Geo.Radial.Sextic.Uniform.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable{l t s k f A B x y:ℕ}

theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'


def Lane(l t s k:ℕ):Prop:=
 Row l t s k 760 1 900 1 24∧Row l t s k 810 901 3000 1 24 ∧
 Row l t s k 860 3001 6000 1 24∧Row l t s k 930 6001 11000 1 24

theorem Lane.find(u:Lane l t s k){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤24):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=Sextic.Catalog.charge a∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Sextic.Catalog.charge
 split_ifs with r n q
 · exact u.1 a b ha r hb hb'
 · exact u.2.1 a b (by omega) n hb hb'
 · exact u.2.2.1 a b (by omega) q hb hb'
 · exact u.2.2.2 a b (by omega) ha' hb hb'

end Iris71.Geo.Radial.Sextic.Uniform.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Uniform
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
section

/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<6*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ c c cut p7000 M R₀ μ (b i))
  (hsurplus:36*bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b <
   (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+5000*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_uniform (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
  (bundle g s U₀ A B d₀ w₀ τ c c) (fun _=>bundle_box_six F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
section

variable{τ₀ c₀ lo hi top fee:ℕ}
theorem subset_of_receipt(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 exact(of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
  hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char c
end
section

variable{book:Book}{m:ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end
end Iris71.Geo.Radial.Sextic.Uniform
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Uniform.Catalog
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(u:Lane 981 1211 0 0)
  (hl:981≤h)(hu:h≤1211)(hm':m≤h)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤24)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Sextic.Catalog.charge (planeA F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,hl,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=n4b1 hi
 unfold rate
 gcongr

theorem Lane.components(u:Lane 981 1211 0 0)
  (hl:981≤h)(hu:h≤1211)(hm:m≤h)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→HasMixedLift g s U₀ h τ C):
  Sextic.Catalog.Price6 g s U₀ h m:=by
 intro P F H Γ d hsub hx hy ha ha' hb hb' on₀ law graph light
 exact u.price hl hu hm hx hy ha (by omega) hb hb' on₀
  (samples72 ch agree he (by omega) (by omega) hsub) (weight_nn72 h) (Sextic.Catalog.weight_ceiling (by omega))
  hsub ch agree he lif law graph light (Sextic.Catalog.weight_rate h).le
end Iris71.Geo.Radial.Sextic.Uniform.Catalog
end
