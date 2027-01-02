import ProximityPrize.SubmissionLower.FastShore20
import ProximityPrize.SubmissionLower.MinorUse20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 50000000
set_option maxRecDepth 44000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
section
open Gauss MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
namespace kWn
/-- Clear once at the smaller of the two available vertical degrees. -/
def d4p(d w j δ:ℕ):=min w (d+j+δ)
def width(d w j δ:ℕ):=min (w-2*j+(δ-j)) (d-j+2*δ)
theorem kcl{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w):
  2*j≤d4p d w j δ∧d4p d w j δ-2*j+(δ-j)≤width d w j δ:=by
 unfold d4p width
 omega
def increment(a b:ℕ):Fin 3→ℕ:= ![15,2*a,2*b]
def divisor(a b:ℕ):Fin 3→ℕ:= ![7,a,b]
def af6(d w A B a b:ℕ):Fin 3→ℕ:= ![d+7*w,A+a*w,B+b*w]
theorem size{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w)(A B a b:ℕ)(x:Fin 3):
  af6 d (d4p d w j δ) A B a b x-j*increment a b x+(δ-j)*divisor a b x ≤
   af6 (d-j) (width d w j δ) A B a b x:=by
 obtain⟨hle,hwid⟩:=kcl (δ:=δ) hj hw
 have one (n:ℕ):
   n*d4p d w j δ+(δ-j)*n≤j*(2*n)+n*width d w j δ:=by
  have hm:=Nat.mul_le_mul_left n hwid
  rw[Nat.mul_add,Nat.mul_sub] at hm
  have hs:=Nat.mul_le_mul_left n hle
  rw[mul_comm (δ-j),show j*(2*n)=n*(2*j) by ring]
  omega
 fin_cases x
 · simp[af6,increment,divisor]
   omega
 · simp[af6,increment,divisor]
   have hone:=one a
   have:=Nat.mul_le_mul_left a hle
   rw[show a*(2*j)=j*(2*a) by ring] at this
   omega
 · simp[af6,increment,divisor]
   have hone:=one b
   have:=Nat.mul_le_mul_left b hle
   rw[show b*(2*j)=j*(2*b) by ring] at this
   omega
/-- The two tag coordinates use a single base-p expansion. -/
theorem kcA{A B p:ℕ}(ha:A<p)(x:ℕ)(hb:B<x):
  A+p*B<p*x:=by
 have h:p*(B+1)≤p*x:=Nat.mul_le_mul_left p hb
 rw[Nat.mul_add,mul_one] at h
 omega
theorem agd{n τ C j k m cut:ℕ}(hc:0<C)
  (ht:n<τ*m+C*j)(hk:τ*cut+C*k≤n)(hj:j≤k):
  C*(k-j)<τ*(m-cut):=by
 rw[Nat.mul_sub,Nat.mul_sub]
 have hh:=Nat.mul_le_mul_left C hj
 omega
end kWn
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
section
namespace kWn
variable{L T:V₃}{Q F:R}{d w A B a b j δ U k:ℕ}
def atom(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ):=
 MvPolynomial.X 0^e 0*T^e 1*MvPolynomial.X 1^e 3*MvPolynomial.X 2^e 4*L^(U-(e 1+2*e 2))
def project(L T:V₃)(U:ℕ):R →ₗ[Ω] Polynomial V₃:=
 (MvPolynomial.basisMonomials (Fin 5) Ω).constr Ω fun e=>
  Polynomial.C (atom L T U e)*Polynomial.X^(e 2)
theorem keP(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ)(c:Ω):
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
theorem d4y(L T:V₃)(U:ℕ)(Q:R):
  (project L T U Q).natDegree≤degreeOf 2 Q:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n hn
 conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 refine sum_eq_zero fun e he=> ?_
 rw[keP,Polynomial.coeff_C_mul_X_pow]
 have h:e 2<n:=lt_of_le_of_lt (monomial_le_degreeOf 2 he) hn
 split<;>first | rfl | omega
def kg8(a b:ℕ):Fin 3→ℕ:= ![8,a,b]
theorem kb2{e:Fin 5 →₀ ℕ}(c:Ω)(x:Fin 3)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤kg8 a b x)
  (he:e 0+e 1+e 2≤d)(hw:e 1+2*e 2≤U)(ha:e 3≤A)(hb:e 4≤B):
  degreeOf x (C c*atom L T U e)+e 2*increment a b x≤af6 d U A B a b x:=by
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
   fin_cases x<;>simp[degreeOf_X,divisor,kg8,increment,af6]<;>omega
theorem d4x(hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤kg8 a b x)
  (x:Fin 3)(n:ℕ)
  (hn:(project L T (d4p d w j δ) Q).coeff n≠0):
  degreeOf x ((project L T (d4p d w j δ) Q).coeff n)+n*increment a b x ≤
   af6 d (d4p d w j δ) A B a b x:=by
 let U:=d4p d w j δ
 have formula:(project L T U Q).coeff n =
   ∑e∈Q.support,(project L T U (monomial e (Q.coeff e))).coeff n:=by
  conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 rw[formula] at hn ⊢
 have hterm (e:Fin 5 →₀ ℕ) (he:e∈Q.support):
   degreeOf x (C (Q.coeff e)*atom L T U e)+e 2*increment a b x≤af6 d U A B a b x:=by
  obtain⟨h₁,h₂,h₃,h₄⟩:=hq e he
  have hz:=(monomial_le_degreeOf 2 he).trans hk
  exact kb2 _ _ hl ht h₁ (le_min h₂ (by omega)) h₃ h₄
 obtain⟨e,he,he'⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 rw[keP,Polynomial.coeff_C_mul_X_pow] at he'
 have hz:n=e 2:=by split at he'<;>first | contradiction | omega
 have hm:n*increment a b x≤af6 d U A B a b x:=by
  rw[hz]
  exact le_trans (Nat.le_add_left _ _) (hterm _ he)
 refine(Nat.le_sub_iff_add_le hm).mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
 intro f hf
 rw[keP,Polynomial.coeff_C_mul_X_pow]
 split
 · have h:f 2=n:=by omega
   have h':=hterm f hf
   rw[h] at h'
   exact Nat.le_sub_of_add_le h'
 simp
end kWn
end
section
namespace kWn
variable{F Q:R}{L T:V₃}{d w A B j δ U:ℕ}
def kdP(F:R):V₃ →+* Root F:=(AdjoinRoot.of (plane F)).comp η
theorem kdQ[Fact (Irreducible (plane F))](hl:L≠0):kdP F L≠0:=by
 exact(map_ne_zero_iff (AdjoinRoot.of (plane F)) (AdjoinRoot.of (plane F)).injective).mpr
  ((map_ne_zero_iff η (IsFractionRing.injective V₃ Scalar)).mpr hl)
theorem kho(F:R)(i:Fin 5):
  vertical F (MvPolynomial.X i)= ![Polynomial.C (kdP F (MvPolynomial.X 0)),Polynomial.C (AdjoinRoot.root (plane F)),
   Polynomial.X,Polynomial.C (kdP F (MvPolynomial.X 1)),Polynomial.C (kdP F (MvPolynomial.X 2))] i:=by
 by_cases hi:i=2
 · subst i
   change (unpack 2 (MvPolynomial.X 2)).map (residue F)=Polynomial.X
   rw[unpack,aeval_X,if_pos rfl,Polynomial.map_X]
 rw[bcm _ (degreeOf_X_of_ne (Ne.symm hi))]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (MvPolynomial.X i)))=_
 rw[kfh]
 fin_cases i<;>first | rfl | exact False.elim (hi rfl)
theorem khm(F:R)(c:Ω):
  vertical F (C c)=Polynomial.C (kdP F (C c)):=by
 rw[bcm _ (degreeOf_C ..)]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (algebraMap Ω R c)))=_
 rw[plane.commutes]
 change Polynomial.C (AdjoinRoot.of (plane F) (algebraMap Ω Scalar c))=_
 rw[IsScalarTower.algebraMap_apply Ω V₃ Scalar]
 rfl
theorem khn(F:R)(e:Fin 5 →₀ ℕ)(c:Ω):
  vertical F (monomial e c) =
   Polynomial.C (kdP F (C c)*kdP F (MvPolynomial.X 0)^e 0*AdjoinRoot.root (plane F)^e 1 *
    kdP F (MvPolynomial.X 1)^e 3*kdP F (MvPolynomial.X 2)^e 4)*Polynomial.X^e 2:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_five]
 simp only[map_mul,map_pow,kho,khm,Matrix.cons_val_zero,
  Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ]
 ring
private theorem kfP{E:Type} [Field E](l t y:E)(hl:l≠0)(h:l*y=t)
  (r s:ℕ)(hs:r+2*s≤U):
  t^r*l^(U-(r+2*s))=l^U*y^r*((l^2)⁻¹)^s:=by
 have hh:l^U=l^(U-(r+2*s))*l^r*(l^2)^s:=by
  rw[←pow_mul,←pow_add,←pow_add,show U-(r+2*s)+r+2*s=U by omega]
 have hn:=pow_ne_zero s (pow_ne_zero 2 hl)
 rw[←h,hh,mul_pow,inv_pow]
 field_simp
theorem kfB[Fact (Irreducible (plane F))]
  (e:Fin 5 →₀ ℕ)(c:Ω)(hl:L≠0)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F T)
  (hu:e 1+2*e 2≤U):
  ((project L T U (monomial e c)).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (kdP F L^U) *
   (vertical F (monomial e c)).comp (Polynomial.C ((kdP F L^2)⁻¹)*Polynomial.X):=by
 rw[keP,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
  Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,khn,
  Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
 change Polynomial.C (kdP F (C c*atom L T U e))*Polynomial.X^(e 2)=_
 have key:=kfP _ _ _ (kdQ hl) hr (e 1) (e 2) hu
 rw[atom]
 simp only[map_mul,map_pow,mul_pow]
 have h:=congrArg (Polynomial.C:Root F →+* Polynomial (Root F)) key
 simp only[map_mul,map_pow] at h
 linear_combination Polynomial.C (kdP F (C c))*Polynomial.C (kdP F (MvPolynomial.X 0))^e 0 *
  Polynomial.C (kdP F (MvPolynomial.X 1))^e 3*Polynomial.C (kdP F (MvPolynomial.X 2))^e 4*Polynomial.X^e 2*h
theorem d4z[Fact (Irreducible (plane F))]
  (hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)(hl:L≠0)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F T):
  ((project L T (d4p d w j δ) Q).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (kdP F L^d4p d w j δ) *
   (vertical F Q).comp (Polynomial.C ((kdP F L^2)⁻¹)*Polynomial.X):=by
 rw[as_sum Q,map_sum,Polynomial.map_sum,Polynomial.map_sum,map_sum,Polynomial.sum_comp,Finset.mul_sum]
 refine Finset.sum_congr rfl fun e he=>kfB e _ hl hr ?_
 have h:=(hq e he).1
 have hz:=(monomial_le_degreeOf 2 he).trans hk
 exact le_min (hq e he).2.1 (by omega)
end kWn
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace kWn
variable{F Q:R}{L T U W:V₃}{a b:ℕ}
def pull:R →ₐ[Ω] V₃:=
 aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 1,MvPolynomial.X 2]
lemma kfD(h₁:degreeOf 1 Q=0)(h₂:degreeOf 2 Q=0):
  rename kb3 (pull Q)=Q:=by
 apply MvPolynomial.hom_congr_vars (f₁:=((rename kb3).comp pull).toRingHom)
  (f₂:=RingHom.id R) (p₁:=Q) _ _ rfl
 · ext c:1
   exact((rename kb3).comp pull).commutes c
 intro i hi _
 have hi':=mem_vars_iff_degreeOf_ne_zero.mp hi
 change rename kb3 (pull (MvPolynomial.X i))=MvPolynomial.X i
 rw[pull,aeval_X]
 fin_cases i
 · exact rename_X _ 0
 · exact(hi' h₁).elim
 · exact(hi' h₂).elim
 · exact rename_X _ 1
 exact rename_X _ 2
theorem kgs(h:d4n Q 8 1 a b):
  ∃L T:V₃,Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T ∧
   (∀x,degreeOf x L≤divisor a b x)∧(∀x,degreeOf x T≤kg8 a b x):=by
 let f:=unpack 1 Q
 let v:=fun i=>pull (f.coeff i)
 have hv (i):rename kb3 (v i)=f.coeff i:=
  kfD (bcf ..) (Nat.eq_zero_of_le_zero ((h.khg (i:=i)).bound.trans (by omega)))
 have hx:f.natDegree≤1:=(bcg ..).trans
  (degreeOf_le_iff.mpr fun e he=>by have:=(h e he).2.1;omega)
 have dim (i:ℕ) (x:Fin 3):degreeOf x (v i)≤(![8-i,a,b]:Fin 3→ℕ) x:=by
  rw[←degreeOf_rename_of_injective aEo,hv,degreeOf_le_iff]
  intro e he
  obtain⟨hd,_,ha,hb⟩:=h.khg (i:=i) e he
  fin_cases x
  · change e 0≤8-i
    omega
  · exact ha
  exact hb
 refine⟨v 1,v 0,?_,dim 1,dim 0⟩
 have hp:=congrArg (Polynomial.eval (MvPolynomial.X (1:Fin 5):R))
  (Polynomial.eq_X_add_C_of_natDegree_le_one hx)
 rw[hv,hv]
 simpa only[f,khh,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
  Polynomial.eval_X] using hp
lemma kfM(F:R)(v:V₃):
  residue F (rename kb3 v)=kdP F v:=by
 induction v using MvPolynomial.induction_on with
 | C c=>
  rw[rename_C]
  exact Polynomial.C_injective (by rw[←bcm _ (degreeOf_C ..),khm])
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,map_mul,rename_X]
  congr 1
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X _))=_
  rw[kfh]
  fin_cases i<;>rfl
lemma aCd(z:Fin 5→Ω)(v:V₃):
  aeval z (rename kb3 v)=aeval (d4o z) v:=by
 have h:(aeval z).comp (rename (R:=Ω) kb3)=aeval (d4o z):=by
  ext i:1
  rw[AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
  fin_cases i<;>rfl
 exact DFunLike.congr_fun h v
lemma kfe(v:V₃):pderiv 1 (rename kb3 v)=0:=by
 induction v using MvPolynomial.induction_on with
 | C c=>rw[rename_C,pderiv_C]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,add_zero]
 | mul_X f i hf=>
  have h:kb3 i≠1:=by fin_cases i<;>decide
  rw[map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne h,zero_mul,mul_zero,add_zero]
lemma kb4(h:Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  pderiv 1 Q=rename kb3 L:=by
 rw[h,map_add,pderiv_mul,pderiv_X_self,kfe,kfe]
 ring
lemma kc5(hp:F∣Q)(h:Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  kdP F L*AdjoinRoot.root (plane F)=kdP F (-T):=by
 have he:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 have hh:=map_dvd (residue F) hp
 rw[he,zero_dvd_iff,h,map_add,map_mul,kfM,kfM] at hh
 rw[map_neg]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[kfh]
  rfl
 exact eq_neg_of_add_eq_zero_left (by rw[←hx];exact hh)
end kWn
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Flow baE
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace kWn
variable{F:R}{H:Raw}{G:Root F}{L T U W:V₃}{a b:ℕ}
/-- If the lifted plane is L Y₁ + T, its coefficient derivative is U Y₁ + W. -/
def abE(L T U W:V₃):=
 T*L*U+T*L*pderiv 0 T-W*L^2-T^2*pderiv 0 L
lemma kcR(ht:∀x,degreeOf x T≤kg8 a b x)(x:Fin 3):
  degreeOf x (pderiv 0 T)≤divisor a b x:=by
 fin_cases x
 · have h:degreeOf 0 T≤8:=ht 0
   exact(degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_le_sub_right h 1)
 · exact(bb0 1 0 T).trans (ht 1)
 exact(bb0 2 0 T).trans (ht 2)
theorem keY(hl:∀x,degreeOf x L≤divisor a b x)
  (ht:∀x,degreeOf x T≤kg8 a b x)
  (hu:∀x,degreeOf x U≤divisor a b x)(hw:∀x,degreeOf x W≤kg8 a b x)(x:Fin 3):
  degreeOf x (abE L T U W)≤degreeOf x L+increment a b x:=by
 have key:kg8 a b x+divisor a b x=increment a b x:=by
  fin_cases x<;>simp[divisor,kg8,increment,two_mul]
 have hmid (v:V₃) (hv:degreeOf x v≤divisor a b x):
   degreeOf x (T*L*v)≤degreeOf x L+increment a b x:=by
  have hh:=degreeOf_mul_le x T L
  have:=ht x
  exact(degreeOf_mul_le x _ _).trans (by omega)
 refine(degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le
  ((degreeOf_add_le _ _ _).trans (max_le (hmid _ (hu x)) (hmid _ (kcR ht x)))) ?_)) ?_)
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
   have h₂:=bb0 x 0 L
   have h₃:=degreeOf_pderiv_le_sub_one 0 L
   refine(degreeOf_mul_le x _ _).trans ?_
   fin_cases x<;>simp[kg8,increment] at h₀ h₁ h₂ ⊢<;>omega
lemma kb7(h:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  dZ5 H=rename kb3 (2*L):=by
 have he:dZ5 H=2*pderiv 1 (bb4 H):=by
  rw[dZ5,Flow.slope,map_mul,map_ofNat,bb4,pderiv_map]
 rw[he,kb4 h,map_mul,map_ofNat]
theorem keZ[Fact (Irreducible (plane F))]
  (h:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 T)
  (h':bb4 (kff H)=rename kb3 U*MvPolynomial.X 1+rename kb3 W)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F (-T)):
  kdP F (abE L T U W)= -(kdP F L^2*residue F (d0l H)):=by
 have hd:d0l H=bb4 (kff H)+MvPolynomial.X 1*pderiv 0 (bb4 H):=by
  rw[d0l,aaE,map_add,map_mul,show bb4 (MvPolynomial.X 1)=MvPolynomial.X 1 from map_X ..,
   bb4,pderiv_map]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[kfh]
  rfl
 have d₀ (v:V₃):pderiv 0 (rename kb3 v)=rename kb3 (pderiv 0 v):=
  pderiv_rename aEo 0 v
 rw[hd,h',h,map_add (pderiv 0),pderiv_mul,d₀,d₀,pderiv_X_of_ne (by decide:(1:Fin 5)≠0)]
 rw[map_neg] at hr
 have he:kdP F T= -(kdP F L*AdjoinRoot.root (plane F)):=by rw[hr,neg_neg]
 simp only[abE,map_mul,map_pow,map_sub,map_add,map_zero,kfM,hx,he]
 ring
structure Data(F:R) [Fact (Irreducible (plane F))] (H:Raw) (G:Root F) (a b:ℕ) (L T den num:V₃):Prop where
 aGe:L≠0
 akE:den≠0
 cop:IsRelPrime den num
 root:kdP F L*AdjoinRoot.root (plane F)=kdP F T
 graph:(kdP F L^2)⁻¹*AdjoinRoot.of (plane F) (η num/η den)=G
 regular:∀z,Regular F (dZ8 H) (dZ5 H) z→aeval (d4o z) den≠0
 d4v:∀x,degreeOf x L≤divisor a b x
 d4F:∀x,degreeOf x T≤kg8 a b x
 d4q:∀x,degreeOf x den≤divisor a b x
 d4w:∀x,degreeOf x num≤degreeOf x den+increment a b x
theorem kfF[Fact (Irreducible (plane F))]
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(hf:F∣bb4 H)(hh:Flow.ajh H 8 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num:=by
 obtain⟨L,T,h,hl,ht⟩:=kgs (kcT hh)
 have h':Flow.ajh (kff H) 8 1 a b:=fun e he=>hh e (kgD _ he)
 obtain⟨U,W,hs,hu,hw⟩:=kgs (kcT h')
 have hr:=kc5 hf h
 have hn:=keZ h hs hr
 have hb:=kb7 h
 have hd:=law.kb8
 rw[hb,kfM] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have ad4:=keY hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (abE L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,kfM] at hbal
   have h₀:kdP F L≠0:=kdQ hL
   have h₁:kdP F den≠0:=kdQ hde
   have h₂:kdP F g≠0:=kdQ hg
   rw[map_div₀]
   change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,aCd,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=ad4 x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega
end kWn
end
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.kWn
set_option backward.isDefEq.respectTransparency false
open Gauss Polynomial abk.Geometry baw.baA
open MvPolynomial (degreeOf)
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
private lemma khi{E:Type} [Field E]{j:ℕ}{v t a b g:E}{Q H:Polynomial E}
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
  (hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hz:∀i<k,aiS.Graph.jet den num i (project L T (d4p d w j δ) Q)=0):
  (Polynomial.X-C G)^k∣vertical F Q:=by
 obtain⟨M,hM⟩:=aiS.Graph.factor (P:=project L T (d4p d w j δ) Q)
  (j:=k) g.akE g.cop hz
 have hp:=d4z hq hk g.aGe g.root
 simp only[hM,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,map_X] at hp
 have hl:kdP F L≠0:=kdQ g.aGe
 have hc:kdP F den*kdP F L^2*G=kdP F num:=by
  have hh:=g.graph
  rw[map_div₀] at hh
  change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G at hh
  rw[←hh,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hl),mul_div_cancel₀ _ (kdQ g.akE)]
 exact khi (pow_ne_zero _ hl) (pow_ne_zero _ hl) hc hp.symm
end ahk.Geo.ahm.kWn
end
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
namespace kWn
def d4r(d w A B a b k j:ℕ):=af6 (d-j) (width d w j (k-j)) A B a b
def charge(d w A B a b k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=d4r d w A B a b k j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.slice{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hd:k≤d)(hw:2*k≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*width d w j (k-j)<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(d4r d w A B a b k j 0))≤u j*m j)
  (hcut:∀j≤k,let r:=d4r d w A B a b k j;
           aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+k))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤charge d w A B a b k p s:=by
 let P:=(project L T (min w (d+k))).comp Q
 have hp (v):(P v).natDegree≤k:=(d4y _ _ _ (Q v)).trans (hk v)
 refine kd2 (p:=p) (s:=s) (u:=u) (m:=m) g.akE g.cop P hp (increment a b)
  (af6 d (min w (d+k)) A B a b) (divisor a b) (d4r d w A B a b k)
  g.d4q g.d4w ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero,Nat.zero_add] using
    d4x (j:=0) (δ:=k) (hq v) (by simpa using hk v) g.d4v g.d4F x l
 · intro j hj x
   have h:=size (δ:=k-j) (hj.trans hd) (by omega:2*j≤w) A B a b x
   rw[d4p,add_assoc d j _,Nat.add_sub_of_le hj] at h
   exact h
 intro j hj v hjets z hz
 have hk':degreeOf 2 (Q v)≤0+k:=by simpa using hk v
 obtain⟨M,hM⟩:=g.divides (j:=0) (δ:=k) (k:=j) (hq v) hk'
  (by simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero] using hjets)
 have hscale:=d4z (j:=0) (δ:=k) (hq v) hk' g.aGe g.root
 simp only[d4p,Nat.add_zero] at hscale
 obtain⟨q,heq,hwq⟩:=hon v
 rw[←heq] at hscale hM
 exact law.d4A (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
  (le_max_left (degreeOf 2 q) k) hM (hj.trans (le_max_right _ _))
  (hfact j hj) g.akE g.aGe ((hp v).trans (Nat.add_sub_of_le hj).symm.le)
  (le_min (by omega) (by omega):2*j≤ min w (d+k)) g.graph hscale
end kWn
end ahk.Geo.ahm
end
end
section
noncomputable section
namespace ahk.Geo.ahm.kWn
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
structure baG where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
 dQS:ℕ
 dQT:ℕ
def dRf(F:R)(A B d₀ w₀:ℕ):baG:=
 ⟨bbh F,bbi F,bbf F,bbg F,A,B,d₀,w₀⟩
def allowed(q:baG)(i j:ℕ)(e:kbU):Prop:=
 e 0+e 1+e 2+q.x*i+j≤q.dQS ∧
 e 1+2*e 2+q.y*i+2*j≤q.dQT ∧
 e 3+q.a*i<q.A∧e 4+q.b*i<q.B
def bin(q:baG)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:baG}{e:kbU}
theorem bbc:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance kb5 (q:baG) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(fyC slots Ω q.dQS q.dQT ![q.A,q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=ba8 slots Ω q.dQS q.dQT ![q.A,q.B])
 intro Q hQ
 rw[ba8,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤q.dQS by omega,show e 1+2*e 2≤q.dQT by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem bcv(hn:Q≠0):
  Q∈bin q i j↔wt (fsQ slots) Q+q.x*i+j≤q.dQS ∧
   wt (fsP slots) Q+q.y*i+2*j≤q.dQT ∧
   degreeOf 3 Q+q.a*i<q.A∧degreeOf 4 Q+q.b*i<q.B:=by
 rw[bbc]
 constructor
 · intro h
   have he:=support_nonempty.mpr hn
   obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ he (fsQ slots)
   obtain⟨v,hv,ev⟩:=exists_mem_eq_sup _ he (fsP slots)
   obtain⟨s,hs,es⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 3)
   obtain⟨t,ht,et⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 4)
   rw[wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
   exact⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
 rintro ⟨hx,hy,ha,hb⟩ e he
 exact⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsQ slots) he) _) _) hx,
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsP slots) he) _) _) hy,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem d8c(p:baC P F d):
  F*Q∈bin (dRf F A B d₀ w₀) i j↔Q∈bin (dRf F A B d₀ w₀) (i+1) j:=by
 by_cases h:Q=0
 · simp[h]
 rw[bcv (mul_ne_zero p.prime.ne_zero h),bcv h,wt,wt,
  bcA _ (bcs slots) p.prime.ne_zero h,
  bcA _ (bcr slots) p.prime.ne_zero h,
  degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
 simp only[dRf,bbh,bbf,bbg,wt,Nat.mul_succ]
 have hi:=p.index
 unfold wt at hi
 omega
end ahk.Geo.ahm.kWn
end
/- Octic20Split -/
noncomputable section
namespace ahk.Geo.ahm.kWn
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
def bcq(q:baG)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
instance kdr (q:baG) (i j:ℕ):Module.Finite Ω (bcq q i j):=
 Submodule.finiteDimensional_of_le (show bcq q i j≤bin q i 0 from inf_le_left)
theorem bct(hn:Q≠0)(h:Q∈bcq q i j):degreeOf 2 Q<j:=by
 rw[degreeOf_eq_sup]
 obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e:kbU=>e 2)
 rw[eu]
 exact(mem_restrictSupport_iff Ω).mp h.2 hu
theorem bcp(q:baG)(i j:ℕ)(U:System):
  bcq q i j⊓times (MvPolynomial.X 2^j) U= ⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨h,Q,hQ,rfl⟩
 by_cases hn:MvPolynomial.X 2^j*Q=0
 · exact hn
 have he:=bct hn h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
  degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X,ite_eq_left rfl,mul_one] at he
 omega
theorem kbW:
  allowed q i 0 (e+Finsupp.single 2 j)↔allowed q i j e:=by
 simp[allowed]
 omega
theorem keO(h:allowed q i j e)(c:Ω):monomial e c∈bin q i j:=by
 intro d hd
 have:=support_monomial_subset hd
 rwa[mem_singleton.mp this]
theorem anw(q:baG)(i j:ℕ):
  bcq q i j⊔times (MvPolynomial.X 2^j) (bin q i j)=bin q i 0:=by
 apply le_antisymm
 · refine sup_le inf_le_left ?_
   rintro _ ⟨Q,hQ,rfl⟩
   rw[LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
   apply Submodule.sum_mem
   intro e he
   rw[mul_comm,←monomial_add_single]
   exact keO (kbW.mpr (bbc.mp hQ e he)) _
 intro Q hQ
 rw[as_sum Q]
 apply Submodule.sum_mem
 intro e he
 have ha:=bbc.mp hQ e he
 by_cases hl:e 2<j
 · refine Submodule.mem_sup_left ⟨keO ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
   intro d hd
   rwa[mem_singleton.mp (support_monomial_subset hd)]
 apply Submodule.mem_sup_right
 let e':=e-Finsupp.single 2 j
 have hd:e'+Finsupp.single 2 j=e:=tsub_add_cancel_of_le
  (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
 have h':allowed q i j e':=kbW.mp (by rwa[hd])
 refine⟨_,keO h' (Q.coeff e),?_⟩
 rw[LinearMap.mulLeft_apply,mul_comm,←monomial_add_single,hd]
end ahk.Geo.ahm.kWn
end
/- Octic20Rank -/
noncomputable section
namespace ahk.Geo.ahm.kWn
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
theorem d4V(p:baC P F d)(hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i:ℕ):
  bbj U F i≤bin (dRf F A B d₀ w₀) i 0:=by
 induction i with
 | zero=>rwa[d4W]
 | succ i ih=>exact fun _ h=>(d8c p).mp (ih (kgx.mp h))
end ahk.Geo.ahm.kWn
end
/- IrisRadialMass -/
noncomputable section
namespace ahk.Geo.ahm.kWn
set_option backward.isDefEq.respectTransparency false
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
def kbO(q:baG)(i j:ℕ):=
 Shelf (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)×Fin (q.A-q.a*i)×Fin (q.B-q.b*i)
instance (q:baG) (i j:ℕ):Fintype (kbO q i j):=by
 unfold kbO;infer_instance
def toShelf(q:baG)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set kbU)):kbO q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · omega
 omega
def ke1(q:baG)(i j:ℕ)(z:kbO q i j): ↥({e | allowed q i j e}:Set kbU):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤q.dQS∧v+2*w+q.y*i+2*j≤q.dQT ∧
  a+q.a*i<q.A∧b+q.b*i<q.B
 dsimp only at hv hu
 omega
def kf2(q:baG)(i j:ℕ):
  ↥({e | allowed q i j e}:Set kbU) ≃ kbO q i j where
 toFun:=toShelf q i j
 invFun:=ke1 q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem d48(q:baG)(i j:ℕ):
  6*finrank Ω (bin q i j)=baq (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i):=by
 let:=Fintype.ofEquiv _ (kf2 q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (kf2 q i j)]
 unfold kbO
 rw[Fintype.card_prod,kf3,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,bbD]
 ring
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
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
theorem Data.kfA(g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  {Q:R}(hq:d4n Q d w A B)(hk:degreeOf 2 Q≤k)
  (hz:project L T (min w (d+k)) Q=0):F∣Q:=by
 have hp:=d4z (j:=0) (δ:=k) hq (by simpa using hk) g.aGe g.root
 simp only[d4p,Nat.add_zero,hz,Polynomial.map_zero] at hp
 have hl:kdP F L≠0:=kdQ g.aGe
 have hc:=(map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
  (pow_ne_zero (min w (d+k)) hl)
 have he:=(mul_eq_zero.mp hp.symm).resolve_left hc
 have eq:=congrArg (fun f:Polynomial (Root F)=>
  f.comp (Polynomial.C (kdP F L^2)*Polynomial.X)) he
 have hm:Polynomial.C ((kdP F L^2)⁻¹) *
   (Polynomial.C (kdP F L^2)*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]
 simp only[Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,
  hm,Polynomial.comp_X,Polynomial.zero_comp] at eq
 exact bcl law.prime law.free law.balance.positive eq
lemma d8j{v q:R}{V:System}(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (h:v-q∈times F V):vertical F v=vertical F q:=by
 obtain⟨r,_,hr⟩:=h
 change F*r=v-q at hr
 have hzero:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 rw[←sub_eq_zero,←map_sub,←hr,map_mul,bcm _ law.free,hzero,map_zero,zero_mul]
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i j n d₀ w₀:ℕ}
variable{U:System}{P:Ideal R}
theorem Data.d8v(g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (S:System)[Module.Finite Ω S][Module.Finite Ω (bbj U F (i+1))]
  (hs:S≤bbj U F i)
  (Q:S →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (he:∀v:S,vertical F (v:R)=vertical F (Q v)):
  let φ:=(project L T (min w (d+k))).comp Q
  finrank Ω S≤finrank Ω (bbj U F (i+1))+finrank Ω (LinearMap.range φ):=by
 let φ:=(project L T (min w (d+k))).comp Q
 have hc:(LinearMap.ker φ).map S.subtype≤times F (bbj U F (i+1)):=by
  rintro _ ⟨v,hv,rfl⟩
  have hz:=g.kfA law (hq v) (hk v) (show φ v=0 from hv)
  have hv₀:vertical F (v:R)=0:=by
   obtain⟨r,hr⟩:=hz
   have hf:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
   rw[he,hr,map_mul,bcm _ law.free,hf,map_zero,zero_mul]
  obtain⟨q,hq'⟩:=bcl law.prime law.free law.balance.positive hv₀
  exact⟨q,kgx.mpr (by rw[←hq'];exact hs v.property),hq'.symm⟩
 have hu:=Submodule.finrank_mono hc
 rw[bcx law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
  S.subtype_injective (LinearMap.ker φ)).finrank_eq] at hu
 change _≤_+finrank Ω (LinearMap.range φ)
 rw[←φ.finrank_range_add_finrank_ker,add_comm]
 exact Nat.add_le_add_right hu _
theorem kgv(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i j:ℕ)(M:ℚ)
  (ad3:∀(S:System)[Module.Finite Ω S],S≤bbj U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈bcq (dRf F A B d₀ w₀) i j) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (finrank Ω S:ℚ)≤finrank Ω (bbj U F (i+1))+M):
  let q:=dRf F A B d₀ w₀
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=bcq q i j⊔times F V
 let B₀:=bin q i 0
 have hi:=d4V l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(d8c l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔bbj U F i≤B₀:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (anw q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (bbj U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (bcq q i j) h₀).trans_eq
  (bcp _ _ _ _)) bot_le
 let S:=T⊓bbj U F i
 obtain⟨Q,hQ⟩:=take_left _ _ S h₇ inf_le_left
 have h₃:=ad3 S inf_le_right Q (fun v=>(hQ v).1) (fun v=>d8j law (hQ v).2)
 rw[h₇,finrank_bot,add_zero,bcx law.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 dsimp only[V] at h₅
 rw[bcx hw] at h₅
 have hdim:finrank Ω (bbj U F i)+finrank Ω (bin q (i+1) j) ≤
   finrank Ω S+finrank Ω (bin q i j):=by
  dsimp only[S,T,B₀,V,q] at *
  omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M
 linarith only[hr,h₃]
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
def baG.depth(q:baG)(i:ℕ):=q.dQS-q.x*i
def baG.agE(q:baG)(i:ℕ):=q.dQT-q.y*i
def baG.left(q:baG)(i:ℕ):=q.A-q.a*i-1
def baG.right(q:baG)(i:ℕ):=q.B-q.b*i-1
def baG.sizes(q:baG)(i k j:ℕ):=
 d4r (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b k j
def aha(q:baG)(i j:ℕ):ℚ:=(finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)
/-- The numerical tests use only the tag and jet dimensions, the two lower
bounds on the tag orders, the common tangent weight and the point price. -/
structure Row(q:baG) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.agE i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,q.sizes i k j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes i k j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes i k j;
  aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def Row.pay(r:Row q i τ t c n p M μ):=
 charge (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b r.k p r.s
lemma d8a{v:R}(hv:v∈bcq q i (k+1)):
  d4n v (q.depth i) (q.agE i) (q.left i) (q.right i)∧degreeOf 2 v≤k:=by
 constructor
 · intro e he
   obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hv.1 e he
   unfold baG.depth baG.agE baG.left baG.right
   omega
 rw[degreeOf_le_iff]
 intro e he
 exact Nat.le_of_lt_succ ((mem_restrictSupport_iff Ω).mp hv.2 he)
theorem Data.step(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v n)
  (r:Row (dRf F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   aha (dRf F A B d₀ w₀) i (r.k+1)+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 refine kgv law l hU i (r.k+1) r.pay ?_
 intro S inst hs Q hq hv
 have hd:=fun v=>(d8a (hq v)).1
 have hk:=fun v=>(d8a (hq v)).2
 have hproj:=g.slice law reg tag ht hc r.ht r.hd r.hw r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.d8v law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
lemma d4S(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)(i:ℕ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   aha (dRf F A B d₀ w₀) i 0:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 rw[←add_zero (aha _ _ _)]
 refine kgv law l hU i 0 0 ?_
 intro S inst hs Q hq hv
 have hsub:S≤times F (bbj U F (i+1)):=by
  intro f hf
  let v:S:=⟨f,hf⟩
  have h₀:Q v=0:=by
   by_contra hn
   exact Nat.not_lt_zero _ (bct hn (hq v))
  have hh:vertical F f=0:=(hv v).trans (by rw[h₀,map_zero])
  obtain⟨u,hu⟩:=bcl law.prime law.free law.balance.positive hh
  exact⟨u,kgx.mpr (by rw[←hu];exact hs hf),hu.symm⟩
 have h:=Submodule.finrank_mono hsub
 rw[bcx law.prime.ne_zero] at h
 rw[add_zero]
 exact_mod_cast h
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Module Finset
open scoped Classical
theorem bco{i j k l:ℕ}(q:baG)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine bbc.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=bbc.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
lemma dZM(q:baG)(i j:ℕ):0≤aha q i j:=
 sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (bco q (Nat.le_succ i) le_rfl)))
lemma dQL{q:baG}{i j:ℕ}
  (h:q.dQS<q.x*i+j∨q.dQT<q.y*i+2*j∨q.A≤q.a*i∨q.B≤q.b*i):
  bin q i j= ⊥ := by
 refine le_bot_iff.mp ?_
 intro f hf
 rw[Submodule.mem_bot]
 by_contra hn
 obtain⟨e,he⟩:=support_nonempty.mpr hn
 obtain⟨h₀,h₁,h₂,h₃⟩:=bbc.mp hf e he
 omega
def limit(q:baG)(i:ℕ):=min (q.depth i) (q.agE i/2)
lemma dZL(q:baG)(i k:ℕ)(h:limit q i≤k):aha q i (k+1)=0:=by
 have he:bin q i (k+1)= ⊥ := by
  apply dQL
  unfold limit baG.depth baG.agE at h
  omega
 have he':=le_bot_iff.mp ((bco q (Nat.le_succ i) (le_refl (k+1))).trans_eq he)
 rw[aha,he,he',sub_self]
def aNd(a b n j:ℕ)(x:ℚ):ℚ:=
 if a+b*j≤n∧n<a+b*(j+1) then x else 0
lemma dZH{x:ℚ}(hx:0≤x)(a b n j:ℕ):0≤aNd a b n j x:=by
 unfold aNd
 split<;>first | assumption | exact le_rfl
lemma dZI{x:ℚ}(hx:0≤x)(a b N j:ℕ):
  (∑n∈range N,aNd a b n j x)≤b*x:=by
 unfold aNd
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hx
 have h:=card_le_card (show(range N).filter (fun n=>a+b*j≤n∧n<a+b*(j+1)) ⊆
   Ico (a+b*j) (a+b*(j+1)) from fun n hn=>mem_Ico.mpr (mem_filter.mp hn).2)
 rw[Nat.card_Ico] at h
 rw[Nat.mul_succ] at h ⊢
 omega
def dZz(a b N n:ℕ)(x:ℕ→ℚ):ℚ:= ∑j∈range N,aNd a b n j (x j)
lemma dZB{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b n:ℕ):
  0≤dZz a b N n x:=
 sum_nonneg fun j hj=>dZH (hx j (mem_range.mp hj)) _ _ _ _
lemma dZC{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b H:ℕ):
  (∑n∈range H,dZz a b N n x)≤b * ∑j∈range N,x j:=by
 unfold dZz
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>dZI (hx j (mem_range.mp hj)) a b H j
lemma dZA{a b n j N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)
  (hj:j<N)(hl:a+b*j≤n)(hu:n<a+b*(j+1)):x j≤dZz a b N n x:=by
 have hh:=single_le_sum (f:=fun t=>aNd a b n t (x t))
  (fun t ht=>dZH (hx t (mem_range.mp ht)) _ _ _ _) (mem_range.mpr hj)
 exact le_trans (by simp[aNd,hl,hu]) hh
def khj(q:baG)(i a c n:ℕ):=
 aNd 0 a n 0 (aha q i 0)+dZz a c (limit q i) n (fun j=>aha q i (j+1))
lemma a4b{q:baG}{i a c n:ℕ}(h:n<a):
  aha q i 0≤khj q i a c n:=by
 unfold khj
 have h₁:=dZB (N:=limit q i) (x:=fun j=>aha q i (j+1))
  (fun _ _=>dZM _ _ _) a c n
 exact le_add_of_le_of_nonneg (by simp[aNd,h]) h₁
lemma hLi{q:baG}{i a c n:ℕ}(hc:0<c)(h:a≤n):
  aha q i (min (limit q i) ((n-a)/c)+1)≤khj q i a c n:=by
 unfold khj
 refine le_add_of_nonneg_of_le (dZH (dZM ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,dZL q i _ le_rfl]
   exact dZB (fun _ _=>dZM _ _ _) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine dZA (fun _ _=>dZM _ _ _) (lt_of_not_ge h₀) ?_ ?_
 · have:=Nat.mul_div_le (n-a) c
   omega
 have ha:=Nat.mod_add_div (n-a) c
 have hb:=Nat.mod_lt (n-a) hc
 rw[Nat.mul_succ]
 omega
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
def start(i τ t cut:ℕ):=t*i+τ*cut
def residual(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1),dZz (start i τ t cut+c*j) τ R₀ n (B j)
structure dQG(q:baG) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:Row q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k cut R₀ I₀:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def aas(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 khj q i (start i τ t cut) c n+residual q i τ t c cut R₀ n B
theorem Data.level(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,aas (dRf F A B d₀ w₀) i τ t c cut R₀ n (b i):=by
 have hs:=le_bot_iff.mp ((d4V l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (bbj U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[d4W,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 have pr:=hpay i (mem_range.mp hi')
 unfold aas
 by_cases h:n<start i τ t cut
 · refine(d4S law l hU i).trans (le_add_of_le_of_nonneg (a4b h) ?_)
   exact sum_nonneg fun j hj=>
    dZB (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(g.step law l reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact hLi hc₀ (le_of_not_gt h)
end
section
def dZJ(q:baG)(i j:ℕ):=(finrank Ω (bin q i j):ℚ)
def volume(q:baG)(i R₀:ℕ)(b:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1), ∑m∈range R₀,b j m
lemma kbX{q:baG}{i τ t c cut p M R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℚ}
  (pr:dQG q i τ t c cut p M R₀ μ b)(H₀:ℕ):
  (∑n∈range H₀,aas q i τ t c cut R₀ n b) ≤
   (start i τ t cut:ℚ)*aha q i 0 +
   c*(∑j∈range (limit q 0),aha q i (j+1))+τ*volume q i R₀ b:=by
 have hlim:limit q i≤limit q 0:=by unfold limit baG.depth baG.agE;omega
 unfold aas khj residual volume
 rw[sum_add_distrib,sum_add_distrib]
 refine add_le_add (add_le_add (dZI (dZM ..) ..) ?_) ?_
 · refine(dZC (x:=fun j=>aha q i (j+1)) (N:=limit q i)
    (fun _ _=>dZM ..) _ _ _).trans ?_
   exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hlim) (fun _ _ _=>dZM ..)) (Nat.cast_nonneg _)
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>
  dZC (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
lemma tail_sum(q:baG)(I₀ j:ℕ):
  ∑i∈range I₀,aha q i j≤dZJ q 0 j:=by
 change (∑i∈range I₀,(dZJ q i j-dZJ q (i+1) j))≤_
 rw[sum_range_sub']
 exact sub_le_self _ (Nat.cast_nonneg _)
lemma dZO(q:baG)(I₀:ℕ):
  ∑i∈range I₀,(i:ℚ)*aha q i 0≤ ∑i∈range I₀,dZJ q (i+1) 0:=by
 let f:=fun i=>dZJ q i 0
 have h: ∑i∈range I₀,(i:ℚ)*aha q i 0 =
   ∑i∈range I₀,((i:ℚ)*f i-((i+1:ℕ):ℚ)*f (i+1)+f (i+1)):=by
  apply sum_congr rfl
  intro i _
  change (i:ℚ)*(f i-f (i+1))=_
  push_cast
  ring
 rw[h,sum_add_distrib,sum_range_sub' (fun i=>(i:ℚ)*f i),Nat.cast_zero,zero_mul]
 exact add_le_of_nonpos_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
def aav(q:baG)(τ t c cut I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℚ):=
 t*(∑i∈range I₀,dZJ q (i+1) 0)+(τ:ℚ)*cut*dZJ q 0 0 +
 c*(∑j∈range (limit q 0),dZJ q 0 (j+1))+τ * ∑i∈range I₀,volume q i R₀ (b i)
lemma kcg{q:baG}{τ t c cut p M I₀ R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℕ→ℚ}
  (pr:∀i<I₀,dQG q i τ t c cut p M R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀, ∑i∈range I₀,aas q i τ t c cut R₀ n (b i)) ≤
   aav q τ t c cut I₀ R₀ b:=by
 rw[sum_comm]
 refine(sum_le_sum (fun i hi=>kbX (pr i (mem_range.mp hi)) H₀)).trans ?_
 unfold aav start
 simp only[Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
 refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
 · exact mul_le_mul_of_nonneg_left (dZO ..) (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 rw[sum_comm]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _=>tail_sum ..) (Nat.cast_nonneg _)
theorem total{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)(graph:bay P F H)
  (hx:bbh F=8)(hy:bbi F=1)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b:=by
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g⟩:=kfF law graph.dS9 h
 refine le_trans (sum_le_sum ?_) (kcg hpay H₀)
 intro n _
 exact g.level law l reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
end
end ahk.Geo.ahm.kWn
end
noncomputable section
namespace ahk.Geo.ahm
set_option backward.isDefEq.respectTransparency false
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{d:ℕ}{F Q J D N:R}{G:Root F}
variable{g:a5j}{s:K}{t Γ:Finset K}{h:ℕ}
variable{H:Raw}
/-- Add the first label derivative to the exceptional equation, so that
removing the plane costs only two pole powers at every other point. -/
theorem kWp(q:baC P F d)(p:bay P F H)(h:dQI P)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (hx:bbh F=8)(hy:bbi F=1)
  (ha:0<bbf F)(ha':bbf F≤11000):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤8*(bbf F+bb9*bbg F)∧degreeOf 1 f≤59 ∧
   ∀z:Fin 5→Ω,z 4=z 3^bb9→aeval z F=0→aeval z (dZ8 H)=0 →
    ¬Smooth F (dZ8 H) (dZ5 H) z→f∈afE ![z 3,z 0] 1:=by
 have hn:pderiv 3 F≠0:=by
  apply pderiv_ne_zero_of_natCast_ne_zero
  change (bbf F:Ω)≠0
  rw[Ne,CharP.cast_eq_zero_iff Ω bb9]
  exact fun hz=>(show bbf F<bb9 by unfold bb9;omega).not_ge (Nat.le_of_dvd ha hz)
 have hp:¬ F∣kc8 F (d0l H) (dZ5 H)*pderiv 3 F:=by
  intro hh
  have:=(l.prime.dvd_or_dvd hh).resolve_left (kdb q p h l)
  exact(kfc hn).not_ge (totalDegree_le_of_dvd_of_isDomain this hn)
 have he:=kdp l.kda (kcQ l.free 3)
 have hd:=l.kc9.mul ((kcS l.free).partial 3)
 rw[hx,hy] at hd
 obtain⟨f,hf,hb,ho⟩:=kep l.prime l.free l.balance.positive l.balance.ordered
  he hp hd (by decide)
 have h₁:degreeOf 1 f≤8*bbf F:=(hb 1).trans_eq (by
  simp[gxn,hy];ring)
 have h₂:degreeOf 2 f≤8*bbg F:=(hb 2).trans_eq (by
  simp[gxn,hy];ring)
 obtain⟨h₀,hh,hy'⟩:=kcx hf (h₁.trans_lt (show 8*bbf F<bb9 by unfold bb9;omega))
 refine⟨_,h₀,hh.trans ?_,hy'.trans ((hb 0).trans_eq ?_),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)
 · simp[gxn,hx,hy]
 intro z hz hx' hj he'
 apply kcz hz (ho z hx' ?_)
 rw[map_mul]
 by_cases hreg:Regular F (dZ8 H) (dZ5 H) z
 · exact mul_eq_zero_of_right _ (by by_contra hs;exact he' ⟨hreg,hs⟩)
 exact mul_eq_zero_of_left (kdc p l hx' hj hreg) _
theorem kWq{μ:ℚ}(agx:dQF (pair g s) t μ)
  (hμ:0≤μ)(hr:μ*59≤1/100)
  (hs:Γ⊆t)(q:baC P F d)(p:bay P F H)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)(asH:dQI P)
  (on₀:On g s P Γ)(nz:∀z∈Γ, ¬Smooth F (dZ8 H) (dZ5 H) (point g s z))
  (hx:bbh F=8)(hy:bbi F=1)
  (ha:0<bbf F)(ha':bbf F≤11000)(hb:0<bbg F):
  (Γ.card:ℚ)≤5000*bb9*bbg F:=by
 obtain⟨f,hf,he,hd,hz⟩:=kWp q p asH l hx hy ha ha'
 have hc:=kfK (d:=59) (m:=1) (e:=8*(bbf F+bb9*bbg F))
  (u:=1/100) (pair_injective g s).injOn (d0f agx hs) hμ (by decide) (by norm_num)
  (by simpa using hr) hf he hd
  (fun z he=>hz _ (d0g g s z) (on₀ z he F q.mem) (on₀ z he (dZ8 H) p.graph.law) (nz z he))
 have hu:cost (1/100)≤9:=by norm_num[cost]
 have hk:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show(0:ℚ)≤59 by norm_num))
  (show(0:ℚ)≤8*((bbf F:ℚ)+bb9*bbg F) by positivity)
 have ha₁:(bbf F:ℚ)≤11000:=by exact_mod_cast ha'
 have hb₁:1≤(bbg F:ℚ):=by exact_mod_cast hb
 push_cast at hc
 norm_num[bb9] at hk hc ⊢
 linarith only[hk,hc,ha₁,hb₁]
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.kWn
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=8)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*59≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,dZ2 (dZ9 τ t c) (point g s z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut bb9 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+5000*bb9*bbg F:=by
 obtain⟨G,law⟩:=bbb l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 let ok (z:K):=Smooth F (dZ8 H) (dZ5 H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=kWq hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law asH (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤5000*bb9*bbg F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (dZ8 H) (dZ5 H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=bb9) law l graph hx hy
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>d0g g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (d0f hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end ahk.Geo.ahm.kWn
end
end
section
namespace ahk.Geo.ahm.kWn
structure Page where
 D:ℕ
 W:ℕ
 B:ℕ
 lo:ℕ
 hi:ℕ
 M:ℕ
 top:ℕ
 τ:ℕ
 c:ℕ
 cut:ℕ
 step:ℕ
 di:ℕ
 dj:ℕ
 stop:ℕ
namespace Page
def aPM:ℕ:=1000000000000000000000000000000000000000000
def kcV(x y:ℕ):=(x+y-1)/y
def kgt(a:Page)(D T m l:ℕ):Bool:=
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  ((decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)) ||
   decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)))
def anp(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-8*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(δ-j)) (x+2*δ)
 let D:=x+7*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 if kgt a D T (a.cut+m+1) l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else aPM
/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance(z aE7:ℕ):ℕ:=
 let w:=z/2048
 if w=1 then 1 else
  let u:=w%8
  if u=7 then w/8 else
   (w/8)*2048+(if u=6 then 0 else 2*(z%2048)+1-aE7-u)
def scan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
  let cap:=min (a.D-8*i) ((a.W-i)/2)-j
  if z=1 then anp a i j m cap 0
  else
   let δ:=min cap ((a.τ*(m+a.step)-1)/a.c)
   a.step*anp a i j m δ (z%2048)+scan a i j n (m+a.step) (advance z aE7) (z%2048)
def row(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-8*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-8*i) ((a.W-i)/2)+1-j)
  a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.row i 0 z+a.rows (i+a.di) zs
/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive d06(a:Page):ℕ→ℕ→ℕ→ Prop where
 | gather {i j v:ℕ} (w:List (List ℕ))
   (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   d06 a i j v
 | append {i j k u v:ℕ} (l:d06 a i j u) (r:d06 a j k v):d06 a i k (u+v)
end Page
end ahk.Geo.ahm.kWn
end
section
noncomputable section
namespace baw.avW.Mixed
set_option backward.isDefEq.respectTransparency false
open baw.baA ahk.Geo ahk.Geo.ahm ahk.Geo.ahm.kWn
open dRp.dRn dRo.dRq
open dZX.dZY (dZ1)
open K1 (I K p)
open a6C (L)
open abk.a5m abk.a5m.Orbit
open abk.Geometry MvPolynomial Module Finset
open scoped Classical
variable{A B h i D₀ W₀ H₀ τ C₀ C₁:ℕ}{U:Submodule L dZ1}{R₀:ℤ}
variable{g:a5j}{w:K}{t:Finset K}
set_option maxHeartbeats 250000 in
private lemma kWF{F:R}{e:kbU}(ha:0<A)(hb:0<B)
  (hc:e∈box slots D₀ W₀ ![A-1,B-1]):
  kWn.allowed (kWn.dRf F A B D₀ W₀) 0 0 e:=by
 have ha':e 3≤A-1:=hc.2.2 0
 have hb':e 4≤B-1:=hc.2.2 1
 exact⟨hc.1,hc.2.1,lt_of_le_of_lt ha' (Nat.sub_lt ha Nat.one_pos),
  lt_of_le_of_lt hb' (Nat.sub_lt hb Nat.one_pos)⟩
set_option maxHeartbeats 250000 in
theorem kWo(F:R)(ha:0<A)(hb:0<B):
  aLv g w t A B D₀ W₀ τ C₀ C₁ i≤kWn.bin (kWn.dRf F A B D₀ W₀) 0 0:=by
 apply le_trans (kev D₀ W₀ slots ![A-1,B-1] (f2w g w t) (dZ9 τ C₀ C₁) (i+1))
 apply restrictSupport_mono
 intro e he
 exact kWF (F:=F) ha hb he
end baw.avW.Mixed
end
noncomputable section
namespace ahk.Geo.ahm.kWn
set_option backward.isDefEq.respectTransparency false
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
section
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:baG}
/-- One rank test for a fixed slice, independent of the remaining normal orders. -/
def aiT(μ:ℚ)(d e m M:ℕ)(pay:ℚ):Prop:=
 ∃u s:ℚ,0≤u∧u<1∧μ*((1-s^2)*d)≤u*m ∧
  aiS.aiR d e m s (cost u) M u∧ticket d e s≤pay
structure Table(q:baG) (i τ c cut p M R₀:ℕ) (μ:ℚ) (b:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤b j m
 agx:∀j k m:ℕ,j≤k→k≤limit q i→c*(k-j)<τ*(m+1) →
  let r:=q.sizes i k j
  r 1<p∧aiT μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m<R₀ then b j m else 0)
lemma kfs(hc:0<c)(hu:0<τ)(hx:start i τ t cut≤n)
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
theorem Table.dQ5{b:ℕ→ℕ→ℚ}(tab:Table q i τ c cut bb9 M R₀ μ b)
  (hc:0<c)(hu:0<τ)(hw:q.dQT<bb9)(t:ℕ):
  dQG q i τ t c cut bb9 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=kfs (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.agx j k (m j) hj hk (hh j hj).2.2.1
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold aiT at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.agE i:=by unfold limit at hk;omega
 let row:Row q i τ t c (n+1) bb9 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>d4K
   (by unfold baG.agE at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold Row.pay charge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>dZB (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact dZA hn' h (hh j hj').1 (hh j hj').2.1
 exact dZB hn' _ _ _
end
section
variable{μ μ' u s v z x y:ℚ}{D E M d e m n p:ℕ}
/-- After the largest shift is reached a single zero-price test suffices
for the entire infinite tail. -/
private lemma kcE{a b L m n:ℚ}(ha:0≤a)(hL:0≤L)(hm:0< m)
  (hmn:m≤n)(hc:a+m*b<L*m^2):a+n*b<L*n^2:=by
 have hb:b<L*m:=by
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only[ha,hc]
 have ht:=mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hb.le)
 have hn:=mul_nonneg (mul_nonneg hL (hm.le.trans hmn)) (sub_nonneg.mpr hmn)
 linarith only[ht,hn,hc]
structure a4y(μ:ℚ) (D E m M:ℕ) (v u s z:ℚ):Prop where
 positive:0< m
 lo:0≤ s
 hi:s≤1
 start:0≤u
 stop:u<1
 kcI:cost u≤z
 small:μ*((1-s^2)*D)≤u*m
 test:((D:ℚ)*E*(1-s)*(z+2*s)+m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2 ∨
  (D:ℚ)*E*(1-s)*(z+1127/1000*s)+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2) ∨
  (u≤17/250∧0<s ∧
   (D:ℚ)*E*aiS.aiU.factor s+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2)
 pay:ticket D E s≤v
lemma a4y.apply(a:a4y μ D E m M v u s z)(hn:m≤n)(hd:d≤D)(he:e≤E)
  (h0:0≤μ')(hμ:μ'≤μ):aiT μ' d e n M v:=by
 have hμ₀:=h0.trans hμ
 have hx:=a.lo
 have hy:=a.hi
 have hu:=a.start
 have hw:0≤1-s:=sub_nonneg.mpr hy
 have hw':0≤1-s^2:=by nlinarith
 have hz:0≤cost u:=le_trans (by norm_num:(0:ℚ)≤89/10) (le_max_left _ _)
 have hz':=hz.trans a.kcI
 have hn':(m:ℚ)≤n:=Nat.cast_le.mpr hn
 have hd':(d:ℚ)≤D:=Nat.cast_le.mpr hd
 have he':(e:ℚ)≤E:=Nat.cast_le.mpr he
 refine⟨u,s,hu,a.stop,?_,?_,?_⟩
 · refine le_trans ?_ (a.small.trans (mul_le_mul_of_nonneg_left hn' hu))
   gcongr
 · have:=a.kcI
   rcases a.test with (old|dXF)|⟨hsmall,hpos,cut⟩
   · left
     left
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' old)
     gcongr
   · refine Or.inl (Or.inr ⟨le_max_left _ _,hx,hy,?_⟩)
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at dXF
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' dXF)
     gcongr
   · refine Or.inr ⟨hsmall,hpos,hy,Or.inl ?_⟩
     have hf:0≤aiS.aiU.factor s:=mul_nonneg hw (by nlinarith [sq_nonneg s])
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at cut
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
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
def rate(p h:ℕ):ℚ:=((10002+bee h:ℚ)*1000)/(129*p)
def units(D T l:ℕ):ℕ:=
 if l=0 then 0 else D*T*l*l+(T+1)*1024^2
/-- The angular parameters are on lattices of denominators 1024 and 10000.
The price checks are natural-number inequalities throughout. -/
structure apZ(D T m M p h l q K:ℕ):Prop where
 positive:0< m
 power:D<p
 angle:l≤1024
 distance:q<10000
 floor:8900≤K
 ceil:10000*(4000*10000+4001*(10000-q))≤K*(10000-q)^2
 small:(10002+bee h)*1000*D*(1024^2-l^2)*10000≤q*129*p*m*1024^2
 test:(D*T*(1024-l)*(K*1024+2000*l)+(T+1)*m*1000*1024^2<M*m*m*1000*1024^2 ∨
  D*T*(1024-l)*(K*1024+1127*l)+(T+1)*m*3000*1024^2<M*m*m*1000*1024^2) ∨
  (q≤680∧0<l ∧
   D*T*(1024-l)*(8900*1024^2+1000*l^2)+3*((T+1)*m*1000*1024^2)*1024 <
    M*m*m*1000*1024^2*1024+D*T*(1024-l)*(5200*l*1024))
lemma apZ.kcI(a:apZ D T m M p h l q K):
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
lemma apZ.kga(a:apZ D T m M p h l q K):
  rate p h*((1-((l:ℚ)/1024)^2)*D)≤(q:ℚ)/10000*m:=by
 have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr a.small
 have hs:l^2≤1048576:=Nat.pow_le_pow_left a.angle 2
 push_cast [Nat.cast_sub hs] at hh
 unfold rate
 field_simp
 linarith only[hh]
lemma apZ.khv(a:apZ D T m M p h l q K):
  a4y (rate p h) D (p*T) m (p*M) ((p:ℚ)*units D T l/1024^2) (q/10000) (l/1024) (K/1000):=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hD:(D:ℚ)+1≤p:=by exact_mod_cast a.power
 have hl:(l:ℚ)≤1024:=by exact_mod_cast a.angle
 refine⟨a.positive,by positivity,by linarith,by positivity,by linarith,a.kcI,a.kga,?_,?_⟩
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
     unfold aiS.aiU.factor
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
variable{i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g:ℕ}{q:baG}
/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def shift(τ₀ c₀ m:ℕ):=(τ₀*(m+1)-1)/c₀
def aL8(q:baG)(i j δ:ℕ):=
 width (q.depth i) (q.agE i) j (min (limit q i-j) δ)
def kgE(B lo hi i g:ℕ):=
 B+hi*(g-i)-lo*(i-g)
def kdS(q:baG)(i j δ:ℕ):=q.depth i-j+7*aL8 q i j δ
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
theorem kgF{B:ℕ}(hl:lo≤b)(hu:b≤hi)(hi₀:i₀≤ i)
  (hB:b*i<B)(hg:g≤δ):
  B-b*i-1+b*g+1≤kgE B lo hi i₀ δ:=by
 have h₁:=Nat.mul_le_mul_left b hi₀
 have h₂:=Nat.mul_le_mul_left b hg
 have hB':B-b*i-1+(b*i+1)=B:=by
  rw[Nat.sub_sub,Nat.sub_add_cancel hB]
 unfold kgE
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
private lemma kgw{a b c d:ℕ}(h:a≤b)(k:c≤d):a-d≤b-c:=by omega
theorem kf8(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hi₀:i₀≤ i)(hj₀:j₀≤j)(hk:k≤limit q i)(hδ:k-j≤δ):
  let r:=q.sizes i k j
  r 1<p∧r 0≤kdS q i₀ j₀ δ∧r 1+p*r 2≤p*kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ):=by
 have hw:q.agE i≤q.agE i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
 have hd:q.depth i≤q.depth i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
 let g:=width (q.depth i) (q.agE i) j (k-j)
 have hlim:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
 have hk':k≤limit q i₀:=hk.trans hlim
 have hle:k-j≤ min (limit q i₀-j₀) δ:=le_min (kgw hk' hj₀) hδ
 have hg:g≤aL8 q i₀ j₀ δ:=by
  unfold g aL8 width
  exact min_le_min
   (Nat.add_le_add (kgw hw (Nat.mul_le_mul_left _ hj₀)) (kgw hle hj₀))
   (Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hle))
 have hg':g≤q.dQT+q.dQT/2:=by
  have hw':q.agE i≤q.dQT:=Nat.sub_le _ _
  have hk'':k≤q.dQT/2:=(le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
  exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
   ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
 have hc:=Nat.mul_le_mul_left q.a hg'
 have ht:=kgF hl hu hi₀ hb hg
 have hr:q.left i+q.a*g<p:=by unfold baG.left;omega
 change q.left i+q.a*g<p∧q.depth i-j+7*g≤kdS q i₀ j₀ δ ∧
  q.left i+q.a*g+p*(q.right i+q.b*g)≤_
 refine⟨hr,?_,?_⟩
 · exact Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hg)
 refine le_trans ?_ (Nat.mul_le_mul_left p ht)
 rw[Nat.mul_succ]
 unfold baG.right
 omega
end
section
variable{i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h:ℕ}{q:baG}{μ:ℚ}
def dQ8(p x:ℕ):ℚ:=(p:ℚ)*x/1024^2
/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers(q:baG)(lo hi τ₀ c₀ cut p M h i j m v:ℕ):Prop:=
 ∃i₀ j₀ m₀ δ l u K:ℕ,i₀≤ i∧j₀≤j∧m₀≤ m ∧
  (shift τ₀ c₀ m≤δ∨limit q i₀-j₀≤δ) ∧
  let d:=kdS q i₀ j₀ δ
  let e:=kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ)
  apZ d e (cut+m₀+1) M p h l u K∧units d e l≤v
theorem dQ4(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hc₀:0<c₀)(hc:0<c)(ht:τ*c₀≤τ₀*c)
  (hm:0≤μ)(hr:μ≤rate p h)(b:ℕ→ℕ→ℕ)
  (hcell:∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p M h i j m
   (if m<R₀ then b j m else 0)):
  Table q i τ c cut p (p*M) R₀ μ (fun j m=>dQ8 p (b j m)):=by
 refine⟨fun _ _ _ _=>by unfold dQ8;positivity,?_⟩
 intro j k m hj hk ad3
 obtain⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩:=hcell j (hj.trans hk) m
 have hs:k-j≤δ:=by
  rcases hδ with hδ|hδ
  · exact(shift_le ht hc hc₀ ad3).trans hδ
  · have hd:q.depth i≤q.depth i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
    have hw:q.agE i≤q.agE i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
    have hx:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
    omega
 obtain⟨hA,hD,hE⟩:=kf8 hl hu ha ha' hb hi₀ hj₀ hk hs
 refine⟨hA,?_⟩
 obtain⟨u',s',hu',hl',ha'',hc',hpay⟩:=
  a.khv.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
 refine⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hv
 have h₂:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  (by norm_num:(0:ℚ)≤1024^2)
 by_cases hh:m<R₀
 · simpa[hh,dQ8] using h₂
 simpa[hh] using h₂
end
end
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical
variable{q:baG}{i j p I₀ R₀ τ t c cut:ℕ}
def dQO(q:baG)(i j:ℕ):=
 baq (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i)
def dQW(q:baG)(I₀:ℕ):= ∑i∈range I₀,dQO q (i+1) 0
def dRd(q:baG):= ∑j∈range (limit q 0),dQO q 0 (j+1)
def kgy(q:baG)(I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 ∑i∈range I₀, ∑j∈range (limit q i+1), ∑m∈range R₀,b i j m
def dQ9(q:baG)(τ t c cut p I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 1024^2*(t*dQW q I₀+τ*cut*dQO q 0 0+c*dRd q)+6*τ*p*kgy q I₀ R₀ b
lemma hHY(q:baG)(i j:ℕ):(dQO q i j:ℚ)=6*dZJ q i j:=by
 unfold dQO dZJ
 rw[←d48];push_cast;rfl
lemma aqa(b:ℕ→ℕ→ℕ→ℕ)(q:baG)(I₀ R₀ p:ℕ):
  (p:ℚ)*kgy q I₀ R₀ b =
   1024^2 * ∑i∈range I₀,volume q i R₀ (fun j m=>dQ8 p (b i j m)):=by
 unfold kgy volume dQ8
 push_cast
 simp only[Finset.mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun m _=> ?_
 ring
lemma kgq(b:ℕ→ℕ→ℕ→ℕ)(q:baG)(τ t c cut p I₀ R₀:ℕ):
  (dQ9 q τ t c cut p I₀ R₀ b:ℚ) =
  6*1024^2*aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m)):=by
 have h₁:(dQW q I₀:ℚ)=6*∑i∈range I₀,dZJ q (i+1) 0:=by
  unfold dQW
  simp only[Nat.cast_sum,hHY,mul_sum]
 have h₂:(dRd q:ℚ)=6*∑j∈range (limit q 0),dZJ q 0 (j+1):=by
  unfold dRd
  simp only[Nat.cast_sum,hHY,mul_sum]
 unfold dQ9 aav
 push_cast
 rw[h₁,h₂,hHY]
 linear_combination 6*(τ:ℚ)*aqa b q I₀ R₀ p
lemma bhu{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(dQ9 q τ t c cut p I₀ R₀ b:ℤ)<6*1024^2*R):
  36*aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m))<(R:ℚ):=by
 have hh:36*(dQ9 q τ t c cut p I₀ R₀ b:ℚ)<6*1024^2*(R:ℚ):=by exact_mod_cast h
 rw[kgq] at hh
 linarith only[hh]
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
structure dQH(q:baG) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<8*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 agt:0<c
 af6:τ*c₀≤τ₀*c
 cost:bb9*M+5000*bb9*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut bb9 M top i j m
  (if m<R₀ then b i j m else 0)
 bhu:36*(dQ9 q τ t c cut bb9 I₀ R₀ b:ℤ) <
  6*1024^2*aaP S q.dQS q.dQT J (q.A-1) (q.B-1) h
end
end ahk.Geo.ahm.kWn
end
noncomputable section
namespace ahk.Geo.ahm.kWn.Page
set_option backward.isDefEq.respectTransparency false
section
open baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry ProximityPrize.Benchmark
open scoped Classical
variable{a:Page}{q:baG}{D T m l i j i₀ j₀ n δ:ℕ}
theorem kcW(x y:ℕ)(hy:0<y):x≤kcV x y*y:=by
 unfold kcV
 have h:=(Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
 rw[Nat.succ_mul] at h
 omega
theorem kgu(hm:0< m)(ht:a.kgt D T m l=true):
  ∃q K:ℕ,apZ D T m a.M bb9 a.top l q K:=by
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 simp only[kgt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨hd,hl⟩,hq⟩,ht⟩:=ht
 refine⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
 · have hy:0<y:=Nat.sub_pos_of_lt hq
   exact le_trans (kcW _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
 · have hx:=kcW ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000)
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
structure Matches(a:Page) (q:baG):Prop where
 eight:q.x=8
 linear:q.y=1
 total:q.dQS=a.D
 agE:q.dQT=a.W
 tags:q.B=a.B
def cap(a:Page)(i:ℕ):=min (a.D-8*i) ((a.W-i)/2)
theorem Matches.max(h:a.Matches q)(i:ℕ):limit q i=a.cap i:=by
 simp only[limit,cap,baG.depth,baG.agE,h.eight,h.linear,h.total,h.agE,one_mul]
def kfd(a:Page)(q:baG)(i j n v:ℕ):=
 Covers q a.lo a.hi a.τ a.c a.cut bb9 a.M a.top i j n v
theorem kf9(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(hm:m≤n)
  (hd:δ≤a.cap i₀-j₀)(hd':shift a.τ a.c n≤δ∨a.cap i₀-j₀≤δ)
  (ht:a.anp i₀ j₀ m δ l<aPM):
  a.kfd q i j n (a.anp i₀ j₀ m δ l):=by
 let x:=a.D-8*i₀-j₀
 let y:=a.W-i₀-2*j₀
 let g:=min (y+(δ-j₀)) (x+2*δ)
 let D:=x+7*g
 let T:=a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
 have hx:aL8 q i₀ j₀ δ=g:=by
  simp only[aL8,h.max,min_eq_right hd,width,baG.agE,baG.depth,h.total,h.agE,h.eight,h.linear,one_mul]
  rfl
 have hy:kdS q i₀ j₀ δ=D:=by rw[kdS,hx,baG.depth,h.total,h.eight]
 have hz:kgE q.B a.lo a.hi i₀ (aL8 q i₀ j₀ δ)=T:=by rw[hx,h.tags];rfl
 have ht':a.kgt D T (a.cut+m+1) l=true:=by
  change (if a.kgt D T (a.cut+m+1) l then units D T l else aPM)<aPM at ht
  split at ht
  · assumption
  exact False.elim ((lt_irrefl aPM) ht)
 obtain⟨u,K,hs⟩:=kgu (Nat.succ_pos _) ht'
 refine⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw[h.max];exact hd',?_⟩
 dsimp only
 rw[hy,hz]
 refine⟨hs,?_⟩
 change units D T l≤ if a.kgt D T (a.cut+m+1) l then units D T l else aPM
 rw[ite_eq_left ht']
end
section
open Finset
open scoped Classical
section
variable{a:Page}{q:baG}{i j i₀ j₀ m n u v:ℕ}
def length(a:Page):=144*a.step
def gaW(a:Page)(q:baG)(i j m v:ℕ):Prop:=
 ∃b:ℕ→ℕ,(∑k∈range a.length,b k)≤v ∧
  ∀k,m≤k→a.kfd q i j k (if k<a.length then b k else 0)
theorem kfd.mono(h:a.kfd q i j n u)(hu:u≤v):a.kfd q i j n v:=by
 obtain⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩:=h
 exact⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩
theorem gaW.extend(h:a.gaW q i j (m+a.step) v)(hm:m+a.step≤a.length)
  (hs:∀k,m≤k→k< m+a.step→a.kfd q i j k u):
  a.gaW q i j m (a.step*u+v):=by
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
theorem aSh(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(ha:0<a.step)
  (f m z aE7:ℕ)(hm:m+f*a.step≤a.length)
  (ht:a.scan i₀ j₀ f m z aE7<aPM):
  a.gaW q i j m (a.scan i₀ j₀ f m z aE7):=by
 induction f generalizing m z aE7 with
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
    have hy:=kf9 h hi hj hk (le_rfl:t≤a.cap i₀-j₀) (Or.inr le_rfl) ht
    have he:a.anp i₀ j₀ m t 0=0:=by
     change a.anp i₀ j₀ m t 0<aPM at ht
     simp only[anp,ite_true] at ht ⊢
     split at ht
     next hx=>simp only[hx,ite_true]
     exact False.elim ((lt_irrefl _) ht)
    rwa[he] at hy
  · simp only[hz,ite_false] at ht ⊢
    rw[Nat.succ_mul] at hm
    have hs:a.anp i₀ j₀ m δ (z%2048)<aPM:=
     lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
    refine gaW.extend (ih (m+a.step) (advance z aE7) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
     (by omega) ?_
    intro k hk hk'
    refine kf9 h hi hj hk (min_le_left _ _) ?_ hs
    have hh:shift a.τ a.c k≤(a.τ*(m+a.step)-1)/a.c:=
     Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
    unfold cap
    omega
end
section
variable{a:Page}{q:baG}{i j x m v:ℕ}
def least(a:Page)(q:baG)(i j:ℕ):=
 sInf {v | a.gaW q i j 0 v∨aPM≤v}
theorem kd8(h:a.least q i j<aPM):a.gaW q i j 0 (a.least q i j):=by
 have hne:{v | a.gaW q i j 0 v∨aPM≤v}.Nonempty:=⟨aPM,Or.inr le_rfl⟩
 exact(show a.gaW q i j 0 (a.least q i j)∨aPM≤a.least q i j from
  Nat.sInf_mem hne).resolve_right h.not_ge
theorem least_le(h:a.Matches q)(ha:0<a.step)(hi:i≤x){y:ℕ}(hj:j≤y)(z:ℕ):
  a.least q x y≤a.scan i j 144 0 z 0:=by
 apply Nat.sInf_le
 by_cases hn:a.scan i j 144 0 z 0<aPM
 · exact Or.inl (aSh h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
 exact Or.inr (le_of_not_gt hn)
theorem kgH{n j r w u:ℕ}(f:ℕ→ℕ)(hn:n≤u)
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
theorem kcd(a:Page)(hi:i≤x):a.cap x≤a.cap i:=by
 unfold cap;omega
theorem kfN(h:a.Matches q)(ha:0<a.step)(hi:i≤x)(w:List ℕ)(j:ℕ)
  (hr:a.row i j w<aPM):
  (∑y∈Ico j (a.cap x+1),a.least q x y)*min a.di (a.stop-i)≤a.row i j w:=by
 induction w generalizing j with
 | nil=>
  rw[row] at hr ⊢
  split at hr
  next hh=>
   have hx:a.cap i<j:=hh
   rw[Ico_eq_empty_of_le (Nat.succ_le_of_lt ((kcd a hi).trans_lt hx)),sum_empty,zero_mul]
   exact Nat.zero_le _
  exact False.elim ((lt_irrefl _) hr)
 | cons z zs ih=>
  rw[row] at hr ⊢
  have hh:=kgH (r:=a.dj) (a.least q x) (Nat.succ_le_succ (kcd a hi))
   (fun y hy=>least_le h ha hi (j:=j) hy z)
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw[Nat.add_mul]
  exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
   (ih _ ((Nat.le_add_left _ _).trans_lt hr))
end
section
variable{a:Page}{q:baG}{i j k u v:ℕ}
def line(a:Page)(q:baG)(i:ℕ):= ∑y∈range (a.cap i+1),a.least q i y
theorem ked(h:a.Matches q)(ha:0<a.step)(w:List ℕ)(i:ℕ)
  (hr:a.row i 0 w<aPM):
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
   have hh:=kfN h ha (mem_Ico.mp hx).1 w 0 hr
   have he:Ico 0 (a.cap x+1)=range (a.cap x+1):=by ext;simp
   rw[he] at hh
   exact hh
  _=_:=by rw[sum_const,hn,smul_eq_mul,mul_comm]
theorem kfO(h:a.Matches q)(ha:0<a.step)(w:List (List ℕ))(i:ℕ)
  (hr:a.rows i w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di*w.length)),a.line q x≤a.rows i w:=by
 induction w generalizing i with
 | nil=>
  rw[List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
  exact Nat.zero_le _
 | cons w ws ih=>
  rw[rows] at hr ⊢
  have h₁:=ked h ha w i ((Nat.le_add_right _ _).trans_lt hr)
  have h₂:=ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
  rw[List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
  by_cases ht:i+a.di≤a.stop
  · rw[min_eq_right ht] at h₁
    rw[←sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
    exact Nat.add_le_add h₁ h₂
  · rw[min_eq_left (by omega:a.stop≤ i+a.di+a.di*ws.length)]
    rw[min_eq_left (by omega:a.stop≤ i+a.di)] at h₁
    exact h₁.trans (Nat.le_add_right _ _)
def dQz(a:Page)(i j v:ℕ):Prop:=
 i≤j∧ ∀q,a.Matches q→ ∑x∈Ico i j,a.line q x≤v
theorem gather(w:List (List ℕ))
  (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
  a.dQz i j v:=by
 obtain⟨h,hv,ha,hij,hj,hk⟩:=ht
 refine⟨hij,fun q hq=>le_trans ?_ ((kfO hq ha w i (h.trans_lt hv)).trans h)⟩
 apply sum_le_sum_of_subset
 intro x hx
 simp only[mem_Ico,lt_min_iff] at hx ⊢
 omega
theorem dQz.append(h:a.dQz i j u)(h':a.dQz j k v):a.dQz i k (u+v):=by
 refine⟨h.1.trans h'.1,fun q hq=> ?_⟩
 rw[←sum_Ico_consecutive _ h.1 h'.1]
 exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)
theorem d06.dLS(h:a.d06 i j v):a.dQz i j v:=by
 induction h with
 | gather w ht=>exact Page.gather w ht
 | append _ _ hl hr=>exact hl.append hr
end
section
variable{a:Page}{q:baG}{i j k u v I₀:ℕ}
theorem dQz.aEm(h:a.dQz 0 a.stop v)(hv:v<aPM)
  (hq:a.Matches q)(hi:I₀≤a.stop):
  ∃b:ℕ→ℕ→ℕ→ℕ,kgy q I₀ a.length b≤v ∧
   ∀i<I₀, ∀j≤limit q i, ∀m,a.kfd q i j m (if m<a.length then b i j m else 0):=by
 have hh: ∑x∈range I₀,a.line q x≤v:=by
  refine le_trans ?_ (h.2 q hq)
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
 have aKV (i:ℕ) (hi:i<I₀) (j:ℕ) (hj:j≤limit q i):
   a.gaW q i j 0 (a.least q i j):=by
  rw[hq.max] at hj
  have hx:a.line q i≤ ∑x∈range I₀,a.line q x:=
   single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hy:a.least q i j≤a.line q i:=
   single_le_sum (f:=a.least q i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact kd8 (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
 unfold gaW at aKV
 choose! b hb hc using aKV
 refine⟨b,?_,fun i hi j hj m=>hc i hi j hj m (Nat.zero_le _)⟩
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 unfold line
 rw[←hq.max]
 exact sum_le_sum fun j hj=>hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))
open baw.avW.Mixed baw.avW ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
structure Within(a:Page) (q:baG) (τ c I₀ fee:ℕ):Prop where
 dQ2:a.Matches q
 positive:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:a.lo≤q.b
 high:q.b≤a.hi
 bound:I₀≤a.stop
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<8*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<a.c
 agt:0<c
 af6:τ*a.c≤a.τ*c
 cost:bb9*a.M+5000*bb9*q.b≤fee*100000000000000
def dRe(a:Page)(q:baG)(τ t c I₀ v:ℕ):=
 1024^2*(t*dQW q I₀+τ*a.cut*dQO q 0 0+c*dRd q)+6*τ*bb9*v
theorem dQz.dHd(ok:a.dQz 0 a.stop v)(hv:v<aPM)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.dRe q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*baw.avW.Mixed.aaP S q.dQS q.dQT J (q.A-1) (q.B-1) h):
  ∃b,dQH q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.aEm hv fit.dQ2 fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.dQY,
  fit.steps,fit.agt,fit.af6,fit.cost,hc,?_⟩
 have hh:dQ9 q τ (2*h) c a.cut bb9 I₀ a.length b≤a.dRe q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
end
end ahk.Geo.ahm.kWn.Page
end
end
section
open ahk.Geo.ahm.ahl (aaE dQV dQM)
-- Uniform estimates for the first price band
namespace ahk.Geo.ahm.kWn.Uniform
set_option backward.isDefEq.respectTransparency false
section
open ProximityPrize.Benchmark baw.avW baw.avW.Mixed
structure dQH(q:baG) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<8*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 agt:0<c
 af6:τ*c₀≤τ₀*c
 cost:bb9*M+5000*bb9*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut bb9 M top i j m
  (if m<R₀ then b i j m else 0)
 bhu:36*(dQ9 q τ t c cut bb9 I₀ R₀ b:ℤ) <
  6*1024^2*principal S q.dQS q.dQT J (q.A-1) (q.B-1) h
variable{a:Page}{q:baG}{h J S τ c fee I₀ v:ℕ}
theorem dQZ(ok:a.dQz 0 a.stop v)(hv:v<Page.aPM)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.dRe q τ c c I₀ v:ℤ) <
   6*1024^2*baw.avW.Mixed.principal S q.dQS q.dQT J (q.A-1) (q.B-1) h):
  ∃b,dQH q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.aEm hv fit.dQ2 fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.dQY,
  fit.steps,fit.agt,fit.af6,fit.cost,hc,?_⟩
 have hh:dQ9 q τ c c a.cut bb9 I₀ a.length b≤a.dRe q τ c c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
section
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
structure a9d where
 p:Page
 x:cfs
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 dRc:ℕ
 V:ℕ
namespace a9d
def aSZ(r:a9d)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def ak5(r:a9d)(a b:ℕ):baG:=⟨8,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47207+h-2*m
def dQP(r:a9d)(h:ℕ):=3*(h-r.save)
def full(r:a9d):=baq (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:a9d):=r.dRc*r.A*r.p.B
def aEZ(r:a9d)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*aaL r.x r.J r.A r.p.B h -
  36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*bb9*r.V)
def dcu(r:a9d):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<bb9∧r.A+r.ah*(r.p.W+r.p.W/2)≤bb9 ∧
 (r.p.D<8*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47207+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 bb9*r.p.M+5000*bb9*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5588∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178276+r.p.W ∧
 r.V<Page.aPM∧0<r.aEZ (max r.lo 1097:ℕ)∧0<r.aEZ r.p.top∧1097<r.p.top
instance (r:a9d):Decidable r.dcu:=by unfold dcu;infer_instance
structure aEg(r:a9d):Prop where
 atj:r.x.dQJ
 dLS:r.p.dQz 0 r.p.stop r.V
 aaE:ahl.aaE r.p.D r.p.W r.A r.p.B 8 r.al r.p.lo r.p.stop=r.F
 tails:dQV r.p.D r.p.W=r.dRc
 ready:r.dcu
variable{r:a9d}{a b h m:ℕ}
theorem interpolate(r:a9d)(l t h:ℤ):
  (t-l)*r.aEZ h=(t-h)*r.aEZ l+(h-l)*r.aEZ t:=by
 unfold aEZ aaL cfs.dQK
 ring
theorem dQ7(ok:r.aEg)(low:r.lo≤h)(cut:1097≤h)(high:h≤r.p.top):0<r.aEZ h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo 1097:ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo 1097:ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo 1097:ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo 1097:ℕ):ℤ))*r.aEZ h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem dQX(ok:r.aEg)(ha:r.al≤a)(hb:r.p.lo≤b):
  dQW (r.ak5 a b) (r.aSZ b)≤r.F:=by
 rw[←ok.aaE,aaE,dQM]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold dQW
 apply sum_le_sum
 intro i _
 simp only[dQO,ak5,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem aen(ok:r.aEg)(a b:ℕ):
  dRd (r.ak5 a b)=r.tail:=by
 rw[tail,←ok.tails,dQV,dQM]
 simp only[dRd,limit,baG.depth,baG.agE,ak5,dQO,mul_zero,Nat.sub_zero,sum_mul]
end a9d
end
end ahk.Geo.ahm.kWn.Uniform
namespace ahk.Geo.ahm.kWn.Uniform.a9d
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
variable{r:a9d}{a b h m:ℕ}
section
structure aj0(r:a9d) (a b h m:ℕ):Prop where
 low:r.lo≤h
 ahw:1097≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.aEg)(w:r.aj0 a b h m):Mixed.ajh r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.aEg)(w:r.aj0 a b h m):
  2*h≤r.dQP h∧tangent h m≤r.p.τ+(h-r.lo)∧r.dQP h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.dQP h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.dQP h=r.p.c+3*(h-r.lo):=by unfold dQP;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem adG(ok:r.aEg)(w:r.aj0 a b h m):
  r.p.Within (r.ak5 a b) (tangent h m) (r.dQP h) (r.aSZ b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold aSZ at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[ak5]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold aSZ
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*bb9) hb') (bb9*r.p.M)) hfee
end
section
theorem a4T(ok:r.aEg)(w:r.aj0 a b h m):
  36*(r.p.dRe (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) (r.aSZ b) r.V:ℤ) <
   6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=dQ7 ok w.low w.ahw w.high
 have hs:=dQ0 ok.atj r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.dRe (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) (r.aSZ b) r.V:ℤ) ≤
   1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*bb9*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.dQP h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=dQX ok w.tags.1 w.tags.2.2.1
  have h₄:dQO (r.ak5 a b) 0 0=r.full:=by simp[ak5,dQO,full]
  rw[Page.dRe,h₄,aen ok]
  push_cast
  have h₅:0≤(r.p.c:ℤ)+3*((h:ℤ)-r.lo):=by omega
  rw[h₂]
  gcongr
 unfold aEZ at hx
 dsimp only at hx
 linarith only[hh,hx,hs]
theorem dQ6(ok:r.aEg)(w:r.aj0 a b h m):
  ∃f,dQH (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) r.x.S r.J h r.p.cut (r.aSZ b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact dQZ ok.dLS hv (adG ok w) (a4T ok w)
end
end ahk.Geo.ahm.kWn.Uniform.a9d
namespace ahk.Geo.ahm.kWn.Uniform.dQA
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:a9d}(ok:r.aEg):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
end ahk.Geo.ahm.kWn.Uniform.dQA
noncomputable section
namespace ahk.Geo.ahm.kWn.Uniform
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
section
/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem dQU(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=8)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*59≤1/100)
  (hs:Γ⊆U₀)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<8*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ c c cut bb9 M R₀ μ (b i))
  (hsurplus:36*aav (dRf F A B d₀ w₀) τ c c cut I₀ R₀ b <
   (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+5000*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=dZQ (A-1) (B-1) agree hlift fit ht
 have hh:=fit.low
 refine bound l graph asH hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
  (aLv g s U₀ A B d₀ w₀ τ c c) (fun _=>kWo F hA hB)
  (fun _ _ hv _ hz=>dQR _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply dQL
   simpa only[dRf,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.dRb) (by norm_num)
end
section
variable{τ₀ c₀ lo hi top fee:ℕ}
theorem dRa(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=8)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*59≤1/100)
  (hs:Γ⊆U₀)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate bb9 top)
  (rc:dQH (dRf F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.agt
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine dQU l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs agree hlift fit ht
  rc.tag rc.span rc.dQY (fun i j m=>dQ8 bb9 (b i j m)) ?_ (bhu rc.bhu)
 intro i hi'
 exact(dQ4 rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.agt rc.af6
  hμ hprice' (b i) (rc.cover i hi')).dQ5 hc hτ rc.char c
end
section
variable{dQN:a9d}{m:ℕ}
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem a9d.dQ1(ok:dQN.aEg)(win:dQN.aj0 (bbf F) (bbg F) h m)
  (hx:bbh F=8)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*59≤1/100)
  (hs:Γ⊆U₀)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hlift:dQC g s U₀ h (a9d.tangent h m) (dQN.dQP h))
  (l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hprice':μ≤rate bb9 dQN.p.top):
  Γ.card<dQN.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=a9d.dQ6 ok win
 have hf:dRf F dQN.A dQN.p.B dQN.p.D dQN.p.W=dQN.ak5 (bbf F) (bbg F):=by
  simp only[dRf,hx,hy,a9d.ak5]
 rw[←hf] at hb'
 exact dRa l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs agree hlift
  (a9d.fits ok win) (a9d.height ok win).1 b hprice' hb'
end
end ahk.Geo.ahm.kWn.Uniform
end
noncomputable section
namespace ahk.Geo.ahm.kWn.Uniform.dQA
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem Row.agx{fee gw6:ℕ}(u:Row 1097 1144 0 0 fee 1 80 1 gw6)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (hl:a+1097≤B₀.natDegree)(hu:B₀.natDegree+a≤1144)
  (hx:bbh F=8)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤80)(hb:0<bbg F)(hb':bbg F≤gw6)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hw:μ≤rate bb9 1144)
  (hs:Γ⊆U₀)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P):
  Γ.card<fee*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u _ _ ha ha' hb hb'
 let h:=B₀.natDegree+a
 have hmin:1097≤h:=by unfold h;omega
 have hmax:h≤1144:=hu
 have win:b.aj0 (bbf F) (bbg F) h 0:=
  ⟨by omega,hmin,by omega,by omega,by omega,ht⟩
 have hh:dQC g s U₀ h (a9d.tangent h 0) (b.dQP h):=by
  obtain⟨hv,doLift⟩:=baw.Lift.d3g.d3j ch hl hu
  change _≤h at hv
  unfold a9d.tangent a9d.dQP
  apply doLift<;>unfold h at *<;>omega
 have hr:μ*59≤1/100:=by
  refine le_trans (mul_le_mul_of_nonneg_right hw (by norm_num)) ?_
  norm_num[rate,bee,bb9]
 rw[←h₄]
 exact a9d.dQ1 hc win hx hy ha (by omega) hb on₀ hp hμ hr hs agree hh law graph asH (h₁.symm ▸ hw)
end ahk.Geo.ahm.kWn.Uniform.dQA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section.gin
open baw baw.baA baw.avW abk.Geometry Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
variable{P:Ideal R}{F:R}{z:Entry}{d:ℕ}
variable{g f:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
variable{r:I→K}{B V:Polynomial K}{a:ℕ}
theorem kWG(q:gin g w t Γ h P z)(b:kUp.Uniform.dQA.Row 1097 1144 0 0 700 1 80 1 24)
  (p:baC P F d)(v:bay P F H)(lt:dQI P)
  (c:Chord r g t B V f a w)(agree:∀u∈t,178276≤(marks r (g u)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144)
  (ha:0<bbf F)(hb:0<bbg F)
  (hx:bbh F=7)(hy:bbi F=1)(ha':bbf F≤80)(hb':bbg F≤24):
  z.N≤val 7000000000:=by
 have hp:=d3l (h:=1144) c agree (by omega) le_rfl q.subset
 have hw:d3k≤kUp.rate bb9 1144:=by
  norm_num[d3k,kUp.rate,bee,bb9]
 have hh:=b.agx c agree hl hu hx hy ha ha' hb hb' q.cover hp
  (by norm_num[d3k,bb9]) hw q.subset p v lt
 have hl':(Γ.card:ℚ)<700*100000000000000:=by exact_mod_cast hh
 have hc:=q.count
 norm_num[val,unit,rat,f8Q.scale] at hc ⊢
 linarith only[hc,hl']
theorem kWH(q:gin g w t Γ h P z)(b:kWn.Uniform.dQA.Row 1097 1144 0 0 750 1 80 1 38)
  (p:baC P F d)(v:bay P F H)(lt:dQI P)
  (c:Chord r g t B V f a w)(agree:∀u∈t,178276≤(marks r (g u)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144)
  (ha:0<bbf F)(hb:0<bbg F)
  (hx:bbh F=8)(hy:bbi F=1)(ha':bbf F≤80)(hb':bbg F≤38):
  z.N≤val 7500000000:=by
 have hp:=d3l (h:=1144) c agree (by omega) le_rfl q.subset
 have hw:d3k≤kWn.rate bb9 1144:=by
  norm_num[d3k,kWn.rate,bee,bb9]
 have hh:=b.agx c agree hl hu hx hy ha ha' hb hb' q.cover hp
  (by norm_num[d3k,bb9]) hw q.subset p v lt
 have hl':(Γ.card:ℚ)<750*100000000000000:=by exact_mod_cast hh
 have hc:=q.count
 norm_num[val,unit,rat,f8Q.scale] at hc ⊢
 linarith only[hc,hl']
end ahk.Certificate.a9e.Section.gin
end
end
section
/- Three bidding tests share one geometric route. Direction words use
   two bits for the root and up to sixteen left/right turns after splitting
   every ambiguous 71.19 leaf. -/
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Geo.ahm
def five (r : atH) := r.x=5 ∧ r.y=1 ∧ r.bl=58 ∧ r.bh=100
def six (r : atH) := r.x=6 ∧ r.y=1 ∧ r.bh≤24 ∧ r.al=81 ∧ r.ah=8800
instance (r : atH) : Decidable (five r) := by unfold five; infer_instance
instance (r : atH) : Decidable (six r) := by unfold six; infer_instance
def traverse (ok : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,j,m => if left j=0 then ok j else
      traverse ok d (if m%2=0 then left j else right j) (m/2)
theorem oaL {ok : ℕ → Bool} {d j m : ℕ} (B : ℕ) (h : traverse ok d j m = true) :
    ∃ i, Path (aay B) i j ∧ ok i=true := by
  induction d generalizing j m with
  | zero => contradiction
  | succ d ih =>
    simp only [traverse] at h
    split at h
    · exact ⟨j,Path.leaf (by assumption),h⟩
    rename_i q
    split at h
    · obtain ⟨i,p,he⟩ := ih h
      exact ⟨i,.left q p,he⟩
    obtain ⟨i,p,he⟩ := ih h
    exact ⟨i,.right q p,he⟩
def pnB (B : ℕ) (r : atH) (m : ℕ) :=
  traverse (fun i => test (aay B i) {r with rate:=aqm r} B && vhu i r)
    17 (nVC (4+m%4)) (m/4)
def alternative (B : ℕ) (r : atH) (m : ℕ) :=
  if five r then pnB B {r with bh := 80} (m%262144) && pnB B {r with bl := 81} (m/262144)
  else if six r then
    pnB B {r with ah := 900} (m%262144) &&
    pnB B {r with al := 901,ah := 3000} (m/262144%262144) &&
    pnB B {r with al := 3001,ah := 6000} (m/262144/262144%262144) &&
    pnB B {r with al := 6001} (m/262144/262144/262144)
  else pnB B r m
def direction (i : ℕ) :=
  let m := (0x35e30178c19e30878c1d7b0e17c33df1ff7c185f00f7c0bdf0c18c7e330a84c374b0d04c2c33070cc3c331f0cc00630c4ec30a70429c3fa70f13c1fa70d13c38230f8cc3a130c12c224b0ea2c1c8b0622c368b0da9c19a70fb9c7c4f05b3c26cf0608c7e130684c104b0092c1a8b0e22c088b05a2c7ea71f29c1ee71fb9c3acf7db3c26e30eb8c29e304b8c22f3053ec2c5f0af7c1bdf0517c1b3f07cfc1c230d18c0a130418c1413030cc2c8b0e0cc113b024ec27a705e9c37a70fc9c2f270b13c0a4f0993c3c230518c1e130f84c22131f04c108b02a2c308b0f22c34a70f29c0ca70db9c0ee70bb9cf6cf07b8c0ee306b8c0ae30cb8c34f3035ec02f30217c0c5f0a17c3bdf04cfc333f0acfc3b3f0d4fc32230508c04630918c28630218c0413010cc028b090cc0a1b084ec003b0c89c072709c9c17270ec9c144f0913c324f0a88c24230d08c0c630184c0e130084c3c13008cc208b0986c26a708a9c2ce702b9c12e705b9c26e70a13c384f00b3c0a230108c0c231f08c16130c84c12130704c2c130022c091b01a9c02a70a39c18e70ab9c22e701b9c3f071fc1c0acf0df0c17c309f0c07c30ef0c2bc302f0c33c308f0c03c31ef8c3cf31f3cc0ef30bbcc1ef30fbcc7ef300fcc0df30b7cc1df30f7cc7df306dec3b7b01dec177b0ddec0f7b02bec2afb06bec32fb0ebec0efb0bbec05fb07bec25fb0fbec7efb057ec0dfb0d7ec015f0dbec1a5f0857c115f0c57c3a5f0a97c265f0597c055f0957c155f03f7c1fdf0f77c2c3f1f0fc073f0fcfc0d3f074fc7d3f094fc16bf07afc2abf0eafc21c30838c10e30c38c08e30638c28e3089cc3273049cc3a73069cc3e730b9cc0e73059cc0a730a9cc06730d9cc2673091cc14730d1cc0c730b1cc1c731f1cc3c73094ec153b0d4ec2d3b034ec1d3b0f4ec293b1f4ec193b0e4ec173b01cec273b00cec233b04cec333b0ecec1b3b02cec2b3b1f8ec007b081ec7e4f0007c201f0407c301f0207c011f0247c191f0e47c051f0947c151f0d47c129f0aa7c0e9f0ba7c3e9f0730c3f230f98c1e630398c16630998c2a930fa4c1e930ea4c18b30e2cc28b3022cc333304ccc033308ccc00b30eccc2b3306ccc7f330fccc1f3303ccc2f331f4cc04730d72c09cb0a72c2d4b0e1cc1d4b061cc7d4b09d2c074b0f52c2f4b0d92c2e4b0792c3d8b0762c0d8b0b62c278b0ce2c138b0dc6c2a3b06e9c3ba70ae9c07a70389c2e270789c3e271f89c04e70539c1ce70f39c0c4f0c13c124f0193c0e4f0793c7c430710c34430510c18430c10c1b230ac8c0f2305c8c37230448c31230f88c2e230624c10930824c22930be4c079300e4c3d130a44c09130564c259307c4c2f1303c4c1533014cc2533074cc2d330472c0d330c52c054b0852c254b0352c354b0d12c2c4b0a12c0e4b0a92c358b0562c118b01e2c238b00e2c2b8b06e2c0b8b0ba2c7e8b0ea9c24270709c06270989c16270d89c00e70839c10e70339c39270ac9c2b0705c1c37070613c12430310c24430a10c10430010c032308c8c0b2301c8c27230048c21230788c0e230a48c28930224c30930fe4c0f9309e4c139302e4c2d130344c05930a64c17130dc4c071309c4c3b1306c4c05cb0072c21cb0452c014b0a52c094b0e52c174b0192c044b0212c0a4b0e62c198b0a62c098b0062c058b0862c328b04a2c0e8b02a9c2aa706a9c14270b09c7c270e09c3a270949c15270d49c08e70649c292706c1c270703c1c2f070618c23cb1f12c3d9b0f92c324b0f46c7d1b0846c311b0a0cc18330d22c011b0be9c3da70bf3c1fcf0c08c7bcb02f2c7e671fc6c391b0c99c3ea707a9c1813020cc248b0829c3ae70569c7fcf0408c3bcb06f2c3e670af2c7e4b0499c2ea703a9c28130c04c048b0a29c1ae70869c76cf0988c3c630d84c39cb0f12c3f1b0692c124b0446c2013000cc7c8b0a86c7f2707c9c0da71fb3c0fcf0188c7f931f44c2b130cf2c03cb1fd2c3a4b0904c38130304c068b09a2c16a70729c05270ef3db6cf0488c7c630b18c3933078cc384b0012c2a8b040cc34330322c013b0dc9c33270bb3c1ecf0fb3c7ccf0088c38930744c35330672c3f4b0ed2c258b050cc228b0fa2c3a1b0889c32e706c9c2bcf01f3c17cf0cc8c1f230bc8c05131fc4c31cb07d2c1b4b0c62c251b0ee2c1e8b0686c14a700b9c11cf0f49c0bcf06f3cb6cf03f0c35c31ef0c1bc30970c13c308f8c3be300f8c7de302f8c2be306f8c1cf301bcc0cf30b3cc3af305bcc36f30d7cc12f30cbcc0af30abcc1af3027cc05f3057cc25f30a7cc21f3047cc31f3067cc39f300dec237b02dec137b0cdec2b7b00bec22fb01bec26fb05bec0cfb0b3ec1cfb0f3ec025f0897c125f0c97c0a5f0197c0e5f0b97c3e5f0797c033f08cfc143f03cfc2f3f030fc07df02cfc153f0b30c24c30330c04c30314c2c531f14c7e930a98c06630298c0a9306a4c12930ca4c1c630944c15130d44c3913084cc1913038cc2e33004cc11330c4cc1933024cc29330f4cc2613088cc12330c8cc0a330a8cc16330d8cc1a330e8cc204b0612c164b1f62c0d1b0b46c1d1b0146c1f1b0646c291b0546c351b080ec32a702e9c13a70ce9c23a700e9c084f0693c3a4f0b93c7d4f04c9c34cf0b33c3ccf0733c36430c90c3c430e10c29630858c24530714c3c530814c2c930324c069309a4c1f9305e4c37930024c029308e4c339306e4c3b930fc4c11930c64c0b3301ccc17330dccc1dcb0b72c15cb0444c311302c4c2313018cc26330312c154b0512c264b08d2c0b4b0ad2c1f8b0de2c3f8b1fe2c2f1b09c6c0f1b05c6c1b1b0ec6c10670e19c28670d09c3c270a09c18271ff1c154f0d53c2d4f04b3c06cf0749c01cf00f3c13cf0e90c1a430b10c08430258c01630114c14530d14c30530ed4c3e530794c0e530b94c2cb30d2ac0cab0b2ac1cab0f2ac7cab0e2ac2b930064c21930264c19930e64c27330f72c0dcb0972c2e130044c211300c4c13130cc4c1c4b0652c244b03d2c034b04d2c334b03e2c178b0be2c070b09c2c370b05c2c071b0cc6c2b1b0019c20670619c12a70309c08270c09c7f871fa1c1f470fd1c22cf0cb3c0d270e33c21cf08f3c19c30270c0dc304f8c1bf302fcc2bf304fcc33f308fcc3f7b007ec21fb047ec31fb027ec29fb08fec19fb0e7ec2dfb077ec3dfb1f7ec2bfb00d7c0d5f0b57c235f0757c3d5f1f57c135f0cd7c0b5f0ad7c1b5f01d7c275f05d7c375f0ed7c7ddf088fc123f008fc323f068fc3a3f018fc2a3f098fc373f05cfc273f0f0fc0a3f0b4fc293f0f2fc7cbf064fc36bf02afc04bf01afc1abf0cafc7cc30470c3cc30070c38e30938c14e30d38c19730e5cc3d73075cc0573095cc15730b5cc0d730d5cc7e73079cc00f3083cc2f3b03cec1f3b0fcec7f3b0dcec3c7b071ec0c7b0b1ec047b091ec147b0d1ec087b0a1ec187b0e1ec107b0c1ec021f0887c041f0907c141f0d07c0c1f0b07c1c1f0607c381f0f07c7c1f0a07c111f0c47c211f0a47c0d1f0b47c1d1f0f47c7d1f0ca7c1a9f0ea7c1e9f02a7c2adf05b7c0edf0fb7c18c30c30c10c30830c35630958c2d6309d4c135300d4c235304acc22b300acc14b30eacc1ab30aacc0ab3005cc027303aac09ab07aac26ab05aac24cb0132c1f9b0be6c0f9b0ae6c339b02e6c259b0566c059b0c66c119b0a66c219b0066c199b0266c269b090ec043b060ec083b040ec283b0c0ec1a3b048ec0a3b078ec30670a89c1a270289c37870253c294f0653c394f0453c314f0f53c1d4f0f41c04cf0933c0ccf0863c3e430990c2a430890c192303d4c2b530a54c09530e54c19530994c16530d94c1a530e94c34b3072cc21ab042ac37cb0c32c10cb0832c0aab06aac3aab0732c7ccb0f32c2ccb09b2c2ecb05b2c36cb0eb2c1acb04b2c32cb0bc2c169b01a6c3a9b06a6c2a9b0ca6c129b08a6c389b02c6c131b1f86c3e1b0b86c04270409c20270186c7c8705a1c0e870ba1c3e870153c254f0353c11270633c28cf0463c1e430190c0a430090c092301d4c0b530854c01530c54c11530e14c06530c94c12530894c3d930d64c01ab092ac07cb09f2c17cb0032c12ab00aac22ab0632c38cb0a32c08cb03b2c0ccb01b2c1ecb0ab2c0acb08b2c02cb03c2c7f0b0fc2c1f0b0ec2c1b0b02a6c049b0626c029b08c6c031b0a26c1e1b0386c361b0586c338709e1c3c8701a1c26870da1c1e8706a1c3a870aa1c01270833c30cf0233c34830e28c03070ea0c1d430228c3a070b78c15e30e78c31e3093cc057b095ec7d7b0c17c13df0e18c053b1f66c2e670bf5c3de71f79c2de70cd3c0013080cc148b1fe9c39a700e7c28231fd9c36670ff5c0fe70d79c25e70e79c10130204c288b03e9c38a70db3c2ee307dec277b0bdec095f0a57c14f30d97c3fdf0f5ec245f0df7c7ebf0b08c7eab04f2c1d9b0399c3a670379c30330a79c134f0673c2a4f0c69c0ecf08a7c08230fe6c2d9b0599c1e670579c05e70279c2b4f0273c19e70069c2acf0fbbc7ee30db8c2ae308b8c01f30d5ec005f05f7c283f0fafc22230faac7fcb0e8ec0d9b0d0ec1a670a99c21e70479c39cf08d3c00a70713c164f07bbc132307d4c7e530c6ac2fcb0535c7ecb0199c266707f9c02670079c29cf00d3c04a71f49c1f0703bbc1dc30b70c05c30f78c1de30b5ec24fb0d3ec7c5f1ef7c083f03afc34c30530c33530cacc3b5b0baac3fcb1f0ec359b050ec383b0299c0e3b0489c7ce70d93c23270413c7e8f0590c04430fd4c1b530feac11ab03f2c04d70fb2c03d70e66c22670919c14670ff1c7f470e39c3f870249c0b070ba3c22c30a30c34a30558c19630b98c36630498c11630c58c00530e98c1a630038c369303a4c2e93012cc24b3082cc10b30c2cc7cb31f72c1fcb0532c34cb0daac039b08e6c139b01e6c279b05e6c379b06e6c3b9b0da6c0c3b0b0ec2e3b0719c3c671f19c376706d9c3b670b59c3d670759c27e705f9c3be71ef9c7dc70b71c31e70371c7bc70ae1c3b8702e1c1b870373c2dcf0c73c2d8f0763c3d8f1f63c03270741c1e8f0e50c11430b90c3ca30428c18a30328c15230d48c2d230f48c02630c98c7c930124c149305a4c2d930214c18530a94c0a530f2cc14ab002ac30ab01aac2aab016ac15ab0d6ac122b0c8ac2a2b03a6c2e9b1fa6c3e9b0526c1c9b0fd9c2f6709d9c176704d9c2b670c59c396701f9c33e70af9c0be706f9c1dc70af1c3dc702f1c3bc706f1c37c70bf1c0fc707f1c17870be1c15cf0ce3c2b8f09e3c078f03e3c1f8f0c49c33071f23c19430050c0e430728c7ca30c28c05230e48c25230348c1d231f48c22630724c3c930924c34930364c10530a14c02530764c7d93032cc04ab082ac18ab022ac28ab0caac25ab008ac222b028ac1a2b018ac262b0e8ac1e9b0926c349b07d9c0f6701d9c036708d9c33670259c196700f9c13e708f9c19c70e71c29c70c71c13c70cf1c03c708f1c17c701f1c27c701e1c0f870973c238f04e3c0b8f06e3c3b8f05e3c212704c1c168f0c60c238302b0c03830828c056305acc26b3085cc297302eac2bab0deac1fab0b4ac035b08d6c135b0cd6c275b01d6c0f5b0f26c7c9b0b26c3c3b070ec323b088ec163b0d8ec3e3b098ec7e5702d9c21670059c11670d59c15670959c05670359c2c670319c36c70cb1c3ac706b1c2ac702b1c2d871f61c3d870761c35870561c25870161c2f0f07c3c3f0f1fc3c198f0e63c318f0089c39070f23c38830820c15430928c22a30358c0deb097ac33ab05eac2fab0f4ac7d2b01cac3b2b05cac372b0bcac2e2b0d56c255b0556c3d5b1f56c365b01b5c26d70635c38d70a35c08d70995c36570595c39570d55c15570955c1d570355c13571f31c2ec703b1c1ec70fb1c7ec70d71c15c704b1c22c700b1c25c70171c0d870e61c198704e1c29870ec3c038f0563c358f0363c2a8f06a3c11070a41c328f0620c30830150c04a301a8c28a3016cc05eb08eac07ab03eac192b054ac1b2b0acac272b03cac1f2b078ac7e2b0f8ac7c2b0756c2d5b0596c02d708b5c10d70c35c20d70035c7c570f15c1c570195c19570255c31570455c21570731c3cc70a31c08c70631c30c70e31c09c70471c10c70831c00c70871c01c708e1c31870461c03870261c2b0f06c3c058f0963c098f0a63c0a8f0009c310704a3c278301e0c338305e0c31c30138c7d73023cc28f3063cc38f3043cc04f30c3cc1ebb0faec7ebb009ec227b049ec327b029ec2a7b069ec3a7b019ec267b1f1ec167b0d9ec0e7b0b9ec1e7b0f9ec7e7b0187c261f0587c361f0387c2e1f0787c3e1f1f87c0a1f0a87c1a1f0e87c121f0c87c031f08c7c131f0cc7c0b1f0ac7c1b1f0ec7c071f09c7c371f05c7c0f1f0bc7c1f1f0fc7c7f1f01a7c269f05a7c369f1fa7c18df0e37c1adf0eb7c36df0bb7c1edf00b7c0adf1fb7c19830260c11830060c02c30758c0d53036cc2db3066cc29b30c5cc29eb0c7ac09eb067ac18eb0e3ac34eb00f6c095b0a56c195b0e56c115b0c56c215b0156c3e5b1f96c04bb092ec10bb062ec30bb0a2ec08bb0aaec0abb0caec12bb08aec02bb01aec3e570795c2e570395c3a570695c26c701b1c16c70b55c7e470f91c1e471f11c374705d1c3c4709d1c07470b11c34870521c24870dc3c170f09c3c070f03c3c7d0f0f43c7e0f0f83c1e0f0e83c1a0f0f81c19070723c24830120c10830a50c16a300a8c19d30e74c25d30374c2dd30554c03eb087ac11eb00bac30eb023ac28eb013ac14eb074ac0b2b0ccac132b038ac342b050ac0a5b0a96c1a5b0e96c0e5b0b96c1e5b0d16c265b1f16c3c5b0716c285b0b16c0c5b0b15c0c570e15c18570a15c22570095c14c70331c2cc70155c36470b91c0e470711c34470511c0c470911c04470c91c1b970ae5c330f04c3c230f00c3c0b0f0d43c2d0f0343c1d0f0b83c0e0f0a83c120f0381c210708a3c14830220c3d430250c00a304a8c03d30174c35d30774c3dd30934c11b3007ac00eb083ac10eb024ac292b014ac252b08cac032b010ac242b030ac2c2b0f0ac1c2b060ac382b0c96c125b0896c025b0516c245b0116c085b0196c0c9b0c15c10570815c00570215c24c70131c34c70055c26470191c16470e91c1a470a91c0a470891c12470091c119702e5c339704e5c239700e5c3b4706d1c150f0943c360f0583c260f0183c0a0f0d81c010700a3c31030da0c2a830fd0c33430768c3da30134c26070d40c210304a0c13430ae8c1ba30534c7d6b0681c02030880c06030040c028309d0c0ba30ce8c06d30cdac0b6b0d5dc2a070378c25e30278c11e30078c105f08f7c7e630818c3b4f1fd3c7dcf0ebbc36ef0269c7da71fc8c20231ff5c1f4f0f73c1aef05bbc08a7fd69c16e303d7c395f0657c205f0d17c3d3f1f88c17db1f6ac7f9b1f35c37d71ff9c1de70b29c2da70df3c16231feac1f5b06f5c27d703f5c1fd70773c24a70969df5a70fb8c06e300b8c157b0f17c2ebf0d7fc1a230b6ac7f5b08fdc3cd705f5c3fe706d3c3f4f073bc34ef0abbc06ef0469c2eef0367c14a30bd4c7f53036ac3dab0d35c3bf701f5c2fe709d5c17570c86c1f8709bbc399f1f70c15c30cfec03fb02fec1f5f0bd7c355f0bf7c7f3f09f7c393f072fc26bf097fc38c30030c27db0a6ac3f5b0735c2bd70df9c0b4f0c3bc34e70fe3c7f8f0fa3c199f0c50c20431efac1dab1fcac24d702f5c335701d5c10ef0c39c378f0be3c0e8f0a67c39c30a70c33e309bcc12fb1f3ec7e5f0717c103f060fc2ac30cb0c08c30dd4c2feb1facc39ab0f2ec2f5b0e2ec2cd71f59c34670939c7d070813c3e4f1f50c214309a8c175303fac7d53066ac3fdb0fcac0d5b0335c29670119c08670d41c230701c1c35830a60c1ea31f58c2d530754c0eb30bacc1eb30facc36b3096cc15b30d6cc117306eac3bab057ac35eb0e7ac1b5b02d6c2b5b05d6c375b01f6c23db02f6c2bdb052ec34bb032ec2cbb06aec3abb0db5c0ed70bb5c1ed70fb5c7ed704f5c33d70175c25d70575c35d70375c2dd70775c3dd71f75c3b571fd5c1e6f039bc2e6f019bc266f059bc366f069bc1b5703d3c2f4f01d3c274f05d3c374f029bc2a6f009bc35cf053bc04ef093bc0cef04bbc32ef05ebc37af03ebc3daf076bc7daf0a6bc029f0f27c7c0f0013c2c830a20c0ea30ca8c0b6306d8c11d30c74c21d301f4c27d305f4c23d304f4c33d304fac23eb02fac3d530d54c03ab04eac27ab0e4ac352b093ac0ceb0b3ac1ceb0f3ac7ceb06f6c3bdb02b5c12d70cb5c2ad706b5c3ad705b5c23d70075c21d70475c31d70275c29d70675c39d703d5c2f5707d5c3f570dd5c1d970f65c7d9703e5c2f9707e5c3f971fe5c37970865c31970ee5c079705e5c27970173c00ef083bc08ef0a3bc0aef08bbc05af096bc15af0d6bc02ef036bc2daf066bc39af1f81cf5a70560c13830eb0c7ea30f58c29d3026cc0d2b0056c20bb09aec7d5700d5c23570bd1c25070341c2d070093c7c830ed0c2d430fa8c3aa30274c7dd30c4ac362b0e16c32570f55c2b570861c15071f06c021b0e06c3c8306d0c0d430ba8c1aa30074c15d3044ac162b0616c34570a55c0b570061c05070486c7e0b0886c23030160c1ac30d68c33630338c06b3025cc105b002ec16bb0a95c0a570121c1c870b81c240f0523c019f0e40c0a830ad0c2da30aa8c2bd30954c212b0a1ac305b0915c12570c25c10970e11c23470f01c3c1b0f82c38070923c190306a0c0b430368c0aa302f4c0553004ac086b0a0ac14570115c20970025c184700d1c1c070706c1e0b0601c048f04c0c2d8305b0c15a304d8c1ce301ecc17b303ecc1fb30fecc31b30fdcc1f7303dcc377306bac3aeb04f6c09db0a76c19db0e76c3ddb0776c2ddb076ec3dbb036ec2dbb096ec15bb0d6ec30f7043dc18f70e3dc08f70a3dc34f70b3dc3a770b9dc2e971fa5c3e9707a5c3c971f25c1c970e25c39970665c316f045bc126f1f1bc3c6f071bc2c6f031bc306f0e1bc186f0a1bc086f082bc30af062bc38af0b2bc1caf0f2bc7caf026bc11af0c6bc21af0003c280f0927c290305a0c23430968c39a30334c0ed307b4c3ed31fb4c7cd30becc13b30cecc0eeb07bac3eeb0a5ac126b0a9ac1a6b0f9ac7e6b0f1ac7c6b0376c35db0576c05db0976c7cdb0f36c2af704bdc20f70cbdc06f7053dc1cf70a9dc1a77059dc3677039dc3a970da5c16970925c34970d65c15970b65c2997025bc216f005bc346f051bc246f1f0bc2aaf002bc3c2f0c0bc106f081bc006f0c43c110f0e43c190f0a43c090f0143c220f0c03c100f08a1c360b0b82c32070240c328300d0c05a30668c34d305b4c26d30bb4c2cd30734c3cd30a34c38d301bac26eb0bbac0aeb009ac226b0c9ac3a6b079ac0c6b0b1ac1c6b0d1ac146b091ac186b0e36c1cdb02bdc02f7003dc22f7093dc04f7033dc3277049dc2277099dc06770ca5c2a9702a5c1a970125c25970165c0d970265c7e370f8dc3637058dc2a370e8dc1a37011bc1f170fc5c2f170dc5c7d170f45c39170645c29170245c11170ad1c0b471f51c13470d51c12870982c0e0b0481c2e030980c1e0301c0c0b8309b0c0f6308d8c277301dcc177302dcc13730cdcc396b029ac01db0876c31db0476c22db0436c31bb016ec11bb086ec01bb0a6ec09bb066ec36bb0e6ec2ebb03aec34770b1dc0c77071dc7c770f1dc269701a5c0e970525c2c970325c28970625c0897068bc342f050bc242f010bc2c2f070bc0c2f040bc202f000bc082f0a0bc182f0e0bc10af022bc28af032bc04af092bc14af0d2bc0c8f0b23c380f0203c188f0e23c1a030280c050301a0c0d830bb0c11a300d8c3bb306ecc0bb30aecc23b304dac236b025ac196b095ac156b0d5ac0d6b019ac32db00b6c12db0c36c18db0a36c2cdb0d36c14db0e5dc19770a5dc09770a1dc0877011dc2477051dc0277029dc2e171f85c3e170785c36170585c28171f0dc3c37018dc3237088dc3b1706c5c331705c5c27170b45c35170845c7c170d05c2d470651c29470251c28870c21c10870081c34070501c24070582c10070001c301b0a80c32030940c268303d0c09a30c68c01a30cb4c12d308b4c18d300ecc036b005ac216b045ac316b015ac1d6b039ac2e6b0b5ac266b059ac366b011ac08db0336c24db0136c3177045dc2177005dc2077001dc10770c1dc3877061dc229700a5c12970385c26170185c38170605c34370e0dc18370a0dc08370ac5c0b1703c5c07170745c15170145c3c170705c04170c51c11470851c01470221c20870021c2c070301c04070201c060b0801c0c1b0406c2c030700c3e030bc0c2f8307f0c17e30df8c1ff307fec0ffb0bfec107f0c1fc047f019fc19bf0cefc2cff047fc05ff022fc03ff092fc28bf062fc38bf0a00c0c0302c0c3d8306e0c06c301d8c2ce3006cc037308dcc20db0036c205b0016c0a17008ec063b0e51c010f0083c210f0603c008f0823c108f0c23c088f0a23c08030900c0d0307a0c074303b0c13a309d8c00d30434c21b30c1ac106b0c0ac102b0885c089b08c2c150b0b42c3a0b0a1cc341b0506c241b0106c201b0c1cc10730500c04030480c2d0303a0c174300e8c23a30868c08d30834c30d3081ac006b020ac202b0085c002b00c2c050b0342c1a0b021cc390b0642c7c0b0f02c1c0b081cc00730e58c2deb0df6c7bd70afdc7e6f0b7bc7bef06fbc37ef0ce7c279f07e7c7f9f1f67c29a70b28c1deb1f7ac3bd706fdc7bf7097bc2bef02fbc17ef0ffbc079f0de7c2d9f0567d75a70ec8c1fdb0b7dc33f70f9bc0def1f7bc1fef0cfbc239f0ee7c0f9f0fe7c3d9f0d67c1da70d88c35f702fdc37f7017bc1def0efbc7fef0bfbc1b9f05e7c2f9f0767c259f1d69c3a231f7dc0df704fdc176f07dbc3def04fbc27ef03c9c044f0da8c7fd30df4c3deb0bf6c7ff700fdc1ff70fdbc15ef08fbc0fef0b49db5a70f70c7f7b1efcc13fb1efec3f5f013ec045f014fc12c31ffac2f7303f6c7cbb077dc7f6f09dbc0b6f0a7bc39ef01fbc139f0893c14cf1f90c1feb0cfac3beb057dc25f70bfdc35ef0bdbc21ef0c7bc03ef1febc3b072d69c35430ed8c1db31ff6c2beb072ec3df70ddbc27f703dbc7cef027bc19ef07ebc7c9f0ae7c10cf0da3c7f430950c2b630ff4c3feb06fac32eb017dc3ff705fdc0ff70cdbc01ef047bc2faf0febc0b9f02a1d35a70e60c21831f6cc3db30dfac39f71f6ec29f701dbc2b6f04dbc3cef0b3bc214f01a3c268f0320c008307f4c1bd309fac31f71ef6c21f701fdc3b6f08dbc18ef0e3bc33470703c35a707e0c37830bf0c07e301fcc17f301fec17fb1fd7c0e3f001fc2e3f0f8fc163f0d0fc1c3f0e0fc7d830960c36c30bd8c2fd30e6cc17eb0cf6c19f7027dc1b6f0bbdc3a6f0065c014f0f03c340f1fa0c1c8307d0c7da303f4c7bd301fac12eb047dc01f71fbdc3cf71f3dc0f470b21c1e070581c1f0303c0c0fe30bf8c37f303fcc27fb0dfec3bfb1f8fc0cbf0b2fc243f042fc303f0c2fc2b0300c0c2fa30fd8c37b31fecc22eb1f76c3ef709bdc1ef700dbc326f089bc2c0f0c83c140f0d23c1d030440c0fa30ee8c3bd30dbac2aeb0e1ac36f70ebdc0ef7095dc7e771fc5c0c870ca1c06070803c370303e0c1fe309fcc3bf306fec207f078fc363f010fc203f082fc003f002fc33030ae0c7f630f38c7f731fbac23bb00eec16f70a5bc15770f9dc28471f01c0c0f0881c040f0540c22830a68c1ad305bac2b6b0f5ac1af7075dc0577079dc2b0b02c2c28070b06c30071f00c7e030fc0c3f830ff0c27e30ffcc2ff30b5fc1d7f0f5fc7d7f02dfc2b7f01dfc277f05dfc377f07dfc22ff04bfc32ff02bfc2aff06bfc3aff015fc257f055fc017f085fc117f0c5fc297f021fc287f061fc387f0d1fc247f1f1fc3c7f071fc2c7f031fc7e7f0f9fc1e7f0b9fc0e7f00bfc30ff043fc20ff003fc08ff0a6fc39bf0a3fc18ff08efc03bf04efc2bbf0e3fc04ff093fc14ff0d3fc0cff073fc3cff1f3fc01ff087fc31ff027fc29ff067fc39ff04afc22bf01ffc36030ec0c17031fb0c7fa307d8c27b30adcc7fbb06eec3bbb1eeec2bbb04eec33bb01ddc17770dddc0f770bddc1f770fddc7f770f5dc7d77015bc256f055bc356f035bc2d6f075bc3d6f1f5bc196f0e5bc7f2f0fcbc1f2f0bcbc0f2f094bc352f054bc7d2f0f4bc1d2f0b4bc0d2f0e4bc192f1f8bc3e2f078bc2e2f038bc2a2f0e8bc1aaf0eabc1eaf0fabc7eaf0babc07af09ebc0baf0aebc1baf0eebc7baf0727c0c9f0b27c349f0e27c219f0467c319f0267c01af0127c059f0e80c3d030fa0c2f430fe8c17a30db4c02d30bdac1b6b0edac1adb0eb6c2adb00ddc237704ddc337702ddc2b7706ddc3b7709ddc0d770b5dc16b70dadc0eb70badc1eb70fadc7eb70d6dc1fb70fedc7fb70bedc0fb70dedc17b709edc07b70dcdc17371fcdc3f3707cdc2f3703cdc7d370f4dc1d370a4dc3937064dc2e37038dc1e37098dc0a37048dc023704c5c231700c5c0d170945c31170045c14170905c3d470751c0d470951c05470551c38870621c02870c82c120b0281c20030f00c7f031fe0c7fc30ff8c7fe31ffcc3ffb1ffec037f08dfc137f0cdfc1b7f0edfc0f7f0bdfc3f7f1fdfc06ff09bfc16ff0dbfc0eff0bbfc1eff0fbfc7eff035fc357f025fc147f0e5fc197f0e9fc1a7f0a9fc0a7f049fc327f089fc027f0d9fc167f099fc15ff037fc2dff077fc3dff1f7fc0bff0affc1bff08ffc13ff0cffc3bff1effc27ff05ffc34bf01efc27bf0dffc0fff0bffc1fff05efc37bf03efc2fbf0fffc7fff07efc3fbf1fefc38fb063ec28fb023ec38030380c27030ee0c3ec305d8c7ce306dcc3b7309eec07bb05eec37bb0feec1fbb03eec2fbb02eec01b7086dc11b70c6dc19b70e6dc09b70a6dc2db70ccbc132f08cbc032f02cbc2b2f0ecbc1b2f0dcbc172f09cbc072f014bc312f044bc212f004bc292f024bc362f058bc262f018bc322f048bc022f088bc0a2f02abc22af00abc32af04abc0eaf01abc26af05abc36af00ebc23af04ebc33af0527c009f0827c109f0c27c189f0227c289f0006c281b0206c181b0600c160306c0c1d8307b0c37a30dd8c0ad31eecc7f6b0fdac06db09b6c16db0db6c1edb0fb6c7edb0c2dc04b7092dc14b70d2dc7cb70f2dc1cb709adc32b704adc15b7016dc0db71f6dc3db7076dc7bb70eedc1bb70aedc0bb70ccdc3b3706cdc2b3702cdc3537054dc2537024dc31370b0dc0c37070dc3037040dc3a170685c2a170b05c0c170005c30470411c08470426c009b04c2c3d0b0d42c290b0242c210b0d02c140b0902c2a0b0282c280b0082c300b0402c30030400c34031f40c2e830dd0c1fa301e8c27a30eb4c2ad307dac0f6b01dac276b05dac376b03b6c2edb02b6c00b7082dc10b7022dc28b70e2dc18b7032dc2cb701adc22b700adc2ab702adc3ab706adc25b70cedc13b708edc03b709cdc073708cdc033704cdc2d37034dc0537044dc2137004dc2437010dc1437080dc00370c85c12170c05c10170805c08170811c00470c26c209b0cc2c7d0b0742c250b0c42c110b0042c2c0b0302c040b0e02c220b0602c080b0802c000b009f800fe00bf806fe00ff807fe00ef807be00cf8023e01f7803de01b7801de01d78035e00578025e00178026e001f8017e00df8077e007f802be006f8013e000f802de01e78039e00678071e00378031e00a78009e000d8006e005b8036e01db801ee00fb807ee01eb803ae006b807ce00f3801ce00b3800ce00878001e00478032a01fa8015a01d68077a01ec8075201bb802ee002b8012e008b8074e00e38034e01c38014e00938004e004a803ea0096807da00de803b200ac80736003b8072e00cb8002e01e38018e00a38008e00c38010e00838000e008a801ea0016803da003e801b200dc8033601ed806f6009d8075601e58039601f9806e600d9807c601d180346000a800ea00a6801da005e8073201f48013600ed802b6005d802d600558019600f9807660059803c600718014600828026a00268035a009e80332002c80236006d800b6001d8035600a5801e600b9800e60099802c600918004600028006a0086800da001e8023200f4807f201fd802f601f5800d601c58009601e9802a60019800c600a18020601d28024a00a2807aa01ba8079a00b6802fa004c801d200fc803f601dd803d60095803160085803a601c98022601e18008600c1807ca00128008a00ea802ea00e68073a01ee806fa00b4801f2007d800f60075800560045800160069800a600498038601c18000600f28014a01c2801aa01da8019a00ce803ba01fe800d201bc8025200dd800e201e8807220048807c200c9800260061807020041801ca01e28018a01ca8036a01c68013a006e80032009c802f20054806e201d8803a200a88022200f0800c200908078200c08020200b28038a00c2802aa00068031a008e802ba00fe80072003c800520078803620098800a200c8802c201d08004200e0802820040800ca00d28010a002a8016a00468003a002e801fa005c8077200d4802e200588006200688002200708034200508018200208000200c14010500014008500034010d00c34028d00234018d00e34004d00934014d00d3400cd00b3401cd00f34002d00cb400ad004b402ad006b403ad009b4006d005b4036d007b400ed00bb403ed00c74009d00a74019d00474039d00b7401dd00f74003d004f4033d002f402bd006f403bd0007400dd001f4027d005f4037d003f402fd007f403fd00030002c00070003c001f003410050400410090403c100c84016100d84026100f84009100a440031004c40331006c403b100bc401f100fc402a9002a403e9007a402e9003a40269001a4016900da400d900b6403d900a14018500e1400450091401450031402c50071403c50099400e500b9401e500f9402950015402550055401d500f5401b500ed40175007d4005d00d740010001c0003800090007400e0402810040400c100704012100a8403a10038401e1004440191001440351002c402b1001c4017100dc400f100b2400c900f2401c900c240329004a40029006a403a900464031900164025900d6401d9002e402b9006e403b9005e4037900d14002500c9402a500194016500d94031500254039500d54003500cd402b5009d4037500fd4015d000800008000600004000d0018100204000100c0402c10008400a100684006100b84001100c4403910094401510034402d10074403d1009c4024900124034900524000900424028900224018900e240019002640299006640399005640039004e40339001e40279003e402f9007e403f90049400a50069403a50005401150065400d500b540135002d40075003d402f5009740000000c00028001e00014 >>> (18*i)) % 262144
  let h := if i<566 then (0x1cf800000000000000000000000000000000000000000000000000000000000000000000000000000000000be00000000000000000000000000000000000000000000000000000000000000000000000000000000000ab8000000000000000000000000000000000000000000000000000000000000000000000000000000000079200000000000000000000000000000000000000000000000000000000000000000000000000000000000e48000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (18*i)) % 262144
    else if 738 ≤ i ∧ i < 762 then (0x6fc1ddf0037c21bf0b77c20df0c6fc0ddf0c37c11bf0977c10df052fc05df0237c09bf0577c28df016fc35df0137c25bf0077c24df056fc21df0537c35bf0477c34df036fc31df0337c2dbf0277c2cdf076fc29df0737c3dbf0677c3cdf1f6fc39df1f37c0bbf024fc22df06efc013f04b7c3bbf084fc32df1eefc113f01b7c02bf0c4fc26df0c3ec397b0c5ec10fb065ec117b083ec297b085ec00fb025ec017b >>> (54*(i-738))) % 18014398509481984
    else 0
  m + 262144*h
def vhE (B i : ℕ) := alternative B (bpa B i) (direction i)
def switch (i : ℕ) := vhE 343392 i && vhE 319872 i && vhE 275520 i
theorem switch.sound [bpB] {i : ℕ} (h : switch i=true) : vhE bpB.b i=true := by
  simp only [switch,Bool.and_eq_true] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  rcases bpB.bhC with e|e|e
  · rw [e]; exact ha
  · rw [e]; exact hb
  · rw [e]; exact hc
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
private theorem vj4(p n:ℕ)
  (u:hJ8 p switch=true)(v:hJ8 n (fun j=>switch (p+j))=true):
  hJ8 (p+n) switch=true:=by
 refine hJ9.mpr ?_
 intro j hj
 by_cases h:j<p
 · exact hJ9.mp u j h
 have hx:=hJ9.mp v (j-p) (by omega)
 rwa[show p+(j-p)=j by omega] at hx
private theorem vjC:hJ8 160 switch=true :=Kq
private theorem vjN:hJ8 320 switch=true:=vj4 160 160 vjC Kq
private theorem vjY:hJ8 480 switch=true:=vj4 320 160 vjN Kq
private theorem vj1:hJ8 640 switch=true:=vj4 480 160 vjY Kq
private theorem vj2:hJ8 800 switch=true:=vj4 640 160 vj1 Kq
private theorem vj3:hJ8 960 switch=true:=vj4 800 160 vj2 Kq
private theorem vjz:hJ8 1120 switch=true:=vj4 960 160 vj3 Kq
private theorem vjA:hJ8 1280 switch=true:=vj4 1120 160 vjz Kq
private theorem vjB:hJ8 1440 switch=true:=vj4 1280 160 vjA Kq
private theorem vjD:hJ8 1600 switch=true:=vj4 1440 160 vjB Kq
private theorem vjE:hJ8 1760 switch=true:=vj4 1600 160 vjD Kq
private theorem vjF:hJ8 1920 switch=true:=vj4 1760 160 vjE Kq
private theorem vjG:hJ8 2080 switch=true:=vj4 1920 160 vjF Kq
private theorem vjH:hJ8 2240 switch=true:=vj4 2080 160 vjG Kq
private theorem vjI:hJ8 2400 switch=true:=vj4 2240 160 vjH Kq
private theorem vjJ:hJ8 2560 switch=true:=vj4 2400 160 vjI Kq
private theorem vjK:hJ8 2720 switch=true:=vj4 2560 160 vjJ Kq
private theorem vjL:hJ8 2880 switch=true:=vj4 2720 160 vjK Kq
private theorem vjM:hJ8 3040 switch=true:=vj4 2880 160 vjL Kq
private theorem vjO:hJ8 3200 switch=true:=vj4 3040 160 vjM Kq
private theorem vjP:hJ8 3360 switch=true:=vj4 3200 160 vjO Kq
private theorem vjQ:hJ8 3520 switch=true:=vj4 3360 160 vjP Kq
private theorem vjR:hJ8 3680 switch=true:=vj4 3520 160 vjQ Kq
private theorem vjS:hJ8 3840 switch=true:=vj4 3680 160 vjR Kq
private theorem vjT:hJ8 4000 switch=true:=vj4 3840 160 vjS Kq
private theorem vjU:hJ8 4160 switch=true:=vj4 4000 160 vjT Kq
private theorem vjV:hJ8 4320 switch=true:=vj4 4160 160 vjU Kq
private theorem vjW:hJ8 4480 switch=true:=vj4 4320 160 vjV Kq
private theorem vjX:hJ8 4640 switch=true:=vj4 4480 160 vjW Kq
private theorem vjZ:hJ8 4800 switch=true:=vj4 4640 160 vjX Kq
private theorem vj0:hJ8 4873 switch=true:=vj4 4800 73 vjZ Kq
theorem pnD:hJ8 4873 switch=true:=vj0
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
private theorem vgb(p n:ℕ)
  (u:hJ8 p vgc=true)(v:hJ8 n (fun j=>vgc (p+j))=true):
  hJ8 (p+n) vgc=true:=by
 refine hJ9.mpr ?_
 intro j hj
 by_cases h:j<p
 · exact hJ9.mp u j h
 have hx:=hJ9.mp v (j-p) (by omega)
 rwa[show p+(j-p)=j by omega] at hx
private theorem vf8:hJ8 496 vgc=true :=Kq
private theorem vga:hJ8 992 vgc=true:=vgb 496 496 vf8 Kq
private theorem vf1:hJ8 1488 vgc=true:=vgb 992 496 vga Kq
private theorem vf2:hJ8 1984 vgc=true:=vgb 1488 496 vf1 Kq
private theorem vf3:hJ8 2480 vgc=true:=vgb 1984 496 vf2 Kq
private theorem vf4:hJ8 2976 vgc=true:=vgb 2480 496 vf3 Kq
private theorem vf5:hJ8 3472 vgc=true:=vgb 2976 496 vf4 Kq
private theorem vf6:hJ8 3968 vgc=true:=vgb 3472 496 vf5 Kq
private theorem vf7:hJ8 4464 vgc=true:=vgb 3968 496 vf6 Kq
private theorem vf9:hJ8 4960 vgc=true:=vgb 4464 496 vf7 Kq
theorem vf0:hJ8 4960 vgc=true:=vf9
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
/- Lift the three-tier integer check from a ticket or a coastal band to its
   actual physical coordinates. In a coastal band the first tag can decrease
   when the second increases, so the ticket's x-coordinate is not a bound. -/
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open baw baw.baA baw.avW abk.Geometry Module Finset
open ahk.Geo ahk.Geo.ahm ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
open ahk.Certificate
variable{P:Ideal R}{F:R}{C G M B j x y a b:ℕ}{net:Net Ω (Fin 5)}
variable{E t:ℚ}{tab:aeP (Dual.val M)}{r:atH}
variable[bpB]
theorem dQH.vhx
  (h:dQH B j (bbh F) (bbi F) (bbf F) (bbg F) t)
  (q:ahk.Geo.ahm.Sea.gcS.bax net C P F t)(he:eligible j=true):kRo P:=by
 obtain⟨H,hH⟩:=q.graph
 exact⟨q.hp,F,H,1,q.plane,hH,q.pos,(h.matchAxis he).1⟩
theorem joint.dHd(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:ahk.Geo.ahm.Sea.gcS.bax net C P F t)
  (hx:x≤bbh F)(hy:y≤bbi F)(ha:a≤bbf F)(hb:b≤bbg F)
  (hj:joint (word j) x y a b=true)(hp:vhw j=true→ bbh F=4∧bbi F=2):
  dQH bpB.b j (bbh F) (bbi F) (bbf F) (bbg F) t:=by
 obtain⟨he,ht,hr,hf,hu⟩:=joint.sound hj
 refine⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num)).trans
  (t7H ss hM h hx hy ha hb),fun q=>⟨(he q).1.trans hx,(he q).2.trans hy⟩,
  fun q=>(hr q).trans (Nat.mul_le_mul_left _ ha),?_,hu,hp⟩
 intro q
 unfold afq at hf ⊢
 exact(hf q).trans (by gcongr)
theorem vhv(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:ahk.Geo.ahm.Sea.gcS.bax net C P F t)(ok:vhu j r=true)
  (hc:r.covers (bbh F) (bbi F) (bbf F) (bbg F)):
  dQH bpB.b j (bbh F) (bbi F) (bbf F) (bbg F) t:=by
 obtain⟨hk,hw,ex,ey,ea,eb,hp⟩:=of_decide_eq_true ok
 obtain⟨hx,hy,ha,_,hb,_⟩:=hc
 refine joint.dHd ss hM h hx.ge hy.ge ha hb ?_ (fun q=>⟨hx.trans (hp q).1,hy.trans (hp q).2⟩)
 have ht:=hJ9.mp vf0 _ hk
 unfold vgc at ht
 dsimp only at ht
 rw[hw,ex,ey,ea,eb] at ht
 exact ht
theorem vgN(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:ahk.Geo.ahm.Sea.gcS.bax net C P F t)(ok:vgM j r=true)
  (hw:r.x+2*r.y≤bbh F+2*bbi F)(hy:r.y≤bbi F)
  (ha:r.al≤bbf F)(hb:r.bl≤bbg F):
  dQH bpB.b j (bbh F) (bbi F) (bbf F) (bbg F) t:=by
 simp only[vgM,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain⟨⟨h₁,h₂,hp⟩,hs⟩:=ok
 let u:=min 14 (bbi F)
 have hy₁:=h.pos
 have hxy:=h.xy
 have hr:r.y≤u:=le_min h₁ hy
 have hx:max u (r.x+2*r.y-2*u)≤bbh F:=by dsimp[u];omega
 have hz:=hJ9.mp hs (u-1) (by dsimp[u];omega)
 simp only[show u-1+1=u by dsimp[u];omega,not_lt_of_ge hr,decide_false,Bool.false_or] at hz
 exact joint.dHd ss hM h hx (min_le_right ..) ha hb hz
  (fun q=>(Bool.false_ne_true (hp.symm.trans q)).elim)
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
/- The three coastal cases are horizontal bins, complete degree bands,
   and the exterior band. The last admits arbitrary larger total weight
   and always has a zero strip coefficient. -/
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open baw baw.baA baw.avW abk.Geometry Module Finset
open ahk.Geo ahk.Geo.ahm ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
open ahk.Certificate ahk.Dual
def vgL(n j B:ℕ):Prop:=(aay B j).z=0∨n<27∧n+2≤(aay B j).tick
instance (n j B:ℕ):Decidable (vgL n j B):=by unfold vgL;infer_instance
def vgO(B:ℕ)(r:atH)(n m:ℕ):=
 traverse (fun i=>test (aay B i) r B && vgM i r && decide (vgL n i B))
  17 (nVC 7) m
variable{P:Ideal R}{F:R}{C G M n m:ℕ}{net:Net Ω (Fin 5)}
variable{E t N:ℚ}{tab:aeP (Dual.val M)}{r:atH}
variable[bpB]
theorem n8T(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:ahk.Geo.ahm.Sea.gcS.bax net C P F t)
  (hc:vgO bpB.b r n m=true)
  (he:n≤bbh F+2*bbi F)(hu:n<27→ bbh F+2*bbi F≤n)
  (hlo:18≤n)(hr:r.x+2*r.y=n)(hl:6≤r.x)(hy:r.y≤bbi F)
  (ha:r.al≤bbf F)(hb:r.bl≤bbg F)(hn:N≤val r.rate):
  anK bpB.b (bbh F) (bbi F) (bbf F) (bbg F) N t:=by
 obtain⟨i,hp,ht⟩:=oaL bpB.b hc
 simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨hb₀,hs⟩,hedge⟩:=ht
 have b:=(test.sound (by have hu:=bpB.range;omega) hb₀).1
 have hw:=hr.le.trans he
 have hxy:=h.xy
 refine⟨7,i,by decide,by decide,hp,b.bld ?_ ?_ ha hb hn ?_,vgN ss hM h hs hw hy ha hb⟩
 · rw[b.cls]
   have hx:6≤bbh F∨2≤bbi F:=by omega
   simp only[family,hl,or_true,if_true,if_pos hx.symm]
 · rw[n9N,n9N]
   apply div_le_div_of_nonneg_right _ (by norm_num)
   exact_mod_cast (show n99 r.x r.y≤n99 (bbh F) (bbi F) by unfold n99;omega)
 rcases hedge with h₀|⟨hl₀,hh⟩
 · exact .inl h₀
 refine .inr (.inr ?_)
 apply le_trans _ (Nat.cast_le.mpr hh)
 rw[n9N]
 have hv:n99 (bbh F) (bbi F)≤(n+1)*28896:=by unfold n99;have:=hu hl₀;omega
 have hh₀:=Nat.cast_le (α:=ℚ) |>.mpr hv
 norm_num[θ]
 push_cast at hh₀
 linarith only[hh₀]
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open baw baw.baA baw.avW abk.Geometry Module Finset
open ahk.Geo ahk.Geo.ahm ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
open ahk.Certificate ahk.Dual
variable{P:Ideal R}{F:R}{C G M:ℕ}{net:Net Ω (Fin 5)}
variable{E t N:ℚ}{tab:aeP (Dual.val M)}
variable[bpB]
private def viz(B:ℕ):atH:=⟨17,1,1,1,7,15,vhD B 18830652452 19152712990 20754987182⟩
private theorem vh3:vgO bpB.b (viz bpB.b) 19 6505=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viO(B:ℕ):atH:=⟨20,1,1,1,13,13,26500000000⟩
private theorem vij:vgO bpB.b (viO bpB.b) 22 6168=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viN(B:ℕ):atH:=⟨20,1,1,1,7,12,vhD B 23473856331 23879653632 26500000000⟩
private theorem vii:vgO bpB.b (viN bpB.b) 22 5539=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viE(B:ℕ):atH:=⟨18,1,1,1,9,20,vhD B 21286208046 21648815928 23452569720⟩
private theorem vh8:vgO bpB.b (viE bpB.b) 20 7273=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viF(B:ℕ):atH:=⟨18,1,1,1,21,39,vhD B 24662046659 25079254532 26500000000⟩
private theorem vh9:vgO bpB.b (viF bpB.b) 20 7785=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viJ(B:ℕ):atH:=⟨19,1,1,1,8,16,vhD B 23602279494 24008225092 26500000000⟩
private theorem vie:vgO bpB.b (viJ bpB.b) 21 6195=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viB(B:ℕ):atH:=⟨17,1,1,1,31,48,vhD B 24858439119 26500000000 26500000000⟩
private theorem vh5:vgO bpB.b (viB bpB.b) 19 4969=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viA(B:ℕ):atH:=⟨17,1,1,1,16,30,vhD B 24041545999 24451677157 26500000000⟩
private theorem vh4:vgO bpB.b (viA bpB.b) 19 5481=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viG(B:ℕ):atH:=⟨18,1,1,1,40,40,26500000000⟩
private theorem vib:vgO bpB.b (viG bpB.b) 20 4632=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viK(B:ℕ):atH:=⟨19,1,1,1,17,17,26500000000⟩
private theorem vif:vgO bpB.b (viK bpB.b) 21 5144=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viC(B:ℕ):atH:=⟨17,1,1,1,49,49,26500000000⟩
private theorem vh6:vgO bpB.b (viC bpB.b) 19 4120=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def vir(B:ℕ):atH:=⟨6,6,1,1,1,12,vhD B 17205257824 17500169754 18967631593⟩
private theorem vhW:vgO bpB.b (vir bpB.b) 18 8123=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def vit(B:ℕ):atH:=⟨6,6,1,1,13,24,vhD B 19839316634 20176375641 21852486482⟩
private theorem vhX:vgO bpB.b (vit bpB.b) 18 3315=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viu(B:ℕ):atH:=⟨6,6,1,1,25,32,vhD B 22002941230 22355486212 24100872285⟩
private theorem vhY:vgO bpB.b (viu bpB.b) 18 7923=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viv(B:ℕ):atH:=⟨6,6,1,1,33,46,vhD B 24368922979 24783172793 26500000000⟩
private theorem vhZ:vgO bpB.b (viv bpB.b) 18 4083=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viw(B:ℕ):atH:=⟨6,6,1,1,47,60,26500000000⟩
private theorem vh0:vgO bpB.b (viw bpB.b) 18 1715=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def vix(B:ℕ):atH:=⟨6,6,1,1,61,61,26500000000⟩
private theorem vh1:vgO bpB.b (vix bpB.b) 18 1577=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viy(B:ℕ):atH:=⟨17,1,1,1,1,6,vhD B 16386793386 16669792962 18078437076⟩
private theorem vh2:vgO bpB.b (viy bpB.b) 19 361=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viD(B:ℕ):atH:=⟨18,1,1,1,1,8,vhD B 17757988867 18064333315 19589319115⟩
private theorem vh7:vgO bpB.b (viD bpB.b) 20 713=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viH(B:ℕ):atH:=⟨19,1,9301,9301,1,1,26500000000⟩
private theorem vic:vgO bpB.b (viH bpB.b) 21 99=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def vil(B:ℕ):atH:=⟨21,1,1,1,1,1,26500000000⟩
private theorem vhS:vgO bpB.b (vil bpB.b) 23 4195=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viI(B:ℕ):atH:=⟨19,1,1,1,1,7,vhD B 20378312271 20732324457 22495026355⟩
private theorem vid:vgO bpB.b (viI bpB.b) 21 51=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viL(B:ℕ):atH:=⟨20,1,9301,9301,1,1,26500000000⟩
private theorem vig:vgO bpB.b (viL bpB.b) 22 2547=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def vio(B:ℕ):atH:=⟨22,1,1,1,1,1,26500000000⟩
private theorem vhT:vgO bpB.b (vio bpB.b) 24 6643=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viM(B:ℕ):atH:=⟨20,1,1,1,1,6,vhD B 20986957611 21352939680 23174500638⟩
private theorem vih:vgO bpB.b (viM bpB.b) 22 3747=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def vip(B:ℕ):atH:=⟨23,1,1,1,1,1,26500000000⟩
private theorem vhU:vgO bpB.b (vip bpB.b) 25 577=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viq(B:ℕ):atH:=⟨24,1,1,1,1,1,26500000000⟩
private theorem vhV:vgO bpB.b (viq bpB.b) 26 8=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
private def viP(B:ℕ):atH:=⟨25,1,1,1,1,1,26500000000⟩
private theorem vik:vgO bpB.b (viP bpB.b) 27 0=true:=by
 rcases bpB.bhC with e|e|e<;>rw[e]<;>decide+kernel
theorem oay(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:ahk.Geo.ahm.Sea.gcS.bax net C P F t)
  (ha:1≤bbf F)(hb:1≤bbg F)(hn:N≤265)
  (hout:¬(bbh F+2*bbi F≤18∧bbi F≤5))
  (hc:nf8 bpB.b (bbh F) (bbi F) (bbf F) (bbg F) N):
  anK bpB.b (bbh F) (bbi F) (bbf F) (bbg F) N t:=by
 have hy:=h.pos
 have hx:=h.xy
 have fyA:N≤val 26500000000:=hn.trans (by norm_num[ahk.Dual.val,rat,unit])
 by_cases ht18:bbh F+2*bbi F≤18
 · have he:bbh F+2*bbi F=18:=by omega
   by_cases c12:bbg F≤12
   · have kp:bbg F≤nfG 18:=by change bbg F≤46;omega
     have aKV:=hc 18 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 17205257824 17500169754 18967631593):=by simpa[nge,c12] using aKV
     exact n8T ss hM h vhW (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 6≤bbi F by omega)
       (show 1≤bbf F by omega) (show 1≤bbg F by omega) hN
   by_cases c24:bbg F≤24
   · have kp:bbg F≤nfG 18:=by change bbg F≤46;omega
     have aKV:=hc 18 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 19839316634 20176375641 21852486482):=by simpa[nge,c12,c24] using aKV
     exact n8T ss hM h vhX (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 6≤bbi F by omega)
       (show 1≤bbf F by omega) (show 13≤bbg F by omega) hN
   by_cases c32:bbg F≤32
   · have kp:bbg F≤nfG 18:=by change bbg F≤46;omega
     have aKV:=hc 18 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 22002941230 22355486212 24100872285):=by simpa[nge,c12,c24,c32] using aKV
     exact n8T ss hM h vhY (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 6≤bbi F by omega)
       (show 1≤bbf F by omega) (show 25≤bbg F by omega) hN
   by_cases c46:bbg F≤46
   · have kp:bbg F≤nfG 18:=by change bbg F≤46;omega
     have aKV:=hc 18 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 24368922979 24783172793 26500000000):=by simpa[nge,c12,c24,c32,c46] using aKV
     exact n8T ss hM h vhZ (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 6≤bbi F by omega)
       (show 1≤bbf F by omega) (show 33≤bbg F by omega) hN
   by_cases c60:bbg F≤60
   · exact n8T ss hM h vh0 (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 6≤bbi F by omega)
       (show 1≤bbf F by omega) (show 47≤bbg F by omega) fyA
   exact n8T ss hM h vh1 (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 6≤bbi F by omega)
      (show 1≤bbf F by omega) (show 61≤bbg F by omega) fyA
 by_cases ht19:bbh F+2*bbi F≤19
 · have he:bbh F+2*bbi F=19:=by omega
   by_cases c6:bbg F≤6
   · have kp:bbg F≤nfG 19:=by change bbg F≤48;omega
     have aKV:=hc 19 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 16386793386 16669792962 18078437076):=by simpa[nge,c6] using aKV
     exact n8T ss hM h vh2 (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 1≤bbg F by omega) hN
   by_cases c15:bbg F≤15
   · have kp:bbg F≤nfG 19:=by change bbg F≤48;omega
     have aKV:=hc 19 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 18830652452 19152712990 20754987182):=by simpa[nge,c6,c15] using aKV
     exact n8T ss hM h vh3 (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 7≤bbg F by omega) hN
   by_cases c30:bbg F≤30
   · have kp:bbg F≤nfG 19:=by change bbg F≤48;omega
     have aKV:=hc 19 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 24041545999 24451677157 26500000000):=by simpa[nge,c6,c15,c30] using aKV
     exact n8T ss hM h vh4 (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 16≤bbg F by omega) hN
   by_cases c48:bbg F≤48
   · have kp:bbg F≤nfG 19:=by change bbg F≤48;omega
     have aKV:=hc 19 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 24858439119 26500000000 26500000000):=by simpa[nge,c6,c15,c30,c48] using aKV
     exact n8T ss hM h vh5 (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 31≤bbg F by omega) hN
   exact n8T ss hM h vh6 (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
      (show 1≤bbf F by omega) (show 49≤bbg F by omega) fyA
 by_cases ht20:bbh F+2*bbi F≤20
 · have he:bbh F+2*bbi F=20:=by omega
   by_cases c8:bbg F≤8
   · have kp:bbg F≤nfG 20:=by change bbg F≤39;omega
     have aKV:=hc 20 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 17757988867 18064333315 19589319115):=by simpa[nge,c8] using aKV
     exact n8T ss hM h vh7 (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 1≤bbg F by omega) hN
   by_cases c20:bbg F≤20
   · have kp:bbg F≤nfG 20:=by change bbg F≤39;omega
     have aKV:=hc 20 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 21286208046 21648815928 23452569720):=by simpa[nge,c8,c20] using aKV
     exact n8T ss hM h vh8 (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 9≤bbg F by omega) hN
   by_cases c39:bbg F≤39
   · have kp:bbg F≤nfG 20:=by change bbg F≤39;omega
     have aKV:=hc 20 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 24662046659 25079254532 26500000000):=by simpa[nge,c8,c20,c39] using aKV
     exact n8T ss hM h vh9 (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 21≤bbg F by omega) hN
   exact n8T ss hM h vib (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
      (show 1≤bbf F by omega) (show 40≤bbg F by omega) fyA
 by_cases ht21:bbh F+2*bbi F≤21
 · have he:bbh F+2*bbi F=21:=by omega
   by_cases hh:9301≤bbf F
   · exact n8T ss hM h vic (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 9301≤bbf F by omega) (show 1≤bbg F by omega) fyA
   by_cases c7:bbg F≤7
   · have kp:bbg F≤nfG 21:=by change bbg F≤16;omega
     have aKV:=hc 21 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 20378312271 20732324457 22495026355):=by simpa[nge,c7] using aKV
     exact n8T ss hM h vid (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 1≤bbg F by omega) hN
   by_cases c16:bbg F≤16
   · have kp:bbg F≤nfG 21:=by change bbg F≤16;omega
     have aKV:=hc 21 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 23602279494 24008225092 26500000000):=by simpa[nge,c7,c16] using aKV
     exact n8T ss hM h vie (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 8≤bbg F by omega) hN
   exact n8T ss hM h vif (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
      (show 1≤bbf F by omega) (show 17≤bbg F by omega) fyA
 by_cases ht22:bbh F+2*bbi F≤22
 · have he:bbh F+2*bbi F=22:=by omega
   by_cases hh:9301≤bbf F
   · exact n8T ss hM h vig (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 9301≤bbf F by omega) (show 1≤bbg F by omega) fyA
   by_cases c6:bbg F≤6
   · have kp:bbg F≤nfG 22:=by change bbg F≤12;omega
     have aKV:=hc 22 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 20986957611 21352939680 23174500638):=by simpa[nge,c6] using aKV
     exact n8T ss hM h vih (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 1≤bbg F by omega) hN
   by_cases c12:bbg F≤12
   · have kp:bbg F≤nfG 22:=by change bbg F≤12;omega
     have aKV:=hc 22 he Dp Dp (by omega) kp (by omega)
     have hN:N≤val (vhD bpB.b 23473856331 23879653632 26500000000):=by simpa[nge,c6,c12] using aKV
     exact n8T ss hM h vii (by omega) (by omega)
       Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
       (show 1≤bbf F by omega) (show 7≤bbg F by omega) hN
   exact n8T ss hM h vij (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
      (show 1≤bbf F by omega) (show 13≤bbg F by omega) fyA
 by_cases ht23:bbh F+2*bbi F≤23
 · exact n8T ss hM h vhS (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
      (show 1≤bbf F by omega) (show 1≤bbg F by omega) fyA
 by_cases ht24:bbh F+2*bbi F≤24
 · exact n8T ss hM h vhT (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
      (show 1≤bbf F by omega) (show 1≤bbg F by omega) fyA
 by_cases ht25:bbh F+2*bbi F≤25
 · exact n8T ss hM h vhU (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
      (show 1≤bbf F by omega) (show 1≤bbg F by omega) fyA
 by_cases ht26:bbh F+2*bbi F≤26
 · exact n8T ss hM h vhV (by omega) (by omega)
      Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
      (show 1≤bbf F by omega) (show 1≤bbg F by omega) fyA
 exact n8T ss hM h vik (by omega) (by omega)
     Dp (by rfl) (of_decide_eq_true rfl) (show 1≤bbi F by omega)
     (show 1≤bbf F by omega) (show 1≤bbg F by omega) fyA
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
/- These three discounts use only the live near input, a primitive
   representative of the current graph and the upper degree bounds.
   The live lower alternative is retained in the shared Quartz input. -/
noncomputable section
namespace ahk.Certificate.a9e.Section.gin
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
theorem vgR(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤30000)(hb:1≤bbg F)(hx:bbh F≤4)(hy:bbi F=1)
  (b:ℕ)(hb':bbg F≤b):Γ.card≤392000*(2130706433*b+30100):=by
 obtain⟨G,l⟩:=Slope.h5B v.lift v.dS9 p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.h5x
 exact u.quartic q.subset l.dZ7 (l.width.trans_le hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.symm ▸ hb) (l.second.trans_le hb') l.afs
theorem vgT(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤11000)(hx:bbh F=4)(hy:bbi F=2)
  (b:ℕ)(hb:bbg F≤b):Γ.card≤100000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨G,l⟩:=Slope.h5B v.lift v.dS9 p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.h5x
 exact a6I.a6H.a6L.oA0 u q.subset l.dZ7 (l.width.trans hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.trans_le hb) l.afs
theorem vgV(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤11000)(hx:bbh F=5)(hy:bbi F=2)
  (b:ℕ)(hb:bbg F≤b):Γ.card≤1800000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨G,l⟩:=Slope.h5B v.lift v.dS9 p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.h5x
 exact a6I.a6H.a6L.a8B u q.subset l.dZ7 (l.width.trans hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.trans_le hb) l.afs
theorem vgX{N:ℚ}{k n:ℕ}(h:N*aae.scale≤k)(hu:k≤n):
  N≤Dual.val ((n+9999999)/10000000):=by
 have hv:n≤(n+9999999)/10000000*10000000:=by
  have hdiv:=Nat.div_add_mod (n+9999999) 10000000
  have hmod:=Nat.mod_lt (n+9999999) (by decide:0<10000000)
  rw[Nat.mul_comm]
  omega
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr (hu.trans hv)
 norm_num[aae.scale,Dual.val,Dual.unit,rat] at h ht ⊢
 linarith only[h,ht]
theorem vgS(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤30000)(hb:1≤bbg F)(hx:bbh F≤4)(hy:bbi F=1)
  (b:ℕ)(hb':bbg F≤b):
  r.N≤Dual.val ((392000*(2130706433*b+30100)+9999999)/10000000):=
 vgX q.count (q.vgR p v ha hb hx hy b hb')
theorem vgU(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤11000)(hx:bbh F=4)(hy:bbi F=2)
  (b:ℕ)(hb':bbg F≤b):
  r.N≤Dual.val ((100000*(2130706433*b+4011010)+826400000000000+9999999)/10000000):=
 vgX q.count (q.vgT p v ha hx hy b hb')
theorem vgW(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤11000)(hx:bbh F=5)(hy:bbi F=2)
  (b:ℕ)(hb':bbg F≤b):
  r.N≤Dual.val ((1800000*(2130706433*b+4011010)+826400000000000+9999999)/10000000):=
 vgX q.count (q.vgV p v ha hx hy b hb')
end ahk.Certificate.a9e.Section.gin
end
end
section
/- The local discounts are proved on actual coordinates.  The checked
   subdivision supplies the upper endpoints for rounding the first three
   cases. The 682 charge applies outright on its entire rectangle. -/
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Dual
def gim(a b:ℕ)(N:ℚ):Prop:=
 (a≤80→ b≤24→N≤val 6820000000) ∧
 (a≤900→25≤b→ b≤57→N≤val 6800000000) ∧
 (a≤900→58≤b→ b≤80→N≤val 5400000000) ∧
 (a≤900→81≤b→ b≤100→N≤val 5600000000)
end ahk.Certificate.a9e.a9c.aAy.fE4
namespace ahk.Certificate.a9e.Section.gin
open baw baw.baA baw.avW abk.Geometry Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open ahk.Certificate.a9e.a9c.aAy.fE4
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}{B j:ℕ}
theorem vhC(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤11000)(hb:1≤bbg F)
  (base:r.N≤val (bpa B j).rate)
  (h51:bbh F=5→ bbi F=1→ gim (bbf F) (bbg F) r.N)
  (h61:bbh F=6→ bbi F=1→ bbf F≤80→ bbg F≤24→ r.N≤val 7600000000)
  (h71:bbh F=7→ bbi F=1→ bbf F≤80→ bbg F≤24→ r.N≤val 7000000000)
  (h81:bbh F=8→ bbi F=1→ bbf F≤80→ bbg F≤38→ r.N≤val 7500000000):
  vhB B j (bbh F) (bbi F) (bbf F) (bbg F) r.N:=by
 intro u hc hu
 obtain⟨hx,hy,_,ha',hb₀,hb'⟩:=hc
 have init:r.N≤val u.rate:=by rw[hu];exact base
 have cheap {n:ℕ} (cost:r.N≤val n):r.N≤val (min u.rate n):=by
  rw[val_min]
  exact le_min init cost
 unfold aAy.fE4.aqm
 split
 · rename_i h
   exact cheap (q.vgS p v (ha.trans (by decide)) hb (hx.trans h.1).le (hy.trans h.2) u.bh hb')
 split
 · rename_i h
   exact cheap (q.vgU p v ha (hx.trans h.1) (hy.trans h.2) u.bh hb')
 split
 · rename_i h
   exact cheap (q.vgW p v ha (hx.trans h.1) (hy.trans h.2) u.bh hb')
 split
 · rename_i h
   obtain⟨x,y,a,b⟩:=h
   exact cheap (h61 (hx.trans x) (hy.trans y) (ha'.trans a) (hb'.trans b))
 split
 · rename_i h
   obtain⟨x,y,a,b⟩:=h
   exact cheap (h71 (hx.trans x) (hy.trans y) (ha'.trans a) (hb'.trans b))
 split
 · rename_i h
   obtain⟨x,y,a,b⟩:=h
   exact cheap (h81 (hx.trans x) (hy.trans y) (ha'.trans a) (hb'.trans b))
 split
 · rename_i h
   obtain⟨x,y,a,b⟩:=h
   exact(h51 (hx.trans x) (hy.trans y)).1 (ha'.trans a) (hb'.trans b)
 split
 · rename_i h
   obtain⟨x,y,a,l,b⟩:=h
   exact cheap ((h51 (hx.trans x) (hy.trans y)).2.1 (ha'.trans a) (l.trans hb₀) (hb'.trans b))
 split
 · rename_i h
   obtain⟨x,y,a,l,b⟩:=h
   exact cheap ((h51 (hx.trans x) (hy.trans y)).2.2.1 (ha'.trans a) (l.trans hb₀) (hb'.trans b))
 split
 · rename_i h
   obtain⟨x,y,a,l,b⟩:=h
   exact cheap ((h51 (hx.trans x) (hy.trans y)).2.2.2 (ha'.trans a) (l.trans hb₀) (hb'.trans b))
 exact init
end ahk.Certificate.a9e.Section.gin
end
end
section
/- Transport the 4,873 unsplit tickets to their winning terminal nodes.
   The physical charge is always applied to the subinterval containing the
   actual values, including the two- and four-way boundaries. -/
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open baw baw.baA baw.avW abk.Geometry Module Finset
open ahk.Geo ahk.Geo.ahm ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
open ahk.Certificate ahk.Dual
variable{P:Ideal R}{F:R}{C G M j m:ℕ}{net:Net Ω (Fin 5)}
variable{E t N:ℚ}{tab:aeP (Dual.val M)}{r:atH}
variable[bpB]
theorem pnC(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:ahk.Geo.ahm.Sea.gcS.bax net C P F t)
  (hu:pnB bpB.b r m=true)(hc:r.covers (bbh F) (bbi F) (bbf F) (bbg F))
  (hn:N≤val (aqm r)):
  anK bpB.b (bbh F) (bbi F) (bbf F) (bbg F) N t:=by
 obtain⟨i,hp,ht⟩:=oaL bpB.b hu
 obtain⟨hb,hl⟩:=Bool.and_eq_true_iff.mp ht
 obtain⟨u,he⟩:=test.sound (by have hw:=bpB.range;omega) hb
 have hf:=hc.cls he
 have aKV:=vhv ss hM h hl hc
 obtain⟨hx,hy,ha,_,hk,_⟩:=hc
 refine⟨4+m%4,i,by omega,by omega,hp,?_,aKV⟩
 refine u.bld ?_ ?_ ha hk hn (.inr (.inl ?_))
 · exact u.cls.trans hf.symm
 · rw[hx,hy]
 · rw[hx,hy]
variable{x y a b:ℕ}
theorem pmT(h:alternative bpB.b r m=true)(hc:r.covers x y a b):
  ∃t:atH, ∃v:ℕ,pnB bpB.b t v=true∧t.covers x y a b∧t.rate=r.rate:=by
 obtain⟨hx,hy,ha,ha',hb,hb'⟩:=hc
 unfold alternative at h
 split at h
 · rename_i p
   obtain⟨_,_,hl,hu⟩:=p
   obtain⟨c,d⟩:=Bool.and_eq_true_iff.mp h
   by_cases u:b≤80
   · exact⟨_,_,c,⟨hx,hy,ha,ha',hb,u⟩,rfl⟩
   exact⟨_,_,d,⟨hx,hy,ha,ha',show 81≤b by omega,hb'⟩,rfl⟩
 split at h
 · simp only[Bool.and_eq_true] at h
   by_cases u:a≤900
   · exact⟨_,_,h.1.1.1,⟨hx,hy,ha,u,hb,hb'⟩,rfl⟩
   by_cases v:a≤3000
   · exact⟨_,_,h.1.1.2,⟨hx,hy,show 901≤a by omega,v,hb,hb'⟩,rfl⟩
   by_cases w:a≤6000
   · exact⟨_,_,h.1.2,⟨hx,hy,show 3001≤a by omega,w,hb,hb'⟩,rfl⟩
   exact⟨_,_,h.2,⟨hx,hy,show 6001≤a by omega,ha',hb,hb'⟩,rfl⟩
 exact⟨_,_,h,⟨hx,hy,ha,ha',hb,hb'⟩,rfl⟩
theorem transport(ss:hEY net G C E tab)(hM:11168834≤M)
  (h:ahk.Geo.ahm.Sea.gcS.bax net C P F t)
  (hj:j<Port.nZV.dQN.size)
  (hc:(bpa bpB.b j).covers (bbh F) (bbi F) (bbf F) (bbg F))
  (cost:vhB bpB.b j (bbh F) (bbi F) (bbf F) (bbg F) N):
  anK bpB.b (bbh F) (bbi F) (bbf F) (bbg F) N t:=by
 have u:alternative bpB.b (bpa bpB.b j) (direction j)=true:=switch.sound (hJ9.mp pnD j hj)
 obtain⟨r,m,hp,hr,hq⟩:=pmT u hc
 exact pnC ss hM h hp hr (cost _ hr hq)
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
/- A covered axis from the current chord. The physical charge is taken at
   the actual pair of degrees, before applying a ticket subdivision. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Geo ahk.Geo.ahm ahk.Dual
structure vgd(B:ℕ):Prop where
 natural:∀j<4873,nfF B j
 vgO:∀n y k,18≤n→n≤22→1≤y→3*y≤n →
   (n=18→y=6)→0<k→k≤nfG n→nfE B n y k
 hDX:kUp.Uniform.dQA.Row 1097 1144 0 0 700 1 80 1 24
 eight:kWn.Uniform.dQA.Row 1097 1144 0 0 750 1 80 1 38
theorem coverage{B x y a b:ℕ}(ok:ahm.boa x y a b):
  ∃i<Port.nZV.dQN.size,(bpa B i).covers x y a b:=by
 have h:=Port.oA2
 simp only[Port.Panel.ok,Bool.and_eq_true] at h
 obtain⟨i,hi,hc⟩:=a9d.cover h.1.1 ok
 exact⟨i,hi,hc⟩
end ahk.Certificate.a9e.a9c.aAy.fE4
namespace ahk.Certificate.a9e.Section.gin
open baw baw.baA baw.avW abk.Geometry Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
variable{P:Ideal R}{F:R}{z:Entry}
variable{g f:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
variable{r:I→K}{B V:Polynomial K}{a:ℕ}
variable{C G M:ℕ}{net:Net Ω (Fin 5)}{E:ℚ}{tab:aeP (Dual.val M)}
variable[bpB]
theorem vgB(q:gin g w t Γ h P z)(ags:vgd bpB.b)
  (ss:hEY net G C E tab)(hM:11168834≤M)(axis:ahk.Geo.ahm.Sea.gcS.bax net C P F z.t)
  (p:baC P F 1)(v:bay P F H)(lt:dQI P)
  (hy:1≤bbi F)(hx:bbi F≤2→4≤bbh F)
  (ha:bbf F≤11000)(hb:bbg F≤2000)
  (hN:0≤z.N)(hn:z.N≤265)
  (c:Chord r g t B V f a w)(agree:∀u∈t,178276≤(marks r (g u)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144)
  (hroot:kRp.kRy (kRp.kRz bpB.b) ≤
   baw.Lift.d3g.d3i B)
  (h51:bbh F=5→ bbi F=1→ gim (bbf F) (bbg F) z.N)
  (h61:bbh F=6→ bbi F=1→ bbf F≤80→ bbg F≤24→z.N≤val 7600000000)
  (h₃:3≤bbi F→0<ngn (bbh F) (bbi F) →
   Γ.card≤ngl 1097 (bbh F) (bbi F) (bbg F)):
  anK bpB.b (bbh F) (bbi F) (bbf F) (bbg F) z.N z.t:=by
 have site:=kRp.site (kRp.kRz bpB.b) c agree hl hu hroot
 obtain⟨ha₀,hb₀⟩:=ahm.gir p v lt hy
 by_cases narrow:bbh F+2*bbi F≤18∧bbi F≤5
 · have ok:ahm.boa (bbh F) (bbi F) (bbf F) (bbg F):=by
    refine⟨?_,narrow.1,hy,narrow.2,ha₀,ha,hb₀,hb⟩
    unfold n9O
    split
    · exact hx ‹_›
    exact p.xy
   obtain⟨j,hj,cov⟩:=coverage (B:=bpB.b) ok
   have base:=ngk (ags.natural j hj) site (by omega) hu q.subset q.cover
    p v lt cov hN hn q.count (fun x y=>q.vgR p v (ha.trans (by decide)) hb₀ x.le y _ le_rfl) h₃
   have cost:=q.vhC (B:=bpB.b) (j:=j) p v ha hb₀ base h51 h61
    (q.kWG ags.hDX p v lt c agree hl hu ha₀ hb₀)
    (q.kWH ags.eight p v lt c agree hl hu ha₀ hb₀)
   exact transport ss hM axis hj cov cost
 exact oay ss hM axis ha₀ hb₀ hn narrow
  (ngi ags.vgO site (by omega) hu q.subset q.cover p v lt hy ha₀ ha hb₀ hN hn q.count)
end ahk.Certificate.a9e.Section.gin
end
end
section
/- Transfer the registered mixed degrees to the three lower bounds on the
   axis bid. The fifth charge and the grade refer to the same prime. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open baw baw.baA baw.avW abk.Geometry Module
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual ahk.Geo.ahm
open ahk.Certificate.a9e.Section
open scoped Classical
variable[bpB]
variable{P:Ideal R}{F:R}{H:Raw}{d:ℕ}{z:Entry}{E:ℚ}
variable{C:ℕ}{net:Net Ω (Fin 5)}{i:Bin}{ayn:Finset (Ideal R)}
variable{row:Ideal R→Entry}{isA:Ideal R→Bool}
variable{u s:Certificate.Interval.gio E}
theorem vhz(reg:kRT net C E i ayn isA row)(hp:P∈ayn)
  (hax:isA P=true)(p:baC P F d):Parent P true:=by
 have hn:P≠ ⊥ := by
  intro e
  have hf:=p.mem
  rw[e] at hf
  exact p.prime.ne_zero hf
 simpa only[hax] using reg.parent P hp hn
theorem grade(t:kRb u s)(v:bay P F H)
  (p:baC P F d)(hv:dim (ggH P)=3)
  (lt:dQI P)(hy:1≤bbi F)(hx:bbi F≤2→4≤bbh F)
  (extra:Bool):
  kRU u P (ahm.family (bbh F) (bbi F) (bbg F)) extra:=by
 obtain⟨_,hb⟩:=gir p v lt hy
 refine⟨?_,fun _=>Weak.nUM.vbQ p v hv hy
  (Weak.vcN t.base t.gbT.1.1),fun _=>Or.inr (ndK.of_graph u p v hv hy (by omega))⟩
 unfold ahm.family
 split
 · exact Or.inl (p.full (by omega))
 split
 · exact Or.inl ⟨F,d,p,hy,by omega,hb⟩
 split
 · exact Or.inr ⟨rfl,F,d,p,hy,Or.inl ⟨by omega,by omega⟩⟩
 exact Or.inl trivial
abbrev kRw[bpB]:ℚ:=(eta bpB.b:ℚ)/1000
structure aKn(P:Ideal R) (z:Entry):Prop where
 parent:Parent P true
 jet:z.G=kRw*a7k P
 front:z.H=kRw*(a7k P/2+hDJ P/(4*((bpB.b:ℚ)/88024)))
 back:z.J=kRw*(a7k P/2+ggq P/(4*(4000000/88024)))
theorem ajs(reg:kRT net C E i ayn isA row)(hp:P∈ayn)
  (hax:isA P=true)(p:baC P F d)(he:E=kRw):
  aKn P (row P):=by
 have hn:P≠ ⊥ := by
  intro e
  have hf:=p.mem
  rw[e] at hf
  exact p.prime.ne_zero hf
 refine⟨vhz reg hp hax p,?_,?_,?_⟩
 · rw[reg.jet P hp hn,hax,he];rfl
 · rw[reg.first P hp hn,hax,he];rfl
 rw[reg.second P hp hn,hax,he]
 change _=kRw*(a7k P/2+ggq P/(4*(4000000/88024)))
 unfold hGk.a9j hGk.H hGk.β
 change kRw*(a7k P/2+ggq P/(4*(((4000000:ℕ):ℚ)/88024)))=_
 norm_num
theorem vhy:0<kRw:=by
 unfold kRw
 rcases qrB with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩<;>rw[h]<;>norm_num
private theorem lGB{j x y:ℕ}{β a D:ℚ}(hb:0<β)
  (hg:Plane.fee θ x y≤D)(hj:2*Plane.a θ*j≤a):
  Port.height kRw x y j β≤kRw*(D/2+a/(4*β)):=by
 have h:=add_le_add (div_le_div_of_nonneg_right hg (by norm_num:(0:ℚ)≤2))
  (div_le_div_of_nonneg_right hj (by positivity:0≤4*β))
 refine le_trans ?_ (mul_le_mul_of_nonneg_left h vhy.le)
 unfold Port.height n9P
 exact le_of_eq (by ring)
theorem aKn.n9Q(h:aKn P z)(p:baC P F d)(hv:dim (ggH P)=3):
  n9P kRw (bbh F) (bbi F)≤z.G ∧
  Port.height kRw (bbh F) (bbi F) (bbg F) (↑bpB.b/88024)≤z.H ∧
  Port.height kRw (bbh F) (bbi F) (bbf F) (4000000/88024)≤z.J:=by
 have hg:=p.hJt h.parent.size
 have h₁:2*Plane.a θ*(bbg F:ℚ)≤hDJ P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.aRU h.parent.prime h.parent.size hv)
 have h₂:2*Plane.a θ*(bbf F:ℚ)≤ggq P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.h5y h.parent.prime h.parent.size hv)
 rw[h.jet,h.front,h.back]
 have hpos:=show 0<bpB.b from lt_of_lt_of_le (by decide) bpB.range.1
 exact⟨mul_le_mul_of_nonneg_left hg vhy.le,lGB (by positivity) hg h₁,
  lGB (by norm_num) hg h₂⟩
def Projection(law:af2)(z:Entry)(x y:ℕ):Prop:=
 ∀{a:Bounds},Plane.fee θ x y/θ+1≤a.tick →
  val a.z*z.N≤(↑bpB.b/88024)*Plane.fee θ x y→law.gaP a z
theorem aKn.agx{law:af2}{a:Bounds}(h:aKn P z)(p:baC P F d)
  (hv:dim (ggH P)=3)
  (family:z.family=ahm.family (bbh F) (bbi F) (bbg F))
  (pay:Projection law z (bbh F) (bbi F))
  (aav:Bid a bpB.b (bbh F) (bbi F) (bbf F) (bbg F) z.N):
  gaX law a z:=by
 obtain⟨hg,hh,hj⟩:=h.n9Q p hv
 refine⟨family.trans aav.cls.symm,aav.limit,aav.G.trans hg,aav.H.trans hh,aav.J.trans hj,
  aav.g.trans hg,aav.h.trans hh,aav.j.trans hj,?_⟩
 intro hz
 have y:=aav.aKV.resolve_left hz
 exact pay y.1 y.2
end ahk.Certificate.a9e.a9c.aAy.fE4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open baw baw.baA baw.avW abk.Geometry Module
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual ahk.Geo.ahm
open ahk.Geo.ahm.Sea.gcS ahk.Certificate.a9e.Section
open scoped Classical
variable[bpB]
variable{P:Ideal R}{F:R}{H:Raw}{d:ℕ}{e:Entry}
variable{ak5:f8P}{mode j:ℕ}{sc:gil.Score}
theorem viV(p:baC P F d)(ha:16000000≤28896*bbf F):
  kRa .back P:=by
 refine⟨F,d,p,?_⟩
 have he:(adu hFU.o baw.avW.baD.hHK 0:ℚ)+1 =
   (hFU.m:ℚ):=by exact_mod_cast hFU.lim
 rw[hGk.rate,fy9,he]
 change hXd≤3/4*intrinsic F+(bbf F:ℚ)*88024/(4*((4000000:ℕ):ℚ))
 have hi:(16000000:ℚ)≤28896*(bbf F:ℚ):=by exact_mod_cast ha
 norm_num[hXd]
 linarith only[hi,oAW F]
theorem viW(p:baC P F d)
  (hf:afq bpB.b (bbh F) (bbi F) (bbg F)):
  kRa .front P:=by
 refine⟨F,d,p,?_⟩
 change hXd≤hEb.lens.h4x F
 rw[hXb.kRd]
 change hXd≤hXb.rate (bpB.b:ℚ) F
 have hr:4*(bpB.b:ℚ)*92151602049024 ≤
   28896*(3*(bpB.b:ℚ)*14448*(28896*(bbh F:ℚ)+132704*bbi F)+
   (bbg F:ℚ)*92151602049024):=by unfold afq at hf;exact_mod_cast hf
 rw[hXb.rate,hXb.unit,p.hXe,Dual.V,hXd]
 have hpos:0<(bpB.b:ℚ):=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) bpB.range.1)
 field_simp
 linarith only[hr]
def kQ6(m:avX)(e:Entry)(P:Ideal R):Prop:=
 kRa .back P→ ∀i≤m.n,e.t≤val (m.tick i)→e.J≤val (m.row i).J
def kQ8(m:avX)(e:Entry)(P:Ideal R):Prop:=
 kRa .front P→ ∀i≤m.n,e.t≤val (m.tick i)→e.H≤val (m.row i).J
def kRr(mode:ℕ)(m:avX)(sc:gil.Score):Prop:=
 ∀k,4≤k→k≤7→ ∃(s:Script) (fuel:ℕ),
  s.kind=k∧fits bpB.b mode m sc s fuel=true
theorem aKn.vgz(h:aKn P e)(p:baC P F d)(hv:dim (ggH P)=3)
  (family:e.family=ahm.family (bbh F) (bbi F) (bbg F))
  (pay:Projection ak5.ag9.law e (bbh F) (bbi F))
  (obs:f8O ak5 e)(tax:0<ak5.ag9.law.tax.C)
  (lo:val (ak5.ag9.tick 0)≤e.t)(hi:e.t≤val (ak5.ag9.tick ak5.ag9.n))
  (back:kQ6 ak5.ag9 e P)(front:kQ8 ak5.ag9 e P)
  (ht:5≤bbh F→interval mode e.t)
  (scripts:kRr mode ak5.ag9 sc)
  (c:anK bpB.b (bbh F) (bbi F) (bbf F) (bbg F) e.N e.t):
  gil.gij sc e e.G:=by
 obtain⟨k,j,hk,hk',gb4,aav,ticket⟩:=c
 obtain⟨s,fuel,hs,hc⟩:=scripts k hk hk'
 rw[←hs] at gb4
 have alert:nVk bpB.b mode j ak5.ag9 e:=
  ticket.vfX (fun ha=>back (viV p ha))
   (fun hf=>front (viW p hf)) (fun x _=>ht x)
 exact fE4.vgz obs tax lo hi gb4 (h.agx p hv family pay aav) alert hc
end ahk.Certificate.a9e.a9c.aAy.fE4
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c.aAy.hEF
open ahk.Dual
variable{m:avX}{p:Part}{s:Script}{sc:gil.Score}
variable{j n:ℕ}{e:Entry}{u:bGG}{l:ℕ}
/-- A price with both fifth entries zero yields the unaugmented award. -/
theorem hEN(h:u.Covers e)(hq:e.Q≤rat 200 l):
  gil.gii (hHR.extend (u.quote l) 0 0) (fun _=>0) e 0:=by
 have ha:=hHS (z:=0) (g:=0) (G:=0) (h.gx6 hq) (by rw[show value 0=0 from val_zero,zero_mul]) val_zero.le
 refine⟨ha,fun i=> ?_⟩
 simpa only[hHT,if_true,show value 0=0 from val_zero,zero_mul,add_zero] using
  (ha i).base i
def Windows(m:avX)(e:Entry)(p:Part):=
 p.i≤p.j∧p.j≤ m.n∧val (m.tick p.i)≤e.t∧e.t≤val (m.tick p.j)
theorem hHV(f:∀q,Windows m e q →
  gil.gii (charge m q s.kind) (fun _=>0) e 0)
  (hp:Windows m e p)(u:run m sc s n p j=true):
  gil.gij sc e 0:=by
 induction n generalizing p j with
 | zero=>contradiction
 | succ n ih=>
  rw[run] at u
  split at u
  · exact⟨_,_,f p hp,of_decide_eq_true u⟩
  rw[Bool.and_eq_true] at u
  obtain⟨hi,hj,hb,ha⟩:=hp
  have hl:p.i≤(p.i+p.j)/2:=by omega
  have hr:(p.i+p.j)/2≤p.j:=by omega
  rcases le_total e.t (val (m.tick ((p.i+p.j)/2))) with t|t
  · exact ih (p:={p with j:=(p.i+p.j)/2}) ⟨hl,hr.trans hj,hb,t⟩ u.1
  exact ih (p:={p with i:=(p.i+p.j)/2}) ⟨hr,hj,t,ha⟩ u.2
theorem biG(h₀:val (m.tick 0)≤e.t)(hn:e.t≤val (m.tick m.n))
  (f:∀q,Windows m e q →
   Component m.law (m.aEe q) e∧gaS m.law (m.aEe q) e s.kind)
  (u:fits m sc s=true):gil.gij sc e 0:=by
 refine hHV (n:=30) (j:=0) (s:=s) (p:=m.hHU s) ?_ ⟨Nat.zero_le _,le_rfl,h₀,hn⟩ u
 intro q h
 obtain⟨c,f⟩:=f q h
 exact hEN (f.covers c) c.pay
end ahk.Certificate.a9e.a9c.aAy.hEF
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA abk.Geometry ahk.Geo a9c ahk.Dual
open aAy.hEF
variable[bpB]
variable{bp:f8P}{r:Entry}{E:ℚ}{a:Certificate.Interval.gio E}
variable{P:Ideal R}{sc:aAy.gil.Score}
theorem hEG.hEM(h:hEG bp r)
  (h0:10000000000000000≤ sc (aA8 bp.ag9 bp.stop) (fun _=>0))
  (hQ:val bp.free.q*r.N≤r.Q):aAy.gil.gij sc (hEJ r .base) 0:=by
 have hz:val 0*r.N=0:=by simp
 have hn:=hz.le
 have hv:r.N≤val (265*unit):=by rw[gcq];norm_num;exact h.af6
 have pay:bp.free.Covers (hEJ r .base):=
  ⟨h.count,h.stop,hQ,hn,hn,hn.trans h.height,hn.trans h.other,val_zero.le,val_zero.le,hv,
   hn.trans val_zero.ge,hn.trans val_zero.ge⟩
 exact⟨_,_,hEN (l:=bp.ag9.law.hi) pay h.pay,h0⟩
/-- The one- and two-coordinate cases need no cap row for the zero grade. -/
theorem hEG.hEO(h:hEG bp r)
  (gb5:900000<bp.stop∧bp.stop≤bp.ag9.tick bp.ag9.n ∧
   bp.ag9.tick 0≤215000∧0<bp.ag9.law.tax.C)
  (side:val bp.ag9.law.tax.s*r.Q≤r.H)
  {s:Script}(fit:fits bp.ag9 sc s=true)
  (small:(s.kind=1∧r.N≤val 6000000*r.H) ∨
   (s.kind=2∧r.N≤val 3030000*r.J)):
  aAy.gil.gij sc (hEJ r .base) 0:=by
 obtain⟨_,hi,lo,hc⟩:=gb5
 refine biG (s:=s) ((val_le.mpr lo).trans h.start)
  (h.stop.trans (val_le.mpr hi)) ?_ fit
 intro q u
 have aKV:=h.plain.local (w:=bp.ag9.aEe q) (q:=0) hc h.count h.aDc
  u.2.2.1 (fun _=>val_zero.le)
 refine⟨⟨h.count,h.af6,u.2.2.2,h.pay,side,h.degree,h.height,h.other,h.abu⟩,
  aKV,?_,?_,?_⟩
 · intro hj
   have h₁:=(small.resolve_right (fun t=>by omega)).2
   exact gbu h.height (h₁.trans
    (mul_le_mul_of_nonneg_right (val_le.mpr (le_max_left ..)) h.height))
 · intro hj
   exact gbu h.other (small.resolve_left (fun t=>by omega)).2
 intro hx hy
 exact(small.elim (fun t=>hx t.1) (fun t=>hy t.1)).elim
/-- Closed groups are charged by the stop quote or by one of the two
small-coordinate schedules. Their grade and fifth charge are both idle. -/
theorem hEG.hEK(h:hEG bp r)
  (gb5:900000<bp.stop∧bp.stop≤bp.ag9.tick bp.ag9.n ∧
   bp.ag9.tick 0≤215000∧0<bp.ag9.law.tax.C)
  (side:r.t<val bp.stop→val bp.ag9.law.tax.s*r.Q≤r.H)
  (h0:10000000000000000≤ sc (aA8 bp.ag9 bp.stop) (fun _=>0))
  (h1:∃s:Script,s.kind=1∧fits bp.ag9 sc s=true)
  (h2:∃s:Script,s.kind=2∧fits bp.ag9 sc s=true)
  (neg:¬ hEH bp r):
  hEI a P (hEJ r .base) 0∧aAy.gil.gij sc (hEJ r .base) 0:=by
 refine⟨hEI.idle rfl,?_⟩
 rcases le_or_gt (val bp.free.q*r.N) r.Q with f|f
 · exact h.hEM h0 f
 rcases h.stop.eq_or_lt with ht|ht
 · let w:Span:=⟨bp.stop,bp.stop,0,0,0,0,0,0⟩
   have u:=h.plain.local (w:=w) (q:=0) gb5.2.2.2 h.count h.aDc ht.ge
    (fun _=>val_zero.le)
   rw[show w.r=bp.stop-215000 from if_neg (not_le.mpr gb5.1)] at u
   exact h.hEM h0 (by simpa only[f8P.free] using u)
 rcases le_or_gt r.N (val 6000000*r.H) with a₁|a₁
 · obtain⟨s,hk,fit⟩:=h1
   exact h.hEO gb5 (side ht) fit (.inl ⟨hk,a₁⟩)
 obtain⟨s,hk,fit⟩:=h2
 have a₂:r.N≤val 3030000*r.J:=le_of_not_gt fun x=>neg ⟨f,ht,a₁,x⟩
 exact h.hEO gb5 (side ht) fit (.inr ⟨hk,a₂⟩)
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo a9c f8Q
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f e h:ℕ}{L:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A:Ideal R}{E:ℚ}
open ahk.Dual
variable{b:f8P}{r:Entry}{D:Certificate.Interval.gio E}{P:Ideal R}
theorem Regular.hG5{d8m:List Bin}(pick:Ideal R→Family)(q:Regular N C i j g w Γ Δ cut)
  (s:hD7 N G C E L f d8m i j)
  (hn:264940000000000000=Γ.card)(hb:b.stop=i.stop)
  (hi:b.ag9.law.hi=i.hi)(hp:P∈hFt N C i Δ cut)
  (srv:hD8 g w Γ N C i j E b):
  hEG b (hFn N C i E Δ cut pick P):=by
 let row:=hFn N C i E Δ cut pick
 have he:=s.hFy.scale.aaS
 have reg:=q.hGt E pick s.hFQ.gap
 have hq (A:Ideal R) (_:A∈hFt N C i Δ cut):0≤(row A).Q:=by
  apply sum_nonneg
  intro a ha
  have ha':a∈q.children.nodes:=(mem_filter.mp ha).1
  exact hEb.hFR he (hG6 _ _) (q.children.nonneg a ha') (q.children.valid a ha')
 have degree:0≤(row P).G∧(row P).G/2≤(row P).H∧(row P).G/2≤(row P).J:=by
  by_cases h:P= ⊥
  · simp[row,hFn,h]
  exact reg.hGm hp h he
 have nh:0≤(row P).G/2:=div_nonneg degree.1 (by norm_num)
 refine⟨reg.time P hp,?_,reg.afs P hp,?_,hq P hp,?_,degree.1,nh.trans degree.2.1,
  nh.trans degree.2.2,degree.2.1,degree.2.2,(q.hE3 pick s hp).plain srv⟩
 · rw[hb];exact reg.stop P hp
 · refine(hGY _ _).trans ?_
   have hc:(fiber Δ (aSG N C i cut) P).card≤264940000000000000:=
    (card_le_card (show fiber Δ (aSG N C i cut) P⊆Γ from
     fun z hz=>q.sub (hGb.mp hz).1)).trans_eq hn.symm
   have hc':=(Nat.cast_le (α:=ℚ)).mpr hc
   exact(div_le_div_of_nonneg_right hc' Frame.gj8.le).trans (by norm_num[f8Q.scale])
 rw[hi]
 exact(single_le_sum hq hp).trans ((q.hG4 E pick).le.trans (max_lt_iff.mp (q.children.hFK s)).1.le)
theorem Regular.hG7{d8m:List Bin}(pick:Ideal R→Family)
  (q:Regular N C i j g w Γ Δ cut)(s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(hb:b.stop=i.stop)
  (side:val b.ag9.law.tax.s≤hDi.V*E)
  (ht:(hFn N C i E Δ cut pick P).t<val b.stop):
  val b.ag9.law.tax.s*(hFn N C i E Δ cut pick P).Q ≤
   (hFn N C i E Δ cut pick P).H:=by
 apply q.hG3 pick s hp _ side
 intro he
 change hE5 i N C P<val b.stop at ht
 rw[hE5,if_pos he,hb] at ht
 exact(lt_irrefl _) ht
theorem Regular.hEK{d8m:List Bin}(pick:Ideal R→Family)
  (q:Regular N C i j g w Γ Δ cut)(s:hD7 N G C E L f d8m i j)
  (hn:264940000000000000=Γ.card)(hb:b.stop=i.stop)
  (hi:b.ag9.law.hi=i.hi)(hp:P∈hFt N C i Δ cut)
  (pk:gc8 g w Γ h)(lo:1097≤h)(hu:h≤1144)
  (good:hD3 b.ag9.law E)(hM:5411000≤M)
  {sc:aAy.gil.Score}
  (gb5:900000<b.stop∧b.stop≤b.ag9.tick b.ag9.n ∧
   b.ag9.tick 0≤215000∧0<b.ag9.law.tax.C)
  (h0:10000000000000000≤ sc (aAy.hEF.aA8 b.ag9 b.stop) (fun _=>0))
  (h1:∃s:Script,s.kind=1∧aAy.hEF.fits b.ag9 sc s=true)
  (h2:∃s:Script,s.kind=2∧aAy.hEF.fits b.ag9 sc s=true)
  (neg:¬ hEH b (hFn N C i E Δ cut pick P)):
  let x:=hEJ (hFn N C i E Δ cut pick P) .base
  hEI D P x 0∧aAy.gil.gij sc x 0:=by
 have u:=q.hG5 pick s hn hb hi hp (hEg pk lo hu good s hM hi)
 exact u.hEK gb5 (q.hG7 pick s hp hb (hD9.frame good.2.1).side) h0 h1 h2 neg
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
structure kQ7(p:f8P) (i:Bin):Prop where
 stop:p.stop=i.stop
 level:p.ag9.law.hi=i.hi
 hLi:900000<p.stop
 cover:p.stop≤p.ag9.tick p.ag9.n
 start:p.ag9.tick 0≤215000
 tax:0<p.ag9.law.tax.C
 bound:p.ag9.tick p.ag9.n≤5250000
 seat:(p.ag9.row p.ag9.n).C≤75000000000
 safe:∀j≤p.ag9.n,2*(p.ag9.row j).C≤(p.ag9.row j).g
structure kQ9(p:f8P) (P:Ideal R) (r:Entry):Prop where
 openRow:hEH p r
 kRi:hEG p r
 side:val p.ag9.law.tax.s*r.Q≤r.H
 start:val (p.ag9.tick 0)≤r.t
 stop:r.t≤val (p.ag9.tick p.ag9.n)
 tax:0<p.ag9.law.tax.C
 bio:∀v,kRa v P→idm p (hEJ r v)
 kRl:hXb.a6J P→(r.N≤val 668300000∨hXb.h4n P) →
  idn p (hEJ r .front)
theorem Regular.kRh(q:Regular N C i j g w Γ Δ cut)
  (pk:gc8 g w Γ h)(agree:Agreement g w Γ h)(lo:1097≤h)(hi:h≤1144)
  (ht:264940000000000000=Γ.card)
  (s:hD7 N G C E L f ls i j)(t:kRb a b)
  (hc:idq M i p.ag9 a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (good:hD3 p.ag9.law E)(hM:5411000≤M)(info:kQ7 p i)
  (pick:Ideal R→Family)(hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH p (hFn N C i E Δ cut pick P)):
  kQ9 p P (hFn N C i E Δ cut pick P):=by
 have m:=q.hG5 pick s ht info.stop info.level hp (hEg pk lo hi good s hM info.level)
 refine⟨o,m,q.hG7 pick s hp info.stop (hD9.frame good.2.1).side o.2.1,
  (val_le.mpr info.start).trans m.start,m.stop.trans (val_le.mpr info.cover),info.tax,?_,
  fun hv hd=>q.kRn agree lo (by omega) ht s t hc hx pick hp hn hv hd o⟩
 intro v hv
 have reg:=q.hGt E pick s.hFQ.gap
 have inv:=q.kRg agree ht ⟨lo,by omega⟩ (.inl ⟨by omega,rfl⟩) _ t.limit t.kRm E pick
 have cost:=(q.kRk s pick hp hn o).2
 refine reg.tick hp hn s hc hx inv t.gbT.1 t.gbT.2.1 t.gbT.2.2.1 hv o m.low
  (fun _=>kRc.kRj t.avN) ?_ (fun _=>Or.inr info.safe)
  (fun _=>hEb.lens.kRj t.apx)
 intro hfull
 subst v
 exact q.kRe agree (by omega) hc.gXm t.forward (by rw[b.hc.agl];exact t.slope)
  b.hc.volume E pick _ hp cost hv
namespace kQ9
variable(k:kQ9 p P r)
include k
theorem last(info:kQ7 p i):r.H≤750∧r.J≤750:=by
 have u:=k.bio .base trivial _ le_rfl k.stop
 have z:=(val_le.mpr info.seat).trans
  (show val 75000000000≤750 by norm_num[Dual.val,Dual.unit,rat])
 exact⟨u.2.2.2.2.2.1.trans z,u.2.2.2.2.2.2.trans z⟩
theorem low(hg:1≤r.G)(v:Family):aAy.gil.f8O p.ag9 (hEJ r v):=
 ⟨k.start,k.stop,hg,k.kRi.count,k.kRi.af6,k.kRi.aDc,k.kRi.pay,
  k.side,k.kRi.low,k.kRi.abu,k.tax⟩
theorem normal(hv:kRa v P∨v= .front∧hXb.a6J P)
  (kRf:v= .front→hXb.h4n P):f8O p (hEJ r v):=by
 have z:=k.kRi
 refine⟨z.start,z.stop,z.count,z.af6,z.aDc,z.pay,k.side,z.degree,z.height,z.other,
  z.low,z.abu,z.plain,k.bio v ?_⟩
 rcases hv with hv|⟨rfl,_⟩
 · exact hv
 obtain⟨F,d,l,hd⟩:=kRf rfl
 refine⟨F,d,l,?_⟩
 change hXd≤hEb.lens.h4x F
 rw[hXb.kRd]
 exact le_trans (by norm_num[hXd]) (hXb.dFI.avN l hd)
theorem back(v:Family):aAy.fE4.kQ6 p.ag9 (hEJ r v) P:=
 fun hb j hj ht=>(k.bio .back hb j hj ht).2.2.1
theorem front(v:Family):aAy.fE4.kQ8 p.ag9 (hEJ r v) P:=by
 intro hf j hj ht
 have b:=(k.bio .front hf j hj ht).2.1
 rw[if_pos (by rfl)] at b
 exact b
end kQ9
end ahk.Certificate.a9e.Section
end
end
