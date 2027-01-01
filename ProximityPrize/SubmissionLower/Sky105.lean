import ProximityPrize.SubmissionLower.North050
import ProximityPrize.SubmissionLower.Sky096
import ProximityPrize.SubmissionLower.CropPole
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzResultant -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H J:Law}{i:Fin 4}{d:Exp4}{x y u v s q D E:ℕ}
theorem pderiv_index(hd:d∈(pderiv i H).support):
  d+Finsupp.single i 1∈H.support:=by
 rw[mem_support_iff,coeff_pderiv] at hd
 exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
theorem jetDegree_le(hd:∀d∈H.support,d 0+d 1≤x):
  jetDegree H≤x:=by
 apply Finset.sup_le_iff.mpr
 intro d h
 change Finsupp.weight ![1,1,0,0] d≤x
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
 simpa using hd d h
theorem jetDegree_pderiv(i:Fin 4)(H:Law):
  jetDegree (pderiv i H)≤jetDegree H:=by
 apply jetDegree_le
 intro d hd
 have h:=jet_index (pderiv_index hd)
 simp only[Finsupp.add_apply] at h
 omega
theorem degree0_jetDegree(H:Law):degreeOf 0 H≤jetDegree H:=by
 rw[degreeOf_eq_sup]
 exact Finset.sup_le_iff.mpr fun d hd=>(Nat.le_add_right _ _).trans (jet_index hd)
theorem slope_degree(H:Law):degreeOf 0 (pderiv 1 H)≤jetDegree H-1:=by
 rw[degreeOf_eq_sup]
 apply Finset.sup_le_iff.mpr
 intro d hd
 have h:=jet_index (pderiv_index hd)
 simp at h
 omega
theorem degree_contra(hn:J≠0)(hlt:degreeOf i J<degreeOf i H):¬ H∣J:=by
 rintro ⟨T,rfl⟩
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hlt
 omega
theorem pderiv_ne{H:Law}(h₀:0<degreeOf i H)(h₁:degreeOf i H<p):
  pderiv i H≠0:=by
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[Ne,CharP.cast_eq_zero_iff XField K1.p]
 intro hd
 exact h₁.not_ge (Nat.le_of_dvd h₀ hd)
theorem pderiv_proper(h₀:0<degreeOf i H)(h₁:degreeOf i H<p):
  ¬ H∣pderiv i H:=by
 exact degree_contra (pderiv_ne h₀ h₁)
  ((degreeOf_pderiv_le_sub_one i H).trans_lt (by omega))
def eliminate(H J:Law):Law:=pderiv 1 H*J-pderiv 1 J*H
theorem eliminate_ne(hir:Irreducible H)(hv:degreeOf 1 H=1)
  (hnd:¬ H∣J):eliminate H J≠0:=by
 have hp:=pderiv_proper (i:=1) (H:=H) (by omega) (by rw[hv];decide)
 intro he
 have hdiv:H∣pderiv 1 H*J:=by
  rw[sub_eq_zero.mp he]
  exact dvd_mul_left ..
 exact hnd ((hir.prime.dvd_or_dvd hdiv).resolve_left hp)
theorem slope_omit(hv:degreeOf 1 H≤1):degreeOf 1 (pderiv 1 H)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 H).trans (by omega))
theorem eliminate_omit(hv:degreeOf 1 H≤1)(hw:degreeOf 1 J≤1):
  degreeOf 1 (eliminate H J)=0:=by
 have h:degreeOf 1 (eliminate H J)≤1:=by
  unfold eliminate
  refine(degreeOf_sub_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))
  · rw[slope_omit hv,zero_add];exact hw
  · rw[slope_omit hw,zero_add];exact hv
 by_contra hne
 apply pderiv_ne (Nat.pos_of_ne_zero hne) (h.trans_lt Dp)
 rw[eliminate,map_sub,pderiv_mul,pderiv_mul,
  pderiv_eq_zero_of_degreeOf_eq_zero (slope_omit hv),
  pderiv_eq_zero_of_degreeOf_eq_zero (slope_omit hw)]
 ring
theorem eliminate_degree(H J:Law)(i:Fin 4):
  degreeOf i (eliminate H J)≤degreeOf i H+degreeOf i J:=by
 unfold eliminate
 refine(degreeOf_sub_le ..).trans (max_le
  ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))
 · exact Nat.add_le_add_right (degreeOf_pderiv_le ..) _
 · rw[Nat.add_comm (degreeOf i H)]
   exact Nat.add_le_add_right (degreeOf_pderiv_le ..) _
theorem eliminate_degree0(hx:jetDegree H≤x)(hy:jetDegree J≤y)
  (hp:1≤x)(hq:1≤y):degreeOf 0 (eliminate H J)≤x+y-1:=by
 unfold eliminate
 have h₁:=slope_degree H
 have h₂:=slope_degree J
 have h₃:=degree0_jetDegree H
 have h₄:=degree0_jetDegree J
 exact(degreeOf_sub_le ..).trans (max_le
  ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega)))
theorem eliminate_height(H J:Law):
  seedDegree (eliminate H J)≤ seedDegree H+seedDegree J:=by
 have h₂:=eliminate_degree H J 2
 have h₃:=Nat.mul_le_mul_left p (eliminate_degree H J 3)
 rw[Nat.mul_add] at h₃
 unfold seedDegree
 omega
theorem eliminate_counts(hH:Counts g Γ H)(hJ:Counts g Γ J):
  Counts g Γ (eliminate H J):=by
 intro z hz
 rw[eliminate,map_sub,map_mul,map_mul,hH z hz,hJ z hz,mul_zero,mul_zero,sub_zero]
end
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
/- QuartzPlan -/
section
abbrev d₀:ℕ:=131071
abbrev sites:ℕ:=262144
abbrev target:ℕ:=178363
abbrev misses:ℕ:=192
abbrev slack:ℕ:=47100
abbrev cap:ℕ:=309244
abbrev far:ℕ:=215044
def cols(B w:ℕ):= ∑l∈range (B+1),(min l w+1)
def weights(B w:ℕ):= ∑l∈range (B+1),l*(min l w+1)
def area(B w m:ℕ):= ∑l∈range (B+1),
 ∑j∈range (min l w+1),(m+min l w-l-2*j)
def active(B w:ℕ)(limit:ℤ):=
 ∑l∈range (B+1),((min l w+1:ℕ):ℤ)*max 0 (limit-d₀*(l:ℤ))
structure Plan where
 B:ℕ
 w:ℕ
 m:ℕ
 u:ℕ
 k:ℕ
 deriving DecidableEq
namespace Plan
variable(p:Plan)
def degree:=p.B+2*p.w
def time (t : ℤ) : ℤ := p.m * (target : ℤ) + p.u * (t-misses)
def big(t:ℤ):ℤ:=
 cols p.B p.w*p.time t-d₀*(weights p.B p.w:ℤ) -
  ((sites-t)*area p.B p.w p.m+t*area p.B p.w (p.m+p.u))
def small(x t:ℤ):ℤ:=
 active (p.B-3) (p.w-1) (p.time t-3*(d₀:ℤ)-x)
def bill(x t n:ℤ):ℤ:=
 (sites-n)*area (p.B-3) (p.w-1) (p.m-1) +
  (n-x)*area (p.B-3) (p.w-1) (p.m-2) +
  (x-t)*area (p.B-3) (p.w-1) (p.m-3) +
  t*area (p.B-3) (p.w-1) (p.m+p.u-4)
def merit(r x t n:ℤ):ℤ:=p.k*p.big t-r*(p.small x t-p.bill x t n)
def regular:Prop:=3≤p.B∧p.B≤36∧1≤p.w∧p.w≤7∧p.w≤p.B ∧
 17≤p.m∧p.m≤26∧p.m+p.u=p.B+p.w∧2≤p.k∧p.k≤26 ∧
 (10+89*(p.degree-1))*(p.k+p.w)≤79090
instance:Decidable p.regular:=by unfold regular;infer_instance
end Plan
def interpolate(a b x y z:ℤ):Prop:=(a+b)*z=a*x+b*y
variable{a b x₀ x₁ x₂ t₀ t₁ t₂ n₀ n₁ n₂:ℤ}
theorem interpolate.const(a b c:ℤ):interpolate a b c c c:=by
 unfold interpolate
 ring
theorem interpolate.sub(hx:interpolate a b x₀ x₁ x₂)(ht:interpolate a b t₀ t₁ t₂):
  interpolate a b (x₀-t₀) (x₁-t₁) (x₂-t₂):=by
 unfold interpolate at *
 linear_combination hx-ht
theorem interpolate.add(hx:interpolate a b x₀ x₁ x₂)(ht:interpolate a b t₀ t₁ t₂):
  interpolate a b (x₀+t₀) (x₁+t₁) (x₂+t₂):=by
 unfold interpolate at *
 linear_combination hx+ht
theorem interpolate.mul(hx:interpolate a b x₀ x₁ x₂)(c:ℤ):
  interpolate a b (c*x₀) (c*x₁) (c*x₂):=by
 unfold interpolate at *
 linear_combination c*hx
theorem interpolate.mulR(hx:interpolate a b x₀ x₁ x₂)(c:ℤ):
  interpolate a b (x₀*c) (x₁*c) (x₂*c):=by
 unfold interpolate at *
 linear_combination c*hx
theorem active_convex(B w:ℕ)(ha:0≤a)(hb:0≤b)(hx:interpolate a b x₀ x₁ x₂):
  (a+b)*active B w x₂≤a*active B w x₀+b*active B w x₁:=by
 rw[active,active,active,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun l _=> ?_
 let k:ℤ:=d₀*(l:ℤ)
 have hu:=hx.sub (interpolate.const a b k)
 have hh:(a+b)*max 0 (x₂-k)≤a*max 0 (x₀-k)+b*max 0 (x₁-k):=by
  by_cases h:0≤x₂-k
  · rw[max_eq_right h,show(a+b)*(x₂-k)=_ from hu]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) ha)
     (mul_le_mul_of_nonneg_left (le_max_right ..) hb)
  · rw[max_eq_left (le_of_not_ge h),mul_zero]
    exact add_nonneg (mul_nonneg ha (le_max_left ..)) (mul_nonneg hb (le_max_left ..))
 rw[mul_left_comm (a+b),mul_left_comm a,mul_left_comm b,←mul_add]
 exact mul_le_mul_of_nonneg_left hh (by positivity)
end
/- QuartzPanel -/
section
abbrev Panel:=MvPolynomial (Fin 4) L
abbrev Exp:=Fin 4 →₀ ℕ
abbrev uVar:Panel:=MvPolynomial.X 0
abbrev vVar:Panel:=MvPolynomial.X 1
abbrev xVar:Panel:=MvPolynomial.X 2
abbrev zVar:Panel:=MvPolynomial.X 3
def jdeg(P:Panel):=weightedTotalDegree ![1,1,0,0] P
def ht(P:Panel):=weightedTotalDegree ![d₀,d₀,1,0] P
def grade(d:Exp):=d₀*(d 0+d 1)+d 2
variable{P Q:Panel}{d:Exp}{i:Fin 4}{m n:ℕ}
theorem exp_weight(w:Fin 4→ℕ)(d:Exp):
  Finsupp.weight w d=d 0*w 0+d 1*w 1+d 2*w 2+d 3*w 3:=by
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
 simp only[smul_eq_mul]
theorem jdeg_le:jdeg P≤ m↔ ∀d∈P.support,d 0+d 1≤ m:=by
 rw[jdeg,weightedTotalDegree,Finset.sup_le_iff]
 simp[exp_weight]
theorem ht_le:ht P≤ m↔ ∀d∈P.support,grade d≤ m:=by
 rw[ht,weightedTotalDegree,Finset.sup_le_iff]
 simp[exp_weight,grade,Nat.add_mul,Nat.mul_comm d₀]
theorem jdeg_index(hd:d∈P.support):d 0+d 1≤jdeg P:=jdeg_le.mp le_rfl d hd
theorem height_index(hd:d∈P.support):grade d≤ht P:=ht_le.mp le_rfl d hd
theorem degree0(P:Panel):degreeOf 0 P≤jdeg P:=by
 rw[degreeOf_eq_sup]
 exact Finset.sup_le_iff.mpr fun _ hd=>(Nat.le_add_right ..).trans (jdeg_index hd)
theorem degree1(P:Panel):degreeOf 1 P≤jdeg P:=by
 rw[degreeOf_eq_sup]
 exact Finset.sup_le_iff.mpr fun _ hd=>(Nat.le_add_left ..).trans (jdeg_index hd)
theorem wt_var(w:Fin 4→ℕ)(i:Fin 4):weightedTotalDegree w (MvPolynomial.X i:Panel) =
  w i:=by
 rw[MvPolynomial.X,weightedTotalDegree_monomial _ _ _ one_ne_zero,exp_weight]
 fin_cases i<;>simp
theorem wt_add(w:Fin 4→ℕ)(P Q:Panel):
  weightedTotalDegree w (P+Q)≤ max (weightedTotalDegree w P) (weightedTotalDegree w Q):=by
 apply Finset.sup_le_iff.mpr
 intro d hd
 rcases mem_union.mp (support_add hd) with h|h
 · exact le_max_of_le_left (Finset.le_sup h)
 · exact le_max_of_le_right (Finset.le_sup h)
theorem wt_sum{ι:Type}(w:Fin 4→ℕ)(s:Finset ι)(f:ι→ Panel)
  (hf:∀i∈s,weightedTotalDegree w (f i)≤ m):
  weightedTotalDegree w (∑i∈s,f i)≤ m:=by
 apply Finset.sup_le_iff.mpr
 intro d hd
 obtain⟨i,hi,he⟩:=mem_biUnion.mp (support_sum hd)
 exact(Finset.le_sup he).trans (hf i hi)
theorem monomial4(d:Exp)(a:L):monomial d a =
  MvPolynomial.C a*(uVar^(d 0)*vVar^(d 1)*xVar^(d 2)*zVar^(d 3)):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
theorem subst_monomial(f:Fin 4→ Panel)(d:Exp)(a:L):
  bind₁ f (monomial d a)=MvPolynomial.C a *
   (f 0^(d 0)*f 1^(d 1)*f 2^(d 2)*f 3^(d 3)):=by
 simp only[monomial4,uVar,vVar,xVar,zVar,map_mul,map_pow,bind₁_C_right,bind₁_X_right]
theorem wt_subst(w:Fin 4→ℕ)(P:Panel)(f:Fin 4→ Panel)
  (hf:∀d∈P.support,
   d 0*weightedTotalDegree w (f 0)+d 1*weightedTotalDegree w (f 1) +
   d 2*weightedTotalDegree w (f 2)+d 3*weightedTotalDegree w (f 3)≤ m):
  weightedTotalDegree w (bind₁ f P)≤ m:=by
 rw[P.as_sum,map_sum]
 apply wt_sum
 intro d hd
 rw[subst_monomial]
 refine(weightedTotalDegree_mul_le ..).trans ?_
 rw[weightedTotalDegree_C,zero_add]
 exact(weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
  ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
   ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
    (weightedTotalDegree_pow_le ..) (weightedTotalDegree_pow_le ..)))
   (weightedTotalDegree_pow_le ..))) (weightedTotalDegree_pow_le ..)).trans (hf d hd))
theorem derivative_index(hd:d∈(pderiv i P).support):
  d+Finsupp.single i 1∈P.support:=by
 rw[mem_support_iff,coeff_pderiv] at hd
 exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
theorem jdeg_partial(i:Fin 4)(hi:i=0∨i=1)(P:Panel):
  jdeg (pderiv i P)≤jdeg P-1:=by
 apply jdeg_le.mpr
 intro d hd
 have h:=jdeg_index (derivative_index hd)
 rcases hi with rfl|rfl<;>simp at h<;>omega
theorem ht_partial(i:Fin 4)(hi:i=0∨i=1)(P:Panel):
  ht (pderiv i P)≤ht P-d₀:=by
 apply ht_le.mpr
 intro d hd
 have h:=height_index (derivative_index hd)
 unfold grade at *
 rcases hi with rfl|rfl<;>simp at h<;>unfold d₀ at *<;>omega
end
/- QuartzGrade -/
section
variable{P Q:Panel}{d:Exp}{i:Fin 4}{m n:ℕ}
theorem divide_iff:xVar^n∣P↔ ∀d∈P.support,n≤d 2:=by
 constructor
 · rintro ⟨Q,rfl⟩ d hd
   obtain⟨a,ha,b,_,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
   rw[xVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
   rw[ha,Finsupp.add_apply,Finsupp.single_eq_same]
   exact Nat.le_add_right ..
 · intro h
   rw[P.as_sum]
   refine Finset.dvd_sum fun d hd=> ?_
   rw[monomial4]
   exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow _ (h d hd)) _) _) _
theorem coeff_zero_of_divide(h:xVar^n∣P)(hd:d 2<n):P.coeff d=0:=by
 by_contra he
 exact hd.not_ge (divide_iff.mp h d (mem_support_iff.mpr he))
theorem divide_partial(hi:i≠2)(h:xVar^n∣P):xVar^n∣pderiv i P:=by
 refine divide_iff.mpr fun d hd=> ?_
 have ht:=divide_iff.mp h _ (derivative_index hd)
 simpa[hi] using ht
theorem divide_mul(h:xVar^m∣P)(h':xVar^n∣Q):xVar^(m+n)∣P*Q:=by
 rw[pow_add]
 exact mul_dvd_mul h h'
theorem divide_cancel(h:xVar^(m+n)∣xVar^m*P):xVar^n∣P:=by
 rw[pow_add] at h
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero _))).mp h
theorem divide_x(h:xVar^(n+1)∣xVar*P):xVar^n∣P:=by
 rw[add_comm n 1] at h
 exact divide_cancel (m:=1) (by rw[pow_one];exact h)
theorem divide_product(h:xVar^n∣P)(hn:¬xVar^(n+1)∣P)
  (hh:xVar^m∣P*Q):xVar^(m-n)∣Q:=by
 obtain⟨R,rfl⟩:=h
 have hr:¬ xVar∣R:=by
  intro hc
  exact hn (by rw[pow_succ];exact mul_dvd_mul_left _ hc)
 rcases le_total n m with he|he
 · apply(prime_X (i:=(2:Fin 4))).pow_dvd_of_dvd_mul_left _ hr
   apply divide_cancel (m:=n)
   rw[Nat.add_sub_of_le he,←mul_assoc]
   exact hh
 · rw[Nat.sub_eq_zero_of_le he,pow_zero]
   exact one_dvd _
theorem divide_constant(c:L)(hc:c≠0)
  (h:xVar^n∣MvPolynomial.C c*P):xVar^n∣P:=by
 have he:P=MvPolynomial.C c⁻¹*(MvPolynomial.C c*P):=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
 rw[he]
 exact dvd_mul_of_dvd_right h _
def curtain(n:ℕ):Submodule L Panel:=(Ideal.span ({xVar^n}:Set Panel)).restrictScalars L
theorem mem_curtain:P∈curtain n↔xVar^n∣P:=Ideal.mem_span_singleton
def trim(n:ℕ):Panel →ₗ[L] Panel ⧸ curtain n:=(curtain n).mkQ
theorem trim_zero:trim n P=0↔xVar^n∣P:=
 (Submodule.Quotient.mk_eq_zero _).trans mem_curtain
theorem trim_add(h:xVar^n∣P-Q):trim n P=trim n Q:=
 sub_eq_zero.mp ((map_sub (trim n) P Q).symm.trans (trim_zero.mpr h))
end
/- QuartzChart -/
section
structure Frame where
 α:L
 c₀:L
 c₁:L
namespace Frame
variable(A:Frame)
def center:Panel:=MvPolynomial.C A.c₀+MvPolynomial.C A.c₁*zVar
def c(z:L):=A.c₀+A.c₁*z
def fromHere:Fin 4→ Panel:= ![A.center+xVar*uVar,uVar+xVar*vVar,
 xVar+MvPolynomial.C A.α,zVar]
def shift:Panel →ₐ[L] Panel:=bind₁ A.fromHere
@[simp] theorem shift_C (a:L):A.shift (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem shift_X (i:Fin 4):A.shift (MvPolynomial.X i)=A.fromHere i:=bind₁_X_right ..
@[simp] theorem shift_u:A.shift uVar=A.center+xVar*uVar:=A.shift_X _
@[simp] theorem shift_v:A.shift vVar=uVar+xVar*vVar:=A.shift_X _
@[simp] theorem shift_x:A.shift xVar=xVar+MvPolynomial.C A.α:=A.shift_X _
@[simp] theorem shift_z:A.shift zVar=zVar:=A.shift_X _
@[simp] theorem shift_center:A.shift A.center=A.center:=by
 rw[center,map_add,map_mul,shift_C,shift_C,shift_z]
theorem shift_shape(P:Panel):
  pderiv 0 (A.shift P) =
   xVar*A.shift (pderiv 0 P)+A.shift (pderiv 1 P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp only[shift_C,pderiv_C,map_zero,mul_zero,zero_add]
 | add P Q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | mul_X P j hp=>
  have ha:pderiv 0 (A.shift (MvPolynomial.X j)) =
    xVar*A.shift (pderiv 0 (MvPolynomial.X j))+A.shift (pderiv 1 (MvPolynomial.X j)):=by
   fin_cases j <;>
    simp[fromHere,center,xVar,uVar,vVar,zVar,pderiv_X]
  rw[map_mul,pderiv_mul,pderiv_mul,pderiv_mul,hp,ha]
  simp only[map_add,map_mul]
  ring
theorem shift_slope(P:Panel):pderiv 1 (A.shift P)=xVar*A.shift (pderiv 1 P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp only[shift_C,pderiv_C,map_zero,mul_zero]
 | add P Q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | mul_X P j hp=>
  have ha:pderiv 1 (A.shift (MvPolynomial.X j)) =
    xVar*A.shift (pderiv 1 (MvPolynomial.X j)):=by
   fin_cases j <;>
    simp[fromHere,center,xVar,uVar,vVar,zVar,pderiv_X]
  rw[map_mul,pderiv_mul,pderiv_mul,hp,ha]
  simp only[map_add,map_mul]
  ring
theorem shift₂{P:Panel}(hv:pderiv 1 (pderiv 1 P)=0):
  pderiv 0 (pderiv 0 (A.shift P)) =
   xVar^2*A.shift (pderiv 0 (pderiv 0 P)) +
   2*xVar*A.shift (pderiv 0 (pderiv 1 P)):=by
 have hx:pderiv 0 xVar=0:=by simp[xVar,pderiv_X]
 rw[shift_shape,map_add,pderiv_mul,hx,shift_shape,shift_shape,hv,map_zero,pderiv_comm 1 0 P]
 ring
theorem shift₃{P:Panel}(hv:pderiv 1 (pderiv 1 P)=0):
  pderiv 0 (pderiv 0 (pderiv 0 (A.shift P))) =
   xVar^3*A.shift (pderiv 0 (pderiv 0 (pderiv 0 P))) +
   3*xVar^2*A.shift (pderiv 0 (pderiv 0 (pderiv 1 P))):=by
 have hx:pderiv 0 xVar=0:=by simp[xVar,pderiv_X]
 have hh:pderiv 0 (2:Panel)=0:=by
  have hc:(MvPolynomial.C (2:L):Panel)=2:=map_ofNat _ _
  rw[←hc,pderiv_C]
 rw[A.shift₂ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,hx,hh,
  shift_shape,shift_shape,pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
  pderiv_comm 1 0 (pderiv 1 P),hv,map_zero,map_zero]
 ring
end Frame
end
/- QuartzMove -/
section
def scale:Panel →ₐ[L] Panel:=bind₁ ![xVar*uVar,uVar+xVar*vVar,xVar,zVar]
@[simp] theorem scale_C (a:L):scale (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem scale_X (i:Fin 4):
  scale (MvPolynomial.X i)= ![xVar*uVar,uVar+xVar*vVar,xVar,zVar] i:=bind₁_X_right ..
@[simp] theorem scale_u:scale uVar=xVar*uVar:=scale_X _
@[simp] theorem scale_v:scale vVar=uVar+xVar*vVar:=scale_X _
@[simp] theorem scale_x:scale xVar=xVar:=scale_X _
@[simp] theorem scale_z:scale zVar=zVar:=scale_X _
namespace Frame
variable(A:Frame)
def move:Panel →ₐ[L] Panel:=bind₁ ![uVar+A.center,vVar,xVar+MvPolynomial.C A.α,zVar]
@[simp] theorem move_C (a:L):A.move (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem move_X (i:Fin 4):
  A.move (MvPolynomial.X i)= ![uVar+A.center,vVar,xVar+MvPolynomial.C A.α,zVar] i:=bind₁_X_right ..
@[simp] theorem move_u:A.move uVar=uVar+A.center:=A.move_X _
@[simp] theorem move_v:A.move vVar=vVar:=A.move_X _
@[simp] theorem move_x:A.move xVar=xVar+MvPolynomial.C A.α:=A.move_X _
@[simp] theorem move_z:A.move zVar=zVar:=A.move_X _
@[simp] theorem move_center (B:Frame):A.move B.center=B.center:=by
 rw[center,map_add,map_mul,move_C,move_C,move_z]
def reverse:Frame:=⟨-A.α,-A.c₀,-A.c₁⟩
@[simp] theorem reverse_reverse:A.reverse.reverse=A:=by simp[reverse]
@[simp] theorem reverse_center:A.reverse.center= -A.center:=by
 simp[reverse,center,neg_mul,add_comm]
@[simp] theorem move_back (P:Panel):A.reverse.move (A.move P)=P:=by
 have he:A.reverse.move.comp A.move=AlgHom.id L Panel:=by
  ext i:1
  fin_cases i<;>simp[reverse,center,uVar,vVar,xVar,zVar]<;>ring
 exact DFunLike.congr_fun he _
theorem shift_scale(P:Panel):A.shift P=scale (A.move P):=by
 have he:A.shift=scale.comp A.move:=by
  ext i:1
  fin_cases i<;>simp[fromHere,center,uVar,vVar,xVar,zVar]<;>ring
 exact DFunLike.congr_fun he _
theorem move_wt(w:Fin 4→ℕ)(P:Panel){m:ℕ}
  (h:∀d∈P.support,d 0*max (w 0) (w 3)+d 1*w 1+d 2*w 2+d 3*w 3≤ m):
  weightedTotalDegree w (A.move P)≤ m:=by
 have hc:weightedTotalDegree w A.center≤w 3:=by
  refine(wt_add ..).trans (max_le ?_ ?_)
  · rw[weightedTotalDegree_C];exact Nat.zero_le _
  · refine(weightedTotalDegree_mul_le ..).trans ?_
    rw[weightedTotalDegree_C,zero_add,wt_var]
 have hu:weightedTotalDegree w (uVar+A.center)≤ max (w 0) (w 3):=by
  refine(wt_add ..).trans (max_le_max ?_ hc)
  rw[wt_var]
 have hx:weightedTotalDegree w (xVar+MvPolynomial.C A.α)≤w 2:=by
  refine(wt_add ..).trans ?_
  rw[wt_var,weightedTotalDegree_C,max_eq_left (Nat.zero_le _)]
 apply wt_subst
 intro d hd
 have hv:weightedTotalDegree w vVar≤w 1:=le_of_eq (wt_var ..)
 have hz:weightedTotalDegree w zVar≤w 3:=le_of_eq (wt_var ..)
 exact le_trans (Nat.add_le_add (Nat.add_le_add
  (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv))
  (Nat.mul_le_mul_left _ hx)) (Nat.mul_le_mul_left _ hz)) (h d hd)
theorem move_jdeg(P:Panel):jdeg (A.move P)≤jdeg P:=by
 apply A.move_wt
 intro d hd
 simpa using jdeg_index hd
theorem move_slope(P:Panel):degreeOf 1 (A.move P)≤degreeOf 1 P:=by
 rw[←weightedTotalDegree_piSingle]
 apply A.move_wt
 intro d hd
 have hh:d 1≤degreeOf 1 P:=degreeOf_le_iff.mp le_rfl _ hd
 simpa[Pi.single_apply] using hh
theorem move_seed(P:Panel):degreeOf 3 (A.move P)≤degreeOf 3 P+jdeg P:=by
 rw[←weightedTotalDegree_piSingle]
 apply A.move_wt
 intro d hd
 have hh:d 3≤degreeOf 3 P:=degreeOf_le_iff.mp le_rfl _ hd
 have hu:=jdeg_index hd
 simp
 omega
end Frame
end
/- QuartzRise -/
section
def rise(d:Exp):=d+Finsupp.single 2 (d 0+d 1)
theorem rise_inj:Function.Injective rise:=by
 intro d e h
 have h₀:=DFunLike.congr_fun h 0
 have h₁:=DFunLike.congr_fun h 1
 simp[rise] at h₀ h₁
 unfold rise at h
 rw[h₀,h₁] at h
 exact add_right_cancel h
def stretch(P:Panel):= ∑d∈P.support,monomial (rise d) (P.coeff d)
def high(P:Panel):= ∑d∈P.support,d 1•monomial (rise d) (P.coeff d)
variable{P:Panel}{d:Exp}{n:ℕ}
theorem coeff_stretch(hd:d∈P.support):(stretch P).coeff (rise d)=P.coeff d:=by
 rw[stretch,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
 intro e _ he
 rw[coeff_monomial,ite_eq_right (rise_inj.ne he)]
theorem coeff_high(hd:d∈P.support)(h:d 1=1):
  (high P).coeff (rise d)=P.coeff d:=by
 rw[high,coeff_sum,sum_eq_single_of_mem d hd,h,one_smul,coeff_monomial,ite_eq_left rfl]
 intro e _ he
 rw[coeff_smul,coeff_monomial,ite_eq_right (rise_inj.ne he),smul_zero]
theorem scale_mono(h:d 1≤1)(c:L):
  vVar*pderiv 1 (scale (monomial d c))=d 1•monomial (rise d) c ∧
  xVar*monomial (rise d) c =
   xVar*scale (monomial d c)-uVar*pderiv 1 (scale (monomial d c)):=by
 rw[rise,monomial_add_single,monomial4]
 simp only[map_mul,map_pow,scale_C,scale_u,scale_v,scale_x,scale_z]
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hd|hd <;>
  simp[hd,vVar,uVar,xVar,zVar,pderiv_X,pow_add,mul_pow] <;>
  (try constructor)<;>ring
theorem scale_top(h:degreeOf 1 P≤1):
  vVar*pderiv 1 (scale P)=high P ∧
  xVar*stretch P=xVar*scale P-uVar*pderiv 1 (scale P):=by
 have he:scale P= ∑d∈P.support,scale (monomial d (P.coeff d)):=by
  rw[←map_sum,←P.as_sum]
 rw[he,map_sum,high,stretch,mul_sum,mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
 constructor
 · exact sum_congr rfl fun d hd=>(scale_mono (degreeOf_le_iff.mp h d hd) _).1
 · exact sum_congr rfl fun d hd=>(scale_mono (degreeOf_le_iff.mp h d hd) _).2
theorem scale_bottom(h:degreeOf 1 P≤1)(hq:xVar^(n+1)∣scale P)
  (hd:d∈P.support):
  n≤d 2+d 0+d 1∧(d 1=1→n≤d 2+d 0):=by
 obtain⟨ha,hb⟩:=scale_top h
 have hp:=divide_partial (i:=1) Dp hq
 have hs:xVar^n∣stretch P:=
  divide_x (hb.symm ▸ dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _))
 have hh:xVar^(n+1)∣high P:=ha ▸ dvd_mul_of_dvd_right hp _
 constructor
 · have he:rise d∈(stretch P).support:=
    mem_support_iff.mpr ((coeff_stretch hd).symm ▸ mem_support_iff.mp hd)
   simpa[rise,add_assoc] using divide_iff.mp hs _ he
 · intro hv
   have he:rise d∈(high P).support:=
    mem_support_iff.mpr ((coeff_high hd hv).symm ▸ mem_support_iff.mp hd)
   have hb':=divide_iff.mp hh _ he
   simp[rise,hv] at hb'
   omega
end
/- QuartzContact -/
section
def mixed(P:Panel):=pderiv 0 (pderiv 1 P)
def tip(P:Panel):=pderiv 0 (mixed P)
theorem flat{P:Panel}(hv:degreeOf 1 P≤1):pderiv 1 (pderiv 1 P)=0:=
 pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
  ((degreeOf_pderiv_le_sub_one 1 P).trans (by omega)))
theorem mixed_ht(P:Panel):ht (mixed P)≤ht P-2*d₀:=by
 have h₀:=ht_partial 0 (.inl rfl) (pderiv 1 P)
 have h₁:=ht_partial 1 (.inr rfl) P
 rw[show 2*d₀=d₀+d₀ by ring, ←Nat.sub_sub]
 exact h₀.trans (Nat.sub_le_sub_right h₁ _)
theorem tip_ht(P:Panel):ht (tip P)≤ht P-3*d₀:=by
 have h₀:=ht_partial 0 (.inl rfl) (mixed P)
 have h₁:=mixed_ht P
 rw[show 3*d₀=2*d₀+d₀ by ring, ←Nat.sub_sub]
 exact h₀.trans (Nat.sub_le_sub_right h₁ _)
theorem mixed_deg(P:Panel):jdeg (mixed P)≤jdeg P-2:=by
 have h₀:=jdeg_partial 0 (.inl rfl) (pderiv 1 P)
 have h₁:=jdeg_partial 1 (.inr rfl) P
 unfold mixed
 omega
theorem tip_deg(P:Panel):jdeg (tip P)≤jdeg P-3:=by
 have h₀:=jdeg_partial 0 (.inl rfl) (mixed P)
 have h₁:=mixed_deg P
 unfold tip
 omega
namespace Frame
variable{A:Frame}{P:Panel}
theorem mixed_dvd₂(hv:degreeOf 1 P≤1)(hq:xVar^2∣A.shift P):
  xVar^1∣A.shift (mixed P):=by
 have hh:=divide_partial (i:=0) Dp (divide_partial (i:=0) Dp hq)
 rw[A.shift₂ (flat hv)] at hh
 have hu:=(dvd_add_right (dvd_mul_right _ _)).mp hh
 rw[mul_comm (2:Panel),mul_assoc] at hu
 have hc:(2:L)≠0:=by
  change ((2:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 refine divide_constant _ hc ?_
 rw[show(MvPolynomial.C (2:L):Panel)=2 from map_ofNat _ _]
 exact divide_x hu
theorem tip_dvd₃(hv:degreeOf 1 P≤1)(hq:xVar^3∣A.shift P):
  xVar^1∣A.shift (tip P):=by
 have hh:=divide_partial (i:=0) Dp
  (divide_partial (i:=0) Dp (divide_partial (i:=0) Dp hq))
 rw[A.shift₃ (flat hv)] at hh
 have hu:=(dvd_add_right (dvd_mul_right _ _)).mp hh
 rw[mul_comm (3:Panel),mul_assoc] at hu
 have hc:(3:L)≠0:=by
  change ((3:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 refine divide_constant _ hc ?_
 rw[show(MvPolynomial.C (3:L):Panel)=3 from map_ofNat _ _]
 exact divide_cancel (m:=2) hu
theorem mixed_dvd₄(hv:degreeOf 1 P≤1)(hq:xVar^4∣A.shift P):
  xVar^2∣A.shift (mixed P):=by
 have hh:=divide_partial (i:=1) Dp hq
 rw[shift_slope] at hh
 have hu:=divide_partial (i:=0) Dp (divide_x (n:=3) hh)
 rw[shift_shape,flat hv,map_zero,add_zero] at hu
 exact divide_x hu
end Frame
end
end Pressure
end
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
/- QuartzSheet -/
section
abbrev Row:=MvPolynomial (Fin 2) L
abbrev Ex:=Fin 2 →₀ ℕ
def powers(n:ℕ×ℕ):Ex:=Finsupp.equivFunOnFinite.symm ![n.1,n.2]
@[simp] theorem powers₀ (a:ℕ×ℕ):powers a 0=a.1:=rfl
@[simp] theorem powers₁ (a:ℕ×ℕ):powers a 1=a.2:=rfl
theorem powers_inj:Function.Injective powers:=by
 intro x y h
 exact Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
def points(u v:ℕ):Finset Ex:=((range u) ×ˢ (range v)).image powers
variable{u v w n:ℕ}{d:Ex}{P Q:Row}
theorem mem_points:d∈points u v↔d 0<u∧d 1<v:=by
 simp only[points,mem_image,mem_product,mem_range]
 constructor
 · rintro ⟨a,ha,rfl⟩
   exact ha
 · intro h
   refine⟨(d 0,d 1),h,?_⟩
   ext i
   fin_cases i<;>rfl
def rect(u v:ℕ):Submodule L Row:=restrictSupport L ↑(points u v)
theorem mem_rect:P∈rect u v↔ ∀d∈P.support,d 0<u∧d 1<v:=by
 simp only[rect,mem_restrictSupport_iff,Set.subset_def,mem_coe,mem_points]
instance rect_finite (u v:ℕ):Module.Finite L (rect u v):=by
 exact MvPolynomial.restrictSupport_finite (points u v).finite_toSet
theorem rect_finrank(u v:ℕ):finrank L (rect u v)=u*v:=by
 rw[rect,finrank_restrictSupport_finset,points,card_image_of_injective _ powers_inj,
  card_product,card_range,card_range]
theorem rect_of_degree(h₀:degreeOf 0 P<u)(h₁:degreeOf 1 P<v):P∈rect u v:=
 mem_rect.mpr fun _ hd=>⟨(le_degreeOf_of_mem_support 0 hd).trans_lt h₀,
  (le_degreeOf_of_mem_support 1 hd).trans_lt h₁⟩
theorem degree_of_rect(h:P∈rect u v)(hp:P≠0):
  degreeOf 0 P<u∧degreeOf 1 P<v:=by
 obtain⟨m,hm⟩:=support_nonempty.mpr hp
 obtain⟨a,b⟩:=mem_rect.mp h m hm
 rw[degreeOf_eq_sup,degreeOf_eq_sup]
 exact⟨(Finset.sup_lt_iff ((Nat.zero_le _).trans_lt a)).mpr fun d hd=>(mem_rect.mp h d hd).1,
  (Finset.sup_lt_iff ((Nat.zero_le _).trans_lt b)).mpr fun d hd=>(mem_rect.mp h d hd).2⟩
theorem rect_mul(h:P∈rect u v)(h₀:u=0∨degreeOf 0 Q+u≤w)
  (h₁:v=0∨degreeOf 1 Q+v≤n):Q*P∈rect w n:=by
 by_cases hp:P=0
 · simp[hp]
 obtain⟨a,b⟩:=degree_of_rect h hp
 refine rect_of_degree ((degreeOf_mul_le ..).trans_lt ?_) ((degreeOf_mul_le ..).trans_lt ?_)
 · omega
 · omega
variable{T:Type} [AddCommGroup T][Module L T]
structure Clause(T:Type) [AddCommGroup T] [Module L T] where
 width:ℕ
 height:ℕ
 cols:ℕ
 rows:ℕ
 factor:Row
 ne:factor≠0
 horizontal:cols=0∨degreeOf 0 factor+cols≤width
 vertical:rows=0∨degreeOf 1 factor+rows≤height
 lhs:T →ₗ[L] Row
 shape:∀a,lhs a∈rect width height
namespace Clause
def cost(c:Clause T):=c.width*c.height-c.cols*c.rows
abbrev source(c:Clause T):= ↥(rect c.cols c.rows)
abbrev target(c:Clause T):= ↥(rect c.width c.height)
variable{ι:Type}
def combine(C:ι→ Clause T):
  (T×((i:ι)→(C i).source)) →ₗ[L] ((i:ι)→(C i).target) where
 toFun p i:=⟨(C i).lhs p.1-(C i).factor*(p.2 i).val,
  Submodule.sub_mem _ ((C i).shape _)
   (rect_mul (p.2 i).property (C i).horizontal (C i).vertical)⟩
 map_add' p q:=by
  ext i:1
  apply Subtype.ext
  simp only[Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add,mul_add]
  abel
 map_smul' a p:=by
  ext i:1
  apply Subtype.ext
  simp only[Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,map_smul,
   RingHom.id_apply,smul_sub,mul_smul_comm]
theorem select[Fintype ι][Module.Finite L T](C:ι→ Clause T)
  (hc: ∑i,(C i).cost<finrank L T):
  ∃a:T,a≠0∧ ∀i,(C i).factor∣(C i).lhs a:=by
 have hd:finrank L ((i:ι)→(C i).target) <
   finrank L (T×((i:ι)→(C i).source)):=by
  rw[finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  simp only[target,source,rect_finrank]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
  rw[←sum_add_distrib]
  exact sum_le_sum fun i _=>by unfold cost;omega
 obtain⟨⟨a,b⟩,hab,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=combine C) hd)
 have he (i:ι):(C i).lhs a=(C i).factor*(b i).val:=by
  have:=congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hab) i)
  exact sub_eq_zero.mp this
 refine⟨a,?_,fun i=>⟨(b i).val,he i⟩⟩
 intro ha
 apply hn
 refine Prod.ext ha ?_
 funext i
 apply Subtype.ext
 exact(mul_eq_zero.mp ((he i).symm.trans (ha ▸ map_zero _))).resolve_left (C i).ne
end Clause
end
/- QuartzSeries -/
section
abbrev Ix(B C:ℕ):=Fin (B+1)×Fin (C+1)
abbrev Series(B C D h:ℕ):=
 (i:Ix B C)→ ↥(Polynomial.degreeLT L (h-D*(i.1:ℕ)))
instance finite_lt (n:ℕ):Module.Finite L (Polynomial.degreeLT L n):=
 Module.Finite.equiv (Polynomial.degreeLTEquiv L n).symm
variable{B C D h:ℕ}
theorem dimension(B C D h:ℕ):
  finrank L (Series B C D h) =
   (C+1) * ∑j:Fin (B+1),(h-D*(j:ℕ)):=by
 rw[finrank_pi_fintype,Fintype.sum_prod_type,mul_sum]
 refine sum_congr rfl fun j _=> ?_
 simp only[LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv L _),finrank_pi,Fintype.card_fin,
  sum_const,card_univ,smul_eq_mul]
def read(Q:Series B C D h)(u:Polynomial L)(z:L):Polynomial L:=
 ∑i,(Q i).val*u^(i.1:ℕ)*Polynomial.C z^(i.2:ℕ)
theorem read_degree(Q:Series B C D h){u:Polynomial L}(z:L)(hu:u.natDegree≤D):
  (read Q u z).degree<h:=by
 rw[←Polynomial.mem_degreeLT]
 refine Submodule.sum_mem _ fun i _=> ?_
 rw[Polynomial.mem_degreeLT]
 by_cases hz:(Q i).val=0
 · simp[hz]
 have hr:=(Polynomial.natDegree_lt_iff_degree_lt hz).mpr
  (Polynomial.mem_degreeLT.mp (Q i).property)
 have h₁:=Polynomial.natDegree_mul_le (p:=(Q i).val) (q:=u^(i.1:ℕ))
 rw[Polynomial.natDegree_pow] at h₁
 have h₂:=Nat.mul_le_mul_left (i.1:ℕ) hu
 rw[Nat.mul_comm _ D] at h₂
 refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
 have hn:=Polynomial.natDegree_mul_le (p:=(Q i).val*u^(i.1:ℕ))
  (q:=Polynomial.C z^(i.2:ℕ))
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_C] at hn
 omega
def key(i:Ix B C):Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm
 ![(i.1:ℕ),0,0,(i.2:ℕ)]
theorem key_inj:Function.Injective (key (B:=B) (C:=C)):=by
 intro x y hxy
 exact Prod.ext (Fin.ext (DFunLike.congr_fun hxy 0)) (Fin.ext (DFunLike.congr_fun hxy 3))
def law(Q:Series B C D h):Law:=
 ∑i,monomial (key i) (algebraMap (Polynomial L) XField (Q i).val)
theorem law_ne{Q:Series B C D h}(hQ:Q≠0):law Q≠0:=by
 intro he
 apply hQ
 funext i
 apply Subtype.ext
 apply RatFunc.algebraMap_injective L
 have hc:=congrArg (fun P:Law=>P.coeff (key i)) he
 change (law Q).coeff (key i)=(0:Law).coeff (key i) at hc
 rw[law,coeff_sum,sum_eq_single_of_mem i (mem_univ _),coeff_monomial,ite_eq_left rfl] at hc
 · change algebraMap (Polynomial L) XField (Q i).val=algebraMap (Polynomial L) XField 0
   rw[map_zero]
   exact hc
 · intro j hj hne
   rw[coeff_monomial,ite_eq_right (fun h=>hne (key_inj h))]
theorem law_lim(Q:Series B C D h)(j:Fin 4)(n:ℕ)
  (hk:∀i:Ix B C,key i j≤n):degreeOf j (law Q)≤n:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i _=> ?_)
 by_cases hn:algebraMap (Polynomial L) XField (Q i).val=0
 · simp[hn]
 · rw[degreeOf_monomial_eq _ _ hn]
   exact hk i
theorem law_degree(Q:Series B C D h):
  degreeOf 0 (law Q)≤B∧degreeOf 1 (law Q)=0∧degreeOf 2 (law Q)=0 ∧
  degreeOf 3 (law Q)≤C:=
 ⟨law_lim Q _ _ fun i=>Nat.le_of_lt_succ i.1.isLt,
  Nat.eq_zero_of_le_zero (law_lim Q _ _ fun _=>le_rfl),
  Nat.eq_zero_of_le_zero (law_lim Q _ _ fun _=>le_rfl),
  law_lim Q _ _ fun i=>Nat.le_of_lt_succ i.2.isLt⟩
theorem law_eval(Q:Series B C D h)(g:Decoders)(z:K):
  eval (Curve.scalarPoint g z) (law Q) =
   algebraMap (Polynomial L) XField (read Q (liftPoly (g z)) (algebraMap K L z)):=by
 rw[law,read,map_sum,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four,
  map_mul,map_mul,map_pow,map_pow,RatFunc.algebraMap_C]
 change _*(physical (g z)^(i.1:ℕ)*(0:XField)^0*0^0 *
  seed z^(i.2:ℕ))=_
 rw[pow_zero,mul_one,mul_one,←mul_assoc]
 rfl
end
/- QuartzBand -/
section
abbrev Wall:=Polynomial Row
def Band(s u v:ℕ)(P:Wall):Prop:=
 ∀j,degreeOf 0 (P.coeff j)≤u+s*j∧degreeOf 1 (P.coeff j)≤v
variable{s u v w n:ℕ}{P Q:Wall}
theorem Band.mono(hP:Band s u v P)(hu:u≤w)(hv:v≤n):Band s w n P:=
 fun j=>⟨(hP j).1.trans (Nat.add_le_add_right hu _),(hP j).2.trans hv⟩
theorem Band.add(hP:Band s u v P)(hQ:Band s u v Q):Band s u v (P+Q):=by
 intro j
 rw[Polynomial.coeff_add]
 exact⟨(degreeOf_add_le ..).trans (max_le (hP j).1 (hQ j).1),
  (degreeOf_add_le ..).trans (max_le (hP j).2 (hQ j).2)⟩
theorem Band.sum{ι:Type}(S:Finset ι)(f:ι→ Wall)
  (hF:∀i∈S,Band s u v (f i)):Band s u v (∑i∈S,f i):=by
 intro j
 rw[Polynomial.finsetSum_coeff]
 exact⟨(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=>(hF i hi j).1),
  (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=>(hF i hi j).2)⟩
theorem Band.mul(hP:Band s u v P)(hQ:Band s w n Q):
  Band s (u+w) (v+n) (P*Q):=by
 intro j
 rw[Polynomial.coeff_mul]
 constructor
 · refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=> ?_)
   refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (hP i.1).1 (hQ i.2).1).trans ?_)
   rw[←mem_antidiagonal.mp hi,Nat.mul_add]
   omega
 · exact(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i _=>
    (degreeOf_mul_le ..).trans (Nat.add_le_add (hP i.1).2 (hQ i.2).2))
theorem Band.C{R:Row}(h₀:degreeOf 0 R≤u)(h₁:degreeOf 1 R≤v):
  Band s u v (Polynomial.C R):=by
 intro j
 cases j with
 | zero=>simpa using And.intro h₀ h₁
 | succ j=>simp
theorem Band.pow(hP:Band s u v P)(e:ℕ):Band s (u*e) (v*e) (P^e):=by
 induction e with
 | zero=>
  rw[pow_zero,mul_zero,mul_zero,←map_one Polynomial.C]
  exact Band.C (by simp) (by simp)
 | succ j ih=>
  rw[pow_succ,Nat.mul_succ,Nat.mul_succ]
  exact ih.mul hP
def axis:Wall:=Polynomial.C (MvPolynomial.X 0)
def label:Wall:=Polynomial.C (MvPolynomial.X 1)
def tangent(c:L):Wall:=Polynomial.C (MvPolynomial.C c)+axis*Polynomial.X
theorem axis_band:Band s 1 0 axis:=
 Band.C (R:=MvPolynomial.X 0) (degreeOf_X_self 0).le
  (degreeOf_X_of_ne (show(1:Fin 2)≠0 by decide)).le
theorem label_band:Band s 0 1 label:=
 Band.C (R:=MvPolynomial.X 1)
  (degreeOf_X_of_ne (show(0:Fin 2)≠1 by decide)).le (degreeOf_X_self 1).le
theorem tangent_band(c:L):Band 1 0 0 (tangent c):=by
 refine Band.add (Band.C (by simp) (by simp)) ?_
 intro j
 rw[axis,Polynomial.coeff_C_mul_X]
 by_cases hj:j=1
 · rw[ite_eq_left hj,hj,degreeOf_X_self,degreeOf_X_of_ne Dp]
   exact⟨le_rfl,le_rfl⟩
 · simp[hj]
theorem scalar_band(s:ℕ)(P:Polynomial L):Band s 0 0 (P.map MvPolynomial.C):=by
 intro j
 simp[Polynomial.coeff_map]
end
/- QuartzWall -/
section
variable{B C D h:ℕ}
def site(α:L)(u:Wall)(Q:Series B C D h):Wall:=
 ∑i,((Polynomial.taylor α (Q i).val).map MvPolynomial.C) *
  u^(i.1:ℕ)*label^(i.2:ℕ)
theorem site_band{u:Wall}{s v:ℕ}(hu:Band s v 0 u)
  (α:L)(Q:Series B C D h):Band s (v*B) C (site α u Q):=by
 refine Band.sum _ _ fun i _=> ?_
 refine Band.mono (((scalar_band s (Polynomial.taylor α (Q i).val)).mul
  (hu.pow (i.1:ℕ))).mul (label_band.pow (i.2:ℕ))) ?_ ?_
 · simpa only[zero_mul,zero_add,add_zero] using Nat.mul_le_mul_left v (Nat.le_of_lt_succ i.1.isLt)
 · simpa only[zero_mul,zero_add,one_mul] using Nat.le_of_lt_succ i.2.isLt
def row(α:L)(u:Wall)(j:ℕ):Series B C D h →ₗ[L] Row where
 toFun Q:=(site α u Q).coeff j
 map_add' P Q:=by
  simp only[site,Pi.add_apply,Submodule.coe_add,map_add,Polynomial.map_add,
   add_mul,sum_add_distrib,Polynomial.coeff_add]
 map_smul' a Q:=by
  simp only[site,Pi.smul_apply,Submodule.coe_smul,map_smul,RingHom.id_apply]
  simp only[Polynomial.smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_C,mul_assoc]
  rw[←mul_sum,Polynomial.coeff_C_mul,MvPolynomial.smul_eq_C_mul]
theorem row_slope(α c:L)(j:ℕ)(Q:Series B C D h):
  row α (tangent c) j Q∈rect (j+1) (C+1):=by
 have ha:=site_band (tangent_band c) α Q j
 simp only[zero_mul,zero_add,add_zero,one_mul] at ha
 exact rect_of_degree (Nat.lt_succ_of_le ha.1) (Nat.lt_succ_of_le ha.2)
theorem row_value(α:L)(j:ℕ)(Q:Series B C D h):
  row α axis j Q∈rect (B+1) (C+1):=by
 have ha:=site_band (s:=0) axis_band α Q j
 simp only[zero_mul,zero_add,add_zero,one_mul] at ha
 exact rect_of_degree (Nat.lt_succ_of_le ha.1) (Nat.lt_succ_of_le ha.2)
end
end Sheet
end
end Quartz71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPour -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
section
variable{B C D h:ℕ}
def fall(u:Polynomial L)(z:L):Row →+* Polynomial L:=
 eval₂Hom Polynomial.C ![u,Polynomial.C z]
def pour(u:Polynomial L)(z:L):Wall →+* Polynomial L:=
 Polynomial.eval₂RingHom (fall u z) Polynomial.X
theorem pour_C(u:Polynomial L)(z:L)(R:Row):
  pour u z (Polynomial.C R)=fall u z R:=Polynomial.eval₂_C ..
theorem pour_X(u:Polynomial L)(z:L):
  pour u z Polynomial.X=Polynomial.X:=Polynomial.eval₂_X ..
theorem pour_axis(u:Polynomial L)(z:L):pour u z axis=u:=by
 rw[axis,pour_C,fall,eval₂Hom_X']
 rfl
theorem pour_label(u:Polynomial L)(z:L):pour u z label=Polynomial.C z:=by
 rw[label,pour_C,fall,eval₂Hom_X']
 rfl
theorem pour_tangent(u:Polynomial L)(z c:L):
  pour u z (tangent c)=Polynomial.C c+u*Polynomial.X:=by
 rw[tangent,map_add,map_mul,pour_axis,pour_X,pour_C,fall,eval₂Hom_C]
theorem pour_scalar(u:Polynomial L)(z:L)(P:Polynomial L):
  pour u z (P.map MvPolynomial.C)=P:=by
 have hh:(fall u z).comp MvPolynomial.C=Polynomial.C:=
  RingHom.ext fun a=>eval₂Hom_C ..
 rw[pour,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_map,hh,Polynomial.eval₂_C_X]
theorem pour_site(Q:Series B C D h)(u f:Polynomial L)(z α:L)(t:Wall)
  (ht:pour u z t=Polynomial.taylor α f):
  pour u z (site α t Q)=Polynomial.taylor α (read Q f z):=by
 rw[site,read,map_sum,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[map_mul,map_mul,map_pow,map_pow,pour_label,pour_scalar,ht,
  Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_pow,
  Polynomial.taylor_C]
theorem fall_base(u:Polynomial L)(z:L)(P:Row):
  (fall u z P).eval 0=eval ![u.eval 0,z] P:=by
 have ht:(Polynomial.evalRingHom (0:L)).comp Polynomial.C=RingHom.id L:=
  RingHom.ext fun a=>Polynomial.eval_C
 have hw:(fun i=>Polynomial.evalRingHom (0:L) (![u,Polynomial.C z] i)) =
   ![u.eval 0,z]:=by
  funext i
  fin_cases i
  · rfl
  · exact Polynomial.eval_C
 change (Polynomial.evalRingHom (0:L)) (fall u z P)=_
 rw[fall,map_eval₂Hom,ht,hw]
 rfl
theorem fall_dvd{u:Polynomial L}{z:L}{P:Row}
  (hh:eval ![u.eval 0,z] P=0):Polynomial.X∣fall u z P:=by
 rw[Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,fall_base]
 exact hh
theorem pour_order{u:Polynomial L}{z:L}{m:ℕ}{P:Wall}
  (ht:∀j< m,Polynomial.X^(m-j)∣fall u z (P.coeff j)):
  Polynomial.X^m∣pour u z P:=by
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 refine Finset.dvd_sum fun j _=> ?_
 rw[map_mul,map_pow,pour_C,pour_X]
 by_cases hj:j< m
 · have he:=mul_dvd_mul (ht j hj) (dvd_refl (Polynomial.X^j))
   rwa[←pow_add,Nat.sub_add_cancel hj.le] at he
 · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_of_not_gt hj)) _
end
section
variable{B C D h m v e s r:ℕ}
/- QuartzStation -/
section
structure Station(s r e:ℕ) where
 x:L
 y:L
 slope:Bool
 G:Row
 nz:G≠0
 dx:degreeOf 0 G≤ if slope then s else r
 dz:degreeOf 1 G≤e
def offset (y : L) : Row := MvPolynomial.X 0 - MvPolynomial.C y
theorem offset_ne(y:L):offset y≠0:=by
 intro he
 have h:(MvPolynomial.X 0:Row)=MvPolynomial.C y:=sub_eq_zero.mp he
 have ht:=degreeOf_X_self (R:=L) (0:Fin 2)
 rw[h,degreeOf_C] at ht
 exact Nat.zero_ne_one ht
theorem offset_deg₀(y:L):degreeOf 0 (offset y)≤1:=by
 exact(degreeOf_sub_le ..).trans (max_le (degreeOf_X_self _).le (by simp))
theorem offset_deg₁(y:L):degreeOf 1 (offset y)≤0:=by
 exact(degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne Dp).le (by simp))
namespace Station
variable(A:Station s r e)
def covers(f:Polynomial L)(z:L):Prop:=
 if A.slope then
  f.eval A.x=A.y→eval ![f.derivative.eval A.x,z] A.G=0
 else
  f.eval A.x≠A.y→eval ![f.eval A.x,z] A.G=0
def extra(v:ℕ):ℕ:=if A.slope then 0 else v
def orders(m v:ℕ):=m+A.extra v
def width(B j:ℕ):=if A.slope then j+1 else B+1
def power(m v j:ℕ):=if A.slope then m-j else v-j
def charge(m v j:ℕ):=
 if A.slope then s*(m-j) else (m+v-j)+r*(v-j)
def factor(m v j:ℕ):Row:=
 if A.slope then A.G^(m-j) else offset A.y^(m+v-j)*A.G^(v-j)
theorem factor_ne(m v j:ℕ):A.factor m v j≠0:=by
 unfold factor
 split
 · exact pow_ne_zero _ A.nz
 · exact mul_ne_zero (pow_ne_zero _ (offset_ne A.y)) (pow_ne_zero _ A.nz)
theorem factor_degree0(m v j:ℕ):
  degreeOf 0 (A.factor m v j)≤A.charge m v j:=by
 unfold factor charge
 have ha:=A.dx
 split
 · rename_i hA
   rw[ite_eq_left hA] at ha
   exact(degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_comm ..))
 · rename_i hA
   rw[ite_eq_right hA] at ha
   refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ ?_)
   · exact(degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ (offset_deg₀ A.y)).trans_eq
      (Nat.mul_one _))
   · exact(degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_comm ..))
theorem factor_degree1(m v j:ℕ):
  degreeOf 1 (A.factor m v j)≤A.power m v j*e:=by
 unfold factor power
 split
 · exact(degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.dz)
 · refine(degreeOf_mul_le ..).trans ?_
   have hv:=(degreeOf_pow_le 1 (offset A.y) (m+v-j)).trans
    (Nat.mul_le_mul_left _ (offset_deg₁ A.y))
   rw[mul_zero] at hv
   exact(Nat.add_le_add hv ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.dz))).trans_eq
    (Nat.zero_add _)
def base:Wall:=if A.slope then tangent A.y else axis
def clause(B C D h m v j:ℕ):Clause (Series B C D h) where
 width:=A.width B j
 height:=C+1
 cols:=A.width B j-A.charge m v j
 rows:=C+1-A.power m v j*e
 factor:=A.factor m v j
 ne:=A.factor_ne m v j
 horizontal:=by have:=A.factor_degree0 m v j;omega
 vertical:=by have:=A.factor_degree1 m v j;omega
 lhs:=row A.x A.base j
 shape:=by
  intro Q
  unfold base width
  split
  · exact row_slope _ _ _ _
  · exact row_value _ _ _
def satisfies(m v:ℕ)(Q:Series B C D h):Prop:=
 ∀j<A.orders m v,A.factor m v j∣(site A.x A.base Q).coeff j
end Station
end
/- QuartzOrder -/
section
theorem remove_taylor{f:Polynomial L}{x:L}
  (hd:Polynomial.X^m∣Polynomial.taylor x f):
  (Polynomial.X-Polynomial.C x)^m∣f:=by
 obtain⟨g,hg⟩:=hd
 refine⟨Polynomial.taylor (-x) g,Polynomial.taylor_injective x ?_⟩
 rw[Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
  Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero]
 exact hg
theorem taylor_slope{f:Polynomial L}{x y:L}(h:f.eval x=y):
  ∃u:Polynomial L,Polynomial.C y+u*Polynomial.X=Polynomial.taylor x f ∧
   u.eval 0=f.derivative.eval x:=by
 have hd:Polynomial.X∣Polynomial.taylor x f-Polynomial.C y:=by
  rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.taylor_coeff_zero,
   Polynomial.coeff_C_zero,h,sub_self]
 obtain⟨u,hu⟩:=hd
 rw[mul_comm] at hu
 refine⟨u,?_,?_⟩
 · rw[←hu,add_sub_cancel]
 · have hh:=congrArg (fun P:Polynomial L=>P.coeff 1) hu
   change (Polynomial.taylor x f-Polynomial.C y).coeff 1=(u*Polynomial.X).coeff 1 at hh
   rw[Polynomial.coeff_sub,Polynomial.taylor_coeff_one,Polynomial.coeff_C,
    Polynomial.coeff_mul_X,Polynomial.coeff_zero_eq_eval_zero] at hh
   simpa using hh.symm
theorem taylor_0(x:L)(f:Polynomial L):(Polynomial.taylor x f).eval 0=f.eval x:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero,Polynomial.taylor_coeff_zero]
namespace Station
variable{A:Station s r e}{Q:Series B C D h}{f:Polynomial L}{z:L}
theorem slope_hit(hs:A.slope=true)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.x=A.y):
  (Polynomial.X-Polynomial.C A.x)^m∣read Q f z:=by
 obtain⟨u,hu,hv⟩:=taylor_slope hh
 have hp:pour u z A.base=Polynomial.taylor A.x f:=by
  rw[base,ite_eq_left hs,pour_tangent]
  exact hu
 have hc:Polynomial.X∣fall u z A.G:=by
  apply fall_dvd
  rw[hv]
  rw[covers,ite_eq_left hs] at ht
  exact ht hh
 apply remove_taylor
 rw[←pour_site Q u f z A.x A.base hp]
 apply pour_order
 intro j hj
 have he:=hq j (by simpa[orders,extra,hs] using hj)
 rw[factor,ite_eq_left hs] at he
 have hm:=map_dvd (fall u z) he
 rw[map_pow] at hm
 exact(pow_dvd_pow_of_dvd hc _).trans hm
theorem value_hit(hs:A.slope=false)(hq:A.satisfies m v Q)(hh:f.eval A.x=A.y)
  (z:L):
  (Polynomial.X-Polynomial.C A.x)^(m+v)∣read Q f z:=by
 let u:=Polynomial.taylor A.x f
 have hp:pour u z A.base=Polynomial.taylor A.x f:=by
  simp only[base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
 have hc:Polynomial.X∣fall u z (offset A.y):=by
  apply fall_dvd
  rw[offset,map_sub,eval_X,eval_C]
  change u.eval 0-A.y=0
  exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
 apply remove_taylor
 rw[←pour_site Q u f z A.x A.base hp]
 apply pour_order
 intro j hj
 have he:=hq j (by simpa[orders,extra,hs] using hj)
 simp only[factor,hs,Bool.false_eq_true,ite_false] at he
 have hm:=map_dvd (fall u z) he
 rw[map_mul,map_pow] at hm
 exact(dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _).trans hm
theorem value_miss(hs:A.slope=false)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.x≠A.y):
  (Polynomial.X-Polynomial.C A.x)^v∣read Q f z:=by
 let u:=Polynomial.taylor A.x f
 have hp:pour u z A.base=Polynomial.taylor A.x f:=by
  simp only[base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
 have hc:Polynomial.X∣fall u z A.G:=by
  apply fall_dvd
  rw[show u.eval 0=f.eval A.x from taylor_0 ..]
  simp only[covers,hs,Bool.false_eq_true,ite_false] at ht
  exact ht hh
 apply remove_taylor
 rw[←pour_site Q u f z A.x A.base hp]
 apply pour_order
 intro j hj
 have he:=hq j (by simp only[orders,extra,hs,Bool.false_eq_true,ite_false];omega)
 simp only[factor,hs,Bool.false_eq_true,ite_false] at he
 have hm:=map_dvd (fall u z) he
 rw[map_mul,map_pow,map_pow] at hm
 exact(dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc _) _).trans hm
def contact(A:Station s r e)(m v:ℕ)(f:Polynomial L):=
 (if f.eval A.x=A.y then m else 0)+A.extra v
theorem vanish(ht:A.covers f z)(hq:A.satisfies m v Q):
  (Polynomial.X-Polynomial.C A.x)^(A.contact m v f)∣read Q f z:=by
 unfold contact extra
 cases hs:A.slope<;>by_cases hh:f.eval A.x=A.y
 · simpa only[hh,ite_true,Bool.false_eq_true,ite_false] using value_hit hs hq hh z
 · simpa only[hh,ite_false,zero_add,Bool.false_eq_true] using value_miss hs ht hq hh
 · simpa only[hh,ite_true,add_zero] using slope_hit hs ht hq hh
 · simp[hh]
end Station
end
end
end Sheet
end
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
/- QuartzSample -/
section
def insert(u v:Polynomial L)(z:L):Panel →+* Polynomial L:=
 eval₂Hom Polynomial.C ![u,v,Polynomial.X,Polynomial.C z]
def sample(f:Polynomial L)(z:L):=insert f f.derivative z
theorem insert_monomial(u v:Polynomial L)(z:L)(d:Exp)(a:L):
  insert u v z (monomial d a)=Polynomial.C a *
   (u^(d 0)*v^(d 1)*Polynomial.X^(d 2)*Polynomial.C z^(d 3)):=by
 rw[insert,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
 rfl
theorem insert_C(u v:Polynomial L)(z a:L):
  insert u v z (MvPolynomial.C a)=Polynomial.C a:=eval₂Hom_C ..
theorem insert_X(u v:Polynomial L)(z:L):
  insert u v z xVar=Polynomial.X:=eval₂Hom_X' ..
theorem insert_Z(u v:Polynomial L)(z:L):
  insert u v z zVar=Polynomial.C z:=eval₂Hom_X' ..
theorem insert_U(u v:Polynomial L)(z:L):insert u v z uVar=u:=eval₂Hom_X' ..
theorem insert_V(u v:Polynomial L)(z:L):insert u v z vVar=v:=eval₂Hom_X' ..
theorem sample_degree{f:Polynomial L}(hf:f.natDegree≤d₀)(z:L)(P:Panel):
  (sample f z P).natDegree≤ht P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 rw[sample,insert_monomial]
 refine(Polynomial.natDegree_C_mul_le ..).trans
  (Polynomial.natDegree_mul_le.trans (le_trans ?_ (height_index hd)))
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_C,mul_zero,add_zero,grade]
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_X_pow]
 refine Nat.add_le_add_right (Polynomial.natDegree_mul_le.trans ?_) _
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_pow,Nat.mul_add,Nat.mul_comm d₀,
  Nat.mul_comm d₀]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _
  ((Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le ..).trans hf)))
theorem sample_fixed{P:Panel}(hp:jdeg P=0)(f g:Polynomial L)(z:L):
  sample f z P=sample g z P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=(jdeg_index hd).trans hp.le
 rw[sample,sample,insert_monomial,insert_monomial,show d 0=0 by omega,show d 1=0 by omega]
 simp
namespace Frame
variable(A:Frame)
def hit(f:Polynomial L)(z:L):=f.eval A.α=A.c z
theorem insert_center(u v:Polynomial L)(z:L):
  insert u v z A.center=Polynomial.C (A.c z):=by
 rw[center,c,map_add,map_mul,insert_C,insert_C,insert_Z,map_add,map_mul]
theorem at_hit{f:Polynomial L}{z:L}(hh:A.hit f z):
  ∃u v:Polynomial L, ∀P:Panel,
   insert u v z (A.shift P)=Polynomial.taylor A.α (sample f z P):=by
 obtain⟨u,hu,_⟩:=Sheet.taylor_slope (show f.eval A.α=A.c z from hh)
 let v:=u.derivative
 have hv:u+Polynomial.X*v=Polynomial.taylor A.α f.derivative:=by
  rw[Polynomial.taylor_derivative,←hu,map_add,Polynomial.derivative_C,
   Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,zero_add,add_comm,mul_comm]
 have he:(insert u v z).comp A.shift.toRingHom =
   (Polynomial.taylorAlgHom A.α).toRingHom.comp (sample f z):=by
  apply ringHom_ext
  · intro a
    change insert u v z (A.shift (MvPolynomial.C a)) =
     Polynomial.taylor A.α (sample f z (MvPolynomial.C a))
    rw[shift_C,insert_C,sample,insert_C,Polynomial.taylor_C]
  · intro i
    change insert u v z (A.shift (MvPolynomial.X i))=Polynomial.taylor A.α (sample f z (MvPolynomial.X i))
    fin_cases i
    · change insert u v z (A.shift uVar)=Polynomial.taylor A.α (sample f z uVar)
      rw[shift_u,map_add,map_mul,insert_center,insert_X,insert_U,sample,insert_U,mul_comm,hu]
    · change insert u v z (A.shift vVar)=Polynomial.taylor A.α (sample f z vVar)
      rw[shift_v,map_add,map_mul,insert_U,insert_X,insert_V,sample,insert_V,hv]
    · change insert u v z (A.shift xVar)=Polynomial.taylor A.α (sample f z xVar)
      rw[shift_x,map_add,insert_X,insert_C,sample,insert_X,Polynomial.taylor_X]
    · change insert u v z (A.shift zVar)=Polynomial.taylor A.α (sample f z zVar)
      rw[shift_z,insert_Z,sample,insert_Z,Polynomial.taylor_C]
 exact⟨u,v,fun P=>DFunLike.congr_fun he P⟩
theorem contact_at{f:Polynomial L}{z:L}(hh:A.hit f z){P:Panel}{m:ℕ}
  (hp:xVar^m∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^m∣sample f z P:=by
 obtain⟨u,v,hu⟩:=A.at_hit hh
 apply Sheet.remove_taylor
 rw[←hu]
 have hm:=map_dvd (insert u v z) hp
 rwa[map_pow,insert_X] at hm
theorem contact_fixed{f:Polynomial L}{z:L}{P:Panel}{m:ℕ}
  (hp:xVar^m∣A.shift P)(hj:jdeg P=0):
  (Polynomial.X-Polynomial.C A.α)^m∣sample f z P:=by
 rw[sample_fixed hj f (Polynomial.C (A.c z))]
 exact A.contact_at Polynomial.eval_C hp
end Frame
end
namespace Plan
/- QuartzMerit -/
section
variable{a b x₀ x₁ x₂ t₀ t₁ t₂ n₀ n₁ n₂ r:ℤ}(p:Plan)
theorem time_i(ht:interpolate a b t₀ t₁ t₂):
  interpolate a b (p.time t₀) (p.time t₁) (p.time t₂):=
 (interpolate.const ..).add ((ht.sub (interpolate.const ..)).mul _)
theorem big_i(ht:interpolate a b t₀ t₁ t₂):
  interpolate a b (p.big t₀) (p.big t₁) (p.big t₂):=
 (((p.time_i ht).mul _).sub (interpolate.const ..)).sub
  ((((interpolate.const ..).sub ht).mulR _).add (ht.mulR _))
theorem bill_i(hx:interpolate a b x₀ x₁ x₂)(ht:interpolate a b t₀ t₁ t₂)
  (hn:interpolate a b n₀ n₁ n₂):
  interpolate a b (p.bill x₀ t₀ n₀) (p.bill x₁ t₁ n₁) (p.bill x₂ t₂ n₂):=
 (((((interpolate.const ..).sub hn).mulR _).add ((hn.sub hx).mulR _)).add
  ((hx.sub ht).mulR _)).add (ht.mulR _)
theorem small_c(ha:0≤a)(hb:0≤b)(hx:interpolate a b x₀ x₁ x₂)
  (ht:interpolate a b t₀ t₁ t₂):
  (a+b)*p.small x₂ t₂≤a*p.small x₀ t₀+b*p.small x₁ t₁:=
 active_convex _ _ ha hb (((p.time_i ht).sub (interpolate.const ..)).sub hx)
theorem pass{p:Plan}(hr:0≤r)(ha:0≤a)(hb:0≤b)(hab:0<a+b)
  (hx:interpolate a b x₀ x₁ x₂)(ht:interpolate a b t₀ t₁ t₂)
  (hn:interpolate a b n₀ n₁ n₂)
  (h₀:100≤p.merit r x₀ t₀ n₀)(h₁:100≤p.merit r x₁ t₁ n₁):
  100≤p.merit r x₂ t₂ n₂:=by
 have hu:=(p.big_i ht).mul p.k
 have hv:=(p.bill_i hx ht hn).mul r
 have hw:=mul_le_mul_of_nonneg_left (p.small_c ha hb hx ht) hr
 apply le_of_mul_le_mul_left _ hab
 have hq:=add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₁ hb)
 unfold merit at hq ⊢
 unfold interpolate at hu hv
 linarith only[hu,hv,hw,hq]
theorem area_mono{B w m n:ℕ}(h:m≤n):area B w m≤area B w n:=
 sum_le_sum fun _ _=>sum_le_sum fun _ _=>by omega
theorem merit_mono(hr:0≤r){x t j k:ℤ}(hk:j≤k):
  p.merit r x t k≤p.merit r x t j:=by
 unfold merit
 apply sub_le_sub_left
 apply mul_le_mul_of_nonneg_left _ hr
 apply sub_le_sub_left
 have hh:area (p.B-3) (p.w-1) (p.m-2)≤area (p.B-3) (p.w-1) (p.m-1):=
  area_mono (by omega)
 have ht:=mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (sub_nonneg.mpr hk)
 unfold bill
 linarith only[ht]
theorem between{l u z:ℤ}:interpolate (u-z) (z-l) l u z:=by
 unfold interpolate
 ring
def ends(p:Plan)(r x:ℤ):Prop:=
 100≤p.merit r x 0 (min sites (far+x))∧100≤p.merit r x x far ∧
  (slack≤x→100≤p.merit r x (x-slack) sites)
instance (r x:ℤ):Decidable (p.ends r x):=by unfold ends;infer_instance
theorem ends_pass(hr:0≤r){l u x:ℤ}(hl:l≤x)(hu:x≤u)
  (hs:u≤ slack∨slack≤l)(ha:p.ends r l)(hb:p.ends r u):p.ends r x:=by
 by_cases he:l=u
 · rwa[show x=u by omega]
 have hp:0<u-x+(x-l):=by omega
 have main {a b c:ℤ} (ht:interpolate (u-x) (x-l) a b c) {e f g:ℤ}
   (hn:interpolate (u-x) (x-l) e f g):=
  pass (p:=p) hr (sub_nonneg.mpr hu) (sub_nonneg.mpr hl) hp
   (between (l:=l) (u:=u) (z:=x)) ht hn
 have hmid:=main between (interpolate.const _ _ far) ha.2.1 hb.2.1
 rcases hs with hs|hs
 · have h₀:=main (interpolate.const _ _ 0) ((interpolate.const _ _ far).add between)
   have h₁:=ha.1
   have h₂:=hb.1
   rw[min_eq_right (by unfold sites far slack at *;omega)] at h₁ h₂
   refine⟨?_,hmid,?_⟩
   · rw[min_eq_right (by unfold sites far slack at *;omega)]
     exact h₀ h₁ h₂
   · intro hx
     rw[show x=u by omega]
     exact hb.2.2 (by omega)
 · have h₀:=main (interpolate.const _ _ 0) (interpolate.const _ _ sites)
   have h₁:=ha.1
   have h₂:=hb.1
   rw[min_eq_left (by unfold sites far slack at *;omega)] at h₁ h₂
   refine⟨?_,hmid,fun _=> ?_⟩
   · rw[min_eq_left (by unfold sites far slack at *;omega)]
     exact h₀ h₁ h₂
   · exact main (between.sub (interpolate.const _ _ slack)) (interpolate.const _ _ sites)
      (ha.2.2 hs) (hb.2.2 (by omega))
end
/- QuartzVertices -/
section
variable{x t n r:ℤ}{p:Plan}
theorem ends.pass_t(hr:0≤r)(he:p.ends r x)(ht:0≤t)(hx:t≤x)
  (hn:n≤ sites)(hb:n+t≤far+x):100≤p.merit r x t n:=by
 have zero:100≤p.merit r x 0 n:=he.1.trans (p.merit_mono hr (le_min hn (by omega)))
 by_cases ht₀:t=0
 · exact ht₀.symm ▸ zero
 have heq:(far:ℤ)+slack=sites:=by decide
 by_cases h:x≤ slack
 · refine le_trans (b:=p.merit r x t (far+x-t)) ?_ (p.merit_mono hr (by omega))
   refine pass hr (show 0≤x-t by omega) (show 0≤t-0 by omega) (by omega)
    (interpolate.const ..) between ?_ he.1 he.2.1
   rw[min_eq_right (by omega)]
   unfold interpolate
   ring
 have hm:=he.2.2 (by omega)
 by_cases h':t≤x-slack
 · refine le_trans (b:=p.merit r x t sites) ?_ (p.merit_mono hr hn)
   have h₀:=he.1
   rw[min_eq_left (by omega)] at h₀
   exact pass hr (show 0≤x-slack-t by omega) (show 0≤t-0 by omega) (by omega)
    (interpolate.const ..) between (interpolate.const ..) h₀ hm
 · refine le_trans (b:=p.merit r x t (far+x-t)) ?_ (p.merit_mono hr (by omega))
   refine pass hr (show 0≤x-t by omega) (show 0≤t-(x-slack) by omega) (by
    unfold slack;omega) (interpolate.const ..) between ?_ hm he.2.1
   rw[←heq]
   unfold interpolate
   ring
def checked(p:Plan)(x:ℤ):=p.ends (p.k-1:ℤ) x∧p.ends p.k x
instance (x:ℤ):Decidable (p.checked x):=by unfold checked;infer_instance
theorem checked_pass{l u:ℤ}(hp:p.regular)(hl:l≤x)(hu:x≤u)
  (hs:u≤ slack∨slack≤l)(ha:p.checked l)(hb:p.checked u):p.checked x:=by
 have hk:=hp.2.2.2.2.2.2.2.2.1
 exact⟨p.ends_pass (by omega) hl hu hs ha.1 hb.1,p.ends_pass (by omega) hl hu hs ha.2 hb.2⟩
theorem checked.margin(hc:p.checked x)(hp:p.regular)
  (ht:0≤t)(hx:t≤x)(hn:n≤ sites)(hb:n+t≤far+x)
  {E R:ℤ}(hE:0≤E)(hr₀:(p.k-1:ℤ)*E≤R)(hr₁:R≤p.k*E):
  100*E≤(p.k*E)*p.big t-R*(p.small x t-p.bill x t n):=by
 have hk:=hp.2.2.2.2.2.2.2.2.1
 have h₀:=mul_le_mul_of_nonneg_right (hc.1.pass_t (by omega) ht hx hn hb) hE
 have h₁:=mul_le_mul_of_nonneg_right (hc.2.pass_t (by omega) ht hx hn hb) hE
 unfold merit at h₀ h₁
 by_cases hu:0≤p.small x t-p.bill x t n
 · have hh:=mul_le_mul_of_nonneg_right hr₁ hu
   linarith only[h₁,hh]
 · have hh:=mul_le_mul_of_nonpos_right hr₀ (le_of_not_ge hu)
   linarith only[h₀,hh]
def first:Plan:=⟨36,7,26,17,11⟩
def second:Plan:=⟨32,5,22,15,16⟩
def third:Plan:=⟨28,4,19,13,21⟩
def fourth:Plan:=⟨25,3,17,11,26⟩
theorem first_ok:first.regular :=Dp
theorem second_ok:second.regular :=Dp
theorem third_ok:third.regular :=Dp
theorem fourth_ok:fourth.regular :=Dp
end
end Plan
end Pressure
end
end Quartz71
end
/- QuartzCertificate -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
namespace Pressure
namespace Plan
theorem first_0:first.checked 0 :=Kq
theorem first_slack:first.checked slack :=Kq
theorem first_115:first.checked 113100 :=Kq
theorem second_115:second.checked 113100 :=Kq
theorem second_155:second.checked 146500 :=Kq
theorem third_155:third.checked 146500 :=Kq
theorem third_180:third.checked 174575 :=Kq
theorem fourth_180:fourth.checked 174575 :=Kq
theorem fourth_cap:fourth.checked cap :=Kq
theorem choose{x:ℤ}(hx:0≤x)(hc:x≤cap):∃p:Plan,p.regular∧p.checked x:=by
 by_cases h₀:x≤ slack
 · exact⟨first,first_ok,checked_pass first_ok hx h₀ (.inl le_rfl) first_0 first_slack⟩
 by_cases h₁:x≤113100
 · exact⟨first,first_ok,checked_pass first_ok (le_of_not_ge h₀) h₁
    (.inr le_rfl) first_slack first_115⟩
 by_cases h₂:x≤146500
 · exact⟨second,second_ok,checked_pass second_ok (le_of_not_ge h₁) h₂
    (.inr Dp) second_115 second_155⟩
 by_cases h₃:x≤174575
 · exact⟨third,third_ok,checked_pass third_ok (le_of_not_ge h₂) h₃
    (.inr Dp) third_155 third_180⟩
 exact⟨fourth,fourth_ok,checked_pass fourth_ok (le_of_not_ge h₃) hc
  (.inr Dp) fourth_180 fourth_cap⟩
end Plan
end Pressure
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
/- QuartzTally -/
section
def cnt(q:I→ℕ)(n:ℕ):=(univ.filter fun i=>n≤q i).card
theorem indicator(q:I→ℕ)(n:ℕ)(j:ℤ):
  (∑i,if n≤q i then j else 0)=cnt q n*j:=by
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 rfl
theorem area_bound(B w m:ℕ):area B w m≤(B+1)*((w+1)*m):=by
 calc
  _≤ ∑_l∈range (B+1),(w+1)*m:=by
   refine sum_le_sum fun l _=> ?_
   calc
    _≤ ∑_j∈range (min l w+1),m:=sum_le_sum fun j _=>by omega
    _≤_:=by
     rw[sum_const,smul_eq_mul,card_range]
     exact Nat.mul_le_mul_right _ (by omega)
  _=_:=by rw[sum_const,smul_eq_mul,card_range]
namespace Plan
variable(p:Plan)(q:I→ℕ)
def timeNat(t:ℕ):=p.m*target+p.u*t-p.u*misses
def need(d:ℕ):=if 4≤d then p.m+p.u else p.m
def fullFee(q:I→ℕ):= ∑i,area p.B p.w (p.need (q i))
def subFee(q:I→ℕ):= ∑i,area (p.B-3) (p.w-1) (p.need (q i)-q i)
theorem limits(hp:p.regular):p.B≤36∧p.w≤7∧p.u≤26∧17≤p.m∧p.m+p.u≤43:=by
 unfold regular at hp
 omega
theorem time_nat(hp:p.regular)(t:ℕ):(p.timeNat t:ℤ)=p.time t:=by
 obtain⟨_,_,hu,hm,_⟩:=p.limits hp
 have hv:p.u*misses≤p.m*target+p.u*t:=by unfold misses target;omega
 rw[timeNat,Int.ofNat_sub hv,time]
 push_cast
 ring
theorem upper_helper(hp:p.regular){ι:Type} [Fintype ι](q:ι→ℕ)
  (hc:Fintype.card ι=262144):
  (∑i,area p.B p.w (p.need (q i)))≤3336568832 ∧
  (∑i,area (p.B-3) (p.w-1) (p.need (q i)-q i))≤3336568832:=by
 have bound (f:ι→ℕ) (hf:∀i,f i≤37*(8*43)): ∑i,f i≤3336568832:=by
  have h₀:=sum_le_sum (s:=univ) (fun i _=>hf i)
  rw[sum_const,card_univ,hc,smul_eq_mul] at h₀
  exact h₀
 obtain⟨hb,hw,_,_,hu⟩:=p.limits hp
 have hn (v:ℕ):p.need v≤43:=by unfold need;split<;>omega
 constructor
 · refine bound _ fun i=>(area_bound p.B p.w (p.need (q i))).trans ?_
   exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (hn _))
 · refine bound _ fun i=>(area_bound (p.B-3) (p.w-1) (p.need (q i)-q i)).trans ?_
   exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (hn _)))
theorem fee_upper(hp:p.regular):
  p.fullFee q≤3336568832∧p.subFee q≤3336568832:=
 p.upper_helper hp q (by rw[IRSProfile.card_index])
theorem full_sum:
  (p.fullFee q:ℤ) =
  (sites-(cnt q 4:ℤ))*area p.B p.w p.m +
   (cnt q 4:ℤ)*area p.B p.w (p.m+p.u):=by
 let a:ℤ:=area p.B p.w p.m
 let b:ℤ:=area p.B p.w (p.m+p.u)
 have hs (i:I):(area p.B p.w (p.need (q i)):ℤ) =
   a+(if 4≤q i then b-a else 0):=by
  unfold need
  split<;>simp[a,b]
 rw[fullFee,Nat.cast_sum]
 simp_rw [hs]
 rw[sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,nsmul_eq_mul,indicator]
 unfold a b sites
 ring
theorem sub_lower(hq:∀i,q i≤4):
  p.bill (cnt q 3) (cnt q 4) (cnt q 2)≤(p.subFee q:ℤ):=by
 let a:ℤ:=area (p.B-3) (p.w-1) (p.m-1)
 let b:ℤ:=area (p.B-3) (p.w-1) (p.m-2)
 let c:ℤ:=area (p.B-3) (p.w-1) (p.m-3)
 let d:ℤ:=area (p.B-3) (p.w-1) (p.m+p.u-4)
 have hs (i:I):a+(if 2≤q i then b-a else 0)+(if 3≤q i then c-b else 0) +
   (if 4≤q i then d-c else 0)≤(area (p.B-3) (p.w-1) (p.need (q i)-q i):ℤ):=by
  rcases show q i=0∨q i=1∨q i=2∨q i=3∨q i=4 by
   have:=hq i;omega with h|h|h|h|h
  · simp only[h,need,show ¬4≤0 by decide,show ¬2≤0 by decide,show ¬3≤0 by decide,
     ite_false,add_zero,Nat.sub_zero]
    exact Int.ofNat_le.mpr (area_mono (by omega))
  · simp[h,need,a]
  · simp[h,need,b]
  · simp[h,need,c]
  · simp[h,need,d]
 have ht:=sum_le_sum (s:=univ) (fun i _=>hs i)
 rw[sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
  IRSProfile.card_index,nsmul_eq_mul,indicator,indicator,indicator] at ht
 rw[subFee,Nat.cast_sum]
 unfold a b c d at ht
 unfold bill sites
 push_cast at ht ⊢
 linarith only[ht]
end Plan
end
/- QuartzCount -/
section
def layers(B w L₀:ℕ):= ∑l∈range (B+1),(min l w+1)*(L₀-d₀*l)
theorem layers_eq(B w L₀ gap:ℕ):
  (layers B w (L₀-gap):ℤ)=active B w ((L₀:ℤ)-gap):=by
 rw[layers,Nat.cast_sum,active]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_mul]
 congr 1
 have hd:((d₀*i:ℕ):ℤ)=(d₀:ℤ)*i:=Nat.cast_mul ..
 omega
theorem layers_lower(B w L₀:ℕ):
  (cols B w:ℤ)*L₀-(d₀:ℤ)*weights B w≤layers B w L₀:=by
 rw[cols,weights,layers,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,sum_mul,mul_sum,
  ←sum_sub_distrib]
 refine sum_le_sum fun l _=> ?_
 have hu:(L₀:ℤ)-d₀*(l:ℤ)≤((L₀-d₀*l:ℕ):ℤ):=by
  have:((d₀*l:ℕ):ℤ)=(d₀:ℤ)*l:=by norm_cast
  omega
 have hh:=mul_le_mul_of_nonneg_left hu (show 0≤((min l w+1:ℕ):ℤ) by positivity)
 rw[Nat.cast_mul,Nat.cast_mul]
 linarith only[hh]
namespace Plan
variable(p:Plan){q:I→ℕ}
theorem bill_mono{x y t n:ℤ}(h:y≤x):p.bill x t n≤p.bill y t n:=by
 have hh:area (p.B-3) (p.w-1) (p.m-3)≤area (p.B-3) (p.w-1) (p.m-2):=
  area_mono (by omega)
 have ht:=mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (sub_nonneg.mpr h)
 unfold bill
 linarith only[ht]
theorem small_fee(hq:∀i,q i≤4){x:ℕ}(hx:cnt q 3≤x):
  p.bill x (cnt q 4) (cnt q 2)≤(p.subFee q:ℤ):=
 (p.bill_mono (Int.ofNat_le.mpr hx)).trans (p.sub_lower q hq)
theorem big_fee(hp:p.regular)(q:I→ℕ):
  p.big (cnt q 4)≤(layers p.B p.w (p.timeNat (cnt q 4)):ℤ)-p.fullFee q:=by
 rw[big,←p.time_nat hp,←p.full_sum]
 exact sub_le_sub (layers_lower ..) le_rfl
theorem small_fee_exact(hp:p.regular)(x t:ℕ):
  p.small x t=(layers (p.B-3) (p.w-1) (p.timeNat t-(3*d₀+x)):ℤ):=by
 rw[layers_eq,small,p.time_nat hp]
 push_cast
 rw[sub_add_eq_sub_sub]
end Plan
end
/- QuartzBalance -/
section
namespace Plan
variable{E R x:ℕ}{p:Plan}{q:I→ℕ}
theorem checked.balance(hp:p.regular)(hc:p.checked x)(hq:∀i,q i≤4)
  (hn:cnt q 2+cnt q 4≤far+x)(hx:cnt q 3≤x)
  (hE:42614129160≤E)(hr:(p.k-1)*E≤R)(hR:R≤p.k*E):
  R*layers (p.B-3) (p.w-1) (p.timeNat (cnt q 4)-(3*d₀+x)) +
   (p.k*E+p.B)*p.fullFee q <
  p.k*E*layers p.B p.w (p.timeNat (cnt q 4))+(R-p.B)*p.subFee q:=by
 have hx':cnt q 4≤x:=by
  refine le_trans (b:=cnt q 3) ?_ hx
  apply card_le_card
  intro i hi
  obtain⟨h₀,h₁⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨h₀,le_trans (by decide:3≤4) h₁⟩
 have hc₂:cnt q 2≤ sites:=by
  refine le_trans (card_filter_le ..) ?_
  rw[card_univ,IRSProfile.card_index]
 have hk:=hp.2.2.2.2.2.2.2.2.1
 have hkb:(p.k:ℤ)-1=(↑(p.k-1):ℤ):=by omega
 have hrg:R≥p.B:=by
  have hu:p.B≤36:=hp.2.1
  have ht:=Nat.mul_le_mul_right E (show 1≤p.k-1 by omega)
  rw[one_mul] at ht
  omega
 have hmar:=hc.margin hp (t:=(cnt q 4:ℤ)) (n:=(cnt q 2:ℤ))
  (E:=(E:ℤ)) (R:=(R:ℤ)) (by positivity) (by exact_mod_cast hx')
  (by exact_mod_cast hc₂) (by exact_mod_cast hn) (by positivity)
  (by rw[hkb];exact_mod_cast hr) (by exact_mod_cast hR)
 rw[p.small_fee_exact hp] at hmar
 have hbig:=mul_le_mul_of_nonneg_left (p.big_fee hp q)
  (show 0≤(p.k:ℤ)*E by positivity)
 have hs:=mul_le_mul_of_nonneg_left (p.small_fee hq hx) (Int.natCast_nonneg R)
 have hpay:(p.B:ℤ)*(p.fullFee q+(p.subFee q:ℤ))<100*E:=by
  obtain⟨h₀,h₁⟩:=p.fee_upper q hp
  have hb:=hp.2.1
  have ht:p.B*(p.fullFee q+p.subFee q)<100*E:=
   (Nat.mul_le_mul hb (Nat.add_le_add h₀ h₁)).trans_lt (by omega)
  exact_mod_cast ht
 apply Int.ofNat_lt.mp
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
  Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Int.ofNat_sub hrg]
 linarith only[hmar,hbig,hs,hpay]
end Plan
end
/- QuartzPlanCost -/
section
theorem cnt_le(q:I→ℕ)(j:ℕ):cnt q j≤ sites:=by
 refine le_trans (card_filter_le ..) ?_
 rw[card_univ,IRSProfile.card_index]
theorem layers_mono{B w h₁ h₂:ℕ}(h:h₁≤h₂):layers B w h₁≤layers B w h₂:=
 sum_le_sum fun i _=>Nat.mul_le_mul_left _ (by omega)
theorem admissible_plan{E e s:ℕ}{q:I→ℕ}
  (hE:42614129160≤E)(he:e≤E)(hq:∀i,q i≤4)
  (hn:cnt q 2+cnt q 4≤far+s)(hx:cnt q 3≤ s):
  ∃p:Plan,p.regular ∧
   let L₀:=p.timeNat (cnt q 4)
   let S:=p.k*E
   let R:=S-e
   R*layers (p.B-3) (p.w-1) (L₀-(3*d₀+s))+(S+p.B)*p.fullFee q <
    S*layers p.B p.w L₀+(R-p.B)*p.subFee q:=by
 let x:=min s cap
 obtain⟨p,hp,hc⟩:=Plan.choose (x:=x) (by positivity)
  (Int.ofNat_le.mpr (min_le_right ..))
 refine⟨p,hp,?_⟩
 have hn':cnt q 2+cnt q 4≤far+x:=by
  have:=cnt_le q 2
  have:=cnt_le q 4
  unfold x sites far cap at *
  omega
 have hx':cnt q 3≤x:=le_min hx ((cnt_le q 3).trans Dp)
 have hk:=hp.2.2.2.2.2.2.2.2.1
 have hr:(p.k-1)*E≤p.k*E-e:=by rw[Nat.sub_mul,one_mul];omega
 have ht:=hc.balance hp hq hn' hx' hE hr (Nat.sub_le ..)
 have hl:p.timeNat (cnt q 4)-(3*d₀+s)≤p.timeNat (cnt q 4)-(3*d₀+x):=
  Nat.sub_le_sub_left (Nat.add_le_add_left (min_le_left ..) _) _
 exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (layers_mono hl)) _) ht
namespace Plan
theorem regular.degree_limits{p:Plan}(hp:p.regular):2≤p.degree∧p.degree≤50:=by
 unfold degree regular at *
 omega
theorem regular.price{p:Plan}(hp:p.regular){E M:ℕ}
  (hE:42614129160≤E)(hc:10000*M≤10000*p.degree +
   10000*((p.k+p.w)*E+p.degree)+89000*(p.degree-1)*((p.k+p.w)*E+p.degree)):
  M≤7910*E:=by
 have hh:=hp.degree_limits
 have ht:=hp.2.2.2.2.2.2.2.2.2.2
 have hu:=Nat.mul_le_mul_right E ht
 have hv:(10+89*(p.degree-1))*p.degree≤(10+89*49)*50:=
  Nat.mul_le_mul (by omega) hh.2
 linarith only[hc,hu,hv,hh.2,hE]
end Plan
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem count_resultant(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {p:Plan}(hp:p.regular){E:ℕ}(hE:42614129160≤E){R:Law}
  (hn:R≠0)(hv:degreeOf 1 R=0)(hc:degreeOf 2 R=0)
  (hu:degreeOf 0 R≤p.degree)(hz:degreeOf 3 R≤(p.k+p.w)*E+p.degree)
  (he:∀z∈Γ,eval (Curve.scalarPoint g z) R=0):Γ.card≤7910*E:=
 hp.price hE (h.scalar_small hΓ hn hv hc hu hz hp.degree_limits.1
  (hp.degree_limits.2.trans Dp) he)
end
/- QuartzMarks -/
section
structure Profile(A:I→Frame) (P:Panel) (q:I→ℕ):Prop where
 cap:∀i,q i≤4
 vanish:∀i,xVar^(q i)∣(A i).shift P
 exactOrder:∀i, ¬ xVar^(q i+1)∣(A i).shift P
def score(A:I→Frame)(f:Polynomial L)(z:L):=
 (univ.filter fun i=>(A i).hit f z).card
def lost(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):=
 (univ.filter fun i=>4≤q i∧ ¬(A i).hit f z).card
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:Polynomial L}{z:L}
theorem degree_floor(ha:Function.Injective fun i=>(A i).α)(hf:f.natDegree≤d₀)
  (hn:sample f z P≠0)(m:I→ℕ)
  (hm:∀i,(Polynomial.X-Polynomial.C (A i).α)^(m i)∣sample f z P):
  ∑i,m i≤ht P:=by
 let b (i:I):=(Polynomial.X-Polynomial.C (A i).α)^m i
 have hd:(∏i,b i)∣sample f z P:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hd':=(Polynomial.natDegree_le_of_dvd hd hn).trans (sample_degree hf _ _)
 rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hd'
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem tip_cap(hh:Profile A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (tip P)≠0)
  (hx:jdeg P≤3)(hv:degreeOf 1 P≤1):
  cnt q 3≤ht P-3*d₀:=by
 have hz:=Nat.eq_zero_of_le_zero ((tip_deg P).trans (by omega))
 refine le_trans ?_ (tip_ht P)
 unfold cnt
 rw[Finset.card_filter]
 apply degree_floor ha hf hn
 intro i
 split
 · rename_i hi
   exact(A i).contact_fixed ((A i).tip_dvd₃ hv
    ((pow_dvd_pow _ hi).trans (hh.vanish i))) hz
 · rw[pow_zero]
   exact one_dvd _
def strength(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ)(i:I):=
 if (A i).hit f z then (if 2≤q i then 1 else 0)+(if 4≤q i then 1 else 0) else 0
theorem strength_generic{ι:Type} [Fintype ι](q:ι→ℕ)(h:ι→ Prop)
  [DecidablePred h]:
  (univ.filter fun i=>2≤q i).card+(univ.filter fun i=>4≤q i).card +
  (univ.filter h).card ≤
  (∑i,if h i then (if 2≤q i then 1 else 0)+(if 4≤q i then 1 else 0) else 0) +
  Fintype.card ι+(univ.filter fun i=>4≤q i∧ ¬h i).card:=by
 have ht:Fintype.card ι=(∑_:ι,1:ℕ):=by rw[sum_const,card_univ,smul_eq_mul,mul_one]
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,ht,
  ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 by_cases hi:h i <;>
  simp only[hi,not_true_eq_false,not_false_eq_true,and_false,and_true,↓reduceIte] <;>
  split_ifs<;>omega
theorem strength_sum(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):
  cnt q 2+cnt q 4+score A f z≤(∑i,strength A f z q i)+sites+lost A f z q:=by
 have he:=strength_generic q (fun i=>(A i).hit f z)
 rw[IRSProfile.card_index] at he
 exact he
theorem mixed_cap(hh:Profile A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (mixed P)≠0)
  (hv:degreeOf 1 P≤1)(hs:target≤ score A f z)(hl:lost A f z q≤ misses):
  cnt q 2+cnt q 4≤far+(ht P-3*d₀):=by
 have hu: ∑i,strength A f z q i≤ht (mixed P):=by
  apply degree_floor ha hf hn
  intro i
  by_cases hi:(A i).hit f z
  · refine(A i).contact_at hi ?_
    rw[strength,ite_eq_left hi]
    by_cases h₄:4≤q i
    · rw[ite_eq_left (show 2≤q i by omega),ite_eq_left h₄]
      exact(A i).mixed_dvd₄ hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
    · rw[ite_eq_right h₄,add_zero]
      split
      · rename_i h₂
        exact(A i).mixed_dvd₂ hv ((pow_dvd_pow _ h₂).trans (hh.vanish i))
      · rw[pow_zero];exact one_dvd _
  · rw[strength,ite_eq_right hi,pow_zero];exact one_dvd _
 have he:=strength_sum A f z q
 have hm:=hu.trans (mixed_ht P)
 unfold d₀ sites target misses far at *
 omega
end
/- QuartzBoundary -/
section
variable{P Q:Panel}{d:Exp}
theorem deg_dvd(i:Fin 4)(h:P∣Q)(hn:Q≠0):degreeOf i P≤degreeOf i Q:=by
 obtain⟨R,rfl⟩:=h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
 exact Nat.le_add_right ..
namespace Frame
variable(A:Frame)
theorem move_nonzero(hn:P≠0):A.move P≠0:=by
 intro hh
 have he:=congrArg A.reverse.move hh
 rw[A.move_back,map_zero] at he
 exact hn he
theorem boundary(hi:Irreducible P)(hv:degreeOf 1 P=1):
  ∃d∈(A.move P).support,d 2=0:=by
 by_contra! hn
 have hh:xVar^1∣A.move P:=divide_iff.mpr fun d hd=>Nat.pos_of_ne_zero (hn d hd)
 rw[pow_one] at hh
 have hc:=map_dvd A.reverse.move hh
 rw[A.move_back] at hc
 rcases hi.dvd_iff.mp hc with hu|hu
 · have hx:=hu.map A.move
   have he:A.move (A.reverse.move xVar)=xVar:=by
    simpa only[reverse_reverse] using A.reverse.move_back xVar
   rw[he] at hx
   exact(prime_X (i:=(2:Fin 4))).not_isUnit hx
 · have hz:=(deg_dvd 1 hu.dvd (A.reverse.move_nonzero (X_ne_zero 2))).trans
    (A.reverse.move_slope xVar)
   rw[hv,xVar] at hz
   simp[degreeOf_X] at hz
theorem boundary_order{n:ℕ}(hu:jdeg P≤3)(hv:degreeOf 1 P=1)
  (hq:xVar^(n+1)∣A.shift P)(hd:d∈(A.move P).support)(hx:d 2=0):
  n≤d 0+d 1∧(d 1=1→n≤d 0)∧d 0+d 1≤3∧d 1≤1:=by
 have hs:=(A.move_slope P).trans hv.le
 rw[A.shift_scale] at hq
 obtain⟨h₀,h₁⟩:=scale_bottom hs hq hd
 rw[hx,zero_add] at h₀ h₁
 exact⟨h₀,h₁,(jdeg_index hd).trans ((A.move_jdeg P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem order_cap(hi:Irreducible P)(hu:jdeg P≤3)(hv:degreeOf 1 P=1):
  ¬xVar^5∣A.shift P:=by
 intro hh
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have h:=A.boundary_order (n:=4) hu hv hh hd hx
 omega
theorem boundary_cubic(hu:jdeg P≤3)(hv:degreeOf 1 P=1)(hq:xVar^4∣A.shift P)
  (hd:d∈(A.move P).support)(hx:d 2=0):d 0=3∧d 1=0:=by
 have h:=A.boundary_order (n:=3) hu hv hq hd hx
 omega
end Frame
theorem exists_profile(A:I→Frame)(hi:Irreducible P)(hu:jdeg P≤3)
  (hv:degreeOf 1 P=1):∃q,Profile A P q:=by
 have hh (i:I):∃n, ¬xVar^(n+1)∣(A i).shift P:=⟨4,(A i).order_cap hi hu hv⟩
 refine⟨fun i=>Nat.find (hh i),fun i=>Nat.find_min' (hh i) ((A i).order_cap hi hu hv),?_,
  fun i=>Nat.find_spec (hh i)⟩
 intro i
 cases he:Nat.find (hh i) with
 | zero=>rw[pow_zero];exact one_dvd _
 | succ n=>exact not_not.mp (Nat.find_min (hh i) (show n<Nat.find (hh i) by omega))
end
/- QuartzEdge -/
section
namespace Frame
variable(A:Frame){P:Panel}{d:Exp}{f:Polynomial L}{z:L}
def layer(P:Panel):=(A.move P).support.filter fun d=>d 2=0
def edge(P:Panel):= ∑d∈A.layer P,Polynomial.monomial (d 3) ((A.move P).coeff d)
theorem edge_degree(P:Panel):(A.edge P).natDegree≤degreeOf 3 P+jdeg P:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 exact(Polynomial.natDegree_monomial_le _).trans
  ((le_degreeOf_of_mem_support 3 (mem_filter.mp hd).1).trans (A.move_seed P))
theorem edge_ne(hi:Irreducible P)(hu:jdeg P≤3)(hv:degreeOf 1 P=1)
  (hq:xVar^4∣A.shift P):A.edge P≠0:=by
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have hb:=A.boundary_cubic hu hv hq hd hx
 have hc:(A.edge P).coeff (d 3)=(A.move P).coeff d:=by
  have hh:d∈A.layer P:=mem_filter.mpr ⟨hd,hx⟩
  rw[edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
   Polynomial.coeff_monomial_same]
  intro e he hne
  obtain⟨he,hy⟩:=mem_filter.mp he
  have hg:=A.boundary_cubic hu hv hq he hy
  apply Polynomial.coeff_monomial_of_ne
  intro heq
  apply hne
  ext i
  fin_cases i
  · exact hg.1.trans hb.1.symm
  · exact hg.2.trans hb.2.symm
  · exact hy.trans hx.symm
  · exact heq.symm
 intro hz
 rw[hz,Polynomial.coeff_zero] at hc
 exact mem_support_iff.mp hd hc.symm
theorem edge_eval(hu:jdeg P≤3)(hv:degreeOf 1 P=1)(hq:xVar^4∣A.shift P)
  (u v z:L):eval ![u,v,0,z] (A.move P)=u^3*(A.edge P).eval z:=by
 rw[eval_eq',edge,layer,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
 refine sum_congr rfl fun d hd=> ?_
 rw[Fin.prod_univ_four]
 by_cases hx:d 2=0
 · obtain⟨h₀,h₁⟩:=A.boundary_cubic hu hv hq hd hx
   simp[h₀,h₁,hx,Polynomial.eval_monomial]
   ring
 · simp[hx,zero_pow hx]
def reader(f:Polynomial L)(z:L):Fin 4→ L:=
 ![f.eval A.α-A.c z,f.derivative.eval A.α,0,z]
theorem read_sample(P:Panel)(f:Polynomial L)(z:L):
  eval (A.reader f z) (A.move P)=(sample f z P).eval A.α:=by
 induction P using MvPolynomial.induction_on with
 | C a=>
  rw[move_C,eval_C,sample,insert_C,Polynomial.eval_C]
 | add P Q hP hQ=>
  rw[map_add,map_add,hP,hQ,map_add,Polynomial.eval_add]
 | mul_X P i hP=>
  rw[map_mul,map_mul,hP,map_mul,Polynomial.eval_mul]
  congr 1
  fin_cases i<;>simp[reader,move_X,center,c,vVar,zVar,xVar,uVar,sample,insert]
theorem edge_miss(hu:jdeg P≤3)(hv:degreeOf 1 P=1)(hq:xVar^4∣A.shift P)
  (hf:sample f z P=0)(hh:¬A.hit f z):(A.edge P).eval z=0:=by
 have he:=A.read_sample P f z
 rw[hf,Polynomial.eval_zero,reader,A.edge_eval hu hv hq] at he
 exact(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end
/- QuartzLoss -/
section
theorem charge_generic{ι β:Type} [Fintype ι](Γ:Finset β)
  (R:β→ι→ Prop) [∀z,DecidablePred (R z)] [∀i,DecidablePred fun z=>R z i]
  {m E:ℕ}(hb:∀i,(Γ.filter fun z=>R z i).card≤E):
  (m+1)*(Γ.filter fun z=>m<(univ.filter (R z)).card).card≤Fintype.card ι*E:=by
 let S:=Γ.filter fun z=>m<(univ.filter (R z)).card
 calc
  _= ∑_∈S,(m+1):=by rw[sum_const,smul_eq_mul,mul_comm]
  _≤ ∑z∈S,(univ.filter (R z)).card:=
   sum_le_sum fun z hz=>(mem_filter.mp hz).2
  _≤ ∑z∈Γ,(univ.filter (R z)).card:=
   sum_le_sum_of_subset (filter_subset ..)
  _= ∑i,(Γ.filter fun z=>R z i).card:=by
   simp only[Finset.card_filter]
   rw[sum_comm]
  _≤ ∑_:ι,E:=sum_le_sum fun i _=>hb i
  _=_:=by rw[sum_const,smul_eq_mul,card_univ]
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
  {Γ:Finset K}{E:ℕ}
abbrev label:K →+* L:=algebraMap K L
def bad(A:I→Frame)(q:I→ℕ)(f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun z=>misses<lost A (f z) (label z) q
theorem bad_price(hh:Profile A P q)(hi:Irreducible P)(hu:jdeg P≤3)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+3≤E)
  (hf:∀z∈Γ,sample (f z) (label z) P=0):
  (bad A q f Γ).card≤1359*E:=by
 let R (z:K) (i:I):=4≤q i∧ ¬(A i).hit (f z) (label z)
 have hbound (i:I):(Γ.filter fun z=>R z i).card≤E:=by
  by_cases hq:4≤q i
  · have hc:=(pow_dvd_pow _ hq).trans (hh.vanish i)
    refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
     ((A i).edge_ne hi hu hv hc) label.injective.injOn ?_)
     (((A i).edge_degree P).trans ((Nat.add_le_add_left hu _).trans he))
    intro z hz
    obtain⟨hz,_,hm⟩:=mem_filter.mp hz
    exact(A i).edge_miss hu hv hc (hf z hz) hm
  · simp[R,hq]
 have hl:(misses+1)*(bad A q f Γ).card≤Fintype.card I*E:=
  charge_generic Γ R hbound
 rw[IRSProfile.card_index] at hl
 unfold misses at hl
 omega
theorem need_generic{ι:Type} [Fintype ι](h:ι→ Prop)[DecidablePred h](q:ι→ℕ)
  (p:Plan):
  p.m*(univ.filter h).card+p.u*(univ.filter fun i=>4≤q i).card =
   (∑i,if h i then p.need (q i) else 0) +
    p.u*(univ.filter fun i=>4≤q i∧ ¬h i).card:=by
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
  ←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 by_cases hi:h i<;>by_cases hq:4≤q i<;>simp[Plan.need,hi,hq]
theorem need_floor{f:Polynomial L}{z:L}(hs:target≤ score A f z)
  (hl:lost A f z q≤ misses)(p:Plan):
  p.timeNat (cnt q 4)≤ ∑i,if (A i).hit f z then p.need (q i) else 0:=by
 have hh:=need_generic (fun i=>(A i).hit f z) q p
 have he:=Nat.mul_le_mul_left p.m hs
 have hc:=Nat.mul_le_mul_left p.u hl
 unfold Plan.timeNat cnt
 unfold score at he
 unfold lost at hc
 omega
end
/- QuartzSlots -/
section
def vector(u v x z:ℕ):Exp:=Finsupp.equivFunOnFinite.symm ![u,v,x,z]
@[simp] theorem vector₀ (u v x z:ℕ):vector u v x z 0=u:=rfl
@[simp] theorem vector₁ (u v x z:ℕ):vector u v x z 1=v:=rfl
@[simp] theorem vector₂ (u v x z:ℕ):vector u v x z 2=x:=rfl
@[simp] theorem vector₃ (u v x z:ℕ):vector u v x z 3=z:=rfl
def depth(h l _j:ℕ):=h-d₀*l
def spanAt(w m l j:ℕ):=m+min l w-l-2*j
@[ext] structure Slot (B w S:ℕ) (f:ℕ→ℕ→ℕ) where
 l:ℕ
 j:ℕ
 a:ℕ
 k:ℕ
 hl:l≤B
 hj:j≤ min l w
 ha:a<f l j
 hk:k<S
abbrev Global(B w S h:ℕ):=Slot B w S (depth h)
abbrev Local(B w S m:ℕ):=Slot B w S (spanAt w m)
namespace Slot
variable{B w S h m:ℕ}{f:ℕ→ℕ→ℕ}
def bundle(B w S:ℕ)(f:ℕ→ℕ→ℕ):
  Slot B w S f ≃ ((l:Fin (B+1))×(j:Fin (min l.val w+1))×Fin (f l j)×Fin S) where
 toFun i:=⟨⟨i.l,Nat.lt_succ_of_le i.hl⟩,⟨i.j,Nat.lt_succ_of_le i.hj⟩,⟨i.a,i.ha⟩,⟨i.k,i.hk⟩⟩
 invFun i:=⟨i.1,i.2.1,i.2.2.1,i.2.2.2,Nat.le_of_lt_succ i.1.isLt,
  Nat.le_of_lt_succ i.2.1.isLt,i.2.2.1.isLt,i.2.2.2.isLt⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance (B w S:ℕ) (f:ℕ→ℕ→ℕ):Fintype (Slot B w S f):=
 Fintype.ofEquiv _ (bundle B w S f).symm
theorem card(B w S:ℕ)(f:ℕ→ℕ→ℕ):Fintype.card (Slot B w S f) =
  S*(∑l∈range (B+1), ∑j∈range (min l w+1),f l j):=by
 rw[Fintype.card_congr (bundle B w S f)]
 simp only[Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,←sum_mul]
 rw[mul_comm S]
 congr 1
 rw[←Fin.sum_univ_eq_sum_range]
 exact sum_congr rfl fun _ _=>Fin.sum_univ_eq_sum_range _ _
theorem global_card(B w S h:ℕ):Fintype.card (Global B w S h)=S*layers B w h:=by
 rw[card,layers]
 simp[depth]
theorem local_card(B w S m:ℕ):Fintype.card (Local B w S m)=S*area B w m:=
 card B w S (spanAt w m)
def jet(i:Slot B w S f):=vector (i.l-i.j) i.j i.a i.k
theorem jl(i:Slot B w S f):i.j≤ i.l:=i.hj.trans (min_le_left ..)
theorem jw(i:Slot B w S f):i.j≤w:=i.hj.trans (min_le_right ..)
theorem jet_inj:Function.Injective (jet (B:=B) (w:=w) (S:=S) (f:=f)):=by
 intro i j he
 have h₀:=DFunLike.congr_fun he 0
 have h₁:=DFunLike.congr_fun he 1
 simp only[jet,vector₀,vector₁] at h₀ h₁
 have:=i.jl
 have:=j.jl
 exact Slot.ext (by omega) h₁ (DFunLike.congr_fun he 2) (DFunLike.congr_fun he 3)
theorem mem_global{d:Exp}:
  d∈Set.range (jet:Global B w S h→Exp)↔
  d 0+d 1≤B∧d 1≤w∧d 3<S∧grade d<h:=by
 constructor
 · rintro ⟨i,rfl⟩
   simp only[jet,vector₀,vector₁,vector₂,vector₃,grade,Nat.sub_add_cancel i.jl]
   refine⟨i.hl,i.jw,i.hk,?_⟩
   have he:=i.ha
   unfold depth at he
   omega
 · rintro ⟨hu,hv,hz,hx⟩
   unfold grade at hx
   refine⟨⟨d 0+d 1,d 1,d 2,d 3,hu,le_min (Nat.le_add_left ..) hv,?_,hz⟩,?_⟩
   · unfold depth;omega
   · ext i
     fin_cases i<;>simp[jet]
end Slot
end
end Pressure
end
end Quartz71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCaps -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
section
open Module
def strip(B w S:ℕ):Submodule L Panel:=
 restrictSupport L {d | d 0+d 1≤B∧d 1≤w∧d 3<S}
def box(B w S h:ℕ):Submodule L Panel:=
 restrictSupport L (Set.range (Slot.jet:Global B w S h→Exp))
def globalBasis(B w S h:ℕ):Basis (Global B w S h) L (box B w S h):=
 (basisRestrictSupport L (Set.range (Slot.jet:Global B w S h→Exp))).reindex
  (Equiv.ofInjective _ Slot.jet_inj).symm
instance (B w S h:ℕ):Module.Finite L (box B w S h):= .of_basis (globalBasis B w S h)
theorem box_rank(B w S h:ℕ):finrank L (box B w S h)=S*layers B w h:=
 (finrank_eq_card_basis (globalBasis B w S h)).trans (Slot.global_card ..)
variable{B w S h:ℕ}{P Q:Panel}{d:Exp}
theorem mem_strip:
  P∈strip B w S↔ ∀d∈P.support,d 0+d 1≤B∧d 1≤w∧d 3<S:=by
 rw[strip,mem_restrictSupport_iff]
 rfl
theorem mem_box:
  P∈box B w S h↔ ∀d∈P.support,d 0+d 1≤B∧d 1≤w∧d 3<S∧grade d<h:=by
 rw[box,mem_restrictSupport_iff]
 exact⟨fun hp d hd=>Slot.mem_global.mp (hp hd),fun hp d hd=>Slot.mem_global.mpr (hp d hd)⟩
theorem box_strip:box B w S h≤ strip B w S:=by
 intro P hp
 exact mem_strip.mpr fun d hd=>
  let⟨hu,hv,hz,_⟩:=mem_box.mp hp d hd
  ⟨hu,hv,hz⟩
theorem strip_of(hu:jdeg P≤B)(hv:degreeOf 1 P≤w)(hz:degreeOf 3 P<S):
  P∈strip B w S:=
 mem_strip.mpr fun d hd=>⟨jdeg_le.mp hu d hd,degreeOf_le_iff.mp hv d hd,
  (le_degreeOf_of_mem_support 3 hd).trans_lt hz⟩
theorem box_of(hu:jdeg P≤B)(hv:degreeOf 1 P≤w)(hz:degreeOf 3 P<S)
  (hx:ht P<h):P∈box B w S h:=
 mem_box.mpr fun d hd=>⟨jdeg_le.mp hu d hd,degreeOf_le_iff.mp hv d hd,
  (le_degreeOf_of_mem_support 3 hd).trans_lt hz,(height_index hd).trans_lt hx⟩
theorem strip_caps(hp:P∈strip B w S)(hn:P≠0):
  jdeg P≤B∧degreeOf 1 P≤w∧degreeOf 3 P<S:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 have hs:=(mem_strip.mp hp d hd).2.2
 exact⟨jdeg_le.mpr (fun e he=>(mem_strip.mp hp e he).1),
  degreeOf_le_iff.mpr (fun e he=>(mem_strip.mp hp e he).2.1),
  (degreeOf_lt_iff (Nat.zero_lt_of_lt hs)).mpr (fun e he=>(mem_strip.mp hp e he).2.2)⟩
theorem box_caps(hp:P∈box B w S h)(hn:P≠0):
  jdeg P≤B∧degreeOf 1 P≤w∧degreeOf 3 P<S∧ht P<h:=by
 obtain⟨hu,hv,hz⟩:=strip_caps (box_strip hp) hn
 refine⟨hu,hv,hz,?_⟩
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 have hh:=(mem_box.mp hp d hd).2.2.2
 have he:ht P≤h-1:=
  ht_le.mpr fun e he=>(Nat.le_sub_one_of_lt (mem_box.mp hp e he).2.2.2)
 omega
theorem Frame.move_strip(A:Frame)(hp:P∈strip B w S):A.move P∈strip B w (S+B):=by
 by_cases hn:P=0
 · rw[hn,map_zero];exact Submodule.zero_mem _
 obtain⟨hu,hv,hz⟩:=strip_caps hp hn
 exact strip_of ((A.move_jdeg P).trans hu) ((A.move_slope P).trans hv)
  ((A.move_seed P).trans_lt (Nat.add_lt_add_of_lt_of_le hz hu))
theorem box_factor(hp:P*Q∈box B w S h)(hn:P≠0):
  Q∈box (B-jdeg P) (w-degreeOf 1 P) (S-degreeOf 3 P) (h-ht P):=by
 by_cases hm:Q=0
 · rw[hm];exact Submodule.zero_mem _
 obtain⟨hu,hv,hz,hx⟩:=box_caps hp (mul_ne_zero hn hm)
 have hj:jdeg (P*Q)=jdeg P+jdeg Q:=weightedTotalDegree_mul _ P Q hn hm
 have ht':ht (P*Q)=ht P+ht Q:=weightedTotalDegree_mul _ P Q hn hm
 rw[degreeOf_mul_eq hn hm] at hv hz
 rw[hj] at hu
 rw[ht'] at hx
 exact box_of (by omega) (by omega) (by omega) (by omega)
theorem box_multiples{W:Submodule L Panel}(hw:W≤box B w S h)
  (hn:P≠0)(hd:∀Q∈W,P∣Q):
  finrank L W≤(S-degreeOf 3 P)*layers (B-jdeg P) (w-degreeOf 1 P) (h-ht P):=by
 rw[←box_rank]
 refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (LinearMap.mulLeft L P) _)
 intro Q hQ
 obtain⟨R,rfl⟩:=hd Q hQ
 exact⟨R,box_factor (hw hQ) hn,rfl⟩
end
/- QuartzWave -/
section
def origin(l r j a k:ℕ):Panel:=
 xVar^a*zVar^k*(xVar*vVar-uVar)^j*uVar^(l-r)*vVar^(r-j)
def wave(l r j a k:ℕ):Panel:=
 xVar^(a+(l-r)+2*j)*zVar^k*vVar^j*uVar^(l-r)*(uVar+xVar*vVar)^(r-j)
theorem scale_origin(l r j a k:ℕ):scale (origin l r j a k)=wave l r j a k:=by
 have he:xVar*(uVar+xVar*vVar)-xVar*uVar=xVar^2*vVar:=by ring
 rw[origin,wave,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,
  map_sub,map_mul,scale_x,scale_u,scale_v,scale_z,he,pow_add,pow_add,pow_mul,mul_pow,mul_pow]
 ring
theorem wt_sub(w:Fin 4→ℕ)(P Q:Panel):
  weightedTotalDegree w (P-Q)≤ max (weightedTotalDegree w P) (weightedTotalDegree w Q):=by
 refine Finset.sup_le_iff.mpr fun d hd=> ?_
 by_cases h:d∈P.support
 · exact le_max_of_le_left (Finset.le_sup h)
 have he:d∈Q.support:=by
  rw[mem_support_iff] at *
  intro hz
  rw[coeff_sub,not_not.mp h,hz,sub_zero] at hd
  exact hd rfl
 exact le_max_of_le_right (Finset.le_sup he)
theorem origin_wt(w:Fin 4→ℕ)(l r j a k:ℕ):
  weightedTotalDegree w (origin l r j a k) ≤
   a*w 2+k*w 3+j*(max (w 2+w 1) (w 0))+(l-r)*w 0+(r-j)*w 1:=by
 have hm (i:Fin 4) (n:ℕ):weightedTotalDegree w (MvPolynomial.X i^n:Panel)≤n*w i:=by
  refine(weightedTotalDegree_pow_le ..).trans ?_
  rw[wt_var]
 have hs:weightedTotalDegree w ((xVar*vVar-uVar)^j)≤j*max (w 2+w 1) (w 0):=by
  refine(weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ ((wt_sub ..).trans
   (max_le_max ((weightedTotalDegree_mul_le ..).trans ?_) ?_)))
  · rw[wt_var,wt_var]
  · rw[wt_var]
 exact(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
  ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
   ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
    ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add (hm ..) (hm ..))) hs))
   (hm ..))) (hm ..))
namespace Slot
variable{B w S m:ℕ}(i:Local B w S m)
def r:=min i.l w
def ord:=i.a+(i.l-i.r)+2*i.j
def base:=origin i.l i.r i.j i.a i.k
def out:=wave i.l i.r i.j i.a i.k
theorem scale_base:scale i.base=i.out:=scale_origin ..
theorem ord_lt:i.ord< m:=by
 have hh:=i.ha
 unfold spanAt at hh
 unfold ord r
 omega
theorem base_mem:i.base∈strip B w S:=by
 have hr:i.j≤ i.r:=i.hj
 have hl:i.r≤ i.l:=min_le_left ..
 have hw:i.r≤w:=min_le_right ..
 apply strip_of
 · refine(origin_wt ..).trans ?_
   simp
   have:=i.hl
   omega
 · rw[←weightedTotalDegree_piSingle]
   refine(origin_wt ..).trans ?_
   simp
   omega
 · rw[←weightedTotalDegree_piSingle]
   refine(origin_wt ..).trans_lt ?_
   simpa using i.hk
end Slot
end
/- QuartzCrest -/
section
namespace Slot
variable{B w S m:ℕ}(i:Local B w S m)
def peak:=vector (i.l-i.j) i.j i.ord i.k
theorem peak_inj:Function.Injective (peak (B:=B) (w:=w) (S:=S) (m:=m)):=by
 intro i j he
 have h₀:=DFunLike.congr_fun he 0
 have h₁:=DFunLike.congr_fun he 1
 have h₂:=DFunLike.congr_fun he 2
 simp only[peak,vector₀,vector₁,vector₂,ord,r] at h₀ h₁ h₂
 have:=i.jl
 have:=j.jl
 exact Slot.ext (by omega) h₁ (by omega) (DFunLike.congr_fun he 3)
def crest:=monomial i.peak (1:L)
theorem crest_order:xVar^(i.ord+1)∣i.out-i.crest:=by
 have hd:i.l-i.j=i.l-i.r+(i.r-i.j):=by
  have:i.r≤ i.l:=min_le_left ..
  have:i.j≤ i.r:=i.hj
  omega
 have he:xVar∣(uVar+xVar*vVar)^(i.r-i.j)-uVar^(i.r-i.j):=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[add_sub_cancel_left]
  exact dvd_mul_right ..
 have hf:i.out-i.crest =
   xVar^i.ord*((zVar^i.k*vVar^i.j*uVar^(i.l-i.r)) *
    ((uVar+xVar*vVar)^(i.r-i.j)-uVar^(i.r-i.j))):=by
  rw[out,wave,crest,monomial4,peak,vector₀,vector₁,vector₂,vector₃,hd,map_one]
  rw[pow_add uVar]
  unfold ord
  ring
 rw[hf,pow_succ]
 exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right he _)
theorem crest_coeff(f:Local B w S m→ L):
  (∑j,f j•j.crest).coeff i.peak=f i:=by
 rw[coeff_sum,sum_eq_single_of_mem i (mem_univ _),coeff_smul,crest,coeff_monomial,
  ite_eq_left rfl,smul_eq_mul,mul_one]
 intro j _ hji
 rw[coeff_smul,crest,coeff_monomial,ite_eq_right (peak_inj.ne hji),smul_zero]
theorem out_test{f:Local B w S m→ L}(h:xVar^m∣(∑j,f j•j.out)):
  ∀i,f i=0:=by
 intro i
 by_contra hi
 let s:=univ.filter fun j=>f j≠0
 have hs:s.Nonempty:=⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
 obtain⟨j,hj,hmin⟩:=s.exists_min_image Slot.ord hs
 have he:xVar^(j.ord+1)∣(∑k,f k•k.out)-(∑k,f k•k.crest):=by
  rw[←sum_sub_distrib]
  refine Finset.dvd_sum fun k _=> ?_
  rw[←smul_sub]
  by_cases hk:f k=0
  · rw[hk,zero_smul];exact dvd_zero _
  have hle:=hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  rw[smul_eq_C_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.succ_le_succ hle)).trans k.crest_order) _
 have hb:xVar^(j.ord+1)∣(∑k,f k•k.crest):=by
  have hd:=dvd_sub ((pow_dvd_pow _ j.ord_lt).trans h) he
  rwa[sub_sub_cancel] at hd
 have hz:=coeff_zero_of_divide (d:=j.peak) hb (Nat.lt_succ_self j.ord)
 rw[j.crest_coeff] at hz
 exact(mem_filter.mp hj).2 hz
end Slot
end
/- QuartzHub -/
section
open Module
def mix{M ι:Type} [AddCommGroup M][Module L M][Fintype ι]
  (b:ι→M):(ι→ L) →ₗ[L] M where
 toFun f:= ∑i,f i•b i
 map_add' f g:=by simp only[Pi.add_apply,add_smul,sum_add_distrib]
 map_smul' c f:=by simp only[Pi.smul_apply,smul_smul,smul_eq_mul,RingHom.id_apply,Finset.smul_sum]
theorem mix_apply{M ι:Type} [AddCommGroup M][Module L M][Fintype ι]
  (b:ι→M)(f:ι→ L):mix b f= ∑i,f i•b i:=rfl
theorem in_mix{M ι:Type} [AddCommGroup M][Module L M][Fintype ι]
  (b:ι→M)(i:ι):b i∈LinearMap.range (mix b):=by
 refine⟨fun j=>if j=i then 1 else 0,?_⟩
 rw[mix_apply,sum_eq_single_of_mem i (mem_univ _),ite_eq_left rfl,one_smul]
 intro j _ hji
 rw[ite_eq_right hji,zero_smul]
def hub(B w S m:ℕ):Submodule L (Panel ⧸ curtain m):=
 LinearMap.range (mix fun i:Local B w S m=>trim m i.out)
instance (B w S m:ℕ):Module.Finite L (hub B w S m):=by
 unfold hub
 infer_instance
theorem hub_rank(B w S m:ℕ):finrank L (hub B w S m)≤S*area B w m:=by
 refine(LinearMap.finrank_range_le _).trans ?_
 rw[finrank_pi,Slot.local_card]
theorem wave_step{l r j:ℕ}(hj:j≤r)(hr:r<l)(a k:ℕ):
  wave l r j a k=wave l (r+1) j (a+1) k-wave l (r+1) (j+1) a k:=by
 have h₁:a+1+(l-(r+1))+2*j=a+(l-r)+2*j:=by omega
 have h₂:a+(l-(r+1))+2*(j+1)=a+(l-r)+2*j+1:=by omega
 have h₃:uVar^(l-r)=uVar^(l-(r+1))*uVar:=by rw[←pow_succ];congr 1;omega
 unfold wave
 rw[h₁,h₂,h₃,pow_succ vVar,pow_succ xVar,show r+1-j=r-j+1 by omega,
  show r+1-(j+1)=r-j by omega,pow_succ (uVar+xVar*vVar)]
 ring
variable{B w S m l r j a k:ℕ}
theorem wave_mem(hl:l≤B)(hj:j≤ min l w)(hk:k<S)(a:ℕ):
  trim m (wave l (min l w) j a k)∈hub B w S m:=by
 by_cases ha:a<spanAt w m l j
 · exact in_mix _ (⟨l,j,a,k,hl,hj,ha,hk⟩:Local B w S m)
 · have hx:m≤a+(l-min l w)+2*j:=by unfold spanAt at ha;omega
   have he:xVar^m∣wave l (min l w) j a k:=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
     (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
   rw[trim_zero.mpr he]
   exact Submodule.zero_mem _
theorem wave_hub(hl:l≤B)(hj:j≤r)(hr:r≤ min l w)(hk:k<S)(a:ℕ):
  trim m (wave l r j a k)∈hub B w S m:=by
 obtain⟨n,hn⟩:=Nat.exists_eq_add_of_le hr
 clear hr
 induction n generalizing j r a with
 | zero=>
  simp only[add_zero] at hn
  subst r
  exact wave_mem hl hj hk a
 | succ n ih=>
  have hb:r<l:=by omega
  rw[wave_step hj hb,map_sub]
  exact Submodule.sub_mem _ (ih (by omega:j≤r+1) _ (by omega))
   (ih (by omega:j+1≤r+1) _ (by omega))
end
/- QuartzRoom -/
section
variable{B w S h m n:ℕ}{P Q:Panel}
theorem scale_unit(d:Exp)(c:L):
  scale (monomial d c)=c•wave (d 0+d 1) (d 1) 0 (d 2) (d 3):=by
 rw[monomial4,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  scale_C,scale_x,scale_z,scale_v,scale_u,smul_eq_C_mul,wave,Nat.add_sub_cancel,
  Nat.sub_zero,mul_zero,add_zero,pow_zero,pow_add,mul_pow]
 ring
theorem scale_room(hp:P∈strip B w S)(m:ℕ):
  trim m (scale P)∈hub B w S m:=by
 rw[P.as_sum,map_sum,map_sum]
 refine Submodule.sum_mem _ fun d hd=> ?_
 obtain⟨hu,hv,hz⟩:=mem_strip.mp hp d hd
 rw[scale_unit,map_smul]
 exact Submodule.smul_mem _ _
  (wave_hub hu (Nat.zero_le _) (le_min (Nat.le_add_left ..) hv) hz _)
theorem Frame.shift_room(A:Frame)(hp:P∈strip B w S)(m:ℕ):
  trim m (A.shift P)∈hub B w (S+B) m:=by
 rw[A.shift_scale]
 exact scale_room (A.move_strip hp) _
theorem strip_product(hu:jdeg P≤3)(hv:degreeOf 1 P≤1)(hl:3≤B)
  (hw:1≤w)(hq:Q∈strip (B-3) (w-1) (S-degreeOf 3 P-B+(B-3)))
  (hs:degreeOf 3 P+B≤S):P*Q∈strip B w S:=by
 by_cases hn:Q=0
 · rw[hn,mul_zero];exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₃⟩:=strip_caps hq hn
 exact strip_of ((weightedTotalDegree_mul_le ..).trans
   (show jdeg P+jdeg Q≤B by omega))
  ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable(A:Frame)
def restore(i:Local B w S m):=A.reverse.move i.base
theorem shift_restore(i:Local B w S m):A.shift (A.restore i)=i.out:=by
 have he:A.move (A.reverse.move i.base)=i.base:=by
  simpa only[reverse_reverse] using A.reverse.move_back i.base
 rw[A.shift_scale,restore,he,i.scale_base]
abbrev Small(P:Panel) (B w S m n:ℕ):=
 Local (B-3) (w-1) (S-degreeOf 3 P-B) (m-n)
def multiplier(P:Panel)(B w S m n:ℕ):(Small P B w S m n→ L) →ₗ[L] Panel:=
 mix A.restore
theorem multiplier_room(hu:jdeg P≤3)(hv:degreeOf 1 P≤1)(hl:3≤B)
  (hw:1≤w)(f:Small P B w S m n→ L):
  P*A.multiplier P B w S m n f∈strip B w S:=by
 rw[multiplier,mix_apply,Finset.mul_sum]
 refine Submodule.sum_mem _ fun i _=> ?_
 rw[mul_smul_comm]
 have hi:=i.hk
 exact Submodule.smul_mem _ _ (strip_product hu hv hl hw
  (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier_test(h:xVar^n∣A.shift P)(hn:¬xVar^(n+1)∣A.shift P)
  {f:Small P B w S m n→ L}
  (hz:trim m (A.shift (P*A.multiplier P B w S m n f))=0):f=0:=by
 rw[map_mul,trim_zero] at hz
 have hd:=divide_product h hn hz
 simp only[multiplier,mix_apply,map_sum,map_smul,A.shift_restore] at hd
 exact funext (Slot.out_test hd)
end Frame
end
/- QuartzEscape -/
section
open Module
theorem escape{B w S h:ℕ}{P:Panel}{M N:Type} [AddCommGroup M][Module L M]
  [Module.Finite L M][AddCommGroup N][Module L N][Module.Finite L N]
  (T:(box B w S h)×M →ₗ[L] N)(hn:P≠0)
  (htest:∀f:M,T (0,f)=0→f=0)
  (hc:(S-degreeOf 3 P)*layers (B-jdeg P) (w-degreeOf 1 P) (h-ht P) +
   finrank L N<S*layers B w h+finrank L M):
  ∃Q:box B w S h, ∃f:M,T (Q,f)=0∧ ¬P∣Q.val:=by
 by_contra! he
 let pick:T.ker →ₗ[L] Panel:=
  ((box B w S h).subtype.comp (LinearMap.fst L _ M)).domRestrict T.ker
 have h₀ (x:T.ker):pick x=x.val.1.val:=rfl
 have h₁ (x:T.ker):T (x.val.1,x.val.2)=0:=x.property
 have hk (x:T.ker) (hx:pick x=0):x=0:=by
  have hx₁:x.val.1=0:=Subtype.ext ((h₀ x).symm.trans hx)
  have hz:=h₁ x
  rw[hx₁] at hz
  exact Subtype.ext (Prod.ext hx₁ (htest _ hz))
 have hi:Function.Injective pick:=by
  intro x y he
  exact sub_eq_zero.mp (hk (x-y) (show pick x-pick y=0 from sub_eq_zero.mpr he))
 have hsub:pick.range≤box B w S h:=by
  rintro _ ⟨x,rfl⟩
  exact x.val.1.property
 have hd:∀Q∈pick.range,P∣Q:=by
  rintro _ ⟨x,rfl⟩
  exact he x.val.1 x.val.2 (h₁ x)
 have hb:=box_multiples hsub hn hd
 rw[LinearMap.finrank_range_of_inj hi] at hb
 have hr:=T.finrank_range_add_finrank_ker
 rw[finrank_prod,box_rank] at hr
 have hu:=T.range.finrank_le
 omega
namespace Plan
variable(p:Plan)(P:Panel)(A:I→Frame)(q:I→ℕ)(S:ℕ)
abbrev Extra:=(i:I)→Frame.Small P p.B p.w S (p.need (q i)) (q i)→ L
abbrev Report:=(i:I)→hub p.B p.w (S+p.B) (p.need (q i))
theorem extra_rank:finrank L (p.Extra P q S)=(S-degreeOf 3 P-p.B)*p.subFee q:=by
 rw[finrank_pi_fintype,subFee,mul_sum]
 exact sum_congr rfl fun i _=>(finrank_pi L).trans (Slot.local_card ..)
theorem report_rank:finrank L (p.Report q S)≤(S+p.B)*p.fullFee q:=by
 let _:∀i:I,Module.Free L (hub p.B p.w (S+p.B) (p.need (q i))):=fun _=>by infer_instance
 rw[finrank_pi_fintype,fullFee,mul_sum]
 exact sum_le_sum fun i _=>hub_rank ..
end Plan
end
/- QuartzGate -/
section
namespace Plan
variable(p:Plan)(P:Panel)(A:I→Frame)(q:I→ℕ)(S h:ℕ)
abbrev Grid:=(box p.B p.w S h)×(p.Extra P q S)
def adjust(i:I):p.Grid P q S h →ₗ[L] Panel:=
 ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
  (LinearMap.mulLeft L P).comp
   (((A i).multiplier P p.B p.w S (p.need (q i)) (q i)).comp
    ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate(i:I):p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need (q i)):=
 (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value(i:I)(x:p.Grid P q S h):
  p.gate P A q S h i x =
   trim (p.need (q i)) ((A i).shift
    (x.1.val-P*(A i).multiplier P p.B p.w S (p.need (q i)) (q i) (x.2 i))):=rfl
variable{p P q A S h}
theorem gate_room(hp:p.regular)(hu:jdeg P≤3)(hv:degreeOf 1 P≤1)
  (i:I)(x:p.Grid P q S h):
  p.gate P A q S h i x∈hub p.B p.w (S+p.B) (p.need (q i)):=by
 rw[gate_value]
 exact(A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
  ((A i).multiplier_room hu hv hp.1 hp.2.2.1 (x.2 i))) _
def gridMap(hp:p.regular)(hu:jdeg P≤3)(hv:degreeOf 1 P≤1)(A:I→Frame)
  (q:I→ℕ)(S h:ℕ):p.Grid P q S h →ₗ[L] p.Report q S:=
 LinearMap.pi fun i=>(p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero{hp:p.regular}{hu:jdeg P≤3}{hv:degreeOf 1 P≤1}
  {x:p.Grid P q S h}(hx:gridMap hp hu hv A q S h x=0)(i:I):
  p.gate P A q S h i x=0:=congrArg Subtype.val (congrFun hx i)
theorem gate_test(hh:Profile A P q){hp:p.regular}{hu:jdeg P≤3}
  {hv:degreeOf 1 P≤1}(f:p.Extra P q S)
  (hx:gridMap hp hu hv A q S h (0,f)=0):f=0:=by
 funext i
 have he:=gate_zero hx i
 rw[gate_value] at he
 apply(A i).multiplier_test (hh.vanish i) (hh.exactOrder i)
 simpa only[Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Plan
end
section
open Module
variable{P Q:Panel}{B w S h E:ℕ}{p:Plan}{A:I→Frame}{q:I→ℕ}
/- QuartzFit -/
section
instance (p:Plan) (q:I→ℕ) (S:ℕ):Module.Finite L (p.Report q S):=by
 unfold Plan.Report
 infer_instance
instance (P:Panel) (p:Plan) (q:I→ℕ) (S:ℕ):Module.Finite L (p.Extra P q S):=by
 unfold Plan.Extra
 infer_instance
theorem fit_rank(hu:jdeg P=3)(hv:degreeOf 1 P=1)
  (hc:(S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P)+(S+p.B)*p.fullFee q <
   S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q):
  (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report q S)<S*layers p.B p.w h+finrank L (p.Extra P q S):=by
 rw[hu,hv,p.extra_rank]
 exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank q S) _) hc
theorem fit_grid(hp:p.regular)(hn:P≠0)(hu:jdeg P=3)(hv:degreeOf 1 P=1)
  (hh:Profile A P q)
  (hc:(S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P)+(S+p.B)*p.fullFee q <
   S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q):
  ∃Q:box p.B p.w S h, ∃f:p.Extra P q S,
   Plan.gridMap hp hu.le hv.le A q S h (Q,f)=0∧ ¬P∣Q.val:=
 escape (B:=p.B) (w:=p.w) (S:=S) (h:=h)
  (M:=p.Extra P q S) (N:=p.Report q S) (Plan.gridMap hp hu.le hv.le A q S h) hn
  (Plan.gate_test hh (hp:=hp) (hu:=hu.le) (hv:=hv.le)) (fit_rank hu hv hc)
end
/- QuartzInterpolate -/
section
theorem cubic_ht(hu:jdeg P=3):3*d₀≤ht P:=by
 by_contra! he
 have hx:jdeg P≤2:=by
  refine jdeg_le.mpr fun d hd=> ?_
  have hm:=height_index hd
  unfold grade at hm
  unfold d₀ at *
  omega
 omega
def trained(A:I→Frame)(q:I→ℕ)(p:Plan)(P Q:Panel):Prop:=
 ∀i, ∃M:Panel,xVar^(p.need (q i))∣(A i).shift (Q-P*M)
theorem train(hp:p.regular)(hn:P≠0)(hu:jdeg P=3)(hv:degreeOf 1 P=1)
  (hh:Profile A P q)
  (hc:(S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P)+(S+p.B)*p.fullFee q <
   S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q):
  ∃Q∈box p.B p.w S h, ¬P∣Q∧trained A q p P Q:=by
 obtain⟨Q,f,hf,hnd⟩:=fit_grid hp hn hu hv hh hc
 refine⟨Q,Q.property,hnd,fun i=> ?_⟩
 have hz:=Plan.gate_zero (x:=(Q,f)) (hp:=hp) (hu:=hu.le) (hv:=hv.le) hf i
 rw[Plan.gate_value,trim_zero] at hz
 exact⟨(A i).multiplier P p.B p.w S (p.need (q i)) (q i) (f i),hz⟩
theorem trained.zero(ht:trained A q p P Q)
  (ha:Function.Injective fun i=>(A i).α)(hx:Pressure.ht Q<p.timeNat (cnt q 4))
  {f:Polynomial L}{z:L}(hf:f.natDegree≤d₀)(hs:target≤ score A f z)
  (hl:lost A f z q≤ misses)(he:sample f z P=0):sample f z Q=0:=by
 by_contra hn
 apply hx.not_ge
 refine(need_floor hs hl p).trans (degree_floor ha hf hn _ ?_)
 intro i
 split
 · rename_i hh
   obtain⟨M,hM⟩:=ht i
   have hh':=(A i).contact_at hh hM
   rwa[map_sub,map_mul,he,zero_mul,sub_zero] at hh'
 · rw[pow_zero];exact one_dvd _
theorem auxiliary(hE:42614129160≤E)(he:degreeOf 3 P≤E)
  (hn:P≠0)(hu:jdeg P=3)(hv:degreeOf 1 P=1)
  (hh:Profile A P q)(ha:Function.Injective fun i=>(A i).α)
  (h₂:cnt q 2+cnt q 4≤far+(ht P-3*d₀))(h₃:cnt q 3≤ht P-3*d₀):
  ∃(p:Plan) (Q:Panel),p.regular∧ ¬P∣Q∧jdeg Q≤p.B∧degreeOf 1 Q≤p.w ∧
   degreeOf 3 Q<p.k*E ∧
   ∀(f:Polynomial L) (z:L),f.natDegree≤d₀→target≤ score A f z →
    lost A f z q≤ misses→sample f z P=0→sample f z Q=0:=by
 obtain⟨p,hp,hc⟩:=admissible_plan hE he hh.cap h₂ h₃
 dsimp only at hc
 rw[Nat.add_sub_of_le (cubic_ht hu)] at hc
 obtain⟨Q,hQ,hnd,hq⟩:=train hp hn hu hv hh hc
 have hne:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz,hx⟩:=box_caps hQ hne
 exact⟨p,Q,hp,hnd,h₀,h₁,hz,fun _ _=>hq.zero ha hx⟩
end
end
/- QuartzCancel -/
section
variable{P Q:Panel}{d:Exp}{i:Fin 4}{n w:ℕ}
def slope(P:Panel):=pderiv 1 P
def negBias(P:Panel):=vVar*slope P-P
theorem slope_low(hv:degreeOf 1 P≤1):degreeOf 1 (slope P)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 P).trans (by omega))
theorem slope_deg(P:Panel):degreeOf 0 (slope P)≤jdeg P-1:=
 (degree0 _).trans (jdeg_partial 1 (.inr rfl) P)
theorem slope_seed(P:Panel):degreeOf 3 (slope P)≤degreeOf 3 P:=
 degreeOf_pderiv_le ..
theorem slope_ne(hv:degreeOf 1 P=1):slope P≠0:=by
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[hv,Nat.cast_one]
 exact one_ne_zero
theorem bias_low(hv:degreeOf 1 P≤1):degreeOf 1 (negBias P)=0:=by
 have he:degreeOf 1 (negBias P)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hv)
  rw[slope_low hv,vVar,degreeOf_X_self]
 by_contra hn
 apply slope_ne (show degreeOf 1 (negBias P)=1 by omega)
 rw[slope,negBias,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
 simp[slope,vVar]
theorem bias_degree(hi:i≠1)(P:Panel):degreeOf i (negBias P)≤degreeOf i P:=by
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) le_rfl)
 rw[vVar,degreeOf_X_of_ne hi,zero_add]
 exact degreeOf_pderiv_le ..
def term(P:Panel)(w:ℕ)(d:Exp)(c:L):Panel:=
 MvPolynomial.C c*uVar^(d 0)*xVar^(d 2)*zVar^(d 3) *
  negBias P^(d 1)*slope P^(w-d 1)
def cancel(P Q:Panel)(w:ℕ):=
 ∑d∈Q.support,term P w d (Q.coeff d)
theorem term_divide(P:Panel)(c:L)(hw:d 1≤w):
  P∣slope P^w*monomial d c-term P w d c:=by
 have hp:P∣(vVar*slope P)^(d 1)-negBias P^(d 1):=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[negBias,sub_sub_cancel]
 have he:slope P^w*monomial d c-term P w d c =
   (MvPolynomial.C c*uVar^(d 0)*xVar^(d 2)*zVar^(d 3)*slope P^(w-d 1)) *
   ((vVar*slope P)^(d 1)-negBias P^(d 1)):=by
  have hh:slope P^w=slope P^(d 1)*slope P^(w-d 1):=by
   rw[←pow_add,Nat.add_sub_of_le hw]
  rw[hh,monomial4,term,mul_pow]
  ring
 rw[he]
 exact dvd_mul_of_dvd_right hp _
theorem cancel_divide(P:Panel)(hw:degreeOf 1 Q≤w):
  P∣slope P^w*Q-cancel P Q w:=by
 unfold cancel
 conv_rhs=>lhs;rhs;rw[Q.as_sum]
 rw[mul_sum,←sum_sub_distrib]
 exact Finset.dvd_sum fun d hd=>term_divide P _ (degreeOf_le_iff.mp hw _ hd)
theorem cancel_ne(hi:Irreducible P)(hv:degreeOf 1 P=1)(hw:degreeOf 1 Q≤w)
  (hd:¬P∣Q):cancel P Q w≠0:=by
 intro hz
 have hh:=cancel_divide P hw
 rw[hz,sub_zero] at hh
 have ht:=hi.prime.dvd_of_dvd_pow ((hi.prime.dvd_or_dvd hh).resolve_right hd)
 have he:=deg_dvd 1 ht (slope_ne hv)
 rw[hv,slope_low hv.le] at he
 exact(by decide:¬(1≤(0:ℕ))) he
theorem cancel_zero{f:Polynomial L}{z:L}(hw:degreeOf 1 Q≤w)
  (hp:sample f z P=0)(hq:sample f z Q=0):sample f z (cancel P Q w)=0:=by
 have hh:=map_dvd (sample f z) (cancel_divide P hw)
 rw[map_sub,map_mul,hp,hq,mul_zero,zero_dvd_iff,zero_sub,neg_eq_zero] at hh
 exact hh
end
/- QuartzCancelDegree -/
section
variable{P Q:Panel}{d:Exp}{i:Fin 4}{a b w B:ℕ}
theorem term_degree(h₀:degreeOf i (negBias P)≤b)(h₁:degreeOf i (slope P)≤a)
  (w:ℕ)(d:Exp)(c:L):
  degreeOf i (term P w d c) ≤
   d 0*degreeOf i uVar+d 2*degreeOf i xVar+d 3*degreeOf i zVar +
   d 1*b+(w-d 1)*a:=by
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ h₁)))
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ h₀)))
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 exact degreeOf_pow_le ..
theorem cancel_low(hv:degreeOf 1 P≤1)(Q:Panel)(w:ℕ):degreeOf 1 (cancel P Q w)=0:=by
 refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d _=> ?_))
 simpa[uVar,zVar,xVar,degreeOf_X] using term_degree (bias_low hv).le (slope_low hv).le
  w d (Q.coeff d)
theorem cancel_degree(hu:jdeg P≤3)(hj:jdeg Q≤B)(hw:degreeOf 1 Q≤w):
  degreeOf 0 (cancel P Q w)≤B+2*w:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 have h₀:=(bias_degree (i:=0) Dp P).trans ((degree0 P).trans hu)
 have h₁:=(slope_deg P).trans (show jdeg P-1≤2 by omega)
 refine(term_degree h₀ h₁ w d _).trans ?_
 have hc:=jdeg_le.mp hj d hd
 have he:=degreeOf_le_iff.mp hw d hd
 simp[uVar,zVar,xVar,degreeOf_X]
 omega
theorem cancel_seed(P:Panel)(hw:degreeOf 1 Q≤w):
  degreeOf 3 (cancel P Q w)≤degreeOf 3 Q+w*degreeOf 3 P:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 refine(term_degree (bias_degree (i:=3) Dp P) (slope_seed P) w d _).trans ?_
 have he:=degreeOf_le_iff.mp hw d hd
 simp[uVar,zVar,xVar,degreeOf_X]
 rw[add_assoc,←Nat.add_mul,Nat.add_sub_of_le he]
 exact Nat.add_le_add_right (le_degreeOf_of_mem_support 3 hd) _
end
/- QuartzHard -/
section
def Solves(f:K→ Polynomial L)(Γ:Finset K)(P:Panel):Prop:=
 ∀z∈Γ,sample (f z) (label z) P=0
def ValuePrices(f:K→ Polynomial L)(Γ:Finset K):Prop:=
 ∀{Δ:Finset K},Δ⊆Γ→ ∀{P:Panel} {n e:ℕ},P≠0→degreeOf 1 P=0 →
  degreeOf 0 P≤n→degreeOf 3 P≤e→2≤n→n≤448→ Solves f Δ P →
  10000*Δ.card≤10000*n+10000*(e+n)+89000*(n-1)*(e+n)
structure GridData(A:I→Frame) (f:K→ Polynomial L) (Γ:Finset K):Prop where
 injective:Function.Injective fun i=>(A i).α
 degree:∀z∈Γ,(f z).natDegree≤d₀
 hits:∀z∈Γ,target≤ score A (f z) (label z)
 values:ValuePrices f Γ
variable{P Q:Panel}{A:I→Frame}{f:K→ Polynomial L}
 {Γ Δ:Finset K}{q:I→ℕ}{E:ℕ}
theorem GridData.mono(h:GridData A f Γ)(hd:Δ⊆Γ):GridData A f Δ where
 injective:=h.injective
 degree z hz:=h.degree z (hd hz)
 hits z hz:=h.hits z (hd hz)
 values:=fun hs=>h.values (hs.trans hd)
theorem ValuePrices.small(h:ValuePrices f Γ)(hE:42614129160≤E)
  (hn:P≠0)(hv:degreeOf 1 P=0)(hx:jdeg P≤2)(hz:degreeOf 3 P≤E)
  (hf:Solves f Γ P):Γ.card≤10*E:=by
 have he:=h (Subset.refl _) hn hv ((degree0 P).trans hx) hz le_rfl Dp hf
 omega
theorem ValuePrices.cubic(h:ValuePrices f Γ)(hE:42614129160≤E)
  (hn:P≠0)(hv:degreeOf 1 P=0)(hx:jdeg P≤3)(hz:degreeOf 3 P≤E)
  (hf:Solves f Γ P):Γ.card≤19*E:=by
 have he:=h (Subset.refl _) hn hv ((degree0 P).trans hx) hz Dp Dp hf
 omega
theorem slope_two(hu:jdeg P≤3)(hb:¬degreeOf 0 (slope P)≤1):
  degreeOf 0 (slope P)=2∧jdeg P=3:=by
 have hh:=slope_deg P
 omega
theorem tip_ne(hb:degreeOf 0 (slope P)=2):tip P≠0:=by
 have hh:∃d∈(slope P).support,d 0=2:=by
  by_contra! hn
  have hc:degreeOf 0 (slope P)≤1:=by
   refine degreeOf_le_iff.mpr fun d hd=> ?_
   have he:=hn d hd
   have hz:=le_degreeOf_of_mem_support 0 hd
   omega
  omega
 obtain⟨d,hd,h₀⟩:=hh
 let e:=vector 0 (d 1) (d 2) (d 3)
 have he:e+Finsupp.single 0 1+Finsupp.single 0 1=d:=by
  ext i
  fin_cases i<;>simp[e,h₀]
 have h₂:(2:L)≠0:=by
  change ((2:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 intro hz
 have hc:(pderiv 0 (pderiv 0 (slope P))).coeff e=0:=by
  change (tip P).coeff e=0
  rw[hz];rfl
 rw[coeff_pderiv,coeff_pderiv,he] at hc
 have hh:e 0=0:=rfl
 rw[Finsupp.add_apply,Finsupp.single_eq_same,hh,Nat.zero_add,Nat.cast_one,Nat.cast_zero,
  zero_add,mul_one,one_add_one_eq_two] at hc
 exact mul_ne_zero (mem_support_iff.mp hd) h₂ hc
theorem mixed_ne(hb:degreeOf 0 (slope P)=2):mixed P≠0:=by
 intro hz
 exact tip_ne hb (by rw[tip,hz,map_zero])
end
/- QuartzPressure -/
section
variable{P Q:Panel}{A:I→Frame}{f:K→ Polynomial L}
 {Γ Δ:Finset K}{q:I→ℕ}{E:ℕ}
theorem GridData.filtered(h:GridData A f Γ)(hE:42614129160≤E)
  (hi:Irreducible P)(hv:degreeOf 1 P=1)(hu:jdeg P=3)
  (hb:degreeOf 0 (slope P)=2)(he:degreeOf 3 P≤E)(hf:Solves f Γ P)
  (hh:Profile A P q)(hl:∀z∈Γ,lost A (f z) (label z) q≤ misses):
  Γ.card≤7910*E:=by
 have hm:degreeOf 1 (mixed P)=0:=Nat.eq_zero_of_le_zero
  ((degreeOf_pderiv_le ..).trans (slope_low hv.le).le)
 have hz:degreeOf 3 (mixed P)≤E:=
  (degreeOf_pderiv_le ..).trans ((slope_seed P).trans he)
 by_cases h₀:Solves f Γ (mixed P)
 · have ht:=ValuePrices.small h.values hE (mixed_ne hb) hm
    ((mixed_deg P).trans (by omega)) hz h₀
   omega
 by_cases h₁:Solves f Γ (tip P)
 · have ht:=ValuePrices.small h.values hE (tip_ne hb)
    (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans hm.le))
    ((tip_deg P).trans (by omega)) ((degreeOf_pderiv_le ..).trans hz) h₁
   omega
 unfold Solves at h₀ h₁
 push Not at h₀ h₁
 obtain⟨z,hz,h₀⟩:=h₀
 obtain⟨y,hy,h₁⟩:=h₁
 have h₂:=mixed_cap hh h.injective (h.degree z hz) h₀ hv.le (h.hits z hz) (hl z hz)
 have h₃:=tip_cap hh h.injective (h.degree y hy) h₁ hu.le hv.le
 obtain⟨p,Q,hp,hnd,hj,hw,hd,hq⟩:=auxiliary hE he hi.ne_zero hu hv hh h.injective h₂ h₃
 have he':degreeOf 3 (cancel P Q p.w)≤(p.k+p.w)*E:=by
  rw[Nat.add_mul]
  exact(cancel_seed P hw).trans (Nat.add_le_add hd.le (Nat.mul_le_mul_left _ he))
 apply hp.price hE
 refine h.values (Subset.refl _) (cancel_ne hi hv hw hnd) (cancel_low hv.le _ _)
  (cancel_degree hu.le hj hw) he' hp.degree_limits.1 (hp.degree_limits.2.trans Dp) ?_
 intro z hz
 exact cancel_zero hw (hf z hz) (hq (f z) (label z) (h.degree z hz) (h.hits z hz) (hl z hz) (hf z hz))
theorem GridData.hard(h:GridData A f Γ)(hE:42614129160≤E)
  (hi:Irreducible P)(hv:degreeOf 1 P=1)(hu:jdeg P≤3)
  (hb:¬degreeOf 0 (slope P)≤1)(he:degreeOf 3 P+3≤E)(hf:Solves f Γ P):
  Γ.card≤9269*E:=by
 obtain⟨hb,hu⟩:=slope_two hu hb
 obtain⟨q,hh⟩:=exists_profile A hi hu.le hv
 have hl:=bad_price hh hi hu.le hv he hf
 let Δ:=Γ.filter fun z=> ¬misses<lost A (f z) (label z) q
 have hs:Δ⊆Γ:=filter_subset ..
 have hm:∀z∈Δ,lost A (f z) (label z) q≤ misses:=
  fun _ hz=>le_of_not_gt (mem_filter.mp hz).2
 have hr:=(h.mono hs).filtered hE hi hv hu hb (by omega)
  (fun z hz=>hf z (hs hz)) hh hm
 have he':(bad A q f Γ).card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 omega
end
/- QuartzSplit -/
section
variable{P Q:Panel}{A:I→Frame}{f:K→ Polynomial L}
 {Γ Δ:Finset K}{E:ℕ}
theorem find_slope(hv:degreeOf 1 P=1):
  ∃Q:Panel,Q∣P∧Irreducible Q∧degreeOf 1 Q=1:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hv
 | unit u hu=>
  have he:=deg_dvd 1 (hu.dvd:u∣(1:Panel)) one_ne_zero
  simp[hv] at he
 | mul Q J hQ hJ ih=>
  rw[degreeOf_mul_eq hJ.ne_zero hQ] at hv
  by_cases he:degreeOf 1 J=1
  · exact⟨J,dvd_mul_right ..,hJ,he⟩
  obtain⟨R,hR,hi,hr⟩:=ih (by omega)
  exact⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
def WeakPrices(f:K→ Polynomial L)(Γ:Finset K)(E:ℕ):Prop:=
 ∀{Δ:Finset K},Δ⊆Γ→ ∀{P:Panel},P≠0→degreeOf 1 P=1 →
  jdeg P≤3→degreeOf 0 (slope P)≤1→degreeOf 3 P+3≤E →
  Solves f Δ P→Δ.card≤9639*E+41
theorem GridData.full(h:GridData A f Γ)(hE:42614129160≤E)
  (hw:WeakPrices f Γ E)(hn:P≠0)(hv:degreeOf 1 P≤1)(hu:jdeg P≤3)
  (he:degreeOf 3 P+3≤E)(hf:Solves f Γ P):Γ.card≤9650*E:=by
 by_cases hz:degreeOf 1 P=0
 · have hc:=ValuePrices.cubic h.values hE hn hz hu (by omega) hf
   omega
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=find_slope (show degreeOf 1 P=1 by omega)
 have hR:=right_ne_zero_of_mul hn
 have hj:jdeg Q+jdeg R≤3:=by
  rw[←show jdeg (Q*R)=jdeg Q+jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
  exact hu
 rw[degreeOf_mul_eq hi.ne_zero hR] at he hv
 have hc:=degree1 Q
 let Δ:=Γ.filter fun z=>sample (f z) (label z) Q=0
 let Ω:=Γ.filter fun z=> ¬sample (f z) (label z) Q=0
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hΩ:Ω⊆Γ:=filter_subset ..
 have hΔ':Solves f Δ Q:=fun _ hz=>(mem_filter.mp hz).2
 have hΩ':Solves f Ω R:=by
  intro z hz
  have hs:=hf z (hΩ hz)
  rw[map_mul] at hs
  exact(mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
 have hr:=ValuePrices.small (h.mono hΩ).values hE hR
  (by omega) (by omega) (by omega) hΩ'
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 by_cases hb:degreeOf 0 (slope Q)≤1
 · have hm:=hw hΔ hi.ne_zero hQ (by omega) hb (by omega) hΔ'
   omega
 · have hm:=(h.mono hΔ).hard hE hi hQ (by omega) hb (by omega) hΔ'
   omega
end
/- QuartzEmbed -/
section
abbrev CoeffPanel:=MvPolynomial (Fin 4) (Polynomial L)
def xp:Polynomial L →+* Panel:=Polynomial.eval₂RingHom MvPolynomial.C xVar
def gather:Panel →+* CoeffPanel:=
 eval₂Hom (MvPolynomial.C.comp Polynomial.C) ![MvPolynomial.X 0,MvPolynomial.X 1,
  MvPolynomial.C Polynomial.X,MvPolynomial.X 3]
def unpack:CoeffPanel →+* Panel:=eval₂Hom xp MvPolynomial.X
def embed:Panel →+* Law:=(MvPolynomial.map (algebraMap (Polynomial L) XField)).comp gather
@[simp] theorem xp_C (a:L):xp (Polynomial.C a)=MvPolynomial.C a:=
 Polynomial.eval₂_C _ _
@[simp] theorem xp_X:xp Polynomial.X=xVar:=Polynomial.eval₂_X ..
theorem gather_inj:Function.Injective gather:=by
 have hl:Function.LeftInverse unpack gather:=by
  intro P
  induction P using MvPolynomial.induction_on with
  | C a=>
   rw[gather,unpack,eval₂Hom_C,RingHom.comp_apply,eval₂Hom_C,xp_C]
  | add P Q hp hq=>rw[map_add,map_add,hp,hq]
  | mul_X P i hp=>
   rw[map_mul,map_mul,hp]
   fin_cases i<;>simp[gather,unpack,xVar]
 exact hl.injective
theorem embed_inj:Function.Injective embed:=
 (MvPolynomial.map_injective _ (RatFunc.algebraMap_injective L)).comp gather_inj
theorem embed_ne{P:Panel}(h:P≠0):embed P≠0:=
 fun he=>h (embed_inj (he.trans (map_zero embed).symm))
@[simp] theorem embed_C (a:L):embed (MvPolynomial.C a)=MvPolynomial.C (RatFunc.C a):=by
 rw[embed,RingHom.comp_apply,gather,eval₂Hom_C,RingHom.comp_apply,map_C,RatFunc.algebraMap_C]
@[simp] theorem embed_U:embed uVar=MvPolynomial.X 0:=by
 simp[embed,gather,uVar]
@[simp] theorem embed_V:embed vVar=MvPolynomial.X 1:=by
 simp[embed,gather,vVar]
@[simp] theorem embed_X:embed xVar=MvPolynomial.C RatFunc.X:=by
 simp[embed,gather,xVar,RatFunc.algebraMap_X]
@[simp] theorem embed_Z:embed zVar=MvPolynomial.X 3:=by
 simp[embed,gather,zVar]
theorem embed_xp(b:Polynomial L):
  embed (xp b)=MvPolynomial.C (algebraMap (Polynomial L) XField b):=by
 induction b using Polynomial.induction_on' with
 | add P Q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X,map_mul,map_pow,
   embed_C,embed_X,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_mul,map_pow]
def lifted(g:Decoders)(z:K):Fin 4→XField:=
 ![physical (g z),physical (g z).derivative,0,seed z]
theorem embed_eval(P:Panel)(g:Decoders)(z:K):
  eval (lifted g z) (embed P) =
   algebraMap (Polynomial L) XField (sample (liftPoly (g z)) (label z) P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>rw[embed_C,eval_C,sample,insert_C,RatFunc.algebraMap_C]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,map_mul,map_mul,hp]
  congr 1
  fin_cases i<;>simp[lifted,gather,embed,sample,insert,physical,seed,label,
   K1_14.liftPoly,Polynomial.derivative_map,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
end
/- QuartzSupport -/
section
def Thin(P:Panel):= ∀d∈P.support,d 1=0∨d 0+d 1≤2
def reduced(d:Exp):=vector (d 0) (d 1) 0 (d 3)
theorem embed_mono(d:Exp)(a:L):
  embed (monomial d a)=monomial (reduced d) (RatFunc.C a*RatFunc.X^(d 2)):=by
 rw[monomial4,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  embed_C,embed_U,embed_V,embed_X,embed_Z,monomial_eq,Finsupp.prod_fintype _ _
  (fun _=>pow_zero _),Fin.prod_univ_four,reduced,vector₀,vector₁,vector₂,vector₃,
  map_mul,map_pow,pow_zero]
 ring
variable{P:Panel}{d:Exp}{i:Fin 4}{B w E:ℕ}
theorem embed_index(hd:d∈(embed P).support):
  ∃e∈P.support,reduced e=d:=by
 rw[P.as_sum,map_sum] at hd
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 refine⟨e,he,?_⟩
 rw[embed_mono,support_monomial] at hm
 split at hm
 · exact(notMem_empty _ hm).elim
 · exact(mem_singleton.mp hm).symm
theorem embed_jdeg(P:Panel):jetDegree (embed P)≤jdeg P:=by
 apply jetDegree_le
 intro d hd
 obtain⟨e,he,rfl⟩:=embed_index hd
 exact jdeg_index (d:=e) he
theorem embed_deg(P:Panel)(i:Fin 4):degreeOf i (embed P)≤degreeOf i P:=by
 apply degreeOf_le_iff.mpr
 intro d hd
 obtain⟨e,he,rfl⟩:=embed_index hd
 refine le_trans ?_ (le_degreeOf_of_mem_support _ he)
 fin_cases i<;>simp[reduced]
theorem embed_deg₂(P:Panel):degreeOf 2 (embed P)=0:=by
 apply Nat.eq_zero_of_le_zero
 apply degreeOf_le_iff.mpr
 intro d hd
 obtain⟨e,he,rfl⟩:=embed_index hd
 exact le_rfl
theorem embed_slope(hp:Thin P):degreeOf 0 (pderiv 1 (embed P))≤1:=by
 apply degreeOf_le_iff.mpr
 intro d hd
 obtain⟨e,he,hd'⟩:=embed_index (pderiv_index hd)
 have he₀:=DFunLike.congr_fun hd' 0
 have he₁:=DFunLike.congr_fun hd' 1
 simp[reduced] at he₀ he₁
 have:=hp e he
 omega
theorem thin_of(hv:degreeOf 1 P≤1)(hl:degreeOf 0 (slope P)≤1):Thin P:=by
 intro d hd
 by_cases he:d 1=0
 · exact Or.inl he
 have hh:=degreeOf_le_iff.mp hv d hd
 have he':d 1=1:=by omega
 let m:=d-Finsupp.single 1 1
 have hm:m+Finsupp.single 1 1=d:=by
  ext i
  by_cases hi:i=1
  · subst i;simp[m,he']
  · simp[m,hi]
 have hₘ:m∈(slope P).support:=by
  rw[slope,mem_support_iff,coeff_pderiv,hm]
  simpa[m,he'] using mem_support_iff.mp hd
 have ht:=degreeOf_le_iff.mp hl m hₘ
 simp[m] at ht
 omega
end
/- QuartzDen -/
section
variable{P:Panel}{H:Law}{i:Fin 4}{d:Exp}{w n:ℕ}
theorem xp_wt(w:Fin 4→ℕ)(hw:w 2=0)(b:Polynomial L):
  weightedTotalDegree w (xp b)=0:=by
 induction b using Polynomial.induction_on' with
 | add P Q hP hQ=>
  rw[map_add]
  exact Nat.eq_zero_of_le_zero ((wt_add ..).trans (by rw[hP,hQ,max_self]))
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X]
  exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
   ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
    (by rw[weightedTotalDegree_C,wt_var,hw,mul_zero,zero_add])))
theorem xp_deg(hi:i≠2)(b:Polynomial L):degreeOf i (xp b)=0:=by
 rw[←weightedTotalDegree_piSingle]
 exact xp_wt _ (Pi.single_eq_of_ne hi.symm _) _
def clearLaw(H:Law)(v:Exp→ Polynomial L):Panel:=
 ∑d∈H.support,xp (v d)*monomial d 1
theorem clear_jdeg(H:Law)(v:Exp→ Polynomial L):
  jdeg (clearLaw H v)≤jetDegree H:=by
 refine wt_sum _ _ _ fun d hd=> ?_
 refine(weightedTotalDegree_mul_le ..).trans ?_
 rw[xp_wt _ Dp,zero_add,weightedTotalDegree_monomial _ _ _ one_ne_zero,exp_weight]
 simpa using jet_index hd
theorem clear_deg(hi:i≠2)(H:Law)(v:Exp→ Polynomial L):
  degreeOf i (clearLaw H v)≤degreeOf i H:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 refine(degreeOf_mul_le ..).trans ?_
 rw[xp_deg hi,zero_add,degreeOf_monomial_eq _ _ one_ne_zero]
 exact le_degreeOf_of_mem_support _ hd
theorem embed_clear(hc:degreeOf 2 H=0){v:Exp→ Polynomial L}{b:XField}
  (hv:∀d∈H.support,algebraMap (Polynomial L) XField (v d)=b*H.coeff d):
  embed (clearLaw H v)=MvPolynomial.C b*H:=by
 rw[clearLaw,map_sum]
 conv_rhs=>rhs;rw[H.as_sum]
 rw[mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have he:d 2=0:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans hc.le)
 have hr:reduced d=d:=by ext j;fin_cases j<;>simp[reduced,he]
 rw[map_mul,embed_xp,hv d hd,embed_mono,hr,he,pow_zero,map_one,one_mul,
  map_mul,mul_assoc,C_mul_monomial,mul_one]
theorem clear_exists(H:Law)(hc:degreeOf 2 H=0):
  ∃(P:Panel) (b:XField),b≠0∧embed P=MvPolynomial.C b*H ∧
   jdeg P≤jetDegree H∧degreeOf 1 P≤degreeOf 1 H∧degreeOf 3 P≤degreeOf 3 H:=by
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples
  (nonZeroDivisors (Polynomial L)) H.support (fun d=>H.coeff d)
 have hu (d:Exp):∃u:Polynomial L,d∈H.support →
   algebraMap (Polynomial L) XField u=algebraMap (Polynomial L) XField b.val*H.coeff d:=by
  by_cases hd:d∈H.support
  · have hm:∃u:Polynomial L,algebraMap (Polynomial L) XField u =
      algebraMap (Polynomial L) XField b.val*H.coeff d:=by
     rw[←Algebra.smul_def]
     exact hb d hd
    obtain⟨u,h⟩:=hm
    exact⟨u,fun _=>h⟩
  · exact⟨0,fun h=>(hd h).elim⟩
 choose v hv using hu
 exact⟨clearLaw H v,_,(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
  (nonZeroDivisors.ne_zero b.property),embed_clear hc hv,clear_jdeg H v,
  clear_deg Dp H v,clear_deg Dp H v⟩
end
/- QuartzRaw -/
section
variable{P:Panel}{H:Law}{d:Exp}{E:ℕ}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def raw(g:Decoders)(z:K):=liftPoly (g z)
theorem reindex_index{f:Exp→Exp}(hd:d∈(reindex H H.support f).support):
  ∃e∈H.support,f e=d:=by
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 refine⟨e,he,?_⟩
 rw[support_monomial] at hm
 split at hm
 · exact(notMem_empty _ hm).elim
 · exact(mem_singleton.mp hm).symm
theorem pack_jdeg(H:Law):jetDegree (pack H)≤jetDegree H:=by
 apply jetDegree_le
 intro d hd
 obtain⟨e,he,rfl⟩:=reindex_index (H:=H) (f:=packExp) hd
 rw[packExp0,packExp1]
 exact jet_index he
theorem raw_law(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)(he:seedDegree H≤E)
  (hc:Counts g Γ H):
  ∃P:Panel,P≠0∧jdeg P≤3∧degreeOf 1 P≤1∧degreeOf 3 P≤E ∧
   Solves (raw g) Γ P:=by
 obtain⟨P,b,hb,h₀,h₁,h₂,h₃⟩:=clear_exists (pack H) (pack_degree2 H)
 have hp:P≠0:=by
  intro hz
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hn) h₀.symm
 refine⟨P,hp,h₁.trans ((pack_jdeg H).trans hx),h₂.trans ((pack_degree1 H).trans hv),
  h₃.trans ((pack_degree3 H).trans he),?_⟩
 intro z hz
 apply RatFunc.algebraMap_injective L
 rw[raw,←embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem raw_value(h:Input r g t B V F a w)(hΓ:Γ⊆t):
  ValuePrices (raw g) Γ:=by
 intro Δ hs P n e hn hv hu he hlo hhi hf
 refine h.scalar_small (hs.trans hΓ) (embed_ne hn)
  (Nat.eq_zero_of_le_zero ((embed_deg P 1).trans hv.le)) (embed_deg₂ P)
  ((embed_deg P 0).trans hu) ((embed_deg P 3).trans (he.trans (Nat.le_add_right e n))) hlo hhi ?_
 intro z hz
 have hh:eval (Curve.scalarPoint g z) (embed P)=eval (lifted g z) (embed P):=by
  rw[eval_eq',eval_eq']
  refine sum_congr rfl fun d hd=> ?_
  have he':=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
   ((embed_deg P 1).trans hv.le))
  rw[Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
  rfl
 rw[hh,embed_eval]
 exact(congrArg _ (hf z hz)).trans (map_zero _)
end
end Pressure
end Quartz71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzHom -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
section
structure Map2 where
 D:Panel
 U:Panel
 V:Panel
def index(d:Exp):=d 0+2*d 1
namespace Map2
variable(M:Map2){n:ℕ}{P:Panel}
def mono(n:ℕ)(d:Exp)(a:L):=
 MvPolynomial.C a*M.U^(d 0)*M.V^(d 1)*xVar^(d 2)*zVar^(d 3)*M.D^(n-index d)
def lift(n:ℕ)(P:Panel):= ∑d∈P.support,M.mono n d (P.coeff d)
theorem index_bound{d:Exp}(hx:jdeg P+degreeOf 1 P≤n)(hd:d∈P.support):
  index d≤n:=by
 have h₀:=jdeg_index hd
 have h₁:=le_degreeOf_of_mem_support 1 hd
 unfold index
 omega
variable{R:Type} [CommRing R](ρ τ:Panel →+* R)
structure Respects:Prop where
 ground:∀a,ρ (MvPolynomial.C a)=τ (MvPolynomial.C a)
 x:ρ xVar=τ xVar
 z:ρ zVar=τ zVar
 u:ρ M.U=ρ M.D*τ uVar
 v:ρ M.V=ρ M.D^2*τ vVar
variable{M ρ τ}
theorem Respects.read_mono(h:M.Respects ρ τ){d:Exp}(hn:index d≤n)(a:L):
  ρ (M.mono n d a)=ρ M.D^n*τ (monomial d a):=by
 have he:ρ M.D^n=ρ M.D^(d 0)*(ρ M.D^2)^(d 1)*ρ M.D^(n-index d):=by
  rw[←pow_mul,←pow_add,←pow_add,show d 0+2*d 1=index d by rfl,Nat.add_sub_of_le hn]
 rw[he,mono,monomial4]
 simp only[map_mul,map_pow,h.ground,h.x,h.z,h.u,h.v,mul_pow]
 ring
theorem Respects.read(h:M.Respects ρ τ)(hx:jdeg P+degreeOf 1 P≤n):
  ρ (M.lift n P)=ρ M.D^n*τ P:=by
 rw[lift,map_sum]
 conv_rhs=>rhs;rw[P.as_sum,map_sum]
 rw[mul_sum]
 exact sum_congr rfl fun d hd=>h.read_mono (index_bound hx hd) _
theorem Respects.zero(h:M.Respects ρ τ)(hx:jdeg P+degreeOf 1 P≤n)
  (he:τ P=0):ρ (M.lift n P)=0:=by
 rw[h.read hx,he,mul_zero]
theorem mono_wt(M:Map2)(w:Fin 4→ℕ)(n:ℕ)(d:Exp)(a:L):
  weightedTotalDegree w (M.mono n d a) ≤
   d 0*weightedTotalDegree w M.U+d 1*weightedTotalDegree w M.V +
   d 2*w 2+d 3*w 3+(n-index d)*weightedTotalDegree w M.D:=by
 refine(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ (weightedTotalDegree_pow_le ..))
 refine(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ ?_)
 · refine(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ ?_)
   · refine(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ (weightedTotalDegree_pow_le ..))
     refine(weightedTotalDegree_mul_le ..).trans ?_
     rw[weightedTotalDegree_C,zero_add]
     exact weightedTotalDegree_pow_le ..
   · refine(weightedTotalDegree_pow_le ..).trans ?_
     rw[wt_var]
 · refine(weightedTotalDegree_pow_le ..).trans ?_
   rw[wt_var]
theorem mono_deg(M:Map2)(i:Fin 4)(hi:i≠2)(n:ℕ)(d:Exp)(a:L):
  degreeOf i (M.mono n d a) ≤
   d 0*degreeOf i M.U+d 1*degreeOf i M.V+(if i=3 then d 3 else 0) +
   (n-index d)*degreeOf i M.D:=by
 have he:=mono_wt M (Pi.single i 1) n d a
 fin_cases i<;>simp at he hi ⊢<;>exact he
end Map2
end
/- QuartzGauge -/
section
namespace Map2
variable{M:Map2}{d:Exp}{P:Panel}{n:ℕ}
structure Linear(M:Map2):Prop where
 hd:jdeg M.D=0
 hu:jdeg M.U≤1
 hv:jdeg M.V≤1
 hs:degreeOf 1 M.U=0
theorem Linear.mono_jet(h:M.Linear)(n:ℕ)(d:Exp)(a:L):
  jdeg (M.mono n d a)≤d 0+d 1:=by
 refine(mono_wt ..).trans ?_
 have hu:=Nat.mul_le_mul_left (d 0) h.hu
 have hv:=Nat.mul_le_mul_left (d 1) h.hv
 have hd:=h.hd
 unfold jdeg at hu hv hd
 simp[hd]
 omega
theorem Linear.mono_slope(h:M.Linear)(n:ℕ)(d:Exp)(a:L):
  degreeOf 1 (M.mono n d a)≤d 1:=by
 refine(mono_deg M 1 Dp ..).trans ?_
 have hd:degreeOf 1 M.D=0:=Nat.eq_zero_of_le_zero ((degree1 _).trans h.hd.le)
 have hv:=Nat.mul_le_mul_left (d 1) ((degree1 M.V).trans h.hv)
 simp[hd,h.hs]
 simpa using hv
theorem Linear.jet(h:M.Linear)(n:ℕ)(P:Panel):
  jdeg (M.lift n P)≤jdeg P:=
 wt_sum _ _ _ fun _ hd=>(h.mono_jet ..).trans (jdeg_index hd)
theorem Linear.slope(h:M.Linear)(n:ℕ)(P:Panel):
  degreeOf 1 (M.lift n P)≤degreeOf 1 P:=
 (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun _ hd=>
  (h.mono_slope ..).trans (le_degreeOf_of_mem_support 1 hd))
theorem Linear.thin(h:M.Linear)(n:ℕ)(hp:Thin P):Thin (M.lift n P):=by
 intro d hd
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 rcases hp e he with hh|hh
 · exact Or.inl (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans
    ((h.mono_slope ..).trans hh.le)))
 · exact Or.inr ((jdeg_index hm).trans ((h.mono_jet ..).trans hh))
theorem seed_out(h₀:degreeOf 3 M.D=0)(h₁:degreeOf 3 M.U≤1)
  (h₂:degreeOf 3 M.V≤1)(n:ℕ)(P:Panel):
  degreeOf 3 (M.lift n P)≤degreeOf 3 P+jdeg P:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=>
  (mono_deg M 3 Dp ..).trans ?_)
 have hu:=Nat.mul_le_mul_left (d 0) h₁
 have hv:=Nat.mul_le_mul_left (d 1) h₂
 have hz:=le_degreeOf_of_mem_support 3 hd
 have hj:=jdeg_index hd
 simp only[h₀,↓reduceIte,mul_zero,add_zero]
 omega
theorem seed_in(h₀:degreeOf 3 M.D≤1)(h₁:degreeOf 3 M.U≤1)
  (h₂:degreeOf 3 M.V≤2)(hx:jdeg P+degreeOf 1 P≤n):
  degreeOf 3 (M.lift n P)≤degreeOf 3 P+n:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=>
  (mono_deg M 3 Dp ..).trans ?_)
 have hu:=Nat.mul_le_mul_left (d 0) h₁
 have hv:=Nat.mul_le_mul_left (d 1) h₂
 have hz:=le_degreeOf_of_mem_support 3 hd
 have ht:=Nat.mul_le_mul_left (n-index d) h₀
 have hh:=index_bound hx hd
 simp only[↓reduceIte]
 unfold index at *
 omega
end Map2
end
/- QuartzSwap -/
section
structure Switch where
 B:Panel
 F:Panel
 G:Panel
namespace Switch
variable(J:Switch){P:Panel}{n:ℕ}
def rev:Switch:=⟨J.F,J.B,-J.G⟩
def N:=J.F*uVar+J.G
def dN:=pderiv 2 J.F*uVar+J.F*vVar+pderiv 2 J.G
def map2:Map2:=⟨J.B,J.N,J.B*J.dN-pderiv 2 J.B*J.N⟩
structure Base:Prop where
 b:jdeg J.B=0
 f:jdeg J.F=0
 g:jdeg J.G=0
 bn:J.B≠0
 fn:J.F≠0
variable{J}
theorem base_deriv(h:jdeg P=0):jdeg (pderiv 2 P)=0:=by
 apply Nat.eq_zero_of_le_zero
 refine jdeg_le.mpr fun d hd=> ?_
 have he:=(jdeg_index (derivative_index hd)).trans h.le
 simpa using he
theorem base_slope(h:jdeg P=0):degreeOf 1 P=0:=
 Nat.eq_zero_of_le_zero ((degree1 P).trans h.le)
theorem Base.revBase(h:J.Base):J.rev.Base where
 b:=h.f
 f:=h.b
 g:=by
  apply Nat.eq_zero_of_le_zero
  apply jdeg_le.mpr
  intro d hd
  have hd':d∈J.G.support:=by
   rw[mem_support_iff] at *
   change (-J.G).coeff d≠0 at hd
   simpa using hd
  exact(jdeg_index hd').trans h.g.le
 bn:=h.fn
 fn:=h.bn
theorem Base.base_linear(h:J.Base):J.map2.Linear:=by
 have hu:jdeg uVar=1:=wt_var _ _
 have hv:jdeg vVar=1:=wt_var _ _
 have hm:jdeg J.N≤1:=by
  refine(wt_add ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
   (h.g.le.trans (Nat.zero_le _)))
  change jdeg J.F+jdeg uVar≤1
  rw[h.f,hu]
 have hn:jdeg J.dN≤1:=by
  refine(wt_add ..).trans (max_le ((wt_add ..).trans (max_le
   ((weightedTotalDegree_mul_le ..).trans ?_) ((weightedTotalDegree_mul_le ..).trans ?_)))
   ((base_deriv h.g).le.trans (Nat.zero_le _)))
  · change jdeg (pderiv 2 J.F)+jdeg uVar≤1
    rw[base_deriv h.f,hu]
  · change jdeg J.F+jdeg vVar≤1
    rw[h.f,hv]
 refine⟨h.b,hm,?_,?_⟩
 · refine(wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
    ((weightedTotalDegree_mul_le ..).trans ?_))
   · change jdeg J.B+jdeg J.dN≤1
     rwa[h.b,zero_add]
   · change jdeg (pderiv 2 J.B)+jdeg J.N≤1
     rwa[base_deriv h.b,zero_add]
 · apply Nat.eq_zero_of_le_zero
   refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    (base_slope h.g).le)
   rw[base_slope h.f,uVar,degreeOf_X_of_ne (by decide:(1:Fin 4)≠0)]
theorem Base.out_seed(h:J.Base)
  (hb:degreeOf 3 J.B=0)(hf:degreeOf 3 J.F≤1)(hg:degreeOf 3 J.G≤1)
  (n:ℕ)(P:Panel):
  degreeOf 3 (J.map2.lift n P)≤degreeOf 3 P+jdeg P:=by
 have hu:degreeOf 3 J.N≤1:=by
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hg)
  simpa[uVar,degreeOf_X] using hf
 have hd:degreeOf 3 J.dN≤1:=by
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_)))
   ((degreeOf_pderiv_le ..).trans hg))
  · simpa[uVar,degreeOf_X] using (degreeOf_pderiv_le 2 3 J.F).trans hf
  · simpa[vVar,degreeOf_X] using hf
 refine Map2.seed_out hb hu ?_ n P
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
  ((degreeOf_mul_le ..).trans ?_))
 · rwa[hb,zero_add]
 · exact(Nat.add_le_add ((degreeOf_pderiv_le ..).trans hb.le) hu).trans Dp
theorem Base.in_seed(h:J.Base)
  (hb:degreeOf 3 J.B=0)(hf:degreeOf 3 J.F≤1)(hg:degreeOf 3 J.G≤1)
  (hx:jdeg P+degreeOf 1 P≤n):
  degreeOf 3 (J.rev.map2.lift n P)≤degreeOf 3 P+n:=by
 have hg':degreeOf 3 (-J.G)≤1:=by
  rw[degreeOf_neg]
  exact hg
 have hu:degreeOf 3 J.rev.N≤1:=by
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hg')
  simp[rev,hb,uVar,degreeOf_X]
 have hd:degreeOf 3 J.rev.dN≤1:=by
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_)))
   ((degreeOf_pderiv_le ..).trans hg'))
  · have he:=(degreeOf_pderiv_le 2 3 J.B).trans hb.le
    simp[rev,uVar,degreeOf_X]
    omega
  · simp[rev,hb,vVar,degreeOf_X]
 refine Map2.seed_in hf hu ?_ hx
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
  ((degreeOf_mul_le ..).trans ?_))
 · exact Nat.add_le_add hf hd
 · exact Nat.add_le_add ((degreeOf_pderiv_le ..).trans hf) hu
end Switch
end
/- QuartzInverse -/
section
namespace Switch
abbrev FieldP:=FractionRing Panel
abbrev inc:=algebraMap Panel FieldP
def backU(J:Switch):=(inc J.B*inc uVar-inc J.G)/inc J.F
def backV(J:Switch):=
 (inc J.B*inc vVar+inc (pderiv 2 J.B)*inc uVar-
  inc (pderiv 2 J.F)*J.backU-inc (pderiv 2 J.G))/inc J.F
def back(J:Switch):Panel →+* FieldP:=
 eval₂Hom (inc.comp MvPolynomial.C) ![J.backU,J.backV,inc xVar,inc zVar]
theorem back_u(J:Switch):J.back uVar=J.backU:=eval₂Hom_X' ..
theorem back_v(J:Switch):J.back vVar=J.backV:=eval₂Hom_X' ..
theorem inc_ne{P:Panel}(hn:P≠0):inc P≠0:=
 (map_ne_zero_iff inc (IsFractionRing.injective Panel FieldP)).mpr hn
theorem fixed_base(J:Switch){P:Panel}(hp:jdeg P=0):J.back P=inc P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hx:=(jdeg_index hd).trans hp.le
 rw[monomial4,show d 0=0 by omega,show d 1=0 by omega,pow_zero,pow_zero]
 simp[back,xVar,zVar]
variable{J:Switch}
theorem Base.back_N(h:J.Base):J.back J.N=inc J.B*inc uVar:=by
 rw[N,map_add,map_mul,fixed_base _ h.f,fixed_base _ h.g]
 rw[back_u]
 rw[backU,mul_div_cancel₀ _ (inc_ne h.fn),sub_add_cancel]
theorem Base.back_dN(h:J.Base):
  J.back J.dN=inc J.B*inc vVar+inc (pderiv 2 J.B)*inc uVar:=by
 rw[dN,map_add,map_add,map_mul,map_mul,fixed_base _ (base_deriv h.f),
  fixed_base _ h.f,fixed_base _ (base_deriv h.g)]
 rw[back_u,back_v]
 rw[backV,mul_div_cancel₀ _ (inc_ne h.fn)]
 ring
theorem Base.back_spec(h:J.Base):J.map2.Respects J.back inc:=by
 refine⟨fun a=>eval₂Hom_C ..,eval₂Hom_X' ..,eval₂Hom_X' ..,?_,?_⟩
 · change J.back J.N=J.back J.B*inc uVar
   rw[h.back_N,fixed_base _ h.b]
 · change J.back (J.B*J.dN-pderiv 2 J.B*J.N)=J.back J.B^2*inc vVar
   rw[map_sub,map_mul,map_mul,h.back_N,h.back_dN,fixed_base _ h.b,
    fixed_base _ (base_deriv h.b)]
   ring
theorem Base.lift_ne(h:J.Base){P:Panel}{n:ℕ}(hn:P≠0)
  (hx:jdeg P+degreeOf 1 P≤n):J.map2.lift n P≠0:=by
 intro hz
 have he:=h.back_spec.read hx
 rw[hz,map_zero] at he
 have hm:J.back J.map2.D≠0:=(fixed_base J h.b).trans_ne (inc_ne h.bn)
 exact mul_ne_zero (pow_ne_zero _ hm) (inc_ne hn) he.symm
end Switch
end
/- QuartzFitted -/
section
lemma derivative_static{P:Panel}(hp:jdeg P=0)(f:Polynomial L)(z:L):
  sample f z (pderiv 2 P)=(sample f z P).derivative:=by
 rw[P.as_sum,map_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=(jdeg_index hd).trans hp.le
 have hx:d 0=0:=by omega
 have hv:d 1=0:=by omega
 rw[monomial4,hx,hv,pow_zero,pow_zero,one_mul,one_mul,pderiv_C_mul,pderiv_mul,
  pderiv_pow,pderiv_pow]
 simp[sample,insert,xVar,zVar,pderiv_X,Polynomial.derivative_pow]
theorem read_u(f:Polynomial L)(z:L):sample f z uVar=f:=insert_U ..
theorem read_v(f:Polynomial L)(z:L):sample f z vVar=f.derivative:=insert_V ..
namespace Switch
variable{J:Switch}{f g:Polynomial L}{z:L}
def Fit(J:Switch)(f g:Polynomial L)(z:L):Prop:=
 sample f z J.B*g=sample f z J.F*f+sample f z J.G
theorem Base.fit_rev(h:J.Base)(hh:J.Fit f g z):J.rev.Fit g f z:=by
 change sample g z J.F*f=sample g z J.B*g+sample g z (-J.G)
 rw[map_neg,sample_fixed h.f g f,sample_fixed h.b g f,sample_fixed h.g g f,hh]
 ring
theorem Base.fit_spec(h:J.Base)(hh:J.Fit f g z):
  J.map2.Respects (sample f z) (sample g z):=by
 refine⟨fun a=>by rw[sample,sample,insert_C,insert_C],
  by rw[sample,sample,insert_X,insert_X],
  by rw[sample,sample,insert_Z,insert_Z],?_,?_⟩
 · change sample f z (J.F*uVar+J.G)=sample f z J.B*sample g z uVar
   rw[map_add,map_mul,read_u,read_u]
   exact hh.symm
 · change sample f z (J.B*J.dN-pderiv 2 J.B*J.N)=sample f z J.B^2*sample g z vVar
   have hd:=congrArg Polynomial.derivative hh
   rw[Polynomial.derivative_mul,Polynomial.derivative_add,Polynomial.derivative_mul] at hd
   have hN:sample f z J.N=sample f z J.B*g:=by
    rw[N,map_add,map_mul,read_u]
    exact hh.symm
   have hdN:sample f z J.dN=(sample f z J.B).derivative*g +
     sample f z J.B*g.derivative:=by
    rw[dN,map_add,map_add,map_mul,map_mul,derivative_static h.f,derivative_static h.g,read_u,read_v]
    exact hd.symm
   rw[map_sub,map_mul,map_mul,hN,hdN,derivative_static h.b,read_v]
   change _=sample f z J.B^2*g.derivative
   ring
end Switch
end
end Pressure
end
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
/- QuartzPrimitive -/
section
variable{ι κ:Type} [Fintype ι]
theorem normalize_aux(M:κ→ι→ Polynomial L)(x:L)
  (v:ι→ Polynomial L)(i:ι)(hn:v i≠0)
  (hv:∀z, ∑j,v j*M z j=0):
  ∃w:ι→ Polynomial L,(∃j,(w j).eval x≠0)∧ ∀z, ∑j,w j*M z j=0:=by
 by_cases hp:∃j,(v j).eval x≠0
 · exact⟨v,hp,hv⟩
 push Not at hp
 have hd (j:ι):=Polynomial.dvd_iff_isRoot.mpr (show(v j).IsRoot x from hp j)
 choose u hu using hd
 have hn':u i≠0:=by
  intro h
  exact hn ((hu i).trans (by rw[h,mul_zero]))
 have hv' (z:κ): ∑j,u j*M z j=0:=by
  apply(mul_eq_zero.mp (show(Polynomial.X-Polynomial.C x)*(∑j,u j*M z j)=0 from ?_)).resolve_left
   (Polynomial.X_sub_C_ne_zero x)
  rw[mul_sum]
  simpa only[hu,mul_assoc] using hv z
 exact normalize_aux M x u i hn' hv'
termination_by (v i).natDegree
decreasing_by
 rw[hu i,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hn',Polynomial.natDegree_X_sub_C]
 omega
theorem normalize(M:κ→ι→ Polynomial L)(x:L)
  (v:ι→XField)(hn:v≠0)
  (hv:∀z, ∑j,v j*algebraMap (Polynomial L) XField (M z j)=0):
  ∃w:ι→ Polynomial L,(∃j,(w j).eval x≠0)∧ ∀z, ∑j,w j*M z j=0:=by
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial L)) v
 have hu (j:ι):∃f:Polynomial L,algebraMap (Polynomial L) XField f =
   algebraMap (Polynomial L) XField b.val*v j:=by
  rw[←Algebra.smul_def]
  exact hb j
 choose u h using hu
 obtain⟨i,hi⟩:=Function.ne_iff.mp hn
 refine normalize_aux M x u i ?_ ?_
 · have hb':b.val≠0:=nonZeroDivisors.ne_zero b.property
   have hb'':=(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hb'
   intro hz
   have he:=h i
   rw[hz,map_zero] at he
   exact mul_ne_zero hb'' hi he.symm
 · intro z
   apply RatFunc.algebraMap_injective L
   rw[map_sum,map_zero]
   simp only[map_mul,h,mul_assoc,←mul_sum,hv,mul_zero]
end
namespace Six
/- QuartzAxisSix -/
section
abbrev Spot(e:ℕ):=Fin 6×Fin (e+1)
variable{e:ℕ}
section Algebra
variable{R:Type} [CommRing R]
def jets(u v:R):Fin 6→R:= ![1,u,u^2,v,u*v,u^3]
def entry(e:ℕ)(u v z:R)(i:Spot e):=z^(i.2:ℕ)*jets u v i.1
def coef(P:Spot e→R)(z:R)(i:Fin 6):= ∑k:Fin (e+1),P (i,k)*z^(k:ℕ)
def value6(P:Spot e→R)(u v z:R):=
 coef P z 0+coef P z 1*u+coef P z 2*u^2+coef P z 3*v+coef P z 4*(u*v)+coef P z 5*u^3
theorem entry_eq(P:Spot e→R)(u v z:R):
  ∑i,P i*entry e u v z i=value6 P u v z:=by
 rw[Fintype.sum_prod_type]
 have h (i:Fin 6):
   (∑k,P (i,k)*entry e u v z (i,k))=coef P z i*jets u v i:=by
  simp only[entry,coef,sum_mul,mul_assoc]
 simp_rw [h]
 rw[Fin.sum_univ_six]
 change coef P z 0*1+_+_+_+_+_=_
 rw[mul_one]
 rfl
theorem entry_map{S:Type} [CommRing S](j:R →+* S)(u v z:R)(i:Spot e):
  j (entry e u v z i)=entry e (j u) (j v) (j z) i:=by
 have h (a:Fin 6):j (jets u v a)=jets (j u) (j v) a:=by
  fin_cases a<;>simp[jets]
 rw[entry,entry,map_mul,map_pow,h]
def center(P:Spot e→R)(y:R)(i:Spot e):=
 ![P (0,i.2)+P (1,i.2)*y+P (2,i.2)*y^2+P (5,i.2)*y^3,
  P (1,i.2)+2*P (2,i.2)*y+3*P (5,i.2)*y^2,P (2,i.2)+3*P (5,i.2)*y,
  P (3,i.2)+P (4,i.2)*y,P (4,i.2),P (5,i.2)] i.1
theorem center_ne{P:Spot e→R}(hn:P≠0)(y:R):center P y≠0:=by
 intro hz
 apply hn
 funext i
 obtain⟨a,k⟩:=i
 have h₅:P (5,k)=0:=congrFun hz (5,k)
 have h₂:P (2,k)+3*P (5,k)*y=0:=congrFun hz (2,k)
 simp only[h₅,mul_zero,zero_mul,add_zero] at h₂
 have h₄:P (4,k)=0:=congrFun hz (4,k)
 have h₁:P (1,k)+2*P (2,k)*y+3*P (5,k)*y^2=0:=congrFun hz (1,k)
 have h₃:P (3,k)+P (4,k)*y=0:=congrFun hz (3,k)
 simp only[h₂,h₄,h₅,mul_zero,zero_mul,add_zero] at h₁ h₃
 have h₀:P (0,k)+P (1,k)*y+P (2,k)*y^2+P (5,k)*y^3=0:=congrFun hz (0,k)
 simp only[h₁,h₂,h₅,zero_mul,add_zero] at h₀
 fin_cases a
 · exact h₀
 · exact h₁
 · exact h₂
 · exact h₃
 · exact h₄
 · exact h₅
theorem center_eq(P:Spot e→R)(y u v z:R):
  value6 (center P y) (u-y) v z=value6 P u v z:=by
 have h₀:coef (center P y) z 0=coef P z 0+coef P z 1*y+coef P z 2*y^2+coef P z 5*y^3:=by
  simp only[coef,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (0,i)+P (1,i)*y+P (2,i)*y^2+P (5,i)*y^3)*z^(i:ℕ)=_
  ring
 have h₁:coef (center P y) z 1=coef P z 1+2*coef P z 2*y+3*coef P z 5*y^2:=by
  simp only[coef,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (1,i)+2*P (2,i)*y+3*P (5,i)*y^2)*z^(i:ℕ)=_
  ring
 have h₃:coef (center P y) z 3=coef P z 3+coef P z 4*y:=by
  simp only[coef,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (3,i)+P (4,i)*y)*z^(i:ℕ)=_
  ring
 have h₂:coef (center P y) z 2=coef P z 2+3*coef P z 5*y:=by
  simp only[coef,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (2,i)+3*P (5,i)*y)*z^(i:ℕ)=_
  ring
 have h₅:coef (center P y) z 5=coef P z 5:=rfl
 have h₄:coef (center P y) z 4=coef P z 4:=rfl
 rw[value6,value6,h₀,h₁,h₂,h₃,h₄,h₅]
 ring
end Algebra
theorem produce_primitive{κ:Type}(x y:L)
  (f:κ→ Polynomial L)(a:κ→ L)(P:Spot e→XField)
  (hn:P≠0)(h:∀z,value6 P
   (algebraMap (Polynomial L) XField (f z))
   (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z))=0):
  ∃Q:Spot e→ Polynomial L,(∃i,(Q i).eval x≠0) ∧
  ∀z,value6 Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0:=by
 let M (z:κ):=entry e (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))
 let P':=center P (RatFunc.C y)
 have hv (z:κ): ∑j,P' j*algebraMap (Polynomial L) XField (M z j)=0:=by
  simp only[M,P',entry_map,map_sub,RatFunc.algebraMap_C]
  rw[entry_eq,center_eq]
  exact h z
 obtain⟨Q,hQ,hw⟩:=normalize M x P' (center_ne hn _) hv
 refine⟨Q,hQ,fun z=> ?_⟩
 rw[←entry_eq]
 exact hw z
end
/- QuartzCastSix -/
section
def jetsPair:Fin 6→ℕ×ℕ:= ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0)]
def jetsSmall:Finset (ℕ×ℕ):={(0,0),(1,0),(2,0),(0,1),(1,1),(3,0)}
variable{e:ℕ}{H:Law}
theorem jetsSmall_index(hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):
  ∀d∈H.support,jetIndex d∈jetsSmall:=by
 intro d hd
 have h₀:=(jet_index hd).trans hx
 have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv
 have ht:d 1=1→d 0≤1:=by
  intro he
  let m:=d-Finsupp.single 1 1
  have hh:m+Finsupp.single 1 1=d:=by
   ext j
   by_cases hj:j=1
   · subst j
     simp[m,he]
   · simp[m,hj]
  have hₘ:m∈(pderiv 1 H).support:=by
   rw[MvPolynomial.mem_support_iff,coeff_pderiv,hh]
   simpa[m,he] using MvPolynomial.mem_support_iff.mp hd
  have hk:=(le_degreeOf_of_mem_support 0 hₘ).trans hl
  simpa[m] using hk
 simp only[jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
 omega
theorem jetsSmall_exists(d:ℕ×ℕ)(hd:d∈jetsSmall):∃i:Fin 6,jetsPair i=d:=by
 simp only[jetsSmall,mem_insert,mem_singleton] at hd
 rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact⟨3,rfl⟩
 · exact⟨4,rfl⟩
 · exact⟨5,rfl⟩
def entries(e:ℕ)(H:Law)(j:Spot e):=
 (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne(hn:H≠0)(hm:degreeOf 2 H<p)(he:seedDegree H≤e)
  (hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):entries e H≠0:=by
 intro hz
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 obtain⟨i,hi⟩:=jetsSmall_exists _ (jetsSmall_index hx hl hv d hd)
 have hh:=slice_ne hm hd
 let P:=slice H (d 0) (d 1)
 have ht:P.natDegree<e+1:=Nat.lt_succ_of_le ((slice_degree ..).trans he)
 apply Polynomial.leadingCoeff_ne_zero.mpr hh
 have hv':entries e H (i,⟨P.natDegree,ht⟩)=0:=congrFun hz _
 simp only[entries,hi,jetIndex] at hv'
 exact hv'
theorem entries_coef(he:seedDegree H≤e)(i:Fin 6)(z:K):
  coef (entries e H) (seed z) i=atom H (jetsPair i).1 (jetsPair i).2 z:=by
 rw[atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
  ←Fin.sum_univ_eq_sum_range]
 rfl
theorem entries_eval(he:seedDegree H≤e)(hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1)
  (u v:XField)(z:K):value6 (entries e H) u v (seed z) =
  eval ![u,v,seed z,seed (σ z)] H:=by
 rw[value6,eval_slices _ (jetsSmall_index hx hl hv)]
 simp only[entries_coef he,jetsSmall,sum_insert (by decide:(0,0) ∉
  ({(1,0),(2,0),(0,1),(1,1),(3,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(1,0)∉({(2,0),(0,1),(1,1),(3,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(2,0)∉({(0,1),(1,1),(3,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(0,1)∉({(1,1),(3,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(1,1)∉({(3,0)}:Finset (ℕ×ℕ))),sum_singleton]
 change atom H 0 0 z+atom H 1 0 z*u+atom H 2 0 z*u^2 +
  atom H 0 1 z*v+atom H 1 1 z*(u*v)+atom H 3 0 z*u^3=_
 unfold atom
 ring
theorem entries_apply(he:seedDegree H≤e)(hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1)
  {g:Decoders}{z:K}(hz:eval (point g z) H=0):
  value6 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
   (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
   (RatFunc.C (algebraMap K L z))=0:=by
 change value6 (entries e H) _ _ (seed z)=0
 have hh:(liftPoly (g z)).derivative=liftPoly (g z).derivative:=Polynomial.derivative_map ..
 rw[entries_eval he hx hl hv,hh]
 exact hz
end
end Six
/- QuartzForm -/
section
abbrev Vec(e:ℕ):=Fin (e+1)→ L
abbrev Mat(b e:ℕ):=Fin (b+1)→Vec e
variable{b e:ℕ}
def atZ(v:Vec e)(z:L):= ∑j,v j*z^(j:ℕ)
def form(Q:Mat b e)(u z:L):= ∑i,atZ (Q i) z*u^(i:ℕ)
def poly(Q:Mat b e):Row:=
 ∑ij:Fin (b+1)×Fin (e+1),monomial (powers (ij.1,ij.2)) (Q ij.1 ij.2)
theorem poly_ne{Q:Mat b e}(h:Q≠0):poly Q≠0:=by
 intro he
 apply h
 funext i j
 have hh:(poly Q).coeff (powers (i,j))=(0:Row).coeff (powers (i,j)):=by rw[he]
 rw[poly,coeff_sum,sum_eq_single_of_mem (i,j) (mem_univ _),coeff_monomial,ite_eq_left rfl] at hh
 · exact hh
 · intro a ha hne
   rw[coeff_monomial]
   apply ite_eq_right
   intro ht
   have hv:=powers_inj ht
   exact hne (Prod.ext (Fin.ext (congrArg Prod.fst hv)) (Fin.ext (congrArg Prod.snd hv)))
theorem poly_deg(Q:Mat b e):degreeOf 0 (poly Q)≤b∧degreeOf 1 (poly Q)≤e:=by
 by_cases hz:poly Q=0
 · simp[hz]
 have hp:poly Q∈rect (b+1) (e+1):=by
  refine mem_rect.mpr fun d hd=> ?_
  unfold poly at hd
  obtain⟨a,ha,hh⟩:=mem_biUnion.mp (support_sum hd)
  rw[support_monomial] at hh
  split at hh
  · exact(notMem_empty _ hh).elim
  · rw[mem_singleton] at hh
    subst d
    exact⟨a.1.isLt,a.2.isLt⟩
 obtain⟨hu,hv⟩:=degree_of_rect hp hz
 exact⟨Nat.le_of_lt_succ hu,Nat.le_of_lt_succ hv⟩
theorem poly_eval(Q:Mat b e)(u z:L):eval ![u,z] (poly Q)=form Q u z:=by
 rw[poly,map_sum,Fintype.sum_prod_type,form]
 refine sum_congr rfl fun i _=> ?_
 rw[atZ,sum_mul]
 refine sum_congr rfl fun j _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two]
 change Q i j*(u^(i:ℕ)*z^(j:ℕ))=_
 rw[mul_comm (u^_),mul_assoc]
theorem atZ_add(A B:Vec e)(z:L):atZ (A+B) z=atZ A z+atZ B z:=by
 simp only[atZ,Pi.add_apply,add_mul,sum_add_distrib]
theorem atZ_sub(A B:Vec e)(z:L):atZ (A-B) z=atZ A z-atZ B z:=by
 simp only[atZ,Pi.sub_apply,sub_mul,sum_sub_distrib]
theorem atZ_smul(a:L)(A:Vec e)(z:L):atZ (a•A) z=a*atZ A z:=by
 simp only[atZ,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
@[simp] theorem atZ_zero (z:L):atZ (0:Vec e) z=0:=by simp[atZ]
theorem form2(A B C:Vec e)(u z:L):
  form (b:=2) ![A,B,C] u z=atZ A z+atZ B z*u+atZ C z*u^2:=by
 rw[form,Fin.sum_univ_three]
 change atZ A z*u^0+atZ B z*u^1+atZ C z*u^2=_
 rw[pow_zero,pow_one,mul_one]
theorem form1(A B:Vec e)(u z:L):
  form (b:=1) ![A,B] u z=atZ A z+atZ B z*u:=by
 rw[form,Fin.sum_univ_two]
 change atZ A z*u^0+atZ B z*u^1=_
 rw[pow_zero,pow_one,mul_one]
end
/- QuartzLocalSix -/
section
namespace Six
variable{e:ℕ}
def sp(Q:Spot e→ Polynomial L)(x:L)(i:Fin 6):Vec e:=
 fun k=>(Q (i,k)).eval x
def spD(Q:Spot e→ Polynomial L)(x:L)(i:Fin 6):Vec e:=
 fun k=>(Q (i,k)).derivative.eval x
theorem coef_sp(Q:Spot e→ Polynomial L)(x z:L)(i:Fin 6):
  (coef Q (Polynomial.C z) i).eval x=atZ (sp Q x i) z:=by
 rw[coef,Polynomial.eval_finsetSum]
 simp only[Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD(Q:Spot e→ Polynomial L)(x z:L)(i:Fin 6):
  (coef Q (Polynomial.C z) i).derivative.eval x=atZ (spD Q x i) z:=by
 rw[coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun j _=> ?_
 rw[←map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
  Polynomial.eval_mul,Polynomial.eval_C]
 rfl
variable{Q:Spot e→ Polynomial L}{f:Polynomial L}{x y z:L}
theorem hit₀(hh:f.eval x=y)
  (he:value6 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z=0:=by
 have ha:(value6 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 rw[form2,atZ_zero,zero_mul,add_zero]
 simpa only[value6,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),
  coef_sp] using ha
theorem hit₁(hh:f.eval x=y)(hd:sp Q x 3=0)
  (he:value6 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4] (f.derivative.eval x) z=0:=by
 have ha:(value6 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x=0:=by
  rw[he,map_zero,Polynomial.eval_zero]
 rw[form2,atZ_add]
 simp only[value6,show ∀a:Polynomial L,a^3=a^2*a from fun a=>pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
  Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
  hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
 linear_combination ha
theorem miss₀(hh:f.eval x≠y)(ha:sp Q x 0=0)(hd:sp Q x 3=0)
  (hr:sp Q x 4=0)
  (he:value6 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![sp Q x 1-y•sp Q x 2+y^2•sp Q x 5,
   sp Q x 2-(2*y)•sp Q x 5,sp Q x 5] (f.eval x) z=0:=by
 have hv:(value6 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 simp only[value6,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
 rw[form2,atZ_add,atZ_sub,atZ_sub,atZ_smul,atZ_smul,atZ_smul]
 apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
 rw[mul_zero]
 linear_combination hv
end Six
end
/- QuartzGrid -/
section
variable{B C D h m v e s r:ℕ}
variable{ι:Type} [Fintype ι]
def Station.bill(A:Station s r e)(B C D h m v:ℕ):=
 ∑j:Fin (A.orders m v),(A.clause B C D h m v j).cost
theorem choose_series(A:ι→ Station s r e)(B C D h m v:ℕ)
  (hd: ∑i,(A i).bill B C D h m v<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧ ∀i,(A i).satisfies m v Q:=by
 let R:(Σ i:ι,Fin ((A i).orders m v))→ Clause (Series B C D h):=
  fun p=>(A p.1).clause B C D h m v p.2
 have ht: ∑p,(R p).cost<finrank L (Series B C D h):=by
  rw[Fintype.sum_sigma]
  exact hd
 obtain⟨Q,hQ,hr⟩:=Clause.select R ht
 exact⟨Q,hQ,fun i j hj=>hr ⟨i,⟨j,hj⟩⟩⟩
theorem read_zero{Q:Series B C D h}(A:ι→ Station s r e)
  (ha:Function.Injective fun i=>(A i).x)(f:Polynomial L)(z:L)
  (hf:f.natDegree≤D)(hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m v Q)
  (hc:h≤ ∑i,(A i).contact m v f):read Q f z=0:=by
 let b:ι→ Polynomial L:=fun i=>
  (Polynomial.X-Polynomial.C (A i).x)^((A i).contact m v f)
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) (fun i=>Station.vanish (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).contact m v f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 by_contra hn
 have h₁:=Polynomial.natDegree_le_of_dvd hd hn
 rw[he] at h₁
 exact(hc.trans h₁).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
def score(A:ι→ Station s r e)(f:Polynomial L):=
 (univ.filter fun i=>f.eval (A i).x=(A i).y).card
def residue(A:ι→ Station s r e):=(univ.filter fun i=>(A i).slope≠true).card
theorem contact_total(A:ι→ Station s r e)(f:Polynomial L)(m v:ℕ):
  ∑i,(A i).contact m v f=score A f*m+residue A*v:=by
 simp only[Station.contact,Station.extra,sum_add_distrib,score,residue]
 congr 1
 · rw[←sum_filter,sum_const,smul_eq_mul]
 · have hs (i:ι):(if (A i).slope then 0 else v) =
     (if (A i).slope≠true then v else 0):=by cases he:(A i).slope<;>simp
   simp_rw [hs]
   rw[←sum_filter,sum_const,smul_eq_mul]
theorem interpolation(A:ι→ Station s r e)(ha:Function.Injective fun i=>(A i).x)
  (B C D m v a:ℕ)
  (hd: ∑i,(A i).bill B C D (a*m+residue A*v) m v <
   finrank L (Series B C D (a*m+residue A*v))):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:Decoders) (z:K),
    let f:=liftPoly (g z)
    f.natDegree≤D→a≤ score A f→(∀i,(A i).covers f (algebraMap K L z)) →
    eval (Curve.scalarPoint g z) H=0:=by
 obtain⟨Q,hQ,hs⟩:=choose_series A _ _ _ _ _ _ hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=law_degree Q
 refine⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f hf hh hw
 rw[law_eval,read_zero A ha f _ hf hw hs,map_zero]
 rw[contact_total]
 exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _
end
/- QuartzBill -/
section
theorem cost_estimate(w h u b e:ℕ):
  w*h-(w-u)*(h-b*e)≤(w-(w-u))*h+(w-u)*b*e:=by
 have hh:=Nat.mul_le_mul_left (w-u) (show h≤h-b*e+b*e by omega)
 have he:(w-(w-u))*h+(w-u)*h=w*h:=by
  rw[←Nat.add_mul,Nat.sub_add_cancel (Nat.sub_le w u)]
 rw[Nat.mul_add,←Nat.mul_assoc] at hh
 omega
variable{ι:Type} [Fintype ι]{s r e:ℕ}
namespace Station
variable(A:Station s r e)
def fee₀(B m v:ℕ):=
 ∑j∈range (A.orders m v),(A.width B j-(A.width B j-A.charge m v j))
def fee₁(B m v:ℕ):=
 ∑j∈range (A.orders m v),(A.width B j-A.charge m v j)*A.power m v j
theorem bill_le(B C D h m v:ℕ):
  A.bill B C D h m v≤A.fee₀ B m v*(C+1)+A.fee₁ B m v*e:=by
 unfold bill fee₀ fee₁
 rw[sum_mul,sum_mul,←sum_add_distrib,←Fin.sum_univ_eq_sum_range]
 exact sum_le_sum fun j _=>cost_estimate (A.width B j) (C+1)
  (A.charge m v j) (A.power m v j) e
theorem witness_bill(A:Station 2 1 e)(C D h:ℕ):
  A.bill 23 C D h 13 5 ≤
   65*(C+1)+50*e+(if A.slope≠true then 121*(C+1)+5*e else 0):=by
 refine(A.bill_le ..).trans ?_
 cases hs:A.slope
 · have h₀:A.fee₀ 23 13 5=186:=by
    simp only[fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
    decide
   have h₁:A.fee₁ 23 13 5=55:=by
    simp only[fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
    decide
   rw[h₀,h₁,ite_eq_left Dp]
   omega
 · have h₀:A.fee₀ 23 13 5=65:=by
    simp only[fee₀,orders,extra,width,charge,hs,ite_true]
    decide
   have h₁:A.fee₁ 23 13 5=50:=by
    simp only[fee₁,orders,extra,width,charge,power,hs,ite_true]
    decide
   rw[h₀,h₁,ite_eq_right Dp,add_zero]
end Station
end
end Sheet
/- QuartzBudget -/
section
namespace Sheet
variable{e:ℕ}
theorem finrank_lower(C D h:ℕ):
  (C+1)*(24*h)≤finrank L (Series 23 C D h)+(C+1)*(D*276):=by
 rw[dimension,←Nat.mul_add]
 apply Nat.mul_le_mul_left
 have hs:(∑j:Fin (23+1),(j:ℕ))=276:=by
  rw[Fin.sum_univ_eq_sum_range (fun j=>j)]
  decide
 have h₀:=sum_le_sum (s:=(univ:Finset (Fin (23+1))))
  (fun j _=>(show h≤h-D*(j:ℕ)+D*(j:ℕ) by omega))
 rw[sum_add_distrib,←mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
 exact h₀
theorem slack(e f:ℕ)(hf:f≤262144):
  262144*(65*(21*e+435*e/1000+1)+50*e)+f*(121*(21*e+435*e/1000+1)+5*e)+(21*e+435*e/1000+1)*(136504*276) <
   (21*e+435*e/1000+1)*(24*(178363*13+f*5)):=by
 have hn:=Nat.mul_le_mul_right e hf
 have hm:=Nat.mul_le_mul_right (435*e/1000) hf
 have hb:435*e≤(435*e/1000)*1000+999:=by omega
 linarith only[hn,hf,hm,hb,Nat.zero_le e]
theorem budget(A:I→ Station 2 1 e):
  ∑i,(A i).bill 23 (21*e+435*e/1000) 136504 (178363*13+residue A*5) 13 5 <
   finrank L (Series 23 (21*e+435*e/1000) 136504 (178363*13+residue A*5)):=by
 have hw:residue A≤262144:=by
  unfold residue
  exact(card_filter_le _ _).trans (by rw[card_univ,IRSProfile.card_index])
 refine lt_of_le_of_lt (sum_le_sum fun i _=>Station.witness_bill (A i) _ _ _) ?_
 rw[sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,sum_const,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((slack e (residue A) hw).trans_le (finrank_lower ..))
def anchor(i:I):=algebraMap K L (P1.node i)
def symbol(r:I→K)(i:I):=algebraMap K L (r i)
theorem anch_injective:Function.Injective anchor:=
 (algebraMap K L).injective.comp P1.node.injective
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem score_eq{s q:ℕ}{A:I→ Station s q e}
  (hx:∀i,(A i).x=anchor i)(hy:∀i,(A i).y=symbol r i)(f:Polynomial K):
  score A (liftPoly f)=(marks r f).card:=by
 apply congrArg Finset.card
 ext i
 simp only[mem_filter,marks,mem_univ,true_and,hx,hy,anchor,symbol,liftPoly,
  Polynomial.eval_map_apply,(algebraMap K L).injective.eq_iff]
end Sheet
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{e:ℕ}
theorem Input.station_count(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→ Station 2 1 e)(hx:∀i,(A i).x=anchor i)(hy:∀i,(A i).y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (liftPoly (g z)) (algebraMap K L z)):
  Γ.card≤4219*e+23:=by
 have hinj:Function.Injective (fun i=>(A i).x):=by
  exact(fun i j hij=>anch_injective ((hx i).symm.trans (hij.trans (hx j))))
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=interpolation A hinj 23 (21*e+435*e/1000) 136504 13 5 178363 (budget A)
 have he:∀z∈Γ,eval (Curve.scalarPoint g z) H=0:=by
  intro z hz
  apply hh g z _ _ (hw z hz)
  · exact Polynomial.natDegree_map_le.trans (h.degree71 (hΓ hz))
  · rw[score_eq hx hy]
    exact h.hits z (hΓ hz)
 have:=h.scalar_small hΓ hn h₁ h₂ h₀ h₃ Dp Dp he
 omega
end
namespace Sheet
/- QuartzChooseSix -/
section
namespace Six
variable{e:ℕ}{κ:Type}
def Allowed(f:κ→ Polynomial L)(a:κ→ L)(x y:L)(e:ℕ):Prop:=
 ∃A:Station 2 2 e,A.x=x∧A.y=y∧ ∀z,A.covers (f z) (a z)
variable{f:κ→ Polynomial L}{a:κ→ L}{x y:L}
theorem of_slope{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x=y→form P ((f z).derivative.eval x) (a z)=0):
  Allowed f a x y e:=by
 refine⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
 intro z hz
 change eval ![(f z).derivative.eval x,a z] (poly P)=0
 rw[poly_eval]
 exact hh z hz
theorem of_value{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x≠y→form P ((f z).eval x) (a z)=0):
  Allowed f a x y e:=by
 refine⟨⟨x,y,false,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
 intro z hz
 change eval ![(f z).eval x,a z] (poly P)=0
 rw[poly_eval]
 exact hh z hz
theorem allowed_of_primitive{Q:Spot e→ Polynomial L}
  (hn:∃i,(Q i).eval x≠0)
  (hq:∀z,value6 Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0):
  Allowed f a x y e:=by
 by_contra hall
 have h₀:(![sp Q x 0,sp Q x 3,0]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (of_slope hn' fun z hz=>hit₀ hz (hq z))
 have ha:sp Q x 0=0:=congrFun h₀ 0
 have hd:sp Q x 3=0:=congrFun h₀ 1
 have h₁:(![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (of_slope hn' fun z hz=>hit₁ hz hd (hq z))
 have hr:sp Q x 4=0:=congrFun h₁ 2
 have h₂:(![sp Q x 1-y•sp Q x 2+y^2•sp Q x 5,
   sp Q x 2-(2*y)•sp Q x 5,sp Q x 5]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (of_value hn' fun z hz=>miss₀ hz ha hd hr (hq z))
 have hh₅:sp Q x 5=0:=congrFun h₂ 2
 have hc:sp Q x 2-(2*y)•sp Q x 5=0:=congrFun h₂ 1
 have hb:sp Q x 1-y•sp Q x 2+y^2•sp Q x 5=0:=congrFun h₂ 0
 rw[hh₅,smul_zero,sub_zero] at hc
 rw[hc,hh₅,smul_zero,sub_zero,smul_zero,add_zero] at hb
 obtain⟨⟨i,j⟩,hh⟩:=hn
 apply hh
 fin_cases i
 · exact congrFun ha j
 · exact congrFun hb j
 · exact congrFun hc j
 · exact congrFun hd j
 · exact congrFun hr j
 · exact congrFun hh₅ j
theorem allowed_of_value6{P:Spot e→XField}(hn:P≠0)
  (hp:∀z,value6 P (algebraMap (Polynomial L) XField (f z))
   (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z))=0)
  (x y:L):Allowed f a x y e:=by
 obtain⟨Q,hu,hw⟩:=produce_primitive x y f a P hn hp
 exact allowed_of_primitive hu hw
end Six
end
/- QuartzExtra -/
section
variable{B C D h m v e s r:ℕ}
variable{ι:Type} [Fintype ι]
variable{T W:Type} [AddCommGroup T][AddCommGroup W][Module L T][Module L W]
 [Module.Finite L T][Module.Finite L W]
namespace Clause
theorem select_extra(C:ι→ Clause T)(P:T →ₗ[L] W)
  (hc:(∑i,(C i).cost)+finrank L W<finrank L T):
  ∃a:T,a≠0∧P a=0∧ ∀i,(C i).factor∣(C i).lhs a:=by
 let E:=P.comp (LinearMap.fst L T ((i:ι)→(C i).source))
 let M:=(combine C).prod E
 have hd:finrank L (((i:ι)→(C i).target)×W) <
   finrank L (T×((i:ι)→(C i).source)):=by
  rw[finrank_prod,finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  simp only[target,source,rect_finrank]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
  rw[add_right_comm (∑i,(C i).cost),←sum_add_distrib]
  exact Nat.add_le_add_right (sum_le_sum fun i _=>by unfold cost;omega) _
 obtain⟨⟨a,b⟩,hab,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) hd)
 have ha:=congrArg Prod.fst (LinearMap.mem_ker.mp hab)
 have he (i:ι):(C i).lhs a=(C i).factor*(b i).val:=by
  have:=congrArg Subtype.val (congrFun ha i)
  exact sub_eq_zero.mp this
 refine⟨a,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),fun i=>⟨(b i).val,he i⟩⟩
 intro ha
 apply hn
 refine Prod.ext ha ?_
 funext i
 apply Subtype.ext
 exact(mul_eq_zero.mp ((he i).symm.trans (ha ▸ map_zero _))).resolve_left (C i).ne
end Clause
theorem choose_extra(A:ι→ Station s r e)(m v:ℕ)(P:Series B C D h →ₗ[L] W)
  (hd:(∑i,(A i).bill B C D h m v)+finrank L W<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧P Q=0∧ ∀i,(A i).satisfies m v Q:=by
 let R:(Σ i:ι,Fin ((A i).orders m v))→ Clause (Series B C D h):=
  fun p=>(A p.1).clause B C D h m v p.2
 have ht:(∑p,(R p).cost)+finrank L W<finrank L (Series B C D h):=by
  rw[Fintype.sum_sigma]
  exact hd
 obtain⟨Q,hQ,hP,hr⟩:=Clause.select_extra R P ht
 exact⟨Q,hQ,hP,fun i j hj=>hr ⟨i,⟨j,hj⟩⟩⟩
def remainder(q:Polynomial L)(hq:q≠0):
  Polynomial L →ₗ[L] Polynomial.degreeLT L q.natDegree where
 toFun p:=⟨p%q,Polynomial.mem_degreeLT.mpr
  ((Polynomial.degree_mod_lt p hq).trans_le Polynomial.degree_le_natDegree)⟩
 map_add' _ _:=Subtype.ext (Polynomial.add_mod ..)
 map_smul' a p:=by
  apply Subtype.ext
  change a•p%q=a•(p%q)
  rw[Polynomial.mod_def,Polynomial.mod_def,Polynomial.smul_modByMonic]
theorem remainder_dvd{p q:Polynomial L}{hq:q≠0}(h:remainder q hq p=0):q∣p:=
 EuclideanDomain.mod_eq_zero.mp (congrArg Subtype.val h)
end
/- QuartzPole -/
section
abbrev Beam:=Polynomial (Polynomial L)
abbrev coeffMap(P:Beam) (z:L):=P.eval (Polynomial.C z)
structure Pole(w:ℕ) where
 divisor:Polynomial L
 nz:divisor≠0
 F:Beam
 G:Beam
 smallF:F.natDegree≤w
 smallG:G.natDegree≤w
namespace Pole
variable{B C D h w:ℕ}(A:Pole w)
def term(i:Ix B C)(j:ℕ):Beam:=
 if j≤(i.1:ℕ) then
  Polynomial.X^(i.2:ℕ)*A.F^(B-(i.1:ℕ))*(-A.G)^((i.1:ℕ)-j) *
   ((i.1:ℕ).choose j:Beam)
 else 0
theorem term_degree(i:Ix B C)(j:ℕ):
  (A.term i j).natDegree≤C+(B-j)*w:=by
 unfold term
 split
 · rename_i hj
   refine Polynomial.natDegree_mul_le.trans ?_
   rw[Polynomial.natDegree_natCast,add_zero]
   have h₀:B-j=B-(i.1:ℕ)+((i.1:ℕ)-j):=by omega
   rw[h₀,Nat.add_mul,←Nat.add_assoc]
   refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)) ?_)
   · rw[Polynomial.natDegree_X_pow]
     exact Nat.le_of_lt_succ i.2.isLt
   · rw[Polynomial.natDegree_pow]
     exact Nat.mul_le_mul_left _ A.smallF
   · rw[Polynomial.natDegree_pow,Polynomial.natDegree_neg]
     exact Nat.mul_le_mul_left _ A.smallG
 · simp
def trans(Q:Series B C D h)(j:ℕ):Beam:=
 ∑i,Polynomial.C (Q i).val*A.term i j
theorem trans_degree(Q:Series B C D h)(j:ℕ):
  (A.trans Q j).natDegree≤C+(B-j)*w:=
 Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _=>
  (Polynomial.natDegree_C_mul_le ..).trans (A.term_degree i j)
def functional(B C D h j k:ℕ):Series B C D h →ₗ[L] Polynomial L where
 toFun Q:=(A.trans Q j).coeff k
 map_add' Q R:=by
  simp only[trans,Pi.add_apply,Submodule.coe_add,map_add,add_mul,sum_add_distrib,
   Polynomial.coeff_add]
 map_smul' a Q:=by
  simp only[trans,Pi.smul_apply,Submodule.coe_smul,Polynomial.finsetSum_coeff,
   Polynomial.coeff_C_mul,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]
abbrev output(B C:ℕ):=(j:Fin (B+1)) →
 Fin (C+(B-(j:ℕ))*w+1)→ ↥(Polynomial.degreeLT L (A.divisor^(B-(j:ℕ))).natDegree)
def project(B C D h:ℕ):Series B C D h →ₗ[L] A.output B C:=
 LinearMap.pi fun j=>LinearMap.pi fun k=>
  (remainder _ (pow_ne_zero _ A.nz)).comp (A.functional B C D h j k)
theorem trans_dvd{Q:Series B C D h}(hq:A.project B C D h Q=0)
  (z:L)(j:ℕ)(hj:j<B+1):A.divisor^(B-j)∣coeffMap (A.trans Q j) z:=by
 rw[coeffMap,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (A.trans_degree Q j))]
 refine Finset.dvd_sum fun k hk=>dvd_mul_of_dvd_left ?_ _
 exact remainder_dvd (hq:=pow_ne_zero _ A.nz)
  (congrFun (congrFun hq ⟨j,hj⟩) ⟨k,mem_range.mp hk⟩)
def size(B C w n:ℕ):= ∑j∈range (B+1),(C+(B-j)*w+1)*((B-j)*n)
theorem project_dim(B C:ℕ):finrank L (A.output B C)=size B C w A.divisor.natDegree:=by
 unfold output size
 rw[finrank_pi_fintype,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun j _=> ?_
 rw[finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
  LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv L _),finrank_pi,Fintype.card_fin,
  Polynomial.natDegree_pow]
end Pole
end
/- QuartzRestore -/
section
namespace Pole
variable{B C D h w:ℕ}(A:Pole w)
def value(f:Polynomial L)(z:L):=coeffMap A.F z*f+coeffMap A.G z
theorem term_sum(i:Ix B C)(z:L)(f:Polynomial L):
  (∑j∈range (B+1),coeffMap (A.term i j) z*(A.value f z)^j) =
   (coeffMap A.F z)^B*f^(i.1:ℕ)*(Polynomial.C z)^(i.2:ℕ):=by
 have hs:=(show range ((i.1:ℕ)+1)⊆range (B+1) from
  range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.1.isLt)))
 rw[←sum_subset hs (by
  intro j hj hji
  have ht:¬j≤(i.1:ℕ):=fun h=>hji (mem_range.mpr (Nat.lt_succ_of_le h))
  rw[term,ite_eq_right ht,coeffMap,Polynomial.eval_zero,zero_mul])]
 let pointValue:=A.value f z
 have hk:pointValue + -coeffMap A.G z=coeffMap A.F z*f:=add_neg_cancel_right ..
 calc
  _=Polynomial.C z^(i.2:ℕ)*(coeffMap A.F z)^(B-(i.1:ℕ)) *
    (pointValue + -coeffMap A.G z)^(i.1:ℕ):=by
   rw[add_pow,mul_sum]
   refine sum_congr rfl fun j hj=> ?_
   rw[term,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
   simp only[coeffMap,Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_natCast]
   unfold pointValue
   ring
  _=_:=by
   rw[hk,mul_pow]
   calc
    _=(coeffMap A.F z)^(B-(i.1:ℕ))*(coeffMap A.F z)^(i.1:ℕ) *
       f^(i.1:ℕ)*(Polynomial.C z)^(i.2:ℕ):=by ring
    _=_:=by rw[←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.1.isLt)]
theorem trans_sum(Q:Series B C D h)(z:L)(f:Polynomial L):
  (∑j∈range (B+1),coeffMap (A.trans Q j) z*(A.value f z)^j) =
   (coeffMap A.F z)^B*read Q f z:=by
 simp only[trans,coeffMap,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,sum_mul]
 rw[sum_comm,read,mul_sum]
 refine sum_congr rfl fun i _=> ?_
 simp only[mul_assoc,←mul_sum]
 have ht:=A.term_sum i z f
 unfold coeffMap at ht
 rw[ht]
 ring
def works(f:Polynomial L)(z:L):Prop:=
 IsCoprime A.divisor (coeffMap A.F z)∧A.divisor∣A.value f z
theorem read_dvd{Q:Series B C D h}(hq:A.project B C D h Q=0)
  {z:L}{f:Polynomial L}(hw:A.works f z):A.divisor^B∣read Q f z:=by
 apply hw.1.pow.dvd_of_dvd_mul_left (y:=(coeffMap A.F z)^B)
 rw[←A.trans_sum]
 refine Finset.dvd_sum fun j hj=> ?_
 have he:=mul_dvd_mul (A.trans_dvd hq z j (mem_range.mp hj)) (pow_dvd_pow_of_dvd hw.2 j)
 rwa[←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at he
end Pole
end
end Sheet
end
end Quartz71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzDuo -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
section
variable{B C D h m v e s r w₁ w₂:ℕ}
variable{ι:Type} [Fintype ι]
def avoids(P:Pole w₁)(A:ι→ Station s r e):Prop:=
 ∀i,P.divisor.eval (A i).x≠0
theorem coprime_grid{P:Pole w₁}{A:ι→ Station s r e}(hp:avoids P A)
  (j:ι→ℕ):
  IsCoprime (P.divisor^B)
   (∏i,(Polynomial.X-Polynomial.C (A i).x)^(j i)):=by
 refine IsCoprime.prod_right fun i _=>IsCoprime.pow ?_
 apply IsCoprime.symm
 exact(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  (fun hh=>hp i (Polynomial.dvd_iff_isRoot.mp hh))
theorem read_poles{Q:Series B C D h}{P:Pole w₁}{R:Pole w₂}
  (A:ι→ Station s r e)(ha:Function.Injective fun i=>(A i).x)
  (hp:avoids P A)(hr:avoids R A)(hpr:IsCoprime P.divisor R.divisor)
  (f:Polynomial L)(z:L)(hf:f.natDegree≤D)
  (hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m v Q)
  (hw₁:P.works f z)(hw₂:R.works f z)
  (hx:P.project B C D h Q=0)(hy:R.project B C D h Q=0)
  (hc:h≤B*P.divisor.natDegree+B*R.divisor.natDegree + ∑i,(A i).contact m v f):
  read Q f z=0:=by
 let j (i:ι):=(A i).contact m v f
 let b (i:ι):=(Polynomial.X-Polynomial.C (A i).x)^j i
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i k hik=>
   (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i=>Station.vanish (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).contact m v f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have h₀:P.divisor^B*R.divisor^B∣read Q f z:=
  hpr.pow.mul_dvd (P.read_dvd hx hw₁) (R.read_dvd hy hw₂)
 have h₁:=((coprime_grid (B:=B) hp j).mul_left
  (coprime_grid (B:=B) hr j)).mul_dvd h₀ hd
 by_contra hn
 have hb: ∏i,b i≠0:=ne_zero_of_dvd_ne_zero hn hd
 have h₂:=Polynomial.natDegree_le_of_dvd h₁ hn
 change (P.divisor^B*R.divisor^B * ∏i,b i).natDegree≤_ at h₂
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
  Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
 exact(hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
theorem interpolation_poles(P:Pole w₁)(R:Pole w₂)
  (A:ι→ Station s r e)(ha:Function.Injective fun i=>(A i).x)
  (hp:avoids P A)(hr:avoids R A)(hpr:IsCoprime P.divisor R.divisor)
  (B C D m v a h:ℕ)
  (hh:h≤B*P.divisor.natDegree+B*R.divisor.natDegree+(a*m+residue A*v))
  (hd:(∑i,(A i).bill B C D h m v) +
   (Pole.size B C w₁ P.divisor.natDegree+Pole.size B C w₂ R.divisor.natDegree) <
   finrank L (Series B C D h)):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:Decoders) (z:K),
    let f:=liftPoly (g z)
    let l:=algebraMap K L z
    f.natDegree≤D→a≤ score A f→(∀i,(A i).covers f l) →
    P.works f l→R.works f l→eval (Curve.scalarPoint g z) H=0:=by
 let M:=(P.project B C D h).prod (R.project B C D h)
 rw[←P.project_dim,←R.project_dim,←finrank_prod] at hd
 obtain⟨Q,hQ,hM,hs⟩:=choose_extra A m v M hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=law_degree Q
 refine⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f l hf hh' hw hw₁ hw₂
 rw[law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
  (congrArg Prod.snd hM),map_zero]
 rw[contact_total]
 exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end
/- QuartzPost -/
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def lift:Polynomial K →+* Polynomial L:=Polynomial.mapRingHom (algebraMap K L)
theorem lift_C(z:K):lift (Polynomial.C z)=Polynomial.C (algebraMap K L z):=
 Polynomial.map_C ..
theorem lift_inj:Function.Injective lift:=Polynomial.map_injective _ (algebraMap K L).injective
theorem lift_degree(U:Polynomial K):(lift U).natDegree=U.natDegree:=
 Polynomial.natDegree_map _
theorem lift_clean{U:Polynomial K}(hu:NoSites U)(i:I):
  (lift U).eval (anchor i)≠0:=by
 change (U.map (algebraMap K L)).eval (algebraMap K L (P1.node i))≠0
 rw[Polynomial.eval_map_apply]
 exact(map_ne_zero_iff _ (algebraMap K L).injective).mpr (hu i)
def post(m:ℕ)(φ:Polynomial K →+* Polynomial L)(B V:Polynomial K)
  (F:Decoders)(w:K)(hn:φ B≠0):Pole m where
 divisor:=φ B
 nz:=hn
 F:=Polynomial.C (φ (F 0))+Polynomial.C (φ (F 1-F 0))*Polynomial.X^m
 G:=(Polynomial.X^m-Polynomial.C (φ (Polynomial.C w)))*Polynomial.C (φ V)
 smallF:=by
  refine(Polynomial.natDegree_add_le ..).trans (max_le (by simp)
   ((Polynomial.natDegree_C_mul_le ..).trans ?_))
  exact(Polynomial.natDegree_X_pow _).le
 smallG:=by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw[Polynomial.natDegree_C,add_zero]
  exact(Polynomial.natDegree_sub_le ..).trans
   (max_le (Polynomial.natDegree_X_pow _).le (by simp))
theorem post_works(h:Input r g t B V F a w)(m:ℕ)(φ:Polynomial K →+* Polynomial L)
  (hn:φ B≠0){z:K}(hz:z∈t)
  (hs:φ (Polynomial.C z)=Polynomial.C ((algebraMap K L z)^m))
  (hf:φ (g z)=liftPoly (g z)):
  (post m φ B V F w hn).works (liftPoly (g z)) (algebraMap K L z):=by
 let P:=post m φ B V F w hn
 have h₀:coeffMap P.F (algebraMap K L z)=φ (F z):=by
  rw[h.affine z,map_add,map_mul,hs,map_pow]
  simp only[P,post,coeffMap,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
   Polynomial.eval_X,Polynomial.eval_C]
  rw[mul_comm]
 have h₁:coeffMap P.G (algebraMap K L z)=φ (Polynomial.C (z-w)*V):=by
  rw[map_mul,map_sub,map_sub,hs,map_pow]
  simp only[P,post,coeffMap,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
   Polynomial.eval_X,Polynomial.eval_C]
 change IsCoprime (φ B) (coeffMap P.F (algebraMap K L z)) ∧
  φ B∣coeffMap P.F (algebraMap K L z)*liftPoly (g z)+coeffMap P.G (algebraMap K L z)
 rw[h₀,h₁,←hf,add_comm,←map_mul,←map_add]
 exact⟨(h.clean z hz).map φ,map_dvd φ (h.residue z hz)⟩
theorem posts(h:Input r g t B V F a w):
  ∃(P:Pole 1) (R:Pole p),P.divisor.natDegree=B.natDegree ∧
   R.divisor.natDegree=B.natDegree∧IsCoprime P.divisor R.divisor ∧
   (∀i,P.divisor.eval (anchor i)≠0)∧(∀i,R.divisor.eval (anchor i)≠0) ∧
   ∀z∈t,P.works (liftPoly (g z)) (algebraMap K L z) ∧
    R.works (liftPoly (g z)) (algebraMap K L z):=by
 have hn:lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have hn':turn B≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr h.nonzero
 have hn₂:(lift.comp turn) B≠0:=(map_ne_zero_iff _ lift_inj).mpr hn'
 have ht:NoSites (turn B):=by
  intro i
  rw[eval_turn]
  exact(map_ne_zero_iff _ σ.injective).mpr (h.sites i)
 refine⟨post 1 lift B V F w hn,post p (lift.comp turn) B V F w hn₂,lift_degree B,
  (lift_degree _).trans (turn_degree _),h.sep.map lift,lift_clean h.sites,lift_clean ht,?_⟩
 intro z hz
 refine⟨post_works h _ _ _ hz (by rw[lift_C,pow_one]) rfl,
  post_works h _ _ _ hz ?_ ?_⟩
 · have ht':turn (Polynomial.C z)=Polynomial.C (σ z):=Polynomial.map_C ..
   rw[RingHom.comp_apply,ht',lift_C]
   change Polynomial.C (algebraMap K L (z^p))=_
   rw[map_pow]
 · rw[RingHom.comp_apply,h.fixed z hz]
   rfl
end
/- QuartzMargin -/
section
variable{e:ℕ}
theorem finrank_lower41(C D h:ℕ):
  (C+1)*(42*h)≤finrank L (Series 41 C D h)+(C+1)*(D*861):=by
 rw[dimension,←Nat.mul_add]
 apply Nat.mul_le_mul_left
 have hs:(∑j:Fin (41+1),(j:ℕ))=861:=by
  rw[Fin.sum_univ_eq_sum_range (fun j=>j)]
  decide
 have h₀:=sum_le_sum (s:=(univ:Finset (Fin (41+1))))
  (fun j _=>(show h≤h-D*(j:ℕ)+D*(j:ℕ) by omega))
 rw[sum_add_distrib,←mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
 exact h₀
theorem size41(C w n:ℕ):
  Pole.size 41 C w n=(C+1)*861*n+w*23821*n:=by
 have h₁:(∑i∈range 42,(41-i))=861:=by decide
 have h₂:(∑i∈range 42,(41-i)^2)=23821:=by decide
 calc
  _= ∑i∈range 42,((C+1)*(41-i)*n+w*(41-i)^2*n):=by
   refine sum_congr rfl fun i _=> ?_
   ring
  _=_:=by rw[sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,←mul_sum,h₁,h₂]
theorem Station.cubic_bill(A:Station 2 2 e)(D h:ℕ):
  A.bill 41 (27*e) D h 23 6 ≤
   192*(27*e+1)+252*e+(if A.slope≠true then 7569*e+285 else 0):=by
 refine(A.bill_le ..).trans ?_
 cases hs:A.slope
 · have h₀:A.fee₀ 41 23 6=477:=by
    simp only[fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
    decide
   have h₁:A.fee₁ 41 23 6=126:=by
    simp only[fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
    decide
   rw[h₀,h₁,ite_eq_left Dp]
   omega
 · have h₀:A.fee₀ 41 23 6=192:=by
    simp only[fee₀,orders,extra,width,charge,hs,ite_true]
    decide
   have h₁:A.fee₁ 41 23 6=252:=by
    simp only[fee₁,orders,extra,width,charge,power,hs,ite_true]
    decide
   rw[h₀,h₁,ite_eq_right Dp,add_zero]
theorem cubic_slack{e b D f:ℕ}(he:42614129160≤e)(hb:953≤b)
  (hd:D≤131071+b)(hf:f≤262144):
  262144*(192*(27*e+1)+252*e)+f*(7569*e+285) +
   (Pole.size 41 (27*e) 1 b+Pole.size 41 (27*e) p b)+(27*e+1)*(D*861) <
   (27*e+1)*(42*(41*b+41*b+(178363*23+f*6))):=by
 rw[size41,size41]
 unfold Soft.Twist.p
 have hde:=Nat.mul_le_mul_right e hd
 have hfe:=Nat.mul_le_mul_right e hf
 have hbe:=Nat.mul_le_mul_left (b-953) he
 rw[Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
 have hm₁:=Nat.mul_le_mul_right 42614129160 hb
 have hm₂:=Nat.mul_le_mul_right e hb
 have hprod:b*42614129160+953*e≤b*e+953*42614129160:=by omega
 linarith only[hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight(b f:ℕ):=41*b+41*b+(178363*23+f*6)
theorem cubic_budget(A:I→ Station 2 2 e){b D:ℕ}(he:42614129160≤e)
  (hb:953≤b)(hd:D≤131071+b):
  (∑i,(A i).bill 41 (27*e) D (budgetHeight b (residue A)) 23 6) +
   (Pole.size 41 (27*e) 1 b+Pole.size 41 (27*e) p b) <
   finrank L (Series 41 (27*e) D (budgetHeight b (residue A))):=by
 have hw:residue A≤262144:=by
  unfold residue
  exact(card_filter_le _ _).trans (by rw[card_univ,IRSProfile.card_index])
 refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _=>
  Station.cubic_bill (A i) _ _) _) ?_
 rw[sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,sum_const,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((cubic_slack he hb hd hw).trans_le (finrank_lower41 ..))
end
end Sheet
end
/- QuartzPoleCap -/
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Sheet
variable{e:ℕ}
theorem Input.cubic_station(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→ Station 2 2 e)(he:42614129160≤e)
  (hx:∀i,(A i).x=anchor i)(hy:∀i,(A i).y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (liftPoly (g z)) (algebraMap K L z)):
  Γ.card≤9639*e+41:=by
 have hinj:Function.Injective (fun i=>(A i).x):=by
  exact(fun i j hij=>anch_injective ((hx i).symm.trans (hij.trans (hx j))))
 have hb:953≤B.natDegree:=by
  have:=h.lower
  omega
 obtain⟨P,R,hP,hR,hpr,hu,hv,hz⟩:=posts h
 have hp:avoids P A:=fun i=>by rw[hx];exact hu i
 have hr:avoids R A:=fun i=>by rw[hx];exact hv i
 let D:=131071+B.natDegree-a
 let L₀:=budgetHeight B.natDegree (residue A)
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=interpolation_poles P R A hinj hp hr hpr 41 (27*e) D 23 6
  178363 L₀ (by rw[hP,hR];exact le_rfl)
  (by rw[hP,hR];exact cubic_budget A he hb (Nat.sub_le ..))
 have he':∀z∈Γ,eval (Curve.scalarPoint g z) H=0:=by
  intro z hz'
  obtain⟨hw₁,hw₂⟩:=hz z (hΓ hz')
  apply hh g z _ _ (hw z hz') hw₁ hw₂
  · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
  · rw[score_eq hx hy]
    exact h.hits z (hΓ hz')
 have:=h.scalar_small hΓ hn h₁ h₂ h₀ h₃ Dp Dp he'
 omega
end
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
/- QuartzPlace -/
section
variable{P:Panel}{H:Law}{d:Exp}{E:ℕ}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def placeIdx(d:Exp):=vector (d 0) (d 1) (d 3) 0
def place(P:Panel):=reindex (embed P) (embed P).support placeIdx
theorem place_ne(hn:P≠0):place P≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr (embed_ne hn)
 unfold place
 refine reindex_ne (H:=embed P) (f:=placeIdx) (S:=(embed P).support) ?_ hd hd
 intro u hu v hv he
 have h₂:u 2=v 2:=(Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hu).trans
  (embed_deg₂ P).le)).trans (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hv).trans
   (embed_deg₂ P).le)).symm
 ext i
 fin_cases i
 · exact DFunLike.congr_fun he 0
 · exact DFunLike.congr_fun he 1
 · exact h₂
 · exact DFunLike.congr_fun he 2
theorem place_seed(P:Panel):seedDegree (place P)≤degreeOf 3 P:=by
 have h₃:degreeOf 3 (place P)=0:=Nat.eq_zero_of_le_zero
  (reindex_degree (H:=embed P) (f:=placeIdx) (S:=(embed P).support) fun _ _=>le_rfl)
 rw[seedDegree,h₃,mul_zero,add_zero]
 refine reindex_degree (H:=embed P) (f:=placeIdx) (S:=(embed P).support) fun d hd=> ?_
 exact(le_degreeOf_of_mem_support 3 hd).trans (embed_deg P 3)
theorem place_deg₃(P:Panel):degreeOf 3 (place P)=0:=
 Nat.eq_zero_of_le_zero (reindex_degree (H:=embed P) (f:=placeIdx) (S:=(embed P).support) fun _ _=>le_rfl)
theorem place_deg₁(P:Panel):degreeOf 1 (place P)≤degreeOf 1 P:=
 reindex_degree (H:=embed P) (f:=placeIdx) (S:=(embed P).support) fun _ hd=>(le_degreeOf_of_mem_support 1 hd).trans (embed_deg P 1)
theorem place_jdeg(P:Panel):jetDegree (place P)≤jdeg P:=by
 refine jetDegree_le fun d hd=> ?_
 obtain⟨e,he,rfl⟩:=reindex_index (H:=embed P) (f:=placeIdx) hd
 exact(jet_index he).trans (embed_jdeg P)
theorem place_slope(ht:Thin P):degreeOf 0 (pderiv 1 (place P))≤1:=by
 apply degreeOf_le_iff.mpr
 intro d hd
 obtain⟨e,he,hd'⟩:=reindex_index (H:=embed P) (f:=placeIdx) (pderiv_index hd)
 obtain⟨u,hu,rfl⟩:=embed_index he
 have he₀:=DFunLike.congr_fun hd' 0
 have he₁:=DFunLike.congr_fun hd' 1
 simp[placeIdx,reduced] at he₀ he₁
 have:=ht u hu
 omega
theorem place_eval(P:Panel)(u v x y:XField):
  eval ![u,v,x,y] (place P)=eval ![u,v,0,x] (embed P):=by
 rw[place,reindex_eval,eval_eq']
 refine sum_congr rfl fun d hd=> ?_
 have hx:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans (embed_deg₂ P).le)
 rw[Fin.prod_univ_four,placeIdx,vector₀,vector₁,vector₂,vector₃,hx,pow_zero,pow_zero,
  mul_one,mul_one]
 rfl
theorem place_count(hf:Solves (raw g) Γ P):Counts g Γ (place P):=by
 intro z hz
 have he:eval (point g z) (place P)=eval (lifted g z) (embed P):=
  place_eval P (physical (g z)) (physical (g z).derivative) (seed z) (seed (σ z))
 rw[he,embed_eval]
 exact(congrArg (algebraMap (Polynomial L) XField) (hf z hz)).trans (map_zero _)
end
/- QuartzWeak -/
section
open Sheet Sheet.Six
variable{P:Panel}{H:Law}{d:Exp}{E i j:ℕ}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem slice_low_ne(hm:degreeOf 3 H=0)(hd:d∈H.support):
  slice H (d 0) (d 1)≠0:=by
 have h₃:d 3=0:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans hm.le)
 have hs:d∈sliceSupport H (d 0) (d 1):=mem_filter.mpr ⟨hd,rfl,rfl⟩
 have hc:(slice H (d 0) (d 1)).coeff (tag d)=H.coeff d:=by
  rw[slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hs,
   Polynomial.coeff_monomial_same]
  intro u hu hne
  obtain⟨hu,hu₀,hu₁⟩:=mem_filter.mp hu
  have hu₃:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hu).trans hm.le)
  apply Polynomial.coeff_monomial_of_ne
  intro he
  rw[tag,tag,h₃,hu₃,mul_zero,add_zero,add_zero] at he
  apply hne
  ext i
  fin_cases i
  · exact hu₀
  · exact hu₁
  · exact he.symm
  · exact hu₃.trans h₃.symm
 intro hz
 rw[hz,Polynomial.coeff_zero] at hc
 exact mem_support_iff.mp hd hc.symm
theorem entries_low_ne(hn:H≠0)(hm:degreeOf 3 H=0)(he:seedDegree H≤E)
  (hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):
  Six.entries E H≠0:=by
 intro hz
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 obtain⟨i,hi⟩:=Six.jetsSmall_exists _ (Six.jetsSmall_index hx hl hv d hd)
 have hh:=slice_low_ne hm hd
 let Q:=slice H (d 0) (d 1)
 have ht:Q.natDegree<E+1:=Nat.lt_succ_of_le ((slice_degree ..).trans he)
 apply Polynomial.leadingCoeff_ne_zero.mpr hh
 have hv':Six.entries E H (i,⟨Q.natDegree,ht⟩)=0:=congrFun hz _
 simp only[Six.entries,hi,jetIndex] at hv'
 exact hv'
theorem weak_law(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:H≠0)(hv:degreeOf 1 H≤1)(hm:degreeOf 3 H=0)
  (hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)
  (he:seedDegree H≤E)(hE:42614129160≤E)
  (hc:Counts g Γ H):Γ.card≤9639*E+41:=by
 let f (z:Γ):=liftPoly (g z)
 let l (z:Γ):=algebraMap K L z
 have ht (i:I):Six.Allowed f l (anchor i) (symbol r i) E:=by
  exact Six.allowed_of_value6 (f:=f) (a:=l) (entries_low_ne hn hm he hx hl hv)
   (fun z=>Six.entries_apply he hx hl hv (hc z z.property)) _ _
 unfold Six.Allowed at ht
 choose A hx hy hw using ht
 exact h.cubic_station hΓ A hE hx hy fun z hz i=>hw i ⟨z,hz⟩
theorem raw_weak(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P≤1)(hx:jdeg P≤3)(ht:Thin P)
  (he:degreeOf 3 P≤E)(hE:42614129160≤E)
  (hf:Solves (raw g) Γ P):Γ.card≤9639*E+41:=
 weak_law h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
  ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
end
section
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
/- QuartzPacketShift -/
section
variable{P:Panel}{H:Law}{J:Switch}{f:Decoders}{E:ℕ}
structure Transfer(J:Switch) (sf sg:Decoders) (t:Finset K):Prop extends J.Base where
 degreeB:degreeOf 3 J.B=0
 degreeF:degreeOf 3 J.F≤1
 degreeG:degreeOf 3 J.G≤1
 fit:∀z∈t,J.Fit (raw sg z) (raw sf z) (label z)
theorem Transfer.shift(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P≤1)(hu:jdeg P≤3)(hz:degreeOf 3 P+7≤E)
  (hf:Solves (raw g) Γ P):
  ∃Q:Panel,Q≠0∧jdeg Q≤3∧degreeOf 1 Q≤1∧degreeOf 3 Q+3≤E ∧
   Solves (raw f) Γ Q:=by
 let Q:=J.rev.map2.lift 4 P
 have hx:jdeg P+degreeOf 1 P≤4:=by omega
 have he:=ht.toBase.revBase
 have hs:degreeOf 3 Q≤degreeOf 3 P+4:=
  ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
 refine⟨Q,he.lift_ne hn hx,(he.base_linear.jet _ _).trans hu,
  (he.base_linear.slope _ _).trans hv,by omega,?_⟩
 intro z hz
 have hh:=ht.toBase.fit_rev (ht.fit z (hΓ hz))
 exact(he.fit_spec hh).zero hx (hf z hz)
theorem Transfer.back(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hf:Solves (raw f) Γ P):Solves (raw g) Γ (J.map2.lift (jdeg P+degreeOf 1 P) P):=by
 intro z hz
 exact(ht.toBase.fit_spec (ht.fit z (hΓ hz))).zero le_rfl (hf z hz)
theorem Transfer.valuePrices(ht:Transfer J f g t)(h:Input r g t B V F a w):
  ValuePrices (raw f) t:=by
 intro Δ hs P n e hn hv hu he hlo hhi hf
 have hj:jdeg P≤n:=by
  refine jdeg_le.mpr fun d hd=> ?_
  have h₀:=degreeOf_le_iff.mp hu d hd
  have h₁:=le_degreeOf_of_mem_support 1 hd
  omega
 have hl:=ht.toBase.base_linear
 have hc:degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P)≤e+n:=
  (ht.toBase.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans (Nat.add_le_add he hj)
 let Q:=J.map2.lift (jdeg P+degreeOf 1 P) P
 have hq:Q≠0:=ht.toBase.lift_ne hn le_rfl
 have hv':degreeOf 1 Q=0:=Nat.eq_zero_of_le_zero ((hl.slope _ P).trans hv.le)
 have hu':=(degree0 Q).trans ((hl.jet _ P).trans hj)
 refine h.scalar_small hs (embed_ne hq) (Nat.eq_zero_of_le_zero ((embed_deg Q 1).trans hv'.le))
  (embed_deg₂ Q) ((embed_deg Q 0).trans hu') ((embed_deg Q 3).trans hc) hlo hhi ?_
 intro z hz
 have heQ:eval (Curve.scalarPoint g z) (embed Q)=eval (lifted g z) (embed Q):=by
  rw[eval_eq',eval_eq']
  refine sum_congr rfl fun d hd=> ?_
  have he':=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
   ((embed_deg Q 1).trans hv'.le))
  rw[Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
  rfl
 rw[heQ,embed_eval]
 exact(congrArg _ (ht.back hs hf z hz)).trans (map_zero _)
theorem Transfer.weakPrices(ht:Transfer J f g t)(h:Input r g t B V F a w)
  (hE:42614129160≤E):WeakPrices (raw f) t E:=by
 intro Δ hs P hn hv hu hl he hf
 have hb:=ht.toBase
 have hc:=hb.base_linear
 have hd:degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P)≤E:=
  (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
   ((Nat.add_le_add_left hu _).trans he)
 exact raw_weak h hs (hb.lift_ne hn le_rfl) ((hc.slope _ P).trans hv.le)
  ((hc.jet _ P).trans hu) (hc.thin _ (thin_of hv.le hl)) hd hE (ht.back hs hf)
end
/- QuartzChord -/
section
variable{f:Decoders}{z:K}
def Output(B V:Polynomial K)(F g f:Decoders)(w:K)(t:Finset K):Prop:=
 ∀z∈t,B*f z=F z*g z+Polynomial.C (z-w)*(V%B)
theorem output_exists(h:Input r g t B V F a w):∃f,Output B V F g f w t:=by
 have hex (z:K):∃f,z∈t→B*f=F z*g z+Polynomial.C (z-w)*(V%B):=by
  by_cases hz:z∈t
  · have hd:B∣F z*g z+Polynomial.C (z-w)*(V%B):=by
     have hres:=h.residue z hz
     have hm:F z*g z+Polynomial.C (z-w)*(V%B) +
       B*(Polynomial.C (z-w)*(V/B)) =
       Polynomial.C (z-w)*V+F z*g z:=by
      calc
       _=Polynomial.C (z-w)*((V%B)+B*(V/B))+F z*g z:=by ring
       _=_:=by rw[EuclideanDomain.mod_add_div]
     exact(dvd_add_left (dvd_mul_right _ _)).mp (hm.symm ▸ hres)
    obtain⟨Q,hQ⟩:=hd
    exact⟨Q,fun _=>hQ.symm⟩
  · exact⟨0,fun h'=>(hz h').elim⟩
 choose f hf using hex
 exact⟨f,hf⟩
theorem Output.degree(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hz:z∈t):(raw f z).natDegree≤d₀:=by
 change (Sheet.lift (f z)).natDegree≤d₀
 rw[lift_degree]
 by_cases hn:f z=0
 · rw[hn,Polynomial.natDegree_zero];exact Nat.zero_le _
 have hu:=h.degree z hz
 have hh:=h.lower
 have hw:=h.width
 have hm:=Polynomial.natDegree_mod_lt V (show B.natDegree≠0 by omega)
 have hd:(B*f z).natDegree≤B.natDegree+d₀:=by
  rw[ho z hz]
  refine(Polynomial.natDegree_add_le ..).trans (max_le
   (Polynomial.natDegree_mul_le.trans ?_) ((Polynomial.natDegree_C_mul_le ..).trans ?_))
  · rw[h.height z hz]
    unfold d₀
    omega
  · omega
 rw[Polynomial.natDegree_mul h.nonzero hn] at hd
 omega
def frame(r:I→K)(B V:Polynomial K)(F:Decoders)(w:K)(i:I):Frame:=
 let u:=P1.node i
 let m:=(V%B).eval u
 ⟨anchor i,label (((F 0).eval u*r i-w*m)/B.eval u),
  label (((F 1-F 0).eval u*r i+m)/B.eval u)⟩
theorem Output.hit(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hz:z∈t)(i:I)(hi:i∈marks r (g z)):
  (frame r B V F w i).hit (raw f z) (label z):=by
 let u:=P1.node i
 have hs:B.eval u≠0:=h.sites i
 have hh:(g z).eval u=r i:=(mem_filter.mp hi).2
 have he:=congrArg (Polynomial.eval u) (ho z hz)
 rw[h.affine z,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,hh] at he
 have he':(f z).eval u=((F 0).eval u*r i-w*(V%B).eval u)/B.eval u +
   (((F 1-F 0).eval u*r i+(V%B).eval u)/B.eval u)*z:=by
  rw[div_mul_eq_mul_div,←add_div,eq_div_iff hs,mul_comm,he]
  ring
 change ((f z).map label).eval (label u) =
  label (((F 0).eval u*r i-w*(V%B).eval u)/B.eval u) +
   label (((F 1-F 0).eval u*r i+(V%B).eval u)/B.eval u)*label z
 rw[Polynomial.eval_map_apply,he',map_add,map_mul]
theorem Output.hits(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hz:z∈t):target≤ score (frame r B V F w) (raw f z) (label z):=by
 refine(h.hits z hz).trans (Finset.card_le_card ?_)
 exact fun i hi=>mem_filter.mpr ⟨mem_univ _,ho.hit h hz i hi⟩
def bank(B V:Polynomial K)(F:Decoders)(w:K):Switch:=
 ⟨xp (Sheet.lift B),
  xp (Sheet.lift (F 0))+zVar*xp (Sheet.lift (F 1-F 0)),
  (zVar-MvPolynomial.C (label w))*xp (Sheet.lift (V%B))⟩
theorem sample_xp(b f:Polynomial L)(z:L):sample f z (xp b)=b:=by
 induction b using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X,map_mul,
   map_pow,sample,insert_C,insert_X]
theorem bank_value(h:Input r g t B V F a w)(f:Polynomial L)(z:K):
  sample f (label z) (bank B V F w).F=Sheet.lift (F z):=by
 conv_rhs=>rw[h.affine z,map_add,map_mul,lift_C]
 dsimp only[bank]
 rw[map_add,map_mul,sample_xp,sample_xp,sample,insert_Z]
theorem bank_fit(h:Input r g t B V F a w)(ho:Output B V F g f w t)(hz:z∈t):
  (bank B V F w).Fit (raw g z) (raw f z) (label z):=by
 rw[Switch.Fit,bank_value h]
 change sample (raw g z) (label z) (xp (Sheet.lift B))*Sheet.lift (f z) =
  Sheet.lift (F z)*Sheet.lift (g z)+sample (raw g z) (label z)
   ((zVar-MvPolynomial.C (label w))*xp (Sheet.lift (V%B)))
 rw[sample_xp,map_mul,map_sub,sample_xp,sample,insert_Z,insert_C,←map_sub,←map_sub]
 have hh:=congrArg Sheet.lift (ho z hz)
 rw[map_mul,map_add,map_mul,map_mul,lift_C] at hh
 exact hh
end
/- QuartzBank -/
section
variable{f:Decoders}{P:Panel}{H:Law}{E:ℕ}
theorem xp_jdeg(b:Polynomial L):jdeg (xp b)=0:=xp_wt _ Dp _
theorem bank_transfer(h:Input r g t B V F a w)(ho:Output B V F g f w t):
  Transfer (bank B V F w) f g t:=by
 have hz:jdeg zVar=0:=wt_var _ _
 have h₀:jdeg (zVar-MvPolynomial.C (label w))=0:=by
  refine Nat.eq_zero_of_le_zero ((wt_sub ..).trans ?_)
  rw[weightedTotalDegree_C]
  exact max_le hz.le le_rfl
 have hb:(bank B V F w).B≠0:=by
  intro hh
  have he:=congrArg (sample 0 0) hh
  change sample 0 0 (xp (Sheet.lift B))=sample 0 0 0 at he
  rw[sample_xp,map_zero] at he
  exact(map_ne_zero_iff _ lift_inj).mpr h.nonzero he
 have hf:(bank B V F w).F≠0:=by
  intro hh
  have he:=bank_value h 0 w
  rw[hh,map_zero] at he
  have hn:F w≠0:=by
   intro h'
   have hg:=h.safe w h.anchor 0
   rw[h',Polynomial.eval_zero] at hg
   exact hg rfl
  exact(map_ne_zero_iff _ lift_inj).mpr hn he.symm
 refine⟨⟨xp_jdeg _,?_,?_,hb,hf⟩,xp_deg Dp _,?_,?_,
  fun z hz=>bank_fit h ho hz⟩
 · apply Nat.eq_zero_of_le_zero
   refine(wt_add ..).trans (max_le (xp_jdeg _).le ((weightedTotalDegree_mul_le ..).trans ?_))
   exact Nat.add_le_add hz.le (xp_jdeg _).le
 · apply Nat.eq_zero_of_le_zero
   exact(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h₀.le (xp_jdeg _).le)
 · refine(degreeOf_add_le ..).trans (max_le ?_ ((degreeOf_mul_le ..).trans ?_))
   · rw[xp_deg Dp];decide
   · rw[xp_deg Dp,zVar,degreeOf_X_self]
 · refine(degreeOf_mul_le ..).trans ?_
   rw[xp_deg Dp,add_zero]
   refine(degreeOf_sub_le ..).trans ?_
   rw[degreeOf_C,zVar,degreeOf_X_self]
   decide
theorem cubic_bound(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hE:42614129160≤E)(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)(he:seedDegree H+7≤E)
  (hc:Counts g Γ H):Γ.card≤9650*E:=by
 obtain⟨f,hf⟩:=output_exists h
 have ht:=bank_transfer h hf
 obtain⟨P,hp,hu,hv,hz,hP⟩:=raw_law hn hm hx hv le_rfl hc
 obtain⟨Q,hq,hj,hl,hd,hQ⟩:=ht.shift hΓ hp hv hu (show degreeOf 3 P+7≤E by omega) hP
 have hg:GridData (frame r B V F w) (raw f) t:=
  ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz=>hf.degree h hz,
   fun _ hz=>hf.hits h hz,ht.valuePrices h⟩
 exact(hg.mono hΓ).full hE (fun hs=>ht.weakPrices h hE (hs.trans hΓ)) hq hl hj hd hQ
end
end
end Pressure
end
/- QuartzDirect -/
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.general_cubic(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {H:Law}{E:ℕ}(hE:42614129160≤E)(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)(he:seedDegree H+7≤E)
  (hc:Counts g Γ H):Γ.card≤9650*E:=
 Pressure.cubic_bound h hΓ hE hn hm hx hv he hc
theorem Input.general_cubic20(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {H:Law}(hn:H≠0)(hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)
  (ha:degreeOf 2 H≤30000)(hb:degreeOf 3 H≤20)
  (hc:Counts g Γ H):Γ.card≤412*10^12:=by
 refine(h.general_cubic hΓ (E:=42614158667) Dp hn
  (ha.trans_lt Dp) hx hv ?_ hc).trans Dp
 unfold seedDegree Soft.Twist.p
 omega
theorem Input.general_cubic30(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {H:Law}(hn:H≠0)(hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)
  (ha:degreeOf 2 H≤30000)(hb:degreeOf 3 H≤30)
  (hc:Counts g Γ H):Γ.card≤617*10^12:=by
 refine(h.general_cubic hΓ (E:=63921222997) Dp hn
  (ha.trans_lt Dp) hx hv ?_ hc).trans Dp
 unfold seedDegree Soft.Twist.p
 omega
end
end Quartz71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisSlopeTranslate -/
noncomputable section
namespace Iris71.Geo.Slope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open MvPolynomial
open Quartz71 (Law XField jetDegree Exp4)
open Submodule
local notation "v" => MvPolynomial.X
variable{G:Law}{u:Fin 4→XField}{m:Exp4}
def offset (u : Fin 4 → XField) : Law →ₐ[XField] Law := aeval (fun i => v i-C (u i))
theorem offset_X(u:Fin 4→XField)(i:Fin 4):offset u (v i)=v i-C (u i):=aeval_X ..
theorem offset_inv(u:Fin 4→XField):
  (offset (-u)).comp (offset u)=AlgHom.id _ _:=by
 ext i:1
 rw[AlgHom.comp_apply,offset_X,map_sub,offset_X]
 change v i-C (-u i)-offset (-u) (C (u i))=v i
 rw[show offset (-u) (C (u i))=C (u i) from aeval_C ..,map_neg]
 ring
def translate(u:Fin 4→XField):Law ≃ₐ[XField] Law:=
 AlgEquiv.ofAlgHom (offset u) (offset (-u)) (by simpa using offset_inv (-u)) (offset_inv u)
theorem offset_term(u:Fin 4→XField)(a:Exp4)(i:Fin 4):
  degreeOf i (offset u (monomial a 1))≤a i:=by
 have he:monomial a (1:XField)=v 0^(a 0)*v 1^(a 1)*v 2^(a 2)*v 3^(a 3):=by
  simp only[MvPolynomial.X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  apply congrArg (fun m=>monomial m (1:XField))
  ext j
  fin_cases j<;>simp
 have hk (j:Fin 4):degreeOf i (offset u (v j)^a j) ≤
   a j*(if i=j then 1 else 0):=by
  apply(degreeOf_pow_le ..).trans
  apply Nat.mul_le_mul_left
  rw[offset_X]
  apply(degreeOf_sub_le ..).trans
  rw[degreeOf_X,degreeOf_C]
  exact max_le le_rfl (Nat.zero_le _)
 rw[he]
 simp only[map_mul,map_pow]
 refine(degreeOf_mul_le ..).trans ((Nat.add_le_add
  ((degreeOf_mul_le ..).trans (Nat.add_le_add
   ((degreeOf_mul_le ..).trans (Nat.add_le_add (hk 0) (hk 1)))
   (hk 2))) (hk 3)).trans ?_)
 fin_cases i<;>simp
theorem offset_support(h:m∈(offset u G).support):
  ∃a∈G.support, ∀i,m i≤a i:=by
 let T:=restrictSupport XField {d:Exp4 | ∃a∈G.support, ∀i,d i≤a i}
 have he:restrictSupport XField (G.support:Set Exp4)≤T.comap (offset u).toLinearMap:=by
  rw[restrictSupport_eq_span]
  apply span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change offset u (monomial a 1)∈T
  apply(mem_restrictSupport_iff XField).mpr
  intro b hb
  exact⟨a,ha,fun i=>degreeOf_le_iff.mp (offset_term _ _ i) _ hb⟩
 have hx:offset u G∈T:=he ((mem_restrictSupport_iff XField).mpr (fun _ hx=>hx))
 exact(mem_restrictSupport_iff XField).mp hx h
theorem offset_degree(u:Fin 4→XField)(G:Law)(i:Fin 4):
  degreeOf i (offset u G)=degreeOf i G:=by
 have h (u:Fin 4→XField) (G:Law):degreeOf i (offset u G)≤degreeOf i G:=by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain⟨a,ha,hb⟩:=offset_support hm
  exact(hb i).trans (degreeOf_le_iff.mp le_rfl _ ha)
 exact(h _ _).antisymm ((congrArg (degreeOf i)
  ((translate u).symm_apply_apply G)).ge.trans (h (-u) (offset u G)))
theorem offset_width(u:Fin 4→XField)(G:Law):
  jetDegree (offset u G)=jetDegree G:=by
 have h (u:Fin 4→XField) (G:Law):jetDegree (offset u G)≤jetDegree G:=by
  apply Quartz71.jetDegree_le
  intro m hm
  obtain⟨a,ha,hb⟩:=offset_support hm
  exact(Nat.add_le_add (hb 0) (hb 1)).trans (Quartz71.jet_index ha)
 exact(h _ _).antisymm ((congrArg jetDegree
  ((translate u).symm_apply_apply G)).ge.trans (h (-u) (offset u G)))
theorem offset_value(u y:Fin 4→XField)(G:Law):
  eval y (offset u G)=eval (y-u) G:=by
 have he:(aeval y).comp (offset u)=aeval (y-u):=by
  ext i
  rw[AlgHom.comp_apply,offset_X,map_sub,aeval_X,aeval_X,aeval_C];rfl
 rw[←aeval_eq_eval,←aeval_eq_eval]
 exact DFunLike.congr_fun he G
end
/- IrisSlopeEmbed -/
section
open MvPolynomial Flow Atlas71 Atlas71.Multi Koala73.Geometry
open Quartz71 (Law XField jetDegree Exp4)
open K1_14 (L liftPoly)
variable{G:Law}{F:R}{H:Raw}
def coeffEquiv:XField ≃+* BaseField:=RatFunc.toFractionRingRingEquiv L
def coeffIn:XField →+* Ω:=(algebraMap BaseField Ω).comp coeffEquiv.toRingHom
def embed:Law →+* R:=
 (rename planeVar:MvPolynomial (Fin 4) Ω →ₐ[Ω] R).toRingHom.comp (MvPolynomial.map coeffIn)
theorem embed_apply(G:Law):embed G=rename planeVar (MvPolynomial.map coeffIn G):=rfl
theorem physical_pre(hw:degreeOf 2 H=0):∃G:Law,embed G=includeRaw H:=by
 obtain⟨f,hf⟩:=exists_rename_eq_of_vars_subset_range H planeVar planeVar_inj
  (by
   intro i hi
   exact Fin.exists_succAbove_eq (by rintro rfl;exact(mem_vars_iff_degreeOf_ne_zero.mp hi) hw))
 obtain⟨G,hG⟩:=(MvPolynomial.mapEquiv (Fin 4) coeffEquiv).surjective f
 change MvPolynomial.map coeffEquiv.toRingHom G=f at hG
 refine⟨G,?_⟩
 rw[embed_apply,includeRaw,←hf,map_rename,←hG,map_map]
 rfl
theorem embed_degree(G:Law)(i:Fin 4):
  degreeOf (planeVar i) (embed G)=degreeOf i G:=by
 rw[embed_apply,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
  support_map_of_injective _ coeffIn.injective,←degreeOf_eq_sup]
theorem embed_width(G:Law):planeX (embed G)=jetDegree G:=by
 rw[embed_apply,plane_x]
 unfold Atlas71.Multi.tops Atlas71.Multi.wt
 rw[support_map_of_injective _ coeffIn.injective]
 apply le_antisymm
 · apply Finset.sup_le
   intro m hm
   simpa[Atlas71.Multi.trapWeight] using Quartz71.jet_index hm
 apply Quartz71.jetDegree_le
 intro m hm
 simpa[Atlas71.Multi.trapWeight] using
  (Finset.le_sup (f:=Atlas71.Multi.trapWeight 0) hm)
theorem embed_unit(hu:IsUnit (embed G)):IsUnit G:=by
 have hn:G≠0:=fun h=>hu.ne_zero (by rw[h,map_zero])
 obtain⟨u,_,he⟩:=isUnit_iff_eq_C_of_isReduced.mp hu
 have hh:G.vars= ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply mem_vars_iff_degreeOf_ne_zero.mp hi
  rw[←embed_degree,he,degreeOf_C]
 have hG:=vars_eq_empty_iff_eq_C.mp hh
 rw[hG]
 exact IsUnit.map C (isUnit_iff_ne_zero.mpr (fun h=>hn (hG.trans (by rw[h,map_zero]))))
theorem embed_prime(hi:Irreducible (embed G)):Irreducible G:=by
 refine⟨fun hu=>hi.not_isUnit (hu.map embed),?_⟩
 intro a b he
 exact(hi.isUnit_or_isUnit (by rw[he,map_mul])).imp embed_unit embed_unit
theorem universal(h:Lift F H)(hw:degreeOf 2 F=0)(hi:Irreducible F)
  (hd:F∣includeRaw H):∃G:Law,Irreducible G∧embed G=includeRaw H ∧
   jetDegree G=planeX F∧degreeOf 1 G=planeY F ∧
   degreeOf 2 G=planeA F∧degreeOf 3 G=planeB F:=by
 have hm (i:Fin 5):degreeOf i (includeRaw H)=degreeOf i F:=
  le_antisymm (degreeOf_le_iff.mpr fun _ ht=>degreeOf_le_iff.mp le_rfl _ (h.small ht))
   (var_dvd i hd h.ne)
 obtain⟨G,hG⟩:=physical_pre ((raw_var 2 H).symm.trans ((hm 2).trans hw))
 obtain⟨a,ha,he⟩:=h.proportional hd
 have hu:IsUnit (C a:R):=(isUnit_iff_ne_zero.mpr ha).map C
 have hh:Associated F (embed G):=⟨hu.unit,by rw[hG,he,hu.unit_spec,mul_comm]⟩
 refine⟨G,embed_prime (hh.irreducible_iff.mp hi),hG,?_,?_,?_,?_⟩
 · rw[←embed_width,hG]
   exact le_antisymm (Finset.sup_mono h.small) (width_dvd hd h.ne)
 · rw[←embed_degree,hG];exact hm 1
 · rw[←embed_degree,hG];exact hm 3
 · rw[←embed_degree,hG];exact hm 4
end
/- IrisSlopeLaw -/
section
open MvPolynomial Flow
open Quartz71 (Law XField jetDegree Exp4 Counts)
open K1_14 (L liftPoly)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Soft.Twist (σ)
variable{G:Law}{F:R}{H:Raw}
variable{P:Ideal R}{c:Dual.Phase}{d h:ℕ}{g:Decoders}{s:K}{Γ t:Finset K}
def moveSeeds(s:K):Fin 4→XField:= ![0,0,Quartz71.seed s,Quartz71.seed (σ s)]
theorem coeff_poly(q:Polynomial L):
  coeffIn (algebraMap (Polynomial L) XField q) =
   algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField q):=
 congrArg (algebraMap BaseField Ω)
  ((RatFunc.toFractionRingAlgEquiv L (Polynomial L)).commutes q)
theorem coeff_seed(z:K):coeffIn (Quartz71.seed z)=label z:=by
 rw[Quartz71.seed,←RatFunc.algebraMap_C,coeff_poly]
 rfl
theorem embed_at(g:Decoders)(s z:K):
  point g s z ∘ planeVar=coeffIn ∘ (Quartz71.point g z-moveSeeds s):=by
 funext i
 fin_cases i
 · change point g s z 0=coeffIn (Quartz71.physical (g z)-0)
   rw[sub_zero,Quartz71.physical,coeff_poly]
   rfl
 · change point g s z 1=coeffIn (Quartz71.physical (Polynomial.derivative (g z))-0)
   have he:liftPoly (Polynomial.derivative (g z))=Polynomial.derivative (liftPoly (g z)):=
    (Polynomial.derivative_map ..).symm
   rw[sub_zero,Quartz71.physical,he,coeff_poly]
   rfl
 · change point g s z 3=coeffIn (Quartz71.seed z-Quartz71.seed s)
   rw[map_sub,coeff_seed,coeff_seed,third]
 change point g s z 4=coeffIn (Quartz71.seed (σ z)-Quartz71.seed (σ s))
 rw[map_sub,coeff_seed,coeff_seed,fourth]
theorem embed_eval(g:Decoders)(s z:K)(G:Law):
  aeval (point g s z) (embed G) =
   coeffIn (eval (Quartz71.point g z) (offset (moveSeeds s) G)):=by
 rw[offset_value,embed_apply,aeval_rename,embed_at,aeval_eq_eval,eval_map,eval₂_comp]
structure Realization(F:R) (G:Law) (g:Decoders) (Γ:Finset K):Prop where
 irred:Irreducible G
 width:jetDegree G=planeX F
 slope:degreeOf 1 G=planeY F
 first:degreeOf 2 G=planeA F
 second:degreeOf 3 G=planeB F
 samples:Counts g Γ G
theorem represent(l:Lift F H)(hd:F∣includeRaw H)
  (q:PlaneLaw P F d)(hf:On g s P Γ):∃G,Realization F G g Γ:=by
 obtain⟨G,hi,he,hx,hy,ha,hb⟩:=universal l q.free q.irreducible hd
 refine⟨offset (moveSeeds s) G,(MulEquiv.irreducible_iff (translate _)).mpr hi,
   (offset_width _ _).trans hx,(offset_degree _ _ _).trans hy,
   (offset_degree _ _ _).trans ha,(offset_degree _ _ _).trans hb,?_⟩
 intro z hz
 apply coeffIn.injective
 rw[←embed_eval,he,raw_eval,l.zeros _ _ _ (hf z hz _ q.mem),map_zero,map_zero]
theorem first_order(r:Radial.ValuePrice)(p:Packet g s t h)(hh:Tuning c h)(ht:Γ⊆t)
  (q:PlaneLaw P F d)(hy:planeY F=1)(hx:planeX F≤6)
  (ha:planeA F≤450000)(hb:planeB F≤30)(hf:On g s P Γ):
  Γ.card≤15000000000000∨ ∃G,Realization F G g Γ:=by
 obtain⟨H,l⟩:=choose_lift q.prime.ne_zero
 by_cases hd:F∣includeRaw H
 · exact .inr (represent l hd q hf)
 exact .inl (lost r p hh ht q hy hx ha hb hf l hd)
end
end Iris71.Geo.Slope
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisSlopeSmall -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Iris71.Geo.Slope
open MvPolynomial Flow
open Quartz71 (Law XField jetDegree Exp4 Counts Input seedDegree)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{G:Law}{F:R}{H:Raw}
variable{P:Ideal R}{c:Dual.Phase}{d h b:ℕ}{g:Decoders}{s:K}{Γ t:Finset K}
def QuarticPrice:Prop:=
 ∀{r:I→K} {g:Decoders} {t:Finset K} {B V:Polynomial K} {F:Decoders}
  {a:ℕ}{w:K}{Γ:Finset K}{H:Law}{b:ℕ},
 Input r g t B V F a w→Γ⊆t→Irreducible H→jetDegree H=4 →
 degreeOf 1 H=1→degreeOf 2 H≤450000→0<degreeOf 3 H→degreeOf 3 H≤b →
 b≤30→ Counts g Γ H→Γ.card≤342500*(p7000*b+(degreeOf 2 H+100))
theorem cubic(r:Radial.ValuePrice)(p:Packet g s t h)(hh:Tuning c h)(ht:Γ⊆t)
  (q:PlaneLaw P F d)(hy:planeY F=1)(hx:planeX F≤3)
  (ha:planeA F≤450000)(hb:planeB F≤b)(hu:b≤30)(hf:On g s P Γ):
  Γ.card≤9650*(p7000*max b 20+450010):=by
 rcases first_order r p hh ht q hy (hx.trans Dp) ha (hb.trans hu) hf with h|⟨G,l⟩
 · exact h.trans ((show 15000000000000≤9650*(p7000*20+450010) by decide).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)))
 obtain⟨_,_,_,_,_,u,_⟩:=p.input hh.low hh.high
 refine u.general_cubic ht ((show 42614129160≤p7000*20+450010 by decide).trans
  (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)) l.irred.ne_zero
  (l.first.trans_lt (ha.trans_lt Dp)) (l.width.trans_le hx) (l.slope.trans hy).le
  ?_ l.samples
 unfold seedDegree Soft.Twist.p p7000
 rw[l.first,l.second]
 omega
theorem wide_quartic(r:Radial.ValuePrice)(v:QuarticPrice)(p:Packet g s t h)
  (hh:Tuning c h)(ht:Γ⊆t)(q:PlaneLaw P F d)
  (hy:planeY F=1)(hx:planeX F=4)(ha:planeA F≤450000)
  (hl:1≤planeB F)(hb:planeB F≤b)(hu:b≤30)(hf:On g s P Γ):
  Γ.card≤342500*(p7000*b+(planeA F+100)):=by
 rcases first_order r p hh ht q hy (hx.trans_le Dp) (ha.trans Dp)
   (hb.trans hu) hf with h|⟨G,l⟩
 · unfold p7000
   omega
 obtain⟨_,_,_,_,_,u,_⟩:=p.input hh.low hh.high
 rw[←l.first]
 exact v u ht l.irred (l.width.trans hx) (l.slope.trans hy) (l.first.trans_le ha)
  (l.second.symm ▸ hl) (l.second.trans_le hb) hu l.samples
theorem quartic(r:Radial.ValuePrice)(v:QuarticPrice)(p:Packet g s t h)
  (hh:Tuning c h)(ht:Γ⊆t)(q:PlaneLaw P F d)
  (hy:planeY F=1)(hx:planeX F=4)(ha:planeA F≤30000)
  (hl:1≤planeB F)(hb:planeB F≤b)(hu:b≤30)(hf:On g s P Γ):
  Γ.card≤342500*(p7000*b+30100):=by
 have hh:=wide_quartic r v p hh ht q hy hx (ha.trans Dp) hl hb hu hf
 exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Iris71.Geo.Slope
end
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{axis:Bool}
/- IrisSlopeRatio -/
section
theorem PlaneLaw.linked_ratio(p:PlaneLaw P F d)(hp:Parent P false):
  (planeA F:ℚ)*degreeI P=planeB F*degreeJ P:=by
 obtain⟨f,i,j,q⟩:=jet_law hp
 let U:=boxSpace Atlas71.Physical.threeSlots Ω 1 1 (fun _=>0)
 have hu:Good U:=box_good ..
 have h₁:=q.first _ _ hu hu
 have h₂:=q.second _ _ hu hu
 have hc:jetCarry U=frame 1 1:=carry_box ..
 rw[hc,p.first] at h₁
 rw[hc,p.second] at h₂
 have hd:(d:ℚ)≠0:=Nat.cast_ne_zero.mpr p.pos.ne'
 apply mul_left_cancel₀ hd
 rw[←mul_assoc,←mul_assoc (d:ℚ) (planeB F:ℚ),h₁,h₂,q.degreeI_eq,q.degreeJ_eq]
 ring
theorem Host.low_cap(q:Host c E P false z g s t Γ h I D sh cv)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):planeA F≤450000:=by
 have h₁:=(q.scalar_support le_rfl hv p).2.1
 exact_mod_cast (h₁.trans (mul_le_mul_of_nonneg_left q.grades.J (by norm_num))).trans
  (show(300:ℚ)*1500≤450000 by norm_num)
end
/- IrisSlopeActive -/
section
theorem Host.low_samples(q:Host c E P false z g s t Γ h I D sh cv)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hx:planeX F≤4)(hy:planeY F=1)(hb:1≤planeB F)
  (hs:planeB F≤20)(hm:planeX F=4→planeB F≤5)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (r:Radial.ValuePrice)(v:Slope.QuarticPrice):
  z.N≤val 364898893:=by
 by_cases hu:planeX F=4
 · have hh:=Slope.wide_quartic r v q.packet q.tuning q.sample p hy hu (q.low_cap hv p)
    hb (hm hu) Dp q.labels
   have hc:=hd.trans (Nat.cast_le (α:=ℚ) |>.mpr hh)
   have hj:=(q.scalar_support le_rfl hv p).2.1
   have hg:=q.charged.degree
   have hh':=q.charged.front
   have hj':=q.charged.reverseHalf
   have hq:=debit_linear q.charged
   norm_num[Census.scale,p7000] at hc
   norm_num[val,unit,Certificate.rat]
   have ha:=Nat.cast_le (α:=ℚ) |>.mpr (q.low_cap hv p)
   have ha':(planeA F:ℚ)≤450000:=by exact_mod_cast q.low_cap hv p
   linarith only[hc,ha',hg,hh',hj',hq]
 have hh:Γ.card≤3648988930000000:=
  (Slope.cubic r q.packet q.tuning q.sample p hy (by omega) (q.low_cap hv p)
   hs Dp q.labels).trans Dp
 have hv':=q.number.trans (Nat.cast_le (α:=ℚ) |>.mpr hh)
 norm_num[Census.scale] at hv'
 norm_num[val,unit,Certificate.rat]
 linarith only[hv']
theorem Host.active_affine(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hx:planeX F≤5)(hy:planeY F=1)(hb:1≤planeB F)
  (hn:ParentProbe P F)(r:Radial.ValuePrice)(v:Slope.QuarticPrice):
  Outcome c A₀ P z:=by
 have hc {f:Family} {n k:ℕ} (h₀:Classified f P) (hk:LowCase f n k):
   z.N≤val n→val k*Dual.A*z.I≤Dual.B*z.R→Outcome c A₀ P z:=
  q.direct_low hd hv p hb (hx.trans Dp) hy hn h₀ hk
 have hl:z.N≤val (265*unit):=by rw[val_whole];exact q.charged.limit
 have hr:val 0*Dual.A*z.I≤Dual.B*z.R:=by
  rw[val_zero,zero_mul,zero_mul]
  exact mul_nonneg Dual.B_pos.le q.charged.R_nn
 by_cases hu:5≤planeX F
 · exact hc (p.weak hy.ge hu hb) .medium hl hr
 have h₁:=hy.ge.trans p.xy
 by_cases ht:(1≤planeX F∧18≤planeB F)∨(2≤planeX F∧14≤planeB F) ∨
   (3≤planeX F∧10≤planeB F)∨(4≤planeX F∧6≤planeB F)
 · exact hc (p.front hy.ge ht) .front hl hr
 have h₂:planeB F≤20:=by omega
 exact hc (.inl rfl) .cheap (q.low_samples hv p (by omega) hy hb h₂
   (by intro;omega) hd r v) hr
theorem Host.active(q:Host c E P false z g s t Γ h I D sh cv)
  (hd:z.N*Census.scale+debit z≤Γ.card)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hb:1≤planeB F)(r:Radial.ValuePrice)(v:Slope.QuarticPrice):
  Outcome c A₀ P z:=by
 by_cases hw:2≤planeY F∨(1≤planeY F∧6≤planeX F)∨11≤planeX F
 · exact q.active_high hd hv p hb hw
 by_cases hy:planeY F=0
 · exact q.scalar_short hd le_rfl hv p hy (by omega) r
 have hv':planeY F=1:=by omega
 rcases p.branch q.parent.prime (hv'.trans_lt Dp) with hn|⟨H,hn⟩
 · exact q.active_affine hd hv p (by omega) hv' hb hn r v
 exact q.low_graph hd hv p (by omega) hv' hb hn
end
end Iris71.Geo
namespace Iris71.Geo.Still
/- IrisStillSeries -/
section
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
variable{H:Raw}{i:ℕ}{x:Fin 5→BaseField}{y:Polynomial L}
def den(H:Raw):=pderiv 0 H^2
def force(H:Raw):=pderiv 0 H*pderivX H
def loss(H:Raw):=2*(pderiv 0 H*pderivX (pderiv 0 H) -
 pderivX H*pderiv 0 (pderiv 0 H))
def turn(H F:Raw):=den H*pderivX F-force H*pderiv 0 F
def num(H:Raw):ℕ→Raw
 | 0=>v 0
 | i+1=>C (↑(i+1:ℕ):BaseField)⁻¹ *
   (turn H (num H i)-(i:Raw)*loss H*num H i)
theorem regular(H:Raw):turn H (den H)=den H*loss H:=by
 simp only[turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
 ring
theorem chain(hx:∀i:Fin 5,i≠0→dX (x i)=0)(F:Raw):
  dX (eval x F)=eval x (pderivX F)+eval x (pderiv 0 F)*dX (x 0):=by
 rw[dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
 simp[hx 1 Dp,hx 2 Dp,hx 3 Dp,hx 4 Dp]
theorem exact_eval(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x H=0)(F:Raw):
  eval x (turn H F)=eval x (den H)*dX (eval x F):=by
 have he:=chain hx H
 rw[hz,dX_zero] at he
 rw[chain hx F]
 simp only[turn,den,force,map_sub,map_mul,map_pow]
 linear_combination eval x (pderiv 0 H)*eval x (pderiv 0 F)*he
theorem correct(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x H=0)
  (hy:x 0=ι y)(hb:eval x (den H)≠0)(hi:i≤136504):
  eval x (num H i)=eval x (den H)^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x (loss H)=dX (eval x (den H)):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←regular,exact_eval hx hz]
 induction i with
 | zero=>rw[num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
   dX_mul,dX_pow,Motor.hasse_step]
  apply mul_left_cancel₀ (Motor.succ_ne hi)
  rw[←mul_assoc,mul_inv_cancel₀ (Motor.succ_ne hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end
/- IrisStillBound -/
section
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71
open Atlas71.Multi (support_partial)
local notation "v" => MvPolynomial.X
variable{F H:Raw}{d w i m:ℕ}{a b:Fin 2→ℕ}
theorem x_bound(h:Bound F d w a):Bound (pderivX F) d w a:=
 bound_iff.mpr fun _ he=>bound_iff.mp h _ (support_pderivX_subset F he)
theorem u_bound(h:Bound F d w a):Bound (pderiv 0 F) d w a:=by
 apply bound_iff.mpr
 intro e he
 have hh:=bound_iff.mp h _ (support_partial he)
 simp at hh
 omega
theorem pair_bound(h:Bound F d 0 a)(g:Bound H d 0 a):
  Bound (F*H) (2*d) 0 (fun i=>2*a i):=
 (h.mul g).mono (by omega) le_rfl (fun i=>by omega)
theorem den_bound(h:Bound H d 0 a):
  Bound (den H) (2*d) 0 (fun i=>2*a i):=by
 rw[den,pow_two]
 exact pair_bound (u_bound h) (u_bound h)
theorem loss_bound(h:Bound H d 0 a):
  Bound (loss H) (2*d) 0 (fun i=>2*a i):=
 ((pair_bound (u_bound h) (x_bound (u_bound h))).sub
  (pair_bound (x_bound h) (u_bound (u_bound h)))).two_mul
theorem num_bound(h:Bound H d 0 a)(hd:1≤d)(n:ℕ):
  Bound (num H n) ((5+n)*(2*d)) 0 (fun j=>(5+n)*(2*a j)):=by
 induction n with
 | zero=>
  rw[num]
  apply bound_iff.mpr
  intro e he
  rw[support_X,mem_singleton] at he
  subst e
  simp
  omega
 | succ i ih=>
  have hh:Bound (force H) (2*d) 0 (fun i=>2*a i):=
   pair_bound (u_bound h) (x_bound h)
  rw[num,turn,←add_assoc]
  simp only[Nat.add_mul (5+i) 1,one_mul]
  apply Bound.const_mul
  apply Bound.sub
  · apply Bound.sub
    · exact((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i=>by omega)
    exact(hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i=>by omega)
  exact(((loss_bound h).nat_mul i).mul ih).mono (by omega) le_rfl (fun i=>by omega)
theorem den_tile(h:Bound H d 0 a):
  includeRaw (den H)∈tile slots (2*d) 0 (fun i=>2*a i) 1:=by
 simp only[tile,one_mul]
 exact bound_raw.mp (den_bound h)
theorem num_tile(h:Bound H d 0 a)(hd:1≤d)(n:ℕ):
  includeRaw (num H n)∈tile slots (2*d) 0 (fun i=>2*a i) (5+n):=by
 simp only[tile,mul_zero]
 exact bound_raw.mp (num_bound h hd n)
end
/- IrisStillPair -/
section
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable{F H:Raw}{d a:ℕ}{U B:R}{G:ℕ→R}
def down:R →ₐ[Ω] PairRing:=aeval ![v 1,0,0,v 0,0]
def up:PairRing →ₐ[Ω] R:=rename Radial.scalarSlots
theorem down_X(i:Fin 5):down (v i)= ![v 1,0,0,v 0,0] i:=aeval_X ..
theorem down_up(p:PairRing):down (up p)=p:=by
 have he:down.comp up=AlgHom.id _ _:=by
  ext i
  rw[AlgHom.comp_apply,up,rename_X,down_X];fin_cases i<;>rfl
 exact DFunLike.congr_fun he p
def panel(d a:ℕ):Submodule Ω PairRing:=
 carry down (tile slots (2*d) 0 (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2)
theorem panel_good(d a:ℕ):Good (panel d a):=carry_good _ (box_good ..)
theorem descend_fit(q:Ruling.Fits (tile slots (2*d) 0
  (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2) U B G):
  Ruling.Fits (panel d a) (down U) (down B) (fun i=>down (G i)):=by
 intro f k hf
 let D:=tile slots (2*d) 0 (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2
 have he:down.comp (aeval (R:=Ω) (inputs U B G)) =
   aeval (R:=Ω) (inputs (down U) (down B) (fun i=>down (G i))):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,aeval_X]
  rcases i with _|(_|i)<;>rfl
 change _∈(D.map down.toLinearMap)^k
 rw[←he,AlgHom.comp_apply,←Submodule.map_pow]
 exact⟨_,q hf,map_pow down _ _⟩
theorem panel_coord(hd:1≤d)(ha:1≤a)(i:Fin 2):
  ∃U:R,down U=v i∧U∈tile slots (2*d) 0
   (fun j=>2* (![a,0]:Fin 2→ℕ) j) 2:=by
 refine⟨v (Radial.scalarSlots i),?_,?_⟩
 · rw[down_X];fin_cases i<;>rfl
 rw[tile,boxSpace,mem_restrictSupport_iff]
 intro m hm
 rw[support_X,Finset.mem_coe,Finset.mem_singleton] at hm
 subst m
 change (_:ℕ)+_+_≤_∧_+2*_≤_∧ ∀j:Fin 2,_≤_
 fin_cases i<;>simp[Radial.scalarSlots,xSlot,seedSlot,slots,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (0:Fin 3))=(0:Fin 5) from rfl,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (1:Fin 3))=(1:Fin 5) from rfl,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (2:Fin 3))=(2:Fin 5) from rfl,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inr (0:Fin 2))=(3:Fin 5) from rfl,
  show(finSumFinEquiv:(Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inr (1:Fin 2))=(4:Fin 5) from rfl]<;>omega
theorem coord_moves{J:Ideal PairRing}(hd:0<dim J):
  ∃i:Fin 2, ∀y:Ω,v i-C y∉J:=by
 by_contra! h
 choose b hb using h
 have hf:zeroLocus Ω J⊆{b}:=by
  intro y hy
  apply Set.mem_singleton_iff.mpr
  ext i
  have hu:=hy _ (hb i)
  rw[map_sub,aeval_X,aeval_C] at hu
  exact sub_eq_zero.mp hu
 exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
  ((Set.finite_singleton _).subset hf))
theorem ladder(h:Bound H d 0 ![a,0])(hd:1≤d)(ha:1≤a):
  Ladder ⊥ (panel d a) (down (includeRaw (den H)))
   (fun i=>down (includeRaw (num H i))):=by
 refine⟨panel_good ..,?_⟩
 intro J _ _ hj
 obtain⟨i,hi⟩:=coord_moves hj
 obtain⟨U,he,hU⟩:=panel_coord hd ha i
 refine⟨down U,by rw[he];exact hi,?_⟩
 exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _=>num_tile h hd i))
end
end Iris71.Geo.Still
end
end
section
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:Decoders}{w:K}
/- AtlasRadSquare71 -/
section
def unitSquare:G (Fin 2):=fun _=>1
theorem square_ample:Ample (cube Ω unitSquare):=by
 apply ample_coords (cube_good Ω _).1
 intro i
 apply(MvPolynomial.mem_restrictSupport_iff _).mpr
 intro m hm
 simp only[MvPolynomial.support_X,Finset.mem_coe,mem_singleton] at hm
 rw[hm]
 intro j
 simp[Finsupp.single_apply,unitSquare]
 split<;>decide
theorem cube_power(d:G (Fin 2))(m:ℕ):(cube Ω d)^m=cube Ω (m•d):=by
 induction m with
 | zero=>rw[pow_zero,zero_smul,cube_zero]
 | succ m ih=>rw[pow_succ,succ_nsmul,ih,cube_add]
theorem width_cube(d:G (Fin 2)):
  col ⊥ (cube Ω d)=(d 0+1:ℤ)*(d 1+1:ℤ):=by
 have:=(cube_good Ω d).2
 rw[col_bot,cube_rank,Fin.prod_univ_two]
 push_cast
 rfl
theorem mixed_cube(u v:G (Fin 2)):
  mixed ⊥ [cube Ω u,cube Ω v]=(u 0:ℚ)*v 1+(u 1:ℚ)*v 0:=by
 let A:Fin 3→ S₂:= ![cube Ω unitSquare,cube Ω u,cube Ω v]
 have h (i:Fin 3):Good (A i):=by fin_cases i<;>exact cube_good Ω _
 have hv:Valid A:=
  ⟨h,square_ample.inc (product_le (V:=A) (fun i=>(h i).1) 0)⟩
 have hs:∀Z₀∈[cube Ω u,cube Ω v], ∃i,A i=Z₀:=by
  intro Z₀ hz
  simp only[List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact⟨1,rfl⟩
  exact⟨2,rfl⟩
 obtain⟨l,hl⟩:=symbol_fixed hv hs (I:=⊥) (by simp[dim_zero_ideal])
 have he:piece A l=cube Ω (l 0•unitSquare+l 1•u+l 2•v):=by
  rw[piece,Fin.prod_univ_three]
  change (cube Ω unitSquare)^(l 0)*(cube Ω u)^(l 1)*(cube Ω v)^(l 2)=_
  simp only[cube_add,cube_power]
 have ha:=hl l le_rfl
 dsimp only at ha
 rw[he,moves_cons,moves_cons,moves_cons] at ha
 simp only[moves,←cube_add,width_cube,Pi.add_apply] at ha
 unfold mixed
 rw[←ha]
 push_cast
 ring
end
/- AtlasRadPair71 -/
section
open Ruling (probe probe_mass probe_order mass_zero)
variable{S:List (Ideal (MvPolynomial (Fin 2) Ω))}
variable{u v:G (Fin 2)}{r s:K→ℕ}
theorem plane_initial(x:Fin 2→Ω):(probe x).mass 2 ⊥ = 1:=by
 rw[probe_mass,Ideal.map_bot]
 exact local_bot (σ:=Fin 2) (K:=Ω) (n:=2) (Fintype.card_fin 2)
theorem many_points(hi:Set.InjOn X₀ (Δ:Set K))
  (hh:∀J∈S,J.IsPrime∧dim J=0):
  ∑z∈Δ,(S.map ((probe (X₀ z)).mass 0)).sum≤(S.map (fun J=>mixed J [])).sum:=by
 induction S with
 | nil=>simp
 | cons J S ih=>
  obtain⟨hp,hd⟩:=hh J (List.mem_cons_self ..)
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  exact add_le_add (mass_zero hp hd hi) (ih (fun _ hj=>hh _ (List.mem_cons_of_mem _ hj)))
theorem box_intersection(hi:Set.InjOn X₀ (Δ:Set K))
  (hf:f≠0)(hq:IsRelPrime f q)(hu:f∈cube Ω u)(hv:q∈cube Ω v)
  (hr:∀z∈Δ,f∈thick (X₀ z) (r z))(hs:∀z∈Δ,q∈thick (X₀ z) (s z)):
  ∑z∈Δ,(r z:ℚ)*s z≤(u 0:ℚ)*v 1+(u 1:ℚ)*v 0:=by
 have hn:NZ (Ideal.span {f}) q:=by
  intro y hy
  rw[Ideal.mem_span_singleton] at hy ⊢
  exact hq.dvd_of_dvd_mul_left hy
 have hd:dim (⊥ : Ideal W₂)≤1+1:=by simp
 have hd₁:=(NZ.bot hf).cut_dim hd
 rw[bot_sup_eq] at hd₁
 have hd₂:=hn.cut_dim (n:=0) hd₁
 obtain⟨S,hh⟩:=weighted_cycle _ hd₂
 have hi':=many_points (S:=S) hi (fun J hj=>⟨(hh.has J hj).1,(hh.has J hj).2.2⟩)
 rw[←mixed_cube]
 refine le_trans ?_ (hi'.trans ?_)
 · refine sum_le_sum fun z hz=> ?_
   have hx:=(probe (X₀ z)).cut_mass (probe_order (hr z hz)) hd ((NZ.bot hf).cut_dim hd)
   rw[plane_initial,mul_one,bot_sup_eq] at hx
   rw[mul_comm]
   exact(mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
    (((probe (X₀ z)).cut_mass (probe_order (hs z hz)) hd₁ hd₂).trans (hh.germs _))
 have hl:ProperList ([]:List S₂):=by simp[ProperList]
 rw[mixed_list]
 refine(Int.cast_le.mpr (hh.budget [] hl rfl)).trans ?_
 refine(hn.mixed_cut hl hd₁ (cube_good Ω v) hv).trans ?_
 have hm:=(NZ.bot hf).mixed_cut (hl.cons (cube_good Ω v)) hd (cube_good Ω u) hu
 rwa[bot_sup_eq] at hm
end
end Iris71.Geo.Radial
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisStillArea -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open scoped Classical
local notation "v" => MvPolynomial.X
variable{F H:Raw}{d a:ℕ}{f g:PairRing}{Γ:Finset K}{x:K→Fin 2→Ω}
theorem panel_le(d a:ℕ):panel d a≤cube Ω ![4*a,4*d]:=by
 let D:=tile slots (2*d) 0 (fun i=>2* (![a,0]:Fin 2→ℕ) i) 2
 have he:D≤(cube Ω ![4*a,4*d]).comap down.toLinearMap:=by
  unfold D tile boxSpace
  rw[restrictSupport_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  have h₀:m 0+m 1+m 2≤2*(2*d):=hm.1
  have h₁:m 1+2*m 2≤0:=hm.2.1
  have h₃:m 3≤2*(2*a):=hm.2.2 0
  have h₄:m 4≤2*(2*0):=hm.2.2 1
  change down (monomial m 1)∈cube Ω ![4*a,4*d]
  rw[five_term,show m 1=0 by omega,show m 2=0 by omega,show m 4=0 by omega]
  simp only[pow_zero,mul_one,map_mul,map_pow,down_X]
  change (v 1:PairRing)^(m 0)*v 0^(m 3)∈_
  rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
   monomial_mul_monomial,one_mul]
  apply(mem_restrictSupport_iff Ω).mpr
  intro n hn i
  rw[Finset.mem_coe,support_monomial,if_neg one_ne_zero,mem_singleton] at hn
  subst n
  fin_cases i<;>simp<;>omega
 exact Submodule.map_le_iff_le_comap.mpr he
theorem plane_box(ha:degreeOf 0 f≤a)(hd:degreeOf 1 f≤d):
  f∈cube Ω ![a,d]:=by
 apply(mem_restrictSupport_iff Ω).mpr
 intro m hm i
 fin_cases i
 · exact degreeOf_le_iff.mp ha _ hm
 exact degreeOf_le_iff.mp hd _ hm
theorem panel_area(hf:f≠0)(ha:degreeOf 0 f≤a)(hd:degreeOf 1 f≤d):
  mixed (Ideal.span {f}) [panel d a]≤8*(a:ℚ)*d:=by
 have hh:dim (⊥ : Ideal PairRing)≤1+1:=by simp
 have hl:ProperList ([]:List (Submodule Ω PairRing)):=by simp[ProperList]
 have hu:=(NZ.bot hf).mixed_cut (hl.cons (panel_good d a)) hh (cube_good Ω _)
  (plane_box ha hd)
 rw[bot_sup_eq] at hu
 have hv:=mixed_mono (hl.cons (cube_good Ω ![a,d])) hh (panel_good d a)
  (cube_good Ω _) (panel_le d a)
 have hs:=mixed_perm (I:=(⊥ : Ideal PairRing))
  ((hl.cons (panel_good d a)).cons (cube_good Ω ![a,d])) hh
  (List.Perm.swap (panel d a) (cube Ω ![a,d]) [])
 rw[hs] at hu
 apply(hu.trans hv).trans
 rw[Radial.mixed_cube]
 simp
 linarith
theorem intersection(hi:Set.InjOn x (Γ:Set K))(hf:Prime f)(hg:¬ f∣g)
  (ha:degreeOf 0 f≤a)(hd:degreeOf 1 f≤d)
  (ha':degreeOf 0 g≤a)(hd':degreeOf 1 g≤d)
  (hz:∀z∈Γ,aeval (x z) f=0)(hu:∀z∈Γ,aeval (x z) g=0):
  (Γ.card:ℚ)≤2*(a:ℚ)*d:=by
 have h:=Radial.box_intersection hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hg) (plane_box ha hd) (plane_box ha' hd')
  (r:=fun _=>1) (s:=fun _=>1) (fun z hm=>thick_one.mpr (hz z hm))
  (fun z hm=>thick_one.mpr (hu z hm))
 simp at h
 linarith only[h]
end
/- IrisStillPoint -/
section
open K1_14 (L liftPoly)
open scoped Classical
local notation "v" => MvPolynomial.X
variable{F H:Raw}{d a:ℕ}{f:PairRing}{Γ:Finset K}{g:Decoders}{s z:K}
def pair(g:Decoders)(s z:K):Fin 2→Ω:=point g s z ∘ Radial.scalarSlots
def short(g:Decoders)(s z:K):Fin 5→BaseField:=
 ![physicalPoint g s z 0,0,0,physicalPoint g s z 3,0]
theorem pair_inj(g:Decoders)(s:K):Function.Injective (pair g s):=by
 intro x y he
 have hv:point g s x 3=point g s y 3:=congrFun he 0
 rw[third,third] at hv
 exact label_injective (sub_left_inj.mp hv)
theorem short_zero(g:Decoders)(s z:K):
  ∀i:Fin 5,i≠0→dX (short g s z i)=0:=by
 intro i hi
 fin_cases i
 · exact(hi rfl).elim
 · exact dX_zero
 · exact dX_zero
 · exact dX_C (algebraMap K L (z-s))
 exact dX_zero
theorem pair_eval(g:Decoders)(s z:K)(f:PairRing):
  aeval (point g s z) (up f)=aeval (pair g s z) f:=
 aeval_rename _ _ _
theorem down_eval(x:Fin 5→BaseField)(H:Raw):
  eval (((algebraMap BaseField Ω) ∘ x) ∘ Radial.scalarSlots) (down (includeRaw H)) =
   algebraMap BaseField Ω (eval ![x 0,0,0,x 3,0] H):=by
 have he:(aeval (((algebraMap BaseField Ω) ∘ x) ∘ Radial.scalarSlots)).comp down =
   aeval (R:=Ω) ((algebraMap BaseField Ω) ∘ ![x 0,0,0,x 3,0]):=by
  ext i:1
  rw[AlgHom.comp_apply,down_X,aeval_X,Function.comp_apply]
  fin_cases i<;>simp[Radial.scalarSlots]
 rw[←aeval_eq_eval,←AlgHom.comp_apply,he,aeval_eq_eval,includeRaw,eval_map,eval₂_comp]
theorem short_eval(g:Decoders)(s z:K)(H:Raw):
  eval (pair g s z) (down (includeRaw H)) =
   algebraMap BaseField Ω (eval (short g s z) H):=
 down_eval (physicalPoint g s z) H
theorem senses(hz:∀z∈Γ,eval (pair g s z) (down (includeRaw H))=0)
  (hb:∀z∈Γ,eval (pair g s z) (down (includeRaw (den H)))≠0):
  Reads (pair g s) g Γ (down (includeRaw (den H))) (fun i=>down (includeRaw (num H i))) 136504:=by
 intro z hm i hi
 have he:=hz z hm
 have hn:=hb z hm
 rw[short_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
 rw[short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
 rw[short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
  liftPoly,Polynomial.hasseDeriv_map]
 rfl
end
end Iris71.Geo.Still
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable{M N:Raw}{i:ℕ}{x:Fin 5→BaseField}{y:Polynomial L}
variable{Γ Δ:Finset K}{g:Decoders}{s z:K}{h:ℕ}
/- AtlasQuillSeries71 -/
section
open Still (chain)
def den(M:Raw):=M^2
def force(M N:Raw):=M*N
def loss(M N:Raw):=2*(M*pderivX M -
 N*pderiv 0 M)
def turn(M N F:Raw):=den M*pderivX F-force M N*pderiv 0 F
def num(M N:Raw):ℕ→Raw
 | 0=>v 0
 | i+1=>C (↑(i+1:ℕ):BaseField)⁻¹ *
   (turn M N (num M N i)-(i:Raw)*loss M N*num M N i)
theorem regular(M N:Raw):turn M N (den M)=den M*loss M N:=by
 simp only[turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
 ring
theorem exact_eval(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x N+eval x M*dX (x 0)=0)(F:Raw):
  eval x (turn M N F)=eval x (den M)*dX (eval x F):=by
 rw[chain hx F]
 simp only[turn,den,force,map_sub,map_mul,map_pow]
 linear_combination -eval x M*eval x (pderiv 0 F)*hz
theorem correct(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x N+eval x M*dX (x 0)=0)
  (hy:x 0=ι y)(hb:eval x (den M)≠0)(hi:i≤136504):
  eval x (num M N i)=eval x (den M)^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x (loss M N)=dX (eval x (den M)):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←regular,exact_eval hx hz]
 induction i with
 | zero=>rw[num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
   dX_mul,dX_pow,Motor.hasse_step]
  apply mul_left_cancel₀ (Motor.succ_ne hi)
  rw[←mul_assoc,mul_inv_cancel₀ (Motor.succ_ne hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
end
/- AtlasQuillBound71 -/
section
open Still (u_bound x_bound pair_bound)
variable{d:ℕ}{a:Fin 2→ℕ}
theorem den_bound(h:Bound M d 0 a):
  Bound (den M) (2*d) 0 (fun i=>2*a i):=by
 rw[den,pow_two]
 exact pair_bound h h
theorem loss_bound(h:Bound M d 0 a)(k:Bound N d 0 a):
  Bound (loss M N) (2*d) 0 (fun i=>2*a i):=
 ((pair_bound h (x_bound h)).sub
  (pair_bound k (u_bound h))).two_mul
theorem num_bound(h:Bound M d 0 a)(k:Bound N d 0 a)(hd:1≤d)(n:ℕ):
  Bound (num M N n) ((5+n)*(2*d)) 0 (fun j=>(5+n)*(2*a j)):=by
 induction n with
 | zero=>
  rw[num]
  apply bound_iff.mpr
  intro e he
  rw[support_X,mem_singleton] at he
  subst e
  simp
  omega
 | succ i ih=>
  have hh:Bound (force M N) (2*d) 0 (fun i=>2*a i):=
   pair_bound h k
  rw[num,turn,←add_assoc]
  simp only[Nat.add_mul (5+i) 1,one_mul]
  apply Bound.const_mul
  apply Bound.sub
  · apply Bound.sub
    · exact((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i=>by omega)
    exact(hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i=>by omega)
  exact(((loss_bound h k).nat_mul i).mul ih).mono (by omega) le_rfl (fun i=>by omega)
theorem den_tile(h:Bound M d 0 a):
  includeRaw (den M)∈tile slots (2*d) 0 (fun i=>2*a i) 1:=by
 simp only[tile,one_mul]
 exact bound_raw.mp (den_bound h)
theorem num_tile(h:Bound M d 0 a)(k:Bound N d 0 a)(hd:1≤d)(n:ℕ):
  includeRaw (num M N n)∈tile slots (2*d) 0 (fun i=>2*a i) (5+n):=by
 simp only[tile,mul_zero]
 exact bound_raw.mp (num_bound h k hd n)
end
/- AtlasQuillPair71 -/
section
open Still (down panel panel_good coord_moves panel_coord descend_fit pair short short_zero short_eval)
variable{d a:ℕ}
theorem ladder(h:Bound M d 0 ![a,0])(k:Bound N d 0 ![a,0])(hd:1≤d)(ha:1≤a):
  Ladder ⊥ (panel d a) (down (includeRaw (den M)))
   (fun i=>down (includeRaw (num M N i))):=by
 refine⟨panel_good ..,?_⟩
 intro J _ _ hj
 obtain⟨i,hi⟩:=coord_moves hj
 obtain⟨U,he,hU⟩:=panel_coord hd ha i
 refine⟨down U,by rw[he];exact hi,?_⟩
 exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _=>num_tile h k hd i))
theorem senses(hz:∀z∈Γ,eval (short g s z) N+eval (short g s z) M*dX (short g s z 0)=0)
  (hb:∀z∈Γ,eval (Still.pair g s z) (down (includeRaw (den M)))≠0):
  Reads (Still.pair g s) g Γ (down (includeRaw (den M))) (fun i=>down (includeRaw (num M N i))) 136504:=by
 intro z hm i hi
 have he:=hz z hm
 have hn:=hb z hm
 rw[short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
 rw[short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
  liftPoly,Polynomial.hasseDeriv_map]
 rfl
end
/- AtlasQuillCost71 -/
section
open Still (down panel panel_good panel_le short short_eval)
theorem panel_cost:
  mixed (⊥ : Ideal PairRing) [panel 5 325,panel 5 325]≤52000:=by
 have hh:dim (⊥ : Ideal PairRing)≤1+1:=by simp
 have hl:ProperList ([]:List (Submodule Ω PairRing)):=by simp[ProperList]
 have hp:=panel_good 5 325
 have hc:=cube_good Ω ![4*325,4*5]
 refine(mixed_mono (hl.cons hp) hh hp hc (panel_le 5 325)).trans ?_
 rw[mixed_perm (I:=(⊥ : Ideal PairRing)) ((hl.cons hp).cons hc) hh
  (List.Perm.swap (panel 5 325) (cube Ω ![4*325,4*5]) [])]
 refine(mixed_mono (hl.cons hc) hh hp hc (panel_le 5 325)).trans ?_
 rw[Radial.mixed_cube]
 norm_num
theorem cost(pk:Geo.Packet g s Γ h)(hh:h≤5433)(hs:Δ⊆Γ)
  (hm:Bound M 5 0 ![325,0])(hn:Bound N 5 0 ![325,0])
  (hz:∀z∈Δ,eval (short g 0 z) N+eval (short g 0 z) M*dX (short g 0 z 0)=0)
  (hb:∀z∈Δ,eval (short g 0 z) M≠0):
  Δ.card≤224100000000000:=by
 have hd:∀z∈Δ,eval (Still.pair g 0 z) (down (includeRaw (den M)))≠0:=by
  intro z he
  rw[short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective,den,map_pow]
  exact pow_ne_zero _ (hb z he)
 have h₁:=(ladder hm hn Dp Dp).total pk hh hs (senses hz hd)
  hd (Still.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
  (by simp) (fun z _=>by simp)
 change (Δ.card:ℚ)≤65611^2*mixed ⊥ [panel 5 325,panel 5 325] at h₁
 have hu:(Δ.card:ℚ)≤224100000000000:=by linarith only[h₁,panel_cost]
 exact_mod_cast hu
end
section
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable{G:Law}{j:Fin 4}
/- AtlasQuillTransport71 -/
section
def bring(G:Law):Raw:=
 rename planeVar (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem bring_raw(G:Law):includeRaw (bring G)=Slope.embed G:=by
 rw[bring,includeRaw,map_rename,MvPolynomial.map_map]
 rfl
theorem bring_eval(g:Decoders)(z:K)(G:Law):
  eval (physicalPoint g 0 z) (bring G)=Slope.coeffEquiv (eval (Quartz71.point g z) G):=by
 have h:Slope.moveSeeds 0=0:=by
  funext i
  fin_cases i<;>simp[Slope.moveSeeds,Quartz71.seed]
 apply(algebraMap BaseField Ω).injective
 rw[←raw_eval,bring_raw,Slope.embed_apply,aeval_rename,Slope.embed_at,h,sub_zero,
  aeval_eq_eval,eval_map,←eval₂_comp]
 rfl
theorem bring_degree(G:Law)(i:Fin 4):
  degreeOf (planeVar i) (bring G)=degreeOf i G:=by
 rw[bring,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
  support_map_of_injective _ Slope.coeffEquiv.injective,←degreeOf_eq_sup]
theorem bring_free(G:Law):degreeOf 2 (bring G)=0:=by
 unfold bring
 by_contra h
 obtain⟨i,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 exact Fin.succAbove_ne _ _ he
theorem bring_bound(hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=0)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G=0):
  Bound (bring G) 5 0 ![325,0]:=by
 apply bound_iff.mpr
 intro e he
 have h₀:e 0≤5:=(le_degreeOf_of_mem_support (planeVar 0) he).trans ((bring_degree G 0).le.trans hu)
 have h₁:e 1≤0:=(le_degreeOf_of_mem_support (planeVar 1) he).trans ((bring_degree G 1).le.trans hv.le)
 have h₂:e 2≤0:=(le_degreeOf_of_mem_support 2 he).trans (bring_free G).le
 have h₃:e 3≤325:=(le_degreeOf_of_mem_support (planeVar 2) he).trans ((bring_degree G 2).le.trans ha)
 have h₄:e 4≤0:=(le_degreeOf_of_mem_support (planeVar 3) he).trans ((bring_degree G 3).le.trans hb.le)
 exact⟨by omega,by omega,h₃,h₄⟩
theorem bring_at(x:Fin 5→BaseField)(hv:degreeOf 1 G=0)(hb:degreeOf 3 G=0):
  eval ![x 0,0,0,x 3,0] (bring G)=eval x (bring G):=by
 refine eval₂Hom_congr' rfl ?_ rfl
 intro i hi _
 have h:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i
 · rfl
 · exact(h ((bring_degree G 1).trans hv)).elim
 · exact(h (bring_free G)).elim
 · rfl
 · exact(h ((bring_degree G 3).trans hb)).elim
theorem bring_short(g:Decoders)(z:K)(hv:degreeOf 1 G=0)(hb:degreeOf 3 G=0):
  eval (short g 0 z) (bring G)=Slope.coeffEquiv (eval (Quartz71.point g z) G):=by
 rw[←bring_eval]
 exact bring_at (physicalPoint g 0 z) hv hb
end
/- AtlasQuillSlope71 -/
section
def slopeQ(G:Law):=pderiv 1 G
def biasQ(G:Law):=G-v 1*slopeQ G
theorem slope_low(hv:degreeOf 1 G≤1):degreeOf 1 (slopeQ G)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 G).trans (by omega))
theorem slope_ne(hv:degreeOf 1 G=1):slopeQ G≠0:=by
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[hv,Nat.cast_one]
 exact one_ne_zero
theorem slope_cap(j:Fin 4)(G:Law):degreeOf j (slopeQ G)≤degreeOf j G:=
 degreeOf_pderiv_le ..
theorem bias_low(hv:degreeOf 1 G≤1):degreeOf 1 (biasQ G)=0:=by
 have he:degreeOf 1 (biasQ G)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le hv ((degreeOf_mul_le ..).trans ?_))
  rw[slope_low hv,degreeOf_X_self]
 by_contra hn
 apply slope_ne (show degreeOf 1 (biasQ G)=1 by omega)
 rw[slopeQ,biasQ,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
 simp[slopeQ]
theorem bias_cap(hj:j≠1)(G:Law):degreeOf j (biasQ G)≤degreeOf j G:=by
 refine(degreeOf_sub_le ..).trans (max_le le_rfl ((degreeOf_mul_le ..).trans ?_))
 rw[degreeOf_X_of_ne hj,zero_add]
 exact degreeOf_pderiv_le ..
theorem speed(g:Decoders)(z:K):
  dX (short g 0 z 0)=Slope.coeffEquiv (Quartz71.point g z 1):=by
 apply(algebraMap BaseField Ω).injective
 have h₁:=congrFun (Slope.embed_at g 0 z) 1
 change point g 0 z 1=Slope.coeffIn (Quartz71.point g z 1-0) at h₁
 rw[sub_zero] at h₁
 change algebraMap BaseField Ω (dX (ι (liftPoly (g z))))=Slope.coeffIn (Quartz71.point g z 1)
 rw[dX_algebraMap]
 exact h₁
theorem solve(hv:degreeOf 1 G=1)(hb:degreeOf 3 G=0)
  (hz:eval (Quartz71.point g z) G=0):
  eval (short g 0 z) (bring (biasQ G))+eval (short g 0 z) (bring (slopeQ G)) *
   dX (short g 0 z 0)=0:=by
 rw[bring_short g z (bias_low hv.le) (Nat.eq_zero_of_le_zero
   ((bias_cap (show(3:Fin 4)≠1 by decide) G).trans hb.le)),
  bring_short g z (slope_low hv.le) (Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)),
  speed,biasQ,map_sub,hz,map_mul,eval_X,map_sub,map_zero,map_mul]
 ring
end
/- AtlasQuillSplit71 -/
section
variable{r:I→K}{B₁ V₁:Polynomial K}{J:Decoders}{a:ℕ}
theorem capture(hv:degreeOf 1 G=1):
  ∃H:Law,H∣G∧Irreducible H∧degreeOf 1 H=1:=by
 induction G using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>simp at hv
 | h₂ c hc=>
  obtain⟨q,_,he⟩:=isUnit_iff_eq_C_of_isReduced.mp hc
  rw[he,degreeOf_C] at hv
  contradiction
 | h₃ f q hf hq ih=>
  rw[degreeOf_mul_eq hq.ne_zero hf] at hv
  by_cases he:degreeOf 1 q=1
  · exact⟨q,dvd_mul_right ..,hq.irreducible,he⟩
  obtain⟨H,hd,hi,hv⟩:=ih (by omega)
  exact⟨H,hd.trans (dvd_mul_left ..),hi,hv⟩
theorem scalar(q:Input r g Γ B₁ V₁ J a s)(hs:Δ⊆Γ)(hn:G≠0)
  (hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=0)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G≤7)(hc:Counts g Δ G):
  Δ.card≤550000000000:=by
 have he:Quartz71.seedDegree G≤14914945356:=by
  unfold Quartz71.seedDegree Soft.Twist.p
  omega
 have ht:=q.value_small hs hn hu hv (ha.trans_lt Dp) he Dp Dp hc
 omega
theorem active(q:Input r g Γ B₁ V₁ J a s)(pk:Geo.Packet g s Γ h)(hh:h≤5433)
  (hs:Δ⊆Γ)(hu:degreeOf 0 G≤5)(hv:degreeOf 1 G=1)
  (ha:degreeOf 2 G≤325)(hb:degreeOf 3 G=0)(hc:Counts g Δ G):
  Δ.card≤225000000000000:=by
 let A:=Δ.filter (fun z=>eval (Quartz71.point g z) (slopeQ G)=0)
 let U:=Δ.filter (fun z=> ¬ eval (Quartz71.point g z) (slopeQ G)=0)
 have hm:degreeOf 3 (slopeQ G)=0:=Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)
 have ht:A.card≤550000000000:=
  scalar q ((filter_subset ..).trans hs) (slope_ne hv) ((slope_cap 0 G).trans hu) (slope_low hv.le)
   ((slope_cap 2 G).trans ha) (hm.le.trans Dp) (fun _ hz=>(mem_filter.mp hz).2)
 have hU:U.card≤224100000000000:=by
  refine cost pk hh ((filter_subset ..).trans hs)
   (bring_bound ((slope_cap 0 G).trans hu) (slope_low hv.le) ((slope_cap 2 G).trans ha) hm)
   (bring_bound ((bias_cap Dp G).trans hu) (bias_low hv.le) ((bias_cap Dp G).trans ha)
    (Nat.eq_zero_of_le_zero ((bias_cap Dp G).trans hb.le)))
   (fun z hz=>solve hv hb (hc z (mem_filter.mp hz).1)) ?_
  intro z hz
  rw[bring_short g z (slope_low hv.le) hm,map_ne_zero_iff _ Slope.coeffEquiv.injective]
  exact(mem_filter.mp hz).2
 have hsum:A.card+U.card=Δ.card:=card_filter_add_card_filter_not _
 omega
end
end
end Iris71.Geo.Quill
end
end
/- AtlasFold71 -/
section
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical
variable{σ ι K:Type} [Field K][Fintype σ][Fintype ι](E:(Fin 3 ⊕ ι) ≃ σ)
variable{D w m:ℕ}{A:ι→ℕ}
def foldWord(x y z:ℕ)(a:ι→ℕ):=
 if z≤x then (true,packExp E x y z a) else (false,packExp E z y x a)
def foldMap(e:box E D w A):
  Bool × ↥(box E (D+1) (2*((D+1)/2)) A):=by
 let a:=fun i=>e.val (seedSlot E i)
 let x:=e.val (xSlot E 0)
 let y:=e.val (xSlot E 1)
 let z:=e.val (xSlot E 2)
 have hh:x+y+z≤D:=e.property.1
 have hs:∀i,a i≤A i:=e.property.2.2
 by_cases h:z≤x
 · exact⟨true,packExp E x y z a,by
    simp only[box,Set.mem_ofPred_eq,pack_jet,pack_seed]
    change x+y+z≤D+1∧y+2*z≤_∧ ∀i,a i≤A i
    exact⟨by omega,by omega,hs⟩⟩
 exact⟨false,packExp E z y x a,by
  simp only[box,Set.mem_ofPred_eq,pack_jet,pack_seed]
  change z+y+x≤D+1∧y+2*x≤_∧ ∀i,a i≤A i
  exact⟨by omega,by omega,hs⟩⟩
def unfoldWord(b:Bool × ↥(box E (D+1) (2*((D+1)/2)) A)):σ →₀ ℕ:=
 let v:=b.2.val
 if b.1 then v else packExp E (v (xSlot E 2)) (v (xSlot E 1)) (v (xSlot E 0))
  (fun i=>v (seedSlot E i))
theorem unfold_fold(e:box E D w A):unfoldWord E (foldMap E e)=e.val:=by
 apply exp_ext E
 · intro i
   unfold foldMap
   dsimp only
   split<;>fin_cases i<;>simp[unfoldWord]
 intro i
 unfold foldMap
 dsimp only
 split<;>simp[unfoldWord]
def jetSlots(D w:ℕ):ℕ:=
 let j:=(w+1)/2
 let k:=(D+1)/2
 if 2*j≤D then (j+1)^2*(D-j+1) else 2*(k+1)^2*(D+1-k+1)
theorem fold_rank(K:Type)[Field K](D w:ℕ)(A:ι→ℕ):
  finrank K (boxSpace E K D w A)≤jetSlots D w * ∏i,(A i+1):=by
 let j:=(w+1)/2
 let k:=(D+1)/2
 change _≤(if 2*j≤D then (j+1)^2*(D-j+1) else 2*(k+1)^2*(D+1-k+1))*_
 split
 next h=>
  rw[←box_rank_one (K:=K) E h]
  have:=finite_boxSpace E K h A
  apply Submodule.finrank_mono
  apply restrictSupport_mono
  exact fun e he=>⟨he.1,he.2.1.trans (by unfold j;omega),he.2.2⟩
 next=>
  have hk:2*k≤D+1:=by unfold k;omega
  letI:=Fintype.ofEquiv _ (boxEquiv E hk A).symm
  have hinj:Function.Injective (foldMap E (D:=D) (w:=w) (A:=A)):=by
   intro a b hab
   have hh:=congrArg (unfoldWord E) hab
   rw[unfold_fold,unfold_fold] at hh
   exact Subtype.ext hh
  letI:=Fintype.ofInjective _ hinj
  have hh:=Fintype.card_le_of_injective _ hinj
  rw[Fintype.card_prod,Fintype.card_bool,box_card E hk] at hh
  unfold boxSpace
  rw[finrank_eq_card_basis (basisRestrictSupport K _)]
  simpa only[mul_assoc] using hh
end Atlas71.Multi
end
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
namespace DivisorBox
variable{u v α β m:ℕ}
/- AtlasBin71 -/
section
def Heavy(H:R)(u v α β:ℕ):Prop:=
 u≤wt (jetF slots) H∧v≤wt (idxF slots) H ∧
 α≤wt (seedF slots 0) H∧β≤wt (seedF slots 1) H
def fits(u v α β n:ℕ):=
 n*u≤88021∧n*v≤28892∧n*α≤3611999∧n*β≤277199
instance (u v α β n:ℕ):Decidable (fits u v α β n):=by unfold fits;infer_instance
def room(u v α β n:ℕ):ℕ:=
 jetSlots (88021-n*u) (28892-n*v)*((3611999-n*α+1)*(277199-n*β+1))
theorem Heavy.lower(hh:Heavy H u v α β)(hn:H≠0)(n:ℕ):
  n*u≤wt (jetF slots) (H^n)∧n*v≤wt (idxF slots) (H^n) ∧
  ∀i,n*(![α,β] i)≤wt (seedF slots i) (H^n):=by
 rw[wt_pow (jetF_add slots) hn,wt_pow (idxF_add slots) hn]
 refine⟨Nat.mul_le_mul_left _ hh.1,Nat.mul_le_mul_left _ hh.2.1,?_⟩
 intro i
 rw[wt_pow (seedF_add slots i) hn]
 apply Nat.mul_le_mul_left
 fin_cases i
 · exact hh.2.2.1
 exact hh.2.2.2
theorem Heavy.priced(hh:Heavy H u v α β)(hn:H≠0)
  (hs:V≤boxSpace slots Ω 88021 28892 limits)
  (hd:∀f∈V,H^n∣f)(hv:V≠ ⊥):
  fits u v α β n∧finrank Ω V≤room u v α β n:=by
 obtain⟨f,hf,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 obtain⟨hx,hy,hz⟩:=(box_mem slots).mp (factorBox (hd _ hf) hf0 (hs hf))
 obtain⟨hd₁,hd₂,hd₃⟩:=hh.lower hn n
 refine⟨⟨hd₁.trans hx,hd₂.trans hy,(hd₃ 0).trans (hz 0),(hd₃ 1).trans (hz 1)⟩,?_⟩
 let A₀:=fun i=>limits i-n*(![α,β] i)
 let W:=boxSpace slots Ω (88021-n*u) (28892-n*v) A₀
 have hw:Module.Finite Ω W:=(box_good slots Ω _ _ A₀).2
 have le:V≤W.map (LinearMap.mulLeft Ω (H^n)):=by
  intro p hp
  obtain⟨q,rfl⟩:=hd p hp
  have hq:=(shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
  exact⟨q,box_incl slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
   (fun i=>Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
 refine(Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
 have ht:=fold_rank slots Ω (88021-n*u) (28892-n*v) A₀
 rw[Fin.prod_univ_two] at ht
 exact ht
end
/- AtlasBinCheck71 -/
section
open Iris71.Certificate (sumN)
def clipRoom(a x:ℕ):=min (a*denominator) (6144*x)
def ticket(a b w v:ℕ):Prop:=
 100000000*w*v<1024*b*3*88024*denominator
instance (a b w v:ℕ):Decidable (ticket a b w v):=by unfold ticket;infer_instance
def Tariff(a b:ℕ):=(a=1024∧b=6283000)∨(a=776∧b=6171249)∨(a=638∧b=5782479)
def Cheap(w u v α β:ℕ):Prop:=
 ∃m:ℕ, ¬ fits u v α β (m+1)∧ ∀a b:ℕ,Tariff a b →
  ticket a b w (sumN m (fun i=>clipRoom a (room u v α β (i+1))))
set_option maxRecDepth 90000
set_option maxHeartbeats 32000000
/-- A rectangular bound for all the jet dimensions with first argument
in [d₀,d₁] and second argument in [v₀,v₁].  At a transition of the
folded formula we take the larger of the two endpoint bounds. -/
def jetCeiling(d₀ d₁ v₀ v₁:ℕ):ℕ:=
 let j₀:=(v₀+1)/2
 let j₁:=(v₁+1)/2
 let k₀:=(d₀+1)/2
 let k₁:=(d₁+1)/2
 let a:=(j₁+1)^2*(d₁-j₀+1)
 let b:=2*(k₁+1)^2*(d₁+1-k₀+1)
 if 2*j₁≤d₀ then a else if d₁<2*j₀ then b else max a b
theorem jetSlots_bound{d₀ d₁ v₀ v₁ D V:ℕ}
  (h₀:d₀≤D)(h₁:D≤d₁)(h₂:v₀≤V)(h₃:V≤v₁):
  jetSlots D V≤jetCeiling d₀ d₁ v₀ v₁:=by
 simp only[jetSlots,jetCeiling]
 split
 · have ha:((V+1)/2+1)^2*(D-(V+1)/2+1)≤((v₁+1)/2+1)^2*(d₁-(v₀+1)/2+1):=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
   split
   · exact ha
   split
   · omega
   · exact ha.trans (le_max_left _ _)
 · have hb:2*((D+1)/2+1)^2*(D+1-(D+1)/2+1) ≤
     2*((d₁+1)/2+1)^2*(d₁+1-(d₀+1)/2+1):=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
   split
   · omega
   split
   · exact hb
   · exact hb.trans (le_max_right _ _)
def roomCeiling(u v α β l r:ℕ):=
 jetCeiling (88021-r*u) (88021-l*u) (28892-r*v) (28892-l*v) *
  ((3611999-l*α+1)*(277199-l*β+1))
theorem room_bound{l r n:ℕ}(hl:l≤n)(hr:n≤r):
  room u v α β n≤roomCeiling u v α β l r:=by
 apply Nat.mul_le_mul
 · exact jetSlots_bound
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hr) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hr) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)
 exact Nat.mul_le_mul
  (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _))
  (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _))
theorem batch_bound(a n k:ℕ):
  sumN (n*k) (fun i=>clipRoom a (room u v α β (i+1))) ≤
  sumN n (fun i=>k*clipRoom a (roomCeiling u v α β (i*k+1) (i*k+k))):=by
 rw[Iris71.Certificate.sumN_eq,Iris71.Certificate.sumN_eq]
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.succ_mul,sum_range_add,sum_range_succ]
  apply Nat.add_le_add ih
  exact(sum_le_sum (g:=fun _=>clipRoom a (roomCeiling u v α β (n*k+1) (n*k+k)))
   (s:=range k) fun i hi=>min_le_min le_rfl (Nat.mul_le_mul_left _ (room_bound (by omega)
    (by have:=mem_range.mp hi;omega)))).trans (by simp)
def batchRoom(a u v α β n k:ℕ):=
 sumN n (fun i=>k*clipRoom a (roomCeiling u v α β (i*k+1) (i*k+k)))
theorem Cheap.batch{w:ℕ}(n k:ℕ)(he:¬ fits u v α β (n*k+1))
  (hs:ticket 1024 6283000 w (batchRoom 1024 u v α β n k) ∧
     ticket 776 6171249 w (batchRoom 776 u v α β n k) ∧
     ticket 638 5782479 w (batchRoom 638 u v α β n k)):Cheap w u v α β:=by
 refine⟨n*k,he,fun a b hab=> ?_⟩
 have h:ticket a b w (batchRoom a u v α β n k):=by
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hs.1
  · exact hs.2.1
  exact hs.2.2
 exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (batch_bound a n k)) h
theorem nv3U:Cheap 51 120 0 0 0:=by
 exact Cheap.batch 74 10 Kq Kq
theorem nv3V:Cheap 51 99 12 0 0:=by
 exact Cheap.batch 99 9 Kq Kq
theorem nv30:Cheap 51 88 17 0 0:=by
 exact Cheap.batch 84 12 Kq Kq
theorem nv31:Cheap 51 82 19 0 0:=by
 exact Cheap.batch 98 11 Kq Kq
theorem nv32:Cheap 51 79 20 0 0:=by
 exact Cheap.batch 93 12 Kq Kq
theorem nv33:Cheap 51 76 21 0 0:=by
 exact Cheap.batch 90 13 Kq Kq
theorem nv34:Cheap 51 72 22 0 0:=by
 exact Cheap.batch 94 13 Kq Kq
theorem nv35:Cheap 51 67 23 0 0:=by
 exact Cheap.batch 105 12 Kq Kq
theorem nv36:Cheap 51 62 24 0 0:=by
 exact Cheap.batch 101 12 Kq Kq
theorem nv37:Cheap 51 56 25 0 0:=by
 exact Cheap.batch 97 12 Kq Kq
theorem nv3W:Cheap 51 49 26 0 0:=by
 exact Cheap.batch 101 11 Kq Kq
theorem nv3X:Cheap 51 34 28 0 0:=by
 exact Cheap.batch 94 11 Kq Kq
theorem nv3Y:Cheap 51 6 31 0 0:=by
 exact Cheap.batch 85 11 Kq Kq
theorem nv3Z:Cheap 51 0 32 0 0:=by
 exact Cheap.batch 51 18 Kq Kq
theorem nv3M:Cheap 3 6 1 0 0:=by
 exact Cheap.batch 18 832 Kq Kq
theorem nv3N:Cheap 3 4 1 0 8:=by
 exact Cheap.batch 116 191 Kq Kq
theorem nv3O:Cheap 3 0 2 0 0:=by
 exact Cheap.batch 18 844 Kq Kq
theorem nv3P:Cheap 3 7 0 0 0:=by
 exact Cheap.batch 130 97 Kq Kq
theorem nv3Q:Cheap 3 0 0 0 31:=by
 exact Cheap.batch 5 2011 Kq Kq
theorem nv3R:Cheap 3 0 0 35001 0:=by
 exact Cheap.batch 1 103 Kq Kq
theorem nv3S:Cheap 3 5 1 0 1:=by
 exact Cheap.batch 140 126 Kq Kq
theorem nv3T:Cheap 3 4 1 326 0:=by
 exact Cheap.batch 4 3319 Kq Kq
end
/- AtlasBinsTotal71 -/
section
variable{w h:ℕ}
open Iris71.Certificate (sumN sumN_eq)
theorem icount(rows:Layers μ)(a:ℕ)(m L₀ W:ℕ)(cap:ℕ→ℚ)
  (hc:∀i,0≤cap i)
  (ha:∀i<rows.n,L₀+m*W≤ i→ rows.R i≤0)
  (hb:∀j< m, ∀i<rows.n,L₀+j*W≤ i→min (a:ℚ) (1024*rows.R i)≤cap j):
  (∑i∈range rows.n,min (a:ℚ) (1024*rows.R i))≤a*(L₀:ℚ)+(W:ℚ)*∑j∈range m,cap j:=by
 let f:=fun i=>if i<rows.n then min (a:ℚ) (1024*rows.R i) else 0
 have first: ∑i∈range rows.n,min (a:ℚ) (1024*rows.R i)≤ ∑i∈range (L₀+m*W),f i:=by
  rw[show(∑i∈range rows.n,min (a:ℚ) (1024*rows.R i))= ∑i∈range rows.n,f i from
   sum_congr rfl (fun i hi=>(if_pos (mem_range.mp hi)).symm)]
  rcases le_total rows.n (L₀+m*W) with h|h
  · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
    intro i _ hi
    simp[f,mt mem_range.mpr hi]
  have hs:=sum_le_sum_of_subset_of_nonneg (f:=fun i=> -f i) (range_mono h) (by
   intro i hi hi'
   rw[neg_nonneg,show f i=min (a:ℚ) (1024*rows.R i) from if_pos (mem_range.mp hi)]
   exact(min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _ (mem_range.mp hi) (le_of_not_gt (mt mem_range.mpr hi')))))
  simpa only[sum_neg_distrib,neg_le_neg_iff] using hs
 have aux (k:ℕ) (hk:k≤ m):
   ∑i∈range (L₀+k*W),f i≤a*(L₀:ℚ)+(W:ℚ)*∑j∈range k,cap j:=by
  induction k with
  | zero=>
   simp only[zero_mul,add_zero,sum_range_zero,mul_zero]
   calc
    _≤ ∑_∈range L₀,(a:ℚ):=by
     apply sum_le_sum
     intro i _
     unfold f
     split
     · exact min_le_left _ _
     exact Nat.cast_nonneg _
    _=_:=by simp[mul_comm]
  | succ k ih=>
   rw[Nat.succ_mul,←Nat.add_assoc,sum_range_add,sum_range_succ,mul_add,←add_assoc]
   refine add_le_add (ih (by omega)) ?_
   calc
    _≤ ∑_∈range W,cap k:=by
     apply sum_le_sum
     intro i _
     unfold f
     split
     · exact hb k hk _ ‹_› (Nat.le_add_right _ _)
     exact hc _
    _=_:=by simp
 exact first.trans (aux m le_rfl)
def RankPay(x:ℕ):ℚ:=6*(x:ℚ)/denominator
def Reserve(rows:Layers μ)(z:ℚ):Prop:=
 z<μ∧ ∃a b,Tariff a b ∧
  ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale ≤
  ∑i∈range rows.n,min (a:ℚ) (1024*rows.R i)
theorem reserve_full(rows:Layers μ)(hm:z+6283/100000≤μ):Reserve rows z:=by
 refine⟨by linarith only[hm],1024,6283000,Or.inl ⟨rfl,rfl⟩,?_⟩
 have he (i:ℕ) (hi:i∈range rows.n):min ((1024:ℕ):ℚ) (1024*rows.R i)=1024*rows.R i:=
  min_eq_right (by push_cast;linarith only[rows.upper i (mem_range.mp hi)])
 rw[sum_congr rfl he,←mul_sum]
 push_cast
 linarith only[rows.total,mul_le_mul_of_nonneg_right hm rows.pos.le]
theorem Cheap.contra(ht:Cheap w u v α β)(hh:0<h)
  (hs:rows.scale=(3*h*88024:ℕ))(hz:0≤z)(hm:Reserve rows z)
  (hb:∀i<rows.n,0<rows.R i→ ∀j:ℕ,
   z*rows.scale+(j:ℚ)*(w*h:ℕ)<(i:ℚ)+1 →
   fits u v α β (j+1)∧rows.R i≤RankPay (room u v α β (j+1))):False:=by
 obtain⟨m,hf,hc⟩:=ht
 let L₀:= ⌊z*rows.scale⌋₊
 have hl:(L₀:ℚ)≤z*rows.scale:=Nat.floor_le (mul_nonneg hz rows.pos.le)
 have hu:z*rows.scale<(L₀:ℚ)+1:=Nat.lt_floor_add_one _
 have step (j i:ℕ) (hi:i<rows.n) (hr:0<rows.R i) (hx:L₀+j*(w*h)≤ i):=
  hb i hi hr j (by
   have hy:(L₀:ℚ)+j*(w*h:ℕ)≤ i:=by exact_mod_cast hx
   linarith only[hy,hu])
 have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
 obtain⟨_,a,b,hab,ht⟩:=hm
 let cost:=fun j=>clipRoom a (room u v α β (j+1))
 have nn (j:ℕ):0≤(cost j:ℚ)/denominator:=by positivity
 have bound:=icount rows a m L₀ (w*h) _ nn (by
  intro i hi hx
  exact le_of_not_gt fun hr=>hf (step m i hi hr hx).1) (by
  intro j _ i hi hx
  rcases le_or_gt (rows.R i) 0 with hr|hr
  · exact(min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
  have h:=(step j i hi hr hx).2
  unfold RankPay at h
  apply(le_div_iff₀ hd).mpr
  unfold cost clipRoom
  rw[Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
  apply min_le_min le_rfl
  push_cast
  linarith only[(le_div_iff₀ hd).mp h])
 have he:=ht.trans bound
 rw[add_mul,mul_assoc] at he
 have hh₁:=le_of_add_le_add_left (he.trans
  (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
 rw[←sum_div,hs] at hh₁
 let S:=sumN m cost
 have hS: ∑j∈range m,(cost j:ℚ)=(S:ℚ):=by unfold S;rw[sumN_eq,Nat.cast_sum]
 rw[hS,←mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
 have good:100000000*(w:ℚ)*S<1024*(b:ℚ)*3*88024*denominator:=by
  exact_mod_cast (show 100000000*w*S<1024*b*3*88024*denominator from hc a b hab)
 push_cast at hh₁
 linarith only[hh₁,mul_lt_mul_of_pos_right good (show 0<(h:ℚ) by positivity)]
end
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{w a₀ b₀:ℕ}
/- AtlasForce71 -/
section
def Force(N:Net Ω (Fin 5))(t:ℚ)(D:ℕ)(F:R):Prop:=
 F≠0∧ ∀i≤N.T, ∀j:ℕ,t+(j:ℚ)*D< i→ ∀f∈N.V i,F^(j+1)∣f
variable{D:ℕ}{t:ℚ}
theorem Force.heavy(hf:Force N t D H)(hd:D≤b₀*(w*h))
  (s₀:Supply g w₀ Γ h U₁)(sc:Scale h a₀ b₀)(sa:Pattern U₁ h rows)
  (sn:N=sc.net g w₀ Γ)
  (hz:0≤z)(hm:Reserve rows z)(hx:t≤z*unitC (3*h*b₀))
  (ht:Cheap w u v α β):¬Heavy H u v α β:=by
 intro hh
 subst N
 refine ht.contra (show 0<h by have:=sc.low;omega) sa.weight hz hm ?_
 intro i hi hr j hj
 rw[sa.num] at hi
 have hd₁:(j:ℚ)*D≤j*(b₀*(w*h:ℕ):ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
 have hd₂:t+(j:ℚ)*D<(↑(b₀*(i+1):ℕ):ℚ):=by
  refine(add_le_add hx hd₁).trans_lt ?_
  rw[sa.weight] at hj
  have hh':=mul_lt_mul_of_pos_left hj (show 0<(b₀:ℚ) by exact_mod_cast sc.pos)
  unfold Atlas71.Physical.factor
  push_cast at hh' ⊢
  linarith only[hh']
 have ht₁:b₀*(i+1)≤(sc.net g w₀ Γ).T:=Nat.mul_le_mul_left b₀ hi
 have hrank:=s₀.rank_at sc hi
 rw[sa.rank,levelRank] at hr ⊢
 have hn:(sc.net g w₀ Γ).V (b₀*(i+1))≠ ⊥ := by
  intro he
  rw[he,finrank_bot] at hrank
  rw[Nat.eq_zero_of_le_zero hrank,Nat.cast_zero,mul_zero,zero_div] at hr
  exact lt_irrefl _ hr
 obtain⟨he,hb⟩:=hh.priced hf.1 (sc.box _ _ _ _) (hf.2 _ ht₁ j hd₂) hn
 exact⟨he,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr (hrank.trans hb)) (by norm_num)) (Nat.cast_nonneg _)⟩
end
section
variable{D:ℕ}{t:ℚ}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
/- AtlasPowerForced71 -/
section
theorem prime_power(hp:P.IsPrime)(hF:Prime F)(he:P=Ideal.span {F})
  (ho:van N P F≤D)(hH:H≠0)
  (hn:n*D<van N P H):F^(n+1)∣H:=by
 induction n generalizing H with
 | zero=>
  rw[zero_mul] at hn
  rw[pow_one,←Ideal.mem_span_singleton,←he]
  exact(van_pos N hp hH).mp hn
 | succ n ih=>
  have hi:=(van_pos N hp hH).mp (Nat.zero_lt_of_lt hn)
  rw[he,Ideal.mem_span_singleton] at hi
  obtain⟨q,rfl⟩:=hi
  have hq:=right_ne_zero_of_mul hH
  rw[Nat.succ_mul,van_mul N P hF.ne_zero hq] at hn
  rw[pow_succ']
  exact mul_dvd_mul_left F (ih hq (by omega))
theorem force_one(hv:N.Valid p7000)(hp:P.IsPrime)(hF:Prime F)
  (he:P=Ideal.span {F})(hb:(N.top P:ℚ)≤t)
  (hd:∃i,pderiv i F≠0∧N.w i≤D):Force N t D F:=by
 obtain⟨i,hi,hw⟩:=hd
 have ho:van N P F≤D:=by
  by_contra! hn
  have hm:=(van_pos N hp hi).mp
   ((Nat.sub_pos_of_lt (hw.trans_lt hn)).trans_le (van_partial N hp hF.ne_zero hi))
  rw[he,Ideal.mem_span_singleton] at hm
  exact(partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hm hi)
 refine⟨hF.ne_zero,?_⟩
 intro j hj n hn f hf
 by_cases h₀:f=0
 · rw[h₀];exact dvd_zero _
 apply prime_power hp hF he ho h₀
 have hc:N.top P+n*D<j:=by
  exact_mod_cast (add_le_add_left hb _).trans_lt hn
 have hd':j-N.top P≤van N P f:=by
  letI:=hp
  letI:=through_char Ω (FractionRing (R ⧸ P)) p7000
  rw[van_eq N hp,orderAt_iff h₀]
  have hh:=N.order (geomPoint P) hv hj hf
  rwa[ker_geomPoint] at hh
 exact Nat.lt_of_lt_of_le (by omega) hd'
structure Roots(A₀:Finset (Ideal R)) (φ:Ideal R→R):Prop where
 prime:∀P∈A₀,Prime (φ P)
 span:∀P∈A₀,P=Ideal.span {φ P}
theorem Roots.prod_ne(hs:Roots A₀ φ):(∏P∈A₀,φ P)≠0:=
 prod_ne_zero_iff.mpr fun P hP=>(hs.prime P hP).ne_zero
theorem Roots.force(hs:Roots A₀ φ)(hh:∀P∈A₀,Force N t D (φ P)):
  Force N t D (∏P∈A₀,φ P):=by
 refine⟨hs.prod_ne,?_⟩
 intro i hi j hj f hf
 rw[←prod_pow]
 refine prod_dvd_of_isRelPrime ?_ fun P hP=>(hh _ hP).2 _ hi _ hj f hf
 intro P hP Q hQ hn
 apply IsRelPrime.pow
 apply(hs.prime P hP).irreducible.isRelPrime_iff_not_dvd.mpr
 intro hd
 have ha:=((hs.prime Q hQ).irreducible.dvd_iff.mp hd).resolve_left (hs.prime P hP).not_isUnit
 exact hn ((hs.span P hP).trans ((Ideal.span_singleton_eq_span_singleton.mpr ha.symm).trans
  (hs.span Q hQ).symm))
end
section
variable{V₀:Finset K}
/- AtlasTight71 -/
section
structure Tight(N:Net Ω (Fin 5)) (t:ℚ) (G C:ℕ):Prop where
 weights:Weigh N G C
 rich:∃i≤N.T,t<(i:ℚ)∧ ∃f∈N.V i,f≠0∧SmallFactor f
 forbid:∀{H u v α β},Force N t C H→ Cheap 3 u v α β→ ¬ Heavy H u v α β
 reserve:∀{H u v α β},Force N t G H→ Cheap 51 u v α β→ ¬ Heavy H u v α β
theorem tight (s₀ : Supply g w₀ Γ h U₁) (sc : Scale h a₀ b₀) (sa : Pattern U₁ h rows)
    (hz : 0 ≤ z) (hm : Reserve rows z) (hw : 3*a₀ ≤ b₀*51) :
    Tight (sc.net g w₀ Γ) (z*unitC (3*h*b₀)) (3*h*a₀) (3*h*b₀) := by
  let L := sc.net g w₀ Γ
  have hh : 0 < h := by have := sc.low;omega
  refine ⟨sc.weigh _ _ _,?_,?_,?_⟩
  · have hl : rows.Width (strip 1 0) (L.top ⊥/unitC (3*h*b₀)) := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) sc.factor_pos.le,?_⟩
      intro i hi hr
      rw [strip,Nat.cast_zero,zero_div,sa.rank,levelRank] at hr
      rw [← sc.level sa i]
      apply div_le_div_of_nonneg_right _ sc.factor_pos.le
      apply Nat.cast_le.mpr
      by_contra! hsmall
      rw [sa.num] at hi
      have he : L.V (b₀*(i+1)) = ⊥ :=
        bot_unique fun _ hf => by
          have hh := L.vanish (Nat.mul_le_mul_left b₀ hi) hsmall hf
          rw [Submodule.mem_bot];exact hh
      have hb : drop U₁ h i ≤ finrank Ω (L.V (b₀*(i+1))) := s₀.rank_at sc hi
      rw [he,finrank_bot] at hb
      rw [Nat.eq_zero_of_le_zero hb,Nat.cast_zero,mul_zero,zero_div] at hr
      exact lt_irrefl _ hr
    have bound : μ ≤ L.top ⊥/unitC (3*h*b₀) := by
      simpa using rows.integrate (N:=1) Dp (x:=fun _ => L.top ⊥/unitC (3*h*b₀))
        (fun i hi => by have : i=0 := by omega
                        subst i;exact hl)
    obtain ⟨f,hf,hn⟩ := L.attain (show (⊥ : Ideal R) ≠ ⊤ from bot_ne_top)
    exact ⟨L.top ⊥,L.top_le _,(lt_div_iff₀ sc.factor_pos).mp (by linarith only [bound,hm.1]),
      f,hf,by simpa using hn,sc.box _ _ _ _ hf⟩
  · intro H u v α β hf hc
    exact hf.heavy (by rw [mul_comm (3*h)]) s₀ sc sa rfl hz hm le_rfl hc
  intro H u v α β hf hc
  exact hf.heavy (by nlinarith only [Nat.mul_le_mul_right h hw]) s₀ sc sa rfl hz hm le_rfl hc
theorem Tight.cheap_static(th:Tight N t G C)(hf:Force N t G F):
  staticFee slots F<93/10:=by
 have cut0:=th.reserve hf nv3U
 have cut1:=th.reserve hf nv3V
 have cut2:=th.reserve hf nv30
 have cut3:=th.reserve hf nv31
 have cut4:=th.reserve hf nv32
 have cut5:=th.reserve hf nv33
 have cut6:=th.reserve hf nv34
 have cut7:=th.reserve hf nv35
 have cut8:=th.reserve hf nv36
 have cut9:=th.reserve hf nv37
 have cut10:=th.reserve hf nv3W
 have cut11:=th.reserve hf nv3X
 have cut12:=th.reserve hf nv3Y
 have cut13:=th.reserve hf nv3Z
 rw[staticFee,jetArea,div_lt_iff₀ (by norm_num)]
 suffices 10*jetCoef (wt (jetF slots) F) (wt (idxF slots) F)<93*88024^2 by
  rw[div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast this
 unfold jetCoef
 unfold Heavy at *
 norm_num
 omega
structure Slim(F:R):Prop where
 x:wt (jetF slots) F≤8
 y:wt (idxF slots) F≤2
 second:1<wt (idxF slots) F→wt (jetF slots) F≤1 ∧
  wt (seedF slots 0) F+11*wt (seedF slots 1) F≤42
 a:wt (seedF slots 0) F≤35000
 b:wt (seedF slots 1) F≤30
 rate:0<wt (idxF slots) F→wt (jetF slots) F≤3 ∨
  (wt (jetF slots) F≤5∧wt (seedF slots 1) F≤7∧wt (seedF slots 0) F≤325 ∧
   (4<wt (jetF slots) F→wt (seedF slots 1) F=0))
theorem Tight.moving(th:Tight N t G C)(hf:Force N t C F):Slim F:=by
 have h₀:=th.forbid hf nv3M
 have h₁:=th.forbid hf nv3N
 have h₂:=th.forbid hf nv3O
 have h₃:=th.forbid hf nv3P
 have h₄:=th.forbid hf nv3Q
 have h₅:=th.forbid hf nv3R
 have h₆:=th.forbid hf nv3S
 have h₇:=th.forbid hf nv3T
 unfold Heavy at *
 constructor<;>omega
end
/- AtlasEarly71 -/
section
def Early(N:Net Ω (Fin 5))(t:ℚ)(P:Ideal R):=
 P.IsPrime∧dim P=4∧(N.top P:ℚ)≤t
theorem Early.obtain(he:Early N t P):∃F:R,Prime F∧P=Ideal.span {F}:=by
 have hh:P≠ ⊥ := by
  intro h
  have hd:=he.2.1
  rw[h,dim_zero_ideal,Fintype.card_fin] at hd
  contradiction
 obtain⟨x,hx,hx'⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hh
 obtain⟨f,hf,hp,_⟩:=prime_incident he.1 hx' hx
 refine⟨f,hp,(prime_eq_of_dim (Ideal.isPrime_span_singleton_of_prime hp) he.1.ne_top
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) ?_).symm⟩
 have ht:=(NZ.bot hp.ne_zero).cut_dim (n:=4) (by rw[dim_zero_ideal,Fintype.card_fin])
 rw[bot_sup_eq] at ht
 rw[he.2.1]
 exact ht
theorem early_roots(he:∀P∈A₀,Early N t P):∃φ,Roots A₀ φ:=by
 have ht (P:Ideal R):∃F:R,P∈A₀→ Prime F∧P=Ideal.span {F}:=by
  by_cases hp:P∈A₀
  · obtain⟨F,hF,h⟩:=(he P hp).obtain
    exact⟨F,fun _=>⟨hF,h⟩⟩
  exact⟨0,fun h=>(hp h).elim⟩
 choose φ hp using ht
 exact⟨φ,fun P hP=>(hp P hP).1,fun P hP=>(hp P hP).2⟩
theorem Early.small(he:Early N t P)(th:Tight N t G C)
  (h:P=Ideal.span {F}):SmallFactor F:=by
 obtain⟨i,hi,hb,f,hf,hn,hs⟩:=th.rich
 have hm:=N.vanish (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
 rw[h,Ideal.mem_span_singleton] at hm
 exact factorBox hm hn hs
theorem Roots.sub{A₁:Finset (Ideal R)}(hs:Roots A₀ φ)(h:A₁⊆A₀):Roots A₁ φ:=
 ⟨fun P hP=>hs.prime P (h hP),fun P hP=>hs.span P (h hP)⟩
theorem Roots.stationary(hs:Roots A₀ φ)(he:∀P∈A₀,Early N t P)(th:Tight N t G C):
  staticFee slots (∏P∈A₀,φ P)<93/10:=by
 apply th.cheap_static
 apply hs.force
 intro P hP
 have hp:=hs.prime P hP
 have hx:=hs.span P hP
 have hl:=he P hP
 obtain⟨i,hi⟩:=factor_deriv (hl.small th hx) hp
 exact force_one th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem Roots.travel(hs:Roots A₀ φ)(he:∀P∈A₀,Early N t P)(th:Tight N t G C)
  (hm:∀P∈A₀, ¬ Fixed (φ P)):Slim (∏P∈A₀,φ P):=by
 apply th.moving
 apply hs.force
 intro P hP
 have hx:=hs.span P hP
 have hl:=he P hP
 obtain⟨i,hi,hw⟩:=moving_deriv th.weights (hl.small th hx) (hm _ hP)
 exact force_one th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
theorem Roots.total(hs:Roots A₀ φ):
  staticFee slots (∏P∈A₀,φ P)= ∑P∈A₀,staticFee slots (φ P):=by
 induction A₀ using Finset.induction_on with
 | empty=>
  simp[staticFee,area_formula,wt,MvPolynomial.support_one,jetF,idxF]
 | @insert a s ha ih=>
  have hr:=hs.sub (subset_insert a s)
  have hn:=(hs.prime a (mem_insert_self _ _)).ne_zero
  rw[prod_insert ha,sum_insert ha,←ih hr]
  simp only[staticFee,area_formula,wt,
   sup_weight_mul_field _ (jetF_add slots) hn hr.prod_ne,
   sup_weight_mul_field _ (idxF_add slots) hn hr.prod_ne,Nat.cast_add]
  ring
end
end
end
end
end DivisorBox
/- AtlasDirectCost71 -/
section
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
def allowance(x y:ℚ):=588000000000*x+56000000000*y
theorem allowance_nn{y:ℚ}(hx:0≤x)(hy:0≤y):
  0≤allowance x y:=by unfold allowance;positivity
theorem allowance_sum(ha:(∑i∈U₀,w i)≤1496)(hb:(∑i∈U₀,t i)≤1496):
  (∑i∈U₀,allowance (w i) (t i))≤964/1000*Census.scale:=by
 simp only[allowance,sum_add_distrib,←mul_sum,Census.scale]
 linarith only[ha,hb]
theorem direct_limit(q:Charged c ρ)(hh:ρ.H≤1500)(hj:ρ.J≤1500):
  debit ρ≤allowance ρ.H ρ.J:=by
 have hn:=q.degree
 have hi:0≤ρ.I:=mul_nonneg (mul_pos (by norm_num) Dual.B_pos).le (sub_nonneg.mpr q.front)
 have hr:0≤ρ.R:=mul_nonneg (mul_pos (by norm_num) Dual.A_pos).le (sub_nonneg.mpr q.reverseHalf)
 have hg:ρ.G≤3000:=by linarith only[hh,q.front]
 have hi':ρ.I≤4*Dual.B*1500:=
  mul_le_mul_of_nonneg_left (by linarith only[hh,hn]) (mul_pos (by norm_num) Dual.B_pos).le
 have hr':ρ.R≤4*Dual.A*1500:=
  mul_le_mul_of_nonneg_left (by linarith only[hj,hn]) (mul_pos (by norm_num) Dual.A_pos).le
 have hx:=mul_le_mul_of_nonneg_right hg hn
 have hy:=mul_le_mul_of_nonneg_right hi' hi
 have hz:=mul_le_mul_of_nonneg_right hr' hr
  -- The same degree contributes to the quadratic term and decreases I.
 have hI:ρ.I=4*Dual.B*(ρ.H-ρ.G/2):=rfl
 have hJ:ρ.R≤4*Dual.A*ρ.J:=
  mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg hn (by norm_num))) (mul_pos (by norm_num) Dual.A_pos).le
 norm_num[debit,allowance,Link.c,Plane.a,θ,Census.p,Dual.A,Dual.B] at hx hy hz hI hJ ⊢
 linarith only[hx,hy,hz,hI,hJ,q.front,q.height,q.reverse,hn]
def ParentPrices(c:Phase)(D₁:Catalog)(E:ℚ)
  (g:Decoders)(w₀:K)(Γ:Finset K)(h:ℕ):Prop:=
 ∀{P axis ρ Γ'} {ι κ:Type} {I:Finset ι} {D:Finset κ} {sh:ι→ Sheet} {cv:κ→ Curve},
  Host c E P axis ρ g w₀ Γ Γ' h I D sh cv →
  ρ.N*Census.scale+debit ρ≤Γ'.card→Outcome c D₁ P ρ
end
end Iris71.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasConcave71 -/
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
omit [Infinite F] in
theorem LayerData.after(p:LayerData e lim D n R d)(he:0<v₀)
  (hl:j+1≤n)(h:ratio d (j+1)<v₀*ratio d j):
  ∀k,j≤k→k+1≤n→ ratio d (k+1)<v₀*ratio d k:=by
 intro k hk
 induction k,hk using Nat.le_induction with
 | base=>exact fun _=>h
 | succ k hk ih=>
  intro hk'
  have h₁:0<ratio d k:=div_pos (Nat.cast_pos.mpr (p.stage.positive _ (by omega)))
   (Nat.cast_pos.mpr (p.stage.positive 0 (Nat.zero_le _)))
  have h₂:0<ratio d (k+1):=div_pos (Nat.cast_pos.mpr (p.stage.positive _ (by omega)))
   (Nat.cast_pos.mpr (p.stage.positive 0 (Nat.zero_le _)))
  apply lt_of_mul_lt_mul_left _ h₁.le
  exact lt_of_le_of_lt (p.hodge k hk') (by
   linarith only[mul_lt_mul_of_pos_right (ih (by omega)) h₂])
omit [Infinite F] in
theorem LayerData.interpolate(p:LayerData e lim D n R d)(he:0≤v₀)(hv:v₀^n≤R)
  (i:ℕ)(hi:i≤n):v₀^i≤ratio d i:=by
 induction i with
 | zero=>rw[pow_zero,p.unit]
 | succ j ih=>
  by_contra! hc
  have he':0<v₀:=by
   rcases he.eq_or_lt with h|h
   · rw[←h,zero_pow (by omega:j+1≠0)] at hc
     exact False.elim (hc.not_ge (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
   exact h
  have hj:=ih (by omega)
  have ht:=p.after he' hi (lt_of_lt_of_le hc (by rw[pow_succ'];gcongr))
  have h:∀l,j+1≤l→l≤n→ ratio d l<v₀^l:=by
   intro l hl
   induction l,hl using Nat.le_induction with
   | base=>exact fun _=>hc
   | succ l hl ih=>
    intro hn
    rw[pow_succ']
    exact(ht l (by omega) hn).trans (mul_lt_mul_of_pos_left (ih (by omega)) he')
  exact(h n hi le_rfl).not_ge (hv.trans p.bound)
def dropScale(y:ℚ)(j:ℕ):=y^(4-j)
theorem Factors.drop(hy:0≤x):Factors 5 (dropScale x) (dropScale x):=
 ⟨by simp[dropScale],fun _ _=>pow_nonneg hy _,fun _ _=>pow_nonneg hy _⟩
theorem Balance.drop(ha:x₀<a)(hb:x₀≤b₀)
  (hq:∀j<5,l≤j→j<4→y (j+1)≤b₀):
  Balance 5 a x₀ y l (dropScale ((b₀-x₀)/(a-x₀))) (dropScale ((b₀-x₀)/(a-x₀))):=by
 refine⟨ha,?_,fun _ _ _ _=>le_rfl⟩
 intro j hj hl
 rcases (show j≤4 by omega).eq_or_lt with hh|hh
 · subst j
   simp[dropScale]
 rw[dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc,
  div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
 exact mul_le_mul_of_nonneg_left (sub_le_sub ((min_le_right _ _).trans (hq j hj hl hh)) le_rfl)
  (pow_nonneg (div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr ha).le) _)
end
/- AtlasLeak71 -/
section
def shortSeries(s:ℚ):=1+s+s^2+s^3+s^4
theorem shortSeries_bound(hx:0≤x)(hu:x≤1)
  (hv:0≤v₀)(hw:v₀≤1):
  (1-x*v₀)*((1-v₀)*shortSeries (x*v₀))≤1-v₀:=by
 rw[mul_left_comm]
 apply mul_le_of_le_one_right (sub_nonneg.mpr hw)
 rw[shortSeries,show(1-x*v₀)*(1+x*v₀+(x*v₀)^2+(x*v₀)^3+(x*v₀)^4)=1-(x*v₀)^5 by ring]
 exact sub_le_self _ (by positivity)
omit [Infinite F] in
theorem LayerData.leak(p:LayerData e lim D 5 R d)(hx:0≤x)(hu:x≤1)
  (hv:0≤v₀)(hw:v₀≤1)(hr:v₀^5≤R):
  (1-x*v₀)*stream (dropScale x) 5 (ratio d)≤1-v₀:=by
 have h:=p.interpolate hv hr
 have h₀:=sub_nonneg.mpr hu
 apply le_trans _ (shortSeries_bound hx hu hv hw)
 apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((mul_le_of_le_one_right hx hw).trans hu))
 norm_num[stream,dropScale,shortSeries,p.unit]
 have h₁:=h 1 Dp
 have h₂:=h 2 Dp
 have h₃:=h 3 Dp
 have h₄:=h 4 Dp
 have h₅:=h 5 Dp
 linarith only[mul_le_mul_of_nonneg_left h₁ h₀,
  mul_le_mul_of_nonneg_left h₂ (show 0≤x*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₃ (show 0≤x^2*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₄ (show 0≤x^3*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₅ (show 0≤x^4 by positivity)]
theorem leak_layer(H:Clocked N π D Λ)(ht:t≤N.T)
  (p:LayerData e lim (liftSystem F π (N.V t)) 5 R d)
  (he:(t:ℚ)/Λ=a)(hD:D=paddedBox e F lim)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀i∈U,Site N π D Λ (spaceMass 5 lim) 5 (L i) x₀ (q i) (k i) (low i))
  (hd:∀i∈U, ∀j<5,k i≤j→x₀≤low i (j+1))
  (hy:∀i∈U,low i 5≤a)
  (hq:∀i∈U, ∀j<5,k i≤j→j<4→low i (j+1)≤b₀)
  (ha:x₀≤b₀)(hb:b₀<a)
  (hv:0≤v₀)(hw:v₀≤1)(hr:v₀^5≤R):
  (1-(b₀-x₀)/(a-x₀)*v₀)*(∑i∈U,rise a x₀ (low i) (q i) (k i) 5)≤1-v₀:=by
 subst D
 have hp:=sub_pos.mpr (ha.trans_lt hb)
 have hu:=div_nonneg (sub_nonneg.mpr ha) hp.le
 have hl:(b₀-x₀)/(a-x₀)≤1:=(div_le_one hp).mpr (sub_le_sub hb.le le_rfl)
 have heq:d 0=spaceMass 5 lim:=p.volume
 have hc:=H.sum (z:=fun _=>x₀) (q:=q) (k:=k) (low:=low) ht p.stage he hn
  (by rw[heq];exact hh) hd hy (Factors.drop hu)
  (fun i hi=>Balance.drop (ha.trans_lt hb) ha (hq i hi))
 exact(mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl))).trans (p.leak hu hl hv hw hr)
end
end Atlas71.Multi
end
/- AtlasFifth71 -/
noncomputable section
namespace Atlas71.Multi
open Finset Iris71 Iris71.Certificate
open scoped Classical
variable{μ z x:ℚ}{rows:Layers μ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
def lowerFifth:ℕ→ℕ:=entry 14 0x9c3a70c9c2a7089c1a7049c0a7009bfa6fc9bea6f89bda6f49bca6f09bba6ec9baa6e89b9a6e49b8a6e09b7a6dc9b6a6d89b5a6d49b4a6d09b3a6cc9b2a6c89b1a6c49b0a6c09afa6bc9aea6b89ada6b49aca6b09aba6ac9aaa6a89a9a6a49a8a6a09a7a69c9a6a6979a566939a4668f9a3668b9a266879a166839a0667f99f667b99e667699d267299c266e99b266a99a26669992662997e65d996e659995e655994e651993e64d992a648991a644990a64098fa63c98e663798d663398c662f98b662a98a26269892622988261e986e619985e615984e611983a60c982a608981a60498065ff97f65fb97e65f797d25f297c25ee97b25e9979e5e5978e5e1977a5dc976a5d897565d397465cf97365ca97225c697125c196fe5bd96ee5b896da5b496ca5af96b65ab96a65a696925a2968259d966e599965e594964a590963658b96265879612582960257d95ee57995da57495ca56f95b656b95a65669592562957e55d956e558955a554954654f953654a9522545950e54194fa53c94ea53794d653394c252e94ae529949e524948a51f947651b9462516944e511943e50c942a507941650394024fe93ee4f993da4f493ca4ef93b64ea93a24e5938e4e0937a4db93664d793524d2933e4cd932a4c893164c393024be92ee4b992da4b492c64af92b24aa929e4a5928a4a0927649b9262495924e490923a48b9226486921248191fa47c91e647791d247291be46c91aa4679196462918245d916a4589156452914244d912e4489116443910243e90ee43890da43390c242e90ae428909a423908241e906e418905a413904240e902e408901640390023fd8fee3f88fd63f28fc23ed8faa3e88f963e28f7e3dd8f6a3d78f523d28f3e3cc8f263c78f123c18efa3bb8ee63b68ece3b08eb63ab8ea23a58e8a39f8e7239a8e5e3948e4638e8e2e3898e1a3838e0237d8dea3778dd63728dbe36c8da63668d8e3608d7635b8d623558d4a34f8d323498d1a3438d0233d8cea3378cd23318cba32b8ca63268c8e3208c7631a8c5e3148c4630e8c2e3088c163018bfa2fb8be22f58bca2ef8bb22e98b9a2e38b822dd8b6a2d78b522d18b362ca8b1e2c48b062be8aee2b88ad22b18aba2ab8aa22a58a8a29e8a6e2988a562928a3e28b8a222858a0a27f89ee27889d627289ba26b89a2265898625e896e2588952251893a24b891e244890623d88ea23788ce23088b6229889a223887e21c8866215884a20f882e208881220187fa1fa87de1f387c21ed87a61e6878a1df876e1d887521d187361ca871a1c386fe1bc86e21b586c61ae86aa1a7868e1a086721998656191863a18a861e18385fe17c85e217585c616d85aa166858a15f856e15785521508532149851614184f613a84da13284ba12b849e123847e11c8462114844210c842610584060fd83e60f583ca0ee83aa0e6838a0de836a0d6834a0cf832e0c7830e0bf82ee0b782ce0af82ae0a7828e09f826e097824e08f822e087820e07f81ea07681ca06e81aa066818a05e8166055814604d8126045810203c80e203480c202b809e023807e01a805a012803600980160007ff1ff87fcdfef7fadfe67f89fdd7f65fd57f41fcc7f1dfc37ef9fba7ed5fb17eb1fa87e8df9f7e69f967e45f8c7e21f837dfdf7a7dd5f717db1f677d8df5e7d65f557d41f4b7d19f427cf5f387ccdf2f7ca9f257c81f1b7c59f117c35f087c0defe7be5ef47bbdeea7b95ee07b6ded67b45ecc7b1dec27af5eb87acdead7aa1ea37a79e997a51e8e7a25e8479fde7979d1e6f79a5e64797de597951e4f7925e4478f9e3978d1e2e78a5e237879e18784de0d781de0277f1df777c5deb7799de07769dd4773ddc9770ddbd76dddb276b1da67681d9a7651d8e7621d8275f1d7675c1d6a7591d5e7561d527531d4574fdd3974cdd2c7499d207465d137435d067401cf973cdced7399cdf7365cd27331cc572f9cb872c5caa7291c9d7259c8f7221c8271edc7471b5c66717dc587145c4a710dc3b70d1c2d7099c1f705dc107025c016fe9bf26fadbe36f71bd46f35bc56ef5bb66eb9ba66e79b976e3db876dfdb776dbdb676d7db576d39b466cf9b366cb5b256c75b146c31b036bedaf26ba9ae16b61acf6b19abe6ad5aac6a8da9a6a45a8769f9a7569b1a626965a4f6919a3c68cda29687da166831a0267e19ee67919da673d9c566ed9b0669999b664598665ed970659995b654194464e592e648d917643190063d18e963758d163158b962b18a0625188761ed86e6185854611d83a60b581f60498045fdd7e95f6d7cd5ef97b05e897935e117755d997575d1d7385ca17185c216f85b9d6d75b196b55a916925a0566f597564b58e162558495ff57ad5d857115af566958555c155a551152e545d50053a14d052e149f521946c5145436506d3ff4f893c44e993884da13474c993044b812bc4a5d270492121f47d11c7466116844d5100432108e413d00d3f18f7a3c9cecd39a4df935e4ce230a8b37270c000
def rootFifth(j:ℕ):=(lowerFifth j:ℚ)/10000
theorem lower_ok:allN 1024 (fun j=>decide
  (lowerFifth j^5*1024≤10000^5*j∧lowerFifth j≤10000))=true:=by decide+kernel
theorem lower_sum:8526957≤ sumN 1024 lowerFifth:=by decide+kernel
theorem root_lower(j:ℕ)(hj:j<1024):(rootFifth j)^5≤ strip 1024 j∧rootFifth j≤1:=by
 have h:=of_decide_eq_true (allN_eq.mp lower_ok _ hj)
 rw[rootFifth,div_pow,strip]
 constructor
 · rw[div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm (j:ℚ)]
   exact_mod_cast h.1
 rw[div_le_one (by norm_num)]
 exact_mod_cast h.2
theorem add_divs(f:ℕ→ℚ)(x:ℚ):
  (∑j∈range 1024,f j/x)=(∑j∈range 1024,f j)/x:=by
 simp only[div_eq_mul_inv,sum_mul]
theorem root_total: ∑j∈range 1024,(1-rootFifth j)≤1024*(1673/10000:ℚ):=by
 have hh:(8526957:ℚ)≤ ∑j∈range 1024,(lowerFifth j:ℚ):=by
  have h:=lower_sum
  rw[sumN_eq] at h
  exact_mod_cast h
 simp only[sum_sub_distrib,rootFifth,add_divs,sum_const,card_range,nsmul_eq_mul]
 push_cast
 linarith only[hh]
theorem fifth_integral{y:ℚ}(hz:0≤z)(hx:0≤x)(hy:0≤y)
  (h:∀i<rows.n,z<rows.level i→ ∀v:ℚ,0≤v→v≤1→v^5<rows.R i →
   (rows.level i-z)*x≤(1-v)*y):(μ-z)*x≤1673/10000*y:=by
 rcases hx.eq_or_lt with h₀|h₀
 · rw[←h₀,mul_zero];positivity
 let width:=fun j=>z+(1-rootFifth j)*y/x
 have hh:∀j<1024,rows.Width (strip 1024 j) (width j):=by
  intro j hj
  have hv:=root_lower j hj
  have hp:=div_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) hy) hx
  refine⟨add_nonneg hz hp,?_⟩
  intro i hi hR
  rcases le_or_gt (rows.level i) z with he|he
  · exact he.trans (le_add_of_nonneg_right hp)
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ h₀).mpr (h i hi he _ (by unfold rootFifth;positivity)
   hv.2 (hv.1.trans_lt hR)))
 have he:=rows.integrate (by decide:0<1024) hh
 simp only[width,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_divs] at he
 push_cast at he
 have hh':=(le_div_iff₀ h₀).mp (sub_le_iff_le_add'.mpr he)
 rw[←sum_mul] at hh'
 linarith only[hh',mul_le_mul_of_nonneg_right root_total hy]
end Atlas71.Multi
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- AtlasFifthTotal71 -/
section
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
theorem Focus.fifth(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) x₀ (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→x₀≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:x₀≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hg:∀a>b₀, ∀i∈U,(a-x₀)*ℓ i≤rise a x₀ (y₀ i a) (q i) (k i) 5):
  (μ-b₀) * ∑i∈U,ℓ i≤1673/10000*max 0 (1-(b₀-x₀)*∑i∈U,ℓ i):=by
 apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=leak_layer h.clock ht hs he rfl hn (hh _ h₀) (hd _ h₀) (hy _ h₀)
  (hq _ h₀) ha h₀ hv hw hr.le
 have h₁:=sub_pos.mpr (ha.trans_lt h₀)
 have hq₀:=div_nonneg (sub_nonneg.mpr ha) h₁.le
 have hq₁:=(div_le_one h₁).mpr (sub_le_sub h₀.le (le_refl x₀))
 have h₂:=sub_nonneg.mpr ((mul_le_of_le_one_right hq₀ hw).trans hq₁)
 have hc:=(mul_le_mul_of_nonneg_left (sum_le_sum (hg _ h₀)) h₂).trans hp
 rw[←mul_sum,←mul_assoc] at hc
 have heq:(1-(b₀-x₀)/(rows.level i-x₀)*v)*(rows.level i-x₀) =
   rows.level i-x₀-(b₀-x₀)*v:=by
  rw[sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ h₁.ne']
 rw[heq] at hc
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
 linarith only[hc]
end Atlas71.Multi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R
/- AtlasLate71 -/
section
def house:ℚ:=20*Dual.A*Dual.B*Dual.V
def area5(P:Ideal R)(d:ℕ):=deg P wideBox/88024^d
def normal5(b₁ G C d:ℕ):=C^b₁*G^(5-d-b₁)
def fiveCost(b₁:ℕ)(E:ℚ)(P:Ideal R)(d:ℕ):=
 area5 P d/(house*E^(5-d-b₁))
theorem house_pos:0<house:=by norm_num[house,Dual.A,Dual.B,Dual.V]
theorem area5_nn(P:Ideal R)(d:ℕ):0≤area5 P d:=
 div_nonneg (deg_nonneg (padded_good ..) _) (by positivity)
theorem fiveCost_nn(he:0<E):0≤fiveCost b₁ E P d:=
 div_nonneg (area5_nn ..) (mul_pos house_pos (pow_pos he _)).le
theorem house_eq:(spaceMass 5 limits:ℚ)=house*88024^5:=by
 norm_num[spaceMass,Nat.factorial,Fin.prod_univ_two,house,Dual.A,Dual.B,Dual.V,limits]
theorem five_mass(hs:ScaleEq G C E)(hd:d+b₁≤5):
  fiveCost b₁ E P d*(spaceMass 5 limits:ℚ)/(unitC C)^(5-d)*normal5 b₁ G C d =
   deg P wideBox:=by
 rw[fiveCost,area5,normal5,house_eq,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio,mul_pow,mul_pow]
 have hc:=hs.pos
 have he:=hs.large
 have hm:=house_pos
 have he₁:(C:ℚ)^(5-d)=C^b₁*C^(5-d-b₁):=
  by rw[←pow_add,show b₁+(5-d-b₁)=5-d by omega]
 have he₂:(88024:ℚ)^5=88024^d*88024^(5-d):=
  by rw[←pow_add,show d+(5-d)=5 by omega]
 rw[he₁,he₂]
 field_simp
def stair(τ a:ℚ):ℕ→ℚ
| 1=>lastAt
| 2=>start
| 3=>τ
| 4=>minCut
| _=>a
def markAt:ℕ→ℚ
| 0=>0
| 1=>lastAt
| _=>start
structure Late(N:Net Ω (Fin 5)) (C:ℕ) (P:Ideal R) (d:ℕ) (τ:ℚ):Prop where
 prime:P.IsPrime
 dimP:dim P=d
 lower:middle≤τ
 upper:τ≤ minCut
 top:age N C P≤ markAt d
 above:∀J:Ideal R,J.IsPrime→J<P→dim J<5→stair τ 0 (dim J)≤age N C J
theorem Late.site(hl:Late N C P d τ)(hs:ScaleEq G C E)(hd:d+b₁≤5)
  (hq:Nonempty (Probe N whole P 5 (normal5 b₁ G C d)))(a:ℚ):
  Site N whole wideBox (unitC C) (spaceMass 5 limits) 5 P (markAt d) (fiveCost b₁ E P d) d
   (stair τ a):=by
 refine⟨hl.dimP,fiveCost_nn hs.large,⟨_,hq,(five_mass hs hd).le⟩,hl.top,?_⟩
 intro J hj hJ hu
 have hv:=hl.above J hj hJ hu
 have hd':=dim_strict hj hJ hl.prime.ne_top
 have hv':1≤dim J:=by omega
 change stair τ a (dim J)≤age N C J
 have he:stair τ a (dim J)=stair τ 0 (dim J):=by interval_cases he:dim J<;>rfl
 rw[he];exact hv
theorem Late.raw(hl:Late N C P d τ)(q:Weigh N G C)(hd:d≤5):
  Nonempty (Probe N whole P 5 (normal5 0 G C d)):=by
 letI:=hl.prime.comap whole
 refine get_probe (u:=univ) (restriction_id ..) hl.prime q.valid (solves_all _ _) (fun i _=>q.high i)
  (by change dim P≤_;simp[hl.dimP,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
 change normalProduct N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
 simp[normalProduct,hl.dimP,normal5]
theorem Late.both(hl:Late N C P d τ)(q:Weigh N G C)(hd:d≤3)
  (ht:TwoLight P):Nonempty (Probe N whole P 5 (normal5 2 G C d)):=by
 obtain⟨Q,_⟩:=q.two (restriction_id ..) hl.prime ht (hl.dimP.le.trans hd) (n:=5) (r:=0) rfl rfl
 change Probe N whole P 5 (C*C*G^(3-dim P)) at Q
 rw[normal5,pow_two,show 5-d-2=3-d by omega,←hl.dimP]
 exact⟨Q⟩
end
/- AtlasNormalFive71 -/
section
theorem scale_prod(q:Weigh N G C):normalProduct N.w ∅ = G^3*C*C:=by
 have h₀:N.w 0=G:=q.jet 0
 have h₁:N.w 1=G:=q.jet 1
 have h₂:N.w 2=G:=q.jet 2
 simp[normalProduct,Fin.prod_univ_succ,h₀,h₁,h₂,q.first,q.second]
 ring
theorem scale_one(q:Weigh N G C)(i:Fin 5):
  normalProduct N.w {i}≤normal5 1 G C 1:=by
 have he:=exp_erase N.w (show i∈({i}:Finset (Fin 5)) by simp)
 rw[erase_singleton,scale_prod q] at he
 apply le_of_mul_le_mul_right _ q.pos
 apply(Nat.mul_le_mul_left _ (q.low i)).trans
 rw[←he,normal5,show 5-1-1=3 by decide,pow_one]
 exact le_of_eq (by ring)
theorem Late.threeJets(hl:Late N C P 1 τ)(q:Weigh N G C):
  Nonempty (Probe N whole P 5 (normal5 1 G C 1)):=by
 let:=hl.prime.comap whole
 obtain⟨v,hv,hsize,_⟩:=Solves.complete p7000
  (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _=>q.high i)
  (by rw[ker_geomPoint];change dim P≤_;simp[hl.dimP])
 rw[ker_geomPoint] at hsize
 have hh:v.card=1:=hsize.trans hl.dimP
 obtain⟨i,he⟩:=card_eq_one.mp hh
 refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _=>q.high i) hsize.ge
  (r:=0) rfl (Fintype.card_fin _) ?_
 rw[hsize,Nat.sub_self,pow_zero,mul_one,he]
 exact scale_one q i
end
/- AtlasLadder71 -/
section
def width5(d:ℕ)(τ:ℚ):=
 match d with
 | 0=>lastAt*start*τ*minCut
 | 1=>(start-lastAt)*(τ-lastAt)*(minCut-lastAt)
 | _=>(τ-start)*(minCut-start)
theorem lastAt_pos:0<lastAt:=by norm_num[lastAt]
theorem last_lt:lastAt<start:=by norm_num[lastAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minCut_pos:0< minCut:=
 lastAt_pos.trans (last_lt.trans (start_lt.trans (middle_lt.trans stop_lt)))
theorem width5_pos(ht:middle≤τ)(d:ℕ):0<width5 d τ:=by
 have h₁:=lastAt_pos
 have h₂:=h₁.trans last_lt
 have h₃:=h₂.trans (start_lt.trans_le ht)
 have h₄:=minCut_pos
 have hv:=sub_pos.mpr last_lt
 have hw:=sub_pos.mpr (last_lt.trans (start_lt.trans_le ht))
 have hx:=sub_pos.mpr (last_lt.trans (start_lt.trans (middle_lt.trans stop_lt)))
 have hy:=sub_pos.mpr (start_lt.trans_le ht)
 have hz:=sub_pos.mpr (start_lt.trans (middle_lt.trans stop_lt))
 unfold width5;split<;>positivity
theorem mark_le(hd:d≤2):markAt d≤ minCut:=by
 have h₀:=minCut_pos.le
 have h₁:=(start_lt.trans (middle_lt.trans stop_lt)).le
 have h₂:=last_lt.le.trans h₁
 interval_cases d<;>assumption
theorem reach(hd:d≤2)(ht:middle≤τ)(ha:minCut<a)
  (j:ℕ)(hj:j<5)(hl:d≤j):markAt d≤ stair τ a (j+1):=by
 have h₀:=lastAt_pos.le
 have h₁:=last_lt.le
 have h₂:=start_lt.le.trans ht
 have h₃:=start_lt.le.trans (middle_lt.le.trans stop_lt.le)
 have h₄:=ha.le
 interval_cases d<;>interval_cases j<;>simp[markAt,stair]<;>linarith
theorem under(ht:τ≤ minCut)(j:ℕ)(hj:j<4):stair τ a (j+1)≤ minCut:=by
 have h₁:=(start_lt.trans (middle_lt.trans stop_lt)).le
 have h₂:=last_lt.le.trans h₁
 interval_cases j<;>first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem stair_eq(hd:d≤2)(ht:τ≤ minCut)(ha:minCut<a)(x:ℚ):
  (a-markAt d)*(x*width5 d τ)=rise a (markAt d) (stair τ a) x d 5:=by
 have h₁:=(start_lt.trans (middle_lt.trans stop_lt)).le.trans ha.le
 have h₂:=last_lt.le.trans h₁
 interval_cases d <;>
  simp[width5,markAt,stair,rise,min_eq_right h₁,min_eq_right h₂,
   min_eq_right (ht.trans ha.le),min_eq_right ha.le]<;>ring
end
/- AtlasLateSum71 -/
section
theorem Survey.late_sum(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hd:d≤2)(hb:d+b₁≤5)(hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,Late N C (M i) d (t i))
  (hp:∀i∈U₀,Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))):
  (∑i∈U₀,area5 (M i) d*width5 d (t i))≤2310/1000*(house*E^(5-d-b₁)):=by
 have hh (i) (hi:i∈U₀):=mul_nonneg (fiveCost_nn (b₁:=b₁) (d:=d) (P:=M i) ss.scale.large)
  (width5_pos (hl i hi).lower d).le
 have hk:=ss.five.fifth (L:=M) (U:=U₀) (b₀:=minCut) (x₀:=markAt d)
  (q:=fun i=>fiveCost b₁ E (M i) d) (k:=fun _=>d) (y₀:=fun i=>stair (t i))
  (ℓ:=fun i=>fiveCost b₁ E (M i) d*width5 d (t i))
  (by
   intro i hi j hj h
   exact hn hi hj (prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
    (by rw[(hl i hi).dimP,(hl j hj).dimP])))
  (fun a _ i hi=>(hl i hi).site ss.scale hb (hp i hi) a)
  (fun _ ha i hi=>reach hd (hl i hi).lower ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ i hi j _ _=>under (hl i hi).upper j)
  (mark_le hd) minCut_pos.le hh
  (fun _ ha i hi=>(stair_eq hd (hl i hi).upper ha _).le)
 have hu:=(mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
  (sum_nonneg hh)).trans hk
 have hu':(∑i∈U₀,fiveCost b₁ E (M i) d*width5 d (t i))≤2310/1000:=by
  have he:val 12238600-minCut=6290140/100000000:=by
   norm_num[minCut,start,Dual.val,Dual.unit,Certificate.rat]
  have hx:5698460/100000000≤ minCut-markAt d:=by
   interval_cases d<;>norm_num[markAt,minCut,start,lastAt,Dual.val,Dual.unit,Certificate.rat]
  rw[he] at hu
  rcases max_choice (0:ℚ) (1-(minCut-markAt d)*∑i∈U₀,fiveCost b₁ E (M i) d*width5 d (t i)) with h|h <;>
   rw[h] at hu<;>linarith only[hu,mul_le_mul_of_nonneg_right hx (sum_nonneg hh)]
 simp only[fiveCost,div_mul_eq_mul_div,←sum_div] at hu'
 exact(div_le_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mp hu'
theorem Survey.late_flat(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hd:d≤2)(hb:d+b₁≤5)(hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,Late N C (M i) d middle)
  (hp:∀i∈U₀,Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))):
  (∑i∈U₀,area5 (M i) d)≤2310/1000*(house*Dual.E₁^(5-d-b₁))/width5 d middle:=by
 have h:=ss.late_sum (t:=fun _=>middle) sd hd hb hn hl hp
 rw[←sum_mul] at h
 apply(le_div_iff₀ (width5_pos le_rfl d)).mpr
 exact h.trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le)
  (by norm_num))
end
/- AtlasLabel71 -/
section
open Algebra
open MvPolynomial (aeval)
variable{v v':K}
def stamp(g:Decoders)(w v:K):Ideal R:=RingHom.ker (aeval (R:=Ω) (point g w v))
theorem stamp_prime(g:Decoders)(w v:K):(stamp g w v).IsPrime:=RingHom.ker_isPrime _
theorem stamp_dim(g:Decoders)(w v:K):dim (stamp g w v)=0:=by
 let φ:=(aeval (R:=Ω) (point g w v):R →ₐ[Ω] Ω)
 let J:=RingHom.ker φ
 let f:=Ideal.Quotient.liftₐ J φ (fun _ h=>h)
 have hg:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
 have he:=trdeg_le_of_injective f hg
 rw[quotient_dimension (RingHom.ker_isPrime φ),show trdeg Ω Ω=0 from trdeg_eq_zero] at he
 exact Nat.eq_zero_of_le_zero (show dim J≤0 by exact_mod_cast he)
def shiftCoord(i:Fin 5)(x:Fin 5→Ω):=MvPolynomial.X i-MvPolynomial.C (x i)
theorem shiftCoord_in(x:Fin 5→Ω)(i:Fin 5):
  shiftCoord i x∈RingHom.ker (aeval (R:=Ω) x):=by
 simp[RingHom.mem_ker,shiftCoord]
theorem stamp_inj(g:Decoders)(w:K):Function.Injective (stamp g w):=by
 intro v v' he
 have hv:shiftCoord 3 (point g w v)∈stamp g w v':=by rw[←he];exact shiftCoord_in _ _
 apply seed_injective g w
 simp only[stamp,RingHom.mem_ker,shiftCoord,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
  Algebra.algebraMap_self_apply,sub_eq_zero] at hv
 exact hv.symm
theorem stamp_light(g:Decoders)(w v:K):TwoLight (stamp g w v):=by
 refine⟨_,shiftCoord_in (point g w v) 3,_,shiftCoord_in (point g w v) 4,?_⟩
 norm_num[stamp,shiftCoord,RingHom.mem_ker,MvPolynomial.pderiv_X_of_ne]
theorem wide_ge(hp:P.IsPrime):1≤deg P wideBox:=by
 have hh:0<deg P wideBox:=deg_positive hp.ne_top (padded_good ..) (padded_ample slots Ω limits)
 unfold deg mixed at hh ⊢
 have hcast:(0:ℤ)<symbol P (List.replicate (dim P) wideBox):=by exact_mod_cast hh
 exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) wideBox) by omega)
theorem Survey.points(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hl:∀v∈Γ,Late N C (stamp g w₀ v) 0 middle):
  (Γ.card:ℚ)≤5802/1000*Census.scale:=by
 have hh:=ss.late_flat (M:=stamp g w₀) (d:=0) (b₁:=2) sd Dp Dp
  (stamp_inj g w₀).injOn hl (fun v hv=>(hl v hv).both ss.weights Dp (stamp_light ..))
 calc
  (Γ.card:ℚ)= ∑_∈Γ,(1:ℚ):=by simp
  _≤ ∑v∈Γ,area5 (stamp g w₀ v) 0:=sum_le_sum fun i _=>by simpa[area5] using wide_ge (stamp_prime g w₀ i)
  _≤_:=hh.trans (by norm_num[width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,
   lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale])
end
/- AtlasCurveFee71 -/
section
theorem Late.of_child(hp:Child P k)
  (ht:Later N C P k start (val p.gap) Dual.gap (τ-start))
  (sd:Schedule p c E)(hn:middle≤τ)(hm:τ≤ stopAt):
  Late N C P (k+1) τ:=by
 refine⟨hp.prime,hp.size,hn,hm.trans stop_lt.le,?_,?_⟩
 · have hh:=ht.1
   have hk:=hp.small
   interval_cases k
   · have he:baseTime start Dual.gap 0=markAt 1:=by
      norm_num[baseTime,start,Dual.gap,markAt,lastAt,Dual.val,Dual.unit,Certificate.rat]
     exact hh.trans he.le
   exact hh
 intro J hj hJ hd
 have hd':=dim_strict hj hJ hp.prime.ne_top
 rw[hp.size] at hd'
 have he:2≤dim J:=by omega
 interval_cases hj':dim J
 · exact ht.2.2.2 _ hj hJ hj'
 · apply le_trans _ (ht.2.2.1 _ hj hJ hj')
   change τ≤ start+(τ-start);linarith
 exact(add_le_add_right sd.first start).trans (ht.2.1 _ hj hJ hj')
theorem area5_line(hp:dim P=1):
  area5 P 1=lineH P+Dual.A*lineN P+Dual.B*lineR P:=by
 have h₀:ProperList ([]:List System):=by simp[ProperList]
 rw[area5,deg,hp,List.replicate_succ,List.replicate_zero,full_face,
  mixed_plus h₀ hp.le (jet_good.mul (S_good.pow _)) T_good,
  mixed_plus h₀ hp.le jet_good S_good]
 unfold lineH lineN lineR Dual.A Dual.B
 push_cast;ring
theorem curve_debit(hp:dim P=1)(hn:middle≤τ):
  curveLoss P τ≤600000000/(minCut-lastAt)*(area5 P 1*width5 1 τ):=by
 have h₁:0≤lineN P:=lineN_nn hp.le
 have h₂:0≤lineR P:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hp.le
 have he:=timeL_lo hn
 have hu:=mul_le_mul_of_nonneg_right he h₁
 have hv:=mul_le_mul_of_nonneg_right he h₂
 unfold curveLoss Census.error
 rw[area5_line hp]
 change _≤_*(_*((start-lastAt)*timeL τ*(minCut-lastAt)))
 norm_num[minCut,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.A,Dual.B] at *
 linarith only[hu,hv,h₁,h₂]
theorem Survey.line_total(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,Late N C (M i) 1 (t i))
  (hp:∀i∈U₀,TwoLight (M i)):
  (∑i∈U₀,curveLoss (M i) (t i))≤2048/1000*Census.scale:=by
 have h:=ss.late_sum (d:=1) (b₁:=2) sd Dp Dp hn hl
  (fun i hi=>(hl i hi).both ss.weights Dp (hp i hi))
 have hh:=h.trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le)
  (by norm_num))
 apply(sum_le_sum (s:=U₀) (fun i hi=>curve_debit (hl i hi).dimP (hl i hi).lower)).trans
 rw[←mul_sum]
 have he:=last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
 exact(mul_le_mul_of_nonneg_left hh (div_nonneg (by norm_num) (sub_pos.mpr he).le)).trans
  (by norm_num[house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,lastAt,start,
    Dual.val,Dual.unit,Certificate.rat,Census.scale])
end
/- AtlasSurfaceFee71 -/
section
theorem surface_debit(he:0<E)(hl:E≤Dual.E₁)(hp:Surface P)(hn:middle≤τ):
  surfaceLoss P≤50000000000*secondPane.payment E Dual.gap (τ-start) P 1:=by
 change surfaceN P+800000*surfaceJ P≤50000000000*((τ-start)*
  ((surfaceJ P+Dual.A*surfaceN P)/(4*Dual.A*Dual.V*E)))
 rw[←mul_div_assoc,←mul_div_assoc]
 have h₀:=Dual.A_pos
 have h₁:=Dual.V_pos
 have h₂:=surfaceN_nn hp.size.le
 have h₃:=surfaceJ_nn hp.size.le
 apply(le_div_iff₀ (by positivity)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left hl (show 0≤4*Dual.A*Dual.V by positivity)) (by positivity))
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (step_size hn)
  (add_nonneg h₃ (mul_nonneg h₀.le h₂))) (by norm_num))
 norm_num[Dual.A,Dual.V,Dual.E₁]
 linarith only[h₂,h₃]
theorem Survey.surface_total(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Surface (M i))
  (hl:∀i∈U₀,Later N C (M i) 1 start (val p.gap) Dual.gap (t i-start))
  (ho:∀i∈U₀,middle≤t i)(hm:∀i∈U₀,t i≤ stopAt):
  (∑i∈U₀,surfaceLoss (M i))≤3/1000*Census.scale:=by
 have h:=secondPane.pressure (d₀:=fun _=>1) (t:=fun i=>t i-start)
  (M:=M) (z:=start) (U₀:=U₀) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le ss.right
  (by
   intro i hi j hj he
   exact hn hi hj (prime_eq_of_dim (hp i hi).prime (hp j hj).prime.ne_top he
    (by rw[(hp i hi).size,(hp j hj).size])))
  (fun i hi=>Or.inr ⟨rfl,hp i hi⟩) hl
  (fun i hi=>le_trans (by norm_num) (step_size (ho i hi))) (fun i hi=>sd.upper (hm i hi))
 apply(sum_le_sum (s:=U₀) (fun i hi=>surface_debit ss.scale.large sd.high (hp i hi) (ho i hi))).trans
 rw[←mul_sum]
 exact(mul_le_mul_of_nonneg_left (sd.cap h) (by norm_num)).trans (by norm_num[Census.scale])
theorem Survey.late_lines(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:Set.InjOn M U₀)(hl:∀i∈U₀,Late N C (M i) 1 middle):
  (∑i∈U₀,area5 (M i) 1)≤3394194809504:=
 (ss.late_flat (d:=1) (b₁:=1) sd Dp Dp hn hl
  (fun i hi=>(hl i hi).threeJets ss.weights)).trans (by
   norm_num[width5,lastAt,start,middle,minCut,Dual.val,Dual.unit,Certificate.rat,house,
    Dual.A,Dual.B,Dual.V,Dual.E₁])
theorem Survey.late_surfaces(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:Set.InjOn M U₀)(hl:∀i∈U₀,Late N C (M i) 2 middle):
  (∑i∈U₀,area5 (M i) 2)≤9800914346:=
 (ss.late_flat (d:=2) (b₁:=0) sd Dp Dp hn hl
  (fun i hi=>(hl i hi).raw ss.weights Dp)).trans (by
   norm_num[width5,lastAt,start,middle,minCut,Dual.val,Dual.unit,Certificate.rat,house,
    Dual.A,Dual.B,Dual.V,Dual.E₁])
end
end
section
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
/- AtlasGrove71 -/
section
def rankKid(J:Ideal R):=dim J-1
def sheetPart(I₀:Finset (Ideal R)):=I₀.filter fun J=>rankKid J=1
def curvePart(I₀:Finset (Ideal R)):=I₀.filter fun J=>rankKid J≠1
def kidPay(E τ:ℚ)(J:Ideal R):=
 firstPane.payment E Dual.gap (τ-start) J (rankKid J)
def kidLoss(τ:ℚ)(J:Ideal R):=
 if rankKid J=1 then surfaceLoss J else curveLoss J τ
def shOf(f:Ideal R→Finset K)(J:Ideal R):Sheet:=
 if q:dim J≤2 then surfaceSheet J q (f J).card else ⟨0,0,0,le_rfl,le_rfl,le_rfl⟩
def cvOf(f:Ideal R→Finset K)(τ:ℚ)(J:Ideal R):Curve:=
 if q:dim J≤1 then curveSheet J q τ (f J).card else ⟨0,0,le_rfl,le_rfl⟩
structure Terminals(N:Net Ω (Fin 5)) (C:ℕ) (p:Parameters)
  (g:Decoders)(w₀:K)(Γ:Finset K)(I₀:Finset (Ideal R))(f:Ideal R→Finset K)
  (t:Ideal R→ℚ):Prop where
 antichain:∀i∈I₀, ∀j∈I₀,i≤j→i=j
 child:∀i∈I₀,Child i (rankKid i)
 later:∀i∈I₀,Later N C i (rankKid i) start (val p.gap) Dual.gap (t i-start)
 high:∀i∈I₀,t i≤ stopAt
 low:∀i∈I₀,middle<t i
 samples:∀i∈I₀,On g w₀ i (f i)
 sub:∀i∈I₀,f i⊆Γ
variable{t₀:Ideal R→ℚ}
theorem Terminals.trim(q:Terminals N C p g w₀ Γ I₀ f t₀)(hs:J₀⊆I₀)
  {u:Ideal R→ℚ}(he:∀i∈J₀,t₀ i=u i):
  Terminals N C p g w₀ Γ J₀ f u:=by
 refine⟨fun i hi j hj=>q.antichain i (hs hi) j (hs hj),fun i hi=>q.child i (hs hi),?_,?_,?_,
  fun i hi=>q.samples i (hs hi),fun i hi=>q.sub i (hs hi)⟩
 · intro i hi;rw[←he i hi];exact q.later i (hs hi)
 · intro i hi;rw[←he i hi];exact q.high i (hs hi)
 intro i hi;rw[←he i hi];exact q.low i (hs hi)
theorem Terminals.top(q:Terminals N C p g w₀ Γ I₀ f t₀)(h:J∈sheetPart I₀):
  Surface J∧Later N C J 1 start (val p.gap) Dual.gap (t₀ J-start):=by
 obtain⟨hi,hh⟩:=mem_filter.mp h
 have ht:=q.later J hi
 have hc:=q.child J hi
 rw[hh] at hc ht
 exact⟨(hc.resolve_left (by omega)).2,ht⟩
theorem Terminals.bottom(q:Terminals N C p g w₀ Γ I₀ f t₀)(h:J∈curvePart I₀):
  Line J∧Later N C J 0 start (val p.gap) Dual.gap (t₀ J-start):=by
 obtain⟨hi,hh⟩:=mem_filter.mp h
 have ht:=q.later J hi
 have hc:=q.child J hi
 have he:=(hc.resolve_right (fun h=>hh h.1))
 rw[he.1] at ht
 exact⟨he.2,ht⟩
theorem Terminals.pay_nn(q:Terminals N C p g w₀ Γ I₀ f t₀)(he:0<E)(h:J∈I₀):
  0≤kidPay E (t₀ J) J:=
 firstPane.pay_nn he Dual.gap_pos.le (sub_nonneg.mpr (start_lt.trans (q.low J h)).le) (q.child J h)
theorem curveLoss_nn(hd:dim J=1)(hn:middle≤τ):0≤curveLoss J τ:=by
 have h₀:0≤timeL τ:=le_trans (by norm_num) (timeL_lo hn)
 have h₁:0≤lineR J:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hd.le
 have h₂:=lineN_nn hd.le
 have h₃:=lineH_nn hd.le
 unfold curveLoss Census.error
 positivity
theorem Terminals.loss_nn(q:Terminals N C p g w₀ Γ I₀ f t₀)(h:J∈I₀):
  0≤kidLoss (t₀ J) J:=by
 unfold kidLoss
 split
 next he=>exact surfaceLoss_nn (q.top (h:=mem_filter.mpr ⟨h,he⟩)).1.size.le
 next he=>exact curveLoss_nn (q.bottom (h:=mem_filter.mpr ⟨h,he⟩)).1.size (q.low J h).le
theorem Terminals.loss(q:Terminals N C p g w₀ Γ I₀ f t₀)
  (ss:Survey N G C E p tab)(sd:Schedule p c E):
  (∑i∈I₀,kidLoss (t₀ i) i)≤2051/1000*Census.scale:=by
 have hl:=ss.line_total (U₀:=curvePart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
  (fun i hi=>Late.of_child (k:=0) (.inl ⟨rfl,(q.bottom hi).1⟩) (q.bottom hi).2 sd
   (q.low i (mem_filter.mp hi).1).le (q.high i (mem_filter.mp hi).1))
  (fun i hi=>(q.bottom hi).1.light)
 have hs:=ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
  (fun i hi=>(q.top hi).1) (fun i hi=>(q.top hi).2)
  (fun i hi=>(q.low i (mem_filter.mp hi).1).le) (fun i hi=>q.high i (mem_filter.mp hi).1)
 rw[show(∑i∈I₀,kidLoss (t₀ i) i) =
  (∑i∈sheetPart I₀,surfaceLoss i) + ∑i∈curvePart I₀,curveLoss i (t₀ i) by
   simp only[sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
   exact sum_congr rfl (by intro i _;by_cases hi:rankKid i=1<;>simp[hi])]
 exact(add_le_add hs hl).trans (by norm_num[Census.scale])
theorem Terminals.pressure(q:Terminals N C p g w₀ Γ I₀ f t₀)
  (ss:Survey N G C E p tab)(sd:Schedule p c E):
  Pressure tab start (val p.gap) Dual.gap (∑i∈I₀,kidPay E (t₀ i) i):=
 firstPane.pressure (M:=id) (d₀:=rankKid) (t:=fun i=>t₀ i-start) ss.weights ss.scale
  ss.recipe.gap Dual.gap_pos.le ss.left q.antichain q.child q.later
  (fun i hi=>sub_nonneg.mpr (start_lt.trans (q.low i hi)).le)
  (fun i hi=>sd.upper (q.high i hi))
end
/- AtlasTerminalSum71 -/
section
theorem split_terminal(I:Finset (Ideal R))(F:Ideal R→ℚ):
  (∑i∈sheetPart I,F i)+(∑i∈curvePart I,F i)= ∑i∈I,F i:=
 sum_filter_add_sum_filter_not I (fun i=>rankKid i=1) F
theorem Terminals.pay(q:Terminals N C p g w₀ Γ I₀ f (fun _=>τ))(E:ℚ):
  ((∑J∈sheetPart I₀,(shOf f J).q E τ)+(∑J∈curvePart I₀,(cvOf f τ J).q E τ)) =
  ∑J∈I₀,kidPay E τ J:=by
 rw[←split_terminal I₀ (kidPay E τ)]
 congr 1
 · refine sum_congr rfl fun J h=> ?_
   rw[shOf,dite_eq_left (q.top h).1.size.le,kidPay,show rankKid J=1 from (mem_filter.mp h).2]
   change (τ-start)*(surfaceH J+Dual.B*surfaceN J)/(4*Dual.B*Dual.V*E) =
    (τ-start)*((surfaceH J+Dual.B*surfaceN J)/(4*Dual.B*Dual.V*E))
   rw[←mul_div_assoc]
 refine sum_congr rfl fun J h=> ?_
 have hp:=(q.bottom h).1.size
 rw[cvOf,dite_eq_left hp.le,kidPay,show rankKid J=0 by rw[rankKid,hp]]
 change timeL τ*Dual.gap*lineN J/(4*Dual.B*Dual.V*E*E) =
  (τ-start+Dual.gap)*Dual.gap*(lineN J/(4*Dual.B*Dual.V*E^2))
 rw[timeL_eq,←mul_div_assoc,pow_two,mul_assoc (4*Dual.B*Dual.V)]
theorem Terminals.counted(q:Terminals N C p g w₀ Γ I₀ f (fun _=>τ)):
  (∑J∈I₀,((f J).card:ℚ)) ≤
   ((∑J∈sheetPart I₀,(shOf f J).N)+(∑J∈curvePart I₀,(cvOf f τ J).N))*Census.scale +
   ∑J∈I₀,kidLoss τ J:=by
 rw[←split_terminal I₀ (kidLoss τ),←split_terminal I₀ (fun i=>((f i).card:ℚ)),add_mul,
  add_add_add_comm ( _*Census.scale),sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
 apply add_le_add<;>apply sum_le_sum
 · intro J h
   have hp:=(q.top h).1.size.le
   rw[shOf,dite_eq_left hp,kidLoss,ite_eq_left (show rankKid J=1 from (mem_filter.mp h).2)]
   exact sheet_count ..
 intro J h
 have hp:=(q.bottom h).1.size.le
 rw[cvOf,dite_eq_left hp,kidLoss,ite_eq_right (show rankKid J≠1 from (mem_filter.mp h).2)]
 exact curve_count ..
theorem Terminals.alloc(q:Terminals N C p g w₀ Γ I₀ f (fun _=>ρ.t))
  (ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)(ht:Tuning c h)
  (hQ:ρ.Q= ∑J∈I₀,kidPay E ρ.t J)
  (hx:middle<ρ.t→ρ.N=0 ∨
   ρ.N*Census.scale+(∑J∈I₀,kidLoss ρ.t J)≤ ∑J∈I₀,((f J).card:ℚ)):
  Allocation c E ρ (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f ρ.t):=by
 refine⟨?_,?_,?_,fun _=>((q.pay E).trans hQ.symm).le⟩
 · intro J h ha
   have hi:J∈I₀:=(mem_filter.mp h).1
   obtain⟨hs,hl⟩:=q.top h
   have hm:=q.high J hi
   obtain⟨hj,hz⟩:=ss.sizes sd hs hl hm ha.le
   rw[shOf,dite_eq_left hs.size.le]
   exact hs.cartesian (ss.reading sd hs hl hm ha) hj hz (q.samples J hi) pk ht (q.sub J hi) sd.price sd.high ha
 · intro J h ha
   have hi:J∈I₀:=(mem_filter.mp h).1
   obtain⟨hs,hl⟩:=q.bottom h
   rw[cvOf,dite_eq_left hs.size.le]
   exact ss.curve sd hs hl (q.high J hi) ha.le (q.samples J hi) pk ht (q.sub J hi)
 intro ha
 rcases hx ha with h₀|hb
 · rw[h₀]
   exact add_nonneg (sum_nonneg fun i _=>(shOf f i).samples)
    (sum_nonneg fun i _=>(cvOf f ρ.t i).samples)
 exact le_of_mul_le_mul_right (le_of_add_le_add_right (hb.trans q.counted)) Census.scale_pos
end
/- AtlasGather71 -/
section
variable{t₀:Ideal R→ℚ}
def activeTime(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R):=
 if P= ⊥ then stopAt else max start (age N C P)
def isAxis(P:Ideal R):Bool:=decide (dim (jetIdeal P)=3)
def ratedG(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else baseLens.bill E (isAxis P) P
def ratedH(l:Pane)(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else l.actual E (isAxis P) P
def directFee(E:ℚ)(P:Ideal R):=
 allowance (ratedH firstPane E P) (ratedH secondPane E P)
def retained(n loss:ℚ):=max 0 ((n-loss)/Census.scale)
def entryAt(P:Ideal R)(E τ:ℚ)(Γ':Finset K)(I₀:Finset (Ideal R)):Entry:=
 ⟨.base,τ,retained Γ'.card (directFee E P+∑i∈I₀,kidLoss τ i),
  ∑i∈I₀,kidPay E τ i,ratedG E P,ratedH firstPane E P,ratedH secondPane E P⟩
structure Gathering(N:Net Ω (Fin 5)) (C:ℕ) (p:Parameters) (g:Decoders) (w₀:K)
  (Γ:Finset K)(P:Ideal R)(τ:ℚ)(Γ':Finset K)
  (I₀:Finset (Ideal R))(f:Ideal R→Finset K):Prop where
 regular:P≠ ⊥ → Parent P (isAxis P)
 early:P≠ ⊥ → Early N C P start (val p.gap) τ
 age_eq:τ=activeTime N C P
 high:τ≤ stopAt
 ground:On g w₀ P Γ'
 sub:Γ'⊆Γ
 all:Terminals N C p g w₀ Γ I₀ f (fun _=>τ)
 through:∀i∈I₀,P≤ i
 covers:middle<τ→(Γ'.card:ℚ)≤ ∑i∈I₀,((f i).card:ℚ)
theorem Parent.axis_eq(hp:Parent P axis):isAxis P=axis:=by
 cases axis<;>simp[isAxis,hp.jets]
theorem Parent.not_bottom(hp:Parent P axis):P≠ ⊥ := by
 intro h
 have hx:=hp.size
 rw[h,dim_zero_ideal,Fintype.card_fin] at hx
 contradiction
theorem Pane.half(l:Pane)(hs:0<E)(hp:Parent P axis):
  baseLens.bill E axis P/2≤l.actual E axis P:=by
 change multiplier axis E*degreeG P/2≤ multiplier axis E*(degreeG P/2+l.I P/(4*l.β))
 rw[mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ (mult_pos hs _).le
 have hi:0≤l.I P:=div_nonneg
  (mixed_nonneg ((repeat_pair jet_good l.gu).cons jet_good) hp.size.le) (by norm_num)
 exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) l.β_pos).le)
theorem retained_le{x y:ℚ}(hx:0≤x)(hy:0≤y):
  retained x y*Census.scale≤x:=by
 apply(le_div_iff₀ Census.scale_pos).mp
 exact max_le (div_nonneg hx Census.scale_pos.le)
  (div_le_div_of_nonneg_right (sub_le_self _ hy) Census.scale_pos.le)
theorem retained_pos{x y:ℚ}(h:retained x y≠0):retained x y*Census.scale+y≤x:=by
 have he:0<retained x y:=lt_of_le_of_ne (le_max_left _ _) (Ne.symm h)
 have hp:0<(x-y)/Census.scale:=(lt_max_iff.mp he).resolve_left (lt_irrefl _)
 rw[retained,max_eq_right hp.le,div_mul_cancel₀ _ Census.scale_pos.ne',sub_add_cancel]
theorem retained_cover(x y:ℚ):x≤retained x y*Census.scale+y:=
 sub_le_iff_le_add.mp ((div_le_iff₀ Census.scale_pos).mp (le_max_right _ _))
end
end
end Iris71.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGatherBase71 -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
namespace Gathering
variable(q:Gathering N C p g w₀ Γ P τ Γ' I₀ f)
section
include q
theorem low:start≤τ:=by
 rw[q.age_eq,activeTime];split
 · exact start_lt.le.trans middle_lt.le
 exact le_max_left _ _
theorem reaches(hne:P≠ ⊥)(ha:middle<τ):τ≤age N C P:=by
 have he:=q.age_eq
 rw[activeTime,ite_eq_right hne] at he
 rcases max_choice start (age N C P) with hm|hm
 · exact(ha.not_ge ((he.trans hm).le.trans start_lt.le)).elim
 exact(he.trans hm).le
theorem side_nn(he:0<E)(l:Pane):0≤ratedH l E P:=by
 unfold ratedH;split
 · exact le_rfl
 next hn=>exact l.actual_nn he (q.regular hn)
theorem side_half(he:0<E)(l:Pane):ratedG E P/2≤ratedH l E P:=by
 unfold ratedG ratedH;split
 · norm_num
 next hn=>exact l.half he (q.regular hn)
theorem fee_nn(he:0<E):0≤directFee E P:=
 allowance_nn (q.side_nn he _) (q.side_nn he _)
theorem loss_nn:0≤ ∑i∈I₀,kidLoss τ i:=
 sum_nonneg fun i hi=>q.all.loss_nn hi
theorem take_le(he:0<E):(entryAt P E τ Γ' I₀).N*Census.scale≤Γ'.card:=
 retained_le (Nat.cast_nonneg _) (add_nonneg (q.fee_nn he) q.loss_nn)
theorem stated(he:0<E):Stated N C E (val p.gap) P (isAxis P) (entryAt P E τ Γ' I₀):=by
 refine⟨⟨q.low,q.high,le_max_left _ _,sum_nonneg (fun i hi=>q.all.pay_nn he hi),?_,
  q.side_nn he firstPane,q.side_nn he secondPane⟩,?_,q.regular,q.early,?_,?_,?_,q.side_half he firstPane,
  fun hn=>(hn rfl).elim,Or.inl rfl⟩
 · change 0≤ratedG E P;unfold ratedG;split
   · exact le_rfl
   next hn=>exact baseLens.nn he (q.regular hn)
 · intro hh;simp[entryAt,ratedG,ratedH,hh]
 · intro hh;exact ite_eq_right hh
 · intro hh;exact ite_eq_right hh
 intro hh;exact ite_eq_right hh
theorem active(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h):
  Allocation c E (entryAt P E τ Γ' I₀) (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ):=by
 refine Terminals.alloc (ρ:=entryAt P E τ Γ' I₀) q.all ss sd pk ht rfl ?_
 intro ha
 refine or_iff_not_imp_left.mpr fun h₀=>le_trans ?_ (q.covers ha)
 have hx:=retained_pos h₀
 exact(add_le_add (le_refl _) (le_add_of_nonneg_left (q.fee_nn ss.scale.large))).trans hx
end
/- AtlasGatherHost71 -/
section
include q
theorem inside(ss:Survey N G C E p tab)(sd:Schedule p c E)(hne:P≠ ⊥):
  val c.s*(entryAt P E τ Γ' I₀).Q≤(entryAt P E τ Γ' I₀).H:=by
 have hs:=q.stated ss.scale.large
 have hn:=hs.basic.charge
 obtain h₀|⟨i,hi⟩:=I₀.eq_empty_or_nonempty
 · rw[show(entryAt P E τ Γ' I₀).Q=0 by simp[entryAt,h₀],mul_zero]
   exact hs.basic.height
 have ha:=q.reaches hne (q.all.low i hi)
 have hu:=q.regular hne
 have hh:=firstPane.inside (z:=start) (r:=τ-start) (d₀:=rankKid) (M:=id) (U₀:=I₀)
  ss.weights ss.scale ss.recipe.gap.le Dual.gap_pos.le (sub_nonneg.mpr q.low)
  ss.left.clock hu (by linarith only[ha]) q.all.antichain q.all.child q.all.later q.through
 rw[hs.height hne]
 refine le_trans (mul_le_mul_of_nonneg_right sd.frame.side hn) ?_
 rw[mul_comm Dual.V,mul_comm]
 exact(le_div_iff₀ (mul_pos ss.scale.large Dual.V_pos)).mp hh
theorem charged(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (hne:P≠ ⊥):Charged c (entryAt P E τ Γ' I₀):=by
 have hs:=q.stated ss.scale.large
 refine⟨hs.basic,q.inside ss sd hne,hs.front,q.side_half ss.scale.large secondPane,?_⟩
 have hh:=(q.take_le ss.scale.large).trans (Nat.cast_le.mpr (card_le_card q.sub))
 obtain⟨_,_,_,_,_,_,_,_,hc,_⟩:=pk
 rw[←hc] at hh
 apply le_of_mul_le_mul_right _ Census.scale_pos
 exact hh.trans (by norm_num[Census.scale])
theorem host(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h)(hne:P≠ ⊥)(hg:Grades P (entryAt P E τ Γ' I₀)):
  Host c E P (isAxis P) (entryAt P E τ Γ' I₀) g w₀ Γ Γ' h
   (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ):=by
 have hs:=q.stated ss.scale.large
 refine⟨q.regular hne,pk,ht,sd.frame,sd.price,sd.high,q.ground,q.sub,q.take_le ss.scale.large,
  q.charged ss sd pk hne,hs.degree hne,hs.height hne,hs.reverse hne,hg,q.active ss sd pk ht,?_⟩
 intro i h ha
 have hi:i∈I₀:=(mem_filter.mp h).1
 obtain⟨hj,hl⟩:=q.all.top h
 refine⟨i,f i,hj,ss.panel sd hj hl q.high ha (q.all.samples _ hi) pk ht (q.all.sub _ hi),
  dite_eq_left hj.size.le,q.through i hi,?_⟩
 intro r hr
 rw[hs.degree hne]
 have he:start+r≤age N C P:=(by
  have he':r≤τ-start:=hr.2.2
  linarith only[he',q.reaches hne ha])
 exact ss.surfaceN_bound (q.regular hne) hj hr.2.1.le he hl.1 (q.through i hi)
end
/- AtlasGatherResult71 -/
section
include q
theorem certify(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h)(hd:Designed p)(hc:Invoice p.G P (entryAt P E τ Γ' I₀).N)
  (hp:ParentPrices c D₁ E g w₀ Γ h):
  ∃ρ:Entry,Stated N C E (val p.gap) P (isAxis P) ρ∧Dual.Local c D₁ ρ ∧
  ρ.N=(entryAt P E τ Γ' I₀).N∧ρ.Q=(entryAt P E τ Γ' I₀).Q∧ρ.t=τ:=by
 let ρ:=entryAt P E τ Γ' I₀
 have hs:Stated N C E (val p.gap) P (isAxis P) ρ:=q.stated ss.scale.large
 have h₀:c.Plain ρ:=(q.active ss sd pk ht).plain sd.frame
 by_cases he:P= ⊥
 · have hx:ρ.t=stopAt:=q.age_eq.trans (ite_eq_left he)
   exact⟨ρ,hs,.free hx rfl h₀,rfl,rfl,rfl⟩
 by_cases hu:ρ.N≤ smallFront*ρ.H
 · refine⟨ρ,hs,.small (.front rfl ?_) h₀,rfl,rfl,rfl⟩
   intro x _
   exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.basic.height)
 by_cases hv:ρ.N≤ smallBack*ρ.J
 · exact⟨ρ,hs,.small (.back rfl hv) h₀,rfl,rfl,rfl⟩
 have hr:=And.intro (le_of_not_ge hu) (le_of_not_ge hv)
 have hg:=hs.grades ss hd hc he hr
 have hh:=q.host ss sd pk ht he hg
 have hn:ρ.N≠0:=fun h=>hu (h.trans_le (mul_nonneg (Dual.val_nn _) hs.basic.height))
 have ha:ρ.N*Census.scale+(directFee E P + ∑i∈I₀,kidLoss τ i)≤Γ'.card:=retained_pos hn
 have hy:debit ρ≤directFee E P:=direct_limit hh.charged hg.H hg.J
 obtain⟨fam,hfam,hy'⟩:=hp hh (le_trans (add_le_add le_rfl
  (hy.trans (le_add_of_nonneg_right q.loss_nn))) ha)
 exact⟨reclass ρ fam,hs.changed he hr hfam,hy',rfl,rfl,rfl⟩
end
end Gathering
end Iris71.Geo
end
/- IrisAxis880 -/
namespace Iris71.Dual.Data
open Certificate
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
def a880c:ℕ→ℕ:=entry 3 0x249249249200000000000000022492492240000000
def a880G:ℕ→ℕ:=entry 34 0x3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b6108503b56d4be178211f3003b3e3326080fa3a94a65dd5f7be9d41b59547d1d4a535b69d82666da760999d6f7526075bdd4981d6f752607c664c105f02b33bc7d1d4a535f19930417c664c10611f3003b8ceeb32ea1360fcc02ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a3678312b4d9e0c4adb2277ef8e3528c940842140ed60f17072f75625576a108503b5744fd8121d13f60483e3326080f8cc9820
def a880H:ℕ→ℕ:=entry 34 0x1c42ba9e07525729a1e4ffeaf07d5a82de205d42c00858f9322226a86d12f550674c1c42ba9e07525729a1e4ffeaf07d5a82de205d42c01b49cd76c784e72db6242031446d14caa0c8137d27587b1f15ae26bf9d2369a53a8e5a00b0f06700a14749562d7ca2690965ca1cd2ee87b72080a62d3c9a1509619de9db1a526edb372080a62db1394d8d6f80aaead7c9762171865402fee5da7d9252df54138f55025853832df36ce0cb7cdb372c3d2e4c411c3ee29d602c007619a968bd5419d3089aa1b445a1a6184d1eaeecc16fd04eb053d5e330883b5daa69d98ba09e97b1449e4ecba3846abd4091fc8080d432
def a880J:ℕ→ℕ:=entry 33 0x36a080cf9b504067cda82033e6d41019f36a080cf9b504067cda82033e6d41019f43396432219cb21910ce590c88672c864433964324224c848de83451fb227be62a3e5b75ac9f5b7a67177f91d8aea5e4bf37d4599f7b6e7d81f1b73ec0f904fe0f3d827f079ec13f83cf5f23a6ed31197ffeb89de7d5a4493bf8ba249dfc5d094a1f6699afe63548ccb91b4bb962fca5dcb17e52ee58bf29772c5f94edf9bd545dcb17e52ee58bf29772c5f94bb962fca5dcb17e543396432219cb2192c93f3a751ae503e885008ed4c25287d99d79890f108932123747827b6ba3c13db4f96dd6b27cb6eb59
def a880g:ℕ→ℕ:=entry 30 0x8aa35a423989ad092ea8a4233c2ac09301914266de0b089ebbec0de37db09cd42e42850b0c0a613d2c2ad4a800938aa304f44f0d0c8773a021c818708c0677430217c106796dec266c32f0d73ddc825ff94809ec57e0281e97909431bb024e230f099fb30c28f51a009cff73c26c41190965229826a2f1f0a42364026564d3ccf2f2f80beae580acfa428485901d13708c384e0df6615e5d6e892647aa22288318f11df210378df6c22a464c0b5b40302406adf086c310029c7c4c0781643c21c8187076a0fd02ae538203f70578313dec2
def a880h:ℕ→ℕ:=entry 29 0x8fdc4804c8e44028e133e1445a5c0aeb1b085e3ac4c2b92756776d32b0a2bc87856b477c2e361b618a46300af5493905f06586e5472c22f0b6a1a8df8688aeab685dd29762d117d316b7efa8905e7784dde8021ee57d5108682c099187b04a9ac181c4514510619ff887da824444eb201e16788103b99f07733a73e7bd1467fb102d3d346d4194888f8bafdfc05dda19533b2b5fa661c9593693ed6c7f1eeb3bb69958578db1c2df2ef612464e50f000f28683df78473b1601f8a27314a3bc0071d8f58811585e26bc509
def a880j:ℕ→ℕ:=entry 29 0x8b09f404765e5824d5d1211ab1f20936e5c84d14a2c229474206f6e280c18d5b86382ce8333dda61a6e14b0b6171509eba3fc37f7056128454008c61370669411819efff0133cb260d7833604c197fc284669a163b9770a43f71051c2164268b2a4168fff90acf51088980640296681413570a60b2fe3c053aaa73368ed8405fa9660aeadfc8922507062fa66e2728a4115fc86b125c579c8917e3e78f6f360449035055821142d7748012087aa08f2bdf853a7700200870610e92fe076ca1a055e60040fe65d21ab6ec2
def a880Z:ℕ→ℕ:=entry 28 0x6e82240717e9d0751b5807057e20752db307a871206defc902c485207d02190808a7808461580888fb00759af50fcbdfa09fca8806bb59206f9d3309975cd052922e07a81b80ab91ab079276607e8e8107feabd0762026075997707abd0508296ae07d249607b99e2077d21d07b3045082d5a307a3be7a35d620025ff79089e15e0e6ac590f7ecdd0f8de7411746981d2c1f11b3a3f3300c6e602c485206e73f80000000072dd9306b6b30085365e05fb8a506bb59205e8f1b088c480032912b09d00b3
def a880R:ℕ→ℕ:=entry 36 0x2d8be05de2e27855352ee10d6502debc33a22ee4b49e02ff2211c42d6dd66391ce364bab306d0cfab3119ffa2a31d3413023299ee7692efa6d65843c441e64361fdbc112c9310ce82d5d1cf37350f4c38a2718b50822f7e3cf2b380c6ef4c2f3beee57304282d713083b4ece2ea61c6112e8be1a552f898dbaa3102b85852ffe5e9de2fb399f4a2efa37d252f9f8385d310e581512f70e6de8d996410341ac69f24a32e096abc41b466d1e4419ab04d443a94954483f0d1a15d316bd7d5a101aab3774534f051ce364bab2d88f89cb0000000002e02986912c83e1b7d317e28e012a0e0a94f2c9310ce829cd596c232236f48d1ead884a235a8838d4
def nc13:Catalog:=
 ⟨56,fun i=>
  let f:=match a880c i with
   | 0=>Family.full
   | 1=>Family.weak
   | 2=>Family.front
   | 3=>Family.back
   | _=>Family.base
  ⟨f,a880G i,a880H i,a880J i,a880g i,a880h i,a880j i,a880Z i,a880R i,true⟩⟩
theorem nEy2:nc13.valid=true:=by decide+kernel
end Iris71.Dual.Data
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxis1080 -/
namespace Iris71.Dual.Data
open Certificate
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
def a1080c:ℕ→ℕ:=entry 3 0x112491249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a1080G:ℕ→ℕ:=entry 34 0xb104ceaf2c4133abcb104ceaf2c4133abcb104ceaf2c4133abcce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda728b6819e46171e04718570df1461468f430851a3d0c1f87c708e7e1f1c239f721e86e7dc87a1b9f721e86e7d1b360b1f46cd82c76cd59331db3564cc7676b72add880548a75c9731a9bdee59096f7b96425bc93d0e86ece52321b9dec0a767d3314999df23d0560816e58d80ab3143602acc50d7f50a9225fd42a4897f50a922592fab6856364258058d9096016364258058826757d62099d5f58826757d461d19be5187466f944c2919d5130a467544c2919d4a35837ed28d60dfb4a35837ed277b85da49dee1769277b85da49dee1769277b85da49dee17692620fdba49883f6e90b8f023842e3c08e10b8f023842e3c08e10b8f023842e3c08e10a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e86108d9f1f742367c7dd08d9f1f742367c7dd08d9f1f73b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e635
def a1080H:ℕ→ℕ:=entry 34 0x5c6517b0af9acf8391ac8d8a846b2362a0aa1ade9d1bf4a25aecd0ec3ef9edd932a63585e66e7dd6b838dc0f53c0a64953df8d6b7a146c522078539296c5e89438e630746b089d9146acb90850f71b2914e60809415024e0535217dfe89597ec0965375abe31685c3de956345f2194d296b7c58c7c15bd15693e8252b6cead5338b18a15a50de5a96896355a5234dba114bc276364939e4b016e0d6544612c10d1d8bc85fe8647b34f8db055129866a65c059c4a9bfd4310e123e8cb50659b31db6d508c38b04e95e221e1e5dce11d6a2e5ddcdc4b977737182b5076052d5ad9c42e328bd86142dfdc4566b3b496b6b1a83f2a89aa600aa26a980a170ccd41d6ea33bb4edfa978523813fbd48e04fef4a348845026e0c8e789b83239e26e0c8e78ae43514925bccbcd69dfa90e58b5325b69dbb41f95618e3dfdd1d505e9d226a8c5d6996a9c7c8553cc2da154f30b6625b990fd6676312145376e7710170482035acad144d6b2b4512afd4820a2fd4bf128bf52fc499c2e91ea670ba47a93345f890a2b1c5a6e06abaad57411817f1a1a5c1d455f4aad0138bd287b476295838f2ccc23f3cb3308fce34200dc3203cb9c0c80f2e702f19c75989d519aa1275466a84958c39f0246a6265c89e428e61f8f05f707a5967831e9659e0edbb249d0a28674a2e05fe66c573e6307b1a0f87dc45e8766935572567304e03f91a91cdd11fe41633bfa8f21f7e2f38a52f330d309fb6a31d87a980a469b742272915a4498c1a638224db93548554347d205c610907d8ed3cb1e6b08dcc79ac2373
def a1080J:ℕ→ℕ:=entry 33 0x1633af608b19d7b0470a9aacc2c675ec11633af608b19d7b04677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8e2e3913e70bdb5863918480cec2a03410a44b77b18fc8a8e718a32bdddbef75298603a80b6913b837ab892ed7c53ea0b0901e7bb87c705c1f5da769ce2404119db6e607745352f71e6ff97b8f37fcb7a58fa79c7bf6bc2dd3bb67e67f95c5eb3d15d2b5829e65b8c0a1eecc6050f76635f3e60157fe95576d7cf98055955d67dac7f9a3a96fea487ab1fe68ea58a8926d2c544936962a249b4a35ae30951ad7184a8ab67be55148b496a2ad9ef94a5bae94252dd74a1296eba50abe506614a050c8ba5028645d57ca0cc29a00d46a4a050c8ba4d73541d26b9aa0e8613d7464309eba32184f5d190c27ae8c8613d7464309eba322d753a253a8301008566933645aea744a159a4cd916ba9d128566933645aea744a159a4cd90acd266c9c943c70425ca79327250f1c109729e4c84b94f26474efd4f9f2e7229ced861aaa8e9dfa9f3e5ce4539db0c35551d3bf53e7cb9c8a73b6186aaa3a77ea7cf973914e76c30d55474efd4f9f2e7229ced861aaa8e9dfa9f3b6186aa9f2e7229ced861aaa8e9dfa9f3b6186aa9d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a7615c94546f85b479d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3d1be16d1e7615c945
def a1080g:ℕ→ℕ:=entry 30 0x30837e4f02d22e20620c56218a0ce84643c61b3083850c0d267e11cc5d8c480948451b649fbc7a5325621b31b1c94f1193287147ccb0a22712e534ef4c29966f08e2f04c221c6e61628e1bc4eaca1b141600ac202891e11f4308020127ae12aa8bd44a1d05c10a142785f54de113a90da8531b9e0078d2d544218e001351f26c4741e0915478afc1c56efb071036301c2ac1d069e4a881a6313309d4ac1418854d917d35a1c60e10041907ead862d8cc70a85cda416a78801844ff88641bfed05a45c4047e77d61906f39c14c9c260ca73df014b3ab718e3080c64173db07a49b442b9232810ded9bc3e46f300f9576f4604b7821902dc04640b701190470cc63b15371913f8641caa4ab091a0aa02e2ecd90e4f19c03aa5d8c1903a3503e784ee13b388dc4fc3123156fe1a85ec8c40203c1a2888fbe7d28779f8ca2d91332d2bb7e45560ab91598532c78922341e8af28ca4882b3102baf885345b6111b17220506afaa191466706ecfac01d2d20b486c5c2f22f0d878920b64b2827fff4a190ed8295a9ac8aff77422c025394c396dd4310b16a0c865fa732314248cf39b323577d1440f0443b1d2d26346b551e21e051ab4891543925d03300a4c4c552ce7aad4bb5dae233f36ab8deb27993b32257cf08e6be3d47a61cfddbdca3edfc9dd169aa78474a701d229e374494d7a3131c26664c7ad6993be1a50
def a1080h:ℕ→ℕ:=entry 29 0x654966d8598d2989ca15ed4eafa5d18148a88f52b1622db5779b142942d81ea1a616b43ff0a3670883723d4c19b129a0334f52fea84ff795cb3c193dbf68240a914114d9f41a07f8e0c6b0360631b59c16060a317c2f6f05be27bc66578ba311376b179a3bf0d3636f06d8176835c90ef0b83ae30c9c44a06bdf37235036bf1bf44f385d56074318dcd6193aab50ccf73e06e3c72c53a73721cdae26184e91e8cd8ac4c682ef06326ce741636738879984086552d2c343e61910a9f2a8f4d16dc6880d9821ec7e51a7cb730b122144684fb7a3470bec21412291147e2d46f833403d705561ebf8568d4d97c4694e91434a748a1a554e60ec42a0c66f65aa47c769425ea82814871030a6f3c603e919b419be4a4a709c0253bc0de89fcb2083f5d5cf1fe881b10c34b26847915e41465d0a0d5b4c8e96d828b477a925b4b0e6aee90f8d7c438ccbee2ac558d543bad92ef6d155dc248dc202a48ca3b9a4912be5194d2e68a1ce7f479d18ca30560ed0f42aca886cc6641c4c381d35d38ce9c651a7b748c63c4da841d2868a8d5f096a6b02d743738c3f8ba9169a8421ca4ec0252b7627bffbca8f499e58c376f0022bc76f85ed38a46a99cd6f8aae4e36cb71df4d0b5e02a399eec5eeb12cadb539d65aad2a30014c32806a47b8a2508e8f3a8bdd2093c02c92a3269a4
def a1080j:ℕ→ℕ:=entry 29 0x615aab780b5273e3e66fd818b60c38c925aa0c2b571e06981cc2382a5d901e7598873adae3d56d6529973ef12abea68c7a67fe58926fc392c4ea98652d6423957ca111314e182a4a289d8662457a2312101926a13ac4b7040386c84c85f9a289d548123c3808bee3e7450b6caa2dc72e9078f9c3091b59a4553437e277cfd81795a9d838c15641d0d38c0e1a3ea06a0b96034d99d027623da0c4784817dccee8da2d06464478c637a6e670a8a4e782d6286c647fc6a322380305a6cb18900cfe86446fa00a69bee0d196488297acdc6762e3c322325b07a889985751370439e1c4243aaf70f9d8448c0fa728746681434247ca19115de8c7ca2586483f320e5d530091f3c305c924f8395d0fe1d63ebc1912580082d16005d1b07227f8687167210f0bdfe408870155644a53bf2a5f0171466cf10b5167f8327993315a4c5f91d1fbe47a72370527381a1377b820af5920c46f363630683641a67c838de2e2788c7ffba46f2c2e23075c695fa47e4a91d99a50fc85031c916f97289518b07abde75bbdd5312ab0f9a5fb984c94668c7cbcf51359a45881e1bfe475003b840abc951e188f594a62f8497a2d2863472d82d04c511c393090d05457c862e84c3b5882ba43c5038f5bd7487f403154bc463b22e9e6e11de2902af1b274497cfbeae0eaae970a6b129e572ea
def a1080Z:ℕ→ℕ:=entry 28 0xa35d620025ff7914a2ad514bbb2f15188ba28d75e202c48521838ef61b0fb07170f93219bea931c5eb9c1f58bdd220be7b252cb8926ffc1128f4b0b0000000072dd9312a7b69108ed8810e8caf06c4a570f1d4ce06bfff50fb6d130f991ba0dfff8e14104e9108d12f117db7b065b71c0de93541043be50eff3ab11ea03005f6e4305f23e005ed97e0592569058db070846a8d052922e140ebcb1463ada151280b14cdb5708dbc6f04c4955146e68f1511bac04bfef20f2215a1511b09046007b0aa6f46045b61914f37341510ba9066f2b1092b8a00e33d290d1b6430d1e8781444351150e3ea150e3ea150f93614fb479151ca6406086f307a98b609b84160c0bc7a0c57d9a150ee670d25c791095e5c10c9726120bf8813f2d221b230761cd479c22113ea2245fb92606e9611f801e122e04a196029519b660b22a0b640d9cfe2118693a0ee51cb10ecc8f151d02e1752541188fe1e1c5d52d1d6a36f1ebca4021ce36c2200eb922d05432508cb9250c8d7292a08d29497f02a2d2332a4124c2b9cf7a2d03157032912b188fe671696e671945b3b1cd9d001fd545922ad77625cd9f8276ef8e2bbc1be2ede8fc31d583232a0c8d3396a42356d80634ee3bb3aa2bcb3c041fc3d2a06f3db5b5b4059d1740626ff427b2d8
def a1080R:ℕ→ℕ:=entry 36 0xd003c84541aa2ffa334d4aee1384d789c5904e21223276bad443fb1cbca572f5392e2fbe58345af245198cac915617328fc5a40b1f845ebb78dc4629a97a7766e3fdbce694d563da6bd2934a40000000002e09c64244993bd1eb4568dc9c5462055d332cb823afb4260df8d12ca8fab4f43a7bb7524368fdbeb3feee87064c3d68db345653a3cc474bc98c92b5bcc4fe3fbbde1eb44ce1b1b542200f9714822492b72a03df04229f3b13ad29e37d2b228a01def8288f5ced331611ce64271dde2b04c3a7f4f14cd769a8a4e16364b94d996b80c330f98b78259dabff34ceb246c94e14d06db258b85ff8426b291034e14be025240cea55837e86c42f23f9f365d4dddfca7d4e13013502b9df813633efdf4d2406289a053de67aad83dedbf09e4c9d6eaec4e0e8326e4e0e8326e4e10eb69a4dec2de044e288c2362a40b17b62f8a49f8b357226a2c3b63857653c1a75d2a4e0fb2a873dfe85f90457751a1f45e09fb6e4865008004c06a131a5852fb64a5af5edb9b62a2155dc62ebf0b9868065f5f9483dd01a448a7a280d557cda7995609b7318636a738103f0fbc7c0475d6f8bc41e78e33946286ea194e29336d8520b8d1f1542470d5a5a3e872085bda3367d5dd56a9ba6243ddda1628b2c7c163ac924d366b3d6eb466b8e14b46c164e2e86c3e2a6316d5cb34736d75ba1186f24ee60470d96def41eb0b15cd54247871c50c796f0055516d01e5afe1b4235f714d7fc637c2e27267ba77fa169de0fe446f4b2f3627311dccfd76849e399776c364217881b84807a8d8372f7a00e96ba8025c53588195b7d4582c43e28d8352f0c4685fc1f7bc8604b520488168c7d6
def nc12:Catalog:=
 ⟨135,fun i=>
  let f:=match a1080c i with
   | 0=>Family.full
   | 1=>Family.weak
   | 2=>Family.front
   | 3=>Family.back
   | _=>Family.base
  ⟨f,a1080G i,a1080H i,a1080J i,a1080g i,a1080h i,a1080j i,a1080Z i,a1080R i,false⟩⟩
theorem nEy1:nc12.valid=true:=by decide+kernel
end Iris71.Dual.Data
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
/- AtlasFifthTotal71 -/
section
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
/-- Use the common ratio b / a.  The local ceiling z may be different
    at each prime, provided that its height is nonnegative. -/
theorem Balance.commonDrop(ha:b₀<a)(hb:x₀≤b₀)(hz:0≤x₀)
  (hq:∀j<5,l≤j→j<4→y (j+1)≤b₀):
  Balance 5 a x₀ y l (dropScale (b₀/a)) (dropScale (b₀/a)):=by
 have h₀:=hz.trans hb
 have hp:=h₀.trans_lt ha
 refine⟨hb.trans_lt ha,?_,fun _ _ _ _=>le_rfl⟩
 intro j hj hl
 rcases (show j≤4 by omega).eq_or_lt with hh|hh
 · subst j
   simp[dropScale]
 rw[dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg h₀ hp.le) _)
 have h₁:=(min_le_right a _).trans (hq j hj hl hh)
 have h₂:=mul_le_mul_of_nonneg_right ((div_le_one hp).mpr ha.le) hz
 rw[mul_sub,div_mul_cancel₀ _ hp.ne']
 linarith only[h₁,h₂]
theorem Focus.sharedFifth(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) (z i) (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→z i≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:∀i∈U,0≤z i∧z i≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hg:∀a>b₀, ∀i∈U,a*ℓ i≤rise a (z i) (y₀ i a) (q i) (k i) 5):
  (μ-b₀) * ∑i∈U,ℓ i≤1673/10000*max 0 (1-b₀*∑i∈U,ℓ i):=by
 apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=hb.trans_lt h₀
 have hu:=div_nonneg hb hp.le
 have hl:=(div_le_one hp).mpr h₀.le
 have hx:=h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j=>y₀ j (rows.level i))
  ht hs.stage he hn (by rw[hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
  (fun j hj=>Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
 have ht':=sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
 have hc:=(mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
  (hs.leak hu hl hv hw hr.le)
 rw[←mul_sum,←mul_assoc] at hc
 have heq:(1-b₀/rows.level i*v)*rows.level i=rows.level i-b₀*v:=by
  rw[sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ hp.ne']
 rw[heq] at hc
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
 linarith only[hc]
end Atlas71.Multi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R
variable{U:Finset (Ideal R)}{ω:Ideal R→ℚ}
/-- A point pays for the full interval above zero.  The curve starts at
    lastAt; half its available interval suffices to pay its error term. -/
def jointShare(E:ℚ)(P:Ideal R)(d:ℕ)(x:ℚ):=
 (if d=0 then 1 else 1/2:ℚ)*(fiveCost 2 E P d*width5 d x)
theorem joint_nonneg(he:0<E)(ht:middle≤τ):0≤jointShare E P d τ:=by
 have hh:=mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos ht d).le
 unfold jointShare
 split<;>exact mul_nonneg (by norm_num) hh
theorem joint_le(he:0<E)(hd:d≤1)(ht:middle≤τ)(hu:τ≤ minCut)
  (ha:minCut<a):a*jointShare E P d τ ≤
   rise a (markAt d) (stair τ a) (fiveCost 2 E P d) d 5:=by
 rw[←stair_eq (by omega) hu ha,jointShare, ←mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_
  (mul_nonneg (fiveCost_nn he) (width5_pos ht _).le)
 have hx:2*lastAt≤ minCut:=by
  norm_num[lastAt,minCut,start,Dual.val,Dual.unit,Certificate.rat]
 interval_cases d<;>simp[markAt]<;>linarith
theorem Survey.common(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:∀i∈U, ∀j∈U,i≤j→i=j)
  (hd:∀i∈U,dim i≤1)
  (hl:∀i∈U,Late N C i (dim i) (ω i))
  (hp:∀i∈U,TwoLight i):
  (∑i∈U,jointShare E i (dim i) (ω i))≤2297/1000:=by
 have hh (i) (hi:i∈U):=joint_nonneg (E:=E) (P:=i) (d:=dim i)
  ss.scale.large (hl i hi).lower
 have hk:=ss.five.sharedFifth (L:=id) (U:=U) (b₀:=minCut) (z:=fun i=>markAt (dim i))
  (q:=fun i=>fiveCost 2 E i (dim i)) (k:=dim) (y₀:=fun i=>stair (ω i))
  (ℓ:=fun i=>jointShare E i (dim i) (ω i)) hn
  (fun a _ i hi=>(hl i hi).site ss.scale (by have:=hd i hi;omega)
   ((hl i hi).both ss.weights (by have:=hd i hi;omega) (hp i hi)) a)
  (fun _ ha i hi=>reach ((hd i hi).trans (by decide)) (hl i hi).lower ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ i hi j _ _=>under (hl i hi).upper j)
  (fun i hi=>by
   refine⟨?_,mark_le ((hd i hi).trans (by decide))⟩
   rcases (hd i hi).eq_or_lt with h|h
   · rw[h];exact lastAt_pos.le
   rw[show dim i=0 by omega];exact le_rfl)
  minCut_pos.le hh
  (fun _ ha i hi=>joint_le ss.scale.large (hd i hi) (hl i hi).lower (hl i hi).upper ha)
 have hu:=(mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
  (sum_nonneg hh)).trans hk
 rcases max_choice (0:ℚ) (1-minCut*∑i∈U,jointShare E i (dim i) (ω i)) with h|h <;>
  rw[h] at hu<;>norm_num[minCut,start,Dual.val,Dual.unit,Certificate.rat] at hu <;>
  linarith only[hu]
def jointPrice:ℚ:=251140095/100000000*Census.scale
theorem joint_point(ss:Survey N G C E p tab)(sd:Schedule p c E)(hP:P.IsPrime):
  1≤jointPrice*jointShare E P 0 middle:=by
 have hh:1≤area5 P 0:=by simpa[area5] using wide_ge hP
 have hn:=house_pos
 have he:=ss.scale.large
 have hp:0<jointPrice:=by norm_num[jointPrice,Census.scale]
 have hd:0<width5 0 middle:=width5_pos le_rfl 0
 rw[jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,←mul_div_assoc,
  le_div_iff₀ (by positivity),one_mul]
 refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le sd.high _) hn.le) ?_
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd.le) hp.le)
 norm_num[width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
  lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]
theorem joint_line(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hP:dim P=1)(ht:middle≤τ):
  curveLoss P τ≤jointPrice*jointShare E P 1 τ:=by
 apply(curve_debit hP ht).trans
 have hn:=house_pos
 have he:=ss.scale.large
 rw[jointShare,ite_eq_right (by decide:¬(1:ℕ)=0),fiveCost,div_mul_eq_mul_div (area5 P 1),
  ←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,
  ←mul_assoc jointPrice]
 apply mul_le_mul_of_nonneg_right _ (mul_nonneg (area5_nn _ _) (width5_pos ht _).le)
 have hh:=last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
 apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ he.le sd.high _) hn.le) (div_nonneg (by norm_num) (sub_pos.mpr hh).le))
 norm_num[house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
  lastAt,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]
end
section
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
def curveBill(I:Finset (Ideal R))(t:Ideal R→ℚ):=
 ∑J∈curvePart I,curveLoss J (t J)
theorem Terminals.split_loss(q:Terminals N C p g w₀ Γ I₀ f t₀)
  (ss:Survey N G C E p tab)(sd:Schedule p c E):
  (∑i∈I₀,kidLoss (t₀ i) i)≤3/1000*Census.scale+curveBill I₀ t₀:=by
 have hs:=ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
  (fun i hi=>(q.top hi).1) (fun i hi=>(q.top hi).2)
  (fun i hi=>(q.low i (mem_filter.mp hi).1).le) (fun i hi=>q.high i (mem_filter.mp hi).1)
 rw[show(∑i∈I₀,kidLoss (t₀ i) i) =
  (∑i∈sheetPart I₀,surfaceLoss i) + ∑i∈curvePart I₀,curveLoss i (t₀ i) by
   simp only[sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
   exact sum_congr rfl (by intro i _;by_cases hi:rankKid i=1<;>simp[hi])]
 exact add_le_add hs le_rfl
end
end Iris71.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def tinyFee:ℕ→ℕ→ℕ
 | 2,2=>19
 | 3,2=>57
 | 3,3=>40
 | 4,3=>168
 | 4,4=>172
 | 5,3=>6515
 | 5,4=>3275
 | _,_=>0
def TinyPrice:Prop:=
 ∀{P:Ideal R} {c:Phase} {z:Entry} {E:ℚ} {F:R} {H:Raw}
  {g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}
  {ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
  {k:ℕ},
  Host c E P true z g s t Γ h I D sh cv →
  ((c=Dual.first∧E=E₁)∨(c=Dual.second∧E=E₂)) →
  dim (planeIdeal P)=3→ PlaneLaw P F 1→InGraph P F H →
  1≤planeA F→1≤planeB F→planeA F≤11000→planeB F≤2000 →
  k∈([1,2,3,4,6,10,16,26,44,70]:List ℕ) →
  planeA F≤500*k→planeB F≤20*k →
  0<tinyFee (planeX F) (planeY F) →
  Γ.card≤tinyFee (planeX F) (planeY F)*k^2*10^12
end Iris71.Geo.Radial
end
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
namespace Radial
/- IrisAxisVote -/
section
def family(x y b:ℕ):Family:=
 if y≥2∨x≥6 then .full
 else if x=5 then .weak
 else if b≥6 then .front else .base
def floorG(E:ℚ)(x y:ℕ):=E*Plane.fee θ x y
def floorH(E:ℚ)(x y b:ℕ):=
 floorG E x y/2+E*Plane.a θ*b/(2*Dual.B)
def floorJ(E:ℚ)(x y a:ℕ):=
 floorG E x y/2+E*Plane.a θ*a/(2*Dual.A)
structure Vote(row:Axis) (E:ℚ) (x y a b:ℕ) (N:ℚ):Prop where
 cls:row.family=family x y b
 G:val row.G≤floorG E x y
 H:val row.H≤floorH E x y b
 J:val row.J≤floorJ E x y a
 g:val row.g*N≤floorG E x y
 h:val row.h*N≤floorH E x y b
 j:val row.j*N≤floorJ E x y a
 paid:row.z=0∨(Plane.fee θ x y/θ+1≤row.tick∧val row.z*N≤Dual.B*Plane.fee θ x y)
def Voting(D₁:Catalog)(E:ℚ)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:Decoders} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Packet g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  PlaneLaw P F 1→InGraph P F H→TwoLight P →
  1≤planeY F→(planeY F≤2→4≤planeX F) →
  1≤planeA F→1≤planeB F→planeA F≤11000→planeB F≤2000 →
  0≤N→N≤251→N*Census.scale≤Γ.card →
  (planeX F=4→planeY F=1→planeB F≤30 →
    Γ.card≤342500*(2130706433*planeB F+30100)) →
  (3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤402820*(2130706433*planeB F+30100)) →
  ∃i<D₁.size,Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote:=Voting Dual.Data.nc13 E₁ 980 1514
def SecondVote:=Voting Dual.Data.nc12 E₂ 1515 5433
end
/- IrisAxisTicket -/
section
structure Ticket where
 x:ℕ
 y:ℕ
 al:ℕ
 ah:ℕ
 bl:ℕ
 bh:ℕ
 rate:ℕ
def Ticket.Valid(r:Ticket)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:Decoders} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Packet g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  PlaneLaw P F 1→InGraph P F H→TwoLight P →
  planeX F=r.x→planeY F=r.y →
  r.al≤planeA F→planeA F≤r.ah→ r.bl≤planeB F→planeB F≤r.bh →
  0≤N→N≤251→N*Census.scale≤Γ.card →
  (planeX F=4→planeY F=1→planeB F≤30 →
    Γ.card≤342500*(2130706433*planeB F+30100)) →
  (3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤402820*(2130706433*planeB F+30100)) →
  N≤val r.rate
structure Book where
 size:ℕ
 row:ℕ→Ticket
def Book.Valid(b:Book)(lo hi:ℕ):Prop:= ∀i<b.size,(b.row i).Valid lo hi
end
end Radial
end Iris71.Geo
end
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable{u v:Ticket}{b:Book}{x y a k m n d i j:ℕ}
variable{E N:ℚ}{r:Axis}{C:Catalog}
/- AtlasVoteLink71 -/
section
def firstColumn(y:ℕ):ℕ:=if y≤2 then 4 else y
structure Site(x y a k:ℕ):Prop where
 x0:firstColumn y≤x
 x1:x+2*y≤18
 y0:1≤y
 y1:y≤5
 a0:1≤a
 a1:a≤11000
 k0:1≤k
 k1:k≤2000
def Ticket.nextTo(u v:Ticket):Bool:=
 decide ((u.y=v.y∧u.x=v.x∧u.al=v.al∧u.ah=v.ah∧v.bl=u.bh+1) ∨
  (u.bh=2000∧v.bl=1 ∧
   ((u.y=v.y∧u.x=v.x∧v.al=u.ah+1) ∨
    (u.ah=11000∧v.al=1 ∧
     ((u.y=v.y∧v.x=u.x+1) ∨
     (u.x+2*u.y=18∧v.y=u.y+1∧v.x=firstColumn v.y))))))
def Ticket.beginAt(u:Ticket):Bool:=
 decide (u.y=1∧u.x=4∧u.al=1∧u.bl=1)
def Ticket.endAt(u:Ticket):Bool:=
 decide (u.y=5∧u.x+2*u.y=18∧u.ah=11000∧u.bh=2000)
def Ticket.pending(u:Ticket)(x y a k:ℕ):Prop:=
 u.y<y∨(u.y=y∧(u.x<x∨(u.x=x∧u.al≤a∧(u.ah<a∨u.bl≤k))))
def Ticket.covers(u:Ticket)(x y a k:ℕ):Prop:=
 x=u.x∧y=u.y∧u.al≤a∧a≤u.ah∧u.bl≤k∧k≤u.bh
theorem Site.start(p:Site x y a k)(h:u.beginAt=true):u.pending x y a k:=by
 obtain⟨r,s,t,w⟩:=of_decide_eq_true h
 have hx:=p.x0
 have ha:=p.a0
 have hk:=p.k0
 have hy:=p.y0
 unfold firstColumn at hx
 unfold Ticket.pending
 split at hx<;>omega
theorem Site.stop(p:Site x y a k)(h:u.endAt=true)(he:u.pending x y a k):
  u.covers x y a k:=by
 obtain⟨r,s,t,w⟩:=of_decide_eq_true h
 have hx:=p.x1
 have ha:=p.a1
 have hk:=p.k1
 have hy:=p.y1
 unfold Ticket.pending at he
 unfold Ticket.covers
 omega
theorem Site.step(p:Site x y a k)(h:u.nextTo v=true)(he:u.pending x y a k)
  (hn:¬ u.covers x y a k):v.pending x y a k:=by
 have ha:=p.a0
 have ha':=p.a1
 have hk:=p.k0
 have hk':=p.k1
 unfold Ticket.pending at he ⊢
 unfold Ticket.covers at hn
 rcases of_decide_eq_true h with h|⟨h₁,h₂,h|⟨h₃,h₄,h|⟨a₀,b₀,c₀⟩⟩⟩
 · omega
 · omega
 · omega
 have hx:=p.x1
 by_cases h':v.y=y
 · rw[h'] at c₀
   have:=p.x0
   omega
 omega
end
/- AtlasVoteCover71 -/
section
def Book.linked(b:Book):Bool:=
 decide (0<b.size) && (b.row 0).beginAt && (b.row (b.size-1)).endAt &&
  allN (b.size-1) (fun i=>(b.row i).nextTo (b.row (i+1)))
theorem Book.cover(h:b.linked=true)(p:Site x y a k):
  ∃i<b.size,(b.row i).covers x y a k:=by
 simp only[linked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at h
 obtain⟨⟨⟨hn,h₀⟩,hf⟩,hs⟩:=h
 by_contra! he
 have hu:∀i<b.size,(b.row i).pending x y a k:=by
  intro i hi
  induction i with
  | zero=>exact p.start h₀
  | succ i ih=>
   exact p.step (hs i (by omega)) (ih (by omega)) (he i (by omega))
 exact he _ (by show b.size-1<b.size;omega) (p.stop hf (hu _ (by omega)))
theorem Ticket.covers.cls(hc:u.covers x y a k)
  (hf:family u.x u.y u.bl=family u.x u.y u.bh):
  family x y k=family u.x u.y u.bl:=by
 obtain⟨rfl,rfl,_,_,hk,hk'⟩:=hc
 unfold family at *
 by_cases h:u.y≥2∨u.x≥6
 · simp[h]
 simp only[ite_eq_right h] at *
 by_cases h₅:u.x=5
 · simp[h₅]
 simp only[ite_eq_right h₅] at *
 split_ifs at *<;>first | rfl | contradiction | omega
end
/- AtlasVoteRat71 -/
section
def entryOK(fixed unitCost rate top bottom:ℕ):Bool:=
 decide (max (fixed*Dual.unit) (unitCost*rate)*bottom≤top*Dual.unit^2)
theorem entryOK_spec{f z:ℕ}(hc:entryOK f z n m d=true)(hd:0<d):
  val f≤(m:ℚ)/d∧val z*val n≤(m:ℚ)/d:=by
 have hu:=Dual.unit_pos
 have h₀:=of_decide_eq_true hc
 have h₁:=(Nat.mul_le_mul_right d (le_max_left ..)).trans h₀
 have h₂:=(Nat.mul_le_mul_right d (le_max_right ..)).trans h₀
 have ha:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.le_of_mul_le_mul_right
  (show f*d*Dual.unit≤ m*Dual.unit*Dual.unit by
   rw[mul_right_comm,mul_assoc m,←sq]
   exact h₁) hu)
 have hb:=Nat.cast_le (α:=ℚ) |>.mpr h₂
 push_cast at ha hb
 unfold val rat
 constructor
 · exact(div_le_div_iff₀ (by positivity) (by positivity)).mpr ha
 rw[div_mul_div_comm]
 exact(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw[←sq];exact hb)
def numeratorF(x y:ℕ):=28896*x+59128*y
def numeratorSide(x y s b:ℕ):=2*s*numeratorF x y+28896*147152*b
def denominatorSide(s:ℕ):=4*88024*s
theorem fee_num(x y:ℕ):Plane.fee θ x y=(numeratorF x y:ℚ)/88024:=by
 unfold Plane.fee θ numeratorF
 push_cast
 ring
theorem g_num(n d x y:ℕ):
  floorG ((n:ℚ)/d) x y=(↑(n*numeratorF x y):ℚ)/↑(d*88024):=by
 rw[floorG,fee_num,div_mul_div_comm]
 push_cast
 rfl
theorem h_num(n d x y k:ℕ):
  floorH ((n:ℚ)/d) x y k =
   (↑(n*numeratorSide x y 277200 k):ℚ)/↑(d*denominatorSide 277200):=by
 unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
 push_cast
 ring
theorem j_num(n d x y a:ℕ):
  floorJ ((n:ℚ)/d) x y a =
   (↑(n*numeratorSide x y 3612000 a):ℚ)/↑(d*denominatorSide 3612000):=by
 unfold floorJ floorG Plane.fee Plane.a θ A numeratorSide numeratorF denominatorSide
 push_cast
 ring
end
/- AtlasVoteVerify71 -/
section
def rowValid(r:Axis)(u:Ticket)(n d:ℕ):Bool:=
 decide (r.family=family u.x u.y u.bl∧family u.x u.y u.bl=family u.x u.y u.bh) &&
 entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (d*88024) &&
 entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 277200 u.bl) (d*denominatorSide 277200) &&
 entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 3612000 u.al) (d*denominatorSide 3612000) &&
 (decide (r.z=0) ||
  (decide (numeratorF u.x u.y+28896≤r.tick*28896) &&
   entryOK 0 r.z u.rate (277200*numeratorF u.x u.y) (88024*88024)))
theorem rowValid_vote(h:rowValid r u n d=true)(hd:0<d):
  Vote r (↑n/d) u.x u.y u.al u.bl (val u.rate) ∧
  family u.x u.y u.bl=family u.x u.y u.bh:=by
 simp only[rowValid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨⟨hc,hf⟩,hg⟩,hh⟩,hj⟩,hz⟩:=h
 have hg':=entryOK_spec hg (by positivity)
 have hh':=entryOK_spec hh (by unfold denominatorSide;positivity)
 have hj':=entryOK_spec hj (by unfold denominatorSide;positivity)
 rw[←g_num] at hg'
 rw[←h_num] at hh'
 rw[←j_num] at hj'
 refine⟨⟨hc,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
 rcases hz with hz|⟨hz,hk⟩
 · exact .inl hz
 refine .inr ⟨?_,?_⟩
 · rw[fee_num]
   have h₀:=Nat.cast_le (α:=ℚ) |>.mpr hz
   norm_num[θ] at h₀ ⊢
   linarith only[h₀]
 have he:=(entryOK_spec hk (by decide)).2
 rw[fee_num,B,div_mul_div_comm]
 push_cast at he
 norm_num
 exact he
end
/- AtlasVoteCertified71 -/
section
def Book.certified(b:Book)(C:Catalog)(n d:ℕ)(idx:ℕ→ℕ):Bool:=
 b.linked && allN b.size (fun i=>
  decide (idx i<C.size) && rowValid (C.item (idx i)) (b.row i) n d)
/-- At degree six on both axes, the usual width argument still gives a
payment. On the wider phase this payment extends through weighted degree 22. -/
def edgeRow:Ticket:=⟨6,6,1,1,1,1,25100000000⟩
def guardRow(wide:Bool):Ticket:=⟨if wide then 21 else 17,1,1,1,1,1,25100000000⟩
def Outside(C:Catalog)(n d j e:ℕ):Bool:=
 decide (j<C.size) && rowValid (C.item j) (guardRow (C.item e).wide) n d && decide ((C.item j).z=0) &&
 decide (e<C.size) && rowValid (C.item e) edgeRow n d
theorem Book.gather{idx:ℕ→ℕ}(hc:b.certified C n d idx=true)(hd:0<d)
  (p:Site x y a k):
  ∃i<b.size, ∃j<C.size,(b.row i).covers x y a k ∧
   Vote (C.item j) ((n:ℚ)/d) (b.row i).x (b.row i).y
    (b.row i).al (b.row i).bl (val (b.row i).rate) ∧
   (C.item j).family=family x y k:=by
 simp only[certified,Bool.and_eq_true,allN_eq] at hc
 obtain⟨hl,hu⟩:=hc
 obtain⟨i,hi,hs⟩:=Book.cover hl p
 obtain⟨hq,hr⟩:=hu i hi
 obtain⟨hv,hf⟩:=rowValid_vote hr hd
 exact⟨i,hi,_,of_decide_eq_true hq,hs,hv,hv.cls.trans (hs.cls hf).symm⟩
end
/- AtlasVoteWide71 -/
section
variable{x' y' a' k':ℕ}{N':ℚ}
theorem Vote.relax(h:Vote r E x' y' a' k' N')(he:0≤E)
  (hp:r.family=family x y k)
  (hf:Plane.fee θ x' y'≤Plane.fee θ x y)(ha:a'≤a)(hk:k'≤k)(hn:N≤N')
  (hz:r.z=0∨Plane.fee θ x y≤Plane.fee θ x' y'∨Plane.fee θ x y/θ+1≤r.tick):Vote r E x y a k N:=by
 have hg:floorG E x' y'≤floorG E x y:=mul_le_mul_of_nonneg_left hf he
 have hq:=div_le_div_of_nonneg_right hg (by norm_num:(0:ℚ)≤2)
 have hu:=mul_nonneg he Dual.slope.ap.le
 have hh:floorH E x' y' k'≤floorH E x y k:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu)
   (mul_pos (by norm_num) Dual.B_pos).le)
 have hj:floorJ E x' y' a'≤floorJ E x y a:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu)
   (mul_pos (by norm_num) Dual.A_pos).le)
 refine⟨hp,h.G.trans hg,h.H.trans hh,h.J.trans hj,
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.g.trans hg),
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.h.trans hh),
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.j.trans hj),?_⟩
 rcases h.paid with hz'|⟨h₁,h₂⟩
 · exact .inl hz'
 rcases hz with hz'|hz'
 · exact .inl hz'
 have hb:Plane.fee θ x y/θ+1≤r.tick:=by
  rcases hz' with hz'|hz'
  · exact(add_le_add_left (div_le_div_of_nonneg_right hz' Dual.slope.pos.le) _).trans h₁
  exact hz'
 exact .inr ⟨hb,(mul_le_mul_of_nonneg_left hn (val_nn _)).trans
  (h₂.trans (mul_le_mul_of_nonneg_left hf Dual.B_pos.le))⟩
theorem exterior_vote{e:ℕ}(h:Outside C n d j e=true)(hd:0<d)
  (he:19≤x+2*y∨6≤y)(hxy:y≤x)(hn:N≤251)(hy:1≤y)
  (ha:1≤a)(hk:1≤k):
  ∃i<C.size,Vote (C.item i) (↑n/d) x y a k N:=by
 simp only[Outside,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hj,hr⟩,hz⟩,hi⟩,ht⟩:=h
 have hf:family x y k=Family.full:=by
  unfold family
  rw[ite_eq_left (by omega:y≥2∨x≥6)]
 by_cases he₁:x+2*y<(if (C.item e).wide then 23 else 19)
 · refine⟨e,hi,(rowValid_vote ht hd).1.relax (by positivity) ?_ ?_ ha hk ?_ (.inr (.inr ?_))⟩
   · rw[hf]
     exact(rowValid_vote ht hd).1.cls
   · change Plane.fee θ (↑(6:ℕ)) (↑(6:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 6 6≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[edgeRow,val,rat,unit])
   rw[fee_num]
   have ha:5*numeratorF x y≤(if (C.item e).wide then 37 else 30)*88024:=by
    unfold numeratorF
    split at he₁<;>rename_i h'<;>simp[h']<;>omega
   have h₀:=Nat.cast_le (α:=ℚ) |>.mpr ha
   have hfull:(C.item e).family=Family.full:=(rowValid_vote ht hd).1.cls
   cases hb:(C.item e).wide<;>norm_num[hb,hfull,Axis.tick,θ] at h₀ ⊢ <;>
    linarith only[h₀]
 refine⟨j,hj,(rowValid_vote hr hd).1.relax (by positivity) ?_ ?_ ha hk ?_ (.inl hz)⟩
 · rw[hf]
   refine(rowValid_vote hr hd).1.cls.trans ?_
   cases hb:(C.item e).wide<;>rfl
 · rw[fee_num,fee_num]
   apply div_le_div_of_nonneg_right _ (by norm_num)
   apply Nat.cast_le.mpr
   unfold numeratorF guardRow
   cases hb:(C.item e).wide<;>simp[hb] at he₁ ⊢<;>omega
 exact hn.trans (by norm_num[guardRow,val,rat,unit])
end
end Iris71.Geo.Radial
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
/- IrisVerticalSweep -/
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
variable{D N F Q J:R}{G:Root F}
variable{i j k m n s u A B d w:ℕ}
set_option maxRecDepth 12000
def verticalLimits(x y a b d w A B j τ:ℕ):=
 widths x y a b (d-j+(x-1)*(τ-j)) (w-2*j+(y-1)*(τ-j))
  (A+a*(τ-j)) (B+b*(τ-j))
theorem Law.vertical_sweep(p:Law F J N D G)(h:Dims Q d w A B)(hn:¬F∣Q)
  (hsmall:w/2<p7000)
  (hj:(vertical F Q).rootMultiplicity G=j)(hu:s≤u)
  (hm:s*(i+j)+u*(m-1)<n):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤verticalLimits (planeX F) (planeY F) (planeA F) (planeB F) d w A B j (vertical F Q).natDegree l) ∧
   ∀z,Regular F J D z→ WOrd (loadWeights u s) z (F^i*Q) n →
    f∈thick (basePoint z) m:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hv:vertical F Q≠0:=fun h=>hn (vertical_dvd p.prime p.free p.balance.positive h)
 have hd:degreeOf 2 Q≤d:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(h e he).1
  omega
 have hk:(vertical F Q).natDegree≤ min (w/2) d:=
  Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
 obtain⟨q,hq,he,hq'⟩:=normal_coeff hv (le_refl _) hj
 have hr:=p.balance.cap h hq (by omega) (by omega)
  (show q.natDegree≤j+((vertical F Q).natDegree-j) by omega)
 have hc:=sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
 obtain⟨f,hf,hd,ho⟩:=hc.eliminate (sweep_ne _ p.irred
  (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
 refine⟨f,hf,hd,?_⟩
 intro z hz hl
 exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
  (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
   (hz.order p.prime.ne_zero hu hl hm _) _))
end Iris71.Geo.Radial
end
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasVoteResult71 -/
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
open Iris71.Dual Iris71.Certificate
variable{u v:Ticket}{b:Book}{x y a k m n d i j:ℕ}
variable{E N:ℚ}{r:Axis}{C:Catalog}
variable{lo hi:ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
theorem Book.voting{e:ℕ}{idx:ℕ→ℕ}(v:b.Valid lo hi)(hd:0<d)
  (hc:b.certified C n d idx=true)(ho:Outside C n d j e=true):
  Voting C (↑n/d) lo hi:=by
 intro P F H g s t Γ h N pk hl hh hs on₀ p ig light hy hx ha hk ha' hk' hn hN hn₀ quart tiny
 by_cases he:19≤planeX F+2*planeY F∨6≤planeY F
 · exact exterior_vote ho hd he p.xy hN hy ha hk
 have h₀:firstColumn (planeY F)≤planeX F:=by
  unfold firstColumn
  split
  · exact hx (by assumption)
  exact p.xy
 have ht:Site (planeX F) (planeY F) (planeA F) (planeB F):=
  ⟨h₀,by omega,hy,by omega,ha,ha',hk,hk'⟩
 obtain⟨i,hi,j,hj,hu,hv,hcls⟩:=Book.gather hc hd ht
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=hu
 have hz:=v i hi pk hl hh hs on₀ p ig light h₁ h₂ h₃ h₄ h₅ h₆ hn hN hn₀ quart tiny
 exact⟨j,hj,hv.relax (by positivity) hcls (by rw[h₁,h₂]) h₃ h₅ hz (Or.inr (.inl (by rw[h₁,h₂])))⟩
end Iris71.Geo.Radial
end
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
/- IrisRadialSpace -/
section
structure Tray where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
def tray(F:R)(A B:ℕ):Tray:=
 ⟨planeX F,planeY F,planeA F,planeB F,A,B⟩
abbrev Vector5:=Fin 5 →₀ ℕ
def allowed(q:Tray)(i j:ℕ)(e:Vector5):Prop:=
 e 0+e 1+e 2+q.x*i+j≤88021 ∧
 e 1+2*e 2+q.y*i+2*j≤28892 ∧
 e 3+q.a*i<q.a*q.A∧e 4+q.b*i<q.b*q.B
def bin(q:Tray)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:Tray}{e:Vector5}
theorem mem_bin:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance bin_finite (q:Tray) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(box_good slots Ω 88021 28892 ![q.a*q.A,q.b*q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω 88021 28892 ![q.a*q.A,q.b*q.B])
 intro Q hQ
 rw[boxSpace,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=mem_bin.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤88021 by omega,show e 1+2*e 2≤28892 by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight(hn:Q≠0):
  Q∈bin q i j↔wt (jetF slots) Q+q.x*i+j≤88021 ∧
   wt (idxF slots) Q+q.y*i+2*j≤28892 ∧
   degreeOf 3 Q+q.a*i<q.a*q.A∧degreeOf 4 Q+q.b*i<q.b*q.B:=by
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
  F*Q∈bin (tray F A B) i j↔Q∈bin (tray F A B) (i+1) j:=by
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
/- IrisRadialSplit -/
section
def fringe(q:Tray)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
def times(Q:R)(U:System):System:=U.map (LinearMap.mulLeft Ω Q)
instance fringe_finite (q:Tray) (i j:ℕ):Module.Finite Ω (fringe q i j):=
 Submodule.finiteDimensional_of_le (show fringe q i j≤bin q i 0 from inf_le_left)
instance times_finite (Q:R) (U:System) [Module.Finite Ω U]:Module.Finite Ω (times Q U):=
 inferInstanceAs (Module.Finite Ω (U.map (LinearMap.mulLeft Ω Q)))
theorem rank_times(h:Q≠0)(U:System):finrank Ω (times Q U)=finrank Ω U:=
 (Submodule.equivMapOfInjective (LinearMap.mulLeft Ω Q)
  (fun _ _ he=>mul_left_cancel₀ h he) U).finrank_eq.symm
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
/- IrisRadialRank -/
section
def successive(U:System)(F:R)(i:ℕ):=U.comap (LinearMap.mulLeft Ω (F^i))
theorem success_zero(U:System)(F:R):successive U F 0=U:=by
 ext x;change F^0*x∈U↔x∈U;simp
theorem success_step:
  Q∈successive U F (i+1)↔F*Q∈successive U F i:=by
 change F^(i+1)*Q∈U↔F^i*(F*Q)∈U
 rw[pow_succ,mul_assoc]
theorem success_le(p:PlaneLaw P F d)(hu:U≤bin (tray F A B) 0 0)(i:ℕ):
  successive U F i≤bin (tray F A B) i 0:=by
 induction i with
 | zero=>rwa[success_zero]
 | succ i ih=>exact fun _ h=>(mul_bin p).mp (ih (success_step.mp h))
theorem Law.root_le(p:Law F J N D G)(h:¬F∣Q):
  (vertical F Q).rootMultiplicity G≤degreeOf 2 Q:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hn:vertical F Q≠0:=fun he=>h (vertical_dvd p.prime p.free p.balance.positive he)
 obtain⟨q,_,_,hl⟩:=normal_coeff (v:=G) hn
  (Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)) rfl
 exact(Nat.le_add_right _ _).trans hl
theorem Law.root_degree(p:Law F J N D G)(h:¬F∣Q):
  (vertical F Q).rootMultiplicity G≤(vertical F Q).natDegree:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hn:vertical F Q≠0:=fun he=>h (vertical_dvd p.prime p.free p.balance.positive he)
 obtain⟨q,_,_,hl⟩:=normal_coeff (v:=G) hn (le_refl _) rfl
 exact(Nat.le_add_right _ _).trans hl
/- The low-degree fringe is taken modulo F. It suffices to control the degree
of the image in the vertical polynomial ring, before evaluating at the root. -/
theorem Law.success_inter(p:Law F J N D G)(V:System)
  (hj:∀Q∈successive U F i, ¬F∣Q→j≤(vertical F Q).natDegree):
  (fringe q i j⊔times F V)⊓successive U F i≤times F (successive U F (i+1)):=by
 rintro Q ⟨h,hq⟩
 suffices F∣Q by
  obtain⟨Q,rfl⟩:=this
  exact⟨Q,success_step.mpr hq,rfl⟩
 by_contra hn
 obtain⟨L,hl,_,⟨Q',_,rfl⟩,he⟩:=Submodule.mem_sup.mp h
 change L+F*Q'=Q at he
 have hd:¬F∣L:=fun h=>hn (he ▸ dvd_add h (dvd_mul_right ..))
 have hv:vertical F F=0:=by
  have hr:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  rw[vertical_free F p.free,hr,map_zero]
 have ht:=hj Q hq hn
 rw[←he,map_add,map_mul,hv,zero_mul,add_zero] at ht
 exact(low_degree (show L≠0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (unpack_degree 2 L)))
theorem Law.success_rank(p:Law F J N D G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B) 0 0)
  (hj:∀Q∈successive U F i, ¬F∣Q→j≤(vertical F Q).natDegree):
  finrank Ω (successive U F i)+finrank Ω (bin (tray F A B) (i+1) j) ≤
   finrank Ω (successive U F (i+1))+finrank Ω (bin (tray F A B) i j):=by
 let q:=tray F A B
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=fringe q i j⊔times F V
 let L:=bin q i 0
 have hi:=success_le l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (success_le l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔successive U F i≤L:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₃:=Submodule.finrank_mono (p.success_inter (q:=q) V hj)
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
  (cut_disjoint _ _ _ _)) bot_le
 rw[h₇,finrank_bot,add_zero,rank_times p.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
 rw[rank_times p.prime.ne_zero] at h₃
 dsimp only[T,V,L,q] at *
 rw[rank_times hw] at h₅
 omega
end
/- IrisRadialEnvelope -/
section
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def na8H:ℚ:=13661/100000
def na7W(h:ℕ):ℚ:=(9920+h)/((134/1000)*p7000:ℚ)
def NarrowValue:Prop:=
 ∀{g:Decoders} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 Packet g w t h→980≤h→h≤5433→Γ⊆t →
 0< m→na7W h*d≤(1/2:ℚ)*m→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈thick ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (max na8H (na7W h*d/m))*d*e+(e+(d:ℚ))*m
structure Tangent where
 μ:ℚ
 α:ℚ
 β:ℚ
 L:ℚ
 c:ℚ
 t:ℚ
 e:ℚ
structure Fits(r:Tangent) (q:Tray) (h:ℕ):Prop where
 a:0<q.a
 b:0<q.b
 A:0<q.A
 B:0<q.B
 first:q.a*(q.y*q.A+28892+(2*q.y-1)*14446)<p7000
 second:q.b*q.B<p7000
 Lpos:0<r.L
 Lbound:(9920+h:ℚ)≤r.L*((129/1000)*p7000) ∨
  ((9920+h:ℚ)≤r.L*((134/1000)*p7000)∧r.L≤r.α ∧
   10000001≤4000000*(r.μ*r.β-1)*(r.α+r.L))
 ebound:(47294+h:ℚ)≤r.e*(3*h)
 α:0≤r.α
 β:0<r.β
 c:0≤r.c
 t:0≤r.t
 leading:1≤r.μ*r.β
 square:r.c-2*(r.μ*r.β-1)*r.t≤(r.μ*r.L-1/(p7000:ℚ))*r.β+r.α-8001/1000
 linear:(r.μ*r.β-1)*r.t^2-2*r.c*r.t≤8001/1000*r.α-4*r.L
 base:r.c*r.t^2≤4*r.L*r.α
 disc:89≤40*(r.μ*r.β-1)*(r.α+r.L)
 pole:r.β/p7000≤r.α+r.L
def envelope(r:Tangent)(q:Tray)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 let k:=(τ:ℚ)-j
 let d:=y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
 let v:=y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
 i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def OrderPrice:Prop:=
 ∀{g:Decoders} {s:K} {t Γ:Finset K} {h n i A B d:ℕ}
  {P:Ideal R}{F Q:R}{G:Root F}{H:Raw}{r:Tangent},
  Packet g s t h→980≤h→h≤5433→Γ⊆t →
  PlaneLaw P F d→InGraph P F H→ Law F (jetH H) (topH H) (botH H) G →
  Fits r (tray F A B) h →
  (∀z∈Γ,Regular F (jetH H) (botH H) (point g s z)) →
  r.μ*p7000*planeB F<(Γ.card:ℚ) →
  Q∈successive (layers g s t h (planeA F*A) (planeB F*B) n) F i →
  ¬F∣Q→(n+1:ℚ)≤(3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice:Prop:=
 ∀{g:Decoders} {s:K} {t Γ:Finset K} {h d:ℕ}
  {P:Ideal R}{F:R}{G:Root F}{H:Raw}{L:ℚ},
  Packet g s t h→980≤h→h≤5433→Γ⊆t →
  PlaneLaw P F d→InGraph P F H→ Law F (jetH H) (topH H) (botH H) G →
  TwoLight P→On g s P Γ→(∀z∈Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
  6*planeY F*planeA F<p7000→(9920+h:ℚ)≤L*((129/1000)*p7000) →
  L*badDegree (planeX F) (planeY F)<1 →
  let m:ℚ:=badDegree (planeX F) (planeY F)
  let k:ℚ:=badHeight (planeY F) (planeA F) (planeB F)
  (Γ.card:ℚ)≤(cost (L*m)*m+1)*k+m
end
end
end Iris71.Geo.Radial
end
end
/- AtlasRadCurve71 -/
section
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:Decoders}{w:K}
variable{a b u v r c:ℚ}
theorem cost_eq{u:ℚ}(hu:u<1):
  cost u*(1-u)^2=max (89/10*(1-u)^2) (4+4001/1000*(1-u)):=by
 have hx:=sub_pos.mpr hu
 rw[cost,max_mul_of_nonneg _ _ (sq_nonneg _)]
 congr 1
 field_simp
<;>ring
theorem cost_pos(hu:u<1):0<cost u:=by
 exact lt_of_lt_of_le (by norm_num:(0:ℚ)<89/10) (le_max_left _ _)
theorem cost_lower(hu:0≤u)(hl:u<1):89/10≤cost u:=
 le_max_left _ _
theorem cost_curve(hu:u<1):
  4+4001/1000*(1-u)≤cost u*(1-u)^2:=by
 rw[cost_eq hu]
 exact le_max_right _ _
theorem cost_legacy(hn:0≤u)(hu:u<1):
  cost u*(1-u)^2≤4+5*(1-u):=by
 rw[cost_eq hu]
 apply max_le
 · nlinarith only[mul_nonneg hn (sub_nonneg.mpr hu.le),hn]
 · linarith only[hu]
structure Band(u c:ℚ):Prop where
 lower:0≤u
 upper:u<1
 openL:u<c
 base:2/3≤c
 peak:c<1
 ratio:(1-c)*cost u=2
 slope:(1-c)*(2+2*(u/(1-u)))≤c
theorem band(hu:0≤u)(hl:u<1):∃c,Band u c:=by
 have hp:=cost_pos hl
 have hq:=cost_lower hu hl
 have ht:=sub_pos.mpr hl
 let c:=1-2/cost u
 have hr:(1-c)*cost u=2:=by
  unfold c
  rw[sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
 have ha:2/3≤c:=by nlinarith
 have hb:c<1:=by nlinarith
 have hh:(1-c)*2≤c*(1-u):=by
  have hk:=cost_curve hl
  have hs:2*(1-u)^2+4*(1-u)≤cost u*(1-u)^2:=by
   nlinarith only[hk,hu,hl,mul_nonneg hu ht.le]
  apply le_of_mul_le_mul_right _ (mul_pos hp ht)
  linarith only[hs,congrArg (fun z:ℚ=>z*(1-u)) hr,
   congrArg (fun z:ℚ=>z*(1-u)^2) hr]
 refine⟨c,hu,hl,?_,ha,hb,hr,?_⟩
 · nlinarith
 apply le_of_mul_le_mul_right _ ht
 rw[mul_assoc,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']
 linarith only[hh]
theorem Band.pos(h₀:Band u c):0<c:=by linarith only[h₀.base]
theorem Band.under(h₀:Band u c)(hr:1≤r)(hi:c*r<1):u*r<1:=
 (mul_lt_mul_of_pos_right h₀.openL (by linarith:0<r)).trans hi
theorem Band.progression(h₀:Band u c)(hr:1≤r)(hi:c*r<1):
  (1-c*r)*cost (u*r)+2*r*(r-1)≤2:=by
 have hp:0<r:=by linarith
 have he:0<1-u:=sub_pos.mpr h₀.upper
 have hm:=h₀.under hr hi
 have hy:0≤r-1:=sub_nonneg.mpr hr
 have hd:0≤1-2*(r-1):=by linarith only[mul_le_mul_of_nonneg_right h₀.base hp.le,hi]
 let t:=(u/(1-u))*(r-1)
 have ht:0≤t:=mul_nonneg (div_nonneg h₀.lower he.le) hy
 have ht₁:(1-t)*(1-u)=1-u*r:=by
  unfold t
  field_simp
 <;>ring
 have hx:1-c*r≤(1-2*(r-1))*(1-c)*(1-t)^2:=by
  have hq:1-c*r≤(1-2*(r-1))*(1-c)*(1-2*t):=by
   have h':=mul_le_mul_of_nonneg_right h₀.slope hy
   have hk:=mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hy) ht
   unfold t at hk ⊢
   linarith only[h',hk]
  exact hq.trans (mul_le_mul_of_nonneg_left (by nlinarith)
   (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
 have hh:(1-t)^2*cost (u*r)≤cost u:=by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
  rw[mul_right_comm,←mul_pow,ht₁,mul_comm,cost_eq hm,cost_eq h₀.upper]
  have hz:1-u*r≤1-u:=by linarith only[mul_nonneg h₀.lower hy]
  exact max_le_max (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hm.le) hz 2)
   (by norm_num)) (by linarith only[hz])
 have hl:=mul_le_mul_of_nonneg_right hx (cost_pos hm).le
 rw[mul_assoc ((1-2*(r-1))*(1-c))] at hl
 have hk:=hl.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
 rw[mul_assoc,h₀.ratio] at hk
 nlinarith
theorem Band.power(h₀:Band u c)(hb:0<b)(hk:a≤b)(hl:c*b<a)
  (hv:v*a≤u*b):
  v<1∧a*(a-c*b)*cost v+2*b*(b-a)≤2*a^2:=by
 have ha:0<a:=(mul_pos h₀.pos hb).trans hl
 have he:1≤b/a:=(one_le_div ha).mpr hk
 have hc:c*(b/a)<1:=by
  rw[←mul_div_assoc,div_lt_one ha]
  exact hl
 have hm:v≤u*(b/a):=by
  rw[←mul_div_assoc]
  exact(le_div_iff₀ ha).mpr hv
 have hh:=h₀.under he hc
 have hq:=h₀.progression he hc
 have hv':=mul_le_mul_of_nonneg_left (cost_mono hm hh) (sub_nonneg.mpr hc.le)
 refine⟨hm.trans_lt hh,?_⟩
 have hx:=(add_le_add_left hv' _).trans hq
 field_simp at hx
 linarith only[hx]
end Iris71.Geo.Radial
end
end
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{g:Decoders}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
/- AtlasRayCubic71 -/
section
variable{x y v:ℚ}
theorem Fits.flat_bound(p:Fits r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/p7000)*x≤(89/10*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.Lpos p.α
 have hd:89/10≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[p.disc]
 have hb:89/10*x*y≤(r.μ*r.β-1)*x^2+89/10*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<89/10*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem Fits.flat_balanced(p:Fits r q h)
  (hp:10000001≤4000000*(r.μ*r.β-1)*(r.α+r.L))(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/p7000)*x≤(10000001/1000000*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.Lpos p.α
 have hd:10000001/1000000≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[hp]
 have hb:10000001/1000000*x*y≤(r.μ*r.β-1)*x^2+10000001/1000000*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<10000001/1000000*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem Fits.cubic(p:Fits r q h)(hy:0≤y)(hx:0<x):
  0≤(r.μ*(x+r.L*y)-y/p7000)*x^2*r.β -
   ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y):=by
 have ha:0≤((r.μ*r.β-1)*x+r.c*y)*(x-r.t*y)^2:=
  mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
   (mul_nonneg p.c hy)) (sq_nonneg _)
 have hb:=mul_le_mul_of_nonneg_right p.square (show 0≤y*x^2 by positivity)
 have hc:=mul_le_mul_of_nonneg_right p.linear (show 0≤y^2*x by positivity)
 have hd:=mul_le_mul_of_nonneg_right p.base (show 0≤y^3 by positivity)
 simp only[div_eq_mul_inv] at hb ⊢
 linarith only[ha,hb,hc,hd]
theorem Fits.ceiling(p:Fits r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*(x+r.L*y)-y/p7000)*x^2≤((8001/1000*x+4*r.L*y)*y+x^2)*v):
  x≤r.α*y+r.β*v:=by
 have hu:0<(8001/1000*x+4*r.L*y)*y+x^2:=by have:=p.Lpos;positivity
 apply le_of_mul_le_mul_left _ hu
 linarith only[p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end
/- AtlasRayBad71 -/
section
theorem radius_cap{u:ℚ}(hp:0< m)
  (hu:(9920+h:ℚ)≤u*((129/1000)*p7000)):
  radius h d m≤u*d/m:=by
 have h₀:0<(129/1000:ℚ)*p7000:=by unfold p7000;norm_num
 have h₁:0<(m:ℚ):=by positivity
 rw[radius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
 linarith only[mul_le_mul_of_nonneg_right hu
  (show 0≤(d:ℚ)*m by positivity)]
theorem bad_price(v:ValuePrice):BadPrice:=by
 intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
 obtain⟨f,hf,he,hd,hz⟩:=exception_bound p ig ht l ha
 have hr:radius h (badDegree (planeX F) (planeY F)) 1 ≤
   u*badDegree (planeX F) (planeY F):=by
  simpa using radius_cap (d:=badDegree (planeX F) (planeY F)) (m:=1) (by decide) hu
 have hc:=v pk hl hh hs (by decide:0<1) (hr.trans_lt hm) hf he hd
  (fun z he=>hz _ (seeds_eq g s z) (on₀ z he F p.mem) (on₀ z he (jetH H) ig.graph.law) (nz z he))
 simp only[Nat.cast_one,one_pow,mul_one] at hc
 dsimp only
 have hk:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (cost_mono hr hm)
   (Nat.cast_nonneg (α:=ℚ) (badDegree (planeX F) (planeY F))))
  (Nat.cast_nonneg (α:=ℚ) (badHeight (planeY F) (planeA F) (planeB F)))
 linarith only[hc,hk]
end
end Iris71.Geo.Radial
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def SupplyPrice7101:Prop:=
 ∀{g:Decoders} {w:K} {t:Finset K} {h A B:ℕ},
 Packet g w t h→980≤h→h≤5433→0<A→ A<p7000→0<B→B<p7000 →
 ((57711357/100000000:ℚ)-162749920/(1000000*h) -
  (12814346/100000000)*(88021/A+88021/B))*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (horizon h),(Module.finrank Ω (layers g w t h A B i):ℚ)
end Iris71.Geo.Radial
end
/- AtlasRayScale71 -/
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{g:Decoders}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
section
variable{M C v μ D E b l x:ℚ}
theorem cost_scale(hM:0<M)(hx:0<x)(he:M=x+l*D):
  (4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*x^2=(8001/1000*x+4*l*D)*M:=by
 have h:1-l*D/M=x/M:=by
  field_simp
  linarith
 rw[h]
 field_simp
 linarith only[he]
theorem adjust(hd:0≤D)(hb:1≤b)(hM:0<M)(he:E≤p7000*b*v)
  (ht:μ*p7000*b*M^2≤C*D*E+(E+D)*M)(hc:0≤C):
  (μ*M-D/p7000)*M≤(C*D+M)*v:=by
 have hp:(0:ℚ)<p7000:=by unfold p7000;norm_num
 have hp':0<(p7000:ℚ)*b:=mul_pos hp (by linarith)
 have hv:C*D*E+(E+D)*M≤C*D*(p7000*b*v)+(p7000*b*v+D*b)*M:=
  add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc hd))
   (mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_right hd hb)) hM.le)
 apply le_of_mul_le_mul_left _ hp'
 have hq:(p7000:ℚ)*(D/p7000)=D:=by field_simp
 calc
  _=μ*p7000*b*M^2-(p7000:ℚ)*(D/p7000)*b*M:=by ring
  _≤C*D*(p7000*b*v)+(p7000*b*v+D*b)*M-D*b*M:=by
   rw[hq]
   exact sub_le_sub (ht.trans hv) le_rfl
  _=_:=by ring
theorem unscale(hM:0<M)(hx:0<x)(he:M=x+l*D)
  (ht:(μ*M-D/p7000)*M≤((4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*D+M)*v):
  (μ*(x+l*D)-D/p7000)*x^2≤((8001/1000*x+4*l*D)*D+x^2)*v:=by
 apply le_of_mul_le_mul_right _ hM
 rw[←he]
 have hh:=cost_scale hM hx he
 linarith only[mul_le_mul_of_nonneg_right ht (sq_nonneg x),
  congrArg (fun z:ℚ=>z*D*v) hh]
end
/- AtlasRayLimit71 -/
section
variable{f:MvPolynomial (Fin 2) Ω}{E b:ℕ}{v:ℚ}
theorem Fits.measure (p : Fits r q h) (v₀ : ValuePrice) (v₁ : NarrowValue)
    (pk : Packet g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hp : 0 < m) (hf : f ≠ 0) (he : degreeOf 0 f ≤ E) (hd : degreeOf 1 f ≤ d)
    (hc : ∀ z ∈ Γ, f ∈ thick ![point g s z 3,point g s z 0] m)
    (hb : 0 < b) (ht : r.μ*p7000*b < (Γ.card:ℚ)) (hk : (E:ℚ) ≤ p7000*b*v) :
    (m:ℚ) ≤ (r.L+r.α)*d+r.β*v := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg E) hk)
    (by have h₁ : 0 < (p7000:ℚ) := by norm_num [p7000]
        positivity)
  have hm : (0:ℚ) < m := by positivity
  by_cases ha : (m:ℚ) ≤ r.L*d
  · linarith only [ha,mul_nonneg p.α (Nat.cast_nonneg (α:=ℚ) d),mul_nonneg p.β.le hv]
  have hx : 0 < (m:ℚ)-r.L*d := sub_pos.mpr (lt_of_not_ge ha)
  have hu : r.L*d/m < 1 := (div_lt_one hm).mpr (lt_of_not_ge ha)
  rcases p.Lbound with hOld | ⟨hNew,hα,hdisc⟩
  case inr =>
    by_cases hbnd : (m:ℚ) ≤ (r.L+r.α)*d
    · exact hbnd.trans (le_add_of_nonneg_right (mul_nonneg p.β.le hv))
    have hq : na7W h ≤ r.L :=
      (div_le_iff₀ (by unfold p7000; norm_num : (0:ℚ) < 134/1000*p7000)).mpr hNew
    have hd₀ : (0:ℚ) ≤ d := Nat.cast_nonneg _
    have hlim : na7W h*d ≤ 1/2 * (m:ℚ) := by
      linarith only [mul_le_mul_of_nonneg_right hq hd₀,mul_le_mul_of_nonneg_right hα hd₀,hbnd]
    have hmd : na7W h*d/m ≤ r.L*d/m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hd₀) hm.le
    have hz := v₁ pk hl hh hs hp hlim hf he hd hc
    have hm₁ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
    have hknee : cost na8H ≤ 10000001/1000000 := by norm_num [cost,na8H]
    have hc' : cost (max na8H (na7W h*d/m)) ≤
        max (10000001/1000000) (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) := by
      rcases le_total (na7W h*d/m) na8H with h₀|h₀
      · rw [max_eq_left h₀]
        exact hknee.trans (le_max_left ..)
      rw [max_eq_right h₀]
      apply (cost_mono hmd hu).trans
      exact max_le_max (by norm_num : (89/10:ℚ) ≤ 10000001/1000000) le_rfl
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hd₀) (Nat.cast_nonneg (α:=ℚ) E)
    have h₂ := (hm₁.trans hz).trans (add_le_add h₁ le_rfl)
    have hnn := (cost_pos ((max_lt (by norm_num [na8H]) (hmd.trans_lt hu)) :
      max na8H (na7W h*d/m) < 1)).le.trans hc'
    have h₃ := adjust hd₀ hb' hm hk h₂ hnn
    rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (10000001/1000000:ℚ) with hflat|hcurve
    · rw [max_eq_left hflat] at h₃
      exact p.flat_balanced hdisc hd₀ hm h₃
    rw [max_eq_right hcurve] at h₃
    have h₄ := unscale hm hx (by ring) h₃
    have h₅ := p.ceiling hd₀ hx h₄
    linarith only [h₅]
  have hr := radius_cap (d:=d) hp hOld
  have hz := v₀ pk hl hh hs hp (hr.trans_lt hu) hf he hd hc
  have h₀ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hu) (Nat.cast_nonneg (α:=ℚ) d))
    (Nat.cast_nonneg (α:=ℚ) E)
  have h₂ := (h₀.trans hz).trans (add_le_add h₁ le_rfl)
  have h₃ := adjust (Nat.cast_nonneg d) hb' hm hk h₂ (cost_pos hu).le
  rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (89/10:ℚ) with hflat|hcurve
  · rw [cost,max_eq_left hflat] at h₃
    have h₄ := p.flat_bound (Nat.cast_nonneg d) hm h₃
    linarith only [h₄]
  rw [cost,max_eq_right hcurve] at h₃
  have h₄ := unscale hm hx (by ring) h₃
  have h₅ := p.ceiling (Nat.cast_nonneg d) hx h₄
  linarith only [h₅]
end
/- AtlasRayLayer71 -/
section
theorem Fits.layers_le(u:Fits r q h):
  layers g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 have hu:=sections_le _ _ _ _ _ hQ
 rw[boxSpace,mem_restrictSupport_iff] at hu
 apply mem_bin.mpr
 intro e he
 obtain⟨hd,hw,hs⟩:=hu he
 change e 0+e 1+e 2≤88021 at hd
 change e 1+2*e 2≤28892 at hw
 have ha:e 3≤q.a*q.A-1:=hs 0
 have hb:e 4≤q.b*q.B-1:=hs 1
 have hp:=Nat.mul_pos u.a u.A
 have hp':=Nat.mul_pos u.b u.B
 simp only[allowed,mul_zero,add_zero]
 omega
structure LayerCaps(q:Tray) (i j d w A B τ:ℕ):Prop where
 rank_le:j≤τ
 degree_le:τ≤w/2
 pos:0<q.y
 le:q.y≤q.x
 jd:j≤d
 jw:2*j≤w
 total:d+q.x*i=88021
 index:w+q.y*i=28892
 left:A+q.a*i<q.a*q.A
 right:B+q.b*i<q.b*q.B
variable{A₀ B₀:ℕ}
theorem Law.sizes(l:Law F J N D G)(hn:¬F∣Q)
  (hj:(vertical F Q).rootMultiplicity G=j)(hq:Q∈bin (tray F A₀ B₀) i 0):
  ∃d w A B,LayerCaps (tray F A₀ B₀) i j d w A B (vertical F Q).natDegree∧Dims Q d w A B:=by
 have hn':Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 let q:=tray F A₀ B₀
 have hd:=mem_bin.mp hq
 obtain⟨e,he⟩:=support_nonempty.mpr hn'
 have hu:allowed q i 0 e:=hd e he
 unfold allowed at hu
 let d:=88021-q.x*i
 let w:=28892-q.y*i
 let A:=q.a*q.A-q.a*i-1
 let B:=q.b*q.B-q.b*i-1
 have hD:Dims Q d w A B:=by
  intro a ha
  have h₀:allowed q i 0 a:=hd a ha
  unfold allowed at h₀
  unfold d w A B
  omega
 have hj':j≤degreeOf 2 Q:=hj ▸ l.root_le hn
 have h₂:degreeOf 2 Q≤d:=degreeOf_le_iff.mpr fun a ha=>by
  have:=(hD a ha).1
  omega
 have h₃:degreeOf 2 Q≤w/2:=hD.bound
 refine⟨d,w,A,B,?_,hD⟩
 change LayerCaps q i j d w A B (vertical F Q).natDegree
 have hs:j≤(vertical F Q).natDegree:=hj ▸ l.root_degree hn
 have hc:(vertical F Q).natDegree≤degreeOf 2 Q:=
  Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)
 refine⟨hs,hc.trans h₃,l.balance.positive,l.balance.ordered,by omega,by omega,?_,?_,?_,?_⟩ <;>
  dsimp only[d,w,A,B]<;>omega
end
/- AtlasRayCaps71 -/
section
def boundK(q:Tray)(i j τ:ℕ):ℚ:=
 (τ:ℚ)-j
def boundX(q:Tray)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*boundK q i j τ
def boundV(q:Tray)(i j τ:ℕ):ℚ:=
 let y:ℚ:=q.y
 y*q.B+28892+1-2*y*i-2*j+(2*y-1)*boundK q i j τ
def sizesAt(q:Tray)(d w A B j τ:ℕ):Fin 3→ℕ:=
 verticalLimits q.x q.y q.a q.b d w A B j τ
theorem LayerCaps.k(a:LayerCaps q i j d w A B τ):
  ((τ-j:ℕ):ℚ)≤boundK q i j τ:=by
 rw[boundK,Nat.cast_sub a.rank_le]
theorem LayerCaps.first_bound(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  sizesAt q d w A B j τ 1<p7000:=by
 have hw:w≤28892:=by have:=a.index;omega
 have hs:(τ-j)≤14446:=by have:=a.degree_le;omega
 have ht:A≤q.a*q.A:=by have:=a.left;omega
 have hy:1≤q.y:=a.pos
 change q.y*(A+q.a*(τ-j))+q.a*(w-2*j+(q.y-1)*(τ-j))<p7000
 refine lt_of_le_of_lt ?_ p.first
 calc
  _≤q.y*(q.a*q.A+q.a*14446)+q.a*(28892+(q.y-1)*14446):=
   Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)))
  _=_:=by
   rw[show 2*q.y-1=q.y+(q.y-1) by omega]
   ring
end
/- AtlasRayWidth71 -/
section
theorem LayerCaps.width(a:LayerCaps q i j d w A B τ):
  (sizesAt q d w A B j τ 0:ℚ)≤boundX q i j τ:=by
 have ht:(d:ℚ)+q.x*i=88021:=by exact_mod_cast a.total
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hx:1≤q.x:=a.pos.trans_le a.le
 have hy:1≤q.y:=a.pos
 have h₀:0≤(q.x:ℚ)-q.y:=sub_nonneg.mpr (by exact_mod_cast a.le)
 have h₁:0≤(q.x:ℚ)-1:=sub_nonneg.mpr (by exact_mod_cast hx)
 have h₂:0≤(q.y:ℚ)-1:=sub_nonneg.mpr (by exact_mod_cast hy)
 have h₃:0≤(2:ℚ)*q.x*q.y-(q.y:ℚ)^2-q.x:=by
  linarith only[mul_nonneg h₀ h₂,mul_nonneg (Nat.cast_nonneg (α:=ℚ) q.y) h₁]
 change ((q.y*(d-j+(q.x-1)*(τ-j))+(q.x-q.y)*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)≤_
 dsimp only[boundX]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jd,Nat.cast_sub hx,Nat.cast_sub a.le,Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,congrArg (fun z:ℚ=>q.y*z) ht,congrArg (fun z:ℚ=>((q.x:ℚ)-q.y)*z) hw]
theorem LayerCaps.height(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  (sizesAt q d w A B j τ 2:ℚ)+1≤q.b*boundV q i j τ:=by
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hB:(B:ℚ)+q.b*i≤q.b*q.B:=by exact_mod_cast a.right.le
 have hy:1≤q.y:=a.pos
 have h₁:1≤(q.b:ℚ):=by exact_mod_cast p.b
 have h₂:1≤(q.y:ℚ):=by exact_mod_cast hy
 have h₃:0≤(q.b:ℚ)*(2*q.y-1):=mul_nonneg (by positivity) (by linarith)
 change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1≤_
 dsimp only[boundV]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,h₁,congrArg (fun z:ℚ=>q.b*z) hw,
  mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q.y)]
theorem LayerCaps.combined(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  ((sizesAt q d w A B j τ 1+p7000*sizesAt q d w A B j τ 2:ℕ):ℚ)≤p7000*q.b*boundV q i j τ:=by
 have hp:0<(p7000:ℚ):=by norm_num[p7000]
 have ht:(sizesAt q d w A B j τ 1:ℚ)≤p7000:=by exact_mod_cast (a.first_bound p).le
 rw[Nat.cast_add,Nat.cast_mul]
 linarith only[ht,mul_le_mul_of_nonneg_left (a.height p) hp.le]
end
/- AtlasRayMean71 -/
section
theorem cover_steps(h n i j:ℕ):
  ∃m:ℕ,n+1≤3*h*(i+j)+(47294+h)*m ∧
   (0< m→3*h*(i+j)+(47294+h)*(m-1)<n+1):=by
 have ex:∃m:ℕ,n+1≤3*h*(i+j)+(47294+h)*m:=by
  exact⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0<47294+h by omega))
   (Nat.le_add_left ..)⟩
 refine⟨Nat.find ex,Nat.find_spec ex,?_⟩
 intro h₀
 exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex-1<Nat.find ex by omega))
theorem LayerCaps.vpos(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  0≤boundV q i j τ:=by
 have hp:0<(q.b:ℚ):=by exact_mod_cast p.b
 exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem LayerCaps.finish(a:LayerCaps q i j d w A B τ)(p:Fits r q h)
  (hc:n+1≤3*h*(i+j)+(47294+h)*m)
  (hm:0< m→(m:ℚ)≤(r.L+r.α)*sizesAt q d w A B j τ 0+r.β*boundV q i j τ):
  (n+1:ℚ)≤(3*h:ℚ)*envelope r q i j τ:=by
 have h₀:(n+1:ℚ)≤(3*h:ℚ)*(i+j)+(47294+h:ℚ)*m:=by exact_mod_cast hc
 have hp:=a.vpos p
 have hs:0≤r.L+r.α:=add_nonneg p.Lpos.le p.α
 have h₁:(m:ℚ)≤(r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ:=by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
  rcases Nat.eq_zero_or_pos m with h|h
  · rw[h,Nat.cast_zero]
    exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
  exact hm h
 have h₂:=mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
 have h₃:=mul_le_mul_of_nonneg_left h₁
  (show 0≤r.e*(3*h) by exact(le_trans (by positivity) p.ebound))
 change (n+1:ℚ)≤(3*h:ℚ)*(i+(j:ℚ)+r.e*((r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ))
 linarith only[h₀,h₂,h₃]
end
/- AtlasRayOrder71 -/
section
theorem order_price(v:ValuePrice)(v₁:NarrowValue):OrderPrice:=by
 intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
 let j:=(vertical F Q).rootMultiplicity G
 obtain⟨d',w,A',B',c,hD⟩:=l.sizes hn (show(vertical F Q).rootMultiplicity G=j from rfl)
  (success_le p u.layers_le i hq)
 obtain⟨m,hm,hstep⟩:=cover_steps h n i j
 apply c.finish u hm
 intro hpos
 have hw:w/2<p7000:=by have:=c.index;unfold p7000;omega
 obtain⟨f,hf,hb,hV⟩:=l.vertical_sweep hD hn hw (show(vertical F Q).rootMultiplicity G=j from rfl)
  (show 3*h≤47294+h by omega) (hstep hpos)
 have h₀:∀k,degreeOf k f≤ sizesAt (tray F A B) d' w A' B' j (vertical F Q).natDegree k:=hb
 obtain⟨hc,he,hd⟩:=collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
 refine u.measure v v₁ pk hl hh hs hpos hc
  (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
  (hd.trans (h₀ 0)) ?_ u.b ht (c.combined u)
 intro z he'
 apply collapse_order (seeds_eq g s z)
 apply hV _ (hz z he')
 change F^i*Q∈layers g s t h (planeA F*A) (planeB F*B) n at hq
 exact hq.2 _ ⟨z,hs he',rfl⟩
end
end Iris71.Geo.Radial
end
/- AtlasWide71 -/
noncomputable section
namespace Atlas71.Physical.Free
set_option backward.isDefEq.respectTransparency false
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable{h i j:ℕ}{U:Submodule L Source2}
variable{A₀ B₀:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
def layer(A₀ B₀:ℕ)(U:Submodule L Source2)(h i:ℕ):Submodule L Source2:=
 TriWeightedAmbient 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (horizon h-i)⊓U
instance finite_layer (A₀ B₀:ℕ) (U:Submodule L Source2) (h i:ℕ):Module.Finite L (layer A₀ B₀ U h i):=by
 unfold layer
 have hf:Module.Finite L (TriWeightedAmbient 88021 28892 28892 (28892/2) A₀
  B₀ (131071+h) (horizon h-i)):=(triWeightedAmbient_finite_and_finrank 88021 28892 28892 (28892/2) A₀
  B₀ (131071+h) (horizon h-i)).1
 exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
  (S₂:=TriWeightedAmbient 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (horizon h-i)) inf_le_left
theorem layer_le(hij:i≤j):layer A₀ B₀ U h j≤layer A₀ B₀ U h i:=by
 exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish(U:Submodule L Source2)(h:ℕ):layer A₀ B₀ U h (horizon h)= ⊥ := by
 apply le_bot_iff.mp
 intro P hp
 apply(Submodule.mem_bot _).mpr
 have ht:=hp.1
 rw[Nat.sub_self] at ht
 exact empty_amb (by omega) ht
def drop(A₀ B₀:ℕ)(U:Submodule L Source2)(h i:ℕ):=
 finrank L (layer A₀ B₀ U h i)-finrank L (layer A₀ B₀ U h (i+1))
theorem drops(U:Submodule L Source2)(h n:ℕ):
  (∑i∈range n,drop A₀ B₀ U h i)+finrank L (layer A₀ B₀ U h n)=finrank L (layer A₀ B₀ U h 0):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
  exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum(U:Submodule L Source2)(h:ℕ):
  ∑i∈range (horizon h),drop A₀ B₀ U h i=finrank L (layer A₀ B₀ U h 0):=by
 have hx:=drops (A₀:=A₀) (B₀:=B₀) U h (horizon h)
 rw[vanish,finrank_bot,add_zero] at hx
 exact hx
theorem choose_layer(hi:i<horizon h):
  ∃f:Fin (drop A₀ B₀ U h i)→ Source2,(∀a,f a∈layer A₀ B₀ U h i) ∧
   LinearIndependent BaseField (fun a (j l:ℕ)=>slice (f a) j l):=by
 let W:=horizon h-(i+1)
 let T:=Amb 88021 28892 A₀ B₀ (131071+h)
 have le:layer A₀ B₀ U h i≤T (W+1):=by
  rw[show W+1=horizon h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=split_basis (E:=L) (M:=Source2) (layer A₀ B₀ U h i) (T W)
 have li:=free_layer (fun a=>le (hf a)) ht
 have eq:layer A₀ B₀ U h i⊓T W=layer A₀ B₀ U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop A₀ B₀ U h i=n by unfold drop;omega]
 exact⟨f,hf,li⟩
open MvPolynomial (mem_restrictSupport_iff)
open Iris71.Geo (slots)
open Koala7000.FloorBeforeFrob (sourceToPoly5_caps)
variable{P:Source2}
theorem entry_box(hp:P∈layer A₀ B₀ U h i):
  entry P∈boxSpace slots BaseField 88021 28892 ![A₀,B₀]:=by
 have hh:=sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
 apply(mem_restrictSupport_iff _).mpr
 intro r hr
 obtain⟨hd,_,hw,ha,hb⟩:=box5 (d:=88021) (w:=28892) (t:=28892)
  (u:=28892/2) (a:=A₀) (b:=B₀) hh hr
 refine⟨hd,hw,?_⟩
 intro j;fin_cases j
 · exact ha
 · exact hb
end Atlas71.Physical.Free
end
/- AtlasWideSupply71 -/
noncomputable section
namespace Atlas71.Physical.Free
set_option backward.isDefEq.respectTransparency false
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}
variable{a h:ℕ}{w:K}{U:Submodule L Source2}
variable{A₀ B₀:ℕ}
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
-- Include the gain from omitting terms near the boundary of the ambient support.
def fund(A₀ B₀ h:ℕ):ℤ:=
 balance h 64489 178363 (131071+h) 88021 28892 28892 (28892/2) 0 0 A₀ B₀ +
  ((A₀:ℤ)+1)*(B₀+1)*(6844299300705246703-3055804369439330*h)
theorem crop_value(h:ℕ)(hi:h≤5433):
  Atlas71.Crop.rebate 64489 88021 28892 4747 (131071+h-2*h) (64489*178363) 0 =
  36*(6844299300705246703-3055804369439330*(h:ℤ))+12:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold Atlas71.Crop.rebate Atlas71.Crop.locBase Atlas71.Crop.ambBase
 rw[hc]
 push_cast [Nat.cast_sub (show 2*h≤131071+h by omega)]
 ring
structure Donor(A₀ B₀:ℕ) (g:Decoders) (w:K) (t:Finset K) (h:ℕ) (U:Submodule L Source2):Prop where
 lo:980≤h
 hi:h≤5433
 rank:fund A₀ B₀ h≤(finrank L (layer A₀ B₀ U h 0):ℤ)
 contact:∀i<horizon h, ∀P∈layer A₀ B₀ U h i, ∀z∈t,
  ∀a b m:ℕ,(47294+h)*m+3*h*(a+b)≤ i →
   OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
theorem obtain_donor(A₀ B₀:ℕ)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178363≤(marks r (g z)).card)
  (ha₀:A₀<K1.p)(hb₀:B₀<K1.p)
  (lo:a+980≤B.natDegree)(hi:B.natDegree≤a+5433):
  ∃U,Donor A₀ B₀ g w t (B.natDegree-a) U:=by
 let h:=B.natDegree-a
 have hlo:980≤h:=by unfold h;omega
 have hhi:h≤5433:=by unfold h;omega
 obtain⟨Dpole,⟨Crt⟩,hnode,hres⟩:=Paired7101.charts c (c:=h) (Nat.sub_le _ _)
 let word:I→ L:=fun i=>algebraMap K L (r i)
 refine⟨allowed Crt word,hlo,hhi,?_,?_⟩
 · have hbound:=Atlas71.Crop.Diag.physical_rank_up (by omega:0<h)
    (by change h<2130706433;omega) Dpole Crt word 64489 178363 (131071+h)
    88021 28892 0 0 A₀ B₀ 4747
    (by decide) (by decide) (by decide) (by omega) (by omega)
   have hr:=crop_value h hhi
   rw[hr] at hbound
   change fund A₀ B₀ h≤(finrank L (layer A₀ B₀ (allowed Crt word) h 0):ℤ)
   unfold fund layer allowed horizon
   rw[Nat.sub_zero]
   linarith only[hbound,show 0≤((A₀:ℤ)+1)*(B₀+1) by positivity]
 intro i hi P hP z hz u v m hm
 have hdeg:(liftPoly (g z)).natDegree≤131071+h:=by
  rw[liftPoly,Polynomial.natDegree_map]
  have hh:=c.degree z hz
  unfold h
  omega
 have hit:∀j∈marks r (g z),(liftPoly (g z)).eval (nodeL j)=word j:=by
  intro j hj
  have he:=(Finset.mem_filter.mp hj).2
  dsimp only[liftPoly,nodeL,word]
  rw[Polynomial.eval_map_apply,he]
 obtain⟨ha,⟨hp,h₀⟩,h₁⟩:=hP
 apply two_order (τ:=47294+h) (a:=u) (b:=v) (v:=i) (r:=0) (l:=0) ha
  (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz) hit (hres z hz)
  hnode h₀ h₁ le_rfl le_rfl
 · omega
 · exact(Nat.sub_add_cancel hi.le).le
 · exact hm
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Iris71.Geo (physicalPoint slots Ω)
open scoped Classical
variable{i m b:ℕ}{P:Source2}{z:K}{d:Fin 5 →₀ ℕ}
theorem Donor.tag_support(s:Donor A₀ B₀ g w t h U)(hi:i<horizon h)(hp:P∈layer A₀ B₀ U h i)
  (hz:z∈t)(ht:tailSize d=m)
  (hm:(47294+h)*headSize d+3*h*(m+a+b)≤ i)
  (hd:d∈(around (physicalPoint g w z) (entry (mixed a b P))).support):False:=by
 have hx:i<6*p7000:=hi.trans (small_height s.hi)
 have hh:6≤3*h:=by have:=s.lo;omega
 induction m generalizing a b d with
 | zero=>
  have hm':headSize d<p7000:=by
   have h₀:=Nat.mul_le_mul_right (headSize d) (by omega:6≤47294+h)
   omega
  exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
 | succ m ih=>
  have hc:m+1<p7000:=by
   have h₀:=Nat.mul_le_mul_left (3*h) (by omega:m+1≤ m+1+a+b)
   have h₁:=Nat.mul_le_mul_right (m+1) hh
   omega
  unfold tailSize at ht
  by_cases hz₃:0<d 3
  · have hd':=remove_support hd hz₃ (by omega)
    rw[z_mixed] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[headSize] at hm ⊢
      rw[show m+(a+1)=m+1+a by omega];exact hm
  · have hd':=remove_support hd (by omega:0<d 4) (by omega)
    rw[v_mixed] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[headSize] at hm ⊢
      rw[show m+a+(b+1)=m+1+a+b by omega];exact hm
theorem Donor.level_order(s:Donor A₀ B₀ g w t h U)(hi:i<horizon h)(hp:P∈layer A₀ B₀ U h i)
  (hz:z∈t):
  WOrd (loadWeights (47294+h) (3*h)) (physicalPoint g w z) (entry P) (i+1):=by
 intro d hd
 rw[weight_formula]
 by_contra! hc
 exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical.Free
end
/- AtlasWideTotal71 -/
noncomputable section
namespace Atlas71.Physical.Free
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71.Geo
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Module Finset
open scoped Classical
variable{A B h i:ℕ}{U:Submodule L Source2}
variable{g:Decoders}{w:K}{t:Finset K}
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
def estimate(h A B:ℕ):ℤ:=
 A*(B:ℤ)*(780079934180017378*h-219987801041508516925) -
  ((A:ℤ)+B)*h*15246162770275635472367
theorem earned(h A B:ℕ):
  estimate h (A+1) (B+1)≤fund A B h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold estimate fund balance
 rw[units,count,degree,income,rank,hc]
 push_cast
 linarith only[mul_le_mul_of_nonneg_left loss
  (show 0≤((A:ℤ)+1+(B+1))*h by positivity)]
theorem estimate_rat(hh:0<h)(ha:0<A)(hb:0<B):
  ((57711357/100000000:ℚ)-162749920/(1000000*h) -
   (12814346/100000000)*(88021/A+88021/B))*(h*88021)*(A*B*15356474362984) ≤
    (estimate h A B:ℚ):=by
 unfold estimate
 push_cast
 field_simp
<;>ring_nf
<;>linarith only[show 0≤(A:ℚ)*B*h by positivity,show 0≤(A:ℚ)*B by positivity,
   show 0≤(A:ℚ)*h by positivity,show 0≤(B:ℚ)*h by positivity]
theorem Donor.grade(s:Donor (A-1) (B-1) g w t h U)(hi:i<horizon h):
  drop (A-1) (B-1) U h i≤finrank Ω (Radial.layers g w t h A B i):=by
 obtain⟨p,hp,li⟩:=choose_layer (A₀:=A-1) (B₀:=B-1) (U:=U) hi
 refine sections_rank slots ![A-1,B-1] (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
  (entry_independent li) (fun j=>entry_box (hp j)) ?_
 rintro j _ ⟨z,hz,rfl⟩
 exact⟨physicalPoint g w z,rfl,s.level_order hi (hp j) hz⟩
theorem supply_price:Radial.SupplyPrice7101:=by
 intro g w t h A B pk lo hi ha ha' hb hb'
 obtain⟨r,B₁,V,F,a,c,hc,he,_⟩:=pk
 obtain⟨U,s⟩:=obtain_donor (A-1) (B-1) c hc (by exact(Nat.sub_le _ _).trans_lt ha')
  (by exact(Nat.sub_le _ _).trans_lt hb') (by omega) (by omega)
 rw[show B₁.natDegree-a=h by omega] at s
 have hx:=earned h (A-1) (B-1)
 rw[Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at hx
 have he':=hx.trans s.rank
 rw[←full_sum] at he'
 refine(estimate_rat (by omega:0<h) ha hb).trans ?_
 have he'':=Int.cast_le (R:=ℚ) |>.mpr he'
 rw[Int.cast_natCast,Nat.cast_sum] at he''
 exact he''.trans (sum_le_sum (fun i hi=>Nat.cast_le.mpr (s.grade (mem_range.mp hi))))
end Atlas71.Physical.Free
end
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:Decoders}{w:K}
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
/- AtlasRadClip71 -/
section
variable{a b u v r c:ℚ}
def meter(c b x:ℚ):=min b x*(min b x-c*b)
theorem Band.meter_upper(h₀:Band u c)(hb:0≤b)(r:ℚ):
  meter c b r≤r*(r-c*b):=by
 unfold meter
 rcases le_total r b with h|h
 · rw[min_eq_right h]
 rw[min_eq_left h]
 have hc:0≤b-c*b:=by nlinarith only[mul_le_mul_of_nonneg_right h₀.peak.le hb]
 exact mul_le_mul h (by linarith) hc (hb.trans h)
theorem Band.combine(h₀:Band u c)(hb:0≤b)(hv:0≤v)(hr:0≤r):
  meter c b (v+r)≤ meter c b v+meter c b r+2*v*r:=by
 have hx:min b (v+r)=min b (min b v+min b r):=by
  rcases le_total v b with a|a
  · rw[min_eq_right a]
    rcases le_total r b with h|h
    · rw[min_eq_right h]
    rw[min_eq_left h,min_eq_left (by linarith:b≤v+r),min_eq_left (by linarith:b≤v+b)]
  rw[min_eq_left a,min_eq_left (by linarith:b≤v+r),
   min_eq_left (le_add_of_nonneg_right (le_min hb hr))]
 have hm:meter c b (v+r)=meter c b (min b v+min b r):=by unfold meter;rw[hx]
 rw[hm]
 refine(h₀.meter_upper hb _).trans ?_
 unfold meter
 linarith only[mul_le_mul (min_le_right b v) (min_le_right b r) (le_min hb hr) hv]
theorem Band.light(h₀:Band u c)(hb:0≤b)(ha:0≤a)(hv:0≤v)
  (hl:a≤c*b):
  meter c b (a*v)≤a^2*(v*(v-1)):=by
 refine(h₀.meter_upper hb _).trans ?_
 linarith only[mul_le_mul_of_nonneg_right hl (mul_nonneg ha hv)]
theorem Band.heavy(h₀:Band u c)(hb:0<b)(hk:a≤b)(hl:c*b<a)(n:ℕ):
  meter c b (a*(n:ℚ))≤(if 0<n then a*(a-c*b) else 0) +
   b*(b-a)*((n:ℚ)*(n-1)):=by
 rcases Nat.eq_zero_or_pos n with rfl|hn
 · simp[meter,min_eq_right hb.le]
 rw[ite_eq_left hn]
 rcases (show 1≤n from hn).eq_or_lt with h|h
 · rw[←h,Nat.cast_one,mul_one,meter,min_eq_right hk]
   simp
 have ha:=(mul_pos h₀.pos hb).trans hl
 have ht:2≤(n:ℚ):=by exact_mod_cast h
 have hx:b≤a*n:=by
  linarith only[mul_le_mul_of_nonneg_right h₀.base hb.le,hl,
   mul_le_mul_of_nonneg_left ht ha.le,hb]
 rw[meter,min_eq_left hx]
 have hh:2≤(n:ℚ)*(n-1):=by nlinarith
 have hv:0≤c*b:=(mul_pos h₀.pos hb).le
 have he:=mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le (sub_nonneg.mpr hk))
 linarith only[he,mul_nonneg (sub_nonneg.mpr hk) (show 0≤b-a+c*b by linarith)]
theorem reduce_power(hb:0<b)(ha:0≤a)(c:ℚ)(n:ℕ):
  meter c b (a*n)=meter c b (min b a*n):=by
 rcases le_total a b with h|h
 · rw[min_eq_right h]
 rw[min_eq_left h]
 rcases Nat.eq_zero_or_pos n with rfl|hn
 · simp
 have hh:1≤(n:ℚ):=by exact_mod_cast hn
 have hn₁:=le_mul_of_one_le_right ha hh
 have hn₂:=le_mul_of_one_le_right hb.le hh
 unfold meter
 rw[min_eq_left (h.trans hn₁),min_eq_left hn₂]
end
/- AtlasRadOrd71 -/
section
open MvPolynomial (mem_support_iff degreeOf_le_iff)
def ord(x:Fin 2→Ω)(f:W₂):=lowest (fun _=>1) (around x f)
theorem thick_ord(hf:f≠0):f∈thick x i↔i≤ord x f:=by
 rw[in_thick,ord,←WOrd.iff_lowest hf]
 unfold WOrd
 simp only[←Finsupp.degree_eq_weight_one]
 constructor
 · exact fun h a ha=>le_of_not_gt fun hh=>mem_support_iff.mp ha (h a hh)
 exact fun h a ha=>Classical.byContradiction fun hh=>ha.not_ge (h a (mem_support_iff.mpr hh))
theorem ord_pos(hf:f≠0):0<ord x f↔aeval x f=0:=by
 rw[←thick_one,thick_ord hf]
 rfl
theorem ord_prod(hf:f≠0)(hq:q≠0)(x:Fin 2→Ω):
  ord x (f*q)= ord x f+ord x q:=by
 unfold ord
 rw[map_mul]
 exact lowest_mul _ ((map_ne_zero_iff _ (around_injective x)).mpr hf)
  ((map_ne_zero_iff _ (around_injective x)).mpr hq)
theorem ord_pow(hf:f≠0)(x:Fin 2→Ω)(k:ℕ):
  ord x (f^k)=k*ord x f:=by
 induction k with
 | zero=>
  rw[pow_zero,zero_mul]
  exact Nat.eq_zero_of_not_pos fun h=>one_ne_zero
   ((map_one _).symm.trans ((ord_pos one_ne_zero).mp h))
 | succ k ih=>rw[pow_succ,ord_prod (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
def entry(f:W₂):G (Fin 2):=fun i=>degreeOf i f
theorem rectangle(f:W₂):f∈cube Ω (entry f):=
 (MvPolynomial.mem_restrictSupport_iff Ω).mpr fun _ hv i=>degreeOf_le_iff.mp le_rfl _ hv
def length(f:W₂):ℚ:=degreeOf 0 f
def depth(f:W₂):ℚ:=degreeOf 1 f
def area(f:W₂):ℚ:=length f*depth f
theorem cross(hi:Set.InjOn X₀ (Δ:Set K))(hf:f≠0)(hh:q≠0)(hq:IsRelPrime f q):
  ∑z∈Δ,(ord (X₀ z) f:ℚ)*ord (X₀ z) q≤length f*depth q+depth f*length q:=by
 have hx:=box_intersection (r:=fun z=>ord (X₀ z) f) (s:=fun z=>ord (X₀ z) q) hi hf hq (rectangle f) (rectangle q)
  (fun _ _=>(thick_ord hf).mpr le_rfl)
  (fun _ _=>(thick_ord hh).mpr le_rfl)
 simpa only[entry,length,depth] using hx
theorem has_deriv(hf:Prime f):∃i,pderiv i f≠0:=by
 by_contra! hv
 obtain⟨q,hq⟩:=extract_power (p:=p7000) hv
 exact not_irreducible_pow (by decide:p7000≠1) (hq.symm ▸ hf.irreducible:Irreducible (q^p7000))
theorem diagonal(hi:Set.InjOn X₀ (Δ:Set K))(hf:Prime f):
  ∑z∈Δ,(ord (X₀ z) f:ℚ)*((ord (X₀ z) f:ℚ)-1)≤2*area f:=by
 obtain⟨i,hi'⟩:=has_deriv hf
 have hn:¬ f∣pderiv i f:=fun h=>
  (partial_smaller hi').not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hi')
 have he:pderiv i f∈cube Ω (entry f):=by
  apply(MvPolynomial.mem_restrictSupport_iff Ω).mpr
  intro m hm j
  exact(show m j≤(m+Finsupp.single i 1:Fin 2 →₀ ℕ) j by simp).trans
   (degreeOf_le_iff.mp le_rfl _ (support_partial hm))
 have hd (x:Fin 2→Ω):pderiv i f∈thick x (ord x f-1):=by
  rw[thick_ord hi']
  unfold ord
  rw[←WOrd.iff_lowest hi']
  exact((WOrd.iff_lowest (x:=x) (w:=fun _=>1) hf.ne_zero).mpr le_rfl).partial i
 have hh:=box_intersection hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hn) (rectangle f) he (r:=fun z=>ord (X₀ z) f)
  (s:=fun z=>ord (X₀ z) f-1) (fun _ _=>(thick_ord hf.ne_zero).mpr le_rfl) (fun z _=>hd _)
 refine le_trans (sum_le_sum fun z hz=> ?_) (hh.trans_eq ?_)
 · exact mul_le_mul_of_nonneg_left (by
    rw[sub_le_iff_le_add]
    exact_mod_cast (show ord (X₀ z) f≤ord (X₀ z) f-1+1 by omega)) (Nat.cast_nonneg _)
 unfold area length depth entry
 ring
end
section
variable{a b u v r c:ℚ}
variable{μ:ℚ}
/- AtlasRadScore71 -/
section
theorem length_nn(f:W₂):0≤length f:=Nat.cast_nonneg _
theorem depth_nn(f:W₂):0≤depth f:=Nat.cast_nonneg _
theorem area_nn(f:W₂):0≤area f:=mul_nonneg (length_nn f) (depth_nn f)
theorem length_mul(hf:f≠0)(hq:q≠0):length (f*q)=length f+length q:=by
 rw[length,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem depth_mul(hf:f≠0)(hq:q≠0):depth (f*q)=depth f+depth q:=by
 rw[depth,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem power_size(hf:f≠0)(k:ℕ):
  length (f^k)=k*length f∧depth (f^k)=k*depth f:=by
 induction k with
 | zero=>simp[length,depth]
 | succ k ih=>
  rw[pow_succ,length_mul (pow_ne_zero _ hf) hf,depth_mul (pow_ne_zero _ hf) hf,ih.1,ih.2]
  push_cast
  constructor<;>ring
def PointPrice(X₀:K→Fin 2→Ω)(Δ:Finset K)(μ:ℚ):=
 ∀f:W₂,Prime f→μ*depth f<1 →
  ∑z∈Δ,(if 0<ord (X₀ z) f then (1:ℚ) else 0) ≤
   cost (μ*depth f)*area f+(length f+depth f)
def score(X₀:K→Fin 2→Ω)(Δ:Finset K)(c b:ℚ)(f:W₂):=
 ∑z∈Δ,meter c b (ord (X₀ z) f)
def bill(c b:ℚ)(f:W₂):=2*area f+(1-c)*b*(length f+depth f)
theorem score_unit(h₀:Band u c)(hb:0≤b)(hf:IsUnit f):
  score X₀ Δ c b f≤bill c b f:=by
 have he (z:K):ord (X₀ z) f=0:=by
  apply Nat.eq_zero_of_not_pos
  rw[ord_pos hf.ne_zero]
  exact(hf.map (aeval (X₀ z))).ne_zero
 simp only[score,he,Nat.cast_zero,meter,min_eq_right hb,zero_mul,sum_const_zero]
 exact add_nonneg (mul_nonneg (by norm_num) (area_nn f)) (mul_nonneg
  (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb) (add_nonneg (length_nn f) (depth_nn f)))
theorem score_product(hi:Set.InjOn X₀ (Δ:Set K))(h₀:Band u c)
  (hb:0≤b)(hf:f≠0)(hq:q≠0)(hn:IsRelPrime f q)
  (h₁:score X₀ Δ c b f≤bill c b f)(h₂:score X₀ Δ c b q≤bill c b q):
  score X₀ Δ c b (f*q)≤bill c b (f*q):=by
 have hx:=cross hi hf hq hn
 have hu (z:K) (_:z∈Δ):
   meter c b (ord (X₀ z) (f*q))≤ meter c b (ord (X₀ z) f) +
    meter c b (ord (X₀ z) q)+2*((ord (X₀ z) f:ℚ)*ord (X₀ z) q):=by
  rw[ord_prod hf hq,Nat.cast_add,←mul_assoc]
  exact h₀.combine hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 refine(sum_le_sum hu).trans ?_
 simp only[sum_add_distrib,←mul_sum]
 unfold score bill area at *
 rw[length_mul hf hq,depth_mul hf hq]
 linarith only[h₁,h₂,hx]
end
/- AtlasRadPower71 -/
section
def allowance(c b a:ℚ)(f:W₂):=2*a^2*area f+(1-c)*b*a*(length f+depth f)
theorem allowance_mono(h₀:Band u c)(hb:0<b)(ha:0≤a)(hk:a≤r)(f:W₂):
  allowance c b a f≤allowance c b r f:=by
 have:=area_nn f
 have:=length_nn f
 have:=depth_nn f
 have:=sub_nonneg.mpr h₀.peak.le
 unfold allowance
 gcongr
theorem allowance_of_power(hf:f≠0)(k:ℕ):
  allowance c b k f=bill c b (f^k):=by
 unfold allowance bill area
 rw[(power_size hf k).1,(power_size hf k).2]
 ring
theorem prime_meter(hi:Set.InjOn X₀ (Δ:Set K))(h₀:Band u c)
  (hb:0<b)(hc:PointPrice X₀ Δ μ)(hf:Prime f)
  (ha:0≤a)(hk:a≤b)(hd:μ*depth f*a≤u*b):
  (∑z∈Δ,meter c b (a*(ord (X₀ z) f:ℚ)))≤allowance c b a f:=by
 have hL:=add_nonneg (length_nn f) (depth_nn f)
 have hD:=diagonal hi hf
 have hA:=area_nn f
 rcases le_or_gt a (c*b) with hl|hl
 · refine(sum_le_sum (fun z (_:z∈Δ)=>h₀.light hb.le ha
    (Nat.cast_nonneg (α:=ℚ) (ord (X₀ z) f)) hl)).trans ?_
   rw[←mul_sum]
   refine(mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
   unfold allowance
   linarith only[mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le) ha) hL]
 obtain⟨hu,he⟩:=h₀.power hb hk hl hd
 have hp:=hc _ hf hu
 have h₁ (z:K) (_:z∈Δ):=h₀.heavy hb hk hl (ord (X₀ z) f)
 refine(sum_le_sum h₁).trans ?_
 rw[sum_add_distrib,←mul_sum]
 have hs: ∑z∈Δ,(if 0<ord (X₀ z) f then a*(a-c*b) else 0) =
   a*(a-c*b) * ∑z∈Δ,(if 0<ord (X₀ z) f then (1:ℚ) else 0):=by
  rw[mul_sum]
  simp
 rw[hs]
 refine(add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
  (mul_le_mul_of_nonneg_left hD (mul_nonneg hb.le (sub_nonneg.mpr hk)))).trans ?_
 unfold allowance
 linarith only[mul_le_mul_of_nonneg_right he hA,
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]
theorem power_meter(hi:Set.InjOn X₀ (Δ:Set K))(h₀:Band u c)
  (hb:0<b)(hc:PointPrice X₀ Δ μ)(hf:Prime f)(hm:0≤μ)
  (hd:μ*depth (f^k)≤u*b):score X₀ Δ c b (f^k)≤bill c b (f^k):=by
 rw[←allowance_of_power hf.ne_zero]
 let a:=min b (k:ℚ)
 have ha:0≤a:=le_min hb.le (Nat.cast_nonneg _)
 have hk:a≤k:=min_le_right _ _
 rw[(power_size hf.ne_zero k).2,←mul_assoc,mul_right_comm] at hd
 have he:=(mul_le_mul_of_nonneg_left hk (mul_nonneg hm (depth_nn f))).trans hd
 refine le_trans ?_ (allowance_mono h₀ hb ha hk f)
 refine le_trans (le_of_eq ?_) (prime_meter hi h₀ hb hc hf ha (min_le_left _ _) he)
 apply sum_congr rfl
 intro z _
 rw[ord_pow hf.ne_zero,Nat.cast_mul]
 exact reduce_power hb (Nat.cast_nonneg _) _ _
end
/- AtlasRadBill71 -/
section
theorem score_bound(hi:Set.InjOn X₀ (Δ:Set K))(h₀:Band u c)
  (hb:0<b)(hc:PointPrice X₀ Δ μ)(hm:0≤μ)
  (hf:f≠0)(hd:μ*depth f≤u*b):score X₀ Δ c b f≤bill c b f:=by
 induction f using UniqueFactorizationMonoid.induction_on_coprime with
 | h0=>exact(hf rfl).elim
 | h1 hx=>exact score_unit h₀ hb.le hx
 | hpr i hp=>exact power_meter hi h₀ hb hc hp hm hd
 | @hcp x y hq hx hy=>
  have h₁:=left_ne_zero_of_mul hf
  have h₂:=right_ne_zero_of_mul hf
  rw[depth_mul h₁ h₂,mul_add] at hd
  exact score_product hi h₀ hb.le h₁ h₂ hq
   (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (depth_nn y))) hd))
   (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (depth_nn x))) hd))
theorem repeat_bound(hi:Set.InjOn X₀ (Δ:Set K))(hc:PointPrice X₀ Δ μ)
  (hm:0≤μ)(hp:0< m)(hl:u<1)(hu:μ*d≤u*m)
  (hf:f≠0)(ha:degreeOf 0 f≤e)(hd:degreeOf 1 f≤d)
  (hq:∀z∈Δ,f∈thick (X₀ z) m):
  (Δ.card:ℚ)*m^2≤cost u*d*e+(e+(d:ℚ))*m:=by
 have hb:(0:ℚ)< m:=by exact_mod_cast hp
 obtain⟨c,h₀⟩:=band (nonneg_of_mul_nonneg_left
  ((mul_nonneg hm (Nat.cast_nonneg _)).trans hu) hb) hl
 have hh:length f≤(e:ℚ):=Nat.cast_le.mpr ha
 have hv:depth f≤(d:ℚ):=Nat.cast_le.mpr hd
 have hz:=score_bound hi h₀ hb hc hm hf ((mul_le_mul_of_nonneg_left hv hm).trans hu)
 have he:score X₀ Δ c m f=Δ.card*((1-c)*(m:ℚ)^2):=by
  unfold score
  rw[←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro z hz
  simp only[meter,min_eq_left (Nat.cast_le (α:=ℚ) |>.mpr ((thick_ord hf).mp (hq z hz)))]
  ring
 rw[he] at hz
 have hr:area f≤(d:ℚ)*e:=by
  rw[mul_comm];exact mul_le_mul hh hv (depth_nn f) (Nat.cast_nonneg _)
 apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀.peak)
 unfold bill at hz
 linarith only[hz,hr,congrArg (fun t=>t*(d:ℚ)*e) h₀.ratio,
  mul_le_mul_of_nonneg_left (add_le_add hh hv) (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le)]
end
/- AtlasRadCeil71 -/
section
open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
def weight(h:ℕ):ℚ:=(9920+h)/((129/1000)*p7000:ℚ)
theorem weight_nn(h:ℕ):0≤weight h:=by unfold weight;positivity
theorem radius_eq(h d m:ℕ):radius h d m=weight h*d/m:=by
 rw[radius,weight,div_mul_eq_mul_div,div_div_eq_mul_div]
 ring
theorem lam_d(lo:980≤h)(hi:h≤5433)(d:ℕ):
  lamMode1 178363 (131071+h) (d,0,0,0)≤ max 18720360 ((9920+h)*d):=by
 simpa using Koala7014.IsolatedJet22J.lam_upper (s:=(d,0,0,0)) (Nat.zero_le d) lo hi
theorem weight_eps(hl:weight h*d<1):
  1000*((9920+h)*d)<129*p7000:=by
 rw[weight,div_mul_eq_mul_div] at hl
 have hp:(0:ℚ)<p7000:=by norm_num[p7000]
 have hr:(1000:ℚ)*((9920+h)*d)<129*p7000:=by
  have hv:=(div_lt_iff₀ (by positivity)).mp hl
  norm_num[p7000] at hv ⊢
  linarith
 exact_mod_cast hr
theorem eps(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1):
  1000*lamMode1 178363 (131071+h) (d,0,0,0)<129*p7000:=by
 have ha:=lam_d lo hi d
 have hb:=weight_eps hl
 unfold p7000 at *
 omega
theorem below_p(hl:weight h*d<1):d<p7000:=by
 have hx:=weight_eps hl
 nlinarith
theorem ceil_price{D N:ℕ}(hn:0<N)(hd:N≤D)(hu:u<1)
  (he:(N:ℚ)=(1-u)*D):
  (((40000*D*(D+N)+N*N-1)/(N*N):ℕ):ℚ)≤10000*cost u:=by
 let A:=(40000*D*(D+N)+N*N-1)/(N*N)
 have ha:A*(N*N)≤40000*D*(D+N)+N*N:=
  le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
 have hb:(A:ℚ)*((N:ℚ)*N)≤40000*(D:ℚ)*(D+N)+N*N:=by exact_mod_cast ha
 have hc:(N:ℚ)*N≤(D:ℚ)*N:=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)
 have hj:4*D^2+4001/1000*(D:ℚ)*N≤cost u*((N:ℚ)*N):=by
  rw[he,←sq,mul_pow,←mul_assoc]
  linarith only[mul_le_mul_of_nonneg_right (cost_curve hu) (sq_nonneg (D:ℚ))]
 have hx:(0:ℚ)<N:=Nat.cast_pos.mpr hn
 apply le_of_mul_le_mul_right _ (mul_pos hx hx)
 change (A:ℚ)*_≤_
 linarith only[hb,hc,hj,mul_nonneg (Nat.cast_nonneg (α:=ℚ) D) hx.le]
theorem ceil_price_of{D l:ℕ}(hx:1000*l<D)(hu:u<1)
  (hval:(1000:ℚ)*l≤u*D):
  let N:=D-1000*l
  (((40000*D*(D+N)+N*N-1)/(N*N):ℕ):ℚ)≤10000*cost u:=by
 have hp:(0:ℚ)<D:=by exact_mod_cast Nat.zero_lt_of_lt hx
 have he:(1000:ℚ)*l/D≤u:=(div_le_iff₀ hp).mpr hval
 apply le_trans _ (mul_le_mul_of_nonneg_left (cost_mono he hu) (by norm_num:(0:ℚ)≤10000))
 refine ceil_price (Nat.sub_pos_of_lt hx) (Nat.sub_le _ _) (he.trans_lt hu) ?_
 rw[Nat.cast_sub hx.le]
 push_cast
 field_simp
<;>ring
theorem val_price(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1):
  (Kcost1 178363 (131071+h) (d,0,0,0):ℚ)≤10000*cost (weight h*d):=by
 have hx:=eps lo hi hl
 have hm:=cost_lower (mul_nonneg (weight_nn h) (Nat.cast_nonneg d)) hl
 have hr:=lam_d lo hi d
 rcases le_max_iff.mp hr with hd|hd
 · have hc:=(Quartz71.Curve.cost_low hd).2
   exact(Nat.cast_le.mpr hc).trans (by push_cast;linarith only[hm])
 unfold Kcost1
 dsimp only
 rw[Nat.cast_max]
 refine max_le ?_ (ceil_price_of hx hl ?_)
 · push_cast
   linarith only[hm]
 · have hd':=Nat.cast_le (α:=ℚ) |>.mpr hd
   rw[weight]
   push_cast at hd' ⊢
   norm_num[p7000]
   linarith only[hd']
end
/- AtlasRadExtract71 -/
section
open MvPolynomial
local notation "Raw" => MvPolynomial (Fin 2) BaseField
local notation "Poly" => MvPolynomial (Fin 4) BaseField
def extract(l:Ω →ₗ[BaseField] BaseField)(F:W₂):Raw:=
 ∑m∈F.support,monomial m (l (F.coeff m))
theorem extract_support(l:Ω →ₗ[BaseField] BaseField)(F:W₂)(m:Fin 2 →₀ ℕ):
  (extract l F).coeff m=l (F.coeff m):=by
 classical
 rw[extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
 · intro n _ h
   simp[coeff_monomial,h]
 · intro h
   simp[notMem_support_iff.mp h]
theorem extract_eval(l:Ω →ₗ[BaseField] BaseField)(F:W₂)(y:Fin 2→BaseField):
  eval (y) (extract l F)=l (aeval ((algebraMap BaseField Ω) ∘ y) F):=by
 rw[extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
 apply Finset.sum_congr rfl
 intro m hm
 have hh:=map_smul l
  (∏i∈m.support,y i^m i) (F.coeff m)
 rw[Algebra.smul_def,smul_eq_mul,map_prod] at hh
 simp only[map_pow] at hh
 rw[eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
 exact hh.symm
def vmap:Fin 2→Fin 4:= ![3,0]
theorem vmap_inj:Function.Injective vmap:=by
 intro i j h
 fin_cases i<;>fin_cases j<;>first | rfl | exact False.elim ((by decide:vmap _≠vmap _) h)
theorem descend(hf:f≠0):∃F:Poly,F≠0∧degreeOf 1 F=0 ∧
  degreeOf 2 F=0∧degreeOf 0 F≤degreeOf 1 f∧degreeOf 3 F≤degreeOf 0 f ∧
  ∀y:Fin 4→BaseField,aeval ((algebraMap BaseField Ω) ∘ y ∘ vmap) f=0 →
   eval y F=0:=by
 obtain⟨a,ha⟩:=support_nonempty.mpr hf
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero BaseField (MvPolynomial.mem_support_iff.mp ha)
 have hn:extract l f≠0:=by
  intro hz
  exact hl (by rw[←extract_support,hz];rfl)
 have he (i:Fin 2):degreeOf (vmap i) (rename vmap (extract l f))≤degreeOf i f:=by
  rw[degreeOf_rename_of_injective vmap_inj]
  apply degreeOf_le_iff.mpr
  intro b hb
  rw[MvPolynomial.mem_support_iff,extract_support] at hb
  exact le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr
   (fun h=>hb (by rw[h,map_zero])))
 have ho (i:Fin 4) (hi:∀j,vmap j≠i):
   degreeOf i (rename vmap (extract l f))=0:=by
  by_contra hh
  obtain⟨j,_,hj⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
  exact hi j hj
 refine⟨rename vmap (extract l f),(map_ne_zero_iff _ (rename_injective vmap vmap_inj)).mpr hn,
  ho 1 (by intro j;fin_cases j<;>decide),
  ho 2 (by intro j;fin_cases j<;>decide),he 1,he 0,?_⟩
 intro y hy
 rw[←aeval_eq_eval,aeval_rename,aeval_eq_eval,extract_eval,hy,map_zero]
end
/- AtlasRadLabel71 -/
section
def pair(g:Decoders)(w z:K):Fin 2→Ω:= ![point g w z 3,point g w z 0]
theorem pair_injective(g:Decoders)(w:K):Function.Injective (pair g w):=by
 intro a b h
 have hx:point g w a 3=point g w b 3:=congrFun h 0
 rw[third,third] at hx
 exact label_injective (sub_left_inj.mp hx)
open MvPolynomial
theorem horizontal(hf:f≠0)(hd:degreeOf 1 f=0)
  (hs:∀z∈Δ,aeval (pair g w z) f=0):(Δ.card:ℚ)≤length f:=by
 let j:K→Fin 2→Ω:=fun z=> ![point g w z 3,0]
 have hi:Set.InjOn j (Δ:Set K):=by
  intro a _ b _ h
  have hx:point g w a 3=point g w b 3:=congrFun h 0
  rw[third,third] at hx
  exact label_injective (sub_left_inj.mp hx)
 have hz (z:K) (hz:z∈Δ):aeval (j z) f=0:=by
  rw[←hs z hz,aeval_eq_eval,aeval_eq_eval,eval_eq',eval_eq']
  apply sum_congr rfl
  intro a ha
  have he:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 ha).trans hd.le)
  simp[Fin.prod_univ_two,he,pair,j]
 have hn:¬ MvPolynomial.X 1∣f:=by
  intro he
  have:=var_dvd 1 he hf
  simp[hd] at this
 have ht:=cross hi (X_ne_zero 1) hf (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hn)
 have hl (z:K) (hz':z∈Δ):(1:ℚ) ≤
   (ord (j z) (MvPolynomial.X 1):ℚ)*ord (j z) f:=by
  have ha:1≤ord (j z) (MvPolynomial.X 1):=
   (ord_pos (X_ne_zero 1)).mpr (by rw[aeval_X];rfl)
  have hb:1≤ord (j z) f:=(ord_pos hf).mpr (hz z hz')
  exact_mod_cast (show 1≤ord (j z) (MvPolynomial.X 1)*ord (j z) f from Nat.mul_pos ha hb)
 simpa[length,depth,hd] using (sum_le_sum hl).trans ht
end
/- AtlasRadSimple71 -/
section
open Quartz71.Curve (Model Family selectedJet value)
open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
theorem num_bound(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1)
  (h₀:10000*Δ.card≤10000*d+10000*e+Kcost1 178363 (131071+h) (d,0,0,0)*d*e):
  (Δ.card:ℚ)≤cost (weight h*d)*(e*(d:ℚ))+(e+(d:ℚ)):=by
 have hn:10000*(Δ.card:ℚ)≤10000*d+10000*e +
   (Kcost1 178363 (131071+h) (d,0,0,0):ℚ)*d*e:=by exact_mod_cast h₀
 have hd:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (val_price lo hi hl)
  (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
 linarith only[hd,hn]
theorem simple_bound(pk:Packet g w Γ h)(lo:980≤h)(hi:h≤5433)
  (hs:Δ⊆Γ)(hf:f≠0)(hl:weight h*depth f<1)
  (hv:∀z∈Δ,aeval (pair g w z) f=0):
  (Δ.card:ℚ)≤cost (weight h*depth f)*area f+(length f+depth f):=by
 rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
 · simpa[area,depth,he] using horizontal hf he hv
 obtain⟨r,B,V,Q,a,q,hq⟩:=pk.input lo hi
 let M:Model:=⟨r,h,w⟩
 let G:Family M Γ:=⟨g,fun z hz=>
  { bad:=⟨marks r (g z),q.hits z hz⟩
    scalar_degree:=by
     right
     have h₀:=q.degree z hz
     have h₁:=q.lower
     simp only[M]
     omega
    scalar_hits:=fun i hi=>(Finset.mem_filter.mp hi).2 },q.inj⟩
 obtain⟨F,hn,h₁,h₂,hd,ha,hf⟩:=descend hf
 have hy (z:K):((algebraMap BaseField Ω) ∘ selectedJet value M G z ∘ vmap)=pair g w z:=by
  funext i
  fin_cases i<;>rfl
 refine num_bound (d:=degreeOf 1 f) (e:=degreeOf 0 f) lo hi hl ?_
 have hp:1000*lamMode1 178363 (131071+M.overhead.toNat) (degreeOf 1 f,0,0,0)<129*p7000:=by
  simpa only[M,Int.toNat_natCast] using eps (d:=degreeOf 1 f) lo hi hl
 have ht:=Quartz71.Curve.value_plane M G (by simp[M]) (by simp[M];omega) hs hn h₁ h₂ hd ha
  he (Nat.le_succ _) (below_p hl) hp le_rfl (fun z hz=>hf _ (by rw[hy];exact hv z hz))
 simpa only[M,Int.toNat_natCast] using ht
end
end
end Iris71.Geo.Radial
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxisCue -/
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open Finset
open scoped Classical
open Iris71.Certificate
structure Cue where
 A:ℕ
 B:ℕ
 μ:ℕ
 α:ℕ
 β:ℕ
 c:ℕ
 t:ℕ
 step:ℕ
 num:ℕ
 alt:Bool:=false
def scale12:ℕ:=1000000000000
def capL(hi:ℕ):=(9920+hi)*1000*scale12/(129*p7000)+1
def cap134(hi:ℕ):=(9920+hi)*1000*scale12/(134*p7000)+1
def Cue.slope(u:Cue)(hi:ℕ):=if u.alt then cap134 hi else capL hi
def capE(lo:ℕ):=(47294+lo)*scale12/(3*lo)+1
def Cue.tangent(u:Cue)(lo hi:ℕ):Tangent:=
 ⟨u.μ,rat scale12 u.α,rat scale12 u.β,rat scale12 (u.slope hi),
  rat scale12 u.c,rat scale12 u.t,rat scale12 (capE lo)⟩
def Cue.box(u:Cue)(r:Ticket)(a b:ℕ):Tray:=⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic(u:Cue)(r:Ticket)(lo hi:ℕ):Bool:=
 decide (980≤lo∧hi≤5433∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl ∧
  0<u.A∧0<u.B∧0<u.β∧6*r.y*r.ah<p7000 ∧
  r.ah*(r.y*u.A+28892+(2*r.y-1)*14446)<p7000∧r.bh*u.B<p7000)
def Cue.cubic(u:Cue)(hi:ℕ):Bool:=
 let lead:=u.μ*u.β-scale12
 decide (scale12≤u.μ*u.β ∧
  1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
   1000*(2*lead*u.t*p7000+u.μ*(u.slope hi)*u.β*p7000+u.α*scale12*p7000) ∧
  1000*(lead*u.t^2+4*(u.slope hi)*scale12^2)≤8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
  u.c*u.t^2≤4*(u.slope hi)*u.α*scale12 ∧
  89*scale12^2≤40*lead*(u.α+u.slope hi) ∧
  u.β≤p7000*(u.α+u.slope hi) ∧
  (u.alt=true→u.slope hi≤u.α ∧
    10000001*scale12^2≤4000000*lead*(u.α+u.slope hi)))
def Cue.fees(u:Cue)(r:Ticket)(hi:ℕ):Bool:=
 let d:=badDegree r.x r.y
 let k:=badHeight r.y r.ah r.bh
 let v:=scale12-(capL hi)*d
 decide ((capL hi)*d<scale12 ∧
  ((4*scale12^2+5*scale12*v)*d+v^2)*k+(d+u.μ*p7000*r.bh)*v^2
   ≤ r.rate*10000000*v^2)
def Cue.pre(u:Cue)(r:Ticket)(lo hi:ℕ):Bool:=
 u.basic r lo hi && u.cubic hi && u.fees r hi
def Covered(r:Ticket)(a b:ℕ):Prop:=r.al≤a∧a≤r.ah∧r.bl≤b∧b≤r.bh
def Coherent(u:Cue)(r:Ticket)(lo hi:ℕ):Prop:=
 980≤lo∧hi≤5433∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl∧0<u.A∧0<u.B ∧
 ∀a b h,Covered r a b→lo≤h→h≤hi →
  Fits (u.tangent lo hi) (u.box r a b) h∧a*u.A<p7000∧6*r.y*a<p7000 ∧
  (let d:ℚ:=badDegree r.x r.y
   let k:ℚ:=badHeight r.y a b
   let t:=u.tangent lo hi
   rat scale12 (capL hi)*d<1 ∧
   t.μ*p7000*b+((cost (rat scale12 (capL hi)*d)*d+1)*k+d)≤Dual.val r.rate*Census.scale)
end
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
/- IrisRadialCount -/
section
def Shelf(d w:ℕ):=
 Σ z:Fin d,Σ v:Fin (min (d-z.val) (w-2*z.val)),Fin (d-z.val-v.val)
instance (d w:ℕ):Fintype (Shelf d w):=by unfold Shelf;infer_instance
def triRow(d w:ℕ):= ∑v∈range (min d w),(d-v)
def jets(d w:ℕ):= ∑z∈range d,triRow (d-z) (w-2*z)
theorem shelf_card(d w:ℕ):Fintype.card (Shelf d w)=jets d w:=by
 unfold Shelf jets triRow
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun z=> ∑v:Fin (min (d-z) (w-2*z)),(d-z-v.val))]
 apply sum_congr rfl
 intro z _
 rw[Fin.sum_univ_eq_sum_range (fun v=>d-z-v)]
theorem triRow_formula(d w:ℕ):
  2*triRow d w=min d w*(2*d+1-min d w):=by
 set n:=min d w
 have hh:triRow d w + ∑v∈range n,v=n*d:=by
  unfold triRow;rw[←sum_add_distrib]
  trans ∑_∈range n,d
  · exact sum_congr rfl fun v hv=>Nat.sub_add_cancel
     ((mem_range.mp hv).le.trans (min_le_left _ _))
  simp
 by_cases hn:n=0
 · simp[triRow,←show n=min d w from rfl,hn]
 have he:=sum_range_id_mul_two n
 have hx:2*d+1-min d w+(n-1)=2*d:=by omega
 change 2*triRow d w=n*(2*d+1-min d w)
 have:2*triRow d w+n*(n-1)=n*(2*d+1-min d w)+n*(n-1):=by
  rw[←mul_add,hx,←he];nlinarith
 exact Nat.add_right_cancel this
theorem jets_next(d w:ℕ):
  jets (d+1) w=triRow (d+1) w+jets d (w-2):=by
 unfold jets
 rw[sum_range_succ',add_comm]
 simp only[Nat.sub_zero,Nat.mul_zero]
 congr 1
 exact sum_congr rfl fun z _=>by
  rw[show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three(d:ℕ):=d*(d+1)*(d+2)
def jets6(d w:ℕ):=
 if 2*d≤w then three d
 else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem three_step(n:ℕ):three n=three (n-1)+3*n*(n+1):=by
 cases n with
 | zero=>rfl
 | succ n=>rw[Nat.add_sub_cancel];unfold three;ring
def triBody(d w:ℕ):=3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem body_step(d w:ℕ):triBody (d+1) w =
  triBody d (w-2)+3*w*(2*(d+1)+1-w):=by
 unfold triBody
 by_cases h:w≤1
 · interval_cases w<;>simp<;>ring
 obtain⟨u,hu⟩:∃u,(w+1)/2=u+1:=⟨(w+1)/2-1,by omega⟩
 obtain⟨v,hv⟩:∃v,(w+2)/2=v+1:=⟨(w+2)/2-1,by omega⟩
 rw[hu,hv,show(w-2+1)/2=u by omega,show(w-2+2)/2=v by omega,
  show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
 ring
theorem jets6_formula(d w:ℕ):jets6 d w=6*jets d w:=by
 induction d generalizing w with
 | zero=>simp[jets6,three,jets]
 | succ d ih=>
  rw[jets_next,Nat.mul_add,show 6*triRow (d+1) w=3*(2*triRow (d+1) w) by ring,
   triRow_formula,←ih]
  unfold jets6
  by_cases h:2*(d+1)≤w
  · rw[ite_eq_left h,ite_eq_left (show 2*d≤w-2 by omega),min_eq_left (by omega),
     show 2*(d+1)+1-(d+1)=d+2 by omega]
    unfold three;ring
  rw[ite_eq_right h]
  by_cases hd:d=0
  · subst d;interval_cases w<;>decide
  rw[ite_eq_right (show ¬2*d≤w-2 by omega)]
  change triBody (d+1) w+three _=_+(triBody d (w-2)+three _)
  rw[body_step]
  by_cases hw:w≤d+1
  · rw[min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
    ring
  rw[min_eq_left (by omega)]
  obtain⟨r,hr⟩:∃r,w=d+r+2:=⟨w-2-d,by omega⟩
  obtain⟨t,ht⟩:∃t,d=r+t:=⟨d-r,by omega⟩
  rw[show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,three_step r,
   show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
  ring
end
/- IrisRadialMass -/
section
def rawMass(x y A B i j:ℕ):=
 jets6 (88022-x*i-j) (28893-y*i-2*j)*(A-i)*(B-i)
def mass(q:Tray)(i j:ℕ):ℚ:=rawMass q.x q.y q.A q.B i j
def ShelfBox(q:Tray)(i j:ℕ):=
 Shelf (88022-q.x*i-j) (28893-q.y*i-2*j)×Fin (q.a*(q.A-i))×Fin (q.b*(q.B-i))
instance (q:Tray) (i j:ℕ):Fintype (ShelfBox q i j):=by
 unfold ShelfBox;infer_instance
def toShelf(q:Tray)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set Vector5)):ShelfBox q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · rw[Nat.mul_sub];omega
 rw[Nat.mul_sub];omega
def ofShelf(q:Tray)(i j:ℕ)(z:ShelfBox q i j): ↥({e | allowed q i j e}:Set Vector5):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤88021∧v+2*w+q.y*i+2*j≤28892 ∧
  a+q.a*i<q.a*q.A∧b+q.b*i<q.b*q.B
 rw[Nat.mul_sub] at ha hb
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
  6*finrank Ω (bin q i j)=rawMass q.x q.y q.A q.B i j*q.a*q.b:=by
 let:=Fintype.ofEquiv _ (shelfEquiv q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (shelfEquiv q i j)]
 unfold ShelfBox
 rw[Fintype.card_prod,shelf_card,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,rawMass,jets6_formula]
 ring
theorem mass_six(q:Tray)(i j:ℕ):
  6*(finrank Ω (bin q i j):ℚ)=mass q i j*q.a*q.b:=by
 unfold mass
 exact_mod_cast bin_six q i j
end
/- IrisRadialGrid -/
section
variable{k l:ℕ}
def first(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m (i+1) j
def second(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m i (j+1)
def cellMass(m:ℕ→ℕ→ℚ)(i j:ℕ):=first m i j-first m i (j+1)
structure Grid(m:ℕ→ℕ→ℚ):Prop where
 nonneg:∀i j,0≤ m i j
 anti:∀{i j k l},i≤k→j≤l→m k l≤ m i j
 horizontal:∀{i j k l},i≤k→j≤l→first m k l≤first m i j
 vertical:∀{i j k l},i≤k→j≤l→second m k l≤ second m i j
theorem bin_anti(q:Tray)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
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
theorem bin_next:
  MvPolynomial.X 2*Q∈bin q i j↔Q∈bin q i (j+1):=by
 rw[mem_bin,mem_bin,support_X_mul,forall_mem_map]
 apply forall_congr'
 intro e
 apply forall_congr'
 intro _
 change allowed q i j (Finsupp.single 2 1+e)↔_
 simp[allowed]
 omega
theorem strip_rank{U V U' V':System} [Module.Finite Ω U][Module.Finite Ω V]
  [Module.Finite Ω U'][Module.Finite Ω V']
  (hf:F≠0)(h:V≤U)(hu:∀Q,F*Q∈U↔Q∈U')
  (hv:∀Q,F*Q∈V↔Q∈V'):
  finrank Ω V+finrank Ω U'≤finrank Ω U+finrank Ω V':=by
 have he:V⊓times F U'=times F V':=by
  ext Q
  constructor
  · rintro ⟨hv',R',_,rfl⟩
    exact⟨_,(hv R').mp hv',rfl⟩
  rintro ⟨R',hR,rfl⟩
  have hp:=(hv R').mpr hR
  exact⟨hp,_,(hu R').mp (h hp),rfl⟩
 have hl:V⊔times F U'≤U:=by
  refine sup_le h ?_
  rintro _ ⟨R',hR,rfl⟩
  exact(hu R').mpr hR
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq V (times F U')
 rw[he,rank_times hf,rank_times hf] at hh
 exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem mass_add{s t:ℕ}(ha:0<q.a)(hb:0<q.b)
  (hr:finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
   finrank Ω (bin q s t)+finrank Ω (bin q A B)):
  mass q i j+mass q k l≤ mass q s t+mass q A B:=by
 apply le_of_mul_le_mul_right _ (show 0<(q.b:ℚ) by exact_mod_cast hb)
 apply le_of_mul_le_mul_right _ (show 0<(q.a:ℚ) by exact_mod_cast ha)
 rw[mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
 simp only[add_mul,←mass_six,←mul_add]
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem mass_grid(p:PlaneLaw P F d)(ha:0<planeA F)(hb:0<planeB F):
  Grid (mass (tray F A B)):=by
 let q:=tray F A B
 have sub_le_sub_iff_add_le_add (a b c d:ℚ):a-b≤c-d↔a+d≤c+b:=by
  constructor<;>intro<;>linarith
 refine⟨fun _ _=>Nat.cast_nonneg _,?_,?_,?_⟩
 · intro i j k l hi hj
   exact le_of_add_le_add_right (mass_add (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
    (Nat.add_le_add_right (Submodule.finrank_mono (bin_anti q hi hj)) _))
 · intro i j k l hi hj
   rw[first,first,sub_le_sub_iff_add_le_add]
   exact mass_add ha hb (strip_rank p.prime.ne_zero (bin_anti q hi hj)
    (fun _=>mul_bin p) (fun _=>mul_bin p))
 · intro i j k l hi hj
   rw[second,second,sub_le_sub_iff_add_le_add]
   exact mass_add ha hb (strip_rank (X_ne_zero 2) (bin_anti q hi hj)
    (fun _=>bin_next) (fun _=>bin_next))
end
/- IrisRadialGate -/
section
abbrev Form:=ℕ→ℕ→ℚ
variable{m W:Form}{k t:ℕ}
theorem grid_zero_at(q:Tray)(h:q.x*i+j≥88022∨q.y*i+2*j≥28893 ∨
  q.A≤ i∨q.B≤ i):mass q i j=0:=by
 unfold mass rawMass
 rcases h with h|h|h|h
 · rw[show 88022-q.x*i-j=0 by omega];simp[jets6,three]
 · rw[show 28893-q.y*i-2*j=0 by omega]
   generalize 88022-q.x*i-j=l
   cases l<;>simp[jets6,three]
 · simp[Nat.sub_eq_zero_of_le h]
 simp[Nat.sub_eq_zero_of_le h]
theorem last_column(q:Tray)(i:ℕ)(hj:14447≤j):first (mass q) i j=0:=by
 have hf (l:ℕ):mass q l j=0:=grid_zero_at _ (Or.inr (Or.inl (by omega)))
 rw[first,hf,hf,sub_zero]
theorem Grid.cell_nonneg(h:Grid m)(i j:ℕ):0≤cellMass m i j:=
 sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem sum_backward(f:ℕ→ℚ)(k t:ℕ):
  ∑j∈range t,(f (k+j)-f (k+j+1))=f k-f (k+t):=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rw[sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def paid(m W:Form)(n i:ℕ):=
 ∑j∈range 14447,if (n+1:ℚ)≤W i j then cellMass m i j else 0
theorem paid_le(hg:Grid (mass q))(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first (mass q) i k≤paid (mass q) W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then cellMass (mass q) i j else 0:=
  ite_nonneg (hg.cell_nonneg ..) le_rfl
 by_cases hl:14447≤k
 · rw[last_column q i hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold paid
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),cellMass (mass q) i (k+j)
 · unfold cellMass
   rw[sum_backward,←he,last_column q i le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem steps_le{t:ℕ}{c w:ℚ}(hc:0≤c)(hw:0≤w):
  (∑n∈range t,if (n+1:ℚ)≤w then c else 0)≤w*c:=by
 by_cases h:(t:ℚ)≤w
 · exact(sum_le_sum (s:=range t) (g:=fun _=>c)
    (fun _ _=>by split<;>first | exact le_rfl | exact hc)).trans (by
     rw[sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
 cases t with
 | zero=>simp;exact mul_nonneg hw hc
 | succ t=>
  rw[sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ)≤w by simpa using h),add_zero]
  exact steps_le hc hw
def mean(m W:Form)(k:ℕ):= ∑i∈range k, ∑j∈range 14447,W i j*cellMass m i j
theorem payments(hg:Grid m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,paid m W n i)≤ mean m W k:=by
 unfold paid mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>steps_le (hg.cell_nonneg ..) (hw _ (mem_range.mp hi) _)
end
end
section
open Finset
open scoped Classical
section
variable{m W V:Form}{k l n i j a b:ℕ}
/- IrisRadialAverage -/
section
structure Placed(m:Form) (n:ℕ):Prop extends Grid m where
 right:∀i j,n≤ i→m i j=0
 top:∀i j,14447≤j→m i j=0
def flag(a b:ℕ):Form:=fun i j=>if a≤ i∧b≤j then 1 else 0
theorem sum_tail(f:ℕ→ℚ)(a n:ℕ)(ht:∀i,n≤ i→f i=0):
  ∑i∈range n,(if a≤ i then f i-f (i+1) else 0)=f a:=by
 by_cases h:a≤n
 · rw[←Nat.add_sub_of_le h,sum_range_add]
   have hl: ∑i∈range a,(if a≤ i then f i-f (i+1) else 0)=0:=by
    exact sum_eq_zero fun i hi=>ite_eq_right (mem_range.mp hi).not_ge
   rw[hl,zero_add,←sub_zero (f a)]
   trans ∑i∈range (n-a),(f (a+i)-f (a+i+1))
   · exact sum_congr rfl fun i _=>ite_eq_left (Nat.le_add_right ..)
   rw[sum_backward,Nat.add_sub_of_le h,ht n le_rfl]
 rw[ht _ (le_of_not_ge h)]
 exact sum_eq_zero fun i hi=>ite_eq_right (fun hx=>h (hx.trans (mem_range.mp hi).le))
theorem Placed.flag_sum(p:Placed m n)(a b:ℕ):mean m (flag a b) n=m a b:=by
 unfold mean
 rw[←sum_tail (fun i=>m i b) a n (fun i=>p.right i b)]
 apply sum_congr rfl
 intro i _
 by_cases h:a≤ i
 · rw[ite_eq_left h]
   change _=first m i b
   rw[←sum_tail (first m i) b 14447 (fun j hj=>by rw[first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
   apply sum_congr rfl
   intro j _
   simp[flag,h,cellMass,ite_mul]
 simp[flag,h]
theorem Grid.mean_le(p:Grid m)(h:∀i<n, ∀j<14447,W i j≤V i j):
  mean m W n≤ mean m V n:=by
 exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right
  (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.cell_nonneg i j)
theorem mean_add(m W V:Form)(n:ℕ):
  mean m (fun i j=>W i j+V i j) n=mean m W n+mean m V n:=by
 simp only[mean,add_mul,sum_add_distrib]
theorem mean_mul(m W:Form)(c:ℚ)(n:ℕ):
  mean m (fun i j=>c*W i j) n=c*mean m W n:=by
 simp only[mean,mul_assoc,Finset.mul_sum]
theorem mean_series(m:Form)(f:ℕ→Form)(k n:ℕ):
  mean m (fun i j=> ∑a∈range k,f a i j) n= ∑a∈range k,mean m (f a) n:=by
 induction k with
 | zero=>simp[mean]
 | succ k ih=>
  simp only[sum_range_succ]
  rw[mean_add,ih]
def series(n:ℕ)(f:ℕ→ℚ):= ∑i∈range n,f (i+1)
theorem tally(i n:ℕ)(hi:i≤n):
  ∑j∈range n,(if j+1≤ i then (1:ℚ) else 0)=i:=by
 rw[←Nat.add_sub_of_le hi,sum_range_add]
 have h: ∑j∈range i,(if j+1≤ i then (1:ℚ) else 0)= ∑_∈range i,(1:ℚ):=
  sum_congr rfl fun j hj=>ite_eq_left (mem_range.mp hj)
 rw[h,sum_const,card_range,nsmul_eq_mul,mul_one]
 apply add_eq_left.mpr
 exact sum_eq_zero fun j _=>ite_eq_right (by omega)
end
/- IrisRadialColumn -/
section
def squareSum(n:ℕ):=n*(n-1)*(2*n-1)
def column(A B j:ℕ):=A*B*73576*squareSum (14447-j)
theorem squares6(n:ℕ): ∑i∈range n,6*(n-(i+1))^2=squareSum n:=by
 induction n with
 | zero=>simp[squareSum]
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  cases n with
  | zero=>rfl
  | succ n=>
   unfold squareSum
   rw[Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
    show 2*(n+1)-1=2*n+1 by omega]
   ring
theorem initial_jets(j:ℕ):
  jets6 (88022-j) (28893-2*j)=6*(14447-j)^2*73576:=by
 by_cases h:j≤14446
 · rw[jets6,ite_eq_right (by omega),show(28893-2*j+1)/2=14447-j by omega,
    show(28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
    show 28893-2*j-(88022-j)-1=0 by omega]
   unfold three;ring
 rw[show 28893-2*j=0 by omega,show 14447-j=0 by omega]
 cases 88022-j<;>simp[jets6,three]
theorem first_mass(q:Tray):
  mass q 0 0=6*(q.A:ℚ)*q.B*15356474362984:=by
 unfold mass rawMass
 simp only[Nat.mul_zero,Nat.sub_zero]
 rw[show jets6 88022 28893=6*15356474362984 by decide]
 push_cast
 ring
theorem first_column(q:Tray)(k:ℕ):
  series (14447-k) (fun j=>mass q 0 (k+j))=column q.A q.B k:=by
 unfold series column
 rw[←squares6,Finset.mul_sum,Nat.cast_sum]
 apply sum_congr rfl
 intro i _
 unfold mass rawMass
 simp only[Nat.mul_zero,Nat.sub_zero,initial_jets]
 simp only[←Nat.sub_sub]
 push_cast
 ring
theorem first_full(q:Tray):series 14447 (mass q 0)=column q.A q.B 0:=by
 simpa only[Nat.sub_zero,Nat.zero_add] using first_column q 0
end
/- IrisRadialRoof -/
section
structure Roof where
 c:ℚ
 u:ℚ
 v:ℚ
 t:ℚ
 z:ℚ
 y:ℕ
def Roof.tail(r:Roof)(i j:ℕ):=
 max (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))
def Roof.value(r:Roof)(i j:ℕ):=r.c+r.u*i+r.v*j+r.tail i j
structure Stable(r:Roof) (n:ℕ):Prop where
 c:0≤r.c
 endPt:0≤r.c+r.u*n
 v:0≤r.v
 t:0≤r.t
 z:0≤r.z
def Stops(r:Roof)(L:ℕ→ℕ)(n:ℕ):Prop:=
 ∀i≤n,L i=0∨r.t*(L i)≤r.z*(28892-r.y*(i:ℚ))
variable{r:Roof}{L:ℕ→ℕ}
theorem Stable.mono(p:Stable r n)(i:ℕ):Monotone (r.value i):=by
 intro a b h
 have hh:(a:ℚ)≤b:=by exact_mod_cast h
 exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
  (max_le_max le_rfl (sub_le_sub_left_or_right (mul_le_mul_of_nonneg_left hh p.t)))
 where sub_le_sub_left_or_right {a b c:ℚ} (h:a≤b):a-c≤b-c:=by linarith
theorem Stable.nonneg(p:Stable r n)(hi:i≤n)(j:ℕ):0≤r.value i j:=by
 refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
 rcases le_total 0 r.u with h|h
 · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
 exact p.endPt.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.baseline(p:Stable r n)(h:Stops r L n)(hj:j≤14447):
  r.tail 0 j≤r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j):=by
 have he: ∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j=((j-L 0:ℕ):ℚ):=by
  rw[←tally (j-L 0) (14447-L 0) (by omega)]
  apply sum_congr rfl
  intro b _
  have hb:L 0+(b+1)≤j↔b+1≤j-L 0:=by omega
  simp[flag,hb]
 rw[he,Roof.tail,Nat.cast_zero,mul_zero,sub_zero]
 apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
 have he':r.t*L 0≤r.z*28892:=by
  rcases h 0 (Nat.zero_le _) with hl|hl
  · rw[hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
  simpa using hl
 have hj':(j:ℚ)≤L 0+((j-L 0:ℕ):ℚ):=by exact_mod_cast (show j≤L 0+(j-L 0) by omega)
 linarith only[he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance(p:Stable r n)(h:Stops r L n)
  (hi:i+1≤n)(j:ℕ):
  r.tail (i+1) j≤r.tail i j+r.z*r.y*flag (i+1) (L (i+1)) (i+1) j:=by
 have hz:=mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
 unfold Roof.tail flag
 split
 next=>
  rw[mul_one,Nat.cast_add,Nat.cast_one]
  apply max_le (add_nonneg (le_max_left ..) hz)
  linarith only[le_max_right (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))]
 next hh=>
  rw[mul_zero,add_zero]
  have hl:j<L (i+1):=by omega
  have hd:=(h (i+1) hi).resolve_left (by omega)
  have hm:=mul_le_mul_of_nonneg_left (show(j:ℚ)≤L (i+1) by exact_mod_cast hl.le) p.t
  exact max_le (le_max_left ..) ((sub_nonpos.mpr (hm.trans hd)).trans (le_max_left ..))
theorem Stable.tails(p:Stable r n)(h:Stops r L n)
  (hi:i≤n)(j:ℕ):
  r.tail i j≤r.tail 0 j+r.z*r.y*(∑a∈range i,flag (a+1) (L (a+1)) i j):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[sum_range_succ,mul_add,←add_assoc]
  refine(p.advance h hi j).trans (add_le_add ?_ le_rfl)
  have he:(∑a∈range i,flag (a+1) (L (a+1)) (i+1) j) =
    ∑a∈range i,flag (a+1) (L (a+1)) i j:=by
   exact sum_congr rfl fun a ha=>by
    have:=mem_range.mp ha
    simp[flag,show a+1≤ i by omega,show a+1≤ i+1 by omega]
  rw[he]
  exact ih (by omega)
end
/- IrisRadialMoment -/
section
variable{r:Roof}{L:ℕ→ℕ}
def counter(r:Roof)(n:ℕ)(L:ℕ→ℕ):Form:=fun i j=>
 r.c*flag 0 0 i j +
 r.u*(∑a∈range n,flag (a+1) 0 i j) +
 r.v*(∑b∈range 14447,flag 0 (b+1) i j) +
 (r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j) +
  r.z*r.y*(∑a∈range n,flag (a+1) (L (a+1)) i j))
def ledger(r:Roof)(m:Form)(n:ℕ)(L:ℕ→ℕ):=
 r.c*m 0 0 +
 r.u*series n (fun i=>m i 0) +
 r.v*series 14447 (m 0) +
 (r.t*series (14447-L 0) (fun j=>m 0 (L 0+j)) +
  r.z*r.y*series n (fun i=>m i (L i)))
private theorem tally_column(i j m:ℕ)(hj:j≤ m):
  ∑b∈range m,flag 0 (b+1) i j=j:=by
 simpa only[flag,Nat.zero_le,true_and] using tally j m hj
theorem Stable.to_counter(p:Stable r n)(h:Stops r L n)
  (hi:i≤n)(hj:j≤14447):r.value i j≤counter r n L i j:=by
 have he: ∑a∈range n,flag (a+1) 0 i j=i:=by
  simpa[flag] using tally _ _ hi
 have hf: ∑b∈range 14447,flag 0 (b+1) i j=j:=by
  exact tally_column i j _ hj
 unfold counter Roof.value
 rw[he,hf,show flag 0 0 i j=1 by simp[flag],mul_one]
 refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.baseline h hj)
  (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
 exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _=>by simp[flag];split<;>norm_num
theorem flags_mean(p:Placed m n)(a b:ℕ→ℕ)(k:ℕ):
  mean m (fun i j=> ∑t∈range k,flag (a t) (b t) i j) n =
  ∑t∈range k,m (a t) (b t):=by
 rw[mean_series m (fun t=>flag (a t) (b t))]
 exact sum_congr rfl (fun t _=>p.flag_sum ..)
theorem Stable.to_ledger(p:Stable r n)(h:Stops r L n)
  (g:Placed m n):mean m r.value n≤ledger r m n L:=by
 refine(g.mean_le (fun i hi j hj=>p.to_counter h hi.le hj.le)).trans_eq ?_
 unfold counter ledger series
 simp only[mean_add,mean_mul,flags_mean g,g.flag_sum]
end
end
/- IrisAxisPitch -/
section
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
def denRoof:=2*scale12^2
structure Pitch where
 c:ℕ
 u:ℕ
 v:ℕ
 t:ℕ
 z:ℕ
 y:ℕ
def Cue.pitch(u:Cue)(r:Ticket)(lo hi:ℕ):Pitch:=
 let x:=r.x
 let y:=r.y
 let e:=capE lo
 let d:=2*x*y-y^2
 let α:=u.slope hi+u.α
 let z:=e*(α*(d-x)+u.β*(2*y-1))
 let c:=2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
 let b:=2*e*(α*d+2*u.β*y)
 let v₀:=denRoof-2*e*(α*(2*x-y)+2*u.β)
 let v:=max v₀ (2*z)
 ⟨c,b,v,1,0,y⟩
def Pitch.roof(d:Pitch):Roof:=
 ⟨d.c,(denRoof:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def Pitch.stop(d:Pitch)(i:ℕ):=d.z*(28892-d.y*i)/d.t
def Pitch.good(d:Pitch)(q:Tray)(p k:ℕ):Bool:=
 let n:=p*k
 decide (0<d.t∧3≤p∧p%2=1∧d.u*n≤d.c+denRoof*n ∧
  (88022≤q.x*n∨28893≤q.y*n∨q.A≤n∨q.B≤n))
def ink(q:Tray):ℕ→ℕ→ℕ:=rawMass q.x q.y q.A q.B
def flatUnits(q:Tray)(p l:ℕ)(up:Bool):ℕ:=
 if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
 else 4*p*ink q (l+(p+1)/2) 0
def diagUnits(q:Tray)(p l a b:ℕ):ℕ:=
 (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def Pitch.flat(d:Pitch)(q:Tray)(p k:ℕ):=
 sumN k fun i=>flatUnits q p (p*i) (decide (d.u≤denRoof))
def Pitch.diag(d:Pitch)(q:Tray)(p k:ℕ):=
 sumN k fun i=>
  let l:=p*i
  let j:=d.stop (l+p)
  diagUnits q p l (if j=0 then 0 else d.stop l-1) (j-1)
def wall(q:Tray):=6*q.A*q.B*15356474362984
def Pitch.units(d:Pitch)(q:Tray)(p k:ℕ):=
 4*d.c*wall q+denRoof*d.flat q p k +
 4*d.v*column q.A q.B 0+4*d.t*column q.A q.B (d.stop 0) +
 d.z*d.y*d.diag q p k-d.u*d.flat q p k
def costCheck(lo A B cap wall:ℕ):Bool:=
 let w:=4*denRoof*88021*wall
 decide (3*100000000*lo*A*B*cap+w*(16274992000*A*B+12814346*88021*lo*(A+B))
  < w*(57711357*lo*A*B))
def Cue.test(u:Cue)(r:Ticket)(lo hi:ℕ):Bool:=
 let q:=u.box r r.al r.bl
 let d:=u.pitch r lo hi
 u.pre r lo hi && d.good q u.step u.num &&
  costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def easyCheck(r:Ticket):Bool:=
 decide (251*Dual.unit≤r.rate) ||
 decide (r.x=4∧r.y=1∧r.bh≤30 ∧
  342500*(2130706433*r.bh+30100)≤r.rate*10000000) ||
 decide (3≤r.y∧0<tinyFee r.x r.y ∧
  402820*(2130706433*r.bh+30100)≤r.rate*10000000)
def checkBook(v:Book)(w:ℕ→ Cue)(lo hi i:ℕ):Bool:=
 let r:=v.row i
 easyCheck r || (w i).test r lo hi
end
section
variable{m W V:Form}{k l n i j a b:ℕ}
variable{f:ℕ→ℚ}{l p:ℕ}
/- IrisRadialConvex -/
section
def ConvexSeq(f:ℕ→ℚ):=Antitone (fun i=>f i-f (i+1))
theorem ConvexSeq.lower(h:ConvexSeq f)(i j:ℕ):
  f i+((i:ℚ)-j)*(f i-f (i+1))≤f j:=by
 rcases le_total i j with h₁|h₁
 · have hh: ∑s∈range (j-i),(f (i+s)-f (i+s+1)) ≤
     ∑_∈range (j-i),(f i-f (i+1)):=
    sum_le_sum fun s _=>h (Nat.le_add_right ..)
   rw[sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
   linarith only[hh]
 have hh: ∑_∈range (i-j),(f i-f (i+1)) ≤
   ∑s∈range (i-j),(f (j+s)-f (j+s+1)):=
  sum_le_sum fun s hs=>h (show j+s≤ i from by have:=mem_range.mp hs;omega)
 rw[sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
 linarith only[hh]
theorem ConvexSeq.chord(h:ConvexSeq f)(ha:Antitone f)(hk:k≤p)
  (hh:((p:ℚ)-k)*i+(k:ℚ)*j≤(p:ℚ)*l):
  (p:ℚ)*f l≤((p:ℚ)-k)*f i+(k:ℚ)*f j:=by
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (h.lower l i) ht
 have h₂:=mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
 linarith only[h₁,h₂,h₃]
theorem Grid.xconvex(g:Grid m)(j:ℕ):ConvexSeq (fun i=>m i j):=
 fun _ _ hi=>g.horizontal hi le_rfl
theorem Grid.yconvex(g:Grid m)(i:ℕ):ConvexSeq (m i):=
 fun _ _ hj=>g.vertical le_rfl hj
theorem Grid.cross(g:Grid m)(l p:ℕ)(h:b≤a):
  0≤ m l b+m (l+p) a-m l a-m (l+p) b:=by
 have hh: ∑k∈range p,(m (l+k) a-m (l+k+1) a) ≤
   ∑k∈range p,(m (l+k) b-m (l+k+1) b):=
  sum_le_sum fun _ _=>g.horizontal le_rfl h
 rw[sum_backward (fun i=>m i a),sum_backward (fun i=>m i b)] at hh
 linarith only[hh]
theorem Grid.line_bound(g:Grid m)(l:ℕ)(hk:k≤p)(j:ℕ):
  (p:ℚ)*m (l+k) j≤((p:ℚ)-k)*m l j+(k:ℚ)*m (l+p) j:=by
 apply(g.xconvex j).chord (fun i k hi=>g.anti hi le_rfl) hk
 push_cast;exact le_of_eq (by ring)
theorem Grid.diagonal(g:Grid m)(hp:0<p)(hk:k≤p)
  (l:ℕ)(hab:b≤a)(hj:((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*j):
  4*(p:ℚ)*m (l+k) j≤4*((p:ℚ)-k)*m l a+4*(k:ℚ)*m (l+p) b +
   p*(m l b+m (l+p) a-m l a-m (l+p) b):=by
 have h₁:=g.line_bound l hk j
 have h₂ (i:ℕ):=(g.yconvex i).chord (fun a b ha=>g.anti le_rfl ha) hk hj
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have he:=mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
 apply le_of_mul_le_mul_left _ (show 0<(p:ℚ) by exact_mod_cast hp)
 linarith only[he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
  mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end
/- IrisRadialPanel -/
section
theorem sum_inc(p:ℕ):2*(∑i∈range p,((i+1:ℕ):ℚ))=(p:ℚ)*(p+1):=by
 induction p with
 | zero=>simp
 | succ p ih=>
  rw[sum_range_succ]
  push_cast at ih ⊢
  linarith only[ih]
def segment(f:ℕ→ℚ)(l p:ℕ):= ∑i∈range p,f (l+(i+1))
theorem segment_le(hp:0<p){a b c:ℚ}
  (hs:∀k,1≤k→k≤p→4*(p:ℚ)*f (l+k) ≤
    4*((p:ℚ)-k)*a+4*(k:ℚ)*b+p*c):
  4*segment f l p≤2*(((p:ℚ)-1)*a+(p+1)*b)+p*c:=by
 have h:=sum_le_sum (s:=range p) fun i hi=>hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
 simp only[←Finset.mul_sum,sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,
  sum_const,card_range,nsmul_eq_mul] at h
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<p by exact_mod_cast hp)
 unfold segment
 linarith only[h,congrArg (· * a) (sum_inc p),congrArg (· * b) (sum_inc p)]
theorem flat_segment(g:Grid m)(hp:0<p)(l:ℕ):
  4*segment (fun i=>m i 0) l p ≤
   2*(((p:ℚ)-1)*m l 0+(p+1)*m (l+p) 0):=by
 refine(segment_le (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
 intro k _ hk
 linarith only[g.line_bound l hk 0]
theorem low_segment(h:ConvexSeq f)(hp:p%2=1)(l:ℕ):
  4*p*f (l+(p+1)/2)≤4*segment f l p:=by
 let c:=l+(p+1)/2
 have hs:=sum_le_sum (s:=range p) fun i _=>h.lower c (l+(i+1))
 simp only[sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
 have ht:(∑i∈range p,((l+(i+1):ℕ):ℚ))=(p:ℚ)*c:=by
  have he:2*c=2*l+(p+1):=by unfold c;omega
  have he':2*(c:ℚ)=2*l+(p+1):=by exact_mod_cast he
  simp only[Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only[sum_inc p,congrArg (· * (p:ℚ)) he']
 rw[ht,sub_self,zero_mul,add_zero] at hs
 change 4*(p:ℚ)*f c≤_
 unfold segment
 linarith only[hs]
theorem diagonal_segment(g:Grid m)(hp:0<p)(hab:b≤a){L:ℕ→ℕ}
  (hj:∀k,1≤k→k≤p→((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*L (l+k)):
  4*segment (fun i=>m i (L i)) l p ≤
   ((p:ℚ)-2)*m l a+(p+2)*m (l+p) b+p*(m l b+m (l+p) a):=by
 refine(segment_le (a:=m l a) (b:=m (l+p) b)
  (c:=m l b+m (l+p) a-m l a-m (l+p) b) hp ?_).trans_eq (by ring)
 intro k hk hk'
 exact g.diagonal hp hk' l hab (hj k hk hk')
theorem total_segments(f:ℕ→ℚ)(p n:ℕ):
  ∑j∈range n,segment f (p*j) p=series (p*n) f:=by
 induction n with
 | zero=>simp[series]
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.mul_succ,series,series,sum_range_add]
  simp only[segment,Nat.add_assoc]
end
end
section
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
variable{d:Pitch}{q:Tray}{l p k n:ℕ}
/- IrisAxisStop -/
section
theorem Pitch.stable(h:d.good q p n=true):Stable d.roof (p*n):=by
 obtain⟨_,_,_,he,_⟩:=of_decide_eq_true h
 refine⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
 have h':=Nat.cast_le (α:=ℚ) |>.mpr he
 simp only[roof,Nat.cast_mul,Nat.cast_add] at h' ⊢
 linarith only[h']
theorem Pitch.stop_anti(d:Pitch):Antitone d.stop:=by
 intro i j h
 exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
  (Nat.mul_le_mul_left d.y h) _))
theorem Pitch.stop_cap(h:d.stop i≠0):d.y*i≤28892:=by
 by_contra! hh
 exact h (by simp[stop,Nat.sub_eq_zero_of_le hh.le])
theorem Pitch.left_stop(hi:d.y*i≤28892):
  (d.t:ℚ)*d.stop i≤d.z*(28892-d.y*(i:ℚ)):=by
 have h:d.t*d.stop i≤d.z*(28892-d.y*i):=Nat.mul_div_le _ _
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
 exact hh
theorem Pitch.stops(d:Pitch)(n:ℕ):Stops d.roof d.stop n:=by
 intro i _
 by_cases h:d.stop i=0
 · exact .inl h
 exact .inr (left_stop (stop_cap h))
theorem Pitch.right_stop(ht:0<d.t)(hi:d.y*i≤28892):
  d.z*(28892-d.y*(i:ℚ))≤(d.t:ℚ)*(d.stop i+1):=by
 have h:d.z*(28892-d.y*i)<(d.stop i+1)*d.t:=
  (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h.le
 rw[Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
  Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
 exact hh
theorem Pitch.chord(ht:0<d.t)(l:ℕ)(hk:k≤p):
  ((p:ℚ)-k)*((if d.stop (l+p)=0 then 0 else d.stop l-1:ℕ):ℚ) +
  (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ)≤(p:ℚ)*d.stop (l+k):=by
 by_cases h:d.stop (l+p)=0
 · simp[h];positivity
 have hp:=stop_cap h
 have hl:=(Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
 have hs:=(Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
 have ha:1≤d.stop (l+p):=Nat.pos_of_ne_zero h
 have hb:=ha.trans (d.stop_anti (Nat.le_add_right l p))
 rw[ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
 have he:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (left_stop hl) he
 have h₂:=mul_le_mul_of_nonneg_left (left_stop hp) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_left (right_stop ht hs) (Nat.cast_nonneg (α:=ℚ) p)
 apply le_of_mul_le_mul_left _ (show 0<(d.t:ℚ) by exact_mod_cast ht)
 rw[Nat.cast_add l p] at h₂
 rw[Nat.cast_add l k] at h₃
 linarith only[h₁,h₂,h₃]
end
/- IrisAxisArea -/
section
theorem Pitch.placed(h:d.good q p n=true)(g:Grid (mass q)):
  Placed (mass q) (p*n):=by
 obtain⟨_,_,_,_,hz⟩:=of_decide_eq_true h
 refine⟨g,?_,fun i j hj=>grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
 intro i j hi
 have he:mass q (p*n) 0=0:=grid_zero_at _ (by simpa using hz)
 exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem Pitch.flat_segment(h:d.good q p n=true)(g:Grid (mass q))(l:ℕ):
  d.roof.u*(4*segment (fun i=>mass q i 0) l p) ≤
   d.roof.u*flatUnits q p l (decide (d.u≤denRoof)):=by
 obtain⟨_,hp,hp',_,_⟩:=of_decide_eq_true h
 by_cases hd:d.u≤denRoof
 · have hs:0≤d.roof.u:=sub_nonneg.mpr (by exact_mod_cast hd)
   apply mul_le_mul_of_nonneg_left _ hs
   have hh:=Radial.flat_segment g (by omega:0<p) l
   simp only[flatUnits,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
    (show 1≤p by omega),Nat.cast_one,Nat.cast_ofNat]
   exact hh
 have hs:d.roof.u≤0:=sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
 apply mul_le_mul_of_nonpos_left _ hs
 have hh:=low_segment (g.xconvex 0) hp' l
 simp only[flatUnits,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
 exact hh
theorem Pitch.flat_sum(h:d.good q p n=true)(g:Grid (mass q)):
  d.roof.u*(4*series (p*n) (fun i=>mass q i 0))≤d.roof.u*d.flat q p n:=by
 have hh:=sum_le_sum (s:=range n) fun i _=>flat_segment h g (p*i)
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,total_segments] at hh
 rw[flat,sumN_eq,Nat.cast_sum]
 exact hh
theorem Pitch.diag_segment(h:d.good q p n=true)(g:Grid (mass q))(l:ℕ):
  4*segment (fun i=>mass q i (d.stop i)) l p ≤
   diagUnits q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1):=by
 obtain⟨ht,hp,_,_,_⟩:=of_decide_eq_true h
 have hl:d.stop (l+p)-1≤ if d.stop (l+p)=0 then 0 else d.stop l-1:=by
  have he:=d.stop_anti (Nat.le_add_right l p)
  split<;>omega
 have hh:=diagonal_segment (L:=d.stop) (l:=l) g (by omega:0<p) hl
  (fun k _ hk=>chord ht l hk)
 rw[diagUnits]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2≤p by omega),Nat.cast_ofNat]
 exact hh
theorem Pitch.diag_sum(h:d.good q p n=true)(g:Grid (mass q)):
  4*series (p*n) (fun i=>mass q i (d.stop i))≤d.diag q p n:=by
 rw[diag,sumN_eq,Nat.cast_sum,←total_segments,Finset.mul_sum]
 exact sum_le_sum fun i _=>diag_segment h g (p*i)
end
/- IrisAxisMean -/
section
theorem nat_sub_up(a b:ℕ):(a:ℚ)-b≤((a-b:ℕ):ℚ):=by
 rcases le_total a b with h|h
 · exact(sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
 rw[Nat.cast_sub h]
theorem Pitch.mean_bound(h:d.good q p n=true)(g:Grid (mass q)):
  4*mean (mass q) d.roof.value (p*n)≤d.units q p n:=by
 have hm:=(stable h).to_ledger (d.stops _) (placed h g)
 have hi:=flat_sum h g
 have hj:=mul_le_mul_of_nonneg_left (diag_sum h g)
  (show(0:ℚ)≤d.z*(d.y:ℚ) by positivity)
 unfold units
 apply le_trans _ (nat_sub_up _ _)
 refine(mul_le_mul_of_nonneg_left hm (by norm_num:(0:ℚ)≤4)).trans ?_
 rw[ledger,first_mass,first_full,first_column]
 unfold wall
 simp only[roof,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
 linarith only[hi,hj]
end
/- IrisAxisLine -/
section
def Cue.origin(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.horiz(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.bend(u:Cue)(r:Ticket)(lo hi:ℕ):=
 capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem area_width{x y:ℕ}(hy:0<y)(hxy:y≤x):y^2+x≤2*x*y:=by
 nlinarith only[Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line(u:Cue)(lo hi a b i j τ:ℕ)(hy:0<r.y)(hxy:r.y≤r.x):
  (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ =
   u.origin r lo hi+((denRoof:ℚ)-u.horiz r lo hi)*i +
   ((denRoof:ℚ)-u.vert r lo hi)*j+2*u.bend r lo hi*((τ:ℚ)-j):=by
 have h₀:=area_width hy hxy
 have h₁:r.y^2≤2*r.x*r.y:=by omega
 have h₂:r.x≤2*r.x*r.y-r.y^2:=by omega
 have h₃:r.y≤2*r.x:=by omega
 have h₄:1≤2*r.y:=by omega
 unfold origin horiz vert bend denRoof
 simp only[tangent,envelope,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
  Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
 have hs:(scale12:ℚ)≠0:=by norm_num[scale12]
 field_simp
 ring
end
/- IrisAxisRise -/
section
/- A vertical polynomial of degree τ has root multiplicity j ≤ τ.
The two nonnegative lengths j and τ-j pay the two slopes separately. -/
theorem pitch_rise(a b c z y i j τ:ℕ)(hj:j≤τ):
  let v:=max (denRoof-c) (2*z)
  let d:Pitch:=⟨a,b,v,1,0,y⟩
  (a:ℚ)+((denRoof:ℚ)-b)*i+((denRoof:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
    ≤ d.roof.value i τ:=by
 intro v d
 have ha:(denRoof:ℚ)-c≤v:=
  (nat_sub_up _ _).trans (by exact_mod_cast (le_max_left (denRoof-c) (2*z)))
 have hb:2*(z:ℚ)≤v:=by exact_mod_cast (le_max_right (denRoof-c) (2*z))
 have hc:(j:ℚ)≤τ:=by exact_mod_cast hj
 have htail:0≤d.roof.tail i τ:=le_max_left ..
 have hv:((denRoof:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j)≤v*(τ:ℚ):=by
  linarith only[mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
   mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
 change _≤(a:ℚ)+((denRoof:ℚ)-b)*i+(v:ℚ)*τ+d.roof.tail i τ
 linarith only[hv,htail]
theorem Cue.rise(u:Cue)(lo hi a b i j τ:ℕ)(hj:j≤τ)(hy:0<r.y)(hxy:r.y≤r.x):
  (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
   (u.pitch r lo hi).roof.value i τ:=by
 rw[u.line lo hi a b i j τ hy hxy]
 exact pitch_rise (u.origin r lo hi) (u.horiz r lo hi) (u.vert r lo hi)
  (u.bend r lo hi) r.y i j τ hj
end
/- IrisAxisDensity -/
section
def density(h a b:ℕ):ℚ:=
 57711357/100000000-162749920/(1000000*h) -
  (12814346/100000000)*(88021/a+88021/b)
theorem density_compare{A B c w:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hc:costCheck lo A B c w=true):
  3*(c:ℚ)<4*denRoof*88021*(w:ℚ)*density lo A B:=by
 have hx:=Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
 push_cast at hx
 unfold density
 have hl':0<(lo:ℚ):=by exact_mod_cast hl
 have ha':0<(A:ℚ):=by exact_mod_cast ha
 have hb':0<(B:ℚ):=by exact_mod_cast hb
 field_simp
 linarith only[hx]
theorem density_mono{A B:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hh:lo≤h)(ha':A≤a)(hb':B≤b):density lo A B≤density h a b:=by
 refine sub_le_sub (sub_le_sub le_rfl ?_) (mul_le_mul_of_nonneg_left
  (add_le_add ?_ ?_) (by norm_num))
 · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))
 · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ha')
 exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hb')
theorem denRoof_pos:0<(denRoof:ℚ):=by norm_num[denRoof,scale12]
theorem Pitch.deficit{a b:ℕ}
  (he:d.good q p n=true)(hg:Grid (mass q))
  (hl:0<lo)(ha:0<a)(hb:0<b)
  (hc:costCheck lo a b (d.units q p n) (wall q)=true)
  (htt:lo≤h)(ha':a≤q.a*q.A)(hb':b≤q.b*q.B):
  mean (mass q) (fun i j=>(3*h:ℚ)/denRoof*d.roof.value i j) (p*n) <
   density h (q.a*q.A) (q.b*q.B)*h*88021*wall q:=by
 have hh:=density_compare hl ha hb hc
 have hm:=d.mean_bound he hg
 have ht:=density_mono hl ha hb htt ha' hb'
 have hw:=mul_le_mul_of_nonneg_left ht
  (show 0≤(4:ℚ)*denRoof*88021*wall q by positivity)
 have hf:3*mean (mass q) d.roof.value (p*n) <
   (denRoof:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B):=by
  linarith only[hh,hm,hw]
 rw[mean_mul,div_mul_eq_mul_div]
 apply(div_lt_iff₀ denRoof_pos).mpr
 linarith only[mul_lt_mul_of_pos_left hf (show 0<(h:ℚ) by exact_mod_cast hl.trans_le htt)]
end
end
end
/- IrisRadialFilter -/
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
variable{m W:Form}{k:ℕ}
theorem Law.paid_step(p:Law F J N D G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B) 0 0)
  (hg:Grid (mass (tray F A B)))(hw:Monotone (W i))
  (ho:∀Q∈successive U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
   paid (mass (tray F A B)) W n i*planeA F*planeB F:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈successive U F i, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 let q:=tray F A B
 have hh:6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
   6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ):=by
  have h:=Nat.cast_le (α:=ℚ) |>.mpr (p.success_rank l hu hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  change _≤6*(finrank Ω (bin (tray F A B) i k):ℚ)-6*(finrank Ω (bin (tray F A B) (i+1) k):ℚ)
  linarith only[h]
 rw[mass_six,mass_six,←sub_mul,←sub_mul] at hh
 exact hh.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (paid_le hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.paid_all(p:Law F J N D G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B) 0 0)
  (hg:Grid (mass (tray F A B)))(hw:∀i<k,Monotone (W i))
  (ht:mass (tray F A B) k 0=0)
  (ho:∀i<k, ∀Q∈successive U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*(finrank Ω U:ℚ)≤(∑i∈range k,paid (mass (tray F A B)) W n i)*planeA F*planeB F:=by
 have hr:=sum_le_sum (s:=range k) (fun i hi=>p.paid_step l hu hg
  (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
 have h₁:=mass_six (tray F A B) k 0
 rw[ht,zero_mul,zero_mul] at h₁
 have hn:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
 have hz:(finrank Ω (successive U F k):ℚ)=0:=
  le_antisymm (by linarith only[h₁,hn]) (Nat.cast_nonneg _)
 let f (j:ℕ):=(finrank Ω (successive U F j):ℚ)
 have hb:=sum_backward f 0 k
 have hzx27:f k=0:=hz
 have hf:f 0=(finrank Ω U:ℚ):=by unfold f;rw[success_zero]
 simp only[zero_add,hzx27,hf,sub_zero] at hb
 rw[←Finset.mul_sum,←Finset.sum_mul,←Finset.sum_mul] at hr
 rw[←hb]
 exact hr
theorem Law.integrate(p:Law F J N D G)(l:PlaneLaw P F d)
  (ha:0<planeA F)(hb:0<planeB F){V:ℕ→ System}
  (hu:∀n,V n≤bin (tray F A B) 0 0)
  (hw:∀i<k,Monotone (W i))(hw':∀i<k, ∀j,0≤W i j)
  (ht:mass (tray F A B) k 0=0)
  (ho:∀n, ∀i<k, ∀Q∈successive (V n) F i, ¬F∣Q →
   (n+1:ℚ)≤W i ((vertical F Q).natDegree))(t:ℕ):
  6*(∑n∈range t,(finrank Ω (V n):ℚ))≤ mean (mass (tray F A B)) W k*planeA F*planeB F:=by
 have hg:=mass_grid (A:=A) (B:=B) l ha hb
 rw[Finset.mul_sum]
 refine(sum_le_sum (s:=range t) (fun n _=>p.paid_all l (hu n) hg hw ht (ho n))).trans ?_
 rw[←Finset.sum_mul,←Finset.sum_mul]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (payments hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end
/- IrisAxisVolume -/
section
open Finset
open scoped Classical
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:Decoders}{s:K}{t Γ:Finset K}{q:Tray}{d:Pitch}
theorem layer_bin(ha:0<q.a*q.A)(hb:0<q.b*q.B)(n:ℕ):
  layers g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 apply mem_bin.mpr
 intro e he
 have hb':=sections_le slots ![q.a*q.A-1,q.b*q.B-1] (marks5 g s t)
  (loadWeights (47294+h) (3*h)) (n+1) hQ
 rw[boxSpace,MvPolynomial.mem_restrictSupport_iff] at hb'
 obtain⟨hx,hy,hs⟩:=hb' he
 have hs₀:e 3≤q.a*q.A-1:=hs 0
 have hs₁:e 4≤q.b*q.B-1:=hs 1
 simp only[allowed,Nat.mul_zero,Nat.add_zero]
 exact⟨hx,hy,by omega,by omega⟩
def layerRank(g:Decoders)(s:K)(t:Finset K)(h:ℕ)(q:Tray):=
 ∑n∈range (horizon h),(finrank Ω (layers g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem layer_lower(sp:SupplyPrice7101)(pk:Packet g s t h)(hl:980≤h)(hh:h≤5433)
  (ha:0<q.a*q.A)(ha':q.a*q.A<p7000)
  (hb:0<q.b*q.B)(hb':q.b*q.B<p7000):
  density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b≤6*layerRank g s t h q:=by
 have he:=sp pk hl hh ha ha' hb hb'
 change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
  ≤ layerRank g s t h q at he
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num:(0:ℚ)≤6))
 unfold wall
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 ring
def load(d:Pitch)(h:ℕ):Form:=fun i j=>(3*h:ℚ)/denRoof*d.roof.value i j
theorem Law.layer_upper(p:Law F J N D G)(l:PlaneLaw P F 1)
  (ha:0<planeA F)(hb:0<planeB F)(hA:0<A)(hB:0<B)
  (hd:d.good (tray F A B) u.step u.num=true)
  (hu:∀n i, ∀Q∈successive (layers g s t h (planeA F*A) (planeB F*B) n) F i,
    ¬ F∣Q→(n+1:ℚ)≤load d h i ((vertical F Q).natDegree)):
  6*layerRank g s t h (tray F A B) ≤
   mean (mass (tray F A B)) (load d h) (u.step*u.num)*planeA F*planeB F:=by
 have he:=Pitch.stable hd
 have hh:=Pitch.placed hd (mass_grid l ha hb)
 have hn:(0:ℚ)≤(3*h:ℚ)/denRoof:=div_nonneg (by positivity) denRoof_pos.le
 exact p.integrate l ha hb (layer_bin (q:=tray F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
  (fun i _ j k hj=>mul_le_mul_of_nonneg_left (he.mono i hj) hn)
  (fun i hi j=>mul_nonneg hn (he.nonneg hi.le j))
  (hh.right _ 0 le_rfl) (fun n i _=>hu n i) (horizon h)
end
end Iris71.Geo.Radial
end
end
