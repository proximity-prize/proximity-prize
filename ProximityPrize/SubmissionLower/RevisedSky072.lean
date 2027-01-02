import ProximityPrize.SubmissionLower.RevisedNorth046
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 100000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzCompress -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial Finset
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
section
abbrev nqc:=Fin 4 →₀ ℕ
def reindex(H:Law)(S:Finset nqc)(f:nqc→nqc):Law:=
 ∑d∈S,monomial (f d) (H.coeff d)
variable{H:Law}{S:Finset nqc}{f:nqc→nqc}{d:nqc}{i:Fin 4}{k:ℕ}
theorem nqm(hf:Set.InjOn f S)(hd:d∈S):
  (reindex H S f).coeff (f d)=H.coeff d:=by
 rw[reindex,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
 intro u hu hne
 rw[coeff_monomial,ite_eq_right (fun he=>hne (hf hu hd he))]
theorem nqp(hf:Set.InjOn f S)(hd:d∈S)(hh:d∈H.support):
  reindex H S f≠0:=by
 have hc:=nqm (H:=H) hf hd
 intro hz
 simp only[hz,AddMonoidAlgebra.coeff_zero] at hc
 exact(mem_support_iff.mp hh) hc.symm
theorem nqn(hc:∀d∈S,f d i≤k):degreeOf i (reindex H S f)≤k:=by
 rw[degreeOf_eq_sup]
 apply Finset.sup_le_iff.mpr
 intro u hu
 unfold reindex at hu
 obtain⟨d,hd,he⟩:=mem_biUnion.mp (support_sum hu)
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 · rw[mem_singleton] at he
   exact he ▸ hc d hd
theorem nqo(H:Law)(S:Finset nqc)(f:nqc→nqc)(P:Fin 4→a6N):
  eval P (reindex H S f) =
   ∑d∈S,H.coeff d*(P 0^f d 0*P 1^f d 1*P 2^f d 2*P 3^f d 3):=by
 rw[reindex,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
def nqe(d:nqc):nqc:=
 Finsupp.single 0 (d 0)+Finsupp.single 1 (d 1)+Finsupp.single 3 (tag d)
@[simp] theorem nqf (d:nqc):nqe d 0=d 0:=by simp[nqe]
@[simp] theorem nqg (d:nqc):nqe d 1=d 1:=by simp[nqe]
@[simp] theorem nqh (d:nqc):nqe d 2=0:=by simp[nqe]
@[simp] theorem nqi (d:nqc):nqe d 3=tag d:=by simp[nqe]
def pack(H:Law):Law:=reindex H H.support nqe
theorem a8w(hm:degreeOf 2 H<p)(hn:H≠0):pack H≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 refine nqp ?_ hd hd
 intro u hu v hv he
 have hs (j:Fin 4):=DFunLike.congr_fun he j
 have h₀:=hs 0
 have h₁:=hs 1
 have h₃:=hs 3
 simp only[nqf,nqg,nqi] at h₀ h₁ h₃
 exact np2 (i:=v 0) (j:=v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
  (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem nqj(H:Law):degreeOf 0 (pack H)≤degreeOf 0 H:=by
 refine nqn fun d hd=> ?_
 rw[nqf]
 exact le_degreeOf_of_mem_support 0 hd
theorem nqk(H:Law):degreeOf 1 (pack H)≤degreeOf 1 H:=by
 refine nqn fun d hd=> ?_
 rw[nqg]
 exact le_degreeOf_of_mem_support 1 hd
theorem a8s(H:Law):degreeOf 2 (pack H)=0:=by
 exact Nat.eq_zero_of_le_zero (nqn fun d _=>(nqh d).le)
theorem a8t(H:Law):degreeOf 3 (pack H)≤a8L H:=by
 refine nqn fun d hd=> ?_
 rw[nqi]
 exact Nat.add_le_add (le_degreeOf_of_mem_support 2 hd)
  (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hd))
theorem a8u(H:Law)(u v:a6N)(z:K):
  eval ![u,v,0,seed z] (pack H)=eval ![u,v,seed z,seed (σ z)] H:=by
 rw[pack,nqo,eval_eq' _ H]
 refine sum_congr rfl fun d hd=> ?_
 rw[Fin.prod_univ_four,nqf,nqg,nqh,nqi,pow_zero,mul_one]
 change H.coeff d*(u^d 0*v^d 1*seed z^tag d) =
  H.coeff d*(u^d 0*v^d 1*seed z^d 2*seed (σ z)^d 3)
 rw[npU,tag,pow_add,pow_mul,mul_assoc (u^d 0*v^d 1)]
theorem nql(hv:degreeOf 1 H=0)(g:a5j)(z:K):
  eval (Curve.m6G g z) (pack H)=eval (point g z) H:=by
 rw[Curve.m6G,a8u,eval_eq',eval_eq']
 refine sum_congr rfl fun d hd=> ?_
 have h:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 rw[Fin.prod_univ_four,Fin.prod_univ_four,h,pow_zero,pow_zero]
 rfl
theorem Input.h5F(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hn:H≠0)
  {D E:ℕ}(hd:degreeOf 0 H≤D)(hv:degreeOf 1 H=0)
  (hm:degreeOf 2 H<p)(he:a8L H≤E)(hlo:2≤D)(hhi:D≤448)
  (hh:a6y g Γ H):
  10000*Γ.card≤10000*D+10000*E+89000*(D-1)*E:=by
 refine h.m6J hΓ (a8w hm hn)
  (Nat.eq_zero_of_le_zero ((nqk H).trans hv.le)) (a8s H)
  ((nqj H).trans hd) ((a8t H).trans he) hlo hhi ?_
 intro z hz
 rw[nql hv]
 exact hh z hz
end
/- QuartzTwist -/
section
variable{H:Law}{d:Fin 4 →₀ ℕ}{z:K}
theorem geM(hd:d∈H.support):d 0+d 1≤jetDegree H:=by
 have h:Finsupp.weight ![1,1,0,0] d≤jetDegree H:=Finset.le_sup hd
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
 simpa using h
def atom(H:Law)(i j:ℕ)(z:K):a6N:=(slice H i j).eval (seed z)
theorem nqd(H:Law)(i j:ℕ)(z:K):
  atom H i j z= ∑d∈npW H i j,H.coeff d *
   (seed z^d 2*seed (σ z)^d 3):=by
 simp only[atom,slice,Polynomial.eval_finsetSum,Polynomial.eval_monomial,tag,pow_add,
  pow_mul,npU]
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzResultant -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H J:Law}{i:Fin 4}{d:nqc}{x y u v s q D E:ℕ}
theorem nrg(hd:d∈(pderiv i H).support):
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
theorem nqU(i:Fin 4)(H:Law):
  jetDegree (pderiv i H)≤jetDegree H:=by
 apply jetDegree_le
 intro d hd
 have h:=geM (nrg hd)
 simp only[Finsupp.add_apply] at h
 omega
theorem h5p(H:Law):degreeOf 0 H≤jetDegree H:=by
 rw[degreeOf_eq_sup]
 exact Finset.sup_le_iff.mpr fun d hd=>(Nat.le_add_right _ _).trans (geM hd)
theorem nrI(H:Law):degreeOf 0 (pderiv 1 H)≤jetDegree H-1:=by
 rw[degreeOf_eq_sup]
 apply Finset.sup_le_iff.mpr
 intro d hd
 have h:=geM (nrg hd)
 simp at h
 omega
theorem nqy(hn:J≠0)(hlt:degreeOf i J<degreeOf i H):¬ H∣J:=by
 rintro ⟨T,rfl⟩
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hlt
 omega
theorem nrh{H:Law}(h₀:0<degreeOf i H)(h₁:degreeOf i H<p):
  pderiv i H≠0:=by
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[Ne,CharP.cast_eq_zero_iff a6N K1.p]
 intro hd
 exact h₁.not_ge (Nat.le_of_dvd h₀ hd)
theorem nri(h₀:0<degreeOf i H)(h₁:degreeOf i H<p):
  ¬ H∣pderiv i H:=by
 exact nqy (nrh h₀ h₁)
  ((degreeOf_pderiv_le_sub_one i H).trans_lt (by omega))
def ab6(H J:Law):Law:=pderiv 1 H*J-pderiv 1 J*H
theorem nqL(hir:Irreducible H)(hv:degreeOf 1 H=1)
  (hnd:¬ H∣J):ab6 H J≠0:=by
 have hp:=nri (i:=1) (H:=H) (by omega) (by rw[hv];decide)
 intro he
 have hdiv:H∣pderiv 1 H*J:=by
  rw[sub_eq_zero.mp he]
  exact dvd_mul_left ..
 exact hnd ((hir.prime.dvd_or_dvd hdiv).resolve_left hp)
theorem nrJ(hv:degreeOf 1 H≤1):degreeOf 1 (pderiv 1 H)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 H).trans (by omega))
theorem nqM(hv:degreeOf 1 H≤1)(hw:degreeOf 1 J≤1):
  degreeOf 1 (ab6 H J)=0:=by
 have h:degreeOf 1 (ab6 H J)≤1:=by
  unfold ab6
  refine(degreeOf_sub_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))
  · rw[nrJ hv,zero_add];exact hw
  · rw[nrJ hw,zero_add];exact hv
 by_contra hne
 apply nrh (Nat.pos_of_ne_zero hne) (h.trans_lt Dp)
 rw[ab6,map_sub,pderiv_mul,pderiv_mul,
  pderiv_eq_zero_of_degreeOf_eq_zero (nrJ hv),
  pderiv_eq_zero_of_degreeOf_eq_zero (nrJ hw)]
 ring
theorem nqI(H J:Law)(i:Fin 4):
  degreeOf i (ab6 H J)≤degreeOf i H+degreeOf i J:=by
 unfold ab6
 refine(degreeOf_sub_le ..).trans (max_le
  ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))
 · exact Nat.add_le_add_right (degreeOf_pderiv_le ..) _
 · rw[Nat.add_comm (degreeOf i H)]
   exact Nat.add_le_add_right (degreeOf_pderiv_le ..) _
theorem nqJ(hx:jetDegree H≤x)(hy:jetDegree J≤y)
  (hp:1≤x)(hq:1≤y):degreeOf 0 (ab6 H J)≤x+y-1:=by
 unfold ab6
 have h₁:=nrI H
 have h₂:=nrI J
 have h₃:=h5p H
 have h₄:=h5p J
 exact(degreeOf_sub_le ..).trans (max_le
  ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega)))
theorem nqK(H J:Law):
  a8L (ab6 H J)≤a8L H+a8L J:=by
 have h₂:=nqI H J 2
 have h₃:=Nat.mul_le_mul_left p (nqI H J 3)
 rw[Nat.mul_add] at h₃
 unfold a8L
 omega
theorem nqH(hH:a6y g Γ H)(hJ:a6y g Γ J):
  a6y g Γ (ab6 H J):=by
 intro z hz
 rw[ab6,map_sub,map_mul,map_mul,hH z hz,hJ z hz,mul_zero,mul_zero,sub_zero]
end
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
/- QuartzPlan -/
section
abbrev d₀:ℕ:=131071
abbrev agI:ℕ:=262144
abbrev target:ℕ:=178276
abbrev akR:ℕ:=152
abbrev ati:ℕ:=47053
abbrev cap:ℕ:=309234
abbrev far:ℕ:=215091
def kcB(B w:ℕ):= ∑l∈range (B+1),(min l w+1)
def weights(B w:ℕ):= ∑l∈range (B+1),l*(min l w+1)
def area(B w m:ℕ):= ∑l∈range (B+1),
 ∑j∈range (min l w+1),(m+min l w-l-2*j)
def active(B w:ℕ)(limit:ℤ):=
 ∑l∈range (B+1),((min l w+1:ℕ):ℤ)*max 0 (limit-d₀*(l:ℤ))
structure a5l where
 B:ℕ
 w:ℕ
 m:ℕ
 u:ℕ
 k:ℕ
 deriving DecidableEq
namespace a5l
variable(p:a5l)
def degree:=p.B+2*p.w
def time (t : ℤ) : ℤ := p.m * (target : ℤ) + p.u * (t-akR)
def big(t:ℤ):ℤ:=
 kcB p.B p.w*p.time t-d₀*(weights p.B p.w:ℤ) -
  ((agI-t)*area p.B p.w p.m+t*area p.B p.w (p.m+p.u))
def small(x t:ℤ):ℤ:=
 active (p.B-3) (p.w-1) (p.time t-3*(d₀:ℤ)-x)
def aav(x t n:ℤ):ℤ:=
 (agI-n)*area (p.B-3) (p.w-1) (p.m-1) +
  (n-x)*area (p.B-3) (p.w-1) (p.m-2) +
  (x-t)*area (p.B-3) (p.w-1) (p.m-3) +
  t*area (p.B-3) (p.w-1) (p.m+p.u-4)
def nq4(r x t n:ℤ):ℤ:=p.k*p.big t-r*(p.small x t-p.aav x t n)
def regular:Prop:=3≤p.B∧p.B≤36∧1≤p.w∧p.w≤7∧p.w≤p.B ∧
 17≤p.m∧p.m≤26∧p.m+p.u=p.B+p.w∧2≤p.k∧p.k≤26 ∧
 (10+89*(p.degree-1))*(p.k+p.w)≤79090
instance:Decidable p.regular:=by unfold regular;infer_instance
end a5l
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
theorem nqr(B w:ℕ)(ha:0≤a)(hb:0≤b)(hx:interpolate a b x₀ x₁ x₂):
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
abbrev nrN:Panel:=MvPolynomial.X 0
abbrev nrO:Panel:=MvPolynomial.X 1
abbrev a9b:Panel:=MvPolynomial.X 2
abbrev nrS:Panel:=MvPolynomial.X 3
def a7P(P:Panel):=weightedTotalDegree ![1,1,0,0] P
def ht(P:Panel):=weightedTotalDegree ![d₀,d₀,1,0] P
def grade(d:Exp):=d₀*(d 0+d 1)+d 2
variable{P Q:Panel}{d:Exp}{i:Fin 4}{m n:ℕ}
theorem nqN(w:Fin 4→ℕ)(d:Exp):
  Finsupp.weight w d=d 0*w 0+d 1*w 1+d 2*w 2+d 3*w 3:=by
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
 simp only[smul_eq_mul]
theorem nqS:a7P P≤ m↔ ∀d∈P.support,d 0+d 1≤ m:=by
 rw[a7P,weightedTotalDegree,Finset.sup_le_iff]
 simp[nqN]
theorem lcN:ht P≤ m↔ ∀d∈P.support,grade d≤ m:=by
 rw[ht,weightedTotalDegree,Finset.sup_le_iff]
 simp[nqN,grade,Nat.add_mul,Nat.mul_comm d₀]
theorem a7Q(hd:d∈P.support):d 0+d 1≤a7P P:=nqS.mp le_rfl d hd
theorem nqQ(hd:d∈P.support):grade d≤ht P:=lcN.mp le_rfl d hd
theorem nqx(P:Panel):degreeOf 0 P≤a7P P:=by
 rw[degreeOf_eq_sup]
 exact Finset.sup_le_iff.mpr fun _ hd=>(Nat.le_add_right ..).trans (a7Q hd)
theorem a7h(P:Panel):degreeOf 1 P≤a7P P:=by
 rw[degreeOf_eq_sup]
 exact Finset.sup_le_iff.mpr fun _ hd=>(Nat.le_add_left ..).trans (a7Q hd)
theorem nrR(w:Fin 4→ℕ)(i:Fin 4):weightedTotalDegree w (MvPolynomial.X i:Panel) =
  w i:=by
 rw[MvPolynomial.X,weightedTotalDegree_monomial _ _ _ one_ne_zero,nqN]
 fin_cases i<;>simp
theorem nrP(w:Fin 4→ℕ)(P Q:Panel):
  weightedTotalDegree w (P+Q)≤ max (weightedTotalDegree w P) (weightedTotalDegree w Q):=by
 apply Finset.sup_le_iff.mpr
 intro d hd
 rcases mem_union.mp (support_add hd) with h|h
 · exact le_max_of_le_left (Finset.le_sup h)
 · exact le_max_of_le_right (Finset.le_sup h)
theorem k1w{ι:Type}(w:Fin 4→ℕ)(s:Finset ι)(f:ι→ Panel)
  (hf:∀i∈s,weightedTotalDegree w (f i)≤ m):
  weightedTotalDegree w (∑i∈s,f i)≤ m:=by
 apply Finset.sup_le_iff.mpr
 intro d hd
 obtain⟨i,hi,he⟩:=mem_biUnion.mp (support_sum hd)
 exact(Finset.le_sup he).trans (hf i hi)
theorem nq7(d:Exp)(a:L):monomial d a =
  MvPolynomial.C a*(nrN^(d 0)*nrO^(d 1)*a9b^(d 2)*nrS^(d 3)):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
theorem subst_monomial(f:Fin 4→ Panel)(d:Exp)(a:L):
  bind₁ f (monomial d a)=MvPolynomial.C a *
   (f 0^(d 0)*f 1^(d 1)*f 2^(d 2)*f 3^(d 3)):=by
 simp only[nq7,nrN,nrO,a9b,nrS,map_mul,map_pow,bind₁_C_right,bind₁_X_right]
theorem nrQ(w:Fin 4→ℕ)(P:Panel)(f:Fin 4→ Panel)
  (hf:∀d∈P.support,
   d 0*weightedTotalDegree w (f 0)+d 1*weightedTotalDegree w (f 1) +
   d 2*weightedTotalDegree w (f 2)+d 3*weightedTotalDegree w (f 3)≤ m):
  weightedTotalDegree w (bind₁ f P)≤ m:=by
 rw[P.as_sum,map_sum]
 apply k1w
 intro d hd
 rw[subst_monomial]
 refine(weightedTotalDegree_mul_le ..).trans ?_
 rw[weightedTotalDegree_C,zero_add]
 exact(weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
  ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
   ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
    (weightedTotalDegree_pow_le ..) (weightedTotalDegree_pow_le ..)))
   (weightedTotalDegree_pow_le ..))) (weightedTotalDegree_pow_le ..)).trans (hf d hd))
theorem nqA(hd:d∈(pderiv i P).support):
  d+Finsupp.single i 1∈P.support:=by
 rw[mem_support_iff,coeff_pderiv] at hd
 exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
theorem nqT(i:Fin 4)(hi:i=0∨i=1)(P:Panel):
  a7P (pderiv i P)≤a7P P-1:=by
 apply nqS.mpr
 intro d hd
 have h:=a7Q (nqA hd)
 rcases hi with rfl|rfl<;>simp at h<;>omega
theorem nqR(i:Fin 4)(hi:i=0∨i=1)(P:Panel):
  ht (pderiv i P)≤ht P-d₀:=by
 apply lcN.mpr
 intro d hd
 have h:=nqQ (nqA hd)
 unfold grade at *
 rcases hi with rfl|rfl<;>simp at h<;>unfold d₀ at *<;>omega
end
/- QuartzGrade -/
section
variable{P Q:Panel}{d:Exp}{i:Fin 4}{m n:ℕ}
theorem a7r:a9b^n∣P↔ ∀d∈P.support,n≤d 2:=by
 constructor
 · rintro ⟨Q,rfl⟩ d hd
   obtain⟨a,ha,b,_,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
   rw[a9b,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
   rw[ha,Finsupp.add_apply,Finsupp.single_eq_same]
   exact Nat.le_add_right ..
 · intro h
   rw[P.as_sum]
   refine Finset.dvd_sum fun d hd=> ?_
   rw[nq7]
   exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow _ (h d hd)) _) _) _
theorem nqv(h:a9b^n∣P)(hd:d 2<n):P.coeff d=0:=by
 by_contra he
 exact hd.not_ge (a7r.mp h d (mem_support_iff.mpr he))
theorem nqE(hi:i≠2)(h:a9b^n∣P):a9b^n∣pderiv i P:=by
 refine a7r.mpr fun d hd=> ?_
 have ht:=a7r.mp h _ (nqA hd)
 simpa[hi] using ht
theorem nqD(h:a9b^m∣P)(h':a9b^n∣Q):a9b^(m+n)∣P*Q:=by
 rw[pow_add]
 exact mul_dvd_mul h h'
theorem nqB(h:a9b^(m+n)∣a9b^m*P):a9b^n∣P:=by
 rw[pow_add] at h
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero _))).mp h
theorem nqG(h:a9b^(n+1)∣a9b*P):a9b^n∣P:=by
 rw[add_comm n 1] at h
 exact nqB (m:=1) (by rw[pow_one];exact h)
theorem nqF(h:a9b^n∣P)(hn:¬a9b^(n+1)∣P)
  (hh:a9b^m∣P*Q):a9b^(m-n)∣Q:=by
 obtain⟨R,rfl⟩:=h
 have hr:¬ a9b∣R:=by
  intro hc
  exact hn (by rw[pow_succ];exact mul_dvd_mul_left _ hc)
 rcases le_total n m with he|he
 · apply(prime_X (i:=(2:Fin 4))).pow_dvd_of_dvd_mul_left _ hr
   apply nqB (m:=n)
   rw[Nat.add_sub_of_le he,←mul_assoc]
   exact hh
 · rw[Nat.sub_eq_zero_of_le he,pow_zero]
   exact one_dvd _
theorem nqC(c:L)(hc:c≠0)
  (h:a9b^n∣MvPolynomial.C c*P):a9b^n∣P:=by
 have he:P=MvPolynomial.C c⁻¹*(MvPolynomial.C c*P):=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
 rw[he]
 exact dvd_mul_of_dvd_right h _
def nqw(n:ℕ):Submodule L Panel:=(Ideal.span ({a9b^n}:Set Panel)).restrictScalars L
theorem nq1:P∈nqw n↔a9b^n∣P:=Ideal.mem_span_singleton
def trim(n:ℕ):Panel →ₗ[L] Panel ⧸ nqw n:=(nqw n).mkQ
theorem trim_zero:trim n P=0↔a9b^n∣P:=
 (Submodule.Quotient.mk_eq_zero _).trans nq1
theorem trim_add(h:a9b^n∣P-Q):trim n P=trim n Q:=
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
def center:Panel:=MvPolynomial.C A.c₀+MvPolynomial.C A.c₁*nrS
def c(z:L):=A.c₀+A.c₁*z
def nqP:Fin 4→ Panel:= ![A.center+a9b*nrN,nrN+a9b*nrO,
 a9b+MvPolynomial.C A.α,nrS]
def shift:Panel →ₐ[L] Panel:=bind₁ A.nqP
@[simp] theorem aoz (a:L):A.shift (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem aoA (i:Fin 4):A.shift (MvPolynomial.X i)=A.nqP i:=bind₁_X_right ..
@[simp] theorem nrE:A.shift nrN=A.center+a9b*nrN:=A.aoA _
@[simp] theorem shift_v:A.shift nrO=nrN+a9b*nrO:=A.aoA _
@[simp] theorem nrF:A.shift a9b=a9b+MvPolynomial.C A.α:=A.aoA _
@[simp] theorem nrG:A.shift nrS=nrS:=A.aoA _
@[simp] theorem nrB:A.shift A.center=A.center:=by
 rw[center,map_add,map_mul,aoz,aoz,nrG]
theorem nrC(P:Panel):
  pderiv 0 (A.shift P) =
   a9b*A.shift (pderiv 0 P)+A.shift (pderiv 1 P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp only[aoz,pderiv_C,map_zero,mul_zero,zero_add]
 | add P Q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | mul_X P j hp=>
  have ha:pderiv 0 (A.shift (MvPolynomial.X j)) =
    a9b*A.shift (pderiv 0 (MvPolynomial.X j))+A.shift (pderiv 1 (MvPolynomial.X j)):=by
   fin_cases j <;>
    simp[nqP,center,a9b,nrN,nrO,nrS,pderiv_X]
  rw[map_mul,pderiv_mul,pderiv_mul,pderiv_mul,hp,ha]
  simp only[map_add,map_mul]
  ring
theorem nrD(P:Panel):pderiv 1 (A.shift P)=a9b*A.shift (pderiv 1 P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp only[aoz,pderiv_C,map_zero,mul_zero]
 | add P Q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | mul_X P j hp=>
  have ha:pderiv 1 (A.shift (MvPolynomial.X j)) =
    a9b*A.shift (pderiv 1 (MvPolynomial.X j)):=by
   fin_cases j <;>
    simp[nqP,center,a9b,nrN,nrO,nrS,pderiv_X]
  rw[map_mul,pderiv_mul,pderiv_mul,hp,ha]
  simp only[map_add,map_mul]
  ring
theorem shift₂{P:Panel}(hv:pderiv 1 (pderiv 1 P)=0):
  pderiv 0 (pderiv 0 (A.shift P)) =
   a9b^2*A.shift (pderiv 0 (pderiv 0 P)) +
   2*a9b*A.shift (pderiv 0 (pderiv 1 P)):=by
 have hx:pderiv 0 a9b=0:=by simp[a9b,pderiv_X]
 rw[nrC,map_add,pderiv_mul,hx,nrC,nrC,hv,map_zero,pderiv_comm 1 0 P]
 ring
theorem shift₃{P:Panel}(hv:pderiv 1 (pderiv 1 P)=0):
  pderiv 0 (pderiv 0 (pderiv 0 (A.shift P))) =
   a9b^3*A.shift (pderiv 0 (pderiv 0 (pderiv 0 P))) +
   3*a9b^2*A.shift (pderiv 0 (pderiv 0 (pderiv 1 P))):=by
 have hx:pderiv 0 a9b=0:=by simp[a9b,pderiv_X]
 have hh:pderiv 0 (2:Panel)=0:=by
  have hc:(MvPolynomial.C (2:L):Panel)=2:=map_ofNat _ _
  rw[←hc,pderiv_C]
 rw[A.shift₂ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,hx,hh,
  nrC,nrC,pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
  pderiv_comm 1 0 (pderiv 1 P),hv,map_zero,map_zero]
 ring
end Frame
end
/- QuartzMove -/
section
def scale:Panel →ₐ[L] Panel:=bind₁ ![a9b*nrN,nrN+a9b*nrO,a9b,nrS]
@[simp] theorem nrt (a:L):scale (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem nru (i:Fin 4):
  scale (MvPolynomial.X i)= ![a9b*nrN,nrN+a9b*nrO,a9b,nrS] i:=bind₁_X_right ..
@[simp] theorem nrx:scale nrN=a9b*nrN:=nru _
@[simp] theorem nry:scale nrO=nrN+a9b*nrO:=nru _
@[simp] theorem nrz:scale a9b=a9b:=nru _
@[simp] theorem nrA:scale nrS=nrS:=nru _
namespace Frame
variable(A:Frame)
def move:Panel →ₐ[L] Panel:=bind₁ ![nrN+A.center,nrO,a9b+MvPolynomial.C A.α,nrS]
@[simp] theorem nq8 (a:L):A.move (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem nq9 (i:Fin 4):
  A.move (MvPolynomial.X i)= ![nrN+A.center,nrO,a9b+MvPolynomial.C A.α,nrS] i:=bind₁_X_right ..
@[simp] theorem nrc:A.move nrN=nrN+A.center:=A.nq9 _
@[simp] theorem l5Q:A.move nrO=nrO:=A.nq9 _
@[simp] theorem nre:A.move a9b=a9b+MvPolynomial.C A.α:=A.nq9 _
@[simp] theorem nrf:A.move nrS=nrS:=A.nq9 _
@[simp] theorem nrb (B:Frame):A.move B.center=B.center:=by
 rw[center,map_add,map_mul,nq8,nq8,nrf]
def reverse:Frame:=⟨-A.α,-A.c₀,-A.c₁⟩
@[simp] theorem reverse_reverse:A.reverse.reverse=A:=by simp[reverse]
@[simp] theorem nro:A.reverse.center= -A.center:=by
 simp[reverse,center,neg_mul,add_comm]
@[simp] theorem nra (P:Panel):A.reverse.move (A.move P)=P:=by
 have he:A.reverse.move.comp A.move=AlgHom.id L Panel:=by
  ext i:1
  fin_cases i<;>simp[reverse,center,nrN,nrO,a9b,nrS]<;>ring
 exact DFunLike.congr_fun he _
theorem a8O(P:Panel):A.shift P=scale (A.move P):=by
 have he:A.shift=scale.comp A.move:=by
  ext i:1
  fin_cases i<;>simp[nqP,center,nrN,nrO,a9b,nrS]<;>ring
 exact DFunLike.congr_fun he _
theorem nrd(w:Fin 4→ℕ)(P:Panel){m:ℕ}
  (h:∀d∈P.support,d 0*max (w 0) (w 3)+d 1*w 1+d 2*w 2+d 3*w 3≤ m):
  weightedTotalDegree w (A.move P)≤ m:=by
 have hc:weightedTotalDegree w A.center≤w 3:=by
  refine(nrP ..).trans (max_le ?_ ?_)
  · rw[weightedTotalDegree_C];exact Nat.zero_le _
  · refine(weightedTotalDegree_mul_le ..).trans ?_
    rw[weightedTotalDegree_C,zero_add,nrR]
 have hu:weightedTotalDegree w (nrN+A.center)≤ max (w 0) (w 3):=by
  refine(nrP ..).trans (max_le_max ?_ hc)
  rw[nrR]
 have hx:weightedTotalDegree w (a9b+MvPolynomial.C A.α)≤w 2:=by
  refine(nrP ..).trans ?_
  rw[nrR,weightedTotalDegree_C,max_eq_left (Nat.zero_le _)]
 apply nrQ
 intro d hd
 have hv:weightedTotalDegree w nrO≤w 1:=le_of_eq (nrR ..)
 have hz:weightedTotalDegree w nrS≤w 3:=le_of_eq (nrR ..)
 exact le_trans (Nat.add_le_add (Nat.add_le_add
  (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv))
  (Nat.mul_le_mul_left _ hx)) (Nat.mul_le_mul_left _ hz)) (h d hd)
theorem a8h(P:Panel):a7P (A.move P)≤a7P P:=by
 apply A.nrd
 intro d hd
 simpa using a7Q hd
theorem a8k(P:Panel):degreeOf 1 (A.move P)≤degreeOf 1 P:=by
 rw[←weightedTotalDegree_piSingle]
 apply A.nrd
 intro d hd
 have hh:d 1≤degreeOf 1 P:=degreeOf_le_iff.mp le_rfl _ hd
 simpa[Pi.single_apply] using hh
theorem a8j(P:Panel):degreeOf 3 (A.move P)≤degreeOf 3 P+a7P P:=by
 rw[←weightedTotalDegree_piSingle]
 apply A.nrd
 intro d hd
 have hh:d 3≤degreeOf 3 P:=degreeOf_le_iff.mp le_rfl _ hd
 have hu:=a7Q hd
 simp
 omega
end Frame
end
/- QuartzRise -/
section
def arh(d:Exp):=d+Finsupp.single 2 (d 0+d 1)
theorem nrp:Function.Injective arh:=by
 intro d e h
 have h₀:=DFunLike.congr_fun h 0
 have h₁:=DFunLike.congr_fun h 1
 simp[arh] at h₀ h₁
 unfold arh at h
 rw[h₀,h₁] at h
 exact add_right_cancel h
def aba(P:Panel):= ∑d∈P.support,monomial (arh d) (P.coeff d)
def high(P:Panel):= ∑d∈P.support,d 1•monomial (arh d) (P.coeff d)
variable{P:Panel}{d:Exp}{n:ℕ}
theorem nqu(hd:d∈P.support):(aba P).coeff (arh d)=P.coeff d:=by
 rw[aba,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
 intro e _ he
 rw[coeff_monomial,ite_eq_right (nrp.ne he)]
theorem nqt(hd:d∈P.support)(h:d 1=1):
  (high P).coeff (arh d)=P.coeff d:=by
 rw[high,coeff_sum,sum_eq_single_of_mem d hd,h,one_smul,coeff_monomial,ite_eq_left rfl]
 intro e _ he
 rw[coeff_smul,coeff_monomial,ite_eq_right (nrp.ne he),smul_zero]
theorem bi0(h:d 1≤1)(c:L):
  nrO*pderiv 1 (scale (monomial d c))=d 1•monomial (arh d) c ∧
  a9b*monomial (arh d) c =
   a9b*scale (monomial d c)-nrN*pderiv 1 (scale (monomial d c)):=by
 rw[arh,monomial_add_single,nq7]
 simp only[map_mul,map_pow,nrt,nrx,nry,nrz,nrA]
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hd|hd <;>
  simp[hd,nrO,nrN,a9b,nrS,pderiv_X,pow_add,mul_pow] <;>
  (try constructor)<;>ring
theorem nrw(h:degreeOf 1 P≤1):
  nrO*pderiv 1 (scale P)=high P ∧
  a9b*aba P=a9b*scale P-nrN*pderiv 1 (scale P):=by
 have he:scale P= ∑d∈P.support,scale (monomial d (P.coeff d)):=by
  rw[←map_sum,←P.as_sum]
 rw[he,map_sum,high,aba,mul_sum,mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
 constructor
 · exact sum_congr rfl fun d hd=>(bi0 (degreeOf_le_iff.mp h d hd) _).1
 · exact sum_congr rfl fun d hd=>(bi0 (degreeOf_le_iff.mp h d hd) _).2
theorem nrv(h:degreeOf 1 P≤1)(hq:a9b^(n+1)∣scale P)
  (hd:d∈P.support):
  n≤d 2+d 0+d 1∧(d 1=1→n≤d 2+d 0):=by
 obtain⟨ha,hb⟩:=nrw h
 have hp:=nqE (i:=1) Dp hq
 have hs:a9b^n∣aba P:=
  nqG (hb.symm ▸ dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _))
 have hh:a9b^(n+1)∣high P:=ha ▸ dvd_mul_of_dvd_right hp _
 constructor
 · have he:arh d∈(aba P).support:=
    mem_support_iff.mpr ((nqu hd).symm ▸ mem_support_iff.mp hd)
   simpa[arh,add_assoc] using a7r.mp hs _ he
 · intro hv
   have he:arh d∈(high P).support:=
    mem_support_iff.mpr ((nqt hd hv).symm ▸ mem_support_iff.mp hd)
   have hb':=a7r.mp hh _ he
   simp[arh,hv] at hb'
   omega
end
/- QuartzContact -/
section
def mixed(P:Panel):=pderiv 0 (pderiv 1 P)
def tip(P:Panel):=pderiv 0 (mixed P)
theorem flat{P:Panel}(hv:degreeOf 1 P≤1):pderiv 1 (pderiv 1 P)=0:=
 pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
  ((degreeOf_pderiv_le_sub_one 1 P).trans (by omega)))
theorem nq6(P:Panel):ht (mixed P)≤ht P-2*d₀:=by
 have h₀:=nqR 0 (.inl rfl) (pderiv 1 P)
 have h₁:=nqR 1 (.inr rfl) P
 rw[show 2*d₀=d₀+d₀ by ring, ←Nat.sub_sub]
 exact h₀.trans (Nat.sub_le_sub_right h₁ _)
theorem nrM(P:Panel):ht (tip P)≤ht P-3*d₀:=by
 have h₀:=nqR 0 (.inl rfl) (mixed P)
 have h₁:=nq6 P
 rw[show 3*d₀=2*d₀+d₀ by ring, ←Nat.sub_sub]
 exact h₀.trans (Nat.sub_le_sub_right h₁ _)
theorem nq5(P:Panel):a7P (mixed P)≤a7P P-2:=by
 have h₀:=nqT 0 (.inl rfl) (pderiv 1 P)
 have h₁:=nqT 1 (.inr rfl) P
 unfold mixed
 omega
theorem nrL(P:Panel):a7P (tip P)≤a7P P-3:=by
 have h₀:=nqT 0 (.inl rfl) (mixed P)
 have h₁:=nq5 P
 unfold tip
 omega
namespace Frame
variable{A:Frame}{P:Panel}
theorem mixed_dvd₂(hv:degreeOf 1 P≤1)(hq:a9b^2∣A.shift P):
  a9b^1∣A.shift (mixed P):=by
 have hh:=nqE (i:=0) Dp (nqE (i:=0) Dp hq)
 rw[A.shift₂ (flat hv)] at hh
 have hu:=(dvd_add_right (dvd_mul_right _ _)).mp hh
 rw[mul_comm (2:Panel),mul_assoc] at hu
 have hc:(2:L)≠0:=by
  change ((2:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 refine nqC _ hc ?_
 rw[show(MvPolynomial.C (2:L):Panel)=2 from map_ofNat _ _]
 exact nqG hu
theorem tip_dvd₃(hv:degreeOf 1 P≤1)(hq:a9b^3∣A.shift P):
  a9b^1∣A.shift (tip P):=by
 have hh:=nqE (i:=0) Dp
  (nqE (i:=0) Dp (nqE (i:=0) Dp hq))
 rw[A.shift₃ (flat hv)] at hh
 have hu:=(dvd_add_right (dvd_mul_right _ _)).mp hh
 rw[mul_comm (3:Panel),mul_assoc] at hu
 have hc:(3:L)≠0:=by
  change ((3:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 refine nqC _ hc ?_
 rw[show(MvPolynomial.C (3:L):Panel)=3 from map_ofNat _ _]
 exact nqB (m:=2) hu
theorem mixed_dvd₄(hv:degreeOf 1 P≤1)(hq:a9b^4∣A.shift P):
  a9b^2∣A.shift (mixed P):=by
 have hh:=nqE (i:=1) Dp hq
 rw[nrD] at hh
 have hu:=nqE (i:=0) Dp (nqG (n:=3) hh)
 rw[nrC,flat hv,map_zero,add_zero] at hu
 exact nqG hu
end Frame
end
end a6H
end
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
/- QuartzSheet -/
section
abbrev Row:=MvPolynomial (Fin 2) L
abbrev Ex:=Fin 2 →₀ ℕ
def powers(n:ℕ×ℕ):Ex:=Finsupp.equivFunOnFinite.symm ![n.1,n.2]
@[simp] theorem powers₀ (a:ℕ×ℕ):powers a 0=a.1:=rfl
@[simp] theorem powers₁ (a:ℕ×ℕ):powers a 1=a.2:=rfl
theorem nrj:Function.Injective powers:=by
 intro x y h
 exact Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
def points(u v:ℕ):Finset Ex:=((range u) ×ˢ (range v)).image powers
variable{u v w n:ℕ}{d:Ex}{P Q:Row}
theorem nq2:d∈points u v↔d 0<u∧d 1<v:=by
 simp only[points,mem_image,mem_product,mem_range]
 constructor
 · rintro ⟨a,ha,rfl⟩
   exact ha
 · intro h
   refine⟨(d 0,d 1),h,?_⟩
   ext i
   fin_cases i<;>rfl
def fuK(u v:ℕ):Submodule L Row:=restrictSupport L ↑(points u v)
theorem nq3:P∈fuK u v↔ ∀d∈P.support,d 0<u∧d 1<v:=by
 simp only[fuK,mem_restrictSupport_iff,Set.subset_def,mem_coe,nq2]
instance nrk (u v:ℕ):Module.Finite L (fuK u v):=by
 exact MvPolynomial.restrictSupport_finite (points u v).finite_toSet
theorem nrl(u v:ℕ):finrank L (fuK u v)=u*v:=by
 rw[fuK,finrank_restrictSupport_finset,points,card_image_of_injective _ nrj,
  card_product,card_range,card_range]
theorem nrn(h₀:degreeOf 0 P<u)(h₁:degreeOf 1 P<v):P∈fuK u v:=
 nq3.mpr fun _ hd=>⟨(le_degreeOf_of_mem_support 0 hd).trans_lt h₀,
  (le_degreeOf_of_mem_support 1 hd).trans_lt h₁⟩
theorem nqz(h:P∈fuK u v)(hp:P≠0):
  degreeOf 0 P<u∧degreeOf 1 P<v:=by
 obtain⟨m,hm⟩:=support_nonempty.mpr hp
 obtain⟨a,b⟩:=nq3.mp h m hm
 rw[degreeOf_eq_sup,degreeOf_eq_sup]
 exact⟨(Finset.sup_lt_iff ((Nat.zero_le _).trans_lt a)).mpr fun d hd=>(nq3.mp h d hd).1,
  (Finset.sup_lt_iff ((Nat.zero_le _).trans_lt b)).mpr fun d hd=>(nq3.mp h d hd).2⟩
theorem nrm(h:P∈fuK u v)(h₀:u=0∨degreeOf 0 Q+u≤w)
  (h₁:v=0∨degreeOf 1 Q+v≤n):Q*P∈fuK w n:=by
 by_cases hp:P=0
 · simp[hp]
 obtain⟨a,b⟩:=nqz h hp
 refine nrn ((degreeOf_mul_le ..).trans_lt ?_) ((degreeOf_mul_le ..).trans_lt ?_)
 · omega
 · omega
variable{T:Type} [AddCommGroup T][Module L T]
structure Clause(T:Type) [AddCommGroup T] [Module L T] where
 width:ℕ
 height:ℕ
 kcB:ℕ
 rows:ℕ
 factor:Row
 ne:factor≠0
 horizontal:kcB=0∨degreeOf 0 factor+kcB≤width
 vertical:rows=0∨degreeOf 1 factor+rows≤height
 lhs:T →ₗ[L] Row
 shape:∀a,lhs a∈fuK width height
namespace Clause
def cost(c:Clause T):=c.width*c.height-c.kcB*c.rows
abbrev source(c:Clause T):= ↥(fuK c.kcB c.rows)
abbrev target(c:Clause T):= ↥(fuK c.width c.height)
variable{ι:Type}
def combine(C:ι→ Clause T):
  (T×((i:ι)→(C i).source)) →ₗ[L] ((i:ι)→(C i).target) where
 toFun p i:=⟨(C i).lhs p.1-(C i).factor*(p.2 i).val,
  Submodule.sub_mem _ ((C i).shape _)
   (nrm (p.2 i).property (C i).horizontal (C i).vertical)⟩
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
  simp only[target,source,nrl]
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
instance nqO (n:ℕ):Module.Finite L (Polynomial.degreeLT L n):=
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
theorem aKZ(Q:Series B C D h){u:Polynomial L}(z:L)(hu:u.natDegree≤D):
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
theorem nqV:Function.Injective (key (B:=B) (C:=C)):=by
 intro x y hxy
 exact Prod.ext (Fin.ext (DFunLike.congr_fun hxy 0)) (Fin.ext (DFunLike.congr_fun hxy 3))
def law(Q:Series B C D h):Law:=
 ∑i,monomial (key i) (algebraMap (Polynomial L) a6N (Q i).val)
theorem nq0{Q:Series B C D h}(hQ:Q≠0):law Q≠0:=by
 intro he
 apply hQ
 funext i
 apply Subtype.ext
 apply RatFunc.algebraMap_injective L
 have hc:=congrArg (fun P:Law=>P.coeff (key i)) he
 change (law Q).coeff (key i)=(0:Law).coeff (key i) at hc
 rw[law,coeff_sum,sum_eq_single_of_mem i (mem_univ _),coeff_monomial,ite_eq_left rfl] at hc
 · change algebraMap (Polynomial L) a6N (Q i).val=algebraMap (Polynomial L) a6N 0
   rw[map_zero]
   exact hc
 · intro j hj hne
   rw[coeff_monomial,ite_eq_right (fun h=>hne (nqV h))]
theorem nqZ(Q:Series B C D h)(j:Fin 4)(n:ℕ)
  (hk:∀i:Ix B C,key i j≤n):degreeOf j (law Q)≤n:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i _=> ?_)
 by_cases hn:algebraMap (Polynomial L) a6N (Q i).val=0
 · simp[hn]
 · rw[degreeOf_monomial_eq _ _ hn]
   exact hk i
theorem nqX(Q:Series B C D h):
  degreeOf 0 (law Q)≤B∧degreeOf 1 (law Q)=0∧degreeOf 2 (law Q)=0 ∧
  degreeOf 3 (law Q)≤C:=
 ⟨nqZ Q _ _ fun i=>Nat.le_of_lt_succ i.1.isLt,
  Nat.eq_zero_of_le_zero (nqZ Q _ _ fun _=>le_rfl),
  Nat.eq_zero_of_le_zero (nqZ Q _ _ fun _=>le_rfl),
  nqZ Q _ _ fun i=>Nat.le_of_lt_succ i.2.isLt⟩
theorem nqY(Q:Series B C D h)(g:a5j)(z:K):
  eval (Curve.m6G g z) (law Q) =
   algebraMap (Polynomial L) a6N (read Q (a7X (g z)) (algebraMap K L z)):=by
 rw[law,read,map_sum,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four,
  map_mul,map_mul,map_pow,map_pow,RatFunc.algebraMap_C]
 change _*(awu (g z)^(i.1:ℕ)*(0:a6N)^0*0^0 *
  seed z^(i.2:ℕ))=_
 rw[pow_zero,mul_one,mul_one,←mul_assoc]
 rfl
end
/- QuartzBand -/
section
abbrev nqq:=Polynomial Row
def aB3(s u v:ℕ)(P:nqq):Prop:=
 ∀j,degreeOf 0 (P.coeff j)≤u+s*j∧degreeOf 1 (P.coeff j)≤v
variable{s u v w n:ℕ}{P Q:nqq}
theorem aB3.mono(hP:aB3 s u v P)(hu:u≤w)(hv:v≤n):aB3 s w n P:=
 fun j=>⟨(hP j).1.trans (Nat.add_le_add_right hu _),(hP j).2.trans hv⟩
theorem aB3.add(hP:aB3 s u v P)(hQ:aB3 s u v Q):aB3 s u v (P+Q):=by
 intro j
 rw[Polynomial.coeff_add]
 exact⟨(degreeOf_add_le ..).trans (max_le (hP j).1 (hQ j).1),
  (degreeOf_add_le ..).trans (max_le (hP j).2 (hQ j).2)⟩
theorem aB3.sum{ι:Type}(S:Finset ι)(f:ι→nqq)
  (hF:∀i∈S,aB3 s u v (f i)):aB3 s u v (∑i∈S,f i):=by
 intro j
 rw[Polynomial.finsetSum_coeff]
 exact⟨(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=>(hF i hi j).1),
  (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=>(hF i hi j).2)⟩
theorem aB3.mul(hP:aB3 s u v P)(hQ:aB3 s w n Q):
  aB3 s (u+w) (v+n) (P*Q):=by
 intro j
 rw[Polynomial.coeff_mul]
 constructor
 · refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=> ?_)
   refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (hP i.1).1 (hQ i.2).1).trans ?_)
   rw[←mem_antidiagonal.mp hi,Nat.mul_add]
   omega
 · exact(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i _=>
    (degreeOf_mul_le ..).trans (Nat.add_le_add (hP i.1).2 (hQ i.2).2))
theorem aB3.C{R:Row}(h₀:degreeOf 0 R≤u)(h₁:degreeOf 1 R≤v):
  aB3 s u v (Polynomial.C R):=by
 intro j
 cases j with
 | zero=>simpa using And.intro h₀ h₁
 | succ j=>simp
theorem aB3.pow(hP:aB3 s u v P)(e:ℕ):aB3 s (u*e) (v*e) (P^e):=by
 induction e with
 | zero=>
  rw[pow_zero,mul_zero,mul_zero,←map_one Polynomial.C]
  exact aB3.C (by simp) (by simp)
 | succ j ih=>
  rw[pow_succ,Nat.mul_succ,Nat.mul_succ]
  exact ih.mul hP
def axis:nqq:=Polynomial.C (MvPolynomial.X 0)
def label:nqq:=Polynomial.C (MvPolynomial.X 1)
def tangent(c:L):nqq:=Polynomial.C (MvPolynomial.C c)+axis*Polynomial.X
theorem nqs:aB3 s 1 0 axis:=
 aB3.C (R:=MvPolynomial.X 0) (degreeOf_X_self 0).le
  (degreeOf_X_of_ne (show(1:Fin 2)≠0 by decide)).le
theorem nqW:aB3 s 0 1 label:=
 aB3.C (R:=MvPolynomial.X 1)
  (degreeOf_X_of_ne (show(0:Fin 2)≠1 by decide)).le (degreeOf_X_self 1).le
theorem nrK(c:L):aB3 1 0 0 (tangent c):=by
 refine aB3.add (aB3.C (by simp) (by simp)) ?_
 intro j
 rw[axis,Polynomial.coeff_C_mul_X]
 by_cases hj:j=1
 · rw[ite_eq_left hj,hj,degreeOf_X_self,degreeOf_X_of_ne Dp]
   exact⟨le_rfl,le_rfl⟩
 · simp[hj]
theorem nrs(s:ℕ)(P:Polynomial L):aB3 s 0 0 (P.map MvPolynomial.C):=by
 intro j
 simp[Polynomial.coeff_map]
end
/- QuartzWall -/
section
variable{B C D h:ℕ}
def site(α:L)(u:nqq)(Q:Series B C D h):nqq:=
 ∑i,((Polynomial.taylor α (Q i).val).map MvPolynomial.C) *
  u^(i.1:ℕ)*label^(i.2:ℕ)
theorem nrH{u:nqq}{s v:ℕ}(hu:aB3 s v 0 u)
  (α:L)(Q:Series B C D h):aB3 s (v*B) C (site α u Q):=by
 refine aB3.sum _ _ fun i _=> ?_
 refine aB3.mono (((nrs s (Polynomial.taylor α (Q i).val)).mul
  (hu.pow (i.1:ℕ))).mul (nqW.pow (i.2:ℕ))) ?_ ?_
 · simpa only[zero_mul,zero_add,add_zero] using Nat.mul_le_mul_left v (Nat.le_of_lt_succ i.1.isLt)
 · simpa only[zero_mul,zero_add,one_mul] using Nat.le_of_lt_succ i.2.isLt
def row(α:L)(u:nqq)(j:ℕ):Series B C D h →ₗ[L] Row where
 toFun Q:=(site α u Q).coeff j
 map_add' P Q:=by
  simp only[site,Pi.add_apply,Submodule.coe_add,map_add,Polynomial.map_add,
   add_mul,sum_add_distrib,Polynomial.coeff_add]
 map_smul' a Q:=by
  simp only[site,Pi.smul_apply,Submodule.coe_smul,map_smul,RingHom.id_apply]
  simp only[Polynomial.smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_C,mul_assoc]
  rw[←mul_sum,Polynomial.coeff_C_mul,MvPolynomial.smul_eq_C_mul]
theorem nrq(α c:L)(j:ℕ)(Q:Series B C D h):
  row α (tangent c) j Q∈fuK (j+1) (C+1):=by
 have ha:=nrH (nrK c) α Q j
 simp only[zero_mul,zero_add,add_zero,one_mul] at ha
 exact nrn (Nat.lt_succ_of_le ha.1) (Nat.lt_succ_of_le ha.2)
theorem nrr(α:L)(j:ℕ)(Q:Series B C D h):
  row α axis j Q∈fuK (B+1) (C+1):=by
 have ha:=nrH (s:=0) nqs α Q j
 simp only[zero_mul,zero_add,add_zero,one_mul] at ha
 exact nrn (Nat.lt_succ_of_le ha.1) (Nat.lt_succ_of_le ha.2)
end
end avX
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzPour -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
section
variable{B C D h:ℕ}
def d3F(u:Polynomial L)(z:L):Row →+* Polynomial L:=
 eval₂Hom Polynomial.C ![u,Polynomial.C z]
def nsJ(u:Polynomial L)(z:L):nqq →+* Polynomial L:=
 Polynomial.eval₂RingHom (d3F u z) Polynomial.X
theorem nsK(u:Polynomial L)(z:L)(R:Row):
  nsJ u z (Polynomial.C R)=d3F u z R:=Polynomial.eval₂_C ..
theorem nsL(u:Polynomial L)(z:L):
  nsJ u z Polynomial.X=Polynomial.X:=Polynomial.eval₂_X ..
theorem nsM(u:Polynomial L)(z:L):nsJ u z axis=u:=by
 rw[axis,nsK,d3F,eval₂Hom_X']
 rfl
theorem nsN(u:Polynomial L)(z:L):nsJ u z label=Polynomial.C z:=by
 rw[label,nsK,d3F,eval₂Hom_X']
 rfl
theorem nsR(u:Polynomial L)(z c:L):
  nsJ u z (tangent c)=Polynomial.C c+u*Polynomial.X:=by
 rw[tangent,map_add,map_mul,nsM,nsL,nsK,d3F,eval₂Hom_C]
theorem nsP(u:Polynomial L)(z:L)(P:Polynomial L):
  nsJ u z (P.map MvPolynomial.C)=P:=by
 have hh:(d3F u z).comp MvPolynomial.C=Polynomial.C:=
  RingHom.ext fun a=>eval₂Hom_C ..
 rw[nsJ,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_map,hh,Polynomial.eval₂_C_X]
theorem nsQ(Q:Series B C D h)(u f:Polynomial L)(z α:L)(t:nqq)
  (ht:nsJ u z t=Polynomial.taylor α f):
  nsJ u z (site α t Q)=Polynomial.taylor α (read Q f z):=by
 rw[site,read,map_sum,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[map_mul,map_mul,map_pow,map_pow,nsN,nsP,ht,
  Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_pow,
  Polynomial.taylor_C]
theorem nsh(u:Polynomial L)(z:L)(P:Row):
  (d3F u z P).eval 0=eval ![u.eval 0,z] P:=by
 have ht:(Polynomial.evalRingHom (0:L)).comp Polynomial.C=RingHom.id L:=
  RingHom.ext fun a=>Polynomial.eval_C
 have hw:(fun i=>Polynomial.evalRingHom (0:L) (![u,Polynomial.C z] i)) =
   ![u.eval 0,z]:=by
  funext i
  fin_cases i
  · rfl
  · exact Polynomial.eval_C
 change (Polynomial.evalRingHom (0:L)) (d3F u z P)=_
 rw[d3F,map_eval₂Hom,ht,hw]
 rfl
theorem nsi{u:Polynomial L}{z:L}{P:Row}
  (hh:eval ![u.eval 0,z] P=0):Polynomial.X∣d3F u z P:=by
 rw[Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,nsh]
 exact hh
theorem nsO{u:Polynomial L}{z:L}{m:ℕ}{P:nqq}
  (ht:∀j< m,Polynomial.X^(m-j)∣d3F u z (P.coeff j)):
  Polynomial.X^m∣nsJ u z P:=by
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 refine Finset.dvd_sum fun j _=> ?_
 rw[map_mul,map_pow,nsK,nsL]
 by_cases hj:j< m
 · have he:=mul_dvd_mul (ht j hj) (dvd_refl (Polynomial.X^j))
   rwa[←pow_add,Nat.sub_add_cancel hj.le] at he
 · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_of_not_gt hj)) _
end
section
variable{B C D h m v e s r:ℕ}
/- QuartzStation -/
section
structure nrT(s r e:ℕ) where
 x:L
 y:L
 slope:Bool
 G:Row
 nz:G≠0
 dx:degreeOf 0 G≤ if slope then s else r
 dz:degreeOf 1 G≤e
def offset (y : L) : Row := MvPolynomial.X 0 - MvPolynomial.C y
theorem nsH(y:L):offset y≠0:=by
 intro he
 have h:(MvPolynomial.X 0:Row)=MvPolynomial.C y:=sub_eq_zero.mp he
 have ht:=degreeOf_X_self (R:=L) (0:Fin 2)
 rw[h,degreeOf_C] at ht
 exact Nat.zero_ne_one ht
theorem offset_deg₀(y:L):degreeOf 0 (offset y)≤1:=by
 exact(degreeOf_sub_le ..).trans (max_le (degreeOf_X_self _).le (by simp))
theorem offset_deg₁(y:L):degreeOf 1 (offset y)≤0:=by
 exact(degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne Dp).le (by simp))
namespace nrT
variable(A:nrT s r e)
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
theorem lMU(m v j:ℕ):A.factor m v j≠0:=by
 unfold factor
 split
 · exact pow_ne_zero _ A.nz
 · exact mul_ne_zero (pow_ne_zero _ (nsH A.y)) (pow_ne_zero _ A.nz)
theorem nsf(m v j:ℕ):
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
theorem nsg(m v j:ℕ):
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
def base:nqq:=if A.slope then tangent A.y else axis
def nr4(B C D h m v j:ℕ):Clause (Series B C D h) where
 width:=A.width B j
 height:=C+1
 kcB:=A.width B j-A.charge m v j
 rows:=C+1-A.power m v j*e
 factor:=A.factor m v j
 ne:=A.lMU m v j
 horizontal:=by have:=A.nsf m v j;omega
 vertical:=by have:=A.nsg m v j;omega
 lhs:=row A.x A.base j
 shape:=by
  intro Q
  unfold base width
  split
  · exact nrq _ _ _ _
  · exact nrr _ _ _
def satisfies(m v:ℕ)(Q:Series B C D h):Prop:=
 ∀j<A.orders m v,A.factor m v j∣(site A.x A.base Q).coeff j
end nrT
end
/- QuartzOrder -/
section
theorem a8E{f:Polynomial L}{x:L}
  (hd:Polynomial.X^m∣Polynomial.taylor x f):
  (Polynomial.X-Polynomial.C x)^m∣f:=by
 obtain⟨g,hg⟩:=hd
 refine⟨Polynomial.taylor (-x) g,Polynomial.taylor_injective x ?_⟩
 rw[Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
  Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero]
 exact hg
theorem ns4{f:Polynomial L}{x y:L}(h:f.eval x=y):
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
theorem ns3(x:L)(f:Polynomial L):(Polynomial.taylor x f).eval 0=f.eval x:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero,Polynomial.taylor_coeff_zero]
namespace nrT
variable{A:nrT s r e}{Q:Series B C D h}{f:Polynomial L}{z:L}
theorem nsX(hs:A.slope=true)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.x=A.y):
  (Polynomial.X-Polynomial.C A.x)^m∣read Q f z:=by
 obtain⟨u,hu,hv⟩:=ns4 hh
 have hp:nsJ u z A.base=Polynomial.taylor A.x f:=by
  rw[base,ite_eq_left hs,nsR]
  exact hu
 have hc:Polynomial.X∣d3F u z A.G:=by
  apply nsi
  rw[hv]
  rw[covers,ite_eq_left hs] at ht
  exact ht hh
 apply a8E
 rw[←nsQ Q u f z A.x A.base hp]
 apply nsO
 intro j hj
 have he:=hq j (by simpa[orders,extra,hs] using hj)
 rw[factor,ite_eq_left hs] at he
 have hm:=map_dvd (d3F u z) he
 rw[map_pow] at hm
 exact(pow_dvd_pow_of_dvd hc _).trans hm
theorem ntd(hs:A.slope=false)(hq:A.satisfies m v Q)(hh:f.eval A.x=A.y)
  (z:L):
  (Polynomial.X-Polynomial.C A.x)^(m+v)∣read Q f z:=by
 let u:=Polynomial.taylor A.x f
 have hp:nsJ u z A.base=Polynomial.taylor A.x f:=by
  simp only[base,hs,Bool.false_eq_true,ite_false,nsM,u]
 have hc:Polynomial.X∣d3F u z (offset A.y):=by
  apply nsi
  rw[offset,map_sub,eval_X,eval_C]
  change u.eval 0-A.y=0
  exact sub_eq_zero.mpr ((ns3 _ _).trans hh)
 apply a8E
 rw[←nsQ Q u f z A.x A.base hp]
 apply nsO
 intro j hj
 have he:=hq j (by simpa[orders,extra,hs] using hj)
 simp only[factor,hs,Bool.false_eq_true,ite_false] at he
 have hm:=map_dvd (d3F u z) he
 rw[map_mul,map_pow] at hm
 exact(dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _).trans hm
theorem nte(hs:A.slope=false)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.x≠A.y):
  (Polynomial.X-Polynomial.C A.x)^v∣read Q f z:=by
 let u:=Polynomial.taylor A.x f
 have hp:nsJ u z A.base=Polynomial.taylor A.x f:=by
  simp only[base,hs,Bool.false_eq_true,ite_false,nsM,u]
 have hc:Polynomial.X∣d3F u z A.G:=by
  apply nsi
  rw[show u.eval 0=f.eval A.x from ns3 ..]
  simp only[covers,hs,Bool.false_eq_true,ite_false] at ht
  exact ht hh
 apply a8E
 rw[←nsQ Q u f z A.x A.base hp]
 apply nsO
 intro j hj
 have he:=hq j (by simp only[orders,extra,hs,Bool.false_eq_true,ite_false];omega)
 simp only[factor,hs,Bool.false_eq_true,ite_false] at he
 have hm:=map_dvd (d3F u z) he
 rw[map_mul,map_pow,map_pow] at hm
 exact(dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc _) _).trans hm
def adO(A:nrT s r e)(m v:ℕ)(f:Polynomial L):=
 (if f.eval A.x=A.y then m else 0)+A.extra v
theorem acv(ht:A.covers f z)(hq:A.satisfies m v Q):
  (Polynomial.X-Polynomial.C A.x)^(A.adO m v f)∣read Q f z:=by
 unfold adO extra
 cases hs:A.slope<;>by_cases hh:f.eval A.x=A.y
 · simpa only[hh,ite_true,Bool.false_eq_true,ite_false] using ntd hs hq hh z
 · simpa only[hh,ite_false,zero_add,Bool.false_eq_true] using nte hs ht hq hh
 · simpa only[hh,ite_true,add_zero] using nsX hs ht hq hh
 · simp[hh]
end nrT
end
end
end avX
end
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
/- QuartzSample -/
section
def insert(u v:Polynomial L)(z:L):Panel →+* Polynomial L:=
 eval₂Hom Polynomial.C ![u,v,Polynomial.X,Polynomial.C z]
def sample(f:Polynomial L)(z:L):=insert f f.derivative z
theorem nsw(u v:Polynomial L)(z:L)(d:Exp)(a:L):
  insert u v z (monomial d a)=Polynomial.C a *
   (u^(d 0)*v^(d 1)*Polynomial.X^(d 2)*Polynomial.C z^(d 3)):=by
 rw[insert,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
 rfl
theorem nsr(u v:Polynomial L)(z a:L):
  insert u v z (MvPolynomial.C a)=Polynomial.C a:=eval₂Hom_C ..
theorem a7O(u v:Polynomial L)(z:L):
  insert u v z a9b=Polynomial.X:=eval₂Hom_X' ..
theorem nsu(u v:Polynomial L)(z:L):
  insert u v z nrS=Polynomial.C z:=eval₂Hom_X' ..
theorem nss(u v:Polynomial L)(z:L):insert u v z nrN=u:=eval₂Hom_X' ..
theorem nst(u v:Polynomial L)(z:L):insert u v z nrO=v:=eval₂Hom_X' ..
theorem dU9{f:Polynomial L}(hf:f.natDegree≤d₀)(z:L)(P:Panel):
  (sample f z P).natDegree≤ht P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 rw[sample,nsw]
 refine(Polynomial.natDegree_C_mul_le ..).trans
  (Polynomial.natDegree_mul_le.trans (le_trans ?_ (nqQ hd)))
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_C,mul_zero,add_zero,grade]
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_X_pow]
 refine Nat.add_le_add_right (Polynomial.natDegree_mul_le.trans ?_) _
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_pow,Nat.mul_add,Nat.mul_comm d₀,
  Nat.mul_comm d₀]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _
  ((Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le ..).trans hf)))
theorem nsT{P:Panel}(hp:a7P P=0)(f g:Polynomial L)(z:L):
  sample f z P=sample g z P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=(a7Q hd).trans hp.le
 rw[sample,sample,nsw,nsw,show d 0=0 by omega,show d 1=0 by omega]
 simp
namespace Frame
variable(A:Frame)
def hit(f:Polynomial L)(z:L):=f.eval A.α=A.c z
theorem nsv(u v:Polynomial L)(z:L):
  insert u v z A.center=Polynomial.C (A.c z):=by
 rw[center,c,map_add,map_mul,nsr,nsr,nsu,map_add,map_mul]
theorem lJi{f:Polynomial L}{z:L}(hh:A.hit f z):
  ∃u v:Polynomial L, ∀P:Panel,
   insert u v z (A.shift P)=Polynomial.taylor A.α (sample f z P):=by
 obtain⟨u,hu,_⟩:=avX.ns4 (show f.eval A.α=A.c z from hh)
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
    rw[aoz,nsr,sample,nsr,Polynomial.taylor_C]
  · intro i
    change insert u v z (A.shift (MvPolynomial.X i))=Polynomial.taylor A.α (sample f z (MvPolynomial.X i))
    fin_cases i
    · change insert u v z (A.shift nrN)=Polynomial.taylor A.α (sample f z nrN)
      rw[nrE,map_add,map_mul,nsv,a7O,nss,sample,nss,mul_comm,hu]
    · change insert u v z (A.shift nrO)=Polynomial.taylor A.α (sample f z nrO)
      rw[shift_v,map_add,map_mul,nss,a7O,nst,sample,nst,hv]
    · change insert u v z (A.shift a9b)=Polynomial.taylor A.α (sample f z a9b)
      rw[nrF,map_add,a7O,nsr,sample,a7O,Polynomial.taylor_X]
    · change insert u v z (A.shift nrS)=Polynomial.taylor A.α (sample f z nrS)
      rw[nrG,nsu,sample,nsu,Polynomial.taylor_C]
 exact⟨u,v,fun P=>DFunLike.congr_fun he P⟩
theorem a7c{f:Polynomial L}{z:L}(hh:A.hit f z){P:Panel}{m:ℕ}
  (hp:a9b^m∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^m∣sample f z P:=by
 obtain⟨u,v,hu⟩:=A.lJi hh
 apply avX.a8E
 rw[←hu]
 have hm:=map_dvd (insert u v z) hp
 rwa[map_pow,a7O] at hm
theorem nr6{f:Polynomial L}{z:L}{P:Panel}{m:ℕ}
  (hp:a9b^m∣A.shift P)(hj:a7P P=0):
  (Polynomial.X-Polynomial.C A.α)^m∣sample f z P:=by
 rw[nsT hj f (Polynomial.C (A.c z))]
 exact A.a7c Polynomial.eval_C hp
end Frame
end
namespace a5l
/- QuartzMerit -/
section
variable{a b x₀ x₁ x₂ t₀ t₁ t₂ n₀ n₁ n₂ r:ℤ}(p:a5l)
theorem ns9(ht:interpolate a b t₀ t₁ t₂):
  interpolate a b (p.time t₀) (p.time t₁) (p.time t₂):=
 (interpolate.const ..).add ((ht.sub (interpolate.const ..)).mul _)
theorem nrX(ht:interpolate a b t₀ t₁ t₂):
  interpolate a b (p.big t₀) (p.big t₁) (p.big t₂):=
 (((p.ns9 ht).mul _).sub (interpolate.const ..)).sub
  ((((interpolate.const ..).sub ht).mulR _).add (ht.mulR _))
theorem nrY(hx:interpolate a b x₀ x₁ x₂)(ht:interpolate a b t₀ t₁ t₂)
  (hn:interpolate a b n₀ n₁ n₂):
  interpolate a b (p.aav x₀ t₀ n₀) (p.aav x₁ t₁ n₁) (p.aav x₂ t₂ n₂):=
 (((((interpolate.const ..).sub hn).mulR _).add ((hn.sub hx).mulR _)).add
  ((hx.sub ht).mulR _)).add (ht.mulR _)
theorem fuO(ha:0≤a)(hb:0≤b)(hx:interpolate a b x₀ x₁ x₂)
  (ht:interpolate a b t₀ t₁ t₂):
  (a+b)*p.small x₂ t₂≤a*p.small x₀ t₀+b*p.small x₁ t₁:=
 nqr _ _ ha hb (((p.ns9 ht).sub (interpolate.const ..)).sub hx)
theorem pass{p:a5l}(hr:0≤r)(ha:0≤a)(hb:0≤b)(hab:0<a+b)
  (hx:interpolate a b x₀ x₁ x₂)(ht:interpolate a b t₀ t₁ t₂)
  (hn:interpolate a b n₀ n₁ n₂)
  (h₀:100≤p.nq4 r x₀ t₀ n₀)(h₁:100≤p.nq4 r x₁ t₁ n₁):
  100≤p.nq4 r x₂ t₂ n₂:=by
 have hu:=(p.nrX ht).mul p.k
 have hv:=(p.nrY hx ht hn).mul r
 have hw:=mul_le_mul_of_nonneg_left (p.fuO ha hb hx ht) hr
 apply le_of_mul_le_mul_left _ hab
 have hq:=add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₁ hb)
 unfold nq4 at hq ⊢
 unfold interpolate at hu hv
 linarith only[hu,hv,hw,hq]
theorem nrV{B w m n:ℕ}(h:m≤n):area B w m≤area B w n:=
 sum_le_sum fun _ _=>sum_le_sum fun _ _=>by omega
theorem nsC(hr:0≤r){x t j k:ℤ}(hk:j≤k):
  p.nq4 r x t k≤p.nq4 r x t j:=by
 unfold nq4
 apply sub_le_sub_left
 apply mul_le_mul_of_nonneg_left _ hr
 apply sub_le_sub_left
 have hh:area (p.B-3) (p.w-1) (p.m-2)≤area (p.B-3) (p.w-1) (p.m-1):=
  nrV (by omega)
 have ht:=mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (sub_nonneg.mpr hk)
 unfold aav
 linarith only[ht]
theorem between{l u z:ℤ}:interpolate (u-z) (z-l) l u z:=by
 unfold interpolate
 ring
def gh2(p:a5l)(r x:ℤ):Prop:=
 100≤p.nq4 r x 0 (min agI (far+x))∧100≤p.nq4 r x x far ∧
  (ati≤x→100≤p.nq4 r x (x-ati) agI)
instance (r x:ℤ):Decidable (p.gh2 r x):=by unfold gh2;infer_instance
theorem nsc(hr:0≤r){l u x:ℤ}(hl:l≤x)(hu:x≤u)
  (hs:u≤ati∨ati≤l)(ha:p.gh2 r l)(hb:p.gh2 r u):p.gh2 r x:=by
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
   rw[min_eq_right (by unfold agI far ati at *;omega)] at h₁ h₂
   refine⟨?_,hmid,?_⟩
   · rw[min_eq_right (by unfold agI far ati at *;omega)]
     exact h₀ h₁ h₂
   · intro hx
     rw[show x=u by omega]
     exact hb.2.2 (by omega)
 · have h₀:=main (interpolate.const _ _ 0) (interpolate.const _ _ agI)
   have h₁:=ha.1
   have h₂:=hb.1
   rw[min_eq_left (by unfold agI far ati at *;omega)] at h₁ h₂
   refine⟨?_,hmid,fun _=> ?_⟩
   · rw[min_eq_left (by unfold agI far ati at *;omega)]
     exact h₀ h₁ h₂
   · exact main (between.sub (interpolate.const _ _ ati)) (interpolate.const _ _ agI)
      (ha.2.2 hs) (hb.2.2 (by omega))
end
/- QuartzVertices -/
section
variable{x t n r:ℤ}{p:a5l}
theorem gh2.nsI(hr:0≤r)(he:p.gh2 r x)(ht:0≤t)(hx:t≤x)
  (hn:n≤agI)(hb:n+t≤far+x):100≤p.nq4 r x t n:=by
 have zero:100≤p.nq4 r x 0 n:=he.1.trans (p.nsC hr (le_min hn (by omega)))
 by_cases ht₀:t=0
 · exact ht₀.symm ▸ zero
 have heq:(far:ℤ)+ati=agI:=by decide
 by_cases h:x≤ati
 · refine le_trans (b:=p.nq4 r x t (far+x-t)) ?_ (p.nsC hr (by omega))
   refine pass hr (show 0≤x-t by omega) (show 0≤t-0 by omega) (by omega)
    (interpolate.const ..) between ?_ he.1 he.2.1
   rw[min_eq_right (by omega)]
   unfold interpolate
   ring
 have hm:=he.2.2 (by omega)
 by_cases h':t≤x-ati
 · refine le_trans (b:=p.nq4 r x t agI) ?_ (p.nsC hr hn)
   have h₀:=he.1
   rw[min_eq_left (by omega)] at h₀
   exact pass hr (show 0≤x-ati-t by omega) (show 0≤t-0 by omega) (by omega)
    (interpolate.const ..) between (interpolate.const ..) h₀ hm
 · refine le_trans (b:=p.nq4 r x t (far+x-t)) ?_ (p.nsC hr (by omega))
   refine pass hr (show 0≤x-t by omega) (show 0≤t-(x-ati) by omega) (by
    unfold ati;omega) (interpolate.const ..) between ?_ hm he.2.1
   rw[←heq]
   unfold interpolate
   ring
def checked(p:a5l)(x:ℤ):=p.gh2 (p.k-1:ℤ) x∧p.gh2 p.k x
instance (x:ℤ):Decidable (p.checked x):=by unfold checked;infer_instance
theorem nr3{l u:ℤ}(hp:p.regular)(hl:l≤x)(hu:x≤u)
  (hs:u≤ati∨ati≤l)(ha:p.checked l)(hb:p.checked u):p.checked x:=by
 have hk:=hp.2.2.2.2.2.2.2.2.1
 exact⟨p.nsc (by omega) hl hu hs ha.1 hb.1,p.nsc (by omega) hl hu hs ha.2 hb.2⟩
theorem checked.aEZ(hc:p.checked x)(hp:p.regular)
  (ht:0≤t)(hx:t≤x)(hn:n≤agI)(hb:n+t≤far+x)
  {E R:ℤ}(hE:0≤E)(hr₀:(p.k-1:ℤ)*E≤R)(hr₁:R≤p.k*E):
  100*E≤(p.k*E)*p.big t-R*(p.small x t-p.aav x t n):=by
 have hk:=hp.2.2.2.2.2.2.2.2.1
 have h₀:=mul_le_mul_of_nonneg_right (hc.1.nsI (by omega) ht hx hn hb) hE
 have h₁:=mul_le_mul_of_nonneg_right (hc.2.nsI (by omega) ht hx hn hb) hE
 unfold nq4 at h₀ h₁
 by_cases hu:0≤p.small x t-p.aav x t n
 · have hh:=mul_le_mul_of_nonneg_right hr₁ hu
   linarith only[h₁,hh]
 · have hh:=mul_le_mul_of_nonpos_right hr₀ (le_of_not_ge hu)
   linarith only[h₀,hh]
def first:a5l:=⟨36,7,26,17,11⟩
def second:a5l:=⟨32,5,22,15,16⟩
def arP:a5l:=⟨31,5,21,15,17⟩
def rVJ:a5l:=⟨34,5,23,16,15⟩
theorem rVK:rVJ.regular :=Dp
def aum:a5l:=⟨25,3,17,11,26⟩
theorem nsl:first.regular :=Dp
theorem nsW:second.regular :=Dp
theorem ns7:arP.regular :=Dp
theorem nsp:aum.regular :=Dp
end
end a5l
end a6H
end
end a6I
end
/- QuartzCertificate -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace a6H
namespace a5l
theorem nsj:first.checked 0 :=Kq
theorem nsm:first.checked ati :=Kq
theorem nsk:first.checked 113440 :=Kq
theorem nsU:second.checked 113440 :=Kq
theorem nsV:second.checked 143780 :=Kq
theorem ns5:arP.checked 143780 :=Kq
theorem ns6:arP.checked 165000 :=Kq
theorem rVI:rVJ.checked 165000 :=Kq
theorem rVH:rVJ.checked 180000 :=Kq
theorem nsn:aum.checked 180000 :=Kq
theorem nso:aum.checked cap :=Kq
theorem choose{x:ℤ}(hx:0≤x)(hc:x≤cap):∃p:a5l,p.regular∧p.checked x:=by
 by_cases h₀:x≤ati
 · exact⟨first,nsl,nr3 nsl hx h₀ (.inl le_rfl) nsj nsm⟩
 by_cases h₁:x≤113440
 · exact⟨first,nsl,nr3 nsl (le_of_not_ge h₀) h₁
    (.inr le_rfl) nsm nsk⟩
 by_cases h₂:x≤143780
 · exact⟨second,nsW,nr3 nsW (le_of_not_ge h₁) h₂
    (.inr Dp) nsU nsV⟩
 by_cases h₃:x≤165000
 · exact⟨arP,ns7,nr3 ns7 (le_of_not_ge h₂) h₃
    (.inr Dp) ns5 ns6⟩
 by_cases h₄:x≤180000
 · exact⟨rVJ,rVK,nr3 rVK (le_of_not_ge h₃) h₄
    (.inr Dp) rVI rVH⟩
 exact⟨aum,nsp,nr3 nsp (le_of_not_ge h₄) hc
  (.inr Dp) nsn nso⟩
end a5l
end a6H
end
section
namespace a6H
/- QuartzTally -/
section
def cnt(q:I→ℕ)(n:ℕ):=(univ.filter fun i=>n≤q i).card
theorem indicator(q:I→ℕ)(n:ℕ)(j:ℤ):
  (∑i,if n≤q i then j else 0)=cnt q n*j:=by
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 rfl
theorem bmE(B w m:ℕ):area B w m≤(B+1)*((w+1)*m):=by
 calc
  _≤ ∑_l∈range (B+1),(w+1)*m:=by
   refine sum_le_sum fun l _=> ?_
   calc
    _≤ ∑_j∈range (min l w+1),m:=sum_le_sum fun j _=>by omega
    _≤_:=by
     rw[sum_const,smul_eq_mul,card_range]
     exact Nat.mul_le_mul_right _ (by omega)
  _=_:=by rw[sum_const,smul_eq_mul,card_range]
namespace a5l
variable(p:a5l)(q:I→ℕ)
def ns8(t:ℕ):=p.m*target+p.u*t-p.u*akR
def asW(d:ℕ):=if 4≤d then p.m+p.u else p.m
def a7H(q:I→ℕ):= ∑i,area p.B p.w (p.asW (q i))
def a8R(q:I→ℕ):= ∑i,area (p.B-3) (p.w-1) (p.asW (q i)-q i)
theorem aEO(hp:p.regular):p.B≤36∧p.w≤7∧p.u≤26∧17≤p.m∧p.m+p.u≤43:=by
 unfold regular at hp
 omega
theorem nta(hp:p.regular)(t:ℕ):(p.ns8 t:ℤ)=p.time t:=by
 obtain⟨_,_,hu,hm,_⟩:=p.aEO hp
 have hv:p.u*akR≤p.m*target+p.u*t:=by unfold akR target;omega
 rw[ns8,Int.ofNat_sub hv,time]
 push_cast
 ring
theorem ntc(hp:p.regular){ι:Type} [Fintype ι](q:ι→ℕ)
  (hc:Fintype.card ι=262144):
  (∑i,area p.B p.w (p.asW (q i)))≤3336568832 ∧
  (∑i,area (p.B-3) (p.w-1) (p.asW (q i)-q i))≤3336568832:=by
 have bound (f:ι→ℕ) (hf:∀i,f i≤37*(8*43)): ∑i,f i≤3336568832:=by
  have h₀:=sum_le_sum (s:=univ) (fun i _=>hf i)
  rw[sum_const,card_univ,hc,smul_eq_mul] at h₀
  exact h₀
 obtain⟨hb,hw,_,_,hu⟩:=p.aEO hp
 have hn (v:ℕ):p.asW v≤43:=by unfold asW;split<;>omega
 constructor
 · refine bound _ fun i=>(bmE p.B p.w (p.asW (q i))).trans ?_
   exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (hn _))
 · refine bound _ fun i=>(bmE (p.B-3) (p.w-1) (p.asW (q i)-q i)).trans ?_
   exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (hn _)))
theorem ait(hp:p.regular):
  p.a7H q≤3336568832∧p.a8R q≤3336568832:=
 p.ntc hp q (by rw[IRSProfile.card_index])
theorem kdt:
  (p.a7H q:ℤ) =
  (agI-(cnt q 4:ℤ))*area p.B p.w p.m +
   (cnt q 4:ℤ)*area p.B p.w (p.m+p.u):=by
 let a:ℤ:=area p.B p.w p.m
 let b:ℤ:=area p.B p.w (p.m+p.u)
 have hs (i:I):(area p.B p.w (p.asW (q i)):ℤ) =
   a+(if 4≤q i then b-a else 0):=by
  unfold asW
  split<;>simp[a,b]
 rw[a7H,Nat.cast_sum]
 simp_rw [hs]
 rw[sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,nsmul_eq_mul,indicator]
 unfold a b agI
 ring
theorem ns2(hq:∀i,q i≤4):
  p.aav (cnt q 3) (cnt q 4) (cnt q 2)≤(p.a8R q:ℤ):=by
 let a:ℤ:=area (p.B-3) (p.w-1) (p.m-1)
 let b:ℤ:=area (p.B-3) (p.w-1) (p.m-2)
 let c:ℤ:=area (p.B-3) (p.w-1) (p.m-3)
 let d:ℤ:=area (p.B-3) (p.w-1) (p.m+p.u-4)
 have hs (i:I):a+(if 2≤q i then b-a else 0)+(if 3≤q i then c-b else 0) +
   (if 4≤q i then d-c else 0)≤(area (p.B-3) (p.w-1) (p.asW (q i)-q i):ℤ):=by
  rcases show q i=0∨q i=1∨q i=2∨q i=3∨q i=4 by
   have:=hq i;omega with h|h|h|h|h
  · simp only[h,asW,show ¬4≤0 by decide,show ¬2≤0 by decide,show ¬3≤0 by decide,
     ite_false,add_zero,Nat.sub_zero]
    exact Int.ofNat_le.mpr (nrV (by omega))
  · simp[h,asW,a]
  · simp[h,asW,b]
  · simp[h,asW,c]
  · simp[h,asW,d]
 have ht:=sum_le_sum (s:=univ) (fun i _=>hs i)
 rw[sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
  IRSProfile.card_index,nsmul_eq_mul,indicator,indicator,indicator] at ht
 rw[a8R,Nat.cast_sum]
 unfold a b c d at ht
 unfold aav agI
 push_cast at ht ⊢
 linarith only[ht]
end a5l
end
/- QuartzCount -/
section
def aAM(B w L₀:ℕ):= ∑l∈range (B+1),(min l w+1)*(L₀-d₀*l)
theorem nsy(B w L₀ gap:ℕ):
  (aAM B w (L₀-gap):ℤ)=active B w ((L₀:ℤ)-gap):=by
 rw[aAM,Nat.cast_sum,active]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_mul]
 congr 1
 have hd:((d₀*i:ℕ):ℤ)=(d₀:ℤ)*i:=Nat.cast_mul ..
 omega
theorem nsz(B w L₀:ℕ):
  (kcB B w:ℤ)*L₀-(d₀:ℤ)*weights B w≤aAM B w L₀:=by
 rw[kcB,weights,aAM,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,sum_mul,mul_sum,
  ←sum_sub_distrib]
 refine sum_le_sum fun l _=> ?_
 have hu:(L₀:ℤ)-d₀*(l:ℤ)≤((L₀-d₀*l:ℕ):ℤ):=by
  have:((d₀*l:ℕ):ℤ)=(d₀:ℤ)*l:=by norm_cast
  omega
 have hh:=mul_le_mul_of_nonneg_left hu (show 0≤((min l w+1:ℕ):ℤ) by positivity)
 rw[Nat.cast_mul,Nat.cast_mul]
 linarith only[hh]
namespace a5l
variable(p:a5l){q:I→ℕ}
theorem nrZ{x y t n:ℤ}(h:y≤x):p.aav x t n≤p.aav y t n:=by
 have hh:area (p.B-3) (p.w-1) (p.m-3)≤area (p.B-3) (p.w-1) (p.m-2):=
  nrV (by omega)
 have ht:=mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (sub_nonneg.mpr h)
 unfold aav
 linarith only[ht]
theorem nsY(hq:∀i,q i≤4){x:ℕ}(hx:cnt q 3≤x):
  p.aav x (cnt q 4) (cnt q 2)≤(p.a8R q:ℤ):=
 (p.nrZ (Int.ofNat_le.mpr hx)).trans (p.ns2 q hq)
theorem nrW(hp:p.regular)(q:I→ℕ):
  p.big (cnt q 4)≤(aAM p.B p.w (p.ns8 (cnt q 4)):ℤ)-p.a7H q:=by
 rw[big,←p.nta hp,←p.kdt]
 exact sub_le_sub (nsz ..) le_rfl
theorem nsZ(hp:p.regular)(x t:ℕ):
  p.small x t=(aAM (p.B-3) (p.w-1) (p.ns8 t-(3*d₀+x)):ℤ):=by
 rw[nsy,small,p.nta hp]
 push_cast
 rw[sub_add_eq_sub_sub]
end a5l
end
/- QuartzBalance -/
section
namespace a5l
variable{E R x:ℕ}{p:a5l}{q:I→ℕ}
theorem checked.balance(hp:p.regular)(hc:p.checked x)(hq:∀i,q i≤4)
  (hn:cnt q 2+cnt q 4≤far+x)(hx:cnt q 3≤x)
  (hE:42614129160≤E)(hr:(p.k-1)*E≤R)(hR:R≤p.k*E):
  R*aAM (p.B-3) (p.w-1) (p.ns8 (cnt q 4)-(3*d₀+x)) +
   (p.k*E+p.B)*p.a7H q <
  p.k*E*aAM p.B p.w (p.ns8 (cnt q 4))+(R-p.B)*p.a8R q:=by
 have hx':cnt q 4≤x:=by
  refine le_trans (b:=cnt q 3) ?_ hx
  apply card_le_card
  intro i hi
  obtain⟨h₀,h₁⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨h₀,le_trans (by decide:3≤4) h₁⟩
 have hc₂:cnt q 2≤agI:=by
  refine le_trans (card_filter_le ..) ?_
  rw[card_univ,IRSProfile.card_index]
 have hk:=hp.2.2.2.2.2.2.2.2.1
 have hkb:(p.k:ℤ)-1=(↑(p.k-1):ℤ):=by omega
 have hrg:R≥p.B:=by
  have hu:p.B≤36:=hp.2.1
  have ht:=Nat.mul_le_mul_right E (show 1≤p.k-1 by omega)
  rw[one_mul] at ht
  omega
 have hmar:=hc.aEZ hp (t:=(cnt q 4:ℤ)) (n:=(cnt q 2:ℤ))
  (E:=(E:ℤ)) (R:=(R:ℤ)) (by positivity) (by exact_mod_cast hx')
  (by exact_mod_cast hc₂) (by exact_mod_cast hn) (by positivity)
  (by rw[hkb];exact_mod_cast hr) (by exact_mod_cast hR)
 rw[p.nsZ hp] at hmar
 have hbig:=mul_le_mul_of_nonneg_left (p.nrW hp q)
  (show 0≤(p.k:ℤ)*E by positivity)
 have hs:=mul_le_mul_of_nonneg_left (p.nsY hq hx) (Int.natCast_nonneg R)
 have hpay:(p.B:ℤ)*(p.a7H q+(p.a8R q:ℤ))<100*E:=by
  obtain⟨h₀,h₁⟩:=p.ait q hp
  have hb:=hp.2.1
  have ht:p.B*(p.a7H q+p.a8R q)<100*E:=
   (Nat.mul_le_mul hb (Nat.add_le_add h₀ h₁)).trans_lt (by omega)
  exact_mod_cast ht
 apply Int.ofNat_lt.mp
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
  Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Int.ofNat_sub hrg]
 linarith only[hmar,hbig,hs,hpay]
end a5l
end
/- QuartzPlanCost -/
section
theorem nr5(q:I→ℕ)(j:ℕ):cnt q j≤agI:=by
 refine le_trans (card_filter_le ..) ?_
 rw[card_univ,IRSProfile.card_index]
theorem a7V{B w h₁ h₂:ℕ}(h:h₁≤h₂):aAM B w h₁≤aAM B w h₂:=
 sum_le_sum fun i _=>Nat.mul_le_mul_left _ (by omega)
theorem nrU{E e s:ℕ}{q:I→ℕ}
  (hE:42614129160≤E)(he:e≤E)(hq:∀i,q i≤4)
  (hn:cnt q 2+cnt q 4≤far+s)(hx:cnt q 3≤ s):
  ∃p:a5l,p.regular ∧
   let L₀:=p.ns8 (cnt q 4)
   let S:=p.k*E
   let R:=S-e
   R*aAM (p.B-3) (p.w-1) (L₀-(3*d₀+s))+(S+p.B)*p.a7H q <
    S*aAM p.B p.w L₀+(R-p.B)*p.a8R q:=by
 let x:=min s cap
 obtain⟨p,hp,hc⟩:=a5l.choose (x:=x) (by positivity)
  (Int.ofNat_le.mpr (min_le_right ..))
 refine⟨p,hp,?_⟩
 have hn':cnt q 2+cnt q 4≤far+x:=by
  have:=nr5 q 2
  have:=nr5 q 4
  unfold x agI far cap at *
  omega
 have hx':cnt q 3≤x:=le_min hx ((nr5 q 3).trans Dp)
 have hk:=hp.2.2.2.2.2.2.2.2.1
 have hr:(p.k-1)*E≤p.k*E-e:=by rw[Nat.sub_mul,one_mul];omega
 have ht:=hc.balance hp hq hn' hx' hE hr (Nat.sub_le ..)
 have hl:p.ns8 (cnt q 4)-(3*d₀+s)≤p.ns8 (cnt q 4)-(3*d₀+x):=
  Nat.sub_le_sub_left (Nat.add_le_add_left (min_le_left ..) _) _
 exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (a7V hl)) _) ht
namespace a5l
theorem regular.nr8{p:a5l}(hp:p.regular):2≤p.degree∧p.degree≤50:=by
 unfold degree regular at *
 omega
theorem regular.agx{p:a5l}(hp:p.regular){E M:ℕ}
  (hE:42614129160≤E)(hc:10000*M≤10000*p.degree +
   10000*((p.k+p.w)*E+p.degree)+89000*(p.degree-1)*((p.k+p.w)*E+p.degree)):
  M≤7910*E:=by
 have hh:=hp.nr8
 have ht:=hp.2.2.2.2.2.2.2.2.2.2
 have hu:=Nat.mul_le_mul_right E ht
 have hv:(10+89*(p.degree-1))*p.degree≤(10+89*49)*50:=
  Nat.mul_le_mul (by omega) hh.2
 linarith only[hc,hu,hv,hh.2,hE]
end a5l
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem nr7(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {p:a5l}(hp:p.regular){E:ℕ}(hE:42614129160≤E){R:Law}
  (hn:R≠0)(hv:degreeOf 1 R=0)(hc:degreeOf 2 R=0)
  (hu:degreeOf 0 R≤p.degree)(hz:degreeOf 3 R≤(p.k+p.w)*E+p.degree)
  (he:∀z∈Γ,eval (Curve.m6G g z) R=0):Γ.card≤7910*E:=
 hp.agx hE (h.m6J hΓ hn hv hc hu hz hp.nr8.1
  (hp.nr8.2.trans Dp) he)
end
/- QuartzMarks -/
section
structure Profile(A:I→Frame) (P:Panel) (q:I→ℕ):Prop where
 cap:∀i,q i≤4
 acv:∀i,a9b^(q i)∣(A i).shift P
 nsd:∀i, ¬ a9b^(q i+1)∣(A i).shift P
def score(A:I→Frame)(f:Polynomial L)(z:L):=
 (univ.filter fun i=>(A i).hit f z).card
def aJx(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):=
 (univ.filter fun i=>4≤q i∧ ¬(A i).hit f z).card
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:Polynomial L}{z:L}
theorem a7o(ha:Function.Injective fun i=>(A i).α)(hf:f.natDegree≤d₀)
  (hn:sample f z P≠0)(m:I→ℕ)
  (hm:∀i,(Polynomial.X-Polynomial.C (A i).α)^(m i)∣sample f z P):
  ∑i,m i≤ht P:=by
 let b (i:I):=(Polynomial.X-Polynomial.C (A i).α)^m i
 have hd:(∏i,b i)∣sample f z P:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hd':=(Polynomial.natDegree_le_of_dvd hd hn).trans (dU9 hf _ _)
 rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hd'
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem ntb(hh:Profile A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (tip P)≠0)
  (hx:a7P P≤3)(hv:degreeOf 1 P≤1):
  cnt q 3≤ht P-3*d₀:=by
 have hz:=Nat.eq_zero_of_le_zero ((nrL P).trans (by omega))
 refine le_trans ?_ (nrM P)
 unfold cnt
 rw[Finset.card_filter]
 apply a7o ha hf hn
 intro i
 split
 · rename_i hi
   exact(A i).nr6 ((A i).tip_dvd₃ hv
    ((pow_dvd_pow _ hi).trans (hh.acv i))) hz
 · rw[pow_zero]
   exact one_dvd _
def aD7(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ)(i:I):=
 if (A i).hit f z then (if 2≤q i then 1 else 0)+(if 4≤q i then 1 else 0) else 0
theorem ns0{ι:Type} [Fintype ι](q:ι→ℕ)(h:ι→ Prop)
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
theorem ns1(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):
  cnt q 2+cnt q 4+score A f z≤(∑i,aD7 A f z q i)+agI+aJx A f z q:=by
 have he:=ns0 q (fun i=>(A i).hit f z)
 rw[IRSProfile.card_index] at he
 exact he
theorem nsD(hh:Profile A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (mixed P)≠0)
  (hv:degreeOf 1 P≤1)(hs:target≤ score A f z)(hl:aJx A f z q≤akR):
  cnt q 2+cnt q 4≤far+(ht P-3*d₀):=by
 have hu: ∑i,aD7 A f z q i≤ht (mixed P):=by
  apply a7o ha hf hn
  intro i
  by_cases hi:(A i).hit f z
  · refine(A i).a7c hi ?_
    rw[aD7,ite_eq_left hi]
    by_cases h₄:4≤q i
    · rw[ite_eq_left (show 2≤q i by omega),ite_eq_left h₄]
      exact(A i).mixed_dvd₄ hv ((pow_dvd_pow _ h₄).trans (hh.acv i))
    · rw[ite_eq_right h₄,add_zero]
      split
      · rename_i h₂
        exact(A i).mixed_dvd₂ hv ((pow_dvd_pow _ h₂).trans (hh.acv i))
      · rw[pow_zero];exact one_dvd _
  · rw[aD7,ite_eq_right hi,pow_zero];exact one_dvd _
 have he:=ns1 A f z q
 have hm:=hu.trans (nq6 P)
 unfold d₀ agI target akR far at *
 omega
end
/- QuartzBoundary -/
section
variable{P Q:Panel}{d:Exp}
theorem dXP(i:Fin 4)(h:P∣Q)(hn:Q≠0):degreeOf i P≤degreeOf i Q:=by
 obtain⟨R,rfl⟩:=h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
 exact Nat.le_add_right ..
namespace Frame
variable(A:Frame)
theorem nsE(hn:P≠0):A.move P≠0:=by
 intro hh
 have he:=congrArg A.reverse.move hh
 rw[A.nra,map_zero] at he
 exact hn he
theorem boundary(hi:Irreducible P)(hv:degreeOf 1 P=1):
  ∃d∈(A.move P).support,d 2=0:=by
 by_contra! hn
 have hh:a9b^1∣A.move P:=a7r.mpr fun d hd=>Nat.pos_of_ne_zero (hn d hd)
 rw[pow_one] at hh
 have hc:=map_dvd A.reverse.move hh
 rw[A.nra] at hc
 rcases hi.dvd_iff.mp hc with hu|hu
 · have hx:=hu.map A.move
   have he:A.move (A.reverse.move a9b)=a9b:=by
    simpa only[reverse_reverse] using A.reverse.nra a9b
   rw[he] at hx
   exact(prime_X (i:=(2:Fin 4))).not_isUnit hx
 · have hz:=(dXP 1 hu.dvd (A.reverse.nsE (X_ne_zero 2))).trans
    (A.reverse.a8k a9b)
   rw[hv,a9b] at hz
   simp[degreeOf_X] at hz
theorem nr1{n:ℕ}(hu:a7P P≤3)(hv:degreeOf 1 P=1)
  (hq:a9b^(n+1)∣A.shift P)(hd:d∈(A.move P).support)(hx:d 2=0):
  n≤d 0+d 1∧(d 1=1→n≤d 0)∧d 0+d 1≤3∧d 1≤1:=by
 have hs:=(A.a8k P).trans hv.le
 rw[A.a8O] at hq
 obtain⟨h₀,h₁⟩:=nrv hs hq hd
 rw[hx,zero_add] at h₀ h₁
 exact⟨h₀,h₁,(a7Q hd).trans ((A.a8h P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem dQm(hi:Irreducible P)(hu:a7P P≤3)(hv:degreeOf 1 P=1):
  ¬a9b^5∣A.shift P:=by
 intro hh
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have h:=A.nr1 (n:=4) hu hv hh hd hx
 omega
theorem nr0(hu:a7P P≤3)(hv:degreeOf 1 P=1)(hq:a9b^4∣A.shift P)
  (hd:d∈(A.move P).support)(hx:d 2=0):d 0=3∧d 1=0:=by
 have h:=A.nr1 (n:=3) hu hv hq hd hx
 omega
end Frame
theorem nse(A:I→Frame)(hi:Irreducible P)(hu:a7P P≤3)
  (hv:degreeOf 1 P=1):∃q,Profile A P q:=by
 have hh (i:I):∃n, ¬a9b^(n+1)∣(A i).shift P:=⟨4,(A i).dQm hi hu hv⟩
 refine⟨fun i=>Nat.find (hh i),fun i=>Nat.find_min' (hh i) ((A i).dQm hi hu hv),?_,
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
def axa(P:Panel):=(A.move P).support.filter fun d=>d 2=0
def edge(P:Panel):= ∑d∈A.axa P,Polynomial.monomial (d 3) ((A.move P).coeff d)
theorem nr9(P:Panel):(A.edge P).natDegree≤degreeOf 3 P+a7P P:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 exact(Polynomial.natDegree_monomial_le _).trans
  ((le_degreeOf_of_mem_support 3 (mem_filter.mp hd).1).trans (A.a8j P))
theorem fBx(hi:Irreducible P)(hu:a7P P≤3)(hv:degreeOf 1 P=1)
  (hq:a9b^4∣A.shift P):A.edge P≠0:=by
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have hb:=A.nr0 hu hv hq hd hx
 have hc:(A.edge P).coeff (d 3)=(A.move P).coeff d:=by
  have hh:d∈A.axa P:=mem_filter.mpr ⟨hd,hx⟩
  rw[edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
   Polynomial.coeff_monomial_same]
  intro e he hne
  obtain⟨he,hy⟩:=mem_filter.mp he
  have hg:=A.nr0 hu hv hq he hy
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
theorem nsa(hu:a7P P≤3)(hv:degreeOf 1 P=1)(hq:a9b^4∣A.shift P)
  (u v z:L):eval ![u,v,0,z] (A.move P)=u^3*(A.edge P).eval z:=by
 rw[eval_eq',edge,axa,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
 refine sum_congr rfl fun d hd=> ?_
 rw[Fin.prod_univ_four]
 by_cases hx:d 2=0
 · obtain⟨h₀,h₁⟩:=A.nr0 hu hv hq hd hx
   simp[h₀,h₁,hx,Polynomial.eval_monomial]
   ring
 · simp[hx,zero_pow hx]
def reader(f:Polynomial L)(z:L):Fin 4→ L:=
 ![f.eval A.α-A.c z,f.derivative.eval A.α,0,z]
theorem nsS(P:Panel)(f:Polynomial L)(z:L):
  eval (A.reader f z) (A.move P)=(sample f z P).eval A.α:=by
 induction P using MvPolynomial.induction_on with
 | C a=>
  rw[nq8,eval_C,sample,nsr,Polynomial.eval_C]
 | add P Q hP hQ=>
  rw[map_add,map_add,hP,hQ,map_add,Polynomial.eval_add]
 | mul_X P i hP=>
  rw[map_mul,map_mul,hP,map_mul,Polynomial.eval_mul]
  congr 1
  fin_cases i<;>simp[reader,nq9,center,c,nrO,nrS,a9b,nrN,sample,insert]
theorem nsb(hu:a7P P≤3)(hv:degreeOf 1 P=1)(hq:a9b^4∣A.shift P)
  (hf:sample f z P=0)(hh:¬A.hit f z):(A.edge P).eval z=0:=by
 have he:=A.nsS P f z
 rw[hf,Polynomial.eval_zero,reader,A.nsa hu hv hq] at he
 exact(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end
/- QuartzLoss -/
section
theorem nr2{ι β:Type} [Fintype ι](Γ:Finset β)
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
 Γ.filter fun z=>akR<aJx A (f z) (label z) q
theorem nk7(hh:Profile A P q)(hi:Irreducible P)(hu:a7P P≤3)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+3≤E)
  (hf:∀z∈Γ,sample (f z) (label z) P=0):
  (bad A q f Γ).card≤1714*E:=by
 let R (z:K) (i:I):=4≤q i∧ ¬(A i).hit (f z) (label z)
 have hbound (i:I):(Γ.filter fun z=>R z i).card≤E:=by
  by_cases hq:4≤q i
  · have hc:=(pow_dvd_pow _ hq).trans (hh.acv i)
    refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
     ((A i).fBx hi hu hv hc) label.injective.injOn ?_)
     (((A i).nr9 P).trans ((Nat.add_le_add_left hu _).trans he))
    intro z hz
    obtain⟨hz,_,hm⟩:=mem_filter.mp hz
    exact(A i).nsb hu hv hc (hf z hz) hm
  · simp[R,hq]
 have hl:(akR+1)*(bad A q f Γ).card≤Fintype.card I*E:=
  nr2 Γ R hbound
 rw[IRSProfile.card_index] at hl
 unfold akR at hl
 omega
theorem nsG{ι:Type} [Fintype ι](h:ι→ Prop)[DecidablePred h](q:ι→ℕ)
  (p:a5l):
  p.m*(univ.filter h).card+p.u*(univ.filter fun i=>4≤q i).card =
   (∑i,if h i then p.asW (q i) else 0) +
    p.u*(univ.filter fun i=>4≤q i∧ ¬h i).card:=by
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
  ←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 by_cases hi:h i<;>by_cases hq:4≤q i<;>simp[a5l.asW,hi,hq]
theorem nsF{f:Polynomial L}{z:L}(hs:target≤ score A f z)
  (hl:aJx A f z q≤akR)(p:a5l):
  p.ns8 (cnt q 4)≤ ∑i,if (A i).hit f z then p.asW (q i) else 0:=by
 have hh:=nsG (fun i=>(A i).hit f z) q p
 have he:=Nat.mul_le_mul_left p.m hs
 have hc:=Nat.mul_le_mul_left p.u hl
 unfold a5l.ns8 cnt
 unfold score at he
 unfold aJx at hc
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
def d4D(w m l j:ℕ):=m+min l w-l-2*j
@[ext] structure Slot (B w S:ℕ) (f:ℕ→ℕ→ℕ) where
 l:ℕ
 j:ℕ
 a:ℕ
 k:ℕ
 hl:l≤B
 hj:j≤ min l w
 ha:a<f l j
 hk:k<S
abbrev dTU(B w S h:ℕ):=Slot B w S (depth h)
abbrev Local(B w S m:ℕ):=Slot B w S (d4D w m)
namespace Slot
variable{B w S h m:ℕ}{f:ℕ→ℕ→ℕ}
def aLv(B w S:ℕ)(f:ℕ→ℕ→ℕ):
  Slot B w S f ≃ ((l:Fin (B+1))×(j:Fin (min l.val w+1))×Fin (f l j)×Fin S) where
 toFun i:=⟨⟨i.l,Nat.lt_succ_of_le i.hl⟩,⟨i.j,Nat.lt_succ_of_le i.hj⟩,⟨i.a,i.ha⟩,⟨i.k,i.hk⟩⟩
 invFun i:=⟨i.1,i.2.1,i.2.2.1,i.2.2.2,Nat.le_of_lt_succ i.1.isLt,
  Nat.le_of_lt_succ i.2.1.isLt,i.2.2.1.isLt,i.2.2.2.isLt⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance (B w S:ℕ) (f:ℕ→ℕ→ℕ):Fintype (Slot B w S f):=
 Fintype.ofEquiv _ (aLv B w S f).symm
theorem card(B w S:ℕ)(f:ℕ→ℕ→ℕ):Fintype.card (Slot B w S f) =
  S*(∑l∈range (B+1), ∑j∈range (min l w+1),f l j):=by
 rw[Fintype.card_congr (aLv B w S f)]
 simp only[Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,←sum_mul]
 rw[mul_comm S]
 congr 1
 rw[←Fin.sum_univ_eq_sum_range]
 exact sum_congr rfl fun _ _=>Fin.sum_univ_eq_sum_range _ _
theorem nsq(B w S h:ℕ):Fintype.card (dTU B w S h)=S*aAM B w h:=by
 rw[card,aAM]
 simp[depth]
theorem nsA(B w S m:ℕ):Fintype.card (Local B w S m)=S*area B w m:=
 card B w S (d4D w m)
def jet(i:Slot B w S f):=vector (i.l-i.j) i.j i.a i.k
theorem jl(i:Slot B w S f):i.j≤ i.l:=i.hj.trans (min_le_left ..)
theorem jw(i:Slot B w S f):i.j≤w:=i.hj.trans (min_le_right ..)
theorem nsx:Function.Injective (jet (B:=B) (w:=w) (S:=S) (f:=f)):=by
 intro i j he
 have h₀:=DFunLike.congr_fun he 0
 have h₁:=DFunLike.congr_fun he 1
 simp only[jet,vector₀,vector₁] at h₀ h₁
 have:=i.jl
 have:=j.jl
 exact Slot.ext (by omega) h₁ (DFunLike.congr_fun he 2) (DFunLike.congr_fun he 3)
theorem nsB{d:Exp}:
  d∈Set.range (jet:dTU B w S h→Exp)↔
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
end a6H
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzCaps -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
section
open Module
def aha(B w S:ℕ):Submodule L Panel:=
 restrictSupport L {d | d 0+d 1≤B∧d 1≤w∧d 3<S}
def box(B w S h:ℕ):Submodule L Panel:=
 restrictSupport L (Set.range (Slot.jet:dTU B w S h→Exp))
def ntQ(B w S h:ℕ):Basis (dTU B w S h) L (box B w S h):=
 (basisRestrictSupport L (Set.range (Slot.jet:dTU B w S h→Exp))).reindex
  (Equiv.ofInjective _ Slot.nsx).symm
instance (B w S h:ℕ):Module.Finite L (box B w S h):= .of_basis (ntQ B w S h)
theorem ftp(B w S h:ℕ):finrank L (box B w S h)=S*aAM B w h:=
 (finrank_eq_card_basis (ntQ B w S h)).trans (Slot.nsq ..)
variable{B w S h:ℕ}{P Q:Panel}{d:Exp}
theorem a8c:
  P∈aha B w S↔ ∀d∈P.support,d 0+d 1≤B∧d 1≤w∧d 3<S:=by
 rw[aha,mem_restrictSupport_iff]
 rfl
theorem mem_box:
  P∈box B w S h↔ ∀d∈P.support,d 0+d 1≤B∧d 1≤w∧d 3<S∧grade d<h:=by
 rw[box,mem_restrictSupport_iff]
 exact⟨fun hp d hd=>Slot.nsB.mp (hp hd),fun hp d hd=>Slot.nsB.mpr (hp d hd)⟩
theorem a6X:box B w S h≤aha B w S:=by
 intro P hp
 exact a8c.mpr fun d hd=>
  let⟨hu,hv,hz,_⟩:=mem_box.mp hp d hd
  ⟨hu,hv,hz⟩
theorem nug(hu:a7P P≤B)(hv:degreeOf 1 P≤w)(hz:degreeOf 3 P<S):
  P∈aha B w S:=
 a8c.mpr fun d hd=>⟨nqS.mp hu d hd,degreeOf_le_iff.mp hv d hd,
  (le_degreeOf_of_mem_support 3 hd).trans_lt hz⟩
theorem ntm(hu:a7P P≤B)(hv:degreeOf 1 P≤w)(hz:degreeOf 3 P<S)
  (hx:ht P<h):P∈box B w S h:=
 mem_box.mpr fun d hd=>⟨nqS.mp hu d hd,degreeOf_le_iff.mp hv d hd,
  (le_degreeOf_of_mem_support 3 hd).trans_lt hz,(nqQ hd).trans_lt hx⟩
theorem nuf(hp:P∈aha B w S)(hn:P≠0):
  a7P P≤B∧degreeOf 1 P≤w∧degreeOf 3 P<S:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 have hs:=(a8c.mp hp d hd).2.2
 exact⟨nqS.mpr (fun e he=>(a8c.mp hp e he).1),
  degreeOf_le_iff.mpr (fun e he=>(a8c.mp hp e he).2.1),
  (degreeOf_lt_iff (Nat.zero_lt_of_lt hs)).mpr (fun e he=>(a8c.mp hp e he).2.2)⟩
theorem aFA(hp:P∈box B w S h)(hn:P≠0):
  a7P P≤B∧degreeOf 1 P≤w∧degreeOf 3 P<S∧ht P<h:=by
 obtain⟨hu,hv,hz⟩:=nuf (a6X hp) hn
 refine⟨hu,hv,hz,?_⟩
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 have hh:=(mem_box.mp hp d hd).2.2.2
 have he:ht P≤h-1:=
  lcN.mpr fun e he=>(Nat.le_sub_one_of_lt (mem_box.mp hp e he).2.2.2)
 omega
theorem Frame.a8l(A:Frame)(hp:P∈aha B w S):A.move P∈aha B w (S+B):=by
 by_cases hn:P=0
 · rw[hn,map_zero];exact Submodule.zero_mem _
 obtain⟨hu,hv,hz⟩:=nuf hp hn
 exact nug ((A.a8h P).trans hu) ((A.a8k P).trans hv)
  ((A.a8j P).trans_lt (Nat.add_lt_add_of_lt_of_le hz hu))
theorem ntk(hp:P*Q∈box B w S h)(hn:P≠0):
  Q∈box (B-a7P P) (w-degreeOf 1 P) (S-degreeOf 3 P) (h-ht P):=by
 by_cases hm:Q=0
 · rw[hm];exact Submodule.zero_mem _
 obtain⟨hu,hv,hz,hx⟩:=aFA hp (mul_ne_zero hn hm)
 have hj:a7P (P*Q)=a7P P+a7P Q:=weightedTotalDegree_mul _ P Q hn hm
 have ht':ht (P*Q)=ht P+ht Q:=weightedTotalDegree_mul _ P Q hn hm
 rw[degreeOf_mul_eq hn hm] at hv hz
 rw[hj] at hu
 rw[ht'] at hx
 exact ntm (by omega) (by omega) (by omega) (by omega)
theorem ntl{W:Submodule L Panel}(hw:W≤box B w S h)
  (hn:P≠0)(hd:∀Q∈W,P∣Q):
  finrank L W≤(S-degreeOf 3 P)*aAM (B-a7P P) (w-degreeOf 1 P) (h-ht P):=by
 rw[←ftp]
 refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (LinearMap.mulLeft L P) _)
 intro Q hQ
 obtain⟨R,rfl⟩:=hd Q hQ
 exact⟨R,ntk (hw hQ) hn,rfl⟩
end
/- QuartzWave -/
section
def origin(l r j a k:ℕ):Panel:=
 a9b^a*nrS^k*(a9b*nrO-nrN)^j*nrN^(l-r)*nrO^(r-j)
def m8W(l r j a k:ℕ):Panel:=
 a9b^(a+(l-r)+2*j)*nrS^k*nrO^j*nrN^(l-r)*(nrN+a9b*nrO)^(r-j)
theorem nt5(l r j a k:ℕ):scale (origin l r j a k)=m8W l r j a k:=by
 have he:a9b*(nrN+a9b*nrO)-a9b*nrN=a9b^2*nrO:=by ring
 rw[origin,m8W,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,
  map_sub,map_mul,nrz,nrx,nry,nrA,he,pow_add,pow_add,pow_mul,mul_pow,mul_pow]
 ring
theorem nur(w:Fin 4→ℕ)(P Q:Panel):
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
theorem ntZ(w:Fin 4→ℕ)(l r j a k:ℕ):
  weightedTotalDegree w (origin l r j a k) ≤
   a*w 2+k*w 3+j*(max (w 2+w 1) (w 0))+(l-r)*w 0+(r-j)*w 1:=by
 have hm (i:Fin 4) (n:ℕ):weightedTotalDegree w (MvPolynomial.X i^n:Panel)≤n*w i:=by
  refine(weightedTotalDegree_pow_le ..).trans ?_
  rw[nrR]
 have hs:weightedTotalDegree w ((a9b*nrO-nrN)^j)≤j*max (w 2+w 1) (w 0):=by
  refine(weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ ((nur ..).trans
   (max_le_max ((weightedTotalDegree_mul_le ..).trans ?_) ?_)))
  · rw[nrR,nrR]
  · rw[nrR]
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
def out:=m8W i.l i.r i.j i.a i.k
theorem c6l:scale i.base=i.out:=nt5 ..
theorem ntY:i.ord< m:=by
 have hh:=i.ha
 unfold d4D at hh
 unfold ord r
 omega
theorem m34:i.base∈aha B w S:=by
 have hr:i.j≤ i.r:=i.hj
 have hl:i.r≤ i.l:=min_le_left ..
 have hw:i.r≤w:=min_le_right ..
 apply nug
 · refine(ntZ ..).trans ?_
   simp
   have:=i.hl
   omega
 · rw[←weightedTotalDegree_piSingle]
   refine(ntZ ..).trans ?_
   simp
   omega
 · rw[←weightedTotalDegree_piSingle]
   refine(ntZ ..).trans_lt ?_
   simpa using i.hk
end Slot
end
/- QuartzCrest -/
section
namespace Slot
variable{B w S m:ℕ}(i:Local B w S m)
def bm1:=vector (i.l-i.j) i.j i.ord i.k
theorem nt1:Function.Injective (bm1 (B:=B) (w:=w) (S:=S) (m:=m)):=by
 intro i j he
 have h₀:=DFunLike.congr_fun he 0
 have h₁:=DFunLike.congr_fun he 1
 have h₂:=DFunLike.congr_fun he 2
 simp only[bm1,vector₀,vector₁,vector₂,ord,r] at h₀ h₁ h₂
 have:=i.jl
 have:=j.jl
 exact Slot.ext (by omega) h₁ (by omega) (DFunLike.congr_fun he 3)
def crest:=monomial i.bm1 (1:L)
theorem ntw:a9b^(i.ord+1)∣i.out-i.crest:=by
 have hd:i.l-i.j=i.l-i.r+(i.r-i.j):=by
  have:i.r≤ i.l:=min_le_left ..
  have:i.j≤ i.r:=i.hj
  omega
 have he:a9b∣(nrN+a9b*nrO)^(i.r-i.j)-nrN^(i.r-i.j):=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[add_sub_cancel_left]
  exact dvd_mul_right ..
 have hf:i.out-i.crest =
   a9b^i.ord*((nrS^i.k*nrO^i.j*nrN^(i.l-i.r)) *
    ((nrN+a9b*nrO)^(i.r-i.j)-nrN^(i.r-i.j))):=by
  rw[out,m8W,crest,nq7,bm1,vector₀,vector₁,vector₂,vector₃,hd,map_one]
  rw[pow_add nrN]
  unfold ord
  ring
 rw[hf,pow_succ]
 exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right he _)
theorem lyV(f:Local B w S m→ L):
  (∑j,f j•j.crest).coeff i.bm1=f i:=by
 rw[coeff_sum,sum_eq_single_of_mem i (mem_univ _),coeff_smul,crest,coeff_monomial,
  ite_eq_left rfl,smul_eq_mul,mul_one]
 intro j _ hji
 rw[coeff_smul,crest,coeff_monomial,ite_eq_right (nt1.ne hji),smul_zero]
theorem nt0{f:Local B w S m→ L}(h:a9b^m∣(∑j,f j•j.out)):
  ∀i,f i=0:=by
 intro i
 by_contra hi
 let s:=univ.filter fun j=>f j≠0
 have hs:s.Nonempty:=⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
 obtain⟨j,hj,hmin⟩:=s.exists_min_image Slot.ord hs
 have he:a9b^(j.ord+1)∣(∑k,f k•k.out)-(∑k,f k•k.crest):=by
  rw[←sum_sub_distrib]
  refine Finset.dvd_sum fun k _=> ?_
  rw[←smul_sub]
  by_cases hk:f k=0
  · rw[hk,zero_smul];exact dvd_zero _
  have hle:=hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  rw[smul_eq_C_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.succ_le_succ hle)).trans k.ntw) _
 have hb:a9b^(j.ord+1)∣(∑k,f k•k.crest):=by
  have hd:=dvd_sub ((pow_dvd_pow _ j.ntY).trans h) he
  rwa[sub_sub_cancel] at hd
 have hz:=nqv (d:=j.bm1) hb (Nat.lt_succ_self j.ord)
 rw[j.lyV] at hz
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
theorem ntT{M ι:Type} [AddCommGroup M][Module L M][Fintype ι]
  (b:ι→M)(f:ι→ L):mix b f= ∑i,f i•b i:=rfl
theorem ntS{M ι:Type} [AddCommGroup M][Module L M][Fintype ι]
  (b:ι→M)(i:ι):b i∈LinearMap.range (mix b):=by
 refine⟨fun j=>if j=i then 1 else 0,?_⟩
 rw[ntT,sum_eq_single_of_mem i (mem_univ _),ite_eq_left rfl,one_smul]
 intro j _ hji
 rw[ite_eq_right hji,zero_smul]
def hub(B w S m:ℕ):Submodule L (Panel ⧸ nqw m):=
 LinearMap.range (mix fun i:Local B w S m=>trim m i.out)
instance (B w S m:ℕ):Module.Finite L (hub B w S m):=by
 unfold hub
 infer_instance
theorem ntR(B w S m:ℕ):finrank L (hub B w S m)≤S*area B w m:=by
 refine(LinearMap.finrank_range_le _).trans ?_
 rw[finrank_pi,Slot.nsA]
theorem nuq{l r j:ℕ}(hj:j≤r)(hr:r<l)(a k:ℕ):
  m8W l r j a k=m8W l (r+1) j (a+1) k-m8W l (r+1) (j+1) a k:=by
 have h₁:a+1+(l-(r+1))+2*j=a+(l-r)+2*j:=by omega
 have h₂:a+(l-(r+1))+2*(j+1)=a+(l-r)+2*j+1:=by omega
 have h₃:nrN^(l-r)=nrN^(l-(r+1))*nrN:=by rw[←pow_succ];congr 1;omega
 unfold m8W
 rw[h₁,h₂,h₃,pow_succ nrO,pow_succ a9b,show r+1-j=r-j+1 by omega,
  show r+1-(j+1)=r-j by omega,pow_succ (nrN+a9b*nrO)]
 ring
variable{B w S m l r j a k:ℕ}
theorem nup(hl:l≤B)(hj:j≤ min l w)(hk:k<S)(a:ℕ):
  trim m (m8W l (min l w) j a k)∈hub B w S m:=by
 by_cases ha:a<d4D w m l j
 · exact ntS _ (⟨l,j,a,k,hl,hj,ha,hk⟩:Local B w S m)
 · have hx:m≤a+(l-min l w)+2*j:=by unfold d4D at ha;omega
   have he:a9b^m∣m8W l (min l w) j a k:=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
     (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
   rw[trim_zero.mpr he]
   exact Submodule.zero_mem _
theorem nuo(hl:l≤B)(hj:j≤r)(hr:r≤ min l w)(hk:k<S)(a:ℕ):
  trim m (m8W l r j a k)∈hub B w S m:=by
 obtain⟨n,hn⟩:=Nat.exists_eq_add_of_le hr
 clear hr
 induction n generalizing j r a with
 | zero=>
  simp only[add_zero] at hn
  subst r
  exact nup hl hj hk a
 | succ n ih=>
  have hb:r<l:=by omega
  rw[nuq hj hb,map_sub]
  exact Submodule.sub_mem _ (ih (by omega:j≤r+1) _ (by omega))
   (ih (by omega:j+1≤r+1) _ (by omega))
end
/- QuartzRoom -/
section
variable{B w S h m n:ℕ}{P Q:Panel}
theorem nt7(d:Exp)(c:L):
  scale (monomial d c)=c•m8W (d 0+d 1) (d 1) 0 (d 2) (d 3):=by
 rw[nq7,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  nrt,nrz,nrA,nry,nrx,smul_eq_C_mul,m8W,Nat.add_sub_cancel,
  Nat.sub_zero,mul_zero,add_zero,pow_zero,pow_add,mul_pow]
 ring
theorem nt6(hp:P∈aha B w S)(m:ℕ):
  trim m (scale P)∈hub B w S m:=by
 rw[P.as_sum,map_sum,map_sum]
 refine Submodule.sum_mem _ fun d hd=> ?_
 obtain⟨hu,hv,hz⟩:=a8c.mp hp d hd
 rw[nt7,map_smul]
 exact Submodule.smul_mem _ _
  (nuo hu (Nat.zero_le _) (le_min (Nat.le_add_left ..) hv) hz _)
theorem Frame.nt9(A:Frame)(hp:P∈aha B w S)(m:ℕ):
  trim m (A.shift P)∈hub B w (S+B) m:=by
 rw[A.a8O]
 exact nt6 (A.a8l hp) _
theorem nuh(hu:a7P P≤3)(hv:degreeOf 1 P≤1)(hl:3≤B)
  (hw:1≤w)(hq:Q∈aha (B-3) (w-1) (S-degreeOf 3 P-B+(B-3)))
  (hs:degreeOf 3 P+B≤S):P*Q∈aha B w S:=by
 by_cases hn:Q=0
 · rw[hn,mul_zero];exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₃⟩:=nuf hq hn
 exact nug ((weightedTotalDegree_mul_le ..).trans
   (show a7P P+a7P Q≤B by omega))
  ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable(A:Frame)
def restore(i:Local B w S m):=A.reverse.move i.base
theorem nt8(i:Local B w S m):A.shift (A.restore i)=i.out:=by
 have he:A.move (A.reverse.move i.base)=i.base:=by
  simpa only[reverse_reverse] using A.reverse.nra i.base
 rw[A.a8O,restore,he,i.c6l]
abbrev Small(P:Panel) (B w S m n:ℕ):=
 Local (B-3) (w-1) (S-degreeOf 3 P-B) (m-n)
def akY(P:Panel)(B w S m n:ℕ):(Small P B w S m n→ L) →ₗ[L] Panel:=
 mix A.restore
theorem ntV(hu:a7P P≤3)(hv:degreeOf 1 P≤1)(hl:3≤B)
  (hw:1≤w)(f:Small P B w S m n→ L):
  P*A.akY P B w S m n f∈aha B w S:=by
 rw[akY,ntT,Finset.mul_sum]
 refine Submodule.sum_mem _ fun i _=> ?_
 rw[mul_smul_comm]
 have hi:=i.hk
 exact Submodule.smul_mem _ _ (nuh hu hv hl hw
  (A.reverse.a8l i.m34) (by omega))
theorem ntW(h:a9b^n∣A.shift P)(hn:¬a9b^(n+1)∣A.shift P)
  {f:Small P B w S m n→ L}
  (hz:trim m (A.shift (P*A.akY P B w S m n f))=0):f=0:=by
 rw[map_mul,trim_zero] at hz
 have hd:=nqF h hn hz
 simp only[akY,ntT,map_sum,map_smul,A.nt8] at hd
 exact funext (Slot.nt0 hd)
end Frame
end
/- QuartzEscape -/
section
open Module
theorem escape{B w S h:ℕ}{P:Panel}{M N:Type} [AddCommGroup M][Module L M]
  [Module.Finite L M][AddCommGroup N][Module L N][Module.Finite L N]
  (T:(box B w S h)×M →ₗ[L] N)(hn:P≠0)
  (htest:∀f:M,T (0,f)=0→f=0)
  (hc:(S-degreeOf 3 P)*aAM (B-a7P P) (w-degreeOf 1 P) (h-ht P) +
   finrank L N<S*aAM B w h+finrank L M):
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
 have hb:=ntl hsub hn hd
 rw[LinearMap.finrank_range_of_inj hi] at hb
 have hr:=T.finrank_range_add_finrank_ker
 rw[finrank_prod,ftp] at hr
 have hu:=T.range.finrank_le
 omega
namespace a5l
variable(p:a5l)(P:Panel)(A:I→Frame)(q:I→ℕ)(S:ℕ)
abbrev Extra:=(i:I)→Frame.Small P p.B p.w S (p.asW (q i)) (q i)→ L
abbrev Report:=(i:I)→hub p.B p.w (S+p.B) (p.asW (q i))
theorem a7z:finrank L (p.Extra P q S)=(S-degreeOf 3 P-p.B)*p.a8R q:=by
 rw[finrank_pi_fintype,a8R,mul_sum]
 exact sum_congr rfl fun i _=>(finrank_pi L).trans (Slot.nsA ..)
theorem a8F:finrank L (p.Report q S)≤(S+p.B)*p.a7H q:=by
 let _:∀i:I,Module.Free L (hub p.B p.w (S+p.B) (p.asW (q i))):=fun _=>by infer_instance
 rw[finrank_pi_fintype,a7H,mul_sum]
 exact sum_le_sum fun i _=>ntR ..
end a5l
end
/- QuartzGate -/
section
namespace a5l
variable(p:a5l)(P:Panel)(A:I→Frame)(q:I→ℕ)(S h:ℕ)
abbrev aAv:=(box p.B p.w S h)×(p.Extra P q S)
def aQI(i:I):p.aAv P q S h →ₗ[L] Panel:=
 ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
  (LinearMap.mulLeft L P).comp
   (((A i).akY P p.B p.w S (p.asW (q i)) (q i)).comp
    ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate(i:I):p.aAv P q S h →ₗ[L] Panel ⧸ nqw (p.asW (q i)):=
 (trim _).comp ((A i).shift.toLinearMap.comp (p.aQI P A q S h i))
theorem a7J(i:I)(x:p.aAv P q S h):
  p.gate P A q S h i x =
   trim (p.asW (q i)) ((A i).shift
    (x.1.val-P*(A i).akY P p.B p.w S (p.asW (q i)) (q i) (x.2 i))):=rfl
variable{p P q A S h}
theorem ntO(hp:p.regular)(hu:a7P P≤3)(hv:degreeOf 1 P≤1)
  (i:I)(x:p.aAv P q S h):
  p.gate P A q S h i x∈hub p.B p.w (S+p.B) (p.asW (q i)):=by
 rw[a7J]
 exact(A i).nt9 (Submodule.sub_mem _ (a6X x.1.property)
  ((A i).ntV hu hv hp.1 hp.2.2.1 (x.2 i))) _
def a7L(hp:p.regular)(hu:a7P P≤3)(hv:degreeOf 1 P≤1)(A:I→Frame)
  (q:I→ℕ)(S h:ℕ):p.aAv P q S h →ₗ[L] p.Report q S:=
 LinearMap.pi fun i=>(p.gate P A q S h i).codRestrict _ (ntO hp hu hv i)
theorem a7K{hp:p.regular}{hu:a7P P≤3}{hv:degreeOf 1 P≤1}
  {x:p.aAv P q S h}(hx:a7L hp hu hv A q S h x=0)(i:I):
  p.gate P A q S h i x=0:=congrArg Subtype.val (congrFun hx i)
theorem a7I(hh:Profile A P q){hp:p.regular}{hu:a7P P≤3}
  {hv:degreeOf 1 P≤1}(f:p.Extra P q S)
  (hx:a7L hp hu hv A q S h (0,f)=0):f=0:=by
 funext i
 have he:=a7K hx i
 rw[a7J] at he
 apply(A i).ntW (hh.acv i) (hh.nsd i)
 simpa only[Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end a5l
end
section
open Module
variable{P Q:Panel}{B w S h E:ℕ}{p:a5l}{A:I→Frame}{q:I→ℕ}
/- QuartzFit -/
section
instance (p:a5l) (q:I→ℕ) (S:ℕ):Module.Finite L (p.Report q S):=by
 unfold a5l.Report
 infer_instance
instance (P:Panel) (p:a5l) (q:I→ℕ) (S:ℕ):Module.Finite L (p.Extra P q S):=by
 unfold a5l.Extra
 infer_instance
theorem ntN(hu:a7P P=3)(hv:degreeOf 1 P=1)
  (hc:(S-degreeOf 3 P)*aAM (p.B-3) (p.w-1) (h-ht P)+(S+p.B)*p.a7H q <
   S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q):
  (S-degreeOf 3 P)*aAM (p.B-a7P P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report q S)<S*aAM p.B p.w h+finrank L (p.Extra P q S):=by
 rw[hu,hv,p.a7z]
 exact lt_of_le_of_lt (Nat.add_le_add_left (p.a8F q S) _) hc
theorem ntM(hp:p.regular)(hn:P≠0)(hu:a7P P=3)(hv:degreeOf 1 P=1)
  (hh:Profile A P q)
  (hc:(S-degreeOf 3 P)*aAM (p.B-3) (p.w-1) (h-ht P)+(S+p.B)*p.a7H q <
   S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q):
  ∃Q:box p.B p.w S h, ∃f:p.Extra P q S,
   a5l.a7L hp hu.le hv.le A q S h (Q,f)=0∧ ¬P∣Q.val:=
 escape (B:=p.B) (w:=p.w) (S:=S) (h:=h)
  (M:=p.Extra P q S) (N:=p.Report q S) (a5l.a7L hp hu.le hv.le A q S h) hn
  (a5l.a7I hh (hp:=hp) (hu:=hu.le) (hv:=hv.le)) (ntN hu hv hc)
end
/- QuartzInterpolate -/
section
theorem ntx(hu:a7P P=3):3*d₀≤ht P:=by
 by_contra! he
 have hx:a7P P≤2:=by
  refine nqS.mpr fun d hd=> ?_
  have hm:=nqQ hd
  unfold grade at hm
  unfold d₀ at *
  omega
 omega
def a8V(A:I→Frame)(q:I→ℕ)(p:a5l)(P Q:Panel):Prop:=
 ∀i, ∃M:Panel,a9b^(p.asW (q i))∣(A i).shift (Q-P*M)
theorem nun(hp:p.regular)(hn:P≠0)(hu:a7P P=3)(hv:degreeOf 1 P=1)
  (hh:Profile A P q)
  (hc:(S-degreeOf 3 P)*aAM (p.B-3) (p.w-1) (h-ht P)+(S+p.B)*p.a7H q <
   S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q):
  ∃Q∈box p.B p.w S h, ¬P∣Q∧a8V A q p P Q:=by
 obtain⟨Q,f,hf,hnd⟩:=ntM hp hn hu hv hh hc
 refine⟨Q,Q.property,hnd,fun i=> ?_⟩
 have hz:=a5l.a7K (x:=(Q,f)) (hp:=hp) (hu:=hu.le) (hv:=hv.le) hf i
 rw[a5l.a7J,trim_zero] at hz
 exact⟨(A i).akY P p.B p.w S (p.asW (q i)) (q i) (f i),hz⟩
theorem a8V.zero(ht:a8V A q p P Q)
  (ha:Function.Injective fun i=>(A i).α)(hx:a6H.ht Q<p.ns8 (cnt q 4))
  {f:Polynomial L}{z:L}(hf:f.natDegree≤d₀)(hs:target≤ score A f z)
  (hl:aJx A f z q≤akR)(he:sample f z P=0):sample f z Q=0:=by
 by_contra hn
 apply hx.not_ge
 refine(nsF hs hl p).trans (a7o ha hf hn _ ?_)
 intro i
 split
 · rename_i hh
   obtain⟨M,hM⟩:=ht i
   have hh':=(A i).a7c hh hM
   rwa[map_sub,map_mul,he,zero_mul,sub_zero] at hh'
 · rw[pow_zero];exact one_dvd _
theorem aEn(hE:42614129160≤E)(he:degreeOf 3 P≤E)
  (hn:P≠0)(hu:a7P P=3)(hv:degreeOf 1 P=1)
  (hh:Profile A P q)(ha:Function.Injective fun i=>(A i).α)
  (h₂:cnt q 2+cnt q 4≤far+(ht P-3*d₀))(h₃:cnt q 3≤ht P-3*d₀):
  ∃(p:a5l) (Q:Panel),p.regular∧ ¬P∣Q∧a7P Q≤p.B∧degreeOf 1 Q≤p.w ∧
   degreeOf 3 Q<p.k*E ∧
   ∀(f:Polynomial L) (z:L),f.natDegree≤d₀→target≤ score A f z →
    aJx A f z q≤akR→sample f z P=0→sample f z Q=0:=by
 obtain⟨p,hp,hc⟩:=nrU hE he hh.cap h₂ h₃
 dsimp only at hc
 rw[Nat.add_sub_of_le (ntx hu)] at hc
 obtain⟨Q,hQ,hnd,hq⟩:=nun hp hn hu hv hh hc
 have hne:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz,hx⟩:=aFA hQ hne
 exact⟨p,Q,hp,hnd,h₀,h₁,hz,fun _ _=>hq.zero ha hx⟩
end
end
/- QuartzCancel -/
section
variable{P Q:Panel}{d:Exp}{i:Fin 4}{n w:ℕ}
def slope(P:Panel):=pderiv 1 P
def ntX(P:Panel):=nrO*slope P-P
theorem nub(hv:degreeOf 1 P≤1):degreeOf 1 (slope P)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 P).trans (by omega))
theorem nua(P:Panel):degreeOf 0 (slope P)≤a7P P-1:=
 (nqx _).trans (nqT 1 (.inr rfl) P)
theorem nud(P:Panel):degreeOf 3 (slope P)≤degreeOf 3 P:=
 degreeOf_pderiv_le ..
theorem nuc(hv:degreeOf 1 P=1):slope P≠0:=by
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[hv,Nat.cast_one]
 exact one_ne_zero
theorem bnK(hv:degreeOf 1 P≤1):degreeOf 1 (ntX P)=0:=by
 have he:degreeOf 1 (ntX P)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hv)
  rw[nub hv,nrO,degreeOf_X_self]
 by_contra hn
 apply nuc (show degreeOf 1 (ntX P)=1 by omega)
 rw[slope,ntX,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (nub hv)]
 simp[slope,nrO]
theorem ntj(hi:i≠1)(P:Panel):degreeOf i (ntX P)≤degreeOf i P:=by
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) le_rfl)
 rw[nrO,degreeOf_X_of_ne hi,zero_add]
 exact degreeOf_pderiv_le ..
def term(P:Panel)(w:ℕ)(d:Exp)(c:L):Panel:=
 MvPolynomial.C c*nrN^(d 0)*a9b^(d 2)*nrS^(d 3) *
  ntX P^(d 1)*slope P^(w-d 1)
def cancel(P Q:Panel)(w:ℕ):=
 ∑d∈Q.support,term P w d (Q.coeff d)
theorem nuj(P:Panel)(c:L)(hw:d 1≤w):
  P∣slope P^w*monomial d c-term P w d c:=by
 have hp:P∣(nrO*slope P)^(d 1)-ntX P^(d 1):=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[ntX,sub_sub_cancel]
 have he:slope P^w*monomial d c-term P w d c =
   (MvPolynomial.C c*nrN^(d 0)*a9b^(d 2)*nrS^(d 3)*slope P^(w-d 1)) *
   ((nrO*slope P)^(d 1)-ntX P^(d 1)):=by
  have hh:slope P^w=slope P^(d 1)*slope P^(w-d 1):=by
   rw[←pow_add,Nat.add_sub_of_le hw]
  rw[hh,nq7,term,mul_pow]
  ring
 rw[he]
 exact dvd_mul_of_dvd_right hp _
theorem nto(P:Panel)(hw:degreeOf 1 Q≤w):
  P∣slope P^w*Q-cancel P Q w:=by
 unfold cancel
 conv_rhs=>lhs;rhs;rw[Q.as_sum]
 rw[mul_sum,←sum_sub_distrib]
 exact Finset.dvd_sum fun d hd=>nuj P _ (degreeOf_le_iff.mp hw _ hd)
theorem ntq(hi:Irreducible P)(hv:degreeOf 1 P=1)(hw:degreeOf 1 Q≤w)
  (hd:¬P∣Q):cancel P Q w≠0:=by
 intro hz
 have hh:=nto P hw
 rw[hz,sub_zero] at hh
 have ht:=hi.prime.dvd_of_dvd_pow ((hi.prime.dvd_or_dvd hh).resolve_right hd)
 have he:=dXP 1 ht (nuc hv)
 rw[hv,nub hv.le] at he
 exact(by decide:¬(1≤(0:ℕ))) he
theorem nts{f:Polynomial L}{z:L}(hw:degreeOf 1 Q≤w)
  (hp:sample f z P=0)(hq:sample f z Q=0):sample f z (cancel P Q w)=0:=by
 have hh:=map_dvd (sample f z) (nto P hw)
 rw[map_sub,map_mul,hp,hq,mul_zero,zero_dvd_iff,zero_sub,neg_eq_zero] at hh
 exact hh
end
/- QuartzCancelDegree -/
section
variable{P Q:Panel}{d:Exp}{i:Fin 4}{a b w B:ℕ}
theorem nui(h₀:degreeOf i (ntX P)≤b)(h₁:degreeOf i (slope P)≤a)
  (w:ℕ)(d:Exp)(c:L):
  degreeOf i (term P w d c) ≤
   d 0*degreeOf i nrN+d 2*degreeOf i a9b+d 3*degreeOf i nrS +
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
theorem ntp(hv:degreeOf 1 P≤1)(Q:Panel)(w:ℕ):degreeOf 1 (cancel P Q w)=0:=by
 refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d _=> ?_))
 simpa[nrN,nrS,a9b,degreeOf_X] using nui (bnK hv).le (nub hv).le
  w d (Q.coeff d)
theorem ntn(hu:a7P P≤3)(hj:a7P Q≤B)(hw:degreeOf 1 Q≤w):
  degreeOf 0 (cancel P Q w)≤B+2*w:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 have h₀:=(ntj (i:=0) Dp P).trans ((nqx P).trans hu)
 have h₁:=(nua P).trans (show a7P P-1≤2 by omega)
 refine(nui h₀ h₁ w d _).trans ?_
 have hc:=nqS.mp hj d hd
 have he:=degreeOf_le_iff.mp hw d hd
 simp[nrN,nrS,a9b,degreeOf_X]
 omega
theorem ntr(P:Panel)(hw:degreeOf 1 Q≤w):
  degreeOf 3 (cancel P Q w)≤degreeOf 3 Q+w*degreeOf 3 P:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 refine(nui (ntj (i:=3) Dp P) (nud P) w d _).trans ?_
 have he:=degreeOf_le_iff.mp hw d hd
 simp[nrN,nrS,a9b,degreeOf_X]
 rw[add_assoc,←Nat.add_mul,Nat.add_sub_of_le he]
 exact Nat.add_le_add_right (le_degreeOf_of_mem_support 3 hd) _
end
/- QuartzHard -/
section
def a6K(f:K→ Polynomial L)(Γ:Finset K)(P:Panel):Prop:=
 ∀z∈Γ,sample (f z) (label z) P=0
def ntg(f:K→ Polynomial L)(Γ:Finset K):Prop:=
 ∀{Δ:Finset K},Δ⊆Γ→ ∀{P:Panel} {n e:ℕ},P≠0→degreeOf 1 P=0 →
  degreeOf 0 P≤n→degreeOf 3 P≤e→2≤n→n≤448→a6K f Δ P →
  10000*Δ.card≤10000*n+10000*(e+n)+89000*(n-1)*(e+n)
structure a6B(A:I→Frame) (f:K→ Polynomial L) (Γ:Finset K):Prop where
 injective:Function.Injective fun i=>(A i).α
 degree:∀z∈Γ,(f z).natDegree≤d₀
 akt:∀z∈Γ,target≤ score A (f z) (label z)
 values:ntg f Γ
variable{P Q:Panel}{A:I→Frame}{f:K→ Polynomial L}
 {Γ Δ:Finset K}{q:I→ℕ}{E:ℕ}
theorem a6B.mono(h:a6B A f Γ)(hd:Δ⊆Γ):a6B A f Δ where
 injective:=h.injective
 degree z hz:=h.degree z (hd hz)
 akt z hz:=h.akt z (hd hz)
 values:=fun hs=>h.values (hs.trans hd)
theorem ntg.small(h:ntg f Γ)(hE:42614129160≤E)
  (hn:P≠0)(hv:degreeOf 1 P=0)(hx:a7P P≤2)(hz:degreeOf 3 P≤E)
  (hf:a6K f Γ P):Γ.card≤10*E:=by
 have he:=h (Subset.refl _) hn hv ((nqx P).trans hx) hz le_rfl Dp hf
 omega
theorem ntg.cubic(h:ntg f Γ)(hE:42614129160≤E)
  (hn:P≠0)(hv:degreeOf 1 P=0)(hx:a7P P≤3)(hz:degreeOf 3 P≤E)
  (hf:a6K f Γ P):Γ.card≤19*E:=by
 have he:=h (Subset.refl _) hn hv ((nqx P).trans hx) hz Dp Dp hf
 omega
theorem nue(hu:a7P P≤3)(hb:¬degreeOf 0 (slope P)≤1):
  degreeOf 0 (slope P)=2∧a7P P=3:=by
 have hh:=nua P
 omega
theorem nul(hb:degreeOf 0 (slope P)=2):tip P≠0:=by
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
theorem ntU(hb:degreeOf 0 (slope P)=2):mixed P≠0:=by
 intro hz
 exact nul hb (by rw[tip,hz,map_zero])
end
/- QuartzPressure -/
section
variable{P Q:Panel}{A:I→Frame}{f:K→ Polynomial L}
 {Γ Δ:Finset K}{q:I→ℕ}{E:ℕ}
theorem a6B.filtered(h:a6B A f Γ)(hE:42614129160≤E)
  (hi:Irreducible P)(hv:degreeOf 1 P=1)(hu:a7P P=3)
  (hb:degreeOf 0 (slope P)=2)(he:degreeOf 3 P≤E)(hf:a6K f Γ P)
  (hh:Profile A P q)(hl:∀z∈Γ,aJx A (f z) (label z) q≤akR):
  Γ.card≤7910*E:=by
 have hm:degreeOf 1 (mixed P)=0:=Nat.eq_zero_of_le_zero
  ((degreeOf_pderiv_le ..).trans (nub hv.le).le)
 have hz:degreeOf 3 (mixed P)≤E:=
  (degreeOf_pderiv_le ..).trans ((nud P).trans he)
 by_cases h₀:a6K f Γ (mixed P)
 · have ht:=ntg.small h.values hE (ntU hb) hm
    ((nq5 P).trans (by omega)) hz h₀
   omega
 by_cases h₁:a6K f Γ (tip P)
 · have ht:=ntg.small h.values hE (nul hb)
    (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans hm.le))
    ((nrL P).trans (by omega)) ((degreeOf_pderiv_le ..).trans hz) h₁
   omega
 unfold a6K at h₀ h₁
 push Not at h₀ h₁
 obtain⟨z,hz,h₀⟩:=h₀
 obtain⟨y,hy,h₁⟩:=h₁
 have h₂:=nsD hh h.injective (h.degree z hz) h₀ hv.le (h.akt z hz) (hl z hz)
 have h₃:=ntb hh h.injective (h.degree y hy) h₁ hu.le hv.le
 obtain⟨p,Q,hp,hnd,hj,hw,hd,hq⟩:=aEn hE he hi.ne_zero hu hv hh h.injective h₂ h₃
 have he':degreeOf 3 (cancel P Q p.w)≤(p.k+p.w)*E:=by
  rw[Nat.add_mul]
  exact(ntr P hw).trans (Nat.add_le_add hd.le (Nat.mul_le_mul_left _ he))
 apply hp.agx hE
 refine h.values (Subset.refl _) (ntq hi hv hw hnd) (ntp hv.le _ _)
  (ntn hu.le hj hw) he' hp.nr8.1 (hp.nr8.2.trans Dp) ?_
 intro z hz
 exact nts hw (hf z hz) (hq (f z) (label z) (h.degree z hz) (h.akt z hz) (hl z hz) (hf z hz))
theorem a6B.kRf(h:a6B A f Γ)(hE:42614129160≤E)
  (hi:Irreducible P)(hv:degreeOf 1 P=1)(hu:a7P P≤3)
  (hb:¬degreeOf 0 (slope P)≤1)(he:degreeOf 3 P+3≤E)(hf:a6K f Γ P):
  Γ.card≤9624*E:=by
 obtain⟨hb,hu⟩:=nue hu hb
 obtain⟨q,hh⟩:=nse A hi hu.le hv
 have hl:=nk7 hh hi hu.le hv he hf
 let Δ:=Γ.filter fun z=> ¬akR<aJx A (f z) (label z) q
 have hs:Δ⊆Γ:=filter_subset ..
 have hm:∀z∈Δ,aJx A (f z) (label z) q≤akR:=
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
theorem a7C(hv:degreeOf 1 P=1):
  ∃Q:Panel,Q∣P∧Irreducible Q∧degreeOf 1 Q=1:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hv
 | unit u hu=>
  have he:=dXP 1 (hu.dvd:u∣(1:Panel)) one_ne_zero
  simp[hv] at he
 | mul Q J hQ hJ ih=>
  rw[degreeOf_mul_eq hJ.ne_zero hQ] at hv
  by_cases he:degreeOf 1 J=1
  · exact⟨J,dvd_mul_right ..,hJ,he⟩
  obtain⟨R,hR,hi,hr⟩:=ih (by omega)
  exact⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
def nti(f:K→ Polynomial L)(Γ:Finset K)(E:ℕ):Prop:=
 ∀{Δ:Finset K},Δ⊆Γ→ ∀{P:Panel},P≠0→degreeOf 1 P=1 →
  a7P P≤3→degreeOf 0 (slope P)≤1→degreeOf 3 P+3≤E →
  a6K f Δ P→Δ.card≤9639*E+357*(47000000000-E)+41
theorem a6B.full(h:a6B A f Γ)(hE:42614129160≤E)
  (hw:nti f Γ E)(hn:P≠0)(hv:degreeOf 1 P≤1)(hu:a7P P≤3)
  (he:degreeOf 3 P+3≤E)(hf:a6K f Γ P):Γ.card≤9650*E+357*(47000000000-E):=by
 by_cases hz:degreeOf 1 P=0
 · have hc:=ntg.cubic h.values hE hn hz hu (by omega) hf
   omega
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=a7C (show degreeOf 1 P=1 by omega)
 have hR:=right_ne_zero_of_mul hn
 have hj:a7P Q+a7P R≤3:=by
  rw[←show a7P (Q*R)=a7P Q+a7P R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
  exact hu
 rw[degreeOf_mul_eq hi.ne_zero hR] at he hv
 have hc:=a7h Q
 let Δ:=Γ.filter fun z=>sample (f z) (label z) Q=0
 let Ω:=Γ.filter fun z=> ¬sample (f z) (label z) Q=0
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hΩ:Ω⊆Γ:=filter_subset ..
 have hΔ':a6K f Δ Q:=fun _ hz=>(mem_filter.mp hz).2
 have hΩ':a6K f Ω R:=by
  intro z hz
  have hs:=hf z (hΩ hz)
  rw[map_mul] at hs
  exact(mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
 have hr:=ntg.small (h.mono hΩ).values hE hR
  (by omega) (by omega) (by omega) hΩ'
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 by_cases hb:degreeOf 0 (slope Q)≤1
 · have hm:=hw hΔ hi.ne_zero hQ (by omega) hb (by omega) hΔ'
   omega
 · have hm:=(h.mono hΔ).kRf hE hi hQ (by omega) hb (by omega) hΔ'
   omega
end
/- QuartzEmbed -/
section
abbrev ntf:=MvPolynomial (Fin 4) (Polynomial L)
def xp:Polynomial L →+* Panel:=Polynomial.eval₂RingHom MvPolynomial.C a9b
def gather:Panel →+* ntf:=
 eval₂Hom (MvPolynomial.C.comp Polynomial.C) ![MvPolynomial.X 0,MvPolynomial.X 1,
  MvPolynomial.C Polynomial.X,MvPolynomial.X 3]
def unpack:ntf →+* Panel:=eval₂Hom xp MvPolynomial.X
def embed:Panel →+* Law:=(MvPolynomial.map (algebraMap (Polynomial L) a6N)).comp gather
@[simp] theorem nus (a:L):xp (Polynomial.C a)=MvPolynomial.C a:=
 Polynomial.eval₂_C _ _
@[simp] theorem nut:xp Polynomial.X=a9b:=Polynomial.eval₂_X ..
theorem ntP:Function.Injective gather:=by
 have hl:Function.LeftInverse unpack gather:=by
  intro P
  induction P using MvPolynomial.induction_on with
  | C a=>
   rw[gather,unpack,eval₂Hom_C,RingHom.comp_apply,eval₂Hom_C,nus]
  | add P Q hp hq=>rw[map_add,map_add,hp,hq]
  | mul_X P i hp=>
   rw[map_mul,map_mul,hp]
   fin_cases i<;>simp[gather,unpack,a9b]
 exact hl.injective
theorem ntG:Function.Injective embed:=
 (MvPolynomial.map_injective _ (RatFunc.algebraMap_injective L)).comp ntP
theorem ntJ{P:Panel}(h:P≠0):embed P≠0:=
 fun he=>h (ntG (he.trans (map_zero embed).symm))
@[simp] theorem nty (a:L):embed (MvPolynomial.C a)=MvPolynomial.C (RatFunc.C a):=by
 rw[embed,RingHom.comp_apply,gather,eval₂Hom_C,RingHom.comp_apply,map_C,RatFunc.algebraMap_C]
@[simp] theorem ntz:embed nrN=MvPolynomial.X 0:=by
 simp[embed,gather,nrN]
@[simp] theorem ntA:embed nrO=MvPolynomial.X 1:=by
 simp[embed,gather,nrO]
@[simp] theorem ntB:embed a9b=MvPolynomial.C RatFunc.X:=by
 simp[embed,gather,a9b,RatFunc.algebraMap_X]
@[simp] theorem ntC:embed nrS=MvPolynomial.X 3:=by
 simp[embed,gather,nrS]
theorem ntL(b:Polynomial L):
  embed (xp b)=MvPolynomial.C (algebraMap (Polynomial L) a6N b):=by
 induction b using Polynomial.induction_on' with
 | add P Q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,nus,nut,map_mul,map_pow,
   nty,ntB,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_mul,map_pow]
def afd(g:a5j)(z:K):Fin 4→a6N:=
 ![awu (g z),awu (g z).derivative,0,seed z]
theorem a7s(P:Panel)(g:a5j)(z:K):
  eval (afd g z) (embed P) =
   algebraMap (Polynomial L) a6N (sample (a7X (g z)) (label z) P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>rw[nty,eval_C,sample,nsr,RatFunc.algebraMap_C]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,map_mul,map_mul,hp]
  congr 1
  fin_cases i<;>simp[afd,gather,embed,sample,insert,awu,seed,label,
   a6C.a7X,Polynomial.derivative_map,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
end
/- QuartzSupport -/
section
def ap0(P:Panel):= ∀d∈P.support,d 1=0∨d 0+d 1≤2
def reduced(d:Exp):=vector (d 0) (d 1) 0 (d 3)
theorem ntI(d:Exp)(a:L):
  embed (monomial d a)=monomial (reduced d) (RatFunc.C a*RatFunc.X^(d 2)):=by
 rw[nq7,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  nty,ntz,ntA,ntB,ntC,monomial_eq,Finsupp.prod_fintype _ _
  (fun _=>pow_zero _),Fin.prod_univ_four,reduced,vector₀,vector₁,vector₂,vector₃,
  map_mul,map_pow,pow_zero]
 ring
variable{P:Panel}{d:Exp}{i:Fin 4}{B w E:ℕ}
theorem ntF(hd:d∈(embed P).support):
  ∃e∈P.support,reduced e=d:=by
 rw[P.as_sum,map_sum] at hd
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 refine⟨e,he,?_⟩
 rw[ntI,support_monomial] at hm
 split at hm
 · exact(notMem_empty _ hm).elim
 · exact(mem_singleton.mp hm).symm
theorem ntH(P:Panel):jetDegree (embed P)≤a7P P:=by
 apply jetDegree_le
 intro d hd
 obtain⟨e,he,rfl⟩:=ntF hd
 exact a7Q (d:=e) he
theorem ntE(P:Panel)(i:Fin 4):degreeOf i (embed P)≤degreeOf i P:=by
 apply degreeOf_le_iff.mpr
 intro d hd
 obtain⟨e,he,rfl⟩:=ntF hd
 refine le_trans ?_ (le_degreeOf_of_mem_support _ he)
 fin_cases i<;>simp[reduced]
theorem embed_deg₂(P:Panel):degreeOf 2 (embed P)=0:=by
 apply Nat.eq_zero_of_le_zero
 apply degreeOf_le_iff.mpr
 intro d hd
 obtain⟨e,he,rfl⟩:=ntF hd
 exact le_rfl
theorem ntK(hp:ap0 P):degreeOf 0 (pderiv 1 (embed P))≤1:=by
 apply degreeOf_le_iff.mpr
 intro d hd
 obtain⟨e,he,hd'⟩:=ntF (nrg hd)
 have he₀:=DFunLike.congr_fun hd' 0
 have he₁:=DFunLike.congr_fun hd' 1
 simp[reduced] at he₀ he₁
 have:=hp e he
 omega
theorem nuk(hv:degreeOf 1 P≤1)(hl:degreeOf 0 (slope P)≤1):ap0 P:=by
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
theorem nuv(w:Fin 4→ℕ)(hw:w 2=0)(b:Polynomial L):
  weightedTotalDegree w (xp b)=0:=by
 induction b using Polynomial.induction_on' with
 | add P Q hP hQ=>
  rw[map_add]
  exact Nat.eq_zero_of_le_zero ((nrP ..).trans (by rw[hP,hQ,max_self]))
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,nus,nut]
  exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
   ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
    (by rw[weightedTotalDegree_C,nrR,hw,mul_zero,zero_add])))
theorem nuu(hi:i≠2)(b:Polynomial L):degreeOf i (xp b)=0:=by
 rw[←weightedTotalDegree_piSingle]
 exact nuv _ (Pi.single_eq_of_ne hi.symm _) _
def ntt(H:Law)(v:Exp→ Polynomial L):Panel:=
 ∑d∈H.support,xp (v d)*monomial d 1
theorem ntv(H:Law)(v:Exp→ Polynomial L):
  a7P (ntt H v)≤jetDegree H:=by
 refine k1w _ _ _ fun d hd=> ?_
 refine(weightedTotalDegree_mul_le ..).trans ?_
 rw[nuv _ Dp,zero_add,weightedTotalDegree_monomial _ _ _ one_ne_zero,nqN]
 simpa using geM hd
theorem ntu(hi:i≠2)(H:Law)(v:Exp→ Polynomial L):
  degreeOf i (ntt H v)≤degreeOf i H:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 refine(degreeOf_mul_le ..).trans ?_
 rw[nuu hi,zero_add,degreeOf_monomial_eq _ _ one_ne_zero]
 exact le_degreeOf_of_mem_support _ hd
theorem ntD(hc:degreeOf 2 H=0){v:Exp→ Polynomial L}{b:a6N}
  (hv:∀d∈H.support,algebraMap (Polynomial L) a6N (v d)=b*H.coeff d):
  embed (ntt H v)=MvPolynomial.C b*H:=by
 rw[ntt,map_sum]
 conv_rhs=>rhs;rw[H.as_sum]
 rw[mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have he:d 2=0:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans hc.le)
 have hr:reduced d=d:=by ext j;fin_cases j<;>simp[reduced,he]
 rw[map_mul,ntL,hv d hd,ntI,hr,he,pow_zero,map_one,one_mul,
  map_mul,mul_assoc,C_mul_monomial,mul_one]
theorem a7a(H:Law)(hc:degreeOf 2 H=0):
  ∃(P:Panel) (b:a6N),b≠0∧embed P=MvPolynomial.C b*H ∧
   a7P P≤jetDegree H∧degreeOf 1 P≤degreeOf 1 H∧degreeOf 3 P≤degreeOf 3 H:=by
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples
  (nonZeroDivisors (Polynomial L)) H.support (fun d=>H.coeff d)
 have hu (d:Exp):∃u:Polynomial L,d∈H.support →
   algebraMap (Polynomial L) a6N u=algebraMap (Polynomial L) a6N b.val*H.coeff d:=by
  by_cases hd:d∈H.support
  · have hm:∃u:Polynomial L,algebraMap (Polynomial L) a6N u =
      algebraMap (Polynomial L) a6N b.val*H.coeff d:=by
     rw[←Algebra.smul_def]
     exact hb d hd
    obtain⟨u,h⟩:=hm
    exact⟨u,fun _=>h⟩
  · exact⟨0,fun h=>(hd h).elim⟩
 choose v hv using hu
 exact⟨ntt H v,_,(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
  (nonZeroDivisors.ne_zero b.property),ntD hc hv,ntv H v,
  ntu Dp H v,ntu Dp H v⟩
end
/- QuartzRaw -/
section
variable{P:Panel}{H:Law}{d:Exp}{E:ℕ}
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def raw(g:a5j)(z:K):=a7X (g z)
theorem nt4{f:Exp→Exp}(hd:d∈(reindex H H.support f).support):
  ∃e∈H.support,f e=d:=by
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 refine⟨e,he,?_⟩
 rw[support_monomial] at hm
 split at hm
 · exact(notMem_empty _ hm).elim
 · exact(mem_singleton.mp hm).symm
theorem a8v(H:Law):jetDegree (pack H)≤jetDegree H:=by
 apply jetDegree_le
 intro d hd
 obtain⟨e,he,rfl⟩:=nt4 (H:=H) (f:=nqe) hd
 rw[nqf,nqg]
 exact geM he
theorem nt2(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)(he:a8L H≤E)
  (hc:a6y g Γ H):
  ∃P:Panel,P≠0∧a7P P≤3∧degreeOf 1 P≤1∧degreeOf 3 P≤E ∧
   a6K (raw g) Γ P:=by
 obtain⟨P,b,hb,h₀,h₁,h₂,h₃⟩:=a7a (pack H) (a8s H)
 have hp:P≠0:=by
  intro hz
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (a8w hm hn) h₀.symm
 refine⟨P,hp,h₁.trans ((a8v H).trans hx),h₂.trans ((nqk H).trans hv),
  h₃.trans ((a8t H).trans he),?_⟩
 intro z hz
 apply RatFunc.algebraMap_injective L
 rw[raw,←a7s,map_zero,h₀,map_mul,afd,a8u]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem nt3(h:Input r g t B V F a w)(hΓ:Γ⊆t):
  ntg (raw g) Γ:=by
 intro Δ hs P n e hn hv hu he hlo hhi hf
 refine h.m6J (hs.trans hΓ) (ntJ hn)
  (Nat.eq_zero_of_le_zero ((ntE P 1).trans hv.le)) (embed_deg₂ P)
  ((ntE P 0).trans hu) ((ntE P 3).trans (he.trans (Nat.le_add_right e n))) hlo hhi ?_
 intro z hz
 have hh:eval (Curve.m6G g z) (embed P)=eval (afd g z) (embed P):=by
  rw[eval_eq',eval_eq']
  refine sum_congr rfl fun d hd=> ?_
  have he':=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
   ((ntE P 1).trans hv.le))
  rw[Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
  rfl
 rw[hh,a7s]
 exact(congrArg _ (hf z hz)).trans (map_zero _)
end
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzHom -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
section
structure Map2 where
 D:Panel
 U:Panel
 V:Panel
def index(d:Exp):=d 0+2*d 1
namespace Map2
variable(M:Map2){n:ℕ}{P:Panel}
def mono(n:ℕ)(d:Exp)(a:L):=
 MvPolynomial.C a*M.U^(d 0)*M.V^(d 1)*a9b^(d 2)*nrS^(d 3)*M.D^(n-index d)
def lift(n:ℕ)(P:Panel):= ∑d∈P.support,M.mono n d (P.coeff d)
theorem nu6{d:Exp}(hx:a7P P+degreeOf 1 P≤n)(hd:d∈P.support):
  index d≤n:=by
 have h₀:=a7Q hd
 have h₁:=le_degreeOf_of_mem_support 1 hd
 unfold index
 omega
variable{R:Type} [CommRing R](ρ τ:Panel →+* R)
structure Respects:Prop where
 ground:∀a,ρ (MvPolynomial.C a)=τ (MvPolynomial.C a)
 x:ρ a9b=τ a9b
 z:ρ nrS=τ nrS
 u:ρ M.U=ρ M.D*τ nrN
 v:ρ M.V=ρ M.D^2*τ nrO
variable{M ρ τ}
theorem Respects.nvq(h:M.Respects ρ τ){d:Exp}(hn:index d≤n)(a:L):
  ρ (M.mono n d a)=ρ M.D^n*τ (monomial d a):=by
 have he:ρ M.D^n=ρ M.D^(d 0)*(ρ M.D^2)^(d 1)*ρ M.D^(n-index d):=by
  rw[←pow_mul,←pow_add,←pow_add,show d 0+2*d 1=index d by rfl,Nat.add_sub_of_le hn]
 rw[he,mono,nq7]
 simp only[map_mul,map_pow,h.ground,h.x,h.z,h.u,h.v,mul_pow]
 ring
theorem Respects.read(h:M.Respects ρ τ)(hx:a7P P+degreeOf 1 P≤n):
  ρ (M.lift n P)=ρ M.D^n*τ P:=by
 rw[lift,map_sum]
 conv_rhs=>rhs;rw[P.as_sum,map_sum]
 rw[mul_sum]
 exact sum_congr rfl fun d hd=>h.nvq (nu6 hx hd) _
theorem Respects.zero(h:M.Respects ρ τ)(hx:a7P P+degreeOf 1 P≤n)
  (he:τ P=0):ρ (M.lift n P)=0:=by
 rw[h.read hx,he,mul_zero]
theorem nvf(M:Map2)(w:Fin 4→ℕ)(n:ℕ)(d:Exp)(a:L):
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
     rw[nrR]
 · refine(weightedTotalDegree_pow_le ..).trans ?_
   rw[nrR]
theorem nvc(M:Map2)(i:Fin 4)(hi:i≠2)(n:ℕ)(d:Exp)(a:L):
  degreeOf i (M.mono n d a) ≤
   d 0*degreeOf i M.U+d 1*degreeOf i M.V+(if i=3 then d 3 else 0) +
   (n-index d)*degreeOf i M.D:=by
 have he:=nvf M (Pi.single i 1) n d a
 fin_cases i<;>simp at he hi ⊢<;>exact he
end Map2
end
/- QuartzGauge -/
section
namespace Map2
variable{M:Map2}{d:Exp}{P:Panel}{n:ℕ}
structure Linear(M:Map2):Prop where
 hd:a7P M.D=0
 hu:a7P M.U≤1
 hv:a7P M.V≤1
 hs:degreeOf 1 M.U=0
theorem Linear.nvd(h:M.Linear)(n:ℕ)(d:Exp)(a:L):
  a7P (M.mono n d a)≤d 0+d 1:=by
 refine(nvf ..).trans ?_
 have hu:=Nat.mul_le_mul_left (d 0) h.hu
 have hv:=Nat.mul_le_mul_left (d 1) h.hv
 have hd:=h.hd
 unfold a7P at hu hv hd
 simp[hd]
 omega
theorem Linear.nve(h:M.Linear)(n:ℕ)(d:Exp)(a:L):
  degreeOf 1 (M.mono n d a)≤d 1:=by
 refine(nvc M 1 Dp ..).trans ?_
 have hd:degreeOf 1 M.D=0:=Nat.eq_zero_of_le_zero ((a7h _).trans h.hd.le)
 have hv:=Nat.mul_le_mul_left (d 1) ((a7h M.V).trans h.hv)
 simp[hd,h.hs]
 simpa using hv
theorem Linear.jet(h:M.Linear)(n:ℕ)(P:Panel):
  a7P (M.lift n P)≤a7P P:=
 k1w _ _ _ fun _ hd=>(h.nvd ..).trans (a7Q hd)
theorem Linear.slope(h:M.Linear)(n:ℕ)(P:Panel):
  degreeOf 1 (M.lift n P)≤degreeOf 1 P:=
 (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun _ hd=>
  (h.nve ..).trans (le_degreeOf_of_mem_support 1 hd))
theorem Linear.thin(h:M.Linear)(n:ℕ)(hp:ap0 P):ap0 (M.lift n P):=by
 intro d hd
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 rcases hp e he with hh|hh
 · exact Or.inl (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans
    ((h.nve ..).trans hh.le)))
 · exact Or.inr ((a7Q hm).trans ((h.nvd ..).trans hh))
theorem nvw(h₀:degreeOf 3 M.D=0)(h₁:degreeOf 3 M.U≤1)
  (h₂:degreeOf 3 M.V≤1)(n:ℕ)(P:Panel):
  degreeOf 3 (M.lift n P)≤degreeOf 3 P+a7P P:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=>
  (nvc M 3 Dp ..).trans ?_)
 have hu:=Nat.mul_le_mul_left (d 0) h₁
 have hv:=Nat.mul_le_mul_left (d 1) h₂
 have hz:=le_degreeOf_of_mem_support 3 hd
 have hj:=a7Q hd
 simp only[h₀,↓reduceIte,mul_zero,add_zero]
 omega
theorem nvv(h₀:degreeOf 3 M.D≤1)(h₁:degreeOf 3 M.U≤1)
  (h₂:degreeOf 3 M.V≤2)(hx:a7P P+degreeOf 1 P≤n):
  degreeOf 3 (M.lift n P)≤degreeOf 3 P+n:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=>
  (nvc M 3 Dp ..).trans ?_)
 have hu:=Nat.mul_le_mul_left (d 0) h₁
 have hv:=Nat.mul_le_mul_left (d 1) h₂
 have hz:=le_degreeOf_of_mem_support 3 hd
 have ht:=Nat.mul_le_mul_left (n-index d) h₀
 have hh:=nu6 hx hd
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
def N:=J.F*nrN+J.G
def dN:=pderiv 2 J.F*nrN+J.F*nrO+pderiv 2 J.G
def map2:Map2:=⟨J.B,J.N,J.B*J.dN-pderiv 2 J.B*J.N⟩
structure Base:Prop where
 b:a7P J.B=0
 f:a7P J.F=0
 g:a7P J.G=0
 bn:J.B≠0
 fn:J.F≠0
variable{J}
theorem nuK(h:a7P P=0):a7P (pderiv 2 P)=0:=by
 apply Nat.eq_zero_of_le_zero
 refine nqS.mpr fun d hd=> ?_
 have he:=(a7Q (nqA hd)).trans h.le
 simpa using he
theorem mXa(h:a7P P=0):degreeOf 1 P=0:=
 Nat.eq_zero_of_le_zero ((a7h P).trans h.le)
theorem Base.a8G(h:J.Base):J.rev.Base where
 b:=h.f
 f:=h.b
 g:=by
  apply Nat.eq_zero_of_le_zero
  apply nqS.mpr
  intro d hd
  have hd':d∈J.G.support:=by
   rw[mem_support_iff] at *
   change (-J.G).coeff d≠0 at hd
   simpa using hd
  exact(a7Q hd').trans h.g.le
 bn:=h.fn
 fn:=h.bn
theorem Base.a6R(h:J.Base):J.map2.Linear:=by
 have hu:a7P nrN=1:=nrR _ _
 have hv:a7P nrO=1:=nrR _ _
 have hm:a7P J.N≤1:=by
  refine(nrP ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
   (h.g.le.trans (Nat.zero_le _)))
  change a7P J.F+a7P nrN≤1
  rw[h.f,hu]
 have hn:a7P J.dN≤1:=by
  refine(nrP ..).trans (max_le ((nrP ..).trans (max_le
   ((weightedTotalDegree_mul_le ..).trans ?_) ((weightedTotalDegree_mul_le ..).trans ?_)))
   ((nuK h.g).le.trans (Nat.zero_le _)))
  · change a7P (pderiv 2 J.F)+a7P nrN≤1
    rw[nuK h.f,hu]
  · change a7P J.F+a7P nrO≤1
    rw[h.f,hv]
 refine⟨h.b,hm,?_,?_⟩
 · refine(nur ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
    ((weightedTotalDegree_mul_le ..).trans ?_))
   · change a7P J.B+a7P J.dN≤1
     rwa[h.b,zero_add]
   · change a7P (pderiv 2 J.B)+a7P J.N≤1
     rwa[nuK h.b,zero_add]
 · apply Nat.eq_zero_of_le_zero
   refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    (mXa h.g).le)
   rw[mXa h.f,nrN,degreeOf_X_of_ne (by decide:(1:Fin 4)≠0)]
theorem Base.nvj(h:J.Base)
  (hb:degreeOf 3 J.B=0)(hf:degreeOf 3 J.F≤1)(hg:degreeOf 3 J.G≤1)
  (n:ℕ)(P:Panel):
  degreeOf 3 (J.map2.lift n P)≤degreeOf 3 P+a7P P:=by
 have hu:degreeOf 3 J.N≤1:=by
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hg)
  simpa[nrN,degreeOf_X] using hf
 have hd:degreeOf 3 J.dN≤1:=by
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_)))
   ((degreeOf_pderiv_le ..).trans hg))
  · simpa[nrN,degreeOf_X] using (degreeOf_pderiv_le 2 3 J.F).trans hf
  · simpa[nrO,degreeOf_X] using hf
 refine Map2.nvw hb hu ?_ n P
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
  ((degreeOf_mul_le ..).trans ?_))
 · rwa[hb,zero_add]
 · exact(Nat.add_le_add ((degreeOf_pderiv_le ..).trans hb.le) hu).trans Dp
theorem Base.a7N(h:J.Base)
  (hb:degreeOf 3 J.B=0)(hf:degreeOf 3 J.F≤1)(hg:degreeOf 3 J.G≤1)
  (hx:a7P P+degreeOf 1 P≤n):
  degreeOf 3 (J.rev.map2.lift n P)≤degreeOf 3 P+n:=by
 have hg':degreeOf 3 (-J.G)≤1:=by
  rw[degreeOf_neg]
  exact hg
 have hu:degreeOf 3 J.rev.N≤1:=by
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hg')
  simp[rev,hb,nrN,degreeOf_X]
 have hd:degreeOf 3 J.rev.dN≤1:=by
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_)))
   ((degreeOf_pderiv_le ..).trans hg'))
  · have he:=(degreeOf_pderiv_le 2 3 J.B).trans hb.le
    simp[rev,nrN,degreeOf_X]
    omega
  · simp[rev,hb,nrO,degreeOf_X]
 refine Map2.nvv hf hu ?_ hx
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
  ((degreeOf_mul_le ..).trans ?_))
 · exact Nat.add_le_add hf hd
 · exact Nat.add_le_add ((degreeOf_pderiv_le ..).trans hf) hu
end Switch
end
/- QuartzInverse -/
section
namespace Switch
abbrev nuw:=FractionRing Panel
abbrev inc:=algebraMap Panel nuw
def nuD(J:Switch):=(inc J.B*inc nrN-inc J.G)/inc J.F
def nuE(J:Switch):=
 (inc J.B*inc nrO+inc (pderiv 2 J.B)*inc nrN-
  inc (pderiv 2 J.F)*J.nuD-inc (pderiv 2 J.G))/inc J.F
def back(J:Switch):Panel →+* nuw:=
 eval₂Hom (inc.comp MvPolynomial.C) ![J.nuD,J.nuE,inc a9b,inc nrS]
theorem nuI(J:Switch):J.back nrN=J.nuD:=eval₂Hom_X' ..
theorem nuJ(J:Switch):J.back nrO=J.nuE:=eval₂Hom_X' ..
theorem nu5{P:Panel}(hn:P≠0):inc P≠0:=
 (map_ne_zero_iff inc (IsFractionRing.injective Panel nuw)).mpr hn
theorem nu2(J:Switch){P:Panel}(hp:a7P P=0):J.back P=inc P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hx:=(a7Q hd).trans hp.le
 rw[nq7,show d 0=0 by omega,show d 1=0 by omega,pow_zero,pow_zero]
 simp[back,a9b,nrS]
variable{J:Switch}
theorem Base.nuF(h:J.Base):J.back J.N=inc J.B*inc nrN:=by
 rw[N,map_add,map_mul,nu2 _ h.f,nu2 _ h.g]
 rw[nuI]
 rw[nuD,mul_div_cancel₀ _ (nu5 h.fn),sub_add_cancel]
theorem Base.nuG(h:J.Base):
  J.back J.dN=inc J.B*inc nrO+inc (pderiv 2 J.B)*inc nrN:=by
 rw[dN,map_add,map_add,map_mul,map_mul,nu2 _ (nuK h.f),
  nu2 _ h.f,nu2 _ (nuK h.g)]
 rw[nuI,nuJ]
 rw[nuE,mul_div_cancel₀ _ (nu5 h.fn)]
 ring
theorem Base.nuH(h:J.Base):J.map2.Respects J.back inc:=by
 refine⟨fun a=>eval₂Hom_C ..,eval₂Hom_X' ..,eval₂Hom_X' ..,?_,?_⟩
 · change J.back J.N=J.back J.B*inc nrN
   rw[h.nuF,nu2 _ h.b]
 · change J.back (J.B*J.dN-pderiv 2 J.B*J.N)=J.back J.B^2*inc nrO
   rw[map_sub,map_mul,map_mul,h.nuF,h.nuG,nu2 _ h.b,
    nu2 _ (nuK h.b)]
   ring
theorem Base.a7Y(h:J.Base){P:Panel}{n:ℕ}(hn:P≠0)
  (hx:a7P P+degreeOf 1 P≤n):J.map2.lift n P≠0:=by
 intro hz
 have he:=h.nuH.read hx
 rw[hz,map_zero] at he
 have hm:J.back J.map2.D≠0:=(nu2 J h.b).trans_ne (nu5 h.bn)
 exact mul_ne_zero (pow_ne_zero _ hm) (nu5 hn) he.symm
end Switch
end
/- QuartzFitted -/
section
lemma nuU{P:Panel}(hp:a7P P=0)(f:Polynomial L)(z:L):
  sample f z (pderiv 2 P)=(sample f z P).derivative:=by
 rw[P.as_sum,map_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=(a7Q hd).trans hp.le
 have hx:d 0=0:=by omega
 have hv:d 1=0:=by omega
 rw[nq7,hx,hv,pow_zero,pow_zero,one_mul,one_mul,pderiv_C_mul,pderiv_mul,
  pderiv_pow,pderiv_pow]
 simp[sample,insert,a9b,nrS,pderiv_X,Polynomial.derivative_pow]
theorem nvr(f:Polynomial L)(z:L):sample f z nrN=f:=nss ..
theorem nvs(f:Polynomial L)(z:L):sample f z nrO=f.derivative:=nst ..
namespace Switch
variable{J:Switch}{f g:Polynomial L}{z:L}
def Fit(J:Switch)(f g:Polynomial L)(z:L):Prop:=
 sample f z J.B*g=sample f z J.F*f+sample f z J.G
theorem Base.a7F(h:J.Base)(hh:J.Fit f g z):J.rev.Fit g f z:=by
 change sample g z J.F*f=sample g z J.B*g+sample g z (-J.G)
 rw[map_neg,nsT h.f g f,nsT h.b g f,nsT h.g g f,hh]
 ring
theorem Base.a7G(h:J.Base)(hh:J.Fit f g z):
  J.map2.Respects (sample f z) (sample g z):=by
 refine⟨fun a=>by rw[sample,sample,nsr,nsr],
  by rw[sample,sample,a7O,a7O],
  by rw[sample,sample,nsu,nsu],?_,?_⟩
 · change sample f z (J.F*nrN+J.G)=sample f z J.B*sample g z nrN
   rw[map_add,map_mul,nvr,nvr]
   exact hh.symm
 · change sample f z (J.B*J.dN-pderiv 2 J.B*J.N)=sample f z J.B^2*sample g z nrO
   have hd:=congrArg Polynomial.derivative hh
   rw[Polynomial.derivative_mul,Polynomial.derivative_add,Polynomial.derivative_mul] at hd
   have hN:sample f z J.N=sample f z J.B*g:=by
    rw[N,map_add,map_mul,nvr]
    exact hh.symm
   have hdN:sample f z J.dN=(sample f z J.B).derivative*g +
     sample f z J.B*g.derivative:=by
    rw[dN,map_add,map_add,map_mul,map_mul,nuU h.f,nuU h.g,nvr,nvs]
    exact hd.symm
   rw[map_sub,map_mul,map_mul,hN,hdN,nuU h.b,nvs]
   change _=sample f z J.B^2*g.derivative
   ring
end Switch
end
end a6H
end
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
/- QuartzPrimitive -/
section
variable{ι κ:Type} [Fintype ι]
theorem nvg(M:κ→ι→ Polynomial L)(x:L)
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
 exact nvg M x u i hn' hv'
termination_by (v i).natDegree
decreasing_by
 rw[hu i,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hn',Polynomial.natDegree_X_sub_C]
 omega
theorem normalize(M:κ→ι→ Polynomial L)(x:L)
  (v:ι→a6N)(hn:v≠0)
  (hv:∀z, ∑j,v j*algebraMap (Polynomial L) a6N (M z j)=0):
  ∃w:ι→ Polynomial L,(∃j,(w j).eval x≠0)∧ ∀z, ∑j,w j*M z j=0:=by
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial L)) v
 have hu (j:ι):∃f:Polynomial L,algebraMap (Polynomial L) a6N f =
   algebraMap (Polynomial L) a6N b.val*v j:=by
  rw[←Algebra.smul_def]
  exact hb j
 choose u h using hu
 obtain⟨i,hi⟩:=Function.ne_iff.mp hn
 refine nvg M x u i ?_ ?_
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
abbrev nux(e:ℕ):=Fin 6×Fin (e+1)
variable{e:ℕ}
section Algebra
variable{R:Type} [CommRing R]
def jets(u v:R):Fin 6→R:= ![1,u,u^2,v,u*v,u^3]
def entry(e:ℕ)(u v z:R)(i:nux e):=z^(i.2:ℕ)*jets u v i.1
def coef(P:nux e→R)(z:R)(i:Fin 6):= ∑k:Fin (e+1),P (i,k)*z^(k:ℕ)
def nvD(P:nux e→R)(u v z:R):=
 coef P z 0+coef P z 1*u+coef P z 2*u^2+coef P z 3*v+coef P z 4*(u*v)+coef P z 5*u^3
theorem nuZ(P:nux e→R)(u v z:R):
  ∑i,P i*entry e u v z i=nvD P u v z:=by
 rw[Fintype.sum_prod_type]
 have h (i:Fin 6):
   (∑k,P (i,k)*entry e u v z (i,k))=coef P z i*jets u v i:=by
  simp only[entry,coef,sum_mul,mul_assoc]
 simp_rw [h]
 rw[Fin.sum_univ_six]
 change coef P z 0*1+_+_+_+_+_=_
 rw[mul_one]
 rfl
theorem nu0{S:Type} [CommRing S](j:R →+* S)(u v z:R)(i:nux e):
  j (entry e u v z i)=entry e (j u) (j v) (j z) i:=by
 have h (a:Fin 6):j (jets u v a)=jets (j u) (j v) a:=by
  fin_cases a<;>simp[jets]
 rw[entry,entry,map_mul,map_pow,h]
def center(P:nux e→R)(y:R)(i:nux e):=
 ![P (0,i.2)+P (1,i.2)*y+P (2,i.2)*y^2+P (5,i.2)*y^3,
  P (1,i.2)+2*P (2,i.2)*y+3*P (5,i.2)*y^2,P (2,i.2)+3*P (5,i.2)*y,
  P (3,i.2)+P (4,i.2)*y,P (4,i.2),P (5,i.2)] i.1
theorem nuM{P:nux e→R}(hn:P≠0)(y:R):center P y≠0:=by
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
theorem gUH(P:nux e→R)(y u v z:R):
  nvD (center P y) (u-y) v z=nvD P u v z:=by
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
 rw[nvD,nvD,h₀,h₁,h₂,h₃,h₄,h₅]
 ring
end Algebra
theorem nvn{κ:Type}(x y:L)
  (f:κ→ Polynomial L)(a:κ→ L)(P:nux e→a6N)
  (hn:P≠0)(h:∀z,nvD P
   (algebraMap (Polynomial L) a6N (f z))
   (algebraMap (Polynomial L) a6N (f z).derivative) (RatFunc.C (a z))=0):
  ∃Q:nux e→ Polynomial L,(∃i,(Q i).eval x≠0) ∧
  ∀z,nvD Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0:=by
 let M (z:κ):=entry e (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))
 let P':=center P (RatFunc.C y)
 have hv (z:κ): ∑j,P' j*algebraMap (Polynomial L) a6N (M z j)=0:=by
  simp only[M,P',nu0,map_sub,RatFunc.algebraMap_C]
  rw[nuZ,gUH]
  exact h z
 obtain⟨Q,hQ,hw⟩:=normalize M x P' (nuM hn _) hv
 refine⟨Q,hQ,fun z=> ?_⟩
 rw[←nuZ]
 exact hw z
end
/- QuartzCastSix -/
section
def nu8:Fin 6→ℕ×ℕ:= ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0)]
def nu9:Finset (ℕ×ℕ):={(0,0),(1,0),(2,0),(0,1),(1,1),(3,0)}
variable{e:ℕ}{H:Law}
theorem nvb(hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):
  ∀d∈H.support,npM d∈nu9:=by
 intro d hd
 have h₀:=(geM hd).trans hx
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
 simp only[nu9,npM,mem_insert,mem_singleton,Prod.mk.injEq]
 omega
theorem nva(d:ℕ×ℕ)(hd:d∈nu9):∃i:Fin 6,nu8 i=d:=by
 simp only[nu9,mem_insert,mem_singleton] at hd
 rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact⟨3,rfl⟩
 · exact⟨4,rfl⟩
 · exact⟨5,rfl⟩
def entries(e:ℕ)(H:Law)(j:nux e):=
 (slice H (nu8 j.1).1 (nu8 j.1).2).coeff j.2
theorem nuY(hn:H≠0)(hm:degreeOf 2 H<p)(he:a8L H≤e)
  (hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):entries e H≠0:=by
 intro hz
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 obtain⟨i,hi⟩:=nva _ (nvb hx hl hv d hd)
 have hh:=npZ hm hd
 let P:=slice H (d 0) (d 1)
 have ht:P.natDegree<e+1:=Nat.lt_succ_of_le ((npY ..).trans he)
 apply Polynomial.leadingCoeff_ne_zero.mpr hh
 have hv':entries e H (i,⟨P.natDegree,ht⟩)=0:=congrFun hz _
 simp only[entries,hi,npM] at hv'
 exact hv'
theorem nuW(he:a8L H≤e)(i:Fin 6)(z:K):
  coef (entries e H) (seed z) i=atom H (nu8 i).1 (nu8 i).2 z:=by
 rw[atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((npY ..).trans he)),
  ←Fin.sum_univ_eq_sum_range]
 rfl
theorem nuX(he:a8L H≤e)(hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1)
  (u v:a6N)(z:K):nvD (entries e H) u v (seed z) =
  eval ![u,v,seed z,seed (σ z)] H:=by
 rw[nvD,npJ _ (nvb hx hl hv)]
 simp only[nuW he,nu9,sum_insert (by decide:(0,0) ∉
  ({(1,0),(2,0),(0,1),(1,1),(3,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(1,0)∉({(2,0),(0,1),(1,1),(3,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(2,0)∉({(0,1),(1,1),(3,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(0,1)∉({(1,1),(3,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(1,1)∉({(3,0)}:Finset (ℕ×ℕ))),sum_singleton]
 change atom H 0 0 z+atom H 1 0 z*u+atom H 2 0 z*u^2 +
  atom H 0 1 z*v+atom H 1 1 z*(u*v)+atom H 3 0 z*u^3=_
 unfold atom
 ring
theorem nuV(he:a8L H≤e)(hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1)
  {g:a5j}{z:K}(hz:eval (point g z) H=0):
  nvD (entries e H) (algebraMap (Polynomial L) a6N (a7X (g z)))
   (algebraMap (Polynomial L) a6N (a7X (g z)).derivative)
   (RatFunc.C (algebraMap K L z))=0:=by
 change nvD (entries e H) _ _ (seed z)=0
 have hh:(a7X (g z)).derivative=a7X (g z).derivative:=Polynomial.derivative_map ..
 rw[nuX he hx hl hv,hh]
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
theorem nvm{Q:Mat b e}(h:Q≠0):poly Q≠0:=by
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
   have hv:=nrj ht
   exact hne (Prod.ext (Fin.ext (congrArg Prod.fst hv)) (Fin.ext (congrArg Prod.snd hv)))
theorem nvk(Q:Mat b e):degreeOf 0 (poly Q)≤b∧degreeOf 1 (poly Q)≤e:=by
 by_cases hz:poly Q=0
 · simp[hz]
 have hp:poly Q∈fuK (b+1) (e+1):=by
  refine nq3.mpr fun d hd=> ?_
  unfold poly at hd
  obtain⟨a,ha,hh⟩:=mem_biUnion.mp (support_sum hd)
  rw[support_monomial] at hh
  split at hh
  · exact(notMem_empty _ hh).elim
  · rw[mem_singleton] at hh
    subst d
    exact⟨a.1.isLt,a.2.isLt⟩
 obtain⟨hu,hv⟩:=nqz hp hz
 exact⟨Nat.le_of_lt_succ hu,Nat.le_of_lt_succ hv⟩
theorem nvl(Q:Mat b e)(u z:L):eval ![u,z] (poly Q)=form Q u z:=by
 rw[poly,map_sum,Fintype.sum_prod_type,form]
 refine sum_congr rfl fun i _=> ?_
 rw[atZ,sum_mul]
 refine sum_congr rfl fun j _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two]
 change Q i j*(u^(i:ℕ)*z^(j:ℕ))=_
 rw[mul_comm (u^_),mul_assoc]
theorem lGZ(A B:Vec e)(z:L):atZ (A+B) z=atZ A z+atZ B z:=by
 simp only[atZ,Pi.add_apply,add_mul,sum_add_distrib]
theorem nuB(A B:Vec e)(z:L):atZ (A-B) z=atZ A z-atZ B z:=by
 simp only[atZ,Pi.sub_apply,sub_mul,sum_sub_distrib]
theorem lG0(a:L)(A:Vec e)(z:L):atZ (a•A) z=a*atZ A z:=by
 simp only[atZ,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
@[simp] theorem nuC (z:L):atZ (0:Vec e) z=0:=by simp[atZ]
theorem nu4(A B C:Vec e)(u z:L):
  form (b:=2) ![A,B,C] u z=atZ A z+atZ B z*u+atZ C z*u^2:=by
 rw[form,Fin.sum_univ_three]
 change atZ A z*u^0+atZ B z*u^1+atZ C z*u^2=_
 rw[pow_zero,pow_one,mul_one]
theorem nu3(A B:Vec e)(u z:L):
  form (b:=1) ![A,B] u z=atZ A z+atZ B z*u:=by
 rw[form,Fin.sum_univ_two]
 change atZ A z*u^0+atZ B z*u^1=_
 rw[pow_zero,pow_one,mul_one]
end
/- QuartzLocalSix -/
section
namespace Six
variable{e:ℕ}
def sp(Q:nux e→ Polynomial L)(x:L)(i:Fin 6):Vec e:=
 fun k=>(Q (i,k)).eval x
def spD(Q:nux e→ Polynomial L)(x:L)(i:Fin 6):Vec e:=
 fun k=>(Q (i,k)).derivative.eval x
theorem nuP(Q:nux e→ Polynomial L)(x z:L)(i:Fin 6):
  (coef Q (Polynomial.C z) i).eval x=atZ (sp Q x i) z:=by
 rw[coef,Polynomial.eval_finsetSum]
 simp only[Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem nuQ(Q:nux e→ Polynomial L)(x z:L)(i:Fin 6):
  (coef Q (Polynomial.C z) i).derivative.eval x=atZ (spD Q x i) z:=by
 rw[coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun j _=> ?_
 rw[←map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
  Polynomial.eval_mul,Polynomial.eval_C]
 rfl
variable{Q:nux e→ Polynomial L}{f:Polynomial L}{x y z:L}
theorem hit₀(hh:f.eval x=y)
  (he:nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z=0:=by
 have ha:(nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 rw[nu4,nuC,zero_mul,add_zero]
 simpa only[nvD,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),
  nuP] using ha
theorem hit₁(hh:f.eval x=y)(hd:sp Q x 3=0)
  (he:nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4] (f.derivative.eval x) z=0:=by
 have ha:(nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x=0:=by
  rw[he,map_zero,Polynomial.eval_zero]
 rw[nu4,lGZ]
 simp only[nvD,show ∀a:Polynomial L,a^3=a^2*a from fun a=>pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
  Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
  hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,nuQ,nuP,hd,nuC] at ha
 linear_combination ha
theorem miss₀(hh:f.eval x≠y)(ha:sp Q x 0=0)(hd:sp Q x 3=0)
  (hr:sp Q x 4=0)
  (he:nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![sp Q x 1-y•sp Q x 2+y^2•sp Q x 5,
   sp Q x 2-(2*y)•sp Q x 5,sp Q x 5] (f.eval x) z=0:=by
 have hv:(nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 simp only[nvD,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,nuP,ha,hd,hr,nuC,zero_mul,zero_add,add_zero] at hv
 rw[nu4,lGZ,nuB,nuB,lG0,lG0,lG0]
 apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
 rw[mul_zero]
 linear_combination hv
end Six
end
/- QuartzGrid -/
section
variable{B C D h m v e s r:ℕ}
variable{ι:Type} [Fintype ι]
def nrT.aav(A:nrT s r e)(B C D h m v:ℕ):=
 ∑j:Fin (A.orders m v),(A.nr4 B C D h m v j).cost
theorem nuO(A:ι→nrT s r e)(B C D h m v:ℕ)
  (hd: ∑i,(A i).aav B C D h m v<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧ ∀i,(A i).satisfies m v Q:=by
 let R:(Σ i:ι,Fin ((A i).orders m v))→ Clause (Series B C D h):=
  fun p=>(A p.1).nr4 B C D h m v p.2
 have ht: ∑p,(R p).cost<finrank L (Series B C D h):=by
  rw[Fintype.sum_sigma]
  exact hd
 obtain⟨Q,hQ,hr⟩:=Clause.select R ht
 exact⟨Q,hQ,fun i j hj=>hr ⟨i,⟨j,hj⟩⟩⟩
theorem aK2{Q:Series B C D h}(A:ι→nrT s r e)
  (ha:Function.Injective fun i=>(A i).x)(f:Polynomial L)(z:L)
  (hf:f.natDegree≤D)(hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m v Q)
  (hc:h≤ ∑i,(A i).adO m v f):read Q f z=0:=by
 let b:ι→ Polynomial L:=fun i=>
  (Polynomial.X-Polynomial.C (A i).x)^((A i).adO m v f)
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) (fun i=>nrT.acv (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).adO m v f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 by_contra hn
 have h₁:=Polynomial.natDegree_le_of_dvd hd hn
 rw[he] at h₁
 exact(hc.trans h₁).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (aKZ Q z hf))
def score(A:ι→nrT s r e)(f:Polynomial L):=
 (univ.filter fun i=>f.eval (A i).x=(A i).y).card
def residue(A:ι→nrT s r e):=(univ.filter fun i=>(A i).slope≠true).card
theorem nuR(A:ι→nrT s r e)(f:Polynomial L)(m v:ℕ):
  ∑i,(A i).adO m v f=score A f*m+residue A*v:=by
 simp only[nrT.adO,nrT.extra,sum_add_distrib,score,residue]
 congr 1
 · rw[←sum_filter,sum_const,smul_eq_mul]
 · have hs (i:ι):(if (A i).slope then 0 else v) =
     (if (A i).slope≠true then v else 0):=by cases he:(A i).slope<;>simp
   simp_rw [hs]
   rw[←sum_filter,sum_const,smul_eq_mul]
theorem nu7(A:ι→nrT s r e)(ha:Function.Injective fun i=>(A i).x)
  (B C D m v a:ℕ)
  (hd: ∑i,(A i).aav B C D (a*m+residue A*v) m v <
   finrank L (Series B C D (a*m+residue A*v))):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:a5j) (z:K),
    let f:=a7X (g z)
    f.natDegree≤D→a≤ score A f→(∀i,(A i).covers f (algebraMap K L z)) →
    eval (Curve.m6G g z) H=0:=by
 obtain⟨Q,hQ,hs⟩:=nuO A _ _ _ _ _ _ hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=nqX Q
 refine⟨law Q,nq0 hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f hf hh hw
 rw[nqY,aK2 A ha f _ hf hw hs,map_zero]
 rw[nuR]
 exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _
end
/- QuartzBill -/
section
theorem nuS(w h u b e:ℕ):
  w*h-(w-u)*(h-b*e)≤(w-(w-u))*h+(w-u)*b*e:=by
 have hh:=Nat.mul_le_mul_left (w-u) (show h≤h-b*e+b*e by omega)
 have he:(w-(w-u))*h+(w-u)*h=w*h:=by
  rw[←Nat.add_mul,Nat.sub_add_cancel (Nat.sub_le w u)]
 rw[Nat.mul_add,←Nat.mul_assoc] at hh
 omega
variable{ι:Type} [Fintype ι]{s r e:ℕ}
namespace nrT
variable(A:nrT s r e)
def fee₀(B m v:ℕ):=
 ∑j∈range (A.orders m v),(A.width B j-(A.width B j-A.charge m v j))
def fee₁(B m v:ℕ):=
 ∑j∈range (A.orders m v),(A.width B j-A.charge m v j)*A.power m v j
theorem nuL(B C D h m v:ℕ):
  A.aav B C D h m v≤A.fee₀ B m v*(C+1)+A.fee₁ B m v*e:=by
 unfold aav fee₀ fee₁
 rw[sum_mul,sum_mul,←sum_add_distrib,←Fin.sum_univ_eq_sum_range]
 exact sum_le_sum fun j _=>nuS (A.width B j) (C+1)
  (A.charge m v j) (A.power m v j) e
theorem nvE(A:nrT 2 1 e)(C D h:ℕ):
  A.aav 23 C D h 13 5 ≤
   65*(C+1)+50*e+(if A.slope≠true then 121*(C+1)+5*e else 0):=by
 refine(A.nuL ..).trans ?_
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
end nrT
end
end avX
/- QuartzBudget -/
section
namespace avX
variable{e:ℕ}
theorem nu1(C D h:ℕ):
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
theorem ati(e f:ℕ)(hf:f≤262144):
  262144*(65*(21*e+2922*e/1000+1)+50*e)+f*(121*(21*e+2922*e/1000+1)+5*e)+(21*e+2922*e/1000+1)*(136659*276) <
   (21*e+2922*e/1000+1)*(24*(178276*13+f*5)):=by
 have hn:=Nat.mul_le_mul_right e hf
 have hm:=Nat.mul_le_mul_right (2922*e/1000) hf
 have hb:2922*e≤(2922*e/1000)*1000+999:=by omega
 linarith only[hn,hf,hm,hb,Nat.zero_le e]
theorem budget(A:I→nrT 2 1 e):
  ∑i,(A i).aav 23 (21*e+2922*e/1000) 136659 (178276*13+residue A*5) 13 5 <
   finrank L (Series 23 (21*e+2922*e/1000) 136659 (178276*13+residue A*5)):=by
 have hw:residue A≤262144:=by
  unfold residue
  exact(card_filter_le _ _).trans (by rw[card_univ,IRSProfile.card_index])
 refine lt_of_le_of_lt (sum_le_sum fun i _=>nrT.nvE (A i) _ _ _) ?_
 rw[sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,sum_const,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((ati e (residue A) hw).trans_le (nu1 ..))
def anchor(i:I):=algebraMap K L (P1.node i)
def symbol(r:I→K)(i:I):=algebraMap K L (r i)
theorem nuA:Function.Injective anchor:=
 (algebraMap K L).injective.comp P1.node.injective
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem nvu{s q:ℕ}{A:I→nrT s q e}
  (hx:∀i,(A i).x=anchor i)(hy:∀i,(A i).y=symbol r i)(f:Polynomial K):
  score A (a7X f)=(marks r f).card:=by
 apply congrArg Finset.card
 ext i
 simp only[mem_filter,marks,mem_univ,true_and,hx,hy,anchor,symbol,a7X,
  Polynomial.eval_map_apply,(algebraMap K L).injective.eq_iff]
end avX
open avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{e:ℕ}
theorem Input.nvA(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→nrT 2 1 e)(hx:∀i,(A i).x=anchor i)(hy:∀i,(A i).y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (a7X (g z)) (algebraMap K L z)):
  Γ.card≤4708*e+23:=by
 have hinj:Function.Injective (fun i=>(A i).x):=by
  exact(fun i j hij=>nuA ((hx i).symm.trans (hij.trans (hx j))))
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=nu7 A hinj 23 (21*e+2922*e/1000) 136659 13 5 178276 (budget A)
 have he:∀z∈Γ,eval (Curve.m6G g z) H=0:=by
  intro z hz
  apply hh g z _ _ (hw z hz)
  · exact Polynomial.natDegree_map_le.trans (h.nuT (hΓ hz))
  · rw[nvu hx hy]
    exact h.akt z (hΓ hz)
 have:=h.m6J hΓ hn h₁ h₂ h₀ h₃ Dp Dp he
 omega
end
namespace avX
/- QuartzChooseSix -/
section
namespace Six
variable{e:ℕ}{κ:Type}
def anJ(f:κ→ Polynomial L)(a:κ→ L)(x y:L)(e:ℕ):Prop:=
 ∃A:nrT 2 2 e,A.x=x∧A.y=y∧ ∀z,A.covers (f z) (a z)
variable{f:κ→ Polynomial L}{a:κ→ L}{x y:L}
theorem nvh{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x=y→form P ((f z).derivative.eval x) (a z)=0):
  anJ f a x y e:=by
 refine⟨⟨x,y,true,poly P,nvm hn,(nvk P).1,(nvk P).2⟩,rfl,rfl,?_⟩
 intro z hz
 change eval ![(f z).derivative.eval x,a z] (poly P)=0
 rw[nvl]
 exact hh z hz
theorem nvi{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x≠y→form P ((f z).eval x) (a z)=0):
  anJ f a x y e:=by
 refine⟨⟨x,y,false,poly P,nvm hn,(nvk P).1,(nvk P).2⟩,rfl,rfl,?_⟩
 intro z hz
 change eval ![(f z).eval x,a z] (poly P)=0
 rw[nvl]
 exact hh z hz
theorem nuy{Q:nux e→ Polynomial L}
  (hn:∃i,(Q i).eval x≠0)
  (hq:∀z,nvD Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0):
  anJ f a x y e:=by
 by_contra hall
 have h₀:(![sp Q x 0,sp Q x 3,0]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (nvh hn' fun z hz=>hit₀ hz (hq z))
 have ha:sp Q x 0=0:=congrFun h₀ 0
 have hd:sp Q x 3=0:=congrFun h₀ 1
 have h₁:(![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (nvh hn' fun z hz=>hit₁ hz hd (hq z))
 have hr:sp Q x 4=0:=congrFun h₁ 2
 have h₂:(![sp Q x 1-y•sp Q x 2+y^2•sp Q x 5,
   sp Q x 2-(2*y)•sp Q x 5,sp Q x 5]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (nvi hn' fun z hz=>miss₀ hz ha hd hr (hq z))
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
theorem nuz{P:nux e→a6N}(hn:P≠0)
  (hp:∀z,nvD P (algebraMap (Polynomial L) a6N (f z))
   (algebraMap (Polynomial L) a6N (f z).derivative) (RatFunc.C (a z))=0)
  (x y:L):anJ f a x y e:=by
 obtain⟨Q,hu,hw⟩:=nvn x y f a P hn hp
 exact nuy hu hw
end Six
end
/- QuartzExtra -/
section
variable{B C D h m v e s r:ℕ}
variable{ι:Type} [Fintype ι]
variable{T W:Type} [AddCommGroup T][AddCommGroup W][Module L T][Module L W]
 [Module.Finite L T][Module.Finite L W]
namespace Clause
theorem nvx(C:ι→ Clause T)(P:T →ₗ[L] W)
  (hc:(∑i,(C i).cost)+finrank L W<finrank L T):
  ∃a:T,a≠0∧P a=0∧ ∀i,(C i).factor∣(C i).lhs a:=by
 let E:=P.comp (LinearMap.fst L T ((i:ι)→(C i).source))
 let M:=(combine C).prod E
 have hd:finrank L (((i:ι)→(C i).target)×W) <
   finrank L (T×((i:ι)→(C i).source)):=by
  rw[finrank_prod,finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
  simp only[target,source,nrl]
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
theorem nuN(A:ι→nrT s r e)(m v:ℕ)(P:Series B C D h →ₗ[L] W)
  (hd:(∑i,(A i).aav B C D h m v)+finrank L W<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧P Q=0∧ ∀i,(A i).satisfies m v Q:=by
 let R:(Σ i:ι,Fin ((A i).orders m v))→ Clause (Series B C D h):=
  fun p=>(A p.1).nr4 B C D h m v p.2
 have ht:(∑p,(R p).cost)+finrank L W<finrank L (Series B C D h):=by
  rw[Fintype.sum_sigma]
  exact hd
 obtain⟨Q,hQ,hP,hr⟩:=Clause.nvx R P ht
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
theorem nvt{p q:Polynomial L}{hq:q≠0}(h:remainder q hq p=0):q∣p:=
 EuclideanDomain.mod_eq_zero.mp (congrArg Subtype.val h)
end
/- QuartzPole -/
section
abbrev nl3:=Polynomial (Polynomial L)
abbrev anV(P:nl3) (z:L):=P.eval (Polynomial.C z)
structure boo(w:ℕ) where
 divisor:Polynomial L
 nz:divisor≠0
 F:nl3
 G:nl3
 nvy:F.natDegree≤w
 nvz:G.natDegree≤w
namespace boo
variable{B C D h w:ℕ}(A:boo w)
def term(i:Ix B C)(j:ℕ):nl3:=
 if j≤(i.1:ℕ) then
  Polynomial.X^(i.2:ℕ)*A.F^(B-(i.1:ℕ))*(-A.G)^((i.1:ℕ)-j) *
   ((i.1:ℕ).choose j:nl3)
 else 0
theorem nui(i:Ix B C)(j:ℕ):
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
     exact Nat.mul_le_mul_left _ A.nvy
   · rw[Polynomial.natDegree_pow,Polynomial.natDegree_neg]
     exact Nat.mul_le_mul_left _ A.nvz
 · simp
def trans(Q:Series B C D h)(j:ℕ):nl3:=
 ∑i,Polynomial.C (Q i).val*A.term i j
theorem nvB(Q:Series B C D h)(j:ℕ):
  (A.trans Q j).natDegree≤C+(B-j)*w:=
 Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _=>
  (Polynomial.natDegree_C_mul_le ..).trans (A.nui i j)
def akm(B C D h j k:ℕ):Series B C D h →ₗ[L] Polynomial L where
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
  (remainder _ (pow_ne_zero _ A.nz)).comp (A.akm B C D h j k)
theorem trans_dvd{Q:Series B C D h}(hq:A.project B C D h Q=0)
  (z:L)(j:ℕ)(hj:j<B+1):A.divisor^(B-j)∣anV (A.trans Q j) z:=by
 rw[anV,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (A.nvB Q j))]
 refine Finset.dvd_sum fun k hk=>dvd_mul_of_dvd_left ?_ _
 exact nvt (hq:=pow_ne_zero _ A.nz)
  (congrFun (congrFun hq ⟨j,hj⟩) ⟨k,mem_range.mp hk⟩)
def size(B C w n:ℕ):= ∑j∈range (B+1),(C+(B-j)*w+1)*((B-j)*n)
theorem nvo(B C:ℕ):finrank L (A.output B C)=size B C w A.divisor.natDegree:=by
 unfold output size
 rw[finrank_pi_fintype,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun j _=> ?_
 rw[finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
  LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv L _),finrank_pi,Fintype.card_fin,
  Polynomial.natDegree_pow]
end boo
end
/- QuartzRestore -/
section
namespace boo
variable{B C D h w:ℕ}(A:boo w)
def value(f:Polynomial L)(z:L):=anV A.F z*f+anV A.G z
theorem term_sum(i:Ix B C)(z:L)(f:Polynomial L):
  (∑j∈range (B+1),anV (A.term i j) z*(A.value f z)^j) =
   (anV A.F z)^B*f^(i.1:ℕ)*(Polynomial.C z)^(i.2:ℕ):=by
 have hs:=(show range ((i.1:ℕ)+1)⊆range (B+1) from
  range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.1.isLt)))
 rw[←sum_subset hs (by
  intro j hj hji
  have ht:¬j≤(i.1:ℕ):=fun h=>hji (mem_range.mpr (Nat.lt_succ_of_le h))
  rw[term,ite_eq_right ht,anV,Polynomial.eval_zero,zero_mul])]
 let pointValue:=A.value f z
 have hk:pointValue + -anV A.G z=anV A.F z*f:=add_neg_cancel_right ..
 calc
  _=Polynomial.C z^(i.2:ℕ)*(anV A.F z)^(B-(i.1:ℕ)) *
    (pointValue + -anV A.G z)^(i.1:ℕ):=by
   rw[add_pow,mul_sum]
   refine sum_congr rfl fun j hj=> ?_
   rw[term,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
   simp only[anV,Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_natCast]
   unfold pointValue
   ring
  _=_:=by
   rw[hk,mul_pow]
   calc
    _=(anV A.F z)^(B-(i.1:ℕ))*(anV A.F z)^(i.1:ℕ) *
       f^(i.1:ℕ)*(Polynomial.C z)^(i.2:ℕ):=by ring
    _=_:=by rw[←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.1.isLt)]
theorem nvC(Q:Series B C D h)(z:L)(f:Polynomial L):
  (∑j∈range (B+1),anV (A.trans Q j) z*(A.value f z)^j) =
   (anV A.F z)^B*read Q f z:=by
 simp only[trans,anV,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,sum_mul]
 rw[sum_comm,read,mul_sum]
 refine sum_congr rfl fun i _=> ?_
 simp only[mul_assoc,←mul_sum]
 have ht:=A.term_sum i z f
 unfold anV at ht
 rw[ht]
 ring
def fEu(f:Polynomial L)(z:L):Prop:=
 IsCoprime A.divisor (anV A.F z)∧A.divisor∣A.value f z
theorem nvp{Q:Series B C D h}(hq:A.project B C D h Q=0)
  {z:L}{f:Polynomial L}(hw:A.fEu f z):A.divisor^B∣read Q f z:=by
 apply hw.1.pow.dvd_of_dvd_mul_left (y:=(anV A.F z)^B)
 rw[←A.nvC]
 refine Finset.dvd_sum fun j hj=> ?_
 have he:=mul_dvd_mul (A.trans_dvd hq z j (mem_range.mp hj)) (pow_dvd_pow_of_dvd hw.2 j)
 rwa[←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at he
end boo
end
end avX
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzDuo -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
section
variable{B C D h m v e s r w₁ w₂:ℕ}
variable{ι:Type} [Fintype ι]
def azp(P:boo w₁)(A:ι→nrT s r e):Prop:=
 ∀i,P.divisor.eval (A i).x≠0
theorem nvI{P:boo w₁}{A:ι→nrT s r e}(hp:azp P A)
  (j:ι→ℕ):
  IsCoprime (P.divisor^B)
   (∏i,(Polynomial.X-Polynomial.C (A i).x)^(j i)):=by
 refine IsCoprime.prod_right fun i _=>IsCoprime.pow ?_
 apply IsCoprime.symm
 exact(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  (fun hh=>hp i (Polynomial.dvd_iff_isRoot.mp hh))
theorem nv4{Q:Series B C D h}{P:boo w₁}{R:boo w₂}
  (A:ι→nrT s r e)(ha:Function.Injective fun i=>(A i).x)
  (hp:azp P A)(hr:azp R A)(hpr:IsCoprime P.divisor R.divisor)
  (f:Polynomial L)(z:L)(hf:f.natDegree≤D)
  (hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m v Q)
  (hw₁:P.fEu f z)(hw₂:R.fEu f z)
  (hx:P.project B C D h Q=0)(hy:R.project B C D h Q=0)
  (hc:h≤B*P.divisor.natDegree+B*R.divisor.natDegree + ∑i,(A i).adO m v f):
  read Q f z=0:=by
 let j (i:ι):=(A i).adO m v f
 let b (i:ι):=(Polynomial.X-Polynomial.C (A i).x)^j i
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i k hik=>
   (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i=>nrT.acv (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).adO m v f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have h₀:P.divisor^B*R.divisor^B∣read Q f z:=
  hpr.pow.mul_dvd (P.nvp hx hw₁) (R.nvp hy hw₂)
 have h₁:=((nvI (B:=B) hp j).mul_left
  (nvI (B:=B) hr j)).mul_dvd h₀ hd
 by_contra hn
 have hb: ∏i,b i≠0:=ne_zero_of_dvd_ne_zero hn hd
 have h₂:=Polynomial.natDegree_le_of_dvd h₁ hn
 change (P.divisor^B*R.divisor^B * ∏i,b i).natDegree≤_ at h₂
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
  Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
 exact(hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (aKZ Q z hf))
theorem nvS(P:boo w₁)(R:boo w₂)
  (A:ι→nrT s r e)(ha:Function.Injective fun i=>(A i).x)
  (hp:azp P A)(hr:azp R A)(hpr:IsCoprime P.divisor R.divisor)
  (B C D m v a h:ℕ)
  (hh:h≤B*P.divisor.natDegree+B*R.divisor.natDegree+(a*m+residue A*v))
  (hd:(∑i,(A i).aav B C D h m v) +
   (boo.size B C w₁ P.divisor.natDegree+boo.size B C w₂ R.divisor.natDegree) <
   finrank L (Series B C D h)):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:a5j) (z:K),
    let f:=a7X (g z)
    let l:=algebraMap K L z
    f.natDegree≤D→a≤ score A f→(∀i,(A i).covers f l) →
    P.fEu f l→R.fEu f l→eval (Curve.m6G g z) H=0:=by
 let M:=(P.project B C D h).prod (R.project B C D h)
 rw[←P.nvo,←R.nvo,←finrank_prod] at hd
 obtain⟨Q,hQ,hM,hs⟩:=nuN A m v M hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=nqX Q
 refine⟨law Q,nq0 hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f l hf hh' hw hw₁ hw₂
 rw[nqY,nv4 A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
  (congrArg Prod.snd hM),map_zero]
 rw[nuR]
 exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end
/- QuartzPost -/
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def lift:Polynomial K →+* Polynomial L:=Polynomial.mapRingHom (algebraMap K L)
theorem nvT(z:K):lift (Polynomial.C z)=Polynomial.C (algebraMap K L z):=
 Polynomial.map_C ..
theorem lift_inj:Function.Injective lift:=Polynomial.map_injective _ (algebraMap K L).injective
theorem nvV(U:Polynomial K):(lift U).natDegree=U.natDegree:=
 Polynomial.natDegree_map _
theorem nvU{U:Polynomial K}(hu:dNv U)(i:I):
  (lift U).eval (anchor i)≠0:=by
 change (U.map (algebraMap K L)).eval (algebraMap K L (P1.node i))≠0
 rw[Polynomial.eval_map_apply]
 exact(map_ne_zero_iff _ (algebraMap K L).injective).mpr (hu i)
def post(m:ℕ)(φ:Polynomial K →+* Polynomial L)(B V:Polynomial K)
  (F:a5j)(w:K)(hn:φ B≠0):boo m where
 divisor:=φ B
 nz:=hn
 F:=Polynomial.C (φ (F 0))+Polynomial.C (φ (F 1-F 0))*Polynomial.X^m
 G:=(Polynomial.X^m-Polynomial.C (φ (Polynomial.C w)))*Polynomial.C (φ V)
 nvy:=by
  refine(Polynomial.natDegree_add_le ..).trans (max_le (by simp)
   ((Polynomial.natDegree_C_mul_le ..).trans ?_))
  exact(Polynomial.natDegree_X_pow _).le
 nvz:=by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw[Polynomial.natDegree_C,add_zero]
  exact(Polynomial.natDegree_sub_le ..).trans
   (max_le (Polynomial.natDegree_X_pow _).le (by simp))
theorem mGj(h:Input r g t B V F a w)(m:ℕ)(φ:Polynomial K →+* Polynomial L)
  (hn:φ B≠0){z:K}(hz:z∈t)
  (hs:φ (Polynomial.C z)=Polynomial.C ((algebraMap K L z)^m))
  (hf:φ (g z)=a7X (g z)):
  (post m φ B V F w hn).fEu (a7X (g z)) (algebraMap K L z):=by
 let P:=post m φ B V F w hn
 have h₀:anV P.F (algebraMap K L z)=φ (F z):=by
  rw[h.affine z,map_add,map_mul,hs,map_pow]
  simp only[P,post,anV,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
   Polynomial.eval_X,Polynomial.eval_C]
  rw[mul_comm]
 have h₁:anV P.G (algebraMap K L z)=φ (Polynomial.C (z-w)*V):=by
  rw[map_mul,map_sub,map_sub,hs,map_pow]
  simp only[P,post,anV,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
   Polynomial.eval_X,Polynomial.eval_C]
 change IsCoprime (φ B) (anV P.F (algebraMap K L z)) ∧
  φ B∣anV P.F (algebraMap K L z)*a7X (g z)+anV P.G (algebraMap K L z)
 rw[h₀,h₁,←hf,add_comm,←map_mul,←map_add]
 exact⟨(h.clean z hz).map φ,map_dvd φ (h.residue z hz)⟩
theorem nv2(h:Input r g t B V F a w):
  ∃(P:boo 1) (R:boo p),P.divisor.natDegree=B.natDegree ∧
   R.divisor.natDegree=B.natDegree∧IsCoprime P.divisor R.divisor ∧
   (∀i,P.divisor.eval (anchor i)≠0)∧(∀i,R.divisor.eval (anchor i)≠0) ∧
   ∀z∈t,P.fEu (a7X (g z)) (algebraMap K L z) ∧
    R.fEu (a7X (g z)) (algebraMap K L z):=by
 have hn:lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have hn':aNz B≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr h.nonzero
 have hn₂:(lift.comp aNz) B≠0:=(map_ne_zero_iff _ lift_inj).mpr hn'
 have ht:dNv (aNz B):=by
  intro i
  rw[dNP]
  exact(map_ne_zero_iff _ σ.injective).mpr (h.agI i)
 refine⟨post 1 lift B V F w hn,post p (lift.comp aNz) B V F w hn₂,nvV B,
  (nvV _).trans (aNB _),h.sep.map lift,nvU h.agI,nvU ht,?_⟩
 intro z hz
 refine⟨mGj h _ _ _ hz (by rw[nvT,pow_one]) rfl,
  mGj h _ _ _ hz ?_ ?_⟩
 · have ht':aNz (Polynomial.C z)=Polynomial.C (σ z):=Polynomial.map_C ..
   rw[RingHom.comp_apply,ht',nvT]
   change Polynomial.C (algebraMap K L (z^p))=_
   rw[map_pow]
 · rw[RingHom.comp_apply,h.fixed z hz]
   rfl
end
section
variable{B C D h m v e:ℕ}
/- QuartzDuplex -/
section
structure rVL(e:ℕ) where
 base:nrT 2 2 e
 pair:nqq
 nz:pair.coeff 0≠0
 band:aB3 0 3 (2*e) pair
namespace rVL
variable(A:rVL e)
def covers(f:Polynomial L)(z:L):Prop:=
 A.base.covers f z∧(A.base.slope=false→f.eval A.base.x≠A.base.y →
  Polynomial.X^2∣nsJ (Polynomial.taylor A.base.x f) z A.pair)
def charge(m v j:ℕ):=if A.base.slope then 2*(m-j)
 else m+v-j+2*((v-j)%2)+3*((v-j)/2)
def block(m v j:ℕ):nqq:=
 if A.base.slope then Polynomial.C (A.base.G^(m-j))
 else Polynomial.C (offset A.base.y)^(m+v-j) *
  Polynomial.C A.base.G^((v-j)%2)*A.pair^((v-j)/2)
theorem mA0(m v j:ℕ):(A.block m v j).coeff 0≠0:=by
 unfold block
 split
 · rw[Polynomial.coeff_C_zero];exact pow_ne_zero _ A.base.nz
 · simp only[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C]
   have hb:A.pair.eval 0≠0:=by rw[←Polynomial.coeff_zero_eq_eval_zero];exact A.nz
   exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (nsH A.base.y))
    (pow_ne_zero _ A.base.nz)) (pow_ne_zero _ hb)
theorem rVN(m v j:ℕ):
  aB3 0 (A.charge m v j) (A.base.power m v j*e) (A.block m v j):=by
 have hd:=A.base.dx
 unfold charge block nrT.power
 split
 · rename_i ht
   rw[ite_eq_left ht] at hd
   exact aB3.C ((degreeOf_pow_le ..).trans
    ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _)))
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.base.dz))
 · rename_i ht
   rw[ite_eq_right ht] at hd
   have hb:=(((aB3.C (s:=0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
    (m+v-j)).mul ((aB3.C hd A.base.dz).pow ((v-j)%2))).mul (A.band.pow ((v-j)/2))
   refine hb.mono (by omega) ?_
   have he:=Nat.mod_add_div (v-j) 2
   rw[zero_mul,zero_add,Nat.mul_comm 2 e,Nat.mul_assoc, ←Nat.left_distrib,he,Nat.mul_comm]
def nr4(B C D h m v j:ℕ):Clause (Series B C D h) where
 width:=A.base.width B j
 height:=C+1
 kcB:=A.base.width B j-A.charge m v j
 rows:=C+1-A.base.power m v j*e
 factor:=(A.block m v j).coeff 0
 ne:=A.mA0 m v j
 horizontal:=by have:=(A.rVN m v j 0).1;omega
 vertical:=by have:=(A.rVN m v j 0).2;omega
 lhs:=row A.base.x A.base.base j
 shape:=(A.base.nr4 B C D h m v j).shape
def aav(B C D h m v:ℕ):=
 ∑j:Fin (A.base.orders m v),(A.nr4 B C D h m v j).cost
end rVL
end
/- QuartzTranslated -/
section
namespace rVM
open Six (nux sp spD nuP nuQ nvD hit₀ hit₁ nvn)
variable{b:ℕ}
def aHm(P:Mat b e)(y:L):Row:=
 ∑ij:Fin (b+1)×Fin (e+1),
  MvPolynomial.C (P ij.1 ij.2)*offset y^(ij.1:ℕ)*MvPolynomial.X 1^(ij.2:ℕ)
theorem rV1(P:Mat b e)(y:L):
  degreeOf 0 (aHm P y)≤b∧degreeOf 1 (aHm P y)≤e:=by
 have ht (j:Fin 2) (i:Fin (b+1)) (k:Fin (e+1)):
   degreeOf j (MvPolynomial.C (P i k)*offset y^(i:ℕ)*MvPolynomial.X 1^(k:ℕ)) ≤
    (i:ℕ)*degreeOf j (offset y)+(k:ℕ)*degreeOf j (MvPolynomial.X 1:Row):=by
  refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
  refine(degreeOf_mul_le ..).trans ?_
  rw[degreeOf_C,zero_add]
  exact degreeOf_pow_le ..
 constructor
 · refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
   rintro ⟨i,k⟩ _
   refine(ht 0 i k).trans ?_
   rw[degreeOf_X_of_ne Dp,mul_zero,add_zero]
   exact(Nat.mul_le_mul_left _ (offset_deg₀ y)).trans
    (by rw[mul_one];exact Nat.le_of_lt_succ i.isLt)
 · refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
   rintro ⟨i,k⟩ _
   refine(ht 1 i k).trans ?_
   rw[Nat.eq_zero_of_le_zero (offset_deg₁ y),mul_zero,zero_add,degreeOf_X_self,mul_one]
   exact Nat.le_of_lt_succ k.isLt
theorem rV4{P:Mat b e}(hp:P≠0)(y:L):aHm P y≠0:=by
 let T:Row →ₐ[L] Row:=bind₁ ![MvPolynomial.X 0+MvPolynomial.C y,MvPolynomial.X 1]
 have he:T (aHm P y)=poly P:=by
  have ho:T (offset y)=MvPolynomial.X 0:=by
   simp[T,offset]
  have hx:T (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[T]
  have hc (a:L):T (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
  rw[aHm,poly,map_sum]
  refine sum_congr rfl fun ij _=> ?_
  rw[map_mul,map_mul,hc,map_pow,ho,map_pow,hx,C_mul_X_pow_eq_monomial,
   X_pow_eq_monomial,monomial_mul_monomial,mul_one]
  have eq:Finsupp.single (0:Fin 2) (ij.1:ℕ)+Finsupp.single 1 (ij.2:ℕ) =
    powers ((ij.1:ℕ),(ij.2:ℕ)):=by
   ext i
   fin_cases i<;>simp
  rw[eq]
 intro hz
 rw[hz,map_zero] at he
 exact nvm hp he.symm
theorem rV3(P:Mat b e)(y z:L)(u:Polynomial L):
  d3F u z (aHm P y)= ∑i:Fin (b+1),
   Polynomial.C (atZ (P i) z)*(u-Polynomial.C y)^(i:ℕ):=by
 have ho:d3F u z (offset y)=u-Polynomial.C y:=by
  rw[offset,map_sub,d3F,eval₂Hom_X',eval₂Hom_C]
  rfl
 have hx:d3F u z (MvPolynomial.X 1)=Polynomial.C z:=by
  rw[d3F,eval₂Hom_X']
  rfl
 have hc (a:L):d3F u z (MvPolynomial.C a)=Polynomial.C a:=eval₂Hom_C ..
 rw[aHm,map_sum,Fintype.sum_prod_type]
 refine sum_congr rfl fun i _=> ?_
 rw[atZ,map_sum,sum_mul]
 refine sum_congr rfl fun j _=> ?_
 rw[map_mul,map_mul,hc,map_pow,ho,map_pow,hx,map_mul,map_pow,mul_right_comm]
theorem rV2(P:Mat b e)(y z u:L):
  eval ![u,z] (aHm P y)=form P (u-y) z:=by
 rw[aHm,map_sum,Fintype.sum_prod_type,form]
 refine sum_congr rfl fun i _=> ?_
 rw[atZ,sum_mul]
 refine sum_congr rfl fun j _=> ?_
 simp only[map_mul,map_pow,offset,map_sub,eval_X,eval_C]
 exact mul_right_comm _ _ _
end rVM
end
end
/- QuartzLocalSixPair -/
section
namespace rVM
open Six (nux sp spD nuP nuQ nvD hit₀ hit₁ nvn)
variable{e:ℕ}
variable{Q:nux e→ Polynomial L}{f:Polynomial L}{x y z:L}
def core(Q:nux e→ Polynomial L)(x z u:L):L:=
 atZ (sp Q x 1) z+atZ (sp Q x 2) z*u+atZ (sp Q x 5) z*u^2
def rV0(Q:nux e→ Polynomial L)(x z u:L):L:=
 atZ (sp Q x 2) z+2*atZ (sp Q x 5) z*u
def aaE(Q:nux e→ Polynomial L)(x z u:L):L:=
 atZ (spD Q x 1) z+atZ (spD Q x 2) z*u+atZ (spD Q x 5) z*u^2
def incl(Q:nux e→ Polynomial L)(x z u:L):L:=
 atZ (spD Q x 3) z+atZ (spD Q x 4) z*u
theorem miss₀(hh:f.eval x≠y)(ha:sp Q x 0=0)(hd:sp Q x 3=0)
  (hr:sp Q x 4=0)
  (he:nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  core Q x z (f.eval x-y)=0:=by
 have hv:(nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 simp only[nvD,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,nuP,ha,hd,hr,nuC,zero_mul,zero_add,add_zero] at hv
 apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
 rw[mul_zero]
 unfold core
 linear_combination hv
theorem miss₁(hh:f.eval x≠y)(ha:sp Q x 0=0)(hd:sp Q x 3=0)
  (hr:sp Q x 4=0)(ha':spD Q x 0=0)
  (he:nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  (incl Q x z (f.eval x-y)+(f.eval x-y)*rV0 Q x z (f.eval x-y)) *
   f.derivative.eval x+(f.eval x-y)*aaE Q x z (f.eval x-y)=0:=by
 have h₀:=miss₀ hh ha hd hr he
 have h₁:(nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x=0:=by
  rw[he,map_zero,Polynomial.eval_zero]
 simp only[nvD,
  show ∀a:Polynomial L,a^3=a^2*a from fun a=>pow_succ a 2,pow_two,map_add,
  Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,sub_zero,mul_zero,
  zero_mul,add_zero,zero_add,nuQ,nuP,ha',hd,hr,nuC] at h₁
 unfold core at h₀
 unfold incl rV0 aaE
 linear_combination h₁-f.derivative.eval x*h₀
end rVM
end
section
variable{B C D h m v e:ℕ}
namespace rVM
open Six (nux sp spD nuP nuQ nvD hit₀ hit₁ nvn)
variable(Q:nux e→ Polynomial L)(x y z:L)
/- QuartzDim -/
section
def residual:Mat 2 e:= ![sp Q x 1,sp Q x 2,sp Q x 5]
def reduced:Mat 1 e:= ![sp Q x 2,sp Q x 5]
def trim:Mat 1 e:= ![0-(2:L)•sp Q x 1,0-sp Q x 2]
def direction:Mat 1 e:= ![spD Q x 3-(2:L)•sp Q x 1,spD Q x 4-sp Q x 2]
def increment:Mat 2 e:= ![spD Q x 1,spD Q x 2,spD Q x 5]
theorem rVW(u:L):form (residual Q x) u z=core Q x z u:=
 nu4 _ _ _ u z
theorem rVU(u:L):form (increment Q x) u z=aaE Q x z u:=
 nu4 _ _ _ u z
theorem rVO(u:L):
  form (direction Q x) u z=incl Q x z u+u*rV0 Q x z u-2*core Q x z u:=by
 rw[direction,nu3,nuB,nuB,lG0]
 unfold incl rV0 core
 ring
theorem rV5(u:L):
  form (trim Q x) u z=u*rV0 Q x z u-2*core Q x z u:=by
 rw[trim,nu3,nuB,nuB,nuC,lG0]
 unfold rV0 core
 ring
theorem rVP(hne:sp Q x 1≠0)(he:sp Q x 1+spD Q x 3=0):
  direction Q x≠0:=by
 have hc:(3:L)≠0:=by
  change ((3:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 intro hz
 have hh:spD Q x 3-(2:L)•sp Q x 1=0:=congrFun hz 0
 apply hne
 funext i
 have h₀:sp Q x 1 i+spD Q x 3 i=0:=congrFun he i
 have h₁:spD Q x 3 i-2*sp Q x 1 i=0:=congrFun hh i
 exact(mul_eq_zero.mp (show(3:L)*sp Q x 1 i=0 by linear_combination h₀-h₁)).resolve_left hc
theorem aNP(u:Polynomial L):
  (d3F u z (aHm (residual Q x) y)).derivative.eval 0 =
   u.derivative.eval 0*rV0 Q x z (u.eval 0-y):=by
 rw[rV3,Fin.sum_univ_three]
 change (Polynomial.C (atZ (sp Q x 1) z)*(u-Polynomial.C y)^0 +
  Polynomial.C (atZ (sp Q x 2) z)*(u-Polynomial.C y)^1 +
  Polynomial.C (atZ (sp Q x 5) z)*(u-Polynomial.C y)^2).derivative.eval 0=_
 simp only[pow_zero,pow_one,pow_two,mul_one,map_add,Polynomial.derivative_mul,
  map_sub,Polynomial.derivative_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_C,sub_zero,mul_zero,zero_mul,add_zero,zero_add]
 unfold rV0
 ring
end
/- QuartzRemainder -/
section
def second:nqq:=
 Polynomial.C (aHm (direction Q x) y*aHm (residual Q x) y)
 + Polynomial.X*Polynomial.C (aHm (increment Q x) y*aHm (trim Q x) y)
theorem rVX:aB3 0 3 (2*e) (second Q x y):=by
 have h₁:=rV1 (direction Q x) y
 have h₂:=rV1 (residual Q x) y
 have h₃:=rV1 (increment Q x) y
 have h₄:=rV1 (trim Q x) y
 have hx:aB3 0 0 0 Polynomial.X:=by
  intro j
  rw[Polynomial.coeff_X]
  split<;>simp
 have hh (R S:Row) (a b:ℕ) (hr:degreeOf 0 R≤a∧degreeOf 1 R≤e)
   (hs:degreeOf 0 S≤b∧degreeOf 1 S≤e)(hab:a+b=3):
   aB3 0 3 (2*e) (Polynomial.C (R*S)):=
  aB3.C ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.1 hs.1).trans_eq hab))
   ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.2 hs.2).trans_eq (two_mul e).symm))
 exact(hh _ _ _ _ h₁ h₂ rfl).add ((hx.mul (hh _ _ _ _ h₃ h₄ rfl)).mono
  (by omega) (by omega))
theorem hNE(hne:sp Q x 1≠0)(he:sp Q x 1+spD Q x 3=0):
  (second Q x y).coeff 0≠0:=by
 have hr:residual Q x≠0:=fun hz=>hne (congrFun hz 0)
 rw[second,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero]
 exact mul_ne_zero (rV4 (rVP Q x hne he) y) (rV4 hr y)
theorem rVQ{p:Polynomial L}(h₀:p.eval 0=0)
  (h₁:p.derivative.eval 0=0):Polynomial.X^2∣p:=by
 rw[Polynomial.X_pow_dvd_iff]
 intro j hj
 interval_cases j
 · exact(Polynomial.coeff_zero_eq_eval_zero _).trans h₀
 · simpa using (Polynomial.taylor_coeff_one 0 p).trans h₁
theorem rVY(u:Polynomial L)
  (hc:core Q x z (u.eval 0-y)=0)
  (hd:(incl Q x z (u.eval 0-y)+(u.eval 0-y)*rV0 Q x z (u.eval 0-y)) *
   u.derivative.eval 0+(u.eval 0-y)*aaE Q x z (u.eval 0-y)=0):
  Polynomial.X^2∣nsJ u z (second Q x y):=by
 rw[second,map_add,map_mul (nsJ u z),nsL,nsK,nsK,map_mul (d3F u z),map_mul (d3F u z)]
 apply rVQ
 · rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
    nsh _ _ (aHm (residual Q x) y),rV2,rVW,hc,
    mul_zero,zero_mul,zero_add]
 · simp only[map_add,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,
    nsh,rV2,rVW,hc,mul_zero,zero_add,aNP,
    rVO,rVU,rV5,sub_zero]
   linear_combination rV0 Q x z (u.eval 0-y)*hd
theorem rVZ{f:Polynomial L}(hh:f.eval x≠y)(ha:sp Q x 0=0)
  (hd:sp Q x 3=0)(hr:sp Q x 4=0)(ha':spD Q x 0=0)
  (he:nvD Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  Polynomial.X^2∣nsJ (Polynomial.taylor x f) z (second Q x y):=by
 apply rVY
 · rw[ns3]
   exact miss₀ hh ha hd hr he
 · have he':(Polynomial.taylor x f).derivative.eval 0=f.derivative.eval x:=by
    rw[←Polynomial.taylor_coeff_one,←Polynomial.taylor_coeff_one]
    simp
   rw[ns3,he']
   exact miss₁ hh ha hd hr ha' he
end
end rVM
end
/- QuartzChooseSixPair -/
section
namespace rVM
open Six (nux sp spD nuP nuQ nvD hit₀ hit₁ nvn)
variable{e:ℕ}{κ:Type}
def anJ(f:κ→ Polynomial L)(a:κ→ L)(x y:L)(e:ℕ):Prop:=
 ∃A:rVL e,A.base.x=x∧A.base.y=y∧ ∀z,A.covers (f z) (a z)
variable{f:κ→ Polynomial L}{a:κ→ L}{x y:L}
theorem nvh{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x=y→form P ((f z).derivative.eval x) (a z)=0):
  anJ f a x y e:=by
 refine⟨⟨⟨x,y,true,poly P,nvm hn,(nvk P).1,(nvk P).2⟩,1,
  by simp,?_⟩,rfl,rfl,?_⟩
 · intro j
   rw[Polynomial.coeff_one]
   split<;>simp
 · intro z
   refine⟨?_,fun he=>by contradiction⟩
   intro hz
   change eval ![(f z).derivative.eval x,a z] (poly P)=0
   rw[nvl]
   exact hh z hz
theorem nvi{P:Mat 1 e}(hn:P≠0)
  (hh:∀z,(f z).eval x≠y→form P ((f z).eval x-y) (a z)=0):
  anJ f a x y e:=by
 let G:=aHm P y
 have hb:aB3 0 1 e (Polynomial.C G):=
  aB3.C (rV1 P y).1 (rV1 P y).2
 have hn':G≠0:=rV4 hn y
 have hd₀:degreeOf 0 G≤2:=(rV1 P y).1.trans Dp
 refine⟨⟨⟨x,y,false,G,hn',hd₀,(rV1 P y).2⟩,(Polynomial.C G)^2,?_,
  (hb.pow 2).mono Dp (by omega)⟩,rfl,rfl,?_⟩
 · rw[←map_pow,Polynomial.coeff_C_zero]
   exact pow_ne_zero _ hn'
 · intro z
   have he (hz:(f z).eval x≠y):eval ![(f z).eval x,a z] G=0:=by
    unfold G
    rw[rV2]
    exact hh z hz
   refine⟨he,?_⟩
   intro _ hz
   change Polynomial.X^2∣nsJ (Polynomial.taylor x (f z)) (a z) ((Polynomial.C G)^2)
   rw[map_pow,nsK]
   exact pow_dvd_pow_of_dvd (nsi (by rw[ns3];exact he hz)) _
theorem nuy{Q:nux e→ Polynomial L}
  (hn:∃i,(Q i).eval x≠0)
  (hq:∀z,nvD Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0):
  anJ f a x y e:=by
 by_contra hall
 have h₀:(![sp Q x 0,sp Q x 3,0]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (nvh hn' fun z hz=>hit₀ hz (hq z))
 have ha:sp Q x 0=0:=congrFun h₀ 0
 have hd:sp Q x 3=0:=congrFun h₀ 1
 have h₁:(![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (nvh hn' fun z hz=>hit₁ hz hd (hq z))
 have hr:sp Q x 4=0:=congrFun h₁ 2
 have ha':spD Q x 0=0:=congrFun h₁ 0
 have hb:sp Q x 1+spD Q x 3=0:=congrFun h₁ 1
 by_cases hne:sp Q x 1=0
 · have hn':reduced Q x≠0:=by
    intro he
    have h₂:sp Q x 2=0:=congrFun he 0
    have h₅:sp Q x 5=0:=congrFun he 1
    obtain⟨⟨i,j⟩,hh⟩:=hn
    apply hh
    fin_cases i
    · exact congrFun ha j
    · exact congrFun hne j
    · exact congrFun h₂ j
    · exact congrFun hd j
    · exact congrFun hr j
    · exact congrFun h₅ j
   apply hall
   apply nvi hn'
   intro z hz
   have h₀:=miss₀ hz ha hd hr (hq z)
   rw[core,hne,nuC] at h₀
   rw[reduced,nu3]
   apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
   rw[mul_zero]
   linear_combination h₀
 · apply hall
   have hn':residual Q x≠0:=fun he=>hne (congrFun he 0)
   refine⟨⟨⟨x,y,false,aHm (residual Q x) y,rV4 hn' y,
    (rV1 _ _).1,(rV1 _ _).2⟩,second Q x y,
    hNE Q x y hne hb,rVX Q x y⟩,rfl,rfl,?_⟩
   intro z
   refine⟨?_,fun _ hz=>rVZ Q x y (a z) hz ha hd hr ha' (hq z)⟩
   intro hz
   change eval ![(f z).eval x,a z] (aHm (residual Q x) y)=0
   rw[rV2,rVW]
   exact miss₀ hz ha hd hr (hq z)
theorem nuz{P:nux e→a6N}(hn:P≠0)
  (hp:∀z,nvD P (algebraMap (Polynomial L) a6N (f z))
   (algebraMap (Polynomial L) a6N (f z).derivative) (RatFunc.C (a z))=0)
  (x y:L):anJ f a x y e:=by
 obtain⟨Q,hu,hw⟩:=nvn x y f a P hn hp
 exact nuy hu hw
end rVM
end
section
variable{B C D h m v e:ℕ}
namespace rVL
/- QuartzMatrix -/
section
variable(A:rVL e)
abbrev steps(m v:ℕ):=Fin (A.base.orders m v)
abbrev column(B C m v:ℕ) (j:ℕ):=
 ↥(fuK (A.base.width B j-A.charge m v j) (C+1-A.base.power m v j*e))
abbrev rVT(B C m v:ℕ):=(j:A.steps m v)→ A.column B C m v j
abbrev slots(B C m v:ℕ):=(j:A.steps m v)→ ↥(fuK (A.base.width B j) (C+1))
def entry(m v j k:ℕ):Row:=
 (Polynomial.X^k*A.block m v k).coeff j
theorem mWA(m v:ℕ){j k:ℕ}(hk:j<k):A.entry m v j k=0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_right (Nat.not_le_of_lt hk)]
theorem rVR(m v j:ℕ):A.entry m v j j≠0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
 exact A.mA0 m v j
theorem rVS(j k:ℕ)(p:A.column B C m v k):
  A.entry m v j k*p.val∈fuK (A.base.width B j) (C+1):=by
 rcases lt_or_ge j k with hh|hh
 · rw[A.mWA _ _ hh,zero_mul]
   exact Submodule.zero_mem _
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left hh]
 have hw:A.base.width B k≤A.base.width B j:=by
  unfold nrT.width
  split<;>omega
 have hb:=A.rVN m v k (j-k)
 exact nrm p.property (by omega) (by omega)
def vector(b:A.rVT B C m v)(j:A.steps m v):Row:=
 ∑k:A.steps m v,A.entry m v j k*(b k).val
theorem rV7(b:A.rVT B C m v)(j:A.steps m v):
  A.vector b j∈fuK (A.base.width B j) (C+1):=
 Submodule.sum_mem _ (fun k _=>A.rVS j k (b k))
theorem rV6(b:A.rVT B C m v)(hb:∀j,A.vector b j=0):b=0:=by
 funext i
 induction i using WellFoundedLT.induction with
 | ind i ih=>
  apply Subtype.ext
  have hz:=hb i
  rw[vector,Finset.sum_eq_single i] at hz
  · exact(mul_eq_zero.mp hz).resolve_left (A.rVR _ _ _)
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h₁|h₁
    · have hz':(b k).val=0:=congrArg Subtype.val (ih k h₁)
      rw[hz',mul_zero]
    · rw[A.mWA _ _ h₁,zero_mul]
  · exact fun hh=>(hh (mem_univ i)).elim
def operator(B C D h m v:ℕ):Series B C D h×A.rVT B C m v →ₗ[L] A.slots B C m v where
 toFun p j:=⟨row A.base.x A.base.base j p.1-A.vector p.2 j,
  Submodule.sub_mem _ ((A.base.nr4 B C D h m v j).shape p.1) (A.rV7 p.2 j)⟩
 map_add' p q:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
   map_add,mul_add,sum_add_distrib]
  abel
 map_smul' a p:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
   map_smul,RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial(b:A.rVT B C m v):nqq:=
 ∑k:A.steps m v,Polynomial.X^(k:ℕ)*A.block m v k*Polynomial.C (b k).val
theorem rVV(b:A.rVT B C m v)(j:A.steps m v):
  (A.polynomial b).coeff j=A.vector b j:=by
 rw[polynomial,Polynomial.finsetSum_coeff]
 simp only[Polynomial.coeff_mul_C,vector,entry]
theorem agE(B C D h m v:ℕ):
  finrank L (A.slots B C m v)≤A.aav B C D h m v+finrank L (A.rVT B C m v):=by
 rw[finrank_pi_fintype,finrank_pi_fintype,aav,←sum_add_distrib]
 simp only[column,nrl,Clause.cost,nr4]
 exact sum_le_sum fun i _=>by omega
end
/- QuartzCombine -/
section
variable{ι:Type} [Fintype ι]{W:Type} [AddCommGroup W][Module L W][Module.Finite L W]
variable(A:ι→ rVL e)
abbrev aAU(B C m v:ℕ):=(i:ι)→(A i).rVT B C m v
abbrev slice(B C m v:ℕ):=(i:ι)→(A i).slots B C m v
def combine(B C D h m v:ℕ):
  Series B C D h×aAU A B C m v →ₗ[L] slice A B C m v:=
 LinearMap.pi fun i=>((A i).operator B C D h m v).comp
  ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies(S:rVL e)(m v:ℕ)(Q:Series B C D h):=
 ∃b:S.rVT B C m v,Polynomial.X^S.base.orders m v ∣
  site S.base.x S.base.base Q-S.polynomial b
theorem choose(m v:ℕ)(P:Series B C D h →ₗ[L] W)
  (hc:(∑i,(A i).aav B C D h m v)+finrank L W<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧P Q=0∧ ∀i,(A i).satisfies m v Q:=by
 let F:=P.comp (LinearMap.fst L _ (aAU A B C m v))
 let M:=(combine A B C D h m v).prod F
 have hd:finrank L (slice A B C m v×W) <
   finrank L (Series B C D h×aAU A B C m v):=by
  rw[finrank_prod,finrank_prod,finrank_pi_fintype]
  conv_rhs=>rhs;rw[finrank_pi_fintype]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
  rw[add_right_comm (∑i,(A i).aav B C D h m v),←sum_add_distrib]
  exact Nat.add_le_add_right (sum_le_sum fun i _=>(A i).agE B C D h m v) _
 obtain⟨⟨Q,b⟩,hab,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) hd)
 have ha:=congrArg Prod.fst (LinearMap.mem_ker.mp hab)
 have he (i:ι) (j:(A i).steps m v):
   row (A i).base.x (A i).base.base j Q=(A i).vector (b i) j:=by
  exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
 refine⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
 · intro hQ
   apply hn
   refine Prod.ext hQ ?_
   funext i
   exact(A i).rV6 (b i) fun j=>by rw[←he,hQ,map_zero]
 · intro i
   refine⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
   intro j hj
   rw[Polynomial.coeff_sub,sub_eq_zero]
   exact(he i ⟨j,hj⟩).trans ((A i).rVV (b i) ⟨j,hj⟩).symm
end
/- QuartzRecover -/
section
variable{A:rVL e}{Q:Series B C D h}{f:Polynomial L}{z:L}
theorem recover(hq:A.satisfies m v Q)(u:Polynomial L)
  (hu:nsJ u z A.base.base=Polynomial.taylor A.base.x f)
  (d:ℕ)(hd:d≤A.base.orders m v)
  (hw:∀k,Polynomial.X^(d-k)∣nsJ u z (A.block m v k)):
  (Polynomial.X-Polynomial.C A.base.x)^d∣read Q f z:=by
 obtain⟨b,hb⟩:=hq
 have ht:=map_dvd (nsJ u z) hb
 rw[map_pow,nsL,map_sub,nsQ Q u f z _ _ hu] at ht
 have ht':Polynomial.X^d∣nsJ u z (A.polynomial b):=by
  rw[polynomial,map_sum]
  refine Finset.dvd_sum fun k _=> ?_
  rw[map_mul,map_mul,map_pow,nsL]
  apply dvd_mul_of_dvd_left
  have hp:=mul_dvd_mul (dvd_refl ((Polynomial.X:Polynomial L)^(k:ℕ))) (hw k)
  rw[←pow_add] at hp
  exact(pow_dvd_pow _ (by omega:d≤(k:ℕ)+(d-(k:ℕ)))).trans hp
 exact a8E ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem nsX(hs:A.base.slope=true)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.base.x=A.base.y):
  (Polynomial.X-Polynomial.C A.base.x)^m∣read Q f z:=by
 obtain⟨u,hu,hv⟩:=ns4 hh
 have hp:nsJ u z A.base.base=Polynomial.taylor A.base.x f:=by
  rw[nrT.base,ite_eq_left hs,nsR]
  exact hu
 have hc:Polynomial.X∣d3F u z A.base.G:=by
  apply nsi
  rw[hv]
  have he:=ht.1
  rw[nrT.covers,ite_eq_left hs] at he
  exact he hh
 refine recover hq u hp m (Nat.le_add_right _ _) ?_
 intro k
 rw[block,ite_eq_left hs,nsK,map_pow]
 exact pow_dvd_pow_of_dvd hc _
theorem ntd(hs:A.base.slope=false)(hq:A.satisfies m v Q)
  (hh:f.eval A.base.x=A.base.y)(z:L):
  (Polynomial.X-Polynomial.C A.base.x)^(m+v)∣read Q f z:=by
 let u:=Polynomial.taylor A.base.x f
 have hp:nsJ u z A.base.base=Polynomial.taylor A.base.x f:=by
  simp only[nrT.base,hs,Bool.false_eq_true,ite_false,nsM,u]
 have hc:Polynomial.X∣d3F u z (offset A.base.y):=by
  apply nsi
  rw[offset,map_sub,eval_X,eval_C]
  change u.eval 0-A.base.y=0
  exact sub_eq_zero.mpr ((ns3 _ _).trans hh)
 refine recover hq u hp (m+v) (by simp[nrT.orders,nrT.extra,hs]) ?_
 intro k
 simp only[block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,nsK]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _) _
theorem nte(hs:A.base.slope=false)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.base.x≠A.base.y):
  (Polynomial.X-Polynomial.C A.base.x)^v∣read Q f z:=by
 let u:=Polynomial.taylor A.base.x f
 have hp:nsJ u z A.base.base=Polynomial.taylor A.base.x f:=by
  simp only[nrT.base,hs,Bool.false_eq_true,ite_false,nsM,u]
 have hc:Polynomial.X∣d3F u z A.base.G:=by
  apply nsi
  rw[show u.eval 0=f.eval A.base.x from ns3 ..]
  have he:=ht.1
  simp only[nrT.covers,hs,Bool.false_eq_true,ite_false] at he
  exact he hh
 refine recover hq u hp v (by simp[nrT.orders,nrT.extra,hs]) ?_
 intro k
 simp only[block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,nsK]
 rw[mul_assoc]
 apply dvd_mul_of_dvd_right
 have hd:=mul_dvd_mul (pow_dvd_pow_of_dvd hc ((v-k)%2))
  (pow_dvd_pow_of_dvd (ht.2 hs hh) ((v-k)/2))
 rw[←pow_mul,←pow_add,Nat.mod_add_div] at hd
 exact hd
theorem acv(ht:A.covers f z)(hq:A.satisfies m v Q):
  (Polynomial.X-Polynomial.C A.base.x)^(A.base.adO m v f)∣read Q f z:=by
 unfold nrT.adO nrT.extra
 cases hs:A.base.slope<;>by_cases hh:f.eval A.base.x=A.base.y
 · simpa only[hh,ite_true,Bool.false_eq_true,ite_false] using ntd hs hq hh z
 · simpa only[hh,ite_false,zero_add,Bool.false_eq_true] using nte hs ht hq hh
 · simpa only[hh,ite_true,add_zero] using nsX hs ht hq hh
 · simp[hh]
end
/- QuartzDouble -/
section
variable{w₁ w₂:ℕ}{ι:Type} [Fintype ι]
abbrev aSW(A:ι→ rVL e):ι→nrT 2 2 e:=fun i=>(A i).base
theorem nv4{Q:Series B C D h}{P:boo w₁}{R:boo w₂}
  (A:ι→ rVL e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:azp P (aSW A))(hr:azp R (aSW A))(hpr:IsCoprime P.divisor R.divisor)
  (f:Polynomial L)(z:L)(hf:f.natDegree≤D)
  (hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m v Q)
  (hw₁:P.fEu f z)(hw₂:R.fEu f z)
  (hx:P.project B C D h Q=0)(hy:R.project B C D h Q=0)
  (hc:h≤B*P.divisor.natDegree+B*R.divisor.natDegree + ∑i,(A i).base.adO m v f):
  read Q f z=0:=by
 let j (i:ι):=(A i).base.adO m v f
 let b (i:ι):=(Polynomial.X-Polynomial.C (A i).base.x)^j i
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i k hik=>
   (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i=>rVL.acv (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).base.adO m v f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have h₀:P.divisor^B*R.divisor^B∣read Q f z:=
  hpr.pow.mul_dvd (P.nvp hx hw₁) (R.nvp hy hw₂)
 have h₁:=((nvI (B:=B) hp j).mul_left
  (nvI (B:=B) hr j)).mul_dvd h₀ hd
 by_contra hn
 have hb: ∏i,b i≠0:=ne_zero_of_dvd_ne_zero hn hd
 have h₂:=Polynomial.natDegree_le_of_dvd h₁ hn
 change (P.divisor^B*R.divisor^B * ∏i,b i).natDegree≤_ at h₂
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
  Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
 exact(hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (aKZ Q z hf))
theorem nvS(P:boo w₁)(R:boo w₂)
  (A:ι→ rVL e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:azp P (aSW A))(hr:azp R (aSW A))(hpr:IsCoprime P.divisor R.divisor)
  (B C D m v a h:ℕ)
  (hh:h≤B*P.divisor.natDegree+B*R.divisor.natDegree+(a*m+residue (aSW A)*v))
  (hd:(∑i,(A i).aav B C D h m v) +
   (boo.size B C w₁ P.divisor.natDegree+boo.size B C w₂ R.divisor.natDegree) <
   finrank L (Series B C D h)):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:a5j) (z:K),
    let f:=a7X (g z)
    let l:=algebraMap K L z
    f.natDegree≤D→a≤ score (aSW A) f→(∀i,(A i).covers f l) →
    P.fEu f l→R.fEu f l→eval (Curve.m6G g z) H=0:=by
 let M:=(P.project B C D h).prod (R.project B C D h)
 rw[←P.nvo,←R.nvo,←finrank_prod] at hd
 obtain⟨Q,hQ,hM,hs⟩:=rVL.choose A m v M hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=nqX Q
 refine⟨law Q,nq0 hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f l hf hh' hw hw₁ hw₂
 rw[nqY,nv4 A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
  (congrArg Prod.snd hM),map_zero]
 have hs':=nuR (aSW A) f m v
 unfold aSW at hs'
 rw[hs']
 exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end
/- QuartzDebit -/
section
open nrT (orders extra width power)
variable(A:rVL e)
def fee₀(B m v:ℕ):=
 ∑j∈range (A.base.orders m v),(A.base.width B j-(A.base.width B j-A.charge m v j))
def fee₁(B m v:ℕ):=
 ∑j∈range (A.base.orders m v),(A.base.width B j-A.charge m v j)*A.base.power m v j
theorem nuL(B C D h m v:ℕ):
  A.aav B C D h m v≤A.fee₀ B m v*(C+1)+A.fee₁ B m v*e:=by
 unfold aav fee₀ fee₁
 rw[sum_mul,sum_mul,←sum_add_distrib,←Fin.sum_univ_eq_sum_range]
 exact sum_le_sum fun j _=>nuS (A.base.width B j) (C+1)
  (A.charge m v j) (A.base.power m v j) e
end
end rVL
end
/- QuartzMargin -/
section
variable{e:ℕ}
theorem nvP(C D h:ℕ):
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
theorem nv6(C w n:ℕ):
  boo.size 41 C w n=(C+1)*861*n+w*23821*n:=by
 have h₁:(∑i∈range 42,(41-i))=861:=by decide
 have h₂:(∑i∈range 42,(41-i)^2)=23821:=by decide
 calc
  _= ∑i∈range 42,((C+1)*(41-i)*n+w*(41-i)^2*n):=by
   refine sum_congr rfl fun i _=> ?_
   ring
  _=_:=by rw[sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,←mul_sum,h₁,h₂]
theorem rVL.nvJ(A:rVL e)(D h:ℕ):
  A.aav 41 (27*e+(47000000000-e)) D h 23 6 ≤
   192*(27*e+(47000000000-e)+1)+252*e+(if A.base.slope≠true then 7367*e+276*(47000000000-e)+276 else 0):=by
 refine(A.nuL ..).trans ?_
 cases hs:A.base.slope
 · have h₀:A.fee₀ 41 23 6=468:=by
    simp only[rVL.fee₀,nrT.orders,nrT.extra,nrT.width,rVL.charge,hs,Bool.false_eq_true,ite_false]
    decide
   have h₁:A.fee₁ 41 23 6=167:=by
    simp only[rVL.fee₁,nrT.orders,nrT.extra,nrT.width,rVL.charge,nrT.power,hs,Bool.false_eq_true,ite_false]
    decide
   rw[h₀,h₁,ite_eq_left Dp]
   omega
 · have h₀:A.fee₀ 41 23 6=192:=by
    simp only[rVL.fee₀,nrT.orders,nrT.extra,nrT.width,rVL.charge,hs,ite_true]
    decide
   have h₁:A.fee₁ 41 23 6=252:=by
    simp only[rVL.fee₁,nrT.orders,nrT.extra,nrT.width,rVL.charge,nrT.power,hs,ite_true]
    decide
   rw[h₀,h₁,ite_eq_right Dp,add_zero]
theorem nvM{e b D f:ℕ}(he:32000000000≤e)(hb:1018≤b)
  (hd:D≤131071+b)(hf:f≤262144):
  262144*(192*(27*e+(47000000000-e)+1)+252*e)+f*(7367*e+276*(47000000000-e)+276) +
   (boo.size 41 (27*e+(47000000000-e)) 1 b+boo.size 41 (27*e+(47000000000-e)) p b)+(27*e+(47000000000-e)+1)*(D*861) <
   (27*e+(47000000000-e)+1)*(42*(41*b+41*b+(178276*23+f*6))):=by
 rw[nv6,nv6]
 unfold a6J.a6M.p
 have hde:=Nat.mul_le_mul_right e hd
 have hfe:=Nat.mul_le_mul_right e hf
 have hbe:=Nat.mul_le_mul_left (b-1018) he
 rw[Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
 have hm₁:=Nat.mul_le_mul_right 32000000000 hb
 have hm₂:=Nat.mul_le_mul_right e hb
 have hprod:b*32000000000+1018*e≤b*e+1018*32000000000:=by omega
 have ht:47000000000≤e+(47000000000-e):=by omega
 have hdt:=Nat.mul_le_mul_right (47000000000-e) hd
 have hft:=Nat.mul_le_mul_right (47000000000-e) hf
 have hbt:=Nat.mul_le_mul_right (47000000000-e) hb
 linarith only[hd,hde,hf,hfe,hprod,he,hb,ht,hdt,hft,hbt,Nat.zero_le (47000000000-e)]
def nvH(b f:ℕ):=41*b+41*b+(178276*23+f*6)
theorem nvL(A:I→ rVL e){b D:ℕ}(he:32000000000≤e)
  (hb:1018≤b)(hd:D≤131071+b):
  (∑i,(A i).aav 41 (27*e+(47000000000-e)) D (nvH b (residue (rVL.aSW A))) 23 6) +
   (boo.size 41 (27*e+(47000000000-e)) 1 b+boo.size 41 (27*e+(47000000000-e)) p b) <
   finrank L (Series 41 (27*e+(47000000000-e)) D (nvH b (residue (rVL.aSW A)))):=by
 have hw:residue (rVL.aSW A)≤262144:=by
  unfold residue
  exact(card_filter_le _ _).trans (by rw[card_univ,IRSProfile.card_index])
 refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _=>
  rVL.nvJ (A i) _ _) _) ?_
 rw[sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,sum_const,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((nvM he hb hd hw).trans_le (nvP ..))
end
end avX
end
/- QuartzPoleCap -/
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open avX
variable{e:ℕ}
theorem Input.nvN(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→ rVL e)(he:32000000000≤e)
  (hx:∀i,(A i).base.x=anchor i)(hy:∀i,(A i).base.y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (a7X (g z)) (algebraMap K L z)):
  Γ.card≤9639*e+357*(47000000000-e)+41:=by
 have hinj:Function.Injective (fun i=>(A i).base.x):=by
  exact(fun i j hij=>nuA ((hx i).symm.trans (hij.trans (hx j))))
 have hb:1018≤B.natDegree:=by
  have:=h.lower
  omega
 obtain⟨P,R,hP,hR,hpr,hu,hv,hz⟩:=nv2 h
 have hp:azp P (rVL.aSW A):=fun i=>by rw[hx];exact hu i
 have hr:azp R (rVL.aSW A):=fun i=>by rw[hx];exact hv i
 let D:=131071+B.natDegree-a
 let L₀:=nvH B.natDegree (residue (rVL.aSW A))
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=rVL.nvS P R A hinj hp hr hpr 41 (27*e+(47000000000-e)) D 23 6
  178276 L₀ (by rw[hP,hR];exact le_rfl)
  (by rw[hP,hR];exact nvL A he hb (Nat.sub_le ..))
 have he':∀z∈Γ,eval (Curve.m6G g z) H=0:=by
  intro z hz'
  obtain⟨hw₁,hw₂⟩:=hz z (hΓ hz')
  apply hh g z _ _ (hw z hz') hw₁ hw₂
  · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
  · rw[nvu hx hy]
    exact h.akt z (hΓ hz')
 have:=h.m6J hΓ hn h₁ h₂ h₀ h₃ Dp Dp he'
 omega
end
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
/- QuartzPlace -/
section
variable{P:Panel}{H:Law}{d:Exp}{E:ℕ}
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def nvW(d:Exp):=vector (d 0) (d 1) (d 3) 0
def place(P:Panel):=reindex (embed P) (embed P).support nvW
theorem nv0(hn:P≠0):place P≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr (ntJ hn)
 unfold place
 refine nqp (H:=embed P) (f:=nvW) (S:=(embed P).support) ?_ hd hd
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
theorem dYw(P:Panel):a8L (place P)≤degreeOf 3 P:=by
 have h₃:degreeOf 3 (place P)=0:=Nat.eq_zero_of_le_zero
  (nqn (H:=embed P) (f:=nvW) (S:=(embed P).support) fun _ _=>le_rfl)
 rw[a8L,h₃,mul_zero,add_zero]
 refine nqn (H:=embed P) (f:=nvW) (S:=(embed P).support) fun d hd=> ?_
 exact(le_degreeOf_of_mem_support 3 hd).trans (ntE P 3)
theorem place_deg₃(P:Panel):degreeOf 3 (place P)=0:=
 Nat.eq_zero_of_le_zero (nqn (H:=embed P) (f:=nvW) (S:=(embed P).support) fun _ _=>le_rfl)
theorem place_deg₁(P:Panel):degreeOf 1 (place P)≤degreeOf 1 P:=
 nqn (H:=embed P) (f:=nvW) (S:=(embed P).support) fun _ hd=>(le_degreeOf_of_mem_support 1 hd).trans (ntE P 1)
theorem nvZ(P:Panel):jetDegree (place P)≤a7P P:=by
 refine jetDegree_le fun d hd=> ?_
 obtain⟨e,he,rfl⟩:=nt4 (H:=embed P) (f:=nvW) hd
 exact(geM he).trans (ntH P)
theorem nv1(ht:ap0 P):degreeOf 0 (pderiv 1 (place P))≤1:=by
 apply degreeOf_le_iff.mpr
 intro d hd
 obtain⟨e,he,hd'⟩:=nt4 (H:=embed P) (f:=nvW) (nrg hd)
 obtain⟨u,hu,rfl⟩:=ntF he
 have he₀:=DFunLike.congr_fun hd' 0
 have he₁:=DFunLike.congr_fun hd' 1
 simp[nvW,reduced] at he₀ he₁
 have:=ht u hu
 omega
theorem nvY(P:Panel)(u v x y:a6N):
  eval ![u,v,x,y] (place P)=eval ![u,v,0,x] (embed P):=by
 rw[place,nqo,eval_eq']
 refine sum_congr rfl fun d hd=> ?_
 have hx:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans (embed_deg₂ P).le)
 rw[Fin.prod_univ_four,nvW,vector₀,vector₁,vector₂,vector₃,hx,pow_zero,pow_zero,
  mul_one,mul_one]
 rfl
theorem nvX(hf:a6K (raw g) Γ P):a6y g Γ (place P):=by
 intro z hz
 have he:eval (point g z) (place P)=eval (afd g z) (embed P):=
  nvY P (awu (g z)) (awu (g z).derivative) (seed z) (seed (σ z))
 rw[he,a7s]
 exact(congrArg (algebraMap (Polynomial L) a6N) (hf z hz)).trans (map_zero _)
end
/- QuartzWeak -/
section
open avX avX.Six
variable{P:Panel}{H:Law}{d:Exp}{E i j:ℕ}
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem nv7(hm:degreeOf 3 H=0)(hd:d∈H.support):
  slice H (d 0) (d 1)≠0:=by
 have h₃:d 3=0:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans hm.le)
 have hs:d∈npW H (d 0) (d 1):=mem_filter.mpr ⟨hd,rfl,rfl⟩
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
theorem nvO(hn:H≠0)(hm:degreeOf 3 H=0)(he:a8L H≤E)
  (hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):
  Six.entries E H≠0:=by
 intro hz
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 obtain⟨i,hi⟩:=Six.nva _ (Six.nvb hx hl hv d hd)
 have hh:=nv7 hm hd
 let Q:=slice H (d 0) (d 1)
 have ht:Q.natDegree<E+1:=Nat.lt_succ_of_le ((npY ..).trans he)
 apply Polynomial.leadingCoeff_ne_zero.mpr hh
 have hv':Six.entries E H (i,⟨Q.natDegree,ht⟩)=0:=congrFun hz _
 simp only[Six.entries,hi,npM] at hv'
 exact hv'
theorem nwa(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:H≠0)(hv:degreeOf 1 H≤1)(hm:degreeOf 3 H=0)
  (hx:jetDegree H≤3)(hl:degreeOf 0 (pderiv 1 H)≤1)
  (he:a8L H≤E)(hE:32000000000≤E)
  (hc:a6y g Γ H):Γ.card≤9639*E+357*(47000000000-E)+41:=by
 let f (z:Γ):=a7X (g z)
 let l (z:Γ):=algebraMap K L z
 have ht (i:I):rVM.anJ f l (anchor i) (symbol r i) E:=by
  exact rVM.nuz (f:=f) (a:=l) (nvO hn hm he hx hl hv)
   (fun z=>Six.nuV he hx hl hv (hc z z.property)) _ _
 unfold rVM.anJ at ht
 choose A hx hy hw using ht
 exact h.nvN hΓ A hE hx hy fun z hz i=>hw i ⟨z,hz⟩
theorem nv3(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P≤1)(hx:a7P P≤3)(ht:ap0 P)
  (he:degreeOf 3 P≤E)(hE:32000000000≤E)
  (hf:a6K (raw g) Γ P):Γ.card≤9639*E+357*(47000000000-E)+41:=
 nwa h hΓ (nv0 hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
  ((nvZ P).trans hx) (nv1 ht) ((dYw P).trans he) hE (nvX hf)
end
section
open avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
/- QuartzPacketShift -/
section
variable{P:Panel}{H:Law}{J:Switch}{f:a5j}{E:ℕ}
structure Transfer(J:Switch) (sf sg:a5j) (t:Finset K):Prop extends J.Base where
 a7i:degreeOf 3 J.B=0
 a7j:degreeOf 3 J.F≤1
 a7k:degreeOf 3 J.G≤1
 fit:∀z∈t,J.Fit (raw sg z) (raw sf z) (label z)
theorem Transfer.shift(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P≤1)(hu:a7P P≤3)(hz:degreeOf 3 P+7≤E)
  (hf:a6K (raw g) Γ P):
  ∃Q:Panel,Q≠0∧a7P Q≤3∧degreeOf 1 Q≤1∧degreeOf 3 Q+3≤E ∧
   a6K (raw f) Γ Q:=by
 let Q:=J.rev.map2.lift 4 P
 have hx:a7P P+degreeOf 1 P≤4:=by omega
 have he:=ht.toBase.a8G
 have hs:degreeOf 3 Q≤degreeOf 3 P+4:=
  ht.toBase.a7N ht.a7i ht.a7j ht.a7k hx
 refine⟨Q,he.a7Y hn hx,(he.a6R.jet _ _).trans hu,
  (he.a6R.slope _ _).trans hv,by omega,?_⟩
 intro z hz
 have hh:=ht.toBase.a7F (ht.fit z (hΓ hz))
 exact(he.a7G hh).zero hx (hf z hz)
theorem Transfer.back(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hf:a6K (raw f) Γ P):a6K (raw g) Γ (J.map2.lift (a7P P+degreeOf 1 P) P):=by
 intro z hz
 exact(ht.toBase.a7G (ht.fit z (hΓ hz))).zero le_rfl (hf z hz)
theorem Transfer.nv8(ht:Transfer J f g t)(h:Input r g t B V F a w):
  ntg (raw f) t:=by
 intro Δ hs P n e hn hv hu he hlo hhi hf
 have hj:a7P P≤n:=by
  refine nqS.mpr fun d hd=> ?_
  have h₀:=degreeOf_le_iff.mp hu d hd
  have h₁:=le_degreeOf_of_mem_support 1 hd
  omega
 have hl:=ht.toBase.a6R
 have hc:degreeOf 3 (J.map2.lift (a7P P+degreeOf 1 P) P)≤e+n:=
  (ht.toBase.nvj ht.a7i ht.a7j ht.a7k _ P).trans (Nat.add_le_add he hj)
 let Q:=J.map2.lift (a7P P+degreeOf 1 P) P
 have hq:Q≠0:=ht.toBase.a7Y hn le_rfl
 have hv':degreeOf 1 Q=0:=Nat.eq_zero_of_le_zero ((hl.slope _ P).trans hv.le)
 have hu':=(nqx Q).trans ((hl.jet _ P).trans hj)
 refine h.m6J hs (ntJ hq) (Nat.eq_zero_of_le_zero ((ntE Q 1).trans hv'.le))
  (embed_deg₂ Q) ((ntE Q 0).trans hu') ((ntE Q 3).trans hc) hlo hhi ?_
 intro z hz
 have heQ:eval (Curve.m6G g z) (embed Q)=eval (afd g z) (embed Q):=by
  rw[eval_eq',eval_eq']
  refine sum_congr rfl fun d hd=> ?_
  have he':=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
   ((ntE Q 1).trans hv'.le))
  rw[Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
  rfl
 rw[heQ,a7s]
 exact(congrArg _ (ht.back hs hf z hz)).trans (map_zero _)
theorem Transfer.nv9(ht:Transfer J f g t)(h:Input r g t B V F a w)
  (hE:42614129160≤E):nti (raw f) t E:=by
 intro Δ hs P hn hv hu hl he hf
 have hb:=ht.toBase
 have hc:=hb.a6R
 have hd:degreeOf 3 (J.map2.lift (a7P P+degreeOf 1 P) P)≤E:=
  (hb.nvj ht.a7i ht.a7j ht.a7k _ P).trans
   ((Nat.add_le_add_left hu _).trans he)
 exact nv3 h hs (hb.a7Y hn le_rfl) ((hc.slope _ P).trans hv.le)
  ((hc.jet _ P).trans hu) (hc.thin _ (nuk hv.le hl)) hd (by omega) (ht.back hs hf)
end
/- QuartzChord -/
section
variable{f:a5j}{z:K}
def Output(B V:Polynomial K)(F g f:a5j)(w:K)(t:Finset K):Prop:=
 ∀z∈t,B*f z=F z*g z+Polynomial.C (z-w)*(V%B)
theorem a8r(h:Input r g t B V F a w):∃f,Output B V F g f w t:=by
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
 change (avX.lift (f z)).natDegree≤d₀
 rw[nvV]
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
def frame(r:I→K)(B V:Polynomial K)(F:a5j)(w:K)(i:I):Frame:=
 let u:=P1.node i
 let m:=(V%B).eval u
 ⟨anchor i,label (((F 0).eval u*r i-w*m)/B.eval u),
  label (((F 1-F 0).eval u*r i+m)/B.eval u)⟩
theorem Output.hit(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hz:z∈t)(i:I)(hi:i∈marks r (g z)):
  (frame r B V F w i).hit (raw f z) (label z):=by
 let u:=P1.node i
 have hs:B.eval u≠0:=h.agI i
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
theorem Output.akt(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hz:z∈t):target≤ score (frame r B V F w) (raw f z) (label z):=by
 refine(h.akt z hz).trans (Finset.card_le_card ?_)
 exact fun i hi=>mem_filter.mpr ⟨mem_univ _,ho.hit h hz i hi⟩
def dQK(B V:Polynomial K)(F:a5j)(w:K):Switch:=
 ⟨xp (avX.lift B),
  xp (avX.lift (F 0))+nrS*xp (avX.lift (F 1-F 0)),
  (nrS-MvPolynomial.C (label w))*xp (avX.lift (V%B))⟩
theorem nv5(b f:Polynomial L)(z:L):sample f z (xp b)=b:=by
 induction b using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,nus,nut,map_mul,
   map_pow,sample,nsr,a7O]
theorem nvG(h:Input r g t B V F a w)(f:Polynomial L)(z:K):
  sample f (label z) (dQK B V F w).F=avX.lift (F z):=by
 conv_rhs=>rw[h.affine z,map_add,map_mul,nvT]
 dsimp only[dQK]
 rw[map_add,map_mul,nv5,nv5,sample,nsu]
theorem nvF(h:Input r g t B V F a w)(ho:Output B V F g f w t)(hz:z∈t):
  (dQK B V F w).Fit (raw g z) (raw f z) (label z):=by
 rw[Switch.Fit,nvG h]
 change sample (raw g z) (label z) (xp (avX.lift B))*avX.lift (f z) =
  avX.lift (F z)*avX.lift (g z)+sample (raw g z) (label z)
   ((nrS-MvPolynomial.C (label w))*xp (avX.lift (V%B)))
 rw[nv5,map_mul,map_sub,nv5,sample,nsu,nsr,←map_sub,←map_sub]
 have hh:=congrArg avX.lift (ho z hz)
 rw[map_mul,map_add,map_mul,map_mul,nvT] at hh
 exact hh
end
/- QuartzBank -/
section
variable{f:a5j}{P:Panel}{H:Law}{E:ℕ}
theorem nwb(b:Polynomial L):a7P (xp b)=0:=nuv _ Dp _
theorem a6Q(h:Input r g t B V F a w)(ho:Output B V F g f w t):
  Transfer (dQK B V F w) f g t:=by
 have hz:a7P nrS=0:=nrR _ _
 have h₀:a7P (nrS-MvPolynomial.C (label w))=0:=by
  refine Nat.eq_zero_of_le_zero ((nur ..).trans ?_)
  rw[weightedTotalDegree_C]
  exact max_le hz.le le_rfl
 have hb:(dQK B V F w).B≠0:=by
  intro hh
  have he:=congrArg (sample 0 0) hh
  change sample 0 0 (xp (avX.lift B))=sample 0 0 0 at he
  rw[nv5,map_zero] at he
  exact(map_ne_zero_iff _ lift_inj).mpr h.nonzero he
 have hf:(dQK B V F w).F≠0:=by
  intro hh
  have he:=nvG h 0 w
  rw[hh,map_zero] at he
  have hn:F w≠0:=by
   intro h'
   have hg:=h.safe w h.anchor 0
   rw[h',Polynomial.eval_zero] at hg
   exact hg rfl
  exact(map_ne_zero_iff _ lift_inj).mpr hn he.symm
 refine⟨⟨nwb _,?_,?_,hb,hf⟩,nuu Dp _,?_,?_,
  fun z hz=>nvF h ho hz⟩
 · apply Nat.eq_zero_of_le_zero
   refine(nrP ..).trans (max_le (nwb _).le ((weightedTotalDegree_mul_le ..).trans ?_))
   exact Nat.add_le_add hz.le (nwb _).le
 · apply Nat.eq_zero_of_le_zero
   exact(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h₀.le (nwb _).le)
 · refine(degreeOf_add_le ..).trans (max_le ?_ ((degreeOf_mul_le ..).trans ?_))
   · rw[nuu Dp];decide
   · rw[nuu Dp,nrS,degreeOf_X_self]
 · refine(degreeOf_mul_le ..).trans ?_
   rw[nuu Dp,add_zero]
   refine(degreeOf_sub_le ..).trans ?_
   rw[degreeOf_C,nrS,degreeOf_X_self]
   decide
theorem nvK(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hE:42614129160≤E)(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)(he:a8L H+7≤E)
  (hc:a6y g Γ H):Γ.card≤9650*E+357*(47000000000-E):=by
 obtain⟨f,hf⟩:=a8r h
 have ht:=a6Q h hf
 obtain⟨P,hp,hu,hv,hz,hP⟩:=nt2 hn hm hx hv le_rfl hc
 obtain⟨Q,hq,hj,hl,hd,hQ⟩:=ht.shift hΓ hp hv hu (show degreeOf 3 P+7≤E by omega) hP
 have hg:a6B (frame r B V F w) (raw f) t:=
  ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz=>hf.degree h hz,
   fun _ hz=>hf.akt h hz,ht.nv8 h⟩
 exact(hg.mono hΓ).full hE (fun hs=>ht.nv9 h hE (hs.trans hΓ)) hq hl hj hd hQ
end
end
end a6H
end
/- QuartzDirect -/
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.h5w(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {H:Law}{E:ℕ}(hE:42614129160≤E)(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)(he:a8L H+7≤E)
  (hc:a6y g Γ H):Γ.card≤9650*E+357*(47000000000-E):=
 a6H.nvK h hΓ hE hn hm hx hv he hc
theorem Input.nvQ(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {H:Law}(hn:H≠0)(hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)
  (ha:degreeOf 2 H≤30000)(hb:degreeOf 3 H≤20)
  (hc:a6y g Γ H):Γ.card≤413*10^12:=by
 refine(h.h5w hΓ (E:=42614158667) Dp hn
  (ha.trans_lt Dp) hx hv ?_ hc).trans Dp
 unfold a8L a6J.a6M.p
 omega
theorem Input.nvR(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {H:Law}(hn:H≠0)(hx:jetDegree H≤3)(hv:degreeOf 1 H≤1)
  (ha:degreeOf 2 H≤30000)(hb:degreeOf 3 H≤30)
  (hc:a6y g Γ H):Γ.card≤617*10^12:=by
 refine(h.h5w hΓ (E:=63921222997) Dp hn
  (ha.trans_lt Dp) hx hv ?_ hc).trans Dp
 unfold a8L a6J.a6M.p
 omega
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzScheme -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
section
structure Exact(A:I→Frame) (P:Panel) (q:I→ℕ):Prop where
 acv:∀i,a9b^(q i)∣(A i).shift P
 nsd:∀i, ¬ a9b^(q i+1)∣(A i).shift P
structure Scheme where
 B:ℕ
 w:ℕ
 asW:I→ℕ
namespace Scheme
variable(p:Scheme)
def regular:Prop:=4≤p.B∧1≤p.w
def a7H:= ∑i,area p.B p.w (p.asW i)
def a8R(q:I→ℕ):= ∑i,area (p.B-4) (p.w-1) (p.asW i-q i)
end Scheme
variable{B w S h m n:ℕ}{P Q:Panel}
theorem strip_product₄(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hl:4≤B)
  (hw:1≤w)(hq:Q∈aha (B-4) (w-1) (S-degreeOf 3 P-B+(B-4)))
  (hs:degreeOf 3 P+B≤S):P*Q∈aha B w S:=by
 by_cases hn:Q=0
 · rw[hn,mul_zero];exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₃⟩:=nuf hq hn
 exact nug ((weightedTotalDegree_mul_le ..).trans
   (show a7P P+a7P Q≤B by omega))
  ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable(A:Frame)
abbrev Small₄(P:Panel) (B w S m n:ℕ):=
 Local (B-4) (w-1) (S-degreeOf 3 P-B) (m-n)
def multiplier₄(P:Panel)(B w S m n:ℕ):(Small₄ P B w S m n→ L) →ₗ[L] Panel:=
 mix A.restore
theorem multiplier₄_room(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hl:4≤B)
  (hw:1≤w)(f:Small₄ P B w S m n→ L):
  P*A.multiplier₄ P B w S m n f∈aha B w S:=by
 rw[multiplier₄,ntT,Finset.mul_sum]
 refine Submodule.sum_mem _ fun i _=> ?_
 rw[mul_smul_comm]
 have hi:=i.hk
 exact Submodule.smul_mem _ _ (strip_product₄ hu hv hl hw
  (A.reverse.a8l i.m34) (by omega))
theorem multiplier₄_test(h:a9b^n∣A.shift P)(hn:¬a9b^(n+1)∣A.shift P)
  {f:Small₄ P B w S m n→ L}
  (hz:trim m (A.shift (P*A.multiplier₄ P B w S m n f))=0):f=0:=by
 rw[map_mul,trim_zero] at hz
 have hd:=nqF h hn hz
 simp only[multiplier₄,ntT,map_sum,map_smul,A.nt8] at hd
 exact funext (Slot.nt0 hd)
end Frame
open Module
namespace Scheme
variable(p:Scheme)(P:Panel)(A:I→Frame)(q:I→ℕ)(S:ℕ)
abbrev Extra:=(i:I)→Frame.Small₄ P p.B p.w S (p.asW i) (q i)→ L
abbrev Report:=(i:I)→hub p.B p.w (S+p.B) (p.asW i)
theorem a7z:finrank L (p.Extra P q S)=(S-degreeOf 3 P-p.B)*p.a8R q:=by
 rw[finrank_pi_fintype,a8R,mul_sum]
 exact sum_congr rfl fun i _=>(finrank_pi L).trans (Slot.nsA ..)
theorem a8F:finrank L (p.Report S)≤(S+p.B)*p.a7H:=by
 let _:∀i:I,Module.Free L (hub p.B p.w (S+p.B) (p.asW i)):=fun _=>by infer_instance
 rw[finrank_pi_fintype,a7H,mul_sum]
 exact sum_le_sum fun i _=>ntR ..
end Scheme
end
/- QuartzOrderFour -/
section
variable{P:Panel}{d:Exp}{A:I→Frame}{q:I→ℕ}{f:Polynomial L}{z:L}
namespace Frame
variable(A:Frame)
theorem boundary_order₄{n:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hq:a9b^(n+1)∣A.shift P)(hd:d∈(A.move P).support)(hx:d 2=0):
  n≤d 0+d 1∧(d 1=1→n≤d 0)∧d 0+d 1≤4∧d 1≤1:=by
 have hs:=(A.a8k P).trans hv.le
 rw[A.a8O] at hq
 obtain⟨h₀,h₁⟩:=nrv hs hq hd
 rw[hx,zero_add] at h₀ h₁
 exact⟨h₀,h₁,(a7Q hd).trans ((A.a8h P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem order_cap₄(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1):
  ¬a9b^6∣A.shift P:=by
 intro hh
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have h:=A.boundary_order₄ (n:=5) hu hv hh hd hx
 omega
end Frame
theorem exists_profile₄(A:I→Frame)(hi:Irreducible P)(hu:a7P P≤4)
  (hv:degreeOf 1 P=1):∃q:I→ℕ,(∀i,q i≤5)∧Exact A P q:=by
 have hh (i:I):∃n, ¬a9b^(n+1)∣(A i).shift P:=⟨5,(A i).order_cap₄ hi hu hv⟩
 refine⟨fun i=>Nat.find (hh i),fun i=>Nat.find_min' (hh i) ((A i).order_cap₄ hi hu hv),?_,
  fun i=>Nat.find_spec (hh i)⟩
 intro i
 cases he:Nat.find (hh i) with
 | zero=>rw[pow_zero];exact one_dvd _
 | succ n=>exact not_not.mp (Nat.find_min (hh i) (show n<Nat.find (hh i) by omega))
theorem tip_cap₄(hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (tip P)≠0)
  (hx:degreeOf 0 (slope P)≤2)(hv:degreeOf 1 P≤1):
  cnt q 3≤ht P-3*d₀:=by
 have hz:a7P (tip P)=0:=by
  apply Nat.eq_zero_of_le_zero
  refine nqS.mpr fun d hd=> ?_
  change d∈(pderiv 0 (pderiv 0 (slope P))).support at hd
  have ht:d+Finsupp.single 0 1+Finsupp.single 0 1∈(slope P).support:=
   nqA (i:=0) (nqA (i:=0) hd)
  have h₀:=degreeOf_le_iff.mp hx _ ht
  have h₁:=degreeOf_le_iff.mp (nub hv).le _ ht
  simp at h₀ h₁
  omega
 refine le_trans ?_ (nrM P)
 unfold cnt
 rw[Finset.card_filter]
 apply a7o ha hf hn
 intro i
 split
 · rename_i hi
   exact(A i).nr6 ((A i).tip_dvd₃ hv
    ((pow_dvd_pow _ hi).trans (hh.acv i))) hz
 · rw[pow_zero]
   exact one_dvd _
end
/- QuartzGateFour -/
section
namespace Scheme
variable(p:Scheme)(P:Panel)(A:I→Frame)(q:I→ℕ)(S h:ℕ)
abbrev aAv:=(box p.B p.w S h)×(p.Extra P q S)
def aQI(i:I):p.aAv P q S h →ₗ[L] Panel:=
 ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
  (LinearMap.mulLeft L P).comp
   (((A i).multiplier₄ P p.B p.w S (p.asW i) (q i)).comp
    ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate(i:I):p.aAv P q S h →ₗ[L] Panel ⧸ nqw (p.asW i):=
 (trim _).comp ((A i).shift.toLinearMap.comp (p.aQI P A q S h i))
theorem a7J(i:I)(x:p.aAv P q S h):
  p.gate P A q S h i x =
   trim (p.asW i) ((A i).shift
    (x.1.val-P*(A i).multiplier₄ P p.B p.w S (p.asW i) (q i) (x.2 i))):=rfl
variable{p P q A S h}
theorem ntO(hp:p.regular)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (i:I)(x:p.aAv P q S h):
  p.gate P A q S h i x∈hub p.B p.w (S+p.B) (p.asW i):=by
 rw[a7J]
 exact(A i).nt9 (Submodule.sub_mem _ (a6X x.1.property)
  ((A i).multiplier₄_room hu hv hp.1 hp.2 (x.2 i))) _
def a7L(hp:p.regular)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(A:I→Frame)
  (q:I→ℕ)(S h:ℕ):p.aAv P q S h →ₗ[L] p.Report S:=
 LinearMap.pi fun i=>(p.gate P A q S h i).codRestrict _ (ntO hp hu hv i)
theorem a7K{hp:p.regular}{hu:a7P P≤4}{hv:degreeOf 1 P≤1}
  {x:p.aAv P q S h}(hx:a7L hp hu hv A q S h x=0)(i:I):
  p.gate P A q S h i x=0:=congrArg Subtype.val (congrFun hx i)
theorem a7I(hh:Exact A P q){hp:p.regular}{hu:a7P P≤4}
  {hv:degreeOf 1 P≤1}(f:p.Extra P q S)
  (hx:a7L hp hu hv A q S h (0,f)=0):f=0:=by
 funext i
 have he:=a7K hx i
 rw[a7J] at he
 apply(A i).multiplier₄_test (hh.acv i) (hh.nsd i)
 simpa only[Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Scheme
open Module
variable{P Q:Panel}{B w S h E:ℕ}{p:Scheme}{A:I→Frame}{q:I→ℕ}
instance (p:Scheme) (S:ℕ):Module.Finite L (p.Report S):=by
 unfold Scheme.Report
 infer_instance
instance (P:Panel) (p:Scheme) (q:I→ℕ) (S:ℕ):Module.Finite L (p.Extra P q S):=by
 unfold Scheme.Extra
 infer_instance
theorem fit_rank₄(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hc:(S-degreeOf 3 P)*aAM (p.B-4) (p.w-1) (h-ht P)+(S+p.B)*p.a7H <
   S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q):
  (S-degreeOf 3 P)*aAM (p.B-a7P P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report S)<S*aAM p.B p.w h+finrank L (p.Extra P q S):=by
 rw[hu,hv,p.a7z]
 exact lt_of_le_of_lt (Nat.add_le_add_left (p.a8F S) _) hc
theorem fit_grid₄(hp:p.regular)(hn:P≠0)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)
  (hc:(S-degreeOf 3 P)*aAM (p.B-4) (p.w-1) (h-ht P)+(S+p.B)*p.a7H <
   S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q):
  ∃Q:box p.B p.w S h, ∃f:p.Extra P q S,
   Scheme.a7L hp hu.le hv.le A q S h (Q,f)=0∧ ¬P∣Q.val:=
 escape (B:=p.B) (w:=p.w) (S:=S) (h:=h)
  (M:=p.Extra P q S) (N:=p.Report S) (Scheme.a7L hp hu.le hv.le A q S h) hn
  (Scheme.a7I hh (hp:=hp) (hu:=hu.le) (hv:=hv.le)) (fit_rank₄ hu hv hc)
theorem rWp(hu:a7P P=4):4*d₀≤ht P:=by
 by_contra! he
 have hx:a7P P≤3:=by
  refine nqS.mpr fun d hd=> ?_
  have hm:=nqQ hd
  unfold grade at hm
  unfold d₀ at *
  omega
 omega
def trained₄(A:I→Frame)(q:I→ℕ)(p:Scheme)(P Q:Panel):Prop:=
 ∀i, ∃M:Panel,a9b^(p.asW i)∣(A i).shift (Q-P*M)
theorem train₄(hp:p.regular)(hn:P≠0)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)
  (hc:(S-degreeOf 3 P)*aAM (p.B-4) (p.w-1) (h-ht P)+(S+p.B)*p.a7H <
   S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q):
  ∃Q∈box p.B p.w S h, ¬P∣Q∧trained₄ A q p P Q:=by
 obtain⟨Q,f,hf,hnd⟩:=fit_grid₄ hp hn hu hv hh hc
 refine⟨Q,Q.property,hnd,fun i=> ?_⟩
 have hz:=Scheme.a7K (x:=(Q,f)) (hp:=hp) (hu:=hu.le) (hv:=hv.le) hf i
 rw[Scheme.a7J,trim_zero] at hz
 exact⟨(A i).multiplier₄ P p.B p.w S (p.asW i) (q i) (f i),hz⟩
end
/- QuartzReach -/
section
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{p:Scheme}{B w h S E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
theorem cancel_degree₄(hu:a7P P≤4)(hj:a7P Q≤B)(hw:degreeOf 1 Q≤w):
  degreeOf 0 (cancel P Q w)≤B+3*w:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 have h₀:=(ntj (i:=0) Dp P).trans ((nqx P).trans hu)
 have h₁:=(nua P).trans (show a7P P-1≤3 by omega)
 refine(nui h₀ h₁ w d _).trans ?_
 have hc:=nqS.mp hj d hd
 have he:=degreeOf_le_iff.mp hw d hd
 simp[nrN,nrS,a9b,degreeOf_X]
 omega
def Scheme.amv(p:Scheme)(A:I→Frame)(F:Polynomial L)(z:L):ℕ:=
 ∑i,if (A i).hit F z then p.asW i else 0
theorem trained₄.zero(ht:trained₄ A q p P Q)
  (ha:Function.Injective fun i=>(A i).α)
  {F:Polynomial L}{z:L}(hf:F.natDegree≤d₀)(he:sample F z P=0)
  (hx:a6H.ht Q<p.amv A F z):sample F z Q=0:=by
 by_contra hn
 apply hx.not_ge
 apply a7o ha hf hn
 intro i
 split
 · rename_i hh
   obtain⟨M,hM⟩:=ht i
   have hh':=(A i).a7c hh hM
   rwa[map_sub,map_mul,he,zero_mul,sub_zero] at hh'
 · rw[pow_zero];exact one_dvd _
theorem a6B.aL8(hg:a6B A f Γ)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hh:Exact A P q)(hz:a6K f Γ P)
  (he:degreeOf 3 P≤E)(hp:p.regular)(hd:p.B+3*p.w≤448)
  (ht:∀z∈Γ,h≤p.amv A (f z) (label z))
  (hc:(S-degreeOf 3 P)*aAM (p.B-4) (p.w-1) (h-a6H.ht P)+(S+p.B)*p.a7H <
   S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q):
  let n:=p.B+3*p.w
  let c:=S+p.w*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨Q,hQ,hnd,hq⟩:=train₄ hp hi.ne_zero hu hv hh hc
 have hne:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz',hx⟩:=aFA hQ hne
 have he':=(ntr P h₁).trans (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ he))
 have hn:2≤p.B+3*p.w:=by have:=hp.1;omega
 refine hg.values (Subset.refl _) (ntq hi hv h₁ hnd) (ntp hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hn hd ?_
 intro z h
 exact nts h₁ (hz z h)
  (hq.zero hg.injective (hg.degree z h) (hz z h) (hx.trans_le (ht z h)))
end
/- QuartzEdgeFour -/
section
namespace Frame
variable(A:Frame){P:Panel}{d:Exp}{f:Polynomial L}{z:L}
theorem rV9(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hq:a9b^5∣A.shift P)(hd:d∈(A.move P).support)(hx:d 2=0):
  d 0=4∧d 1=0:=by
 have hh:=A.boundary_order₄ (n:=4) hu hv hq hd hx
 omega
theorem edge_ne₄(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hq:a9b^5∣A.shift P):A.edge P≠0:=by
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have hb:=A.rV9 hu hv hq hd hx
 have hc:(A.edge P).coeff (d 3)=(A.move P).coeff d:=by
  have hh:d∈A.axa P:=mem_filter.mpr ⟨hd,hx⟩
  rw[edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
   Polynomial.coeff_monomial_same]
  intro e he hne
  obtain⟨he,hy⟩:=mem_filter.mp he
  have hg:=A.rV9 hu hv hq he hy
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
theorem edge_eval₄(hu:a7P P≤4)(hv:degreeOf 1 P=1)(hq:a9b^5∣A.shift P)
  (u v z:L):eval ![u,v,0,z] (A.move P)=u^4*(A.edge P).eval z:=by
 rw[eval_eq',edge,axa,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
 refine sum_congr rfl fun d hd=> ?_
 rw[Fin.prod_univ_four]
 by_cases hx:d 2=0
 · obtain⟨h₀,h₁⟩:=A.rV9 hu hv hq hd hx
   simp[h₀,h₁,hx,Polynomial.eval_monomial]
   ring
 · simp[hx,zero_pow hx]
theorem edge_miss₄(hu:a7P P≤4)(hv:degreeOf 1 P=1)(hq:a9b^5∣A.shift P)
  (hf:sample f z P=0)(hh:¬A.hit f z):(A.edge P).eval z=0:=by
 have he:=A.nsS P f z
 rw[hf,Polynomial.eval_zero,reader,A.edge_eval₄ hu hv hq] at he
 exact(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end
/- QuartzLossFour -/
section
theorem rWa{ι β:Type} [Fintype ι](Γ:Finset β)
  (q:ι→ℕ)(R:β→ι→ Prop) [∀z,DecidablePred (R z)] [∀i,DecidablePred fun z=>R z i]
  {m E:ℕ}(hb:∀i,(Γ.filter fun z=>R z i).card≤ if 5≤q i then E else 0):
  (m+1)*(Γ.filter fun z=>m<(univ.filter (R z)).card).card≤(univ.filter fun i=>5≤q i).card*E:=by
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
  _≤ ∑i:ι,if 5≤q i then E else 0:=sum_le_sum fun i _=>hb i
  _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
  {Γ:Finset K}{E:ℕ}
variable{μ m u:ℕ}
def lost₄(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):=
 (univ.filter fun i=>5≤q i∧ ¬(A i).hit f z).card
def bad₄(μ:ℕ)(A:I→Frame)(q:I→ℕ)(f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun z=>μ<lost₄ A (f z) (label z) q
theorem bad₄_price(hh:Exact A P q)(hi:Irreducible P)(hu:a7P P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)
  (hf:∀z∈Γ,sample (f z) (label z) P=0):
  (μ+1)*(bad₄ μ A q f Γ).card≤cnt q 5*E:=by
 let R (z:K) (i:I):=5≤q i∧ ¬(A i).hit (f z) (label z)
 have hbound (i:I):(Γ.filter fun z=>R z i).card≤ if 5≤q i then E else 0:=by
  by_cases hq:5≤q i
  · rw[ite_eq_left hq]
    have hc:=(pow_dvd_pow _ hq).trans (hh.acv i)
    refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
     ((A i).edge_ne₄ hi hu hv hc) label.injective.injOn ?_)
     (((A i).nr9 P).trans ((Nat.add_le_add_left hu _).trans he))
    intro z hz
    obtain⟨hz,_,hm⟩:=mem_filter.mp hz
    exact(A i).edge_miss₄ hu hv hc (hf z hz) hm
  · simp[R,hq]
 exact rWa Γ q R hbound
def av2(q:I→ℕ)(B w m u:ℕ):Scheme:=
 ⟨B,w,fun i=>m+if 5≤q i then u else 0⟩
theorem rWo{ι:Type} [Fintype ι](h:ι→ Prop)[DecidablePred h](q:ι→ℕ)
  (m u:ℕ):
  m*(univ.filter h).card+u*(univ.filter fun i=>5≤q i).card =
   (∑i,if h i then m+if 5≤q i then u else 0 else 0) +
    u*(univ.filter fun i=>5≤q i∧ ¬h i).card:=by
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
  ←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 by_cases hi:h i<;>by_cases hq:5≤q i<;>simp[hi,hq]
theorem rWm{x y z a b c:ℕ}(hh:x+y=z+a)(he:b≤x)(hc:a≤c)
  (hd:a≤y):b+(y-c)≤z:=by omega
theorem rWl{ι:Type} [Fintype ι](h:ι→ Prop)[DecidablePred h](q:ι→ℕ)
  (hs:target≤(univ.filter h).card)
  (hl:(univ.filter fun i=>5≤q i∧ ¬h i).card≤μ)(m u:ℕ):
  m*target+u*((univ.filter fun i=>5≤q i).card-μ) ≤
   (∑i,if h i then m+if 5≤q i then u else 0 else 0):=by
 have hh:=rWo h q m u
 have he:=Nat.mul_le_mul_left m hs
 have hc:=Nat.mul_le_mul_left u hl
 rw[Nat.mul_sub]
 have hd:=Nat.mul_le_mul_left u
  (card_le_card (show(univ.filter fun i=>5≤q i∧ ¬h i) ⊆
   (univ.filter fun i=>5≤q i) from
   fun _ hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩))
 exact rWm hh he hc hd
theorem rWn{f:Polynomial L}{z:L}(hs:target≤ score A f z)
  (hl:lost₄ A f z q≤μ)(B w m u:ℕ):
  m*target+u*(cnt q 5-μ)≤(av2 q B w m u).amv A f z:=
 rWl (fun i=>(A i).hit f z) q hs hl _ _
end
/- QuartzTipFive -/
section
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:Polynomial L}{z:L}{μ:ℕ}
theorem Frame.tip_dvd₅(A:Frame)(hv:degreeOf 1 P≤1)(hq:a9b^5∣A.shift P):
  a9b^2∣A.shift (tip P):=by
 have hh:=nqE (i:=1) Dp hq
 rw[nrD] at hh
 have hu:=nqE (i:=0) Dp (nqG (n:=4) hh)
 rw[nrC,flat hv,map_zero,add_zero] at hu
 have ht:=nqE (i:=0) Dp (nqG (n:=3) hu)
 have hm:pderiv 1 (pderiv 0 (pderiv 1 P))=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
   ((degreeOf_pderiv_le ..).trans (nub hv).le))
 rw[nrC,hm,map_zero,add_zero] at ht
 exact nqG ht
def strength₄(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ)(i:I):=
 if (A i).hit f z then (if 3≤q i then 1 else 0)+(if 5≤q i then 1 else 0) else 0
theorem strength₄_generic{ι:Type} [Fintype ι](q:ι→ℕ)(h:ι→ Prop)
  [DecidablePred h]:
  (univ.filter fun i=>3≤q i).card+(univ.filter fun i=>5≤q i).card +
  (univ.filter h).card ≤
  (∑i,if h i then (if 3≤q i then 1 else 0)+(if 5≤q i then 1 else 0) else 0) +
  Fintype.card ι+(univ.filter fun i=>5≤q i∧ ¬h i).card:=by
 have ht:Fintype.card ι=(∑_:ι,1:ℕ):=by rw[sum_const,card_univ,smul_eq_mul,mul_one]
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,ht,
  ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 by_cases hi:h i <;>
  simp only[hi,not_true_eq_false,not_false_eq_true,and_false,and_true,↓reduceIte] <;>
  split_ifs<;>omega
theorem strength₄_sum(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):
  cnt q 3+cnt q 5+score A f z≤(∑i,strength₄ A f z q i)+agI+lost₄ A f z q:=by
 have he:=strength₄_generic q (fun i=>(A i).hit f z)
 rw[IRSProfile.card_index] at he
 exact he
theorem tip_cap₅(hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (tip P)≠0)
  (hv:degreeOf 1 P≤1)(hs:target≤ score A f z)(hl:lost₄ A f z q≤μ):
  cnt q 3+cnt q 5≤214939+μ+(ht P-4*d₀):=by
 have hu: ∑i,strength₄ A f z q i≤ht (tip P):=by
  apply a7o ha hf hn
  intro i
  by_cases hi:(A i).hit f z
  · refine(A i).a7c hi ?_
    rw[strength₄,ite_eq_left hi]
    by_cases h₄:5≤q i
    · rw[ite_eq_left (show 3≤q i by omega),ite_eq_left h₄]
      exact(A i).tip_dvd₅ hv ((pow_dvd_pow _ h₄).trans (hh.acv i))
    · rw[ite_eq_right h₄,add_zero]
      split
      · rename_i h₂
        exact(A i).tip_dvd₃ hv ((pow_dvd_pow _ h₂).trans (hh.acv i))
      · rw[pow_zero];exact one_dvd _
  · rw[strength₄,ite_eq_right hi,pow_zero];exact one_dvd _
 have he:=strength₄_sum A f z q
 have hm:=hu.trans (nrM P)
 unfold d₀ agI target at *
 omega
end
/- QuartzCrown -/
section
def crown(P:Panel):=pderiv 0 (tip P)
variable{P:Panel}
theorem rWe(hu:a7P P≤4):a7P (crown P)=0:=by
 have ht:=nrL P
 exact Nat.eq_zero_of_le_zero ((nqT 0 (.inl rfl) (tip P)).trans (by omega))
theorem rWf(P:Panel):ht (crown P)≤ht P-4*d₀:=by
 have ht:=nrM P
 exact(nqR 0 (.inl rfl) (tip P)).trans (by unfold d₀ at *;omega)
theorem rWg(hb:degreeOf 0 (slope P)=3):crown P≠0:=by
 have hh:∃d∈(slope P).support,d 0=3:=by
  by_contra! hn
  have hc:degreeOf 0 (slope P)≤2:=by
   refine degreeOf_le_iff.mpr fun d hd=> ?_
   have he:=hn d hd
   have hz:=le_degreeOf_of_mem_support 0 hd
   omega
  omega
 obtain⟨d,hd,h₀⟩:=hh
 let e:=vector 0 (d 1) (d 2) (d 3)
 have he:e+Finsupp.single 0 1+Finsupp.single 0 1+Finsupp.single 0 1=d:=by
  ext i
  fin_cases i<;>simp[e,h₀]
 have h₂:(2:L)≠0:=by
  change ((2:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 have h₃:(3:L)≠0:=by
  change ((3:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 intro hz
 have hc:(pderiv 0 (pderiv 0 (pderiv 0 (slope P)))).coeff e=0:=by
  change (crown P).coeff e=0
  rw[hz];rfl
 rw[coeff_pderiv,coeff_pderiv,coeff_pderiv,he] at hc
 have hh:e 0=0:=rfl
 norm_num[hh] at hc
 exact mem_support_iff.mp hd ((hc.resolve_right h₂).resolve_right h₃)
namespace Frame
variable(A:Frame)
theorem shift₄{P:Panel}(hv:pderiv 1 (pderiv 1 P)=0):
  pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 (A.shift P)))) =
   a9b^4*A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 P)))) +
   4*a9b^3*A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 1 P)))):=by
 have hx:pderiv 0 a9b=0:=by simp[a9b,pderiv_X]
 have hh:pderiv 0 (3:Panel)=0:=by
  have hc:(MvPolynomial.C (3:L):Panel)=3:=map_ofNat _ _
  rw[←hc,pderiv_C]
 rw[A.shift₃ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,pderiv_pow,hx,hh,
  nrC,nrC,pderiv_comm 1 0 (pderiv 0 (pderiv 0 P)),
  pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
  pderiv_comm 1 0 (pderiv 0 (pderiv 1 P)),pderiv_comm 1 0 (pderiv 1 P),hv,
  map_zero,map_zero,map_zero]
 ring
theorem rWd(hv:degreeOf 1 P≤1)(hq:a9b^4∣A.shift P):
  a9b^1∣A.shift (crown P):=by
 have hh:=nqE (i:=0) Dp (nqE (i:=0) Dp
  (nqE (i:=0) Dp (nqE (i:=0) Dp hq)))
 rw[A.shift₄ (flat hv)] at hh
 have hu:=(dvd_add_right (dvd_mul_right _ _)).mp hh
 rw[mul_comm (4:Panel),mul_assoc] at hu
 have hc:(4:L)≠0:=by
  change ((4:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 refine nqC _ hc ?_
 rw[show(MvPolynomial.C (4:L):Panel)=4 from map_ofNat _ _]
 exact nqB (m:=3) hu
end Frame
theorem rWc{A:I→Frame}{q:I→ℕ}{f:Polynomial L}{z:L}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (crown P)≠0)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1):
  cnt q 4≤ht P-4*d₀:=by
 refine le_trans ?_ (rWf P)
 unfold cnt
 rw[Finset.card_filter]
 apply a7o ha hf hn
 intro i
 split
 · rename_i hi
   exact(A i).nr6 ((A i).rWd hv
    ((pow_dvd_pow _ hi).trans (hh.acv i))) (rWe hu)
 · rw[pow_zero]
   exact one_dvd _
end
/- QuartzAxisTri -/
section
variable{P:Panel}{A:Frame}
theorem rWq(hu:degreeOf 0 P≤1)(hv:degreeOf 1 P=0)
  (f:Polynomial L)(z:L):
  sample f z P=sample 0 z P+f*sample 0 z (pderiv 0 P):=by
 rw[P.as_sum,map_sum,map_sum,map_sum,map_sum,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
 have h₁:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 rw[pderiv_monomial,sample,sample,nsw,nsw,nsw]
 rcases show d 0=0∨d 0=1 by omega with e|e<;>simp[e,h₁]
 ring
theorem rWs(hv:degreeOf 1 P≤1):degreeOf 1 (tip P)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans
  ((degreeOf_pderiv_le ..).trans (nub hv).le))
theorem rWr(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(f:Polynomial L)(z:L):
  sample f z (tip P)=sample 0 z (tip P)+f*sample 0 z (crown P):=
 rWq ((nqx _).trans ((nrL P).trans (by omega))) (rWs hv) _ _
def rWt(P:Panel)(u:L→ Polynomial L)(a b c:L):Polynomial L:=
 Polynomial.C (b-c)*(sample (u a) a (tip P)*sample 0 b (crown P)*sample 0 c (crown P))
def triangle(P:Panel)(a b c:L):Polynomial L:=
 rWt P 0 a b c+rWt P 0 b c a+rWt P 0 c a b
theorem rWv(A:Frame)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(a b c:L):
  triangle P a b c=rWt P (Polynomial.C ∘ A.c) a b c +
   rWt P (Polynomial.C ∘ A.c) b c a+rWt P (Polynomial.C ∘ A.c) c a b:=by
 simp only[triangle,rWt,Function.comp_apply,Pi.zero_apply ]
 rw[rWr hu hv (Polynomial.C _),rWr hu hv (Polynomial.C _),
  rWr hu hv (Polynomial.C _)]
 simp only[Frame.c,map_sub,map_add,map_mul]
 ring
theorem rWy(P:Panel)(a b c:L):
  (rWt P 0 a b c).natDegree≤d₀+3*(ht P-4*d₀):=by
 refine(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
 refine(Nat.add_le_add (Polynomial.natDegree_mul_le.trans
  (Nat.add_le_add (dU9 (f:=0) (by simp) a _) (dU9 (f:=0) (by simp) b _)))
  (dU9 (f:=0) (by simp) c _)).trans ?_
 have hc:=rWf P
 have ht:=nrM P
 unfold d₀ at *
 omega
theorem rWw(P:Panel)(a b c:L):
  (triangle P a b c).natDegree≤d₀+3*(ht P-4*d₀):=
 Polynomial.natDegree_add_le_of_degree_le
  (Polynomial.natDegree_add_le_of_degree_le (rWy ..)
   (rWy ..)) (rWy ..)
end
/- QuartzAxisCount -/
section
variable{P:Panel}{A:I→Frame}{q:I→ℕ}
def rWA(n:ℕ):=((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0)) +
 (if 4≤n then 1 else 0)+(if 4≤n then 1 else 0)
theorem Frame.rWx(A:Frame){n:ℕ}(hq:a9b^n∣A.shift P)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(a b c:L):
  (Polynomial.X-Polynomial.C A.α)^(rWA n) ∣
   rWt P (Polynomial.C ∘ A.c) a b c:=by
 have h₁:a9b^((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0))∣A.shift (tip P):=by
  by_cases hh:5≤n
  · rw[ite_eq_left (show 3≤n by omega),ite_eq_left hh]
    exact A.tip_dvd₅ hv ((pow_dvd_pow _ hh).trans hq)
  rw[ite_eq_right hh,add_zero]
  split
  · rename_i ht
    exact A.tip_dvd₃ hv ((pow_dvd_pow _ ht).trans hq)
  · rw[pow_zero];exact one_dvd _
 have h₂:a9b^(if 4≤n then 1 else 0)∣A.shift (crown P):=by
  split
  · rename_i ht
    exact A.rWd hv ((pow_dvd_pow _ ht).trans hq)
  · rw[pow_zero];exact one_dvd _
 rw[rWA,pow_add,pow_add]
 refine dvd_mul_of_dvd_right (mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_) _
 · exact A.a7c Polynomial.eval_C h₁
 · exact A.nr6 h₂ (rWe hu)
 · exact A.nr6 h₂ (rWe hu)
theorem rWz(q:I→ℕ):
  ∑i,rWA (q i)=cnt q 3+cnt q 5+cnt q 4+cnt q 4:=by
 unfold rWA cnt
 rw[sum_add_distrib,sum_add_distrib,sum_add_distrib]
 simp only[Finset.card_filter]
theorem rWk{R:Polynomial L}(ha:Function.Injective fun i=>(A i).α)
  (hn:R≠0)(m:I→ℕ)
  (hm:∀i,(Polynomial.X-Polynomial.C (A i).α)^(m i)∣R):
  ∑i,m i≤R.natDegree:=by
 let b (i:I):=(Polynomial.X-Polynomial.C (A i).α)^m i
 have hd:(∏i,b i)∣R:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hd':=Polynomial.natDegree_le_of_dvd hd hn
 rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hd'
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem rWu(hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1){a b c:L}
  (hn:triangle P a b c≠0):
  cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀):=by
 rw[←rWz]
 refine(rWk ha hn _ ?_).trans (rWw ..)
 intro i
 rw[rWv (A i) hu hv]
 have ht:=(A i).rWx (hh.acv i) hu hv
 exact dvd_add (dvd_add (ht ..) (ht ..)) (ht ..)
end
end a6H
end a6I
end
/- QuartzWideNumbers -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace a6H
namespace d5j
def depth:ℕ:=76*target
theorem rV8:area 103 25 76=56901 :=Kq
theorem area₂:area 99 24 74=52075 :=Kq
theorem area₃:area 99 24 73=50525 :=Kq
theorem area₄:area 99 24 72=49000 :=Kq
theorem area₅:area 99 24 71=47500 :=Kq
theorem rWh:aAM 103 25 depth=14321375328 :=Kq
theorem rWj:aAM 99 24 (depth-4*d₀)=12735749450 :=Kq
theorem rWb:kcB 97 24=2150 :=Kq
end d5j
end a6H
end
section
namespace a6H
/- QuartzWideShape -/
section
namespace d5j
def aXv:Scheme:=⟨103,25,fun _=>76⟩
theorem d5i{B w L x:ℕ}(h:x+d₀*B≤L):
  aAM B w (L-x)+kcB B w*x=aAM B w L:=by
 rw[aAM,aAM,kcB,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←Nat.left_distrib]
 have hu:i≤B:=Nat.le_of_lt_succ (mem_range.mp hi)
 have hd:=Nat.mul_le_mul_left d₀ hu
 exact congrArg (fun r=>(min i w+1)*r) (by omega:L-x-d₀*i+x=L-d₀*i)
theorem rWi{x:ℕ}(hx:x≤268700):
  aAM 99 24 (depth-(4*d₀+x))+2156*x≤12735749450:=by
 have he:=d5i (B:=97) (w:=24) (L:=depth-4*d₀)
  (x:=x) (by unfold depth target d₀;omega)
 rw[rWb,Nat.sub_sub] at he
 rw[←rWj]
 have cut (y:ℕ):aAM 99 24 y=aAM 97 24 y +
   25*(y-d₀*98)+25*(y-d₀*99):=by
  unfold aAM
  rw[sum_range_succ,sum_range_succ]
  rfl
 rw[cut,cut (depth-4*d₀)]
 unfold depth target d₀ at *
 omega
end d5j
end
/- QuartzAxisLayer -/
section
namespace ajz
variable{B w L₀ e x y H:ℕ}
theorem linear(h:d₀*B≤L₀):
  aAM B w L₀+d₀*weights B w=kcB B w*L₀:=by
 rw[aAM,kcB,weights,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 have hi':=(Nat.mul_le_mul_left d₀ (show i≤B from
  Nat.le_of_lt_succ (mem_range.mp hi))).trans h
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib,Nat.sub_add_cancel hi']
theorem aha(h:d₀*B≤L₀)(he:e≤d₀):
  aAM B w (L₀-e)+kcB B w*e≤aAM B w L₀+(w+1)*e:=by
 cases B with
 | zero=>
  simp only[aAM,kcB,zero_add,sum_range_one,min_eq_left (Nat.zero_le _),Nat.mul_zero,
   Nat.sub_zero,Nat.one_mul]
  exact Nat.add_le_add (Nat.sub_le ..) (Nat.le_mul_of_pos_left e (Nat.succ_pos _))
 | succ B=>
  have hs:=d5j.d5i (w:=w) (B:=B) (x:=e) (L:=L₀)
   (by rw[Nat.mul_succ] at h;omega)
  have hb:=Nat.mul_le_mul_right e (Nat.add_le_add_right (min_le_right (B+1) w) 1)
  have hl:=Nat.mul_le_mul_left (min (B+1) w+1)
   (Nat.sub_le_sub_right (Nat.sub_le L₀ e) (d₀*(B+1)))
  unfold aAM kcB at *
  rw[sum_range_succ _ (B+1),sum_range_succ _ (B+1),sum_range_succ _ (B+1),Nat.add_mul _ _ e]
  omega
theorem cut(hb:4≤B)(hw:1≤w)(hd:d₀*B+x≤L₀)(hy:y≤d₀)
  (hh:4*d₀+x+y≤H):
  aAM (B-4) (w-1) (L₀-H)+d₀*weights (B-4) (w-1) +
    kcB (B-4) (w-1)*(4*d₀+x+y)≤kcB (B-4) (w-1)*L₀+w*y:=by
 have hh':4*d₀+x≤L₀:=by unfold d₀ at *;omega
 have hd':d₀*(B-4)≤L₀-(4*d₀+x):=by
  rw[Nat.mul_sub]
  unfold d₀ at *
  omega
 have h₁:=aha (w:=w-1) hd' hy
 have h₂:=linear (w:=w-1) hd'
 have h₃:aAM (B-4) (w-1) (L₀-H)≤aAM (B-4) (w-1) (L₀-(4*d₀+x)-y):=by
  rw[Nat.sub_sub]
  exact a7V (Nat.sub_le_sub_left hh _)
 have he:kcB (B-4) (w-1)*(L₀-(4*d₀+x))+kcB (B-4) (w-1)*(4*d₀+x) =
   kcB (B-4) (w-1)*L₀:=by rw[←Nat.left_distrib,Nat.sub_add_cancel hh']
 rw[Nat.sub_add_cancel hw] at h₁
 rw[Nat.mul_add _ _ y]
 omega
end ajz
end
end a6H
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzAxisPlate -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace a6H
namespace ajz
section
structure Plate where
 B:ℕ
 w:ℕ
 m:ℕ
 u:ℕ
 s:ℕ
 μ:ℕ
 lo:ℕ
 hi:ℕ
 C:ℕ
 H:ℕ
 c:ℕ
 t:ℕ
 f:ℕ
 e:ℕ
 F:ℕ
 v:ℕ
 y:ℕ
 p:ℕ
namespace Plate
variable(d:Plate)
def aXv(q:I→ℕ):=av2 q d.B d.w d.m d.u
def depth(k:ℕ):=d.m*target+d.u*(k-d.μ)
def jet:=d.B+3*d.w
def dropped:=(d.hi+d.μ)/(d.μ+1)
def total(k:ℕ):=agI*d.f+k*d.e
def small(k:ℕ):=agI*d.F+k*d.p
def cfr:Prop:=
 4≤d.B∧d.B≤200∧1≤d.w∧1≤d.s∧5≤d.u∧d.jet≤448 ∧
 d.f+d.e+d.F+d.p≤10000000 ∧
 (10000+89000*(d.jet-1))*(d.s+d.w)+10000*d.dropped≤10000*391970
def Match:Prop:=
 kcB d.B d.w=d.C∧weights d.B d.w=d.H ∧
 kcB (d.B-4) (d.w-1)=d.c∧weights (d.B-4) (d.w-1)=d.t ∧
 area d.B d.w d.m=d.f∧area d.B d.w (d.m+d.u)=d.f+d.e ∧
 area (d.B-4) (d.w-1) (d.m-2)=d.F ∧
 area (d.B-4) (d.w-1) (d.m-3)+d.v=d.F ∧
 area (d.B-4) (d.w-1) (d.m-4)+d.v+d.y=d.F ∧
 area (d.B-4) (d.w-1) (d.m+d.u-5)+d.v+d.y=d.F+d.p
def ajS(r a b k x δ h:ℕ):Prop:=
 d.s*(d.total k+d₀*d.H)+r*(d.c*h+d.w*(2*δ+(d₀*d.B+x-h))+a*d.v+b*d.y)+1000000 ≤
 d.s*(d.C*h)+r*(d.small k+d₀*d.t+d.c*(4*d₀+x+δ))
def Valid:Prop:=
 ∀(a b k x δ h:ℕ),
  d.lo≤k→k≤d.hi→a≤agI→a+k≤214939+d.μ+x →
  b≤x+δ→a+k+2*b≤d₀+3*x+2*δ→x≤131073+k →
  (δ=0∨x=131073+k)→(325<k∨b≤100000∨136000≤x+δ)→d.m*target+d.u*k≤h+d.u*d.μ →
  d₀*d.B≤h∧d₀*d.B+x≤h+d₀∧d.ajS d.s a b k x δ h∧d.ajS (d.s-1) a b k x δ h
theorem r8e(hm:d.Match)(i:ℕ):
  area d.B d.w (d.m+if 5≤ i then d.u else 0)=d.f+if 5≤ i then d.e else 0:=by
 split
 · exact hm.2.2.2.2.2.1
 · simp only[Nat.add_zero,hm.2.2.2.2.1]
theorem r8L(hm:d.Match){i:ℕ}(hi:i≤5):
  d.F+(if 5≤ i then d.p else 0) ≤
   area (d.B-4) (d.w-1) (d.m+(if 5≤ i then d.u else 0)-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0):=by
 obtain⟨_,_,_,_,_,_,h₂,h₃,h₄,h₅⟩:=hm
 by_cases h:i≤2
 · simp only[ite_eq_right (show ¬5≤ i by omega),
    ite_eq_right (show ¬3≤ i by omega),ite_eq_right (show ¬4≤ i by omega),
    Nat.add_zero,←h₂]
   exact a5l.nrV (Nat.sub_le_sub_left h _)
 rcases show i=3∨i=4∨i=5 by omega with rfl|rfl|rfl
 · simpa using h₃.ge
 · simpa using h₄.ge
 · simpa using h₅.ge
theorem r8l(hs:d.cfr)(hm:d.Match){i:ℕ}(hi:i≤5):
  area d.B d.w (d.m+if 5≤ i then d.u else 0) +
   area (d.B-4) (d.w-1) (d.m+(if 5≤ i then d.u else 0)-i)≤10000000:=by
 have hu:=hs.2.2.2.2.1
 have hb:=hs.2.2.2.2.2.2.1
 have hh:=hm.2.2.2.2.2.2.2.2.2
 rw[d.r8e hm]
 have hd:d.m+(if 5≤ i then d.u else 0)-i≤d.m+d.u-5:=by
  split<;>omega
 have ht:=a5l.nrV (B:=d.B-4) (w:=d.w-1) hd
 exact(Nat.add_le_add (show d.f+(if 5≤ i then d.e else 0)≤d.f+d.e by split<;>omega) ht).trans (by omega)
end Plate
end
namespace Plate
section
variable(d:Plate)
/- QuartzAxisFee -/
section
theorem fee(hm:d.Match)(q:I→ℕ):
  (d.aXv q).a7H=d.total (cnt q 5):=by
 simp only[Scheme.a7H,aXv,av2,d.r8e hm,sum_add_distrib,
  ←sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
 rfl
theorem r8M{ι:Type} [Fintype ι](f g:ι→ℕ){M:ℕ}
  (h:∀i,f i+g i≤M):(∑i,f i)+(∑i,g i)≤Fintype.card ι*M:=by
 rw[←sum_add_distrib]
 refine(sum_le_sum (s:=univ) (fun i _=>h i)).trans ?_
 rw[sum_const,smul_eq_mul,card_univ]
theorem r8N{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)(hs:d.cfr)(hm:d.Match){q:ι→ℕ}(hq:∀i,q i≤5):
  (∑i,area d.B d.w (d.m+if 5≤q i then d.u else 0)) +
  (∑i,area (d.B-4) (d.w-1) (d.m+(if 5≤q i then d.u else 0)-q i)) ≤
   262144*10000000:=by
 rw[←hi]
 exact r8M _ _ (fun i=>d.r8l hs hm (hq i))
theorem kBH(hs:d.cfr)(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  (d.aXv q).a7H+(d.aXv q).a8R q≤262144*10000000:=by
 simp only[Scheme.a7H,Scheme.a8R,aXv,av2]
 exact d.r8N (by rw[IRSProfile.card_index]) hs hm hq
theorem r8f{ι:Type} [Fintype ι](hi:Fintype.card ι=agI)(hm:d.Match){q:ι→ℕ}
  (hq:∀i,q i≤5):
  agI*d.F+(univ.filter fun i=>5≤q i).card*d.p ≤
   (∑i,area (d.B-4) (d.w-1) (d.m+(if 5≤q i then d.u else 0)-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>d.r8L hm (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem r8g(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  d.small (cnt q 5)≤(d.aXv q).a8R q+cnt q 3*d.v+cnt q 4*d.y:=by
 simp only[small,cnt,Scheme.a8R,aXv,av2]
 exact d.r8f (by rw[IRSProfile.card_index]) hm hq
theorem trim{a b k H μ:ℕ}(ha:a≤agI)(hb:b≤agI)
  (hc:a+k≤214939+μ+H)(hd:a+k+b+b≤d₀+3*H)(hf:b≤H):
  ∃x δ:ℕ,x+δ≤H∧δ≤d₀ ∧
   a+k≤214939+μ+x∧b≤x+δ∧a+k+2*b≤d₀+3*x+2*δ∧x≤131073+k ∧
   (δ=0∨x=131073+k)∧min H 136000≤x+δ:=by
 unfold agI d₀ at *
 by_cases he:H≤131073+k
 · exact⟨H,0,by omega⟩
 · exact⟨131073+k,max b (min H 136000)-(131073+k),by omega⟩
end
/- QuartzAxisCheck -/
section
namespace r7Z
theorem pf6(b w h:ℕ):
  kcB b w*h≤aAM b w h+d₀*weights b w:=by
 rw[aAM,kcB,weights,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib]
 exact Nat.mul_le_mul_left _ (by omega)
theorem r8c{i h H:ℕ}(w:ℕ)(hh:d₀*i+H≤h):
  (min i w+1)*(h-H-d₀*i)+d₀*(i*(min i w+1))+(min i w+1)*H =
   (min i w+1)*h:=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib,←Nat.left_distrib]
 congr 1
 omega
theorem r8d(b w h H:ℕ):
  (min b w+1)*(h-H-d₀*b)+d₀*(b*(min b w+1))+(min b w+1)*H ≤
   (min b w+1)*h+(w+1)*(d₀*b+H-h):=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*b),←Nat.left_distrib,←Nat.left_distrib]
 have he:h-H-d₀*b+d₀*b+H=h+(d₀*b+H-h):=by omega
 rw[he,mul_add]
 exact Nat.add_le_add_left
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_right b w) _)) _
theorem r8j{b w h H:ℕ}(hh:d₀*b+H≤h+d₀):
  aAM b w (h-H)+d₀*weights b w+kcB b w*H ≤
   kcB b w*h+(w+1)*(d₀*b+H-h):=by
 rw[aAM,kcB,weights,mul_sum,sum_mul,sum_mul,
  ←sum_add_distrib,←sum_add_distrib,sum_range_succ,sum_range_succ]
 conv_rhs=>rw[add_assoc]
 refine Nat.add_le_add (le_of_eq (sum_congr rfl fun i hi=>r8c w ?_))
  (r8d ..)
 have hi':=Nat.mul_le_mul_left d₀ (mem_range.mp hi)
 rw[Nat.mul_succ] at hi'
 omega
/-- A second terminal column can be short when the requested height is small.
Its exact deficit is the excess of the first deficit over one degree step. -/
theorem r8i{b w h H:ℕ}(hh:d₀*b+H≤h+d₀+d₀):
  aAM b w (h-H)+d₀*weights b w+kcB b w*H ≤
   kcB b w*h+(w+1)*((d₀*b+H-h)+(d₀*b+H-h-d₀)):=by
 cases b with
 | zero=>
  have ht:=r8d 0 w h H
  have ha:=Nat.zero_le ((w+1)*(d₀*0+H-h-d₀))
  simp only[aAM,kcB,weights,sum_range_succ,sum_range_zero,zero_add]
  linarith only[ht,ha]
 | succ b=>
  have hc:d₀*b+H≤h+d₀:=by
   rw[Nat.mul_succ] at hh
   omega
  have hl:=r8j (w:=w) hc
  have ht:=r8d (b+1) w h H
  have hs:d₀*(b+1)+H-h-d₀=d₀*b+H-h:=by
   rw[Nat.mul_succ]
   omega
  rw[hs]
  simp only[aAM,kcB,weights,sum_range_succ] at hl ⊢
  linarith only[hl,ht]
theorem r8k{b w h x H:ℕ}(hb:4≤b)(hw:1≤w)
  (hh:d₀*b+x≤h+d₀+d₀)(hx:4*d₀+x≤H):
  aAM (b-4) (w-1) (h-H)+d₀*weights (b-4) (w-1) +
   kcB (b-4) (w-1)*(4*d₀+x) ≤
    kcB (b-4) (w-1)*h+w*((d₀*b+x-h)+(d₀*b+x-h-d₀)):=by
 have he:d₀*(b-4)+(4*d₀+x)=d₀*b+x:=by
  rw[←add_assoc,Nat.mul_comm 4,←Nat.mul_add,Nat.sub_add_cancel hb]
 have hl:=r8i (w:=w-1) (show d₀*(b-4)+(4*d₀+x)≤h+d₀+d₀ by rwa[he])
 rw[Nat.sub_add_cancel hw,he] at hl
 exact(Nat.add_le_add_right (Nat.add_le_add_right
  (a7V (Nat.sub_le_sub_left hx _)) _) _).trans hl
end r7Z
theorem interior(hs:d.cfr)(hm:d.Match)
  {q:I→ℕ}(hq:∀i,q i≤5){H x δ h r:ℕ}
  (hd0:d₀*d.B≤h)(hd:d₀*d.B+x≤h+d₀)(hy:δ≤d₀)(hh:4*d₀+x+δ≤H)
  (hb:d.ajS r (cnt q 3) (cnt q 4) (cnt q 5) x δ h):
  d.s*(d.aXv q).a7H+r*aAM (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*aAM d.B d.w h+r*(d.aXv q).a8R q:=by
 have hcut:=r7Z.r8k hs.1 hs.2.2.1
  (show d₀*d.B+(x+δ)≤h+d₀+d₀ by omega) (show 4*d₀+(x+δ)≤H by omega)
 have hoff:(d₀*d.B+(x+δ)-h)+(d₀*d.B+(x+δ)-h-d₀)≤2*δ+(d₀*d.B+x-h):=by omega
 have hc:=hcut.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d.w hoff) _)
 rw[←Nat.add_assoc (4*d₀) x δ] at hc
 rw[hm.2.2.1,hm.2.2.2.1] at hc
 have hl:=linear (w:=d.w) hd0
 rw[hm.1,hm.2.1] at hl
 have hm':=d.r8g hm hq
 rw[d.fee hm]
 unfold ajS at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  congrArg (d.s * ·) hl]
theorem combine{s E e L M F G B:ℕ}(hs:1≤ s)(hE:2130706434≤E)
  (he:e≤E)(hb:B≤200)(hf:F+G≤262144*10000000)
  (h₀:s*F+s*M+1000000≤ s*L+s*G)
  (h₁:s*F+(s-1)*M+1000000≤ s*L+(s-1)*G):
  (s*E-e)*M+(s*E+B)*F<s*E*L+(s*E-e-B)*G:=by
 have h₂:e≤ s*E:=he.trans (Nat.le_mul_of_pos_left E hs)
 have h₃:(s*E-e)*G≤(s*E-e-B)*G+B*G:=by
  rw[Nat.sub_mul (s*E-e) B G]
  omega
 have h₄:B*(F+G)<1000000*E:=
  (Nat.mul_le_mul hb hf).trans_lt (by omega)
 have h₅:=Nat.mul_le_mul_left (E-e) h₀
 have h₆:=Nat.mul_le_mul_left e h₁
 zify [hs,h₂,he] at h₅ h₆ h₃ h₄ ⊢
 linarith only[h₃,h₄,h₅,h₆]
theorem rate{E n s w m D R:ℕ}(hE:2130706434≤E)(hn:n≤448)
  (hc:(10000+89000*(n-1))*(s+w)+10000*m≤10000*391970)
  (hd:D≤ m*E)
  (hr:10000*R≤10000*n+10000*(s*E+w*E+n)+89000*(n-1)*(s*E+w*E+n)):
  D+R≤391972*E:=by
 have hl:=Nat.mul_le_mul_right E hc
 have hx:=Nat.mul_le_mul
  (show 10000+89000*(n-1)≤10000+89000*450 by omega) hn
 linarith only[hl,hr,hx,hn,hd,hE]
theorem fui(a b:ℕ):a≤a-b+b:=by omega
theorem budget{q:I→ℕ}{E e H:ℕ}(hs:d.cfr)(hm:d.Match)(hv:d.Valid)
  (hq:∀i,q i≤5)(hl:d.lo≤cnt q 5)(hh:cnt q 5≤d.hi)
  (hE:2130706434≤E)(he:e≤E)(hH:4*d₀≤H)
  (hc:cnt q 3+cnt q 5≤214939+d.μ+(H-4*d₀))
  (ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(H-4*d₀))
  (hb:cnt q 4≤H-4*d₀)
  (hsplit:325<cnt q 5∨cnt q 4≤100000∨136000≤H-4*d₀):
  let h:=d.depth (cnt q 5)
  (d.s*E-e)*aAM (d.B-4) (d.w-1) (h-H)+(d.s*E+d.B)*(d.aXv q).a7H <
   d.s*E*aAM d.B d.w h+(d.s*E-e-d.B)*(d.aXv q).a8R q:=by
 obtain⟨x,δ,hx,hδ,hh₁,hh₂,hh₃,hh₄,hh₅,hh₆⟩:=trim (nr5 ..) (nr5 ..) hc ha hb
 have hh':4*d₀+x+δ≤H:=by
  rw[Nat.add_assoc]
  exact(Nat.add_le_add (le_refl _) hx).trans (Nat.add_sub_of_le hH).le
 have he':d.m*target+d.u*cnt q 5≤d.depth (cnt q 5)+d.u*d.μ:=by
  unfold depth
  rw[Nat.mul_sub,Nat.add_assoc]
  exact Nat.add_le_add_left (fui _ _) _
 obtain⟨hd0,hd,h₁,h₂⟩:=hv _ _ _ _ _ _ hl hh (nr5 ..) hh₁ hh₂ hh₃ hh₄ hh₅ (by
  rcases hsplit with k | b | t
  · exact .inl k
  · exact .inr (.inl b)
  · exact .inr (.inr ((le_min t le_rfl).trans hh₆))) he'
 exact combine hs.2.2.2.1 hE he hs.2.1 (d.kBH hs hm hq)
  (d.interior hs hm hq hd0 hd hδ hh' h₁) (d.interior hs hm hq hd0 hd hδ hh' h₂)
end
end
/- QuartzAxisPrice -/
section
variable(d:Plate){A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
theorem gap{k:ℕ}(hk:k≤d.hi):k≤(d.μ+1)*d.dropped:=by
 have hh:=Nat.div_add_mod (d.hi+d.μ) (d.μ+1)
 have ht:(d.hi+d.μ)%(d.μ+1)<d.μ+1:=Nat.mod_lt (d.hi+d.μ) (Nat.succ_pos d.μ)
 unfold dropped
 omega
theorem discard(hh:Exact A P q)(hi:Irreducible P)(hu:a7P P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)
  (hf:a6K f Γ P)(hk:cnt q 5≤d.hi):
  (bad₄ d.μ A q f Γ).card≤d.dropped*E:=by
 apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.μ)
 rw[←Nat.mul_assoc]
 exact(bad₄_price hh hi hu hv he hf).trans (Nat.mul_le_mul_right E (d.gap hk))
theorem simple(hs:d.cfr){D:ℕ}(hd:D≤d.dropped*E)(hE:2130706434≤E)
  (hg:a6B A f Γ)(hn:P≠0)(hv:degreeOf 1 P=0)
  (hu:a7P P≤2)(he:degreeOf 3 P≤E)(hf:a6K f Γ P):
  D+Γ.card≤391972*E:=by
 refine rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd ?_
 have hn':2≤d.jet:=by
  have:=hs.1
  unfold jet
  omega
 have hw:E≤d.s*E+d.w*E:=
  (Nat.le_mul_of_pos_left _ hs.2.2.2.1).trans (Nat.le_add_right ..)
 have hc:=hg.values (Subset.refl _) hn hv ((nqx _).trans hu) he
  (by decide) (by decide) hf
 exact hc.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hn')
  (Nat.mul_le_mul_left _ (Nat.add_le_add hw hn'))) (Nat.mul_le_mul
   (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn' _)) (Nat.add_le_add hw hn')))
theorem alf(hs:d.cfr)(hm:d.Match)(hv':d.Valid)
  (hq:∀i,q i≤5)(hl:d.lo≤cnt q 5)(hk:cnt q 5≤d.hi)
  (hE:2130706434≤E)(he:degreeOf 3 P+4≤E)
  (hg:a6B A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (hf:a6K f Γ P)(ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀))
  (hsplit:325<cnt q 5∨cnt q 4≤100000∨136000≤ht P-4*d₀)
  (ht:∀z∈Γ,lost₄ A (f z) (label z) q≤d.μ)
  {D:ℕ}(hd:D≤d.dropped*E):
  D+Γ.card≤391972*E:=by
 have hs':degreeOf 3 (tip P)≤E:=
  (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((nud P).trans (by omega)))
 by_cases h₁:a6K f Γ (crown P)
 · exact d.simple hs hd hE hg (rWg hb)
    (Nat.eq_zero_of_le_zero ((a7h _).trans (rWe hu.le).le))
    ((rWe hu.le).le.trans (by decide)) ((degreeOf_pderiv_le ..).trans hs') h₁
 by_cases h₂:a6K f Γ (tip P)
 · have hn:tip P≠0:=fun hz=>rWg hb (by rw[crown,hz,map_zero])
   exact d.simple hs hd hE hg hn (rWs hv.le)
    ((nrL P).trans (by omega)) hs' h₂
 unfold a6K at h₁ h₂
 push Not at h₁ h₂
 obtain⟨z,hz,h₁⟩:=h₁
 obtain⟨y,hy,h₂⟩:=h₂
 have hc:=tip_cap₅ hh hg.injective (hg.degree y hy) h₂ hv.le (hg.akt y hy) (ht y hy)
 have hl':=rWc hh hg.injective (hg.degree z hz) h₁ hu.le hv.le
 have hm':=d.budget hs hm hv' hq hl hk hE (show degreeOf 3 P≤E by omega)
  (rWp hu) hc ha hl' hsplit
 apply rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd
 exact hg.aL8 hi hu hv hh hf (by omega:degreeOf 3 P≤E)
  (p:=d.aXv q) ⟨hs.1,hs.2.2.1⟩ hs.2.2.2.2.2.1
  (fun z hz=>rWn (hg.akt z hz) (ht z hz) d.B d.w d.m d.u) hm'
theorem agx(hs:d.cfr)(hm:d.Match)(hv':d.Valid)
  (hq:∀i,q i≤5)(hl:d.lo≤cnt q 5)(hk:cnt q 5≤d.hi)
  (hE:2130706434≤E)(he:degreeOf 3 P+4≤E)
  (hg:a6B A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (hf:a6K f Γ P)(ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀))
  (hsplit:325<cnt q 5∨cnt q 4≤100000∨136000≤ht P-4*d₀):
  Γ.card≤391972*E:=by
 let Δ:=Γ.filter fun z=> ¬d.μ<lost₄ A (f z) (label z) q
 have hΔ:Δ⊆Γ:=filter_subset ..
 have ht:∀z∈Δ,lost₄ A (f z) (label z) q≤d.μ:=
  fun _ hz=>le_of_not_gt (mem_filter.mp hz).2
 have hc:=d.alf hs hm hv' hq hl hk hE he (hg.mono hΔ) hh hi hu hv hb
  (fun z hz=>hf z (hΔ hz)) ha hsplit ht (d.discard hh hi hu.le hv he hf hk)
 have hsize:(bad₄ d.μ A q f Γ).card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 exact hsize ▸ hc
end
end Plate
end ajz
end a6H
end
section
namespace a6H
namespace ajz
/- QuartzAxisNumOne -/
section
def r8z:Plate:=⟨119,34,88,60,166,1,0,325,3605,243355,3383,220796,98382,191825,91470,2359,2327,176211⟩
theorem r8B:r8z.cfr:=by unfold Plate.cfr;decide+kernel
theorem r8A:r8z.Match:=by unfold Plate.Match;decide+kernel
theorem r8C:r8z.Valid:=by
 simp only[Plate.Valid,Plate.ajS,Plate.total,Plate.small,agI,d₀,target,r8z]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 omega
def r8v:Plate:=⟨118,33,87,212,170,0,325,1350,3485,232730,3267,210859,93873,715412,87172,2275,2243,666985⟩
theorem r8x:r8v.cfr:=by unfold Plate.cfr;decide+kernel
theorem r8w:r8v.Match:=by unfold Plate.Match;decide+kernel
theorem r8y:r8v.Valid:=by
 simp only[Plate.Valid,Plate.ajS,Plate.total,Plate.small,agI,d₀,target,r8v]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 omega
end
/- QuartzAxisNumTwo -/
section
def r8H:Plate:=⟨92,27,67,200,191,0,1350,6500,2226,116508,2052,102807,45387,432447,41298,1402,1376,396297⟩
theorem r8J:r8H.cfr:=by unfold Plate.cfr;decide+kernel
theorem r8I:r8H.Match:=by unfold Plate.Match;decide+kernel
theorem r8K:r8H.Valid:=by
 simp only[Plate.Valid,Plate.ajS,Plate.total,Plate.small,agI,d₀,target,r8H]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 omega
end
/- QuartzAxisNumThree -/
section
def r8D:Plate:=⟨117,29,81,196,157,4,6500,18500,3105,203030,2900,183135,72950,584105,67280,1885,1856,542126⟩
theorem r8F:r8D.cfr:=by unfold Plate.cfr;decide+kernel
theorem r8E:r8D.Match:=by unfold Plate.Match;decide+kernel
theorem r8G:r8D.Valid:=by
 simp only[Plate.Valid,Plate.ajS,Plate.total,Plate.small,agI,d₀,target,r8D]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 omega
end
/- QuartzAxisNumFour -/
section
def r8r:Plate:=⟨147,34,93,168,117,6,18500,47000,4585,374185,4335,344080,111335,711165,103802,2533,2499,666910⟩
theorem r8t:r8r.cfr:=by unfold Plate.cfr;decide+kernel
theorem r8s:r8r.Match:=by unfold Plate.Match;decide+kernel
theorem r8u:r8r.Valid:=by
 simp only[Plate.Valid,Plate.ajS,Plate.total,Plate.small,agI,d₀,target,r8r]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 omega
end
/- QuartzAxisNumFive -/
section
def r8n:Plate:=⟨75,19,44,54,240,6,47000,262144,1330,55860,1197,47595,13910,60570,12084,627,608,52877⟩
theorem r8p:r8n.cfr:=by unfold Plate.cfr;decide+kernel
theorem r8o:r8n.Match:=by unfold Plate.Match;decide+kernel
theorem r8q:r8n.Valid:=by
 simp only[Plate.Valid,Plate.ajS,Plate.total,Plate.small,agI,d₀,target,r8n]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 omega
end
end ajz
end a6H
end
end
section
/- QuartzAxisFinish -/
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace ajz
theorem choose{k:ℕ}(hk:k≤agI):
  ∃d:Plate,d.cfr∧d.Match∧d.Valid∧d.lo≤k∧k≤d.hi:=by
 by_cases hp:k≤325
 · exact⟨r8z,r8B,r8A,r8C,
   (show 0≤k by omega),hp⟩
 by_cases h0:k≤1350
 · exact⟨r8v,r8x,r8w,r8y,
   (show 325≤k by omega),h0⟩
 by_cases h1:k≤6500
 · exact⟨r8H,r8J,r8I,r8K,
   (show 1350≤k by omega),h1⟩
 by_cases h2:k≤18500
 · exact⟨r8D,r8F,r8E,r8G,
   (show 6500≤k by omega),h2⟩
 by_cases h3:k≤47000
 · exact⟨r8r,r8t,r8s,r8u,
   (show 18500≤k by omega),h3⟩
 exact⟨r8n,r8p,r8o,r8q,
  (show 47000≤k by omega),hk⟩
end ajz
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
 {Γ:Finset K}{E:ℕ}
theorem a6B.r8m(hg:a6B A f Γ)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hf:a6K f Γ P)(hq:∀i,q i≤5)(hh:Exact A P q)
  (ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀))
  (hsplit:325<cnt q 5∨cnt q 4≤100000∨136000≤ht P-4*d₀):
  Γ.card≤391972*E:=by
 obtain⟨d,hs,hm,hy,hl,hk⟩:=ajz.choose (nr5 q 5)
 exact d.agx hs hm hy hq hl hk hE he hg hh hi hu hv hb hf ha hsplit
end a6H
end
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
namespace r8a
/- QuartzAxisSeven -/
section
abbrev nux(e:ℕ):=Fin 7×Fin (e+1)
variable{e:ℕ}
section Algebra
variable{R:Type} [CommRing R]
def jets(u v:R):Fin 7→R:= ![1,u,u^2,v,u*v,u^3,u^4]
def entry(e:ℕ)(u v z:R)(i:nux e):=z^(i.2:ℕ)*jets u v i.1
def coef(P:nux e→R)(z:R)(i:Fin 7):= ∑k:Fin (e+1),P (i,k)*z^(k:ℕ)
def r8O(P:nux e→R)(u v z:R):=
 coef P z 0+coef P z 1*u+coef P z 2*u^2+coef P z 3*v+coef P z 4*(u*v)+coef P z 5*u^3+coef P z 6*u^4
theorem nuZ(P:nux e→R)(u v z:R):
  ∑i,P i*entry e u v z i=r8O P u v z:=by
 rw[Fintype.sum_prod_type]
 have h (i:Fin 7):
   (∑k,P (i,k)*entry e u v z (i,k))=coef P z i*jets u v i:=by
  simp only[entry,coef,sum_mul,mul_assoc]
 simp_rw [h]
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_six]
 change coef P z 0*1+_+_+_+_+_+_=_
 rw[mul_one]
 rfl
theorem nu0{S:Type} [CommRing S](j:R →+* S)(u v z:R)(i:nux e):
  j (entry e u v z i)=entry e (j u) (j v) (j z) i:=by
 have h (a:Fin 7):j (jets u v a)=jets (j u) (j v) a:=by
  fin_cases a<;>simp[jets]
 rw[entry,entry,map_mul,map_pow,h]
def center(P:nux e→R)(y:R)(i:nux e):=
 ![P (0,i.2)+P (1,i.2)*y+P (2,i.2)*y^2+P (5,i.2)*y^3+P (6,i.2)*y^4,
  P (1,i.2)+2*P (2,i.2)*y+3*P (5,i.2)*y^2+4*P (6,i.2)*y^3,P (2,i.2)+3*P (5,i.2)*y+6*P (6,i.2)*y^2,
  P (3,i.2)+P (4,i.2)*y,P (4,i.2),P (5,i.2)+4*P (6,i.2)*y,P (6,i.2)] i.1
theorem nuM{P:nux e→R}(hn:P≠0)(y:R):center P y≠0:=by
 intro hz
 apply hn
 funext i
 obtain⟨a,k⟩:=i
 have h₆:P (6,k)=0:=congrFun hz (6,k)
 have h₅:P (5,k)+4*P (6,k)*y=0:=congrFun hz (5,k)
 simp only[h₆,mul_zero,zero_mul,add_zero] at h₅
 have h₂:P (2,k)+3*P (5,k)*y+6*P (6,k)*y^2=0:=congrFun hz (2,k)
 simp only[h₅,h₆,mul_zero,zero_mul,add_zero] at h₂
 have h₄:P (4,k)=0:=congrFun hz (4,k)
 have h₁:P (1,k)+2*P (2,k)*y+3*P (5,k)*y^2+4*P (6,k)*y^3=0:=congrFun hz (1,k)
 have h₃:P (3,k)+P (4,k)*y=0:=congrFun hz (3,k)
 simp only[h₂,h₄,h₅,h₆,mul_zero,zero_mul,add_zero] at h₁ h₃
 have h₀:P (0,k)+P (1,k)*y+P (2,k)*y^2+P (5,k)*y^3+P (6,k)*y^4=0:=congrFun hz (0,k)
 simp only[h₁,h₂,h₅,h₆,zero_mul,add_zero] at h₀
 fin_cases a
 · exact h₀
 · exact h₁
 · exact h₂
 · exact h₃
 · exact h₄
 · exact h₅
 · exact h₆
theorem gUH(P:nux e→R)(y u v z:R):
  r8O (center P y) (u-y) v z=r8O P u v z:=by
 have h₀:coef (center P y) z 0=coef P z 0+coef P z 1*y+coef P z 2*y^2+coef P z 5*y^3+coef P z 6*y^4:=by
  simp only[coef,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (0,i)+P (1,i)*y+P (2,i)*y^2+P (5,i)*y^3+P (6,i)*y^4)*z^(i:ℕ)=_
  ring
 have h₁:coef (center P y) z 1=coef P z 1+2*coef P z 2*y+3*coef P z 5*y^2+4*coef P z 6*y^3:=by
  simp only[coef,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (1,i)+2*P (2,i)*y+3*P (5,i)*y^2+4*P (6,i)*y^3)*z^(i:ℕ)=_
  ring
 have h₃:coef (center P y) z 3=coef P z 3+coef P z 4*y:=by
  simp only[coef,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (3,i)+P (4,i)*y)*z^(i:ℕ)=_
  ring
 have h₂:coef (center P y) z 2=coef P z 2+3*coef P z 5*y+6*coef P z 6*y^2:=by
  simp only[coef,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (2,i)+3*P (5,i)*y+6*P (6,i)*y^2)*z^(i:ℕ)=_
  ring
 have h₅:coef (center P y) z 5=coef P z 5+4*coef P z 6*y:=by
  simp only[coef,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (5,i)+4*P (6,i)*y)*z^(i:ℕ)=_
  ring
 have h₆:coef (center P y) z 6=coef P z 6:=rfl
 have h₄:coef (center P y) z 4=coef P z 4:=rfl
 rw[r8O,r8O,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
 ring
end Algebra
theorem nvn{κ:Type}(x y:L)
  (f:κ→ Polynomial L)(a:κ→ L)(P:nux e→a6N)
  (hn:P≠0)(h:∀z,r8O P
   (algebraMap (Polynomial L) a6N (f z))
   (algebraMap (Polynomial L) a6N (f z).derivative) (RatFunc.C (a z))=0):
  ∃Q:nux e→ Polynomial L,(∃i,(Q i).eval x≠0) ∧
  ∀z,r8O Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0:=by
 let M (z:κ):=entry e (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))
 let P':=center P (RatFunc.C y)
 have hv (z:κ): ∑j,P' j*algebraMap (Polynomial L) a6N (M z j)=0:=by
  simp only[M,P',nu0,map_sub,RatFunc.algebraMap_C]
  rw[nuZ,gUH]
  exact h z
 obtain⟨Q,hQ,hw⟩:=normalize M x P' (nuM hn _) hv
 refine⟨Q,hQ,fun z=> ?_⟩
 rw[←nuZ]
 exact hw z
end
/- QuartzCastSeven -/
section
def nu8:Fin 7→ℕ×ℕ:= ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)]
def nu9:Finset (ℕ×ℕ):={(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)}
variable{e:ℕ}{H:Law}
theorem nvb(hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):
  ∀d∈H.support,npM d∈nu9:=by
 intro d hd
 have h₀:=(geM hd).trans hx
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
 simp only[nu9,npM,mem_insert,mem_singleton,Prod.mk.injEq]
 omega
theorem nva(d:ℕ×ℕ)(hd:d∈nu9):∃i:Fin 7,nu8 i=d:=by
 simp only[nu9,mem_insert,mem_singleton] at hd
 rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact⟨3,rfl⟩
 · exact⟨4,rfl⟩
 · exact⟨5,rfl⟩
 · exact⟨6,rfl⟩
def entries(e:ℕ)(H:Law)(j:nux e):=
 (slice H (nu8 j.1).1 (nu8 j.1).2).coeff j.2
theorem nuY(hn:H≠0)(hm:degreeOf 2 H<p)(he:a8L H≤e)
  (hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):entries e H≠0:=by
 intro hz
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 obtain⟨i,hi⟩:=nva _ (nvb hx hl hv d hd)
 have hh:=npZ hm hd
 let P:=slice H (d 0) (d 1)
 have ht:P.natDegree<e+1:=Nat.lt_succ_of_le ((npY ..).trans he)
 apply Polynomial.leadingCoeff_ne_zero.mpr hh
 have hv':entries e H (i,⟨P.natDegree,ht⟩)=0:=congrFun hz _
 simp only[entries,hi,npM] at hv'
 exact hv'
theorem nuW(he:a8L H≤e)(i:Fin 7)(z:K):
  coef (entries e H) (seed z) i=atom H (nu8 i).1 (nu8 i).2 z:=by
 rw[atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((npY ..).trans he)),
  ←Fin.sum_univ_eq_sum_range]
 rfl
theorem nuX(he:a8L H≤e)(hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1)
  (u v:a6N)(z:K):r8O (entries e H) u v (seed z) =
  eval ![u,v,seed z,seed (σ z)] H:=by
 rw[r8O,npJ _ (nvb hx hl hv)]
 simp only[nuW he,nu9,sum_insert (by decide:(0,0) ∉
  ({(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(1,0)∉({(2,0),(0,1),(1,1),(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(2,0)∉({(0,1),(1,1),(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(0,1)∉({(1,1),(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(1,1)∉({(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(3,0)∉({(4,0)}:Finset (ℕ×ℕ))),sum_singleton]
 change atom H 0 0 z+atom H 1 0 z*u+atom H 2 0 z*u^2 +
  atom H 0 1 z*v+atom H 1 1 z*(u*v)+atom H 3 0 z*u^3+atom H 4 0 z*u^4=_
 unfold atom
 ring
theorem nuV(he:a8L H≤e)(hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1)
  {g:a5j}{z:K}(hz:eval (point g z) H=0):
  r8O (entries e H) (algebraMap (Polynomial L) a6N (a7X (g z)))
   (algebraMap (Polynomial L) a6N (a7X (g z)).derivative)
   (RatFunc.C (algebraMap K L z))=0:=by
 change r8O (entries e H) _ _ (seed z)=0
 have hh:(a7X (g z)).derivative=a7X (g z).derivative:=Polynomial.derivative_map ..
 rw[nuX he hx hl hv,hh]
 exact hz
end
end r8a
section
variable{B C D h m v e:ℕ}
/- QuartzRelay -/
section
structure oaP(e:ℕ) where
 base:nrT 2 3 e
 pair:nqq
 nz:pair.coeff 0≠0
 band:aB3 0 5 (2*e) pair
namespace oaP
variable(A:oaP e)
def covers(f:Polynomial L)(z:L):Prop:=
 A.base.covers f z∧(A.base.slope=false→f.eval A.base.x≠A.base.y →
  Polynomial.X^2∣nsJ (Polynomial.taylor A.base.x f) z A.pair)
def charge(m v j:ℕ):=if A.base.slope then 2*(m-j)
 else m+v-j+3*((v-j)%2)+5*((v-j)/2)
def block(m v j:ℕ):nqq:=
 if A.base.slope then Polynomial.C (A.base.G^(m-j))
 else Polynomial.C (offset A.base.y)^(m+v-j) *
  Polynomial.C A.base.G^((v-j)%2)*A.pair^((v-j)/2)
theorem mA0(m v j:ℕ):(A.block m v j).coeff 0≠0:=by
 unfold block
 split
 · rw[Polynomial.coeff_C_zero];exact pow_ne_zero _ A.base.nz
 · simp only[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C]
   have hb:A.pair.eval 0≠0:=by rw[←Polynomial.coeff_zero_eq_eval_zero];exact A.nz
   exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (nsH A.base.y))
    (pow_ne_zero _ A.base.nz)) (pow_ne_zero _ hb)
theorem rVN(m v j:ℕ):
  aB3 0 (A.charge m v j) (A.base.power m v j*e) (A.block m v j):=by
 have hd:=A.base.dx
 unfold charge block nrT.power
 split
 · rename_i ht
   rw[ite_eq_left ht] at hd
   exact aB3.C ((degreeOf_pow_le ..).trans
    ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _)))
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.base.dz))
 · rename_i ht
   rw[ite_eq_right ht] at hd
   have hb:=(((aB3.C (s:=0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
    (m+v-j)).mul ((aB3.C hd A.base.dz).pow ((v-j)%2))).mul (A.band.pow ((v-j)/2))
   refine hb.mono (by omega) ?_
   have he:=Nat.mod_add_div (v-j) 2
   rw[zero_mul,zero_add,Nat.mul_comm 2 e,Nat.mul_assoc, ←Nat.left_distrib,he,Nat.mul_comm]
def nr4(B C D h m v j:ℕ):Clause (Series B C D h) where
 width:=A.base.width B j
 height:=C+1
 kcB:=A.base.width B j-A.charge m v j
 rows:=C+1-A.base.power m v j*e
 factor:=(A.block m v j).coeff 0
 ne:=A.mA0 m v j
 horizontal:=by have:=(A.rVN m v j 0).1;omega
 vertical:=by have:=(A.rVN m v j 0).2;omega
 lhs:=row A.base.x A.base.base j
 shape:=(A.base.nr4 B C D h m v j).shape
def aav(B C D h m v:ℕ):=
 ∑j:Fin (A.base.orders m v),(A.nr4 B C D h m v j).cost
end oaP
end
/- QuartzTranslated -/
section
namespace r8a
variable{b:ℕ}
def aHm(P:Mat b e)(y:L):Row:=
 ∑ij:Fin (b+1)×Fin (e+1),
  MvPolynomial.C (P ij.1 ij.2)*offset y^(ij.1:ℕ)*MvPolynomial.X 1^(ij.2:ℕ)
theorem rV1(P:Mat b e)(y:L):
  degreeOf 0 (aHm P y)≤b∧degreeOf 1 (aHm P y)≤e:=by
 have ht (j:Fin 2) (i:Fin (b+1)) (k:Fin (e+1)):
   degreeOf j (MvPolynomial.C (P i k)*offset y^(i:ℕ)*MvPolynomial.X 1^(k:ℕ)) ≤
    (i:ℕ)*degreeOf j (offset y)+(k:ℕ)*degreeOf j (MvPolynomial.X 1:Row):=by
  refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
  refine(degreeOf_mul_le ..).trans ?_
  rw[degreeOf_C,zero_add]
  exact degreeOf_pow_le ..
 constructor
 · refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
   rintro ⟨i,k⟩ _
   refine(ht 0 i k).trans ?_
   rw[degreeOf_X_of_ne (by decide),mul_zero,add_zero]
   exact(Nat.mul_le_mul_left _ (offset_deg₀ y)).trans
    (by rw[mul_one];exact Nat.le_of_lt_succ i.isLt)
 · refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
   rintro ⟨i,k⟩ _
   refine(ht 1 i k).trans ?_
   rw[Nat.eq_zero_of_le_zero (offset_deg₁ y),mul_zero,zero_add,degreeOf_X_self,mul_one]
   exact Nat.le_of_lt_succ k.isLt
theorem rV4{P:Mat b e}(hp:P≠0)(y:L):aHm P y≠0:=by
 let T:Row →ₐ[L] Row:=bind₁ ![MvPolynomial.X 0+MvPolynomial.C y,MvPolynomial.X 1]
 have he:T (aHm P y)=poly P:=by
  have ho:T (offset y)=MvPolynomial.X 0:=by
   simp[T,offset]
  have hx:T (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[T]
  have hc (a:L):T (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
  rw[aHm,poly,map_sum]
  refine sum_congr rfl fun ij _=> ?_
  rw[map_mul,map_mul,hc,map_pow,ho,map_pow,hx,C_mul_X_pow_eq_monomial,
   X_pow_eq_monomial,monomial_mul_monomial,mul_one]
  have eq:Finsupp.single (0:Fin 2) (ij.1:ℕ)+Finsupp.single 1 (ij.2:ℕ) =
    powers ((ij.1:ℕ),(ij.2:ℕ)):=by
   ext i
   fin_cases i<;>simp
  rw[eq]
 intro hz
 rw[hz,map_zero] at he
 exact nvm hp he.symm
theorem rV3(P:Mat b e)(y z:L)(u:Polynomial L):
  d3F u z (aHm P y)= ∑i:Fin (b+1),
   Polynomial.C (atZ (P i) z)*(u-Polynomial.C y)^(i:ℕ):=by
 have ho:d3F u z (offset y)=u-Polynomial.C y:=by
  rw[offset,map_sub,d3F,eval₂Hom_X',eval₂Hom_C]
  rfl
 have hx:d3F u z (MvPolynomial.X 1)=Polynomial.C z:=by
  rw[d3F,eval₂Hom_X']
  rfl
 have hc (a:L):d3F u z (MvPolynomial.C a)=Polynomial.C a:=eval₂Hom_C ..
 rw[aHm,map_sum,Fintype.sum_prod_type]
 refine sum_congr rfl fun i _=> ?_
 rw[atZ,map_sum,sum_mul]
 refine sum_congr rfl fun j _=> ?_
 rw[map_mul,map_mul,hc,map_pow,ho,map_pow,hx,map_mul,map_pow,mul_right_comm]
theorem rV2(P:Mat b e)(y z u:L):
  eval ![u,z] (aHm P y)=form P (u-y) z:=by
 rw[aHm,map_sum,Fintype.sum_prod_type,form]
 refine sum_congr rfl fun i _=> ?_
 rw[atZ,sum_mul]
 refine sum_congr rfl fun j _=> ?_
 simp only[map_mul,map_pow,offset,map_sub,eval_X,eval_C]
 exact mul_right_comm _ _ _
end r8a
end
end
/- QuartzLocalSeven -/
section
namespace r8a
variable{e:ℕ}
def sp(Q:nux e→ Polynomial L)(x:L)(i:Fin 7):Vec e:=
 fun k=>(Q (i,k)).eval x
def spD(Q:nux e→ Polynomial L)(x:L)(i:Fin 7):Vec e:=
 fun k=>(Q (i,k)).derivative.eval x
theorem nuP(Q:nux e→ Polynomial L)(x z:L)(i:Fin 7):
  (coef Q (Polynomial.C z) i).eval x=atZ (sp Q x i) z:=by
 rw[coef,Polynomial.eval_finsetSum]
 simp only[Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem nuQ(Q:nux e→ Polynomial L)(x z:L)(i:Fin 7):
  (coef Q (Polynomial.C z) i).derivative.eval x=atZ (spD Q x i) z:=by
 rw[coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun j _=> ?_
 rw[←map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
  Polynomial.eval_mul,Polynomial.eval_C]
 rfl
variable{Q:nux e→ Polynomial L}{f:Polynomial L}{x y z:L}
theorem hit₀(hh:f.eval x=y)
  (he:r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z=0:=by
 have ha:(r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 rw[nu4,nuC,zero_mul,add_zero]
 simpa only[r8O,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),
  nuP] using ha
theorem hit₁(hh:f.eval x=y)(hd:sp Q x 3=0)
  (he:r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4] (f.derivative.eval x) z=0:=by
 have ha:(r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x=0:=by
  rw[he,map_zero,Polynomial.eval_zero]
 rw[nu4,lGZ]
 simp only[r8O,show ∀a:Polynomial L,a^4=a^3*a from fun a=>pow_succ a 3,
  show ∀a:Polynomial L,a^3=a^2*a from fun a=>pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
  Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
  hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,nuQ,nuP,hd,nuC] at ha
 linear_combination ha
def core(Q:nux e→ Polynomial L)(x z u:L):L:=
 atZ (sp Q x 1) z+atZ (sp Q x 2) z*u+atZ (sp Q x 5) z*u^2+atZ (sp Q x 6) z*u^3
def rV0(Q:nux e→ Polynomial L)(x z u:L):L:=
 atZ (sp Q x 2) z+2*atZ (sp Q x 5) z*u+3*atZ (sp Q x 6) z*u^2
def aaE(Q:nux e→ Polynomial L)(x z u:L):L:=
 atZ (spD Q x 1) z+atZ (spD Q x 2) z*u+atZ (spD Q x 5) z*u^2+atZ (spD Q x 6) z*u^3
def incl(Q:nux e→ Polynomial L)(x z u:L):L:=
 atZ (spD Q x 3) z+atZ (spD Q x 4) z*u
theorem miss₀(hh:f.eval x≠y)(ha:sp Q x 0=0)(hd:sp Q x 3=0)
  (hr:sp Q x 4=0)
  (he:r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  core Q x z (f.eval x-y)=0:=by
 have hv:(r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 simp only[r8O,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,nuP,ha,hd,hr,nuC,zero_mul,zero_add,add_zero] at hv
 apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
 rw[mul_zero]
 unfold core
 linear_combination hv
theorem miss₁(hh:f.eval x≠y)(ha:sp Q x 0=0)(hd:sp Q x 3=0)
  (hr:sp Q x 4=0)(ha':spD Q x 0=0)
  (he:r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  (incl Q x z (f.eval x-y)+(f.eval x-y)*rV0 Q x z (f.eval x-y)) *
   f.derivative.eval x+(f.eval x-y)*aaE Q x z (f.eval x-y)=0:=by
 have h₀:=miss₀ hh ha hd hr he
 have h₁:(r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x=0:=by
  rw[he,map_zero,Polynomial.eval_zero]
 simp only[r8O,show ∀a:Polynomial L,a^4=a^3*a from fun a=>pow_succ a 3,
  show ∀a:Polynomial L,a^3=a^2*a from fun a=>pow_succ a 2,pow_two,map_add,
  Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,sub_zero,mul_zero,
  zero_mul,add_zero,zero_add,nuQ,nuP,ha',hd,hr,nuC] at h₁
 unfold core at h₀
 unfold incl rV0 aaE
 linear_combination h₁-f.derivative.eval x*h₀
end r8a
end
section
variable{B C D h m v e:ℕ}
namespace r8a
variable(Q:nux e→ Polynomial L)(x y z:L)
/- QuartzDim -/
section
def residual:Mat 3 e:= ![sp Q x 1,sp Q x 2,sp Q x 5,sp Q x 6]
def reduced:Mat 2 e:= ![sp Q x 2,sp Q x 5,sp Q x 6]
def trim:Mat 2 e:=
 ![0-(3:L)•sp Q x 1,0-(2:L)•sp Q x 2,0-sp Q x 5]
def direction:Mat 2 e:=
 ![spD Q x 3-(3:L)•sp Q x 1,spD Q x 4-(2:L)•sp Q x 2,0-sp Q x 5]
def increment:Mat 3 e:= ![spD Q x 1,spD Q x 2,spD Q x 5,spD Q x 6]
theorem r8h(a b c d:Vec e)(u:L):
  form (b:=3) ![a,b,c,d] u z=atZ a z+atZ b z*u+atZ c z*u^2+atZ d z*u^3:=by
 rw[form,Fin.sum_univ_four]
 change atZ a z*u^0+atZ b z*u^1+atZ c z*u^2+atZ d z*u^3=_
 rw[pow_zero,mul_one,pow_one]
theorem rVW(u:L):form (residual Q x) u z=core Q x z u:=
 r8h z _ _ _ _ _
theorem rVU(u:L):form (increment Q x) u z=aaE Q x z u:=
 r8h z _ _ _ _ _
theorem rVO(u:L):
  form (direction Q x) u z=incl Q x z u+u*rV0 Q x z u-3*core Q x z u:=by
 rw[direction,nu4,nuB,nuB,nuB,nuC,lG0,lG0]
 unfold incl rV0 core
 ring
theorem rV5(u:L):
  form (trim Q x) u z=u*rV0 Q x z u-3*core Q x z u:=by
 rw[trim,nu4,nuB,nuB,nuB,nuC,lG0,lG0]
 unfold rV0 core
 ring
theorem rVP(hne:sp Q x 1≠0)(he:sp Q x 1+spD Q x 3=0):
  direction Q x≠0:=by
 have hc:(4:L)≠0:=by
  change ((4:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 intro hz
 have hh:spD Q x 3-(3:L)•sp Q x 1=0:=congrFun hz 0
 apply hne
 funext i
 have h₀:sp Q x 1 i+spD Q x 3 i=0:=congrFun he i
 have h₁:spD Q x 3 i-3*sp Q x 1 i=0:=congrFun hh i
 exact(mul_eq_zero.mp (show(4:L)*sp Q x 1 i=0 by linear_combination h₀-h₁)).resolve_left hc
theorem aNP(u:Polynomial L):
  (d3F u z (aHm (residual Q x) y)).derivative.eval 0 =
   u.derivative.eval 0*rV0 Q x z (u.eval 0-y):=by
 rw[rV3,Fin.sum_univ_four]
 change (Polynomial.C (atZ (sp Q x 1) z)*(u-Polynomial.C y)^0 +
  Polynomial.C (atZ (sp Q x 2) z)*(u-Polynomial.C y)^1 +
  Polynomial.C (atZ (sp Q x 5) z)*(u-Polynomial.C y)^2 +
  Polynomial.C (atZ (sp Q x 6) z)*(u-Polynomial.C y)^3).derivative.eval 0=_
 simp only[pow_zero,pow_one,pow_succ _ 2,pow_two,mul_one,map_add,Polynomial.derivative_mul,
  map_sub,Polynomial.derivative_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_C,sub_zero,mul_zero,zero_mul,add_zero,zero_add]
 unfold rV0
 ring
end
/- QuartzRemainder -/
section
def second:nqq:=
 Polynomial.C (aHm (direction Q x) y*aHm (residual Q x) y)
 + Polynomial.X*Polynomial.C (aHm (increment Q x) y*aHm (trim Q x) y)
theorem rVX:aB3 0 5 (2*e) (second Q x y):=by
 have h₁:=rV1 (direction Q x) y
 have h₂:=rV1 (residual Q x) y
 have h₃:=rV1 (increment Q x) y
 have h₄:=rV1 (trim Q x) y
 have hx:aB3 0 0 0 Polynomial.X:=by
  intro j
  rw[Polynomial.coeff_X]
  split<;>simp
 have hh (R S:Row) (a b:ℕ) (hr:degreeOf 0 R≤a∧degreeOf 1 R≤e)
   (hs:degreeOf 0 S≤b∧degreeOf 1 S≤e)(hab:a+b=5):
   aB3 0 5 (2*e) (Polynomial.C (R*S)):=
  aB3.C ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.1 hs.1).trans_eq hab))
   ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.2 hs.2).trans_eq (two_mul e).symm))
 exact(hh _ _ _ _ h₁ h₂ rfl).add ((hx.mul (hh _ _ _ _ h₃ h₄ rfl)).mono
  (by omega) (by omega))
theorem hNE(hne:sp Q x 1≠0)(he:sp Q x 1+spD Q x 3=0):
  (second Q x y).coeff 0≠0:=by
 have hr:residual Q x≠0:=fun hz=>hne (congrFun hz 0)
 rw[second,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero]
 exact mul_ne_zero (rV4 (rVP Q x hne he) y) (rV4 hr y)
theorem rVQ{p:Polynomial L}(h₀:p.eval 0=0)
  (h₁:p.derivative.eval 0=0):Polynomial.X^2∣p:=by
 rw[Polynomial.X_pow_dvd_iff]
 intro j hj
 interval_cases j
 · exact(Polynomial.coeff_zero_eq_eval_zero _).trans h₀
 · simpa using (Polynomial.taylor_coeff_one 0 p).trans h₁
theorem rVY(u:Polynomial L)
  (hc:core Q x z (u.eval 0-y)=0)
  (hd:(incl Q x z (u.eval 0-y)+(u.eval 0-y)*rV0 Q x z (u.eval 0-y)) *
   u.derivative.eval 0+(u.eval 0-y)*aaE Q x z (u.eval 0-y)=0):
  Polynomial.X^2∣nsJ u z (second Q x y):=by
 rw[second,map_add,map_mul (nsJ u z),nsL,nsK,nsK,map_mul (d3F u z),map_mul (d3F u z)]
 apply rVQ
 · rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
    nsh _ _ (aHm (residual Q x) y),rV2,rVW,hc,
    mul_zero,zero_mul,zero_add]
 · simp only[map_add,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,
    nsh,rV2,rVW,hc,mul_zero,zero_add,aNP,
    rVO,rVU,rV5,sub_zero]
   linear_combination rV0 Q x z (u.eval 0-y)*hd
theorem rVZ{f:Polynomial L}(hh:f.eval x≠y)(ha:sp Q x 0=0)
  (hd:sp Q x 3=0)(hr:sp Q x 4=0)(ha':spD Q x 0=0)
  (he:r8O Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  Polynomial.X^2∣nsJ (Polynomial.taylor x f) z (second Q x y):=by
 apply rVY
 · rw[ns3]
   exact miss₀ hh ha hd hr he
 · have he':(Polynomial.taylor x f).derivative.eval 0=f.derivative.eval x:=by
    rw[←Polynomial.taylor_coeff_one,←Polynomial.taylor_coeff_one]
    simp
   rw[ns3,he']
   exact miss₁ hh ha hd hr ha' he
end
end r8a
end
/- QuartzChooseSeven -/
section
namespace r8a
variable{e:ℕ}{κ:Type}
def anJ(f:κ→ Polynomial L)(a:κ→ L)(x y:L)(e:ℕ):Prop:=
 ∃A:oaP e,A.base.x=x∧A.base.y=y∧ ∀z,A.covers (f z) (a z)
variable{f:κ→ Polynomial L}{a:κ→ L}{x y:L}
theorem nvh{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x=y→form P ((f z).derivative.eval x) (a z)=0):
  anJ f a x y e:=by
 refine⟨⟨⟨x,y,true,poly P,nvm hn,(nvk P).1,(nvk P).2⟩,1,
  by simp,?_⟩,rfl,rfl,?_⟩
 · intro j
   rw[Polynomial.coeff_one]
   split<;>simp
 · intro z
   refine⟨?_,fun he=>by contradiction⟩
   intro hz
   change eval ![(f z).derivative.eval x,a z] (poly P)=0
   rw[nvl]
   exact hh z hz
theorem nvi{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x≠y→form P ((f z).eval x-y) (a z)=0):
  anJ f a x y e:=by
 let G:=aHm P y
 have hb:aB3 0 2 e (Polynomial.C G):=
  aB3.C (rV1 P y).1 (rV1 P y).2
 have hn':G≠0:=rV4 hn y
 have hd₀:degreeOf 0 G≤3:=(rV1 P y).1.trans (by decide)
 refine⟨⟨⟨x,y,false,G,hn',hd₀,(rV1 P y).2⟩,(Polynomial.C G)^2,?_,
  (hb.pow 2).mono (by decide) (by omega)⟩,rfl,rfl,?_⟩
 · rw[←map_pow,Polynomial.coeff_C_zero]
   exact pow_ne_zero _ hn'
 · intro z
   have he (hz:(f z).eval x≠y):eval ![(f z).eval x,a z] G=0:=by
    unfold G
    rw[rV2]
    exact hh z hz
   refine⟨he,?_⟩
   intro _ hz
   change Polynomial.X^2∣nsJ (Polynomial.taylor x (f z)) (a z) ((Polynomial.C G)^2)
   rw[map_pow,nsK]
   exact pow_dvd_pow_of_dvd (nsi (by rw[ns3];exact he hz)) _
theorem nuy{Q:nux e→ Polynomial L}
  (hn:∃i,(Q i).eval x≠0)
  (hq:∀z,r8O Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0):
  anJ f a x y e:=by
 by_contra hall
 have h₀:(![sp Q x 0,sp Q x 3,0]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (nvh hn' fun z hz=>hit₀ hz (hq z))
 have ha:sp Q x 0=0:=congrFun h₀ 0
 have hd:sp Q x 3=0:=congrFun h₀ 1
 have h₁:(![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (nvh hn' fun z hz=>hit₁ hz hd (hq z))
 have hr:sp Q x 4=0:=congrFun h₁ 2
 have ha':spD Q x 0=0:=congrFun h₁ 0
 have hb:sp Q x 1+spD Q x 3=0:=congrFun h₁ 1
 by_cases hne:sp Q x 1=0
 · have hn':reduced Q x≠0:=by
    intro he
    have h₂:sp Q x 2=0:=congrFun he 0
    have h₅:sp Q x 5=0:=congrFun he 1
    have h₆:sp Q x 6=0:=congrFun he 2
    obtain⟨⟨i,j⟩,hh⟩:=hn
    apply hh
    fin_cases i
    · exact congrFun ha j
    · exact congrFun hne j
    · exact congrFun h₂ j
    · exact congrFun hd j
    · exact congrFun hr j
    · exact congrFun h₅ j
    · exact congrFun h₆ j
   apply hall
   apply nvi hn'
   intro z hz
   have h₀:=miss₀ hz ha hd hr (hq z)
   rw[core,hne,nuC] at h₀
   rw[reduced,nu4]
   apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
   rw[mul_zero]
   linear_combination h₀
 · apply hall
   have hn':residual Q x≠0:=fun he=>hne (congrFun he 0)
   refine⟨⟨⟨x,y,false,aHm (residual Q x) y,rV4 hn' y,
    (rV1 _ _).1,(rV1 _ _).2⟩,second Q x y,
    hNE Q x y hne hb,rVX Q x y⟩,rfl,rfl,?_⟩
   intro z
   refine⟨?_,fun _ hz=>rVZ Q x y (a z) hz ha hd hr ha' (hq z)⟩
   intro hz
   change eval ![(f z).eval x,a z] (aHm (residual Q x) y)=0
   rw[rV2,rVW]
   exact miss₀ hz ha hd hr (hq z)
theorem r8b{P:nux e→a6N}(hn:P≠0)
  (hp:∀z,r8O P (algebraMap (Polynomial L) a6N (f z))
   (algebraMap (Polynomial L) a6N (f z).derivative) (RatFunc.C (a z))=0)
  (x y:L):anJ f a x y e:=by
 obtain⟨Q,hu,hw⟩:=nvn x y f a P hn hp
 exact nuy hu hw
end r8a
end
end avX
end
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzMatrix -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
variable{B C D h m v e:ℕ}
namespace oaP
section
variable(A:oaP e)
abbrev steps(m v:ℕ):=Fin (A.base.orders m v)
abbrev column(B C m v:ℕ) (j:ℕ):=
 ↥(fuK (A.base.width B j-A.charge m v j) (C+1-A.base.power m v j*e))
abbrev rVT(B C m v:ℕ):=(j:A.steps m v)→ A.column B C m v j
abbrev slots(B C m v:ℕ):=(j:A.steps m v)→ ↥(fuK (A.base.width B j) (C+1))
def entry(m v j k:ℕ):Row:=
 (Polynomial.X^k*A.block m v k).coeff j
theorem mWA(m v:ℕ){j k:ℕ}(hk:j<k):A.entry m v j k=0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_right (Nat.not_le_of_lt hk)]
theorem rVR(m v j:ℕ):A.entry m v j j≠0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
 exact A.mA0 m v j
theorem rVS(j k:ℕ)(p:A.column B C m v k):
  A.entry m v j k*p.val∈fuK (A.base.width B j) (C+1):=by
 rcases lt_or_ge j k with hh|hh
 · rw[A.mWA _ _ hh,zero_mul]
   exact Submodule.zero_mem _
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left hh]
 have hw:A.base.width B k≤A.base.width B j:=by
  unfold nrT.width
  split<;>omega
 have hb:=A.rVN m v k (j-k)
 exact nrm p.property (by omega) (by omega)
def vector(b:A.rVT B C m v)(j:A.steps m v):Row:=
 ∑k:A.steps m v,A.entry m v j k*(b k).val
theorem rV7(b:A.rVT B C m v)(j:A.steps m v):
  A.vector b j∈fuK (A.base.width B j) (C+1):=
 Submodule.sum_mem _ (fun k _=>A.rVS j k (b k))
theorem rV6(b:A.rVT B C m v)(hb:∀j,A.vector b j=0):b=0:=by
 funext i
 induction i using WellFoundedLT.induction with
 | ind i ih=>
  apply Subtype.ext
  have hz:=hb i
  rw[vector,Finset.sum_eq_single i] at hz
  · exact(mul_eq_zero.mp hz).resolve_left (A.rVR _ _ _)
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h₁|h₁
    · have hz':(b k).val=0:=congrArg Subtype.val (ih k h₁)
      rw[hz',mul_zero]
    · rw[A.mWA _ _ h₁,zero_mul]
  · exact fun hh=>(hh (mem_univ i)).elim
def operator(B C D h m v:ℕ):Series B C D h×A.rVT B C m v →ₗ[L] A.slots B C m v where
 toFun p j:=⟨row A.base.x A.base.base j p.1-A.vector p.2 j,
  Submodule.sub_mem _ ((A.base.nr4 B C D h m v j).shape p.1) (A.rV7 p.2 j)⟩
 map_add' p q:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
   map_add,mul_add,sum_add_distrib]
  abel
 map_smul' a p:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
   map_smul,RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial(b:A.rVT B C m v):nqq:=
 ∑k:A.steps m v,Polynomial.X^(k:ℕ)*A.block m v k*Polynomial.C (b k).val
theorem rVV(b:A.rVT B C m v)(j:A.steps m v):
  (A.polynomial b).coeff j=A.vector b j:=by
 rw[polynomial,Polynomial.finsetSum_coeff]
 simp only[Polynomial.coeff_mul_C,vector,entry]
theorem agE(B C D h m v:ℕ):
  finrank L (A.slots B C m v)≤A.aav B C D h m v+finrank L (A.rVT B C m v):=by
 rw[finrank_pi_fintype,finrank_pi_fintype,aav,←sum_add_distrib]
 simp only[column,nrl,Clause.cost,nr4]
 exact sum_le_sum fun i _=>by omega
end
/- QuartzCombine -/
section
variable{ι:Type} [Fintype ι]{W:Type} [AddCommGroup W][Module L W][Module.Finite L W]
variable(A:ι→ oaP e)
abbrev aAU(B C m v:ℕ):=(i:ι)→(A i).rVT B C m v
abbrev slice(B C m v:ℕ):=(i:ι)→(A i).slots B C m v
def combine(B C D h m v:ℕ):
  Series B C D h×aAU A B C m v →ₗ[L] slice A B C m v:=
 LinearMap.pi fun i=>((A i).operator B C D h m v).comp
  ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies(S:oaP e)(m v:ℕ)(Q:Series B C D h):=
 ∃b:S.rVT B C m v,Polynomial.X^S.base.orders m v ∣
  site S.base.x S.base.base Q-S.polynomial b
theorem choose(m v:ℕ)(P:Series B C D h →ₗ[L] W)
  (hc:(∑i,(A i).aav B C D h m v)+finrank L W<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧P Q=0∧ ∀i,(A i).satisfies m v Q:=by
 let F:=P.comp (LinearMap.fst L _ (aAU A B C m v))
 let M:=(combine A B C D h m v).prod F
 have hd:finrank L (slice A B C m v×W) <
   finrank L (Series B C D h×aAU A B C m v):=by
  rw[finrank_prod,finrank_prod,finrank_pi_fintype]
  conv_rhs=>rhs;rw[finrank_pi_fintype]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
  rw[add_right_comm (∑i,(A i).aav B C D h m v),←sum_add_distrib]
  exact Nat.add_le_add_right (sum_le_sum fun i _=>(A i).agE B C D h m v) _
 obtain⟨⟨Q,b⟩,hab,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) hd)
 have ha:=congrArg Prod.fst (LinearMap.mem_ker.mp hab)
 have he (i:ι) (j:(A i).steps m v):
   row (A i).base.x (A i).base.base j Q=(A i).vector (b i) j:=by
  exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
 refine⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
 · intro hQ
   apply hn
   refine Prod.ext hQ ?_
   funext i
   exact(A i).rV6 (b i) fun j=>by rw[←he,hQ,map_zero]
 · intro i
   refine⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
   intro j hj
   rw[Polynomial.coeff_sub,sub_eq_zero]
   exact(he i ⟨j,hj⟩).trans ((A i).rVV (b i) ⟨j,hj⟩).symm
end
/- QuartzRecover -/
section
variable{A:oaP e}{Q:Series B C D h}{f:Polynomial L}{z:L}
theorem recover(hq:A.satisfies m v Q)(u:Polynomial L)
  (hu:nsJ u z A.base.base=Polynomial.taylor A.base.x f)
  (d:ℕ)(hd:d≤A.base.orders m v)
  (hw:∀k,Polynomial.X^(d-k)∣nsJ u z (A.block m v k)):
  (Polynomial.X-Polynomial.C A.base.x)^d∣read Q f z:=by
 obtain⟨b,hb⟩:=hq
 have ht:=map_dvd (nsJ u z) hb
 rw[map_pow,nsL,map_sub,nsQ Q u f z _ _ hu] at ht
 have ht':Polynomial.X^d∣nsJ u z (A.polynomial b):=by
  rw[polynomial,map_sum]
  refine Finset.dvd_sum fun k _=> ?_
  rw[map_mul,map_mul,map_pow,nsL]
  apply dvd_mul_of_dvd_left
  have hp:=mul_dvd_mul (dvd_refl ((Polynomial.X:Polynomial L)^(k:ℕ))) (hw k)
  rw[←pow_add] at hp
  exact(pow_dvd_pow _ (by omega:d≤(k:ℕ)+(d-(k:ℕ)))).trans hp
 exact a8E ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem nsX(hs:A.base.slope=true)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.base.x=A.base.y):
  (Polynomial.X-Polynomial.C A.base.x)^m∣read Q f z:=by
 obtain⟨u,hu,hv⟩:=ns4 hh
 have hp:nsJ u z A.base.base=Polynomial.taylor A.base.x f:=by
  rw[nrT.base,ite_eq_left hs,nsR]
  exact hu
 have hc:Polynomial.X∣d3F u z A.base.G:=by
  apply nsi
  rw[hv]
  have he:=ht.1
  rw[nrT.covers,ite_eq_left hs] at he
  exact he hh
 refine recover hq u hp m (Nat.le_add_right _ _) ?_
 intro k
 rw[block,ite_eq_left hs,nsK,map_pow]
 exact pow_dvd_pow_of_dvd hc _
theorem ntd(hs:A.base.slope=false)(hq:A.satisfies m v Q)
  (hh:f.eval A.base.x=A.base.y)(z:L):
  (Polynomial.X-Polynomial.C A.base.x)^(m+v)∣read Q f z:=by
 let u:=Polynomial.taylor A.base.x f
 have hp:nsJ u z A.base.base=Polynomial.taylor A.base.x f:=by
  simp only[nrT.base,hs,Bool.false_eq_true,ite_false,nsM,u]
 have hc:Polynomial.X∣d3F u z (offset A.base.y):=by
  apply nsi
  rw[offset,map_sub,eval_X,eval_C]
  change u.eval 0-A.base.y=0
  exact sub_eq_zero.mpr ((ns3 _ _).trans hh)
 refine recover hq u hp (m+v) (by simp[nrT.orders,nrT.extra,hs]) ?_
 intro k
 simp only[block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,nsK]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _) _
theorem nte(hs:A.base.slope=false)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.base.x≠A.base.y):
  (Polynomial.X-Polynomial.C A.base.x)^v∣read Q f z:=by
 let u:=Polynomial.taylor A.base.x f
 have hp:nsJ u z A.base.base=Polynomial.taylor A.base.x f:=by
  simp only[nrT.base,hs,Bool.false_eq_true,ite_false,nsM,u]
 have hc:Polynomial.X∣d3F u z A.base.G:=by
  apply nsi
  rw[show u.eval 0=f.eval A.base.x from ns3 ..]
  have he:=ht.1
  simp only[nrT.covers,hs,Bool.false_eq_true,ite_false] at he
  exact he hh
 refine recover hq u hp v (by simp[nrT.orders,nrT.extra,hs]) ?_
 intro k
 simp only[block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,nsK]
 rw[mul_assoc]
 apply dvd_mul_of_dvd_right
 have hd:=mul_dvd_mul (pow_dvd_pow_of_dvd hc ((v-k)%2))
  (pow_dvd_pow_of_dvd (ht.2 hs hh) ((v-k)/2))
 rw[←pow_mul,←pow_add,Nat.mod_add_div] at hd
 exact hd
theorem acv(ht:A.covers f z)(hq:A.satisfies m v Q):
  (Polynomial.X-Polynomial.C A.base.x)^(A.base.adO m v f)∣read Q f z:=by
 unfold nrT.adO nrT.extra
 cases hs:A.base.slope<;>by_cases hh:f.eval A.base.x=A.base.y
 · simpa only[hh,ite_true,Bool.false_eq_true,ite_false] using ntd hs hq hh z
 · simpa only[hh,ite_false,zero_add,Bool.false_eq_true] using nte hs ht hq hh
 · simpa only[hh,ite_true,add_zero] using nsX hs ht hq hh
 · simp[hh]
end
/- QuartzDouble -/
section
variable{w₁ w₂:ℕ}{ι:Type} [Fintype ι]
abbrev aSW(A:ι→ oaP e):ι→nrT 2 3 e:=fun i=>(A i).base
theorem nv4{Q:Series B C D h}{P:boo w₁}{R:boo w₂}
  (A:ι→ oaP e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:azp P (aSW A))(hr:azp R (aSW A))(hpr:IsCoprime P.divisor R.divisor)
  (f:Polynomial L)(z:L)(hf:f.natDegree≤D)
  (hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m v Q)
  (hw₁:P.fEu f z)(hw₂:R.fEu f z)
  (hx:P.project B C D h Q=0)(hy:R.project B C D h Q=0)
  (hc:h≤B*P.divisor.natDegree+B*R.divisor.natDegree + ∑i,(A i).base.adO m v f):
  read Q f z=0:=by
 let j (i:ι):=(A i).base.adO m v f
 let b (i:ι):=(Polynomial.X-Polynomial.C (A i).base.x)^j i
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i k hik=>
   (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i=>oaP.acv (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).base.adO m v f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have h₀:P.divisor^B*R.divisor^B∣read Q f z:=
  hpr.pow.mul_dvd (P.nvp hx hw₁) (R.nvp hy hw₂)
 have h₁:=((nvI (B:=B) hp j).mul_left
  (nvI (B:=B) hr j)).mul_dvd h₀ hd
 by_contra hn
 have hb: ∏i,b i≠0:=ne_zero_of_dvd_ne_zero hn hd
 have h₂:=Polynomial.natDegree_le_of_dvd h₁ hn
 change (P.divisor^B*R.divisor^B * ∏i,b i).natDegree≤_ at h₂
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
  Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
 exact(hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (aKZ Q z hf))
theorem nvS(P:boo w₁)(R:boo w₂)
  (A:ι→ oaP e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:azp P (aSW A))(hr:azp R (aSW A))(hpr:IsCoprime P.divisor R.divisor)
  (B C D m v a h:ℕ)
  (hh:h≤B*P.divisor.natDegree+B*R.divisor.natDegree+(a*m+residue (aSW A)*v))
  (hd:(∑i,(A i).aav B C D h m v) +
   (boo.size B C w₁ P.divisor.natDegree+boo.size B C w₂ R.divisor.natDegree) <
   finrank L (Series B C D h)):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:a5j) (z:K),
    let f:=a7X (g z)
    let l:=algebraMap K L z
    f.natDegree≤D→a≤ score (aSW A) f→(∀i,(A i).covers f l) →
    P.fEu f l→R.fEu f l→eval (Curve.m6G g z) H=0:=by
 let M:=(P.project B C D h).prod (R.project B C D h)
 rw[←P.nvo,←R.nvo,←finrank_prod] at hd
 obtain⟨Q,hQ,hM,hs⟩:=oaP.choose A m v M hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=nqX Q
 refine⟨law Q,nq0 hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f l hf hh' hw hw₁ hw₂
 rw[nqY,nv4 A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
  (congrArg Prod.snd hM),map_zero]
 have hs':=nuR (aSW A) f m v
 unfold aSW at hs'
 rw[hs']
 exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end
/- QuartzDebit -/
section
open nrT (orders extra width power)
variable(A:oaP e)
def fee₀(B m v:ℕ):=
 ∑j∈range (A.base.orders m v),(A.base.width B j-(A.base.width B j-A.charge m v j))
def fee₁(B m v:ℕ):=
 ∑j∈range (A.base.orders m v),(A.base.width B j-A.charge m v j)*A.base.power m v j
theorem nuL(B C D h m v:ℕ):
  A.aav B C D h m v≤A.fee₀ B m v*(C+1)+A.fee₁ B m v*e:=by
 unfold aav fee₀ fee₁
 rw[sum_mul,sum_mul,←sum_add_distrib,←Fin.sum_univ_eq_sum_range]
 exact sum_le_sum fun j _=>nuS (A.base.width B j) (C+1)
  (A.charge m v j) (A.base.power m v j) e
theorem r8T(C D h:ℕ):
  (C+1)*(116*h)≤finrank L (Series 115 C D h)+(C+1)*(D*6670):=by
 rw[dimension,←Nat.mul_add]
 apply Nat.mul_le_mul_left
 have hs:(∑j:Fin (115+1),(j:ℕ))=6670:=by
  rw[Fin.sum_univ_eq_sum_range (fun j=>j)]
  decide
 have h₀:=sum_le_sum (s:=(univ:Finset (Fin (115+1))))
  (fun j _=>(show h≤h-D*(j:ℕ)+D*(j:ℕ) by omega))
 rw[sum_add_distrib,←mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
 exact h₀
theorem r9i(C w n:ℕ):
  boo.size 115 C w n=(C+1)*6670*n+w*513590*n:=by
 have h₁:(∑i∈range 116,(115-i))=6670:=by decide
 have h₂:(∑i∈range 116,(115-i)^2)=513590:=by decide
 calc
  _= ∑i∈range 116,((C+1)*(115-i)*n+w*(115-i)^2*n):=by
   refine sum_congr rfl fun i _=> ?_
   ring
  _=_:=by rw[sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,←mul_sum,h₁,h₂]
end
end oaP
end avX
/- QuartzAffineFlex -/
section
namespace avX
variable{B C D h m v e:ℕ}
namespace oaP
open nrT (orders extra width power)
theorem r8V(A:oaP e)(D h:ℕ):
  A.aav 115 (325*e) D h 65 14 ≤
   1452*(325*e+1)+5313*e+(if A.base.slope≠true then 638015*e+1974 else 0):=by
 refine(A.nuL ..).trans ?_
 cases hs:A.base.slope
 · have h₀:A.fee₀ 115 65 14=3426:=by
    simp only[fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
    decide
   have h₁:A.fee₁ 115 65 14=1778:=by
    simp only[fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
    decide
   rw[h₀,h₁,ite_eq_left Dp]
   omega
 · have h₀:A.fee₀ 115 65 14=1452:=by
    simp only[fee₀,orders,extra,width,charge,hs,ite_true]
    decide
   have h₁:A.fee₁ 115 65 14=5313:=by
    simp only[fee₁,orders,extra,width,charge,power,hs,ite_true]
    decide
   rw[h₀,h₁,ite_eq_right Dp,add_zero]
theorem r8X{e b D f:ℕ}(he:2130706434≤e)(hb:1018≤b)
  (hd:D≤131071+b)(hf:f≤262144):
  262144*(1452*(325*e+1)+5313*e)+f*(638015*e+1974) +
   (boo.size 115 (325*e) 1 b+boo.size 115 (325*e) p b)+(325*e+1)*(D*6670) <
   (325*e+1)*(116*(115*b+115*b+(178276*65+f*14))):=by
 rw[r9i,r9i]
 unfold a6J.a6M.p
 have hde:=Nat.mul_le_mul_right e hd
 have hfe:=Nat.mul_le_mul_right e hf
 have hbe:=Nat.mul_le_mul_left (b-1018) he
 rw[Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
 have hm₁:=Nat.mul_le_mul_right 2130706434 hb
 have hm₂:=Nat.mul_le_mul_right e hb
 have hprod:b*2130706434+1018*e≤b*e+1018*2130706434:=by omega
 linarith only[hd,hde,hf,hfe,hprod,he,hb]
def nvH(b f:ℕ):=115*b+115*b+(178276*65+f*14)
theorem r8W(A:I→ oaP e){b D:ℕ}(he:2130706434≤e)
  (hb:1018≤b)(hd:D≤131071+b):
  (∑i,(A i).aav 115 (325*e) D (nvH b (residue (aSW A))) 65 14) +
   (boo.size 115 (325*e) 1 b+boo.size 115 (325*e) p b) <
   finrank L (Series 115 (325*e) D (nvH b (residue (aSW A)))):=by
 have hw:residue (aSW A)≤262144:=by
  unfold residue
  exact(card_filter_le _ _).trans (by rw[card_univ,IRSProfile.card_index])
 refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _=>
  r8V (A i) _ _) _) ?_
 rw[sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,sum_const,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((r8X he hb hd hw).trans_le (r8T ..))
end oaP
end avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open avX
variable{e:ℕ}
theorem Input.r8Y(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→ oaP e)(he:2130706434≤e)
  (hx:∀i,(A i).base.x=anchor i)(hy:∀i,(A i).base.y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (a7X (g z)) (algebraMap K L z)):
  Γ.card≤330100*e+96:=by
 have hinj:Function.Injective (fun i=>(A i).base.x):=by
  exact(fun i j hij=>nuA ((hx i).symm.trans (hij.trans (hx j))))
 have hb:1018≤B.natDegree:=by
  have:=h.lower
  omega
 obtain⟨P,R,hP,hR,hpr,hu,hv,hz⟩:=nv2 h
 have hp:azp P (oaP.aSW A):=fun i=>by rw[hx];exact hu i
 have hr:azp R (oaP.aSW A):=fun i=>by rw[hx];exact hv i
 let D:=131071+B.natDegree-a
 let L₀:=oaP.nvH B.natDegree (residue (oaP.aSW A))
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=oaP.nvS P R A hinj hp hr hpr 115 (325*e) D 65 14
  178276 L₀ (by rw[hP,hR];exact le_rfl)
  (by rw[hP,hR];exact oaP.r8W A he hb (Nat.sub_le ..))
 have he':∀z∈Γ,eval (Curve.m6G g z) H=0:=by
  intro z hz'
  obtain⟨hw₁,hw₂⟩:=hz z (hΓ hz')
  apply hh g z _ _ (hw z hz') hw₁ hw₂
  · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
  · rw[nvu hx hy]
    exact h.akt z (hΓ hz')
 have:=h.m6J hΓ hn h₁ h₂ h₀ h₃ Dp Dp he'
 omega
open avX.r8a
theorem Input.r9e(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {H:Law}{e:ℕ}(hn:H≠0)(hv:degreeOf 1 H≤1)
  (hm:degreeOf 2 H<p)(hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)
  (he:a8L H≤e)(he₀:2130706434≤e)
  (hc:a6y g Γ H):Γ.card≤330100*e+96:=by
 let f (z:Γ):=a7X (g z)
 let l (z:Γ):=algebraMap K L z
 have ht (i:I):r8a.anJ f l (anchor i) (symbol r i) e:=by
  exact r8a.r8b (f:=f) (a:=l) (r8a.nuY hn hm he hx hl hv)
   (fun z=>r8a.nuV he hx hl hv (hc z z.property)) _ _
 unfold r8a.anJ at ht
 choose A hx hy hw using ht
 exact h.r8Y hΓ A he₀ hx hy fun z hz i=>hw i ⟨z,hz⟩
end
end
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
/- QuartzWeakFour -/
section
open avX avX.r8a
variable{P:Panel}{H:Law}{d:Exp}{E i j:ℕ}
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem r8S(hn:H≠0)(hm:degreeOf 3 H=0)(he:a8L H≤E)
  (hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):
  r8a.entries E H≠0:=by
 intro hz
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 obtain⟨i,hi⟩:=r8a.nva _ (r8a.nvb hx hl hv d hd)
 have hh:=nv7 hm hd
 let Q:=slice H (d 0) (d 1)
 have ht:Q.natDegree<E+1:=Nat.lt_succ_of_le ((npY ..).trans he)
 apply Polynomial.leadingCoeff_ne_zero.mpr hh
 have hv':r8a.entries E H (i,⟨Q.natDegree,ht⟩)=0:=congrFun hz _
 simp only[r8a.entries,hi,npM] at hv'
 exact hv'
theorem r9k(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:H≠0)(hv:degreeOf 1 H≤1)(hm:degreeOf 3 H=0)
  (hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)
  (he:a8L H≤E)(hE:2130706434≤E)
  (hc:a6y g Γ H):Γ.card≤330100*E+96:=by
 let f (z:Γ):=a7X (g z)
 let l (z:Γ):=algebraMap K L z
 have ht (i:I):r8a.anJ f l (anchor i) (symbol r i) E:=by
  exact r8a.r8b (f:=f) (a:=l) (r8S hn hm he hx hl hv)
   (fun z=>r8a.nuV he hx hl hv (hc z z.property)) _ _
 unfold r8a.anJ at ht
 choose A hx hy hw using ht
 exact h.r8Y hΓ A hE hx hy fun z hz i=>hw i ⟨z,hz⟩
theorem r9g(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P≤1)(hx:a7P P≤4)(ht:ap0 P)
  (he:degreeOf 3 P≤E)(hE:2130706434≤E)
  (hf:a6K (raw g) Γ P):Γ.card≤330100*E+96:=
 r9k h hΓ (nv0 hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
  ((nvZ P).trans hx) (nv1 ht) ((dYw P).trans he) hE (nvX hf)
variable{J:Switch}{f:a5j}
theorem Transfer.r9k(ht:Transfer J f g t)(h:Input r g t B V F a w)
  (hE:2130706434≤E)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P=1)(hu:a7P P≤4)
  (hl:degreeOf 0 (slope P)≤1)(he:degreeOf 3 P+4≤E)
  (hf:a6K (raw f) Γ P):Γ.card≤330100*E+96:=by
 have hb:=ht.toBase
 have hc:=hb.a6R
 have hd:degreeOf 3 (J.map2.lift (a7P P+degreeOf 1 P) P)≤E:=
  (hb.nvj ht.a7i ht.a7j ht.a7k _ P).trans
   ((Nat.add_le_add_left hu _).trans he)
 exact r9g h hΓ (hb.a7Y hn le_rfl) ((hc.slope _ P).trans hv.le)
  ((hc.jet _ P).trans hu) (hc.thin _ (nuk hv.le hl)) hd hE (ht.back hΓ hf)
end
/- QuartzFan -/
section
variable{P Q:Panel}{H:Law}{d:Exp}{n:ℕ}
def Fan(P:Panel)(n:ℕ):= ∀d∈P.support,d 1=0∨d 0+d 1≤n+1
theorem r8Z(hv:degreeOf 1 H≤1)(hl:degreeOf 0 (pderiv 1 H)≤n)
  (hhd:d∈(pack H).support):d 1=0∨d 0+d 1≤n+1:=by
 obtain⟨d,hd,rfl⟩:=nt4 (H:=H) (f:=nqe) hhd
 rw[nqf,nqg]
 have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv
 have ht:d 1=1→d 0≤n:=by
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
 omega
theorem r8R(hv:degreeOf 1 H≤1)(hl:degreeOf 0 (pderiv 1 H)≤n)
  (v:Exp→ Polynomial L):Fan (ntt (pack H) v) n:=by
 intro d hd
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 have he' (i:Fin 4) (hi:i≠2):d i≤e i:=by
  refine(le_degreeOf_of_mem_support i hm).trans ((degreeOf_mul_le ..).trans ?_)
  rw[nuu hi,zero_add,degreeOf_monomial_eq _ _ one_ne_zero]
 rcases r8Z hv hl he with hs|hs
 · exact Or.inl (Nat.eq_zero_of_le_zero ((he' 1 Dp).trans hs.le))
 · exact Or.inr ((Nat.add_le_add (he' 0 Dp) (he' 1 Dp)).trans hs)
theorem Fan.nrI(hp:Fan P n):degreeOf 0 (slope P)≤n:=by
 refine degreeOf_le_iff.mpr fun d hd=> ?_
 have ht:=hp (d+Finsupp.single 1 1) (nqA (i:=1) hd)
 simp at ht
 omega
theorem Fan.divide(hp:Fan (P*Q) n)(hv:degreeOf 1 Q=0)
  (hq:Q≠0):degreeOf 0 (slope P)≤n:=by
 have hh:=hp.nrI
 have he:slope (P*Q)=slope P*Q:=by
  rw[slope,slope,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hv,mul_zero,add_zero]
 rw[he] at hh
 by_cases hz:slope P=0
 · simp[hz]
 rw[degreeOf_mul_eq hz hq] at hh
 omega
namespace Map2
variable{M:Map2}
theorem Linear.fan(h:M.Linear)(k:ℕ)(hp:Fan P n):Fan (M.lift k P) n:=by
 intro d hd
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 rcases hp e he with hh|hh
 · exact Or.inl (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans
    ((h.nve ..).trans hh.le)))
 · exact Or.inr ((a7Q hm).trans ((h.nvd ..).trans hh))
end Map2
theorem r8Q(H:Law)(hc:degreeOf 2 H=0):
  ∃(v:Exp→ Polynomial L) (b:a6N),b≠0∧embed (ntt H v)=MvPolynomial.C b*H:=by
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples
  (nonZeroDivisors (Polynomial L)) H.support (fun d=>H.coeff d)
 have hu (d:Exp):∃u:Polynomial L,d∈H.support →
   algebraMap (Polynomial L) a6N u=algebraMap (Polynomial L) a6N b.val*H.coeff d:=by
  by_cases hd:d∈H.support
  · have hm:∃u:Polynomial L,algebraMap (Polynomial L) a6N u =
      algebraMap (Polynomial L) a6N b.val*H.coeff d:=by
     rw[←Algebra.smul_def]
     exact hb d hd
    obtain⟨u,h⟩:=hm
    exact⟨u,fun _=>h⟩
  · exact⟨0,fun h=>(hd h).elim⟩
 choose v hv using hu
 exact⟨v,_,(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
  (nonZeroDivisors.ne_zero b.property),ntD hc hv⟩
end
/- QuartzFanShift -/
section
open avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{H:Law}{J:Switch}{f:a5j}{E n:ℕ}
theorem r9f(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤4)(hv:degreeOf 1 H≤1)
  (hl:degreeOf 0 (pderiv 1 H)≤n)(he:a8L H≤E)
  (hc:a6y g Γ H):
  ∃P:Panel,P≠0∧a7P P≤4∧degreeOf 1 P≤1∧Fan P n ∧
   degreeOf 3 P≤E∧a6K (raw g) Γ P:=by
 obtain⟨v,b,hb,h₀⟩:=r8Q (pack H) (a8s H)
 let P:=ntt (pack H) v
 have hp:P≠0:=by
  intro hz
  change embed P=_ at h₀
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (a8w hm hn) h₀.symm
 refine⟨P,hp,(ntv _ _).trans ((a8v H).trans hx),
  (ntu Dp _ _).trans ((nqk H).trans hv),r8R hv hl _,
  (ntu Dp _ _).trans ((a8t H).trans he),?_⟩
 intro z hz
 apply RatFunc.algebraMap_injective L
 change embed P=_ at h₀
 rw[raw,←a7s,map_zero,h₀,map_mul,afd,a8u]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem Transfer.shift₄(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P≤1)(hu:a7P P≤4)(hl:Fan P n)(hz:degreeOf 3 P+9≤E)
  (hf:a6K (raw g) Γ P):
  ∃Q:Panel,Q≠0∧a7P Q≤4∧degreeOf 1 Q≤1∧Fan Q n∧degreeOf 3 Q+4≤E ∧
   a6K (raw f) Γ Q:=by
 let Q:=J.rev.map2.lift 5 P
 have hx:a7P P+degreeOf 1 P≤5:=by omega
 have he:=ht.toBase.a8G
 have hs:degreeOf 3 Q≤degreeOf 3 P+5:=
  ht.toBase.a7N ht.a7i ht.a7j ht.a7k hx
 refine⟨Q,he.a7Y hn hx,(he.a6R.jet _ _).trans hu,
  (he.a6R.slope _ _).trans hv,he.a6R.fan _ hl,by omega,?_⟩
 intro z hz
 have hh:=ht.toBase.a7F (ht.fit z (hΓ hz))
 exact(he.a7G hh).zero hx (hf z hz)
end
end a6H
end
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
section
variable{B C D h m v e:ℕ}
/- QuartzBundle -/
section
structure Bundle(e:ℕ) where
 base:nrT 2 3 e
 plain:base.slope=false
 cap:ℕ
 block₀:ℕ→nqq
 span:ℕ→ℕ
 r9h:ℕ→ℕ
 nz:∀k,(block₀ k).coeff 0≠0
 band:∀k,aB3 0 (span k) (r9h k*e) (block₀ k)
namespace Bundle
variable(A:Bundle e)
def covers(f:Polynomial L)(z:L):Prop:=
 f.eval A.base.x≠A.base.y→ ∀k,k≤A.cap →
  Polynomial.X^k∣nsJ (Polynomial.taylor A.base.x f) z (A.block₀ k)
def orders(m:ℕ):=m+A.cap
def term(m:ℕ)(f:Polynomial L):=(if f.eval A.base.x=A.base.y then m else 0)+A.cap
def charge(m j:ℕ):=m+A.cap-j+A.span (A.cap-j)
def power(_m j:ℕ):=A.r9h (A.cap-j)
def block(m j:ℕ):nqq:=
 Polynomial.C (offset A.base.y)^(m+A.cap-j)*A.block₀ (A.cap-j)
theorem mA0(m j:ℕ):(A.block m j).coeff 0≠0:=by
 have hn:=A.nz (A.cap-j)
 rw[Polynomial.coeff_zero_eq_eval_zero] at hn
 rw[block,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_C]
 exact mul_ne_zero (pow_ne_zero _ (nsH A.base.y)) hn
theorem rVN(m j:ℕ):
  aB3 0 (A.charge m j) (A.power m j*e) (A.block m j):=by
 have hb:=((aB3.C (s:=0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
   (m+A.cap-j)).mul (A.band (A.cap-j))
 refine hb.mono (by unfold charge;omega) ?_
 rw[zero_mul,zero_add]
 exact le_rfl
def nr4(B C D h m j:ℕ):Clause (Series B C D h) where
 width:=A.base.width B j
 height:=C+1
 kcB:=A.base.width B j-A.charge m j
 rows:=C+1-A.power m j*e
 factor:=(A.block m j).coeff 0
 ne:=A.mA0 m j
 horizontal:=by have:=(A.rVN m j 0).1;omega
 vertical:=by have:=(A.rVN m j 0).2;omega
 lhs:=row A.base.x A.base.base j
 shape:=(A.base.nr4 B C D h m A.cap j).shape
def aav(B C D h m:ℕ):=
 ∑j:Fin (A.orders m),(A.nr4 B C D h m j).cost
abbrev steps(m:ℕ):=Fin (A.orders m)
abbrev column(B C m:ℕ) (j:ℕ):=
 ↥(fuK (A.base.width B j-A.charge m j) (C+1-A.power m j*e))
abbrev rVT(B C m:ℕ):=(j:A.steps m)→ A.column B C m j
abbrev slots(B C m:ℕ):=(j:A.steps m)→ ↥(fuK (A.base.width B j) (C+1))
def entry(m j k:ℕ):Row:=
 (Polynomial.X^k*A.block m k).coeff j
theorem mWA(m:ℕ){j k:ℕ}(hk:j<k):A.entry m j k=0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_right (Nat.not_le_of_lt hk)]
theorem rVR(m j:ℕ):A.entry m j j≠0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
 exact A.mA0 m j
theorem rVS(j k:ℕ)(p:A.column B C m k):
  A.entry m j k*p.val∈fuK (A.base.width B j) (C+1):=by
 rcases lt_or_ge j k with hh|hh
 · rw[A.mWA _ hh,zero_mul]
   exact Submodule.zero_mem _
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left hh]
 have hw:A.base.width B k≤A.base.width B j:=by
  unfold nrT.width
  split<;>omega
 have hb:=A.rVN m k (j-k)
 exact nrm p.property (by omega) (by omega)
def vector(b:A.rVT B C m)(j:A.steps m):Row:=
 ∑k:A.steps m,A.entry m j k*(b k).val
theorem rV7(b:A.rVT B C m)(j:A.steps m):
  A.vector b j∈fuK (A.base.width B j) (C+1):=
 Submodule.sum_mem _ (fun k _=>A.rVS j k (b k))
theorem rV6(b:A.rVT B C m)(hb:∀j,A.vector b j=0):b=0:=by
 funext i
 induction i using WellFoundedLT.induction with
 | ind i ih=>
  apply Subtype.ext
  have hz:=hb i
  rw[vector,Finset.sum_eq_single i] at hz
  · exact(mul_eq_zero.mp hz).resolve_left (A.rVR _ _)
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h₁|h₁
    · have hz':(b k).val=0:=congrArg Subtype.val (ih k h₁)
      rw[hz',mul_zero]
    · rw[A.mWA _ h₁,zero_mul]
  · exact fun hh=>(hh (mem_univ i)).elim
def operator(B C D h m:ℕ):Series B C D h×A.rVT B C m →ₗ[L] A.slots B C m where
 toFun p j:=⟨row A.base.x A.base.base j p.1-A.vector p.2 j,
  Submodule.sub_mem _ ((A.base.nr4 B C D h m A.cap j).shape p.1) (A.rV7 p.2 j)⟩
 map_add' p q:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
   map_add,mul_add,sum_add_distrib]
  abel
 map_smul' a p:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
   map_smul,RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial(b:A.rVT B C m):nqq:=
 ∑k:A.steps m,Polynomial.X^(k:ℕ)*A.block m k*Polynomial.C (b k).val
theorem rVV(b:A.rVT B C m)(j:A.steps m):
  (A.polynomial b).coeff j=A.vector b j:=by
 rw[polynomial,Polynomial.finsetSum_coeff]
 simp only[Polynomial.coeff_mul_C,vector,entry]
theorem agE(B C D h m:ℕ):
  finrank L (A.slots B C m)≤A.aav B C D h m+finrank L (A.rVT B C m):=by
 rw[finrank_pi_fintype,finrank_pi_fintype,aav,←sum_add_distrib]
 simp only[column,nrl,Clause.cost,nr4]
 exact sum_le_sum fun i _=>by omega
end Bundle
end
/- QuartzBundleRead -/
section
namespace Bundle
variable{ι:Type} [Fintype ι]{W:Type} [AddCommGroup W][Module L W][Module.Finite L W]
variable(A:ι→Bundle e)
abbrev aAU(B C m:ℕ):=(i:ι)→(A i).rVT B C m
abbrev slice(B C m:ℕ):=(i:ι)→(A i).slots B C m
def combine(B C D h m:ℕ):
  Series B C D h×aAU A B C m →ₗ[L] slice A B C m:=
 LinearMap.pi fun i=>((A i).operator B C D h m).comp
  ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies(S:Bundle e)(m:ℕ)(Q:Series B C D h):=
 ∃b:S.rVT B C m,Polynomial.X^S.orders m ∣
  site S.base.x S.base.base Q-S.polynomial b
theorem choose(m:ℕ)(P:Series B C D h →ₗ[L] W)
  (hc:(∑i,(A i).aav B C D h m)+finrank L W<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧P Q=0∧ ∀i,(A i).satisfies m Q:=by
 let F:=P.comp (LinearMap.fst L _ (aAU A B C m))
 let M:=(combine A B C D h m).prod F
 have hd:finrank L (slice A B C m×W) <
   finrank L (Series B C D h×aAU A B C m):=by
  rw[finrank_prod,finrank_prod,finrank_pi_fintype]
  conv_rhs=>rhs;rw[finrank_pi_fintype]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
  rw[add_right_comm (∑i,(A i).aav B C D h m),←sum_add_distrib]
  exact Nat.add_le_add_right (sum_le_sum fun i _=>(A i).agE B C D h m) _
 obtain⟨⟨Q,b⟩,hab,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) hd)
 have ha:=congrArg Prod.fst (LinearMap.mem_ker.mp hab)
 have he (i:ι) (j:(A i).steps m):
   row (A i).base.x (A i).base.base j Q=(A i).vector (b i) j:=by
  exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
 refine⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
 · intro hQ
   apply hn
   refine Prod.ext hQ ?_
   funext i
   exact(A i).rV6 (b i) fun j=>by rw[←he,hQ,map_zero]
 · intro i
   refine⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
   intro j hj
   rw[Polynomial.coeff_sub,sub_eq_zero]
   exact(he i ⟨j,hj⟩).trans ((A i).rVV (b i) ⟨j,hj⟩).symm
end Bundle
namespace Bundle
variable{A:Bundle e}{Q:Series B C D h}{f:Polynomial L}{z:L}
theorem recover(hq:A.satisfies m Q)(u:Polynomial L)
  (hu:nsJ u z A.base.base=Polynomial.taylor A.base.x f)
  (d:ℕ)(hd:d≤A.orders m)
  (hw:∀k,Polynomial.X^(d-k)∣nsJ u z (A.block m k)):
  (Polynomial.X-Polynomial.C A.base.x)^d∣read Q f z:=by
 obtain⟨b,hb⟩:=hq
 have ht:=map_dvd (nsJ u z) hb
 rw[map_pow,nsL,map_sub,nsQ Q u f z _ _ hu] at ht
 have ht':Polynomial.X^d∣nsJ u z (A.polynomial b):=by
  rw[polynomial,map_sum]
  refine Finset.dvd_sum fun k _=> ?_
  rw[map_mul,map_mul,map_pow,nsL]
  apply dvd_mul_of_dvd_left
  have hp:=mul_dvd_mul (dvd_refl ((Polynomial.X:Polynomial L)^(k:ℕ))) (hw k)
  rw[←pow_add] at hp
  exact(pow_dvd_pow _ (by omega:d≤(k:ℕ)+(d-(k:ℕ)))).trans hp
 exact a8E ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem ntd(hs:A.base.slope=false)(hq:A.satisfies m Q)
  (hh:f.eval A.base.x=A.base.y)(z:L):
  (Polynomial.X-Polynomial.C A.base.x)^(m+A.cap)∣read Q f z:=by
 let u:=Polynomial.taylor A.base.x f
 have hp:nsJ u z A.base.base=Polynomial.taylor A.base.x f:=by
  simp only[nrT.base,hs,Bool.false_eq_true,ite_false,nsM,u]
 have hc:Polynomial.X∣d3F u z (offset A.base.y):=by
  apply nsi
  rw[offset,map_sub,eval_X,eval_C]
  change u.eval 0-A.base.y=0
  exact sub_eq_zero.mpr ((ns3 _ _).trans hh)
 refine recover hq u hp (m+A.cap) le_rfl ?_
 intro k
 simp only[block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,nsK]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _
theorem acv(ht:A.covers f z)(hq:A.satisfies m Q):
  (Polynomial.X-Polynomial.C A.base.x)^(A.term m f)∣read Q f z:=by
 unfold term
 split
 · exact ntd A.plain hq ‹_› z
 · rename_i he
   rw[zero_add]
   have hp:nsJ (Polynomial.taylor A.base.x f) z A.base.base=Polynomial.taylor A.base.x f:=by
    simp only[nrT.base,A.plain,Bool.false_eq_true,ite_false,nsM]
   refine recover hq _ hp _ (Nat.le_add_left ..) ?_
   intro k
   rw[block,map_mul]
   exact dvd_mul_of_dvd_right (ht he _ (Nat.sub_le ..)) _
end Bundle
end
end
/- QuartzBundlePost -/
section
variable{B C D h m e:ℕ}
namespace Bundle
variable{w₁ w₂:ℕ}{ι:Type} [Fintype ι]
abbrev aSW(A:ι→Bundle e):ι→nrT 2 3 e:=fun i=>(A i).base
theorem nv4{Q:Series B C D h}{P:boo w₁}{R:boo w₂}
  (A:ι→Bundle e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:azp P (aSW A))(hr:azp R (aSW A))(hpr:IsCoprime P.divisor R.divisor)
  (f:Polynomial L)(z:L)(hf:f.natDegree≤D)
  (hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m Q)
  (hw₁:P.fEu f z)(hw₂:R.fEu f z)
  (hx:P.project B C D h Q=0)(hy:R.project B C D h Q=0)
  (hc:h≤B*P.divisor.natDegree+B*R.divisor.natDegree + ∑i,(A i).term m f):
  read Q f z=0:=by
 let j (i:ι):=(A i).term m f
 let b (i:ι):=(Polynomial.X-Polynomial.C (A i).base.x)^j i
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i k hik=>
   (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i=>Bundle.acv (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).term m f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have h₀:P.divisor^B*R.divisor^B∣read Q f z:=
  hpr.pow.mul_dvd (P.nvp hx hw₁) (R.nvp hy hw₂)
 have h₁:=((nvI (B:=B) hp j).mul_left
  (nvI (B:=B) hr j)).mul_dvd h₀ hd
 by_contra hn
 have hb: ∏i,b i≠0:=ne_zero_of_dvd_ne_zero hn hd
 have h₂:=Polynomial.natDegree_le_of_dvd h₁ hn
 change (P.divisor^B*R.divisor^B * ∏i,b i).natDegree≤_ at h₂
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
  Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
 exact(hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (aKZ Q z hf))
theorem nvS(P:boo w₁)(R:boo w₂)
  (A:ι→Bundle e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:azp P (aSW A))(hr:azp R (aSW A))(hpr:IsCoprime P.divisor R.divisor)
  (B C D m a h:ℕ)
  (hh:h≤B*P.divisor.natDegree+B*R.divisor.natDegree+(a*m+(∑i,(A i).cap)))
  (hd:(∑i,(A i).aav B C D h m) +
   (boo.size B C w₁ P.divisor.natDegree+boo.size B C w₂ R.divisor.natDegree) <
   finrank L (Series B C D h)):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:a5j) (z:K),
    let f:=a7X (g z)
    let l:=algebraMap K L z
    f.natDegree≤D→a≤ score (aSW A) f→(∀i,(A i).covers f l) →
    P.fEu f l→R.fEu f l→eval (Curve.m6G g z) H=0:=by
 let M:=(P.project B C D h).prod (R.project B C D h)
 rw[←P.nvo,←R.nvo,←finrank_prod] at hd
 obtain⟨Q,hQ,hM,hs⟩:=Bundle.choose A m M hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=nqX Q
 refine⟨law Q,nq0 hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f l hf hh' hw hw₁ hw₂
 rw[nqY,nv4 A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
  (congrArg Prod.snd hM),map_zero]
 simp only[term,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul]
 exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Bundle
end
section
variable{B C D h m v e:ℕ}
namespace Bundle
/- QuartzBundleCost -/
section
variable(A:Bundle e)
def fee₀(B m:ℕ):=
 ∑j∈range (A.orders m),(A.base.width B j-(A.base.width B j-A.charge m j))
def fee₁(B m:ℕ):=
 ∑j∈range (A.orders m),(A.base.width B j-A.charge m j)*A.power m j
theorem nuL(B C D h m:ℕ):
  A.aav B C D h m≤A.fee₀ B m*(C+1)+A.fee₁ B m*e:=by
 unfold aav fee₀ fee₁
 rw[sum_mul,sum_mul,←sum_add_distrib,←Fin.sum_univ_eq_sum_range]
 exact sum_le_sum fun j _=>nuS (A.base.width B j) (C+1)
  (A.charge m j) (A.power m j) e
theorem r8U(C D h:ℕ):
  (C+1)*(75*h)≤finrank L (Series 74 C D h)+(C+1)*(D*2775):=by
 rw[dimension,←Nat.mul_add]
 apply Nat.mul_le_mul_left
 have hs:(∑j:Fin (74+1),(j:ℕ))=2775:=by
  rw[Fin.sum_univ_eq_sum_range (fun j=>j)]
  decide
 have h₀:=sum_le_sum (s:=(univ:Finset (Fin (74+1))))
  (fun j _=>(show h≤h-D*(j:ℕ)+D*(j:ℕ) by omega))
 rw[sum_add_distrib,←mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
 exact h₀
theorem r9j(C w n:ℕ):
  boo.size 74 C w n=(C+1)*2775*n+w*137825*n:=by
 have h₁:(∑i∈range 75,(74-i))=2775:=by decide
 have h₂:(∑i∈range 75,(74-i)^2)=137825:=by decide
 calc
  _= ∑i∈range 75,((C+1)*(74-i)*n+w*(74-i)^2*n):=by
   refine sum_congr rfl fun i _=> ?_
   ring
  _=_:=by rw[sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,←mul_sum,h₁,h₂]
def ap9(d:ℕ):=if 4≤d then 24 else if 3≤d then 10 else 0
def d4D(d k:ℕ):=
 if 4≤d then k/3+(if k%3=0 then 0 else 1) else 2*k
def r9d(d k:ℕ):=
 if 4≤d then 6*(k/3)+(if k%3=2 then 3 else k%3) else k
structure ajh(d:ℕ):Prop where
 cap:A.cap=ap9 d
 span:A.span=d4D d
 power:A.r9h=r9d d
theorem nGF(d:ℕ)(hf:A.ajh d)(D h:ℕ):
  A.aav 74 (400*e) D h 42 ≤
   903*(400*e+1)+(if 3≤d then 585*(400*e+1)+660*e else 0) +
    (if 4≤d then 831*(400*e+1)+5620*e else 0):=by
 refine(A.nuL ..).trans ?_
 have hf₀:A.fee₀ 74 42=if 4≤d then 2319 else if 3≤d then 1488 else 903:=by
  simp only[fee₀,orders,nrT.width,A.plain,Bool.false_eq_true,ite_false,
   charge,hf.cap,hf.span,ap9,d4D]
  by_cases h4:4≤d
  · simp only[h4,ite_true];decide
  by_cases h3:3≤d<;>simp only[h4,h3,ite_false,ite_true]<;>decide
 have hf₁:A.fee₁ 74 42=if 4≤d then 6280 else if 3≤d then 660 else 0:=by
  simp only[fee₁,orders,nrT.width,A.plain,Bool.false_eq_true,ite_false,
   charge,power,hf.cap,hf.span,hf.power,ap9,d4D,r9d]
  by_cases h4:4≤d
  · simp only[h4,ite_true];decide
  by_cases h3:3≤d<;>simp only[h4,h3,ite_false,ite_true]<;>decide
 rw[hf₀,hf₁]
 split_ifs<;>omega
end
/- QuartzBundleTest -/
section
variable{x y:L}{S:Polynomial L→ L→ Prop}{n d a k b:ℕ}
def r8P(x y:L)(e d:ℕ)(S:Polynomial L→ L→ Prop):Prop:=
 ∃A:Bundle e,A.base.x=x∧A.base.y=y∧A.ajh d ∧
  ∀f z,S f z→ A.covers f z
structure Test(x y:L) (S:Polynomial L→ L→ Prop) (n d b:ℕ) where
 w:nqq
 nz:w.coeff 0≠0
 bd:aB3 0 d b w
 check:∀f z,S f z→f.eval x≠y →
  Polynomial.X^n∣nsJ (Polynomial.taylor x f) z w
namespace Test
def weaken(t:Test x y S n d b){d' b':ℕ}(hd:d≤d')(hb:b≤b'):
  Test x y S n d' b':=⟨t.w,t.nz,t.bd.mono hd hb,t.check⟩
def unit:Test x y S 0 0 0 where
 w:=Polynomial.C 1
 nz:=by simp
 bd:=aB3.C (by simp) (by simp)
 check:=by intro f z _ _;rw[pow_zero];exact one_dvd _
def pow(t:Test x y S n d b)(k:ℕ):Test x y S (n*k) (d*k) (b*k) where
 w:=t.w^k
 nz:=by
  have hz:=t.nz
  rw[Polynomial.coeff_zero_eq_eval_zero] at hz
  rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow]
  exact pow_ne_zero _ hz
 bd:=t.bd.pow k
 check:=by
  intro f z h hm
  rw[map_pow,pow_mul]
  exact pow_dvd_pow_of_dvd (t.check f z h hm) _
def mul{m u v:ℕ}(t:Test x y S n d b)(t':Test x y S m u v):
  Test x y S (n+m) (d+u) (b+v) where
 w:=t.w*t'.w
 nz:=by
  have hz:=t.nz
  have hz':=t'.nz
  rw[Polynomial.coeff_zero_eq_eval_zero] at hz hz'
  rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul]
  exact mul_ne_zero hz hz'
 bd:=t.bd.mul t'.bd
 check:=by
  intro f z h hm
  rw[map_mul,pow_add]
  exact mul_dvd_mul (t.check f z h hm) (t'.check f z h hm)
end Test
theorem possible(T:∀k,Nonempty (Test x y S k (d4D d k) (r9d d k*e))):
  r8P x y e d S:=by
 let W (k:ℕ):=Classical.choice (T k)
 let base:nrT 2 3 e:=⟨x,y,false,1,one_ne_zero,by simp,by simp⟩
 refine⟨⟨base,rfl,ap9 d,fun k=>(W k).w,d4D d,r9d d,
  fun k=>(W k).nz,fun k=>(W k).bd⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,?_⟩
 intro f z hf hm k hk
 have hc:=(W k).check f z hf hm
 exact hc
theorem r9b(hx:d≤2):r8P x y e d S:=by
 let base:nrT 2 3 e:=⟨x,y,false,1,one_ne_zero,by simp,by simp⟩
 refine⟨⟨base,rfl,ap9 d,fun _=>Polynomial.C 1,d4D d,r9d d,
  fun k=>by simp,fun k=>aB3.C (by simp) (by simp)⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,?_⟩
 intro f z hf hm k hk
 change k≤ap9 d at hk
 have hb:ap9 d=0:=by unfold ap9;split_ifs<;>omega
 rw[show k=0 by omega,pow_zero]
 exact one_dvd _
theorem r9c(t:Test x y S 1 2 e):r8P x y e 3 S:=by
 apply possible
 intro k
 have he:=t.pow k
 rw[one_mul,Nat.mul_comm e k] at he
 exact⟨he⟩
theorem r9a(t:Test x y S 1 1 e)(u:Test x y S 2 1 (3*e))
  (v:Test x y S 3 1 (6*e)):r8P x y e 4 S:=by
 apply possible
 intro k
 have tr:Nonempty (Test x y S (k%3) (if k%3=0 then 0 else 1)
   ((if k%3=2 then 3 else k%3)*e)):=by
  rcases show k%3=0∨k%3=1∨k%3=2 by omega with h|h|h
  · simpa only[h,ite_true,zero_mul,show ¬ (0:ℕ)=2 by decide,ite_false] using
     (⟨Test.unit⟩:Nonempty (Test x y S 0 0 0))
  · simpa[h] using (⟨t⟩:Nonempty (Test x y S 1 1 e))
  · simpa[h] using (⟨u⟩:Nonempty (Test x y S 2 1 (3*e)))
 obtain⟨w⟩:=tr
 have ht:=(v.pow (k/3)).mul w
 rw[Nat.div_add_mod,one_mul,mul_assoc,Nat.mul_comm e (k/3),
   ←mul_assoc,←Nat.add_mul] at ht
 exact⟨ht⟩
end
end Bundle
end
end avX
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzStamp -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
variable{B C D h m v e:ℕ}
namespace apZ
def sao:Polynomial L →+* Row:=Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
def dye:Polynomial L →+* nqq:=Polynomial.C.comp sao
theorem sap(a:L):sao (Polynomial.C a)=MvPolynomial.C a:=Polynomial.eval₂_C ..
theorem saq:sao Polynomial.X=MvPolynomial.X 1:=Polynomial.eval₂_X ..
theorem sas{P:Polynomial L}(hn:P≠0):sao P≠0:=by
 let E:Row →+* Polynomial L:=MvPolynomial.eval₂Hom Polynomial.C ![0,Polynomial.X]
 have he:E.comp sao=RingHom.id (Polynomial L):=by
  apply Polynomial.ringHom_ext
  · intro a
    rw[RingHom.comp_apply,sap,RingHom.id_apply]
    exact MvPolynomial.eval₂Hom_C ..
  · rw[RingHom.comp_apply,saq,RingHom.id_apply]
    exact MvPolynomial.eval₂Hom_X' ..
 intro hz
 apply hn
 rw[←RingHom.id_apply (α:=Polynomial L) P,←he,RingHom.comp_apply,hz,map_zero]
theorem sar(P:Polynomial L)(i:Fin 2):
  degreeOf i (sao P)≤P.natDegree*degreeOf i (MvPolynomial.X 1:Row):=by
 conv_lhs=>rw[P.as_sum_range_C_mul_X_pow,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 rw[map_mul,sap,map_pow,saq]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 exact(degreeOf_pow_le ..).trans
  (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hd)))
theorem sau(P:Polynomial L):degreeOf 0 (sao P)=0:=by
 have h:=sar P 0
 rw[degreeOf_X_of_ne Dp,mul_zero] at h
 exact Nat.eq_zero_of_le_zero h
theorem r9u{P:Polynomial L}{n:ℕ}(hd:P.natDegree≤n):
  aB3 0 0 n (dye P):=by
 have h:=sar P 1
 rw[degreeOf_X_self,mul_one] at h
 exact aB3.C (sau P).le (h.trans hd)
theorem r9v(P:Polynomial L):(dye P).coeff 0=sao P:=Polynomial.coeff_C_zero
theorem r9w(P u:Polynomial L)(z:L):
  nsJ u z (dye P)=Polynomial.C (P.eval z):=by
 rw[dye,RingHom.comp_apply,nsK]
 have he:(d3F u z).comp sao=Polynomial.C.comp (Polynomial.evalRingHom z):=by
  apply Polynomial.ringHom_ext
  · intro a
    rw[RingHom.comp_apply,sap,RingHom.comp_apply,Polynomial.coe_evalRingHom,
     Polynomial.eval_C]
    exact MvPolynomial.eval₂Hom_C ..
  · rw[RingHom.comp_apply,saq,RingHom.comp_apply,Polynomial.coe_evalRingHom,
     Polynomial.eval_X]
    exact MvPolynomial.eval₂Hom_X' ..
 exact DFunLike.congr_fun he P
theorem san:aB3 0 0 0 Polynomial.X:=by
 intro j
 rw[Polynomial.coeff_X]
 split<;>simp
end apZ
end avX
end
/- QuartzRigidData -/
section
open a6C (L a7X)
open scoped Classical Polynomial
namespace Rigid
open Polynomial
structure Data(R:Type) where
 k:R
 l:R
 a:R
 b:R
 c:R
 d:R
 e:R
 f:R
 g:R
 h:R
namespace Data
variable{R S:Type} [CommRing R][CommRing S]
def map(φ:R →+* S)(D:Data R):Data S:=
 ⟨φ D.k,φ D.l,φ D.a,φ D.b,φ D.c,φ D.d,φ D.e,φ D.f,φ D.g,φ D.h⟩
def alpha(D:Data R):=D.a*D.l^2-D.c*D.k*D.l-D.d*D.k^2
def beta(D:Data R):=
 5*D.alpha^2+2*(-D.a*D.l^2+(D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2)*D.alpha +
  4*D.k*D.l*(D.e*D.l^3+D.f*D.k*D.l^2+D.g*D.k^2*D.l+D.h*D.k^3)
def lower(D:Data R)(u:R):=u^3*(D.l*u-D.k)
def first(D:Data R)(u v:R):= -D.a*u^2+D.c*u^3+D.d*u^4+D.k*u^2*v
def next(D:Data R)(u v:R):=
 D.e*u+D.f*u^2+D.g*u^3+D.h*u^4+(D.a*u+D.b*u^2)*v
def residual(D:Data R)(t u v:R):=D.lower u+t*D.first u v+t^2*D.next u v
def one(D:Data R)(U M:R):=D.l*U-D.k*M
def two(D:Data R)(T U M:R):=2*D.k*D.l*D.one U M-T*D.alpha*M
def three(D:Data R)(T U M:R):=6*D.k^2*D.l*D.two T U M+T^2*D.beta*M
theorem r9N(φ:R →+* S)(D:Data R):φ D.alpha=(D.map φ).alpha:=by
 simp only[alpha,map,map_sub,map_mul,map_pow]
theorem r9O(φ:R →+* S)(D:Data R):φ D.beta=(D.map φ).beta:=by
 simp only[beta,r9N,map,map_add,map_mul,map_pow,map_neg,map_ofNat]
theorem map_one(φ:R →+* S)(D:Data R)(U M:R):
  φ (D.one U M)=(D.map φ).one (φ U) (φ M):=by
 simp only[one,map,map_sub,map_mul]
theorem r9Q(φ:R →+* S)(D:Data R)(T U M:R):
  φ (D.two T U M)=(D.map φ).two (φ T) (φ U) (φ M):=by
 simp only[two,r9N,map_one,map,map_sub,map_mul,map_ofNat]
theorem r9P(φ:R →+* S)(D:Data R)(T U M:R):
  φ (D.three T U M)=(D.map φ).three (φ T) (φ U) (φ M):=by
 simp only[three,r9O,r9Q,map,map_add,map_mul,map_pow,map_ofNat]
end Data
end Rigid
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
variable{B C D h m v e:ℕ}
/- QuartzStampBand -/
section
open Rigid
variable{P Q:nqq}{u w n:ℕ}
theorem aB3.sub(hp:aB3 0 u v P)(hq:aB3 0 u v Q):aB3 0 u v (P-Q):=by
 intro j
 rw[Polynomial.coeff_sub]
 exact⟨(degreeOf_sub_le ..).trans (max_le (hp j).1 (hq j).1),
  (degreeOf_sub_le ..).trans (max_le (hp j).2 (hq j).2)⟩
theorem aB3.neg(hp:aB3 0 u v P):aB3 0 u v (-P):=by
 intro j
 rw[Polynomial.coeff_neg,degreeOf_neg,degreeOf_neg]
 exact hp _
theorem aB3.f44(n:ℕ):aB3 0 0 0 (n:nqq):=by
 rw[←map_natCast Polynomial.C,←map_natCast (MvPolynomial.C:L →+* Row)]
 exact aB3.C (by rw[degreeOf_C]) (by rw[degreeOf_C])
namespace apZ
structure Sized(D:Data nqq) (n:ℕ):Prop where
 k:aB3 0 0 n D.k
 l:aB3 0 0 n D.l
 a:aB3 0 0 n D.a
 b:aB3 0 0 n D.b
 c:aB3 0 0 n D.c
 d:aB3 0 0 n D.d
 e:aB3 0 0 n D.e
 f:aB3 0 0 n D.f
 g:aB3 0 0 n D.g
 h:aB3 0 0 n D.h
variable{D:Data nqq}
theorem Sized.alpha(hd:Sized D n):aB3 0 0 (3*n) D.alpha:=by
 refine aB3.sub (aB3.sub ?_ ?_) ?_
 · exact(hd.a.mul (hd.l.pow 2)).mono le_rfl (by omega)
 · exact((hd.c.mul hd.k).mul hd.l).mono le_rfl (by omega)
 · exact(hd.d.mul (hd.k.pow 2)).mono le_rfl (by omega)
theorem Sized.beta(hd:Sized D n):aB3 0 0 (6*n) D.beta:=by
 have h₂:aB3 0 0 0 (2:nqq):=aB3.f44 2
 have h₃:aB3 0 0 0 (3:nqq):=aB3.f44 3
 have h₄:aB3 0 0 0 (4:nqq):=aB3.f44 4
 have h₅:aB3 0 0 0 (5:nqq):=aB3.f44 5
 have hs:aB3 0 0 (3*n)
   (-D.a*D.l^2+(D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2):=by
  refine aB3.add (aB3.add ?_ ?_) ?_
  · exact(hd.a.neg.mul (hd.l.pow 2)).mono le_rfl (by omega)
  · exact(((hd.b.add ((h₃.mul hd.c).mono le_rfl (by omega))).mul hd.k).mul hd.l).mono
     le_rfl (by omega)
  · exact((h₄.mul hd.d).mul (hd.k.pow 2)).mono le_rfl (by omega)
 have ht:aB3 0 0 (4*n)
   (D.e*D.l^3+D.f*D.k*D.l^2+D.g*D.k^2*D.l+D.h*D.k^3):=by
  refine aB3.add (aB3.add (aB3.add ?_ ?_) ?_) ?_
  · exact(hd.e.mul (hd.l.pow 3)).mono le_rfl (by omega)
  · exact((hd.f.mul hd.k).mul (hd.l.pow 2)).mono le_rfl (by omega)
  · exact((hd.g.mul (hd.k.pow 2)).mul hd.l).mono le_rfl (by omega)
  · exact(hd.h.mul (hd.k.pow 3)).mono le_rfl (by omega)
 refine aB3.add (aB3.add ?_ ?_) ?_
 · exact(h₅.mul (hd.alpha.pow 2)).mono le_rfl (by omega)
 · exact((h₂.mul hs).mul hd.alpha).mono le_rfl (by omega)
 · exact(((h₄.mul hd.k).mul hd.l).mul ht).mono le_rfl (by omega)
variable{U M:nqq}
theorem Sized.one(hd:Sized D n)(hy:aB3 0 1 1 U)(hm:aB3 0 0 0 M):
  aB3 0 1 (n+2) (D.one U M):=
 ((hd.l.mul hy).mono Dp (by omega)).sub ((hd.k.mul hm).mono Dp (by omega))
theorem Sized.two(hd:Sized D n)(hy:aB3 0 1 1 U)(hm:aB3 0 0 0 M):
  aB3 0 1 (3*(n+2)) (D.two Polynomial.X U M):=by
 have h₂:aB3 0 0 0 (2:nqq):=aB3.f44 2
 exact((((h₂.mul hd.k).mul hd.l).mul (hd.one hy hm)).mono Dp (by omega)).sub
  (((san.mul hd.alpha).mul hm).mono Dp (by omega))
theorem Sized.three(hd:Sized D n)(hy:aB3 0 1 1 U)(hm:aB3 0 0 0 M):
  aB3 0 1 (6*(n+2)) (D.three Polynomial.X U M):=by
 have h₆:aB3 0 0 0 (6:nqq):=aB3.f44 6
 exact((((h₆.mul (hd.k.pow 2)).mul hd.l).mul (hd.two hy hm)).mono Dp (by omega)).add
  ((((san.pow 2).mul hd.beta).mul hm).mono Dp (by omega))
end apZ
end
/- QuartzStampForce -/
section
namespace apZ
open Rigid
structure Ground(U M:nqq):Prop where
 up:aB3 0 1 1 U
 down:aB3 0 0 0 M
 level:degreeOf 0 (U.eval 0)=1
 nz:M.eval 0≠0
variable{U M:nqq}
theorem Ground.top(h:Ground U M):U.eval 0≠0:=by
 intro he
 have ht:=h.level
 rw[he,degreeOf_zero] at ht
 exact Nat.zero_ne_one ht
theorem Ground.aLs(h:Ground U M):degreeOf 0 (M.eval 0)=0:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero]
 exact Nat.eq_zero_of_le_zero (h.down 0).1
theorem Ground.r9S(h:Ground U M){a b:Polynomial L}(hn:a≠0∨b≠0):
  sao b*U.eval 0-sao a*M.eval 0≠0:=by
 intro he
 have ht:=sub_eq_zero.mp he
 by_cases hb:b=0
 · rw[hb,map_zero,zero_mul] at ht
   exact mul_ne_zero (sas (hn.resolve_right (not_not.mpr hb))) h.nz ht.symm
 have hu:=congrArg (degreeOf 0) ht
 rw[degreeOf_mul_eq (sas hb) h.top,sau,h.level] at hu
 have hv:=degreeOf_mul_le 0 (sao a) (M.eval 0)
 rw[sau,h.aLs] at hv
 omega
def aL6{R:Type} [CommRing R](a b c U M:R):=c*U^2+(b*U*M+a*M^2)
theorem Ground.sae(h:Ground U M){a b c:Polynomial L}
  (hn:a≠0∨b≠0∨c≠0):
  aL6 (sao a) (sao b) (sao c) (U.eval 0) (M.eval 0)≠0:=by
 have h₀:degreeOf 0 (sao a*M.eval 0^2)≤0:=by
  refine(degreeOf_mul_le ..).trans ?_
  rw[sau,degreeOf_pow_eq _ _ _ h.nz,h.aLs]
 unfold aL6
 by_cases hc:c=0
 · rw[hc,map_zero,zero_mul,zero_add]
   by_cases hb:b=0
   · rw[hb,map_zero,zero_mul,zero_mul,zero_add]
     exact mul_ne_zero (sas (by tauto:a≠0)) (pow_ne_zero _ h.nz)
   have h₁:degreeOf 0 (sao b*U.eval 0*M.eval 0)=1:=by
    rw[degreeOf_mul_eq (mul_ne_zero (sas hb) h.top) h.nz,
     degreeOf_mul_eq (sas hb) h.top,h.aLs,h.level,sau]
   intro hz
   have he:=degreeOf_add_eq_of_degreeOf_lt (h₀.trans_lt (show 0<degreeOf 0 (sao b*U.eval 0*M.eval 0) by rw[h₁];decide))
   rw[hz,degreeOf_zero,h₁] at he
   exact Nat.zero_ne_one he
 have h₁:degreeOf 0 (sao b*U.eval 0*M.eval 0)≤1:=by
  refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_mul_le ..) le_rfl).trans ?_)
  rw[sau,h.level,h.aLs]
 have h₂:degreeOf 0 (sao c*U.eval 0^2)=2:=by
  rw[degreeOf_mul_eq (sas hc) (pow_ne_zero _ h.top),degreeOf_pow_eq _ _ _ h.top,
   sau,h.level]
 intro hz
 have h₃:degreeOf 0 (sao b*U.eval 0*M.eval 0+sao a*M.eval 0^2)≤1:=
  (degreeOf_add_le ..).trans (max_le h₁ (h₀.trans Dp))
 have he:=degreeOf_add_eq_of_degreeOf_lt (h₃.trans_lt (show 1<degreeOf 0 (sao c*U.eval 0^2) by rw[h₂];decide))
 rw[hz,degreeOf_zero,h₂] at he
 exact(by decide:(0:ℕ)≠2) he
end apZ
end
end avX
end
section
open a6C (L a7X)
open scoped Classical
namespace Rigid
open Polynomial
/- QuartzRigid -/
section
theorem r9t:(2:L)≠0:=by
 change ((2:ℕ):L)≠0
 rw[Ne,CharP.cast_eq_zero_iff L K1.p]
 decide
theorem sag:(6:L)≠0:=by
 change ((6:ℕ):L)≠0
 rw[Ne,CharP.cast_eq_zero_iff L K1.p]
 decide
theorem deriv₁(u:Polynomial L):u.derivative.eval 0=u.coeff 1:=by
 rw[←coeff_zero_eq_eval_zero,coeff_derivative]
 simp
theorem deriv₂(u:Polynomial L):u.derivative.derivative.eval 0=u.coeff 2*2:=by
 rw[deriv₁,coeff_derivative]
 norm_num
theorem cut₃{u v w:Polynomial L}(hn:Polynomial.X^3∣u+Polynomial.X*v+Polynomial.X^2*w):
  u.eval 0=0∧u.derivative.eval 0+v.eval 0=0 ∧
   u.derivative.derivative.eval 0+2*v.derivative.eval 0+2*w.eval 0=0:=by
 have h₀:=X_pow_dvd_iff.mp hn 0 Dp
 have h₁:=X_pow_dvd_iff.mp hn 1 Dp
 have h₂:=X_pow_dvd_iff.mp hn 2 Dp
 rw[pow_two,mul_assoc Polynomial.X] at h₀ h₁ h₂
 simp only[coeff_add,coeff_X_mul,coeff_X_mul_zero,add_zero] at h₀ h₁ h₂
 rw[deriv₂,deriv₁,deriv₁,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,
  ←coeff_zero_eq_eval_zero]
 refine⟨?_,h₁,?_⟩
 · simpa using h₀
 · linear_combination 2*h₂
theorem join₃{u:Polynomial L}(h₀:u.eval 0=0)(h₁:u.derivative.eval 0=0)
  (h₂:u.derivative.derivative.eval 0=0):Polynomial.X^3∣u:=by
 rw[ X_pow_dvd_iff]
 intro j hj
 interval_cases j
 · exact(coeff_zero_eq_eval_zero _).trans h₀
 · exact(deriv₁ _).symm.trans h₁
 · rw[deriv₂] at h₂
   exact(mul_eq_zero.mp h₂).resolve_right r9t
end
namespace Data
/- QuartzRigidJet -/
section
variable(D:Data L)(u:Polynomial L)
structure Step(D:Data L) (y w v:L):Prop where
 root:D.l*y=D.k
 slope:2*D.k*w-D.a+D.c*y+D.d*y^2=0
 second:3*D.k*y*v+10*D.k*w^2+2*(-D.a+(D.b+3*D.c)*y+4*D.d*y^2)*w +
  2*(D.e+D.f*y+D.g*y^2+D.h*y^3)=0
theorem moV(hy:u.eval 0≠0)(hs:D.l*u.eval 0=D.k)
  (h:((D.map C).lower u).derivative.eval 0+((D.map C).first u u.derivative).eval 0=0):
  2*D.k*u.derivative.eval 0-D.a+D.c*u.eval 0+D.d*(u.eval 0)^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 hy)
 rw[mul_zero]
 simp only[lower,first,map,pow_succ,pow_zero,derivative_mul,derivative_C,
  map_sub,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,one_mul,
  zero_mul,zero_add] at h
 rw[←hs] at h ⊢
 linear_combination h
theorem saf(hy:u.eval 0≠0)(hs:D.l*u.eval 0=D.k)
  (h:((D.map C).lower u).derivative.derivative.eval 0 +
    2*((D.map C).first u u.derivative).derivative.eval 0 +
    2*((D.map C).next u u.derivative).eval 0=0):
  3*D.k*u.eval 0*u.derivative.derivative.eval 0+10*D.k*(u.derivative.eval 0)^2 +
  2*(-D.a+(D.b+3*D.c)*u.eval 0+4*D.d*(u.eval 0)^2)*u.derivative.eval 0 +
  2*(D.e+D.f*u.eval 0+D.g*(u.eval 0)^2+D.h*(u.eval 0)^3)=0:=by
 apply mul_left_cancel₀ hy
 rw[mul_zero]
 simp only[lower,first,next,map,pow_succ,pow_zero,derivative_mul,derivative_C,
  _root_.map_add,_root_.map_zero,_root_.map_sub,_root_.map_neg,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,
  one_mul,zero_mul,zero_add] at h
 rw[←hs] at h ⊢
 linear_combination h
theorem extract(hy:u.eval 0≠0)
  (h:Polynomial.X^3∣(D.map C).residual Polynomial.X u u.derivative):
  D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0):=by
 obtain⟨h₀,h₁,h₂⟩:=cut₃ h
 simp only[lower,map,eval_mul,eval_pow,eval_sub,eval_C] at h₀
 have hs:=sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ hy))
 exact⟨hs,D.moV u hy hs h₁,D.saf u hy hs h₂⟩
variable{D}{y w v:L}
theorem Step.r9m(hs:D.Step y w v):D.alpha=2*D.k*D.l^2*w:=by
 have h:=hs.slope
 rw[alpha,←hs.root]
 rw[←hs.root] at h
 linear_combination-D.l^2*h
theorem Step.r9p(hs:D.Step y w v):
  12*D.k^3*D.l^3*v+2*D.beta=0:=by
 have h:=hs.second
 rw[beta,hs.r9m,←hs.root]
 rw[←hs.root] at h
 linear_combination 4*(D.l*y)*D.l^4*h
end
/- QuartzRigidTest -/
section
variable{D:Data L}{u:Polynomial L}
theorem join₂{p:Polynomial L}(h₀:p.eval 0=0)(h₁:p.derivative.eval 0=0):
  Polynomial.X^2∣p:=by
 rw[ X_pow_dvd_iff]
 intro j hj
 interval_cases j
 · exact(coeff_zero_eq_eval_zero _).trans h₀
 · exact(deriv₁ _).symm.trans h₁
def r9l(D:Data L)(u:Polynomial L):=
 D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0)
theorem r9l.first(h:D.r9l u):Polynomial.X∣(D.map C).one u 1:=by
 rw[ X_dvd_iff,coeff_zero_eq_eval_zero]
 simp only[one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one]
 exact sub_eq_zero.mpr (Step.root h)
theorem r9l.second(h:D.r9l u):Polynomial.X^2∣(D.map C).two Polynomial.X u 1:=by
 apply join₂
 · simp only[two,one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one,
    eval_X,Step.root h,sub_self,mul_zero,zero_mul]
 · rw[two,←r9N]
   simp only[one,map,map_sub,derivative_mul,derivative_one,derivative_X,derivative_C,
    derivative_ofNat,eval_sub,eval_mul,eval_C,eval_zero,eval_one,eval_ofNat,
    mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero]
   rw[Step.r9m h]
   ring
theorem r9l.arP(h:D.r9l u):Polynomial.X^3∣(D.map C).three Polynomial.X u 1:=by
 let t:=(D.map C).two Polynomial.X u 1
 have h₀:t.eval 0=0:=by
  rw[←coeff_zero_eq_eval_zero]
  exact X_pow_dvd_iff.mp h.second 0 Dp
 have h₁:t.derivative.eval 0=0:=by
  rw[deriv₁]
  exact X_pow_dvd_iff.mp h.second 1 Dp
 have h₂:t.derivative.derivative.eval 0=2*D.k*D.l^2*u.derivative.derivative.eval 0:=by
  unfold t
  rw[two,←r9N]
  simp only[one,map,map_sub,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
   derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,
   eval_mul,eval_C,eval_ofNat]
  ring
 rw[three,←r9O]
 change Polynomial.X^3∣6*C D.k^2*C D.l*t+Polynomial.X^2*C D.beta*1
 apply join₃
 · simp[h₀]
 · simp[derivative_mul,h₀,h₁,pow_two]
 · simp only[pow_two,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
    derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,
    eval_add,eval_mul,eval_C,eval_one,eval_ofNat,h₂]
   linear_combination Step.r9p h
theorem r9l.r9R(h:D.r9l u)(M:Polynomial L):
  Polynomial.X^1∣(D.map C).one (M*u) M∧Polynomial.X^2∣(D.map C).two Polynomial.X (M*u) M ∧
   Polynomial.X^3∣(D.map C).three Polynomial.X (M*u) M:=by
 refine⟨?_,?_,?_⟩
 · rw[pow_one,show(D.map C).one (M*u) M=M*(D.map C).one u 1 by unfold one;ring]
   exact dvd_mul_of_dvd_right h.first _
 · rw[show(D.map C).two Polynomial.X (M*u) M=M*(D.map C).two Polynomial.X u 1 by unfold two one;ring]
   exact dvd_mul_of_dvd_right h.second _
 · rw[show(D.map C).three Polynomial.X (M*u) M=M*(D.map C).three Polynomial.X u 1 by unfold three two one;ring]
   exact dvd_mul_of_dvd_right h.arP _
end
end Data
end Rigid
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
/- QuartzApex -/
section
theorem sax{a b c t i j k r:ℕ}:
  vector a b c t=vector i j k r↔a=i∧b=j∧c=k∧t=r:=by
 constructor
 · intro h
   exact⟨DFunLike.congr_fun h 0,DFunLike.congr_fun h 1,
    DFunLike.congr_fun h 2,DFunLike.congr_fun h 3⟩
 · rintro ⟨rfl,rfl,rfl,rfl⟩
   rfl
theorem r7m(d:Exp):d=vector (d 0) (d 1) (d 2) (d 3):=by
 ext i
 fin_cases i<;>rfl
namespace r7n
variable{u x z i j k r:ℕ}{P:Panel}{d:Exp}
theorem scale₀(a:L):
  scale (monomial (vector u 0 x z) a)=monomial (vector u 0 (x+u) z) a:=by
 simp only[nq7,map_mul,map_pow,nrt,nrx,nrz,nrA,map_one,
  vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,mul_pow]
 ring
theorem scale₁(a:L):
  scale (monomial (vector u 1 x z) a) =
   monomial (vector (u+1) 0 (x+u) z) a+monomial (vector u 1 (x+u+1) z) a:=by
 simp only[nq7,map_mul,map_pow,nrt,nrx,nry,nrz,nrA,
  vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,pow_one,mul_pow]
 ring
theorem r9s(a b c t i j k r:ℕ)(e:L):
  (monomial (vector a b c t) e).coeff (vector i j k r) =
   if a=i∧b=j∧c=k∧t=r then e else 0:=by
 rw[coeff_monomial]
 split_ifs<;>first | rfl | simp_all only[sax,not_true_eq_false]
theorem r9J(hd:d 1≤1)(a:L)(i r:ℕ):
  (scale (monomial d a)).coeff (vector (i+1) 0 i r) =
   (monomial d a).coeff (vector i 1 0 r):=by
 rw[r7m d]
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
 · rw[h,scale₀,r9s,r9s]
   rw[ite_eq_right (show ¬(d 0=i+1∧0=0∧d 2+d 0=i∧d 3=r) by
    rintro ⟨h₀,_,h₂,_⟩;omega),ite_eq_right (show ¬(d 0=i∧0=1∧d 2=0∧d 3=r) from fun hc=>Nat.zero_ne_one hc.2.1)]
 · rw[h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,r9s,r9s,r9s]
   have he:(d 0+1=i+1∧0=0∧d 2+d 0=i∧d 3=r)↔
     (d 0=i∧1=1∧d 2=0∧d 3=r):=by
    constructor<;>rintro ⟨ha,_,hb,hc⟩<;>exact⟨by omega,rfl,by omega,hc⟩
   rw[ite_eq_right (show ¬(d 0=i+1∧1=0∧d 2+d 0+1=i∧d 3=r)
     from fun hc=>Nat.one_ne_zero hc.2.1),add_zero]
   split
   · rename_i hc;rw[ite_eq_left (he.mp hc)]
   · rename_i hc;rw[ite_eq_right (mt he.mpr hc)]
theorem r9r(hd:d 1≤1)(a:L)(i k r:ℕ):
  (scale (monomial d a)).coeff (vector (i+1) 0 (k+i+1) r) =
   (monomial d a).coeff (vector (i+1) 0 k r)+(monomial d a).coeff (vector i 1 (k+1) r):=by
 rw[r7m d]
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
 · rw[h,scale₀,r9s,r9s,r9s]
   have he:(d 0=i+1∧0=0∧d 2+d 0=k+i+1∧d 3=r)↔
     (d 0=i+1∧0=0∧d 2=k∧d 3=r):=by
    constructor<;>rintro ⟨ha,_,hb,hc⟩<;>exact⟨ha,rfl,by omega,hc⟩
   rw[ite_eq_right (show ¬(d 0=i∧0=1∧d 2=k+1∧d 3=r)
     from fun hc=>Nat.zero_ne_one hc.2.1),add_zero]
   split
   · rename_i hc;rw[ite_eq_left (he.mp hc)]
   · rename_i hc;rw[ite_eq_right (mt he.mpr hc)]
 · rw[h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,r9s,r9s,r9s,r9s]
   have he:(d 0+1=i+1∧0=0∧d 2+d 0=k+i+1∧d 3=r)↔
     (d 0=i∧1=1∧d 2=k+1∧d 3=r):=by
    constructor<;>rintro ⟨ha,_,hb,hc⟩<;>exact⟨by omega,rfl,by omega,hc⟩
   rw[ite_eq_right (show ¬(d 0=i+1∧1=0∧d 2+d 0+1=k+i+1∧d 3=r)
     from fun hc=>Nat.one_ne_zero hc.2.1),add_zero,
    ite_eq_right (show ¬(d 0=i+1∧1=0∧d 2=k∧d 3=r)
     from fun hc=>Nat.one_ne_zero hc.2.1),zero_add]
   split
   · rename_i hc;rw[ite_eq_left (he.mp hc)]
   · rename_i hc;rw[ite_eq_right (mt he.mpr hc)]
theorem aGe(hv:degreeOf 1 P≤1)(hq:a9b^(i+1)∣scale P)(r:ℕ):
  P.coeff (vector i 1 0 r)=0:=by
 have h:(scale P).coeff (vector (i+1) 0 i r)=0:=by
  by_contra hn
  exact(Nat.not_succ_le_self i) (a7r.mp hq _ (mem_support_iff.mpr hn))
 refine Eq.trans ?_ h
 rw[P.as_sum,map_sum,coeff_sum,coeff_sum]
 exact sum_congr rfl fun d hd=>(r9J (degreeOf_le_iff.mp hv _ hd) _ _ _).symm
theorem kDh(hv:degreeOf 1 P≤1)(hq:a9b^(k+i+2)∣scale P)(r:ℕ):
  P.coeff (vector (i+1) 0 k r)+P.coeff (vector i 1 (k+1) r)=0:=by
 have h:(scale P).coeff (vector (i+1) 0 (k+i+1) r)=0:=by
  by_contra hn
  exact(Nat.not_succ_le_self _) (a7r.mp hq _ (mem_support_iff.mpr hn))
 refine Eq.trans ?_ h
 rw[P.as_sum,map_sum,coeff_sum,coeff_sum,coeff_sum,←sum_add_distrib]
 exact sum_congr rfl fun d hd=>(r9r (degreeOf_le_iff.mp hv _ hd) _ _ _ _).symm
end r7n
end
namespace r7n
variable{i j k r u v:ℕ}{P:Panel}{d:Exp}
/- QuartzApexPlane -/
section
def face(P:Panel)(i j k:ℕ):Polynomial L:=
 ∑t∈range (degreeOf 3 P+1),Polynomial.monomial t (P.coeff (vector i j k t))
theorem r7w(P:Panel)(i j k:ℕ):(face P i j k).natDegree≤degreeOf 3 P:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht=> ?_
 exact(Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp ht))
theorem r9y(P:Panel)(i j k t:ℕ):
  (face P i j k).coeff t=P.coeff (vector i j k t):=by
 rw[face,Polynomial.finsetSum_coeff,sum_eq_single t,Polynomial.coeff_monomial_same]
 · intro b _ hb
   exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hb)
 · intro he
   rw[Polynomial.coeff_monomial_same]
   by_contra hn
   have hd:t≤degreeOf 3 P:=le_degreeOf_of_mem_support 3 (mem_support_iff.mpr hn)
   exact he (mem_range.mpr (Nat.lt_succ_of_le hd))
theorem dfp(hd:d∈P.support):face P (d 0) (d 1) (d 2)≠0:=by
 intro hh
 have he:=r9y P (d 0) (d 1) (d 2) (d 3)
 rw[hh,Polynomial.coeff_zero,←r7m] at he
 exact mem_support_iff.mp hd he.symm
theorem r9z(he:∀d∈P.support,d 0=i→d 1=j→d 2=k→False):
  face P i j k=0:=by
 ext t
 rw[r9y,Polynomial.coeff_zero]
 by_contra hn
 exact he _ (mem_support_iff.mpr hn) rfl rfl rfl
theorem r9I(hv:degreeOf 1 P≤1)(hq:a9b^(i+1)∣scale P):
  face P i 1 0=0:=by
 ext t
 rw[r9y,Polynomial.coeff_zero]
 exact aGe hv hq _
theorem r9q(hv:degreeOf 1 P≤1)(hq:a9b^(k+i+2)∣scale P):
  face P (i+1) 0 k= -face P i 1 (k+1):=by
 apply eq_neg_of_add_eq_zero_left
 ext t
 rw[Polynomial.coeff_add,r9y,r9y,Polynomial.coeff_zero]
 exact kDh hv hq _
def r9A(P:Panel)(n:ℕ):=
 ∑i∈range 5, ∑j∈range 2, ∑k∈range n,
  ∑t∈range (degreeOf 3 P+1),monomial (vector i j k t) (P.coeff (vector i j k t))
theorem r9B(P:Panel)(n i j k t:ℕ):
  (r9A P n).coeff (vector i j k t) =
   if i<5∧j<2∧k<n∧t<degreeOf 3 P+1 then P.coeff (vector i j k t) else 0:=by
 simp only[r9A,coeff_sum,r9s,ite_and,Finset.sum_ite_irrel,
  Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_range]
theorem truncate(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(n:ℕ):
  a9b^n∣P-r9A P n:=by
 refine a7r.mpr fun d hd=> ?_
 by_contra! hk
 have h:=mem_support_iff.mp hd
 rw[coeff_sub,r7m d,r9B] at h
 split at h
 · exact h (sub_self _)
 · rename_i he
   rw[sub_zero,←r7m] at h
   have hd':=mem_support_iff.mpr h
   have h₀:=nqS.mp hu d hd'
   have h₁:=degreeOf_le_iff.mp hv d hd'
   have h₂:=le_degreeOf_of_mem_support 3 hd'
   omega
theorem r9C(P:Panel)(n:ℕ)(u v:Polynomial L)(z:L):
  insert u v z (r9A P n)= ∑i∈range 5, ∑j∈range 2, ∑k∈range n,
   Polynomial.C ((face P i j k).eval z)*(u^i*v^j*Polynomial.X^k):=by
 simp only[r9A,map_sum,nsw,vector₀,vector₁,vector₂,vector₃,
  face,Polynomial.eval_finsetSum,Polynomial.eval_monomial,map_mul,map_pow,sum_mul]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun k _=>
  sum_congr rfl fun t _=> ?_
 ring
end
/- QuartzApexContact -/
section
theorem sah(hd:d∈P.support)(hh:d 1=1):
  d 0≤degreeOf 0 (slope P):=by
 let m:=d-Finsupp.single 1 1
 have hm:m+Finsupp.single 1 1=d:=by
  ext i
  by_cases hi:i=1
  · subst i;simp[m,hh]
  · simp[m,hi]
 have hm':m∈(slope P).support:=by
  rw[slope,mem_support_iff,coeff_pderiv,hm]
  simpa[m,hh] using mem_support_iff.mp hd
 simpa[m] using le_degreeOf_of_mem_support 0 hm'
theorem sai(A:Frame)(P:Panel):slope (A.move P)=A.move (slope P):=by
 unfold slope
 induction P using MvPolynomial.induction_on with
 | C a=>rw[A.nq8,pderiv_C,map_zero]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i hp=>
  have hu:pderiv 1 (A.move (MvPolynomial.X i))=A.move (pderiv 1 (MvPolynomial.X i)):=by
   fin_cases i<;>simp[Frame.nq9,Frame.center,nrN,nrO,a9b,nrS,pderiv_X]
  rw[map_mul,pderiv_mul,pderiv_mul,hp,hu,map_add,map_mul,map_mul]
theorem oto(A:Frame)(hv:degreeOf 1 P≤1)(hb:degreeOf 0 (slope P)≤2):
  degreeOf 0 (slope (A.move P))≤2:=by
 rw[sai]
 refine(nqx _).trans ((A.a8h _).trans (nqS.mpr fun d hd=> ?_))
 have h₀:=degreeOf_le_iff.mp hb d hd
 have h₁:=degreeOf_le_iff.mp (nub hv).le d hd
 omega
theorem r9n(A:Frame)(hi:Irreducible P)(hu:a7P P≤4)
  (hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤2):
  ¬ a9b^5∣A.shift P:=by
 intro hq
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have hd':=A.boundary_order₄ (n:=4) hu hv hq hd hx
 have h₀:d 0=4:=by omega
 have h₁:d 1=0:=by omega
 have hs:=(A.a8k P).trans hv.le
 have hz:face (A.move P) 3 1 1=0:=by
  refine r9z fun j hj hj₀ hj₁ _=> ?_
  have hn:=(sah hj hj₁).trans (oto A hv.le hb)
  omega
 rw[A.a8O] at hq
 have ht:=r9q (k:=0) (i:=3) hs hq
 rw[hz,neg_zero] at ht
 exact dfp hd (by rw[h₀,h₁,hx];exact ht)
theorem sav(hv:degreeOf 1 P≤1)(hq:a9b^(r+1)∣scale P)
  (hl:i+k<r):face P i j k=0:=by
 refine r9z fun d hd hd₀ hd₁ hd₂=> ?_
 have hs:=nrv hv hq hd
 have hh:=degreeOf_le_iff.mp hv _ hd
 omega
theorem saw(hb:degreeOf 0 (slope P)≤2)(hl:2< i):
  face P i 1 k=0:=by
 refine r9z fun d hd hd₀ hd₁ _=> ?_
 exact hl.not_ge (hd₀ ▸ (sah hd hd₁).trans hb)
end
/- QuartzApexLocal -/
section
structure axQ(P:Panel) (n:ℕ):Prop where
 jet:a7P P≤4
 slope:degreeOf 1 P≤1
 low:degreeOf 0 (a6H.slope P)≤2
 ajR:∃d∈P.support,d 2=0
 order:a9b^n∣scale P
variable{n:ℕ}
theorem r9K(A:Frame)(hi:Irreducible P)(hu:a7P P≤4)
  (hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤2)(hq:a9b^n∣A.shift P):
  axQ (A.move P) n:=by
 rw[A.a8O] at hq
 exact⟨(A.a8h P).trans hu,(A.a8k P).trans hv.le,oto A hv.le hb,
  A.boundary hi hv,hq⟩
theorem sak(h:axQ P 3)(hd:d∈P.support)(hx:d 2=0):
  d 1=0∧2≤d 0∧d 0≤4:=by
 have h₀:=nqS.mp h.jet _ hd
 have h₁:=degreeOf_le_iff.mp h.slope _ hd
 have ht:=nrv (n:=2) h.slope h.order hd
 have hv:d 1≠1:=by
  intro hv
  have ha:=(sah hd hv).trans h.low
  have hb:d 0=2:=by omega
  exact dfp hd (by rw[hb,hv,hx];exact r9I (i:=2) h.slope h.order)
 omega
theorem sal(h:axQ P 3):
  face P 2 0 0≠0∨face P 3 0 0≠0∨face P 4 0 0≠0:=by
 obtain⟨d,hd,hx⟩:=h.ajR
 obtain⟨hv,h₀,h₁⟩:=sak h hd hx
 have hn:=dfp hd
 rw[hv,hx] at hn
 rcases show d 0=2∨d 0=3∨d 0=4 by omega with he|he|he
 · exact Or.inl (he ▸ hn)
 · exact Or.inr (Or.inl (he ▸ hn))
 · exact Or.inr (Or.inr (he ▸ hn))
theorem r9F(h:axQ P 4):
  face P 2 1 1≠0∨face P 4 0 0≠0:=by
 have h':axQ P 3:={h with order:=(pow_dvd_pow _ (by decide:3≤4)).trans h.order}
 have he:=r9q (i:=2) (k:=0) h.slope h.order
 have hh:=sal h'
 rw[sav (r:=3) (i:=2) (k:=0) (j:=0) h.slope h.order Dp,
  he,neg_ne_zero] at hh
 exact hh.resolve_left (fun hh=>hh rfl)
theorem equation{u v:Polynomial L}{z:L}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hs:insert u v z P=0)(n:ℕ):
  Polynomial.X^n∣ ∑i∈range 5, ∑j∈range 2, ∑k∈range n,
   Polynomial.C ((face P i j k).eval z)*(u^i*v^j*Polynomial.X^k):=by
 have hx:=map_dvd (insert u v z) (truncate hu hv n)
 rw[map_pow,a7O,map_sub,hs,zero_sub,dvd_neg] at hx
 rwa[r9C] at hx
end
/- QuartzApexRead -/
section
open Rigid
variable{U:Polynomial L}{z:L}
theorem sam(h:axQ P 3)(hs:sample U z P=0)(hy:U.eval 0≠0):
  (face P 2 0 0).eval z+(face P 3 0 0).eval z*U.eval 0 +
   (face P 4 0 0).eval z*(U.eval 0)^2=0:=by
 have h000:face P 0 0 0=0:=sav (r:=2) h.slope h.order Dp
 have h010:face P 0 1 0=0:=sav (r:=2) h.slope h.order Dp
 have h100:face P 1 0 0=0:=sav (r:=2) h.slope h.order Dp
 have h110:face P 1 1 0=0:=sav (r:=2) h.slope h.order Dp
 have h210:face P 2 1 0=0:=r9I (i:=2) h.slope h.order
 have h310:face P 3 1 0=0:=saw h.low Dp
 have h410:face P 4 1 0=0:=saw h.low Dp
 have he:=equation h.jet h.slope hs 1
 rw[pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at he
 simp only[sum_range_succ,range_zero,sum_empty,h000,h010,h100,h110,h210,h310,h410,Polynomial.eval_zero,
  map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] at he
 apply mul_left_cancel₀ (pow_ne_zero 2 hy)
 rw[mul_zero]
 linear_combination he
def table(P:Panel):Data (Polynomial L):=
 ⟨face P 2 1 1,face P 4 0 0,face P 1 1 2,face P 2 1 2,
  face P 3 0 1,face P 4 0 1,face P 1 0 2,face P 2 0 2,
  face P 3 0 2,face P 4 0 2⟩
theorem r9G(h:axQ P 4)(hs:sample U z P=0):
  Polynomial.X^3∣(((table P).map (Polynomial.evalRingHom z)).map Polynomial.C).residual
   Polynomial.X U U.derivative:=by
 have h000:face P 0 0 0=0:=sav (r:=3) h.slope h.order Dp
 have h001:face P 0 0 1=0:=sav (r:=3) h.slope h.order Dp
 have h002:face P 0 0 2=0:=sav (r:=3) h.slope h.order Dp
 have h010:face P 0 1 0=0:=sav (r:=3) h.slope h.order Dp
 have h011:face P 0 1 1=0:=sav (r:=3) h.slope h.order Dp
 have h012:face P 0 1 2=0:=sav (r:=3) h.slope h.order Dp
 have h100:face P 1 0 0=0:=sav (r:=3) h.slope h.order Dp
 have h101:face P 1 0 1=0:=sav (r:=3) h.slope h.order Dp
 have h110:face P 1 1 0=0:=sav (r:=3) h.slope h.order Dp
 have h111:face P 1 1 1=0:=sav (r:=3) h.slope h.order Dp
 have h200:face P 2 0 0=0:=sav (r:=3) h.slope h.order Dp
 have h210:face P 2 1 0=0:=sav (r:=3) h.slope h.order Dp
 have h310:face P 3 1 0=0:=saw h.low Dp
 have h311:face P 3 1 1=0:=saw h.low Dp
 have h312:face P 3 1 2=0:=saw h.low Dp
 have h410:face P 4 1 0=0:=saw h.low Dp
 have h411:face P 4 1 1=0:=saw h.low Dp
 have h412:face P 4 1 2=0:=saw h.low Dp
 have h300:=r9q (i:=2) (k:=0) h.slope h.order
 have h201:=r9q (i:=1) (k:=1) h.slope h.order
 have he:=equation h.jet h.slope hs 3
 simp only[sum_range_succ,range_zero,sum_empty,h000,h001,h002,h010,h011,h012,h100,h101,h110,h111,h200,h210,h310,h311,h312,h410,h411,h412,h300,h201,
  Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,
  Polynomial.eval_neg,map_neg] at he
 refine he.trans (dvd_of_eq ?_)
 simp only[Data.residual,Data.next,Data.first,Data.lower,Data.map,table,
  Polynomial.coe_evalRingHom]
 ring
end
end r7n
end a6H
end
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace avX
variable{B C D h m v e:ℕ}
namespace apZ
open Rigid a6H a6H.r7n Bundle
variable{x y:L}{S:Polynomial L→ L→ Prop}{P:Panel}{U M:nqq}{n:ℕ}
/- QuartzStampSolve -/
section
def nyO(P:Panel)(x y:L)(U M:nqq)(S:Polynomial L→ L→ Prop):Prop:=
 ∀f z,S f z→f.eval x≠y→ ∃u:Polynomial L,u.eval 0≠0∧sample u z P=0 ∧
  nsJ (Polynomial.taylor x f) z U=nsJ (Polynomial.taylor x f) z M*u
theorem observe(D:Data (Polynomial L))(u:Polynomial L)(z:L):
  (D.map dye).map (nsJ u z)=(D.map (Polynomial.evalRingHom z)).map Polynomial.C:=by
 simp only[Data.map,r9w,Polynomial.coe_evalRingHom]
theorem hidden{R:Polynomial L}(hn:R≠0)(hd:R.natDegree≤n)
  (hs:∀f z,S f z→f.eval x≠y→R.eval z=0):
  r8P x y (n+2) 4 S:=by
 let t:Test x y S 1 0 n:=⟨dye R,by rw[r9v];exact sas hn,
  r9u hd,by
   intro f z hf hm
   rw[r9w R,hs f z hf hm,map_zero]
   exact dvd_zero _⟩
 exact r9a (t.weaken Dp (by omega))
  ((t.pow 2).weaken Dp (by omega))
  ((t.pow 3).weaken Dp (by omega))
theorem r9M(h:axQ P 3)(hh:nyO P x y U M S)
  (hu:Ground U M)(he:degreeOf 3 P≤n):r8P x y (n+2) 3 S:=by
 let a:=face P 2 0 0
 let b:=face P 3 0 0
 let c:=face P 4 0 0
 refine r9c ⟨aL6 (dye a) (dye b) (dye c) U M,?_,?_,?_⟩
 · rw[Polynomial.coeff_zero_eq_eval_zero,aL6]
   simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    ←Polynomial.coeff_zero_eq_eval_zero,r9v]
   simp only[Polynomial.coeff_zero_eq_eval_zero]
   exact hu.sae (sal h)
 · have ha:=r9u ((r7w P 2 0 0).trans he)
   have hb:=r9u ((r7w P 3 0 0).trans he)
   have hc:=r9u ((r7w P 4 0 0).trans he)
   refine aB3.add ?_ (aB3.add ?_ ?_)
   · exact(hc.mul (hu.up.pow 2)).mono Dp (by omega)
   · exact((hb.mul hu.up).mul hu.down).mono Dp (by omega)
   · exact(ha.mul (hu.down.pow 2)).mono Dp (by omega)
 · intro f z hf hm
   obtain⟨u,hy,hs,hp⟩:=hh f z hf hm
   have ht:=sam h hs hy
   rw[pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
   simp only[aL6,map_add,map_mul,map_pow,r9w,hp,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,a,b,c]
   linear_combination ((nsJ (Polynomial.taylor x f) z M).eval 0)^2*ht
theorem saj(he:degreeOf 3 P≤n):Sized ((table P).map dye) n:=by
 constructor<;>exact r9u ((r7w P _ _ _).trans he)
end
/- QuartzStampFour -/
section
variable{D:Data (Polynomial L)}
theorem r9x(R:Polynomial L):(dye R).eval 0=sao R:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero,r9v]
theorem Ground.nonempty(hu:Ground U M)(hk:D.k≠0)(hl:D.l≠0):
  let T:=D.map dye
  (T.one U M).coeff 0≠0∧(T.two Polynomial.X U M).coeff 0≠0 ∧
   (T.three Polynomial.X U M).coeff 0≠0:=by
 let T:=D.map dye
 have h₂:(2:Row)≠0:=by
  rw[←map_ofNat (MvPolynomial.C:L →+* Row) 2]
  exact MvPolynomial.C_ne_zero.mpr r9t
 have h₆:(6:Row)≠0:=by
  rw[←map_ofNat (MvPolynomial.C:L →+* Row) 6]
  exact MvPolynomial.C_ne_zero.mpr sag
 have hn:(T.one U M).eval 0≠0:=by
  rw[Data.one,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul]
  rw[show T.l.eval 0=sao D.l from r9x _,show T.k.eval 0=sao D.k from r9x _]
  exact hu.r9S (a:=D.k) (b:=D.l) (.inr hl)
 have hk':T.k.eval 0≠0:=by rw[show T.k.eval 0=sao D.k from r9x _];exact sas hk
 have hl':T.l.eval 0≠0:=by rw[show T.l.eval 0=sao D.l from r9x _];exact sas hl
 have hn':(T.two Polynomial.X U M).eval 0≠0:=by
  simp only[Data.two,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
   zero_mul,sub_zero,Polynomial.eval_ofNat]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ hk') hl') hn
 simp only[Polynomial.coeff_zero_eq_eval_zero]
 refine⟨hn,hn',?_⟩
 simp only[Data.three,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
  Polynomial.eval_pow,Polynomial.eval_ofNat,zero_pow (by decide:2≠0),zero_mul,add_zero]
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₆ (pow_ne_zero _ hk')) hl') hn'
theorem r9L(h:axQ P 4)(hh:nyO P x y U M S)
  (hu:Ground U M)(he:degreeOf 3 P≤n):r8P x y (n+2) 4 S:=by
 let D:=table P
 have hd:D.k≠0∨D.l≠0:=r9F h
 by_cases hk:D.k=0
 · refine hidden (hd.resolve_left (not_not.mpr hk)) ((r7w P _ _ _).trans he) ?_
   intro f z hf hm
   obtain⟨u,hy,hs,_⟩:=hh f z hf hm
   have ht:=Data.extract _ u hy (r9G h hs)
   have hw:D.l.eval z*u.eval 0=D.k.eval z:=ht.root
   rw[hk,Polynomial.eval_zero] at hw
   exact(mul_eq_zero.mp hw).resolve_right hy
 by_cases hl:D.l=0
 · refine hidden hk ((r7w P _ _ _).trans he) ?_
   intro f z hf hm
   obtain⟨u,hy,hs,_⟩:=hh f z hf hm
   have ht:=Data.extract _ u hy (r9G h hs)
   have hw:D.l.eval z*u.eval 0=D.k.eval z:=ht.root
   rw[hl,Polynomial.eval_zero,zero_mul] at hw
   exact hw.symm
 let T:=D.map dye
 have ht:Sized T n:=saj he
 obtain⟨hn₁,hn₂,hn₃⟩:=hu.nonempty hk hl
 have read (f:Polynomial L) (z:L) (hf:S f z) (hm:f.eval x≠y):
   let ρ:=nsJ (Polynomial.taylor x f) z
   Polynomial.X^1∣ρ (T.one U M) ∧
   Polynomial.X^2∣ρ (T.two Polynomial.X U M) ∧
   Polynomial.X^3∣ρ (T.three Polynomial.X U M):=by
  obtain⟨u,hy,hs,hp⟩:=hh f z hf hm
  have hw:(D.map (Polynomial.evalRingHom z)).r9l u:=Data.extract _ u hy (r9G h hs)
  dsimp only
  rw[Data.map_one,Data.r9Q,Data.r9P,hp,nsL]
  unfold T
  rw[observe]
  exact hw.r9R _
 exact r9a
  ⟨T.one U M,hn₁,ht.one hu.up hu.down,fun f z hf hm=>(read f z hf hm).1⟩
  ⟨T.two Polynomial.X U M,hn₂,ht.two hu.up hu.down,fun f z hf hm=>(read f z hf hm).2.1⟩
  ⟨T.three Polynomial.X U M,hn₃,ht.three hu.up hu.down,fun f z hf hm=>(read f z hf hm).2.2⟩
end
end apZ
end avX
end
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open avX
namespace Germ
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{A:Frame}
/- QuartzGerm -/
section
def post(A:Frame)(P:Polynomial K):nqq:=
 (Polynomial.taylor A.α (avX.lift P)).map MvPolynomial.C
def fixed(c:L):nqq:=Polynomial.C (MvPolynomial.C c)
def r9Z(A:Frame)(F:a5j):nqq:=
 post A (F 0)+avX.label*post A (F 1-F 0)
def sac(A:Frame)(B V:Polynomial K)(w:K):nqq:=
 (avX.label-fixed (label w))*post A (V%B) -
  post A B*(fixed A.c₀+fixed A.c₁*avX.label)
def head(A:Frame)(B V:Polynomial K)(F:a5j)(w:K):=
 r9Z A F*axis+sac A B V w
theorem r9T(A:Frame)(P:Polynomial K):aB3 0 0 0 (post A P):=
 nrs _ _
theorem r9E(c:L):aB3 0 0 0 (fixed c):=
 aB3.C (by simp) (by simp)
theorem saa(A:Frame)(F:a5j):aB3 0 0 1 (r9Z A F):=by
 exact((r9T _ _).mono le_rfl Dp).add
  (((nqW (s:=0)).mul (r9T _ _)).mono le_rfl le_rfl)
theorem sad(A:Frame)(B V:Polynomial K)(w:K):
  aB3 0 0 1 (sac A B V w):=by
 have hc (c:L):=(r9E c).mono le_rfl (by decide:0≤1)
 exact((nqW.sub (hc _)).mul (r9T _ _)).sub
  (((r9T _ _).mul ((hc _).add (((r9E _).mul nqW).mono le_rfl
   Dp))).mono le_rfl Dp)
theorem r9H(A:Frame)(B V:Polynomial K)(F:a5j)(w:K):
  aB3 0 1 1 (head A B V F w):=by
 exact(((saa _ _).mul nqs).mono Dp le_rfl).add
  ((sad _ _ _ _).mono Dp le_rfl)
theorem r9X(A:Frame)(P:Polynomial K)(u:Polynomial L)(z:L):
  nsJ u z (post A P)=Polynomial.taylor A.α (avX.lift P):=nsP ..
theorem r9V(c:L)(u:Polynomial L)(z:L):
  nsJ u z (fixed c)=Polynomial.C c:=by
 rw[fixed,nsK,d3F,eval₂Hom_C]
theorem r9Y(A:Frame)(h:Input r g t B V F a w)(u:Polynomial L)(z:K):
  nsJ u (label z) (r9Z A F)=Polynomial.taylor A.α (avX.lift (F z)):=by
 rw[r9Z,map_add,map_mul,nsN,r9X,r9X]
 conv_rhs=>rw[h.affine z,map_add,map_mul,nvT,map_add,
  Polynomial.taylor_mul,Polynomial.taylor_C]
theorem r9W(A:Frame)(h:Input r g t B V F a w)
  (ho:Output B V F g f w t)(hz:z∈t):
  nsJ (Polynomial.taylor A.α (raw g z)) (label z) (head A B V F w) =
   nsJ (Polynomial.taylor A.α (raw g z)) (label z) (post A B) *
    (Polynomial.taylor A.α (raw f z)-Polynomial.C (A.c (label z))):=by
 rw[head,map_add,map_mul,nsM,r9Y A h,sac]
 simp only[map_sub,map_add,map_mul,nsN,r9V,r9X,Frame.c]
 have he:=congrArg (fun G=>Polynomial.taylor A.α (avX.lift G)) (ho z hz)
 rw[map_mul avX.lift,map_add avX.lift,map_mul avX.lift,map_mul avX.lift,nvT,
  Polynomial.taylor_mul,map_add,
  Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_C,map_sub,map_sub] at he
 change _=_*(Polynomial.taylor A.α (avX.lift (f z))-_)
 rw[mul_sub,he]
 change _*Polynomial.taylor A.α (avX.lift (g z))+_=_
 unfold label
 ring
end
/- QuartzGermFit -/
section
theorem r9o(T:nqq)(u:Polynomial L)(z:L):
  (nsJ u z T).eval 0=eval ![u.eval 0,z] (T.eval 0):=by
 induction T using Polynomial.induction_on' with
 | add P Q hP hQ=>
  rw[map_add,Polynomial.eval_add,Polynomial.eval_add,map_add,hP,hQ]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,nsL,nsK,
   Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,nsh]
  cases n with
  | zero=>simp
  | succ n=>simp
theorem r9U(h:Input r g t B V F a w)(i:I):
  (post (frame r B V F w i) B).eval 0≠0:=by
 intro hz
 have he:=r9o (post (frame r B V F w i) B) 0 0
 rw[hz,map_zero,r9X,ns3] at he
 exact nvU h.agI i he
theorem sab(h:Input r g t B V F a w)(i:I):
  (r9Z (frame r B V F w i) F).eval 0≠0:=by
 intro hz
 have he:=r9o (r9Z (frame r B V F w i) F) 0 (label w)
 rw[hz,map_zero,r9Y _ h,ns3] at he
 exact nvU (h.safe w h.anchor) i he
theorem r9D{T:nqq}(ht:aB3 0 0 1 T):degreeOf 0 (T.eval 0)=0:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero]
 exact Nat.eq_zero_of_le_zero (ht 0).1
theorem ground(h:Input r g t B V F a w)(i:I):
  let A:=frame r B V F w i
  apZ.Ground (head A B V F w) (post A B):=by
 let A:=frame r B V F w i
 refine⟨r9H A B V F w,r9T A B,?_,r9U h i⟩
 have ht:degreeOf 0 ((r9Z A F).eval 0*MvPolynomial.X 0)=1:=by
  rw[degreeOf_mul_eq (sab h i) (X_ne_zero _),r9D (saa A F),
   degreeOf_X_self]
 have hb:degreeOf 0 ((sac A B V w).eval 0)<degreeOf 0 ((r9Z A F).eval 0 *
   MvPolynomial.X 0):=by rw[ht,r9D (sad A B V w)];decide
 rw[head,Polynomial.eval_add,Polynomial.eval_mul,axis,Polynomial.eval_C]
 exact(degreeOf_add_eq_of_degreeOf_lt hb).trans ht
def delta(A:Frame)(u:Polynomial L)(z:L):=
 Polynomial.taylor A.α u-Polynomial.C (A.c z)
theorem aCr(A:Frame)(u:Polynomial L)(z:L)(P:Panel):
  sample (delta A u z) z (A.move P)=Polynomial.taylor A.α (sample u z P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>rw[A.nq8,sample,nsr,sample,nsr,Polynomial.taylor_C]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,map_mul,Polynomial.taylor_mul,hp]
  congr 1
  fin_cases i
  · change sample _ _ (A.move nrN)=Polynomial.taylor _ (sample _ _ nrN)
    rw[A.nrc,map_add,sample,sample,nss,A.nsv,nss,delta,sub_add_cancel]
  · change sample _ _ (A.move nrO)=Polynomial.taylor _ (sample _ _ nrO)
    rw[A.l5Q,sample,sample,nst,nst,delta,map_sub,Polynomial.derivative_C,
     sub_zero,Polynomial.taylor_derivative]
  · change sample _ _ (A.move a9b)=Polynomial.taylor _ (sample _ _ a9b)
    rw[A.nre,map_add,sample,sample,a7O,nsr,a7O,Polynomial.taylor_X]
  · change sample _ _ (A.move nrS)=Polynomial.taylor _ (sample _ _ nrS)
    rw[A.nrf,sample,sample,nsu,nsu,Polynomial.taylor_C]
end
end Germ
end a6H
end
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzBundleBudget -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open MvPolynomial Finset Module
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace avX
variable{B C D h m v e:ℕ}
namespace Bundle
open a6H (cnt)
variable(A:Bundle e)
theorem saR(d:ℕ)(hf:A.ajh d)(D h:ℕ):
  A.aav 74 (519*e) D h 42 ≤
   903*(519*e+1)+(if 3≤d then 585*(519*e+1)+660*e else 0) +
    (if 4≤d then 831*(519*e+1)+5620*e else 0):=by
 refine(A.nuL ..).trans ?_
 have hf₀:A.fee₀ 74 42=if 4≤d then 2319 else if 3≤d then 1488 else 903:=by
  simp only[fee₀,orders,nrT.width,A.plain,Bool.false_eq_true,ite_false,
   charge,hf.cap,hf.span,ap9,d4D]
  by_cases h4:4≤d
  · simp only[h4,ite_true];decide
  by_cases h3:3≤d<;>simp only[h4,h3,ite_false,ite_true]<;>decide
 have hf₁:A.fee₁ 74 42=if 4≤d then 6280 else if 3≤d then 660 else 0:=by
  simp only[fee₁,orders,nrT.width,A.plain,Bool.false_eq_true,ite_false,
   charge,power,hf.cap,hf.span,hf.power,ap9,d4D,r9d]
  by_cases h4:4≤d
  · simp only[h4,ite_true];decide
  by_cases h3:3≤d<;>simp only[h4,h3,ite_false,ite_true]<;>decide
 rw[hf₀,hf₁]
 split_ifs<;>omega
theorem ati{e b D n r:ℕ}(he:10653532170≤e)(hb:1018≤b)
  (hd:D≤131071+b)
  (hc:19100000000≤84975*n+108041*r):
  262144*(903*(519*e+1))+n*(585*(519*e+1)+660*e)+r*(831*(519*e+1)+5620*e) +
   (boo.size 74 (519*e) 1 b+boo.size 74 (519*e) p b)+(519*e+1)*(D*2775) <
   (519*e+1)*(75*(74*b+74*b+(178276*42+(10*n+14*r)))):=by
 rw[r9j,r9j]
 unfold a6J.a6M.p
 have hde:=Nat.mul_le_mul_right e hd
 have hce:=Nat.mul_le_mul_right e hc
 have hbe:=Nat.mul_le_mul_left (b-1018) he
 rw[Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
 have hm₁:=Nat.mul_le_mul_right 10653532170 hb
 have hm₂:=Nat.mul_le_mul_right e hb
 have hprod:b*10653532170+1018*e≤b*e+1018*10653532170:=by omega
 linarith only[hd,hde,hc,hce,hprod,he,hb,Nat.zero_le n,Nat.zero_le r,Nat.zero_le (r*e),Nat.zero_le (n*e)]
def height(b:ℕ)(q:I→ℕ):=74*b+74*b+(178276*42+(10*cnt q 3+14*cnt q 4))
theorem sa7(A:I→Bundle e){q:I→ℕ}(hf:∀i,(A i).ajh (q i)):
  (∑i,(A i).cap)=10*cnt q 3+14*cnt q 4:=by
 have hu (i:I):(A i).cap =
   (if 3≤q i then 10 else 0)+(if 4≤q i then 14 else 0):=by
  rw[(hf i).cap,ap9]
  split_ifs<;>omega
 simp_rw [hu]
 rw[sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,
  smul_eq_mul,Nat.mul_comm _ 10,Nat.mul_comm _ 14]
 rfl
theorem budget(A:I→Bundle e){q:I→ℕ}(hf:∀i,(A i).ajh (q i))
  {b D:ℕ}(he:10653532170≤e)(hb:1018≤b)(hd:D≤131071+b)
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4):
  (∑i,(A i).aav 74 (519*e) D (height b q) 42) +
   (boo.size 74 (519*e) 1 b+boo.size 74 (519*e) p b) <
   finrank L (Series 74 (519*e) D (height b q)):=by
 refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _=>
  saR (A i) (q i) (hf i) _ _) _) ?_
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((ati he hb hd hc).trans_le (r8U ..))
end Bundle
end avX
open avX
open a6H (cnt)
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{e:ℕ}
theorem Input.saC(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→Bundle e)(he:10653532170≤e){q:I→ℕ}
  (hf:∀i,(A i).ajh (q i))
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4)
  (hx:∀i,(A i).base.x=anchor i)(hy:∀i,(A i).base.y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (a7X (g z)) (algebraMap K L z)):
  Γ.card≤337714*e+74:=by
 have hinj:Function.Injective (fun i=>(A i).base.x):=by
  exact(fun i j hij=>nuA ((hx i).symm.trans (hij.trans (hx j))))
 have hb:1018≤B.natDegree:=by
  have:=h.lower
  omega
 obtain⟨P,R,hP,hR,hpr,hu,hv,hz⟩:=nv2 h
 have hp:azp P (Bundle.aSW A):=fun i=>by rw[hx];exact hu i
 have hr:azp R (Bundle.aSW A):=fun i=>by rw[hx];exact hv i
 let D:=131071+B.natDegree-a
 let L₀:=Bundle.height B.natDegree q
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=Bundle.nvS P R A hinj hp hr hpr 74 (519*e) D 42
  178276 L₀ (by rw[hP,hR,Bundle.sa7 A hf];exact le_rfl)
  (by rw[hP,hR];exact Bundle.budget A hf he hb (Nat.sub_le ..) hc)
 have he':∀z∈Γ,eval (Curve.m6G g z) H=0:=by
  intro z hz'
  obtain⟨hw₁,hw₂⟩:=hz z (hΓ hz')
  apply hh g z _ _ (hw z hz') hw₁ hw₂
  · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
  · rw[nvu hx hy]
    exact h.akt z (hΓ hz')
 have:=h.m6J hΓ hn h₁ h₂ h₀ h₃ Dp Dp he'
 omega
end
/- QuartzBundleFlex -/
section
namespace avX
variable{B C D h m v e:ℕ}
namespace Bundle
open a6H (cnt)
theorem r8X{e b D n r:ℕ}(he:2130706434≤e)(hb:1018≤b)
  (hd:D≤131071+b)
  (hc:19100000000≤84975*n+108041*r):
  262144*(903*(519*e+1))+n*(585*(519*e+1)+660*e)+r*(831*(519*e+1)+5620*e) +
   (boo.size 74 (519*e) 1 b+boo.size 74 (519*e) p b)+(519*e+1)*(D*2775) <
   (519*e+1)*(75*(74*b+74*b+(178276*42+(10*n+14*r)))):=by
 rw[r9j,r9j]
 unfold a6J.a6M.p
 have hde:=Nat.mul_le_mul_right e hd
 have hce:=Nat.mul_le_mul_right e hc
 have hbe:=Nat.mul_le_mul_left (b-1018) he
 rw[Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
 have hm₁:=Nat.mul_le_mul_right 2130706434 hb
 have hm₂:=Nat.mul_le_mul_right e hb
 have hprod:b*2130706434+1018*e≤b*e+1018*2130706434:=by omega
 linarith only[hd,hde,hc,hce,hprod,he,hb,Nat.zero_le n,Nat.zero_le r,Nat.zero_le (r*e),Nat.zero_le (n*e)]
theorem r8W(A:I→Bundle e){q:I→ℕ}(hf:∀i,(A i).ajh (q i))
  {b D:ℕ}(he:2130706434≤e)(hb:1018≤b)(hd:D≤131071+b)
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4):
  (∑i,(A i).aav 74 (519*e) D (height b q) 42) +
   (boo.size 74 (519*e) 1 b+boo.size 74 (519*e) p b) <
   finrank L (Series 74 (519*e) D (height b q)):=by
 refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _=>
  saR (A i) (q i) (hf i) _ _) _) ?_
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((r8X he hb hd hc).trans_le (r8U ..))
end Bundle
end avX
open avX
open a6H (cnt)
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{e:ℕ}
theorem Input.saB(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→Bundle e)(he:2130706434≤e){q:I→ℕ}
  (hf:∀i,(A i).ajh (q i))
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4)
  (hx:∀i,(A i).base.x=anchor i)(hy:∀i,(A i).base.y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (a7X (g z)) (algebraMap K L z)):
  Γ.card≤337714*e+74:=by
 have hinj:Function.Injective (fun i=>(A i).base.x):=by
  exact(fun i j hij=>nuA ((hx i).symm.trans (hij.trans (hx j))))
 have hb:1018≤B.natDegree:=by
  have:=h.lower
  omega
 obtain⟨P,R,hP,hR,hpr,hu,hv,hz⟩:=nv2 h
 have hp:azp P (Bundle.aSW A):=fun i=>by rw[hx];exact hu i
 have hr:azp R (Bundle.aSW A):=fun i=>by rw[hx];exact hv i
 let D:=131071+B.natDegree-a
 let L₀:=Bundle.height B.natDegree q
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=Bundle.nvS P R A hinj hp hr hpr 74 (519*e) D 42
  178276 L₀ (by rw[hP,hR,Bundle.sa7 A hf];exact le_rfl)
  (by rw[hP,hR];exact Bundle.r8W A hf he hb (Nat.sub_le ..) hc)
 have he':∀z∈Γ,eval (Curve.m6G g z) H=0:=by
  intro z hz'
  obtain⟨hw₁,hw₂⟩:=hz z (hΓ hz')
  apply hh g z _ _ (hw z hz') hw₁ hw₂
  · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
  · rw[nvu hx hy]
    exact h.akt z (hΓ hz')
 have:=h.m6J hΓ hn h₁ h₂ h₀ h₃ Dp Dp he'
 omega
end
end
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
/- QuartzGermBundle -/
section
open avX
namespace Germ
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{A:Frame}
theorem saJ(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hz:z∈t)(i:I)(hm:(raw g z).eval (anchor i)≠symbol r i):
  (delta (frame r B V F w i) (raw f z) (label z)).eval 0≠0:=by
 intro he
 rw[delta,Polynomial.eval_sub,Polynomial.eval_C,ns3,sub_eq_zero] at he
 let u:=P1.node i
 have hs:B.eval u≠0:=h.agI i
 have hf:(F z).eval u≠0:=h.safe z hz i
 change ((f z).map label).eval (label u) =
  label (((F 0).eval u*r i-w*(V%B).eval u)/B.eval u) +
   label (((F 1-F 0).eval u*r i+(V%B).eval u)/B.eval u)*label z at he
 rw[Polynomial.eval_map_apply,←map_mul,←map_add] at he
 have he':=label.injective he
 rw[div_mul_eq_mul_div,←add_div,eq_div_iff hs] at he'
 have hb:=congrArg (Polynomial.eval u) (ho z hz)
 rw[Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
  Polynomial.eval_C] at hb
 apply hm
 change ((g z).map label).eval (label u)=label (r i)
 rw[Polynomial.eval_map_apply]
 apply congrArg label
 apply mul_left_cancel₀ hf
 have hm':(F z).eval u*r i =
   (F 0).eval u*r i+z*(F 1-F 0).eval u*r i:=by
  rw[h.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,add_mul]
 rw[hm']
 linear_combination he'-hb
def ahE(g:a5j)(Γ:Finset K)(u:Polynomial L)(x:L):Prop:=
 ∃z∈Γ,u=raw g z∧x=label z
variable{P:Panel}{q:I→ℕ}{E:ℕ}
theorem sa1(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hp:a6K (raw f) Γ P)(i:I):
  let A:=frame r B V F w i
  apZ.nyO (A.move P) (anchor i) (symbol r i) (head A B V F w)
   (post A B) (ahE g Γ):=by
 let A:=frame r B V F w i
 dsimp only
 rintro _ _ ⟨z,hz,rfl,rfl⟩ hm
 refine⟨delta A (raw f z) (label z),saJ ho h (hΓ hz) i hm,?_,r9W A h ho (hΓ hz)⟩
 rw[aCr,hp z hz,map_zero]
theorem possible(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hp:a6K (raw f) Γ P)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤2)
  (he:degreeOf 3 P+4≤E)(hh:Exact (frame r B V F w) P q)(i:I):
  Bundle.r8P (anchor i) (symbol r i) (E+2) (q i) (ahE g Γ):=by
 let A:=frame r B V F w i
 have ht:q i≤4:=by
  by_contra! hh'
  exact r7n.r9n A hi hu.le hv hb ((pow_dvd_pow _ hh').trans (hh.acv i))
 have hw:degreeOf 3 (A.move P)≤E:=(A.a8j P).trans (by omega)
 have hg:=sa1 ho h hΓ hp i
 have hq:=hh.acv i
 rcases show q i≤2∨q i=3∨q i=4 by omega with hlo|h3|h4
 · exact Bundle.r9b hlo
 · rw[h3] at hq ⊢
   exact apZ.r9M (r7n.r9K A hi hu.le hv hb hq) hg (ground h i) hw
 · rw[h4] at hq ⊢
   exact apZ.r9L (r7n.r9K A hi hu.le hv hb hq) hg (ground h i) hw
theorem saA(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hp:a6K (raw f) Γ P)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤2)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hh:Exact (frame r B V F w) P q)
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4):
  Γ.card≤337714*(E+2)+74:=by
 have ht:=possible ho h hΓ hp hi hu hv hb he hh
 unfold Bundle.r8P at ht
 choose A hx hy hf hw using ht
 exact h.saB hΓ A (by omega) hf hc hx hy
  fun z hz i=>hw i _ _ ⟨z,hz,rfl,rfl⟩
end Germ
end
namespace d5j
/- QuartzWideLocal -/
section
theorem saS{d:ℕ}(hd:d≤5):
  52075≤area 99 24 (76-d)+(if 3≤d then 1550 else 0) +
   (if 4≤d then 1525 else 0)+(if 5≤d then 1500 else 0):=by
 by_cases hv:d≤2
 · have h:area 99 24 74≤area 99 24 (76-d):=a5l.nrV (by omega)
   rw[area₂] at h
   exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _))
 rcases show d=3∨d=4∨d=5 by omega with rfl|rfl|rfl
 · rw[show 76-3=73 by decide,area₃];decide
 · rw[show 76-4=72 by decide,area₄];decide
 · rw[show 76-5=71 by decide,area₅];decide
end
/- QuartzWideTotal -/
section
theorem d3d:aXv.a7H=14916255744:=by
 simp only[Scheme.a7H,aXv,rV8,sum_const,card_univ,IRSProfile.card_index,
  smul_eq_mul]
end
/- QuartzWide -/
section
theorem sa3{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)
  {q:ι→ℕ}(hq:∀i,q i≤5):
  13651148800≤(∑i,area 99 24 (76-q i)) +
   ((univ.filter fun i=>3≤q i).card*1550+(univ.filter fun i=>4≤q i).card*1525 +
    (univ.filter fun i=>5≤q i).card*1500):=by
 have h:=sum_le_sum (s:=univ) fun i _=>saS (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ,hi] at h
 rw[←Nat.add_assoc,←Nat.add_assoc]
 exact h
theorem nsY{q:I→ℕ}(hq:∀i,q i≤5):
  13651148800≤aXv.a8R q+(cnt q 3*1550+cnt q 4*1525+cnt q 5*1500):=
 sa3 (by rw[IRSProfile.card_index]) hq
end
end d5j
/- QuartzWideBound -/
section
namespace d5j
theorem comparison{E e u v:ℕ}(hE:2130706434≤E)(he:e≤E)
  (hb:u≤12735749450)(hs:u+598044683≤v):
  (189*E-e)*u+(189*E+103)*14916255744 <
  189*E*14321375328+(189*E-e-103)*v:=by
 have h:=Nat.mul_le_mul_left (189*E-e-103) hs
 rw[Nat.mul_add,Nat.sub_mul] at h
 have h':=Nat.mul_le_mul_right 598044683
  (show 188*E-103≤189*E-e-103 by omega)
 rw[Nat.sub_mul] at h'
 omega
theorem bound{q:I→ℕ}{E e H:ℕ}(hE:2130706434≤E)(he:e≤E)
  (hq:∀i,q i≤5)(hh:4*d₀≤H)
  (hc:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204717*1476+2052*min (H-4*d₀) 268700):
  (189*E-e)*aAM (aXv.B-4) (aXv.w-1) (depth-H)+(189*E+aXv.B)*aXv.a7H <
   189*E*aAM aXv.B aXv.w depth+(189*E-e-aXv.B)*aXv.a8R q:=by
 let x:=min (H-4*d₀) 268700
 have hd:=rWi (x:=x) (min_le_right ..)
 have ht:aAM 99 24 (depth-H)≤aAM 99 24 (depth-(4*d₀+x)):=
  a7V (Nat.sub_le_sub_left (by unfold x;omega) _)
 have ht':=nsY hq
 have h₄:cnt q 4≤cnt q 3:=by
  unfold cnt
  apply card_le_card
  intro i hi
  simp only[mem_filter,mem_univ,true_and] at hi ⊢
  omega
 have h₅:cnt q 5≤cnt q 4:=by
  unfold cnt
  apply card_le_card
  intro i hi
  simp only[mem_filter,mem_univ,true_and] at hi ⊢
  omega
 change _≤204717*1476+2052*x at hc
 rw[d3d,show aXv.B=103 by rfl,show aXv.w=25 by rfl,rWh,
  show 103-4=99 by decide,show 25-1=24 by decide]
 exact comparison hE he (ht.trans (by omega)) (by omega)
theorem floor{A:I→Frame}{F:Polynomial L}{z:L}(hh:target≤ score A F z):
  depth≤aXv.amv A F z:=by
 change depth≤ ∑i,if (A i).hit F z then 76 else 0
 rw[←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
 exact Nat.mul_le_mul_left 76 hh
end d5j
theorem a6B.wide{A:I→Frame}{f:K→ Polynomial L}{Γ:Finset K}
  {E:ℕ}{P:Panel}{q:I→ℕ}
  (hg:a6B A f Γ)(hi:Irreducible P)(hu:a7P P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hz:a6K f Γ P)
  (hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hq:∀i,q i≤5)
  (hc:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204717*1476+2052*min (ht P-4*d₀) 268700):
  Γ.card≤338085*E:=by
 have h:=hg.aL8 hi hu hv hh hz he (p:=d5j.aXv) (by exact⟨by decide,by decide⟩)
  Dp (fun z hz=>d5j.floor (hg.akt z hz))
  (d5j.bound hE he hq (rWp hu) hc)
 change 10000*Γ.card≤10000*178+10000*(189*E+25*E+178)+89000*177*(189*E+25*E+178) at h
 omega
end
section
open avX
/- QuartzGermTight -/
section
namespace Germ
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{A:Frame}
theorem offset{n₃ n₄ n₅ H:ℕ}(h₃:n₃≤agI)(h₄:n₄≤agI)(h₅:n₅=0)
  (hh:n₃≤H-3*d₀)(ht:4*d₀≤H)
  (hc:¬19100000000≤84975*n₃+108041*n₄):
  n₃*1476+n₄*1452+n₅*1428≤204717*1476+2052*min (H-4*d₀) 268700:=by
 unfold agI at h₃ h₄
 unfold d₀ at *
 omega
theorem anE{P:Panel}{E:ℕ}(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hp:a6K (raw f) Γ P)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=2)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E):
  Γ.card≤338085*E:=by
 obtain⟨q,hq,hh⟩:=exists_profile₄ (frame r B V F w) hi hu.le hv
 by_cases hc:19100000000≤84975*cnt q 3+108041*cnt q 4
 · have h₀:=saA ho h hΓ hp hi hu hv hb.le he hE hh hc
   omega
 by_cases h₁:a6K (raw f) Γ (tip P)
 · have hm:degreeOf 1 (tip P)=0:=Nat.eq_zero_of_le_zero
    ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans (nub hv.le).le))
   have hz:degreeOf 3 (tip P)≤E:=
    (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((nud P).trans (by omega)))
   have hl:degreeOf 0 (tip P)≤2:=(nqx _).trans ((nrL P).trans (by omega))
   have ht:=hg.values (Subset.refl _) (nul hb) hm hl hz le_rfl Dp h₁
   omega
 unfold a6K at h₁
 push Not at h₁
 obtain⟨y,hy,h₁⟩:=h₁
 have ht:=tip_cap₄ hh hg.injective (hg.degree y hy) h₁ hb.le hv.le
 have hm:cnt q 5=0:=by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hh'=> ?_)
  have hs:5≤q i:=(mem_filter.mp hh').2
  exact r7n.r9n _ hi hu.le hv hb.le ((pow_dvd_pow _ hs).trans (hh.acv i))
 exact hg.wide hi hu hv hh hp hE (by omega) hq
  (offset (nr5 _ _) (nr5 _ _) hm ht (rWp hu) hc)
end Germ
end
/- QuartzFanBound -/
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{H:Law}{f:a5j}{E n J:ℕ}
def nUE(r:I→K)(g:a5j)(t:Finset K)(B V:Polynomial K)(F:a5j)
  (w:K)(E n J:ℕ):Prop:=
 ∀{f:a5j} {Γ:Finset K} {P:Panel},
  Output B V F g f w t→Γ⊆t→a6B (frame r B V F w) (raw f) Γ →
  a6K (raw f) Γ P→Irreducible P→a7P P=4→degreeOf 1 P=1 →
  degreeOf 0 (slope P)=3→degreeOf 3 P+4≤E→3≤n →
  Γ.card≤J*E
theorem saY(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hp:a6K (raw f) Γ P)(hi:Irreducible P)
  (hu:a7P P≤4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤n)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hJ:338085≤J)(hl:nUE r g t B V F w E n J):
  Γ.card≤J*E:=by
 have ht:=a6Q h ho
 have hj:=Nat.mul_le_mul_right E hJ
 by_cases hu':a7P P≤3
 · have hE':42614129160≤21*E:=by omega
   have hc:=hg.full hE' (fun hs=>ht.nv9 h hE' (hs.trans hΓ))
    hi.ne_zero hv.le hu' (by omega) hp
   omega
 have hu₄:a7P P=4:=by omega
 by_cases hb₁:degreeOf 0 (slope P)≤1
 · have hc:=ht.r9k h hE hΓ hi.ne_zero hv hu hb₁ he hp
   omega
 by_cases hb₂:degreeOf 0 (slope P)=2
 · exact(Germ.anE ho h hΓ hg hp hi hu₄ hv hb₂ he hE).trans hj
 have hz:degreeOf 0 (slope P)≤a7P P-1:=nua P
 exact hl ho hΓ hg hp hi hu₄ hv (by omega) he (by omega)
theorem saX(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hf:a6K (raw f) Γ P)(hn:P≠0)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hb:Fan P n)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hJ:338085≤J)(hl:nUE r g t B V F w E n J):
  Γ.card≤(J+28)*E:=by
 rw[Nat.add_mul]
 by_cases hz:degreeOf 1 P=0
 · have hm:degreeOf 3 P≤E:=by omega
   have hc:=hg.values (Subset.refl _) hn hz ((nqx P).trans hu) hm
    Dp Dp hf
   omega
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=a7C (show degreeOf 1 P=1 by omega)
 have hR:=right_ne_zero_of_mul hn
 have hj:a7P Q+a7P R≤4:=by
  rw[←show a7P (Q*R)=a7P Q+a7P R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
  exact hu
 rw[degreeOf_mul_eq hi.ne_zero hR] at he hv
 have hzR:degreeOf 1 R=0:=by omega
 let Δ:=Γ.filter fun z=>sample (raw f z) (label z) Q=0
 let Ω:=Γ.filter fun z=> ¬sample (raw f z) (label z) Q=0
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hΩ:Ω⊆Γ:=filter_subset ..
 have hΔ':a6K (raw f) Δ Q:=fun _ hz=>(mem_filter.mp hz).2
 have hΩ':a6K (raw f) Ω R:=by
  intro z hz
  have hs:=hf z (hΩ hz)
  rw[map_mul] at hs
  exact(mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
 have hr:=hg.values hΩ hR hzR ((nqx R).trans (show a7P R≤4 by omega))
  (show degreeOf 3 R≤E by omega) Dp Dp hΩ'
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 have hc:=saY ho h (hΔ.trans hΓ) (hg.mono hΔ) hΔ' hi (by omega) hQ
  (hb.divide hzR hR) (by omega) hE hJ hl
 omega
end
end
namespace ajz
section
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
 {Γ:Finset K}{E:ℕ}
/- QuartzAxisCenter -/
section
structure saz(P:Panel) where
 D:Polynomial L
 N:L→ Polynomial L
 nonzero:D≠0
 saG:D.natDegree≤2*(ht P-4*d₀)
 saH:∀z,(N z).natDegree≤d₀+2*(ht P-4*d₀)
 affine:∀z,N z=N 0+Polynomial.C z*(N 1-N 0)
 identity:∀z,D*sample 0 z (tip P)+N z*sample 0 z (crown P)=0
theorem mk_center(htri:∀a b c,triangle P a b c=0)
  {a b:L}(hab:a≠b)(ha:sample 0 a (crown P)≠0)
  (hb:sample 0 b (crown P)≠0):Nonempty (saz P):=by
 let U (z:L):=sample 0 z (tip P)
 let S (z:L):=sample 0 z (crown P)
 let D:=Polynomial.C (b-a)*(S a*S b)
 let N (z:L):=Polynomial.C (z-b)*(U a*S b)+Polynomial.C (a-z)*(U b*S a)
 have hs (z:L):(S z).natDegree≤ht P-4*d₀:=
  (dU9 (f:=0) (by simp) z _).trans (rWf P)
 have hu (z:L):(U z).natDegree≤ht P-3*d₀:=
  (dU9 (f:=0) (by simp) z _).trans (nrM P)
 have hr (x y z:L):
   (Polynomial.C x*(U y*S z)).natDegree≤d₀+2*(ht P-4*d₀):=by
  refine(Polynomial.natDegree_C_mul_le ..).trans
   ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hu y) (hs z))).trans ?_)
  unfold d₀
  omega
 refine⟨⟨D,N,?_,?_,fun _=>Polynomial.natDegree_add_le_of_degree_le
  (hr ..) (hr ..),?_,?_⟩⟩
 · exact mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hab.symm)) (mul_ne_zero ha hb)
 · rw[two_mul]
   exact(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (hs a) (hs b)))
 · intro z
   simp only[N,map_sub,map_zero,map_one]
   ring
 · intro z
   have he:=htri a b z
   change D*U z+N z*S z=0
   unfold D N U S
   simp only[triangle,rWt,Pi.zero_apply,map_sub] at he ⊢
   linear_combination -he
theorem saz.line(W:saz P)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (u:Polynomial L)(z:L):
  W.D*sample u z (tip P)=(W.D*u-W.N z)*sample 0 z (crown P):=by
 rw[rWr hu hv]
 linear_combination W.identity z
end
/- QuartzAxisReduce -/
section
theorem saD(hg:a6B A f Γ)(hu:a7P P≤4)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P+4≤E)
  (hE:2130706434≤E)(ht:∀a b c,triangle P a b c=0):
  Γ.card≤11*E∨Nonempty (saz P):=by
 let Δ:=Γ.filter fun z=>sample (f z) (label z) (crown P)=0
 let Ω:=Γ.filter fun z=> ¬sample (f z) (label z) (crown P)=0
 have hs:Δ⊆Γ:=filter_subset ..
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 by_cases hm:1<Ω.card
 · obtain⟨a,ha,b,hb',hab⟩:=Finset.one_lt_card.mp hm
   have hn (z:K) (hz:z∈Ω):sample 0 (label z) (crown P)≠0:=by
    rw[nsT (rWe hu) 0 (f z)]
    exact(mem_filter.mp hz).2
   exact Or.inr (mk_center ht (label.injective.ne hab) (hn a ha) (hn b hb'))
 have hz:degreeOf 3 (crown P)≤E:=(degreeOf_pderiv_le ..).trans
  ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((nud P).trans (by omega))))
 have hc:=hg.values hs (rWg hb)
  (Nat.eq_zero_of_le_zero ((a7h _).trans (rWe hu).le))
  ((nqx _).trans ((rWe hu).le.trans (show 0≤2 by decide))) hz
  Dp Dp (fun _ h=>(mem_filter.mp h).2)
 left
 omega
open avX
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def say(r:I→K)(g:a5j)(t:Finset K)(B V:Polynomial K)
  (F:a5j)(w:K)(E:ℕ):Prop:=
 ∀{f:a5j} {Γ:Finset K} {P:Panel} {q:I→ℕ},
  Output B V F g f w t→Γ⊆t→a6B (frame r B V F w) (raw f) Γ →
  a6K (raw f) Γ P→Irreducible P→a7P P=4→degreeOf 1 P=1 →
  degreeOf 0 (slope P)=3→degreeOf 3 P+4≤E →
  (∀i,q i≤5)→Exact (frame r B V F w) P q→saz P →
  d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4 →
  Γ.card≤391972*E
end
end
/- QuartzAxisRoot -/
section
variable{P:Panel}{z:L}
structure Root(P:Panel) (z:L) where
 Q:Polynomial L
 N:Polynomial L
 R:Polynomial L
 saW:Q≠0
 saZ:R≠0
 primitive:IsRelPrime Q N
 aGe:R*Q=sample 0 z (crown P)
 low:R*N=sample 0 z (tip P)
 ayR:R.natDegree+Q.natDegree≤ht P-4*d₀
 saH:R.natDegree+N.natDegree≤d₀+(ht P-4*d₀)
theorem saV(hs:sample 0 z (crown P)≠0):Nonempty (Root P z):=by
 obtain⟨Q,N,R,hcop,hq,hn⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hs (sample 0 z (tip P))
 have hu:=hs
 rw[←hq] at hu
 have hr:=left_ne_zero_of_mul hu
 have hQ:=right_ne_zero_of_mul hu
 have hd:R.natDegree+Q.natDegree≤ht P-4*d₀:=by
  rw[←Polynomial.natDegree_mul hr hQ,hq]
  exact(dU9 (f:=0) (by simp) z _).trans (rWf P)
 refine⟨⟨Q,N,R,hQ,hr,hcop,hq,hn,hd,?_⟩⟩
 by_cases he:N=0
 · rw[he,Polynomial.natDegree_zero]
   omega
 rw[←Polynomial.natDegree_mul hr he,hn]
 exact(dU9 (f:=0) (by simp) z _).trans ((nrM P).trans
  (by unfold d₀;omega))
namespace Root
variable(W:Root P z)(A:Frame)
def aQI(u:Polynomial L):=W.N+W.Q*u
def amg:=(W.aQI (Polynomial.C (A.c z))).eval A.α=0
theorem line(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  sample u z (tip P)=W.R*W.aQI u:=by
 rw[rWr hu hv,←W.aGe,←W.low,aQI]
 ring
theorem saP(hg:W.amg A):W.Q.eval A.α≠0:=by
 intro hh
 rw[amg,aQI,Polynomial.eval_add,Polynomial.eval_mul,hh,zero_mul,add_zero] at hg
 exact Polynomial.not_isUnit_X_sub_C _ (W.primitive (Polynomial.dvd_iff_isRoot.mpr hh)
  (Polynomial.dvd_iff_isRoot.mpr hg))
theorem cross{n:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^n∣A.shift (tip P)):
  (Polynomial.X-Polynomial.C A.α)^n∣W.R*W.aQI (Polynomial.C (A.c z)):=by
 rw[←W.line hu hv]
 exact A.a7c Polynomial.eval_C ht
theorem qs0{n:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^n∣A.shift (tip P))(hg:¬W.amg A):
  (Polynomial.X-Polynomial.C A.α)^n∣W.R:=by
 have hr:=(Polynomial.irreducible_X_sub_C A.α).coprime_iff_not_dvd.mpr
  (show ¬ Polynomial.X-Polynomial.C A.α∣W.aQI (Polynomial.C (A.c z)) from
   fun hd=>hg (Polynomial.dvd_iff_isRoot.mp hd))
 exact hr.pow_left.dvd_of_dvd_mul_right (W.cross A hu hv ht)
theorem trace₄(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^4∣A.shift P):Polynomial.X-Polynomial.C A.α∣W.R:=by
 by_contra hh
 have hl:=W.cross A hu hv (A.tip_dvd₃ hv ((pow_dvd_pow _ (by decide:3≤4)).trans ht))
 have hc:(Polynomial.X-Polynomial.C A.α)^1∣W.R*W.Q:=by
  rw[W.aGe]
  exact A.nr6 (A.rWd hv ht) (rWe hu)
 rw[pow_one] at hl hc
 have hr:=(Polynomial.irreducible_X_sub_C A.α).coprime_iff_not_dvd.mpr hh
 have hq:=hr.dvd_of_dvd_mul_left hc
 have ht':=hr.dvd_of_dvd_mul_left hl
 rw[aQI] at ht'
 have hn:=(dvd_add_left (dvd_mul_of_dvd_left hq _)).mp ht'
 exact Polynomial.not_isUnit_X_sub_C _ (W.primitive hq hn)
end Root
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
/- QuartzAxisMoment -/
section
theorem cubic{Q:Panel}(hu:degreeOf 0 Q≤3)(hv:degreeOf 1 Q=0)
  (u:Polynomial L)(z:L):
  6*sample u z Q=6*sample 0 z Q+6*u*sample 0 z (pderiv 0 Q) +
   3*u^2*sample 0 z (pderiv 0 (pderiv 0 Q)) +
   u^3*sample 0 z (pderiv 0 (pderiv 0 (pderiv 0 Q))):=by
 rw[Q.as_sum]
 simp only[map_sum,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
 have h₁:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 simp only[pderiv_monomial,sample,nsw]
 interval_cases he:d 0<;>simp[he,h₁,map_ofNat]<;>ring
theorem aL6{Q:Panel}(hu:degreeOf 0 Q≤2)(hv:degreeOf 1 Q=0)
  (u:Polynomial L)(z:L):
  2*sample u z Q=2*sample 0 z Q+2*u*sample 0 z (pderiv 0 Q) +
   u^2*sample 0 z (pderiv 0 (pderiv 0 Q)):=by
 rw[Q.as_sum]
 simp only[map_sum,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
 have h₁:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 simp only[pderiv_monomial,sample,nsw]
 interval_cases he:d 0<;>simp[he,h₁,map_ofNat]<;>ring
def I₀:=6*W.Q^2*sample 0 z (slope P)-6*W.Q*W.N*sample 0 z (mixed P) +
 2*W.R*W.N^3
theorem saF(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  6*sample u z (slope P)=6*sample 0 z (slope P) +
   6*u*sample 0 z (mixed P)+3*u^2*(W.R*W.N)+u^3*(W.R*W.Q):=by
 rw[W.low,W.aGe]
 exact cubic ((nua P).trans (by omega)) (nub hv) _ _
theorem asT(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  W.I₀=W.Q^2*(6*sample u z (slope P))-W.aQI u *
   (6*W.Q*sample 0 z (mixed P)+W.R*(W.aQI u^2-3*W.N^2)):=by
 rw[W.saF hu hv]
 unfold I₀ aQI
 ring
theorem aDD(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  2*sample u z (mixed P)=2*sample 0 z (mixed P) +
   2*u*(W.R*W.N)+u^2*(W.R*W.Q):=by
 rw[W.low,W.aGe]
 exact aL6 ((nqx _).trans ((nq5 P).trans (by omega)))
  (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans (nub hv).le)) _ _
end
/- QuartzAxisWeight -/
section
def test:=W.R^2*W.I₀
theorem sa8(hi:W.I₀≠0):W.test≠0:=
 mul_ne_zero (pow_ne_zero _ W.saZ) hi
theorem saI(hh:4*d₀≤ht P):
  W.test.natDegree≤3*d₀+3*(ht P-4*d₀):=by
 have ha:(sample 0 z (slope P)).natDegree≤ht P-d₀:=
  (dU9 (f:=0) (by simp) z _).trans (nqR 1 (.inr rfl) P)
 have hb:(sample 0 z (mixed P)).natDegree≤ht P-2*d₀:=
  (dU9 (f:=0) (by simp) z _).trans (nq6 P)
 have hd:=W.ayR
 have he:=W.saH
 have h₀:W.I₀.natDegree≤3*d₀+3*(ht P-4*d₀)-2*W.R.natDegree:=by
  refine Polynomial.natDegree_add_le_of_degree_le
   ((Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_
  · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
     (Polynomial.natDegree_mul_le) ha |>.trans ?_)
    rw[Polynomial.natDegree_pow]
    have:(6:Polynomial L).natDegree=0:=by simp
    unfold d₀ at *
    omega
  · have hn:(6*W.Q*W.N).natDegree ≤
      ((6:Polynomial L).natDegree+W.Q.natDegree)+W.N.natDegree:=
     Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
    refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hn hb).trans ?_)
    have:(6:Polynomial L).natDegree=0:=by simp
    unfold d₀ at *
    omega
  · refine Polynomial.natDegree_mul_le.trans
     ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
    rw[Polynomial.natDegree_pow]
    have:(2:Polynomial L).natDegree=0:=by simp
    unfold d₀ at *
    omega
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_pow]
 unfold d₀ at *
 omega
variable(A:Frame)
theorem sa0{n:ℕ}(hg:W.amg A)(hn:1≤n):
  ∃u:Polynomial L,A.hit u z ∧
   (Polynomial.X-Polynomial.C A.α)^n∣W.aQI u:=by
 let T:=Polynomial.X-Polynomial.C A.α
 have hc:IsCoprime T W.Q:=(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>W.saP A hg (Polynomial.dvd_iff_isRoot.mp hd)
 have hh:IsCoprime (T^n) W.Q:=hc.pow_left
 obtain⟨a,b,hb⟩:=hh
 let u:= -b*W.N
 have hd:T^n∣W.aQI u:=by
  refine⟨a*W.N,?_⟩
  unfold aQI u
  linear_combination -W.N*hb
 refine⟨u,?_,hd⟩
 have hv:T∣W.aQI u:=by
  exact(show T∣T^n from by simpa using pow_dvd_pow T hn).trans hd
 have he:=Polynomial.dvd_iff_isRoot.mp hv
 have hnz:=W.saP A hg
 rw[amg,aQI,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hg
 change (W.aQI u).eval A.α=0 at he
 rw[aQI,Polynomial.eval_add,Polynomial.eval_mul] at he
 exact mul_left_cancel₀ hnz (add_left_cancel (he.trans hg.symm))
theorem adO{n:ℕ}(hg:W.amg A)(hn:1≤n)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(ht:a9b^(n+1)∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^n∣W.I₀:=by
 obtain⟨u,hs,hd⟩:=W.sa0 A hg hn
 have hm:=nqE (i:=1) Dp ht
 rw[Frame.nrD] at hm
 have hh:a9b^n∣A.shift (slope P):=nqG hm
 rw[W.asT hu hv u]
 exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
  (A.a7c hs hh) _) _) (dvd_mul_of_dvd_left hd _)
end
/- QuartzAxisLocal -/
section
variable(A:Frame)
theorem vertical(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hq:a9b^4∣A.shift P):Polynomial.X-Polynomial.C A.α∣W.I₀:=by
 let T:=Polynomial.X-Polynomial.C A.α
 let u:=Polynomial.C (A.c z)
 have hh:A.hit u z:=Polynomial.eval_C
 have hr:=W.trace₄ A hu hv hq
 have ht:=nqE (i:=1) Dp hq
 rw[Frame.nrD] at ht
 have ha:T^1∣sample u z (slope P):=
  A.a7c hh ((pow_dvd_pow _ (by decide:1≤3)).trans (nqG ht))
 have hb:T^1∣sample u z (mixed P):=
  A.a7c hh ((pow_dvd_pow _ (by decide:1≤2)).trans (A.mixed_dvd₄ hv hq))
 rw[pow_one] at ha hb
 have hc:T∣2*sample 0 z (mixed P):=by
  have hd:T∣2*sample u z (mixed P):=dvd_mul_of_dvd_right hb _
  rw[W.aDD hu hv] at hd
  have h₁:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr W.N) (2*u)
  have h₂:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr W.Q) (u^2)
  exact(dvd_add_left h₁).mp ((dvd_add_left h₂).mp hd)
 have he:T∣6*W.Q*sample 0 z (mixed P):=by
  rw[show 6*W.Q*sample 0 z (mixed P)=3*W.Q*(2*sample 0 z (mixed P)) by ring]
  exact dvd_mul_of_dvd_right hc _
 rw[W.asT hu hv u]
 exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ha _) _)
  (dvd_mul_of_dvd_right (dvd_add he (dvd_mul_of_dvd_left hr _)) _)
theorem test₃(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hq:a9b^3∣A.shift P):(Polynomial.X-Polynomial.C A.α)^2∣W.test:=by
 by_cases hg:W.amg A
 · exact dvd_mul_of_dvd_right (W.adO A hg (by decide:1≤2) hu hv hq) _
 · have hr:=W.qs0 A hu hv (A.tip_dvd₃ hv hq) hg
   rw[pow_one] at hr
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hr _) _
theorem test₄(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hq:a9b^4∣A.shift P):(Polynomial.X-Polynomial.C A.α)^3∣W.test:=by
 rw[pow_succ]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv hq) _) (W.vertical A hu hv hq)
theorem test₅(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hq:a9b^5∣A.shift P):(Polynomial.X-Polynomial.C A.α)^5∣W.test:=by
 have h₄:=(pow_dvd_pow _ (by decide:4≤5)).trans hq
 by_cases hg:W.amg A
 · rw[show 5=2+3 by decide,pow_add]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv h₄) _)
    (W.adO A hg (by decide:1≤3) hu hv h₄)
 · have hr:=W.qs0 A hu hv (A.tip_dvd₅ hv hq) hg
   rw[pow_succ,show 4=2*2 by decide,pow_mul]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _) (W.vertical A hu hv h₄)
end
/- QuartzAxisIndex -/
section
def units(n:ℕ):=(if 3≤n then 2 else 0)+(if 4≤n then 1 else 0) +
 (if 5≤n then 2 else 0)
theorem sa9{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,units (q i)=2*(univ.filter fun i=>3≤q i).card +
   (univ.filter fun i=>4≤q i).card+2*(univ.filter fun i=>5≤q i).card:=by
 simp only[units,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 2]
theorem index{A:I→Frame}{q:I→ℕ}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:a7P P=4)(hv:degreeOf 1 P≤1)(hi:W.I₀≠0):
  2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+3*(ht P-4*d₀):=by
 unfold cnt
 rw[←sa9]
 refine(rWk ha (W.sa8 hi) _ ?_).trans (W.saI (rWp hu))
 intro i
 by_cases h₅:5≤q i
 · have he:units (q i)=5:=by unfold units;split_ifs<;>omega
   rw[he]
   exact W.test₅ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.acv i))
 by_cases h₄:4≤q i
 · have he:units (q i)=3:=by unfold units;split_ifs<;>omega
   rw[he]
   exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.acv i))
 by_cases h₃:3≤q i
 · have he:units (q i)=2:=by unfold units;split_ifs<;>omega
   rw[he]
   exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.acv i))
 · have he:units (q i)=0:=by unfold units;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
/- QuartzAxisPower -/
section
variable(A:Frame)
theorem identity(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  W.I₀=W.Q^2*(6*sample u z (slope P)) -
   (3*W.Q*W.aQI u)*(2*sample u z (mixed P))+W.R*(2*W.aQI u^3):=by
 rw[W.saF hu hv,W.aDD hu hv]
 unfold I₀ aQI
 ring
theorem sa2{n:ℕ}(ht:a9b^(n+1)∣A.shift P):
  a9b^n∣A.shift (slope P):=by
 have hm:=nqE (i:=1) Dp ht
 rw[Frame.nrD] at hm
 exact nqG hm
theorem mgo{n:ℕ}(hv:degreeOf 1 P≤1)(ht:a9b^(n+1+1)∣A.shift P):
  a9b^n∣A.shift (mixed P):=by
 have hu:=nqE (i:=0) Dp (sa2 A ht)
 change a9b^(n+1)∣pderiv 0 (A.shift (pderiv 1 P)) at hu
 rw[Frame.nrC,flat hv,map_zero,add_zero] at hu
 exact nqG hu
theorem saQ{n:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^(n+1+1)∣A.shift P)(hg:¬ W.amg A)(hi:W.I₀=0):
  (Polynomial.X-Polynomial.C A.α)^n∣W.R:=by
 let u:=Polynomial.C (A.c z)
 let T:=Polynomial.X-Polynomial.C A.α
 have hh:A.hit u z:=Polynomial.eval_C
 have hs:T^n∣sample u z (slope P):=
  A.a7c hh ((pow_dvd_pow _ (Nat.le_succ n)).trans (sa2 A ht))
 have hm:T^n∣sample u z (mixed P):=A.a7c hh (mgo A hv ht)
 have hr:T^n∣W.R*(2*W.aQI u^3):=by
  have hz:=W.identity hu hv u
  rw[hi] at hz
  exact(dvd_add_right (dvd_sub
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _))).mp
    (show T^n∣ _ from hz ▸ dvd_zero _)
 have hp:(2:L)≠0:=by
  change ((2:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 have hv':(2*W.aQI u^3).eval A.α≠0:=by
  rw[Polynomial.eval_mul,Polynomial.eval_pow,
   ←show Polynomial.C (2:L)=2 from map_ofNat _ _,Polynomial.eval_C]
  exact mul_ne_zero hp (pow_ne_zero _ hg)
 have hc:IsCoprime T (2*W.aQI u^3):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   fun hd=>hv' (Polynomial.dvd_iff_isRoot.mp hd)
 exact hc.pow_left.dvd_of_dvd_mul_right hr
end
end Root
section
variable{P Q:Panel}{d:Exp}{e:ℕ}
/- QuartzAxisErase -/
section
def lL3(P:Panel):=nrN*crown P-tip P
def project(P:Panel):Map2:=⟨crown P,lL3 P,0⟩
def erase(P Q:Panel):=(project P).lift 4 Q
theorem sa4(hu:a7P P≤4)(hv:degreeOf 1 P≤1):a7P (lL3 P)=0:=by
 have hc:=rWe hu
 have h₁:degreeOf 1 (lL3 P)=0:=by
  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans
   (max_le ((degreeOf_mul_le ..).trans ?_) (rWs hv).le))
  rw[nrN,degreeOf_X_of_ne Dp,zero_add]
  exact(a7h _).trans hc.le
 have h₀:degreeOf 0 (lL3 P)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
   ((nqx _).trans ((nrL P).trans (by omega))))
  rw[nrN,degreeOf_X_self]
  have:=(nqx _).trans hc.le
  omega
 have hd:pderiv 0 (lL3 P)=0:=by
  have he:=pderiv_eq_zero_of_degreeOf_eq_zero
   (Nat.eq_zero_of_le_zero ((nqx _).trans hc.le))
  rw[lL3,map_sub,pderiv_mul,he]
  simp[crown,nrN]
 have hz:degreeOf 0 (lL3 P)=0:=by
  by_contra hn
  have hn':pderiv 0 (lL3 P)≠0:=by
   apply pderiv_ne_zero_of_natCast_ne_zero
   rw[show degreeOf 0 (lL3 P)=1 by omega,Nat.cast_one]
   exact one_ne_zero
  exact hn' hd
 apply Nat.eq_zero_of_le_zero
 refine nqS.mpr fun d hd=> ?_
 have h₀':=(le_degreeOf_of_mem_support 0 hd).trans hz.le
 have h₁':=(le_degreeOf_of_mem_support 1 hd).trans h₁.le
 omega
theorem saN(P:Panel)(a:L)(hv:d 1=0):
  (project P).mono 4 d a =
  MvPolynomial.C a*(lL3 P)^(d 0)*a9b^(d 2)*nrS^(d 3)*crown P^(4-d 0):=by
 simp only[Map2.mono,project,a6H.index,hv,pow_zero,mul_one,mul_zero,Nat.add_zero]
theorem saT(P:Panel)(a:L)(hv:d 1=0)(hu:d 0≤4):
  tip P∣crown P^4*monomial d a-(project P).mono 4 d a:=by
 have hp:tip P∣(nrN*crown P)^(d 0)-(lL3 P)^(d 0):=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[lL3,sub_sub_cancel]
 have hm:crown P^4=crown P^(d 0)*crown P^(4-d 0):=by
  rw[←pow_add,Nat.add_sub_of_le hu]
 rw[hm,nq7,saN _ _ hv,hv,pow_zero]
 convert dvd_mul_of_dvd_right hp
  (MvPolynomial.C a*a9b^(d 2)*nrS^(d 3)*crown P^(4-d 0)) using 1
 rw[mul_pow]
 ring
theorem saK(P:Panel)(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0):
  tip P∣crown P^4*Q-erase P Q:=by
 unfold erase Map2.lift
 conv_rhs=>lhs;rhs;rw[Q.as_sum]
 rw[mul_sum,←sum_sub_distrib]
 exact Finset.dvd_sum fun d hd=>saT P _
  (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)) (degreeOf_le_iff.mp hu _ hd)
theorem saL(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(Q:Panel):
  a7P (erase P Q)=0:=by
 apply Nat.eq_zero_of_le_zero
 refine k1w _ _ _ fun d hd=>(Map2.nvf ..).trans ?_
 have hs:=sa4 hu hv
 have hc:=rWe hu
 unfold a7P at hs hc
 simp[project,hs,hc]
 right
 change a7P (0:Panel)=0
 rw[←map_zero (MvPolynomial.C:L →+* Panel),a7P,weightedTotalDegree_C]
end
/- QuartzAxisHeight -/
section
theorem saE(P:Panel):degreeOf 3 (crown P)≤degreeOf 3 P:=
 (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans
  ((degreeOf_pderiv_le ..).trans (nud P)))
theorem sa5(P:Panel):degreeOf 3 (lL3 P)≤degreeOf 3 P:=by
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
  ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans (nud P))))
 rw[nrN,degreeOf_X_of_ne Dp,zero_add]
 exact saE P
theorem saO(P:Panel)(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0)
  (he:degreeOf 3 Q≤degreeOf 3 P):degreeOf 3 (erase P Q)≤5*degreeOf 3 P:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=>
  (Map2.nvc _ 3 Dp ..).trans ?_)
 have hh:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
 simp only[project,a6H.index,hh,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,ite_true]
 have h₁:=Nat.mul_le_mul_left (d 0) (sa5 P)
 have h₂:=Nat.mul_le_mul_left (4-d 0) (saE P)
 have h₃:=(le_degreeOf_of_mem_support 3 hd).trans he
 have h₄:=congrArg (· * degreeOf 3 P) (Nat.add_sub_of_le (degreeOf_le_iff.mp hu _ hd))
 rw[Nat.add_mul] at h₄
 omega
theorem sa6(P:Panel):ht (lL3 P)≤d₀+(ht P-4*d₀):=by
 refine(nur ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_) ?_)
 · rw[nrR]
   exact Nat.add_le_add_left (rWf P) _
 · exact(nrM P).trans (by unfold d₀;omega)
theorem saU(P:Panel)(hh:d₀≤ht P):ht (ntX P)≤ht P:=by
 refine(nur ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_) le_rfl)
 rw[nrR]
 exact(Nat.add_le_add_left (nqR 1 (.inr rfl) P) d₀).trans
  (by rw[Nat.add_sub_of_le hh])
theorem saM(P:Panel)(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0)
  (hh:ht Q≤ht P):ht (erase P Q)≤4*d₀+5*(ht P-4*d₀):=by
 refine k1w _ _ _ fun d hd=>(Map2.nvf ..).trans ?_
 have he:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
 simp only[project,a6H.index,he,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
 have h₁:=Nat.mul_le_mul_left (d 0) (sa6 P)
 have h₂:=Nat.mul_le_mul_left (4-d 0) (rWf P)
 have h₃:=(nqQ hd).trans hh
 have h₄:=congrArg (· * (ht P-4*d₀)) (Nat.add_sub_of_le (degreeOf_le_iff.mp hu _ hd))
 rw[Nat.add_mul] at h₄
 rw[Nat.mul_add] at h₁
 rw[grade,he,add_zero,Nat.mul_comm d₀] at h₃
 change d 0*ht (lL3 P)+d 2*1+d 3*0+(4-d 0)*ht (crown P)≤_
 rw[Nat.mul_one,Nat.mul_zero,Nat.add_zero]
 unfold d₀ at *
 omega
end
end
end ajz
end a6H
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzAxisExist -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace ajz
section
variable{P Q:Panel}{d:Exp}{E:ℕ}
theorem sbo(hv:degreeOf 0 P=1):
  ∃Q:Panel,Q∣P∧Irreducible Q∧degreeOf 0 Q=1:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hv
 | unit u hu=>
  have he:=dXP 0 (hu.dvd:u∣(1:Panel)) one_ne_zero
  simp[hv] at he
 | mul Q J hQ hJ ih=>
  rw[degreeOf_mul_eq hJ.ne_zero hQ] at hv
  by_cases he:degreeOf 0 J=1
  · exact⟨J,dvd_mul_right ..,hJ,he⟩
  obtain⟨R,hR,hi,hr⟩:=ih (by omega)
  exact⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
theorem sbR(hu:a7P P≤4)(hb:degreeOf 0 (slope P)=3):
  degreeOf 0 (tip P)=1:=by
 have hh:=(nqx _).trans ((nrL P).trans (show a7P P-3≤1 by omega))
 by_contra hn
 exact rWg hb (pderiv_eq_zero_of_degreeOf_eq_zero
  (show degreeOf 0 (tip P)=0 by omega))
theorem erase_ne(hi:Irreducible P)(hu:a7P P≤4)
  (hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3):
  erase P (slope P)≠0∨erase P (ntX P)≠0:=by
 by_contra! hn
 obtain⟨J,hj,hi',hd⟩:=sbo (sbR hu hb)
 have hlead:¬ J∣crown P:=by
  intro h
  have he:=(dXP 0 h (rWg hb)).trans
   ((nqx _).trans (rWe hu).le)
  omega
 have step {Q:Panel} (hu':degreeOf 0 Q≤4) (hv':degreeOf 1 Q=0)
   (hz:erase P Q=0):J∣Q:=by
  have hf:=hj.trans (saK P hu' hv')
  rw[hz,sub_zero] at hf
  exact(hi'.prime.dvd_or_dvd hf).resolve_left fun h=>
   hlead (hi'.prime.dvd_of_dvd_pow h)
 have h₁:=step (by omega) (nub hv.le) hn.1
 have h₂:=step ((ntj Dp P).trans ((nqx _).trans hu))
  (bnK hv.le) hn.2
 have hp:J∣P:=(dvd_sub_right (dvd_mul_of_dvd_right h₁ nrO)).mp h₂
 have hs:=(hi'.associated_of_dvd hi hp).symm.dvd
 have ht:=(dXP 1 hs hi'.ne_zero).trans
  ((dXP 1 hj (fun hz=>rWg hb (by rw[crown,hz,map_zero]))).trans (rWs hv.le).le)
 omega
theorem sbj{A:I→Frame}{f:K→ Polynomial L}{Γ:Finset K}
  (hg:a6B A f Γ)(hE:2130706434≤E)
  (he:degreeOf 3 P≤E)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hb:degreeOf 0 (slope P)=3)(hi:Irreducible P):
  Γ.card≤60*E∨ ∃z:L,sample 0 z (crown P)≠0 ∧
   (sample 0 z (erase P (slope P))≠0∨sample 0 z (erase P (ntX P))≠0):=by
 have step {Q:Panel} (hu':degreeOf 0 Q≤4) (hv':degreeOf 1 Q=0)
   (he':degreeOf 3 Q≤degreeOf 3 P)(hz:erase P Q≠0):
   Γ.card≤60*E∨ ∃z:L,sample 0 z (crown P)≠0∧sample 0 z (erase P Q)≠0:=by
  let H:=crown P*erase P Q
  have hfix:a7P H=0:=Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
   (Nat.add_le_add (rWe hu).le (saL hu hv.le Q).le))
  have hdeg:degreeOf 3 H≤6*E:=by
   have ht:=saE P
   have hr:=saO P hu' hv' he'
   exact(degreeOf_mul_le ..).trans (by omega)
  by_cases hs:a6K f Γ H
  · have hc:=hg.values (Subset.refl _) (mul_ne_zero (rWg hb) hz)
     (Nat.eq_zero_of_le_zero ((a7h _).trans hfix.le))
     ((nqx _).trans (hfix.le.trans (show 0≤2 by decide))) hdeg Dp Dp hs
    left
    omega
  unfold a6K at hs
  push Not at hs
  obtain⟨z,hz,hs⟩:=hs
  rw[nsT hfix (f z) 0] at hs
  unfold H at hs
  rw[map_mul] at hs
  exact Or.inr ⟨label z,left_ne_zero_of_mul hs,right_ne_zero_of_mul hs⟩
 rcases erase_ne hi hu hv hb with ha|ha
 · rcases step (by omega) (nub hv.le) (nud P) ha with hl|⟨z,hz,ht⟩
   · exact Or.inl hl
   exact Or.inr ⟨z,hz,.inl ht⟩
 · rcases step ((ntj Dp P).trans ((nqx _).trans hu))
     (bnK hv.le) (ntj Dp P) ha with hl|⟨z,hz,ht⟩
   · exact Or.inl hl
   exact Or.inr ⟨z,hz,.inr ht⟩
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
/- QuartzAxisBridge -/
section
theorem sbK:(6:Polynomial L)≠0:=by
 have hs:(6:L)≠0:=by
  change ((6:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 rw[←show Polynomial.C (6:L)=6 from map_ofNat _ _]
 exact Polynomial.C_ne_zero.mpr hs
theorem sb0{R:Polynomial L}(h:∀u,W.aQI u∣R):R=0:=by
 by_contra hn
 let d:=R.natDegree+W.N.natDegree+1
 have hh:=Polynomial.natDegree_le_of_dvd (h (Polynomial.X^d)) hn
 have ht:W.N.natDegree<(W.Q*Polynomial.X^d).natDegree:=by
  rw[Polynomial.natDegree_mul W.saW (pow_ne_zero _ Polynomial.X_ne_zero),
   Polynomial.natDegree_X_pow]
  unfold d
  omega
 rw[aQI,Polynomial.natDegree_add_eq_right_of_natDegree_lt ht,
  Polynomial.natDegree_mul W.saW (pow_ne_zero _ Polynomial.X_ne_zero),
  Polynomial.natDegree_X_pow] at hh
 unfold d at hh
 omega
theorem residual{Q:Panel}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (h₀:degreeOf 0 Q≤4)(h₁:degreeOf 1 Q=0)(u:Polynomial L):
  W.R*W.aQI u∣(W.R*W.Q)^4*sample u z Q-sample 0 z (erase P Q):=by
 have h:=map_dvd (sample u z) (saK P h₀ h₁)
 rw[W.line hu hv,map_sub,map_mul,map_pow,nsT (rWe hu) u 0,
  ←W.aGe,nsT (saL hu hv Q) u 0] at h
 exact h
theorem sbN(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0):sample 0 z (erase P (slope P))=0:=by
 apply(mul_eq_zero.mp (show(6:Polynomial L)*sample 0 z (erase P (slope P))=0 from ?_)).resolve_left sbK
 apply W.sb0
 intro u
 have ht:=W.residual hu hv ((nua P).trans (by omega)) (nub hv) u
 have hr:=dvd_trans (dvd_mul_left _ _) ht
 have ha:W.aQI u∣W.Q^2*(6*sample u z (slope P)):=by
  have hh:=W.asT hu hv u
  rw[hi,eq_comm,sub_eq_zero] at hh
  rw[hh]
  exact dvd_mul_right ..
 have he:W.aQI u∣6*((W.R*W.Q)^4*sample u z (slope P)):=by
  rw[show 6*((W.R*W.Q)^4*sample u z (slope P)) =
   W.R^4*W.Q^2*(W.Q^2*(6*sample u z (slope P))) by ring]
  exact dvd_mul_of_dvd_right ha _
 have hz:=dvd_mul_of_dvd_right hr 6
 rw[mul_sub] at hz
 exact(dvd_sub_right he).mp hz
theorem sbt{Q:Panel}
  (h₀:degreeOf 0 Q≤4)(h₁:degreeOf 1 Q=0):
  W.R^4∣sample 0 z (erase P Q):=by
 unfold erase Map2.lift
 rw[map_sum]
 refine Finset.dvd_sum fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp h₀ _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
 have hh:sample 0 z (lL3 P)=W.R*(-W.N):=by
  rw[lL3,map_sub,map_mul,sample,nss,zero_mul,zero_sub,mul_neg,W.low]
  rfl
 rw[saN P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,←W.aGe]
 conv_lhs=>rw[←Nat.add_sub_of_le hx,pow_add]
 exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
  (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right ..) _) _) _) _)
  (pow_dvd_pow_of_dvd (dvd_mul_right ..) _)
end
/- QuartzAxisResidue -/
section
variable(A:Frame)
theorem sbg{n r:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0)(hg:W.amg A)(hn:1≤n)(ht:a9b^n∣A.shift P)
  (hr:(Polynomial.X-Polynomial.C A.α)^r∣W.R):
  (Polynomial.X-Polynomial.C A.α)^(n+4*r)∣sample 0 z (erase P (ntX P)):=by
 let T:=Polynomial.X-Polynomial.C A.α
 obtain⟨u,hh,hd⟩:=W.sa0 A hg (show 1≤n+4*r by omega)
 have hd':T^n∣W.aQI u:=(pow_dvd_pow _ (Nat.le_add_right ..)).trans hd
 have hs:T^n∣W.Q^2*6*sample u z (slope P):=by
  have hh':=W.asT hu hv u
  rw[hi,eq_comm,sub_eq_zero] at hh'
  rw[mul_assoc,hh']
  exact dvd_mul_of_dvd_left hd' _
 have hc:IsCoprime T (W.Q^2*6):=by
  apply(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  intro h
  have he:=Polynomial.dvd_iff_isRoot.mp h
  change (W.Q^2*6).eval A.α=0 at he
  rw[Polynomial.eval_mul,Polynomial.eval_pow,
   ←show Polynomial.C (6:L)=6 from map_ofNat _ _,Polynomial.eval_C] at he
  have h6:(6:L)≠0:=by
   intro hh
   exact sbK (by rw[←show Polynomial.C (6:L)=6 from map_ofNat _ _,hh,map_zero])
  exact mul_ne_zero (pow_ne_zero _ (W.saP A hg)) h6 he
 have ha:T^n∣sample u z (slope P):=hc.pow_left.dvd_of_dvd_mul_left hs
 have hb:T^n∣sample u z (ntX P):=by
  rw[ntX,map_sub,map_mul]
  exact dvd_sub (dvd_mul_of_dvd_right ha _) (A.a7c hh ht)
 have hr':T^(n+4*r)∣(W.R*W.Q)^4*sample u z (ntX P):=by
  rw[add_comm n,Nat.mul_comm 4,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hr _) _) hb
 have hu':=(ntj (by decide:(0:Fin 4)≠1) P).trans ((nqx P).trans hu)
 have he:=W.residual hu hv hu' (bnK hv) u
 exact(dvd_sub_right hr').mp ((dvd_mul_of_dvd_right hd _).trans he)
theorem sbe{r:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hr:(Polynomial.X-Polynomial.C A.α)^r∣W.R):
  (Polynomial.X-Polynomial.C A.α)^(4*r)∣sample 0 z (erase P (ntX P)):=by
 rw[Nat.mul_comm,pow_mul]
 exact(pow_dvd_pow_of_dvd hr _).trans (W.sbt
  ((ntj Dp P).trans ((nqx _).trans hu)) (bnK hv))
theorem bias₃(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0)(ht:a9b^3∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^3∣sample 0 z (erase P (ntX P)):=by
 by_cases hg:W.amg A
 · exact W.sbg A (r:=0) hu hv hi hg Dp ht (by rw[pow_zero];exact one_dvd _)
 · have hr:=W.qs0 A hu hv (A.tip_dvd₃ hv ht) hg
   exact(pow_dvd_pow _ (show 3≤4*1 by decide)).trans (W.sbe A hu hv hr)
theorem bias₄(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0)(ht:a9b^4∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^8∣sample 0 z (erase P (ntX P)):=by
 by_cases hg:W.amg A
 · exact W.sbg A (r:=1) hu hv hi hg Dp ht (by rw[pow_one];exact W.trace₄ A hu hv ht)
 · exact W.sbe A (r:=2) hu hv (W.saQ A hu hv ht hg hi)
theorem bias₅(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0)(ht:a9b^5∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^9∣sample 0 z (erase P (ntX P)):=by
 by_cases hg:W.amg A
 · exact W.sbg A (r:=1) hu hv hi hg Dp ht (by
    rw[pow_one]
    exact W.trace₄ A hu hv ((pow_dvd_pow _ (by decide:4≤5)).trans ht))
 · exact(pow_dvd_pow _ (show 9≤4*3 by decide)).trans
    (W.sbe A hu hv (W.saQ A hu hv ht hg hi))
end
/- QuartzAxisBias -/
section
def aau(n:ℕ):=(if 3≤n then 3 else 0)+(if 4≤n then 5 else 0) +
 (if 5≤n then 1 else 0)
theorem sbd{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,aau (q i)=3*(univ.filter fun i=>3≤q i).card +
   5*(univ.filter fun i=>4≤q i).card+(univ.filter fun i=>5≤q i).card:=by
 simp only[aau,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 3,mul_comm 5]
theorem sbh{A:I→Frame}{q:I→ℕ}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:a7P P=4)(hv:degreeOf 1 P≤1)(hi:W.I₀=0)
  (hn:sample 0 z (erase P (ntX P))≠0):
  3*cnt q 3+5*cnt q 4+cnt q 5≤4*d₀+5*(ht P-4*d₀):=by
 unfold cnt
 rw[←sbd]
 refine(rWk ha hn _ ?_).trans ((dU9 (f:=0) (by simp) z _).trans
  (saM P ((ntj Dp P).trans ((nqx _).trans hu.le)) (bnK hv)
   (saU P (by have:=rWp hu;unfold d₀ at *;omega))))
 intro i
 by_cases h₅:5≤q i
 · have he:aau (q i)=9:=by unfold aau;split_ifs<;>omega
   rw[he]
   exact W.bias₅ (A i) hu.le hv hi ((pow_dvd_pow _ h₅).trans (hh.acv i))
 by_cases h₄:4≤q i
 · have he:aau (q i)=8:=by unfold aau;split_ifs<;>omega
   rw[he]
   exact W.bias₄ (A i) hu.le hv hi ((pow_dvd_pow _ h₄).trans (hh.acv i))
 by_cases h₃:3≤q i
 · have he:aau (q i)=3:=by unfold aau;split_ifs<;>omega
   rw[he]
   exact W.bias₃ (A i) hu.le hv hi ((pow_dvd_pow _ h₃).trans (hh.acv i))
 · have he:aau (q i)=0:=by unfold aau;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
end Root
end ajz
/- QuartzAxisSharp -/
section
namespace d5j
end d5j
theorem a6B.sbZ{A:I→Frame}{f:K→ Polynomial L}{Γ:Finset K}
  {E:ℕ}{P:Panel}{q:I→ℕ}
  (hg:a6B A f Γ)(hi:Irreducible P)(hu:a7P P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hz:a6K f Γ P)
  (hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hq:∀i,q i≤5)
  (hc:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204717*1476+2052*min (ht P-4*d₀) 268700):
  Γ.card≤338085*E:=by
 exact hg.wide hi hu hv hh hz hE he hq hc
end
namespace ajz
/- QuartzAxisNarrow -/
section
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
  {Γ:Finset K}{E:ℕ}
theorem sbf{a b k x:ℕ}(hk:k≤b)(hb:b≤x)
  (ht:d₀+3*x<a+k+b+b)(hs:3*a+5*b+k≤4*d₀+5*x):
  a*1476+b*1452+k*1428≤204717*1476+2052*min x 268700:=by
 unfold d₀ at *
 omega
theorem sbu{a b k x:ℕ}(ha:a≤agI)(hk:k≤b)(hb:b≤5903)
  (hs:2*a+b+2*k≤3*d₀+3*x):
  a*1476+b*1452+k*1428≤204717*1476+2052*min x 268700:=by
 unfold agI d₀ at *
 omega
theorem sbw(hg:a6B A f Γ)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hf:a6K f Γ P)(hq:∀i,q i≤5)(hh:Exact A P q)
  (ht:d₀+3*(a6H.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4):
  Γ.card≤339972*E ∨
   (5903<cnt q 4∧cnt q 4≤a6H.ht P-4*d₀ ∧
    2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+3*(a6H.ht P-4*d₀) ∧
    ∃(z:L) (W:Root P z),W.I₀≠0):=by
 rcases sbj hg hE (show degreeOf 3 P≤E by omega) hu.le hv hb hi with hs|⟨z,hz,hn⟩
 · left
   omega
 obtain⟨W⟩:=saV hz
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 have hd:=rWc hh hg.injective (f:=0) (by simp) hz hu.le hv.le
 have hc:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204717*1476+2052*min (a6H.ht P-4*d₀) 268700→Γ.card≤339972*E:=
  fun h=>(hg.sbZ hi hu hv hh hf hE (by omega) hq h).trans
   (Nat.mul_le_mul_right _ Dp)
 by_cases hi₀:W.I₀=0
 · have hne:=hn.resolve_left (not_not.mpr (W.sbN hu.le hv.le hi₀))
   exact Or.inl (hc (sbf hk hd ht (W.sbh hh hg.injective hu hv.le hi₀ hne)))
 have hi':=W.index hh hg.injective hu hv.le hi₀
 by_cases hx:cnt q 4≤5903
 · exact Or.inl (hc (sbu (nr5 ..) hk hx hi'))
 exact Or.inr ⟨Nat.lt_of_not_ge hx,hd,hi',z,W,hi₀⟩
end
section
open avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}
/- QuartzAxisWedge -/
section
def gT2(B V:Polynomial K)(w z:K):=
 Polynomial.C (label (z-w))*avX.lift (V%B)
def sbG(B V:Polynomial K)(w:K)(P:Panel)(z:K):=
 avX.lift B*sample 0 (label z) (tip P)+gT2 B V w z*sample 0 (label z) (crown P)
def sbC(F:a5j)(P:Panel)(z:K):=
 avX.lift (F z)*sample 0 (label z) (crown P)
def wedge(B V:Polynomial K)(F:a5j)(w:K)(P:Panel)(z y:K):=
 sbG B V w P z*sbC F P y-sbG B V w P y*sbC F P z
theorem sbH(h:Input r g t B V F a w)(P:Panel)(z:K):
  (sbG B V w P z).natDegree≤B.natDegree+d₀+(ht P-4*d₀):=by
 have hh:=h.width
 have hm:=Polynomial.natDegree_mod_lt V (show B.natDegree≠0 by omega)
 have hs:=(dU9 (f:=0) (by simp) (label z) _).trans (rWf P)
 have hu:=(dU9 (f:=0) (by simp) (label z) _).trans (nrM P)
 apply Polynomial.natDegree_add_le_of_degree_le
 · refine Polynomial.natDegree_mul_le.trans ?_
   rw[nvV]
   unfold d₀ at *
   omega
 · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ hs)
   exact(Polynomial.natDegree_C_mul_le ..).trans (by rw[nvV];omega)
theorem sbD(h:Input r g t B V F a w)(P:Panel)(hz:z∈t):
  (sbC F P z).natDegree≤a+(ht P-4*d₀):=by
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[nvV,h.height z hz]
 exact Nat.add_le_add_left ((dU9 (f:=0) (by simp) (label z) _).trans (rWf P)) _
theorem sbW(h:Input r g t B V F a w)(P:Panel)(hz:z∈t)(hy:y∈t):
  (wedge B V F w P z y).natDegree≤d₀+B.natDegree+a+2*(ht P-4*d₀):=by
 refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
 · refine Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (sbH h P z) (sbD h P hy)).trans ?_)
   omega
 · refine Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (sbH h P y) (sbD h P hz)).trans ?_)
   omega
theorem rqA(h:Input r g t B V F a w)(z:K)(i:I):
  Polynomial.X-Polynomial.C (frame r B V F w i).α ∣
   gT2 B V w z+Polynomial.C (label (r i))*avX.lift (F z) -
    avX.lift B*Polynomial.C ((frame r B V F w i).c (label z)):=by
 apply Polynomial.dvd_iff_isRoot.mpr
 change ((Polynomial.C (label (z-w))*(V%B).map label +
   Polynomial.C (label (r i))*(F z).map label-B.map label*Polynomial.C
    (label (((F 0).eval (P1.node i)*r i-w*(V%B).eval (P1.node i)) /
     B.eval (P1.node i))+label (((F 1-F 0).eval (P1.node i)*r i +
     (V%B).eval (P1.node i))/B.eval (P1.node i))*label z))).eval
   (label (P1.node i))=0
 rw[Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
  Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_C,
  Polynomial.eval_map_apply,Polynomial.eval_map_apply,Polynomial.eval_map_apply]
 have hs:B.eval (P1.node i)≠0:=h.agI i
 rw[←map_mul,←map_mul,←map_add,←map_mul,←map_add,←map_mul,←map_sub]
 suffices hh:(z-w)*(V%B).eval (P1.node i)+r i*(F z).eval (P1.node i) -
   B.eval (P1.node i)*(((F 0).eval (P1.node i)*r i-w*(V%B).eval (P1.node i)) /
    B.eval (P1.node i)+((F 1-F 0).eval (P1.node i)*r i+(V%B).eval (P1.node i)) /
     B.eval (P1.node i)*z)=0 by rw[hh,map_zero]
 rw[h.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
 field_simp
 ring
end
/- QuartzAxisRawCap -/
section
def sbF(n:ℕ):=
 ((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0))+(if 4≤n then 1 else 0)
theorem sbE(A:Frame){n:ℕ}(hq:a9b^n∣A.shift P)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(l:L):
  (Polynomial.X-Polynomial.C A.α)^(if 4≤n then 1 else 0) ∣
   sample 0 l (crown P):=by
 split
 · rename_i ht
   exact A.nr6 (A.rWd hv ((pow_dvd_pow _ ht).trans hq)) (rWe hu)
 · rw[pow_zero]
   exact one_dvd _
theorem sbI(h:Input r g t B V F a w)(i:I){n:ℕ}
  (hq:a9b^n∣(frame r B V F w i).shift P)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(z:K):
  (Polynomial.X-Polynomial.C (frame r B V F w i).α)^
    ((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0)) ∣
   sbG B V w P z+Polynomial.C (label (r i))*sbC F P z:=by
 let A:=frame r B V F w i
 have h₁:a9b^((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0))∣A.shift (tip P):=by
  by_cases hh:5≤n
  · rw[ite_eq_left (show 3≤n by omega),ite_eq_left hh]
    exact A.tip_dvd₅ hv ((pow_dvd_pow _ hh).trans hq)
  rw[ite_eq_right hh,add_zero]
  split
  · rename_i ht
    exact A.tip_dvd₃ hv ((pow_dvd_pow _ ht).trans hq)
  · rw[pow_zero];exact one_dvd _
 have h₂:((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0):ℕ) ≤
   1+(if 4≤n then 1 else 0):=by split_ifs<;>omega
 have he:sbG B V w P z+Polynomial.C (label (r i))*sbC F P z =
   avX.lift B*sample (Polynomial.C (A.c (label z))) (label z) (tip P) +
   (gT2 B V w z+Polynomial.C (label (r i))*avX.lift (F z) -
    avX.lift B*Polynomial.C (A.c (label z)))*sample 0 (label z) (crown P):=by
  rw[rWr hu hv]
  unfold sbG sbC
  ring
 rw[he]
 apply dvd_add
 · exact dvd_mul_of_dvd_right (A.a7c Polynomial.eval_C h₁) _
 · refine(pow_dvd_pow _ h₂).trans ?_
   rw[pow_add,pow_one]
   exact mul_dvd_mul (rqA h z i) (sbE A hq hu hv _)
theorem sbX(h:Input r g t B V F a w)(i:I){n:ℕ}
  (hq:a9b^n∣(frame r B V F w i).shift P)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(z y:K):
  (Polynomial.X-Polynomial.C (frame r B V F w i).α)^(sbF n) ∣
   wedge B V F w P z y:=by
 have he:wedge B V F w P z y =
   (sbG B V w P z+Polynomial.C (label (r i))*sbC F P z)*sbC F P y -
   (sbG B V w P y+Polynomial.C (label (r i))*sbC F P y)*sbC F P z:=by
  unfold wedge
  ring
 rw[he,sbF,pow_add]
 exact dvd_sub (mul_dvd_mul (sbI h i hq hu hv z)
  (dvd_mul_of_dvd_right (sbE _ hq hu hv _) _))
  (mul_dvd_mul (sbI h i hq hu hv y)
  (dvd_mul_of_dvd_right (sbE _ hq hu hv _) _))
theorem sbJ(q:I→ℕ):
  ∑i,sbF (q i)=cnt q 3+cnt q 5+cnt q 4:=by
 unfold sbF cnt
 rw[sum_add_distrib,sum_add_distrib]
 simp only[Finset.card_filter]
theorem sbU(h:Input r g t B V F a w)(hh:Exact (frame r B V F w) P q)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hz:z∈t)(hy:y∈t)
  (hn:wedge B V F w P z y≠0):
  cnt q 3+cnt q 5+cnt q 4≤d₀+B.natDegree+a+2*(ht P-4*d₀):=by
 rw[←sbJ]
 refine(rWk (A:=frame r B V F w)
  ((algebraMap K L).injective.comp P1.node.injective) hn _ ?_).trans
   (sbW h P hz hy)
 intro i
 exact sbX h i (hh.acv i) hu hv _ _
end
/- QuartzAxisFraction -/
section
structure Fraction(H T:Polynomial L) where
 J:Polynomial L
 R:Polynomial L
 clean:IsCoprime J R
 divides:J∣H
 cross:H*R=T*J
namespace Fraction
variable{H T U:Polynomial L}
theorem aAQ(h:H≠0)(T:Polynomial L):Nonempty (Fraction H T):=by
 obtain⟨J,R,G,hc,hj,hr⟩:=UniqueFactorizationMonoid.exists_reduced_factors _ h T
 refine⟨⟨J,R,hc.isCoprime,⟨G,?_⟩,?_⟩⟩
 · rw[mul_comm,hj]
 · rw[←hj,←hr]
   ring
theorem prime(W:Fraction H T)(U':Fraction H U)(hh:H≠0)
  {M A D:Polynomial L}(hM:IsCoprime H M)
  (he:H*(A*T-D*U)=M*(T*U)):
  IsCoprime W.J U'.J:=by
 have hx:M*(W.R*U'.R)=A*W.R*U'.J-D*U'.R*W.J:=by
  apply mul_left_cancel₀ (mul_ne_zero hh hh)
  calc
   (H*H)*(M*(W.R*U'.R))=M*((H*W.R)*(H*U'.R)):=by ring
   _=M*(T*U)*W.J*U'.J:=by rw[W.cross,U'.cross];ring
   _=H*(A*(T*W.J)*U'.J-D*(U*U'.J)*W.J):=by rw[←he];ring
   _=_:=by rw[←W.cross,←U'.cross];ring
 apply IsRelPrime.isCoprime
 intro p hp hq
 have h₁:=hM.of_isCoprime_of_dvd_left (hp.trans W.divides)
 have h₂:=W.clean.of_isCoprime_of_dvd_left hp
 have h₃:=U'.clean.of_isCoprime_of_dvd_left hq
 apply(h₁.mul_right (h₂.mul_right h₃)).isUnit_of_dvd
 rw[hx]
 exact dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _)
theorem many{ι:Type} [Fintype ι]{T:ι→ Polynomial L}(W:∀i,Fraction H (T i))
  (hh:H≠0)(hm:H.natDegree<Fintype.card ι)
  (hp:Pairwise fun i j=>IsCoprime (W i).J (W j).J):∃i,H∣T i:=by
 by_contra! he
 have hd:(∏i,(W i).J)∣H:=
  Fintype.prod_dvd_of_coprime hp (fun i=>(W i).divides)
 have hdeg:=Polynomial.natDegree_le_of_dvd hd hh
 have hn (i:ι):(W i).J≠0:=by
  intro hz
  have h:=(W i).divides
  rw[hz,zero_dvd_iff] at h
  exact hh h
 rw[Polynomial.natDegree_prod _ _ (fun i _=>hn i)] at hdeg
 have h₁ (i:ι):1≤(W i).J.natDegree:=by
  by_contra! hz
  have hu:IsUnit (W i).J:=by
   have hi:=Polynomial.eq_C_of_natDegree_eq_zero (show(W i).J.natDegree=0 by omega)
   have hn':=hn i
   rw[hi] at hn' ⊢
   exact(isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hn')).map Polynomial.C
  have hh':H∣T i*(W i).J:=⟨(W i).R,(W i).cross.symm⟩
  exact he i ((hu.dvd_mul_right).mp hh')
 have h₂:=(sum_le_sum (s:=univ) (fun i _=>h₁ i)).trans hdeg
 simpa using hm.not_ge (by simpa using h₂)
end Fraction
end
/- QuartzAxisPair -/
section
theorem sbl(h:Input r g t B V F a w)(hne:z≠y):
  IsCoprime (avX.lift B) (gT2 B V w z*avX.lift (F y) -
   gT2 B V w y*avX.lift (F z)):=by
 have hv:IsCoprime B (V%B):=by
  apply IsCoprime.of_add_mul_left_right (z:=V/B)
  rw[EuclideanDomain.mod_add_div]
  exact h.slope
 have hu:IsUnit (Polynomial.C (z-y)):=
  (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
 have hc:IsCoprime B (Polynomial.C (z-y)*(V%B)*F w):=
  (((isCoprime_zero_left.mpr hu).of_isCoprime_of_dvd_left (dvd_zero B)).mul_right hv).mul_right (h.clean w h.anchor)
 have he:gT2 B V w z*avX.lift (F y)-gT2 B V w y*avX.lift (F z) =
   avX.lift (Polynomial.C (z-y)*(V%B)*F w):=by
  change Polynomial.C (algebraMap K L (z-w))*avX.lift (V%B)*avX.lift (F y) -
   Polynomial.C (algebraMap K L (y-w))*avX.lift (V%B)*avX.lift (F z)=_
  rw[←nvT,←nvT,←map_mul,←map_mul,←map_mul,←map_mul,←map_sub]
  congr 1
  rw[h.affine y,h.affine z,h.affine w,map_sub,map_sub,map_sub]
  ring
 rw[he]
 exact hc.map avX.lift
theorem sbY(h:Input r g t B V F a w)(hne:z≠y)
  (he:wedge B V F w P z y=0)
  (U:Root P (label z))(T:Root P (label y))
  (W:Fraction (avX.lift B) U.Q)(W':Fraction (avX.lift B) T.Q):
  IsCoprime W.J W'.J:=by
 have hn:avX.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 apply W.prime W' hn (sbl h hne) (A:=T.N*avX.lift (F z))
  (D:=U.N*avX.lift (F y))
 apply mul_left_cancel₀ (mul_ne_zero U.saZ T.saZ)
 unfold wedge sbG sbC at he
 rw[←U.low,←T.low,←U.aGe,←T.aGe] at he
 linear_combination -he
theorem sbV(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hw:∀z∈t, ∀y∈t,wedge B V F w P z y=0)
  (hl:B.natDegree<Γ.card)(hm:∀z∈Γ,sample 0 (label z) (crown P)≠0):
  ∃(z:K) (_:z∈Γ) (W:Root P (label z)),avX.lift B∣W.Q:=by
 have hn:avX.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 let U:∀z:Γ,Root P (label z.val):=
  fun z=>Classical.choice (saV (hm z.val z.property))
 let J:∀z:Γ,Fraction (avX.lift B) (U z).Q:=
  fun z=>Classical.choice (Fraction.aAQ hn _)
 have hp:Pairwise fun z y:Γ=>IsCoprime (J z).J (J y).J:=
  fun z y hne=>sbY h (fun e=>hne (Subtype.ext e))
   (hw z.val (hΓ z.property) y.val (hΓ y.property)) (U z) (U y) (J z) (J y)
 obtain⟨z,hz⟩:=Fraction.many J hn (by rw[nvV,Fintype.card_coe];exact hl) hp
 exact⟨z.val,z.property,U z,hz⟩
end
/- QuartzAxisFixed -/
section
variable{E:ℕ}{f:K→ Polynomial L}
theorem Root.sbT{A:I→Frame}(W:Root P (label z))
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1):
  cnt q 4≤W.R.natDegree:=by
 have hs: ∑i,(if 4≤q i then 1 else 0)=cnt q 4:=by
  simp only[cnt,Finset.card_filter]
 rw[←hs]
 refine rWk ha W.saZ _ ?_
 intro i
 split
 · rename_i hi
   rw[pow_one]
   exact W.trace₄ (A i) hu hv ((pow_dvd_pow _ hi).trans (hh.acv i))
 · rw[pow_zero]
   exact one_dvd _
theorem sbp(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hg:a6B (frame r B V F w) f Γ)(hh:Exact (frame r B V F w) P q)
  (he:degreeOf 3 P≤E)(hE:2130706434≤E)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hb:degreeOf 0 (slope P)=3)
  (hw:∀z∈t, ∀y∈t,wedge B V F w P z y=0):
  Γ.card≤11*E∨cnt q 4+B.natDegree≤ht P-4*d₀:=by
 let Δ:=Γ.filter fun z=>sample (f z) (label z) (crown P)=0
 let Ω:=Γ.filter fun z=> ¬sample (f z) (label z) (crown P)=0
 have hs:Δ⊆Γ:=filter_subset ..
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 by_cases hm:B.natDegree<Ω.card
 · have hn (z:K) (hz:z∈Ω):sample 0 (label z) (crown P)≠0:=by
    rw[nsT (rWe hu) 0 (f z)]
    exact(mem_filter.mp hz).2
   obtain⟨z,hz,W,hW⟩:=sbV h (Subset.trans (filter_subset ..) hΓ) hw hm hn
   have hd:=Polynomial.natDegree_le_of_dvd hW W.saW
   rw[nvV] at hd
   exact Or.inr ((Nat.add_le_add (W.sbT hh hg.injective hu hv) hd).trans W.ayR)
 have hz:degreeOf 3 (crown P)≤E:=(degreeOf_pderiv_le ..).trans
  ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((nud P).trans (by omega))))
 have hc:=hg.values hs (rWg hb)
  (Nat.eq_zero_of_le_zero ((a7h _).trans (rWe hu).le))
  ((nqx _).trans ((rWe hu).le.trans (show 0≤2 by decide))) hz
  Dp Dp (fun _ h=>(mem_filter.mp h).2)
 left
 have hc':=h.cap
 omega
theorem sbx{m n k x:ℕ}
  (hh:m+k+n≤d₀+B.natDegree+a+2*x)
  (he:1476*(B.natDegree+a)+900*x≤1476*73646+24*n+48*k)
  (hn:n≤agI)(hk:k≤agI):
  m*1476+n*1452+k*1428≤204717*1476+2052*min x 268700:=by
 unfold d₀ agI at *
 omega
end
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
/- QuartzAxisFlow -/
section
def acz:=W.N*W.Q.derivative-W.Q*W.N.derivative
def flow:=
 W.R^4*(W.I₀*W.acz)-6*sample 0 z (erase P (ntX P))
theorem sbn:
  (W.R^2*W.acz).natDegree≤d₀+2*(ht P-4*d₀):=by
 have hq:=W.ayR
 have hn:=W.saH
 have hs:W.acz.natDegree≤W.N.natDegree+W.Q.natDegree:=by
  refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left
     ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le ..)) _)
  · rw[add_comm]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left
     ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le ..)) _)
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_pow]
 omega
theorem sbm(hu:a7P P=4)(hv:degreeOf 1 P≤1):
  W.flow.natDegree≤4*d₀+5*(ht P-4*d₀):=by
 have hh:=rWp hu
 refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
 · rw[show W.R^4*(W.I₀*W.acz)=W.test*(W.R^2*W.acz) by
    unfold test;ring]
   refine Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (W.saI hh) W.sbn).trans ?_)
   omega
 · have he:=(dU9 (f:=0) (by simp) z _).trans
    (saM P ((ntj Dp P).trans ((nqx _).trans hu.le)) (bnK hv)
     (saU P (by unfold d₀ at *;omega)))
   refine Polynomial.natDegree_mul_le.trans ?_
   rw[show(6:Polynomial L).natDegree=0 by simp,zero_add]
   exact he
theorem sbc{u T:Polynomial L}{n:ℕ}(hd:T^(n+1)∣W.aQI u):
  T^n∣W.acz-W.Q^2*u.derivative:=by
 have h₁:=(pow_dvd_pow _ (Nat.le_succ n)).trans hd
 have h₂:=Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hd
 rw[Nat.add_sub_cancel] at h₂
 rw[show W.acz-W.Q^2*u.derivative =
   W.aQI u*W.Q.derivative-W.Q*(W.aQI u).derivative by
  unfold acz aQI
  rw[Polynomial.derivative_add,Polynomial.derivative_mul]
  ring]
 exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
theorem sbb{u T:Polynomial L}{n:ℕ}
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hd:T^(n+1)∣W.aQI u)
  (hh:T^n∣sample u z P):
  T^n∣W.I₀*W.acz-6*W.Q^4*sample u z (ntX P):=by
 have hq:T^n∣W.I₀-W.Q^2*(6*sample u z (slope P)):=by
  rw[W.asT hu hv u,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _)
 have he:sample u z (ntX P)=u.derivative*sample u z (slope P)-sample u z P:=by
  rw[ntX,map_sub,map_mul,show sample u z nrO=_ from nst u u.derivative z]
 rw[he]
 have hvel:=dvd_mul_of_dvd_right (W.sbc hd) W.I₀
 have hm:=dvd_mul_of_dvd_right hq (W.Q^2*u.derivative)
 have hp:=dvd_mul_of_dvd_right hh (6*W.Q^4)
 convert dvd_add (dvd_add hvel hm) hp using 1
 ring
end
/- QuartzAxisFlowLocal -/
section
variable(A:Frame)
theorem sbr{n r:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hg:W.amg A)(ht:a9b^n∣A.shift P)
  (hr:(Polynomial.X-Polynomial.C A.α)^r∣W.R):
  (Polynomial.X-Polynomial.C A.α)^(n+4*r)∣W.flow:=by
 let T:=Polynomial.X-Polynomial.C A.α
 obtain⟨u,hh,hd⟩:=W.sa0 A hg (show 1≤n+4*r+1 by omega)
 have h₁:T^(n+1)∣W.aQI u:=(pow_dvd_pow _ (by omega)).trans hd
 have h₂:T^(n+4*r)∣W.aQI u:=(pow_dvd_pow _ (Nat.le_succ _)).trans hd
 have h₃:T^(n+4*r)∣W.R^4*(W.I₀*W.acz -
   6*W.Q^4*sample u z (ntX P)):=by
  rw[add_comm n,Nat.mul_comm 4,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _)
   (W.sbb hu hv h₁ (A.a7c hh ht))
 have he:=W.residual hu hv ((ntj Dp P).trans
  ((nqx _).trans hu)) (bnK hv) u
 have h₄:=dvd_mul_of_dvd_right ((dvd_mul_of_dvd_right h₂ _).trans he) 6
 unfold flow
 convert dvd_add h₃ h₄ using 1
 ring
theorem sbq{r:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hr:(Polynomial.X-Polynomial.C A.α)^r∣W.R):
  (Polynomial.X-Polynomial.C A.α)^(4*r)∣W.flow:=by
 refine dvd_sub (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_right (W.sbe A hu hv hr) _)
 rw[Nat.mul_comm,pow_mul]
 exact pow_dvd_pow_of_dvd hr _
theorem flow₃(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^3∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^3∣W.flow:=by
 by_cases hg:W.amg A
 · exact W.sbr A (r:=0) hu hv hg ht (by rw[pow_zero];exact one_dvd _)
 · have hr:=W.qs0 A hu hv (A.tip_dvd₃ hv ht) hg
   exact(pow_dvd_pow _ (show 3≤4*1 by decide)).trans (W.sbq A hu hv hr)
theorem flow₄(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^4∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^4∣W.flow:=
 W.sbq A (r:=1) hu hv (by rw[pow_one];exact W.trace₄ A hu hv ht)
theorem flow₅(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^5∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^8∣W.flow:=by
 by_cases hg:W.amg A
 · refine(pow_dvd_pow _ (show 8≤5+4*1 by decide)).trans
    (W.sbr A hu hv hg ht ?_)
   rw[pow_one]
   exact W.trace₄ A hu hv ((pow_dvd_pow _ (by decide:4≤5)).trans ht)
 · exact W.sbq A (r:=2) hu hv (W.qs0 A hu hv (A.tip_dvd₅ hv ht) hg)
end
/- QuartzAxisFlowCount -/
section
def charge(n:ℕ):=(if 3≤n then 3 else 0)+(if 4≤n then 1 else 0) +
 (if 5≤n then 4 else 0)
theorem bgU{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,charge (q i)=3*(univ.filter fun i=>3≤q i).card +
   (univ.filter fun i=>4≤q i).card+4*(univ.filter fun i=>5≤q i).card:=by
 simp only[charge,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 3,mul_comm 4]
theorem sbs{A:I→Frame}{q:I→ℕ}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:a7P P=4)(hv:degreeOf 1 P≤1)
  (hn:W.flow≠0):
  3*cnt q 3+cnt q 4+4*cnt q 5≤4*d₀+5*(ht P-4*d₀):=by
 unfold cnt
 rw[←bgU]
 refine(rWk ha hn _ ?_).trans (W.sbm hu hv)
 intro i
 by_cases h₅:5≤q i
 · have he:charge (q i)=8:=by unfold charge;split_ifs<;>omega
   rw[he]
   exact W.flow₅ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.acv i))
 by_cases h₄:4≤q i
 · have he:charge (q i)=4:=by unfold charge;split_ifs<;>omega
   rw[he]
   exact W.flow₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.acv i))
 by_cases h₃:3≤q i
 · have he:charge (q i)=3:=by unfold charge;split_ifs<;>omega
   rw[he]
   exact W.flow₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.acv i))
 · have he:charge (q i)=0:=by unfold charge;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
/- QuartzAxisStrong -/
section
theorem sbv(A:Frame){n:ℕ}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^(n+1+1)∣A.shift P)(hr:(Polynomial.X-Polynomial.C A.α)^n∣W.R):
  (Polynomial.X-Polynomial.C A.α)^n∣W.I₀:=by
 let u:=Polynomial.C (A.c z)
 let T:=Polynomial.X-Polynomial.C A.α
 have hh:A.hit u z:=Polynomial.eval_C
 have hs:T^n∣sample u z (slope P):=
  A.a7c hh ((pow_dvd_pow _ (Nat.le_succ n)).trans (sa2 A ht))
 have hm:T^n∣sample u z (mixed P):=A.a7c hh (mgo A hv ht)
 rw[W.identity hu hv u]
 exact dvd_add (dvd_sub
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _)) (dvd_mul_of_dvd_left hr _)
theorem sbQ(A:Frame)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hq:a9b^5∣A.shift P):(Polynomial.X-Polynomial.C A.α)^6∣W.test:=by
 have h₄:=(pow_dvd_pow _ (by decide:4≤5)).trans hq
 by_cases hg:W.amg A
 · rw[show 6=2+4 by decide,pow_add]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv h₄) _)
    (W.adO A hg (by decide:1≤4) hu hv hq)
 · have hr:=W.qs0 A hu hv (A.tip_dvd₅ hv hq) hg
   rw[show 6=2*2+2 by decide,pow_add,pow_mul]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _) (W.sbv A hu hv h₄ hr)
def sbO(n:ℕ):=(if 3≤n then 2 else 0)+(if 4≤n then 1 else 0) +
 (if 5≤n then 3 else 0)
theorem star_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,sbO (q i)=2*(univ.filter fun i=>3≤q i).card +
   (univ.filter fun i=>4≤q i).card+3*(univ.filter fun i=>5≤q i).card:=by
 simp only[sbO,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 2,mul_comm 3]
theorem sbP{A:I→Frame}{q:I→ℕ}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:a7P P=4)(hv:degreeOf 1 P≤1)(hi:W.I₀≠0):
  2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀):=by
 unfold cnt
 rw[←star_sum]
 refine(rWk ha (W.sa8 hi) _ ?_).trans (W.saI (rWp hu))
 intro i
 by_cases h₅:5≤q i
 · have he:sbO (q i)=6:=by unfold sbO;split_ifs<;>omega
   rw[he]
   exact W.sbQ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.acv i))
 by_cases h₄:4≤q i
 · have he:sbO (q i)=3:=by unfold sbO;split_ifs<;>omega
   rw[he]
   exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.acv i))
 by_cases h₃:3≤q i
 · have he:sbO (q i)=2:=by unfold sbO;split_ifs<;>omega
   rw[he]
   exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.acv i))
 · have he:sbO (q i)=0:=by unfold sbO;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
end Root
end ajz
end a6H
end a6I
end
/- QuartzAxisForcedPlan -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace a6H
namespace ajz
namespace sba
open Plate
def ahS:Plate:=⟨129,30,93,68,132,165,5903,262144,3565,255440,3345,232190,101711,216814,94550,2295,2265,199640⟩
def extra(d:Plate):=
 area (d.B-4) (d.w-1) (d.m+d.u-4)+d.v+d.y=d.F+d.p+d.c ∧
  d.f+d.e+d.F+d.p+d.c≤10000000
def aCQ(d:Plate)(r a b k x h:ℕ):Prop:=
 d.s*(d.total b+d₀*d.H)+r*(d.c*h+a*d.v+b*d.y+k*d.c)+1000000 ≤
 d.s*(d.C*h)+r*(d.small b+b*d.c+d₀*d.t+d.c*(4*d₀+x))
def fits(d:Plate):Prop:=
 ∀(a b k x h:ℕ),d.lo≤b→ b≤d.hi→k≤b→a≤agI →
  b≤x→x≤43693+2*b→2*a+b+3*k≤3*d₀+3*x →
  d.m*target+d.u*b≤h+d.u*d.μ →
  d₀*d.B+x≤h∧aCQ d d.s a b k x h∧aCQ d (d.s-1) a b k x h
theorem sbB:ahS.cfr:=by unfold Plate.cfr;decide+kernel
theorem sbA:ahS.Match:=by unfold Plate.Match;decide+kernel
theorem sby:extra ahS:=by unfold extra;decide+kernel
theorem sbz:fits ahS:=by
 simp only[fits,aCQ,Plate.total,Plate.small,agI,d₀,target,ahS]
 intro a b k x h hlo hhi hk ha hb hx hc hh
 omega
end sba
end ajz
end a6H
end
section
namespace a6H
namespace ajz
namespace sba
open Plate
variable(d:Plate)
/- QuartzAxisForcedFee -/
section
def j95(q:I→ℕ)(i:I):=q i+1
theorem sbi(q:I→ℕ):cnt (j95 q) 5=cnt q 4:=by
 simp only[cnt,j95,show 5=4+1 by decide,Nat.add_le_add_iff_right]
theorem low(hm:d.Match)(he:extra d){i:ℕ}(hi:i≤5):
  d.F+(if 4≤ i then d.p else 0)+(if 4≤ i then d.c else 0) ≤
   area (d.B-4) (d.w-1) (d.m+(if 4≤ i then d.u else 0)-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0) +
   (if 5≤ i then d.c else 0):=by
 have hs:=d.r8L hm hi
 by_cases hh:i<4
 · simpa only[ite_eq_right (show ¬4≤ i by omega),ite_eq_right (show ¬5≤ i by omega),
    Nat.add_zero] using hs
 rcases show i=4∨i=5 by omega with rfl|rfl
 · simpa using he.1.ge
 · simpa using Nat.add_le_add_right hs d.c
theorem top(hs:d.cfr)(hm:d.Match)(he:extra d){i:ℕ}(hi:i≤5):
  area d.B d.w (d.m+if 4≤ i then d.u else 0) +
   area (d.B-4) (d.w-1) (d.m+(if 4≤ i then d.u else 0)-i)≤10000000:=by
 by_cases hh:i=4
 · subst i
   simp only[le_refl,ite_true,hm.2.2.2.2.2.1]
   unfold extra at he
   omega
 simpa only[show(4≤ i)=(5≤ i) by apply propext;omega] using d.r8l hs hm hi
theorem sbS{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)(hs:d.cfr)(hm:d.Match)(he:extra d){q:ι→ℕ}(hq:∀i,q i≤5):
  (∑i,area d.B d.w (d.m+if 4≤q i then d.u else 0)) +
  (∑i,area (d.B-4) (d.w-1) (d.m+(if 4≤q i then d.u else 0)-q i)) ≤
   262144*10000000:=by
 rw[←hi]
 exact r8M _ _ (fun i=>top d hs hm he (hq i))
theorem bge(hs:d.cfr)(hm:d.Match)(he:extra d){q:I→ℕ}(hq:∀i,q i≤5):
  (d.aXv (j95 q)).a7H+(d.aXv (j95 q)).a8R q≤262144*10000000:=by
 simp only[Scheme.a7H,Scheme.a8R,aXv,av2,j95,show 5=4+1 by decide,Nat.add_le_add_iff_right]
 exact sbS d (by rw[IRSProfile.card_index]) hs hm he hq
theorem sbM{ι:Type} [Fintype ι](hi:Fintype.card ι=agI)(hm:d.Match)(he:extra d){q:ι→ℕ}
  (hq:∀i,q i≤5):
  agI*d.F+(univ.filter fun i=>4≤q i).card*d.p +
   (univ.filter fun i=>4≤q i).card*d.c ≤
   (∑i,area (d.B-4) (d.w-1) (d.m+(if 4≤q i then d.u else 0)-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y+(univ.filter fun i=>5≤q i).card*d.c:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>low d hm he (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem sbL(hm:d.Match)(he:extra d){q:I→ℕ}(hq:∀i,q i≤5):
  d.small (cnt q 4)+cnt q 4*d.c≤(d.aXv (j95 q)).a8R q+cnt q 3*d.v+cnt q 4*d.y+cnt q 5*d.c:=by
 simp only[small,cnt,Scheme.a8R,aXv,av2,j95,show 5=4+1 by decide,Nat.add_le_add_iff_right]
 exact sbM d (by rw[IRSProfile.card_index]) hm he hq
end
/- QuartzAxisForcedCheck -/
section
theorem main(hs:d.cfr)(hm:d.Match)(he:extra d)
  {q:I→ℕ}(hq:∀i,q i≤5){H x h r:ℕ}
  (hd:d₀*d.B+x≤h)(hh:4*d₀+x≤H)
  (hb:aCQ d r (cnt q 3) (cnt q 4) (cnt q 5) x h):
  d.s*(d.aXv (j95 q)).a7H+r*aAM (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*aAM d.B d.w h+r*(d.aXv (j95 q)).a8R q:=by
 have hc:=cut hs.1 hs.2.2.1 hd (Nat.zero_le d₀) hh
 rw[hm.2.2.1,hm.2.2.2.1] at hc
 have hl:=linear (w:=d.w) ((Nat.le_add_right _ _).trans hd)
 rw[hm.1,hm.2.1] at hl
 have hm':=sbL d hm he hq
 rw[d.fee hm,sbi]
 simp only[Nat.mul_zero,Nat.add_zero] at hc
 unfold aCQ at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  congrArg (d.s * ·) hl]
theorem sbk{a b k H:ℕ}(ha:a≤agI)(hk:k≤b)(hb:b≤H)
  (hi:2*a+b+3*k≤3*d₀+3*H):
  ∃x,x≤H∧b≤x∧x≤43693+2*b∧2*a+b+3*k≤3*d₀+3*x:=by
 refine⟨min H (43693+2*b),?_⟩
 unfold agI d₀ at *
 omega
theorem budget{q:I→ℕ}{E e H:ℕ}(hs:d.cfr)(hm:d.Match)(he:extra d)
  (hv:fits d)(hq:∀i,q i≤5)(hl:d.lo≤cnt q 4)(hh:cnt q 4≤d.hi)
  (hE:2130706434≤E)(he':e≤E)(hH:4*d₀≤H)
  (ha:2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(H-4*d₀))
  (hb:cnt q 4≤H-4*d₀):
  let h:=d.depth (cnt q 4)
  (d.s*E-e)*aAM (d.B-4) (d.w-1) (h-H)+(d.s*E+d.B)*(d.aXv (j95 q)).a7H <
   d.s*E*aAM d.B d.w h+(d.s*E-e-d.B)*(d.aXv (j95 q)).a8R q:=by
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 obtain⟨x,hx,hb',hc,ha'⟩:=sbk (nr5 ..) hk hb ha
 have hh':4*d₀+x≤H:=by omega
 have hh'':d.m*target+d.u*cnt q 4≤d.depth (cnt q 4)+d.u*d.μ:=by
  unfold Plate.depth
  rw[Nat.mul_sub,Nat.add_assoc]
  exact Nat.add_le_add_left (fui _ _) _
 obtain⟨hd,h₁,h₂⟩:=hv _ _ _ _ _ hl hh hk (nr5 ..) hb' hc ha' hh''
 exact combine hs.2.2.2.1 hE he' hs.2.1 (bge d hs hm he hq)
  (main d hs hm he hq hd hh' h₁) (main d hs hm he hq hd hh' h₂)
end
end sba
end ajz
end a6H
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzAxisForcedPrice -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace ajz
namespace sba
open Plate
variable{A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
section
def sb2(A:I→Frame)(f:K→ Polynomial L)(Γ:Finset K)(q:I→ℕ)(E:ℕ):=
 ∀i,4≤q i→(Γ.filter fun z=> ¬(A i).hit (f z) (label z)).card≤2*E
theorem discard(h:sb2 A f Γ q E):
  (bad₄ ahS.μ A (j95 q) f Γ).card≤3200*E:=by
 let R (z:K) (i:I):=5≤j95 q i∧ ¬(A i).hit (f z) (label z)
 have hb (i:I):(Γ.filter fun z=>R z i).card ≤
   if 5≤j95 q i then 2*E else 0:=by
  by_cases hi:5≤j95 q i
  · have he:4≤q i:=by unfold j95 at hi;omega
    simpa only[R,hi,true_and,ite_true] using h i he
  · simp[R,hi]
 have hc:(ahS.μ+1)*(bad₄ ahS.μ A (j95 q) f Γ).card≤cnt (j95 q) 5*(2*E):=
  rWa Γ (j95 q) R hb
 have hd:=hc.trans (Nat.mul_le_mul_right _ (nr5 ..))
 simp only[ahS,agI] at hd ⊢
 omega
theorem scv:(10000+89000*(ahS.jet-1))*(ahS.s+ahS.w)+10000*3700 ≤
  10000*391970:=by decide
theorem agx(hg:a6B A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E)(hq:∀i,q i≤5)
  (hf:a6K f Γ P)(hm:sb2 A f Γ q E)
  (hl:5903≤cnt q 4)(hb:cnt q 4≤ht P-4*d₀)
  (ha:2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀))
  {D:ℕ}(hd:D≤500*E):
  D+Γ.card≤391972*E:=by
 let Δ:=Γ.filter fun z=> ¬ahS.μ<lost₄ A (f z) (label z) (j95 q)
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hs:(bad₄ ahS.μ A (j95 q) f Γ).card+Δ.card=Γ.card:=
  card_filter_add_card_filter_not _
 have hm':=budget ahS sbB sbA sby sbz hq hl
  (nr5 ..) hE he (rWp hu) ha hb
 have hδ:D+(bad₄ ahS.μ A (j95 q) f Γ).card≤3700*E:=
  (Nat.add_le_add hd (discard hm)).trans (by omega)
 rw[←hs,←add_assoc]
 have hr:=rate (R:=Δ.card) hE sbB.2.2.2.2.2.1 scv hδ
 refine hr ((hg.mono hΔ).aL8 hi hu hv hh (fun z hz=>hf z (hΔ hz)) he
  (p:=ahS.aXv (j95 q)) ⟨sbB.1,sbB.2.2.1⟩ sbB.2.2.2.2.2.1 ?_ hm')
 intro z hz
 have hl':lost₄ A (f z) (label z) (j95 q)≤ahS.μ:=le_of_not_gt (mem_filter.mp hz).2
 have hc:=rWn (hg.akt z (hΔ hz)) hl' ahS.B ahS.w ahS.m ahS.u
 rw[sbi] at hc
 exact hc
end
/- QuartzAxisForcedLimit -/
section
def sb1(A:I→Frame)(f:K→ Polynomial L)(Γ:Finset K)(q:I→ℕ)(E:ℕ):=
 ∀Δ:Finset K,Δ⊆Γ→Γ.card≤Δ.card+500*E →
  ∃i,4≤q i∧2*E<(Δ.filter fun z=> ¬(A i).hit (f z) (label z)).card
theorem scs(hg:a6B A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E)(hq:∀i,q i≤5)(hf:a6K f Γ P)
  (hl:5903≤cnt q 4)(hb:cnt q 4≤ht P-4*d₀)
  (hz:∃(z:L)(W:Root P z),W.I₀≠0):
  Γ.card≤391972*E ∨
   2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀)∧sb1 A f Γ q E:=by
 obtain⟨z,W,hz⟩:=hz
 have ha:=W.sbP hh hg.injective hu hv.le hz
 by_cases hc:Γ.card≤391972*E
 · exact Or.inl hc
 refine Or.inr ⟨ha,?_⟩
 intro Δ hΔ hs
 by_contra! hm
 have hh':=agx (hg.mono hΔ) hh hi hu hv he hE hq (fun z hz=>hf z (hΔ hz))
  hm hl hb ha (D:=Γ.card-Δ.card) (by omega)
 omega
theorem scg{a b k x:ℕ}(hk:k≤b)(hb:b≤x)
  (ht:204717*1476+2052*min x 268700<a*1476+b*1452+k*1428)
  (hf:3*a+b+4*k≤4*d₀+5*x):
  32000<x:=by
 unfold d₀ at *
 omega
end
end sba
/- QuartzAxisDifference -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
theorem difference{u T:Polynomial L}{n:ℕ}
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hd:T^(n+1)∣W.aQI u):
  T^n∣W.I₀*W.acz-6*W.Q^4*sample u z (ntX P) -
   6*W.Q^4*sample u z P:=by
 have hq:T^n∣W.I₀-W.Q^2*(6*sample u z (slope P)):=by
  rw[W.asT hu hv u,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _)
 have he:sample u z (ntX P)=u.derivative*sample u z (slope P)-sample u z P:=by
  rw[ntX,map_sub,map_mul,show sample u z nrO=_ from nst u u.derivative z]
 rw[he]
 have hvel:=dvd_mul_of_dvd_right (W.sbc hd) W.I₀
 have hm:=dvd_mul_of_dvd_right hq (W.Q^2*u.derivative)
 convert dvd_add hvel hm using 1
 ring
theorem residue{u T:Polynomial L}{n:ℕ}
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hd:T^(n+1)∣W.aQI u):
  T^n∣W.flow-6*(W.R*W.Q)^4*sample u z P:=by
 have he:=W.residual hu hv ((ntj Dp P).trans
  ((nqx _).trans hu)) (bnK hv) u
 have h₁:=dvd_mul_of_dvd_right ((dvd_mul_of_dvd_right
  ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _).trans he) 6
 have h₂:=dvd_mul_of_dvd_right (W.difference hu hv hd) (W.R^4)
 unfold flow
 convert dvd_add h₁ h₂ using 1
 ring
theorem sch{α:L}(hq:W.Q.eval α≠0)(n:ℕ):
  ∃u,(Polynomial.X-Polynomial.C α)^n∣W.aQI u:=by
 let T:=Polynomial.X-Polynomial.C α
 have hc:IsCoprime T W.Q:=(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>hq (Polynomial.dvd_iff_isRoot.mp hd)
 have hh:IsCoprime (T^n) W.Q:=hc.pow_left
 obtain⟨a,b,hb⟩:=hh
 refine⟨-b*W.N,a*W.N,?_⟩
 unfold aQI
 linear_combination -W.N*hb
theorem dSN{α:L}(hq:W.Q.eval α≠0)(hu:a7P P≤4)
  (hv:degreeOf 1 P≤1)(hf:W.flow=0)(n:ℕ):
  ∃u,(Polynomial.X-Polynomial.C α)^n∣W.aQI u ∧
   (Polynomial.X-Polynomial.C α)^n∣sample u z P:=by
 let T:=Polynomial.X-Polynomial.C α
 let D:=6*(W.R*W.Q)^4
 have hd:D≠0:=mul_ne_zero sbK (pow_ne_zero _ (mul_ne_zero W.saZ W.saW))
 let m:=Polynomial.rootMultiplicity α D
 obtain⟨u,hu'⟩:=W.sch hq (m+n+1)
 refine⟨u,(pow_dvd_pow _ (show n≤ m+n+1 by omega)).trans hu',?_⟩
 by_cases hz:sample u z P=0
 · rw[hz]
   exact dvd_zero _
 have hc:=W.residue hu hv hu'
 rw[hf,zero_sub,dvd_neg] at hc
 have h:=(Polynomial.le_rootMultiplicity_iff (mul_ne_zero hd hz)).mpr hc
 rw[Polynomial.rootMultiplicity_mul (mul_ne_zero hd hz)] at h
 exact(Polynomial.le_rootMultiplicity_iff hz).mp (Nat.le_of_add_le_add_left h)
end Root
end
/- QuartzAxisBlend -/
section
section
variable{R:Type} [CommRing R]
def aax(n q x₀ x₁ x₂ x₃ x₄:R):=
 (n-q)*(n-2*q)*(n-3*q)*(n-4*q)*x₀ -
 4*n*(n-2*q)*(n-3*q)*(n-4*q)*x₁ +
 6*n*(n-q)*(n-3*q)*(n-4*q)*x₂ -
 4*n*(n-q)*(n-2*q)*(n-4*q)*x₃ +
 n*(n-q)*(n-2*q)*(n-3*q)*x₄
theorem sb6(n q a:R){i:ℕ}(hi:i≤4):
  aax n q (a*0^i) (a*1^i) (a*2^i) (a*3^i) (a*4^i) =
   24*a*n^i*q^(4-i):=by
 unfold aax
 interval_cases i<;>norm_num<;>ring
theorem sb4(n q c b k:R):
  let f:=fun t=>(t-c)^3*(k-b*(t-c))
  aax n q (f 0) (f 1) (f 2) (f 3) (f 4) =
   24*(n-c*q)^3*(k*q-b*(n-c*q)):=by
 dsimp[aax]
 ring
theorem sb5{S:Type} [CommRing S](φ:R →+* S)(n q x₀ x₁ x₂ x₃ x₄:R):
  φ (aax n q x₀ x₁ x₂ x₃ x₄)=aax (φ n) (φ q)
   (φ x₀) (φ x₁) (φ x₂) (φ x₃) (φ x₄):=by simp only[aax,map_sub,map_add,map_mul,map_ofNat]
end
theorem sb7(n q r a:Polynomial L){i:ℕ}(hi:i≤4):
  24*(a*(r*n)^i*(r*q)^(4-i)) =
   r^4*aax n q (a*0^i) (a*1^i) (a*2^i) (a*3^i) (a*4^i):=by
 rw[sb6 n q a hi,mul_pow,mul_pow]
 have h:r^4=r^i*r^(4-i):=by rw[←pow_add,Nat.add_sub_of_le hi]
 rw[h]
 ring
end
/- QuartzAxisBlendErase -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
theorem sb3{Q:Panel}(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0):
  24*sample 0 z (erase P Q)=W.R^4 *
   aax (-W.N) W.Q (insert 0 0 z Q) (insert 1 0 z Q) (insert 2 0 z Q)
    (insert 3 0 z Q) (insert 4 0 z Q):=by
 conv_rhs=>rw[Q.as_sum]
 unfold erase Map2.lift
 simp only[map_sum,aax,mul_sum,←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp hu _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
 have hh:sample 0 z (lL3 P)=W.R*(-W.N):=by
  rw[lL3,map_sub,map_mul,sample,nss,zero_mul,zero_sub,mul_neg,W.low]
  rfl
 have he (u:Polynomial L):
   insert u 0 z (monomial d (Q.coeff d)) =
    (Polynomial.C (Q.coeff d)*Polynomial.X^(d 2)*Polynomial.C z^(d 3))*u^(d 0):=by
  rw[nsw,hz,pow_zero]
  ring
 rw[saN P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,←W.aGe]
 simp only[he]
 have ht:sample 0 z (MvPolynomial.C (Q.coeff d))=_:=nsr 0 (Polynomial.derivative 0) z (Q.coeff d)
 have hu':sample 0 z a9b=Polynomial.X:=a7O ..
 have hv':sample 0 z nrS=Polynomial.C z:=nsu ..
 rw[ht,hu',hv']
 refine Eq.trans ?_ (sb7 (-W.N) W.Q W.R
  (Polynomial.C (Q.coeff d)*Polynomial.X^(d 2)*Polynomial.C z^(d 3)) hx)
 ring
def read(W:Root P z)(Q:Panel):=
 aax (-W.N) W.Q (insert 0 0 z Q) (insert 1 0 z Q) (insert 2 0 z Q)
  (insert 3 0 z Q) (insert 4 0 z Q)
theorem scu(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hf:W.flow=0):
  24*(W.I₀*W.acz)=6*W.read (ntX P):=by
 have he:=W.sb3
  ((ntj (by decide:(0:Fin 4)≠1) P).trans ((nqx _).trans hu)) (bnK hv)
 change _=W.R^4*W.read _ at he
 apply mul_left_cancel₀ (pow_ne_zero 4 W.saZ)
 unfold flow at hf
 linear_combination 24*hf+6*he
end Root
end
section
open r7n
namespace r7o
variable{P:Panel}{z:L}{A:Frame}
/- QuartzAxisFlank -/
section
structure dcu(P:Panel):Prop where
 jet:a7P P≤4
 slope:degreeOf 1 P≤1
 ajR:∃d∈P.support,d 2=0
 order:a9b^4∣scale P
theorem ready(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (ht:a9b^4∣A.shift P):dcu (A.move P):=by
 rw[A.a8O] at ht
 exact⟨(A.a8h P).trans hu,(A.a8k P).trans hv.le,A.boundary hi hv,ht⟩
def line(P:Panel):=face P 2 1 1
def top(P:Panel):=face P 4 0 0
def aNz(P:Panel):=face P 3 1 1
theorem dcu.nonempty(h:dcu P):line P≠0∨top P≠0:=by
 obtain⟨d,hd,hx⟩:=h.ajR
 have h₀:=nqS.mp h.jet _ hd
 have h₁:=degreeOf_le_iff.mp h.slope _ hd
 have ht:=nrv (n:=3) h.slope h.order hd
 have hv:d 1=0:=by
  by_contra! hn
  have he:d 1=1:=by omega
  have hb:d 0=3:=by omega
  exact dfp hd (by rw[hb,he,hx];exact r9I (i:=3) h.slope h.order)
 have hne:=dfp hd
 rw[hv,hx] at hne
 rcases show d 0=3∨d 0=4 by omega with he|he
 · left
   rw[he,r9q (i:=2) (k:=0) h.slope h.order,neg_ne_zero] at hne
   exact hne
 · rw[he] at hne
   exact Or.inr hne
def lower(P:Panel)(z:L)(u:Polynomial L):=
 u^3*(Polynomial.C ((top P).eval z)*u-Polynomial.C ((line P).eval z))
def small(P:Panel)(z:L)(u:Polynomial L):=
 Polynomial.C ((face P 2 0 1).eval z)*u^2 +
 Polynomial.C ((face P 3 0 1).eval z)*u^3 +
 Polynomial.C ((face P 4 0 1).eval z)*u^4
def aOe(P:Panel)(z:L)(u:Polynomial L):=
 u^2*(Polynomial.C ((line P).eval z)+Polynomial.C ((aNz P).eval z)*u)
theorem dcu.sce(h:dcu P)(u v:Polynomial L)(z:L):
  insert u v z (r9A P 2) =
   lower P z u+Polynomial.X*(small P z u+aOe P z u*v):=by
 have h000:face P 0 0 0=0:=sav (r:=3) h.slope h.order Dp
 have h001:face P 0 0 1=0:=sav (r:=3) h.slope h.order Dp
 have h010:face P 0 1 0=0:=sav (r:=3) h.slope h.order Dp
 have h011:face P 0 1 1=0:=sav (r:=3) h.slope h.order Dp
 have h100:face P 1 0 0=0:=sav (r:=3) h.slope h.order Dp
 have h101:face P 1 0 1=0:=sav (r:=3) h.slope h.order Dp
 have h110:face P 1 1 0=0:=sav (r:=3) h.slope h.order Dp
 have h111:face P 1 1 1=0:=sav (r:=3) h.slope h.order Dp
 have h200:face P 2 0 0=0:=sav (r:=3) h.slope h.order Dp
 have h210:face P 2 1 0=0:=sav (r:=3) h.slope h.order Dp
 have h310:face P 3 1 0=0:=r9I (i:=3) h.slope h.order
 have h41 (i:ℕ):face P 4 1 i=0:=by
  refine r9z fun d hd h₀ h₁ _=> ?_
  have ht:=nqS.mp h.jet d hd
  omega
 have h300:=r9q (i:=2) (k:=0) h.slope h.order
 rw[r9C]
 simp only[sum_range_succ,range_zero,sum_empty,h000,h001,h010,h011,h100,h101,h110,h111,
  h200,h210,h310,h41,h300,Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,
  zero_mul,add_zero,zero_add,Polynomial.eval_neg,map_neg]
 unfold lower top small aOe line aNz
 ring
theorem dcu.form(h:dcu P):
  ∃Q:Panel, ∀(u v:Polynomial L) (z:L),insert u v z P =
   lower P z u+Polynomial.X*(small P z u+aOe P z u*v) +
   Polynomial.X^2*insert u v z Q:=by
 obtain⟨Q,hQ⟩:=truncate h.jet h.slope 2
 refine⟨Q,fun u v z=> ?_⟩
 have he:=congrArg (insert u v z) hQ
 rw[map_sub,h.sce,map_mul,map_pow,a7O] at he
 rw[sub_eq_iff_eq_add'.mp he]
end
/- QuartzAxisFlankRead -/
section
open Germ avX
theorem dcu.value(h:dcu P)(u v:Polynomial L)(z:L):
  (insert u v z P).eval 0 =
   (u.eval 0)^3*((top P).eval z*u.eval 0-(line P).eval z):=by
 obtain⟨Q,hQ⟩:=h.form
 rw[hQ]
 simp[lower]
theorem r7v(A:Frame)(u:Polynomial L)(z:L):
  (delta A u z).eval 0=u.eval A.α-A.c z:=by
 rw[delta,Polynomial.eval_sub,ns3,Polynomial.eval_C]
theorem value(h:dcu (A.move P))(u:Polynomial L)(z:L):
  (sample u z P).eval A.α =
   (u.eval A.α-A.c z)^3*((top (A.move P)).eval z*(u.eval A.α-A.c z) -
    (line (A.move P)).eval z):=by
 rw[←ns3,←aCr,sample,h.value,r7v]
theorem sco(h:dcu (A.move P))(u z:L):
  (insert (Polynomial.C u) 0 z (ntX P)).eval A.α =
   (u-A.c z)^3*((line (A.move P)).eval z-(top (A.move P)).eval z*(u-A.c z)):=by
 have hv:=value h (Polynomial.C u) z
 rw[sample,Polynomial.derivative_C,Polynomial.eval_C] at hv
 rw[ntX,map_sub,map_mul,nst,zero_mul,zero_sub,Polynomial.eval_neg,hv]
 ring
theorem r7N(h:dcu (A.move P)){u:Polynomial L}
  (hs:sample u z P=0)(hm:¬A.hit u z):
  (top (A.move P)).eval z*(u.eval A.α-A.c z)=(line (A.move P)).eval z:=by
 have hh:=value h u z
 rw[hs,Polynomial.eval_zero,eq_comm] at hh
 exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hm)))
theorem scf(h:dcu P)(u v:Polynomial L)(z:L):
  (insert u v z P).coeff 1 =
   (lower P z u).coeff 1+(small P z u).eval 0 +
    (u.eval 0)^2*((line P).eval z+(aNz P).eval z*u.eval 0)*v.eval 0:=by
 obtain⟨Q,hQ⟩:=h.form
 rw[hQ,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_X_mul,
  Polynomial.coeff_X_pow_mul',Polynomial.coeff_zero_eq_eval_zero]
 simp[aOe,add_assoc]
end
end r7o
end
/- QuartzAxisFlankBias -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
open r7o
theorem aIP{A:Frame}(h:dcu (A.move P)):
  (W.read (ntX P)).eval A.α =
   24*(-W.N.eval A.α-A.c z*W.Q.eval A.α)^3*
    ((r7o.line (A.move P)).eval z*W.Q.eval A.α -
    (top (A.move P)).eval z*(-W.N.eval A.α-A.c z*W.Q.eval A.α)):=by
 change Polynomial.evalRingHom A.α _=_
 rw[read,sb5]
 simp only[Polynomial.coe_evalRingHom,Polynomial.eval_neg]
 have ht (u:L):=sco h u z
 have h₀:=ht 0
 have h₁:=ht 1
 have h₂:=ht 2
 have h₃:=ht 3
 have h₄:=ht 4
 rw[map_zero] at h₀
 rw[map_one] at h₁
 rw[map_ofNat] at h₂ h₃ h₄
 rw[h₀,h₁,h₂,h₃,h₄]
 exact sb4 _ _ _ _ _
theorem nkf{A:Frame}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^4∣A.shift P)(h:dcu (A.move P))(hf:W.flow=0):
  W.amg A∨(r7o.line (A.move P)).eval z*W.Q.eval A.α =
   (top (A.move P)).eval z*(-W.N.eval A.α-A.c z*W.Q.eval A.α):=by
 have h₀:W.I₀.eval A.α=0:=Polynomial.dvd_iff_isRoot.mp (W.vertical A hu hv ht)
 have he:=congrArg (Polynomial.eval A.α) (W.scu hu hv hf)
 have h₆:(6:L)≠0:=by
  change ((6:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 have h₂₄:(24:L)≠0:=by
  change ((24:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 rw[Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,h₀,zero_mul,mul_zero,
  ←show Polynomial.C (6:L)=6 from map_ofNat _ _,Polynomial.eval_C,W.aIP h,eq_comm] at he
 by_cases hg:W.amg A
 · exact Or.inl hg
 have hn: -W.N.eval A.α-A.c z*W.Q.eval A.α≠0:=by
  unfold amg aQI at hg
  rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,mul_comm] at hg
  rw[←neg_add']
  exact neg_ne_zero.mpr hg
 exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h₆)).resolve_left
  (mul_ne_zero h₂₄ (pow_ne_zero _ hn))))
end Root
end
section
open r7n
namespace r7o
variable{P:Panel}{z:L}{A:Frame}
/- QuartzAxisFlankSlope -/
section
open Germ avX
theorem scx(hv:degreeOf 1 P≤1)(u:Polynomial L)(z:L):
  sample u z (slope P)=insert u 1 z P-insert u 0 z P:=by
 rw[P.as_sum,slope,map_sum,map_sum,map_sum,map_sum,←sum_sub_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h:=degreeOf_le_iff.mp hv d hd
 rw[pderiv_monomial,sample,nsw,nsw,nsw]
 rcases show d 1=0∨d 1=1 by omega with he|he<;>simp[he]
theorem scy(h:dcu (A.move P))(u:Polynomial L)(z:L):
  (sample u z (slope P)).derivative.eval A.α =
   (u.eval A.α-A.c z)^2*((line (A.move P)).eval z +
    (aNz (A.move P)).eval z*(u.eval A.α-A.c z)):=by
 rw[←ns3,Polynomial.taylor_derivative,←aCr,←sai,Rigid.deriv₁,
  scx h.slope,Polynomial.coeff_sub,scf h,scf h,
  Polynomial.eval_one,Polynomial.eval_zero,r7v]
 ring
theorem scB(W:Root P z)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (u:Polynomial L):
  sample u z (tip P)=sample (u+1) z (slope P)+sample (u-1) z (slope P) -
   2*sample u z (slope P):=by
 apply mul_left_cancel₀ Root.sbK
 rw[W.line hu hv]
 unfold Root.aQI
 linear_combination -(W.saF hu hv (u+1))-(W.saF hu hv (u-1)) +
  2*(W.saF hu hv u)
theorem scC(W:Root P z)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (h:dcu (A.move P))(u:Polynomial L):
  (sample u z (tip P)).derivative.eval A.α =
   2*(line (A.move P)).eval z+6*(aNz (A.move P)).eval z*(u.eval A.α-A.c z):=by
 rw[scB W hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
  Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
  scy h,scy h,scy h,
  Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one]
 ring
theorem lEi(W:Root P z)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^4∣A.shift P)(h:dcu (A.move P))
  {u:Polynomial L}(he:(W.aQI u).eval A.α=0):
  (line (A.move P)).eval z+3*(aNz (A.move P)).eval z*(u.eval A.α-A.c z)=0:=by
 have hr:W.R.eval A.α=0:=Polynomial.dvd_iff_isRoot.mp (W.trace₄ A hu hv ht)
 have hh:=scC W hu hv h u
 rw[W.line hu hv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_mul,hr,he,mul_zero,zero_mul,add_zero] at hh
 apply mul_left_cancel₀ Rigid.r9t
 linear_combination -hh
end
/- QuartzAxisFlankMiss -/
section
theorem r7J(W:Root P z)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^4∣A.shift P)(h:dcu (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hs:sample u z P=0)(hm:¬ A.hit u z)
  (hn:(line (A.move P)).eval z≠0):
  (W.aQI u).eval A.α=0∧W.Q.eval A.α≠0:=by
 have hl:=r7N h hs hm
 have hne:=left_ne_zero_of_mul (hl.trans_ne hn)
 rcases W.nkf hu hv ht h hf with he|he
 · have hh:=lEi W hu hv ht h (u:=Polynomial.C (A.c z)) he
   rw[Polynomial.eval_C,sub_self,mul_zero,add_zero] at hh
   exact(hn hh).elim
 have ha:(W.aQI u).eval A.α=0:=by
  apply mul_left_cancel₀ hne
  rw[Root.aQI,Polynomial.eval_add,Polynomial.eval_mul]
  linear_combination he+W.Q.eval A.α*hl
 refine⟨ha,?_⟩
 intro hz
 rw[Root.aQI,Polynomial.eval_add,Polynomial.eval_mul,hz,zero_mul,add_zero] at ha
 exact Polynomial.not_isUnit_X_sub_C _ (W.primitive
  (Polynomial.dvd_iff_isRoot.mpr hz) (Polynomial.dvd_iff_isRoot.mpr ha))
theorem scn(h:dcu (A.move P)){u:Polynomial L}
  (hs:sample u z P=0)(hm:¬ A.hit u z)
  (hn:(line (A.move P)).eval z≠0)
  (hl:(line (A.move P)).eval z+3*(aNz (A.move P)).eval z*(u.eval A.α-A.c z)=0):
  (top (A.move P)).eval z= -(3*(aNz (A.move P)).eval z):=by
 have h₁:=r7N h hs hm
 have h₂:=right_ne_zero_of_mul (h₁.trans_ne hn)
 apply mul_right_cancel₀ h₂
 linear_combination h₁+hl
end
section
variable{u v d:Polynomial L}{n:ℕ}
/- QuartzAxisFlankDiff -/
section
theorem scA{a b c e:Polynomial L}(h₁:d∣a-b)(h₂:d∣c-e):
  d∣a*c-b*e:=by
 rw[show a*c-b*e=(a-b)*c+b*(c-e) by ring]
 exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
theorem scw(hu:d∣u-v)(hv:d∣u.derivative-v.derivative)
  (Q:Panel)(z:L):
  d∣sample u z Q-sample v z Q:=by
 induction Q using MvPolynomial.induction_on with
 | C a=>rw[sample,sample,nsr,nsr,sub_self];exact dvd_zero _
 | add P Q hP hQ=>
  rw[map_add,map_add,add_sub_add_comm]
  exact dvd_add hP hQ
 | mul_X P i hP=>
  rw[map_mul,map_mul]
  apply scA hP
  fin_cases i
  · change d∣sample u z nrN-sample v z nrN
    rw[sample,sample,nss,nss]
    exact hu
  · change d∣sample u z nrO-sample v z nrO
    rw[sample,sample,nst,nst]
    exact hv
  · change d∣sample u z a9b-sample v z a9b
    rw[sample,sample,a7O,a7O,sub_self]
    exact dvd_zero _
  · change d∣sample u z nrS-sample v z nrS
    rw[sample,sample,nsu,nsu,sub_self]
    exact dvd_zero _
theorem small_congr(hu:d∣u-v)(P:Panel)(z:L):
  d∣small P z u-small P z v:=by
 unfold small
 rw[add_sub_add_comm,add_sub_add_comm]
 have hp (a:Polynomial L) (i:ℕ):d∣a*u^i-a*v^i:=by
  rw[←mul_sub]
  exact dvd_mul_of_dvd_right (hu.trans (sub_dvd_pow_sub_pow ..)) _
 exact dvd_add (dvd_add (hp ..) (hp ..)) (hp ..)
theorem sct(hu:d∣u-v)(P:Panel)(z:L):
  d∣aOe P z u-aOe P z v:=by
 unfold aOe
 apply scA (hu.trans (sub_dvd_pow_sub_pow ..))
 rw[add_sub_add_left_eq_sub,←mul_sub]
 exact dvd_mul_of_dvd_right hu _
def difference(P:Panel)(z:L)(u v:Polynomial L):=
 u^3*Polynomial.C ((top P).eval z) +
  (u^2+u*v+v^2)*(Polynomial.C ((top P).eval z)*v-Polynomial.C ((line P).eval z))
theorem scj(P:Panel)(z:L)(u v:Polynomial L):
  lower P z u-lower P z v=(u-v)*difference P z u v:=by
 unfold lower difference
 ring
def leading(n:ℕ)(d:Polynomial L):=
 Polynomial.C ((n:L)+1)*d+Polynomial.X*d.derivative
theorem scd(hu:u-v=Polynomial.X^(n+1)*d):
  u.derivative-v.derivative=Polynomial.X^n*leading n d:=by
 rw[←Polynomial.derivative_sub,hu,Polynomial.derivative_mul,
  Polynomial.derivative_pow_succ,Polynomial.derivative_X,pow_succ]
 unfold leading
 ring
end
/- QuartzAxisFlankOrder -/
section
theorem principal(h:dcu P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P):
  Polynomial.X∣d*difference P z u v+aOe P z u*leading n d:=by
 obtain⟨Q,hQ⟩:=h.form
 have hd:Polynomial.X^(n+1)∣u-v:=⟨d,hu⟩
 have hh:=scd hu
 have hd':Polynomial.X^n∣u.derivative-v.derivative:=⟨_,hh⟩
 have hh':=scw ((pow_dvd_pow _ (Nat.le_succ _)).trans hd) hd' Q z
 have h₁:Polynomial.X^(n+1+1)∣Polynomial.X *
   ((small P z u-small P z v)+(aOe P z u-aOe P z v)*v.derivative):=by
  rw[pow_succ']
  exact mul_dvd_mul dvd_rfl (dvd_add (small_congr hd ..)
   (dvd_mul_of_dvd_left (sct hd ..) _))
 have h₂:Polynomial.X^(n+1+1)∣Polynomial.X^2*(sample u z Q-sample v z Q):=by
  rw[show n+1+1=2+n by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hh'
 have h₃:=dvd_sub (dvd_sub (dvd_sub hs ht) h₁) h₂
 have he:(sample u z P-sample v z P -
   Polynomial.X*((small P z u-small P z v)+(aOe P z u-aOe P z v)*v.derivative)) -
   Polynomial.X^2*(sample u z Q-sample v z Q) =
   Polynomial.X^(n+1)*(d*difference P z u v+aOe P z u*leading n d):=by
  simp only[sample]
  rw[hQ u u.derivative,hQ v v.derivative]
  rw[pow_succ]
  linear_combination scj P z u v+difference P z u v*hu +
   Polynomial.X*aOe P z u*hh
 rw[he,pow_succ _ (n+1)] at h₃
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp h₃
end
/- QuartzAxisFlankSolve -/
section
theorem scp(h:dcu P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P)
  (hy:u.eval 0≠0)(hd:d.eval 0≠0)
  (hl:(top P).eval z*u.eval 0=(line P).eval z):
  u.eval 0*(top P).eval z+((line P).eval z+(aNz P).eval z*u.eval 0)*
   ((n:L)+1)=0:=by
 have he:u.eval 0=v.eval 0:=by
  have ht:=congrArg (Polynomial.eval 0) hu
  apply sub_eq_zero.mp
  simpa using ht
 have hh:=Polynomial.X_dvd_iff.mp (principal h hu hs ht)
 rw[Polynomial.coeff_zero_eq_eval_zero] at hh
 simp only[difference,aOe,leading,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,←he,
  hl,sub_self,mul_zero,zero_mul,add_zero] at hh
 apply mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero 2 hy))
 linear_combination hh
theorem conflict(h:dcu P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P)
  (hy:u.eval 0≠0)(hd:d.eval 0≠0)
  (hl:(top P).eval z*u.eval 0=(line P).eval z)
  (ha:(line P).eval z+3*(aNz P).eval z*u.eval 0=0)
  (hn:(line P).eval z≠0)(hp:2*n+5<K1.p):False:=by
 have he:=scp h hu hs ht hy hd hl
 have hc:((2*n+5:ℕ):L)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hp
 apply mul_ne_zero hc hn
 push_cast
 linear_combination 3*he-3*hl-((n:L)+1)*ha
end
end
end r7o
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
open r7o Germ avX
/- QuartzAxisOrderCompare -/
section
theorem scz{u:Polynomial L}(hu:u.natDegree≤d₀)
  (hn:W.aQI u≠0)(α:L):
  Polynomial.rootMultiplicity α (W.aQI u)≤d₀+(ht P-4*d₀):=by
 have hh:=Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd _ α) hn
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hh
 have hq:=W.ayR
 have hd:=W.saH
 exact hh.trans (Polynomial.natDegree_add_le_of_degree_le (by omega)
  (Polynomial.natDegree_mul_le.trans (by omega)))
theorem translate{u:Polynomial L}{α:L}{n:ℕ}
  (hd:(Polynomial.X-Polynomial.C α)^n∣u):
  Polynomial.X^n∣Polynomial.taylor α u:=by
 obtain⟨v,rfl⟩:=hd
 rw[Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C]
 exact dvd_mul_right ..
theorem compare{A:Frame}{u v:Polynomial L}{n:ℕ}
  (hq:W.Q.eval A.α≠0)(hn:W.aQI u≠0)
  (hh:Polynomial.rootMultiplicity A.α (W.aQI u)=n)
  (hv:(Polynomial.X-Polynomial.C A.α)^(n+1)∣W.aQI v):
  ∃d:Polynomial L,delta A u z-delta A v z=Polynomial.X^n*d∧d.eval 0≠0:=by
 let T:=Polynomial.X-Polynomial.C A.α
 have hu:T^n∣W.aQI u:=(Polynomial.le_rootMultiplicity_iff hn).mp hh.ge
 have hm:W.aQI u-W.aQI v=W.Q*(u-v):=by
  unfold aQI
  ring
 have he:delta A u z-delta A v z=Polynomial.taylor A.α (u-v):=by
  rw[delta,delta,sub_sub_sub_cancel_right,map_sub]
 have hc:IsCoprime T W.Q:=(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>hq (Polynomial.dvd_iff_isRoot.mp hd)
 have hd:=dvd_sub hu ((pow_dvd_pow _ (Nat.le_succ _)).trans hv)
 rw[hm] at hd
 obtain⟨d,hd⟩:=translate (hc.pow_left.dvd_of_dvd_mul_left hd)
 refine⟨d,he.trans hd,?_⟩
 intro hz
 have hj:Polynomial.X∣d:=Polynomial.X_dvd_iff.mpr
  (by rw[Polynomial.coeff_zero_eq_eval_zero];exact hz)
 have h₁:T^(n+1)∣u-v:=by
  apply a8E
  rw[hd,pow_succ]
  exact mul_dvd_mul dvd_rfl hj
 have h₂:T^(n+1)∣W.aQI u:=by
  apply(dvd_sub_left hv).mp
  rw[hm]
  exact dvd_mul_of_dvd_right h₁ _
 have h₃:=(Polynomial.le_rootMultiplicity_iff hn).mpr h₂
 omega
end
/- QuartzAxisUnique -/
section
theorem unique{A:Frame}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hx:ht P-4*d₀≤305835)
  (ht:a9b^4∣A.shift P)(h:dcu (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hd:u.natDegree≤d₀)(hs:sample u z P=0)
  (hm:¬ A.hit u z)(hn:(r7o.line (A.move P)).eval z≠0):
  W.aQI u=0:=by
 obtain⟨hc,hq⟩:=r7J W hu hv ht h hf hs hm hn
 have ha:=lEi W hu hv ht h hc
 have hl:=r7N h hs hm
 by_contra he
 have hh:1≤Polynomial.rootMultiplicity A.α (W.aQI u):=by
  rw[Polynomial.le_rootMultiplicity_iff he,pow_one]
  exact Polynomial.dvd_iff_isRoot.mpr hc
 obtain⟨n,hn'⟩:∃n,Polynomial.rootMultiplicity A.α (W.aQI u)=n+1:=
  ⟨Polynomial.rootMultiplicity A.α (W.aQI u)-1,by omega⟩
 obtain⟨v,hv',ht'⟩:=W.dSN hq hu hv hf (n+1+1)
 obtain⟨d,hδ,hd'⟩:=W.compare (A:=A) hq he hn' hv'
 refine conflict h hδ ?_ ?_ ?_ hd' ?_ ?_ hn ?_
 · rw[aCr,hs,map_zero]
   exact dvd_zero _
 · rw[aCr]
   exact translate ht'
 · rw[r7v]
   exact sub_ne_zero.mpr hm
 · rw[r7v]
   exact hl
 · rw[r7v]
   exact ha
 · have hn'':=W.scz hd he A.α
   change _<2130706433
   unfold d₀ at *
   omega
theorem auP{A:Frame}(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hx:ht P-4*d₀≤305835)(ht:a9b^4∣A.shift P)
  (h:dcu (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hd:u.natDegree≤d₀)(hs:sample u z P=0)
  (hm:¬ A.hit u z)(hn:(r7o.line (A.move P)).eval z≠0):
  sample u z (tip P)=0:=by
 rw[W.line hu hv,W.unique hu hv hx ht h hf hd hs hm hn,mul_zero]
end
end Root
namespace sba
open Plate
variable{A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
/- QuartzAxisFrequent -/
section
theorem aaS(hg:a6B A f Γ)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E):
  ∃Δ⊆Γ,Γ.card≤Δ.card+500*E ∧
   ∀z∈Δ,sample 0 (label z) (crown P)≠0∧sample (f z) (label z) (tip P)≠0:=by
 let Q:=crown P*tip P
 let Δ:=Γ.filter fun z=> ¬ sample (f z) (label z) Q=0
 let Ω:=Γ.filter fun z=>sample (f z) (label z) Q=0
 have hs:Ω⊆Γ:=filter_subset ..
 have hsize:Ω.card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 have ht:tip P≠0:=fun hz=>rWg hb (by rw[crown,hz,map_zero])
 have h₀:degreeOf 0 Q≤2:=by
  refine(degreeOf_mul_le ..).trans ?_
  have hh:=(nqx _).trans (rWe hu).le
  have h₁:=sbR hu hb
  omega
 have h₁:degreeOf 1 Q=0:=by
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_mul_le ..).trans ?_
  have hh:=(a7h _).trans (rWe hu).le
  rw[rWs hv]
  omega
 have h₂:degreeOf 3 Q≤2*E:=by
  have hh:=saE P
  have hn:degreeOf 3 (tip P)≤E:=(degreeOf_pderiv_le ..).trans
   ((degreeOf_pderiv_le ..).trans ((nud P).trans he))
  exact(degreeOf_mul_le ..).trans (by omega)
 have hc:=hg.values hs (mul_ne_zero (rWg hb) ht) h₁ h₀ h₂
  Dp Dp (fun _ h=>(mem_filter.mp h).2)
 refine⟨Δ,filter_subset ..,by omega,?_⟩
 intro z hz
 have ha:=(mem_filter.mp hz).2
 change sample (f z) (label z) (crown P*tip P)≠0 at ha
 rw[map_mul,nsT (rWe hu) (f z) 0] at ha
 exact⟨left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
open r7o
theorem sci{Δ:Finset K}(P:Panel)(hu:a7P P≤4)
  (he:degreeOf 3 P+4≤E)(hf:a6K f Δ P)
  (i:I)(h:dcu ((A i).move P))
  (hh:2*E<(Δ.filter fun z=> ¬(A i).hit (f z) (label z)).card):
  ∃z∈Δ, ¬(A i).hit (f z) (label z) ∧
   (r7o.line ((A i).move P)).eval (label z)≠0:=by
 by_contra! hn
 have hd:=((A i).a8j P).trans ((Nat.add_le_add_left hu _).trans he)
 have hl (Q:Polynomial L) (hne:Q≠0) (hq:Q.natDegree≤degreeOf 3 ((A i).move P))
   (hz:∀z∈Δ, ¬(A i).hit (f z) (label z)→Q.eval (label z)=0):False:=by
  refine hh.not_ge ((Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hne
   label.injective.injOn ?_).trans (hq.trans (hd.trans (by omega))))
  intro z hz'
  obtain⟨h₀,h₁⟩:=mem_filter.mp hz'
  exact hz z h₀ h₁
 rcases h.nonempty with hc|hc
 · exact hl _ hc (r7n.r7w ..) hn
 refine hl _ hc (r7n.r7w ..) ?_
 intro z hz hm
 have hh:=r7N h (hf z hz) hm
 rw[hn z hz hm] at hh
 exact(mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hm)
end
/- QuartzAxisActive -/
section
theorem active(hg:a6B A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hf:a6K f Γ P)
  (ht:d₀+3*(a6H.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hc:204717*1476+2052*min (a6H.ht P-4*d₀) 268700 <
   cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
  (hx:cnt q 4≤a6H.ht P-4*d₀)(hm:sb1 A f Γ q E):
  ∃(z:K) (_:z∈Γ) (W:Root P (label z)),
   W.I₀≠0∧W.flow≠0∧sample (f z) (label z) (tip P)≠0:=by
 obtain⟨Δ,hΔ,hsize,abw⟩:=aaS hg hu.le hv.le hb (show degreeOf 3 P≤E by omega) hE
 obtain⟨i,h₄,hm⟩:=hm Δ hΔ hsize
 have hlim:a6H.ht P-4*d₀≤305835:=by
  have ht₁:=nr5 q 3
  have ht₂:=nr5 q 4
  have ht₃:=nr5 q 5
  unfold agI d₀ at *
  omega
 have hd:=(pow_dvd_pow _ h₄).trans (hh.acv i)
 have hr:=r7o.ready hi hu.le hv hd
 obtain⟨z,hz,hmiss,hline⟩:=sci P hu.le he (fun z hz=>hf z (hΔ hz)) i hr hm
 obtain⟨hcrown,htip⟩:=abw z hz
 obtain⟨W⟩:=saV hcrown
 have hflow:W.flow≠0:=fun h0=>htip (W.auP hu.le hv.le hlim hd hr h0
  (hg.degree z (hΔ hz)) (hf z (hΔ hz)) hmiss hline)
 refine⟨z,hΔ hz,W,?_,hflow,htip⟩
 intro h0
 have hn:sample 0 (label z) (erase P (ntX P))≠0:=by
  intro hn
  exact hflow (by rw[Root.flow,h0,hn,zero_mul,mul_zero,mul_zero,sub_zero])
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 exact hc.not_ge (sbf hk hx ht (W.sbh hh hg.injective hu hv.le h0 hn))
theorem kCH(hg:a6B A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hf:a6K f Γ P)
  (hq:∀i,q i≤5)
  (ht:d₀+3*(a6H.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hc:204717*1476+2052*min (a6H.ht P-4*d₀) 268700 <
   cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
  (hl:5903≤cnt q 4)(hx:cnt q 4≤a6H.ht P-4*d₀)
  (hz:∃(z:L)(W:Root P z),W.I₀≠0):
  Γ.card≤391972*E ∨
   2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(a6H.ht P-4*d₀) ∧
   3*cnt q 3+cnt q 4+4*cnt q 5≤4*d₀+5*(a6H.ht P-4*d₀) ∧
   32000<a6H.ht P-4*d₀∧sb1 A f Γ q E:=by
 rcases scs hg hh hi hu hv (show degreeOf 3 P≤E by omega) hE hq hf hl hx hz
  with hp|⟨ha,hm⟩
 · exact Or.inl hp
 obtain⟨z,hz,W,hW,hf',_⟩:=active hg hh hi hu hv hb he hE hf ht hc hx hm
 have hs:=W.sbs hh hg.injective hu hv.le hf'
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 exact Or.inr ⟨ha,hs,scg hk hx hc hs,hm⟩
end
end sba
end ajz
section
open Module
namespace Congruence
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a:ℕ}
/- QuartzCongruence -/
section
def mask(f:ℕ→ Panel):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L (fun d=>f (d 0)*monomial d 1)
theorem scm(f:ℕ→ Panel)(d:Exp):
  mask f (monomial d 1)=f (d 0)*monomial d 1:=by
 simpa only[mask,coe_basisMonomials] using
  (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
   (fun d=>f (d 0)*monomial d 1) d
theorem r6R(f:ℕ→ Panel)(d:Exp)(a:L):
  mask f (monomial d a)=f (d 0)*monomial d a:=by
 have he:monomial d a=a•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,scm,mul_smul_comm]
theorem r6S(f:ℕ→ Panel)(P:Panel):
  mask f P= ∑d∈P.support,f (d 0)*monomial d (P.coeff d):=by
 conv_lhs=>rw[P.as_sum,map_sum]
 exact sum_congr rfl fun d _=>r6R ..
theorem scl(f:ℕ→ Panel)(hd:d 0=0)(a:L)(P:Panel):
  mask f (monomial d a*P)=monomial d a*mask f P:=by
 rw[P.as_sum,mul_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun e _=> ?_
 rw[monomial_mul_monomial,r6R,r6R,Finsupp.add_apply,hd,zero_add,mul_left_comm,monomial_mul_monomial]
theorem sck(f:ℕ→ Panel)(h:degreeOf 0 G=0)(P:Panel):
  mask f (G*P)=G*mask f P:=by
 rw[G.as_sum,sum_mul,map_sum,sum_mul]
 exact sum_congr rfl fun d hd=>scl f
  (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h.le)) _ _
def r6z(U:Panel):Panel →ₐ[L] Panel:=bind₁ ![U,nrO,a9b,nrS]
theorem r6B(U:Panel)(d:Exp)(a:L):
  r6z U (monomial d a)=MvPolynomial.C a *
   (U^(d 0)*nrO^(d 1)*a9b^(d 2)*nrS^(d 3)):=by
 exact subst_monomial ![U,nrO,a9b,nrS] d a
theorem r6A(U:Panel)(h:degreeOf 0 P=0):r6z U P=P:=by
 rw[P.as_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h.le)
 rw[r6B,nq7,h₀]
 ring
theorem sb9(h:degreeOf 0 R=0)(P:Panel):
  r6z (nrN-R) (r6z (nrN+R) P)=P:=by
 have hu:r6z (nrN-R) nrN=nrN-R:=bind₁_X_right ..
 have hv:r6z (nrN-R) nrO=nrO:=bind₁_X_right ..
 have hx:r6z (nrN-R) a9b=a9b:=bind₁_X_right ..
 have hz:r6z (nrN-R) nrS=nrS:=bind₁_X_right ..
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[r6B,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  map_add,r6A _ h,hu,hv,hx,hz,sub_add_cancel,nq7]
 have hc:r6z (nrN-R) (MvPolynomial.C (P.coeff d)) =
    MvPolynomial.C (P.coeff d):=bind₁_C_right ..
 rw[hc]
end
/- QuartzCongruencePad -/
section
def pad(F:Panel)(k:ℕ):=mask (fun i=>F^(k-i))
def inflate(F:Panel):=r6z (F*nrN)
theorem r6O(F:Panel)(d:Exp)(a:L):
  inflate F (monomial d a)=F^(d 0)*monomial d a:=by
 rw[inflate,r6B,nq7,mul_pow]
 ring
theorem r6V(F:Panel)(k:ℕ)(d:Exp)(a:L):
  pad F k (monomial d a)=F^(k-d 0)*monomial d a:=r6R ..
theorem r6K(h:degreeOf 0 F=0)(n:ℕ):degreeOf 0 (F^n)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by rw[h,mul_zero]))
theorem r6Q(h:degreeOf 0 F=0)(hp:degreeOf 0 P≤k):
  inflate F (pad F k P)=F^k*P:=by
 rw[P.as_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have ha:=degreeOf_le_iff.mp hp d hd
 rw[r6V,map_mul,r6O,←mul_assoc,inflate,r6A _ (r6K h _),
  ←pow_add,Nat.sub_add_cancel ha]
theorem scq(h:degreeOf 0 F=0)(hp:degreeOf 0 P≤k):
  pad F k (inflate F P)=F^k*P:=by
 rw[P.as_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have ha:=degreeOf_le_iff.mp hp d hd
 rw[r6O,pad,sck _ (r6K h _),r6R,
  ←mul_assoc,←pow_add,Nat.add_sub_of_le ha]
theorem r6P(h:degreeOf 0 F=0)(hf:F≠0)(hp:P≠0):
  inflate F P≠0:=by
 intro he
 have hh:=scq h (P:=P) le_rfl
 rw[he,map_zero] at hh
 exact mul_ne_zero (pow_ne_zero _ hf) hp hh.symm
theorem r6W(h:degreeOf 0 F=0)(hf:F≠0)(hp:P≠0)
  (hk:degreeOf 0 P≤k):pad F k P≠0:=by
 intro he
 have hh:=r6Q h hk
 rw[he,map_zero] at hh
 exact mul_ne_zero (pow_ne_zero _ hf) hp hh.symm
theorem r6U(i:Fin 4)(d:Exp)(a:L):degreeOf i (monomial d a)≤d i:=by
 refine degreeOf_le_iff.mpr fun e he=> ?_
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 · rw[mem_singleton.mp he]
theorem scb(h:degreeOf i F=0)(P:Panel)(k:ℕ):
  degreeOf i (pad F k P)≤degreeOf i P:=by
 rw[pad,r6S]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
 intro d hd
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
  (r6U ..) |>.trans ?_)
 rw[h,mul_zero,zero_add]
 exact le_degreeOf_of_mem_support i hd
theorem sca(hr:degreeOf i R=0)(P:Panel):
  degreeOf i (r6z (nrN+R) P)≤degreeOf i P:=by
 rw[←weightedTotalDegree_piSingle,←weightedTotalDegree_piSingle]
 apply nrQ
 intro d hd
 have hu:weightedTotalDegree (Pi.single i 1) (nrN+R) ≤
   (Pi.single i 1:Fin 4→ℕ) 0:=by
  refine(nrP ..).trans ?_
  rw[weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,hr,max_eq_left (Nat.zero_le _),
   ←weightedTotalDegree_piSingle,nrR]
 refine(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left _ hu)
  (Nat.mul_le_mul_left _ (le_of_eq (nrR _ 1))))
  (Nat.mul_le_mul_left _ (le_of_eq (nrR _ 2))))
  (Nat.mul_le_mul_left _ (le_of_eq (nrR _ 3)))).trans ?_
 rw[←nqN]
 exact Finset.le_sup hd
end
/- QuartzCongruenceCatch -/
section
def transform(B R:Panel)(k:ℕ):Panel →ₗ[L] Panel:=
 (r6z (nrN+R)).toLinearMap.comp (pad B k)
theorem r6M(hb:degreeOf i B=0)(hr:degreeOf i R=0)
  (k:ℕ)(P:Panel):degreeOf i (transform B R k P)≤degreeOf i P:=
 (sca hr _).trans (scb hb P k)
theorem sb8{J:Panel}(hf:F≠0)(h₀:degreeOf 0 F=0)
  (hb:degreeOf 0 B=0)(hr:degreeOf 0 R=0)
  (hu:degreeOf 0 P≤k)
  (hc:IsRelPrime F B)(hp:IsRelPrime F P)(hj:J∣F^n)
  (hd:J∣inflate F (transform B R k P)):
  J∣F^k:=by
 have hj':degreeOf 0 J=0:=Nat.eq_zero_of_le_zero ((dXP 0 hj
  (pow_ne_zero n hf)).trans (r6K h₀ n).le)
 have hh:J∣F^k*transform B R k P:=by
  rw[←scq h₀ ((r6M hb hr k P).trans hu)]
  obtain⟨Q,hQ⟩:=hd
  rw[hQ,pad,sck _ hj']
  exact dvd_mul_right ..
 have ht:=map_dvd (r6z (nrN-R)) hh
 change r6z (nrN-R) J∣r6z (nrN-R)
  (F^k*r6z (nrN+R) (pad B k P)) at ht
 rw[r6A _ hj',map_mul,map_pow,r6A _ h₀,sb9 hr] at ht
 have ha:=map_dvd (inflate B) ht
 rw[map_mul,map_pow,r6Q hb hu] at ha
 unfold inflate at ha
 rw[r6A _ hj',r6A _ h₀] at ha
 have he:IsRelPrime (F^n) (B^k*P):=(hc.pow_right.mul_right hp).pow_left
 exact(he.of_dvd_left hj).dvd_of_dvd_mul_right ha
theorem r6y(hf:F≠0)(h₀:degreeOf 0 F=0)
  (hb:degreeOf 0 B=0)(hr:degreeOf 0 R=0)(hu:degreeOf 0 P≤k)
  (hc:IsRelPrime F B)(hp:IsRelPrime F P)(hk:k≤n)
  (hd:F^n∣inflate F (transform B R k P*Q)):
  F^(n-k)∣inflate F Q:=by
 rw[map_mul] at hd
 obtain⟨J,M,hj,hm,he⟩:=exists_dvd_and_dvd_of_dvd_mul hd
 have hh:J∣F^n:=by rw[he];exact dvd_mul_right ..
 have hd':=mul_dvd_mul (sb8 hf h₀ hb hr hu hc hp hh hj) hm
 apply(mul_dvd_mul_iff_left (pow_ne_zero k hf)).mp
 rw[←pow_add,Nat.add_sub_of_le hk,he]
 exact hd'
theorem r6Y(hi:Irreducible P)(hv:degreeOf 1 P=1)
  (hf:F≠0)(hl:degreeOf 1 F=0):IsRelPrime F P:=by
 apply IsRelPrime.symm
 apply hi.isRelPrime_iff_not_dvd.mpr
 intro hd
 have hdeg:=dXP 1 hd hf
 omega
end
end Congruence
end
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzCongruenceSpace -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open Module
namespace Congruence
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a u w b S l:ℕ}{f:ℕ→ℕ}
section
abbrev Index(u w S:ℕ) (f:ℕ→ℕ):=
 (i:Fin u)×Fin w×Fin (f i)×Fin S
def fzk(j:Index u w S f):Exp:=vector j.1 j.2.1 j.2.2.1 j.2.2.2
theorem r6N:Function.Injective (fzk (u:=u) (w:=w) (S:=S) (f:=f)):=by
 rintro ⟨i,j,x,z⟩ ⟨i',j',x',z'⟩ he
 have hi:i=i':=Fin.ext (DFunLike.congr_fun he 0)
 subst i'
 have hj:j=j':=Fin.ext (DFunLike.congr_fun he 1)
 have hx:x=x':=Fin.ext (DFunLike.congr_fun he 2)
 have hz:z=z':=Fin.ext (DFunLike.congr_fun he 3)
 rw[hj,hx,hz]
def bgs(u w S:ℕ)(f:ℕ→ℕ):Submodule L Panel:=
 restrictSupport L (Set.range (fzk:Index u w S f→Exp))
def r7e(u w S:ℕ)(f:ℕ→ℕ):Basis (Index u w S f) L (bgs u w S f):=
 (basisRestrictSupport L (Set.range (fzk:Index u w S f→Exp))).reindex
  (Equiv.ofInjective _ r6N).symm
instance (u w S:ℕ) (f:ℕ→ℕ):Module.Finite L (bgs u w S f):=
 .of_basis (r7e ..)
theorem r7g(u w S:ℕ)(f:ℕ→ℕ):
  finrank L (bgs u w S f)=w*S*∑i∈range u,f i:=by
 rw[finrank_eq_card_basis (r7e u w S f)]
 simp only[Index,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[←Fin.sum_univ_eq_sum_range,mul_sum]
 exact sum_congr rfl fun _ _=>by ring
theorem r7f:P∈bgs u w S f↔
  ∀d∈P.support,d 0<u∧d 1<w∧d 2<f (d 0)∧d 3<S:=by
 rw[bgs,mem_restrictSupport_iff]
 constructor
 · intro h d hd
   obtain⟨j,rfl⟩:=h hd
   exact⟨j.1.isLt,j.2.1.isLt,j.2.2.1.isLt,j.2.2.2.isLt⟩
 · intro h d hd
   obtain⟨hu,hw,hf,hs⟩:=h d hd
   refine⟨⟨⟨d 0,hu⟩,⟨d 1,hw⟩,⟨d 2,hf⟩,⟨d 3,hs⟩⟩,?_⟩
   exact(r7m d).symm
abbrev plane(u w S l:ℕ):=bgs u w S (fun _=>l)
abbrev cone(u w S a:ℕ):=bgs u w S (fun i=>a*(u-i))
abbrev reverse(u w S l a:ℕ):=bgs u w S (fun i=>l-a*(u-i))
def tri(u:ℕ):= ∑i∈range u,(u-i)
theorem f3z(u w S l:ℕ):finrank L (plane u w S l)=w*S*(u*l):=by
 rw[plane,r7g,sum_const,smul_eq_mul,card_range]
theorem r6F(u w S a:ℕ):finrank L (cone u w S a)=w*S*(a*tri u):=by
 rw[cone,r7g,tri,←mul_sum]
theorem fAG(u w S l a:ℕ)(hl:a*u≤l):
  finrank L (reverse u w S l a)+w*S*(a*tri u)=w*S*(u*l):=by
 rw[reverse,r7g,←Nat.left_distrib,tri,mul_sum,←sum_add_distrib]
 have he:(∑i∈range u,(l-a*(u-i)+a*(u-i)))=u*l:=by
  rw[sum_congr rfl (g:=fun _=>l) (fun i _=>
   Nat.sub_add_cancel ((Nat.mul_le_mul_left a (Nat.sub_le _ i)).trans hl)),
   sum_const,smul_eq_mul,card_range]
 rw[he]
end
/- QuartzCongruenceCone -/
section
theorem degree_lt(hn:P≠0)(h:∀d∈P.support,d i<k):
  degreeOf i P<k:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 exact(degreeOf_lt_iff (Nat.zero_lt_of_lt (h d hd))).mpr h
theorem r6L(hf:F≠0)(n:ℕ):
  degreeOf i (F^n)=degreeOf i F*n:=by
 induction n with
 | zero=>rw[pow_zero,degreeOf_one,mul_zero]
 | succ n ih=>
  rw[pow_succ,degreeOf_mul_eq (pow_ne_zero _ hf) hf,ih,Nat.mul_succ]
theorem r6D(hp:P∈cone u w S a)(hn:P≠0):
  degreeOf 0 P<u∧degreeOf 1 P<w∧degreeOf 2 P<a*u∧degreeOf 3 P<S:=by
 have h:=r7f.mp hp
 refine⟨degree_lt hn (fun d hd=>(h d hd).1),degree_lt hn (fun d hd=>(h d hd).2.1),
  degree_lt hn ?_,degree_lt hn (fun d hd=>(h d hd).2.2.2)⟩
 exact fun d hd=>(h d hd).2.2.1.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le ..))
theorem r6T(d:Exp)(a:L)(F:Panel)(n:ℕ)(i:Fin 4):
  degreeOf i (F^n*monomial d a)≤n*degreeOf i F+d i:=
 (degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (r6U ..))
theorem r6E(hp:P∈cone u w S a)(hn:inflate F P≠0)
  (hf:degreeOf 2 F=a):
  degreeOf 2 (inflate F P)<a*u:=by
 refine degree_lt hn fun d hd=> ?_
 rw[P.as_sum,map_sum] at hd
 obtain⟨e,he,hde⟩:=mem_biUnion.mp (support_sum hd)
 rw[r6O] at hde
 refine(le_degreeOf_of_mem_support _ hde).trans_lt ((r6T ..).trans_lt ?_)
 obtain⟨hu,_,hx,_⟩:=r7f.mp hp e he
 rw[hf,Nat.mul_comm (e 0)]
 rw[Nat.mul_sub] at hx
 omega
theorem r6G(hp:P∈cone u w S a)(h:F^u∣inflate F P)
  (hf:F≠0)(h₀:degreeOf 0 F=0)(ha:degreeOf 2 F=a):P=0:=by
 by_contra hn
 have hs:=r6P h₀ hf hn
 have hx:=dXP 2 h hs
 rw[r6L hf,ha] at hx
 exact(r6E hp hs ha).not_ge hx
theorem r6X(hp:P∈reverse u w (S-u) l a)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1):
  pad F u P∈plane u w S l:=by
 rw[pad,r6S]
 apply Submodule.sum_mem
 intro d hd
 obtain⟨hu,hw,hx,hs⟩:=r7f.mp hp d hd
 refine r7f.mpr fun e he=> ?_
 have ht (i:Fin 4):=(le_degreeOf_of_mem_support i he).trans
  (r6T d (P.coeff d) F (u-d 0) i)
 have hi:=ht 0
 have hj:=ht 1
 have hk:=ht 2
 have hr:=(ht 3).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _)
 rw[h₀,mul_zero] at hi
 rw[h₁,mul_zero] at hj
 rw[ha,Nat.mul_comm] at hk
 rw[mul_one] at hr
 omega
end
/- QuartzCongruenceReport -/
section
def ideal(F:Panel)(u:ℕ):Submodule L Panel:=
 (Ideal.span ({F^u}:Set Panel)).restrictScalars L
def cut(F:Panel)(u:ℕ):Panel →ₗ[L] Panel ⧸ ideal F u:=
 (ideal F u).mkQ.comp (inflate F).toLinearMap
theorem dUi:cut F u P=0↔F^u∣inflate F P:=
 (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton
def truncate(u:ℕ):Panel →ₗ[L] Panel:=mask (fun i=>if i<u then 1 else 0)
theorem r6J(F:Panel)(u:ℕ)(P:Panel):
  cut F u (truncate u P)=cut F u P:=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[truncate,r6R]
 split
 · rw[one_mul]
 · rename_i h
   rw[zero_mul,map_zero,eq_comm,dUi,r6O]
   exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt h)) _
theorem r7l(h₁:degreeOf 1 P<w)(h₂:degreeOf 2 P<l)
  (h₃:degreeOf 3 P<S)(u:ℕ):truncate u P∈plane u w S l:=by
 rw[truncate,r6S]
 apply Submodule.sum_mem
 intro d hd
 split
 · rename_i hu
   rw[one_mul]
   refine r7f.mpr fun e he=> ?_
   have hh (i:Fin 4):=(le_degreeOf_of_mem_support i he).trans
    (r6U i d (P.coeff d))
   have ht (i:Fin 4):=(hh i).trans (le_degreeOf_of_mem_support i hd)
   exact⟨(hh 0).trans_lt hu,(ht 1).trans_lt h₁,(ht 2).trans_lt h₂,(ht 3).trans_lt h₃⟩
 · rw[zero_mul]
   exact Submodule.zero_mem _
def r7b(F:Panel)(u w S l:ℕ):=
 (cut F u).comp (plane u w S l).subtype
abbrev report(F:Panel) (u w S l:ℕ):=LinearMap.range (r7b F u w S l)
theorem r6I(h₁:degreeOf 1 P<w)(h₂:degreeOf 2 P<l)
  (h₃:degreeOf 3 P<S)(F:Panel)(u:ℕ):
  cut F u P∈report F u w S l:=
 ⟨⟨_,r7l h₁ h₂ h₃ u⟩,r6J F u P⟩
theorem r7c(hp:P∈reverse u w S l a):degreeOf 0 P≤u:=
 degreeOf_le_iff.mpr fun d hd=>(r7f.mp hp d hd).1.le
theorem r7d(hf:F≠0)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1):
  finrank L (reverse u w (S-u) l a)≤finrank L (LinearMap.ker (r7b F u w S l)):=by
 let j:=((pad F u).comp (reverse u w (S-u) l a).subtype).codRestrict
  (plane u w S l) (fun p=>r6X p.property h₀ h₁ ha hz)
 let g:=j.codRestrict (LinearMap.ker (r7b F u w S l)) (fun p=>by
  apply LinearMap.mem_ker.mpr
  change cut F u (pad F u p.val)=0
  rw[dUi,r6Q h₀ (r7c p.property)]
  exact dvd_mul_right ..)
 refine LinearMap.finrank_le_finrank_of_injective (f:=g) ?_
 refine(injective_iff_map_eq_zero g).mpr fun p hp=> ?_
 apply Subtype.ext
 by_contra hn
 exact r6W h₀ hf hn (r7c p.property) (congrArg
  (fun z:LinearMap.ker (r7b F u w S l)=>z.val.val) hp)
theorem a8F(hf:F≠0)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1)
  (hu:u≤S)(hl:a*u≤l):
  finrank L (report F u w S l)≤w*S*(a*tri u)+w*u*(u*l):=by
 have hk:=r7d (u:=u) (w:=w) (S:=S) (l:=l) hf h₀ h₁ ha hz
 have hr:=fAG u w (S-u) l a hl
 have ht:=LinearMap.finrank_range_add_finrank_ker (r7b F u w S l)
 rw[f3z] at ht
 have hq:w*(S-u)*(a*tri u)≤w*S*(a*tri u):=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
 have he:w*(S-u)*(u*l)+w*u*(u*l)=w*S*(u*l):=by
  rw[←add_mul,←mul_add,Nat.sub_add_cancel hu]
 unfold report
 omega
end
/- QuartzCongruenceLayout -/
section
theorem degree_X(P:Panel):degreeOf 2 P≤ht P:=
 degreeOf_le_iff.mpr fun _ hd=>(Nat.le_add_left ..).trans (nqQ hd)
theorem r6C(hi:i=2∨i=3)(hr:degreeOf i R≤n)
  (d:Exp)(a:L):
  degreeOf i (r6z (nrN+R) (monomial d a))≤d 0*n+d i:=by
 have hu:degreeOf i (nrN+R)≤n:=by
  refine(degreeOf_add_le ..).trans (max_le ?_ hr)
  rw[nrN,degreeOf_X_of_ne (by rcases hi with rfl|rfl<;>decide)]
  exact Nat.zero_le _
 rw[r6B]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_mul_le ..).trans
  (Nat.add_le_add ((degreeOf_mul_le ..).trans
   (Nat.add_le_add ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hu))
    (degreeOf_pow_le ..))) (degreeOf_pow_le ..))) (degreeOf_pow_le ..)).trans ?_)
 rcases hi with rfl|rfl<;>simp[nrO,a9b,nrS,degreeOf_X]
theorem r7j(hi:i=2∨i=3)
  (hb:degreeOf i B≤n)(h₀:degreeOf 0 B=0)(hr:degreeOf i R≤n)
  (hu:degreeOf 0 P≤k):
  degreeOf i (transform B R k P)≤k*n+degreeOf i P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
 intro d hd
 have h:=degreeOf_le_iff.mp hu d hd
 change degreeOf i (r6z _ (pad B k _))≤_
 rw[r6V,map_mul,r6A _ (r6K h₀ _)]
 refine(degreeOf_mul_le ..).trans ((Nat.add_le_add
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hb))
  (r6C hi hr d (P.coeff d))).trans ?_)
 rw[←add_assoc,←add_mul,Nat.sub_add_cancel h]
 exact Nat.add_le_add_left (le_degreeOf_of_mem_support i hd) _
structure a6E(J:Switch) (a:ℕ):Prop extends J.Base where
 bound:a≤21100
 degree:degreeOf 2 J.F=a
 bX:degreeOf 2 J.B≤21100
 gX:degreeOf 2 J.G≤21100
 bZ:degreeOf 3 J.B=0
 fZ:degreeOf 3 J.F≤1
 gZ:degreeOf 3 J.G≤1
 coprime:IsRelPrime J.F J.B
namespace a6E
variable{J:Switch}(h:a6E J a)
include h
theorem bU:degreeOf 0 J.B=0:=Nat.eq_zero_of_le_zero ((nqx _).trans h.b.le)
theorem fU:degreeOf 0 J.F=0:=Nat.eq_zero_of_le_zero ((nqx _).trans h.f.le)
theorem gU:degreeOf 0 J.G=0:=Nat.eq_zero_of_le_zero ((nqx _).trans h.g.le)
theorem r7i(hu:a7P P≤k):
  degreeOf 1 (transform J.B J.G k P)≤degreeOf 1 P ∧
  degreeOf 2 (transform J.B J.G k P)≤k*21100+ht P ∧
  degreeOf 3 (transform J.B J.G k P)≤k+degreeOf 3 P:=by
 have hh:=(nqx P).trans hu
 refine⟨r6M (Switch.mXa h.b) (Switch.mXa h.g) _ _,
  (r7j (Or.inl rfl) h.bX h.bU h.gX hh).trans
   (Nat.add_le_add_left (degree_X P) _),?_⟩
 simpa only[mul_one] using r7j (Or.inr rfl)
  (show degreeOf 3 J.B≤1 by rw[h.bZ];decide) h.bU h.gZ hh
theorem r7a(hu:u≤S)(hu':u≤448):
  finrank L (report J.F u w S 100000000)≤w*S*(a*tri u)+w*u*(u*100000000):=
 a8F h.fn h.fU (Switch.mXa h.f) h.degree h.fZ hu
  ((Nat.mul_le_mul h.bound hu').trans (by decide))
end a6E
end
section
variable{J:Switch}{h:ℕ}{M:Panel}
/- QuartzCongruenceGate -/
section
theorem a6E.hJn(hJ:a6E J a)(hb:b≤448)(hh:h≤80000000)
  (hq:Q∈box b w S h)(u:ℕ):
  cut J.F u (transform J.B J.G b Q)∈report J.F u (w+1) (S+b) 100000000:=by
 by_cases hn:Q=0
 · rw[hn,map_zero,map_zero]
   exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₃,h₂⟩:=aFA hq hn
 obtain⟨hv,hx,hz⟩:=hJ.r7i h₀
 exact r6I (by omega) (by omega) (by omega) _ _
theorem a6E.r6H(hJ:a6E J a)(hb:4≤b)(hu:u≤448)
  (hj:a7P P≤4)(hv:degreeOf 1 P≤1)(hx:ht P≤900000)
  (hm:M∈cone (u-4) w (S-degreeOf 3 P) a):
  cut J.F u (transform J.B J.G 4 P*M)∈report J.F u (w+1) (S+b) 100000000:=by
 by_cases hn:M=0
 · rw[hn,mul_zero,map_zero]
   exact Submodule.zero_mem _
 obtain⟨_,h₁,h₂,h₃⟩:=r6D hm hn
 obtain⟨hv',hx',hz⟩:=hJ.r7i hj
 have ha:=Nat.mul_le_mul hJ.bound (show u-4≤448 by omega)
 apply r6I<;>exact(degreeOf_mul_le ..).trans_lt (by omega)
def aQI(J:Switch)(P:Panel)(a b w u S h:ℕ):
  box b w S h×cone (u-4) w (S-degreeOf 3 P) a →ₗ[L] Panel:=
 (transform J.B J.G b).comp ((box b w S h).subtype.comp (LinearMap.fst L _ _)) -
 (LinearMap.mulLeft L (transform J.B J.G 4 P)).comp
  ((cone (u-4) w (S-degreeOf 3 P) a).subtype.comp (LinearMap.snd L _ _))
def gate(hJ:a6E J a)(hb:4≤b)(hb':b≤448)(hu:u≤448)
  (hj:a7P P≤4)(hv:degreeOf 1 P≤1)(hx:ht P≤900000)
  (hh:h≤80000000)(w S:ℕ):
  box b w S h×cone (u-4) w (S-degreeOf 3 P) a →ₗ[L]
   report J.F u (w+1) (S+b) 100000000:=
 ((cut J.F u).comp (aQI J P a b w u S h)).codRestrict _ fun y=>by
  change cut J.F u (transform J.B J.G b y.1.val-transform J.B J.G 4 P*y.2.val)∈_
  rw[map_sub]
  exact Submodule.sub_mem _ (hJ.hJn hb' hh y.1.property u)
   (hJ.r6H hb hu hj hv hx y.2.property)
variable{hJ:a6E J a}{hb:4≤b}{hb':b≤448}{hu:u≤448}
  {hj:a7P P≤4}{hv:degreeOf 1 P≤1}{hx:ht P≤900000}
  {hh:h≤80000000}
theorem a7K{Q:box b w S h}{M:cone (u-4) w (S-degreeOf 3 P) a}
  (h₀:gate hJ hb hb' hu hj hv hx hh w S (Q,M)=0):
  J.F^u∣inflate J.F (transform J.B J.G b Q.val-transform J.B J.G 4 P*M.val):=
 dUi.mp (congrArg Subtype.val h₀)
theorem a7I(hi:Irreducible P)(hd:degreeOf 1 P=1)(hk:4≤u)
  {M:cone (u-4) w (S-degreeOf 3 P) a}
  (h₀:gate hJ hb hb' hu hj hv hx hh w S (0,M)=0):M=0:=by
 have he:=a7K h₀
 rw[Submodule.coe_zero,map_zero,zero_sub,map_neg,dvd_neg] at he
 have hp:=r6Y hi hd hJ.fn (Switch.mXa hJ.f)
 have hh':=r6y hJ.fn hJ.fU hJ.bU hJ.gU ((nqx _).trans hj)
  hJ.coprime hp hk he
 exact Subtype.ext (r6G M.property hh' hJ.fn hJ.fU hJ.degree)
end
/- QuartzCongruenceFit -/
section
theorem r7k{M M' N N' D:Type} [AddCommGroup M][Module L M]
  [Module.Finite L M][AddCommGroup M'][Module L M'][Module.Finite L M']
  [AddCommGroup N][Module L N][Module.Finite L N]
  [AddCommGroup N'][Module L N'][Module.Finite L N']
  [AddCommGroup D][Module L D][Module.Finite L D]
  (T:(box b w S h)×M →ₗ[L] N)(U:(box b w S h)×M' →ₗ[L] N')
  (chk:(box b w S h) →ₗ[L] D)(hn:P≠0)
  (htest:∀f:M,T (0,f)=0→f=0)
  (hu:∀f:M',U (0,f)=0→f=0)
  (hc:(S-degreeOf 3 P)*aAM (b-a7P P) (w-degreeOf 1 P) (h-ht P) +
   finrank L N+finrank L N'+finrank L D <
   S*aAM b w h+finrank L M+finrank L M'):
  ∃Q:box b w S h, ∃f:M, ∃g:M',T (Q,f)=0∧U (Q,g)=0 ∧
   chk Q=0∧ ¬P∣Q.val:=by
 let fst:=LinearMap.fst L (box b w S h) (M×M')
 let snd:=LinearMap.snd L (box b w S h) (M×M')
 let V:=(T.comp (fst.prod ((LinearMap.fst L _ _).comp snd))).prod
  ((U.comp (fst.prod ((LinearMap.snd L _ _).comp snd))).prod (chk.comp fst))
 have he (fg:M×M') (hz:V (0,fg)=0):fg=0:=
  Prod.ext (htest _ (congrArg Prod.fst hz))
   (hu _ (congrArg (fun t=>t.2.1) hz))
 have hk:(S-degreeOf 3 P)*aAM (b-a7P P) (w-degreeOf 1 P) (h-ht P) +
   finrank L (N×N'×D)<S*aAM b w h+finrank L (M×M'):=by
  rw[finrank_prod,finrank_prod,finrank_prod]
  omega
 obtain⟨Q,fg,hz,hnd⟩:=escape V hn he hk
 exact⟨Q,fg.1,fg.2,congrArg Prod.fst hz,congrArg (fun t=>t.2.1) hz,
  congrArg (fun t=>t.2.2) hz,hnd⟩
def fee(u w S a:ℕ):=(w+1)*S*(a*tri u)+(w+1)*u*(u*100000000)
def fui(u w S a:ℕ):=w*S*(a*tri (u-4))
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
def fits(P:Panel)(p:Scheme)(q:I→ℕ)(S h a u extra:ℕ):Prop:=
 (S-degreeOf 3 P)*aAM (p.B-4) (p.w-1) (h-ht P) +
  (S+p.B)*p.a7H+fee u p.w (S+p.B) a+extra <
 S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*p.a8R q +
  fui u p.w (S-degreeOf 3 P) a
theorem r6Z(hJ:a6E J a)(hj:a7P P=4)(hv:degreeOf 1 P=1)
  (hu:u≤448)(hs:u≤S+p.B){extra:ℕ}(hc:fits P p q S h a u extra):
  (S-degreeOf 3 P)*aAM (p.B-a7P P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report S)+finrank L (report J.F u (p.w+1) (S+p.B) 100000000)+extra <
   S*aAM p.B p.w h+finrank L (p.Extra P q S) +
    finrank L (cone (u-4) p.w (S-degreeOf 3 P) a):=by
 rw[hj,hv,p.a7z,r6F]
 exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add
  (Nat.add_le_add_left (p.a8F S) _) (hJ.r7a hs hu)) _) hc
end
/- QuartzCongruenceTrain -/
section
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
def residue(J:Switch)(P Q:Panel)(b u:ℕ):Prop:=
 ∃M:Panel,J.F^u∣inflate J.F (transform J.B J.G b Q-transform J.B J.G 4 P*M)
structure Bounds(p:Scheme) (P:Panel) (u S h:ℕ):Prop where
 regular:p.regular
 size:p.B+3*p.w≤448
 min:4≤u
 max:u≤448
 agE:u≤S+p.B
 top:ht P≤900000
 height:h≤80000000
theorem joint(hJ:a6E J a)(hi:Irreducible P)(hj:a7P P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hb:Bounds p P u S h)
  {D:Type} [AddCommGroup D][Module L D][Module.Finite L D]
  (chk:box p.B p.w S h →ₗ[L] D)
  (hc:fits P p q S h a u (finrank L D)):
  ∃Q:box p.B p.w S h, ∃f:p.Extra P q S, ∃g:cone (u-4) p.w (S-degreeOf 3 P) a,
   Scheme.a7L hb.regular hj.le hv.le A q S h (Q,f)=0 ∧
   gate hJ hb.regular.1 ((Nat.le_add_right ..).trans hb.size) hb.max hj.le hv.le
    hb.top hb.height p.w S (Q,g)=0∧chk Q=0∧ ¬P∣Q.val:=by
 have hb':p.B≤448:=(Nat.le_add_right ..).trans hb.size
 exact r7k
  (M:=p.Extra P q S) (M':=cone (u-4) p.w (S-degreeOf 3 P) a)
  (N:=p.Report S) (N':=report J.F u (p.w+1) (S+p.B) 100000000)
  (D:=D) (b:=p.B) (w:=p.w) (S:=S) (h:=h)
  (Scheme.a7L hb.regular hj.le hv.le A q S h)
  (gate hJ hb.regular.1 hb' hb.max hj.le hv.le hb.top hb.height p.w S)
  chk hi.ne_zero
  (Scheme.a7I hh (hp:=hb.regular) (hu:=hj.le) (hv:=hv.le))
  (fun _ he=>a7I hi hv hb.min he)
  (r6Z hJ hj hv hb.max hb.agE hc)
theorem nun(hJ:a6E J a)(hi:Irreducible P)(hj:a7P P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hb:Bounds p P u S h)
  {D:Type} [AddCommGroup D][Module L D][Module.Finite L D]
  (chk:box p.B p.w S h →ₗ[L] D)
  (hc:fits P p q S h a u (finrank L D)):
  ∃Q:box p.B p.w S h, ¬P∣Q.val∧trained₄ A q p P Q.val ∧
   residue J P Q.val p.B u∧chk Q=0:=by
 obtain⟨Q,f,g,hf,hg,hchk,hnd⟩:=joint hJ hi hj hv hh hb chk hc
 refine⟨Q,hnd,fun i=> ?_,⟨g.val,a7K hg⟩,hchk⟩
 have hz:=Scheme.a7K hf i
 rw[Scheme.a7J,trim_zero] at hz
 exact⟨(A i).multiplier₄ P p.B p.w S (p.asW i) (q i) (f i),hz⟩
theorem r7h(hJ:a6E J a)(hi:Irreducible P)(hj:a7P P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hb:Bounds p P u S h)
  (hc:fits P p q S h a u 0):
  ∃Q∈box p.B p.w S h, ¬P∣Q∧trained₄ A q p P Q∧residue J P Q p.B u:=by
 have hh':finrank L (Fin 0→ L)=0:=by rw[finrank_pi L,Fintype.card_fin]
 obtain⟨Q,hnd,ht,hr,_⟩:=nun hJ hi hj hv hh hb (D:=Fin 0→ L) 0 (by rwa[hh'])
 exact⟨Q,Q.property,hnd,ht,hr⟩
end
end
end Congruence
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzCongruenceInsert -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open Module
namespace Congruence
section
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a u w b S l:ℕ}{f:ℕ→ℕ}
variable{J:Switch}{h:ℕ}{M:Panel}
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
variable{f g:Polynomial L}{z:L}
section
theorem r7z(f g:Polynomial L)(z:L)(P U:Panel):
  insert f g z (r6z U P)=insert (insert f g z U) g z P:=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[r6B,nsw]
 simp only[map_mul,map_pow,nsr,a7O,nsu,nst]
theorem r7A(hp:a7P P=0)(f g:Polynomial L)(z:L):
  insert f g z P=sample f z P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=(a7Q hd).trans hp.le
 rw[sample,nsw,nsw,show d 1=0 by omega]
 simp
theorem r7C(hb:a7P B=0)(hp:degreeOf 0 P≤b)
  (f g:Polynomial L)(z:L):
  insert (sample f z B*f) g z (pad B b P)=sample f z B^b*insert f g z P:=by
 have he:=r7z f g z (pad B b P) (B*nrN)
 rw[map_mul,r7A hb,nss] at he
 rw[←he,←show inflate B (pad B b P)=r6z (B*nrN) (pad B b P) from rfl]
 rw[r6Q (Nat.eq_zero_of_le_zero ((nqx B).trans hb.le)) hp,
  map_mul,map_pow,r7A hb]
theorem r7D(hJ:J.Base)(hf:J.Fit g f z)(hp:degreeOf 0 P≤b):
  insert g f.derivative z (inflate J.F (transform J.B J.G b P)) =
   sample g z J.B^b*sample f z P:=by
 change insert g f.derivative z (r6z (J.F*nrN)
  (r6z (nrN+J.G) (pad J.B b P)))=_
 rw[r7z,r7z,map_mul,r7A hJ.f,nss,
  map_add,nss,r7A hJ.g,nsT hJ.g _ g,←hf,
  nsT hJ.b g f,r7C hJ.b hp]
 rfl
theorem aJ2(hr:residue J P Q b u)(hJ:J.Base)
  (hf:J.Fit g f z)(hc:IsCoprime (sample g z J.F) (sample g z J.B))
  (hp:a7P P=4)(hq:a7P Q≤b)(he:sample f z P=0):
  (sample g z J.F)^u∣sample f z Q:=by
 obtain⟨M,hM⟩:=hr
 have hd:=map_dvd (insert g f.derivative z) hM
 rw[map_pow,r7A hJ.f,map_sub,map_mul,map_sub,map_mul,
  r7D hJ hf ((nqx _).trans hq),
  r7D hJ hf ((nqx _).trans hp.le),he,
  mul_zero,zero_mul,sub_zero] at hd
 exact(hc.pow).dvd_of_dvd_mul_left hd
end
/- QuartzCongruenceBase -/
section
theorem r7R(b:Polynomial L):degreeOf 2 (xp b)≤b.natDegree:=by
 conv_lhs=>rw[b.as_sum_range_C_mul_X_pow,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 rw[map_mul,nus,map_pow,nut]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_pow_le ..).trans ?_
 rw[a9b,degreeOf_X_self,mul_one]
 exact Nat.le_of_lt_succ (mem_range.mp hd)
theorem aoU(h:a7P P=0)(z:L):
  (sample 0 z P).natDegree≤degreeOf 2 P:=by
 refine(dU9 (by rw[Polynomial.natDegree_zero];exact Nat.zero_le _) _ _).trans ?_
 apply lcN.mpr
 intro d hd
 have h₀:=Nat.eq_zero_of_le_zero ((a7Q hd).trans h.le)
 rw[grade,h₀,mul_zero,zero_add]
 exact le_degreeOf_of_mem_support _ hd
theorem r7S(h₀:degreeOf 0 P=0)(h₁:degreeOf 1 P=0)
  (h₃:degreeOf 3 P=0)(z:L):xp (sample 0 z P)=P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hu:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h₀.le)
 have hv:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans h₁.le)
 have hz:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans h₃.le)
 rw[sample,nsw,nq7,hu,hv,hz]
 simp
theorem r7t(hJ:J.Base)(hz:degreeOf 3 J.B=0)
  (hc:IsCoprime (sample 0 z J.F) (sample 0 z J.B)):
  IsRelPrime J.F J.B:=by
 intro D hf hb
 have h₀:=Nat.eq_zero_of_le_zero ((dXP 0 hb hJ.bn).trans ((nqx _).trans hJ.b.le))
 have h₁:=Nat.eq_zero_of_le_zero ((dXP 1 hb hJ.bn).trans ((a7h _).trans hJ.b.le))
 have h₃:=Nat.eq_zero_of_le_zero ((dXP 3 hb hJ.bn).trans hz.le)
 have hu:=hc.isRelPrime (map_dvd (sample 0 z) hf) (map_dvd (sample 0 z) hb)
 rw[←r7S h₀ h₁ h₃ z]
 exact hu.map xp
end
end
section
open avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{P Q:Panel}{p:Scheme}{q:I→ℕ}{u S h E:ℕ}
/- QuartzCongruenceBank -/
section
theorem r7p(hh:Input r g t B V F a w):
  (F 0).natDegree≤a∧(F 1-F 0).natDegree≤a:=by
 obtain⟨z,hz,hne⟩:=exists_mem_ne (lt_of_lt_of_le (by decide) hh.aaS) w
 have he:F z-F w=Polynomial.C (z-w)*(F 1-F 0):=by
  rw[hh.affine z,hh.affine w,map_sub]
  ring
 have he':F 1-F 0=Polynomial.C (z-w)⁻¹*(F z-F w):=by
  rw[he,←mul_assoc,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),map_one,one_mul]
 have hm:(F 1-F 0).natDegree≤a:=by
  rw[he']
  exact(Polynomial.natDegree_C_mul_le ..).trans
   ((Polynomial.natDegree_sub_le ..).trans
    (max_le (hh.height z hz).le (hh.height w hh.anchor).le))
 refine⟨?_,hm⟩
 have hw:F 0=F w-Polynomial.C w*(F 1-F 0):=
  (eq_sub_iff_add_eq.mpr (hh.affine w).symm)
 conv_lhs=>rw[hw]
 exact(Polynomial.natDegree_sub_le ..).trans
  (max_le (hh.height w hh.anchor).le ((Polynomial.natDegree_C_mul_le ..).trans hm))
theorem r7s(hh:Input r g t B V F a w)(ho:Output B V F g f w t):
  degreeOf 2 (dQK B V F w).F=a:=by
 apply le_antisymm
 · obtain⟨h₀,h₁⟩:=r7p hh
   dsimp only[dQK]
   refine(degreeOf_add_le ..).trans (max_le ((r7R _).trans ?_)
    ((degreeOf_mul_le ..).trans ?_))
   · rwa[nvV]
   · rw[nrS,degreeOf_X_of_ne (by decide),zero_add]
     exact(r7R _).trans (by rwa[nvV])
 · have hl:=aoU (a6Q hh ho).f (label w)
   rw[nvG hh,nvV,hh.height w hh.anchor] at hl
   exact hl
theorem r7r(hh:Input r g t B V F a w)(hz:z∈t)(u:Polynomial L):
  IsCoprime (sample u (label z) (dQK B V F w).F) (sample u (label z) (dQK B V F w).B):=by
 rw[nvG hh]
 dsimp only[dQK]
 rw[nv5]
 exact(hh.clean z hz).symm.map avX.lift
theorem r7F(hh:Input r g t B V F a w)(ho:Output B V F g f w t):
  a6E (dQK B V F w) a:=by
 have ht:=a6Q hh ho
 have hl:=hh.lower
 have hb:=hh.cap
 refine⟨ht.toBase,by omega,r7s hh ho,?_,?_,ht.a7i,ht.a7j,ht.a7k,
  r7t ht.toBase ht.a7i (r7r hh hh.anchor 0)⟩
 · exact(r7R _).trans (by rw[nvV];exact hb)
 · dsimp only[dQK]
   have hz:degreeOf 2 (nrS-MvPolynomial.C (label w))=0:=by
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans ?_)
    rw[degreeOf_C,nrS,degreeOf_X_of_ne (by decide),max_self]
   refine(degreeOf_mul_le ..).trans ?_
   rw[hz,zero_add]
   have hm:=Polynomial.natDegree_mod_lt V (show B.natDegree≠0 by omega)
   exact(r7R _).trans (by rw[nvV];omega)
end
/- QuartzCongruenceFloor -/
section
theorem r7y{d:Polynomial L}{A:I→Frame}{p₀:Polynomial L}{y:L}
  (ha:Function.Injective fun i=>(A i).α)(hf:p₀.natDegree≤d₀)
  (hn:sample p₀ y Q≠0)(hd:d^u∣sample p₀ y Q)
  (hs:∀i,d.eval (A i).α≠0)(m:I→ℕ)
  (hm:∀i,(Polynomial.X-Polynomial.C (A i).α)^(m i)∣sample p₀ y Q):
  (∑i,m i)+u*d.natDegree≤ht Q:=by
 let b (i:I):=(Polynomial.X-Polynomial.C (A i).α)^m i
 have hg:(∏i,b i)∣sample p₀ y Q:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hp:IsCoprime (∏i,b i) (d^u):=by
  refine IsCoprime.prod_left fun i _=> ?_
  exact((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   fun h=>hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
 have hk:=hp.mul_dvd hg hd
 have hh:=(Polynomial.natDegree_le_of_dvd hk hn).trans (dU9 hf _ _)
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
  Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hh
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hh
theorem r7x(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (ha:Function.Injective fun i=>(frame r B V F w i).α)
  (hz:z∈t)(hp:a7P P=4)(hq:a7P Q≤p.B)
  (he:sample (raw f z) (label z) P=0)
  (ht:trained₄ (frame r B V F w) q p P Q)
  (hr:residue (dQK B V F w) P Q p.B u)
  (hx:a6H.ht Q<p.amv (frame r B V F w) (raw f z) (label z)+u*a):
  sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hd:=aJ2 hr (a6Q hh ho).toBase (nvF hh ho hz)
  (r7r hh hz _) hp hq he
 rw[nvG hh] at hd
 apply hx.not_ge
 conv_lhs=>rhs;rhs;rw[←hh.height z hz,←nvV]
 apply r7y ha (ho.degree hh hz) hn hd (nvU (hh.safe z hz))
 intro i
 split
 · rename_i hhit
   obtain⟨M,hM⟩:=ht i
   have he':=(frame r B V F w i).a7c hhit hM
   rwa[map_sub,map_mul,he,zero_mul,sub_zero] at he'
 · rw[pow_zero];exact one_dvd _
end
end
end Congruence
namespace a6F
open Congruence ajz.r7o Germ avX
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
 {A:Frame}{z:L}
/- QuartzMissPlant -/
section
def zp:Polynomial L →+* Panel:=Polynomial.eval₂RingHom MvPolynomial.C nrS
@[simp] theorem r7T (a:L):zp (Polynomial.C a)=MvPolynomial.C a:=
 Polynomial.eval₂_C _ _
@[simp] theorem r7U:zp Polynomial.X=nrS:=Polynomial.eval₂_X ..
theorem r7X(v:Fin 4→ℕ)(hv:v 3=0)(d:Polynomial L):
  weightedTotalDegree v (zp d)=0:=by
 induction d using Polynomial.induction_on' with
 | add P Q hP hQ=>
  rw[map_add]
  exact Nat.eq_zero_of_le_zero ((nrP ..).trans (by rw[hP,hQ,max_self]))
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,r7T,r7U]
  exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
   ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
    (by rw[weightedTotalDegree_C,nrR,hv,mul_zero,zero_add])))
theorem r7W(d:Polynomial L):a7P (zp d)=0:=r7X _ (by decide) _
theorem r7V(d:Polynomial L):degreeOf 3 (zp d)≤d.natDegree:=by
 conv_lhs=>rw[d.as_sum_range_C_mul_X_pow,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=> ?_)
 rw[map_mul,r7T,map_pow,r7U]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_pow_le ..).trans ?_
 rw[nrS,degreeOf_X_self,mul_one]
 exact Nat.le_of_lt_succ (mem_range.mp hi)
theorem r7E(f g:Polynomial L)(z:L)(d:Polynomial L):
  insert f g z (zp d)=Polynomial.C (d.eval z):=by
 induction d using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,r7T,r7U,
   map_mul,map_pow,nsr,nsu,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
def liftAt(D J:Polynomial L)(b:ℕ):Panel →ₗ[L] Panel:=
 (r6z (zp D*nrN+zp J)).toLinearMap.comp (pad (zp D) b)
theorem r7B(hu:degreeOf 0 Q≤b)(f:Polynomial L)(z:L)
  (d j:Polynomial L):
  sample f z (liftAt d j b Q) =
  Polynomial.C (d.eval z)^b*insert (f+Polynomial.C (j.eval z/d.eval z))
   f.derivative z Q∨d.eval z=0:=by
 by_cases hn:d.eval z=0
 · exact Or.inr hn
 left
 change insert f f.derivative z (r6z _ (pad (zp d) b Q))=_
 rw[r7z,map_add,map_mul,r7E,nss,r7E]
 have he:Polynomial.C (d.eval z)*f+Polynomial.C (j.eval z) =
   sample (f+Polynomial.C (j.eval z/d.eval z)) z (zp d) *
    (f+Polynomial.C (j.eval z/d.eval z)):=by
  rw[sample,r7E,mul_add,←map_mul,mul_div_cancel₀ _ hn]
 rw[he,r7C (r7W _) hu,sample,r7E]
end
/- QuartzMissRoom -/
section
theorem r7K(v:Fin 4→ℕ)(hu:weightedTotalDegree v Q≤n+v 0)
  (d:Exp)(a:L):
  weightedTotalDegree v (r6z Q (monomial d a))≤d 0*n+Finsupp.weight v d:=by
 apply nrQ
 intro e he
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 rw[mem_singleton.mp he]
 refine(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left _ hu)
  (Nat.mul_le_mul_left _ (le_of_eq (nrR _ 1))))
  (Nat.mul_le_mul_left _ (le_of_eq (nrR _ 2))))
  (Nat.mul_le_mul_left _ (le_of_eq (nrR _ 3)))).trans ?_
 rw[nqN,mul_add]
 omega
theorem r7I(v:Fin 4→ℕ)(hd:weightedTotalDegree v (zp D)≤n)
  (hj:weightedTotalDegree v (zp J)≤n)(hu:degreeOf 0 Q≤b):
  weightedTotalDegree v (liftAt D J b Q)≤b*n+weightedTotalDegree v Q:=by
 have h₀:=Nat.eq_zero_of_le_zero ((nqx _).trans (r7W D).le)
 have hl:weightedTotalDegree v (zp D*nrN+zp J)≤n+v 0:=by
  refine(nrP ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
   (hj.trans (Nat.le_add_right ..)))
  exact Nat.add_le_add hd (le_of_eq (nrR _ _))
 conv_lhs=>rw[Q.as_sum,map_sum]
 apply k1w
 intro d h
 have hh:=degreeOf_le_iff.mp hu d h
 change weightedTotalDegree v (r6z _ (pad _ b _))≤_
 rw[r6V,map_mul,r6A _ (r6K h₀ _)]
 refine(weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
  ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
  (r7K v hl d (Q.coeff d))).trans ?_)
 rw[←add_assoc,←add_mul,Nat.sub_add_cancel hh]
 exact Nat.add_le_add_left (Finset.le_sup h) _
theorem r7H(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈aha b w S):liftAt D J b Q∈aha b w (S+b*E):=by
 by_cases hn:Q=0
 · rw[hn,map_zero]
   exact Submodule.zero_mem _
 obtain⟨hu,hv,hz⟩:=nuf hq hn
 have h₀:=(nqx Q).trans hu
 refine nug ?_ ?_ ?_
 · refine(r7I _ (r7W D).le (r7W J).le h₀).trans ?_
   rwa[mul_zero,zero_add]
 · rw[←weightedTotalDegree_piSingle]
   refine(r7I _ (r7X _ (by simp[Pi.single_apply]) D).le
    (r7X _ (by simp[Pi.single_apply]) J).le h₀).trans ?_
   rwa[mul_zero,zero_add,weightedTotalDegree_piSingle]
 · rw[←weightedTotalDegree_piSingle]
   refine(r7I _ (D:=D) (J:=J) (n:=E) ?_ ?_ h₀).trans_lt ?_
   · rw[weightedTotalDegree_piSingle]
     exact(r7V D).trans hd
   · rw[weightedTotalDegree_piSingle]
     exact(r7V J).trans hj
   · rw[weightedTotalDegree_piSingle,add_comm]
     exact Nat.add_lt_add_right hz _
end
end a6F
end a6H
end a6I
end
/- QuartzMissContact -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
set_option profiler true
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open Module
namespace a6F
open Congruence ajz.r7o Germ avX
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
 {A:Frame}{z:L}
def origin:Frame:=⟨0,0,0⟩
theorem r7O(P:Panel):origin.shift P=scale P:=by
 have he:origin.shift=scale:=by
  ext i:1
  fin_cases i<;>simp[origin,Frame.center,Frame.nqP,nrN,a9b,nrO,nrS]
 rw[he]
theorem r7L(hf:f.eval 0=0)(hp:a9b^m∣scale Q)(z:L):
  Polynomial.X^m∣sample f z Q:=by
 have hh:origin.hit f z:=by simp[origin,Frame.hit,Frame.c,hf]
 simpa[origin] using origin.a7c hh (show a9b^m∣origin.shift Q by rwa[r7O])
theorem r7G(hu:degreeOf 0 Q≤b)(hd:D.eval z≠0)
  (hf:D.eval z*f.eval 0=J.eval z)
  (hp:a9b^m∣scale (liftAt D J b Q)):
  Polynomial.X^m∣sample f z Q:=by
 let g:=f-Polynomial.C (f.eval 0)
 have hg:g.eval 0=0:=by rw[show g=f-Polynomial.C (f.eval 0) from rfl,Polynomial.eval_sub,Polynomial.eval_C,sub_self]
 have he:=(r7B hu g z D J).resolve_right hd
 have hz:J.eval z/D.eval z=f.eval 0:=(div_eq_iff hd).mpr
  (hf.symm.trans (mul_comm ..))
 have hv:g.derivative=f.derivative:=by rw[show g=f-Polynomial.C (f.eval 0) from rfl,map_sub,Polynomial.derivative_C,sub_zero]
 rw[hz,show g+Polynomial.C (f.eval 0)=f from sub_add_cancel ..,hv] at he
 have hh:=r7L hg hp z
 rw[he] at hh
 have hs:IsUnit (Polynomial.C (D.eval z)^b):=
  ((isUnit_iff_ne_zero.mpr hd).map Polynomial.C).pow _
 exact(hs.dvd_mul_left).mp hh
def r7P(A:Frame)(P:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (liftAt (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem r7J(hu:a7P Q≤b)(h:dcu (A.move P))(hs:sample f z P=0)
  (hm:¬A.hit f z)(hd:(top (A.move P)).eval z≠0)
  (hp:a9b^m∣scale (r7P A P b Q)):
  (Polynomial.X-Polynomial.C A.α)^m∣sample f z Q:=by
 apply a8E
 rw[←aCr]
 exact r7G (J:=line (A.move P)) (Q:=A.move Q) (f:=delta A f z)
  ((nqx _).trans ((A.a8h _).trans hu)) hd
  (by rw[r7v];exact r7N h hs hm) hp
theorem r7Q(he:degreeOf 3 P+4≤E)(hu:a7P P≤4)
  (hq:Q∈aha b w S)(A:Frame):
  r7P A P b Q∈aha b w (S+b+b*E):=by
 have hz:=(A.a8j P).trans ((Nat.add_le_add_left hu _).trans he)
 exact r7H (D:=top (A.move P)) (J:=line (A.move P))
  ((r7n.r7w _ 4 0 0).trans hz) ((r7n.r7w _ 2 1 1).trans hz)
  (A.a8l hq)
end a6F
end a6H
end a6I
end
/- QuartzMissGate -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open Module
namespace a6F
open Congruence ajz.r7o Germ avX
variable{P Q:Panel}{b w m u n k S h E r μ ν:ℕ}
  {A:I→Frame}{z:L}{q:I→ℕ}
def alt(n t:ℕ):=if n=4 then t else 0
def quartic(q:I→ℕ):=(univ.filter fun i=>q i=4).card
theorem r7u(q:I→ℕ):quartic q+cnt q 5=cnt q 4:=by
 unfold quartic cnt
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 split_ifs<;>omega
abbrev Report(q:I→ℕ) (b w S m:ℕ):=(i:I)→hub b w S (alt (q i) m)
instance (q:I→ℕ) (b w S m:ℕ):Module.Finite L (Report q b w S m):=by
 unfold Report
 infer_instance
theorem r7q(b w:ℕ):area b w 0=0:=
 Nat.eq_zero_of_le_zero ((bmE ..).trans (by rw[mul_zero,mul_zero]))
theorem r7M(q:I→ℕ)(b w S m:ℕ):
  finrank L (Report q b w S m)≤S*(quartic q*area b w m):=by
 let _:∀i:I,Module.Free L (hub b w S (alt (q i) m)):=fun i=>inferInstance
 rw[finrank_pi_fintype]
 refine(sum_le_sum (s:=univ) fun i _=>ntR b w S (alt (q i) m)).trans ?_
 rw[←mul_sum]
 apply Nat.mul_le_mul_left
 have ht (i:I):area b w (alt (q i) m)=if q i=4 then area b w m else 0:=by
  unfold alt
  split
  · rfl
  · exact r7q ..
 simp only[ht,←sum_filter,sum_const,smul_eq_mul,quartic,le_refl]
def gate(A:I→Frame)(q:I→ℕ)(he:degreeOf 3 P+4≤E)
  (hu:a7P P≤4)(b w S h m:ℕ):
  box b w S h →ₗ[L] Report q b w (S+b+b*E) m:=
 LinearMap.pi fun i=>
  ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
   ((r7P (A i) P b).comp (box b w S h).subtype))).codRestrict _
   fun Q=>nt6 (r7Q he hu (a6X Q.property) (A i)) _
theorem a7K{he:degreeOf 3 P+4≤E}{hu:a7P P≤4}
  {Q:box b w S h}(hz:gate A q he hu b w S h m Q=0)(i:I):
  a9b^(alt (q i) m)∣scale (r7P (A i) P b Q.val):=
 trim_zero.mp (congrArg Subtype.val (congrFun hz i))
end a6F
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzMissFailure -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open Module
namespace a6F
open Congruence ajz.r7o Germ avX
variable{P Q:Panel}{b w m u n k S h E r μ ν:ℕ}
  {A:I→Frame}{z:L}{q:I→ℕ}
section
variable{f:K→ Polynomial L}{Γ:Finset K}
def failure(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L)
  (i:I):=q i=4∧ ¬(A i).hit g z∧(top ((A i).move P)).eval z=0
def aJx(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L):=
 (univ.filter (failure P A q g z)).card
def bad(ν:ℕ)(P:Panel)(A:I→Frame)(q:I→ℕ)
  (f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun z=>ν<aJx P A q (f z) (label z)
theorem scD(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:a6K f Γ P)(i:I):
  (Γ.filter fun z=>failure P A q (f z) (label z) i).card ≤
   if 5≤ajz.sba.j95 q i then E else 0:=by
 by_cases hq:q i=4
 · rw[ite_eq_left (show 5≤ajz.sba.j95 q i by rw[ajz.sba.j95,hq])]
   have hm:=ready hi hu hv (A:=A i) ((pow_dvd_pow _ hq.ge).trans (hh.acv i))
   have hd:=((A i).a8j P).trans ((Nat.add_le_add_left hu _).trans he)
   rcases hm.nonempty with hn|hn
   · refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
      label.injective.injOn ?_).trans ((r7n.r7w ..).trans hd)
     intro z hz
     obtain⟨hz,_,hmiss,hzero⟩:=mem_filter.mp hz
     rw[←r7N hm (hf z hz) hmiss,hzero,zero_mul]
   · refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
      label.injective.injOn ?_).trans ((r7n.r7w ..).trans hd)
     exact fun _ hz=>(mem_filter.mp hz).2.2.2
 · simp[failure,hq]
theorem nk7(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:a6K f Γ P)(ν:ℕ):
  (ν+1)*(bad ν P A q f Γ).card≤cnt q 4*E:=by
 rw[←ajz.sba.sbi]
 exact rWa Γ (ajz.sba.j95 q)
  (fun z=>failure P A q (f z) (label z)) (scD hi hu hv he hh hf)
end
/- QuartzMissCredit -/
section
variable{f:Polynomial L}
def asW(n m u r:ℕ):=(m+if 5≤n then u else 0)+alt n r
def aXv(q:I→ℕ)(b w m u r:ℕ):Scheme:=
 ⟨b,w,fun i=>asW (q i) m u r⟩
def weight(P:Panel)(A:I→Frame)(q:I→ℕ)(f:Polynomial L)(z:L)
  (m u r:ℕ)(i:I):=
 (if (A i).hit f z then (m+if 5≤q i then u else 0) else 0) +
  if failure P A q f z i then 0 else alt (q i) r
theorem balance(P:Panel)(A:I→Frame)(q:I→ℕ)(f:Polynomial L)(z:L)
  (b w m u r:ℕ):
  (av2 q b w m u).amv A f z+r*quartic q =
   (∑i,weight P A q f z m u r i)+r*aJx P A q f z:=by
 unfold Scheme.amv quartic aJx
 rw[Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,
  ←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 by_cases h:failure P A q f z i
 · simp[weight,av2,h,h.1]
 · by_cases he:q i=4<;>simp[weight,av2,h,alt,he]
theorem amv(hs:target≤ score A f z)(hl:lost₄ A f z q≤μ)
  (hr:aJx P A q f z≤ν)(m u r:ℕ):
  m*target+u*(cnt q 5-μ)+r*(quartic q-ν) ≤
   ∑i,weight P A q f z m u r i:=by
 rw[Nat.mul_sub r]
 apply rWm (balance P A q f z 0 0 m u r) (rWn hs hl 0 0 m u)
  (Nat.mul_le_mul_left r hr)
 exact Nat.mul_le_mul_left _ (card_le_card fun i hi=>
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
theorem order(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)(he:sample f z P=0)(hq:a7P Q≤b)
  (ht:trained₄ A q (aXv q b w m u r) P Q)
  (hg:∀i,a9b^(alt (q i) r)∣scale (r7P (A i) P b Q))(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(weight P A q f z m u r i)∣sample f z Q:=by
 by_cases hm:(A i).hit f z
 · obtain⟨M,hM⟩:=ht i
   have hx:=(A i).a7c hm hM
   rw[map_sub,map_mul,he,zero_mul,sub_zero] at hx
   rw[weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
    fun h=>h.2.1 hm)]
   exact hx
 · by_cases h₄:q i=4
   · by_cases hd:(top ((A i).move P)).eval z=0
     · rw[weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
        zero_add,pow_zero]
       exact one_dvd _
     · rw[weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
        fun h=>hd h.2.2),zero_add]
       exact r7J hq (ready hi hu hv ((pow_dvd_pow _ h₄.ge).trans (hh.acv i)))
        he hm hd (hg i)
   · simp[weight,hm,alt,h₄]
end
end a6F
end a6H
end a6I
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open Module
namespace a6F
open Congruence ajz.r7o Germ avX
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
namespace Fibre
/-- Pad by total degree in the two jet coordinates. -/
def scG(F:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L
  (fun d=>F^(b-(d 0+d 1))*monomial d 1)
theorem scH(F:Panel)(b:ℕ)(d:Exp)(a:L):
  scG F b (monomial d a)=F^(b-(d 0+d 1))*monomial d a:=by
 have ho:scG F b (monomial d 1)=F^(b-(d 0+d 1))*monomial d 1:=by
  simpa only[scG,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
    (fun d=>F^(b-(d 0+d 1))*monomial d 1) d
 have he:monomial d a=a•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,ho,mul_smul_comm]
def lower(D J:Polynomial L)(b:ℕ):Panel →ₗ[L] Panel:=
 (r6z (nrN+zp J)).toLinearMap.comp (scG (zp D) b)
def aba(D:Polynomial L):Panel →ₐ[L] Panel:=
 bind₁ ![zp D*nrN,zp D*nrO,a9b,nrS]
@[simp] theorem scM (D:Polynomial L) (a:L):
  aba D (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem scN (D:Polynomial L) (i:Fin 4):
  aba D (MvPolynomial.X i)= ![zp D*nrN,zp D*nrO,a9b,nrS] i:=bind₁_X_right ..
@[simp] theorem scO (D:Polynomial L):aba D nrN=zp D*nrN:=scN ..
@[simp] theorem scP (D:Polynomial L):aba D nrO=zp D*nrO:=scN ..
@[simp] theorem scQ (D:Polynomial L):aba D a9b=a9b:=scN ..
@[simp] theorem scR (D:Polynomial L):aba D nrS=nrS:=scN ..
@[simp] theorem scS (D J:Polynomial L):aba D (zp J)=zp J:=by
 induction J using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ]
 | monomial n a=>rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,r7U,r7T,
   map_mul,map_pow,scR,scM]
@[simp] theorem scL (D:Polynomial L):scale (zp D)=zp D:=by
 induction D using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ]
 | monomial n a=>rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,r7U,r7T,
   map_mul,map_pow,nrA,nrt]
theorem commutes(D:Polynomial L)(Q:Panel):
  aba D (scale Q)=scale (aba D Q):=by
 suffices (aba D).comp scale=scale.comp (aba D) by
  exact DFunLike.congr_fun this Q
 ext i:1
 fin_cases i<;>simp[nrN,nrO,a9b,nrS]<;>ring
theorem scK(hu:a7P Q≤b):
  aba D (lower D J b Q)=liftAt D J b Q:=by
 rw[Q.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hm:=nqS.mp hu d hd
 have h₀:=Nat.eq_zero_of_le_zero ((nqx _).trans (r7W D).le)
 change aba D (r6z _ (scG _ _ _))=r6z _ (pad _ _ _)
 rw[scH,r6V,map_mul (r6z _),map_mul (r6z _),
  r6A _ (r6K h₀ _),r6A _ (r6K h₀ _),
  r6B,r6B]
 simp only[map_mul,map_pow,map_add,scS,scO,scP,scQ,scR,scM,
  mul_pow]
 have he:b-d 0=b-(d 0+d 1)+d 1:=by omega
 rw[he,pow_add]
 ring
def cost(E:ℕ):Fin 4→ℕ:= ![E,E,0,1]
theorem scU(D:Polynomial L)(E:ℕ):
  weightedTotalDegree (cost E) (zp D)≤D.natDegree:=by
 conv_lhs=>rw[D.as_sum_range_C_mul_X_pow,map_sum]
 apply k1w
 intro i hi
 rw[map_mul,r7T,map_pow,r7U]
 refine(weightedTotalDegree_mul_le ..).trans
  ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans ?_)
 rw[weightedTotalDegree_C,nrR,show cost E 3=1 by rfl,mul_one,zero_add]
 exact Nat.le_of_lt_succ (mem_range.mp hi)
theorem scF(v:Fin 4→ℕ)(hd:weightedTotalDegree v (zp D)≤n)
  (hj:weightedTotalDegree v (zp J)≤v 0)
  (hw:∀d∈Q.support,(b-(d 0+d 1))*n+Finsupp.weight v d≤ m):
  weightedTotalDegree v (lower D J b Q)≤ m:=by
 have h₀:=Nat.eq_zero_of_le_zero ((nqx _).trans (r7W D).le)
 have hl:weightedTotalDegree v (nrN+zp J)≤0+v 0:=by
  rw[zero_add]
  exact(nrP ..).trans (max_le (nrR _ _).le hj)
 conv_lhs=>rw[Q.as_sum,map_sum]
 apply k1w
 intro d he
 change weightedTotalDegree v (r6z _ (scG _ _ _))≤_
 rw[scH,map_mul,r6A _ (r6K h₀ _)]
 refine(weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
  ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
  (r7K v hl d (Q.coeff d))).trans ?_)
 rw[mul_zero,zero_add]
 exact hw d he
theorem scE(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈aha b w S):
  ∀d∈(lower D J b Q).support,d 0+d 1≤b∧d 1≤w ∧
   d 3<S+(b-(d 0+d 1))*E:=by
 have h₀:a7P (lower D J b Q)≤b:=by
  refine scF _ (r7W D).le ((r7W J).le.trans (Nat.zero_le _)) ?_
  intro d h
  rw[mul_zero,zero_add,nqN]
  simpa using (a8c.mp hq d h).1
 have h₁:degreeOf 1 (lower D J b Q)≤w:=by
  rw[←weightedTotalDegree_piSingle]
  refine scF _ (r7X _ (by simp[Pi.single_apply]) D).le
   ((r7X _ (by simp[Pi.single_apply]) J).le.trans (Nat.zero_le _)) ?_
  intro d h
  rw[mul_zero,zero_add,nqN]
  simpa[Pi.single_apply] using (a8c.mp hq d h).2.1
 have h₃:weightedTotalDegree (cost E) (lower D J b Q)≤S+b*E-1:=by
  refine scF _ ((scU D E).trans hd) ((scU J E).trans hj) ?_
  intro d h
  obtain⟨hu,_,hz⟩:=a8c.mp hq d h
  have ha:=congrArg (· * E) (Nat.sub_add_cancel hu)
  rw[nqN]
  simp[cost]
  rw[Nat.add_mul (b-(d 0+d 1)),Nat.add_mul] at ha
  omega
 intro d h
 have hl:=nqS.mp h₀ d h
 refine⟨hl,degreeOf_le_iff.mp h₁ d h,?_⟩
 have ht:=(show Finsupp.weight (cost E) d≤_ from Finset.le_sup h).trans h₃
 rw[nqN] at ht
 have he:=congrArg (· * E) (Nat.sub_add_cancel hl)
 rw[Nat.add_mul (b-(d 0+d 1)),Nat.add_mul] at he
 have hs:0<S:=by
  by_contra! he'
  have hn:Q=0:=by
   by_contra hne
   obtain⟨e,he⟩:=support_nonempty.mpr hne
   exact(a8c.mp hq e he).2.2.not_ge (by omega)
  simp[hn] at h
 simp[cost] at ht
 omega
/-- Each total degree uses a different number of coefficient slots. -/
abbrev hOd(b w S E m:ℕ):=
 (l:Fin (b+1))×(j:Fin (min l.val w+1)) ×
  Fin (d4D w m l j)×Fin (S+(b-l.val)*E)
def space(b w S E m:ℕ):Submodule L (Panel ⧸ nqw m):=
 LinearMap.range (mix fun i:hOd b w S E m=>
  trim m (m8W i.1 (min i.1 w) i.2.1 i.2.2.1 i.2.2.2))
instance (b w S E m:ℕ):Module.Finite L (space b w S E m):=by
 unfold space
 infer_instance
def aln(b w m:ℕ):= ∑l∈range (b+1),
 ∑j∈range (min l w+1),l*d4D w m l j
theorem card(b w S E m:ℕ):
  Fintype.card (hOd b w S E m)+E*aln b w m=(S+b*E)*area b w m:=by
 simp only[hOd,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[aln,area,mul_sum,mul_sum,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,
  ←sum_add_distrib]
 refine sum_congr rfl fun l _=> ?_
 rw[mul_sum,mul_sum,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,←sum_add_distrib]
 refine sum_congr rfl fun j _=> ?_
 have h:=Nat.le_of_lt_succ l.isLt
 change d4D w m l j*(S+(b-l.val)*E)+E*(l.val*d4D w m l j) =
  (S+b*E)*d4D w m l j
 rw[show S+b*E=S+(b-l.val)*E+l.val*E by
  rw[add_assoc,←add_mul,Nat.sub_add_cancel h]]
 ring
theorem rank(b w S E m:ℕ):
  finrank L (space b w S E m)+E*aln b w m≤(S+b*E)*area b w m:=by
 rw[←card]
 exact Nat.add_le_add_right ((LinearMap.finrank_range_le _).trans (finrank_pi L).le) _
variable{l j r:ℕ}
theorem nup(hl:l≤b)(hj:j≤ min l w)(hk:k<S+(b-l)*E)(a:ℕ):
  trim m (m8W l (min l w) j a k)∈space b w S E m:=by
 by_cases ha:a<d4D w m l j
 · exact ntS _ (⟨⟨l,Nat.lt_succ_of_le hl⟩,⟨j,Nat.lt_succ_of_le hj⟩,
    ⟨a,ha⟩,⟨k,hk⟩⟩:hOd b w S E m)
 · have hx:m≤a+(l-min l w)+2*j:=by unfold d4D at ha;omega
   have he:a9b^m∣m8W l (min l w) j a k:=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
     (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
   rw[trim_zero.mpr he]
   exact Submodule.zero_mem _
theorem scT(hl:l≤b)(hj:j≤r)(hr:r≤ min l w)
  (hk:k<S+(b-l)*E)(a:ℕ):
  trim m (m8W l r j a k)∈space b w S E m:=by
 obtain⟨n,hn⟩:=Nat.exists_eq_add_of_le hr
 clear hr
 induction n generalizing j r a with
 | zero=>
  simp only[add_zero] at hn
  subst r
  exact nup hl hj hk a
 | succ n ih=>
  have hb:r<l:=by omega
  rw[nuq hj hb,map_sub]
  exact Submodule.sub_mem _ (ih (by omega:j≤r+1) _ (by omega))
   (ih (by omega:j+1≤r+1) _ (by omega))
theorem aDU(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈aha b w S)(m:ℕ):
  trim m (scale (lower D J b Q))∈space b w S E m:=by
 rw[(lower D J b Q).as_sum,map_sum,map_sum]
 refine Submodule.sum_mem _ fun d h=> ?_
 obtain⟨hu,hv,hz⟩:=scE hd hj hq d h
 rw[nt7,map_smul]
 exact Submodule.smul_mem _ _
  (scT hu (Nat.zero_le _) (le_min (Nat.le_add_left ..) hv) hz _)
abbrev Data(q:I→ℕ) (b w S E m:ℕ):=
 (i:I)→space b w (S+b) E (alt (q i) m)
instance (q:I→ℕ) (b w S E m:ℕ):Module.Finite L (Data q b w S E m):=by
 unfold Data
 infer_instance
def charge(q:I→ℕ)(b w S E m:ℕ):=
 (S+b+b*E)*(quartic q*area b w m)-E*(quartic q*aln b w m)
theorem total(q:I→ℕ)(b w S E m:ℕ):
  finrank L (Data q b w S E m)≤charge q b w S E m:=by
 let _:∀i:I,Module.Free L (space b w (S+b) E (alt (q i) m)):=fun i=>inferInstance
 have ha (i:I):area b w (alt (q i) m)=if q i=4 then area b w m else 0:=by
  unfold alt
  split
  · rfl
  · exact r7q ..
 have hs (i:I):aln b w (alt (q i) m)=if q i=4 then aln b w m else 0:=by
  unfold alt
  split
  · rfl
  · have hz (l j:ℕ):d4D w 0 l j=0:=by unfold d4D;omega
    simp[aln,hz]
 have hx:=sum_le_sum (s:=univ) (fun (i:I) _=>rank b w (S+b) E (alt (q i) m))
 rw[sum_add_distrib,←mul_sum,←mul_sum] at hx
 simp only[ha,hs,←sum_filter,sum_const,smul_eq_mul,quartic] at hx
 rw[finrank_pi_fintype,charge]
 exact Nat.le_sub_of_add_le hx
def projection(A:Frame)(P:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (lower (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem agE(he:degreeOf 3 P+4≤E)(hu:a7P P≤4)
  (hq:Q∈aha b w S)(A:Frame)(m:ℕ):
  trim m (scale (projection A P b Q))∈space b w (S+b) E m:=by
 have hz:=(A.a8j P).trans ((Nat.add_le_add_left hu _).trans he)
 exact aDU ((r7n.r7w _ 4 0 0).trans hz) ((r7n.r7w _ 2 1 1).trans hz)
  (A.a8l hq) _
def ak5(A:I→Frame)(q:I→ℕ)(he:degreeOf 3 P+4≤E)
  (hu:a7P P≤4)(b w S h m:ℕ):
  box b w S h →ₗ[L] Data q b w S E m:=
 LinearMap.pi fun i=>
  ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
   ((projection (A i) P b).comp (box b w S h).subtype))).codRestrict _
   fun Q=>agE he hu (a6X Q.property) (A i) _
theorem scJ(A:Frame)(hb:a7P Q≤b):
  aba (top (A.move P)) (scale (projection A P b Q))=scale (r7P A P b Q):=by
 rw[commutes]
 exact congrArg (fun R:Panel=>scale R) (scK (Q:=A.move Q) (b:=b)
  (D:=top (A.move P)) (J:=line (A.move P)) ((A.a8h Q).trans hb))
theorem scI{A:I→Frame}{q:I→ℕ}
  {he:degreeOf 3 P+4≤E}{hu:a7P P≤4}
  {Q:box b w S h}(hz:ak5 A q he hu b w S h m Q=0)(i:I):
  a9b^(alt (q i) m)∣scale (r7P (A i) P b Q.val):=by
 have hg:a9b^(alt (q i) m)∣scale (projection (A i) P b Q.val):=
  trim_zero.mp (congrArg Subtype.val (congrFun hz i))
 have ht:=map_dvd (aba (top ((A i).move P))) hg
 have hb:a7P Q.val≤b:=
  nqS.mpr fun d hd=>(mem_box.mp Q.property d hd).1
 rw[map_pow,scQ,scJ (A i) hb] at ht
 exact ht
end Fibre
end a6F
end a6H
end a6I
end
/- QuartzMissTrain -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open Module
namespace a6F
open Congruence ajz.r7o Germ avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
def depth(q:I→ℕ)(m u l k a μ ν:ℕ):=
 m*target+u*(cnt q 5-μ)+l*(quartic q-ν)+k*a
def fee(q:I→ℕ)(b v S l E:ℕ):=
 Fibre.charge q b v S E l
theorem nun{A:I→Frame}{J:Switch}(hJ:a6E J a)
  (hi:Irreducible P)(hj:a7P P=4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (hb:Bounds (aXv q b v m u l) P k S h)
  (hc:fits P (aXv q b v m u l) q S h a k (fee q b v S l E)):
  ∃Q∈box b v S h, ¬P∣Q∧trained₄ A q (aXv q b v m u l) P Q ∧
   residue J P Q b k∧ ∀i,a9b^(alt (q i) l)∣scale (r7P (A i) P b Q):=by
 have hd:=Fibre.total q b v S E l
 obtain⟨Q,hnd,ht,hr,hg⟩:= @Congruence.nun P a k S J h (aXv q b v m u l) q A hJ hi hj hv hh hb
  (Fibre.Data q b v S E l) inferInstance inferInstance inferInstance
  (Fibre.ak5 A q he hj.le b v S h l) (lt_of_le_of_lt (Nat.add_le_add_left hd _) hc)
 exact⟨Q,Q.property,hnd,ht,hr,Fibre.scI hg⟩
theorem fixed(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (ha:Function.Injective fun i=>(frame r B V F w i).α)
  (hz:z∈t)(hi:Irreducible P)(hj:a7P P=4)(hv:degreeOf 1 P=1)
  (hex:Exact (frame r B V F w) P q)
  (he:sample (raw f z) (label z) P=0)(hq:a7P Q≤b)
  (ht:trained₄ (frame r B V F w) q (aXv q b v m u l) P Q)
  (hr:residue (dQK B V F w) P Q b k)
  (hg:∀i,a9b^(alt (q i) l)∣scale (r7P (frame r B V F w i) P b Q))
  (hl:lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:aJx P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hx:a6H.ht Q<depth q m u l k a μ ν):sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hd:=aJ2 hr (a6Q hh ho).toBase (nvF hh ho hz)
  (r7r hh hz _) hj hq he
 rw[nvG hh] at hd
 have hy:=r7y ha (ho.degree hh hz) hn hd (nvU (hh.safe z hz))
  _ (order hi hj.le hv hex he hq ht hg)
 rw[nvV,hh.height z hz] at hy
 exact hx.not_ge ((Nat.add_le_add_right (amv (ho.akt hh hz) hl hm _ _ _) _).trans hy)
end a6F
end a6H
end a6I
end
end
