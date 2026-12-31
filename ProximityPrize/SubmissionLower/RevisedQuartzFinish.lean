import ProximityPrize.SubmissionLower.RevisedSky077
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBiformCenter -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
namespace Biform
variable{M N:Band}{u v:Poly}{j k n m:ℕ}
section
open Link (radius knot)
variable(W:Root P (label y))
section
def axis:Band:=Polynomial.C W.N+Polynomial.C W.Q*Polynomial.X
theorem axis_eval(u:Poly):(axis W).eval u=W.adjust u:=by
 simp[axis,Root.adjust]
def project(n:ℕ)(M:Band):Poly:=
 ∑i∈M.support,M.coeff i*(-W.N)^i*W.Q^(n-i)
theorem project_bound(hM:M.natDegree≤n)(h:Small M m):
  (project W n M).natDegree≤ m+n*radius W:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi=> ?_
 have hx:=h i (Polynomial.mem_support_iff.mp hi)
 have hi':=(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
 obtain⟨h₁,h₂⟩:=Link.radius_eq W
 refine Polynomial.natDegree_mul_le.trans
  ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_pow,Polynomial.natDegree_neg]
 have hu:=Nat.mul_le_mul_left i h₁
 have hv:=Nat.mul_le_mul_left (n-i) h₂
 rw[Nat.mul_add] at hu
 have he:i*radius W+(n-i)*radius W=n*radius W:=by
  rw[←Nat.add_mul,Nat.add_sub_of_le hi']
 omega
theorem axis_term(u:Poly)(hi:j≤n):
  axis W∣Polynomial.C W.Q^n*(Polynomial.C u*Polynomial.X^j) -
   Polynomial.C (u*(-W.N)^j*W.Q^(n-j)):=by
 have hh:axis W∣(Polynomial.C W.Q*Polynomial.X)^j -
   (Polynomial.C (-W.N):Band)^j:=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[map_neg,sub_neg_eq_add,add_comm]
  exact dvd_refl _
 have hm:(Polynomial.C W.Q:Band)^n=Polynomial.C W.Q^j*Polynomial.C W.Q^(n-j):=by
  rw[←pow_add,Nat.add_sub_of_le hi]
 rw[hm,map_mul,map_mul,map_pow,map_pow]
 convert dvd_mul_of_dvd_right hh (Polynomial.C u*Polynomial.C W.Q^(n-j)) using 1
 rw[mul_pow]
 ring
theorem axis_remainder(hM:M.natDegree≤n):
  axis W∣Polynomial.C W.Q^n*M-Polynomial.C (project W n M):=by
 unfold project
 conv_rhs=>lhs;rhs;rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum,mul_sum,←sum_sub_distrib]
 refine Finset.dvd_sum fun i hi=>axis_term W _ ?_
 exact(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
end

/- QuartzBiformDivide -/
section
theorem coprime_axis:IsRelPrime (axis W) (Polynomial.C W.Q):=by
 intro D ha hd
 have hs:=Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr W.q_ne)
 rw[Polynomial.natDegree_C] at hs
 have he:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs)
 rw[he] at ha hd ⊢
 apply IsUnit.map
 refine W.primitive ?_ ?_
 · simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd 0
 · simpa[axis] using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp ha 0
theorem axis_degree:(axis W).natDegree=1:=by
 rw[axis,Polynomial.natDegree_add_eq_right_of_natDegree_lt,Polynomial.natDegree_C_mul_X _ W.q_ne]
 rw[Polynomial.natDegree_C,Polynomial.natDegree_C_mul_X _ W.q_ne]
 decide
theorem axis_nonzero:axis W≠0:=by
 intro h
 have he:=axis_degree W
 rw[h,Polynomial.natDegree_zero] at he
 contradiction
theorem axis_dvd(hM:M.natDegree≤n)(h:project W n M=0):axis W∣M:=by
 have he:=axis_remainder W hM
 rw[h,map_zero,sub_zero] at he
 exact(coprime_axis W).pow_right.dvd_of_dvd_mul_left he
theorem project_mod(hM:M.natDegree≤n)(u:Poly):
  W.adjust u∣W.Q^n*M.eval u-project W n M:=by
 have he:=map_dvd (Polynomial.evalRingHom u) (axis_remainder W hM)
 simpa only[Polynomial.coe_evalRingHom,axis_eval,Polynomial.eval_sub,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_C] using he
theorem project_good{A:Frame}(hM:M.natDegree≤n)(hg:W.Good A)
  (hk:1≤k)(h:∀f,A.hit f (label y)→knot A^k∣M.eval f):
  knot A^k∣project W n M:=by
 obtain⟨f,hf,hh⟩:=W.right_lift A hg hk
 apply(dvd_sub_right (dvd_mul_of_dvd_right (h f hf) (W.Q^n))).mp
 exact hh.trans (project_mod W hM f)
theorem project_vertical{t:Poly}(hd:Polynomial.C t∣M):
  t∣project W n M:=by
 refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
 exact(Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd i
end

/- QuartzBiformQuotient -/
section
theorem Low.useFactor(h:Low u (j+k) n)(hv:v.natDegree≤k):Low (v*u) j n:=by
 intro he
 have:=h (right_ne_zero_of_mul he)
 exact(Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.dropFactor(h:Low (v*u) j n)(hv:v≠0):Low u (j+v.natDegree) n:=by
 intro he
 have hh:=h (mul_ne_zero hv he)
 rw[Polynomial.natDegree_mul hv he] at hh
 omega
theorem axis_coeff(M:Band)(i:ℕ):
  (axis W*M).coeff (i+1)=W.N*M.coeff (i+1)+W.Q*M.coeff i:=by
 rw[axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
  Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
theorem axis_const(M:Band):
  (axis W*M).coeff 0=W.N*M.coeff 0:=by
 rw[axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
  Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero,add_zero]
theorem divide_small(h:Small (axis W*M) n)(i:ℕ):
  Low (M.coeff i) (i*d₀+(d₀+radius W)) n:=by
 let Ok (j:ℕ):=Low (M.coeff j) (j*d₀+(d₀+radius W)) n
 let S:=M.support.filter fun j=> ¬Ok j
 have hh (j:ℕ) (hj:¬Ok j):j∈S:=mem_filter.mpr
  ⟨Polynomial.mem_support_iff.mpr (fun he=>hj (fun hn=>(hn he).elim)),hj⟩
 by_contra hi
 have hs:S.Nonempty:=⟨i,hh i hi⟩
 obtain⟨hN,hQ⟩:=Link.radius_eq W
 by_cases he:W.Q.natDegree=radius W
 · let j:=S.max' hs
   have hj':Ok (j+1):=by
    by_contra hn
    exact Nat.not_succ_le_self j (le_max' S _ (hh _ hn))
   have h₁:=h (j+1)
   rw[axis_coeff] at h₁
   have h₂:=h₁.sub (Low.useFactor hj' hN)
   rw[add_sub_cancel_left] at h₂
   have h₃:=h₂.dropFactor W.q_ne
   rw[Nat.add_mul,one_mul,he,Nat.add_assoc] at h₃
   exact(mem_filter.mp (S.max'_mem hs)).2 h₃
 · have hv:W.N.natDegree=d₀+radius W:=by
    unfold Link.radius at *
    omega
   have hn:W.N≠0:=by
    intro hn
    rw[hn,Polynomial.natDegree_zero] at hv
    unfold d₀ at hv
    omega
   obtain⟨j,hj,hj'⟩:=S.exists_min_image id hs
   have h₁:=h j
   have h₂:Low (W.N*M.coeff j) (j*d₀) n:=by
    cases j with
    | zero=>rw[axis_const] at h₁;exact h₁
    | succ j=>
     have hj₀:Ok j:=by
      by_contra hne
      exact Nat.not_succ_le_self j (hj' j (hh j hne))
     have hj₁:Low (M.coeff j) ((j+1)*d₀+radius W) n:=by
      rw[Nat.add_mul,one_mul,Nat.add_assoc]
      exact hj₀
     rw[axis_coeff] at h₁
     have h₃:=h₁.sub (hj₁.useFactor hQ)
     rw[add_sub_cancel_right] at h₃
     exact h₃
   have h₃:=h₂.dropFactor hn
   rw[hv] at h₃
   exact(mem_filter.mp hj).2 h₃
theorem quotient(hM:M.natDegree≤j+1)(hn:M≠0)(hs:Small M n)
  (h:project W (j+1) M=0):∃J,M=axis W*J∧J≠0 ∧
   J.natDegree≤j∧Small J (n-(d₀+radius W))∧d₀+radius W≤n:=by
 obtain⟨J,hJ⟩:=axis_dvd W hM h
 have hne:=right_ne_zero_of_mul (hJ.symm.trans_ne hn)
 rw[hJ,Polynomial.natDegree_mul (axis_nonzero W) hne,axis_degree] at hM
 rw[hJ] at hs
 refine⟨J,hJ,hne,by omega,fun i hi=> ?_,?_⟩
 · exact Nat.le_sub_of_add_le (by rw[Nat.add_assoc];exact divide_small W hs i hi)
 · have:=divide_small W hs _ (Polynomial.leadingCoeff_ne_zero.mpr hne)
   omega
end
end
section
open Link (knot)
variable{A D:Frame}{z:L}

/- QuartzBiformVertical -/
section
def Vertical(A:Frame)(n:ℕ)(M:Band):=Polynomial.C (knot A^n)∣M
theorem vertical_iff:Vertical A n M↔ ∀i,knot A^n∣M.coeff i:=
 Polynomial.C_dvd_iff_dvd_coeff ..
theorem Vertical.eval(h:Vertical A n M)(f:Poly):knot A^n∣M.eval f:=by
 simpa only[Polynomial.coe_evalRingHom,Polynomial.eval_C] using
  (map_dvd (Polynomial.evalRingHom f) (show Polynomial.C _∣M from h))
theorem Vertical.projected(h:Vertical A n M)(W:Root P (label y))(j:ℕ):
  knot A^n∣project W j M:=project_vertical W h
theorem Vertical.weak(h:Vertical A n M)(hj:j≤n):Vertical A j M:=
 (map_dvd Polynomial.C (pow_dvd_pow (knot A) hj)).trans h
theorem vertical_base(h:∀x:L,knot A∣M.eval (Polynomial.C x)):
  Polynomial.C (knot A)∣M:=by
 have hm:M.map (Polynomial.evalRingHom A.α)=0:=by
  apply Polynomial.funext
  intro x
  have he:=Polynomial.eval_map_apply (p:=M) (Polynomial.evalRingHom A.α) (Polynomial.C x)
  simp only[Polynomial.coe_evalRingHom,Polynomial.eval_C] at he
  rw[he,Polynomial.eval_zero]
  exact Polynomial.dvd_iff_isRoot.mp (h x)
 refine(Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun i=>Polynomial.dvd_iff_isRoot.mpr ?_
 have hh:=congrArg (fun p:Poly=>p.coeff i) hm
 simpa only[Polynomial.IsRoot.def,Polynomial.coeff_map,Polynomial.coe_evalRingHom,Polynomial.coeff_zero] using hh
theorem vertical_of_eval(h:∀x:L,knot A^n∣M.eval (Polynomial.C x)):Vertical A n M:=by
 induction n generalizing M with
 | zero=>simp[Vertical]
 | succ n ih=>
  have hh:=vertical_base (A:=A) (M:=M) (fun x=>
   (dvd_pow_self (knot A) (Nat.succ_ne_zero n)).trans (h x))
  obtain⟨N,hn⟩:=hh
  rw[hn,Vertical,pow_succ',map_mul]
  refine mul_dvd_mul (dvd_refl _) (ih ?_)
  intro x
  have he:=h x
  rw[hn,pow_succ',Polynomial.eval_mul,Polynomial.eval_C] at he
  exact(mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero A.α)).mp he
def localize(A:Frame)(z:L)(M:Band):=
 (Polynomial.taylor (Polynomial.C (A.c z)) M).comp (Polynomial.C (knot A)*Polynomial.X)
def Thick(A:Frame)(z:L)(n:ℕ)(M:Band):=Vertical A n (localize A z M)
theorem thick(h:∀f,A.hit f z→knot A^n∣M.eval f):Thick A z n M:=by
 apply vertical_of_eval
 intro x
 rw[localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
  Polynomial.taylor_eval]
 apply h
 simp[Frame.hit,knot]
theorem Thick.hit(h:Thick A z n M)(hf:A.hit u z):knot A^n∣M.eval u:=by
 have hs:knot A∣u-Polynomial.C (A.c z):=by
  rw[knot,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,
   Polynomial.eval_C,show u.eval A.α=A.c z from hf,sub_self]
 obtain⟨v,hv⟩:=hs
 have he:=Vertical.eval h v
 rwa[localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
  Polynomial.taylor_eval,←hv,sub_add_cancel] at he
end

/- QuartzBiformThick -/
section
theorem strip{S:Type} [CommRing S][IsDomain S]{a b t:S}(ht:Prime t)
  (ha:¬t^(n+1)∣a)(h:t^(m+n)∣a*b):t^m∣b:=by
 induction n generalizing a with
 | zero=>
  rw[pow_one] at ha
  exact ht.pow_dvd_of_dvd_mul_left _ ha h
 | succ n ih=>
  by_cases he:t∣a
  · obtain⟨c,rfl⟩:=he
    apply ih (a:=c) (fun hd=>ha (by rw[pow_succ'];exact mul_dvd_mul_left _ hd))
    rw[←Nat.add_assoc,pow_succ',mul_assoc] at h
    exact(mul_dvd_mul_iff_left ht.ne_zero).mp h
  · exact ht.pow_dvd_of_dvd_mul_left _ he ((pow_dvd_pow _ (Nat.le_add_right ..)).trans h)
theorem vertical_strip(ha:¬Vertical A (n+1) M)(h:Vertical A (m+n) (M*N)):
  Vertical A m N:=by
 unfold Vertical at *
 rw[map_pow] at ha h ⊢
 exact strip (Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C _)) ha h
theorem axis_local(A:Frame)(z:L)(W:Root P (label y)):
  localize A z (axis W) =
   Polynomial.C (W.adjust (Polynomial.C (A.c z))) +
   Polynomial.C (W.Q*knot A)*Polynomial.X:=by
 rw[localize,axis,Root.adjust,map_add,Polynomial.taylor_mul,Polynomial.taylor_C,
  Polynomial.taylor_C,Polynomial.taylor_X,Polynomial.add_comp,Polynomial.C_comp,
  Polynomial.mul_comp,Polynomial.C_comp,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,
  map_add,map_mul,map_mul]
 ring
theorem Thick.drop{W:Root P (label y)}(h:Thick A (label y) (m+n) (axis W*N))
  (hn:(W.Good A∧n=1)∨(¬W.Good A∧n=0)):Thick A (label y) m N:=by
 have he:¬Vertical A (n+1) (localize A (label y) (axis W)):=by
  rw[axis_local,vertical_iff]
  rintro hh
  rcases hn with ⟨hg,rfl⟩|⟨hg,rfl⟩
  · have h₁:=hh 1
    simp only[Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero,ite_false,
     Polynomial.coeff_mul_X,Polynomial.coeff_C_zero,zero_add] at h₁
    rw[pow_succ] at h₁
    have h₂:=(mul_dvd_mul_iff_right (Polynomial.X_sub_C_ne_zero A.α)).mp h₁
    rw[pow_one] at h₂
    exact W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp h₂)
  · apply hg
    apply Polynomial.dvd_iff_isRoot.mp
    simpa[knot] using hh 0
 apply vertical_strip he
 unfold Thick localize at h
 rw[Polynomial.taylor_mul,Polynomial.mul_comp] at h
 exact h
theorem Thick.weak(h:Thick A z n M)(hj:j≤n):Thick A z j M:=
 Vertical.weak h hj
theorem Thick.terms(h:Thick A z n M)(i:ℕ)(hk:k+i≤n):
  knot A^k∣(Polynomial.taylor (Polynomial.C (A.c z)) M).coeff i:=by
 have hh:=vertical_iff.mp h i
 rw[localize,Polynomial.comp_C_mul_X_coeff] at hh
 have he:=(pow_dvd_pow _ hk).trans hh
 rw[pow_add] at he
 exact(mul_dvd_mul_iff_right (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero A.α))).mp he
theorem vertical_translate(u:Poly)(h:Vertical A n (Polynomial.taylor u M)):
  Vertical A n M:=by
 apply vertical_of_eval
 intro x
 have hd:=h.eval (Polynomial.C x-u)
 rwa[Polynomial.taylor_eval,sub_add_cancel] at hd
theorem Thick.vertical(h:Thick A z n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  Vertical A k M:=by
 apply vertical_translate (Polynomial.C (A.c z))
 rw[vertical_iff]
 intro i
 by_cases hi:i≤j
 · exact h.terms i (by omega)
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];omega)]
 exact dvd_zero _
end

/- QuartzBiformLeading -/
section
theorem top_taylor(hM:M.natDegree≤j)(u:Poly):
  (Polynomial.taylor u M).coeff j=M.coeff j:=by
 rcases hM.eq_or_lt with rfl|h
 · exact Polynomial.coeff_taylor_natDegree ..
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt h,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];exact h)]
def highest(u:Poly)(j:ℕ)(M:Band):=
 Polynomial.C (M.coeff j)*(Polynomial.X-Polynomial.C u)^j
theorem Thick.highest_term(h:Thick A z n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  Vertical A (k+1) (M-highest (Polynomial.C (A.c z)) j M):=by
 apply vertical_translate (Polynomial.C (A.c z))
 rw[vertical_iff,highest,map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
  Polynomial.taylor_pow,map_sub,Polynomial.taylor_X,Polynomial.taylor_C,add_sub_cancel_right]
 intro i
 rw[Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
 split
 · subst i
   rw[top_taylor hM,sub_self]
   exact dvd_zero _
 · rename_i hi
   rw[sub_zero]
   by_cases hl:i<j
   · exact h.terms i (by omega)
   rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];omega)]
   exact dvd_zero _
theorem Thick.boost(h:Thick A z n M)(hM:M.natDegree≤j)(hk:k+j≤n)
  (u:Poly)(hd:u.eval A.α≠A.c z)(he:knot A^(k+1)∣M.eval u):
  Vertical A (k+1) M:=by
 let t:=Polynomial.C (A.c z)
 have hh:=h.highest_term hM hk
 have hv:=hh.eval u
 rw[highest,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
  Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hv
 have hu:=(dvd_sub_right he).mp hv
 have hc:IsCoprime (knot A) (u-t):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh=>hd (by
   have he:=Polynomial.dvd_iff_isRoot.mp hh
   rw[Polynomial.IsRoot.def,Polynomial.eval_sub,show t.eval A.α=A.c z from Polynomial.eval_C,
    sub_eq_zero] at he
   exact he)
 have hm:=hc.pow.dvd_of_dvd_mul_right hu
 unfold Vertical at *
 exact(dvd_sub_left (dvd_mul_of_dvd_left (map_dvd Polynomial.C hm)
  ((Polynomial.X-Polynomial.C t)^j))).mp hh
theorem Vertical.sub{J:Band}(h:Vertical A k (M-J))(hj:Vertical A k J):
  Vertical A k M:=(dvd_sub_left hj).mp h
theorem Vertical.divide{W:Root P (label y)}(h:Vertical A k (axis W*M)):
  Vertical A k M:=by
 have h₀:¬Vertical A (0+1) (axis W):=by
  rw[vertical_iff]
  intro hh
  apply Polynomial.not_isUnit_X_sub_C A.α
  apply W.primitive
  · simpa[axis,knot] using hh 1
  · simpa[axis,knot] using hh 0
 exact vertical_strip h₀ h
end
end
end Biform
section
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}

/- QuartzBiformStation -/
section
structure Station(D:Mate W) (R:Entry P A q):Prop where
 main:xVar^q∣A.shift P
 line:Flank.line (A.move P)≠0→(Flank.line (A.move P)).eval (label y)≠0
namespace Station
variable(S:Station D R)
include S
theorem action:xVar^R.tag.main∣A.shift P:=by rw[R.main];exact S.main
theorem secondary(hs:R.tag.simple):
  R.D.c (label y)≠A.c (label y) ∧
   knot A^(R.tag.second+1)∣D.form.eval (Polynomial.C (R.D.c (label y))):=by
 have b:=R.branch hs
 have h₄:xVar^4∣A.shift P:=by
  have he:R.tag.main=4:=by rcases hs with h|h<;>rw[h]<;>rfl
  have h:=S.action
  rwa[he] at h
 have hd:=D.shares₄ h₄
 have hk:knot R.D=knot A:=by rw[knot,knot,R.same]
 have hh:D.Shares R.D 1:=by rwa[Mate.Shares,hk]
 refine⟨?_,?_⟩
 · exact sub_ne_zero.mp (right_ne_zero_of_mul ((b.root (label y)).trans_ne (S.line b.active)))
 · rw[←hk]
   exact D.hit_order hh R.action Polynomial.eval_C
omit S in
theorem fourth(ht:xVar^4∣A.shift P):
  Thick A (label y) 5 D.form∧Vertical A 1 D.form:=by
 have hh:Thick A (label y) 5 D.form:=
  thick (fun _=>D.hit_order (D.shares₄ ht) ht)
 exact⟨hh,hh.vertical D.degree Dp⟩
theorem twin(hs:R.tag.simple):Vertical A 2 D.form:=by
 have h₄:xVar^4∣A.shift P:=by
  have he:R.tag.main=4:=by rcases hs with h|h<;>rw[h]<;>rfl
  have h:=S.action
  rwa[he] at h
 obtain⟨hd,hm⟩:=S.secondary hs
 refine(fourth (D:=D) h₄).1.boost D.degree Dp _
  (by rwa[Polynomial.eval_C]) ?_
 refine(pow_dvd_pow _ ?_).trans hm
 rcases hs with h|h<;>rw[h]<;>decide
omit S in
theorem third(ht:xVar^3∣A.shift P)(hg:¬ W.Good A):
  Thick A (label y) 4 D.form∧Vertical A 1 D.form:=by
 have hs:=D.shares₃ hg ht
 refine⟨thick (fun _=>D.hit_order hs ht),?_⟩
 exact dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.1) _)
  (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.2) _)
omit S in
theorem fifth(ht:xVar^5∣A.shift P)(hg:¬ W.Good A):
  Thick A (label y) 7 D.form∧Vertical A 3 D.form:=by
 have hh:Thick A (label y) 7 D.form:=
  thick (fun _=>D.hit_order (D.shares₅ hg ht) ht)
 exact⟨hh,hh.vertical D.degree Dp⟩
end Station
end

/- QuartzBiformOrdinary -/
section
def pTest(D:Mate W):=W.R^3*Biform.project W 4 D.form
def pWeight:Tag→ℕ
 | .n₃=>3 | .mobile=>4 | .forced=>4 | .once=>5 | .twice=>5 | .five=>9 | _=>0
theorem pTest_bound(D:Mate W):(pTest D).natDegree≤4*d₀+5*(ht P-4*d₀):=by
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_pow]
 have h₀:=Biform.project_bound W D.degree D.small
 have h₁:=Link.radius_le W
 omega
namespace Station
variable(S:Station D R)
include S
theorem p_four(hh:R.tag.main=4):
  knot A^(if R.tag.simple then 5 else 4)∣pTest D:=by
 have ht:=S.action
 rw[hh] at ht
 have h₀:knot A^(1*3)∣W.R^3:=by
  rw[pow_mul]
  exact pow_dvd_pow_of_dvd (D.shares₄ ht).1 _
 split
 · rename_i hs
   rw[show 5=1*3+2 by decide,pow_add]
   exact mul_dvd_mul h₀ ((S.twin hs).projected W 4)
 · have hm:=mul_dvd_mul h₀ ((fourth (D:=D) ht).2.projected W 4)
   rw[←pow_add] at hm
   exact hm
theorem p_local:knot A^(pWeight R.tag)∣pTest D:=by
 have ht:=S.action
 by_cases hs:R.tag.main=4
 · have hw:pWeight R.tag=if R.tag.simple then 5 else 4:=by
    revert hs
    generalize R.tag=v
    cases v<;>simp[Tag.simple,Tag.main,pWeight]
   rw[hw]
   exact S.p_four hs
 by_cases hs':R.tag.main=5
 · have hw:pWeight R.tag=9:=by
    revert hs' hs
    generalize R.tag=v
    cases v<;>decide
   rw[hw]
   rw[hs'] at ht
   by_cases hg:W.Good A
   · have hd:=D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)
     rw[show 9=1*3+6 by decide,pow_add,pow_mul]
     exact mul_dvd_mul (pow_dvd_pow_of_dvd hd.1 _) (project_good W D.degree hg Dp
      (fun _=>D.hit_order hd ht))
   · rw[show 9=2*3+3 by decide,pow_add,pow_mul]
     exact mul_dvd_mul (pow_dvd_pow_of_dvd (D.shares₅ hg ht).1 _)
      ((fifth (D:=D) ht hg).2.projected W 4)
 by_cases h₃:R.tag.main=3
 · have hw:pWeight R.tag=3:=by
    revert h₃ hs' hs
    generalize R.tag=v
    cases v<;>decide
   rw[hw]
   rw[h₃] at ht
   by_cases hg:W.Good A
   · exact dvd_mul_of_dvd_right (project_good W D.degree hg Dp
      (fun _=>D.hit_order (D.shares₀ A) ht)) _
   · have h:=(D.shares₃ hg ht).1
     rw[pow_one] at h
     exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 3) _
 have hw:pWeight R.tag=0:=by
  revert h₃ hs' hs
  generalize R.tag=v
  cases v<;>decide
 rw[hw,pow_zero]
 exact one_dvd _
end Station
end
end
end

/- QuartzBiformPrice -/
section
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
def Ordinary:Prop:=
 (∑i,pWeight (R.tags i))+6*B.natDegree≤4*d₀+5*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀)(D:Mate U.T)(R:Cards C₀.P (frame r B V F w) C₀.q)
theorem station(i:I):Station D (R i):=⟨C₀.exact_order.vanish i,U.regular i⟩
theorem ordinary(hn:Biform.project U.T 4 D.form≠0):Ordinary C₀ R:=by
 have hp:pTest D≠0:=mul_ne_zero (pow_ne_zero _ U.T.r_ne) hn
 have hh:Sheet.lift B^6∣pTest D:=by
  rw[show 6=2*3 by decide,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd U.square _) _
 exact(debit hp hh (fun i=>pWeight (R.tags i)) (fun i=>(U.station D R i).p_local)
  C₀.grid.injective (lift_clean h.sites)).trans (pTest_bound D)
end Witness
end Fixed
end Shared
end
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}

/- QuartzBiformResidue -/
section
namespace Biform
variable{M N:Band}{u v:Poly}{j k n m:ℕ}
open Link (radius knot)
variable(W:Root P (label y))
theorem highest_degree(u:Poly)(M:Band)(j:ℕ):(highest u j M).natDegree≤j:=by
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
theorem project_sub(W:Root P (label y))(M N:Band)(n:ℕ):
  project W n (M-N)=project W n M-project W n N:=by
 have h (J:Band) (hJ:J.support⊆M.support ∪ N.support):
   project W n J =
    ∑i∈M.support ∪ N.support,J.coeff i*(-W.N)^i*W.Q^(n-i):=by
  refine Finset.sum_subset hJ fun i _ hi=> ?_
  rw[Polynomial.notMem_support_iff.mp hi,zero_mul,zero_mul]
 have hr:(M-N).support⊆M.support ∪ N.support:=by
  intro i hi
  rw[Finset.mem_union]
  by_contra! hn
  exact(Polynomial.mem_support_iff.mp hi) (by rw[Polynomial.coeff_sub,
   Polynomial.notMem_support_iff.mp hn.1,Polynomial.notMem_support_iff.mp hn.2,sub_zero])
 rw[h _ hr,h M subset_union_left,h N subset_union_right,←sum_sub_distrib]
 exact sum_congr rfl fun i _=>by rw[Polynomial.coeff_sub,sub_mul,sub_mul]
theorem project_highest(u:Poly)(M:Band)(j:ℕ):
  project W j (highest u j M)=M.coeff j*(-W.adjust u)^j:=by
 have he:axis W∣(Polynomial.C W.Q*(Polynomial.X-Polynomial.C u))^j -
   (Polynomial.C (-W.adjust u):Band)^j:=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[Root.adjust,map_neg,map_add,map_mul]
  convert dvd_refl (axis W) using 1
  unfold axis
  ring
 have h:=dvd_mul_of_dvd_left he (Polynomial.C (M.coeff j))
 have hh:=dvd_sub h (axis_remainder W (highest_degree u M j))
 have hc:axis W∣Polynomial.C (project W j (highest u j M) -
   M.coeff j*(-W.adjust u)^j):=by
  convert hh using 1
  rw[highest,map_sub,map_mul,map_pow,mul_pow]
  ring
 by_contra hn
 have:=Polynomial.natDegree_le_of_dvd hc (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hn))
 rw[axis_degree,Polynomial.natDegree_C] at this
 omega
variable{A:Frame}
theorem top_residue(h:Thick A (label y) n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  knot A^(k+1)∣project W j M-M.coeff j*(-W.adjust (Link.near A y))^j:=by
 have hh:=(h.highest_term hM hk).projected W j
 rw[project_sub,project_highest] at hh
 exact hh
theorem initial_residue(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^(k+1+1)∣A.shift P):
  knot A^k∣W.I₀-W.R*(2*W.adjust (Link.near A y)^3):=by
 have hh:A.hit (Link.near A y) (label y):=Polynomial.eval_C
 have hs:knot A^k∣sample (Link.near A y) (label y) (slope P):=
  A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ k)).trans (Root.slope_contact A ht))
 have hm:=A.contact_at hh (Root.mixed_contact A hv ht)
 rw[W.identity hu hv (Link.near A y),add_sub_cancel_right]
 exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _)
end Biform
end
section
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open Link (knot)
variable{M:Band}{n m j k:ℕ}

/- QuartzBiformCubic -/
section
structure Cubic(D:Mate W) where
 M:Band
 eqn:D.form=Biform.axis W*M
 nz:M≠0
 degree:M.natDegree≤3
 small:Small M (3*d₀+2*(ht P-4*d₀)-2*Link.radius W)
theorem initial_bound(W:Root P (label y))(hu:jdeg P=4):
  W.I₀.natDegree≤3*d₀+(ht P-4*d₀)+2*Link.radius W:=by
 have h₆:(6:Poly).natDegree≤0:=by simp
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hN:=(Link.radius_eq W).1
 have hQ:=(radius_eq W).2
 have hR:=radius_le W
 have hh:=quartic_ht hu
 have hI:W.I₀.natDegree≤3*d₀+(ht P-4*d₀)+2*Link.radius W:=by
  unfold Root.I₀
  apply deg_more
  · exact deg_both
     ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (coeff_slope hh (label y))).trans (by omega))
     ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (coeff_mixed hh (label y))).trans (by omega))
  · exact(deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
 exact hI
namespace Cubic
variable(J:Cubic D)
def p:=J.M.coeff 3
def middle:=Biform.project W 3 J.M
def test:=2*W.R*J.middle+J.p*W.I₀
theorem top_degree:J.p.natDegree≤2*(ht P-4*d₀)-2*Link.radius W:=by
 by_cases hh:J.p=0
 · rw[hh,Polynomial.natDegree_zero]
   exact Nat.zero_le _
 unfold p at *
 have h:=J.small 3 hh
 unfold d₀ at *
 omega
theorem mid_degree:J.middle.natDegree≤3*d₀+2*(ht P-4*d₀)+Link.radius W:=by
 have:=Link.radius_le W
 exact(Biform.project_bound W J.degree J.small).trans (by omega)
theorem test_degree(hu:jdeg P=4):
  J.test.natDegree≤3*d₀+3*(ht P-4*d₀):=by
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hR:=Link.radius_le W
 exact Link.deg_more ((Link.deg_mul (Link.deg_mul h₂ (le_refl _)) J.mid_degree).trans (by omega))
  ((Link.deg_mul J.top_degree (initial_bound W hu)).trans (by omega))
theorem thick_of_good(ht:xVar^n∣A.shift P)(hs:D.Shares A k)
  (hg:W.Good A)(hl:j+1≤n+k):Thick A (label y) j J.M:=by
 have hh:=thick (M:=D.form) (A:=A) (z:=label y) (fun _=>D.hit_order hs ht)
 rw[J.eqn] at hh
 exact(hh.weak hl).drop (Or.inl ⟨hg,rfl⟩)
theorem thick_of_bad(ht:xVar^n∣A.shift P)(hs:D.Shares A k)
  (hg:¬ W.Good A):Thick A (label y) (n+k) J.M:=by
 have hh:=thick (M:=D.form) (A:=A) (z:=label y) (fun _=>D.hit_order hs ht)
 rw[J.eqn] at hh
 exact Thick.drop (n:=0) hh (Or.inr ⟨hg,rfl⟩)
end Cubic
end

/- QuartzBiformCancellation -/
section
namespace Cubic
variable(J:Cubic D)
theorem top_div(h:Vertical A k J.M):knot A^k∣J.p:=vertical_iff.mp h 3
theorem middle_good(ht:xVar^n∣A.shift P)(hs:D.Shares A k)
  (hg:W.Good A)(hl:j+1≤n+k)(hj:1≤j):knot A^j∣J.middle:=
 Biform.project_good W J.degree hg hj (fun _=>(J.thick_of_good ht hs hg hl).hit)
theorem test_good(ht:xVar^(n+1)∣A.shift P)(hs:D.Shares A k)
  (hg:W.Good A)(hn:1≤n)(hj:j=0∨j+3≤n+k)
  (hm:m≤k+(n+k))(hm':m≤j+n):knot A^m∣J.test:=by
 have hx:knot A^(k+(n+k))∣2*W.R*J.middle:=by
  rw[pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) (J.middle_good ht hs hg (by omega) (by omega))
 have hp:knot A^j∣J.p:=by
  rcases hj with rfl|h
  · rw[pow_zero];exact one_dvd _
  exact J.top_div ((J.thick_of_good (j:=n+k) ht hs hg (by omega)).vertical J.degree h)
 refine dvd_add ((pow_dvd_pow _ hm).trans hx) ((pow_dvd_pow _ hm').trans ?_)
 rw[pow_add]
 exact mul_dvd_mul hp (W.contact A hg hn D.jet D.slope_cap ht)
theorem test_bad(ht:xVar^(n+1+1)∣A.shift P)(hs:D.Shares A k)
  (hg:¬ W.Good A)(hj:j+3≤n+1+1+k)
  (hm:m≤k+(j+1))(hm':m≤j+n):knot A^m∣J.test:=by
 have hh:=J.thick_of_bad ht hs hg
 have hp:=J.top_div (hh.vertical J.degree hj)
 have h₁:=Biform.top_residue W hh J.degree hj
 have h₂:=Biform.initial_residue W D.jet D.slope_cap ht
 let a:=W.adjust (Link.near A y)
 have hx:J.test =
   2*W.R*(J.middle-J.p*(-a)^3)+J.p*(W.I₀-W.R*(2*a^3)):=by
  unfold test
  ring
 rw[hx]
 refine dvd_add ((pow_dvd_pow _ hm).trans ?_) ((pow_dvd_pow _ hm').trans ?_)
 · rw[pow_add]
   exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) h₁
 · rw[pow_add]
   exact mul_dvd_mul hp h₂
theorem test_three(ht:xVar^3∣A.shift P):knot A^2∣J.test:=by
 by_cases hg:W.Good A
 · exact J.test_good (n:=2) (j:=0) ht (D.shares₀ A) hg Dp
    (Or.inl rfl) Dp Dp
 · exact J.test_bad (n:=1) (j:=1) ht (D.shares₃ hg ht) hg Dp
    Dp Dp
theorem test_four(ht:xVar^4∣A.shift P):knot A^4∣J.test:=by
 by_cases hg:W.Good A
 · exact J.test_good (n:=3) (j:=1) ht (D.shares₄ ht) hg Dp
    (Or.inr Dp) Dp Dp
 · exact J.test_bad (n:=2) (j:=2) ht (D.shares₄ ht) hg Dp
    Dp Dp
theorem test_five(ht:xVar^5∣A.shift P):knot A^6∣J.test:=by
 by_cases hg:W.Good A
 · exact J.test_good (n:=4) (j:=2) ht
    (D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)) hg Dp
    (Or.inr Dp) Dp Dp
 · exact J.test_bad (n:=3) (j:=4) ht (D.shares₅ hg ht) hg Dp
    Dp Dp
end Cubic
end

/- QuartzBiformPressure -/
section
namespace Cubic
variable(J:Cubic D)
def charge(q:ℕ):=
 (if 3≤q then 2 else 0)+(if 4≤q then 2 else 0)+(if 5≤q then 2 else 0)
theorem charge_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,charge (q i)=2*(univ.filter fun i=>3≤q i).card +
   2*(univ.filter fun i=>4≤q i).card+2*(univ.filter fun i=>5≤q i).card:=by
 simp only[charge,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 2]
theorem test_order(ht:xVar^n∣A.shift P):knot A^(charge n)∣J.test:=by
 by_cases h₅:5≤n
 · have hs:charge n=6:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.test_five ((pow_dvd_pow _ h₅).trans ht)
 by_cases h₄:4≤n
 · have hs:charge n=4:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.test_four ((pow_dvd_pow _ h₄).trans ht)
 by_cases h₃:3≤n
 · have hs:charge n=2:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.test_three ((pow_dvd_pow _ h₃).trans ht)
 have hs:charge n=0:=by unfold charge;split_ifs<;>omega
 rw[hs,pow_zero]
 exact one_dvd _
end Cubic
namespace Shared.Fixed
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E:ℕ}{h:Input r g t B V F a w}(C₀:Fixed h E)
def Balanced:Prop:=
 2*cnt C₀.q 3+2*cnt C₀.q 4+2*cnt C₀.q 5+2*B.natDegree ≤
  3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}(J:Cubic D)
theorem balanced(hn:J.test≠0):Balanced C₀:=by
 have hh:Sheet.lift B^2∣J.test:=dvd_add
  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right U.square _) _) (dvd_mul_of_dvd_right U.phase _)
 unfold Balanced cnt
 rw[←Cubic.charge_sum]
 exact(debit hn hh _ (fun i=>J.test_order (C₀.exact_order.vanish i))
  C₀.grid.injective (lift_clean h.sites)).trans (J.test_degree C₀.jet)
end Witness
end Shared.Fixed
end

/- QuartzBiformAlternate -/
section
namespace Cubic
variable(J:Cubic D)
theorem primary(ht:xVar^n∣A.shift P)(hs:D.Shares A k)
  (hg:¬ W.Good A)(hj:j+3≤n+k):Vertical A j J.M:=
 (J.thick_of_bad ht hs hg).vertical J.degree hj
theorem alternate(S:Station D R)(ht:R.tag= .twice):
  ¬ W.Good R.D:=by
 have hs:R.tag.simple:=Or.inr ht
 have b:=R.branch hs
 have hn:=S.line b.active
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 have h₂:=R.action
 rw[ht,Tag.second] at h₂
 have he:=b.pulse (n:=0) h₂ hn
 push_cast at he
 intro hg
 unfold Root.Good at hg
 rw[b.same] at hg
 have ho:=Flank.overlap W D.jet D.slope_cap h₄ b.ready hg
 rw[Polynomial.eval_C] at ho
 have h₅:(5:L)≠0:=by
  change ((5:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 apply hn
 apply(mul_eq_zero.mp (show 5*(Flank.line (A.move P)).eval (label y)=0 from ?_)).resolve_left h₅
 linear_combination 3*he-ho
theorem twice(S:Station D R)(ht:R.tag= .twice)(hg:¬ W.Good A):
  Vertical A 3 J.M:=by
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 obtain⟨hd,hm⟩:=S.secondary (Or.inr ht)
 rw[ht,Tag.second,J.eqn,Polynomial.eval_mul,axis_eval] at hm
 have hc:IsCoprime (knot A) (W.adjust (Polynomial.C (R.D.c (label y)))):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh=>
   alternate S ht (by rw[Root.Good,R.same];exact Polynomial.dvd_iff_isRoot.mp hh)
 exact(J.thick_of_bad h₄ (D.shares₄ h₄) hg).boost J.degree Dp _
  (by rwa[Polynomial.eval_C]) (hc.pow_left.dvd_of_dvd_mul_left hm)
def row:Tag→ℕ
 | .n₃=>2 | .mobile=>3 | .forced=>3 | .once=>3 | .twice=>4 | .five=>6 | _=>0
def probe:=W.R*J.middle
theorem probe_degree:J.probe.natDegree≤3*d₀+3*(ht P-4*d₀):=by
 have:=Link.radius_le W
 exact(Link.deg_mul (le_refl _) J.mid_degree).trans (by omega)
theorem probe_three(ht:xVar^3∣A.shift P):knot A^2∣J.probe:=by
 by_cases hg:W.Good A
 · exact dvd_mul_of_dvd_right (J.middle_good ht (D.shares₀ A) hg Dp Dp) _
 · have hs:=D.shares₃ hg ht
   have he:=mul_dvd_mul hs.1 ((J.primary (j:=1) ht hs hg Dp).projected W 3)
   rw[←pow_add] at he
   exact he
theorem probe_four(ht:xVar^4∣A.shift P):knot A^3∣J.probe:=by
 have hs:=D.shares₄ ht
 rw[show 3=1+2 by decide,pow_add]
 apply mul_dvd_mul hs.1
 by_cases hg:W.Good A
 · exact J.middle_good ht hs hg Dp Dp
 · exact(J.primary ht hs hg Dp).projected W 3
theorem probe_five(ht:xVar^5∣A.shift P):knot A^6∣J.probe:=by
 by_cases hg:W.Good A
 · have hs:=D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)
   rw[show 6=1+5 by decide,pow_add]
   exact mul_dvd_mul hs.1 (J.middle_good ht hs hg Dp Dp)
 · have hs:=D.shares₅ hg ht
   rw[show 6=2+4 by decide,pow_add]
   exact mul_dvd_mul hs.1 ((J.primary (j:=4) ht hs hg Dp).projected W 3)
end Cubic
end
end

/- QuartzBiformDivisor -/
section
namespace Biform
variable{M N:Band}{u v:Poly}{j k n m:ℕ}
open Link (knot)
variable{A D:Frame}{z:L}
theorem spread_dvd(Δ:Finset K)(hl:M.natDegree<Δ.card)
  (h:∀y∈Δ,u∣M.eval (Polynomial.C (label y))):
  Polynomial.C u∣M:=by
 induction Δ using Finset.induction_on generalizing M with
 | empty=>simp at hl
 | @insert y Δ hy ih=>
  let c:=Polynomial.C (label y)
  have hd:u∣M.eval c:=h y (mem_insert_self ..)
  have hv:=map_dvd (Polynomial.C:Poly →+* Band) hd
  by_cases hc:M=Polynomial.C (M.eval c)
  · exact hc.symm ▸ hv
  have hh:M-Polynomial.C (M.eval c)≠0:=sub_ne_zero.mpr hc
  obtain⟨Q,hQ⟩:=Polynomial.dvd_iff_isRoot.mpr
   (show(M-Polynomial.C (M.eval c)).IsRoot c by
    rw[Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,sub_self])
  have hn:=right_ne_zero_of_mul (hQ.symm.trans_ne hh)
  have hdeg:=(Polynomial.natDegree_sub_le M (Polynomial.C (M.eval c)))
  rw[hQ,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hn,
   Polynomial.natDegree_X_sub_C,Polynomial.natDegree_C] at hdeg
  rw[card_insert_of_notMem hy] at hl
  apply(dvd_sub_left hv).mp
  rw[hQ]
  apply dvd_mul_of_dvd_right
  apply ih (by omega)
  intro z hz
  have hu:IsUnit (Polynomial.C (label z)-c):=by
   rw[show c=Polynomial.C (label y) from rfl,←map_sub]
   exact(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (label.injective.ne
    (show z≠y by rintro rfl;contradiction)))).map Polynomial.C
  have he:=congrArg (Polynomial.eval (Polynomial.C (label z))) hQ
  rw[Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_sub,
   Polynomial.eval_X,Polynomial.eval_C] at he
  apply hu.dvd_mul_left.mp
  rw[←he]
  exact dvd_sub (h _ (mem_insert_of_mem hz)) hd
theorem high_dvd(hv:Polynomial.C u∣M+Polynomial.X^n*N)(hm:M.natDegree<n):
  Polynomial.C u∣N:=by
 rw[Polynomial.C_dvd_iff_dvd_coeff] at hv ⊢
 intro i
 have hh:=hv (i+n)
 rw[Polynomial.coeff_add,Polynomial.coeff_X_pow_mul,Polynomial.coeff_eq_zero_of_natDegree_lt
  (show M.natDegree< i+n by omega),zero_add] at hh
 exact hh
theorem split_inherits{Q:Panel}(hs:Split P Q)
  (hd:Polynomial.C u∣Projection.expand 0 (crown P)):Polynomial.C u∣Projection.expand 0 (crown Q):=by
 obtain⟨b,R,hr,hk⟩:=hs
 have hv:=dvd_mul_of_dvd_right hd (Projection.expand 0 (Miss.zp b))
 rw[←map_mul,←gate_crown.pure,hr,gate_crown.simple,←Miss.zp_X,←map_pow,
  gate_crown.pure,map_add,map_mul,map_pow,Miss.zp_X,map_pow,
  show Projection.expand 0 zVar=Polynomial.X from eval₂Hom_X' ..] at hv
 exact high_dvd hv ((expand_degree ..).trans_lt ((gate_crown.degree _).trans_lt (by omega)))
end Biform
end
end

/- QuartzBiformSquare -/
section
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
variable{C₀}(U:Witness C₀){D:Mate U.T}
theorem Witness.splitMate:∃D:Mate U.T,Split C₀.P D.G:=by
 have he:=C₀.tip_relation U.split (label U.y)
 rw[←U.center,←C₀.sameQ,←U.same] at he
 have hd:U.T.Q∣sample 0 (label U.y) (crown U.J.Q):=by
  apply U.T.primitive.dvd_of_dvd_mul_left
  rw[←he]
  exact dvd_mul_right ..
 obtain⟨R,hr⟩:=hd
 have ht:R*U.T.Q=sample 0 (label U.y) (crown U.J.Q):=(mul_comm ..).trans hr.symm
 refine⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
  raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,U.split⟩
 · apply mul_left_cancel₀ U.T.q_ne
   rw[he,hr]
   ring
 · intro u
   have hh:=C₀.slope_relation U.split (label U.y) u
   rw[sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
    ←U.T.lead,←ht] at hh
   apply mul_left_cancel₀ U.T.q_ne
   linear_combination hh
theorem Witness.den:Sheet.lift B∣U.T.Q:=by
 rw[U.same,C₀.sameQ]
 exact C₀.denominator
theorem Witness.scaled(hs:Split C₀.P D.G):Sheet.lift B^2∣D.R:=by
 have hh:Polynomial.C (Sheet.lift B^2*U.T.Q)∣Projection.expand 0 (crown C₀.P):=by
  apply Biform.spread_dvd C₀.Ω
  · have h₁:=C₀.square_cost
    have h₂:=C₀.seed
    have h₃:=C₀.size
    have h₄:=C₀.lower
    exact(expand_degree ..).trans_lt ((gate_crown.degree _).trans_lt (by omega))
  intro y hy
  obtain⟨T,hT,_,hd⟩:=C₀.paid hy
  rw[expand_eval,←T.lead,hT,U.same]
  exact mul_dvd_mul hd (dvd_refl _)
 have ht:=map_dvd (Polynomial.evalRingHom (Polynomial.C (label U.y))) (Biform.split_inherits hs hh)
 rw[Polynomial.coe_evalRingHom,Polynomial.eval_C,expand_eval,←D.lead] at ht
 exact(mul_dvd_mul_iff_right U.T.q_ne).mp ht
theorem Witness.form_scaled(hs:Split C₀.P D.G):Polynomial.C (Sheet.lift B^2)∣D.form:=
 dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C U.square) _)
  (dvd_mul_of_dvd_left (map_dvd Polynomial.C (U.scaled hs)) _)
theorem Witness.divide{M:Band}
  (hd:Polynomial.C (Sheet.lift B^2)∣Biform.axis U.T*M):
  Polynomial.C (Sheet.lift B^2)∣M:=by
 have hh:IsRelPrime (Polynomial.C (Sheet.lift B):Band) (Biform.axis U.T):=
  (Biform.coprime_axis U.T).symm.of_dvd_left (map_dvd Polynomial.C U.den)
 rw[map_pow] at hd ⊢
 exact hh.pow_left.dvd_of_dvd_mul_left hd
theorem Witness.cubic_scaled(hs:Split C₀.P D.G)(J:Cubic D):
  Polynomial.C (Sheet.lift B^2)∣J.M:=U.divide (J.eqn ▸ U.form_scaled hs)
end Fixed
end Shared
end

/- QuartzBiformFirst -/
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open Link (knot)
variable{M:Band}{n m j k:ℕ}
namespace Cubic
variable(J:Cubic D)
theorem probe_twice(S:Station D R)(ht:R.tag= .twice):knot A^4∣J.probe:=by
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 by_cases hg:W.Good A
 · exact dvd_mul_of_dvd_right (J.middle_good h₄ (D.shares₄ h₄) hg Dp Dp) _
 have he:=mul_dvd_mul (D.shares₄ h₄).1 ((J.twice S ht hg).projected W 3)
 rw[←pow_add] at he
 exact he
theorem probe_local(S:Station D R):knot A^(row R.tag)∣J.probe:=by
 have h:=S.action
 cases he:R.tag<;>rw[he] at h
 · simp[row]
 · simp[row]
 · simp[row]
 · exact J.probe_three h
 · exact J.probe_four h
 · exact J.probe_four h
 · exact J.probe_twice S he
 · exact J.probe_four h
 · exact J.probe_five h
theorem thin(hi:W.I₀≠0)(ht:J.test=0)(hm:J.middle=0):
  J.M.natDegree≤2:=by
 rw[test,hm,mul_zero,zero_add] at ht
 have hp:=(mul_eq_zero.mp ht).resolve_right hi
 have:=J.degree
 by_contra hn
 unfold p at hp
 rw[←show J.M.natDegree=3 by omega] at hp
 exact(Polynomial.leadingCoeff_ne_zero.mpr J.nz) hp
theorem lift_middle(h:J.M.natDegree≤2):
  J.middle=Biform.project W 2 J.M*W.Q:=by
 rw[middle,Biform.project,Biform.project,sum_mul]
 refine sum_congr rfl fun i hi=> ?_
 have hs:=(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans h
 rw[mul_assoc (_*_),←pow_succ,show 2-i+1=3-i by omega]
end Cubic
structure LinearPart(D:Mate W) where
 J:Cubic D
 N:Band
 eqn:J.M=Biform.axis W*N
 nz:N≠0
 degree:N.natDegree≤1
 small:Small N (2*d₀+2*(ht P-4*d₀)-3*Link.radius W)
 room:3*Link.radius W≤2*d₀+2*(ht P-4*d₀)
theorem Cubic.linear(J:Cubic D)(hi:W.I₀≠0)(ht:J.test=0)
  (hm:J.middle=0):Nonempty (LinearPart D):=by
 have h:=J.thin hi ht hm
 rw[J.lift_middle h] at hm
 obtain⟨N,hn,h₀,h₁,h₂,h₃⟩:=Biform.quotient (j:=1) W h J.nz J.small
  ((mul_eq_zero.mp hm).resolve_right W.q_ne)
 exact⟨⟨J,N,hn,h₀,h₁,h₂.extend (by omega),by unfold d₀ at *;omega⟩⟩
end
end Axis
end Pressure
end Quartz72
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBiformPhase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
section
open Sheet
namespace Shared
namespace Link
variable{P:Panel}{z y:K}(J:Link P z y){a b:ℕ}
variable{J}
theorem radius_change(h:J.Size a b)(hf:J.f≠0)(he:J.f.natDegree=a):
  radius J.W≤radius J.Y₀:=by
 have hQ:=(radius_eq J.Y₀).2
 have hN:=(radius_eq J.Y₀).1
 rw[J.same] at hQ
 have hs:J.W.N.natDegree≤d₀+radius J.Y₀:=by
  by_cases hn:J.W.N=0
  · rw[hn,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hx:=J.gluing
  rw[mul_sub,sub_eq_iff_eq_add] at hx
  have hh:=deg_more ((deg_mul hQ h.bias).trans
   (show _≤b+(a+(d₀+radius J.Y₀)) by omega)) (deg_mul h.base.le (deg_mul h.down hN))
  rw[←hx,Polynomial.natDegree_mul J.bn (mul_ne_zero hf hn),Polynomial.natDegree_mul hf hn,
   h.base,he] at hh
  omega
 exact max_le hQ (Nat.sub_le_iff_le_add.mpr (by omega))
end Link
namespace Fixed
open Projection Deck
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E:ℕ}{h:Input r g t B V F a w}(C₀:Fixed h E)
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
def CubicBound:Prop:=
 (∑i,Cubic.row (R.tags i))+4*B.natDegree≤3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}(J:Cubic D)
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
theorem row(hs:Split C₀.P D.G)(hn:J.middle≠0):CubicBound C₀ R:=by
 have hp:J.probe≠0:=mul_ne_zero U.T.r_ne hn
 have hh:Sheet.lift B^4∣J.probe:=by
  rw[show Sheet.lift B^4=Sheet.lift B^2*Sheet.lift B^2 from pow_add _ 2 2]
  exact mul_dvd_mul U.square (Biform.project_vertical U.T (U.cubic_scaled hs J))
 exact(debit hp hh (fun i=>Cubic.row (R.tags i)) (fun i=>J.probe_local (U.station D R i))
  C₀.grid.injective (lift_clean h.sites)).trans J.probe_degree
theorem radius:Link.radius C₀.U≤Link.radius U.T:=by
 have hz:=C₀.sub C₀.chosen
 have hy:=(C₀.pairs U.y U.hy).1
 have hw:=C₀.match_all C₀.z hz U.y hy
 have hf:Sheet.lift (F U.y)≠0:=by
  intro he
  have hh:=lift_clean (h.safe U.y hy) 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have he:(Sheet.lift (F U.y)).natDegree=a:=by rw[lift_degree,h.height _ hy]
 exact Link.radius_change (Link.join_size h U.same hw hz hy) hf he
theorem good(i:I)(hg:U.T.Good (frame r B V F w i)):C₀.U.Good (frame r B V F w i):=by
 have hz:=C₀.sub C₀.chosen
 have hy:=(C₀.pairs U.y U.hy).1
 have hw:=C₀.match_all C₀.z hz U.y hy
 have hl:IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift (F U.y)):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   (fun hd=>lift_clean (h.safe U.y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
 exact of_not_not (fun hu=>Link.back (Link.at_join h U.same hw i)
  (Link.base_at h U.same hw i) hl hu hg)
end Witness
theorem force_ne:Link.force C₀.U≠0:=by
 have hq:=C₀.force
 rw[Link.force_eq C₀.U C₀.jet.le C₀.slope_deg.le] at hq
 exact right_ne_zero_of_mul hq
end Fixed
end Shared
end
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open Link (knot)
variable{M:Band}{n m j k:ℕ}

/- QuartzBiformSecond -/
section
namespace LinearPart
variable(L₀:LinearPart D)
def probe:=Biform.project W 1 L₀.N
theorem probe_degree:L₀.probe.natDegree≤2*d₀+2*(ht P-4*d₀)-2*Link.radius W:=by
 have:=L₀.room
 exact(Biform.project_bound W L₀.degree L₀.small).trans (by omega)
theorem good_part(ht:xVar^n∣A.shift P)(hg:W.Good A)(hs:D.Shares A k)
  (hj:j+2≤n+k):Thick A (label y) j L₀.N:=by
 have he:=L₀.J.thick_of_good (j:=j+1) ht hs hg hj
 rw[L₀.eqn] at he
 exact he.drop (Or.inl ⟨hg,rfl⟩)
theorem bad_part(ht:xVar^n∣A.shift P)(hg:¬ W.Good A)(hs:D.Shares A k):
  Thick A (label y) (n+k) L₀.N:=by
 have he:=L₀.J.thick_of_bad ht hs hg
 rw[L₀.eqn] at he
 exact Thick.drop (n:=0) he (Or.inr ⟨hg,rfl⟩)
variable{f:Poly}
theorem paid_good(ht:xVar^n∣A.shift P)(hg:W.Good A)(hs:D.Shares A k)
  (hf:knot A^n∣f)(hj:j+2≤n+k)(hj':1≤j)(hm:m≤j*2+n):
  knot A^m∣L₀.probe^2*f:=by
 have hd:knot A^j∣L₀.probe:=Biform.project_good W L₀.degree hg hj'
  (fun _=>(L₀.good_part ht hg hs hj).hit)
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_add,pow_mul]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hf
theorem paid_bad(ht:xVar^n∣A.shift P)(hg:¬ W.Good A)(hs:D.Shares A k)
  (hj:j+1≤n+k)(hm:m≤j*2)(f:Poly):
  knot A^m∣L₀.probe^2*f:=by
 have hd:knot A^j∣L₀.probe:=((L₀.bad_part ht hg hs).vertical L₀.degree hj).projected W 1
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_mul]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
def cost(n:ℕ):=
 (if 3≤n then 5 else 0)+(if 4≤n then 3 else 0)+(if 5≤n then 4 else 0)
theorem cost_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,cost (q i)=5*(univ.filter fun i=>3≤q i).card +
   3*(univ.filter fun i=>4≤q i).card+4*(univ.filter fun i=>5≤q i).card:=by
 simp only[cost,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 5,mul_comm 3,mul_comm 4]
theorem local_pay(ht:xVar^n∣A.shift P)(hf:W.Good A→knot A^n∣f):
  knot A^(cost n)∣L₀.probe^2*f:=by
 have hs (j:ℕ) (hj:j≤n):=(pow_dvd_pow _ hj).trans ht
 have hp (j:ℕ) (hj:j≤n) (hg:W.Good A):=(pow_dvd_pow _ hj).trans (hf hg)
 by_cases h₅:5≤n
 · rw[show cost n=12 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
      (j:=4) Dp Dp Dp
   · exact L₀.paid_bad (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) (j:=6)
      Dp Dp _
 by_cases h₄:4≤n
 · rw[show cost n=8 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
      (j:=3) Dp Dp Dp
   · exact L₀.paid_bad (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (j:=4)
      Dp Dp _
 by_cases h₃:3≤n
 · rw[show cost n=5 by unfold cost;split_ifs;omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
      (j:=1) Dp Dp Dp
   · exact L₀.paid_bad (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) (j:=3)
      Dp Dp _
 rw[show cost n=0 by unfold cost;split_ifs;omega,pow_zero]
 exact one_dvd _
end LinearPart
end

/- QuartzBiformThird -/
section
structure ScalarPart(D:Mate W) where
 H:LinearPart D
 p:Poly
 eqn:H.N=Biform.axis W*Polynomial.C p
 nz:p≠0
 degree:p.natDegree+4*Link.radius W≤d₀+2*(ht P-4*d₀)
theorem LinearPart.scalar(L₀:LinearPart D)(h:L₀.probe=0):Nonempty (ScalarPart D):=by
 obtain⟨M,he,hn,hd,hs,hk⟩:=Biform.quotient (j:=0) W L₀.degree L₀.nz L₀.small h
 have hc:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
 rw[hc] at he hn
 refine⟨⟨L₀,_,he,Polynomial.C_ne_zero.mp hn,?_⟩⟩
 have hh:=hs 0 (Polynomial.C_ne_zero.mp hn)
 rw[zero_mul,add_zero] at hh
 exact(show ∀d x u p:ℕ,3*u≤2*d+2*x→d+u≤2*d+2*x-3*u →
  p≤2*d+2*x-3*u-(d+u)→p+4*u≤d+2*x by intros;omega) d₀ _ _ _ L₀.room hk hh
namespace ScalarPart
variable(L₀:ScalarPart D)
variable{f:Poly}
theorem paid_good(ht:xVar^n∣A.shift P)(hg:W.Good A)(hs:D.Shares A k)
  (hf:knot A^n∣f)(hj:j+3≤n+k)(hm:m≤j+n):
  knot A^m∣L₀.p*f:=by
 have he:=L₀.H.good_part (j:=j+1) ht hg hs hj
 rw[L₀.eqn] at he
 have hx:=he.drop (Or.inl ⟨hg,rfl⟩)
 have hd:=hx.hit (u:=Link.near A y) Polynomial.eval_C
 rw[Polynomial.eval_C] at hd
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_add]
 exact mul_dvd_mul hd hf
theorem paid_bad(ht:xVar^n∣A.shift P)(hg:¬ W.Good A)(hs:D.Shares A k)
  (hm:m≤n+k)(f:Poly):knot A^m∣L₀.p*f:=by
 have he:=L₀.H.bad_part ht hg hs
 rw[L₀.eqn] at he
 have hx:=Thick.drop (n:=0) he (Or.inr ⟨hg,rfl⟩)
 have hd:=hx.hit (u:=Link.near A y) Polynomial.eval_C
 rw[Polynomial.eval_C] at hd
 exact dvd_mul_of_dvd_left ((pow_dvd_pow _ hm).trans hd) _
def cost(n:ℕ):=
 (if 3≤n then 3 else 0)+(if 4≤n then 2 else 0)+(if 5≤n then 2 else 0)
theorem cost_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,cost (q i)=3*(univ.filter fun i=>3≤q i).card +
   2*(univ.filter fun i=>4≤q i).card+2*(univ.filter fun i=>5≤q i).card:=by
 simp only[cost,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 3,mul_comm 2]
theorem local_pay(ht:xVar^n∣A.shift P)(hf:W.Good A→knot A^n∣f):
  knot A^(cost n)∣L₀.p*f:=by
 have hs (j:ℕ) (hj:j≤n):=(pow_dvd_pow _ hj).trans ht
 have hp (j:ℕ) (hj:j≤n) (hg:W.Good A):=(pow_dvd_pow _ hj).trans (hf hg)
 by_cases h₅:5≤n
 · rw[show cost n=7 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
      (j:=3) Dp Dp
   · exact L₀.paid_bad (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) Dp _
 by_cases h₄:4≤n
 · rw[show cost n=5 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
      (j:=2) Dp Dp
   · exact L₀.paid_bad (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) Dp _
 by_cases h₃:3≤n
 · rw[show cost n=3 by unfold cost;split_ifs;omega]
   by_cases hg:W.Good A
   · exact L₀.paid_good (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
      (j:=0) Dp Dp
   · exact L₀.paid_bad (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) Dp _
 rw[show cost n=0 by unfold cost;split_ifs;omega,pow_zero]
 exact one_dvd _
end ScalarPart
end
end
section
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)

/- QuartzBiformLimits -/
section
def SecondBound:Prop:=
 5*cnt C₀.q 3+3*cnt C₀.q 4+4*cnt C₀.q 5+4*B.natDegree ≤
  8*d₀+5*(ht C₀.P-4*d₀)
def ThirdBound:Prop:=
 3*cnt C₀.q 3+2*cnt C₀.q 4+2*cnt C₀.q 5+2*B.natDegree ≤
  5*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}
theorem scaled_linear(L₀:LinearPart D)(hs:Split C₀.P D.G):
  Polynomial.C (Sheet.lift B^2)∣L₀.N:=U.divide (L₀.eqn ▸ U.cubic_scaled hs L₀.J)
theorem scaled_scalar(L₀:ScalarPart D)(hs:Split C₀.P D.G):
  Sheet.lift B^2∣L₀.p:=by
 have hx:=U.divide (L₀.eqn ▸ U.scaled_linear L₀.H hs)
 simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hx 0
theorem second(L₀:LinearPart D)(hs:Split C₀.P D.G)(hp:L₀.probe≠0):
  SecondBound C₀:=by
 have hf:=C₀.force_ne
 have hn:=mul_ne_zero (pow_ne_zero 2 hp) hf
 have hd:Sheet.lift B^2∣L₀.probe:=Biform.project_vertical U.T (U.scaled_linear L₀ hs)
 have hh:Sheet.lift B^4∣L₀.probe^2*Link.force C₀.U:=by
  rw[show Sheet.lift B^4=(Sheet.lift B^2)^2 from pow_mul _ 2 2]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
 unfold SecondBound cnt
 rw[←LinearPart.cost_sum]
 refine(debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
 · exact fun i=>L₀.local_pay (C₀.exact_order.vanish i) fun hg=>
    Link.force_good C₀.U C₀.jet.le C₀.slope_deg.le (U.good i hg) (C₀.exact_order.vanish i)
 · have:=L₀.room
   have:=U.radius
   exact(Link.deg_mul (Link.deg_pow L₀.probe_degree 2)
    (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
theorem third(L₀:ScalarPart D)(hs:Split C₀.P D.G):ThirdBound C₀:=by
 have hn:=mul_ne_zero L₀.nz C₀.force_ne
 have hh:=dvd_mul_of_dvd_left (U.scaled_scalar L₀ hs) (Link.force C₀.U)
 unfold ThirdBound cnt
 rw[←ScalarPart.cost_sum]
 refine(debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
 · exact fun i=>L₀.local_pay (C₀.exact_order.vanish i) fun hg=>
    Link.force_good C₀.U C₀.jet.le C₀.slope_deg.le (U.good i hg) (C₀.exact_order.vanish i)
 · have:=L₀.degree
   have:=U.radius
   exact(Link.deg_mul (le_refl _)
    (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
end Witness
theorem limits(hs:1000000000≤degreeOf 3 C₀.P):
  Ordinary C₀ R∨Balanced C₀∨CubicBound C₀ R∨SecondBound C₀∨ThirdBound C₀:=by
 obtain⟨U⟩:=C₀.witness hs
 obtain⟨D,hd⟩:=U.splitMate
 by_cases h₀:Biform.project U.T 4 D.form=0
 · obtain⟨M,hm,hn,ha,hb,hc⟩:=Biform.quotient (j:=3) U.T D.degree D.form_ne D.small h₀
   let J:Cubic D:=⟨M,hm,hn,ha,hb.extend (by omega)⟩
   right
   by_cases ht:J.test=0
   · right
     by_cases hh:J.middle=0
     · right
       obtain⟨L₀⟩:=J.linear U.inert ht hh
       by_cases he:L₀.probe=0
       · obtain⟨L₁⟩:=L₀.scalar he
         exact Or.inr (U.third L₁ hd)
       exact Or.inl (U.second L₀ hd he)
     exact Or.inl (U.row J R hd hh)
   exact Or.inl (U.balanced J ht)
 exact Or.inl (U.ordinary D R h₀)
end

/- QuartzScalarDense -/
section
def richSet(J:Companion C₀.P):=
 (C₀.Ω ∩ C₀.Φ) \ (C₀.Exc J ∪ univ.biUnion C₀.Reject)
private theorem blocks{ι:Type} [Fintype ι](D:ι→Finset K)(j:ι){y:K}
  (hy:y∈D j)(S:Finset K)(hd:y∉S ∪ univ.biUnion D):False:=
 hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem rich(J:Companion C₀.P):2*E<(C₀.richSet J).card:=by
 have hi:(C₀.Exc J ∪ univ.biUnion C₀.Reject).card+2*E<(C₀.Ω ∩ C₀.Φ).card:=by
  have hu:C₀.Ω ∪ C₀.Φ⊆C₀.Δ:=union_subset (filter_subset ..) (filter_subset ..)
  have:=card_le_card hu
  have:=card_union_add_card_inter C₀.Ω C₀.Φ
  have:=C₀.many_squares
  have:=C₀.many_phases
  have:=C₀.reduction
  have:=C₀.lower
  have:=C₀.size
  have:=h.cap
  have:=(card_union_le ..).trans (Nat.add_le_add (C₀.exc_budget J) C₀.reject_budget)
  omega
 unfold richSet
 have hr:=Finset.le_card_sdiff (C₀.Exc J ∪ univ.biUnion C₀.Reject) (C₀.Ω ∩ C₀.Φ)
 omega
theorem realize{J:Companion C₀.P}(hJ:Split C₀.P J.Q)(hv:y∈C₀.richSet J):
  ∃U:Witness C₀,U.y=y∧U.J=J:=by
 obtain⟨hy,hr⟩:=mem_sdiff.mp hv
 obtain⟨hy₁,hy₂⟩:=mem_inter.mp hy
 obtain⟨T,hT,hN,hd⟩:=C₀.paid hy₁
 obtain⟨hy,hp⟩:=mem_filter.mp hy₂
 have hn:=C₀.phase_ne hy
 rw[C₀.phase_eq T hT hN] at hp hn
 refine⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩,rfl,rfl⟩
 · exact fun hf=>hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
 · intro i hi h₀
   have hh:y∈C₀.Reject i:=mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
   exact blocks C₀.Reject i hh (C₀.Exc J) hr
variable{C₀}(U:Witness C₀)
theorem Witness.exactMate:∃D:Mate U.T,D.G=U.J.Q:=by
 have he:=C₀.tip_relation U.split (label U.y)
 rw[←U.center,←C₀.sameQ,←U.same] at he
 have hd:U.T.Q∣sample 0 (label U.y) (crown U.J.Q):=by
  apply U.T.primitive.dvd_of_dvd_mul_left
  rw[←he]
  exact dvd_mul_right ..
 obtain⟨R,hr⟩:=hd
 have ht:R*U.T.Q=sample 0 (label U.y) (crown U.J.Q):=(mul_comm ..).trans hr.symm
 refine⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
  raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,rfl⟩
 · apply mul_left_cancel₀ U.T.q_ne
   rw[he,hr]
   ring
 · intro u
   have hh:=C₀.slope_relation U.split (label U.y) u
   rw[sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
    ←U.T.lead,←ht] at hh
   apply mul_left_cancel₀ U.T.q_ne
   linear_combination hh
theorem Witness.regime(R:Cards C₀.P (frame r B V F w) C₀.q)
  (ho:¬ Ordinary C₀ R)(hb:¬ Balanced C₀)(hc:¬ CubicBound C₀ R)(hk:¬ SecondBound C₀):
  ∃(D:Mate U.T),D.G=U.J.Q∧Nonempty (ScalarPart D):=by
 obtain⟨D,hd⟩:=U.exactMate
 have hs:Split C₀.P D.G:=hd.symm ▸ U.split
 have he:Biform.project U.T 4 D.form=0:=Classical.byContradiction (fun h=>ho (U.ordinary D R h))
 obtain⟨M,hm,hn,ha,hb',hc'⟩:=Biform.quotient (j:=3) U.T D.degree D.form_ne D.small he
 let J:Cubic D:=⟨M,hm,hn,ha,hb'.extend (by omega)⟩
 have ht:J.test=0:=Classical.byContradiction (fun h=>hb (U.balanced J h))
 have hj:J.middle=0:=Classical.byContradiction (fun h=>hc (U.row J R hs h))
 obtain⟨L₀⟩:=J.linear U.inert ht hj
 have hf:L₀.probe=0:=Classical.byContradiction (fun h=>hk (U.second L₀ hs h))
 exact⟨D,hd,L₀.scalar hf⟩
end
end Fixed
end Shared
end

/- QuartzScalarDet -/
section
open Shared Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open Biform Deck Link Alternate
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open Link (knot)
variable{M:Band}{n m j k:ℕ}
namespace ScalarPart
variable(L₀:ScalarPart D)
include L₀ in
theorem determinant(ht:xVar^4∣A.shift P)(hh:Flank.Ready (A.move P))
  (hl:(Flank.line (A.move P)).eval (label y)≠0)(u f:Poly):
  knot A^5∣sample u (label y) (tip P)*sample f (label y) D.G -
   sample u (label y) (tip D.G)*sample f (label y) P:=by
 have hg:¬ W.Good A:=by
  intro he
  have ho:=Flank.overlap W D.jet D.slope_cap ht hh (u:=Polynomial.C (A.c (label y))) he
  rw[Polynomial.eval_C,sub_self,mul_zero,add_zero] at ho
  exact hl ho
 have h₅:knot A^5∣L₀.p:=by
  simpa only[mul_one] using L₀.paid_bad ht hg (D.shares₄ ht) (by decide:5≤4+1) 1
 have h₆:knot A^5∣D.form.eval f:=by
  rw[L₀.H.J.eqn,L₀.H.eqn,L₀.eqn,Polynomial.eval_mul,Polynomial.eval_mul,
   Polynomial.eval_mul,Polynomial.eval_C]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₅ _) _) _
 rw[D.form_eval] at h₆
 rw[W.line D.jet D.slope_cap,tip_affine D.width D.bound,←D.low,←D.lead]
 convert dvd_mul_of_dvd_left h₆ (W.adjust u) using 1
 unfold Root.adjust
 ring
theorem tip_formula(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (u:Poly)(z:L):
  sample u z (tip P)=sample (u+1) z (slope P)+sample (u-1) z (slope P) -
   2*sample u z (slope P):=by
 have ht:=Root.cubic ((slope_deg P).trans (by omega)) (slope_low hv)
 apply mul_left_cancel₀ Root.six_ne
 rw[tip_affine hu hv]
 unfold crown tip mixed
 unfold slope at *
 linear_combination -ht (u+1) z-ht (u-1) z+2*(ht u z)
theorem tip_simple(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (h:Flank.Ready (A.move P))(z:L)(hl:(Flank.line (A.move P)).eval z≠0):
  ¬knot A^2∣sample (Polynomial.C (A.c z)) z (tip P):=by
 have hh:(sample (Polynomial.C (A.c z)) z (tip P)).derivative.eval A.α =
   2*(Flank.line (A.move P)).eval z:=by
  rw[tip_formula hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
   Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
   Flank.slope_derivative h,Flank.slope_derivative h,Flank.slope_derivative h,
   Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_C]
  ring
 rintro ⟨g,hg⟩
 have hx:2*(Flank.line (A.move P)).eval z=0:=by
  rw[←hh,hg,pow_two]
  simp[Polynomial.derivative_mul,knot]
 exact mul_ne_zero Rigid.double_nz hl hx
end ScalarPart
end

/- QuartzScalarSpread -/
section
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
open Link (knot)
structure Exceptional:Prop where
 first:¬ Ordinary C₀ R
 second:¬ Balanced C₀
 third:¬ CubicBound C₀ R
 fourth:¬ SecondBound C₀
theorem spread_tip{J:Companion C₀.P}(hJ:Split C₀.P J.Q)(he:Exceptional C₀ R)
  (i:I)(ht:xVar^4∣(frame r B V F w i).shift C₀.P)
  (hl:Flank.line ((frame r B V F w i).move C₀.P)≠0)(u f:Poly)(z:L):
  knot (frame r B V F w i)^5∣sample u z (tip C₀.P)*sample f z J.Q -
   sample u z (tip J.Q)*sample f z C₀.P:=by
 let A₀:=frame r B V F w i
 let H:=expand u (tip C₀.P)*expand f J.Q-expand u (tip J.Q)*expand f C₀.P
 have hs:degreeOf 3 C₀.P≤E:=(Nat.le_add_right ..).trans C₀.seed
 have hs':=J.seed.le.trans hs
 have hd:H.natDegree≤2*E:=by
  rw[two_mul]
  exact(Polynomial.natDegree_sub_le ..).trans (max_le
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    ((expand_degree ..).trans ((gate_tip.degree _).trans hs)) ((expand_degree ..).trans hs')))
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    ((expand_degree ..).trans ((gate_tip.degree _).trans hs')) ((expand_degree ..).trans hs))))
 have hh:Polynomial.C (knot A₀^5)∣H:=by
  apply Biform.spread_dvd (C₀.richSet J) (hd.trans_lt (C₀.rich J))
  intro y hy
  obtain⟨U,rfl,rfl⟩:=C₀.realize hJ hy
  obtain⟨D,hD,⟨L₀⟩⟩:=U.regime R he.first he.second he.third he.fourth
  have hv:=L₀.determinant ht (Flank.ready C₀.irr C₀.jet.le C₀.slope_deg ht) (U.regular i hl) u f
  rw[hD] at hv
  simp only[H,Polynomial.eval_sub,Polynomial.eval_mul,expand_eval]
  exact hv
 have hv:=map_dvd (Polynomial.evalRingHom (Polynomial.C z)) hh
 simp only[H,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_sub,
  Polynomial.eval_mul,expand_eval] at hv
 exact hv
theorem sweep{J:Companion C₀.P}(hJ:Split C₀.P J.Q)(he:Exceptional C₀ R)
  (i:I)(ht:xVar^4∣(frame r B V F w i).shift C₀.P)
  {z:L}{f:Poly}(hp:sample f z C₀.P=0)
  (hl:(Flank.line ((frame r B V F w i).move C₀.P)).eval z≠0):
  knot (frame r B V F w i)^4∣sample f z J.Q:=by
 have hh:=Flank.ready C₀.irr C₀.jet.le C₀.slope_deg ht
 have hs:=ScalarPart.tip_simple C₀.jet.le C₀.slope_deg.le hh z hl
 refine Biform.strip (n:=1) (Polynomial.prime_X_sub_C _) hs ?_
 have hx:=C₀.spread_tip R hJ he i ht (fun h=>hl (by rw[h,Polynomial.eval_zero]))
  (Polynomial.C ((frame r B V F w i).c z)) f z
 rw[hp,mul_zero,sub_zero] at hx
 exact hx
end Fixed
end Shared
end
end Axis
namespace Slope
open Axis Axis.Flank Alternate Germ Miss

/- QuartzSlopeRead -/
section
abbrev Poly:=Polynomial L
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}
def tap(P:Panel)(c:L):Poly:=
 ∑d∈P.support,Polynomial.monomial (d 3)
  (if d 2=1 then P.coeff d*(c^d 0*(0:L)^d 1) else 0)
theorem tap_degree(P:Panel)(c:L):(tap P c).natDegree≤degreeOf 3 P:=
 Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hd=>
  (Polynomial.natDegree_monomial_le _).trans (le_degreeOf_of_mem_support _ hd)
theorem tap_value(P:Panel)(c z:L):
  (tap P c).eval z=(insert (Polynomial.C c) 0 z P).coeff 1:=by
 conv_rhs=>rw[P.as_sum,map_sum,Polynomial.finsetSum_coeff]
 rw[tap,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun d hd=> ?_
 rw[insert_monomial,Polynomial.eval_monomial]
 have he (t:L):(Polynomial.C t*(Polynomial.X:Poly)^d 2).coeff 1 =
   if d 2=1 then t else 0:=by
  rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
 rw[show Polynomial.C (P.coeff d)*(Polynomial.C c^d 0*(0:Poly)^d 1 *
   Polynomial.X^d 2*Polynomial.C z^d 3) =
   Polynomial.C (P.coeff d*(c^d 0*0^d 1)*z^d 3)*Polynomial.X^d 2 by
    rw[map_mul,map_mul,map_mul,map_pow,map_pow,map_zero Polynomial.C,map_pow];ring,he]
 split<;>simp
def grad(P:Panel):=tap P 1-tap P 0
def bias(P:Panel):=tap P 0
theorem grad_degree(P:Panel):(grad P).natDegree≤degreeOf 3 P:=
 (Polynomial.natDegree_sub_le ..).trans (max_le (tap_degree ..) (tap_degree ..))
theorem bias_degree(P:Panel):(bias P).natDegree≤degreeOf 3 P:=tap_degree ..
theorem move_to(e:D.α=A.α)(u v:Poly)(z:L)(P:Panel):
  insert u v z (D.move P) =
  insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move P):=by
 have h:(insert u v z).comp D.move.toRingHom =
   (insert (u+Polynomial.C (D.c z-A.c z)) v z).comp A.move.toRingHom:=by
  apply ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     Frame.move_C,insert_C]
  · intro i
    fin_cases i
    · change insert u v z (D.move uVar)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move uVar)
      rw[Frame.move_u,Frame.move_u,map_add,map_add,insert_U,insert_U,
       Frame.insert_center,Frame.insert_center,map_sub]
      ring
    · change insert u v z (D.move vVar)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move vVar)
      rw[Frame.move_v,Frame.move_v,insert_V,insert_V]
    · change insert u v z (D.move xVar)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move xVar)
      rw[Frame.move_x,Frame.move_x,map_add,map_add,insert_X,insert_X,insert_C,insert_C,e]
    · change insert u v z (D.move zVar)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move zVar)
      rw[Frame.move_z,Frame.move_z,insert_Z,insert_Z]
 exact DFunLike.congr_fun h P
theorem shifted(D:Frame)(u v:Poly)(z:L)(P:Panel):
  insert u v z (D.shift P) =
   insert (Polynomial.X*u) (u+Polynomial.X*v) z (D.move P):=by
 rw[D.shift_scale]
 have h:(insert u v z).comp scale.toRingHom=insert (Polynomial.X*u) (u+Polynomial.X*v) z:=by
  apply ringHom_ext
  · intro c
    simp[insert_C]
  · intro i
    fin_cases i<;>simp[insert,uVar,xVar,vVar,zVar]
 exact DFunLike.congr_fun h _
end
section
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}

/- QuartzSlopeAffine -/
section
theorem lower_at(e:(top P).eval z*c=(line P).eval z)(u:Poly):
  (lower P z (Polynomial.X*u+Polynomial.C c)).coeff 1 =
   c^2*(line P).eval z*u.eval 0:=by
 have h:lower P z (Polynomial.X*u+Polynomial.C c) =
   Polynomial.X*((Polynomial.X*u+Polynomial.C c)^3 *
    Polynomial.C ((top P).eval z)*u):=by
  rw[lower,←e,map_mul]
  ring
 rw[h,Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero,←e]
 simp only[Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
  Polynomial.eval_C]
 ring
theorem first(j:Branch P A D)(u v:Poly)(z:L):
  (insert u v z (D.shift P)).coeff 1 =
   (D.c z-A.c z)^2*(2*(line (A.move P)).eval z +
    (turn (A.move P)).eval z*(D.c z-A.c z))*u.eval 0 +
   (small (A.move P) z (Polynomial.C (D.c z-A.c z))).eval 0:=by
 rw[shifted,move_to j.same,first_coefficient j.ready,lower_at (j.root z)]
 simp only[small,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,
  Polynomial.eval_C,Polynomial.eval_X,zero_mul,zero_add,add_zero]
 ring
theorem linear(j:Branch P A D)(u v:Poly)(z:L):
  (insert u v z (D.shift P)).coeff 1 =
   (grad (D.shift P)).eval z*u.eval 0+(bias (D.shift P)).eval z:=by
 rw[grad,bias,Polynomial.eval_sub,tap_value,tap_value,first j,first j,first j,
  Polynomial.eval_C,Polynomial.eval_C]
 ring
theorem determine(j:Branch P A D)(hs:sample f z P=0)(hd:D.hit f z):
  (grad (D.shift P)).eval z*(delta D f z).derivative.eval 0 +
   (bias (D.shift P)).eval z=0:=by
 have hx:Polynomial.X∣delta D f z:=Polynomial.X_dvd_iff.mpr (by
  rw[Polynomial.coeff_zero_eq_eval_zero,delta_zero,sub_eq_zero];exact hd)
 obtain⟨u,hu⟩:=hx
 have ht:=Germ.moved D f z P
 rw[hs,map_zero,sample,hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
  ←shifted] at ht
 have he:=linear j u u.derivative z
 rw[ht,Polynomial.coeff_zero] at he
 rw[hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
 exact he.symm
end

/- QuartzSlopePick -/
section
theorem read_zero(P:Panel)(p:Fin 4→ L):
  eval p (zeroX P)=(insert (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3) P).eval 0:=by
 let right:=(Polynomial.evalRingHom 0).comp (insert (Polynomial.C (p 0))
  (Polynomial.C (p 1)) (p 3))
 have he:(eval p).comp zeroX.toRingHom=right:=by
  apply ringHom_ext
  · intro a
    simp[right,insert_C,zeroX]
  · intro i
    fin_cases i<;>simp[right,insert,zeroX,uVar,vVar,xVar,zVar]
 exact DFunLike.congr_fun he P
theorem visible(j:Branch P A D)(hn:¬xVar^2∣D.shift P):
  grad (D.shift P)≠0∨bias (D.shift P)≠0:=by
 by_contra! he
 obtain⟨Q,hQ⟩:=j.lower
 rw[pow_one] at hQ
 have hz:zeroX Q=0:=by
  apply MvPolynomial.funext
  intro p
  rw[read_zero,map_zero]
  have h:=linear j (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3)
  rw[he.1,he.2,Polynomial.eval_zero,zero_mul,add_zero,hQ,map_mul,insert_X,
   Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero] at h
  exact h
 have hx:=remainder Q
 rw[hz,sub_zero] at hx
 exact hn (by rw[hQ,pow_two];exact mul_dvd_mul_left _ hx)
def key(P:Panel):Poly:=if grad P=0 then bias P else grad P
theorem key_ne(j:Branch P A D)(hn:¬xVar^2∣D.shift P):
  key (D.shift P)≠0:=by
 unfold key
 split
 · exact(visible j hn).resolve_left (not_not.mpr ‹_›)
 · assumption
theorem key_degree(P:Panel):(key P).natDegree≤degreeOf 3 P:=by
 unfold key
 split
 · exact bias_degree _
 · exact grad_degree _
theorem key_live(j:Branch P A D)(hs:sample f z P=0)(hd:D.hit f z)
  (hk:(key (D.shift P)).eval z≠0):(grad (D.shift P)).eval z≠0:=by
 intro he
 have h:=determine j hs hd
 rw[he,zero_mul,zero_add] at h
 unfold key at hk
 split at hk<;>contradiction
end
section
variable{s t:Poly}{d:Exp}

/- QuartzSlopeChart -/
section
def ordinate(t:Poly):Panel:= -zp t*xVar+xVar^2*vVar+xVar^3*uVar
def tangent(t:Poly):Panel:= -zp t+MvPolynomial.C 2*xVar*vVar
def term(s t:Poly)(w:ℕ)(d:Exp):=
 zp s^(w-d 1)*ordinate t^d 0*tangent t^d 1*(zp s*xVar)^d 2*zVar^d 3
def chart(s t:Poly)(w:ℕ):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L (term s t w)
theorem mono(s t:Poly)(w:ℕ)(d:Exp)(c:L):
  chart s t w (monomial d c)=MvPolynomial.C c*term s t w d:=by
 have hh:chart s t w (monomial d 1)=term s t w d:=by
  simpa only[chart,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L (term s t w) d
 have he:monomial d c=c•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,hh,smul_eq_C_mul]
def dial(a:L):Poly:=Polynomial.C (a⁻¹)*Polynomial.X
def read(u v:Poly)(z a:L):Panel →+* Poly:=
 eval₂Hom Polynomial.C ![u,v,dial a,Polynomial.C z]
theorem read_C(u v:Poly)(z a c:L):
  read u v z a (MvPolynomial.C c)=Polynomial.C c:=eval₂Hom_C ..
theorem read_X(u v:Poly)(z a:L):read u v z a xVar=dial a:=eval₂Hom_X' ..
theorem read_Z(u v:Poly)(z a:L):read u v z a zVar=Polynomial.C z:=eval₂Hom_X' ..
theorem read_U(u v:Poly)(z a:L):read u v z a uVar=u:=eval₂Hom_X' ..
theorem read_V(u v:Poly)(z a:L):read u v z a vVar=v:=eval₂Hom_X' ..
theorem read_zp(u v:Poly)(z a:L)(p:Poly):
  read u v z a (zp p)=Polynomial.C (p.eval z):=by
 induction p using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X,
   map_mul,map_pow,read_C,read_Z,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
theorem read_power(h:xVar^n∣P)(u v:Poly)(z a:L):
  Polynomial.X^n∣read u v z a P:=by
 have hh:=map_dvd (read u v z a) h
 rw[map_pow,read_X,dial,mul_pow] at hh
 exact(dvd_mul_left ..).trans hh
end

/- QuartzSlopeWarp -/
section
def liftU(u v:Poly)(a b:L):Poly:=
 -Polynomial.C b*dial a+dial a^2*v+dial a^3*u
def liftV(v:Poly)(a b:L):Poly:= -Polynomial.C b+2*dial a*v
theorem dial_inv(ha:a≠0):
  Polynomial.C a*dial a=Polynomial.X:=by
 rw[dial,←mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem read_chart(hw:degreeOf 1 P≤w)(ha:s.eval z≠0){g:Poly}
  (hv:liftV v (s.eval z) (t.eval z)=Polynomial.C (s.eval z)*g)(u:Poly):
  read u v z (s.eval z) (chart s t w P) =
   Polynomial.C (s.eval z)^w*insert (liftU u v (s.eval z) (t.eval z)) g z P:=by
 have hU:read u v z (s.eval z) (ordinate t)=liftU u v (s.eval z) (t.eval z):=by
  simp only[ordinate,liftU,map_add,map_mul,map_pow,map_neg,read_zp,read_X,read_V,read_U]
 have hV:read u v z (s.eval z) (tangent t)=Polynomial.C (s.eval z)*g:=by
  rw[←hv,tangent,liftV,map_add,map_mul,map_mul,map_neg,read_zp,read_C,map_ofNat,
   read_X,read_V]
 rw[P.as_sum,map_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=degreeOf_le_iff.mp hw d hd
 rw[mono,term,map_mul,read_C,map_mul,map_mul,map_mul,map_mul,map_pow,read_zp,map_pow,hU,
  map_pow,hV,map_pow,map_mul,read_zp,read_X,dial_inv ha,map_pow,read_Z,insert_monomial,mul_pow]
 conv_rhs=>lhs;rw[←Nat.sub_add_cancel h,pow_add]
 ring
theorem split(hf:f.eval 0=0):
  ∃p:Poly,f=Polynomial.X*(Polynomial.C (f.derivative.eval 0)+Polynomial.X*p):=by
 obtain⟨g,hg⟩:=Polynomial.X_dvd_iff.mpr
  (show f.coeff 0=0 by rwa[Polynomial.coeff_zero_eq_eval_zero])
 have h:f.derivative.eval 0=g.eval 0:=by
  rw[hg,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
   Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
 obtain⟨p,hp⟩:=Polynomial.X_dvd_iff.mpr
  (show(g-Polynomial.C (f.derivative.eval 0)).coeff 0=0 by
   rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,Polynomial.eval_C,h,sub_self])
 refine⟨p,?_⟩
 rw[←hp,add_sub_cancel,hg]
end

/- QuartzSlopeTangent -/
section
theorem lift(ha:a≠0)(hf:f.eval 0=0)(he:a*f.derivative.eval 0+b=0):
  ∃u v,liftU u v a b=f∧liftV v a b=Polynomial.C a*f.derivative:=by
 obtain⟨p,hp⟩:=split hf
 obtain⟨q,hq⟩:(2:Poly)∣p.derivative:=by
  refine⟨Polynomial.C (2:L)⁻¹*p.derivative,?_⟩
  rw[←mul_assoc,←show Polynomial.C (2:L)=(2:Poly) from map_ofNat _ _,
   ←map_mul,mul_inv_cancel₀ Rigid.double_nz,map_one,one_mul]
 let s:=Polynomial.C a
 have hx:s*dial a=Polynomial.X:=dial_inv ha
 have hb: -Polynomial.C b=s*Polynomial.C (f.derivative.eval 0):=by
  rw[←map_neg,show -b=_ from (eq_neg_of_add_eq_zero_left he).symm,map_mul]
 refine⟨-s^3*q,s^2*(p+Polynomial.X*q),?_,?_⟩
 · conv_rhs=>rw[hp]
   rw[liftU,hb,←hx]
   ring
 · have hd:f.derivative=Polynomial.C (f.derivative.eval 0) +
     2*Polynomial.X*p+Polynomial.X^2*(2*q):=by
    conv_lhs=>rw[hp]
    rw[Polynomial.derivative_mul,Polynomial.derivative_X,map_add,Polynomial.derivative_C,
     Polynomial.derivative_mul,Polynomial.derivative_X,hq]
    ring
   conv_rhs=>rw[hd]
   rw[liftV,hb,←hx]
   change _=s*_
   ring
theorem transfer(hw:degreeOf 1 Q≤w)
  (ha:s.eval z≠0)(hf:f.eval 0=0)
  (he:s.eval z*f.derivative.eval 0+t.eval z=0)
  (hp:sample f z P=0)(hv:degreeOf 1 P≤1)(R:Panel)
  (ht:xVar^n∣chart s t w Q-chart s t 1 P*R):
  Polynomial.X^n∣sample f z Q:=by
 obtain⟨u,v,hu,hv'⟩:=lift ha hf he
 have hh:=read_power ht u v z (s.eval z)
 unfold sample at hp
 rw[map_sub,map_mul,read_chart hw ha hv',read_chart hv ha hv',hu,
  hp,mul_zero,zero_mul,sub_zero] at hh
 exact(((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow w).dvd_mul_left.mp hh
theorem contact(j:Branch P A D)(hw:degreeOf 1 Q≤w)
  (hv:degreeOf 1 P≤1)(hs:sample f z P=0)(hd:D.hit f z)
  (hk:(key (D.shift P)).eval z≠0)
  (R:Panel)(ht:xVar^n ∣
   chart (grad (D.shift P)) (bias (D.shift P)) w (D.move Q) -
   chart (grad (D.shift P)) (bias (D.shift P)) 1 (D.move P)*R):
  (Polynomial.X-Polynomial.C D.α)^n∣sample f z Q:=by
 apply Sheet.remove_taylor
 rw[←moved]
 refine transfer ((D.move_slope _).trans hw) (key_live j hs hd hk) ?_
  (determine j hs hd) ?_ ((D.move_slope _).trans hv) R ht
 · rw[delta_zero,sub_eq_zero];exact hd
 · rw[moved,hs,map_zero]
end

/- QuartzSlopeDifference -/
section
theorem insert_congr{d:Poly}(hu:d∣u-v)(f:Poly)
  (Q:Panel)(z:L):
  d∣insert u f z Q-insert v f z Q:=by
 induction Q using MvPolynomial.induction_on with
 | C a=>rw[insert_C,insert_C,sub_self];exact dvd_zero _
 | add P Q hP hQ=>
  rw[map_add,map_add,add_sub_add_comm]
  exact dvd_add hP hQ
 | mul_X P i hP=>
  rw[map_mul,map_mul]
  apply sub_product hP
  fin_cases i
  · change d∣insert u f z uVar-insert v f z uVar
    rw[insert_U,insert_U]
    exact hu
  · change d∣insert u f z vVar-insert v f z vVar
    rw[insert_V,insert_V,sub_self]
    exact dvd_zero _
  · change d∣insert u f z xVar-insert v f z xVar
    rw[insert_X,insert_X,sub_self]
    exact dvd_zero _
  · change d∣insert u f z zVar-insert v f z zVar
    rw[insert_Z,insert_Z,sub_self]
    exact dvd_zero _
theorem residue(h:Ready P)(hu:Polynomial.X^3∣u-v)
  (hf:Polynomial.X^4∣insert u f z P-insert v f z P):
  Polynomial.X^4∣(u-v)*difference P z u v:=by
 obtain⟨Q,hQ⟩:=h.form
 have hc:Polynomial.X^4∣Polynomial.X^2*(insert u f z Q-insert v f z Q):=by
  rw[show(Polynomial.X:Poly)^4=Polynomial.X^2*Polynomial.X^2 from pow_add _ 2 2]
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by decide:2≤3)).trans (insert_congr hu f Q z))
 have hx:Polynomial.X^4∣Polynomial.X *
   (small P z u+ramp P z u*f-(small P z v+ramp P z v*f)):=by
  rw[pow_succ',add_sub_add_comm,←sub_mul]
  exact mul_dvd_mul_left _ (dvd_add (small_congr hu _ _) (dvd_mul_of_dvd_left (ramp_congr hu _ _) _))
 rw[hQ,hQ,add_sub_add_comm,add_sub_add_comm,←mul_sub,←mul_sub,lower_diff] at hf
 exact(dvd_add_left hx).mp ((dvd_add_left hc).mp hf)
theorem distinguished(h:Ready P)(hl:(line P).eval z≠0)
  (ht:(top P).eval z*c=(line P).eval z)(hu:u.eval 0=c)(hv:v.eval 0=c)
  (hd:u-v=Polynomial.X^3)(f:Poly):
  ¬ Polynomial.X^4∣insert u f z P-insert v f z P:=by
 intro hh
 have hr:=residue h (show Polynomial.X^3∣u-v by rw[hd]) hh
 rw[hd,pow_succ (Polynomial.X:Poly) 3] at hr
 have hg:=(mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp hr
 rw[Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at hg
 simp only[difference,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_pow,Polynomial.eval_C,hu,hv,ht,sub_self,mul_zero,add_zero] at hg
 exact mul_ne_zero (pow_ne_zero 3 (right_ne_zero_of_mul (ht.trans_ne hl)))
  (left_ne_zero_of_mul (ht.trans_ne hl)) hg
end

/- QuartzSlopeSharp -/
section
theorem test_order(j:Branch P A D)(hv:degreeOf 1 P≤1)
  (ha:s.eval z≠0)(hl:(line (A.move P)).eval z≠0)
  (t:Poly):¬ xVar^4∣chart s t 1 (D.move P):=by
 intro hd
 let a:=s.eval z
 let b:=t.eval z
 let shift:=D.c z-A.c z
 let g:Poly:= -Polynomial.C (b/a)
 let rep (u:Poly):=liftU u 0 a b+Polynomial.C shift
 have he:liftV 0 (s.eval z) (t.eval z)=Polynomial.C (s.eval z)*g:=by
  unfold liftV g
  rw[mul_zero,add_zero,mul_neg,←map_mul,mul_div_cancel₀ _ ha]
 have hh (u:Poly):Polynomial.X^4∣insert (rep u) g z (A.move P):=by
  have hx:=read_power hd u 0 z (s.eval z)
  rw[read_chart ((D.move_slope P).trans hv) ha he,move_to j.same] at hx
  exact(((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow 1).dvd_mul_left.mp hx
 have hn (u:Poly):(rep u).eval 0=shift:=by simp[rep,liftU,dial]
 have hm:rep (Polynomial.C a^3)-rep 0=Polynomial.X^3:=by
  rw[←dial_inv (show a≠0 from ha)]
  unfold rep liftU
  ring
 exact distinguished j.ready hl (j.root z) (hn _) (hn _) hm g (dvd_sub (hh _) (hh _))
theorem sharp(j:Branch P A D)(hv:degreeOf 1 P≤1)(hs:s≠0)(t:Poly):
  ¬ xVar^4∣chart s t 1 (D.move P):=by
 obtain⟨z,hz⟩:∃z,(s*line (A.move P)).eval z≠0:=by
  by_contra! hn
  exact mul_ne_zero hs j.active (Polynomial.funext (fun z=>by rw[hn,Polynomial.eval_zero]))
 rw[Polynomial.eval_mul] at hz
 exact test_order j hv (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz) t
theorem free(j:Branch P A D)(hv:degreeOf 1 P≤1)
  (hs:s≠0)(t:Poly)(h:xVar^n∣chart s t 1 (D.move P)*Q):
  xVar^(n-3)∣Q:=by
 by_cases hn:n≤3
 · rw[Nat.sub_eq_zero_of_le hn,pow_zero]
   exact one_dvd _
 exact Axis.Biform.strip (n:=3) (prime_X (i:=(2:Fin 4))) (sharp j hv hs t)
  (by rwa[Nat.sub_add_cancel (by omega:3≤n)])
end
section
variable{H J:ℕ}

/- QuartzSlopeShape -/
section
def fits(E H:ℕ)(d:Exp):=
 d 1+3*d 0≤d 2∧d 3+E*(2*d 1+3*d 0)≤H+E*d 2
def Shape(E H:ℕ)(P:Panel):= ∀d∈P.support,fits E H d
namespace Shape
theorem extend(p:Shape E H P)(h:H≤J):Shape E J P:=
 fun d hd=>⟨(p d hd).1,(p d hd).2.trans (Nat.add_le_add_right h _)⟩
theorem add(p:Shape E H P)(q:Shape E H Q):Shape E H (P+Q):=by
 intro d hd
 exact(mem_union.mp (support_add hd)).elim (p d) (q d)
theorem mul(p:Shape E H P)(q:Shape E J Q):Shape E (H+J) (P*Q):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 obtain⟨h₁,h₂⟩:=p a ha
 obtain⟨h₃,h₄⟩:=q b hb
 simp only[fits,Finsupp.add_apply,Nat.mul_add] at *
 omega
theorem pow(p:Shape E H P)(n:ℕ):Shape E (n*H) (P^n):=by
 induction n with
 | zero=>
  rw[pow_zero]
  intro d hd
  rw[support_one,mem_singleton] at hd
  simp[fits,hd]
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact ih.mul p
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Panel}
  (h:∀i∈s,Shape E H (f i)):Shape E H (∑i∈s,f i):=by
 intro d hd
 obtain⟨i,hi,hf⟩:=mem_biUnion.mp (support_sum hd)
 exact h i hi _ hf
theorem neg(p:Shape E H P):Shape E H (-P):=by
 intro d hd
 rw[support_neg] at hd
 exact p d hd
theorem constant(c:L):Shape E 0 (MvPolynomial.C c):=by
 intro d hd
 have h:d=0:=by
  rw[MvPolynomial.C_apply,support_monomial] at hd
  split at hd
  · exact(notMem_empty _ hd).elim
  exact mem_singleton.mp hd
 simp[h,fits]
theorem variableZ:Shape E 1 zVar:=by
 intro d hd
 rw[zVar,support_X,mem_singleton] at hd
 simp[hd,fits]
theorem seed(h:s.natDegree≤H):Shape E H (zp s):=by
 intro d hd
 have h₁:=jdeg_le.mp (zp_jdeg s).le d hd
 have h₂:=(le_degreeOf_of_mem_support 3 hd).trans ((zp_degree _).trans h)
 have h₃:d 0=0:=by omega
 have h₄:d 1=0:=by omega
 simp only[fits,h₃,h₄,Nat.mul_zero]
 omega
theorem later(p:Shape E E P):Shape E 0 (P*xVar):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[xVar,support_X,mem_singleton] at hb
 obtain⟨h₁,h₂⟩:=p a ha
 simp[fits,hb,Nat.mul_add]
 rw[Nat.mul_add] at h₂
 omega
theorem atom{i:Fin 4}{k:ℕ}
  (hh:fits E H (Finsupp.single 2 k+Finsupp.single i 1)):
  Shape E H (xVar^k*MvPolynomial.X i):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[xVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
 rw[support_X,mem_singleton] at hb
 rwa[ha,hb]
theorem ordinary(h:t.natDegree≤E):Shape E 0 (ordinate t):=by
 refine((seed h).neg.later.add (atom ?_)).add (atom ?_)<;>simp[fits]<;>omega
theorem differential(h:t.natDegree≤E):Shape E E (tangent t):=by
 rw[tangent,mul_assoc]
 apply(seed h).neg.add
 have hc:Shape E E (xVar*vVar):=by
  simpa only[pow_one] using (atom (k:=1) (H:=E) (E:=E) (i:=1)
   (by simp[fits];omega))
 simpa only[zero_add] using (constant 2).mul hc
end Shape
end

/- QuartzSlopeCap -/
section
theorem term_shape(hs:s.natDegree≤E)(ht:t.natDegree≤E)(hv:d 1≤w)
  (hz:d 3≤H):Shape E (H+w*E) (term s t w d):=by
 have h:=(((((Shape.seed (E:=E) hs).pow (w-d 1)).mul ((Shape.ordinary ht).pow (d 0))).mul
  ((Shape.differential ht).pow (d 1))).mul ((Shape.seed (E:=E) hs).later.pow (d 2))).mul
   ((Shape.variableZ (E:=E)).pow (d 3))
 refine h.extend ?_
 rw[Nat.sub_mul,Nat.mul_zero,Nat.mul_zero,Nat.mul_one]
 have:=Nat.mul_le_mul_right E hv
 omega
theorem chart_shape(hs:s.natDegree≤E)(ht:t.natDegree≤E)
  (hv:degreeOf 1 P≤w)(hz:degreeOf 3 P≤H):
  Shape E (H+w*E) (chart s t w P):=by
 rw[P.as_sum,map_sum]
 apply Shape.sum
 intro d hd
 rw[mono]
 simpa only[zero_add] using (Shape.constant (E:=E) (P.coeff d)).mul (term_shape (d:=d) hs ht
  (degreeOf_le_iff.mp hv d hd) ((le_degreeOf_of_mem_support 3 hd).trans hz))
theorem seed_shift(D:Frame)(hu:jdeg P≤4)(he:degreeOf 3 P+4≤E):
  degreeOf 3 (D.shift P)≤E:=by
 rw[D.shift_scale]
 exact(Projection.seed_scale _).trans
  ((D.move_seed _).trans ((Nat.add_le_add_left hu _).trans he))
def project(D:Frame)(P:Panel)(w:ℕ):=
 (chart (grad (D.shift P)) (bias (D.shift P)) w).comp D.move.toLinearMap
theorem law_shape(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(D:Frame):
  Shape E (2*E) (project D P 1 P):=by
 have hs:=seed_shift D hu he
 have hz:=(D.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 rw[show 2*E=E+1*E by omega]
 exact chart_shape (s:=grad (D.shift P)) (t:=bias (D.shift P)) ((grad_degree _).trans hs) ((bias_degree _).trans hs)
  ((D.move_slope P).trans hv) hz
theorem report_shape(hu:jdeg P≤4)(he:degreeOf 3 P+4≤E)(D:Frame)
  (hp:Q∈box B w S h):
  Shape E (S+B+w*E) (project D P w Q):=by
 have hs:=seed_shift D hu he
 by_cases hn:Q=0
 · rw[hn,map_zero]
   intro d hd
   rw[support_zero] at hd
   exact(notMem_empty d hd).elim
 obtain⟨hu',hv',hz,_⟩:=box_caps hp hn
 exact chart_shape (s:=grad (D.shift P)) (t:=bias (D.shift P)) ((grad_degree _).trans hs) ((bias_degree _).trans hs)
  ((D.move_slope Q).trans hv') ((D.move_seed _).trans (Nat.add_le_add hz.le hu'))
end
end
end
end
end Slope
end Pressure
end Quartz72
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSlopeTick -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}
variable{s t:Poly}{d:Exp}
variable{H J:ℕ}
section
def width(E H l i:ℕ):=H+1+E*(l-i)-E*i
@[ext] structure Tick (E H n:ℕ) where
 j:ℕ
 l:ℕ
 i:ℕ
 z:ℕ
 hj:j<n
 hl:l<n-3*j
 hi:i≤l
 hz:z<width E H l i
namespace Tick
def bundle(E H n:ℕ):
  Tick E H n ≃ ((j:Fin n)×(l:Fin (n-3*j.val)) ×
   (i:Fin (l.val+1))×Fin (width E H l.val i.val)) where
 toFun t:=⟨⟨t.j,t.hj⟩,⟨t.l,t.hl⟩,⟨t.i,Nat.lt_succ_of_le t.hi⟩,⟨t.z,t.hz⟩⟩
 invFun t:=⟨t.1,t.2.1,t.2.2.1,t.2.2.2,t.1.isLt,t.2.1.isLt,Nat.le_of_lt_succ t.2.2.1.isLt,
  t.2.2.2.isLt⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance finite (E H n:ℕ):Fintype (Tick E H n):=
 Fintype.ofEquiv _ (bundle E H n).symm
def jet(t:Tick E H n):=vector t.j t.i (t.l+3*t.j) t.z
theorem injective:Function.Injective (jet (E:=E) (H:=H) (n:=n)):=by
 intro t s he
 have h₁:t.j=s.j:=DFunLike.congr_fun he 0
 have h₂:t.l+3*t.j=s.l+3*s.j:=DFunLike.congr_fun he 2
 exact Tick.ext h₁ (by omega) (DFunLike.congr_fun he 1) (DFunLike.congr_fun he 3)
theorem width_iff{j l i z:ℕ}(hi:i≤l):
  z<width E H l i↔z+E*(2*i+3*j)≤H+E*(l+3*j):=by
 unfold width
 rw[Nat.mul_sub,two_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
 have:=Nat.mul_le_mul_left E hi
 omega
theorem mem:
  d∈Set.range (jet:Tick E H n→Exp)↔fits E H d∧d 2<n:=by
 constructor
 · rintro ⟨t,rfl⟩
   simp only[jet,fits,vector₀,vector₁,vector₂,vector₃]
   have hh:=t.hl
   exact⟨⟨Nat.add_le_add_right t.hi _,(width_iff t.hi).mp t.hz⟩,by omega⟩
 · rintro ⟨⟨hi,hz⟩,hl⟩
   refine⟨⟨d 0,d 2-3*d 0,d 1,d 3,by omega,by omega,by omega,?_⟩,?_⟩
   · rw[width_iff (j:=d 0) (by omega),Nat.sub_add_cancel (by omega)]
     exact hz
   · ext i
     fin_cases i<;>simp[jet]<;>omega
end Tick
end

/- QuartzSlopeTickCount -/
section
def size(n:ℕ):= ∑j∈range n, ∑l∈range (n-3*j),(l+1)
theorem sum_width{l:ℕ}(h:E*l≤H+1):
  ∑i∈range (l+1),width E H l i=(l+1)*(H+1):=by
 have he (i:ℕ) (hi:i∈range (l+1)):
   width E H l i+E*i=H+1+E*(l-i):=by
  apply Nat.sub_add_cancel
  exact(Nat.mul_le_mul_left E (Nat.le_of_lt_succ (mem_range.mp hi))).trans
   (h.trans (Nat.le_add_right ..))
 have ht:=sum_congr (s₁:=range (l+1)) rfl he
 have hm:=sum_range_reflect (fun i=>E*i) (l+1)
 simp only[Nat.add_sub_cancel] at hm
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,hm] at ht
 exact Nat.add_right_cancel ht
theorem card(h:E*n≤H+1):Fintype.card (Tick E H n)=size n*(H+1):=by
 rw[Fintype.card_congr (Tick.bundle E H n)]
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[size,sum_mul,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun j _=> ?_
 rw[sum_mul,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun l _=> ?_
 rw[Fin.sum_univ_eq_sum_range (fun i=>width E H l.val i)]
 exact sum_width ((Nat.mul_le_mul_left E (l.isLt.le.trans (Nat.sub_le ..))).trans h)
open Module
def shade(E H n:ℕ):Submodule L Panel:=
 restrictSupport L (Set.range (Tick.jet:Tick E H n→Exp))
def shadeBasis(E H n:ℕ):Basis (Tick E H n) L (shade E H n):=
 (basisRestrictSupport L (Set.range (Tick.jet:Tick E H n→Exp))).reindex
  (Equiv.ofInjective _ Tick.injective).symm
instance (E H n:ℕ):Module.Finite L (shade E H n):= .of_basis (shadeBasis E H n)
theorem shade_rank(hh:E*n≤H+1):finrank L (shade E H n)=size n*(H+1):=
 (finrank_eq_card_basis (shadeBasis E H n)).trans (card hh)
theorem mem_shade(h:P∈shade E H n)(hd:d∈P.support):fits E H d∧d 2<n:=by
 rw[shade,mem_restrictSupport_iff] at h
 exact Tick.mem.mp (h hd)
theorem shade_shape(Q:shade E H n):Shape E H Q.val:=
 fun _ hd=>(mem_shade Q.property hd).1
theorem shade_zero(Q:shade E H n)(h:xVar^n∣Q.val):Q=0:=by
 apply Subtype.ext
 change Q.val=0
 by_contra hn
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 exact(mem_shade Q.property hd).2.not_ge (divide_iff.mp h d hd)
def test(E H n:ℕ):Panel →ₗ[L] (Tick E H n→ L):=
 LinearMap.pi (fun i=>MvPolynomial.lcoeff L (Tick.jet i))
theorem test_zero(h:Shape E H P)(hz:test E H n P=0):xVar^n∣P:=by
 refine divide_iff.mpr fun d hd=>le_of_not_gt fun h'=> ?_
 obtain⟨i,rfl⟩:=Tick.mem.mpr ⟨h d hd,h'⟩
 exact mem_support_iff.mp hd (congrFun hz i)
end

/- QuartzSlopeReport -/
section
open Module
abbrev reserve(B w S E:ℕ):=S+B+w*E
abbrev Pad(B w S E n:ℕ):=shade E (reserve B w S E-2*E) (n-3)
def board(P:Panel)(D:Frame)(B w S h E n:ℕ):
  (box B w S h×Pad B w S E n) →ₗ[L] (Tick E (reserve B w S E) n→ L):=
 (test E (reserve B w S E) n).comp (LinearMap.coprod
  ((project D P w).comp (box B w S h).subtype)
  ((LinearMap.mulLeft L (project D P 1 P)).comp
   (shade E (reserve B w S E-2*E) (n-3)).subtype))
def Active(P:Panel)(A D:Frame)(n:ℕ):=
 n≠0→Branch P A D∧grad (D.shift P)≠0
theorem board_zero(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  {R:Pad B w S E n}{U:box B w S h}
  (hz:board P D B w S h E n (U,R)=0):
  xVar^n∣project D P w U.val+project D P 1 P*R.val:=by
 have hm:2*E+(reserve B w S E-2*E)=reserve B w S E:=by
  unfold reserve
  rw[add_mul] at hs
  omega
 have ht:=(law_shape hu hv he D).mul (shade_shape R)
 rw[hm] at ht
 exact test_zero ((report_shape hu he D U.property).add ht) hz
theorem inject(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n)
  (R:Pad B w S E n)(hz:board P D B w S h E n (0,R)=0):R=0:=by
 have hd:=board_zero hu hv he hs hz
 rw[Submodule.coe_zero,map_zero,zero_add] at hd
 apply shade_zero
 by_cases hn:n=0
 · subst n;change xVar^0∣R.val;rw[pow_zero];exact one_dvd _
 obtain⟨j,hj⟩:=ha hn
 exact free j hv hj (bias (D.shift P)) hd
abbrev Report(P:Panel) (D:Frame) (B w S h E n:ℕ):=
 Discount.Space (board P D B w S h E n)
def cost(B w S E n:ℕ):=
 size n*(reserve B w S E+1)-size (n-3)*(reserve B w S E-2*E+1)
theorem rank(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n)(B w h:ℕ):
  finrank L (Report P D B w S h E n)=cost B w S E n:=by
 have hh:=Discount.rank _ (inject (h:=h) (B:=B) (w:=w) hu hv he hs ha)
 have h₀:E*n≤reserve B w S E+1:=by
  unfold reserve
  rw[add_mul,mul_comm n E] at hs
  omega
 have h₁:E*(n-3)≤reserve B w S E-2*E+1:=by
  unfold reserve
  rw[add_mul,mul_comm n E] at hs
  rw[Nat.mul_sub]
  omega
 rw[finrank_pi L,card h₀,shade_rank h₁] at hh
 exact Nat.eq_sub_of_add_eq hh
theorem report_contact(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n){U:box B w S h}
  (hz:Discount.outer (board P D B w S h E n) U=0)
  (hp:sample f z P=0)(hd:D.hit f z)(hk:(key (D.shift P)).eval z≠0):
  (Polynomial.X-Polynomial.C D.α)^n∣sample f z U.val:=by
 by_cases hn:n=0
 · rw[hn,pow_zero];exact one_dvd _
 obtain⟨R,hR⟩:=Discount.lift hz
 have ht:=board_zero hu hv he hs hR
 have hw:degreeOf 1 U.val≤w:=degreeOf_le_iff.mpr fun d hd=>(mem_box.mp U.property d hd).2.1
 apply contact (ha hn).1 hw hv hp hd hk (-R.val)
 rw[mul_neg,sub_neg_eq_add]
 exact ht
end
end Slope
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{f:K→ Polynomial L}{Γ:Finset K}

/- QuartzSlopeGroup -/
section
namespace Cards
variable(R:Cards P A q)
def order(d:Plan)(i:I):=
 if R.tags i= .once∧Slope.grad ((R.alt i).shift P)≠0 then d.b₁ else 0
def slopeFee(d:Plan)(S E:ℕ)(t:Tag):=
 if t= .once then Slope.cost d.B d.w S E d.b₁ else 0
abbrev Slopes(d:Plan) (S h E:ℕ):=
 (i:I)→ Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)
instance (d:Plan) (S h E:ℕ):Module.Finite L (R.Slopes d S h E):=by
 unfold Slopes
 infer_instance
def slopeGate(d:Plan)(S h E:ℕ):
  box d.B d.w S h →ₗ[L] R.Slopes d S h E:=
 LinearMap.pi fun i=>Discount.outer (Slope.board P (R.alt i) d.B d.w S h E (R.order d i))
theorem live(d:Plan)(i:I):Slope.Active P (A i) (R.alt i) (R.order d i):=by
 intro hn
 rw[order] at hn
 split at hn
 · rename_i h
   exact⟨(R i).branch (Or.inl h.1),h.2⟩
 · contradiction
theorem room(hs:(d.b₁+2)*E≤S)(i:I):(R.order d i+2)*E≤S:=by
 refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ _)) hs
 unfold order
 split<;>omega
theorem rank(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(d.b₁+2)*E≤S)(h:ℕ):
  finrank L (R.Slopes d S h E)≤ ∑i,slopeFee d S E (R.tags i):=by
 let _:∀i:I,Module.Free L (Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)):=
  fun _=>inferInstance
 unfold Slopes
 rw[finrank_pi_fintype]
 refine sum_le_sum fun i _=> ?_
 rw[Slope.rank hu hv he (R.room hs i) (R.live d i)]
 unfold order slopeFee
 split
 · rename_i h
   rw[ite_eq_left h.1]
 · simp only[Slope.cost,Slope.size,range_zero,sum_empty,zero_mul,zero_tsub,zero_le]
def inclined(d:Plan)(P':Panel)(f:K→ Polynomial L)(Γ:Finset K):=
 ∀y∈Γ, ∀i,(R i).tag= .once→(R.alt i).hit (f y) (label y) →
  (Slope.key ((R.alt i).shift P)).eval (label y)≠0 →
  (Polynomial.X-Polynomial.C (A i).α)^d.b₁∣sample (f y) (label y) P'
theorem incline(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(d.b₁+2)*E≤S)
  (hp:Solves f Γ P){U:box d.B d.w S h}
  (hz:R.slopeGate d S h E U=0):R.inclined d U.val f Γ:=by
 intro y hy i ho hh hk
 have hg:=Slope.key_live ((R i).branch (Or.inl ho)) (hp y hy) hh hk
 have hn:Slope.grad ((R.alt i).shift P)≠0:=
  fun e=>hg (by rw[show(R i).D=R.alt i from rfl,e,Polynomial.eval_zero])
 have hx:=Slope.report_contact hu hv he (R.room hs i) (R.live d i) (U:=U)
  (congrFun hz i) (hp y hy) hh hk
 have hi:(R.alt i).α=(A i).α:=(R i).same
 rwa[hi,order,ite_eq_left (And.intro (show R.tags i= .once from ho) hn)] at hx
end Cards
end
section
variable{m:Bool}
namespace Adjust

/- QuartzSlopePlan -/
section
def charge(m:Bool)(t:Tag):=
 if m=true∧(t.simple∨t.moving) then 4 else t.credit
def gain(m:Bool)(d:Plan)(t:Tag):=d.bonus t+d.k*charge m t
def need(m:Bool)(d:Plan)(t:Tag):=d.m+gain m d t-d.k*t.main
def limit(m:Bool)(d:Plan):=
 max (max (gain m d .once) (gain m d .twice))
  (max (gain m d .mobile) (max (gain m d .forced) (gain m d .five)))
def backup(d:Plan)(t:Tag):=if t= .twice then d.b₂ else 0
def primary(m:Bool)(d:Plan)(t:I→Tag):Scheme:=
 ⟨d.B,d.w,fun i=>need m d (t i)⟩
def secondary(d:Plan)(t:I→Tag):Scheme:=
 ⟨d.B,d.w,fun i=>backup d (t i)⟩
theorem under(m:Bool)(d:Plan){t:Tag}(h:4≤t.main):
  gain m d t≤limit m d:=by
 unfold limit
 cases t<;>first | contradiction | simp[Tag.main] at h | omega
 all_goals omega
variable{A:Frame}{n:ℕ}(e:Entry P A n)(u:Polynomial L)(z:L)
def mark(e:Entry P A n):=
 Entry.fixedMark P A*if e.tag= .once then Slope.key (e.D.shift P) else 1
def loss:= ¬ A.hit u z∧4≤n∧(mark e).eval z=0
theorem held(hh:¬loss e u z):¬ e.stationary u z:=by
 intro hs
 apply hh
 refine⟨hs.1,e.order_ge (Or.imp_right Or.inl hs.2.1),?_⟩
 rw[mark,Polynomial.eval_mul,hs.2.2,zero_mul]
theorem unmarked(hm:¬ A.hit u z)(hh:¬loss e u z)
  (hs:e.tag.simple∨e.tag.moving):(line (A.move P)).eval z≠0:=by
 have hn:line (A.move P)≠0:=
  hs.elim (fun g=>(e.branch g).active) (fun g=>(e.mobile g).line_ne)
 have hc:=e.order_ge (Or.imp_right Or.inr hs)
 intro he
 apply hh
 refine⟨hm,hc,?_⟩
 rw[mark,Entry.fixedMark,ite_eq_right hn,Polynomial.eval_mul,he,zero_mul]
theorem live(hm:¬ A.hit u z)(hh:¬loss e u z)(hs:e.tag= .once):
  (Slope.key (e.D.shift P)).eval z≠0:=by
 intro he
 apply hh
 refine⟨hm,e.order_ge (Or.inl (Or.inl hs)),?_⟩
 rw[mark,ite_eq_left hs,Polynomial.eval_mul,he,mul_zero]
def loan(m:Bool):=if A.hit u z then n else if loss e u z then 0 else charge m e.tag
def value(m:Bool)(d:Plan):=if A.hit u z then need m d e.tag else
  if loss e u z∨e.variableMiss d.bM u z then 0 else d.bonus e.tag
theorem local_credit(m:Bool)(d:Plan):
  (if A.hit u z then d.m else 0)+gain m d e.tag ≤
  value e u z m d+d.k*loan e u z m +
   (if loss e u z then limit m d else 0) +
   (if e.variableMiss d.bM u z then d.bM else 0):=by
 by_cases hh:A.hit u z
 · rw[ite_eq_left hh,value,ite_eq_left hh,loan,ite_eq_left hh,need,e.main]
   omega
 rw[ite_eq_right hh,value,ite_eq_right hh,loan,ite_eq_right hh,zero_add]
 by_cases hx:loss e u z
 · simp only[ite_eq_left hx]
   have hp:=under m d (t:=e.tag) (by rw[e.main];exact hx.2.1)
   omega
 simp only[ite_eq_right hx,add_zero]
 by_cases hy:e.variableMiss d.bM u z
 · rw[ite_eq_left hy]
   have hb:e.tag= .mobile:=hy.2.1
   rw[gain,hb,Plan.bonus]
   omega
 · rw[ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),gain]
   omega
end

/- QuartzSlopeDebit -/
section
variable(R:Cards P A q)
theorem marked{D:Frame}{n:ℕ}(e:Entry P D n)
  (hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:xVar^n∣D.shift P)(hn:4≤n):
  mark e≠0∧(mark e).natDegree≤2*E:=by
 have hr:=Flank.ready hi hu hv ((pow_dvd_pow _ hn).trans hh)
 have hm:=(D.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 have hj:=Entry.fixedMark_ne hr
 have hd:=Entry.fixedMark_bound hm
 rw[mark,two_mul]
 split
 · rename_i ht
   have hs:=e.sharp
   rw[ht,Tag.second] at hs
   exact⟨mul_ne_zero hj (Slope.key_ne (e.branch (Or.inl ht)) hs),
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd ((Slope.key_degree _).trans
     (Slope.seed_shift e.D hu he)))⟩
 rw[mul_one]
 exact⟨hj,hd.trans (Nat.le_add_right ..)⟩
def faults(f:Polynomial L)(z:L):=(univ.filter fun i=>loss (R i) f z).card
theorem debit(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(f:K→ Polynomial L)
  (Γ:Finset K)(μ:ℕ):
  (μ+1)*(Γ.filter fun y=>μ<faults R (f y) (label y)).card≤2*cnt q 4*E:=by
 have hc:Cards.count R.tags (fun t=>4≤t.main)=cnt q 4:=by
  simp only[Cards.count,Cards.tags,Entry.main,cnt]
 rw[←hc,mul_comm 2,mul_assoc]
 refine R.debit (fun y i=>loss (R i) (f y) (label y)) ?_
 intro i
 simp only[Cards.tags,Entry.main]
 split
 · rename_i hn
   obtain⟨hm,hd⟩:=marked (R i) hi hu hv he (hh.vanish i) hn
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans hd
 · rename_i hn
   have hz:(Γ.filter fun y=>loss (R i) (f y) (label y))= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hn (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
def total(m:Bool)(d:Plan):= ∑i,gain m d (R.tags i)
def Loan(m:Bool)(f:Polynomial L)(z:L):=(∑i,loan (R i) f z m)≤ht P
theorem credit{f:Polynomial L}{z:L}(ha:target≤ score A f z)
  (hl:Loan R m f z)(hs:faults R f z≤μ)(hm:R.movingLoss d f z≤ν):
  d.m*target+total R m d≤(∑i,value (R i) f z m d) +
   d.k*ht P+limit m d*μ+d.bM*ν:=by
 have ht:=sum_le_sum (s:=univ) fun i _=>local_credit (R i) f z m d
 simp only[sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul] at ht
 have hc:=Nat.mul_le_mul_left d.m ha
 have hd:=Nat.mul_le_mul_left d.k hl
 have hf:=Nat.mul_le_mul_left (limit m d) hs
 have hg:=Nat.mul_le_mul_left d.bM hm
 unfold score at hc
 unfold faults at hf
 unfold Cards.movingLoss Cards.drift at hg
 unfold total Cards.tags
 rw[Nat.mul_comm d.m (Finset.card _)] at hc
 rw[Nat.mul_comm (limit m d) (Finset.card _)] at hf
 rw[Nat.mul_comm d.bM (Finset.card _)] at hg
 exact(Nat.add_le_add_right hc _).trans (ht.trans
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd _) hf) hg))
theorem basic{u:Polynomial L}{z:L}(hh:Exact A P q)(hp:sample u z P=0)
  (hl:Projection.Loan A P u z):Loan R false u z:=by
 apply hl
 intro i
 dsimp only[loan]
 split
 · exact⟨A i,rfl,by assumption,hh.vanish i⟩
 split
 · exact Projection.Allowed.zero _ _ _ _
 · have he:charge false (R i).tag=(R i).tag.credit:=by simp[charge]
   rw[he]
   exact(R i).alt_credit hp (by assumption) (held _ _ _ (by assumption))
end
end Adjust
end
end Deck

/- QuartzSlopeAdvance -/
section
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
open Deck.Adjust
theorem extra_loan{J:Companion C₀.P}(hJ:Split C₀.P J.Q)(he:Exceptional C₀ R)
  (hy:y∈C₀.Γ)(hn:sample (raw C₀.f y) (label y) J.Q≠0):
  Adjust.Loan R true (raw C₀.f y) (label y):=by
 have hp:=C₀.solves _ hy
 refine(degree_floor C₀.grid.injective (C₀.grid.degree y hy) hn _ ?_).trans J.height
 intro i
 dsimp only[loan]
 have hx:=C₀.exact_order.vanish i
 split
 · exact(frame r B V F w i).contact_at (by assumption) (J.contact _ _ hx)
 · rename_i hf
   split
   · rw[pow_zero];exact one_dvd _
   · rename_i hh
     by_cases hb:(R i).tag.simple∨(R i).tag.moving
     · rw[charge,ite_eq_left (And.intro rfl hb)]
       have h₄:=(R i).order_ge (Or.imp_right Or.inr hb)
       exact C₀.sweep R hJ he i ((pow_dvd_pow _ h₄).trans hx) hp (unmarked _ _ _ hf hh hb)
     have hc:charge true (R i).tag=0:=by
      rw[charge,ite_eq_right (by simp[hb])]
      cases hi:(R i).tag<;>simp[hi,Tag.simple,Tag.moving,Tag.credit] at hb ⊢
     rw[hc,pow_zero]
     exact one_dvd _
theorem favorable(hs:1000000000≤degreeOf 3 C₀.P)
  {m:Bool}(he:m=true→Exceptional C₀ R):
  ∃Δ⊆C₀.Γ,C₀.Γ.card≤Δ.card+109*E ∧
   ∀z∈Δ,Adjust.Loan R m (raw C₀.f z) (label z):=by
 obtain⟨U⟩:=C₀.witness hs
 let Δ:=C₀.Γ.filter (fun y=> ¬sample (raw C₀.f y) (label y) U.J.Q=0)
 have hΔ:Δ⊆C₀.Γ:=filter_subset ..
 refine⟨Δ,hΔ,?_,?_⟩
 · have hc:(C₀.Exc U.J).card+Δ.card=C₀.Γ.card:=card_filter_add_card_filter_not _
   have:=C₀.exc_budget U.J
   omega
 · intro z hz
   have hn:=(mem_filter.mp hz).2
   cases m
   · exact basic R C₀.exact_order (C₀.solves _ (hΔ hz)) (U.J.loan C₀.grid (hΔ hz) hn)
   · exact C₀.extra_loan R U.split (he rfl) (hΔ hz) hn
end Fixed
end Shared
end Axis
end
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
section
variable{f:K→ Polynomial L}{Γ:Finset K}
variable{m:Bool}
namespace Adjust

/- QuartzSlopeContact -/
section
variable(R:Cards P A q)
theorem contact(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q){y:K}(hy:y∈Γ)(hp:sample (f y) (label y) P=0)
  (ht:trained₄ A q (primary m d R.tags) P Q)
  (ht':trained₄ R.alt R.second (secondary d R.tags) P Q)
  (hm:Pulse.trained P Q A f Γ (R.mobile d))(hl:R.inclined d Q f Γ)(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(value (R i) (f y) (label y) m d)∣sample (f y) (label y) Q:=by
 let e:=R i
 rw[value]
 split
 · exact Cards.trained_at ht hp i (by assumption)
 · rename_i hmiss
   split
   · rw[pow_zero];exact one_dvd _
   · rename_i hn
     obtain⟨hk,hy'⟩:=not_or.mp hn
     have hx:=held _ _ _ hk
     by_cases hs:e.tag.simple
     · have hh:=e.at_branch hp hs hmiss hx
       rcases hs with h₁|h₂
       · rw[show(R i).tag= .once from h₁,Plan.bonus]
         exact hl y hy i h₁ hh (live _ _ _ hmiss hk h₁)
       · have hd:=Cards.trained_at ht' hp i hh
         have ha:(R.alt i).α=(A i).α:=e.same
         have hb:(secondary d R.tags).need i=d.bonus (R i).tag:=by
          simp only[secondary,backup,Cards.tags,show(R i).tag= .twice from h₂,
           ite_true,Plan.bonus]
         rwa[ha,hb] at hd
     by_cases hm':e.tag.moving
     · have hz:(Pulse.Site.mark ((A i).move P) (R.mobile d i)).eval (label y)≠0:=by
        have hd:R.mobile d i=d.bM:=ite_eq_left hm'
        rw[hd]
        exact fun hh=>hy' ⟨hmiss,hm',hh⟩
       have hh:=hm y hy i hmiss hz
       have hb:R.mobile d i=d.bonus (R i).tag:=by
        unfold Cards.mobile Cards.tags Plan.pulse
        change (if e.tag.moving then d.bM else 0)=d.bonus e.tag
        rw[ite_eq_left hm',show e.tag= .mobile from hm']
        rfl
       rwa[hb] at hh
     have hf:¬ e.tag.high:=by
      intro he
      have hr:=e.ready_here hi hu hv (hh.vanish i) (.inr (.inl he))
      exact hx ⟨hmiss,.inr he,e.forced_miss hp he hr hmiss⟩
     rw[d.ordinary _ hs hm' hf,pow_zero]
     exact one_dvd _
end

/- QuartzSlopeTrain -/
section
namespace Ledger
variable{Samples₀ Rows₀ k Space₀:Type*} [Field k][AddCommGroup Space₀][Module k Space₀]

/-- Charge each incidence once, by summing over the supporting indices. -/
theorem tally[Fintype Rows₀](Γ:Finset Samples₀)(U:Samples₀→Rows₀→ Prop)(s:Rows₀→ Prop)
  [∀z,DecidablePred (U z)] [∀j,DecidablePred fun z=>U z j][DecidablePred s]
  {E:ℕ}(hb:∀j,(Γ.filter fun z=>U z j).card≤ if s j then E else 0):
  (∑z∈Γ,(univ.filter (U z)).card)≤(univ.filter s).card*E:=by
 calc
  _= ∑j,(Γ.filter fun z=>U z j).card:=by
   simp only[Finset.card_filter]
   rw[sum_comm]
  _≤ ∑j,if s j then E else 0:=sum_le_sum fun j _=>hb j
  _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]

/-- The slots at each sample record coefficients in decreasing degree order. -/
abbrev Slots(Γ:Finset Samples₀) (δ:Samples₀→ℕ):=Σ z:Γ,Fin (δ z)

def gate(Γ:Finset Samples₀)(δ:Samples₀→ℕ)(h:ℕ)(F:Samples₀→ Space₀ →ₗ[k] Polynomial k):
  Space₀ →ₗ[k] (Slots Γ δ→k):=
 LinearMap.pi fun t=>(Polynomial.lcoeff k (h-1-t.2.val)).comp (F t.1)

theorem rank(k:Type*)[Field k](Γ:Finset Samples₀)(δ:Samples₀→ℕ):
  finrank k (Slots Γ δ→k)= ∑z∈Γ,δ z:=by
 simp only[Module.finrank_pi,Slots,Fintype.card_sigma,Fintype.card_fin,
  Finset.univ_eq_attach,Finset.sum_attach]

theorem degree{Γ:Finset Samples₀}{δ:Samples₀→ℕ}{h:ℕ}{F:Samples₀→ Space₀ →ₗ[k] Polynomial k}
  {Q:Space₀}{z:Samples₀}(hg:gate Γ δ h F Q=0)(hz:z∈Γ)
  (hn:F z Q≠0)(hh:(F z Q).natDegree<h):
  (F z Q).natDegree+δ z<h:=by
 by_contra! bad
 let n:=(F z Q).natDegree
 have hx:h-1-n<δ z:=by unfold n;omega
 have hc:=congrFun hg (⟨⟨z,hz⟩,⟨h-1-n,hx⟩⟩:Slots Γ δ)
 change (F z Q).coeff (h-1-(h-1-n))=0 at hc
 rw[show h-1-(h-1-n)=(F z Q).natDegree by unfold n;omega,
  Polynomial.coeff_natDegree] at hc
 exact Polynomial.leadingCoeff_ne_zero.mpr hn hc

set_option backward.isDefEq.respectTransparency true in
/-- Count forced zeros before applying the above per-sample saving. -/
theorem floor[Fintype Rows₀]{D F:Polynomial k}{u:ℕ}{α:Rows₀→k}
  (ha:Function.Injective α)(hn:F≠0)(hd:D^u∣F)
  (hs:∀j,D.eval (α j)≠0)(m:Rows₀→ℕ)
  (hm:∀j,(Polynomial.X-Polynomial.C (α j))^(m j)∣F):
  (∑j,m j)+u*D.natDegree≤F.natDegree:=by
 let b (j:Rows₀):=(Polynomial.X-Polynomial.C (α j))^m j
 have hg:(∏j,b j)∣F:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hp:IsCoprime (∏j,b j) (D^u):=by
  refine IsCoprime.prod_left fun i _=> ?_
  exact((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   fun h=>hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
 have hh:=Polynomial.natDegree_le_of_dvd (hp.mul_dvd hg hd) hn
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
  Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hh
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hh

end Ledger

def excess(R:Cards P A q)(m:Bool)(d:Plan)(f:K→ Polynomial L)(z:K):=
 limit m d*faults R (f z) (label z)+d.bM*R.movingLoss d (f z) (label z)

theorem fault_sum(R:Cards P A q)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (f:K→ Polynomial L)(Γ:Finset K):
  (∑z∈Γ,faults R (f z) (label z))≤2*cnt q 4*E:=by
 let U (z:K) (i:I):=loss (R i) (f z) (label z)
 have hbound (i:I):
   (Γ.filter fun z=>U z i).card≤ if 4≤q i then 2*E else 0:=by
  unfold U
  split
  · rename_i hn
    obtain⟨hm,hd⟩:=marked (R i) hi hu hv he (hh.vanish i) hn
    exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
     (fun _ h=>(mem_filter.mp h).2.2.2)).trans hd
  · rename_i hn
    have hz:(Γ.filter fun y=>loss (R i) (f y) (label y))= ∅ :=
     eq_empty_of_forall_notMem (fun _ h=>hn (mem_filter.mp h).2.2.1)
    rw[hz,card_empty]
 unfold faults cnt
 rw[mul_comm 2,mul_assoc]
 calc
  _= ∑i,(Γ.filter fun z=>U z i).card:=by
   unfold U
   simp only[Finset.card_filter]
   rw[sum_comm]
  _≤ ∑i,if 4≤q i then 2*E else 0:=sum_le_sum fun i _=>hbound i
  _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]

theorem moving_sum(R:Cards P A q)(hu:jdeg P≤4)(he:degreeOf 3 P+4≤E)
  (hd:d.bM≤128)(f:K→ Polynomial L)(Γ:Finset K):
  (∑z∈Γ,R.movingLoss d (f z) (label z)) ≤
   Cards.count R.tags Tag.moving*((d.bM+4)*E):=by
 refine Ledger.tally Γ (fun z=>R.drift d (f z) (label z))
  (fun i=>Tag.moving (R.tags i)) (E:=(d.bM+4)*E) ?_
 intro i
 split
 · rename_i hf
   have hn:=(R i).mobile hf
   have he':=((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (hn.mark_ne hd) label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans (mark_degree he' _)
 · rename_i hf
   have hz:(Γ.filter fun y=>R.drift d (f y) (label y) i)= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hf (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]

theorem excess_rank(R:Cards P A q)(m:Bool)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (hd:d.bM≤128)(f:K→ Polynomial L)(Γ:Finset K):
  finrank L (Ledger.Slots Γ (excess R m d f)→ L) ≤
   E*(2*cnt q 4*limit m d+Cards.count R.tags Tag.moving*d.bM*(d.bM+4)):=by
 rw[Ledger.rank]
 simp only[excess,sum_add_distrib, ←mul_sum]
 refine(Nat.add_le_add (Nat.mul_le_mul_left _ (fault_sum R hi hu hv he hh f Γ))
  (Nat.mul_le_mul_left _ (moving_sum R hu he hd f Γ))).trans ?_
 exact le_of_eq (by ring)

set_option backward.isDefEq.respectTransparency true in
def sampleMap(U:Submodule L Panel)(f:K→ Polynomial L)(z:K):
  U →ₗ[L] Polynomial L where
 toFun Q:=sample (f z) (label z) Q.val
 map_add' Q T:=by
  change sample (f z) (label z) (Q.val+T.val)=_
  rw[map_add]
 map_smul' c Q:=by
  change sample (f z) (label z) (c•Q.val)=c•sample (f z) (label z) Q.val
  rw[MvPolynomial.smul_eq_C_mul,map_mul,sample,insert_C,Polynomial.smul_eq_C_mul]

def fit(R:Cards P A q)(m:Bool)(d:Plan)(S h a u E:ℕ):=
 Discount.combined P (primary m d R.tags) (fun i=>backup d (R.tags i)) q R.second S h a u
  ((Pulse.prices (R.mobile d) d.B d.w S E + ∑i,Cards.slopeFee d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+Cards.count R.tags Tag.moving*d.bM*(d.bM+4)))
theorem train{a:ℕ}{f:K→ Polynomial L}(R:Cards P A q)
  {J:Switch}(hJ:Layout J a)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)(hz:Solves f Γ P)(he:degreeOf 3 P+4≤E)
  (hs:(d.b₁+2)*E≤S)(hd:d.bM≤128)
  (hb:Bounds (primary m d R.tags) P u S h)(hc:fit R m d S h a u E):
  ∃Q∈box d.B d.w S h, ¬P∣Q∧trained₄ A q (primary m d R.tags) P Q ∧
   trained₄ R.alt R.second (secondary d R.tags) P Q∧residue J P Q d.B u ∧
   Pulse.trained P Q A f Γ (R.mobile d)∧R.inclined d Q f Γ ∧
   ∀z∈Γ,(f z).natDegree≤d₀→sample (f z) (label z) Q≠0 →
    (sample (f z) (label z) Q).natDegree+excess R m d f z<h:=by
 have H:=R.sites d hi hu.le hv he hh hz
 have hh':finrank L ((Pulse.Reports H d.B d.w S×R.Slopes d S h E) ×
   (Ledger.Slots Γ (excess R m d f)→ L)) ≤
   (Pulse.prices (R.mobile d) d.B d.w S E + ∑i,Cards.slopeFee d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+Cards.count R.tags Tag.moving*d.bM*(d.bM+4)):=by
  rw[finrank_prod,finrank_prod]
  exact Nat.add_le_add
   (Nat.add_le_add (Pulse.rank H d.B d.w S) (R.rank hu.le hv.le he hs h))
   (excess_rank R m hi hu.le hv he hh hd f Γ)
 let F:=sampleMap (box d.B d.w S h) f
 obtain⟨Q,hn,ht,ht',hr,hq⟩:= @Discount.train
  ((Pulse.Reports H d.B d.w S×R.Slopes d S h E)×(Ledger.Slots Γ (excess R m d f)→ L))
  inferInstance inferInstance P (primary m d R.tags) A R.alt q R.second J a u S h
  ((Pulse.prices (R.mobile d) d.B d.w S E + ∑i,Cards.slopeFee d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+Cards.count R.tags Tag.moving*d.bM*(d.bM+4)))
  (fun i=>backup d (R.tags i)) hJ hi hu hv hh R.exact hb inferInstance
  (((Pulse.gate H d.B d.w S h).prod (R.slopeGate d S h E)).prod
   (Ledger.gate Γ (excess R m d f) h F)) hh' hc
 have hpair:=congrArg Prod.fst hq
 refine⟨Q,Q.property,hn,ht,ht',hr,Pulse.gate_zero H (Q:=Q) (congrArg Prod.fst hpair),
  R.incline hu.le hv.le he hs hz (U:=Q) (congrArg Prod.snd hpair), ?_⟩
 intro z hz' hf hne
 have hn':Q.val≠0:=by
  intro heq
  apply hn
  rw[heq]
  exact dvd_zero _
 have htop:Pressure.ht Q.val<h:=(box_caps Q.property hn').2.2.2
 have hgate:Ledger.gate Γ (excess R m d f) h F Q=0:=congrArg Prod.snd hq
 have hstep:=Ledger.degree hgate hz'
 have heval:F z Q=sample (f z) (label z) Q.val:=rfl
 rw[heval] at hstep
 exact hstep hne ((sample_degree hf (label z) Q.val).trans_lt htop)
end
end Adjust
end
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust

/- QuartzSlopeReach -/
section
theorem zero(R:Cards P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hg:GridData (frame r B V F w) (raw f) Γ)
  (hΓ:Γ⊆t)(hy:z∈Γ)(hi:Irreducible P)(hu:jdeg P=4)
  (hv:degreeOf 1 P=1)(hp:Exact (frame r B V F w) P q)
  (he:sample (raw f z) (label z) P=0)(hq:jdeg Q≤d.B)
  (ht:trained₄ (frame r B V F w) q (primary m d R.tags) P Q)
  (ht':trained₄ R.alt R.second (secondary d R.tags) P Q)
  (hr:residue (bank B V F w) P Q d.B u)
  (hm:Pulse.trained P Q (frame r B V F w) (raw f) Γ (R.mobile d))
  (hi':R.inclined d Q (raw f) Γ)
  (hl:Loan R m (raw f z) (label z))
  (hdeg:sample (raw f z) (label z) Q≠0 →
   (sample (raw f z) (label z) Q).natDegree+excess R m d (raw f) z<h)
  (hx:h+d.k*Pressure.ht P≤d.m*target+total R m d+u*a):
  sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hz:=hΓ hy
 have h₀:=residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
  (bank_coprime hh hz _) hu hq he
 rw[bank_value hh] at h₀
 have h₁:=Ledger.floor hg.injective hn h₀ (lift_clean (hh.safe z hz))
  _ (contact R hi hu.le hv hp hy he ht ht' hm hi')
 rw[lift_degree,hh.height z hz] at h₁
 have h₂:=credit (d:=d) R (hg.hits z hy) hl le_rfl le_rfl
 have h₃:=hdeg hn
 unfold excess at h₃
 omega
theorem reach(R:Cards P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hp:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hb:Bounds (primary m d R.tags) P u S h)
  (hs':(d.b₁+2)*E≤S)
  (hl:∀z∈Γ,Loan R m (raw f z) (label z))
  (hd:d.bM≤128)
  (hx:h+d.k*ht P≤d.m*target+total R m d+u*a)
  (hc:fit R m d S h a u E):
  let n:=d.B+3*d.w
  let c:=S+d.w*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨Q,hQ,hnd,ht,ht',hr,hm,hi',hdeg⟩:=train R (layout hh ho) hi hu hv hp hz he hs' hd hb hc
 have hn:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,h₂,h₃⟩:=box_caps hQ hn
 have he':=(cancel_seed P h₁).trans
  (Nat.add_le_add h₂.le (Nat.mul_le_mul_left _ (show degreeOf 3 P≤E by omega)))
 have hmin:2≤d.B+3*d.w:=by have:4≤d.B:=hb.regular.1;omega
 refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hmin hb.size ?_
 intro z hy
 exact cancel_zero h₁ (hz z hy)
  (zero R hh ho hg hΓ hy hi hu hv hp (hz z hy) h₀ ht ht' hr hm hi' (hl z hy)
   (hdeg z hy (ho.degree hh (hΓ hy))) hx)
end

/- QuartzSlopePrice -/
section
def outside(d:Plan)(t:I→Tag)(q:I→ℕ)(μ ν:ℕ):ℕ:=0
theorem filter_reach(R:Cards P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hp:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hmin:1000000000≤degreeOf 3 P)
  (hb:Bounds (primary m d R.tags) P u (s*(degreeOf 3 P+4)) h)
  (hs':d.b₁+2≤ s)
  (hl:∀z∈Γ,Loan R m (raw f z) (label z))
  (hx:h+d.k*ht P+limit m d*μ+d.bM*ν≤d.m*target+total R m d+u*a)
  (hc:fit R m d (s*(degreeOf 3 P+4)) h a u (degreeOf 3 P+4))
  (hd:d.bM≤128)
  (hp':(10000+89000*(d.B+3*d.w-1))*(s+d.w)+10000*(outside d R.tags q μ ν+1)
   ≤ 10000*391863):Γ.card≤391863*E:=by
 have hx':h+d.k*ht P≤d.m*target+total R m d+u*a:=by omega
 have hc':=reach R hh ho hΓ hg hi hu hv hp hz le_rfl hb (Nat.mul_le_mul_right _ hs')
  hl hd hx' hc
 have hcost:=price (hmin.trans (Nat.le_add_right _ 4)) he
  (show d.B+3*d.w≤448 from hb.size) hp'
 unfold usage at hcost
 rw[add_mul s d.w] at hcost
 dsimp only at hc'
 omega
end
end Adjust
end
end Deck
end Pressure

/- QuartzSlopeTall -/
section
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:Frame}{n g l E:ℕ}{z:L}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{h:Input r g t B V F a w}(C₀:Axis.Shared.Fixed h E)
open Congruence
namespace Adjust
def Valid(R:Cards C₀.P (frame r B V F w) C₀.q)(m:Bool)(d:Plan)(s H u μ ν:ℕ):Prop:=
 let e:=degreeOf 3 C₀.P+4
 (m=true→ C₀.Exceptional R)∧d.b₁+2≤ s ∧
 Bounds (primary m d R.tags) C₀.P u (s*e) H ∧
 H+d.k*ht C₀.P+limit m d*μ+d.bM*ν≤d.m*target+total R m d+u*a ∧
 fit R m d (s*e) H a u e∧d.bM≤128 ∧
 (10000+89000*(d.B+3*d.w-1))*(s+d.w)+10000*(outside d R.tags C₀.q μ ν+1)≤10000*391863
def Approved(h:Input r g t B V F a w)(E:ℕ):Prop:=
 ∀C:Axis.Shared.Fixed h E,1000000000≤degreeOf 3 C.P →
  ∀R:Cards C.P (frame r B V F w) C.q, ∃m d s H u μ ν,Valid C R m d s H u μ ν
theorem tall(hc:Approved h E):Axis.Shared.Tall h E:=by
 intro C hs
 obtain⟨R⟩:=classify_all C
 obtain⟨m,d,s,H,u,μ,ν,hc',hb',hb,hx,hf,hd,hp⟩:=hc C hs R
 obtain⟨Δ,hΔ,hsize,hl⟩:=C.favorable R hs hc'
 have ht:=filter_reach R h C.out (hΔ.trans C.sub) (C.grid.mono hΔ)
  C.irr C.jet C.slope_deg C.exact_order (fun z hz=>C.solves z (hΔ hz))
  C.seed hs hb hb' hl hx hf hd hp
 have hh:=C.size
 omega
end Adjust
end Deck
end Pressure
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{b:ℕ}
theorem Input.quartic_of_adjusted(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (ha:degreeOf 2 H≤450000)(hw:0<degreeOf 3 H)(hb:degreeOf 3 H≤b)
  (hc:Counts g Γ H)
  (hl:Pressure.Deck.Adjust.Approved h (p*b+(degreeOf 2 H+100))):
  Γ.card≤392000*(p*b+(degreeOf 2 H+100)):=by
 exact h.quartic_of_tall hΓ hn hx hv hw ha hb hc (Pressure.Deck.Adjust.tall hl)
end
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust

/- QuartzRound -/
section
structure Bill where
 low:ℕ
 third:ℕ
 mobile:ℕ
 once:ℕ
 twice:ℕ
 fifth:ℕ
def Bill.atTag(v:Bill):Tag→ℕ
 | .n₃=>v.third
 | .five=>v.fifth
 | .mobile | .forced=>v.mobile
 | .once=>v.once
 | .twice=>v.twice
 | _=>v.low
structure Round where
 d:Plan
 boost:Bool
 s:ℕ
 u:ℕ
 μ:ℕ
 ν:ℕ
 drop:ℕ
 full:ℕ
 big:ℕ
 sub:ℕ
 small:ℕ
 primaryRate:ℕ
 bank:ℕ
 bill:Bill
namespace Round
variable(p:Round)
def main(t:Tag):=need p.boost p.d t
def allFee(t:Tag):=area p.d.B p.d.w (p.main t)+area p.d.B p.d.w (backup p.d t)
def shadow(t:Tag):=
 area (p.d.B-4) (p.d.w-1) (p.main t-t.main) +
 area (p.d.B-4) (p.d.w-1) (backup p.d t-t.second)
def mobileFee(t:Tag):=
 let v:=p.d.pulse t
 v*(p.s+p.d.B)+(v*(v-1)+v*p.d.w)*(v+3)
def plus(t:Tag):=if t= .once then Slope.size p.d.b₁ else 0
def minus(t:Tag):=if t= .once then Slope.size (p.d.b₁-3) else 0
def extra(t:Tag):=p.mobileFee t+p.plus t*(p.s+p.d.w)-p.minus t*(p.s+p.d.w-2)
def Good(t:Tag):=
 p.s*p.allFee t+p.extra t≤p.bill.atTag t+(p.s-1)*p.shadow t ∧
 p.allFee t+p.shadow t+p.d.pulse t+p.plus t≤10000000 ∧
 p.minus t*(p.s+p.d.w-2)≤p.plus t*(p.s+p.d.w)
def Safe:=
 4≤p.d.B∧p.d.B≤170∧1≤p.d.w∧p.d.w≤45∧p.d.B+3*p.d.w≤448 ∧
 4≤p.u∧p.u≤250∧p.d.bM≤128∧p.d.b₁+2≤p.s ∧
 p.d.b₄=gain p.boost p.d .mobile ∧
 (10000+89000*(p.d.B+3*p.d.w-1))*(p.s+p.d.w)+10000*(p.drop+1)≤10000*391863
def Match:=
 cols p.d.B p.d.w=p.full∧weights p.d.B p.d.w=p.big ∧
 cols (p.d.B-4) (p.d.w-1)=p.sub∧weights (p.d.B-4) (p.d.w-1)=p.small ∧
 p.s*p.full=p.primaryRate+(p.s-1)*p.sub ∧
 p.s*(p.d.w+1)*tri p.u=p.bank+(p.s-1)*p.d.w*tri (p.u-4) ∧
 tri p.u≤32000∧p.sub≤10000
def Checked:=
 p.Good .n₀∧p.Good .n₁∧p.Good .n₂∧p.Good .n₃∧p.Good .mobile ∧
 p.Good .once∧p.Good .twice∧p.Good .forced∧p.Good .five
structure Sound:Prop where
 safe:p.Safe
 match_eq:p.Match
 checked:p.Checked
theorem good(h:p.Checked)(t:Tag):p.Good t:=by
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 cases t<;>assumption
end Round
end

/- QuartzRoundEval -/
section
namespace Round
variable(p:Round)
def pulse(d:Plan):Tag→ℕ
 | .mobile=>d.bM
 | _=>0
theorem pulse_eq(d:Plan)(t:Tag):d.pulse t=pulse d t:=by
 cases t<;>simp[pulse,Plan.pulse,Tag.moving]
def contact(m:Bool):Tag→ℕ
 | .mobile=>if m then 4 else 0
 | .once=>if m then 4 else 1
 | .twice=>if m then 4 else 2
 | _=>0
theorem charge_eq(m:Bool)(t:Tag):charge m t=contact m t:=by
 cases m<;>cases t<;>simp[contact,charge,Tag.simple,Tag.moving,Tag.credit]
end Round
end

/- QuartzRoundProfile -/
section
structure Profile where
 a:ℕ
 b:ℕ
 m:ℕ
 n:ℕ
 j:ℕ
 x:ℕ
 M:ℕ
 R:ℕ
 low:ℕ
 third:ℕ
 once:ℕ
namespace Profile
variable(v:Profile)
def Condition:=(v.a+968≤v.b∧968≤v.b+v.a)∧v.b≤v.a+5526∧v.b≤21100 ∧
 v.m+v.low=sites∧v.n+v.third=v.m∧v.j+v.M+v.R+v.once=v.n ∧
 d₀+3*v.x≤v.m+2*v.n+v.j∧v.n+3*v.b≤v.x ∧
 2*v.m+v.n+3*v.j+6*v.b≤3*d₀+3*v.x∧3*v.m+v.n+4*v.j+8*v.b≤4*d₀+5*v.x ∧
 3*d₀+2*v.x+3*v.a+v.b≤2*v.m+v.n+2*v.j ∧
 8*d₀+5*v.x+6*v.a+2*v.b≤2*sites+3*v.m+3*v.n+4*v.j ∧
 204990*1476+2052*v.x≤1476*v.m+1452*v.n+1428*v.j ∧
 5903≤v.n∧32000≤v.x
def ordinary:=3*v.m+2*v.n+4*v.j+6*v.b≤4*d₀+5*v.x+v.M
def balanced:=2*v.m+2*v.n+2*v.j+2*v.b≤3*d₀+3*v.x
def cubic:=2*v.m+v.n+3*v.j+v.R+4*v.b≤3*d₀+3*v.x
def second:=5*v.m+3*v.n+4*v.j+4*v.b≤8*d₀+5*v.x
def thirdBound:=3*v.m+2*v.n+2*v.j+2*v.b≤5*d₀+3*v.x
def charge(p:Round):=v.low*p.bill.low+v.third*p.bill.third+v.M*p.bill.mobile +
  v.once*p.bill.once+v.R*p.bill.twice+v.j*p.bill.fifth
def penalty(p:Round):=
 2*v.n*limit p.boost p.d+v.M*p.d.bM*(p.d.bM+4)
def credit(p:Round):=
  v.M*gain p.boost p.d .mobile+v.once*gain p.boost p.d .once +
  v.R*gain p.boost p.d .twice+v.j*p.d.b₅
end Profile
namespace Round
variable(p:Round)(v:Profile)
def income:=p.d.m*target+v.credit p+p.u*v.a
def debt:=p.d.k*(4*d₀+v.x)+limit p.boost p.d*p.μ+p.d.bM*p.ν
def balance:=
  (v.charge p+v.penalty p)+p.bank*v.a+1000000+p.s*d₀*p.big+p.primaryRate*p.debt v ≤
  p.primaryRate*p.income v+(p.s-1)*(d₀*p.small+p.sub*(4*d₀+v.x))
def floor:=d₀*p.d.B+v.x+p.debt v≤p.income v
def ceiling:=p.income v≤80000000+p.debt v
def Ready:=p.balance v∧p.floor v∧p.ceiling v
def Failure:= ¬p.balance v∨ ¬p.floor v∨ ¬p.ceiling v
theorem failure(h:¬p.Ready v):p.Failure v:=by
 unfold Failure
 unfold Ready at h
 tauto
end Round
end
section
variable(R:Cards P A q)

/- QuartzRoundTally -/
section
def mobile(t:Tag):=t=Tag.mobile∨t= .forced
def profile(R:Cards P A q)(a b:ℕ):Profile:=
 ⟨a,b,cnt q 3,cnt q 4,cnt q 5,ht P-4*d₀,
  Cards.count R.tags mobile,Cards.count R.tags (· = .twice),
  Cards.count R.tags (fun t=>t.main≤2),Cards.count R.tags (· = .n₃),
  Cards.count R.tags (· = .once)⟩
def Profile.weight(v:Profile)(b:Bill):=
 v.low*b.low+v.third*b.third+v.M*b.mobile+v.once*b.once+v.R*b.twice+v.j*b.fifth
theorem tag_eq(t:Tag)(b:Bill):b.atTag t =
  (if t.main≤2 then b.low else 0) +
  (if t= .n₃ then b.third else 0) +
  (if mobile t then b.mobile else 0) +
  (if t= .once then b.once else 0) +
  (if t= .twice then b.twice else 0) +
  (if 5≤t.main then b.fifth else 0):=by
 cases t<;>simp[Tag.main,Bill.atTag,mobile]
theorem weight(R:Cards P A q)(a b:ℕ)(B:Bill):
  ∑i,B.atTag (R.tags i)=(profile R a b).weight B:=by
 simp only[tag_eq,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,Profile.weight,profile,
  Cards.count,Cards.tags,Entry.main,cnt]
theorem sum_tag(R:Cards P A q)(a b:ℕ)(B:Bill)(c:Tag→ℕ)
  (h:∀t,c t=B.atTag t):
  ∑i,c (R.tags i)=(profile R a b).weight B:=by
 rw[←weight]
 exact sum_congr rfl fun i _=>h _
theorem sum_at(R:Cards P A q)(a b k:ℕ)(B:Bill)
  (h:∀t,(if k≤t.main then 1 else 0)=B.atTag t):
  cnt q k=(profile R a b).weight B:=by
 have hh:=sum_tag R a b B _ h
 simp only[Cards.tags,Entry.main,←sum_filter,sum_const,smul_eq_mul,mul_one] at hh
 exact hh
theorem generic_all{ι:Type} [Fintype ι]{v:ℕ}(hc:Fintype.card ι=sites)
  (hs:(∑_:ι,1)=v):sites=v:=by
 rwa[sum_const,smul_eq_mul,mul_one,card_univ,hc] at hs
theorem sum_all(R:Cards P A q)(a b:ℕ):
  sites=(profile R a b).weight ⟨1,1,1,1,1,1⟩:=by
 have hh:=sum_tag R a b ⟨1,1,1,1,1,1⟩ (fun _=>1) (fun t=>by cases t<;>rfl)
 exact generic_all (ι:=I) (by rw[IRSProfile.card_index]) hh
end

/- QuartzRoundFacts -/
section
variable(b:ℕ)
theorem tally₃:(profile R a b).m=(profile R a b).weight ⟨0,1,1,1,1,1⟩:=by
 dsimp only[profile]
 exact sum_at R a b 3 ⟨0,1,1,1,1,1⟩ (by intro t;cases t<;>decide)
theorem tally₄:(profile R a b).n=(profile R a b).weight ⟨0,0,1,1,1,1⟩:=by
 simp only[profile]
 exact sum_at R a b 4 ⟨0,0,1,1,1,1⟩ (by intro t;cases t<;>decide)
theorem totals:
  (profile R a b).m+(profile R a b).low=sites ∧
  (profile R a b).n+(profile R a b).third=(profile R a b).m ∧
  (profile R a b).j+(profile R a b).M+(profile R a b).R+(profile R a b).once =
   (profile R a b).n:=by
 have ht:=sum_all R a b
 have h₁:=tally₃ (a:=a) R b
 have h₂:=tally₄ (a:=a) R b
 simp only[Profile.weight,mul_one,mul_zero] at ht h₁ h₂
 omega
theorem mobile_le:Cards.count R.tags Tag.moving≤(profile R a b).M:=by
 simp only[profile,Cards.count]
 apply card_le_card
 intro i hi
 exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hi).2⟩
theorem sum_charge(p:Round):
  (∑i,p.bill.atTag (R.tags i))=(profile R a b).charge p:=
 weight R a b p.bill
theorem sum_credit{p:Round}(hs:p.Safe):
  total R p.boost p.d=(profile R a b).credit p:=by
 have he:=hs.2.2.2.2.2.2.2.2.2.1
 let B₀:Bill:=⟨0,0,gain p.boost p.d .mobile,gain p.boost p.d .once,
  gain p.boost p.d .twice,p.d.b₅⟩
 have equal (t:Tag):gain p.boost p.d t=B₀.atTag t:=by
  cases t<;>simp[B₀,gain,Plan.bonus,charge,Tag.credit,Tag.simple,Tag.moving,Bill.atTag]
  simpa[gain,Plan.bonus,charge,Tag.credit,Tag.simple,Tag.moving] using he
 have ht:=sum_tag R a b B₀ _ equal
 unfold total Profile.credit
 simpa only[B₀,Profile.weight,mul_zero,zero_add] using ht
end
end
end Adjust
end Deck

/- QuartzRoundInputs -/
section
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck Deck.Adjust
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
abbrev facts:=profile R a B.natDegree
theorem ceiling:ht C₀.P-4*d₀≤243346:=by
 have:=C₀.ordered
 have:=C₀.triple_height
 have:=C₀.moment_paid
 have:=cnt_le C₀.q 3
 have:=h.lower
 unfold d₀ sites at *
 omega
theorem condition:(C₀.facts R).Condition:=by
 obtain⟨h₁,h₂,h₃⟩:=totals (a:=a) R B.natDegree
 simp only[Profile.Condition,facts,profile] at h₁ h₂ h₃ ⊢
 refine⟨by have:=h.lower;omega,by have:=h.upper;omega,h.cap,h₁,h₂,h₃,?_,C₀.triple_height,C₀.moment_paid,C₀.flow_paid,
  C₀.cost.le,?_,?_,C₀.high.le,C₀.height.le⟩
 · have:=C₀.ordered
   omega
 · have:=C₀.joint
   have:=cnt_le C₀.q 2
   omega
 · have hh:=C₀.range
   rw[min_eq_left (C₀.ceiling.trans Dp)] at hh
   omega
theorem ordinary_profile(hc:Ordinary C₀ R):(C₀.facts R).ordinary:=by
 have ht:=sum_tag R a B.natDegree ⟨0,3,4,5,5,9⟩ pWeight (by intro t;cases t<;>rfl)
 unfold Ordinary at hc
 rw[ht] at hc
 have hh:=C₀.condition R
 unfold Profile.Condition at hh
 change (C₀.facts R).weight _+6*(C₀.facts R).b≤4*d₀+5*(C₀.facts R).x at hc
 simp only[Profile.weight] at hc
 unfold Profile.ordinary
 omega
theorem cubic_profile(hc:CubicBound C₀ R):(C₀.facts R).cubic:=by
 have ht:=sum_tag R a B.natDegree ⟨0,2,3,3,4,6⟩ Cubic.row (by intro t;cases t<;>rfl)
 unfold CubicBound at hc
 rw[ht] at hc
 have hh:=C₀.condition R
 unfold Profile.Condition at hh
 change (C₀.facts R).weight _+4*(C₀.facts R).b≤3*d₀+3*(C₀.facts R).x at hc
 simp only[Profile.weight] at hc
 unfold Profile.cubic
 omega
end Fixed
end Shared
end Axis
end

/- QuartzRoundFee -/
section
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(p:Round)
variable{e:ℕ}(t:Tag)
theorem width(hs:p.Safe):2≤p.s:=by
 have h:=hs.2.2.2.2.2.2.2.2.1
 omega
theorem delta(hs:p.Safe):
  (p.s-1)*E+E=p.s*E:=by
 rw[←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel ((by decide:1≤2).trans (p.width hs))]
theorem slope(hs:p.Safe):
  Cards.slopeFee p.d (p.s*E) E t =
  p.plus t*((p.s+p.d.w)*E+p.d.B+1) -
  p.minus t*((p.s+p.d.w-2)*E+p.d.B+1):=by
 have hh:Slope.reserve p.d.B p.d.w (p.s*E) E=(p.s+p.d.w)*E+p.d.B:=by
  unfold Slope.reserve
  ring
 have h₂:(p.s+p.d.w)*E+p.d.B-2*E=(p.s+p.d.w-2)*E+p.d.B:=by
  have h:=Nat.mul_le_mul_right E (show 2≤p.s+p.d.w from
   (p.width hs).trans (Nat.le_add_right _ _))
  rw[Nat.sub_mul]
  omega
 by_cases ht:t= .once
 · simp only[Cards.slopeFee,ht,ite_true,Slope.cost,plus,minus,hh,h₂]
 · simp[Cards.slopeFee,ht,plus,minus]
theorem extra_le(hs:p.Sound):
  Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) +
   Cards.slopeFee p.d (p.s*E) E t ≤
  E*p.extra t+(p.d.B+1)*(p.d.pulse t+p.plus t):=by
 have he:=(p.good hs.checked t).2.2
 have hl:=Nat.sub_add_cancel (he.trans (Nat.le_add_left _ (p.mobileFee t)))
 have hm:Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) =
   E*p.mobileFee t+(p.d.B+1)*p.d.pulse t:=by
  unfold Pulse.Site.cost mobileFee
  ring
 rw[hm,p.slope t hs.safe]
 have hd:p.mobileFee t+p.plus t*(p.s+p.d.w)=p.extra t+p.minus t*(p.s+p.d.w-2):=hl.symm
 have hz:p.plus t*((p.s+p.d.w)*E+p.d.B+1) -
   p.minus t*((p.s+p.d.w-2)*E+p.d.B+1) ≤
   E*(p.plus t*(p.s+p.d.w)-p.minus t*(p.s+p.d.w-2))+(p.d.B+1)*p.plus t:=by
  rw[Nat.sub_le_iff_le_add]
  have hx:=Nat.sub_add_cancel he
  linarith only[congrArg (E*·) hx,Nat.zero_le ((p.d.B+1)*p.minus t)]
 linarith only[hz,congrArg (E*·) hd,congrArg (E*·) (Nat.sub_add_cancel he)]
theorem per_site(hs:p.Sound)(he:e≤E):
  (p.s*E+p.d.B)*p.allFee t +
    (Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) +
     Cards.slopeFee p.d (p.s*E) E t) ≤
   E*p.bill.atTag t+(p.s*E-e-p.d.B)*p.shadow t+(p.d.B+1)*10000000:=by
 obtain⟨h₁,h₂,_⟩:=p.good hs.checked t
 have hh:(p.s-1)*E≤p.s*E-e-p.d.B+p.d.B:=by
  have:=p.delta (E:=E) hs.safe
  omega
 linarith only[p.extra_le (E:=E) t hs,Nat.mul_le_mul_left E h₁,
  Nat.mul_le_mul_left (p.d.B+1) h₂,Nat.mul_le_mul_right (p.shadow t) hh,
  Nat.zero_le (p.allFee t),Nat.zero_le (p.shadow t)]
end Round
end Adjust
end Deck
end
end Pressure
end Quartz72
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzRoundBundle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(p:Round)
section
variable{b e:ℕ}(R:Cards P A q)
theorem const_all{ι:Type} [Fintype ι](hc:Fintype.card ι=sites)(k:ℕ):
  (∑_:ι,k)=sites*k:=by
 rw[sum_const,smul_eq_mul,card_univ,hc]
theorem bundle(hs:p.Sound)(he:e≤E):
  (p.s*E+p.d.B)*
   ((primary p.boost p.d R.tags).fullFee+(secondary p.d R.tags).fullFee) +
   (Pulse.prices (R.mobile p.d) p.d.B p.d.w (p.s*E) E +
    ∑i,Cards.slopeFee p.d (p.s*E) E (R.tags i)) ≤
  E*(profile R a b).charge p+(p.s*E-e-p.d.B)*
   ((primary p.boost p.d R.tags).subFee q+(secondary p.d R.tags).subFee R.second) +
    sites*((p.d.B+1)*10000000):=by
 have h:=sum_le_sum (s:=(univ:Finset I)) fun i _=>p.per_site (R.tags i) hs he
 simp only[sum_add_distrib,←mul_sum] at h
 rw[const_all (ι:=I) (by rw[IRSProfile.card_index]),sum_charge (a:=a) R b p] at h
 simp only[primary,secondary,Scheme.fullFee,Scheme.subFee,Pulse.prices,Cards.mobile,
  Cards.second,Cards.tags,allFee,main,shadow,Entry.main,sum_add_distrib] at h ⊢
 rw[Nat.mul_left_comm sites (p.d.B+1) 10000000]
 exact h
theorem bank_fee(hs:p.Sound)(he:e≤E):
  Congruence.fee p.u p.d.w (p.s*E+p.d.B) a≤E*(p.bank*a) +
   Congruence.rebate p.u p.d.w (p.s*E-e) a +
   p.d.B*(p.d.w+1)*a*tri p.u+(p.d.w+1)*p.u*(p.u*100000000):=by
 have h₁:=hs.match_eq.2.2.2.2.2.1
 have h₂:(p.s-1)*E≤p.s*E-e:=by
  have:=p.delta (E:=E) hs.safe
  omega
 unfold Congruence.fee Congruence.rebate
 linarith only[congrArg ((E*a)*·) h₁,Nat.mul_le_mul_right (p.d.w*a*tri (p.u-4)) h₂]
theorem slack{M:ℕ}(hs:p.Sound)(ha:a≤21100)
  (he:1000000000≤E)(hM:M≤10000*80000000):
  4*M+sites*((p.d.B+1)*10000000)+p.d.B*(p.d.w+1)*a*tri p.u +
   (p.d.w+1)*p.u*(p.u*100000000)<1000000*E:=by
 obtain⟨_,hB,_,hw,_,_,hu,_⟩:=hs.safe
 have ht:=hs.match_eq.2.2.2.2.2.2.1
 have hw':p.d.w+1≤46:=by omega
 have h₁:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB hw') ha) ht
 have h₂:=Nat.mul_le_mul (Nat.mul_le_mul hw' hu) (Nat.mul_le_mul_right 100000000 hu)
 unfold sites
 omega
end

/- QuartzRoundYield -/
section
variable(v:Profile)
def height:=p.income v-p.debt v
theorem room(hr:p.Ready v):
  d₀*p.d.B+v.x≤p.height v∧p.height v≤80000000 ∧
  p.height v+p.debt v=p.income v:=by
 obtain⟨_,hf,hc⟩:=hr
 unfold floor at hf
 unfold ceiling at hc
 unfold height
 omega
theorem produce(hs:p.Sound)(hr:p.Ready v):
  let H:=p.height v
  let M:=layers (p.d.B-4) (p.d.w-1) (H-(4*d₀+v.x))
  M≤10000*80000000 ∧
  (p.s-1)*M+(v.charge p+v.penalty p)+p.bank*v.a+1000000 ≤
   p.s*layers p.d.B p.d.w H:=by
 dsimp only
 obtain⟨h₁,h₂,h₃⟩:=p.room v hr
 obtain⟨hB,_,hw,_⟩:=hs.safe
 obtain⟨hF,hG,hS,hT,hP,_,_,hZ⟩:=hs.match_eq
 have hl:=Axis.linear (w:=p.d.w) ((Nat.le_add_right _ v.x).trans h₁)
 have hm:=Axis.cut hB hw h₁ (Nat.zero_le _) (H:=4*d₀+v.x) (by omega)
 rw[hF,hG] at hl
 rw[hS,hT,Nat.add_zero,Nat.mul_zero,Nat.add_zero] at hm
 constructor
 · exact le_trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hm))
    (Nat.mul_le_mul hZ h₂)
 · have h₀:=hr.1
   unfold balance at h₀
   linarith only[h₀,congrArg (p.s*·) hl,Nat.mul_le_mul_left (p.s-1) hm,
    congrArg (· * p.height v) hP,congrArg (p.primaryRate*·) h₃]
end

/- QuartzRoundStack -/
section
variable(v:Profile){b e:ℕ}
theorem stack{f x g:ℕ}(hs:p.Sound)(hr:p.Ready v)
  (ha:v.a≤21100)(he:1000000000≤e)(he':E=e+4)
  (hb:(p.s*E+p.d.B)*f+x≤E*(v.charge p+v.penalty p)+(p.s*E-e-p.d.B)*g +
   sites*((p.d.B+1)*10000000)):
  (p.s*E-e)*layers (p.d.B-4) (p.d.w-1) (p.height v-(4*d₀+v.x)) +
   (p.s*E+p.d.B)*f+Congruence.fee p.u p.d.w (p.s*E+p.d.B) v.a+x <
  p.s*E*layers p.d.B p.d.w (p.height v)+(p.s*E-e-p.d.B)*g +
   Congruence.rebate p.u p.d.w (p.s*E-e) v.a:=by
 obtain⟨ht,hm⟩:=p.produce v hs hr
 have hx:=p.slack (E:=E) hs ha (by omega) ht
 have hp:=p.bank_fee (E:=E) (a:=v.a) (e:=e) hs (by omega)
 have hw:p.s*E-e=(p.s-1)*E+4:=by
  have:=p.delta (E:=E) hs.safe
  omega
 rw[hw] at hp ⊢
 rw[hw] at hb
 linarith only[hp,hx,hb,Nat.mul_le_mul_left E hm]
private theorem add_penalty{l x c r w E a b:ℕ}
  (h:l+x≤E*c+r+w)(hk:a≤b):
  l+(x+E*a)≤E*(c+b)+r+w:=by
 rw[Nat.mul_add]
 have:=Nat.mul_le_mul_left E hk
 omega
theorem fit_actual(R:Cards P A q)(hs:p.Sound)(hr:p.Ready (profile R a b))
  (ha:a≤21100)(he:1000000000≤degreeOf 3 P)(hP:4*d₀≤ht P):
  let E:=degreeOf 3 P+4
  fit R p.boost p.d (p.s*E) (p.height (profile R a b)) a p.u E:=by
 have hy:2*cnt q 4*limit p.boost p.d +
   Cards.count R.tags Tag.moving*p.d.bM*(p.d.bM+4)≤(profile R a b).penalty p:=by
  have hx:=mobile_le (a:=a) R b
  simp only[Profile.penalty,profile] at hx ⊢
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (p.d.bM+4)
   (Nat.mul_le_mul_right p.d.bM hx)) (2*cnt q 4*limit p.boost p.d)
 have h:=p.stack (profile R a b) hs hr ha he rfl
  (add_penalty (p.bundle (a:=a) (b:=b) R hs (Nat.le_add_right _ _)) hy)
 have hh:4*d₀+(profile R a b).x=ht P:=Nat.add_sub_of_le hP
 rw[hh] at h
 simp only[fit,Discount.combined,primary,secondary,profile] at h ⊢
 exact h
end
end Round
end Adjust
end Deck

/- QuartzRoundUse -/
section
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck Deck.Adjust
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
theorem valid{p:Round}(hs:1000000000≤degreeOf 3 C₀.P)
  (he:p.boost=true→ C₀.Exceptional R)(h₁:p.Sound)(h₂:p.Ready (C₀.facts R)):
  Valid C₀ R p.boost p.d p.s (p.height (C₀.facts R)) p.u p.μ p.ν:=by
 obtain⟨hB,_,hw,_,hsize,hmin,hmax,hM,hb,_,hpaid⟩:=h₁.safe
 obtain⟨_,hgt,hi⟩:=p.room (C₀.facts R) h₂
 have hP:4*d₀≤ht C₀.P:=by
  have hh:=C₀.height
  clear * - hh
  omega
 have hx:ht C₀.P≤900000:=by
  have:=C₀.ceiling
  clear * - this
  unfold d₀ at *
  omega
 have ha:a≤21100:=by
  have h₃:=h.cap
  have h₄:=h.lower
  clear * - h₃ h₄
  omega
 refine⟨he,hb,⟨⟨hB,hw⟩,hsize,hmin,hmax.trans Dp,?_,hx,hgt⟩,?_,
  p.fit_actual R h₁ h₂ ha hs hP,hM,?_⟩
 · have hm:=Nat.le_mul_of_pos_left (degreeOf 3 C₀.P+4) (show 0<p.s from lt_of_lt_of_le Dp (p.width h₁.safe))
   clear * - hs hm hmax
   simp only[primary]
   omega
 · have hc:=sum_credit (a:=a) R B.natDegree h₁.safe
   have hh:4*d₀+(C₀.facts R).x=ht C₀.P:=Nat.add_sub_of_le hP
   rw[Round.income,Round.debt,hh] at hi
   rw[hc]
   clear * - hi
   simp only[facts,profile] at hi ⊢
   omega
 · have hd:outside p.d R.tags C₀.q p.μ p.ν≤p.drop:=Nat.zero_le _
   exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 10000 (Nat.add_le_add_right hd 1)) _) hpaid
end Fixed
end Shared
end Axis
end
end Pressure
end Quartz72
end
end

/- QuartzRoundRow -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
structure Row where
 a:ℤ
 b:ℤ
 m:ℤ
 n:ℤ
 j:ℤ
 x:ℤ
 M:ℤ
 R:ℤ
 c:ℤ
 deriving DecidableEq
namespace Row
variable(r s:Row)(v:Profile)
def dot:=
 r.a*v.a+r.b*v.b+r.m*v.m+r.n*v.n+r.j*v.j+r.x*v.x+r.M*v.M+r.R*v.R+r.c
def Holds:=r.dot v≤0
def add:=
 mk (r.a+s.a) (r.b+s.b) (r.m+s.m) (r.n+s.n) (r.j+s.j) (r.x+s.x)
  (r.M+s.M) (r.R+s.R) (r.c+s.c)
def times(k:ℕ):=
 mk (k*r.a) (k*r.b) (k*r.m) (k*r.n) (k*r.j) (k*r.x) (k*r.M) (k*r.R) (k*r.c)
def check:=decide (262144*((-r.a).toNat+(-r.b).toNat+(-r.m).toNat +
 (-r.n).toNat+(-r.j).toNat+(-r.x).toNat+(-r.M).toNat+(-r.R).toNat)<r.c)
variable{r s v}
theorem sum(h₁:r.Holds v)(h₂:s.Holds v):(r.add s).Holds v:=by
 unfold Holds dot at *
 simp only[add]
 linarith only[h₁,h₂]
theorem mul(h₁:r.Holds v)(k:ℕ):(r.times k).Holds v:=by
 unfold Holds dot at *
 simp only[times]
 linarith only[mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg k)]
theorem term(a:ℤ){n:ℕ}(hn:n≤262144):
  0≤a*(n:ℤ)+262144*((-a).toNat:ℤ):=by
 by_cases ha:0≤a
 · positivity
 · have hp:((-a).toNat:ℤ)= -a:=by omega
   rw[hp]
   have h:(n:ℤ)≤262144:=by omega
   linarith only[mul_le_mul_of_nonneg_left h (show 0≤ -a by omega)]
def Bounded(v:Profile):=v.a≤262144∧v.b≤262144∧v.m≤262144 ∧
  v.n≤262144∧v.j≤262144∧v.x≤262144∧v.M≤262144∧v.R≤262144
theorem bounded(h:v.Condition):Bounded v:=by
 unfold Profile.Condition sites d₀ at h
 unfold Bounded
 omega
theorem reject(hc:Bounded v)(h:r.Holds v)(ht:r.check=true):False:=by
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=hc
 unfold Holds dot at h
 unfold check at ht
 have hm:=of_decide_eq_true ht
 push_cast at hm
 linarith only[hm,h,term r.a h₀,term r.b h₁,term r.m h₂,term r.n h₃,
  term r.j h₄,term r.x h₅,term r.M h₆,term r.R h₇]
end Row
end Round
end Adjust
end Deck
end Pressure
end Quartz72
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(p:Round)
variable(v:Profile)

/- QuartzRoundLine -/
section
def yieldRow:Row:=
 let c:ℤ:=gain p.boost p.d .once
 ⟨p.u,0,0,c,(p.d.b₅:ℤ)-c,-(p.d.k:ℤ),
  (gain p.boost p.d .mobile:ℤ)-c,(gain p.boost p.d .twice:ℤ)-c,
  (p.d.m:ℤ)*target-p.d.k*(4*(d₀:ℤ))-limit p.boost p.d*p.μ-p.d.bM*p.ν⟩
def invoice:Row:=
 let b:=p.bill
 ⟨0,0,(b.third:ℤ)-b.low,(b.once:ℤ)-b.third+2*limit p.boost p.d,(b.fifth:ℤ)-b.once,0,
  (b.mobile:ℤ)-b.once+(p.d.bM:ℤ)*(p.d.bM+4),(b.twice:ℤ)-b.once,b.low*sites⟩
theorem yield_dot(h:v.Condition):
  p.yieldRow.dot v=(p.income v:ℤ)-p.debt v:=by
 obtain⟨_,_,_,_,_,ht,_⟩:=h
 unfold yieldRow Row.dot income debt Profile.credit
 simp only
 zify at ht
 push_cast
 rw[←ht]
 ring
theorem invoice_dot(h:v.Condition):p.invoice.dot v=(v.charge p:ℤ)+v.penalty p:=by
 obtain⟨_,_,_,h₁,h₂,h₃,_⟩:=h
 unfold Row.dot invoice Profile.charge Profile.penalty
 simp only
 zify at h₁ h₂ h₃
 push_cast
 rw[←h₁,←h₂,←h₃]
 ring
def margin:Row:=
 let c:ℤ:=(p.s-1:ℕ)
 ((p.yieldRow.times p.primaryRate).add (Row.mk (-(p.bank:ℤ)) 0 0 0 0
  (c*p.sub) 0 0
  (c*(d₀*p.small+p.sub*(4*(d₀:ℤ)))-p.s*(d₀:ℤ)*p.big-1000000))).add
  ⟨-p.invoice.a,-p.invoice.b,-p.invoice.m,-p.invoice.n,-p.invoice.j,-p.invoice.x,
   -p.invoice.M,-p.invoice.R,-p.invoice.c⟩
def floorRow:Row:=p.yieldRow.add ⟨0,0,0,0,0,-1,0,0,-((d₀:ℤ)*p.d.B)⟩
def ceilingRow:Row:=
 let y:=p.yieldRow
 ⟨-y.a,-y.b,-y.m,-y.n,-y.j,-y.x,-y.M,-y.R,80000000-y.c⟩
theorem margin_dot:
  p.margin.dot v=p.primaryRate*p.yieldRow.dot v-p.invoice.dot v -
   p.bank*(v.a:ℤ)+(p.s-1:ℕ)*((d₀:ℤ)*p.small+p.sub*(4*(d₀:ℤ)+v.x)) -
   p.s*(d₀:ℤ)*p.big-1000000:=by
 simp only[Row.dot,margin,Row.add,Row.times]
 push_cast
 ring
theorem floor_dot:
  p.floorRow.dot v=p.yieldRow.dot v-(d₀:ℤ)*p.d.B-v.x:=by
 simp only[Row.dot,floorRow,Row.add]
 ring
theorem ceiling_dot:
  p.ceilingRow.dot v=80000000-p.yieldRow.dot v:=by
 simp only[Row.dot,ceilingRow]
 ring
end

/- QuartzRoundConflict -/
section
def Conflict:=p.margin.Holds v∨p.floorRow.Holds v∨p.ceilingRow.Holds v
theorem conflict(hc:v.Condition)(h:¬p.Ready v):p.Conflict v:=by
 rcases p.failure v h with h₀ | h₁ | h₃
 · left
   rw[Row.Holds,p.margin_dot,p.yield_dot v hc,p.invoice_dot v hc]
   unfold balance at h₀
   zify at h₀
   push_cast
   linarith only[h₀]
 · right;left
   rw[Row.Holds,p.floor_dot,p.yield_dot v hc]
   unfold floor at h₁
   zify at h₁
   push_cast
   linarith only[h₁]
 · right;right
   rw[Row.Holds,p.ceiling_dot,p.yield_dot v hc]
   unfold ceiling at h₃
   zify at h₃
   linarith only[h₃]
def Covered(v:Profile)(b:Bool):=
 ∃p:Round,p.Sound∧p.boost=b∧p.Ready v
theorem omitted{b:Bool}(hc:v.Condition)(h:¬Covered v b)
  (hs:p.Sound)(hb:p.boost=b):p.Conflict v:=
 p.conflict v hc (fun ht=>h ⟨p,hs,hb,ht⟩)
end
end Round
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzRoundBase -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(v:Profile)
structure Base:Prop where
 h0:Row.Holds ⟨1,-1,0,0,0,0,0,0,968⟩ v
 h1:Row.Holds ⟨-1,1,0,0,0,0,0,0,-5526⟩ v
 h2:Row.Holds ⟨0,1,0,0,0,0,0,0,-21100⟩ v
 h3:Row.Holds ⟨0,0,1,0,0,0,0,0,-262144⟩ v
 h4:Row.Holds ⟨0,0,-1,1,0,0,0,0,0⟩ v
 h5:Row.Holds ⟨0,0,0,-1,1,0,1,1,0⟩ v
 h6:Row.Holds ⟨0,0,-1,-2,-1,3,0,0,131071⟩ v
 h7:Row.Holds ⟨0,3,0,1,0,-1,0,0,0⟩ v
 h8:Row.Holds ⟨0,6,2,1,3,-3,0,0,-393213⟩ v
 h9:Row.Holds ⟨0,8,3,1,4,-5,0,0,-524284⟩ v
 h10:Row.Holds ⟨3,1,-2,-1,-2,2,0,0,393213⟩ v
 h11:Row.Holds ⟨6,2,-3,-3,-4,5,0,0,524280⟩ v
 h12:Row.Holds ⟨0,0,-1476,-1452,-1428,2052,0,0,302565240⟩ v
 h13:Row.Holds ⟨0,0,0,-1,0,0,0,0,5400⟩ v
 h14:Row.Holds ⟨0,0,0,0,0,-1,0,0,31000⟩ v
 h15:Row.Holds ⟨0,0,0,0,0,0,1,0,-262144⟩ v
 h16:Row.Holds ⟨0,0,0,0,0,0,-1,0,0⟩ v
 h17:Row.Holds ⟨-1,-1,0,0,0,0,0,0,968⟩ v
theorem base(h:v.Condition):Base v:=by
 unfold Profile.Condition sites d₀ at h
 constructor<;>simp only[Row.Holds,Row.dot]<;>omega
theorem ordinary_row(h:v.ordinary):Row.Holds ⟨0,6,3,2,4,-5,-1,0,-524284⟩ v:=by
 unfold Profile.ordinary d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
theorem balanced_row(h:v.balanced):Row.Holds ⟨0,2,2,2,2,-3,0,0,-393213⟩ v:=by
 unfold Profile.balanced d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
theorem cubic_row(h:v.cubic):Row.Holds ⟨0,4,2,1,3,-3,0,1,-393213⟩ v:=by
 unfold Profile.cubic d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
theorem second_row(h:v.second):Row.Holds ⟨0,4,5,3,4,-5,0,0,-1048568⟩ v:=by
 unfold Profile.second d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
theorem thirdBound_row(h:v.thirdBound):Row.Holds ⟨0,2,3,2,2,-3,0,0,-655355⟩ v:=by
 unfold Profile.thirdBound d₀ at h
 simp only[Row.Holds,Row.dot]
 omega
end Round
end Adjust
end Deck
end Pressure
end Quartz72
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:Plan}
open Congruence Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace Adjust
namespace Round
variable(p:Round)

/- QuartzRoundFast -/
section
theorem stairs(m z:ℕ):
  ∑i∈range z,(m-2*i) =
   min z ((m+1)/2)*(m+1)-min z ((m+1)/2)*min z ((m+1)/2):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  rw[sum_range_succ,ih]
  by_cases h:z<(m+1)/2
  · rw[min_eq_left h.le,min_eq_left h]
    have hx:=Nat.mul_le_mul_left z (show z≤ m+1 by omega)
    have ht:(z+1)*(m+1)+z*z+2*z=z*(m+1)+m+(z+1)*(z+1):=by ring
    omega
  · have hx:(m+1)/2≤z:=by omega
    rw[min_eq_right hx,min_eq_right (Nat.le_succ_of_le hx)]
    rw[Nat.sub_eq_zero_of_le (by omega:m≤2*z),add_zero]
def row(w m l:ℕ):=
 let v:=m+min l w-l+1
 let k:=min (min l w+1) (v/2)
 k*v-k*k
def rows(w m:ℕ):ℕ→ℕ
 | 0=>0
 | l+1=>rows w m l+row w m l
theorem rows_sum(w m l:ℕ):
  ∑k∈range l,(∑j∈range (min k w+1),(m+min k w-k-2*j)) =
   rows w m l:=by
 induction l with
 | zero=>simp[rows]
 | succ l ih=>
  rw[sum_range_succ,ih,stairs,rows,row]
theorem quick(B w m:ℕ):area B w m=rows w m (B+1):=rows_sum w m (B+1)
end

/- QuartzRoundChecker -/
section
def due(t:Tag):=p.d.m+(p.d.bonus t+p.d.k*contact p.boost t)-p.d.k*t.main
def goodTest(t:Tag):Bool:=
 let a:=rows p.d.w (p.due t) (p.d.B+1)+rows p.d.w (backup p.d t) (p.d.B+1)
 let b:=rows (p.d.w-1) (p.due t-t.main) (p.d.B-4+1) +
  rows (p.d.w-1) (backup p.d t-t.second) (p.d.B-4+1)
 let v:=pulse p.d t
 let e:=v*(p.s+p.d.B)+(v*(v-1)+v*p.d.w)*(v+3)
 let l:=p.plus t*(p.s+p.d.w)
 let r:=p.minus t*(p.s+p.d.w-2)
 decide (p.s*a+(e+l-r)≤p.bill.atTag t+(p.s-1)*b ∧
  a+b+v+p.plus t≤10000000∧r≤l)
theorem by_test{t:Tag}(h:p.goodTest t):p.Good t:=by
 rw[goodTest] at h
 simpa only[Good,allFee,shadow,main,need,gain,charge_eq,extra,mobileFee,
  pulse_eq,quick,due] using of_decide_eq_true h
def tests:=
 p.goodTest .n₀ && p.goodTest .n₁ && p.goodTest .n₂ && p.goodTest .n₃ &&
 p.goodTest .mobile && p.goodTest .once && p.goodTest .twice && p.goodTest .forced && p.goodTest .five
theorem by_tests(h:p.tests):p.Checked:=by
 simp only[tests,Bool.and_eq_true] at h
 obtain⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩:=h
 exact⟨p.by_test a,p.by_test b,p.by_test c,p.by_test d,p.by_test e,p.by_test f,
  p.by_test g,p.by_test i,p.by_test j⟩
end
end Round
end Adjust
end Deck
end Pressure
end Quartz72
end
end
end
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
set_option Elab.async false
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
private theorem confirm{p:Round}
  (safe:p.Safe:=by simp only[Safe,gain,charge_eq];decide+kernel)
  (eq:p.Match:=by unfold Match;decide+kernel)
  (ht:p.tests:=by decide+kernel):p.Sound:=
 ⟨safe,eq,p.by_tests ht⟩

private theorem splitRows{p:Round}{v:Profile}{a b c:Row}
  (h:p.margin.Holds v∨p.floorRow.Holds v∨p.ceilingRow.Holds v)
  (ha:p.margin=a:=by simp only[margin,invoice,yieldRow,limit,gain,charge_eq];decide+kernel)
  (hb:p.floorRow=b:=by simp only[floorRow,yieldRow,limit,gain,charge_eq];decide+kernel)
  (hc:p.ceilingRow=c:=by simp only[ceilingRow,yieldRow,limit,gain,charge_eq];decide+kernel):
  a.Holds v∨b.Holds v∨c.Holds v:=by
 rwa[ha,hb,hc] at h

def r0:Round:=⟨⟨126,33,87,0,26,26,15,26,25⟩,false,163,127,0,0,4,3757,266050,3531,242143,40369,4276780,⟨1179112,1547986,2860395,2879673,2521633,3251954⟩⟩
theorem sound0:r0.Sound:=confirm (p:=r0)
theorem miss0{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨850083,0,-368874,-282145,-412650,572022,18498,-86019,74528599671⟩ v ∨
  Row.Holds ⟨127,0,0,26,-1,-1,0,-11,-1002411⟩ v ∨
  Row.Holds ⟨-127,0,0,-26,1,0,0,11,64487465⟩ v:=
 splitRows (p:=r0) (v:=v) (r0.omitted v hc h sound0 rfl)
def r1:Round:=⟨⟨126,30,87,0,33,22,16,33,25⟩,false,174,127,0,0,4,3472,243536,3255,221030,41013,4263492,⟨1201442,1567337,3184057,2747585,2588328,3279800⟩⟩
theorem sound1:r1.Sound:=confirm (p:=r1)
theorem miss1{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨945159,0,-365895,-278028,-409176,563115,13450,-86821,74245544713⟩ v ∨
  Row.Holds ⟨127,0,0,22,3,-1,11,-6,-1002411⟩ v ∨
  Row.Holds ⟨-127,0,0,-22,-3,0,-11,6,64487465⟩ v:=
 splitRows (p:=r1) (v:=v) (r1.omitted v hc h sound1 rfl)
def r2:Round:=⟨⟨143,35,97,0,27,31,15,27,24⟩,false,143,112,0,0,4,4554,363516,4305,334005,39912,3323124,⟨1281924,1669584,3018972,3194851,2640311,3348499⟩⟩
theorem sound2:r2.Sound:=confirm (p:=r2)
theorem miss2{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1147020,0,-387660,-288057,-433032,611310,15394,-84052,77844197966⟩ v ∨
  Row.Holds ⟨112,0,0,31,-7,-1,-4,-16,-1447568⟩ v ∨
  Row.Holds ⟨-112,0,0,-31,7,0,4,16,62704415⟩ v:=
 splitRows (p:=r2) (v:=v) (r2.omitted v hc h sound2 rfl)
def r3:Round:=⟨⟨126,31,89,0,26,22,14,26,24⟩,false,170,75,0,0,4,3568,251072,3348,228098,40748,2113116,⟨1237548,1614756,2950441,2806685,2561639,3307749⟩⟩
theorem sound3:r3.Sound:=confirm (p:=r3)
theorem miss3{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨942984,0,-377208,-295525,-419568,565812,18456,-80938,77060007018⟩ v ∨
  Row.Holds ⟨75,0,0,22,2,-1,4,-8,-645801⟩ v ∨
  Row.Holds ⟨-75,0,0,-22,-2,0,-4,8,64130855⟩ v:=
 splitRows (p:=r3) (v:=v) (r3.omitted v hc h sound3 rfl)
def r4:Round:=⟨⟨119,29,80,0,31,27,13,31,24⟩,false,185,93,0,0,4,3165,210140,2958,189776,41253,2888370,⟨1093995,1435499,2941839,2804414,2303473,3062399⟩⟩
theorem sound4:r4.Sound:=confirm (p:=r4)
theorem miss4{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨948159,0,-341504,-255146,-381744,544272,26502,-76601,68354017932⟩ v ∨
  Row.Holds ⟨93,0,0,27,-3,-1,4,-14,-1333049⟩ v ∨
  Row.Holds ⟨-93,0,0,-27,3,0,-4,14,65735600⟩ v:=
 splitRows (p:=r4) (v:=v) (r4.omitted v hc h sound4 rfl)
def r5:Round:=⟨⟨126,31,87,0,26,27,14,26,25⟩,false,170,127,0,0,4,3568,251072,3348,228098,40748,4263706,⟨1192485,1559215,2877371,2941897,2491203,3267530⟩⟩
theorem sound5:r5.Sound:=confirm (p:=r5)
theorem miss5{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨911290,0,-366730,-282540,-407129,565812,22998,-79030,74341857810⟩ v ∨
  Row.Holds ⟨127,0,0,27,-2,-1,-1,-13,-1002411⟩ v ∨
  Row.Holds ⟨-127,0,0,-27,2,0,1,13,64487465⟩ v:=
 splitRows (p:=r5) (v:=v) (r5.omitted v hc h sound5 rfl)
def r6:Round:=⟨⟨127,32,90,0,26,31,12,26,24⟩,false,166,75,0,0,4,3696,262768,3472,239072,40656,2116620,⟨1249930,1632730,2972801,3207316,2498971,3334948⟩⟩
theorem sound6:r6.Sound:=confirm (p:=r6)
theorem miss6{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨932580,0,-382800,-314312,-412224,572880,30455,-64119,78206392032⟩ v ∨
  Row.Holds ⟨75,0,0,31,-7,-1,-5,-19,-598567⟩ v ∨
  Row.Holds ⟨-75,0,0,-31,7,0,5,19,63952550⟩ v:=
 splitRows (p:=r6) (v:=v) (r6.omitted v hc h sound6 rfl)
def r7:Round:=⟨⟨125,31,91,0,20,20,9,20,7⟩,true,171,74,0,0,4,3536,247040,3317,224316,40766,2088850,⟨1290422,1680402,2797688,2811944,2431834,2721943⟩⟩
theorem sound7:r7.Sound:=confirm (p:=r7)
theorem miss7{v:Profile}(hc:v.Condition)(h:¬Covered v true):
  Row.Holds ⟨927834,0,-389980,-316262,-439957,563890,13776,-68316,80102709802⟩ v ∨
  Row.Holds ⟨74,0,0,20,-13,-1,0,-11,-158120⟩ v ∨
  Row.Holds ⟨-74,0,0,-20,13,0,0,11,63774245⟩ v:=
 splitRows (p:=r7) (v:=v) (r7.omitted v hc h sound7 rfl)
def r8:Round:=⟨⟨119,29,80,0,32,27,13,32,32⟩,false,185,93,0,0,4,3165,210140,2958,189776,41253,2888370,⟨1093995,1435499,2984553,2804414,2303473,3388969⟩⟩
theorem sound8:r8.Sound:=confirm (p:=r8)
theorem miss8{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨948159,0,-341504,-255148,-378290,544272,24974,-76601,68354017932⟩ v ∨
  Row.Holds ⟨93,0,0,27,5,-1,5,-14,-1333049⟩ v ∨
  Row.Holds ⟨-93,0,0,-27,-5,0,-5,14,65735600⟩ v:=
 splitRows (p:=r8) (v:=v) (r8.omitted v hc h sound8 rfl)
def r9:Round:=⟨⟨126,31,87,0,71,28,12,71,25⟩,false,170,127,0,0,4,3568,251072,3348,228098,40748,4263706,⟨1192485,1559215,5119424,2984305,2405682,3267530⟩⟩
theorem sound9:r9.Sound:=confirm (p:=r9)
theorem miss9{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨911290,0,-366730,-284288,-405469,565812,-388280,-73345,74341857810⟩ v ∨
  Row.Holds ⟨127,0,0,28,-3,-1,43,-16,-1002411⟩ v ∨
  Row.Holds ⟨-127,0,0,-28,3,0,-43,16,64487465⟩ v:=
 splitRows (p:=r9) (v:=v) (r9.omitted v hc h sound9 rfl)
def r10:Round:=⟨⟨117,29,80,0,25,25,11,25,23⟩,false,187,76,0,0,4,3105,203030,2900,183135,41235,2239428,⟨1105115,1450331,2716892,2743920,2240091,3048042⟩⟩
theorem n4Vu:r10.Sound:=confirm (p:=r10)
theorem miss10{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨894432,0,-345216,-262764,-386592,539400,26303,-73461,69655408540⟩ v ∨
  Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1070907⟩ v ∨
  Row.Holds ⟨-76,0,0,-25,2,0,0,14,65735600⟩ v:=
 splitRows (p:=r10) (v:=v) (r10.omitted v hc h n4Vu rfl)
def r11:Round:=⟨⟨122,30,97,3,14,14,3,26,14⟩,true,178,74,0,0,4,3348,228098,3135,206570,41049,2117100,⟨1321038,1630008,2836347,2843993,2440051,2692459⟩⟩
theorem n4Vv:r11.Sound:=confirm (p:=r11)
theorem miss11{v:Profile}(hc:v.Condition)(h:¬Covered v true):
  Row.Holds ⟨920526,0,-308970,-146763,-341054,431748,7394,-47597,60684540291⟩ v ∨
  Row.Holds ⟨74,0,0,26,-12,-4,0,-11,-267929⟩ v ∨
  Row.Holds ⟨-74,0,0,-26,12,3,0,11,64277267⟩ v:=
 splitRows (p:=r11) (v:=v) (r11.omitted v hc h n4Vv rfl)
def r12:Round:=⟨⟨102,25,94,8,28,19,9,28,26⟩,false,225,36,0,0,4,2353,133978,2175,118975,42225,939300,⟨1187449,1309625,2394306,2350567,2288925,2328850⟩⟩
theorem n4Vw:r12.Sound:=confirm (p:=r12)
theorem miss12{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨580800,0,-122176,99077,-20508,149400,-2410,-22808,16716419544⟩ v ∨
  Row.Holds ⟨36,0,0,27,-1,-9,1,-2,-802844⟩ v ∨
  Row.Holds ⟨-36,0,0,-27,1,8,-1,2,67433602⟩ v:=
 splitRows (p:=r12) (v:=v) (r12.omitted v hc h n4Vw rfl)
def r13:Round:=⟨⟨122,30,85,1,32,28,13,32,25⟩,false,178,95,0,0,4,3348,228098,3135,206570,41049,2934420,⟨1136678,1462374,2973813,2871669,2368056,3055566⟩⟩
theorem n4Vx:r13.Sound:=confirm (p:=r13)
theorem miss13{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨965235,0,-325696,-218938,-348093,513846,19851,-71073,64225172623⟩ v ∨
  Row.Holds ⟨95,0,0,29,-4,-2,3,-14,-1359021⟩ v ∨
  Row.Holds ⟨-95,0,0,-29,4,1,-3,14,65368359⟩ v:=
 splitRows (p:=r13) (v:=v) (r13.omitted v hc h n4Vx rfl)
def r14:Round:=⟨⟨145,35,104,2,28,32,15,28,34⟩,false,141,114,0,0,4,4626,373920,4375,343840,39766,3358680,⟨1330710,1674246,2987202,3233063,2707699,3580181⟩⟩
theorem n4Vy:r14.Sound:=confirm (p:=r14)
theorem miss14{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174644,0,-343536,-206841,-347118,532968,6369,-71126,67021258672⟩ v ∨
  Row.Holds ⟨114,0,0,34,0,-3,-6,-15,-1510143⟩ v ∨
  Row.Holds ⟨-114,0,0,-34,0,2,6,15,62504848⟩ v:=
 splitRows (p:=r14) (v:=v) (r14.omitted v hc h n4Vy rfl)
def r15:Round:=⟨⟨143,34,121,8,37,30,12,37,38⟩,false,145,113,0,0,4,4445,353815,4199,324836,39869,3336555,⟨1461425,1666005,3138978,3146106,2781346,3258445⟩⟩
theorem n4Vz:r15.Sound:=confirm (p:=r15)
theorem miss15{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1168642,0,-204580,34845,-112339,285704,-34258,-33930,33524105020⟩ v ∨
  Row.Holds ⟨113,0,0,38,0,-9,-1,-10,-1362520⟩ v ∨
  Row.Holds ⟨-113,0,0,-38,0,8,1,10,62619367⟩ v:=
 splitRows (p:=r15) (v:=v) (r15.omitted v hc h n4Vz rfl)
def r16:Round:=⟨⟨126,31,87,0,34,28,11,34,25⟩,false,170,127,0,0,4,3568,251072,3348,228098,40748,4263706,⟨1192485,1559215,3212841,2984305,2363424,3267530⟩⟩
theorem n4VA:r16.Sound:=confirm (p:=r16)
theorem miss16{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨911290,0,-366730,-284214,-405469,565812,14660,-71835,74341857810⟩ v ∨
  Row.Holds ⟨127,0,0,28,-3,-1,6,-17,-1002411⟩ v ∨
  Row.Holds ⟨-127,0,0,-28,3,0,-6,17,64487465⟩ v:=
 splitRows (p:=r16) (v:=v) (r16.omitted v hc h n4VA rfl)
def r17:Round:=⟨⟨127,29,88,0,26,22,13,26,63⟩,false,177,75,0,0,4,3405,239780,3190,217500,41245,2087676,⟨1226123,1593611,2923415,2780866,2487401,4874157⟩⟩
theorem n4VB:r17.Sound:=confirm (p:=r17)
theorem miss17{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1005699,0,-367488,-279991,-402246,561440,21651,-77740,74706621788⟩ v ∨
  Row.Holds ⟨75,0,0,22,41,-1,4,-9,-955177⟩ v ∨
  Row.Holds ⟨-75,0,0,-22,-41,0,-4,9,64309160⟩ v:=
 splitRows (p:=r17) (v:=v) (r17.omitted v hc h n4VB rfl)
def r18:Round:=⟨⟨123,30,102,5,19,16,1,39,21⟩,true,177,11,0,0,4,3379,231911,3165,210140,41043,214302,⟨1337981,1592996,3207520,3097220,2523244,2758829⟩⟩
theorem n4VC:r18.Sound:=confirm (p:=r18)
theorem miss18{v:Profile}(hc:v.Condition)(h:¬Covered v true):
  Row.Holds ⟨237171,0,-255015,-26754,-277254,351825,12392,-41669,47544049669⟩ v ∨
  Row.Holds ⟨11,0,0,36,-15,-6,3,-15,-556043⟩ v ∨
  Row.Holds ⟨-11,0,0,-36,15,5,-3,15,64434310⟩ v:=
 splitRows (p:=r18) (v:=v) (r18.omitted v hc h n4VC rfl)
def r19:Round:=⟨⟨134,32,93,1,34,31,15,34,33⟩,false,160,105,0,0,4,3927,293029,3696,267520,40656,3174912,⟨1230112,1576960,3178443,3111777,2576157,3517108⟩⟩
theorem n4VD:r19.Sound:=confirm (p:=r19)
theorem miss19{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1093968,0,-346848,-233893,-364675,547008,13354,-74220,68470157424⟩ v ∨
  Row.Holds ⟨105,0,0,32,1,-2,2,-15,-1505433⟩ v ∨
  Row.Holds ⟨-105,0,0,-32,-1,1,-2,15,63941919⟩ v:=
 splitRows (p:=r19) (v:=v) (r19.omitted v hc h n4VD rfl)
def r20:Round:=⟨⟨143,35,97,0,27,32,10,27,24⟩,false,143,112,0,0,4,4554,363516,4305,334005,39912,3323124,⟨1281924,1669584,3018972,3236569,2436169,3348499⟩⟩
theorem n4VE:r20.Sound:=confirm (p:=r20)
theorem miss20{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1147020,0,-387660,-289865,-431226,611310,17200,-77664,77844197966⟩ v ∨
  Row.Holds ⟨112,0,0,32,-8,-1,-5,-22,-1447568⟩ v ∨
  Row.Holds ⟨-112,0,0,-32,8,0,5,22,62704415⟩ v:=
 splitRows (p:=r20) (v:=v) (r20.omitted v hc h n4VE rfl)
def r21:Round:=⟨⟨118,29,80,0,27,27,9,27,25⟩,false,186,65,0,0,4,3135,206570,2929,186441,41245,1823885,⟨1099555,1442915,2786648,2817104,2143725,3116468⟩⟩
theorem n4VF:r21.Sound:=confirm (p:=r21)
theorem miss21{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨857040,0,-343360,-260628,-381854,541865,29619,-69031,69017535855⟩ v ∨
  Row.Holds ⟨65,0,0,27,-2,-1,0,-18,-1201978⟩ v ∨
  Row.Holds ⟨-65,0,0,-27,2,0,0,18,65735600⟩ v:=
 splitRows (p:=r21) (v:=v) (r21.omitted v hc h n4VF rfl)
def r22:Round:=⟨⟨120,28,129,16,34,26,5,34,42⟩,false,188,93,0,0,4,3103,206886,2898,186732,41438,2860512,⟨1504542,1459238,2509192,2792288,2560098,2521666⟩⟩
theorem n4VG:r22.Sound:=confirm (p:=r22)
theorem miss22{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨993222,0,45304,407262,270622,-121082,-49700,25000,-25856156790⟩ v ∨
  Row.Holds ⟨93,0,0,42,0,-17,-8,-5,-1115719⟩ v ∨
  Row.Holds ⟨-93,0,0,-42,0,16,8,5,65387199⟩ v:=
 splitRows (p:=r22) (v:=v) (r22.omitted v hc h n4VG rfl)
def r23:Round:=⟨⟨118,29,80,0,27,27,13,27,25⟩,false,186,65,0,0,4,3135,206570,2929,186441,41245,1823885,⟨1099555,1442915,2786648,2817104,2315070,3116468⟩⟩
theorem n4VH:r23.Sound:=confirm (p:=r23)
theorem miss23{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨857040,0,-343360,-260628,-381854,541865,29619,-75396,69017535855⟩ v ∨
  Row.Holds ⟨65,0,0,27,-2,-1,0,-14,-1201978⟩ v ∨
  Row.Holds ⟨-65,0,0,-27,2,0,0,14,65735600⟩ v:=
 splitRows (p:=r23) (v:=v) (r23.omitted v hc h n4VH rfl)
def r24:Round:=⟨⟨125,31,86,0,25,25,11,25,25⟩,false,171,75,0,0,4,3536,247040,3317,224316,40766,2125080,⟨1176662,1540292,2814668,2835946,2341599,3242728⟩⟩
theorem n4VI:r24.Sound:=confirm (p:=r24)
theorem miss24{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨932370,0,-363630,-276554,-406782,563890,20553,-76377,73580303092⟩ v ∨
  Row.Holds ⟨75,0,0,25,0,-1,0,-14,-1049645⟩ v ∨
  Row.Holds ⟨-75,0,0,-25,0,0,0,14,64665770⟩ v:=
 splitRows (p:=r24) (v:=v) (r24.omitted v hc h n4VI rfl)
def r25:Round:=⟨⟨125,32,90,0,38,23,8,38,38⟩,false,168,10,0,0,4,3630,254419,3408,231232,40704,192696,⟨1263880,1651320,3518579,2898169,2357087,3931504⟩⟩
theorem n4VJ:r25.Sound:=confirm (p:=r25)
theorem miss25{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨214344,0,-387440,-310733,-422775,569136,-11446,-69478,79380864696⟩ v ∨
  Row.Holds ⟨10,0,0,23,15,-1,15,-15,-336425⟩ v ∨
  Row.Holds ⟨-10,0,0,-23,-15,0,-15,15,63952550⟩ v:=
 splitRows (p:=r25) (v:=v) (r25.omitted v hc h n4VJ rfl)
def r26:Round:=⟨⟨125,30,90,0,39,34,11,39,38⟩,false,175,10,0,0,4,3441,239630,3225,217370,41025,188755,⟨1276880,1660550,3580436,3392187,2491127,3946005⟩⟩
theorem n4VK:r26.Sound:=confirm (p:=r26)
theorem miss26{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨221495,0,-383670,-336865,-389718,561150,15199,-42515,78743188360⟩ v ∨
  Row.Holds ⟨10,0,0,34,4,-1,5,-23,-336425⟩ v ∨
  Row.Holds ⟨-10,0,0,-34,-4,0,-5,23,63952550⟩ v:=
 splitRows (p:=r26) (v:=v) (r26.omitted v hc h n4VK rfl)
def r27:Round:=⟨⟨138,33,99,2,32,31,15,32,26⟩,false,153,109,0,0,4,4165,320110,3927,293029,40341,3271950,⟨1283914,1616050,3095429,3145776,2650936,3203147⟩⟩
theorem n4VL:r27.Sound:=confirm (p:=r27)
theorem miss27{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1125219,0,-332136,-198539,-339758,516222,8854,-69934,64696513965⟩ v ∨
  Row.Holds ⟨109,0,0,33,-7,-3,-1,-14,-1484171⟩ v ∨
  Row.Holds ⟨-109,0,0,-33,7,2,1,14,63396373⟩ v:=
 splitRows (p:=r27) (v:=v) (r27.omitted v hc h n4VL rfl)
def r28:Round:=⟨⟨145,35,104,2,28,32,16,28,34⟩,false,141,114,0,0,4,4626,373920,4375,343840,39766,3358680,⟨1330710,1674246,2987202,3233063,2749220,3580181⟩⟩
theorem n4VM:r28.Sound:=confirm (p:=r28)
theorem miss28{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174644,0,-343536,-206841,-347118,532968,6369,-72881,67021258672⟩ v ∨
  Row.Holds ⟨114,0,0,34,0,-3,-6,-14,-1510143⟩ v ∨
  Row.Holds ⟨-114,0,0,-34,0,2,6,14,62504848⟩ v:=
 splitRows (p:=r28) (v:=v) (r28.omitted v hc h n4VM rfl)
def r29:Round:=⟨⟨143,34,97,0,27,32,12,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3249925,2524731,3358254⟩⟩
theorem n4VN:r29.Sound:=confirm (p:=r29)
theorem miss29{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-289584,-429249,608855,19013,-77106,77802637745⟩ v ∨
  Row.Holds ⟨112,0,0,32,-8,-1,-5,-20,-1447568⟩ v ∨
  Row.Holds ⟨-112,0,0,-32,8,0,5,20,62704415⟩ v:=
 splitRows (p:=r29) (v:=v) (r29.omitted v hc h n4VN rfl)
def r30:Round:=⟨⟨143,35,97,0,27,33,10,27,24⟩,false,143,112,0,0,4,4554,363516,4305,334005,39912,3323124,⟨1281924,1669584,3018972,3278510,2436169,3348499⟩⟩
theorem n4VO:r30.Sound:=confirm (p:=r30)
theorem miss30{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1147020,0,-387660,-291896,-429197,611310,19229,-75635,77844197966⟩ v ∨
  Row.Holds ⟨112,0,0,33,-9,-1,-6,-23,-1447568⟩ v ∨
  Row.Holds ⟨-112,0,0,-33,9,0,6,23,62704415⟩ v:=
 splitRows (p:=r30) (v:=v) (r30.omitted v hc h n4VO rfl)
def r31:Round:=⟨⟨118,29,80,0,27,27,14,27,25⟩,false,186,65,0,0,4,3135,206570,2929,186441,41245,1823885,⟨1099555,1442915,2786648,2817104,2358757,3116468⟩⟩
theorem n4VP:r31.Sound:=confirm (p:=r31)
theorem miss31{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨857040,0,-343360,-260628,-381854,541865,29619,-77838,69017535855⟩ v ∨
  Row.Holds ⟨65,0,0,27,-2,-1,0,-13,-1201978⟩ v ∨
  Row.Holds ⟨-65,0,0,-27,2,0,0,13,65735600⟩ v:=
 splitRows (p:=r31) (v:=v) (r31.omitted v hc h n4VP rfl)
def r32:Round:=⟨⟨125,31,86,0,26,26,7,26,25⟩,false,171,75,0,0,4,3536,247040,3317,224316,40766,2125080,⟨1176662,1540292,2855015,2877725,2175292,3242728⟩⟩
theorem n4VQ:r32.Sound:=confirm (p:=r32)
theorem miss32{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨932370,0,-363630,-277569,-405769,563890,21930,-72121,73580303092⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-19,-1049645⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,19,64665770⟩ v:=
 splitRows (p:=r32) (v:=v) (r32.omitted v hc h n4VQ rfl)
def r33:Round:=⟨⟨125,30,90,0,24,21,12,24,17⟩,false,175,10,0,0,4,3441,239630,3225,217370,41025,188755,⟨1276880,1660550,2933249,2829629,2534213,3092655⟩⟩
theorem n4VR:r33.Sound:=confirm (p:=r33)
theorem miss33{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨221495,0,-383670,-307602,-427126,561150,18783,-73809,78743188360⟩ v ∨
  Row.Holds ⟨10,0,0,21,-4,-1,3,-9,-336425⟩ v ∨
  Row.Holds ⟨-10,0,0,-21,4,0,-3,9,63952550⟩ v:=
 splitRows (p:=r33) (v:=v) (r33.omitted v hc h n4VR rfl)
def r34:Round:=⟨⟨136,33,92,0,30,30,14,30,24⟩,false,155,107,0,0,4,4097,310760,3861,284218,40441,3230868,⟨1232725,1608793,3082264,3102274,2536304,3279380⟩⟩
theorem n4VS:r34.Sound:=confirm (p:=r34)
theorem miss34{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1096319,0,-376068,-280311,-419752,594594,18990,-81086,75500106568⟩ v ∨
  Row.Holds ⟨107,0,0,30,-6,-1,0,-16,-1421596⟩ v ∨
  Row.Holds ⟨-107,0,0,-30,6,0,0,16,63595940⟩ v:=
 splitRows (p:=r34) (v:=v) (r34.omitted v hc h n4VS rfl)
def r35:Round:=⟨⟨138,34,126,11,30,31,11,30,42⟩,false,150,108,0,0,4,4270,329140,4029,301546,40179,3241140,⟨1483309,1611169,2689641,3136588,2790097,3119631⟩⟩
theorem n4VT:r35.Sound:=confirm (p:=r35)
theorem miss35{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1098192,0,-127860,162015,16957,158352,-36221,-15120,14818644576⟩ v ∨
  Row.Holds ⟨108,0,0,42,0,-12,-12,-9,-1388492⟩ v ∨
  Row.Holds ⟨-108,0,0,-42,0,11,12,9,63300694⟩ v:=
 splitRows (p:=r35) (v:=v) (r35.omitted v hc h n4VT rfl)
def r36:Round:=⟨⟨117,28,80,0,25,25,9,25,23⟩,false,192,76,0,0,4,3016,196533,2814,177072,41598,2237424,⟨1115874,1460820,2734397,2763300,2166952,3065233⟩⟩
theorem n4VU:r36.Sound:=confirm (p:=r36)
theorem miss36{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨924024,0,-344946,-262580,-385129,537474,28178,-69220,69681487496⟩ v ∨
  Row.Holds ⟨76,0,0,25,-2,-1,0,-16,-1070907⟩ v ∨
  Row.Holds ⟨-76,0,0,-25,2,0,0,16,65735600⟩ v:=
 splitRows (p:=r36) (v:=v) (r36.omitted v hc h n4VU rfl)
def r37:Round:=⟨⟨125,30,86,0,26,26,8,26,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2867353,2891766,2224304,3254498⟩⟩
theorem n4VV:r37.Sound:=confirm (p:=r37)
theorem miss37{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨957945,0,-362790,-277088,-403757,561150,23633,-70988,73493106820⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-18,-1049645⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,18,64665770⟩ v:=
 splitRows (p:=r37) (v:=v) (r37.omitted v hc h n4VV rfl)
def r38:Round:=⟨⟨123,30,102,5,16,16,4,36,21⟩,true,177,11,0,0,4,3379,231911,3165,210140,41043,214302,⟨1337981,1592996,3087178,3097220,2649058,2758829⟩⟩
theorem n4VW:r38.Sound:=confirm (p:=r38)
theorem miss38{v:Profile}(hc:v.Condition)(h:¬Covered v true):
  Row.Holds ⟨237171,0,-255015,-26748,-277254,351825,9722,-44354,47544049669⟩ v ∨
  Row.Holds ⟨11,0,0,36,-15,-6,0,-12,-556043⟩ v ∨
  Row.Holds ⟨-11,0,0,-36,15,5,0,12,64434310⟩ v:=
 splitRows (p:=r38) (v:=v) (r38.omitted v hc h n4VW rfl)
def r39:Round:=⟨⟨127,30,92,1,32,22,13,32,25⟩,false,173,75,0,0,4,3503,247473,3285,224720,40999,2095590,⟨1263290,1614425,3163733,2806229,2550621,3264371⟩⟩
theorem n4VX:r39.Sound:=confirm (p:=r39)
theorem miss39{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨979335,0,-351135,-248891,-376144,524021,10335,-72384,70735998925⟩ v ∨
  Row.Holds ⟨75,0,0,23,2,-2,9,-8,-766241⟩ v ∨
  Row.Holds ⟨-75,0,0,-23,-2,1,-9,8,64120224⟩ v:=
 splitRows (p:=r39) (v:=v) (r39.omitted v hc h n4VX rfl)
def r40:Round:=⟨⟨143,34,97,0,27,32,13,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3249925,2565807,3358254⟩⟩
theorem n4VY:r40.Sound:=confirm (p:=r40)
theorem miss40{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-289584,-429249,608855,19013,-78067,77802637745⟩ v ∨
  Row.Holds ⟨112,0,0,32,-8,-1,-5,-19,-1447568⟩ v ∨
  Row.Holds ⟨-112,0,0,-32,8,0,5,19,62704415⟩ v:=
 splitRows (p:=r40) (v:=v) (r40.omitted v hc h n4VY rfl)
def r41:Round:=⟨⟨125,30,86,0,25,25,7,25,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2826692,2849545,2183093,3254498⟩⟩
theorem n4VZ:r41.Sound:=confirm (p:=r41)
theorem miss41{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨957945,0,-362790,-275890,-404953,561150,22128,-71998,73493106820⟩ v ∨
  Row.Holds ⟨75,0,0,25,0,-1,0,-18,-1049645⟩ v ∨
  Row.Holds ⟨-75,0,0,-25,0,0,0,18,64665770⟩ v:=
 splitRows (p:=r41) (v:=v) (r41.omitted v hc h n4VZ rfl)
def r42:Round:=⟨⟨125,30,86,0,26,26,9,26,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2867353,2891766,2265925,3254498⟩⟩
theorem n4V0:r42.Sound:=confirm (p:=r42)
theorem miss42{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨957945,0,-362790,-277088,-403757,561150,23633,-71584,73493106820⟩ v ∨
  Row.Holds ⟨75,0,0,26,-1,-1,0,-17,-1049645⟩ v ∨
  Row.Holds ⟨-75,0,0,-26,1,0,0,17,64665770⟩ v:=
 splitRows (p:=r42) (v:=v) (r42.omitted v hc h n4V0 rfl)
def r43:Round:=⟨⟨138,34,111,6,33,31,13,33,37⟩,false,150,108,0,0,4,4270,329140,4029,301546,40179,3241140,⟨1367114,1611169,2987381,3136588,2699875,3316319⟩⟩
theorem n4V1:r43.Sound:=confirm (p:=r43)
theorem miss43{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1098192,0,-244055,-38870,-179731,359247,-12730,-45435,43142751911⟩ v ∨
  Row.Holds ⟨108,0,0,37,0,-7,-4,-12,-1441647⟩ v ∨
  Row.Holds ⟨-108,0,0,-37,0,6,4,12,63353849⟩ v:=
 splitRows (p:=r43) (v:=v) (r43.omitted v hc h n4V1 rfl)
def r44:Round:=⟨⟨148,36,136,12,31,32,12,31,44⟩,false,136,116,0,0,4,4847,400192,4590,368700,39542,3393072,⟨1574350,1695436,2782366,3248171,2945616,3215086⟩⟩
theorem n4V2:r44.Sound:=confirm (p:=r44)
theorem miss44{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1193800,0,-121086,187025,33085,145146,-49326,-13781,12571820772⟩ v ∨
  Row.Holds ⟨116,0,0,44,0,-13,-13,-8,-1440436⟩ v ∨
  Row.Holds ⟨-116,0,0,-44,0,12,13,8,62041928⟩ v:=
 splitRows (p:=r44) (v:=v) (r44.omitted v hc h n4V2 rfl)
def r45:Round:=⟨⟨136,33,92,0,32,30,14,32,32⟩,false,155,107,0,0,4,4097,310760,3861,284218,40441,3230868,⟨1232725,1608793,3165662,3102274,2536304,3597798⟩⟩
theorem n4V3:r45.Sound:=confirm (p:=r45)
theorem miss45{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1096319,0,-376068,-280315,-414642,594594,16342,-81086,75500106568⟩ v ∨
  Row.Holds ⟨107,0,0,30,2,-1,2,-16,-1421596⟩ v ∨
  Row.Holds ⟨-107,0,0,-30,-2,0,-2,16,63595940⟩ v:=
 splitRows (p:=r45) (v:=v) (r45.omitted v hc h n4V3 rfl)
def r46:Round:=⟨⟨143,34,97,0,27,33,13,27,24⟩,false,146,112,0,0,4,4445,353815,4199,324836,40115,3318100,⟨1289720,1676725,3029500,3292230,2565807,3358254⟩⟩
theorem n4V4:r46.Sound:=confirm (p:=r46)
theorem miss46{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174780,0,-387005,-291776,-427059,608855,21203,-75877,77802637745⟩ v ∨
  Row.Holds ⟨112,0,0,33,-9,-1,-6,-20,-1447568⟩ v ∨
  Row.Holds ⟨-112,0,0,-33,9,0,6,20,62704415⟩ v:=
 splitRows (p:=r46) (v:=v) (r46.omitted v hc h n4V4 rfl)
def r47:Round:=⟨⟨125,30,86,0,25,25,8,25,25⟩,false,175,75,0,0,4,3441,239630,3225,217370,41025,2118930,⟨1185290,1548080,2826692,2849545,2224304,3254498⟩⟩
theorem n4V5:r47.Sound:=confirm (p:=r47)
theorem miss47{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨957945,0,-362790,-275890,-404953,561150,22128,-72184,73493106820⟩ v ∨
  Row.Holds ⟨75,0,0,25,0,-1,0,-17,-1049645⟩ v ∨
  Row.Holds ⟨-75,0,0,-25,0,0,0,17,64665770⟩ v:=
 splitRows (p:=r47) (v:=v) (r47.omitted v hc h n4V5 rfl)
def r48:Round:=⟨⟨145,35,104,2,29,32,16,29,34⟩,false,141,114,0,0,4,4626,373920,4375,343840,39766,3358680,⟨1330710,1674246,3027170,3233063,2749220,3580181⟩⟩
theorem n4V6:r48.Sound:=confirm (p:=r48)
theorem miss48{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨1174644,0,-343536,-206841,-347118,532968,6106,-72881,67021258672⟩ v ∨
  Row.Holds ⟨114,0,0,34,0,-3,-5,-14,-1510143⟩ v ∨
  Row.Holds ⟨-114,0,0,-34,0,2,5,14,62504848⟩ v:=
 splitRows (p:=r48) (v:=v) (r48.omitted v hc h n4V6 rfl)
def r49:Round:=⟨⟨102,25,94,8,29,19,10,29,26⟩,false,225,36,0,0,4,2353,133978,2175,118975,42225,939300,⟨1187449,1309625,2436289,2350567,2334235,2328850⟩⟩
theorem n4V7:r49.Sound:=confirm (p:=r49)
theorem miss49{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨580800,0,-122176,99075,-20508,149400,-2229,-25893,16716419544⟩ v ∨
  Row.Holds ⟨36,0,0,27,-1,-9,2,-1,-802844⟩ v ∨
  Row.Holds ⟨-36,0,0,-27,1,8,-2,1,67433602⟩ v:=
 splitRows (p:=r49) (v:=v) (r49.omitted v hc h n4V7 rfl)
def r50:Round:=⟨⟨101,24,93,8,27,18,11,27,26⟩,false,231,36,0,0,4,2250,126475,2076,112048,42270,931590,⟨1172605,1287265,2322239,2279400,2349645,2290969⟩⟩
theorem n4V8:r50.Sound:=confirm (p:=r50)
theorem miss50{v:Profile}(hc:v.Condition)(h:¬Covered v false):
  Row.Holds ⟨590130,0,-114660,106831,-11569,139320,-1406,-27975,15089142675⟩ v ∨
  Row.Holds ⟨36,0,0,26,0,-9,1,1,-850078⟩ v ∨
  Row.Holds ⟨-36,0,0,-26,0,8,-1,-1,67611907⟩ v:=
 splitRows (p:=r50) (v:=v) (r50.omitted v hc h n4V8 rfl)
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 16000000
section
set_option maxRecDepth 10000
theorem pay1{v:Profile}{r1:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)
  (ok:(r1.times k1).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.mul h1 k1) ok

theorem pay2{v:Profile}{r1 r2:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)
  (ok:(Row.add (r1.times k1) (r2.times k2)).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) ok

theorem pay3{v:Profile}{r1 r2 r3:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)
  (ok:(Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) ok

theorem pay4{v:Profile}{r1 r2 r3 r4:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)
  (ok:(Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) ok

theorem pay5{v:Profile}{r1 r2 r3 r4 r5:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)(h5:r5.Holds v)(k5:ℕ)
  (ok:(Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (Row.add (r4.times k4) (r5.times k5)))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)))) ok

theorem pay6{v:Profile}{r1 r2 r3 r4 r5 r6:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)(h5:r5.Holds v)(k5:ℕ)(h6:r6.Holds v)(k6:ℕ)
  (ok:(Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (r4.times k4) (Row.add (r5.times k5) (r6.times k6)))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.mul h4 k4) (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)))) ok

theorem pay7{v:Profile}{r1 r2 r3 r4 r5 r6 r7:Row}(hc:v.Condition)
  (h1:r1.Holds v)(k1:ℕ)(h2:r2.Holds v)(k2:ℕ)(h3:r3.Holds v)(k3:ℕ)(h4:r4.Holds v)(k4:ℕ)(h5:r5.Holds v)(k5:ℕ)(h6:r6.Holds v)(k6:ℕ)(h7:r7.Holds v)(k7:ℕ)
  (ok:(Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (Row.add (r4.times k4) (r5.times k5)) (Row.add (r6.times k6) (r7.times k7)))).check=true:=by decide+kernel):False:=
 Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)) (Row.sum (Row.mul h6 k6) (Row.mul h7 k7)))) ok


end
section
set_option maxRecDepth 18000
theorem cover_ordinary{v:Profile}(hc:v.Condition)(hs:v.ordinary):
  Covered v false:=by
 by_contra h
 have b:=base v hc
 have t:=ordinary_row v hs
 rcases miss33 hc h with p33 | p33 | p33
 · rcases miss12 hc h with p12 | p12 | p12
   · rcases miss8 hc h with p8 | p8 | p8
     · exact pay6 hc b.h0 25843997 b.h5 2966839 b.h9 493225 t 3649699 p12 29 p8 30
     · rcases miss17 hc h with p17 | p17 | p17
       · exact pay6 hc b.h0 2447176313 b.h5 333931152 t 407862719 p12 2586 p8 3258597 p17 2950
       · rcases miss1 hc h with p1 | p1 | p1
         · exact pay6 hc b.h0 2476249076 b.h5 360309619 t 412708179 p12 2623 p17 4669682 p1 2977
         · rcases miss39 hc h with p39 | p39 | p39
           · exact pay6 hc b.h0 23639345 b.h5 3085106 t 3939891 p12 20 p1 52144 p39 32
           · rcases miss6 hc h with p6 | p6 | p6
             · exact pay6 hc b.h0 2504730388 b.h5 290320754 t 417455065 p12 2727 p39 4876543 p6 2949
             · rcases miss3 hc h with p3 | p3 | p3
               · exact pay6 hc b.h0 24578299 b.h5 3863543 t 4096383 p12 28 p6 46677 p3 29
               · exact pay5 hc b.h0 2264964100 b.h5 570534712 t 377494017 p33 3434 p3 39632461
               · exact pay1 hc p3 1
             · exact pay1 hc p6 1
           · exact pay2 hc p17 620 p39 12713
         · exact pay5 hc b.h0 2246 b.h5 24767 b.h11 1123 p17 5614 p1 4293
       · exact pay1 hc p17 1
     · exact pay1 hc p8 1
   · rcases miss50 hc h with p50 | p50 | p50
     · rcases miss1 hc h with p1 | p1 | p1
       · exact pay6 hc b.h0 2487969302 b.h5 363565072 t 414661550 p12 9113412 p50 2006 p1 3331
       · rcases miss39 hc h with p39 | p39 | p39
         · exact pay6 hc b.h0 2367007382 b.h5 317519335 t 394501230 p50 2159 p1 4269299 p39 3198
         · rcases miss6 hc h with p6 | p6 | p6
           · exact pay6 hc b.h0 2494676584 b.h5 297927894 t 415779431 p50 2882 p39 3594691 p6 2940
           · rcases miss3 hc h with p3 | p3 | p3
             · exact pay6 hc b.h0 819106056 b.h5 125226803 t 136517676 p50 988 p6 1025695 p3 965
             · exact pay5 hc b.h0 2264964100 b.h5 570534712 t 377494017 p33 3434 p3 39632461
             · exact pay1 hc p3 1
           · exact pay1 hc p6 1
         · exact pay1 hc p39 1
       · exact pay5 hc b.h0 6378 b.h5 35190 b.h11 3189 p12 7075 p1 3798
     · rcases miss1 hc h with p1 | p1 | p1
       · exact pay6 hc b.h0 2477504304 b.h5 333990177 t 412917384 p12 2074761 p50 22300060 p1 4056
       · rcases miss39 hc h with p39 | p39 | p39
         · exact pay6 hc b.h0 2352029048 b.h5 295787142 t 392004841 p50 17002719 p1 3406655 p39 4039
         · rcases miss6 hc h with p6 | p6 | p6
           · exact pay6 hc b.h0 2489185798 b.h5 249571831 t 414864300 p50 24311027 p39 2094846 p6 4010
           · rcases miss3 hc h with p3 | p3 | p3
             · exact pay5 hc b.h0 1859714411 b.h5 916213228 t 309952402 p6 36280724 p3 2803
             · exact pay5 hc b.h0 2264964100 b.h5 570534712 t 377494017 p33 3434 p3 39632461
             · exact pay1 hc p3 1
           · exact pay1 hc p6 1
         · exact pay1 hc p39 1
       · exact pay5 hc b.h0 25764 b.h5 44372 b.h11 12882 p50 7157 p1 4684
     · exact pay1 hc p50 1
   · exact pay1 hc p12 1
 · exact pay5 hc b.h0 282723 b.h5 57760 b.h12 118 t 47121 p33 6418
 · exact pay1 hc p33 1

theorem cover_balanced{v:Profile}(hc:v.Condition)(hs:v.balanced):
  Covered v false:=by
 by_contra h
 have b:=base v hc
 have t:=balanced_row v hs
 rcases miss12 hc h with p12 | p12 | p12
 · exact pay6 hc b.h0 24091510 b.h5 182479 b.h6 189781 b.h12 16751 t 12045755 p12 8
 · exact pay6 hc b.h0 24218824 b.h5 132966 b.h6 2022984 b.h12 15038 t 12109412 p12 66483
 · exact pay1 hc p12 1

theorem cover_cubic{v:Profile}(hc:v.Condition)(hs:v.cubic):
  Covered v false:=by
 by_contra h
 have b:=base v hc
 have t:=cubic_row v hs
 rcases miss33 hc h with p33 | p33 | p33
 · rcases miss12 hc h with p12 | p12 | p12
   · rcases miss0 hc h with p0 | p0 | p0
     · rcases miss35 hc h with p35 | p35 | p35
       · rcases miss4 hc h with p4 | p4 | p4
         · exact pay5 hc b.h0 2725744563 b.h9 218170164 t 245095813 p35 1663 p4 2871
         · rcases miss21 hc h with p21 | p21 | p21
           · rcases miss2 hc h with p2 | p2 | p2
             · rcases miss13 hc h with p13 | p13 | p13
               · exact pay5 hc b.h0 2731103047 b.h9 219585702 t 243604358 p35 1377 p13 3135
               · rcases miss27 hc h with p27 | p27 | p27
                 · exact pay6 hc b.h0 2660546395 b.h9 205803200 t 253530198 p35 879 p13 1167065 p27 3202
                 · rcases miss34 hc h with p34 | p34 | p34
                   · rcases miss43 hc h with p43 | p43 | p43
                     · exact pay6 hc b.h0 267969485847 b.h9 19671637402 t 27649096658 p27 259586567 p34 167545 p43 229544
                     · rcases miss14 hc h with p14 | p14 | p14
                       · exact pay6 hc b.h0 263080033958 b.h9 16754369308 t 32261269874 p27 92702053 p43 528112305 p14 346232
                       · exact pay7 hc b.h0 2655080796 b.h9 125287605 t 413194988 p27 38606 p34 3197 p43 877010 p14 9527090
                       · exact pay2 hc p43 527 p14 635
                     · exact pay4 hc t 2637 p13 1997 p27 89 p43 2266
                   · rcases miss28 hc h with p28 | p28 | p28
                     · exact pay5 hc b.h0 2626443128 b.h9 149525536 t 357559709 p34 6732514 p28 3428
                     · rcases miss45 hc h with p45 | p45 | p45
                       · exact pay7 hc b.h0 2655911763 b.h9 132300362 t 399377216 p35 119 p34 2089054 p28 7830876 p45 3139
                       · rcases miss48 hc h with p48 | p48 | p48
                         · exact pay6 hc b.h0 2626883904 b.h9 156245455 t 344230066 p28 4222026 p45 2190314 p48 3431
                         · exact pay6 hc b.h0 263844335041 b.h9 12623867124 t 40713349512 p2 307965 p45 71943740 p48 976940466
                         · exact pay4 hc p13 117 p28 3806 p45 376 p48 4386
                       · exact pay3 hc p4 3904 p28 842 p45 4673
                     · exact pay3 hc t 3131 p13 4488 p28 4331
                   · exact pay2 hc p13 4741 p34 4792
                 · exact pay2 hc p13 5177 p27 4587
               · exact pay1 hc p13 1
             · rcases miss29 hc h with p29 | p29 | p29
               · exact pay6 hc b.h0 260492308668 b.h9 13296552178 t 38529972811 p35 22238 p2 966216656 p29 294844
               · rcases miss40 hc h with p40 | p40 | p40
                 · exact pay6 hc b.h0 2616144966 b.h9 126474876 t 401086491 p35 350 p29 8323537 p40 2937
                 · rcases miss30 hc h with p30 | p30 | p30
                   · exact pay6 hc b.h0 2638054559 b.h9 134296251 t 390921138 p35 356 p40 8593027 p30 2939
                   · exact pay6 hc b.h0 2787667130 b.h9 135225677 t 426465429 p35 528 p21 3469 p30 7783387
                   · exact pay2 hc p29 4315 p30 4464
                 · exact pay3 hc p4 789 p29 3655 p40 4464
               · exact pay2 hc p4 5161 p29 4464
             · exact pay2 hc p4 2540 p2 2267
           · rcases miss46 hc h with p46 | p46 | p46
             · rcases miss40 hc h with p40 | p40 | p40
               · exact pay6 hc b.h0 2691512074 b.h9 126221276 t 420435467 p35 381 p21 9916351 p40 3025
               · rcases miss30 hc h with p30 | p30 | p30
                 · exact pay6 hc b.h0 2638054559 b.h9 134296251 t 390921138 p35 356 p40 8593027 p30 2939
                 · exact pay6 hc b.h0 2618384846 b.h9 123284088 t 408028036 p35 407 p46 2930 p30 7807149
                 · exact pay2 hc p21 188 p30 151
               · exact pay3 hc p4 2021 p21 3528 p40 4859
             · rcases miss23 hc h with p23 | p23 | p23
               · exact pay6 hc b.h0 2787669325 b.h9 135494763 t 425927805 p35 524 p46 7820105 p23 3470
               · rcases miss10 hc h with p10 | p10 | p10
                 · rcases miss36 hc h with p36 | p36 | p36
                   · exact pay6 hc b.h0 270357601227 b.h9 11119153556 t 45351093194 p35 15227 p46 1030830714 p36 354005
                   · rcases miss41 hc h with p41 | p41 | p41
                     · exact pay6 hc b.h0 274083836330 b.h9 9347341466 t 49826276152 p10 40511 p36 1517744654 p41 313431
                     · rcases miss47 hc h with p47 | p47 | p47
                       · exact pay6 hc b.h0 2739492054 b.h9 85803138 t 513266737 p35 70 p41 14362703 p47 3514
                       · exact pay6 hc b.h0 2768268298 b.h9 108638965 t 474789145 p35 319 p10 3577 p47 12189506
                       · exact pay1 hc p47 1
                     · exact pay1 hc p41 1
                   · exact pay1 hc p36 1
                 · rcases miss32 hc h with p32 | p32 | p32
                   · exact pay5 hc b.h0 2765517081 b.h9 109062534 t 473254203 p10 15708134 p32 3513
                   · rcases miss42 hc h with p42 | p42 | p42
                     · exact pay6 hc b.h0 2758232336 b.h7 6666947 b.h9 78660319 t 527237236 p32 14347932 p42 3557
                     · rcases miss5 hc h with p5 | p5 | p5
                       · exact pay6 hc b.h0 279680751381 b.h7 212546557 b.h9 7837664187 t 54085449554 p42 1512216706 p5 359076
                       · exact pay5 hc b.h0 2679664821 b.h9 99121372 t 471673461 p0 3365 p5 14019287
                       · exact pay3 hc p4 2330 p10 1663 p5 4403
                     · exact pay1 hc p42 1
                   · exact pay1 hc p32 1
                 · exact pay1 hc p10 1
               · exact pay1 hc p23 1
             · exact pay3 hc p4 1590 p21 4130 p46 4857
           · exact pay1 hc p21 1
         · exact pay1 hc p4 1
       · rcases miss8 hc h with p8 | p8 | p8
         · rcases miss22 hc h with p22 | p22 | p22
           · exact pay6 hc b.h0 2725401679 b.h9 181638055 t 318074311 p35 5595887 p8 3653 p22 484
           · rcases miss43 hc h with p43 | p43 | p43
             · exact pay6 hc b.h0 2721892924 b.h9 219036866 t 242399500 p12 173 p8 1448 p43 2808
             · exact pay6 hc b.h0 2720935261 b.h9 149171769 t 381890277 p35 6414961 p8 3663 p43 3627756
             · exact pay3 hc b.h5 4812 p22 3734 p43 4737
           · exact pay2 hc p35 3631 p22 6536
         · rcases miss20 hc h with p20 | p20 | p20
           · rcases miss19 hc h with p19 | p19 | p19
             · exact pay6 hc b.h0 2662563609 b.h9 157451845 t 350737212 p35 5221912 p8 3229536 p19 3483
             · rcases miss14 hc h with p14 | p14 | p14
               · rcases miss43 hc h with p43 | p43 | p43
                 · exact pay6 hc b.h0 132773637151 b.h9 9798912242 t 13595584804 p19 118383978 p14 116930 p43 77101
                 · exact pay6 hc b.h0 2631397419 b.h9 167893614 t 322062127 p19 447819 p14 3465 p43 5741066
                 · exact pay4 hc p35 2439 p8 2049 p19 286 p43 4630
               · rcases miss34 hc h with p34 | p34 | p34
                 · exact pay7 hc b.h0 2655635689 b.h9 125310623 t 413287676 p35 453957 p19 586839 p14 9408038 p34 3198
                 · rcases miss48 hc h with p48 | p48 | p48
                   · exact pay5 hc b.h0 2626443128 b.h9 149525536 t 357559709 p34 6732514 p48 3428
                   · rcases miss2 hc h with p2 | p2 | p2
                     · exact pay6 hc b.h0 263841253243 b.h9 12578217535 t 40803878240 p34 102940459 p48 948101619 p2 307945
                     · exact pay7 hc b.h0 263014241275 b.h9 12692098584 t 40369363152 p35 153722311 p20 306493 p34 92147691 p2 856752364
                     · exact pay3 hc p35 1822 p19 1670 p2 4731
                   · exact pay5 hc p35 435 p8 57 p19 672 p14 3053 p48 4404
                 · exact pay3 hc p35 566 p19 3504 p34 4835
               · exact pay3 hc p35 1732 p19 2215 p14 4540
             · exact pay3 hc p35 855 p8 3987 p19 4762
           · rcases miss21 hc h with p21 | p21 | p21
             · rcases miss29 hc h with p29 | p29 | p29
               · exact pay7 hc b.h0 261024051098 b.h9 10873953337 t 43508106101 p35 207314030 p8 80288790 p20 758264460 p29 309138
               · rcases miss40 hc h with p40 | p40 | p40
                 · exact pay7 hc b.h0 2637821771 b.h9 113501524 t 432452394 p35 1997563 p21 597 p29 8572828 p40 2585
                 · rcases miss30 hc h with p30 | p30 | p30
                   · exact pay7 hc b.h0 265977949892 b.h9 12069149385 t 42356188702 p35 200756844 p21 66559 p40 885336807 p30 252969
                   · exact pay6 hc b.h0 2791013388 b.h9 114070512 t 469612324 p35 2916796 p21 3732 p30 8075397
                   · exact pay4 hc p35 501 p8 20 p29 1472 p30 2232
                 · exact pay5 hc p35 297 p8 104 p20 1465 p29 2366 p40 4464
               · exact pay4 hc p35 308 p8 109 p20 3811 p29 4465
             · rcases miss46 hc h with p46 | p46 | p46
               · rcases miss40 hc h with p40 | p40 | p40
                 · exact pay6 hc b.h0 2686841031 b.h9 110678175 t 450353908 p35 2065449 p21 10171943 p40 3185
                 · rcases miss15 hc h with p15 | p15 | p15
                   · exact pay6 hc b.h0 260430669927 b.h9 12603535211 t 39900597059 p46 283226 p40 899111614 p15 39113
                   · rcases miss30 hc h with p30 | p30 | p30
                     · exact pay7 hc b.h0 263102947704 b.h9 12031224714 t 41713287498 p35 127714314 p40 861771921 p15 87101030 p30 308312
                     · exact pay7 hc b.h0 2608859730 b.h9 107007536 t 438199861 p35 1461903 p46 3094 p15 979533 p30 7846883
                     · exact pay2 hc p21 188 p30 151
                   · exact pay4 hc b.h5 6463 p35 2752 p8 2146 p15 4396
                 · exact pay3 hc p35 468 p21 5104 p40 5143
               · rcases miss23 hc h with p23 | p23 | p23
                 · exact pay6 hc b.h0 2791003739 b.h9 114237124 t 469276687 p35 2907672 p46 8088188 p23 3732
                 · rcases miss10 hc h with p10 | p10 | p10
                   · rcases miss31 hc h with p31 | p31 | p31
                     · rcases miss44 hc h with p44 | p44 | p44
                       · exact pay6 hc b.h0 278035494210 b.h9 13364401713 t 42780070126 p46 750221360 p31 347651 p44 51896
                       · exact pay6 hc b.h0 278784163401 b.h9 11164179733 t 47367681385 p46 803182539 p31 373450 p44 279425572
                       · exact pay3 hc b.h5 296 p35 4519 p44 4339
                     · rcases miss41 hc h with p41 | p41 | p41
                       · rcases miss36 hc h with p36 | p36 | p36
                         · exact pay6 hc b.h0 2780646474 b.h9 119955068 t 455251482 p46 2839116 p31 11041964 p36 3683
                         · exact pay6 hc b.h0 274083836330 b.h9 9347341466 t 49826276152 p10 40511 p41 313431 p36 1517744654
                         · exact pay1 hc p36 1
                       · rcases miss47 hc h with p47 | p47 | p47
                         · exact pay6 hc b.h0 273933067028 b.h9 8269969256 t 51943328244 p35 36526145 p41 1444886295 p47 354741
                         · exact pay6 hc b.h0 2768765394 b.h9 95038244 t 502114860 p35 1714654 p10 3735 p47 12489064
                         · exact pay1 hc p47 1
                       · exact pay1 hc p41 1
                     · exact pay1 hc p31 1
                   · rcases miss37 hc h with p37 | p37 | p37
                     · exact pay5 hc b.h0 2733822826 b.h9 108267637 t 466920432 p10 15661065 p37 3489
                     · rcases miss42 hc h with p42 | p42 | p42
                       · exact pay6 hc b.h0 2753995803 b.h7 3169208 b.h9 84916994 t 516288056 p37 14571044 p42 3548
                       · rcases miss5 hc h with p5 | p5 | p5
                         · exact pay6 hc b.h0 279680751381 b.h7 212546557 b.h9 7837664187 t 54085449554 p42 1512216706 p5 359076
                         · exact pay5 hc b.h0 2679664821 b.h9 99121372 t 471673461 p0 3365 p5 14019287
                         · exact pay4 hc p35 1000 p8 2303 p46 750 p5 4500
                       · exact pay1 hc p42 1
                     · exact pay1 hc p37 1
                   · exact pay1 hc p10 1
                 · exact pay1 hc p23 1
               · exact pay3 hc p35 384 p21 5379 p46 5090
             · exact pay1 hc p21 1
           · exact pay3 hc p35 1188 p8 560 p20 2339
         · exact pay1 hc p8 1
       · exact pay3 hc t 5750 p12 1 p35 4523
     · rcases miss3 hc h with p3 | p3 | p3
       · rcases miss9 hc h with p9 | p9 | p9
         · rcases miss16 hc h with p16 | p16 | p16
           · exact pay5 hc b.h0 2570689192 b.h9 122340638 t 397991023 p0 15165323 p16 3218
           · exact pay6 hc b.h0 255319006461 b.h9 6675479744 t 50478792126 p3 293284 p9 35857 p16 1418295349
           · exact pay2 hc p0 3820 p16 3937
         · exact pay5 hc b.h0 254487905506 b.h9 7077755750 t 49466464876 p3 327359 p9 1435665945
         · exact pay2 hc p0 3820 p9 3937
       · exact pay5 hc b.h0 29873770 b.h9 1322171 t 4824100 p33 38 p3 252228
       · exact pay1 hc p3 1
     · exact pay3 hc t 4491 p12 1 p0 3866
   · rcases miss0 hc h with p0 | p0 | p0
     · rcases miss30 hc h with p30 | p30 | p30
       · rcases miss29 hc h with p29 | p29 | p29
         · exact pay5 hc b.h0 2741619590 b.h9 197638799 t 290127299 p12 17439311 p29 3310
         · exact pay6 hc b.h0 2653095088 b.h9 119547713 t 424178346 p12 2655960 p30 3114 p29 9168643
         · exact pay2 hc p12 7579 p29 5604
       · rcases miss10 hc h with p10 | p10 | p10
         · rcases miss46 hc h with p46 | p46 | p46
           · exact pay6 hc b.h0 2632958655 b.h9 108713903 t 440811858 p12 2831775 p30 8623971 p46 3121
           · rcases miss36 hc h with p36 | p36 | p36
             · exact pay6 hc b.h0 2710751564 b.h9 105780102 t 466127688 p12 1010364 p46 10667587 p36 3623
             · exact pay6 hc b.h0 2782410856 b.h9 100779462 t 494043790 p12 1864405 p10 3738 p36 13482246
             · exact pay1 hc p36 1
           · exact pay2 hc p12 7833 p46 5542
         · rcases miss24 hc h with p24 | p24 | p24
           · exact pay5 hc b.h0 2768579995 b.h9 103203013 t 485738973 p10 15455568 p24 3527
           · rcases miss42 hc h with p42 | p42 | p42
             · exact pay5 hc b.h0 2738078695 b.h9 107473921 t 469571831 p24 15665569 p42 3496
             · rcases miss5 hc h with p5 | p5 | p5
               · exact pay6 hc b.h0 279502429912 b.h9 7937767794 t 54000071889 p12 19669523 p42 1503238129 p5 359429
               · exact pay5 hc b.h0 2679664821 b.h9 99121372 t 471673461 p0 3365 p5 14019287
               · exact pay4 hc b.h5 2359 p12 1183 p24 4301 p5 4805
             · exact pay1 hc p42 1
           · exact pay1 hc p24 1
         · exact pay1 hc p10 1
       · exact pay2 hc p12 7921 p30 5601
     · rcases miss3 hc h with p3 | p3 | p3
       · rcases miss9 hc h with p9 | p9 | p9
         · rcases miss16 hc h with p16 | p16 | p16
           · exact pay5 hc b.h0 2570689192 b.h9 122340638 t 397991023 p0 15165323 p16 3218
           · exact pay6 hc b.h0 255319006461 b.h9 6675479744 t 50478792126 p3 293284 p9 35857 p16 1418295349
           · exact pay4 hc b.h5 3227 p12 1182 p0 3405 p16 3924
         · exact pay5 hc b.h0 254487905506 b.h9 7077755750 t 49466464876 p3 327359 p9 1435665945
         · exact pay3 hc b.h5 97788 p12 8845 p9 3552
       · exact pay5 hc b.h0 29873770 b.h9 1322171 t 4824100 p33 38 p3 252228
       · exact pay1 hc p3 1
     · exact pay4 hc b.h0 23091 b.h11 11545 p12 6414 p0 5329
   · exact pay1 hc p12 1
 · rcases miss26 hc h with p26 | p26 | p26
   · exact pay5 hc b.h0 34039457 b.h9 1685628 t 5138608 p33 367142 p26 43
   · exact pay5 hc b.h0 330310 b.h9 8412 b.h12 118 t 65754 p26 2859
   · exact pay1 hc p26 1
 · exact pay1 hc p33 1

theorem cover_second{v:Profile}(hc:v.Condition)(hs:v.second):
  Covered v false:=by
 by_contra h
 have b:=base v hc
 have t:=second_row v hs
 rcases miss49 hc h with p49 | p49 | p49
 · rcases miss25 hc h with p25 | p25 | p25
   · rcases miss17 hc h with p17 | p17 | p17
     · exact pay6 hc b.h0 3012716431 b.h5 269905018 b.h7 532734812 b.h9 70322959 t 212982080 p17 3472
     · exact pay7 hc b.h0 3476917767 b.h5 300338030 b.h7 628873768 b.h9 57099451 t 283375214 p25 4099 p17 1726370
     · exact pay1 hc p17 1
   · rcases miss26 hc h with p26 | p26 | p26
     · exact pay7 hc b.h0 3519784139 b.h5 224695446 b.h7 646932753 b.h9 50226291 t 294293888 p25 2996197 p26 4228
     · rcases miss33 hc h with p33 | p33 | p33
       · exact pay6 hc b.h0 2288713831 b.h5 1594757519 b.h9 241284401 t 89609655 p26 59535282 p33 3054
       · exact pay6 hc b.h0 279574 b.h5 61861 b.h9 27369 b.h12 107 t 15155 p33 6873
       · exact pay1 hc p33 1
     · exact pay1 hc p26 1
   · exact pay1 hc p25 1
 · rcases miss25 hc h with p25 | p25 | p25
   · rcases miss17 hc h with p17 | p17 | p17
     · exact pay6 hc b.h0 3012716431 b.h5 269905018 b.h7 532734812 b.h9 70322959 t 212982080 p17 3472
     · exact pay7 hc b.h0 3476917767 b.h5 300338030 b.h7 628873768 b.h9 57099451 t 283375214 p25 4099 p17 1726370
     · exact pay2 hc p49 22 p17 27
   · rcases miss26 hc h with p26 | p26 | p26
     · exact pay7 hc b.h0 3519784139 b.h5 224695446 b.h7 646932753 b.h9 50226291 t 294293888 p25 2996197 p26 4228
     · rcases miss33 hc h with p33 | p33 | p33
       · exact pay6 hc b.h0 2288713831 b.h5 1594757519 b.h9 241284401 t 89609655 p26 59535282 p33 3054
       · exact pay6 hc b.h0 279574 b.h5 61861 b.h9 27369 b.h12 107 t 15155 p33 6873
       · exact pay1 hc p33 1
     · exact pay1 hc p26 1
   · exact pay1 hc p25 1
 · exact pay1 hc p49 1

theorem cover_thirdBound{v:Profile}(hc:v.Condition)(hs:v.thirdBound):
  Covered v true:=by
 by_contra h
 have b:=base v hc
 have t:=thirdBound_row v hs
 rcases miss18 hc h with p18 | p18 | p18
 · exact pay6 hc b.h0 3443356700 b.h5 220326861 b.h9 363068514 b.h12 371961 t 269404292 p18 5288
 · rcases miss11 hc h with p11 | p11 | p11
   · rcases miss38 hc h with p38 | p38 | p38
     · exact pay6 hc b.h0 2943765168 b.h5 261447744 b.h9 312371015 t 222398522 p11 2863 p38 2822
     · exact pay6 hc b.h0 2475454296 b.h5 318922733 b.h9 255530989 t 215603192 p11 4575 p38 8432274
     · exact pay1 hc p38 1
   · rcases miss7 hc h with p7 | p7 | p7
     · exact pay6 hc b.h0 1867336500 b.h5 605916493 b.h9 183273564 t 200573992 p11 36744664 p7 2953
     · exact pay7 hc b.h0 17476946 b.h5 6569224 b.h6 636096 b.h9 1933379 b.h12 5541 t 1004956 p7 597202
     · exact pay1 hc p7 1
   · exact pay1 hc p11 1
 · exact pay1 hc p18 1

end
end
end Quartz72.Pressure.Deck.Adjust.Round
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- QuartzQuartic -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection Deck Deck.Adjust
variable(R:Cards C₀.P (frame r B V F w) C₀.q)
theorem pick(hs:1000000000≤degreeOf 3 C₀.P):
  Round.Covered (C₀.facts R) false ∨
   C₀.Exceptional R∧Round.Covered (C₀.facts R) true:=by
 have hc:=C₀.condition R
 by_cases h₀:Ordinary C₀ R
 · exact Or.inl (Round.cover_ordinary hc (C₀.ordinary_profile R h₀))
 by_cases h₁:Balanced C₀
 · left
   apply Round.cover_balanced hc
   simpa only[facts,profile,Profile.balanced,Balanced] using h₁
 by_cases h₂:CubicBound C₀ R
 · exact Or.inl (Round.cover_cubic hc (C₀.cubic_profile R h₂))
 by_cases h₃:SecondBound C₀
 · left
   apply Round.cover_second hc
   simpa only[facts,profile,Profile.second,SecondBound] using h₃
 have ht:=((((C₀.limits R hs).resolve_left h₀).resolve_left h₁).resolve_left h₂).resolve_left h₃
 right
 refine⟨⟨h₀,h₁,h₂,h₃⟩,Round.cover_thirdBound hc ?_⟩
 simpa only[facts,profile,Profile.thirdBound,ThirdBound] using ht
theorem approved:Adjust.Approved h E:=by
 intro C hs R
 rcases C.pick R hs with ⟨p,hp,hb,hr⟩ | ⟨he,p,hp,hb,hr⟩
 · exact⟨_,_,_,_,_,_,_,C.valid R hs (by simp[hb]) hp hr⟩
 · exact⟨_,_,_,_,_,_,_,C.valid R hs (fun _=>he) hp hr⟩
end Fixed
end Shared
end Axis
end Pressure
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{b:ℕ}
theorem Input.wide_quartic(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (ha:degreeOf 2 H≤450000)(hw:0<degreeOf 3 H)(hb:degreeOf 3 H≤b)
  (hc:Counts g Γ H):Γ.card≤392000*(p*b+(degreeOf 2 H+100)):=
 h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
theorem Input.quartic(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (ha:degreeOf 2 H≤30000)(hw:0<degreeOf 3 H)(hb:degreeOf 3 H≤b)
  (hc:Counts g Γ H):Γ.card≤392000*(p*b+30100):=
 (h.wide_quartic hΓ hn hx hv (ha.trans Dp) hw hb hc).trans
  (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Quartz72
end
