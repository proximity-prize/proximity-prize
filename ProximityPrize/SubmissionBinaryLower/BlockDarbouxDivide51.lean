import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open scoped Classical BigOperators

def form {R:Type} [CommRing R] (p:R[X]) (n:ℕ) (u v:R):R:=
  ∑i∈Finset.range (n+1),p.coeff i*u^i*v^(n-i)

theorem form_map {R S:Type} [CommRing R] [CommRing S] (f:R→+*S)
    (p:R[X]) (n:ℕ) (u v:R):
    f (form p n u v)=form (p.map f) n (f u) (f v):=by
  simp only [form,map_sum,map_mul,map_pow,coeff_map]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

private theorem dd (P:K[X]):P.derivative.derivative=0:=by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
  · rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
  · rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]

private theorem dsq (P:K[X]):(P^2).derivative=0:=by
  rw [derivative_sq,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul]

private theorem wr (A p r:K[X]):
    (A*p).derivative*r+(A*r).derivative*p=A*(p*r).derivative:=by
  rw [derivative_mul,derivative_mul,derivative_mul]
  linear_combination (A.derivative*p*r)*CharTwo.two_eq_zero (R:=K[X])

/-- Four coefficients of (N h K_Y)' = δ K². -/
structure System (N a b c δ p q r s:K[X]):Prop where
  e3:(N*a*p).derivative=δ*p^2
  e2:(N*(a*r+b*p)).derivative=δ*q^2
  e1:(N*(b*r+c*p)).derivative=δ*r^2
  e0:(N*c*r).derivative=δ*s^2

namespace System

variable {N a b c δ p q r s:K[X]}

theorem determinant (e:System N a b c δ p q r s):
    N*(a*r^2+b*(p*r)+c*p^2)*(p*r).derivative=δ*p*(p*s+q*r)^2:=by
  have e2:=e.e2
  have e1:=e.e1
  rw [mul_add,←mul_assoc,←mul_assoc,map_add] at e2 e1
  rw [add_pow_char _ _ 2]
  linear_combination
    -(r^2)*wr (N*a) p r - (r*p)*wr (N*b) p r - (p^2)*wr (N*c) p r +
    (r^3)*e.e3+(r^2*p)*e2+(r*p^2)*e1+(p^3)*e.e0 +
    (δ*p^2*r^3)*CharTwo.two_eq_zero (R:=K[X])

private theorem derivative_cancel {H T J:K[X]}
    (hf:N*H*T=δ*p*J^2) (tf:T.derivative=0)
    (δf:δ.derivative=0) (tn:T≠0) (pn:p≠0)
    (e3:(N*a*p).derivative=δ*p^2):
    N*(a*H).derivative=δ*p*H:=by
  have e:=congrArg derivative hf
  rw [derivative_mul,tf,mul_zero,add_zero,derivative_mul (f:=δ*p),dsq,mul_zero,
    add_zero,derivative_mul (f:=δ),δf,zero_mul,zero_add] at e
  have log:p*(N*H).derivative=p.derivative*(N*H):=by
    apply mul_right_cancel₀ tn
    linear_combination p*e - p.derivative*hf
  rw [derivative_mul] at log
  rw [derivative_mul,derivative_mul] at e3
  apply mul_left_cancel₀ pn
  rw [derivative_mul]
  linear_combination H*e3+a*log - (a*H*p*N.derivative)*CharTwo.two_eq_zero (R:=K[X])

theorem divisibility (e:System N a b c δ p q r s)
    (δf:δ.derivative=0) (ab:δ∣(a*b).derivative) (ac:δ∣(a*c).derivative)
    (pn:p≠0) (tn:(p*r).derivative≠0):
    δ*p ∣ N*a*b*(p*r).derivative:=by
  obtain ⟨u,hu⟩:=ab
  obtain ⟨v,hv⟩:=ac
  have f:=derivative_cancel e.determinant (dd (p*r)) δf tn pn e.e3
  rw [show a*(a*r^2+b*(p*r)+c*p^2)=(a*r)^2+(a*b)*(p*r)+(a*c)*p^2
      by ring,map_add,map_add,dsq,derivative_mul,hu,
      derivative_mul (f:=a*c),hv,dsq] at f
  refine ⟨a*r^2+b*(p*r)+c*p^2-N*(u*r+v*p),?_⟩
  linear_combination f

/-- The locator M covers only the regular sites used for the degree bound.
G may be any nonzero Bézout combination of δp and N M³. -/
theorem obstruction (e:System N a b c δ p q r s)
    (δf:δ.derivative=0) (ab:δ∣(a*b).derivative) (ac:δ∣(a*c).derivative)
    (pn:p≠0) (δn:δ≠0) (an:a≠0) (bn:b≠0)
    {M G:K[X]} (gn:G≠0) (sites:M^3 ∣ b*(p*r).derivative)
    (com: ∃ U V:K[X],G=U*(δ*p)+V*(N*M^3))
    (gap:G.natDegree+a.natDegree+b.natDegree+r.natDegree≤δ.natDegree+3*M.natDegree):
    (p*r).derivative=0∧p*s+q*r=0:=by
  have flat:(p*r).derivative=0:=by
    by_contra tn
    obtain ⟨U,V,comb⟩:=com
    obtain ⟨A,hA⟩:=sites
    obtain ⟨B,hB⟩:=e.divisibility δf ab ac pn tn
    have d:δ*p ∣ G*a*A:=by
      refine ⟨U*a*A+V*B,?_⟩
      linear_combination a*A*comb+V*hB - (N*a*V)*hA
    have un:M^3*A≠0:=hA ▸ mul_ne_zero bn tn
    have mn:=left_ne_zero_of_mul un
    have na:=right_ne_zero_of_mul un
    have le:=natDegree_le_of_dvd d (mul_ne_zero (mul_ne_zero gn an) na)
    rw [natDegree_mul δn pn,natDegree_mul (mul_ne_zero gn an) na,natDegree_mul gn an] at le
    have de:=congrArg natDegree hA
    rw [natDegree_mul bn tn,natDegree_mul mn na,natDegree_pow] at de
    have nz:(p*r).natDegree≠0:=by
      intro h
      apply tn
      rw [eq_C_of_natDegree_eq_zero h,derivative_C]
    have rn:r≠0:=by
      intro h
      apply nz
      rw [h,mul_zero,natDegree_zero]
    have lt:=natDegree_derivative_lt nz
    rw [natDegree_mul pn rn] at lt
    omega
  refine ⟨flat,?_⟩
  have z:=e.determinant
  rw [flat,mul_zero] at z
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp z.symm).resolve_left (mul_ne_zero δn pn))

theorem sites {M R:K[X]} (md:IsCoprime M δ) (mb:M∣b)
    (contact:M^2 ∣ p*R^2+δ^2*r):
    M^3 ∣ b*(p*r).derivative:=by
  obtain ⟨A,hA⟩:=contact
  have eq:δ^2*(p*r)+(p*R)^2=M^2*(p*A):=by
    linear_combination p*hA
  have d:=congrArg derivative eq
  rw [map_add,dsq,add_zero,derivative_mul,dsq,zero_mul,zero_add,
    derivative_mul (f:=M^2),dsq,zero_mul,zero_add] at d
  have dv:M^2 ∣ (p*r).derivative:=(show IsCoprime (M^2) (δ^2) from md.pow).dvd_of_dvd_mul_left ⟨_,d⟩
  rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one]
  exact mul_dvd_mul mb dv

theorem cover {M E α:K[X]} (mn:M∣N)
    (comb: ∃ U V:K[X],E=U*a+V*N) (lead:δ*p=a+N*α):
    ∃ U V:K[X],E^4=U*(δ*p)+V*(N*M^3):=by
  obtain ⟨U,V,comb⟩:=comb
  obtain ⟨W,hw⟩:=mn
  refine ⟨U^4*(δ*p)^3,(V-U*α)^4*W^3,?_⟩
  have c:E=U*(δ*p)+(V-U*α)*N:=by
    linear_combination comb-U*lead
  rw [c,show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,hw]
  ring

theorem full (e:System N a b c δ p q r s)
    (δf:δ.derivative=0) (ab:δ∣(a*b).derivative) (ac:δ∣(a*c).derivative)
    (δn:δ≠0) (an:a≠0) (bn:b≠0) (small:a.natDegree< N.natDegree)
    {M E R α:K[X]} (en:E≠0) (mn:M∣N) (md:IsCoprime M δ) (mb:M∣b)
    (contact:M^2 ∣ p*R^2+δ^2*r) (comb: ∃ U V:K[X],E=U*a+V*N)
    (lead:δ*p=a+N*α)
    (gap:4*E.natDegree+a.natDegree+b.natDegree+r.natDegree≤δ.natDegree+3*M.natDegree):
    (p*r).derivative=0∧p*s+q*r=0:=by
  have pn:p≠0:=by
    intro h
    rw [h,mul_zero] at lead
    have d:N∣a:=⟨-α,by linear_combination -lead⟩
    exact (not_le_of_gt small) (natDegree_le_of_dvd d an)
  apply e.obstruction δf ab ac pn δn an bn (pow_ne_zero 4 en)
    (sites md mb contact) (cover mn comb lead)
  rwa [natDegree_pow]

end System

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option autoImplicit false
open Finset
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open scoped Classical BigOperators

variable {I:Type} [Fintype I]

def potential (D:I→ I→ℝ) (v:I→ℝ) (i:I):= ∑ j,D i j*v j

def energy (D:I→ I→ℝ) (r v:I→ℝ):=
  ∑ i,(2*r i - potential D v i)*v i

def move (v:I→ℝ) (i:I) (u:ℝ):=fun j=> v j+if i=j then u else 0

theorem variation {D:I→ I→ℝ} (sym: ∀ i j,D i j=D j i)
    (r v:I→ℝ) (i:I) (u:ℝ):
    energy D r (move v i u) =
    energy D r v+u*(2*(r i-potential D v i)-D i i*u):=by
  have p (j:I):potential D (move v i u) j=potential D v j+D i j*u:=by
    simp only [potential,move,mul_add,Finset.sum_add_distrib]
    simp [mul_ite,sym j i]
  unfold energy
  simp only [p,move,sub_add_eq_sub_sub,mul_add,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [mul_right_comm (D i _) u,←Finset.sum_mul]
  unfold potential
  ring

theorem pivot {D:I→ I→ℝ} (sym: ∀ i j,D i j=D j i)
    (diag: ∀ i,0< D i i) (nn: ∀i j,0≤ D i j)
    (r:I→ℝ) (rn: ∀i,0≤ r i):
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,r i≤ potential D v i) ∧
      (∀i,0< v i→ potential D v i=r i):=by
  let c:I→ℝ:=fun i=>r i/D i i
  have hc:(0:I→ℝ)≤ c:=fun i=>div_nonneg (rn i) (diag i).le
  have ct:Continuous (energy D r):=by
    refine continuous_finsetSum _ (fun i _=>Continuous.mul (Continuous.sub continuous_const ?_) (continuous_apply i))
    exact continuous_finsetSum _ (fun j _=>continuous_const.mul (continuous_apply j))
  obtain ⟨v,hv,h⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hc) ct.continuousOn
  have step (i:I) (u:ℝ) (lo:0≤ v i+u) (hi:v i+u≤ c i):
      u*(2*(r i-potential D v i)-D i i*u)≤0:=by
    have mem:move v i u∈Set.Icc (0:I→ℝ) c:=by
      constructor
      · intro j
        by_cases e:i=j
        · subst j;simp [move,lo]
        · simpa [move,e] using hv.1 j
      · intro j
        by_cases e:i=j
        · subst j;simp [move,hi]
        · simpa [move,e] using hv.2 j
    have h':energy D r (move v i u)≤energy D r v:=h mem
    rwa [variation sym,add_le_iff_nonpos_right] at h'
  have lower (i:I):r i≤ potential D v i:=by
    by_contra! h'
    have hpos:=diag i
    let u:=(r i-potential D v i)/D i i
    have hu:0< u:=div_pos (sub_pos.mpr h') hpos
    have huv:D i i*u=r i-potential D v i:=mul_div_cancel₀ _ hpos.ne'
    have base:D i i*v i≤potential D v i:=
      Finset.single_le_sum (f:=fun j=>D i j*v j)
        (fun j _=>mul_nonneg (nn i j) (hv.1 j)) (Finset.mem_univ _)
    have hi:v i+u≤ c i:=by
      apply (le_div_iff₀ hpos).mpr
      linarith
    have q:=step i u (add_nonneg (hv.1 i) hu.le) hi
    exact (not_lt.mpr q) (mul_pos hu (by linarith))
  refine ⟨v,hv.1,lower,?_⟩
  intro i hi
  apply le_antisymm _ (lower i)
  by_contra! h'
  have hp:=diag i
  let u:=min (v i) ((potential D v i-r i)/D i i)
  have hu:0< u:=lt_min hi (div_pos (sub_pos.mpr h') hp)
  have huv:u*D i i≤potential D v i-r i:=(le_div_iff₀ hp).mp (min_le_right _ _)
  have q:=step i (-u) (by linarith [show u≤ v i from min_le_left _ _])
    (le_trans (by linarith) (hv.2 i))
  exact (not_lt.mpr q) (mul_pos_of_neg_of_neg (neg_neg_of_pos hu) (by linarith))

structure Paths (Γ:Type) where
  d:Γ→Γ→ℝ
  self: ∀u,0< d u u
  nn: ∀u v,0≤ d u v
  sym: ∀u v,d u v=d v u
  tree: ∀u v w,min (d u v) (d v w)≤ d u w

variable {Γ:Type}
namespace Paths
variable (p:Paths Γ) (y:I→Γ)
def run (v:I→ℝ) (u:Γ):= ∑i,p.d u (y i)*v i

theorem closest (v:I→ℝ) (vn:∀i,0≤ v i) (u:Γ) (h:0< p.run y v u):
    ∃i,0< v i∧p.run y v u≤p.run y v (y i) ∧
       p.run y v u≤p.d u (y i)*(∑j,v j):=by
  let S:=Finset.univ.filter (fun i=>0< v i)
  have ss:S.Nonempty:=by
    by_contra e
    have vo: ∀i,v i=0:=by
      intro i
      apply le_antisymm _ (vn i)
      exact le_of_not_gt (fun hi=>e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
    simp [run,vo] at h
  obtain ⟨i,hi,m⟩:=S.exists_max_image (fun j=>p.d u (y j)) ss
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_,?_⟩
  · apply Finset.sum_le_sum
    intro j _
    rcases (vn j).eq_or_lt with q|q
    · simp [←q]
    apply mul_le_mul_of_nonneg_right _ q.le
    have e:=p.tree (y i) u (y j)
    rwa [p.sym (y i) u,min_eq_right (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))] at e
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rcases (vn j).eq_or_lt with q|q
    · simp [←q]
    exact mul_le_mul_of_nonneg_right (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩)) q.le

theorem vertical:
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
      ∀u,p.run y v u≤1:=by
  obtain ⟨v,vn,vl,ve⟩:=pivot (D:=fun i j=>p.d (y i) (y j))
    (fun i j=>p.sym _ _) (fun i=>p.self _) (fun i j=>p.nn _ _) (fun _=>1) (fun _=>by norm_num)
  have ub (u:Γ):p.run y v u≤1:=by
    by_contra! h
    obtain ⟨i,hi,ru,_⟩:=p.closest y v vn u (zero_lt_one.trans h)
    exact (not_lt.mpr (ru.trans (ve i hi).le)) h
  exact ⟨v,vn,fun i=>le_antisymm (ub _) (vl _),ub⟩

theorem root (a:Γ):
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
      (∀u,p.run y v u≤ p.d u a)∧(∑i,v i)≤1:=by
  obtain ⟨v,vn,vl,ve⟩:=pivot (D:=fun i j=>p.d (y i) (y j))
    (fun i j=>p.sym _ _) (fun i=>p.self _) (fun i j=>p.nn _ _)
    (fun i=>p.d (y i) a) (fun i=>p.nn _ _)
  have mass:(∑i,v i)≤1:=by
    by_contra! h
    let S:=Finset.univ.filter (fun i=>0< v i)
    have ss:S.Nonempty:=by
      by_contra e
      have vo: ∀i,v i=0:=by
        intro i
        apply le_antisymm _ (vn i)
        exact le_of_not_gt (fun hi=>e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
      norm_num [vo] at h
    obtain ⟨i,hi,m⟩:=S.exists_min_image (fun j=>p.d (y j) a) ss
    have vi:0< v i:=(Finset.mem_filter.mp hi).2
    have e:p.run y v (y i)=p.d (y i) a:=ve i vi
    have dn:0< p.d (y i) a:=by
      rw [←e]
      exact lt_of_lt_of_le (mul_pos (p.self _) vi) (Finset.single_le_sum
        (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (vn j))
        (Finset.mem_univ _))
    have sm:p.d (y i) a*(∑j,v j)≤p.run y v (y i):=by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rcases (vn j).eq_or_lt with q|q
      · simp [←q]
      apply mul_le_mul_of_nonneg_right _ q.le
      have l:=p.tree (y i) a (y j)
      rwa [p.sym a (y j),min_eq_left (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))] at l
    exact (not_lt.mpr (sm.trans e.le)) (lt_mul_of_one_lt_right dn h)
  have ub (u:Γ):p.run y v u≤p.d u a:=by
    by_contra! h
    obtain ⟨i,hi,ru,q⟩:=p.closest y v vn u ((p.nn _ _).trans_lt h)
    have ra:=h.trans_le (ru.trans (ve i hi).le)
    have du:=h.trans_le (q.trans (mul_le_of_le_one_right (p.nn _ _) mass))
    exact (not_lt.mpr (p.tree u (y i) a)) (lt_min du ra)
  exact ⟨v,vn,fun i=>le_antisymm (ub _) (vl _),ub,mass⟩
end Paths
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Paths
open scoped Classical BigOperators

variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]
variable (p:Paths Γ) (y:I→Γ)

def near (u:Γ) (v:Γ):ℝ:=if 0< p.d u v then 1 else 0
def count (u:Γ) (β:F→Γ):ℝ:=∑ l,p.near u (β l)

theorem residue {u z v:Γ} (l:0< p.d u z) (r:0< p.d v z):
    0< p.d u v:=
  (lt_min l ((p.sym v z) ▸ r:0 < p.d z v)).trans_le (p.tree u z v)

def asks (q:I→ℝ) (u:Γ) (b:ℝ) (β:F→Γ):Prop:=
  ∀i,0< p.d u (y i)→q i≤b + ∑ l,p.d (y i) (β l)

def basal (q:I→ℝ) (β:F→Γ):Prop:=
  ∀ u, ∃β':F→Γ,p.asks y q u 0 β'∧p.count u β'≤ p.count u β

def hit (q:I→ℝ) (u:Γ) (price:ℝ) (F:Type) [Fintype F]:Prop:=
  ∃ (b:ℝ) (β:F→Γ),0≤ b∧p.asks y q u b β∧b+∑l,p.d u (β l)≤ price
theorem absorb {q:I→ℝ} {a:Γ} {price:ℝ} (h:p.hit y q a price F):
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
       ∑i,q i*v i≤ price:=by
  obtain ⟨v,vn,ve,ub,mass⟩:=p.root y a
  obtain ⟨b,β,bn,w,hr⟩:=h
  refine ⟨v,vn,ve,?_⟩
  calc
    _ ≤ ∑i,(b + ∑l,p.d (y i) (β l))*v i:=by
      apply Finset.sum_le_sum
      intro i _
      rcases (vn i).eq_or_lt with qi|qi
      · simp [←qi]
      have positive:0 < p.d a (y i):=by
        rw [p.sym,←ve]
        exact lt_of_lt_of_le (mul_pos (p.self _) qi) (Finset.single_le_sum
          (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (vn j))
          (Finset.mem_univ _))
      exact mul_le_mul_of_nonneg_right (w i positive) qi.le
    _≤b + ∑l,p.d a (β l):=by
      simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,←Finset.mul_sum]
      apply add_le_add (mul_le_of_le_one_right bn mass)
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro l _
      simpa only [run,p.sym (β l)] using ub (β l)
    _≤_:=hr
theorem absorbAt {q v:I→ℝ} {β:F→Γ}
    (h:p.basal y q β) (vn:∀i,0≤ v i) (ub:∀u,p.run y v u≤1)
    (u:Γ) (T:Finset I) (same:∀i∈T,0< p.d u (y i)):
    ∑i∈T,q i*v i≤ p.count u β:=by
  obtain ⟨β',w,le⟩:=h u
  calc
    _ ≤ ∑i∈T,(∑l,p.d (y i) (β' l))*v i:=by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (vn i)
      simpa only [zero_add] using w i (same i hi)
    _≤p.count u β':=by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro l _
      unfold near
      split
      · apply le_trans _ (ub (β' l))
        unfold run
        simp only [p.sym (β' l)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _=>mul_nonneg (p.nn _ _) (vn i))
      · rename_i hn
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro i hi
        have eq:p.d (y i) (β' l)=0:=by
          rw [p.sym]
          exact le_antisymm (le_of_not_gt (fun e=>hn (p.residue (same i hi) e))) (p.nn _ _)
        rw [eq,zero_mul]
    _≤_:=le

def around (T:Finset I) (a:Γ):ℝ:=if ∃i∈T,0< p.d (y i) a then 1 else 0
theorem absorbAny {q v:I→ℝ} {β:F→Γ}
    (h:p.basal y q β) (vn:∀i,0≤ v i) (ub:∀u,p.run y v u≤1)
    (T:Finset I): ∑i∈T,q i*v i≤∑l,p.around y T (β l):=by
  induction T using Finset.strongInductionOn with
  | _ T ih=>
  rcases T.eq_empty_or_nonempty with ht|⟨j,hj⟩
  · simp [ht,around]
  let R:I→ Prop:=fun i=>0< p.d (y j) (y i)
  let S:=T.filter (fun i=>¬R i)
  have ss:S ⊂ T:=by
    refine ⟨Finset.filter_subset _ _,fun hst=>?_⟩
    exact (Finset.mem_filter.mp (hst hj)).2 (p.self _)
  have hr:=p.absorbAt y h vn ub (y j) (T.filter R)
    (fun i hi=>(Finset.mem_filter.mp hi).2)
  rw [←Finset.sum_filter_add_sum_filter_not T R]
  apply le_trans (add_le_add hr (ih S ss))
  unfold count
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  unfold around near
  by_cases e:0< p.d (y j) (β l)
  · have no: ¬∃i∈S,0< p.d (y i) (β l):=by
      rintro ⟨i,hi,he⟩
      exact (Finset.mem_filter.mp hi).2 (p.residue e he)
    rw [if_neg no,if_pos e,if_pos (show ∃i∈T,0< p.d (y i) (β l) from ⟨j,hj,e⟩),add_zero]
  · rw [if_neg e,zero_add]
    split
    · rename_i ht
      obtain ⟨i,hi,lt⟩:=ht
      rw [if_pos (show ∃i∈T,0< p.d (y i) (β l) from ⟨i,ss.1 hi,lt⟩)]
    · split <;> norm_num

theorem absorbZero {q:I→ℝ} {β:F→Γ} (h:p.basal y q β):
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
       ∑i,q i*v i≤(Fintype.card F:ℝ):=by
  obtain ⟨v,vn,ve,ub⟩:=p.vertical y
  refine ⟨v,vn,ve,le_trans (p.absorbAny y h vn ub Finset.univ) ?_⟩
  suffices (∑l,p.around y Finset.univ (β l))≤∑_l:F,(1:ℝ) by simpa using this
  apply Finset.sum_le_sum
  intro i _
  unfold around
  split <;> norm_num

theorem project (q a:I→ℝ) (α:A→Γ) (u:ℝ) (price:A→ℝ) (un:0≤ u)
    (ae:∀i,a i=u+∑j,p.d (y i) (α j))
    (hf:∀j,p.hit y q (α j) (price j) F)
    (vert:0< u → ∃β:F→Γ,p.basal y q β):
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=a i) ∧
       ∑i,q i*v i≤ u*(Fintype.card F:ℝ) + ∑j,price j:=by
  obtain ⟨w,wn,we,wt⟩: ∃w:I→ℝ,(∀i,0≤ w i)∧(∀i,p.run y w (y i)=u) ∧
       ∑i,q i*w i≤ u*(Fintype.card F:ℝ):=by
    rcases un.eq_or_lt with ue|up
    · exact ⟨fun _=>0,by simp,by simp [run,←ue],by simp [←ue]⟩
    obtain ⟨β,hb⟩:=vert up
    obtain ⟨z,zn,ze,zt⟩:=p.absorbZero y hb
    refine ⟨fun i=>z i*u,fun i=>mul_nonneg (zn i) un,?_,?_⟩
    · intro i
      simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
        congrArg (·*u) (ze i)
    · simp only [←mul_assoc,←Finset.sum_mul]
      rw [mul_comm u]
      exact mul_le_mul_of_nonneg_right zt un
  choose z zn ze zt using fun j=>p.absorb y (hf j)
  refine ⟨fun i=>w i+∑j,z j i,
    fun i=>add_nonneg (wn i) (Finset.sum_nonneg (fun j _=>zn j i)),?_,?_⟩
  · intro i
    rw [ae,←we i]
    unfold run
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>ze j i
  · simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    apply add_le_add wt
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _=>zt j
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Paths
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open scoped Classical BigOperators

variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]

def Cover (D:I→ I→ℝ) (k:I→ℝ) (b:ℝ):Prop:=
  ∀ c:I→ℝ,0≤ b+2*(∑i,c i*k i)+∑i,c i*(∑j,D i j*c j)

theorem bill {D:I→ I→ℝ} {a k:I→ℝ} {b res:ℝ}
    (sym:∀i j,D i j=D j i)
    (v:I→ℝ) (a₀:∀i,potential D v i=a i)
    (lo:∑i,(2*a i+k i)*v i≤res) (cov:Cover D k b) (s:ℝ):
    2*s*(∑i,(4*a i+k i))≤8*res+b+s^2*(∑i,∑j,D i j):=by
  let c:I→ℝ:=fun i=>4*v i-s
  have act (i:I):(∑j,D i j*c j)=4*a i-s*(∑j,D i j):=by
    simp only [←a₀ i,potential,c,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have av:(∑i,v i*(∑j,D i j))=∑i,a i:=by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [←a₀]
    apply Finset.sum_congr rfl
    intro j _
    rw [sym i j,mul_comm]
  have e:(2*(∑i,c i*k i)+∑i,c i*(∑j,D i j*c j)) =
      8*(∑i,(2*a i+k i)*v i)+s^2*(∑i,∑j,D i j)-2*s*(∑i,(4*a i+k i))
        -4*s*((∑i,v i*(∑j,D i j))-(∑i,a i)):=by
    simp only [act,←Finset.sum_sub_distrib,Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c,←Finset.mul_sum]
    ring
  rw [av,sub_self,mul_zero,sub_zero] at e
  linarith [cov c]

theorem Paths.price (p:Paths Γ) (y:I→Γ) {k a:I→ℝ} {b res:ℝ}
    (α:A→Γ) (u:ℝ) (cost:A→ℝ) (un:0≤ u)
    (ae:∀i,a i=u+∑j,p.d (y i) (α j))
    (hf:∀j,p.hit y (fun i=>2*a i+k i) (α j) (cost j) F)
    (vert:0< u → ∃β:F→Γ,p.basal y (fun i=>2*a i+k i) β)
    (rc:u*(Fintype.card F:ℝ) + ∑j,cost j≤ res)
    (cov:Cover (fun i j=>p.d (y i) (y j)) k b)
    (s:ℝ):
    2*s*(∑i,(4*a i+k i))≤8*res+b+s^2*(∑i,∑j,p.d (y i) (y j)):=by
  obtain ⟨v,_,ve,le⟩:=p.project y _ a α u cost un ae hf vert
  exact bill (fun i j=>p.sym _ _) v ve (le.trans rc) cov s
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Paths
open scoped Classical BigOperators

variable {I A F Γ:Type} [Fintype I] [Fintype A] [Fintype F]
variable (p:Paths Γ) (y:I→Γ)

theorem absorbPlus {q:I→ℝ} {a:Γ} {price:ℝ} (h:p.hit y q a price F):
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=p.d (y i) a) ∧
       (∀s,p.run y v s≤ p.d s a) ∧ ∑i,q i*v i≤ price:=by
  obtain ⟨v,vn,ve,ub,mass⟩:=p.root y a
  obtain ⟨b,β,bn,w,hr⟩:=h
  refine ⟨v,vn,ve,ub,?_⟩
  calc
    _ ≤ ∑i,(b + ∑l,p.d (y i) (β l))*v i:=by
      apply Finset.sum_le_sum
      intro i _
      rcases (vn i).eq_or_lt with qi|qi
      · simp [←qi]
      have positive:0 < p.d a (y i):=by
        rw [p.sym,←ve]
        exact lt_of_lt_of_le (mul_pos (p.self _) qi) (Finset.single_le_sum
          (f:=fun j=>p.d (y i) (y j)*v j) (fun j _=>mul_nonneg (p.nn _ _) (vn j))
          (Finset.mem_univ _))
      exact mul_le_mul_of_nonneg_right (w i positive) qi.le
    _≤b + ∑l,p.d a (β l):=by
      simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,←Finset.mul_sum]
      apply add_le_add (mul_le_of_le_one_right bn mass)
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro l _
      simpa only [run,p.sym (β l)] using ub (β l)
    _≤_:=hr
theorem absorbZeroPlus {q:I→ℝ} {β:F→Γ} (h:p.basal y q β):
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=1) ∧
       (∀s,p.run y v s≤1) ∧ ∑i,q i*v i≤(Fintype.card F:ℝ):=by
  obtain ⟨v,vn,ve,ub⟩:=p.vertical y
  refine ⟨v,vn,ve,ub,le_trans (p.absorbAny y h vn ub Finset.univ) ?_⟩
  suffices (∑l,p.around y Finset.univ (β l))≤∑_l:F,(1:ℝ) by simpa using this
  apply Finset.sum_le_sum
  intro i _
  unfold around
  split <;> norm_num

theorem projectPlus (q a:I→ℝ) (α:A→Γ) (u:ℝ) (price:A→ℝ) (un:0≤ u)
    (ae:∀i,a i=u+∑j,p.d (y i) (α j))
    (hf:∀j,p.hit y q (α j) (price j) F)
    (vert:0< u → ∃β:F→Γ,p.basal y q β):
    ∃v:I→ℝ,(∀i,0≤ v i)∧(∀i,p.run y v (y i)=a i) ∧
       (∀s,p.run y v s≤ u+∑j,p.d s (α j)) ∧ ∑i,q i*v i≤ u*(Fintype.card F:ℝ) + ∑j,price j:=by
  obtain ⟨w,wn,we,wu,wt⟩: ∃w:I→ℝ,(∀i,0≤ w i)∧(∀i,p.run y w (y i)=u) ∧
       (∀s,p.run y w s≤ u) ∧ ∑i,q i*w i≤ u*(Fintype.card F:ℝ):=by
    rcases un.eq_or_lt with ue|up
    · exact ⟨fun _=>0,by simp,by simp [run,←ue],by simp [run,←ue],by simp [←ue]⟩
    obtain ⟨β,hb⟩:=vert up
    obtain ⟨z,zn,ze,zu,zt⟩:=p.absorbZeroPlus y hb
    refine ⟨fun i=>z i*u,fun i=>mul_nonneg (zn i) un,?_,?_,?_⟩
    · intro i
      simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
        congrArg (·*u) (ze i)
    · intro s
      simpa only [run,←mul_assoc,←Finset.sum_mul,one_mul] using
        mul_le_mul_of_nonneg_right (zu s) un
    · simp only [←mul_assoc,←Finset.sum_mul]
      rw [mul_comm u]
      exact mul_le_mul_of_nonneg_right zt un
  choose z zn ze zu zt using fun j=>p.absorbPlus y (hf j)
  refine ⟨fun i=>w i+∑j,z j i,
    fun i=>add_nonneg (wn i) (Finset.sum_nonneg (fun j _=>zn j i)),?_,?_,?_⟩
  · intro i
    rw [ae,←we i]
    unfold run
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _=>ze j i
  · intro s
    unfold run
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    apply add_le_add (wu s)
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _=>zu j s
  · simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    apply add_le_add wt
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _=>zt j
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push.Paths
end
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

omit [CharP K 2] in
private theorem peel {R δ A B:K[X]} {n:ℕ} (co:IsCoprime δ R) (dn:δ≠0)
    (eq:R^n*A+δ*B=0):
    ∃p,A=δ*p∧R^n*p+B=0:=by
  have d:δ∣R^n*A:=⟨-B,by linear_combination eq⟩
  obtain ⟨p,hp⟩:=(show IsCoprime δ (R^n) from co.pow_right).dvd_of_dvd_mul_left d
  refine ⟨p,hp,?_⟩
  apply mul_left_cancel₀ dn
  linear_combination eq - R^n*hp

omit [CharP K 2] in
private theorem dmul {A B:K[X]} {i j:ℕ} (a:A.natDegree≤ i) (b:B.natDegree≤ j):
    (A*B).natDegree≤ i+j:=natDegree_mul_le.trans (Nat.add_le_add a b)

omit [CharP K 2] in
private theorem degree_top {δ p A:K[X]} {t:ℕ}
    (dn:δ≠0) (dt:δ.natDegree≤ t)
    (a:A.natDegree≤ t) (e:A=δ*p):
    δ.natDegree+p.natDegree≤ t:=by
  by_cases pn:p=0
  · rw [pn,natDegree_zero,add_zero]
    exact dt
  rwa [←natDegree_mul dn pn,←e]

omit [CharP K 2] in
private theorem degree_step {δ R p q A:K[X]} {t w:ℕ}
    (dn:δ≠0) (dr:R.natDegree≤ w+δ.natDegree)
    (dp:δ.natDegree+p.natDegree≤ t)
    (a:A.natDegree≤ w+t) (e:A=R*p+δ*q):
    δ.natDegree+q.natDegree≤ w+t:=by
  apply degree_top (A:=A-R*p) dn (by omega) _ (by rw [e,add_sub_cancel_left])
  have d:=dmul dr (le_refl p.natDegree)
  exact (natDegree_sub_le _ _).trans (max_le a (by omega))

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
