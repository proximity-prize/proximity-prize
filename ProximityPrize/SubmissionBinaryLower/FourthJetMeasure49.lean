import ProximityPrize.SubmissionBinaryLower.FourthFactors49
import ProximityPrize.SubmissionBinaryLower.FourthJetMass49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Measure
variable (m:Measure L)
def low (m:Measure L) (x:Ext L) (r:ℝ):Prop := x=0 ∨ r≤ m.val x

lemma injective : Function.Injective (emb L) :=
  (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
    (IsFractionRing.injective L[X] (FractionRing L[X]))

theorem low_poly {p:L[X]} {j:ℕ} (d:cut p j) : m.low (emb L p) j:=by
  by_cases z:p=0
  · exact Or.inl (by rw [z,map_zero])
  right
  rw [m.pol z]
  exact_mod_cast (cut_ord z).mp d


variable {m:Measure L} {x y:Ext L} {a b:ℝ}
lemma low.weaken (h:m.low x a) (le:b≤ a):m.low x b:=h.imp_right (le.trans ·)
lemma low.plus (h:m.low x a) (k:m.low y a):m.low (x+y) a:=m.add h k
lemma low.mul (h:m.low x a) (k:m.low y b):m.low (x*y) (a+b):=by
  by_cases u:x=0
  · exact Or.inl (by simp[u])
  by_cases v:y=0
  · exact Or.inl (by simp[v])
  right; rw [m.prod u v];exact add_le_add (h.resolve_left u) (k.resolve_left v)
lemma low.pow (h:m.low x a) (j:ℕ):m.low (x^j) (j*a):=by
  induction j with
  | zero=>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    simpa using m.low_poly (p:=1) (j:=0) (by simp [cut])
  | succ j ih=>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h
lemma low.bound (h:m.low x a) (n:x≠0) : a≤ m.val x:=h.resolve_left n

variable (m:Measure L)
def dist (m:Measure L) (p:L[X]) (θ:Ext L):ℝ:=max 0 (m.val (emb L p+θ))
theorem dist_nn (p:L[X]) (θ:Ext L) : 0≤ m.dist p θ:=le_max_left _ _
theorem dist_symm {p q:L[X]} {j:ℕ} (d:cut (p+q) j)
    (θ:Ext L) (n:emb L p+θ≠0) :
    min (j:ℝ) (m.dist q θ)≤ m.dist p θ:=by
  by_cases z:m.val (emb L q+θ)≤0
  · simp only [dist,max_eq_left z]
    exact (min_le_right _ _).trans (le_max_left _ _)
  have h:m.low (emb L q+θ) (m.dist q θ):=Or.inr (max_le (by linarith) le_rfl)
  have l:=((m.low_poly d).weaken (min_le_left _ _)).plus (h.weaken (min_le_right (j:ℝ) _))
  rw [map_add,add_assoc,←add_assoc (emb L q),CharTwo.add_self_eq_zero,zero_add] at l
  exact (l.bound n).trans (le_max_right _ _)

lemma dist_share {p q:L[X]} {j:ℕ} {θ:Ext L}
    (a:(j:ℝ)< m.dist p θ) (b:(j:ℝ)< m.dist q θ):cut (p+q) (j+1):=by
  let t:=min (m.dist p θ) (m.dist q θ)
  have t0:(j:ℝ)< t:=lt_min a b
  have P:m.low (emb L p+θ) t:=by
    have v:= (lt_max_iff.mp a).resolve_left (by exact not_lt.mpr (by positivity))
    right; exact (min_le_left _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
  have Q:m.low (emb L q+θ) t:=by
    have v:= (lt_max_iff.mp b).resolve_left (by exact not_lt.mpr (by positivity))
    right; exact (min_le_right _ _).trans (max_le (by exact le_trans (by positivity) v.le) le_rfl)
  have w:=P.plus Q
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,←map_add] at w
  by_cases z:p+q=0
  · exact z ▸ dvd_zero _
  have h:=t0.trans_le (w.bound (fun h=>z (injective (by rwa [map_zero]))))
  rw [m.pol z] at h
  exact (cut_ord z).mpr (Nat.succ_le_of_lt (by exact_mod_cast h))

theorem test {c:L} (cn:c≠0) (j:ℕ) :
    m.val (emb L (C c*X^j))=j:=by
  have n:C c≠(0:L[X]) := C_ne_zero.mpr cn
  rw [m.pol (mul_ne_zero n (pow_ne_zero _ X_ne_zero))]
  conv_lhs => rw [←sub_zero (X:L[X]),←C_0]
  simp only [rootMultiplicity_mul_X_sub_C_pow n,rootMultiplicity_C,zero_add,add_zero]

theorem avoid [Infinite L] (p:L[X]) (j:ℕ) (H:BiPoly L) (hn:H≠0) (θ:Fin 4→ Ext L):
    ∃q:L[X], cut (p+q) j ∧ H.eval q≠0 ∧ ∀i,m.dist q (θ i)≤ j:=by
  let u:=fun c:L=>p+C c*X^j
  have inj:Function.Injective u:=by
    intro a b h
    exact C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) (add_left_cancel h))
  let W:=fun i:Fin 4=>{a:L| (j:ℝ)< m.dist (u a) (θ i)}
  have sub (i:Fin 4):(W i).Subsingleton:=by
    intro a ha b hb
    have d:=m.dist_share (p:=u a) (q:=u b) (j:=j) (θ:=θ i) ha hb
    by_contra v
    have h:a+b≠0:=by rwa [←CharTwo.sub_eq_add,sub_ne_zero]
    have n:C (a+b)*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr h) (pow_ne_zero _ X_ne_zero)
    unfold u at d
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←add_mul,←map_add] at d
    have low:=(m.low_poly d).bound (fun z=>n (injective (by rwa [map_zero])))
    rw [m.test h j,Nat.cast_succ] at low
    linarith
  have bad:= (Set.finite_iUnion (fun i=>(sub i).finite)).union
    ((finite_setOfPred_isRoot hn).preimage inj.injOn)
  obtain ⟨a,ok⟩:=bad.exists_notMem
  refine ⟨u a,?_,fun h=>ok (Or.inr h),fun i=>le_of_not_gt (fun h=>ok (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))⟩
  unfold u; rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add];exact dvd_mul_left _ _
end Measure
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
