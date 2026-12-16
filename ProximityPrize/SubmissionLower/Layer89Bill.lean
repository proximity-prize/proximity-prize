import ProximityPrize.SubmissionLower.Layer89Mass
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
abbrev Rate := ℕ × ℕ × ℕ
abbrev Scale := ℕ × ℕ × List Rate

def bill (m direct:ℕ) (c:ℕ) : List Rate → ℕ
  | [] => c*direct
  | (_,d,L)::tail => m*((c-d)*L) + bill m direct d tail

def Costed (m r direct N:ℕ) (T:Scale) : Prop :=
  T.1≤T.2.1*r ∧ bill m direct T.2.1 T.2.2 < m*T.1*(N+1)

instance (m r direct N:ℕ) (T:Scale):Decidable (Costed m r direct N T):=by
  unfold Costed
  infer_instance

abbrev Fees := Ideal Ambient → ℕ

private def vol (S:Finset (Ideal Ambient)) (μ w:Fees)
    (E d:ℕ) : ℕ:=∑I∈S,min E (d*w I)*μ I

private theorem recurse (μ w:Fees) (E c m D:ℕ) (l:List Rate)
    (sum:(∑ I∈S, w I*m*μ I)≤D)
    (adm:∀h∈l,E≤h.2.1*h.1 ∧ (∑ I∈S, if w I<h.1 then w I*μ I else 0)≤h.2.2) :
    m * vol S μ w E c ≤ bill m D c l:=by
  induction l generalizing c with
  | nil=>
    rw [bill]
    apply le_trans _ (Nat.mul_le_mul_left c sum)
    unfold vol
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun I hi=>?_
    apply le_trans (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ (min_le_right E (c*w I))))
    exact le_of_eq (by ring)
  | cons h l ih=>
    obtain ⟨q,d,L⟩:=h
    obtain ⟨ed,sl⟩:=adm (q,d,L) (List.mem_cons_self ..)
    change E≤d*q at ed
    have mem:=fun h hh=>adm h (List.mem_cons_of_mem _ hh)
    have step:vol S μ w E c ≤ (c-d)*L + vol S μ w E d:=by
      apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left (c-d) sl) _)
      unfold vol
      rw [mul_sum,←sum_add_distrib]
      refine sum_le_sum fun I hi=>?_
      dsimp only
      split
      · rw [←mul_assoc,←add_mul]
        apply Nat.mul_le_mul_right
        rw [Nat.sub_mul]
        omega
      · have : E≤d*w I:=ed.trans (Nat.mul_le_mul_left d (by omega))
        rw [mul_zero,zero_add,min_eq_left this]
        exact Nat.mul_le_mul_right _ (min_le_left ..)
    rw [bill]
    apply le_trans (Nat.mul_le_mul_left m step)
    rw [mul_add]
    exact Nat.add_le_add_left (ih d mem) _

theorem telescope (μ w:Fees) (m r N D:ℕ) (T:Scale) (lower:∀I∈S,r≤w I)
    (main:(∑ I∈S, w I*m*μ I)≤D)
    (side:∀h∈T.2.2,T.1≤h.2.1*h.1 ∧ (∑ I∈S, if w I<h.1 then w I*μ I else 0)≤h.2.2)
    (cheap:Costed m r D N T): (∑I∈S,μ I)≤N:=by
  have bd:=(recurse μ w T.1 T.2.1 m D T.2.2 main side).trans_lt cheap.2
  have exactV:vol S μ w T.1 T.2.1=T.1*∑I∈S,μ I:=by
    unfold vol
    rw [mul_sum]
    exact sum_congr rfl fun I hi=>by rw [min_eq_left (cheap.1.trans (Nat.mul_le_mul_left _ (lower I hi)))]
  rw [exactV,←mul_assoc] at bd
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left bd (Nat.zero_le _))

def Bound (S:Finset (Ideal Ambient)) (P:Jet) (t:Shape) (k:Fin 4) (q L:ℕ):Prop :=
  ∃ G:Jet,G∣P ∧ fee t k G≤L ∧ ∀ I∈S, ¬AllPaid S t k P I q → toJet G∈I
theorem priced (liv:Live S) (jt:t.J≤t.B) (nz:P≠0) (cap:RowCaps P s)
    (m r N:ℕ) (T:Scale) (sm:m<K1.p)
    (on:∀I∈S,orderOn I P m)
    (first:∀I∈S,AllPaid S t k P I r)
    (bounds:∀h∈T.2.2,T.1≤h.2.1*h.1 ∧ Bound S P t k h.1 h.2.2)
    (cheap:Costed m r (pairCap s t k) N T):mass S k ≤ N:=by
  let C:=insert r (T.2.2.map Prod.fst).toFinset
  let d (I:Ideal Ambient):=C.filter (AllPaid S t k P I)
  have ex (I:Ideal Ambient):∃ w:ℕ, I∈S→ r≤w ∧ AllPaid S t k P I w ∧
      ∀h∈T.2.2,w<h.1→¬AllPaid S t k P I h.1:=by
    by_cases hi:I∈S
    · have h:(d I).Nonempty:=⟨r,mem_filter.mpr ⟨mem_insert_self ..,first I hi⟩⟩
      refine ⟨(d I).max' h,fun _=>⟨le_max' _ _ (mem_filter.mpr ⟨mem_insert_self ..,first I hi⟩),
        (mem_filter.mp (max'_mem _ h)).2,?_⟩⟩
      intro v hv gt hv'
      exact gt.not_ge (le_max' _ _ (mem_filter.mpr
        ⟨mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)),hv'⟩))
    · exact ⟨0,fun h=>False.elim (hi h)⟩
  choose w hw using ex
  have pay:=fun I hi=>(hw I hi).2.1
  have main:=(aggregate liv jt nz w pay (fun _=>m) (fun _ _=>sm) on).trans (fee_le jt cap)
  have side (h:Rate) (hh:h∈T.2.2):
      T.1≤h.2.1*h.1∧(∑I∈S,if w I<h.1 then w I*sectionDegree I k else 0)≤h.2.2:=by
    obtain ⟨eq,G,dvd,fee',sub⟩:=bounds h hh
    have gn:=ne_zero_of_dvd_ne_zero nz dvd
    let a (I:Ideal Ambient):ℕ:=if w I<h.1 then 1 else 0
    have cut:∀ I∈S,orderOn I G (a I):=by
      intro I hi
      obtain ⟨act,du⟩:=liv I hi
      refine ⟨1,act.prime.one_notMem,Ideal.mem_sup_left ?_⟩
      rw [one_mul]
      unfold a
      split
      next small=>rw [pow_one];exact sub I hi ((hw I hi).2.2 h hh small)
      next=>simp
    have ag:=aggregate liv jt gn w
      (k:=k) (fun I hi f ir d on'=>pay I hi f ir (d.trans dvd) on') a
      (fun I _=>by unfold a;split <;>decide) cut
    refine ⟨eq,le_trans (le_of_eq ?_) (ag.trans fee')⟩
    refine sum_congr rfl fun I _=>?_
    simp only [a]
    split <;>simp
  exact telescope (fun I=>sectionDegree I k) w m r N _ T (fun I hi=>(hw I hi).1) main side cheap

end Layer89
end
