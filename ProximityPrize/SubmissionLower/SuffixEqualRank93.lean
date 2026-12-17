/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Fibre87
import ProximityPrize.SubmissionLower.Basis91
import ProximityPrize.SubmissionLower.Layer89Data

/-!
A common-order rank invoice. Adapted by Codex GPT-6 from the private
SuffixRankAggregate93 argument at 00d8dd2d and gunjoh001's section
and factor lemmas at 8991a39f-a753-47cb-aeb3-6ecbe7f1583e (Apache-2.0).
The paying row and the avoiding family can have different degree caps.
A factor common to all avoiding rows needs only the joint degree
inequality on its seed degree and one other degree.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixEqualRank93
noncomputable section
open Polynomial Finset
open K1 (p)
open K1_14 (Jet Shape Seeds Equation seedHasse)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual mass orderOn sectionDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open P1_7_4_1 (caps_iff own_caps ownShape own_J_le_B hasse_power irreducible_cut)
open Lower6960.DifferentialContact (Native)
open _root_.Band78A1.Early80 (System)
open scoped Classical Polynomial

/-- Including the zeros, any box with this upper corner is paid. -/
theorem corner {d x D xx a b : ℕ} (hd : d ≤ D) (hx : x ≤ xx)
    (fit : 2*D*xx ≤ a*D + b*xx) : 2*d*x ≤ a*d + b*x := by
  by_cases dz : d = 0
  · simp [dz]
  by_cases xz : x = 0
  · simp [xz]
  have pos : 0 < D*xx := Nat.mul_pos (lt_of_lt_of_le (Nat.pos_of_ne_zero dz) hd)
    (lt_of_lt_of_le (Nat.pos_of_ne_zero xz) hx)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    D*xx * (2*d*x) = (2*D*xx)*(d*x) := by ring
    _ ≤ (a*D+b*xx)*(d*x) := Nat.mul_le_mul_right _ fit
    _ = (a*D*d)*x + (b*xx*x)*d := by ring
    _ ≤ (a*D*d)*xx + (b*xx*x)*D :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hd)
    _ = D*xx * (a*d+b*x) := by ring

/-- Sufficient degree test for common factors. -/
def Paid (v t : Shape) (f : Jet) : Prop :=
  2 * seedDegree f * f.natDegree ≤ (t.J-v.J)*seedDegree f + (t.U-v.U)*f.natDegree ∧
  2 * seedDegree f * jetDegree f ≤ (t.B-v.B)*seedDegree f + (t.U-v.U)*jetDegree f

private theorem combine_cost {a b u w d x : ℕ} (hab : a ≤ b) (huw : u ≤ w)
    (ok : 2*d*x ≤ (b-a)*d + (w-u)*x) :
    d*a + u*x + (d*x+d*x) ≤ d*b + w*x := by
  have h := Nat.add_le_add_left ok (d*a + u*x)
  rw [Nat.sub_mul, Nat.sub_mul] at h
  have h₁ := Nat.mul_le_mul_right d hab
  have h₂ := Nat.mul_le_mul_right x huw
  rw [Nat.mul_comm d a,Nat.mul_comm d b]
  rw [Nat.mul_comm d a, mul_assoc, two_mul] at h
  omega

private theorem common_cost {v t : Shape} {f : Jet} (jb : v.J ≤ t.J)
    (bb : v.B ≤ t.B) (ub : v.U ≤ t.U) (ok : Paid v t f)
    {k : Fin 4} (axis : k = 1 ∨ k = 2) :
    pairCap (ownShape f) v k + pairCap (ownShape f) (ownShape f) k ≤ Layer89.fee t k f := by
  rcases axis with rfl | rfl
  · exact combine_cost jb ub ok.1
  · exact combine_cost bb ub ok.2

private def bill (S : Finset (Ideal Ambient)) (k : Fin 4) (n : Ideal Ambient → ℕ) : ℕ :=
  ∑ J ∈ S, n J * sectionDegree J k

private theorem native_order {J : Ideal Ambient} (act : Active J) {G : Jet} {s : Shape}
    (cap : RowCaps G s) (small : s.U < p) {n : ℕ} (pos : 0 < n) (few : n ≤ p)
    (on : Native J n G) : orderOn J G n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact Rank80.order_all act cap small (Nat.lt_of_succ_le few) on

private theorem pair_bill {S : Finset (Ideal Ambient)} {f Q : Jet} {s t : Shape} {k : Fin 4}
    (live : ∀ J ∈ S, Active J ∧ ¬ dual J) (ir : Irreducible f) (avoids : ¬ f ∣ Q)
    (sf : RowCaps f s) (sq : RowCaps Q t) (js : s.J ≤ s.B) (jt : t.J ≤ t.B)
    (cs : s.U < p) (ct : t.U < p) (n : Ideal Ambient → ℕ)
    (contacts : ∀ J ∈ S, 0 < n J ∧ n J ≤ p ∧ Native J (n J) f ∧ Native J (n J) Q) :
    bill S k n ≤ pairCap s t k := by
  apply Layer89.sections S k n
    (K1_14_2_2R.toJet_relPrime_of_properPair (irreducible_cut ir avoids)) js jt sf sq
    (fun J hJ => (contacts J hJ).1)
  intro J hJ
  obtain ⟨act,du⟩ := live J hJ
  obtain ⟨pos,few,hf,hq⟩ := contacts J hJ
  refine ⟨act,fun _ => ?_⟩
  simpa only [if_neg du] using K1_14_2_2_4_4.proof f Q J act (n J) pos
    (native_order act sf cs pos few hf) (native_order act sq ct pos few hq)

private theorem bill_filter (S : Finset (Ideal Ambient)) (k : Fin 4)
    (n : Ideal Ambient → ℕ) : bill (S.filter (fun J => 0 < n J)) k n = bill S k n := by
  unfold bill
  rw [sum_filter]
  exact sum_congr rfl fun J _ => by by_cases pos : 0 < n J <;> simp [pos, Nat.eq_zero_of_not_pos]

variable {s v t : Shape} {S : Finset (Ideal Ambient)} {q : ℕ} {rows : Jet → Prop}

/-- The tests supplied by the physical bank and the opening system. -/
structure Data (S : Finset (Ideal Ambient)) (q : ℕ) (s v t : Shape) (rows : Jet → Prop) : Prop where
  live : ∀ J ∈ S, Active J ∧ ¬ dual J
  system : System S v
  tests : ∀ Q, rows Q → ∀ J ∈ S, Native J q Q
  rc : ∀ Q, rows Q → RowCaps Q t
  order : q ≤ p
  size : s.U < p
  small : t.U < p
  earlyJ : v.J ≤ v.B
  testJ : t.J ≤ t.B
  jb : v.J ≤ t.J
  bb : v.B ≤ t.B
  ub : v.U ≤ t.U
  common : ∀ f : Jet, Irreducible f → UsesSeed f → 0 < jetDegree f → RowCaps f s →
    (∀ Q, rows Q → f ∣ Q) → Paid v t f

private theorem leaf (h : Data S q s v t rows) {f : Jet}
    (ir : Irreducible f) (cap : RowCaps f s)
    (seed : ∀ J ∈ S, toJet f ∈ J → UsesSeed f)
    (k : Fin 4) (axis : k = 1 ∨ k = 2) (n : Ideal Ambient → ℕ)
    (order : ∀ J ∈ S, n J ≤ q ∧ Native J (n J) f) :
    bill S k n ≤ Layer89.fee t k f := by
  have live := h.live
  have system := h.system
  have qp := h.order
  let T := S.filter (fun J => 0 < n J)
  have sub : T ⊆ S := filter_subset _ _
  have ord (J : Ideal Ambient) (hJ : J ∈ T) : 0 < n J ∧ n J ≤ q ∧ Native J (n J) f :=
    ⟨(mem_filter.mp hJ).2,order J (sub hJ)⟩
  have billT : bill T k n = bill S k n := bill_filter S k n
  by_cases present : T.Nonempty
  swap
  · rw [← billT, not_nonempty_iff_eq_empty.mp present]
    simp [bill]
  obtain ⟨J,hJ⟩ := present
  have member : toJet f ∈ J := (ord J hJ).2.2 [] (by simpa using (ord J hJ).1)
  have uses := seed J (sub hJ) member
  have jet := Layer89.ordinary_pos (live J (sub hJ)).1 ir member
  have small : (ownShape f).U < p := ((caps_iff ..).mp cap 2).trans_lt h.size
  have fs := own_caps f
  have fj := own_J_le_B ir.ne_zero
  by_cases common : ∀ Q, rows Q → f ∣ Q
  swap
  · push Not at common
    obtain ⟨Q,row,avoids⟩ := common
    rw [← billT]
    exact pair_bill (fun K hK => live K (sub hK)) ir avoids fs (h.rc Q row) fj h.testJ small
      h.small n (k := k) (S := T) (by
        intro K hK
        obtain ⟨pos,few,on⟩ := ord K hK
        exact ⟨pos,few.trans qp,on,fun w hw => h.tests Q row K (sub hK) w (hw.trans_le few)⟩)
  have paid := h.common f ir uses jet cap common
  obtain ⟨Q,qcap,qon,qa⟩ := system.avoids f ir
  have first := pair_bill (fun K hK => live K (sub hK)) ir qa fs qcap fj
    h.earlyJ small (h.ub.trans_lt h.small) (fun _ => 1) (k := k) (S := T) (by
      intro K hK
      exact ⟨by decide,by decide,
        fun w hw => (ord K hK).2.2 w (hw.trans_le (ord K hK).1),
        fun w hw => by
          have nil : w = [] := List.length_eq_zero_iff.mp (by omega)
          subst w
          exact qon K (sub hK)⟩)
  obtain ⟨i,a,ha,avoid⟩ : ∃ i a, a ≤ 1 ∧ ¬ f ∣ seedHasse i a f := by
    by_contra! no
    have d := hasse_power ir uses ir.ne_zero fs small no
    rw [pow_succ',pow_one] at d
    have hd : f*f ∣ f*1 := by simpa using d
    exact ir.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left ir.ne_zero).mp hd))
  let d (K : Ideal Ambient) := n K - 1
  let U := T.filter (fun K => 0 < d K)
  have subU : U ⊆ T := filter_subset _ _
  have second := pair_bill (fun K hK => live K (sub (subU hK))) ir avoid fs
    (P1_7_4_1_2.proof _ _ fs i a) fj fj small small d (k := k) (S := U) (by
      intro K hK
      have dp := (mem_filter.mp hK).2
      obtain ⟨pos,few,on⟩ := ord K (subU hK)
      have sum : n K - 1 + 1 = n K := Nat.sub_add_cancel pos
      have weakened := Cheap80.lowered (live K (sub (subU hK))).1
        (r := n K - 1) (by omega)
        (sum.symm ▸ on) i a (by unfold d at dp; omega)
      exact ⟨dp,by unfold d; omega,fun w hw => on w (by unfold d at hw; omega),
        fun w hw => weakened w (by unfold d at hw; omega)⟩)
  have combine : bill T k n = bill T k (fun _ => 1) + bill U k d := by
    rw [bill_filter T k d]
    unfold bill
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro K hK
    rw [← Nat.add_mul,show 1 + d K = n K by have := (ord K hK).1; unfold d; omega]
  rw [← billT,combine]
  exact (Nat.add_le_add first second).trans (common_cost h.jb h.bb h.ub paid axis)

/-- Full contact on the raw row and on the avoiding family gives the
undiscounted order q on the entire nondual batch. -/
theorem batch (h : Data S q s v t rows) {P : Jet}
    (nz : P ≠ 0) (cap : RowCaps P s)
    (seed : ∀ f : Jet, Irreducible f → f ∣ P → ∀ J ∈ S, toJet f ∈ J → UsesSeed f)
    (contact : ∀ J ∈ S, Native J q P) (k : Fin 4) (axis : k = 1 ∨ k = 2) :
    q * mass S k ≤ pairCap s t k := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  have live := h.live
  have claim (Q : Jet) (dv : Q ∣ P)
      (m : Ideal Ambient → ℕ) (on : ∀ J ∈ S, m J ≤ q ∧ Native J (m J) Q) :
      bill S k m ≤ Layer89.fee t k Q := by
    induction Q using UniqueFactorizationMonoid.induction_on_prime generalizing m with
    | h₁ => exact False.elim (nz (zero_dvd_iff.mp dv))
    | h₂ Q unit =>
      have zero : bill S k m = 0 := by
        apply sum_eq_zero
        intro J hJ
        by_cases pos : 0 < m J
        · have member : toJet Q ∈ J := (on J hJ).2 [] (by simpa using pos)
          exact False.elim ((live J hJ).1.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ member (unit.map toJet)))
        · simp [Nat.eq_zero_of_not_pos pos]
      simp [zero]
    | h₃ Q f qn prime ih =>
      have qc := divisor_caps nz cap dv
      have split (J : Ideal Ambient) : ∃ a b, J ∈ S →
          a+b=m J ∧ Native J a f ∧ Native J b Q := by
        by_cases hJ : J ∈ S
        · obtain ⟨a,b,eq,fa,qb⟩ := Rank87.distribute_le (live J hJ).1 (live J hJ).2
            qc h.size ((on J hJ).1.trans h.order) (on J hJ).2
          exact ⟨a,b,fun _ => ⟨eq,fa,qb⟩⟩
        · exact ⟨0,0,fun mJ => False.elim (hJ mJ)⟩
      choose a b eq using split
      have fd := (dvd_mul_right f Q).trans dv
      have fpay := leaf h prime.irreducible
        (divisor_caps nz cap fd) (seed f prime.irreducible fd) k axis a
        (fun J hJ => ⟨by have := (on J hJ).1; have := (eq J hJ).1; omega,(eq J hJ).2.1⟩)
      have qpay := ih ((dvd_mul_left Q f).trans dv) b
        (fun J hJ => ⟨by have := (on J hJ).1; have := (eq J hJ).1; omega,(eq J hJ).2.2⟩)
      have total : bill S k m = bill S k a + bill S k b := by
        unfold bill
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun J hJ => by rw [← (eq J hJ).1, add_mul])
      rw [total,Layer89.fee_add h.testJ prime.ne_zero qn]
      exact Nat.add_le_add fpay qpay
  have pay := (claim P (dvd_refl P) (fun _ => q) (fun J hJ => ⟨le_rfl,contact J hJ⟩)).trans
    (Layer89.fee_le h.testJ cap)
  simpa only [bill,mass,← mul_sum] using pay

#print axioms corner
#print axioms batch

end
end Koala6978.Band78A1.SuffixEqualRank93
