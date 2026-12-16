import ProximityPrize.SubmissionLower.Fibre87
import ProximityPrize.SubmissionLower.Trace6990
import ProximityPrize.SubmissionLower.WideGate6990
import ProximityPrize.SubmissionLower.Layer89Data
import ProximityPrize.SubmissionLower.Basis91

/-!
One rank bill for the nondual early batch at agreement 179526.
The factor and section arguments are adapted from gunjoh001's Apache-2.0
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The aggregate contact
argument and the reserve-eight probes are described in math_6_rank.md.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.RankAggregate6990
noncomputable section

open Polynomial Finset
open K1 (I p)
open K1_14 (L Jet Shape Seeds Equation seedHasse)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual mass orderOn sectionDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree seedDegree_le)
open P1_7_4_1 (caps_iff own_caps ownShape own_J_le_B hasse_power irreducible_cut)
open Layer89 (band Force)
open Lower6960.DifferentialContact (Native)
open Lower6960.HelperSource (WidthGuard cutoffCount)
open Gate6990 (Check90 cover90 request90)
open Research6969.PhysicalWindow (Cover)
open WideGate6990 (rankBank rankGood)
open _root_.Band78A1.Early80 (System)
open scoped Classical Polynomial

abbrev rankShape : Shape := rankBank.shape
abbrev earlyShape : Shape := ⟨185,257,57,3044⟩

abbrev Rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L) :=
  band Crt word rankShape (cutoffCount rankShape 179526 h 8) 2602

theorem row_caps {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {Q : Jet} (row : Rows Crt word Q) : RowCaps Q rankShape :=
  K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word _ _ _ row)

private theorem rank_width : WidthGuard rankBank 179526 2390 8 := by
  unfold WidthGuard
  decide +kernel

private theorem certJet :
    Cover (Check90 (request90 rankBank 8 117 0 1) 2602 2602)
      2619 2390 [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619] := cover90 (by decide +kernel)
private theorem certSlope :
    Cover (Check90 (request90 rankBank 8 28 28 1) 2602 2602)
      2619 2390 [2390,2391,2392,2393,2396,2408,2450,2472,2570,2619] := cover90 (by decide +kernel)
private theorem certSeed :
    Cover (Check90 (request90 rankBank 8 1 0 926) 2602 2602)
      2619 2390 [2390,2391,2392,2393,2396,2408,2409,2450,2473,2570,2619] := cover90 (by decide +kernel)

theorem factor_cap2390 {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) {f : Jet}
    (ir : Irreducible f) (seed : UsesSeed f) (jet : 0 < jetDegree f)
    (all : ∀ Q, Rows Crt word Q → f ∣ Q) :
    jetDegree f ≤ 116 ∧ f.natDegree ≤ 27 ∧ seedDegree f ≤ 925 := by
  have force := Layer89.forced (by omega : 0 < h)
    (by decide : rankShape.U < p) ir seed all
  have sd : 0 < seedDegree f := by
    obtain ⟨i,j,pos⟩ := seed
    exact pos.trans_le ((seedDegree_le ..).mp le_rfl i j)
  have jd : f.natDegree ≤ jetDegree f := own_J_le_B ir.ne_zero
  refine ⟨?_,?_,?_⟩
  · by_contra! big
    exact Retain6990.excludeRectangle certJet rankGood le_rfl (by decide) le_rfl
      (by decide) (by decide) rank_width (by decide) (by decide) (by decide)
      lo hi (by omega) Crt word ir.ne_zero force ⟨by change 117 ≤ jetDegree f; omega, Nat.zero_le _,sd⟩
  · by_contra! big
    exact Retain6990.excludeRectangle certSlope rankGood le_rfl (by decide) le_rfl
      (by decide) (by decide) rank_width (by decide) (by decide) (by decide)
      lo hi (by omega) Crt word ir.ne_zero force ⟨by change 28 ≤ jetDegree f; omega, by change 28 ≤ f.natDegree; omega,sd⟩
  · by_contra! big
    exact Retain6990.excludeRectangle certSeed rankGood le_rfl (by decide) le_rfl
      (by decide) (by decide) rank_width (by decide) (by decide) (by decide)
      lo hi (by omega) Crt word ir.ne_zero force ⟨jet,Nat.zero_le _,by change 926 ≤ seedDegree f; omega⟩

private def bill (S : Finset (Ideal Ambient)) (k : Fin 4) (n : Ideal Ambient → ℕ) : ℕ :=
  ∑ J ∈ S, n J * sectionDegree J k

private theorem native_order {J : Ideal Ambient} (act : Active J) {G : Jet} {s : Shape}
    (cap : RowCaps G s) (small : s.U < p) {n : ℕ} (pos : 0 < n) (few : n ≤ 10)
    (on : Native J n G) : orderOn J G n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact Rank80.order_all act cap small (by change r < 2130706433; omega) on

private theorem pair_bill {S : Finset (Ideal Ambient)} {f Q : Jet} {s t : Shape} {k : Fin 4}
    (live : ∀ J ∈ S, Active J ∧ ¬ dual J) (ir : Irreducible f) (avoids : ¬ f ∣ Q)
    (sf : RowCaps f s) (sq : RowCaps Q t) (js : s.J ≤ s.B) (jt : t.J ≤ t.B)
    (cs : s.U < p) (ct : t.U < p) (n : Ideal Ambient → ℕ)
    (contacts : ∀ J ∈ S, 0 < n J ∧ n J ≤ 10 ∧ Native J (n J) f ∧ Native J (n J) Q) :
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

private theorem leaf {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) {S : Finset (Ideal Ambient)}
    (live : ∀ J ∈ S, Active J ∧ ¬ dual J) (system : System S earlyShape)
    (tests : ∀ Q, Rows Crt word Q → ∀ J ∈ S, Native J 9 Q)
    {f : Jet} (ir : Irreducible f) (cap : RowCaps f rankShape)
    (seed : ∀ J ∈ S, toJet f ∈ J → UsesSeed f)
    (k : Fin 4) (axis : k = 1 ∨ k = 2) (n : Ideal Ambient → ℕ)
    (order : ∀ J ∈ S, n J ≤ 10 ∧ Native J (n J) f) :
    9 * bill S k n ≤ 10 * Layer89.fee rankShape k f := by
  let T := S.filter (fun J => 0 < n J)
  have sub : T ⊆ S := filter_subset _ _
  have ord (J : Ideal Ambient) (hJ : J ∈ T) : 0 < n J ∧ n J ≤ 10 ∧ Native J (n J) f :=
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
  have small : (ownShape f).U < p := ((caps_iff ..).mp cap 2).trans_lt (by decide)
  have fs := own_caps f
  have fj := own_J_le_B ir.ne_zero
  by_cases common : ∀ Q, Rows Crt word Q → f ∣ Q
  swap
  · push Not at common
    obtain ⟨Q,row,avoids⟩ := common
    let a (J : Ideal Ambient) := min (n J) 9
    have cost := pair_bill (fun K hK => live K (sub hK)) ir avoids fs
      (row_caps Crt word row) fj (by decide) small (by decide) a (k := k) (S := T) (by
        intro K hK
        obtain ⟨pos,few,on⟩ := ord K hK
        exact ⟨by unfold a; omega, by unfold a; omega,
          fun w hw => on w (hw.trans_le (min_le_left ..)),
          fun w hw => tests Q row K (sub hK) w (hw.trans_le (min_le_right ..))⟩)
    rw [← billT]
    refine le_trans ?_ (Nat.mul_le_mul_left 10 cost)
    unfold bill
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro K hK
    have hm : 9 * n K ≤ 10 * a K := by have := (ord K hK).2.1; unfold a; omega
    simpa only [mul_assoc] using Nat.mul_le_mul_right (sectionDegree K k) hm
  obtain ⟨jetCap,slopeCap,seedCap⟩ := factor_cap2390 lo hi Crt word ir uses jet common
  obtain ⟨Q,qcap,qon,qa⟩ := system.avoids f ir
  have first := pair_bill (fun K hK => live K (sub hK)) ir qa fs qcap fj
    (by decide) small (by decide) (fun _ => 1) (k := k) (S := T) (by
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
        (r := n K - 1) (by change n K - 1 < 2130706433; omega)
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
  refine le_trans (Nat.mul_le_mul_left 9 (Nat.add_le_add first second)) ?_
  rcases axis with rfl | rfl
  · change 9 * (seedDegree f * 57 + 3044 * f.natDegree +
      (seedDegree f * f.natDegree + seedDegree f * f.natDegree)) ≤
      10 * (seedDegree f * 84 + 3691 * f.natDegree)
    have h := Nat.mul_le_mul_left (seedDegree f) slopeCap
    have j := Nat.mul_le_mul_right (f.natDegree) seedCap
    have h₁ := Nat.mul_le_mul_left 12 h
    have h₂ := Nat.mul_le_mul_left 6 j
    omega
  · change 9 * (seedDegree f * 257 + 3044 * jetDegree f +
      (seedDegree f * jetDegree f + seedDegree f * jetDegree f)) ≤
      10 * (seedDegree f * 376 + 3691 * jetDegree f)
    have h := Nat.mul_le_mul_left (seedDegree f) jetCap
    have j := Nat.mul_le_mul_right (jetDegree f) seedCap
    have h₁ := Nat.mul_le_mul_left 12 h
    have h₂ := Nat.mul_le_mul_left 6 j
    omega

/-- The bound applies to the entire filtered batch, under all reserve-eight
test rows and the shared early system of cutters. -/
theorem batch2390 {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) {S : Finset (Ideal Ambient)} {P : Jet}
    (live : ∀ J ∈ S, Active J ∧ ¬ dual J) (system : System S earlyShape)
    (tests : ∀ Q, Rows Crt word Q → ∀ J ∈ S, Native J 9 Q)
    (nz : P ≠ 0) (cap : RowCaps P rankShape)
    (seed : ∀ f : Jet, Irreducible f → f ∣ P → ∀ J ∈ S, toJet f ∈ J → UsesSeed f)
    (contact : ∀ J ∈ S, Native J 10 P) :
    mass S 1 ≤ 68898 ∧ mass S 2 ≤ 308403 := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  have claim (k : Fin 4) (axis : k = 1 ∨ k = 2) (Q : Jet) (dv : Q ∣ P)
      (m : Ideal Ambient → ℕ) (on : ∀ J ∈ S, m J ≤ 10 ∧ Native J (m J) Q) :
      9 * bill S k m ≤ 10 * Layer89.fee rankShape k Q := by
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
        · obtain ⟨a,b,eq,fa,qb⟩ := Rank87.distribute (live J hJ).1 (live J hJ).2
            qc (by decide) (on J hJ).1 (on J hJ).2
          exact ⟨a,b,fun _ => ⟨eq,fa,qb⟩⟩
        · exact ⟨0,0,fun mJ => False.elim (hJ mJ)⟩
      choose a b eq using split
      have fd := (dvd_mul_right f Q).trans dv
      have fpay := leaf lo hi Crt word live system tests prime.irreducible
        (divisor_caps nz cap fd) (seed f prime.irreducible fd) k axis a
        (fun J hJ => ⟨by have := (on J hJ).1; have := (eq J hJ).1; omega,(eq J hJ).2.1⟩)
      have qpay := ih ((dvd_mul_left Q f).trans dv) b
        (fun J hJ => ⟨by have := (on J hJ).1; have := (eq J hJ).1; omega,(eq J hJ).2.2⟩)
      have total : bill S k m = bill S k a + bill S k b := by
        unfold bill
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun J hJ => by rw [← (eq J hJ).1, add_mul])
      rw [total,Layer89.fee_add (by decide : rankShape.J ≤ rankShape.B) prime.ne_zero qn,
        Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add fpay qpay
  have price (k : Fin 4) (axis : k = 1 ∨ k = 2) :
      90 * mass S k ≤ 10 * pairCap rankShape rankShape k := by
    have pay := (claim k axis P (dvd_refl P) (fun _ => 10) (fun J hJ => ⟨le_rfl,contact J hJ⟩)).trans
      (Nat.mul_le_mul_left 10 (Layer89.fee_le (by decide : rankShape.J ≤ rankShape.B) cap))
    simpa only [bill,mass,← mul_sum,← mul_assoc,show (9:ℕ)*10=90 by decide] using pay
  have first := price 1 (Or.inl rfl)
  have second := price 2 (Or.inr rfl)
  change 90 * mass S 1 ≤ 6200880 at first
  change 90 * mass S 2 ≤ 27756320 at second
  omega

theorem batch {h : ℕ} (lo : 2391 ≤ h) (hi : h ≤ 2619) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) {S : Finset (Ideal Ambient)} {P : Jet}
    (live : ∀ J ∈ S, Active J ∧ ¬ dual J) (system : System S earlyShape)
    (tests : ∀ Q, Rows Crt word Q → ∀ J ∈ S, Native J 9 Q)
    (nz : P ≠ 0) (cap : RowCaps P rankShape)
    (seed : ∀ f : Jet, Irreducible f → f ∣ P → ∀ J ∈ S, toJet f ∈ J → UsesSeed f)
    (contact : ∀ J ∈ S, Native J 10 P) :
    mass S 1 ≤ 68898 ∧ mass S 2 ≤ 308403 :=
  batch2390 (by omega) hi Crt word live system tests nz cap seed contact

#print axioms factor_cap2390
#print axioms batch2390
#print axioms batch

end
end Koala6978.Band78A1.RankAggregate6990
