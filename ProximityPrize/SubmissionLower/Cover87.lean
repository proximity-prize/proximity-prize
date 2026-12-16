import ProximityPrize.SubmissionLower.Shadow87
import ProximityPrize.SubmissionLower.Link09Pole

/-! Elimination of the common moving divisors, allowing one order-two
factor under a mixed seed and total-degree bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6987
open K1_13 K1_13_4
open scoped Polynomial BigOperators

open Low6969Fat (CommonPair topSeed commonTotalAt commonIndexAt)
open K1_13_4_5 (lowerIndex_eq_weighted)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero)
def StrongHead (allow:ℕ) (g:Four) : Prop := Irreducible g ∧ 2*Low6969Fat.topPay allow+1 ≤ g.totalDegree ∧
  8*g.totalDegree+20*g.degreeOf 3 ≤ 364 ∧
  (g.weightedTotalDegree Fin.val ≤11 ∨ g.totalDegree≤12) ∧
  4<g.totalDegree ∧ g.weightedTotalDegree Fin.val ≤ 12 ∧ 0 < g.degreeOf 3

private theorem topTotal_bound (allow b t db seeds : ℕ)
    (hdb : 1 ≤ db) (hdb' : db ≤ 3) (hseeds : 1 ≤ seeds)
    (ht : t ≤ 4) (hs : seeds ≤ topSeed allow)
    (hb : 2*Low6969Fat.topPay allow+1 ≤ b)
    (hpay : db*seeds ≤ Low6969Fat.topPay allow ∨
      (allow=2 ∧ db=2 ∧ seeds=5)) :
    seeds*(b+2*db*t) ≤ topSeed allow*(b+2*t) := by
  unfold topSeed at hs ⊢
  unfold Low6969Fat.topPay at hb hpay
  split_ifs at hs hb hpay ⊢ <;> interval_cases db <;> interval_cases seeds <;>
    simp_all <;> omega

theorem cover87 {F G:GenericRow} {allow:ℕ} (D:Low6969Fat.CommonPair F G allow)
    (g:Four) (ok:0 < allow → StrongHead allow g) :
    ∃ R:Lower, R ≠ 0 ∧ R.totalDegree ≤ 392 ∧ lowerIndex R ≤ 143 ∧
      (∃ top : Bool, (top = true → 0 < allow) ∧
        60 + R.totalDegree ≤ commonTotalAt allow g.totalDegree (g.weightedTotalDegree Fin.val) top ∧
        17 + lowerIndex R ≤ commonIndexAt allow (g.weightedTotalDegree Fin.val) top) ∧
      ∀ (z:Geom) (S:Polynomial Geom), Read g S → MvPolynomial.eval (trajectory S) R ≠ 0 →
        ∀ f ∈ D.moving, MvPolynomial.eval (atPoint (inclConst z) (trajectory S)) f ≠ 0 := by
  classical
  have mov_ne (f:GenericRow) (hf:f ∈ D.moving):f ≠ 0:= (D.moving_kind f hf).1.ne_zero
  have mov_total: (∑ f ∈ D.moving,jetTotal f) ≤ 8:=by
    simpa only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_total
  have mov_index: (∑ f ∈ D.moving,jetIndex f) ≤ 2:=by
    simpa only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_index
  have mov_seed: (∑ f ∈ D.moving,seedDegree f) ≤ 45:=by
    simpa only [seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne] using D.moving_seed
  let combinedSeed := seedDegree (∏ f ∈ D.moving, f)
  have seed_eq : (∑ f ∈ D.moving, seedDegree f) = combinedSeed := by
    simp only [combinedSeed,seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne]
  have seed_le (f:GenericRow) (hf:f ∈ D.moving):seedDegree f ≤ combinedSeed:=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans_eq seed_eq

  by_cases hlow : ∀ f ∈ D.moving, f.degreeOf (some 2) = 0
  swap
  · obtain ⟨perm,prodTotal,hs,hpay⟩ := D.moving_cases.resolve_left hlow
    push Not at hlow
    obtain ⟨f,hf,hn⟩ := hlow
    have fn := mov_ne f hf
    obtain ⟨ft,fj⟩ := Low6969FatQuotient.top_axes fn (Nat.pos_of_ne_zero hn)
    have fu := (D.moving_kind f hf).2.2
    have i2 : jetIndex f ≤ 2 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans mov_index
    let B := D.moving.erase f
    have sub : ∀ i ∈ B,i ∈ D.moving := fun i hi => (Finset.mem_erase.mp hi).2
    have eq1 : (∑ i ∈ B,jetTotal i) + jetTotal f = jetTotal (∏ i ∈ D.moving,i) := by
      simp only [B,Finset.sum_erase_add _ _ hf,jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
    have eq2 : (∑ i ∈ B,jetIndex i) + jetIndex f ≤ 2 := by
      rw [show B = D.moving.erase f from rfl,Finset.sum_erase_add _ _ hf]
      exact mov_index
    have eq3 : (∑ i ∈ B,seedDegree i) + seedDegree f = combinedSeed := by
      rw [show B = D.moving.erase f from rfl,Finset.sum_erase_add _ _ hf,seed_eq]
    change combinedSeed ≤ topSeed allow at hs
    have seedSmall : topSeed allow ≤ 8 := by unfold topSeed; split_ifs <;> decide
    have hs₈ := hs.trans seedSmall
    have single : jetTotal f ≤ jetTotal (∏ i ∈ D.moving,i) := by omega
    have seq := seed_le f hf
    have fpay : jetTotal f * seedDegree f ≤ Low6969Fat.topPay allow ∨
        (jetTotal f ≤ 2 ∧ seedDegree f = 5) := by
      rcases hpay with hp | ⟨eq,u,v⟩
      · exact Or.inl ((Nat.mul_le_mul single seq).trans hp)
      · change combinedSeed=5 at v
        by_cases z:seedDegree f=5
        · exact Or.inr ⟨by omega,z⟩
        · left
          rw [eq]
          exact (Nat.mul_le_mul (by omega:jetTotal f≤2) (by omega:seedDegree f≤4)).trans (by decide)
    have smallSeed : Low6969Fat.topPay allow ≤5 → seedDegree f ≤5 := by
      intro hx
      rcases hpay with hp|⟨eq,_,_⟩
      · exact (Nat.le_mul_of_pos_left _ ft).trans ((Nat.mul_le_mul single seq).trans (hp.trans hx))
      rw [eq] at hx
      exact False.elim (by revert hx;decide)
    have sh : (∑ i ∈ B,seedDegree i) ≤ 7 := by omega
    have th : (∑ i ∈ B,jetTotal i) ≤ 2 := by omega
    have no (i:GenericRow) (hi:i ∈ B) : jetIndex i = 0 := by
      have hh := Finset.single_le_sum (f:=jetIndex) (fun _ _ => Nat.zero_le _) hi
      have z : (∑ x ∈ B,jetIndex x) + 2 ≤ 0+2 := (Nat.add_le_add_left fj _).trans eq2
      exact Nat.eq_zero_of_le_zero (hh.trans (Nat.le_of_add_le_add_right z))
    have low (i:GenericRow) (hi:i ∈ B) : i.degreeOf (some 2) = 0 := by
      by_contra h
      have h1 := (Low6969FatQuotient.top_axes (mov_ne i (sub i hi)) (Nat.pos_of_ne_zero h)).2
      rw [no i hi] at h1
      omega
    have small (i:GenericRow) (hi:i ∈ B):=
      moving_lower i (D.moving_kind i (sub i hi)).1 (D.moving_kind i (sub i hi)).2.1
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans (th.trans (by decide)))
        (D.moving_kind i (sub i hi)).2.2 (low i hi)
    choose! r rn rt ri re using small
    let P:Lower := ∏ i ∈ B,r i
    have pn:P≠0:=Finset.prod_ne_zero_iff.mpr rn
    have pt:P.totalDegree ≤ 28 := by
      unfold P
      rw [total_prod _ _ rn]
      calc _ ≤ ∑ i ∈ B,(2*7)*jetTotal i :=
              Finset.sum_le_sum fun i hi => (rt i hi).trans
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans sh)))
           _ ≤ 28 := by rw [← Finset.mul_sum]; omega
    have pi:lowerIndex P ≤ 7 := by
      unfold P
      rw [index_prod _ _ rn]
      exact le_trans (Finset.sum_le_sum (fun i hi => by
        simpa [no i hi] using (ri i hi))) sh
    obtain ⟨gi,gl,gb,tiny,big,gj,gt⟩ := ok perm
    have lim : Low6969Fat.topPay allow ≤ 10 := by unfold Low6969Fat.topPay;split_ifs <;> decide
    obtain ⟨q,hq,qb,qj,qbExact,qjExact,hit⟩ := shadow lim g gi gl gb tiny big gj gt f (D.moving_kind f hf).1
      (Nat.pos_of_ne_zero hn) fpay smallSeed i2 fu ((seed_le f hf).trans hs₈)
    refine ⟨P*q,mul_ne_zero pn hq,?_,?_,?_,?_⟩
    · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add pt qb).trans (by decide))
    · rw [lowerIndex_eq_weighted] at pi ⊢
      exact (MvPolynomial.weightedTotalDegree_mul_le _ _ _).trans ((Nat.add_le_add pi qj).trans (by decide))
    · let b := g.totalDegree
      let j := g.weightedTotalDegree Fin.val
      let t := g.degreeOf 3
      let db := jetTotal (∏ i ∈ D.moving, i)
      let fb := jetTotal f
      let u := seedDegree f
      let ru := ∑ i ∈ B,seedDegree i
      let rb := ∑ i ∈ B,jetTotal i
      have hdb : rb+fb = db := eq1
      have hdu : ru+u = combinedSeed := eq3
      have ht : t ≤ j/3 := by
        obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup g.support
          (MvPolynomial.support_nonempty.mpr gi.ne_zero) (fun m => m 3)
        have hdegree : t = m 3 := by rw [show t = g.degreeOf 3 from rfl,MvPolynomial.degreeOf_eq_sup,he]
        have hjm := MvPolynomial.le_weightedTotalDegree Fin.val hm
        have ht' : 3*m 3 ≤ m.weight (Fin.val : Fin 4 → ℕ) := by
          simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_four] <;> omega
        omega
      have htl : 1 ≤ t := gt
      have pExact : P.totalDegree ≤ 2*rb*ru := by
        unfold P
        rw [total_prod _ _ rn]
        have s : (∑ i ∈ B,(r i).totalDegree) ≤ ∑ i ∈ B,(2*ru)*jetTotal i := by
          apply Finset.sum_le_sum
          intro i hi
          exact (rt i hi).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)))
        exact s.trans_eq (by rw [← Finset.mul_sum]; dsimp [rb]; ring)
      have pIdx : lowerIndex P ≤ ru := by
        unfold P ru
        rw [index_prod _ _ rn]
        apply Finset.sum_le_sum
        intro i hi
        simpa [no i hi] using ri i hi
      have htot : P.totalDegree + q.totalDegree ≤ combinedSeed*(b+2*db*t) := by
        apply le_trans (Nat.add_le_add pExact qbExact)
        rw [← Nat.add_assoc]
        change 2*rb*ru + u*b + 2*(fb*u)*t ≤ combinedSeed*(b+2*db*t)
        rw [← hdb, ← hdu]
        have hsmall : 2*rb*ru ≤ 2*(rb*ru)*t := by
          simpa only [Nat.mul_one,Nat.mul_assoc] using Nat.mul_le_mul_left (2*(rb*ru)) htl
        calc
          _ ≤ 2*(rb*ru)*t + u*b + 2*(fb*u)*t :=
            Nat.add_le_add_right (Nat.add_le_add_right (by simpa [Nat.mul_assoc] using hsmall) _) _
          _ ≤ (ru+u)*(b+2*(rb+fb)*t) := by
            nlinarith only [Nat.zero_le (ru*b),Nat.zero_le (ru*fb*t),Nat.zero_le (u*rb*t)]
      have hidx : lowerIndex P + q.weightedTotalDegree Fin.val ≤ combinedSeed*(j+2*t) := by
        apply le_trans (Nat.add_le_add pIdx qjExact)
        change ru + u*(j+2*t) ≤ combinedSeed*(j+2*t)
        have he : 1 ≤ j+2*t := by omega
        rw [← hdu, Nat.add_mul]
        exact Nat.add_le_add_right (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left ru he) _
      have htu : t ≤ 4 := by
        dsimp [j] at ht
        omega
      have hpay' : db*combinedSeed ≤ Low6969Fat.topPay allow ∨
          (allow=2 ∧ db=2 ∧ combinedSeed=5) := hpay
      have topTotal : combinedSeed*(b+2*db*t) ≤ topSeed allow*(b+2*t) :=
        topTotal_bound allow b t db combinedSeed (ft.trans single) prodTotal (fu.trans_le seq)
          htu hs gl hpay'
      have htot' := htot.trans (topTotal.trans (Nat.mul_le_mul_left _ (by omega : b+2*t ≤ b+2*(j/3))))
      have hidx' := hidx.trans ((Nat.mul_le_mul_right _ hs).trans
        (Nat.mul_le_mul_left _ (by omega : j+2*t ≤ j+2*(j/3))))
      refine ⟨true,fun _ => perm,?_,?_⟩
      · unfold commonTotalAt
        exact Nat.add_le_add_left ((MvPolynomial.totalDegree_mul _ _).trans htot') _
      · unfold commonIndexAt
        rw [lowerIndex_eq_weighted]
        exact Nat.add_le_add_left ((MvPolynomial.weightedTotalDegree_mul_le Fin.val _ _).trans
          (by simpa only [lowerIndex_eq_weighted] using hidx')) _
    intro z S hS hv i hi he
    rw [map_mul] at hv
    by_cases h : i=f
    · subst i; exact (right_ne_zero_of_mul hv) (hit z S hS he)
    · have hB : i ∈ B := Finset.mem_erase.mpr ⟨h,hi⟩
      exact (eval_prod_factor_ne_zero (left_ne_zero_of_mul hv) hB) (re i hB z S he)
  have exists_moving (f:GenericRow) (hf:f ∈ D.moving):=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (mov_total.trans (by decide)))
      (D.moving_kind f hf).2.2 (hlow f hf)
  choose! r rn rt ri re using exists_moving

  let R:Lower:= ∏ f ∈ D.moving,r f
  have Rn:R ≠ 0:=Finset.prod_ne_zero_iff.mpr rn
  have Rt:R.totalDegree ≤ 272:=by
    change (∏ f ∈ D.moving,r f).totalDegree ≤ 272
    rw [total_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,(2 * combinedSeed) * jetTotal f:=
          Finset.sum_le_sum fun f hf => (rt f hf).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ = 2 * (jetTotal (∏ f ∈ D.moving, f) * combinedSeed) := by
            rw [← Finset.mul_sum]
            simp only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
            ring
      _ ≤ _ := Nat.mul_le_mul_left 2 D.moving_total_seed
  have Ri:lowerIndex R ≤ 87:=by
    change lowerIndex (∏ f ∈ D.moving,r f) ≤ 87
    rw [index_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,((2 * combinedSeed) * jetIndex f + seedDegree f):=by
          apply Finset.sum_le_sum; intro f hf
          refine (ri f hf).trans ?_
          rw [Nat.add_mul,one_mul,Nat.mul_right_comm 2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ = (2 * jetIndex (∏ f ∈ D.moving,f) + 1) * combinedSeed := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,seed_eq]
          simp only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
          ring
      _ ≤ _ := D.moving_index_seed

  refine ⟨R,Rn,Rt.trans (by decide),Ri.trans (by decide),
    ⟨false,by simp, Nat.add_le_add_left Rt _, Nat.add_le_add_left Ri _⟩,?_⟩
  intro z S _ hr f hf he
  exact (eval_prod_factor_ne_zero hr hf) (re f hf z S he)

end Koala6987
end
