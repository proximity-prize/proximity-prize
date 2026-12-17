import ProximityPrize.SubmissionLower.Det99

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
noncomputable section
namespace Koala6980.Height2415
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6993Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6993.HeightContact (seed_motion filteredRows)
open Koala6993.HeightFactors
open Koala6979.Finish14
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

variable {w:I → K} {Γ: Finset K} {s:K → Polynomial K}
abbrev Agree99 (w:I → K) (Γ:Finset K) (s:K → Polynomial K) :=
  ∀ γ ∈ Γ,∃ T:Finset I,179497 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i

theorem extra99 (hw:Agree99 w Γ s) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2403) {i r n c t:ℕ}
    (f:GenericRow) (hi:Irreducible f) (ha:0 < jetTotal f)
    (hu:0 < seedDegree f) (hj:jetIndex f=2)
    (ht:conditions99 (jetTotal f) (seedDegree f) i r n c t) :
    ∃ Q : Lower, Q ≠ 0 ∧
      181577865+Q.totalDegree ≤ largeMax99 i ∧
      59558500+lowerIndex Q ≤ largeIdx99 i ∧
      ∀ γ ∈ Γ,
        MvPolynomial.eval (atPoint (inclConst (P.z γ)) (trajectory (extend (s γ)))) f = 0 →
          Q ∈ RingHom.ker (MvPolynomial.eval (trajectory (extend (s γ)))) ^ K99 i := by
  classical
  obtain ⟨_,_,_,hrn,hbnd,hjnd,acc,cost,low,_⟩:=ht
  have rank := second99 w P L hh acc
  obtain ⟨Q,hQ,havoid⟩ :
      ∃ Q ∈ filteredRows w P L 2403 t,¬ f ∣ toGeneric Q := by
    by_contra! h
    have hh:=single99 (plan99 t c) rank hi ha hu h
    have hn:=hh.mix rfl (jetTotal f-1) 2 (seedDegree f) hu le_rfl (by omega) hj.ge le_rfl
    change c < _ at hn
    rw [fast_eq99] at hn
    exact (not_lt_of_ge low) hn
  let G:=toGeneric Q
  have hrel:IsRelPrime f G:=hi.isRelPrime_iff_not_dvd.mpr havoid
  have caps:Caps27 Low93Node5032.box2 G:=necessary_caps (plan99 t c) hQ
  have hb:jetTotal G≤7025:=caps.1.1
  have hJ:jetIndex G≤2300:=caps.1.2.1
  have hs:seedDegree G≤15205:=caps.2
  let R:=actualSeedResultant f G
  obtain ⟨htot,hind⟩:=K1_13_4_5_2.proof f G
  refine ⟨R^n,pow_ne_zero _ (actual_resultant_ne_zero hi hu hrel),?_,?_,?_⟩
  · have H:R.totalDegree ≤ 7025*seedDegree f+jetTotal f*15205:=by
      refine htot.trans ?_
      rw [mul_comm 7025,mul_comm (jetTotal f) 15205,add_comm (seedDegree f*7025)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_left _ hb)
    refine le_trans (Nat.add_le_add_left ?_ _) hbnd
    exact (MvPolynomial.totalDegree_pow R n).trans (by rw [mul_comm];exact Nat.mul_le_mul_right _ H)
  · have H:lowerIndex R ≤ 2300*seedDegree f+2*15205:=by
      refine hind.trans ?_
      rw [hj,mul_comm 2300,mul_comm 2 15205,add_comm (seedDegree f*2300)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_left _ hJ)
    refine le_trans (Nat.add_le_add_left ?_ _) hjnd
    rw [lowerIndex_eq_weighted] at H ⊢
    exact (MvPolynomial.weightedTotalDegree_pow_le _ R n).trans (by rw [mul_comm];exact Nat.mul_le_mul_right _ H)
  · intro γ hγ hz
    let d:=926204520-t
    have ord:=filtered_order_80L (d:=d) hw P L hh (by unfold d;omega) Q hQ hγ
    have ho:=aux_order99 2403 f G (inclConst (P.z γ)) (trajectory (extend (s γ)))
      (by decide) (by decide) hu hz r d (by unfold d;omega) ord
    have hmem:=lower_order_mem ho
    apply Ideal.pow_le_pow_right hrn
    rw [pow_mul]
    exact Ideal.pow_mem_pow hmem _

end Koala6980.Height2415
end

