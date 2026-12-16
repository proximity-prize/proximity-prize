import ProximityPrize.SubmissionBinaryLower.AlphaSkip41
import ProximityPrize.SubmissionBinaryLower.AlphaApply43
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6300
def two49 : Weight := ⟨9029,15735,10700,3668,9354,5028,130,138,0,1906,29484,64746,32325,0,921⟩
theorem two49_zero (t:ℤ) : ∀ {K r w e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H 0 c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
    H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0 ∧ 2≤ r ∧ w≤0 ∧ (w<0 → 1-w≤ K)) →
    Zero twoSpec H (K-r+w) z L xT yT → 0≤ two49.localPrice K r w 0 e c L xT yT z v i b 0 := by
  intro K r w e v i a H c L xx yy b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Weight.localPrice,two49,zero_mul,add_zero,zero_add,sub_zero]
  clear range
  obtain ⟨ve0,ve1⟩:=he
  simp only [Point39.Zero,twoSpec,zero_mul,zero_add,add_zero] at cost
  clear hsp
  have vre : e+2*v ≤ r := by clear * - hr hp ve0 ve1 hv hv3 hi; by_cases h : v=1 <;> omega
  have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap ve0 ve1; by_cases h : v=1 <;> omega
  have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
  have vw : v-i ≤ K+w := by
    clear * - hi hK hn hv hv3 vk
    by_cases vv : v=1
    · have := hv3 vv
      by_cases neg : w<0
      · have := (hv3 vv).2.2.2 neg
        omega
      omega
    omega
  rcases cost with h|h|h|h|h|h|h|h <;> linarith

theorem two49_far (t:ℤ) : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
    (2*G-i≤ r ∨ 2*G+a≤ w+r) →
    (4*(K-r+w)≤ H ∨ (4*(K-r+w)=2*H ∧ 0≤ L) ∨ 3*H≤4*(K-r+w)) →
    twoSpec.low*H+twoSpec.penalty*min 0 (4*(K-r+w))≤ yT →
    0≤ two49.localPrice K r w G e c L xT yT z v i b e := by
  intro K r w G e v i a H c L xx yy b z q range b0 bi so src ve hz evenH hG hw hcase parity hY
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Weight.localPrice,two49,zero_mul,add_zero,zero_add,sub_zero]
  clear range
  obtain ⟨ve0,ve1⟩:=he
  simp only [twoSpec,zero_mul,add_zero] at hY
  rcases hcase with h|h <;> rcases parity with u|u|u <;> linarith

theorem two49_near (t:ℤ) : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c)) →
    K=r-w → 3*w≤2*r+3*i-4*v → (16∣H ∧ (v=1 → 2≤ r ∧ e=1)) → 0≤ L → -H≤ xT →
    Near twoSpec G H a r w i L xT yT → 0≤ two49.localPrice K r w G e c L xT yT z v i b e := by
  intro K r w G e v i a H c L xx yy b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Weight.localPrice,two49,zero_mul,add_zero,zero_add,sub_zero]
  clear range
  obtain ⟨ve0,ve1⟩:=he
  simp only [Near,twoSpec,zero_mul,add_zero] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  have vre:e+2*v≤ r:=by
    clear * - hr hp ve0 ve1 hv hv3 hi
    by_cases h:v=1
    · have :=hv3.2 h
      omega
    omega
  rcases hG with h|h|h
  · rcases hY1 h with p|p|p|p <;> clear hY1 hY0 hhi
    all_goals rcases hM with hm|hm <;> linarith
  · have hY:=hY0 (by clear * - h hH; omega)
    clear hY1 hY0 hhi
    rcases hM with hm|hm <;> linarith
  · have hY:=hY0 (by clear * - h hH; omega)
    clear hY1 hY0 hhi
    rcases hM with hm|hm <;> linarith

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
