import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary


private theorem threeSource {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hx : kind.threeCredit=1) :
    n.finalSource=(if 0< n.secondNumerator then 1 else 0) := by
  apply pr.originY1
  cases kind <;> simp [TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢

private theorem charge4 {H G c : ℤ} (hH : 16 ≤ H) (hd : H ∣ G)
    (hc : c = G - H*((G/H)%2)) (hg : 4*H ≤ G) : 4*H ≤ c := by
  obtain ⟨m,rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left m (by omega : H≠0)] at hc
  have hp : 4 ≤ m := by by_contra! h; nlinarith only [h,hg,hH]
  have mm : 4 ≤ m - m%2 := by omega
  nlinarith only [mm,hH,hc]

private theorem bucket15 {H b t : ℤ} (hH : 16 ≤ H) (ht : H*b = 4*t)
    (le : 4*t ≤ 15*H) : 4*t ≤ 14*H ∨ 4*t = 15*H := by
  by_cases hb : b ≤ 14
  · left; nlinarith only [hb,hH,ht]
  right
  nlinarith only [le,ht,hH,hb]

private theorem zero_gap43 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hg : n.secondNumerator=0) (he : n.finalSource=1) :
    n.secondNumerator-n.firstDirection < 2*n.terminalDenominator+n.finalSource := by
  obtain ⟨wf,hr,src,hw,_,_⟩ := wall1_caseA_bounds pr hg
  have ha := pr.first_numerator_nonneg
  have hc := pr.cross_polynomial_nonneg
  have hv := pr.wronskian
  have hD := pr.D_eq
  have hF := pr.second_factor
  have hE := pr.cross_formula
  have hi : kind.lowAllowance = 0 := by
    have hh : kind.lowAllowance = 0 ∨ kind.lowAllowance=1 := by cases kind <;> decide
    rcases hh with h|h
    · exact h
    exact (by have := src h; omega)
  have hc1 := pr.phi_eq
  have hl := pr.loss
  have shift := pr.shift_cap
  have hm := pr.middle_plane
  have low := pr.middle_lower
  have en := pr.effective_pole_nonneg
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
  omega

namespace Point39

def Range43 (t H : ℤ) : Prop :=
  if t=0 then H=512 ∨ 1024≤ H else if t= -512 then H=512 else if t= -1 then 32≤ H else H=t


structure Valid43 (t : ℤ) (d : Spec) (P : Weight) : Prop where
  zero : ∀ {K r w e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H 0 c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
    H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0 ∧ 2≤ r ∧ w≤0 ∧ (w<0 → 1-w≤ K)) →
    Zero d H (K-r+w) z L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
  far : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
    (2*G-i≤ r ∨ 2*G+a≤ w+r) →
    (4*(K-r+w)≤ H ∨ (4*(K-r+w)=2*H ∧ 0≤ L) ∨ 3*H≤4*(K-r+w)) →
    d.low*H+d.penalty*min 0 (4*(K-r+w))≤ yT →
    0≤ P.localPrice K r w G e c L xT yT z v i b e
  near : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c)) →
    K=r-w → 3*w≤2*r+3*i-4*v → (16∣H ∧ (v=1 → 2≤ r ∧ e=1)) → 0≤ L → -H≤ xT →
    Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
  main : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c)) →
    r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
    (2*H≤ G → d.rest*H≤ yT) →
    (G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤ L) ∨ 11*H≤4*(K-r+w)) →
    (G=3*H → (4*(K-r+w)≤15*H ∧ (4*(K-r+w)≤14*H ∨ 4*(K-r+w)=15*H)) ∨ (4*(K-r+w)=16*H ∧ 0≤ L ∧ -H≤ xT) ∨ 17*H≤4*(K-r+w)) →
    (G=H → Main d H (K-r+w) L xT yT) →
    0≤ P.localPrice K r w G e c L xT yT z v i b e

end Point39


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R

