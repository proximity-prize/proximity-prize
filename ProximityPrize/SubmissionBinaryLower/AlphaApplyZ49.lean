import ProximityPrize.SubmissionBinaryLower.PriceZeroZ49
import ProximityPrize.SubmissionBinaryLower.PriceFarZ49
import ProximityPrize.SubmissionBinaryLower.PriceNearZ49
import ProximityPrize.SubmissionBinaryLower.PriceMainZ49
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

private theorem threeSource {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hx : kind.threeCredit=1) :
    n.finalSource=(if 0< n.secondNumerator then 1 else 0) := by
  apply pr.originY1
  cases kind <;> simp [TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢

theorem local_z49 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (bc : ℤ) (V : ℤ)
    (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    (G = 0 → b = -1 → -1 ≤ h) →
    FifthJet.Local .z (G/H) b 0 (Λ/H) V →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Local .z (G/H) b ν (Λ/H) V) →
    0 ≤ 10800*K+13902*r-2624*w-11649*G-7624*e+4815*c+1689*Λ+505*(H*h)-29516*v+64715*δ-32356*bc := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp lp hnear
  obtain ⟨hH,h16,_,_⟩ := H_properties j hj
  have h16m : H%16=0 := Int.emod_eq_zero_of_dvd h16
  obtain ⟨hc0,hGcase,hG2⟩ := charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩ := wall1_basic pr
  have he : e=0 ∨ e=1 := pr.second_source_simple
  have hi' : 0 ≤ δ := by omega
  have hz : 0 ≤ n.secondDenominator := pr.second_denominator_nonneg
  have hX : -2*H ≤ H*h := by nlinarith only [hH,hh]
  have hr0 : 0 ≤ r := by
    by_cases h : n.secondNumerator = 0
    · exact (wall1_caseA_bounds pr h).2.1
    have hgp : 0 < n.secondNumerator := by have := pr.second_numerator_nonneg; omega
    by_cases hd : n.secondNumerator ≤ n.crossPolynomial
    · have := (wall1_caseB_ge pr hgp hd).2.1
      omega
    exact (wall1_caseB_lt pr hgp (by omega)).2.2.1
  have hv' : v + δ ≤ 1 := by
    by_cases h : v=1
    · have := (hv1 h).1; omega
    omega
  have q : Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
    ⟨hH,hc0,hL,hX,by omega,hi',by omega,hr0,pr.leading_nonneg,hK,hs,
      fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
      fun h => by
        rcases he with h'|h'
        · omega
        rw [h']; exact he1 h h',
      by unfold r e; omega⟩
  have so' : 4*v-3*δ+bc ≤ 2*K-w := by
    unfold v δ K w
    linarith only [so,pr.S_eq,pr.det_eq]
  have vl := lower37 hH lp
  rcases hGcase with h0|hg
  · obtain ⟨_,_,src0,hw,hn,hv3⟩ := wall1_caseA_bounds pr h0
    rw [h0] at q lp ⊢
    have zz := costZero37 H b Λ h _ (K-r+w) V .z hH hz hzdiv
      (by linarith only [hb]) hL0 (hh0 h0) (hp h0) lp
    have mod16 : H%16=0 := by omega
    exact q.zero49_z h16m bc0 bci so' src0 hz (by intro h; cases h) mod16 hw hn hv3 zz vl
  have gp : 0 < G := by omega
  have zz : n.secondDenominator=0 := by rcases pr.coprime_second with h|h <;> omega
  have hgh : H ≤ G := by omega
  have hm := charge37 hH hGdiv hc hgh
  have he' := src gp
  have far : w≤ r → (2*G-δ≤ r ∨ 2*G+n.leading≤ w+r) →
      0 ≤ 10800*K+13902*r-2624*w-11649*G-7624*e+4815*c+1689*Λ+505*(H*h)-29516*v+64715*δ-32356*bc := by
    intro hw ca
    have py := far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only [hb,zz]) hL0
    exact q.far49_z h16m bc0 bci so' he' hz hgh hw ca vl
  by_cases hcG : n.secondNumerator ≤ n.crossPolynomial
  · obtain ⟨_,h2g,hw⟩ := wall1_caseB_ge pr gp hcG
    exact far hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩ := wall1_caseB_lt pr gp (by omega)
  by_cases hLf : 0 < n.leading+2*G-w-r
  · obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,lnear⟩ := hnear gp hLf hLs
    have hkw : K = r-w := by rw [hb0,zz] at hb; linarith only [hb]
    have h3w : 3*w ≤ 2*r+3*δ-4*v := by
      rcases hv with h|h
      · by_cases hgt : 2*w > r+2*δ
        · linarith only [hshift hgt,hθ,hkw,h]
        linarith only [hgt,hkw,hK,hi',h]
      have := (hv1 h).2.2.1
      linarith only [this,h,hkw,hi']
    have hwit : 4*(n.leading+2*G-w-r) ≤ H*ν ∨ 4*G-2*(r+δ) ≤ H*ν := by
      have := pr.first_denominator_nonneg
      have := pr.source_lower
      rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
      · rw [h.1] at hMin
        exact Or.inl hMin
      rw [h.1] at hMin
      right
      linarith only [pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
    have hhL : 0 ≤ Λ := hL0 (by rw [hb0]; decide)
    have hhX : -H ≤ H*h := by nlinarith only [hH,hh4 (by rw [hb0]; exact dvd_zero 4)]
    have haG : G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr ⟨by omega,hs'.2⟩)
      · exact .inr (.inr ⟨by omega,by omega⟩)
    have nw := costNear37 hH hGdiv hg lnear hb0 hν hwit hΛ hx hx4
    exact q.near49_z h16m bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (fun hq => ⟨(zlog37 hH lnear hq).1 hhL,(zlog37 hH lnear hq).2⟩) vl (by
        intro hx
        have hY:=threeSource pr hx
        change 0< n.secondNumerator at gp
        rw [ite_eq_left gp] at hY
        exact hY)
  by_cases hw : w ≤ r
  · exact far hw (Or.inr (by omega))
  obtain ⟨_,_,_,_,hcase⟩ := wall1_caseC_dichotomy pr (by omega) (by omega)
  rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
  · have ht : H*b = 4*(K-r+w) := by linarith only [zz,hb]
    have hw' : r < w := by omega
    have ht0 : 0 ≤ K-r+w := by omega
    have tm := costMainMult37 hH ht hL0 hh4
    have m2 : 2*H≤ G → -2*H ≤ H*V := multiLower37 hH lp
    exact q.main49_z h16m bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
        (fun hq => costMain37_z hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
  have := bad.2.2.2.2.2.1
  omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
