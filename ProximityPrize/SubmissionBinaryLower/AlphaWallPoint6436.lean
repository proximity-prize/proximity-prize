import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430
import ProximityPrize.SubmissionBinaryLower.AlphaWallArithmetic6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallMainLow6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallMainHigh6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallMainSpecial6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallMainSharp6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallMainFallback6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

private theorem cost_zero6436 (H b L h z t : ℤ)
    (hH : 16 ≤ H) (hz : 0 ≤ z) (hd : H ∣ z) (hb : H*b = 4*(z+t))
    (hL : -H ≤ L) (hL0 : b%2 = 0 → 0 ≤ L)
    (hh : -2 ≤ h) (hh4 : 4 ∣ b → 0 ≤ h) (hp : b = -1 → -1 ≤ h) :
    (t=0 ∧ 0≤L ∧ 0≤H*h) ∨ H≤4*t ∨ (4*t= -H ∧ -H≤H*h+z) ∨ 4*t≤ -2*H := by
  obtain ⟨s,hs⟩ := hd
  let u := b - 4*s
  have htu : 4*t = H*u := by unfold u; linarith only [hs,hb]
  have hX : -2*H ≤ H*h := by nlinarith only [hh,hH]
  rcases lt_trichotomy u 0 with hn|hn|hn
  · by_cases h2 : u ≤ -2
    · have h2' : 4*t ≤ -2*H := by nlinarith only [htu,h2,hH]
      omega
    have hu : u = -1 := by omega
    have ht : 4*t = -H := by rw [hu,mul_neg_one] at htu; exact htu
    by_cases zz : z = 0
    · have sz : s = 0 := by
        have hHs : H*s = 0 := by omega
        exact (mul_eq_zero.mp hHs).resolve_left (by omega)
      have h1 := hp (by unfold u at hu; omega)
      have : -H ≤ H*h := by nlinarith only [hH,h1]
      omega
    have : H ≤ z := Int.le_of_dvd (by omega) ⟨s,hs⟩
    omega
  · have ht : t = 0 := by rw [hn,mul_zero] at htu; omega
    have hd : 4 ∣ b := ⟨s,by unfold u at hn; omega⟩
    have xl : 0 ≤ H*h := mul_nonneg (by omega) (hh4 hd)
    have := hL0 (by omega)
    omega
  · have : H ≤ 4*t := by nlinarith only [htu,hn,hH]
    omega

private theorem cost_main6436 (H b L h t : ℤ)
    (hH : 16 ≤ H) (hb : H*b = 4*t)
    (hL0 : b%2 = 0 → 0 ≤ L) (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4 = 1 → 0 ≤ h) :
    4*t ≤ 2*H ∨ 4*t = 3*H ∨ (4*t = 4*H ∧ 0 ≤ L ∧ -H ≤ H*h) ∨
      (4*t = 5*H ∧ 0 ≤ H*h) ∨ (4*t = 6*H ∧ 0 ≤ L) ∨ 7*H ≤ 4*t := by
  by_cases sm : b ≤ 2
  · exact Or.inl (by nlinarith only [hH,hb,sm])
  right
  have hs : b = 3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7 ≤ b := by omega
  rcases hs with hb'|rfl|rfl|rfl|hb'
  · exact Or.inl (by nlinarith only [hH,hb,hb'])
  · exact Or.inr (Or.inl ⟨by linarith only [hb], hL0 (by decide),
      by nlinarith only [hH,hh4 (by decide)]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [hb],
      mul_nonneg (by omega) (hh1 (by decide) (by decide))⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [hb],hL0 (by decide)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith only [hH,hb,hb']))))

private theorem cost_charge6436 (H G c : ℤ) (hh : 16 ≤ H) (hd : H ∣ G)
    (hc : c = G - H*((G/H)%2)) (hg : G = H ∨ 2*H ≤ G)
    (h2 : 2*H ≤ G → 2*G ≤ 3*c) :
    G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c) := by
  rcases hg with hh'|hh'
  · left; exact hh'
  right
  obtain ⟨s,hs⟩ := hd
  have h2s : 2 ≤ s := by
    by_contra! hs'
    nlinarith only [hh, hs, hh', hs']
  rcases eq_or_lt_of_le h2s with h|h
  · have hq : G / H = 2 := by rw [hs,← h,Int.mul_ediv_cancel_left _ (by omega)]
    rw [hq] at hc
    norm_num at hc
    exact Or.inl ⟨by rw [hs,← h,mul_comm],hc⟩
  exact Or.inr ⟨by nlinarith only [hh,hs,h], h2 hh'⟩

theorem local_wall1_I_6436 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : Window6436) (bc : ℤ)
    (range : t.bound ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t=.special → n.secondDenominator=0) :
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
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h)) →
    0 ≤ t.score K r w G e c Λ (H*h) n.secondDenominator v δ bc (if 0<G then e else 0) n.leading := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp hnear
  obtain ⟨hH,h16,_,_⟩ := H_properties j hj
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
  rcases hGcase with h0|hg
  · obtain ⟨_,_,src0,hw,hn,hv3⟩ := wall1_caseA_bounds pr h0
    have src3 : v=1 → e=0 := by
      intro hv
      have node : kind.isNode=1 := by
        clear * - hv
        cases kind <;> simp [v,TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hv ⊢
      have oi := pr.originY1 node
      change n.secondNumerator = 0 at h0
      rw [h0] at oi
      simpa using oi
    have hex : δ=0 → e=1 → w≠r := by
      intro iz eo eq
      have hp := he1 iz eo
      have hl := pr.loss
      have hph := pr.phi_eq
      have hs := pr.shift_cap
      have hx := pr.middle_plane
      have hf := pr.second_factor
      have hm := pr.middle_lower
      have hw := pr.wronskian
      have ho := pr.source_lower
      have hg := pr.first_numerator_nonneg
      have hc := pr.cross_formula
      unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hx
      clear * - iz eo eq hp hl hph hs hx hf hm hw ho hg hc hr h0
      dsimp only [δ,e,w,r,G] at *
      omega
    rw [h0] at q ⊢
    rw [if_neg (by omega : ¬ (0:ℤ)<0)]
    exact q.zero6436 range bc0 bci so' src0 hz hsp (by omega) hw hn hv3 src3 hex
      (cost_zero6436 H b Λ h _ _ hH hz hzdiv (by linarith only [hb]) hL hL0 hh (hh0 h0) (hp h0))
  have gp : 0 < G := by omega
  have zz : n.secondDenominator=0 := by rcases pr.coprime_second with h|h <;> omega
  have hgh : H ≤ G := by omega
  have hm := cost_charge6436 H G c hH hGdiv hc hg (fun h => (hG2 h).1)
  rw [if_pos gp]
  have he' := src gp
  by_cases hcG : n.secondNumerator ≤ n.crossPolynomial
  · obtain ⟨_,h2g,hw⟩ := wall1_caseB_ge pr gp hcG
    exact q.far6436 range bc0 bci so' he' hz hgh hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩ := wall1_caseB_lt pr gp (by omega)
  by_cases hLf : 0 < n.leading+2*G-w-r
  · obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩ := hnear gp hLf hLs
    have hkw : K = r-w := by rw [hb0,zz] at hb; linarith only [hb]
    have h3w : 3*w ≤ 2*r+3*δ-4*v := by
      rcases hv with h|h
      · by_cases hgt : 2*w > r+2*δ
        · linarith only [hshift hgt,hθ,hkw,h]
        linarith only [hgt,hkw,hK,hi',h]
      have := (hv1 h).2.2.1
      linarith only [this,h,hkw,hi']
    refine q.near6436 range bc0 bci so' he' hz (hg.imp_right (fun h => ⟨h,(hG2 h).1⟩)) hkw h3w hv3
      (hL0 (by rw [hb0]; decide)) (by nlinarith only [hH,hh4 (by rw [hb0]; exact dvd_zero 4)]) ?_
    refine ⟨H*ν,?_,?_,?_,?_,?_⟩
    · have := pr.first_denominator_nonneg
      have := pr.source_lower
      rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
      · rw [h.1] at hMin
        exact Or.inl hMin
      rw [h.1] at hMin
      right
      linarith only [pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
    · have h : ν-1 ≤ ν-ν%2 := by omega
      nlinarith only [h,hH,hΛ]
    · nlinarith only [hx,hH]
    · intro h
      have h3 : 3 ≤ ν := by nlinarith only [h,hH]
      have h2 : 2 ≤ ν-ν%2 := by omega
      constructor
      · nlinarith only [hH,hΛ,h2]
      · nlinarith only [hH,h3,hx]
    · intro h
      have h4 : 4 ≤ ν := by nlinarith only [h,hH]
      have h4' : 4 ≤ ν-ν%2 := by omega
      constructor
      · nlinarith only [hH,hΛ,h4']
      · nlinarith only [hH,hx4 h4]
  by_cases hw : w ≤ r
  · exact q.far6436 range bc0 bci so' he' hz hgh hw (Or.inr (by omega))
  obtain ⟨_,_,_,_,hcase⟩ := wall1_caseC_dichotomy pr (by omega) (by omega)
  rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
  · have ht := fun eq : G=H =>
      cost_main6436 H b Λ h (K-r+w) hH (by linarith only [zz,hb]) hL0 hh4 (hh1 eq)
    have hw' : r < w := by omega
    cases t
    · exact q.main6436_low range bc0 bci so' he' hz hm hw' hwr h2r h5 ht
    · exact q.main6436_high range bc0 bci so' (by omega) he' hz hm hw' hwr h2r h5 ht
    · exact q.main6436_special range bc0 bci so' he' hz hm hw' hwr h2r h5 ht
    · exact q.main6436_sharp range bc0 bci so' he' hz hm hw' hwr h2r h5 ht
    · exact q.main6436_fallback range bc0 bci so' he' hz hm hw' hwr h2r h5 ht
  have := bad.2.2.2.2.2.1
  omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
