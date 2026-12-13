import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430
import ProximityPrize.SubmissionBinaryLower.AlphaWallInteger6434

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private lemma wall_point {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (H b : ℤ) (hH : 16 ≤ H) (hdiv : 16 ∣ H)
    (hg : H ∣ n.secondNumerator) (hz : H ∣ n.secondDenominator) :
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let K := n.determinantRoot
    H * b = 4 * (n.secondDenominator + K - r + w) →
    WallPoint6434 K r w n.finalSource kind.threeCredit kind.lowAllowance n.leading H n.secondNumerator := by
  intro r w K hb
  obtain ⟨hr_eq, _, hK, hshift, _, _, hi, hv, hv1, _⟩ := wall1_basic pr
  have he := pr.second_source_simple
  have vlo : kind.threeCredit + kind.lowAllowance ≤ 1 := by
    rcases hv with h|h
    · omega
    · have := (hv1 h).1
      omega
  have hn := pr.second_numerator_nonneg
  have hg' : 0 = n.secondNumerator ∨ H ≤ n.secondNumerator := by
    rcases eq_or_lt_of_le hn with h|h
    · exact Or.inl h
    · exact Or.inr (Int.le_of_dvd h hg)
  have hr : 0 ≤ r := by
    by_cases h : n.secondNumerator = 0
    · exact (wall1_caseA_bounds pr h).2.1
    have hp : 0 < n.secondNumerator := by omega
    by_cases hc : n.secondNumerator ≤ n.crossPolynomial
    · have hh := (wall1_caseB_ge pr hp hc).2.1
      omega
    · exact (wall1_caseB_lt pr hp (by omega)).2.2.1
  have hm : 4 ∣ K - r + w := by
    obtain ⟨qH, hqH⟩ := hdiv
    obtain ⟨qz, hqz⟩ := hz
    have hh : H * b = 4 * (H * qz + K - r + w) := by rw [← hqz]; exact hb
    rw [hqH] at hh
    refine ⟨qH * (b - 4*qz), ?_⟩
    linarith only [hh]
  exact ⟨hH, pr.leading_nonneg, by omega, by omega, by omega, hr, by unfold r; omega, hK, hshift,
    fun h => ⟨(hv1 h).2.2.1, (hv1 h).2.1, (hv1 h).2.2.2.1⟩, hm, hg'⟩

theorem local_wall1_I_mass {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j) (b : ℤ) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let G := n.secondNumerator
    let K := n.determinantRoot
    H ∣ G → H ∣ n.secondDenominator →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    0 ≤ K + r - 2*n.finalSource - w + 2*kind.threeCredit + 2*kind.lowAllowance := by
  intro H r w G K hg hz hb
  obtain ⟨hH, hd, _, _⟩ := H_properties j hj
  have q := wall_point pr H b hH hd hg hz hb
  apply q.first
  · intro h
    obtain ⟨_,_,hi,hw,_,_⟩ := wall1_caseA_bounds pr h
    exact ⟨hw,hi⟩
  · intro hp hw
    have := q.hG
    obtain ⟨_,_,_,_,hmain⟩ := wall1_caseC_dichotomy pr (by omega) hw
    rcases hmain with h|h
    · exact Or.inl ⟨h.2.2.1,h.2.2.2.1⟩
    · exact Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem local_wall1_II_6434 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j) (b Λ c : ℤ)
    (hs : 4*kind.threeCredit-3*kind.lowAllowance ≤ n.resultantDirection) :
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
    (G = H → 0 < b → b % 4 ≠ 2 ∧ b % 4 ≠ 3) →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ (G = H → 2 * H ≤ Λ) ∧ (G = H → 4 ≤ ν → 6 * H ≤ Λ)) →
    44*v - 42*δ ≤ 12*K + 23*r - 2*w - 18*G - 14*e + 12*c + 3*Λ := by
  intro H r w δ v G K e hg hz hc hb hlo hev hno near
  obtain ⟨hH,hd,_,hsize⟩ := H_properties j hj
  have q := wall_point pr H b hH hd hg hz hb
  obtain ⟨hc0,hcases,h2⟩ := charge_properties H G c hH pr.second_numerator_nonneg hg hc
  rcases hcases with h0|hpos
  · obtain ⟨_,_,ei,wi,neg,vh⟩ := wall1_caseA_bounds pr h0
    have cost : -4*(K-r+w) ≤ Λ ∨ 4*(K-r+w) ≤ Λ := by
      obtain ⟨z,hz⟩ := hz
      have h : H*(b-4*z) = 4*(K-r+w) := by
        rw [hz] at hb
        linarith only [hb]
      by_cases h4 : b-4*z = 0
      · have hh := hev (by omega)
        rw [h4, mul_zero] at h
        omega
      rcases lt_or_gt_of_ne h4 with hl|hl
      · right
        have ht : b-4*z ≤ -1 := by omega
        nlinarith only [h,hlo,hH,ht]
      · left
        have ht : 1 ≤ b-4*z := by omega
        nlinarith only [h,hlo,hH,ht]
    change WallPoint6434 K r w e v δ n.leading H G at q
    rw [h0] at q
    rw [h0]
    have hh := q.zero wi ei neg vh cost
    linarith only [hh,hc0]
  have hgH : H ≤ G := by omega
  have hp : 0 < G := by omega
  have hz0 : n.secondDenominator = 0 := by rcases pr.coprime_second with h|h <;> omega
  rw [hz0,zero_add] at hb
  have so : 4*v-3*δ ≤ 2*K-w := by
    linarith only [hs,pr.S_eq,pr.det_eq]
  have sv : v=1 → e=1 := by
    intro hv
    have nd : kind.isNode=1 := by
      change kind.threeCredit=1 at hv
      cases kind <;> simp [TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hv ⊢
    exact (pr.originY1 nd).trans (if_pos hp)
  have close : 0 < n.leading + 2 * G - w - r →
      0 < G + n.firstDenominator - n.crossPolynomial → (v = 1 → 2 ≤ r) →
      44*v - 42*δ ≤ 12*K + 23*r - 2*w - 18*G - 14*e + 12*c + 3*Λ := by
    intro lf ls vr
    obtain ⟨hb0, ν, hn, hmin, hl, hl2, hl6⟩ := near hp lf ls
    have kr : K = r-w := by rw [hb0,mul_zero] at hb; omega
    have hh : 0 ≤ H * (ν - ν % 2) := mul_nonneg (by omega) (by omega)
    have af := pr.leading_nonneg
    have ai := pr.first_denominator_nonneg
    have heq := (wall1_basic pr).1
    have ho := pr.source_lower
    have hν : H * ν ≤ Λ + H := by
      have hle : ν ≤ ν - ν%2 + 1 := by omega
      nlinarith only [hle,hH,hl]
    apply q.near hd so sv hgH hc0 (fun hu => (h2 hu).1) hpos kr vr (by omega) hl2
    · rcases min_cases (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial)
        with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] at hmin <;> omega
    · intro gj
      by_cases h4 : 4 ≤ ν
      · exact Or.inr (Or.inr (hl6 gj h4))
      have hu : H*ν ≤ 3*H := by nlinarith only [show ν ≤ 3 by omega,hH]
      rcases min_cases (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial)
        with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] at hmin <;> omega
  by_cases hw : w ≤ r
  · by_cases hr : G ≤ r
    · have hv := q.hv
      have he := q.he
      have hi := q.hi
      have k := q.hK
      by_cases fr : 2*G≤w+r
      · linarith only [fr,hr,so,hi.1,hv.2,he.2,hlo,hc0,hgH,hH]
      by_cases hcg : G ≤ n.crossPolynomial
      · have gr := (wall1_caseB_ge pr hp hcg).2.1
        linarith only [gr,so,k,hi.1,hv.2,he.2,hlo,hc0,hgH,hH]
      obtain ⟨_,_,_,ls,vr⟩ := wall1_caseB_lt pr hp (lt_of_not_ge hcg)
      have := q.ha
      exact close (by omega) ls vr
    · have hc' : n.crossPolynomial < G := by
        by_contra! h
        have h3 := (wall1_caseB_ge pr hp h).2.1
        have := q.hi
        omega
      obtain ⟨_,_,_,ls,vr⟩ := wall1_caseB_lt pr hp hc'
      have := q.ha
      exact close (by omega) ls vr
  obtain ⟨_,_,_,_,hmain⟩ := wall1_caseC_dichotomy pr (by omega) (by omega)
  rcases hmain with ⟨we,_,w1,w2,w5,_⟩|⟨_,hv,_,_,_,lf,ls⟩
  · apply q.main so hsize hc0 h2 hpos (by omega) we w1 w2 w5 ((wall1_basic pr).2.2.2.2.2.2.2.2.2 hp) hlo
    intro gh
    by_cases hb1 : b ≤ 1
    · left
      nlinarith only [hb,hb1,gh,hH]
    obtain ⟨hno2,hno3⟩ := hno gh (by omega)
    by_cases hb4 : b = 4
    · exact Or.inr (Or.inl ⟨by rw [hb4] at hb; linarith only [hb,gh], hev (by omega)⟩)
    by_cases hb5 : b = 5
    · exact Or.inr (Or.inr (Or.inl (by rw [hb5] at hb; linarith only [hb,gh])))
    have hb8 : 8 ≤ b := by omega
    exact Or.inr (Or.inr (Or.inr (by nlinarith only [hb,hb8,hH,gh])))
  · exact close lf ls (by intro hv'; omega)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
