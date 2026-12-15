import ProximityPrize.SubmissionBinaryLower.AlphaApply43
import ProximityPrize.SubmissionBinaryLower.PDCAdapter47
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430

-- Source unit JPCost45.lean
section UnitOfJPCost45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial


def pSpec45 : Spec := ⟨-15,0,0,-11,-9,-10,-2,30,-10,-3,0,-13,-2,-3,-12,-15,-6,false,6,5⟩
variable {m b ν y z H G L h K r w a i : ℤ}

theorem condenseP45 (tab : TableC47 m z b ν y) (lo : min 0 b≤ν) :
    TableC47 m z b (min 0 b) y := by
  obtain ⟨a,b0,c,d⟩ := tab
  refine ⟨a,b0,fun h => ?_,fun h => by have := d h; omega⟩
  obtain ⟨l,r,s,t,u,v,w,f,g,_⟩ := c h
  exact ⟨l,r,s,t,u,v,w,f,g,by omega⟩

theorem pInfo45 (hm : 1≤m) (hb : 0≤b) (hn : 0≤ν)
    (p : TableC47 m z b ν y) : Info pSpec45 m b ν y z := by
  obtain ⟨_,_,simple,multi⟩ := p
  have rest : 2≤m → -6+5*ν≤y := by intro h; have := multi h; omega
  have floor : -15 ≤ y := by
    rcases eq_or_lt_of_le hm with h|h
    · have := (simple h.symm).1; omega
    · have := rest (by omega); omega
  constructor <;> (try simp only [pSpec45]) <;> try omega
  all_goals try exact Or.inl trivial
  all_goals
    intro h
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hZ⟩ := simple h
    first | omega | (intro hh; exact ⟨h7 hh,trivial⟩)

def ZeroP45 (H t L xT yT : ℤ) : Prop :=
  (t=0 ∧ 0≤L ∧ 0≤xT ∧ 0≤yT) ∨ (H≤4*t ∧ -9*(4*t)≤yT) ∨ ((4*t= -H ∨ 4*t≤ -2*H) ∧ 11*(4*t)≤yT)

theorem zeroP45 (t : ℤ) (hH : 16≤H) (hz : 0≤z) (hd : H∣z) (hb : H*b=4*(z+t))
    (hL0 : b%2=0 → 0 ≤ L) (hh4 : 4∣b → 0≤h)
    (p : TableC47 (0/H) (z/H) b (min 0 b) y) : ZeroP45 H t L (H*h) (H*y) := by
  obtain ⟨s,rfl⟩ := hd
  have hn : 0≤s := by by_contra! h; nlinarith
  rw [Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega : H≠0)] at p
  let v := b-4*s
  have hv : H*v=4*t := by unfold v; linarith
  have big : min (-9*v) (11*v) ≤ y := by
    by_cases h : s=0
    · subst s
      have := p.1 rfl rfl
      unfold v
      split at this <;> omega
    have h1 := p.2.1 rfl (by omega)
    unfold v
    omega
  rcases (show v=0 ∨ 1≤v ∨ v≤ -1 by omega) with x|x|x
  · have hb4 : 4∣b := ⟨s,by unfold v at x; omega⟩
    have hl := hL0 (by omega)
    have hx := hh4 hb4
    have hy : 0≤y := by rw [x] at big; norm_num at big; omega
    rw [x,mul_zero] at hv
    exact .inl ⟨by omega,hl,mul_nonneg (by omega) hx,mul_nonneg (by omega) hy⟩
  · have big : -9*v≤y := by omega
    exact .inr (.inl ⟨by nlinarith only [hH,hv,x],by nlinarith only [hH,big,hv]⟩)
  · have big : 11*v≤y := by omega
    have d : 4*t= -H ∨ 4*t≤ -2*H := by
      by_cases vv : v= -1
      · left; rw [vv] at hv; omega
      right; nlinarith only [hv,hH, (show v≤ -2 by omega)]
    exact .inr (.inr ⟨d,by nlinarith only [hH,big,hv]⟩)

def FarP45 (H t yT : ℤ) : Prop :=
  (4*t≤ -H ∧ 11*(4*t)-15*H≤yT) ∨ (0≤4*t ∧ -15*H≤yT)

theorem farP45 {t : ℤ} (hH : 16≤H) (hb : H*b=4*t)
    (hm : 1≤m) (p : TableC47 m z b (min 0 b) y) : FarP45 H t (H*y) := by
  have h : -15+11*min 0 b≤y := by
    rcases eq_or_lt_of_le hm with h|h
    · have := (p.2.2.1 h.symm).1; omega
    have := p.2.2.2 (by omega); omega
  by_cases hn : b≤ -1
  · have hh : -15+11*b≤y := by omega
    exact .inl ⟨by nlinarith only [hH,hb,hn],by nlinarith only [hH,hb,hh]⟩
  · have hh : -15≤y := by omega
    exact .inr ⟨by nlinarith only [hH,hb,show 0≤b by omega],by nlinarith only [hH,hh]⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfJPCost45

-- Source unit JPApply45.lean
section UnitOfJPApply45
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
    n.finalSource=(if 0<n.secondNumerator then 1 else 0) := by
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

structure ValidP45 (t : ℤ) (d : Spec) (P : Weight) : Prop where
  zero : ∀ {K r w e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H 0 c L xT →
    Range43 t H → 0≤b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤z → (t= -512 → z=0) →
    H%16=0 → w≤r+i → (e=1 → w<r) → (w<0 → -w≤K) → (v=1 → e=0 ∧ 2≤r ∧ w≤0 ∧ (w<0 → 1-w≤K)) →
    ZeroP45 H (K-r+w) L xT yT → 0≤P.localPrice K r w 0 e c L xT yT z v i b 0
  far : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤z → 16∣H → H≤G → w≤r →
    (2*G-i≤r ∨ 2*G+a≤w+r) →
    (4*(K-r+w)≤H ∨ (4*(K-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(K-r+w)) →
    (K-r+w<0 → a+2*G≤K+2*w ∨ 2*G+r-i≤2*K+2*w) →
    FarP45 H (K-r+w) yT →
    0≤P.localPrice K r w G e c L xT yT z v i b e
  near : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤G ∧ 2*G≤3*c)) →
    K=r-w → 3*w≤2*r+3*i-4*v → (16∣H ∧ (v=1 → 2≤r ∧ e=1)) → 0≤L → -H≤xT →
    Near d G H a r w i L xT yT → 0≤P.localPrice K r w G e c L xT yT z v i b e
  main : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*H≤c ∧ G-H≤c)) →
    r<w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
    (2*H≤G → d.rest*H≤yT) →
    (G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤L) ∨ 11*H≤4*(K-r+w)) →
    (G=3*H → (4*(K-r+w)≤15*H ∧ (4*(K-r+w)≤14*H ∨ 4*(K-r+w)=15*H)) ∨ (4*(K-r+w)=16*H ∧ 0≤L ∧ -H≤xT) ∨ 17*H≤4*(K-r+w)) →
    (G=H → Main d H (K-r+w) L xT yT) →
    (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -9*H≤yT) ∨ 8*H≤4*(K-r+w)) →
    0≤P.localPrice K r w G e c L xT yT z v i b e

end Point39

theorem Point39.applyP45 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : ℤ) (bc : ℤ) (V : ℤ)
    (S : ℤ) (P : Weight) (pzero : P.V=0) (val : ValidP45 t pSpec45 P)
    (range : Range43 t ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t= -512 → n.secondDenominator=0) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    (0<G → K-r+w<0 → n.leading+2*G≤K+2*w ∨ 2*G+r-δ≤2*K+2*w) →
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    FifthJet.Trial.TableC47 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Trial.TableC47 (G/H) (n.secondDenominator/H) b ν S) →
    0 ≤ P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0<G then e else 0) (H*S) := by
  intro H r w δ v G K e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear
  let spec := pSpec45
  let τ := S
  have eq : P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
      (if 0<G then e else 0) (H*S) = P.localPrice K r w G e c Λ (H*h) (H*τ)
      n.secondDenominator v δ bc (if 0<G then e else 0) := by
    unfold Weight.score Weight.localPrice τ
    rw [pzero]
    ring
  rw [eq]
  obtain ⟨hH,h16,_,_⟩ := H_properties j hj
  obtain ⟨hc0,hGcase,hG2⟩ := charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩ := wall1_basic pr
  have he : e=0 ∨ e=1 := pr.second_source_simple
  have hi' : 0 ≤ δ := by clear * - hi; omega
  have hz : 0 ≤ n.secondDenominator := pr.second_denominator_nonneg
  have hX : -2*H ≤ H*h := by nlinarith only [hH,hh]
  have hr0 : 0 ≤ r := by
    by_cases h : n.secondNumerator = 0
    · exact (wall1_caseA_bounds pr h).2.1
    have hgp : 0 < n.secondNumerator := by have := pr.second_numerator_nonneg; clear * - this h; omega
    by_cases hd : n.secondNumerator ≤ n.crossPolynomial
    · have := (wall1_caseB_ge pr hgp hd).2.1
      clear * - this hgp hi; omega
    exact (wall1_caseB_lt pr hgp (lt_of_not_ge hd)).2.2.1
  have hv' : v + δ ≤ 1 := by
    by_cases h : v=1
    · have := (hv1 h).1; clear * - this h; omega
    clear * - h hv hi; omega
  have q : Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
    ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - hv hv'; omega,hr0,pr.leading_nonneg,hK,hs,
      fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
      fun h => by
        rcases he with h'|h'
        · rw [h']; exact hr0
        rw [h']; exact he1 h h',
      by unfold r e; clear * - hj; omega⟩
  have so' : 4*v-3*δ+bc ≤ 2*K-w := by
    unfold v δ K w
    linarith only [so,pr.S_eq,pr.det_eq]
  rcases hGcase with h0|hg
  · obtain ⟨_,_,src0,hw,hn,hv3⟩ := wall1_caseA_bounds pr h0
    rw [h0] at q fresh ⊢
    rw [ite_eq_right (lt_irrefl (0:ℤ))]
    have zz := zeroP45 (K-r+w) hH hz hzdiv
      (by linarith only [hb]) hL0 (hh0 h0) fresh
    have mod16 : H%16=0 := Int.emod_eq_zero_of_dvd h16
    have src3 : v=1 → e=0 := by
      intro hx
      have hY := threeSource pr hx
      change n.secondNumerator = 0 at h0
      rw [h0] at hY
      simpa [e] using hY
    exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (zero_gap43 pr h0) hn (fun h => ⟨src3 h,hv3 h⟩) zz
  have gp : 0 < G := by clear * - hH hg; omega
  have zz : n.secondDenominator=0 := by rcases pr.coprime_second with h|h <;> clear * - h gp <;> omega
  have hgh : H ≤ G := by clear * - hH hg; omega
  have mg : 1≤G/H := (Int.le_ediv_iff_mul_le (by omega : 0<H)).mpr (by rw [one_mul]; exact hgh)
  have hm := charge37 hH hGdiv hc hgh
  rw [ite_eq_left gp]
  have he' := src gp
  have ve44 : v=1 → e=1 := by
    intro hx
    have hY := threeSource pr hx
    change 0<n.secondNumerator at gp
    rw [ite_eq_left gp] at hY
    exact hY
  have far : w≤r → (2*G-δ≤r ∨ 2*G+n.leading≤w+r) →
      0 ≤ P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e := by
    intro hw ca
    have py := far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only [hb,zz]) hL0
    exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py (hfar gp)
      (farP45 hH (by linarith only [hb,zz]) mg fresh)
  by_cases hcG : n.secondNumerator ≤ n.crossPolynomial
  · obtain ⟨_,h2g,hw⟩ := wall1_caseB_ge pr gp hcG
    exact far hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩ := wall1_caseB_lt pr gp (lt_of_not_ge hcG)
  by_cases hLf : 0 < n.leading+2*G-w-r
  · obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩ := hnear gp hLf hLs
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
    have haG : G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤G ∧ 2*G≤3*c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
      · exact .inr (.inr ⟨by clear * - hs' hH; omega, by clear * - hs' hH; omega⟩)
    have nw := nearCost hH hGdiv hg (pInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
    have src3 : v=1 → e=1 := by
      intro hx
      have hY := threeSource pr hx
      change 0<n.secondNumerator at gp
      rw [ite_eq_left gp] at hY
      exact hY
    exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => ⟨hv3 h,src3 h⟩⟩ hhL hhX nw
  by_cases hw : w ≤ r
  · exact far hw (Or.inr (by clear * - hLf; omega))
  obtain ⟨_,_,_,_,hcase⟩ := wall1_caseC_dichotomy pr (by clear * - hH hgh; omega) (lt_of_not_ge hw)
  rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
  · have ht : H*b = 4*(K-r+w) := by linarith only [zz,hb]
    have hw' : r < w := lt_of_not_ge hw
    have ht0 : 0 ≤ K-r+w := by clear * - hw' hK hi; omega
    have tm := costMainMult37 hH ht hL0 hh4
    have bt : 0 ≤ b := by by_contra! h'; nlinarith only [ht,ht0,h',hH]
    have lp := pInfo45 mg bt (by omega) fresh
    rw [min_eq_left bt] at lp
    have m2 : 2*H≤G → spec.rest*H ≤ H*τ := by
      intro mg
      have mt : 2 ≤ G/H := (Int.le_ediv_iff_mul_le (by clear * - hH; omega : 0<H)).mpr mg
      nlinarith only [lp.mult mt bt,hH]
    have ch : G-H ≤ c := by
      have m0 : (G/H)%2≤1 := by clear * - hH; omega
      nlinarith only [hc,hH,m0]
    have hm' : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*H≤c ∧ G-H≤c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr (.inl hs'))
      · exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
    refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
      (fun _ => tm.2.imp (fun le => ⟨le,bucket15 hH ht le⟩) id)
      (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_
    intro hq seven
    have bg : 7≤b := by by_contra! h'; nlinarith only [ht,h',hH,seven]
    rcases eq_or_lt_of_le bg with b7|b8
    · have hp : G/H=1 := by rw [hq,Int.ediv_self (by omega : H≠0)]
      have py := (fresh.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
      exact .inl ⟨by rw [←b7] at ht; omega,by nlinarith only [hH,py]⟩
    exact .inr (by nlinarith only [ht,hH,show 8≤b by omega])
  exact False.elim (hLf bad.2.2.2.2.2.1)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfJPApply45

-- Source unit P4532Mid.lean
section UnitOfP4532Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP4532Mid : ValidP45 32 pSpec45 ⟨11285,13476,4681,10029,23816,3586,1021,0,0,0,29516,64774,32357,48517,200⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 32 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 11285*(K-r+w) ≤ 11285*K+13476*r-4681*w-23816*e-29516*v+64774*i-32357*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -13476*(K-r+w)-23816 ≤ 11285*K+13476*r-4681*w-23816*e-29516*v+64774*i-32357*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have hf : 0 ≤ 11285*K+13476*r-4681*w+24701*e-29516*v+64774*i-32357*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo : 32≤H := by clear * - range; omega
    have rhi : H≤32 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤488724*s+508212*a+294684*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤488724*s+508212*a+242337*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤488724*s+508212*a+264510*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤488724*s+508212*a-27837*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤488724*s+508212*a+90336*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤488724*s+508212*a-58011*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+64)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-574776*a+488724*y-10158*H+889236*e-1062576*v+2331864*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+64)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-574776*a+488724*y+76251*H+889236*e-1062576*v+2331864*i-1164852*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+64)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-574776*a+488724*y+134616*H+889236*e-1062576*v+2331864*i-1164852*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤488724*s+508212*a+450645*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤488724*s+508212*a+436818*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-574776*a+488724*y+229155*H+889236*e-1062576*v+2331864*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤488724*s+508212*a+414807*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤488724*s+508212*a+400980*H+1482060*e+183936*v+2420268*i-1452696*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+192)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-574776*a+488724*y+305397*H+889236*e-1062576*v+2331864*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤33855*s+5769*a+25029*y+78426*H+148206*e-41676*v+287079*i-160287*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤33855*s+5769*a+25029*y+79848*H+148206*e-41676*v+287079*i-160287*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP4532Mid

-- Source unit P4532Big.lean
section UnitOfP4532Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP4532Big : ValidP45 32 pSpec45 ⟨31700,42433,13646,27391,74100,12828,1508,0,0,0,88549,194174,97071,0,713⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 32 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 31700*(K-r+w) ≤ 31700*K+42433*r-13646*w-74100*e-88549*v+194174*i-97071*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -42433*(K-r+w)-74100 ≤ 31700*K+42433*r-13646*w-74100*e-88549*v+194174*i-97071*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have hf : 0 ≤ 31700*K+42433*r-13646*w-74100*e-88549*v+194174*i-97071*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo : 32≤H := by clear * - range; omega
    have rhi : H≤32 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1433748*s+1580484*a+1089708*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1433748*s+1580484*a+1057314*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1433748*s+1580484*a+1034760*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1433748*s+1580484*a+146766*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1433748*s+1580484*a+466452*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1433748*s+1580484*a+91818*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+64)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1632456*a+1433748*y+20292*H-2667600*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+64)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1632456*a+1433748*y+328308*H-2667600*e-3187764*v+6990264*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+64)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1632456*a+1433748*y+459600*H-2667600*e-3187764*v+6990264*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤1433748*s+1580484*a+2054850*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1433748*s+1580484*a+1903956*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1632456*a+1433748*y+1086636*H-2667600*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤1433748*s+1580484*a+2124114*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1433748*s+1580484*a+1973220*H-4446000*e+422052*v+7349196*i-4390512*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+192)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1632456*a+1433748*y+1414944*H-2667600*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤95100*s+13224*a+80458*y+365228*H-444600*e-150894*v+879744*i-487326*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤95100*s+13224*a+80458*y+388246*H-444600*e-150894*v+879744*i-487326*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP4532Big

-- Source unit P4564Mid.lean
section UnitOfP4564Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP4564Mid : ValidP45 64 pSpec45 ⟨33870,40247,13390,29474,50517,13139,1897,0,0,0,88549,194158,97071,77366,730⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 64 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 33870*(K-r+w) ≤ 33870*K+40247*r-13390*w-50517*e-88549*v+194158*i-97071*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -40247*(K-r+w)-50517 ≤ 33870*K+40247*r-13390*w-50517*e-88549*v+194158*i-97071*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have hf : 0 ≤ 33870*K+40247*r-13390*w+26849*e-88549*v+194158*i-97071*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo : 64≤H := by clear * - range; omega
    have rhi : H≤64 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1456524*s+1533972*a+861504*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1456524*s+1533972*a+834072*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1456524*s+1533972*a+859080*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1456524*s+1533972*a-44352*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1456524*s+1533972*a+331056*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1456524*s+1533972*a-46776*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1701360*a+1456524*y-37116*H+966564*e-3187764*v+6989688*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+128)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1701360*a+1456524*y+278262*H+966564*e-3187764*v+6989688*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+128)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1701360*a+1456524*y+425412*H+966564*e-3187764*v+6989688*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤1456524*s+1533972*a+1817160*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1456524*s+1533972*a+1710768*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1701360*a+1456524*y+971694*H+966564*e-3187764*v+6989688*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤1456524*s+1533972*a+1795392*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1456524*s+1533972*a+1689000*H+1610940*e+513156*v+7279908*i-4367736*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+384)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1701360*a+1456524*y+1249938*H+966564*e-3187764*v+6989688*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤101610*s+21270*a+73404*y+327690*H+161094*e-124854*v+860118*i-480816*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤101610*s+21270*a+73404*y+340194*H+161094*e-124854*v+860118*i-480816*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP4564Mid

-- Source unit P4564Big.lean
section UnitOfP4564Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP4564Big : ValidP45 64 pSpec45 ⟨56043,67490,20628,48757,123500,21759,3128,0,0,0,147582,323602,161785,0,1209⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 64 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 56043*(K-r+w) ≤ 56043*K+67490*r-20628*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -67490*(K-r+w)-123500 ≤ 56043*K+67490*r-20628*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have hf : 0 ≤ 56043*K+67490*r-20628*w-123500*e-147582*v+323602*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        clear * - h u hkw hc hz bi b0 hi hv he ve lo hiH wr ev
        by_cases vv : v=1
        · by_cases rr : r=33 <;> omega
        by_cases ii : i=1
        · by_cases bb : b=1 <;> first | omega | (by_cases rr : r=31 <;> omega)
        by_cases ee : e=1 <;> first | omega | (by_cases rr : r=33 <;> omega)
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo : 64≤H := by clear * - range; omega
    have rhi : H≤64 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2402448*s+2607084*a+1563348*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2402448*s+2607084*a+1522869*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2402448*s+2607084*a+1567590*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2402448*s+2607084*a+76311*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2402448*s+2607084*a+701352*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2402448*s+2607084*a+80553*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2760156*a+2402448*y+33366*H-4446000*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+128)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2760156*a+2402448*y+555717*H-4446000*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+128)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2760156*a+2402448*y+798960*H-4446000*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤2402448*s+2607084*a+3320445*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2402448*s+2607084*a+3147546*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2760156*a+2402448*y+1799817*H-4446000*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤2402448*s+2607084*a+3445719*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2402448*s+2607084*a+3272820*H-7410000*e+754872*v+12208776*i-7304652*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+384)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2760156*a+2402448*y+2355471*H-4446000*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤168129*s+44361*a+120193*y+606188*H-741000*e-212976*v+1437225*i-802581*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤168129*s+44361*a+120193*y+642754*H-741000*e-212976*v+1437225*i-802581*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP4564Big

-- Source unit P45128Mid.lean
section UnitOfP45128Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45128Mid : ValidP45 128 pSpec45 ⟨22724,26681,8475,19845,49400,8622,1370,0,0,0,59033,129432,64714,56074,479⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 128 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 22724*(K-r+w) ≤ 22724*K+26681*r-8475*w-49400*e-59033*v+129432*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -26681*(K-r+w)-49400 ≤ 22724*K+26681*r-8475*w-49400*e-59033*v+129432*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have hf : 0 ≤ 22724*K+26681*r-8475*w+6674*e-59033*v+129432*i-64714*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo : 128≤H := by clear * - range; omega
    have rhi : H≤128 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤967248*s+1029804*a+581508*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤967248*s+1029804*a+557724*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤967248*s+1029804*a+583380*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤967248*s+1029804*a-15204*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            have e1 : e=1 := by omega
            have i0 : i=0 := by omega
            have b1 : b=0 := by omega
            have sl : 2≤s := by omega
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤967248*s+1029804*a+240372*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤967248*s+1029804*a-13332*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1123164*a+967248*y-6084*H+240264*e-2125188*v+4659552*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+256)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1123164*a+967248*y+200844*H+240264*e-2125188*v+4659552*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+256)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1123164*a+967248*y+301896*H+240264*e-2125188*v+4659552*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤967248*s+1029804*a+1232940*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤967248*s+1029804*a+1172376*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1123164*a+967248*y+665172*H+240264*e-2125188*v+4659552*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤967248*s+1029804*a+1245264*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤967248*s+1029804*a+1184700*H+400440*e+327012*v+4864176*i-2915592*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+768)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1123164*a+967248*y+866016*H+240264*e-2125188*v+4659552*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤68172*s+17322*a+47588*y+224464*H+40044*e-81510*v+572076*i-320112*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤68172*s+17322*a+47588*y+235214*H+40044*e-81510*v+572076*i-320112*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45128Mid

-- Source unit P45128Big.lean
section UnitOfP45128Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45128Big : ValidP45 128 pSpec45 ⟨33663,40454,12666,29315,74100,12995,1917,0,0,0,88549,194158,97071,0,722⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 128 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 33663*(K-r+w) ≤ 33663*K+40454*r-12666*w-74100*e-88549*v+194158*i-97071*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -40454*(K-r+w)-74100 ≤ 33663*K+40454*r-12666*w-74100*e-88549*v+194158*i-97071*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have hf : 0 ≤ 33663*K+40454*r-12666*w-74100*e-88549*v+194158*i-97071*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo : 128≤H := by clear * - range; omega
    have rhi : H≤128 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1445352*s+1556316*a+920532*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1445352*s+1556316*a+891021*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1445352*s+1556316*a+918270*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1445352*s+1556316*a+22359*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            have e1 : e=1 := by omega
            have i0 : i=0 := by omega
            have b1 : b=0 := by omega
            have sl : 2≤s := by omega
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1445352*s+1556316*a+396168*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1445352*s+1556316*a+20097*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1667844*a+1445352*y+5574*H-2667600*e-3187764*v+6989688*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+256)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1667844*a+1445352*y+317505*H-2667600*e-3187764*v+6989688*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+256)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1667844*a+1445352*y+464520*H-2667600*e-3187764*v+6989688*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤1445352*s+1556316*a+1932345*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1445352*s+1556316*a+1829634*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1667844*a+1445352*y+1042665*H-2667600*e-3187764*v+6989688*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤1445352*s+1556316*a+1979691*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1445352*s+1556316*a+1876980*H-4446000*e+468468*v+7313424*i-4378908*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+768)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1667844*a+1445352*y+1360143*H-2667600*e-3187764*v+6989688*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤100989*s+24993*a+72577*y+351386*H-444600*e-127338*v+861981*i-481437*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤100989*s+24993*a+72577*y+370636*H-444600*e-127338*v+861981*i-481437*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45128Big

-- Source unit P45256One.lean
section UnitOfP45256One
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45256One : ValidP45 256 pSpec45 ⟨56911,66622,21058,49596,123500,21848,3300,0,0,0,147582,323602,161785,239118,1214⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 56911*(K-r+w) ≤ 56911*K+66622*r-21058*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -66622*(K-r+w)-123500 ≤ 56911*K+66622*r-21058*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 56911*K+66622*r-21058*w+115618*e-147582*v+323602*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo : 256≤H := by clear * - range; omega
    have rhi : H≤256 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a+1447704*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a+1404237*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a+1465410*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a-34857*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a+609036*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a-17151*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0 : (e=0 ∧ i=0 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=0 ∧ v=0 ∧ b=0) ∨
              (e=1 ∧ i=0 ∧ v=1 ∧ b=0 ∧ a=1) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=1) := by
            by_cases vv : v=1
            · have := va vv; omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> first | omega | (by_cases ss : 2≤s <;> omega))
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2806884*a+2418024*y-14430*H+4162248*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2806884*a+2418024*y+510081*H+4162248*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2806884*a+2418024*y+760056*H+4162248*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤2418024*s+2575932*a+3140805*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2418024*s+2575932*a+2983458*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2806884*a+2418024*y+1699869*H+4162248*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤2418024*s+2575932*a+3184827*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2418024*s+2575932*a+3027480*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1536)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2806884*a+2418024*y+2209887*H+4162248*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤170733*s+44385*a+118449*y+573216*H+693708*e-202560*v+1429413*i-799977*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤170733*s+44385*a+118449*y+601308*H+693708*e-202560*v+1429413*i-799977*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45256One

-- Source unit P45256Two.lean
section UnitOfP45256Two
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45256Two : ValidP45 256 pSpec45 ⟨56911,66622,21058,49596,123500,21848,3300,0,0,0,147582,323602,161785,239118,1214⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 56911*(K-r+w) ≤ 56911*K+66622*r-21058*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -66622*(K-r+w)-123500 ≤ 56911*K+66622*r-21058*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 56911*K+66622*r-21058*w+115618*e-147582*v+323602*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo : 256≤H := by clear * - range; omega
    have rhi : H≤256 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a+1447704*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a+1404237*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a+1465410*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a-34857*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a+609036*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2418024*s+2575932*a-17151*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0 : (e=0 ∧ i=0 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=0 ∧ v=0 ∧ b=0) ∨
              (e=1 ∧ i=0 ∧ v=1 ∧ b=0 ∧ a=1) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=1) := by
            by_cases vv : v=1
            · have := va vv; omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> first | omega | (by_cases ss : 2≤s <;> omega))
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2806884*a+2418024*y-14430*H+4162248*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2806884*a+2418024*y+510081*H+4162248*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2806884*a+2418024*y+760056*H+4162248*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤2418024*s+2575932*a+3140805*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2418024*s+2575932*a+2983458*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2806884*a+2418024*y+1699869*H+4162248*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤2418024*s+2575932*a+3184827*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2418024*s+2575932*a+3027480*H+6937080*e+817176*v+12162048*i-7289076*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1536)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2806884*a+2418024*y+2209887*H+4162248*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤170733*s+44385*a+118449*y+573216*H+693708*e-202560*v+1429413*i-799977*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤170733*s+44385*a+118449*y+601308*H+693708*e-202560*v+1429413*i-799977*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45256Two
