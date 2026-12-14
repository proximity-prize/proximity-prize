import ProximityPrize.SubmissionBinaryLower.AlphaApply43
import ProximityPrize.SubmissionBinaryLower.JVP45
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430

-- Source unit JPCost45.lean
section UnitOfJPCost45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial


def pSpec45 : Spec := ⟨-9,0,0,-5,-5,-6,0,14,-8,-9,-6,-7,-2,-1,-6,-9,-3,false,6,3⟩
variable {m b ν y z H G L h K r w a i : ℤ}

theorem condenseP45 (tab : TableP45 m z b ν y) (lo : min 0 b≤ν) :
    TableP45 m z b (min 0 b) y := by
  obtain ⟨a,b0,c,d⟩ := tab
  refine ⟨a,b0,fun h => ?_,fun h => by have := d h; omega⟩
  obtain ⟨l,r,s,t,u,v,w,f,_⟩ := c h
  exact ⟨l,r,s,t,u,v,w,f,by omega⟩

theorem pInfo45 (hm : 1≤m) (hb : 0≤b) (hn : 0≤ν)
    (p : TableP45 m z b ν y) : Info pSpec45 m b ν y z := by
  obtain ⟨_,_,simple,multi⟩ := p
  have rest : 2≤m → -3+3*ν≤y := by intro h; have := multi h; omega
  have floor : -9 ≤ y := by
    rcases eq_or_lt_of_le hm with h|h
    · have := (simple h.symm).1; omega
    · have := rest (by omega); omega
  constructor <;> (try simp only [pSpec45]) <;> try omega
  all_goals try exact Or.inl trivial
  all_goals
    intro h
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,hZ⟩ := simple h
    first | omega | (intro hh; exact ⟨h6 hh,trivial⟩)

def ZeroP45 (H t L xT yT : ℤ) : Prop :=
  (t=0 ∧ 0≤L ∧ 0≤xT ∧ 0≤yT) ∨ (H≤4*t ∧ -5*(4*t)≤yT) ∨ (4*t≤ -H ∧ 5*(4*t)≤yT)

theorem zeroP45 (t : ℤ) (hH : 16≤H) (hz : 0≤z) (hd : H∣z) (hb : H*b=4*(z+t))
    (hL0 : b%2=0 → 0 ≤ L) (hh4 : 4∣b → 0≤h)
    (p : TableP45 (0/H) (z/H) b (min 0 b) y) : ZeroP45 H t L (H*h) (H*y) := by
  obtain ⟨s,rfl⟩ := hd
  have hn : 0≤s := by by_contra! h; nlinarith
  rw [Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega : H≠0)] at p
  let v := b-4*s
  have hv : H*v=4*t := by unfold v; linarith
  have big : -5*|v| ≤ y := by
    by_cases h : s=0
    · subst s; simpa [v] using (p.1 rfl rfl)
    have h1 := p.2.1 rfl (by omega)
    unfold v
    rw [abs_eq_max_neg]; omega
  rcases (show v=0 ∨ 1≤v ∨ v≤ -1 by omega) with x|x|x
  · have hb4 : 4∣b := ⟨s,by unfold v at x; omega⟩
    have hl := hL0 (by omega)
    have hx := hh4 hb4
    have hy : 0≤y := by rw [x] at big; norm_num at big; omega
    rw [x,mul_zero] at hv
    exact .inl ⟨by omega,hl,mul_nonneg (by omega) hx,mul_nonneg (by omega) hy⟩
  · rw [abs_of_pos (by omega : 0<v)] at big
    exact .inr (.inl ⟨by nlinarith only [hH,hv,x],by nlinarith only [hH,big,hv]⟩)
  · rw [abs_of_neg (by omega : v<0)] at big
    exact .inr (.inr ⟨by nlinarith only [hH,hv,x],by nlinarith only [hH,big,hv]⟩)

def FarP45 (H t yT : ℤ) : Prop :=
  (4*t≤ -H ∧ 3*(4*t)-9*H≤yT) ∨ (0≤4*t ∧ -9*H≤yT)

theorem farP45 {t : ℤ} (hH : 16≤H) (hb : H*b=4*t)
    (hm : 1≤m) (p : TableP45 m z b (min 0 b) y) : FarP45 H t (H*y) := by
  have h : -9+3*min 0 b≤y := by
    rcases eq_or_lt_of_le hm with h|h
    · have := (p.2.2.1 h.symm).1; omega
    have := p.2.2.2 (by omega); omega
  by_cases hn : b≤ -1
  · have hh : -9+3*b≤y := by omega
    exact .inl ⟨by nlinarith only [hH,hb,hn],by nlinarith only [hH,hb,hh]⟩
  · have hh : -9≤y := by omega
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
    (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -7*H≤yT) ∨ 8*H≤4*(K-r+w)) →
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
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    FifthJet.Trial.TableP45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Trial.TableP45 (G/H) (n.secondDenominator/H) b ν S) →
    0 ≤ P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0<G then e else 0) (H*S) := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear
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
    exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py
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
      have py := (fresh.2.2.1 hp).2.2.2.2.2.2.2.1 b7.symm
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

theorem Point39.validP4532Mid : ValidP45 32 pSpec45 ⟨5652,6715,2774,4563,11470,805,518,0,0,0,14758,32373,16178,23821,179⟩ := by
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
    have pos : 5652*(K-r+w) ≤ 5652*K+6715*r-2774*w-11470*e-14758*v+32373*i-16178*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -6715*(K-r+w)-11470 ≤ 5652*K+6715*r-2774*w-11470*e-14758*v+32373*i-16178*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · by_cases vv : v=1
      · have := hv3 vv
        omega
      by_cases ii : i=1
      · have := src ii
        omega
      by_cases ee : e=1
      · by_cases eq : 4*(K-r+w)= -H
        · by_cases wd : w<0
          · have := hn wd
            omega
          omega
        omega
      omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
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
    rcases hY with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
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
    have hf : 0 ≤ 5652*K+6715*r-2774*w+12351*e-14758*v+32373*i-16178*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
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
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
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
    have cutU : 0≤249516*s+242988*a+30804*H+741060*e+112584*v+1193832*i-721164*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-303336*a+249516*y+20412*H+444636*e-531288*v+1165428*i-582408*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤312*a+13326*y+12480*H+74106*e-20724*v+143370*i-80112*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤249516*s+242988*a-13998*H+741060*e+112584*v+1193832*i-721164*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤249516*s+242988*a-29514*H+741060*e+112584*v+1193832*i-721164*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+64)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-303336*a+249516*y-5364*H+444636*e-531288*v+1165428*i-582408*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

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

theorem Point39.validP4532Big : ValidP45 32 pSpec45 ⟨10989,13720,5343,8310,24700,2003,522,0,0,0,29516,64722,32357,0,445⟩ := by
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
    have pos : 10989*(K-r+w) ≤ 10989*K+13720*r-5343*w-24700*e-29516*v+64722*i-32357*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -13720*(K-r+w)-24700 ≤ 10989*K+13720*r-5343*w-24700*e-29516*v+64722*i-32357*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · by_cases vv : v=1
      · have := hv3 vv
        omega
      by_cases ii : i=1
      · have := src ii
        omega
      by_cases ee : e=1
      · by_cases eq : 4*(K-r+w)= -H
        · by_cases wd : w<0
          · have := hn wd
            omega
          omega
        omega
      omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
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
    rcases hY with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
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
    have hf : 0 ≤ 10989*K+13720*r-5343*w-24700*e-29516*v+64722*i-32357*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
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
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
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
    have cutU : 0≤492492*s+497556*a+31437*H-1482000*e+199008*v+2405844*i-1448928*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-587952*a+492492*y+71295*H-889200*e-1062576*v+2329992*i-1164852*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤909*a+27137*y+61858*H-148200*e-45228*v+289431*i-161175*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+64)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-587952*a+492492*y+7206*H-889200*e-1062576*v+2329992*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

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

theorem Point39.validP4564Mid : ValidP45 64 pSpec45 ⟨11381,13328,5493,8738,15056,1976,650,0,0,0,29516,64722,32357,22887,439⟩ := by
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
    have pos : 11381*(K-r+w) ≤ 11381*K+13328*r-5493*w-15056*e-29516*v+64722*i-32357*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -13328*(K-r+w)-15056 ≤ 11381*K+13328*r-5493*w-15056*e-29516*v+64722*i-32357*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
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
    rcases hY with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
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
    have hf : 0 ≤ 11381*K+13328*r-5493*w+7831*e-29516*v+64722*i-32357*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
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
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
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
    have cutU : 0≤498996*s+484548*a+77004*H+469860*e+225024*v+2386332*i-1442424*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-607464*a+498996*y+51471*H+281916*e-1062576*v+2329992*i-1164852*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤1185*a+26261*y+45478*H+46986*e-40524*v+285903*i-159999*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤498996*s+484548*a-14913*H+469860*e+225024*v+2386332*i-1442424*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤498996*s+484548*a-14439*H+469860*e+225024*v+2386332*i-1442424*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+128)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-607464*a+498996*y-11754*H+281916*e-1062576*v+2329992*i-1164852*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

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

theorem Point39.validP4564Big : ValidP45 64 pSpec45 ⟨78642,94291,36407,60420,172900,13642,4499,0,0,0,206615,453030,226499,0,3032⟩ := by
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
    have pos : 78642*(K-r+w) ≤ 78642*K+94291*r-36407*w-172900*e-206615*v+453030*i-226499*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -94291*(K-r+w)-172900 ≤ 78642*K+94291*r-36407*w-172900*e-206615*v+453030*i-226499*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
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
    rcases hY with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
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
    have hf : 0 ≤ 78642*K+94291*r-36407*w-172900*e-206615*v+453030*i-226499*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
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
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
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
    have cutU : 0≤3455784*s+3464412*a+110454*H-10374000*e+1426236*v+16814448*i-10134156*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-4141764*a+3455784*y+44676*H-6224400*e-7438140*v+16309080*i-8153964*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤17484*a+182754*y+397662*H-1037400*e-295986*v+2010402*i-1123068*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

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

theorem Point39.validP45128Mid : ValidP45 128 pSpec45 ⟨57084,66421,26393,44221,123500,9644,3556,0,0,0,147582,323574,161785,146513,2143⟩ := by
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
    have pos : 57084*(K-r+w) ≤ 57084*K+66421*r-26393*w-123500*e-147582*v+323574*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -66421*(K-r+w)-123500 ≤ 57084*K+66421*r-26393*w-123500*e-147582*v+323574*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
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
    rcases hY with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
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
    have hf : 0 ≤ 57084*K+66421*r-26393*w+23013*e-147582*v+323574*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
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
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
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
    have cutU : 0≤2483784*s+2442732*a+432516*H+1380780*e+1080216*v+11963088*i-7223316*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-3005172*a+2483784*y+293508*H+828468*e-5312952*v+11648664*i-5824260*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤12894*a+128544*y+241746*H+138078*e-200484*v+1427688*i-799458*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤2483784*s+2442732*a-38112*H+1380780*e+1080216*v+11963088*i-7223316*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤2483784*s+2442732*a-37896*H+1380780*e+1080216*v+11963088*i-7223316*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-3005172*a+2483784*y-15084*H+828468*e-5312952*v+11648664*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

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

theorem Point39.validP45128Big : ValidP45 128 pSpec45 ⟨79435,93526,36571,61104,172900,13704,4626,0,0,0,206615,453058,226499,0,3046⟩ := by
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
    have pos : 79435*(K-r+w) ≤ 79435*K+93526*r-36571*w-172900*e-206615*v+453058*i-226499*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -93526*(K-r+w)-172900 ≤ 79435*K+93526*r-36571*w-172900*e-206615*v+453058*i-226499*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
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
    rcases hY with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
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
    have hf : 0 ≤ 79435*K+93526*r-36571*w-172900*e-206615*v+453058*i-226499*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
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
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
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
    have cutU : 0≤3467604*s+3442452*a+684036*H-10374000*e+1473516*v+16780668*i-10122336*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-4176216*a+3467604*y+453309*H-6224400*e-7438140*v+16310088*i-8153964*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤18879*a+180759*y+376920*H-1037400*e-286470*v+2003433*i-1120689*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤3467604*s+3442452*a+34953*H-10374000*e+1473516*v+16780668*i-10122336*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤3467604*s+3442452*a+46959*H-10374000*e+1473516*v+16780668*i-10122336*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-4176216*a+3467604*y+14586*H-6224400*e-7438140*v+16310088*i-8153964*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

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

theorem Point39.validP45256One : ValidP45 256 pSpec45 ⟨34356,39745,15769,26495,74100,5895,2039,0,0,0,88549,194142,97071,148200,1310⟩ := by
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
    have pos : 34356*(K-r+w) ≤ 34356*K+39745*r-15769*w-74100*e-88549*v+194142*i-97071*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -39745*(K-r+w)-74100 ≤ 34356*K+39745*r-15769*w-74100*e-88549*v+194142*i-97071*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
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
    rcases hY with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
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
    have hf : 0 ≤ 34356*K+39745*r-15769*w+74100*e-88549*v+194142*i-97071*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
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
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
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
    have cutU : 0≤1490712*s+1464636*a+262308*H+4446000*e+649908*v+7176384*i-4333548*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1804500*a+1490712*y+179508*H+2667600*e-3187764*v+6989112*i-3494556*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤8454*a+76672*y+150794*H+444600*e-119022*v+855648*i-479358*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤1490712*s+1464636*a-23016*H+4446000*e+649908*v+7176384*i-4333548*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤1490712*s+1464636*a-11448*H+4446000*e+649908*v+7176384*i-4333548*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-1804500*a+1490712*y-9132*H+2667600*e-3187764*v+6989112*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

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

theorem Point39.validP45256Two : ValidP45 256 pSpec45 ⟨34356,39745,15769,26495,74100,5895,2039,0,0,0,88549,194142,97071,148200,1310⟩ := by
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
    have pos : 34356*(K-r+w) ≤ 34356*K+39745*r-15769*w-74100*e-88549*v+194142*i-97071*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -39745*(K-r+w)-74100 ≤ 34356*K+39745*r-15769*w-74100*e-88549*v+194142*i-97071*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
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
    rcases hY with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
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
    have hf : 0 ≤ 34356*K+39745*r-15769*w+74100*e-88549*v+194142*i-97071*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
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
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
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
    have cutU : 0≤1490712*s+1464636*a+262308*H+4446000*e+649908*v+7176384*i-4333548*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1804500*a+1490712*y+179508*H+2667600*e-3187764*v+6989112*i-3494556*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤8454*a+76672*y+150794*H+444600*e-119022*v+855648*i-479358*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤1490712*s+1464636*a-23016*H+4446000*e+649908*v+7176384*i-4333548*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤1490712*s+1464636*a-11448*H+4446000*e+649908*v+7176384*i-4333548*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-1804500*a+1490712*y-9132*H+2667600*e-3187764*v+6989112*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45256Two
