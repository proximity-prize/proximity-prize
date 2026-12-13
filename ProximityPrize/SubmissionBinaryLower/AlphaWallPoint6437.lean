import ProximityPrize.SubmissionBinaryLower.WallNearTiny6438
import ProximityPrize.SubmissionBinaryLower.WallNearLarge6438
import ProximityPrize.SubmissionBinaryLower.WallNearJoint6438
import ProximityPrize.SubmissionBinaryLower.WallNearHigh6438
import ProximityPrize.SubmissionBinaryLower.WallNearSpecial6438
import ProximityPrize.SubmissionBinaryLower.WallZeroTiny6438
import ProximityPrize.SubmissionBinaryLower.WallZeroLarge6438
import ProximityPrize.SubmissionBinaryLower.WallZeroJoint6438
import ProximityPrize.SubmissionBinaryLower.WallZeroHigh6438
import ProximityPrize.SubmissionBinaryLower.WallZeroSpecial6438
import ProximityPrize.SubmissionBinaryLower.WallFarTiny6438
import ProximityPrize.SubmissionBinaryLower.WallFarLarge6438
import ProximityPrize.SubmissionBinaryLower.WallFarJoint6438
import ProximityPrize.SubmissionBinaryLower.WallFarHigh6438
import ProximityPrize.SubmissionBinaryLower.WallFarSpecial6438
import ProximityPrize.SubmissionBinaryLower.WallMainTiny6438
import ProximityPrize.SubmissionBinaryLower.WallMainLarge6438
import ProximityPrize.SubmissionBinaryLower.WallMainJoint6438
import ProximityPrize.SubmissionBinaryLower.WallMainHigh6438
import ProximityPrize.SubmissionBinaryLower.WallMainSpecial6438
import ProximityPrize.SubmissionBinaryLower.LowMainTiny6438
import ProximityPrize.SubmissionBinaryLower.LowMainLarge6438
import ProximityPrize.SubmissionBinaryLower.LowMainJoint6438
import ProximityPrize.SubmissionBinaryLower.LowZero6438
import ProximityPrize.SubmissionBinaryLower.LowFar6438
import ProximityPrize.SubmissionBinaryLower.LowNear6438
import ProximityPrize.SubmissionBinaryLower.AlphaWallExclusions6438
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430
import ProximityPrize.SubmissionBinaryLower.AlphaWallCostMain6437
import ProximityPrize.SubmissionBinaryLower.AlphaWallCostNear6437
import ProximityPrize.SubmissionBinaryLower.PriceZeroLowE37
import ProximityPrize.SubmissionBinaryLower.PriceZeroLowD37
import ProximityPrize.SubmissionBinaryLower.PriceZeroLowZ37
import ProximityPrize.SubmissionBinaryLower.PriceZeroHighE37
import ProximityPrize.SubmissionBinaryLower.PriceZeroHighD37
import ProximityPrize.SubmissionBinaryLower.PriceZeroHighZ37
import ProximityPrize.SubmissionBinaryLower.PriceZeroSpecialE37
import ProximityPrize.SubmissionBinaryLower.PriceZeroSpecialD37
import ProximityPrize.SubmissionBinaryLower.PriceZeroSpecialZ37
import ProximityPrize.SubmissionBinaryLower.PriceFarLowE37
import ProximityPrize.SubmissionBinaryLower.PriceFarLowD37
import ProximityPrize.SubmissionBinaryLower.PriceFarLowZ37
import ProximityPrize.SubmissionBinaryLower.PriceFarHighE37
import ProximityPrize.SubmissionBinaryLower.PriceFarHighD37
import ProximityPrize.SubmissionBinaryLower.PriceFarHighZ37
import ProximityPrize.SubmissionBinaryLower.PriceFarSpecialE37
import ProximityPrize.SubmissionBinaryLower.PriceFarSpecialD37
import ProximityPrize.SubmissionBinaryLower.PriceFarSpecialZ37
import ProximityPrize.SubmissionBinaryLower.PriceNearLowE37
import ProximityPrize.SubmissionBinaryLower.PriceNearLowD37
import ProximityPrize.SubmissionBinaryLower.PriceNearLowZ37
import ProximityPrize.SubmissionBinaryLower.PriceNearHighE37
import ProximityPrize.SubmissionBinaryLower.PriceNearHighD37
import ProximityPrize.SubmissionBinaryLower.PriceNearHighZ37
import ProximityPrize.SubmissionBinaryLower.PriceNearSpecialE37
import ProximityPrize.SubmissionBinaryLower.PriceNearSpecialD37
import ProximityPrize.SubmissionBinaryLower.PriceNearSpecialZ37
import ProximityPrize.SubmissionBinaryLower.PriceMainLowE37
import ProximityPrize.SubmissionBinaryLower.PriceMainLowD37
import ProximityPrize.SubmissionBinaryLower.PriceMainLowZ37
import ProximityPrize.SubmissionBinaryLower.PriceMainHighE37
import ProximityPrize.SubmissionBinaryLower.PriceMainHighD37
import ProximityPrize.SubmissionBinaryLower.PriceMainHighZ37
import ProximityPrize.SubmissionBinaryLower.PriceMainSpecialE37
import ProximityPrize.SubmissionBinaryLower.PriceMainSpecialD37
import ProximityPrize.SubmissionBinaryLower.PriceMainSpecialZ37

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

inductive Piece35 where
  | tiny
  | large
  | joint

def Piece35.valid (pc : Piece35) (H : ℤ) : Prop :=
  match pc with
  | .tiny => H ≤ 128
  | _ => H = 256

def Window6436.score35 (t : Window6436) (pc : Piece35) (d : FifthJet.Branch)
    (K r w G e c L xPrice V z v i b joint : ℤ) : ℤ :=
  match t,d with
  | .low,.e =>
    match pc with
    | .tiny => 188*K+170*r-100*w-101*G-74*e+15*c+11*L+15*xPrice+3*V+12*z-421*v+564*i-89*b
    | .large => 53*K+49*r-29*w-28*G-87*e+5*c+3*L+4*xPrice+1*V+4*z-121*v+111*i
    | .joint => 96*K+93*r-53*w-53*G-172*e+11*c+6*L+7*xPrice+2*V+8*z-223*v+229*i+113*joint
  | .high,.e => 125*K+115*r-68*w-66*G-227*e+11*c+7*L+10*xPrice+2*V+8*z-283*v+302*i
  | .special,.e => 52*K+48*r-28*w-28*G-87*e+5*c+3*L+4*xPrice+1*V-118*v+80*i+115*joint
  | .low,.d =>
    match pc with
    | .tiny => 204*K+147*r-95*w-102*G-59*e+12*c+11*L+18*xPrice+2*V+15*z-415*v+577*i-111*b
    | .large => 184*K+131*r-84*w-92*G-253*e+10*c+10*L+16*xPrice+2*V+14*z-372*v+344*i
    | .joint => 356*K+252*r-164*w-177*G-512*e+20*c+19*L+31*xPrice+4*V+27*z-717*v+696*i+400*joint
  | _,_ => t.score37 d K r w G e c L xPrice V z v i b joint

theorem local_wall1_I_6437 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : Window6436) (bc : ℤ) (d : FifthJet.Branch) (V : ℤ)
    (pc : Piece35) (valid : t=.low → pc.valid ((2^j : ℕ) : ℤ))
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
    FifthJet.Local d (G/H) b 0 (Λ/H) V →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Local d (G/H) b ν (Λ/H) V) →
    0 ≤ t.score35 pc d K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0<G then e else 0) := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp lp hnear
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
  have vl := lower37 hH lp
  rcases hGcase with h0|hg
  · obtain ⟨_,_,src0,hw,hn,hv3⟩ := wall1_caseA_bounds pr h0
    rw [h0] at q lp ⊢
    rw [if_neg (by omega : ¬ (0:ℤ)<0)]
    have zz := costZero37 H b Λ h _ (K-r+w) V d hH hz hzdiv
      (by linarith only [hb]) hL0 (hh0 h0) (hp h0) lp
    have mod16 : H%16=0 := by omega
    cases t <;> cases d
    · cases pc
      · exact q.zero36_tiny_e (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) (valid rfl) range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
      · exact q.zero36_large_e (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) (valid rfl) range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
      · exact q.zero36_joint_e (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) (valid rfl) range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
    · cases pc
      · exact q.zero37_tiny34_d (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) range (valid rfl) bc0 bci so' src0 hz (fun h => by cases h) mod16 hw hn hv3 zz vl
      · exact q.zero37_large34_d (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) range (valid rfl) bc0 bci so' src0 hz (fun h => by cases h) mod16 hw hn hv3 zz vl
      · have ans := q.zero37_joint34_d (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) range (valid rfl) bc0 bci so' src0 hz (fun h => by cases h) mod16 hw hn hv3 zz vl
        simp only [Window6436.score35]
        linarith only [ans]
    · exact q.zero37_low_z range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
    · exact q.zero36_high_e (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
    · exact q.zero37_high_d (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
    · exact q.zero37_high_z range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
    · exact q.zero36_special_e (fun h he => by have := wall_zero_direction6438 pr h h0 he; unfold w r; omega) range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
    · exact q.zero37_special_d range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
    · exact q.zero37_special_z range bc0 bci so' src0 hz hsp mod16 hw hn hv3 zz vl
  have gp : 0 < G := by omega
  have zz : n.secondDenominator=0 := by rcases pr.coprime_second with h|h <;> omega
  have hgh : H ≤ G := by omega
  have hm := charge37 hH hGdiv hc hgh
  rw [if_pos gp]
  have he' := src gp
  have far : w≤r → (2*G-δ≤r ∨ 2*G+n.leading≤w+r) →
      0 ≤ t.score35 pc d K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc e := by
    intro hw ca
    cases t <;> cases d
    · cases pc
      · exact q.far36_tiny_e (fun h => wall_three_source6438 pr h gp) hm (valid rfl) range bc0 bci so' he' hz hgh hw ca vl
      · exact q.far36_large_e (fun h => wall_three_source6438 pr h gp) hm (valid rfl) range bc0 bci so' he' hz hgh hw ca vl
      · exact q.far36_joint_e (fun h => wall_three_source6438 pr h gp) hm (valid rfl) range bc0 bci so' he' hz hgh hw ca vl
    · cases pc
      · exact q.far37_tiny34_d (fun h => wall_three_source6438 pr h gp) hm range (valid rfl) bc0 bci so' he' hz hgh hw ca vl
      · exact q.far37_large34_d (fun h => wall_three_source6438 pr h gp) hm range (valid rfl) bc0 bci so' he' hz hgh hw ca vl
      · have ans := q.far37_joint34_d (fun h => wall_three_source6438 pr h gp) hm range (valid rfl) bc0 bci so' he' hz hgh hw ca vl
        simp only [Window6436.score35]
        linarith only [ans]
    · exact q.far37_low_z range bc0 bci so' he' hz hgh hw ca vl
    · exact q.far36_high_e (fun h => wall_three_source6438 pr h gp) hm range bc0 bci so' he' hz hgh hw ca vl
    · exact q.far37_high_d (fun h => wall_three_source6438 pr h gp) hm range bc0 bci so' he' hz hgh hw ca vl
    · exact q.far37_high_z range bc0 bci so' he' hz hgh hw ca vl
    · exact q.far36_special_e (fun h => wall_three_source6438 pr h gp) hm range bc0 bci so' he' hz hgh hw ca vl
    · exact q.far37_special_d range bc0 bci so' he' hz hgh hw ca vl
    · exact q.far37_special_z range bc0 bci so' he' hz hgh hw ca vl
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
    have haG : G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤G ∧ 2*G≤3*c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr ⟨by omega,hs'.2⟩)
      · exact .inr (.inr ⟨by omega,by omega⟩)
    have nw := costNear37 hH hGdiv hg lnear hb0 hν hwit hΛ hx hx4
    cases t <;> cases d
    · cases pc
      · exact q.near36_tiny_e (fun h => wall_three_source6438 pr h gp) (valid rfl) range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw vl
      · exact q.near36_large_e (fun h => wall_three_source6438 pr h gp) (valid rfl) range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw vl
      · exact q.near36_joint_e (fun h => wall_three_source6438 pr h gp) (valid rfl) range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw vl
    · cases pc
      · exact q.near37_tiny34_d (fun h => wall_three_source6438 pr h gp) range (valid rfl) bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (detNear37 hH lnear hb0) vl
      · exact q.near37_large34_d (fun h => wall_three_source6438 pr h gp) range (valid rfl) bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (detNear37 hH lnear hb0) vl
      · have ans := q.near37_joint34_d (fun h => wall_three_source6438 pr h gp) range (valid rfl) bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (detNear37 hH lnear hb0) vl
        simp only [Window6436.score35]
        linarith only [ans]
    · exact q.near37_low_z range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (fun hq => ⟨(zlog37 hH lnear hq).1 hhL,(zlog37 hH lnear hq).2⟩) vl
    · exact q.near36_high_e (fun h => wall_three_source6438 pr h gp) range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw vl
    · exact q.near37_high_d (fun h => wall_three_source6438 pr h gp) range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (detNear37 hH lnear hb0) vl
    · exact q.near37_high_z range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (fun hq => ⟨(zlog37 hH lnear hq).1 hhL,(zlog37 hH lnear hq).2⟩) vl
    · exact q.near36_special_e (fun h => wall_three_source6438 pr h gp) range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw vl
    · exact q.near37_special_d range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (detNear37 hH lnear hb0) vl
    · exact q.near37_special_z range bc0 bci so' he' hz haG hkw h3w hv3 hhL hhX nw (fun hq => ⟨(zlog37 hH lnear hq).1 hhL,(zlog37 hH lnear hq).2⟩) vl
  by_cases hw : w ≤ r
  · exact far hw (Or.inr (by omega))
  obtain ⟨_,_,_,_,hcase⟩ := wall1_caseC_dichotomy pr (by omega) (by omega)
  rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
  · have ht : H*b = 4*(K-r+w) := by linarith only [zz,hb]
    have hw' : r < w := by omega
    have ht0 : 0 ≤ K-r+w := by omega
    have tm := costMainMult37 hH ht hL0 hh4
    have m2 : 2*H≤G → -2*H ≤ H*V := multiLower37 hH lp
    cases t <;> cases d
    · cases pc
      · exact q.main36_tiny_e (fun h => wall_three_source6438 pr h gp) (valid rfl) range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
          (fun hq => costMain37_e hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
      · exact q.main36_large_e (fun h => wall_three_source6438 pr h gp) (valid rfl) range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
          (fun hq => costMain37_e hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
      · exact q.main36_joint_e (fun h => wall_three_source6438 pr h gp) (valid rfl) range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
          (fun hq => costMain37_e hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
    · cases pc
      · exact q.main37_tiny34_d (by omega) (fun h => wall_three_source6438 pr h gp) range (valid rfl) bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
          (fun hq => costMain37_d hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
      · exact q.main37_large34_d (by omega) (fun h => wall_three_source6438 pr h gp) range (valid rfl) bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
          (fun hq => costMain37_d hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
      · have ans := q.main37_joint34_d (by omega) (fun h => wall_three_source6438 pr h gp) range (valid rfl) bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
          (fun hq => costMain37_d hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
        simp only [Window6436.score35]
        linarith only [ans]
    · exact q.main37_low_z range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
        (fun hq => costMain37_z hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
    · exact q.main36_high_e (by omega) (fun h => wall_three_source6438 pr h gp) range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
        (fun hq => costMain37_e hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
    · exact q.main37_high_d (by omega) (fun h => wall_three_source6438 pr h gp) range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
        (fun hq => costMain37_d hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
    · exact q.main37_high_z range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
        (fun hq => costMain37_z hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
    · exact q.main36_special_e (fun h => wall_three_source6438 pr h gp) range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
        (fun hq => costMain37_e hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
    · exact q.main37_special_d range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
        (fun hq => costMain37_d hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
    · exact q.main37_special_z range bc0 bci so' he' hz hm hw' hwr h2r h5 m2 (fun _ => tm.1) (fun _ => tm.2)
        (fun hq => costMain37_z hH ht ht0 hL0 hh4 (hh1 hq) lp hq) vl
  have := bad.2.2.2.2.2.1
  omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
