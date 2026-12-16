import ProximityPrize.SubmissionBinaryLower.PackOfFourthTNormalize47

-- Source unit FourthTPriceApply47.lean
section UnitOfFourthTPriceApply47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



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


theorem TPoint47.price {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
    (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n) : MovePrice47 0 d kind n := by
  intro j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp
  intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb₀ hL hL0 hh hh0 hh4 hh1 fresh hnear
  let r:=r₀-3*d+d%2
  let w:=w₀-d+d%2
  let K:=K₀-2*d
  let a:=n.leading-4*d+2*(d%2)
  have sh:=raw.normalize pr
  have v0 : v=0 := raw.three
  have hb : H*b=4*(n.secondDenominator+K-r+w) := by
    unfold K r w
    linarith only [hb₀]
  suffices hh : 0 ≤ P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
      (if 0< G then e else 0) (H*S) by
    have le:=mul_nonneg (sub_nonneg.mpr plus.2.2)
      (show 0≤ d-d%2 by have :=raw.pos; omega)
    unfold Weight.score K r w at hh
    unfold Weight.score
    linarith only [le,hh]
  let spec := gSpec45
  let τ := S
  have eq : P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
      (if 0< G then e else 0) (H*S) = P.localPrice K r w G e c Λ (H*h) (H*τ)
      n.secondDenominator v δ bc (if 0< G then e else 0) := by
    unfold Weight.score Weight.localPrice τ
    rw [pzero]
    ring
  rw [eq]
  obtain ⟨hH,h16,_,_⟩ := H_properties j hj
  obtain ⟨hc0,hGcase,hG2⟩ := charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc

  have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
  have he : e=0 ∨ e=1 := pr.second_source_simple
  have hi : δ=0 ∨ δ=1 := sh.low
  have hi' : 0 ≤ δ := by omega
  have hz : 0 ≤ n.secondDenominator := pr.second_denominator_nonneg
  have hX : -2*H ≤ H*h := by nlinarith only [hH,hh]
  have v1 : v=1 → False := by omega
  have q : Point6435 K r w e v δ a H G c Λ (H*h) :=
    ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - v0 hi; omega,hr0,sh.lead,hK,hs,
      fun h => (v1 h).elim,fun _ => by have par:=sh.parity; clear * - par he hr0; omega, sh.parity⟩
  have so' : 4*v-3*δ+bc ≤ 2*K-w := raw.so pr bc bci bcz
  rcases hGcase with h0|hg
  · obtain ⟨hw,gap,hn⟩ := sh.atZero h0
    rw [h0] at q fresh ⊢
    rw [ite_eq_right (lt_irrefl (0:ℤ))]
    have zz := zero45 (K-r+w) hH hz hzdiv
      (by linarith only [hb]) hL0 (hh0 h0) fresh
    have mod16 : H%16=0 := Int.emod_eq_zero_of_dvd h16

    exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h => (v1 h).elim) zz
  have gp : 0 < G := by clear * - hH hg; omega
  have zz : n.secondDenominator=0 := by rcases pr.coprime_second with h|h <;> clear * - h gp <;> omega
  have hgh : H ≤ G := by clear * - hH hg; omega
  have mg : 1≤ G/H := (Int.le_ediv_iff_mul_le (by omega : 0< H)).mpr (by rw [one_mul]; exact hgh)
  have hm := charge37 hH hGdiv hc hgh
  rw [ite_eq_left gp]

  have he' := sh.pos gp
  have ve44 : v=1 → e=1 := fun h => (v1 h).elim
  have far : w≤ r → (2*G-δ≤ r ∨ 2*G+a≤ w+r) →
      0 ≤ P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e := by
    intro hw ca
    have py := far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only [hb,zz]) hL0
    exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm; omega) hw ca py
      (far45 hH (by linarith only [hb,zz]) mg fresh)
  by_cases hcG : n.secondNumerator ≤ n.crossPolynomial

  · obtain ⟨h2g,hw⟩ := sh.atFar gp hcG
    exact far hw (Or.inl h2g)
  have hLs:= (wall1_caseB_lt pr gp (lt_of_not_ge hcG)).2.2.2.1
  by_cases hLf : 0 < a+2*G-w-r
  · have eq : n.leading+2*G-w₀-r₀=a+2*G-w-r := by unfold a w r; ring
    rw [eq] at hnear
    obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩ := hnear gp hLf hLs
    have hkw : K = r-w := by rw [hb0,zz] at hb; linarith only [hb]
    have h3w : 3*w ≤ 2*r+3*δ-4*v := by
      rw [v0,mul_zero,sub_zero]
      exact sh.atNear gp (lt_of_not_ge hcG) hkw
    have hwit : 4*(a+2*G-w-r) ≤ H*ν ∨ 4*G-2*(r+δ) ≤ H*ν := by
      have := pr.first_denominator_nonneg
      have := sh.first
      rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
      · rw [h.1] at hMin
        exact Or.inl hMin
      rw [h.1] at hMin
      right
      linarith only [sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
    have hhL : 0 ≤ Λ := hL0 (by rw [hb0]; decide)
    have hhX : -H ≤ H*h := by nlinarith only [hH,hh4 (by rw [hb0]; exact dvd_zero 4)]
    have haG : G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
      · exact .inr (.inr ⟨by clear * - hs' hH; omega, by clear * - hs' hH; omega⟩)
    have nw := nearCost hH hGdiv hg (gInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4

    exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => (v1 h).elim⟩ hhL hhX nw
  by_cases hw : w ≤ r
  · exact far hw (Or.inr (by clear * - hLf; omega))
  obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
  have h2r : w≤2*r+δ-4*v := by rw [v0,mul_zero,sub_zero]; exact h2r₀
  · have ht : H*b = 4*(K-r+w) := by linarith only [zz,hb]
    have hw' : r < w := lt_of_not_ge hw
    have ht0 : 0 ≤ K-r+w := by clear * - hw' hK hi; omega
    have tm := costMainMult37 hH ht hL0 hh4
    have bt : 0 ≤ b := by by_contra! h'; nlinarith only [ht,ht0,h',hH]
    have lp := gInfo45 mg bt (by omega) fresh
    rw [min_eq_left bt] at lp
    have m2 : 2*H≤ G → spec.rest*H ≤ H*τ := by
      intro mg
      have mt : 2 ≤ G/H := (Int.le_ediv_iff_mul_le (by clear * - hH; omega : 0< H)).mpr mg
      nlinarith only [lp.mult mt bt,hH]
    have ch : G-H ≤ c := by
      have m0 : (G/H)%2≤1 := by clear * - hH; omega
      nlinarith only [hc,hH,m0]
    have hm' : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr (.inl hs'))
      · exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
    refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
      (fun _ => tm.2.imp (fun le => ⟨le,bucket15 hH ht le⟩) id)
      (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_
    intro hq seven
    have bg : 7≤ b := by by_contra! h'; nlinarith only [ht,h',hH,seven]
    rcases eq_or_lt_of_le bg with b7|b8
    · have hp : G/H=1 := by rw [hq,Int.ediv_self (by omega : H≠0)]
      have py := (fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
      exact .inl ⟨by rw [←b7] at ht; omega,by nlinarith only [hH,py]⟩
    exact .inr (by nlinarith only [ht,hH,show 8≤ b by omega])

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTPriceApply47

-- Source unit FourthMoveCharge47.lean
section UnitOfFourthMoveCharge47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



def MoveCharge47 (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) : Prop := ∀
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : ℤ) (bc : ℤ) (V : ℤ)
    (S : ℤ) (P : Weight) (pzero : P.V=0) (val : Valid45 t gSpec45 P) (plus:0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B)
    (range : Range43 t ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance) (bcz:kind=.zero → bc=0)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t= -512 → n.secondDenominator=0),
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
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
    0 ≤ P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)


theorem MovePrice47.charge {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (pr:MovePrice47 db dt kind n) : MoveCharge47 db (2*dt) kind n := by
  intro j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp
  simpa only [mul_add,sub_add_eq_sub_sub] using
    pr j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp

theorem Point39.move_full47 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (db:ℤ) (raw:MoveRaw47 db kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : ℤ) (bc : ℤ) (V : ℤ)
    (S : ℤ) (P : Weight) (pzero : P.V=0) (val : Valid45 t gSpec45 P) (plus:0≤ P.A ∧ 0≤ P.B)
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
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
    0 ≤ P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S) := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear

  obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K-2*db=_ at dK
  change r-db=_ at dr
  change w+db=_ at dw
  change e=0 at de
  have d0 : δ=0 := raw.low
  have v0 : v=0 := raw.three
  have g0 : G=0 := raw.noG
  have i0 : bc=0 := by change bc≤δ at bci;omega
  have h0 := hh0 g0
  rw [g0] at fresh hc
  rw [dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=H_properties j hj
  change 16≤ H at hH
  change 16∣H at h16
  have c0 : c=0 := by simpa using hc
  have hX : -2*H≤ H*h := by nlinarith only [hH,hh]
  have q : Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h) :=
    ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  have zz:=zero45 (0-0+0) hH hzd hzdiv
    (by linarith only [hb,dK,dr,dw]) hL0 h0 fresh
  have v := val.zero (b:=0) q range (by decide) (by decide) (by decide)
    (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
    (by decide) (by decide) zz

  simp only [Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only [v]

theorem MoveRaw47.charge {db:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (raw:MoveRaw47 db kind n) (pr:TerminalPointRows kind n) : MoveCharge47 db n.leading kind n := by
  intro j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp
  exact Point39.move_full47 pr db raw j hj b Λ h c t bc V S P pzero val
    ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}



def MoveAt48 (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) : Prop :=
  (db=0 ∧ dt=0) ∨ (dt=n.leading ∧ MoveRaw47 db kind n) ∨
    (db=0 ∧ ∃d B m:ℤ, dt=2*d ∧ TPoint47 d kind n B m)

theorem MoveAt48.charge {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (a:MoveAt48 db dt kind n) (pr:TerminalPointRows kind n) : MoveCharge47 db dt kind n := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,d,B,m,rfl,h⟩
  · simpa only [mul_zero] using (MovePrice47.free pr).charge
  · exact h.charge pr
  · exact (h.price pr).charge

def ChargeSupport47 (data:A.TerminalData B r) (cut pole:K[X]) : Prop :=
  ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind), TerminalSiteAt D x kind →
    TerminalPointRows kind (data.pointNumbers x m) →
    MoveAt48 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m)


theorem freeSupport48 (data:A.TerminalData B r) : ChargeSupport47 data 1 1 := by
  intro x m kind _ _
  left
  rw [map_one,map_one,ord_one]
  exact ⟨rfl,rfl⟩

end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthMoveCharge47
