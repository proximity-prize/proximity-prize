import ProximityPrize.SubmissionBinaryLower.Sphere51Free
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
import ProximityPrize.SubmissionBinaryLower.Sphere51Pay
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
def MoveCharge51 (db dt d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:= ∀
    (j:ℕ) (hj:4≤j)
    (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
    (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:Valid51 t gSpec45 P Q) (plus:0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B)
    (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero→bc=0)
    (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
    (hsp:t= -512→n.secondDenominator=0),
    let H:ℤ:=((2^j:ℕ):ℤ)
    let r:=2*n.terminalDenominator+n.finalSource
    let w:=n.secondNumerator - n.firstDirection
    let δ:=kind.lowAllowance
    let v:=kind.threeCredit
    let G:=n.secondNumerator
    let K:=n.determinantRoot
    let e:=n.finalSource
    H ∣ G→H ∣ n.secondDenominator →
    c=G - H*((G/H) % 2) →
    H*b=4*(n.secondDenominator+K - r+w) →
    -H≤Λ→(b % 2=0→0≤Λ) →
    -2≤h→(G=0→4 ∣ b→0≤h)→(4 ∣ b → -1≤h) →
    (G=H→0 < b→b % 4=1→0≤h) →
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G→0 < n.leading+2*G - w - r→0 < G+n.firstDenominator - n.crossPolynomial →
      b=0 ∧ ∃ ν:ℤ,0 < ν ∧
        4*min (n.leading+2*G - w - r) (G+n.firstDenominator - n.crossPolynomial)≤H*ν ∧
        H*(ν - ν % 2)≤Λ∧ν - 2≤h∧(4≤ν→3≤h) ∧
        FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
    ∀ρ:ℤ,0≤ρ→8*(K-2*db-dt)-4*(w+db)-34-31*δ≤ρ →
    5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+boost51 (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt ≤3*ρ →
    0≤P.score (K-2*db-dt) (r-db-dt-d) (w+db-d) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*(ρ+4*d+8*dt)

theorem MoveCharge51.free {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (pr:TerminalPointRows kind n):MoveCharge51 0 0 0 kind n:=by
  intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
  intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor more
  simp only [mul_zero,sub_zero,add_zero] at floor more ⊢
  have aux:Reserve51 K r w n.leading v δ 0 ρ:=by
    refine ⟨pos,floor,?_,?_,Or.inl rfl⟩
    · unfold boost51 at more;split_ifs at more <;> omega
    intro h
    unfold boost51 at more;split_ifs at more <;> omega
  have z:=Point39.apply51 pr j hj b Λ h c t bc V S P pzero Q qp val range bc0 bci so hsp
    g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ aux
  simpa only [mul_zero] using z

theorem Point39.move_full51 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (pr:TerminalPointRows kind n) (db:ℤ) (raw:MoveRaw47 db kind n)
    (j:ℕ) (hj:4≤j)
    (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
    (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:Valid51 t gSpec45 P Q) (plus:0≤ P.A∧0≤ P.B)
    (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
    (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
    (hsp:t= -512→n.secondDenominator=0):
    let H:ℤ:=((2^j:ℕ):ℤ)
    let r:=2*n.terminalDenominator+n.finalSource
    let w:=n.secondNumerator - n.firstDirection
    let δ:=kind.lowAllowance
    let v:=kind.threeCredit
    let G:=n.secondNumerator
    let K:=n.determinantRoot
    let e:=n.finalSource
    H ∣ G→H ∣ n.secondDenominator →
    c=G - H*((G/H) % 2) →
    H*b=4*(n.secondDenominator+K - r+w) →
    -H≤Λ→(b % 2=0→0≤Λ) →
    -2≤h→(G=0→4 ∣ b→0≤h)→(4 ∣ b → -1≤h) →
    (G=H→0 < b→b % 4=1→0≤h) →
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G→0 < n.leading+2*G - w - r→0 < G+n.firstDenominator - n.crossPolynomial →
      b=0 ∧ ∃ ν:ℤ,0 < ν ∧
        4*min (n.leading+2*G - w - r) (G+n.firstDenominator - n.crossPolynomial)≤H*ν ∧
        H*(ν - ν % 2)≤Λ∧ν - 2≤h∧(4≤ν→3≤h) ∧
        FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
    ∀ρ:ℤ,0≤ρ→8*(K-2*db-n.leading)-4*(w+db)-34-31*δ≤ρ →
    0≤P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ n0 n1

  obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K-2*db=_ at dK
  change r-db=_ at dr
  change w+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc≤δ at bci;omega
  have h0:=hh0 g0
  rw [g0] at fresh hc
  rw [dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=H_properties j hj
  change 16≤ H at hH
  change 16∣H at h16
  have c0:c=0:=by simpa using hc
  have hX: -2*H≤ H*h:=by nlinarith only [hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
    ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  have zz:=zero45 (0-0+0) hH hzd hzdiv
    (by linarith only [hb,dK,dr,dw]) hL0 h0 fresh
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
    (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
    (by decide) (by decide) zz 0 ρ ⟨n0,by omega,by omega,by omega,Or.inl rfl⟩

  simp only [Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only [v]

theorem MoveRaw47.charge51 {db:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (raw:MoveRaw47 db kind n) (pr:TerminalPointRows kind n):MoveCharge51 db n.leading 0 kind n:=by
  intro j hj b Λ h c t bc V S P pzero Q qp val plus range bc0 bci bcz so hsp
  intro H r w δ v G K e g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor _
  have z:=Point39.move_full51 pr db raw j hj b Λ h c t bc V S P pzero Q qp val
    ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp g0 z0 ch bh hl hl0 hh h0 h4 h1 fr nr ρ pos floor
  simp only [sub_zero,mul_zero,add_zero]
  exact z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by decide) pr.leading_nonneg)) qp))

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
