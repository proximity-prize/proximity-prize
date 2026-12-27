import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.TMoveShape69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace
theorem moving_point69 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j:ℕ} {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  (fj:9≤j) (ft:Frame j 6 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 → (kind.lowAllowance=1 ∨ kind.threeCredit=1) → s.finalSource=0)
  (sharp:s.secondNumerator=0 → 2*s.terminalDenominator+s.finalSource=1 →
    s.secondNumerator-s.firstDirection=1 → s.determinantRoot≤1)
  (near:0<s.secondNumerator → s.crossPolynomial<s.secondNumerator →
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) →
    u=0 ∧ n-n%2≤D ∧ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond≤64*n) :
  169*db+106*dp≤53*s.determinantRoot+53*(2*s.terminalDenominator+s.finalSource)-106*s.finalSource-
    10*(s.secondNumerator-s.firstDirection)-53*s.secondNumerator+63*kind.lowAllowance-
    212*kind.threeCredit+53*(64*D)+142*(if 0<s.secondNumerator then s.finalSource else 0):=by
 have gd:(2:ℤ)^9∣s.secondNumerator:=(pow_dvd_pow _ fj).trans ft.gd
 have zd:(2:ℤ)^9∣s.secondDenominator:=(pow_dvd_pow _ fj).trans ft.zd
 have ord:64*u=s.secondDenominator+s.determinantRoot-(2*s.terminalDenominator+s.finalSource)+
    (s.secondNumerator-s.firstDirection):=ft.ord
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have p:=frllnarrow68 node sharp ft (by omega) (by decide) fj (by decide) rfl
  norm_num at p ⊢
  exact p
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  rw[raw.noG,e,raw.three,raw.low]
  clear * - hu hd k r w e raw
  have :=raw.noG
  split_ifs <;> omega
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator → s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0≤kind.lowAllowance:=by cases kind <;>decide
 have hp:=moving_shape69 (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) gd zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 have h:=hp (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 rw[raw.three]
 have pos:=raw.pos
 clear * - h pos
 omega
theorem moving_point71 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j:ℕ} {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  {cash:ℤ} (posCash:0≤cash) (ticket:Ticket53 kind s db dp cash)
  (fj:9≤j) (ft:Frame j 6 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 → (kind.lowAllowance=1 ∨ kind.threeCredit=1) → s.finalSource=0)
  (sharp:s.secondNumerator=0 → 2*s.terminalDenominator+s.finalSource=1 →
    s.secondNumerator-s.firstDirection=1 → s.determinantRoot≤1)
  (near:0<s.secondNumerator → s.crossPolynomial<s.secondNumerator →
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) →
    u=0 ∧ n-n%2≤D ∧ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond≤64*n) :
  166*db+104*dp≤52*s.determinantRoot+52*(2*s.terminalDenominator+s.finalSource)-104*s.finalSource-
    10*(s.secondNumerator-s.firstDirection)-52*s.secondNumerator+92*kind.lowAllowance-
    208*kind.threeCredit+52*(64*D)+320*(if 0<s.secondNumerator then s.finalSource else 0)+cash:=by
 have gd:(2:ℤ)^9∣s.secondNumerator:=(pow_dvd_pow _ fj).trans ft.gd
 have zd:(2:ℤ)^9∣s.secondDenominator:=(pow_dvd_pow _ fj).trans ft.zd
 have ord:64*u=s.secondDenominator+s.determinantRoot-(2*s.terminalDenominator+s.finalSource)+
    (s.secondNumerator-s.firstDirection):=ft.ord
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have p:=frllreserve71 node sharp ft (by omega) (by decide) fj (by decide) rfl posCash (Ticket53.free pr ticket).floor
  norm_num at p ⊢
  exact p
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  rw[raw.noG,e,raw.three,raw.low]
  clear * - hu hd k r w e raw posCash
  have :=raw.noG
  split_ifs <;> omega
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator → s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0≤kind.lowAllowance:=by cases kind <;>decide
 have hp:=moving_shape71 (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) gd zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 have h:=hp (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega) posCash (Ticket53.fixed pr raw ticket).floor
 rw[raw.three]
 have pos:=raw.pos
 clear * - h pos
 omega
end ProximityPrize.SubmissionBinaryLower.T60
