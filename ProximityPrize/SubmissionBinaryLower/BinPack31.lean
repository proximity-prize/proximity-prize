import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.BinPack28
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem uCYo {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j:ℕ} {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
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
 ·have p:=uAvy node sharp ft (by omega) (by decide) fj (by decide) rfl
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
 have hp:=uCYq (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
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
theorem uCYp {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j:ℕ} {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  {cash:ℤ} (posCash:0≤cash) (ticket:up7 kind s db dp cash)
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
 ·have p:=uAvz node sharp ft (by omega) (by decide) fj (by decide) rfl posCash (up7.free pr ticket).floor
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
 have hp:=uCYr (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) gd zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 have h:=hp (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega) posCash (up7.fixed pr raw ticket).floor
 rw[raw.three]
 have pos:=raw.pos
 clear * - h pos
 omega
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
structure ueU where
 k : ℤ
 r : ℤ
 e : ℤ
 w : ℤ
 g : ℤ
 i : ℤ
 v : ℤ
 d : ℤ
 m : ℤ

namespace ueU
def due (a:ueU) (db dp:ℤ):ℤ:=(2*a.k+a.r-a.w)*db+(a.k+a.r)*dp
def value (a:ueU) (k r e w g i v d:ℤ):ℤ:=
 a.k*k+a.r*r+a.e*e+a.w*w+a.g*g+a.i*i+a.v*v+a.d*d+a.m*(if 0<g then e else 0)
def Good (a:ueU) (j l:ℕ) : Prop :=
 0≤a.d ∧ 0≤a.r+a.w ∧
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D →
  (g=0 → (i=1 ∨ v=1) → e=0) →
  (g=0 → r=1 → w=1 → k≤1) →
  0≤a.value k r e w g i v ((2:ℤ)^l*D)
end ueU

theorem uDLo {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:ueU) (rate:q.Good j l) (hl:1≤l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (fj:l+3≤j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 → (kind.lowAllowance=1 ∨ kind.threeCredit=1) → s.finalSource=0)
  (sharp:s.secondNumerator=0 → 2*s.terminalDenominator+s.finalSource=1 →
    s.secondNumerator-s.firstDirection=1 → s.determinantRoot≤1)
  (near:0<s.secondNumerator → s.crossPolynomial<s.secondNumerator →
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) →
    u=0 ∧ n-n%2≤D ∧ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond≤(2:ℤ)^l*n) :
  q.due db dp≤q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D):=by
 have ord:=ft.ord
 obtain ⟨hd,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·simpa only[ueU.due,mul_zero,add_zero] using cost ft node sharp
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0≤D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)≤2^l by positivity) hD)
  unfold ueU.due ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  linear_combination plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator → s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0≤kind.lowAllowance:=by cases kind <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have h:=cost fr ns sh
 have extra:=mul_nonneg hp (show 0≤dt-dt%2 by have := raw.pos;omega)
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.due
 linear_combination h+extra
namespace ueU
def Good72 (a:ueU) (p:ℤ) (j l:ℕ) : Prop :=
 0≤a.d ∧ 0≤p ∧ 4*p≤a.r+a.w ∧
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D →
  (g=0 → (i=1 ∨ v=1) → e=0) →
  (g=0 → r=1 → w=1 → k≤1) →
  ∀ cash:ℤ, 0≤cash → 8*k-4*w-34-31*i≤cash →
  0≤a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end ueU

theorem uDLp {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:ueU) (p:ℤ) (rate:q.Good72 p j l) (hl:1≤l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  {cash:ℤ} (pos:0≤cash)
  (floor:8*(s.determinantRoot-2*db-dp)-4*(s.secondNumerator-s.firstDirection+db)-34-31*kind.lowAllowance≤cash)
  (fj:l+3≤j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 → (kind.lowAllowance=1 ∨ kind.threeCredit=1) → s.finalSource=0)
  (sharp:s.secondNumerator=0 → 2*s.terminalDenominator+s.finalSource=1 →
    s.secondNumerator-s.firstDirection=1 → s.determinantRoot≤1)
  (near:0<s.secondNumerator → s.crossPolynomial<s.secondNumerator →
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) →
    u=0 ∧ n-n%2≤D ∧ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond≤(2:ℤ)^l*n) :
  q.due db dp≤q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D)+p*cash:=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·simpa only[ueU.due,mul_zero,add_zero] using cost ft node sharp cash pos (by simpa using floor)
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0≤D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)≤2^l by positivity) hD)
  unfold ueU.due ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  linear_combination mul_nonneg hp0 pos+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator → s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0≤kind.lowAllowance:=by cases kind <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have adj:0≤dt-dt%2:=by have :=raw.pos;omega
 have h:=cost fr ns sh (cash+4*(dt-dt%2)) (by omega) (by clear * - floor; omega)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.due
 linear_combination h+extra
end ProximityPrize.SubmissionBinaryLower.T60
end
