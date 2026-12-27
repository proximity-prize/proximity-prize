import ProximityPrize.SubmissionBinaryLower.TFrame70
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace
structure LongRate70 where
 k : ℤ
 r : ℤ
 e : ℤ
 w : ℤ
 g : ℤ
 i : ℤ
 v : ℤ
 d : ℤ
 m : ℤ

namespace LongRate70
def due (a:LongRate70) (db dp:ℤ):ℤ:=(2*a.k+a.r-a.w)*db+(a.k+a.r)*dp
def value (a:LongRate70) (k r e w g i v d:ℤ):ℤ:=
 a.k*k+a.r*r+a.e*e+a.w*w+a.g*g+a.i*i+a.v*v+a.d*d+a.m*(if 0<g then e else 0)
def Good (a:LongRate70) (j l:ℕ) : Prop :=
 0≤a.d ∧ 0≤a.r+a.w ∧
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D →
  (g=0 → (i=1 ∨ v=1) → e=0) →
  (g=0 → r=1 → w=1 → k≤1) →
  0≤a.value k r e w g i v ((2:ℤ)^l*D)
end LongRate70

theorem shifted_point70 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:LongRate70) (rate:q.Good j l) (hl:1≤l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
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
 ·simpa only[LongRate70.due,mul_zero,add_zero] using cost ft node sharp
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
  unfold LongRate70.due LongRate70.value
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
 have fs:=shifted_frame70 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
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
 unfold LongRate70.value at h ⊢
 unfold LongRate70.due
 linear_combination h+extra
namespace LongRate70
def Good72 (a:LongRate70) (p:ℤ) (j l:ℕ) : Prop :=
 0≤a.d ∧ 0≤p ∧ 4*p≤a.r+a.w ∧
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D →
  (g=0 → (i=1 ∨ v=1) → e=0) →
  (g=0 → r=1 → w=1 → k≤1) →
  ∀ cash:ℤ, 0≤cash → 8*k-4*w-34-31*i≤cash →
  0≤a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end LongRate70

theorem shifted_point72 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:LongRate70) (p:ℤ) (rate:q.Good72 p j l) (hl:1≤l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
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
 ·simpa only[LongRate70.due,mul_zero,add_zero] using cost ft node sharp cash pos (by simpa using floor)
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
  unfold LongRate70.due LongRate70.value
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
 have fs:=shifted_frame70 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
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
 unfold LongRate70.value at h ⊢
 unfold LongRate70.due
 linear_combination h+extra
end ProximityPrize.SubmissionBinaryLower.T60
