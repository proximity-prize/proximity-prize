import ProximityPrize.SubmissionBinaryLower.TFrame70
set_option Elab.async false
set_option linter.all false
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
def due (a:ueU)(db b:ℤ):ℤ:=(2*a.k+a.r-a.w)*db+(a.k+a.r)*b
def value (a:ueU)(k r e w g i v d:ℤ):ℤ:=
 a.k*k+a.r*r+a.e*e+a.w*w+a.g*g+a.i*i+a.v*v+a.d*d+a.m*(if 0<g then e else 0)
def Good (a:ueU)(j l:ℕ) : Prop :=
 0<=a.d /\ 0<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 -> (i=1 \/ v=1) -> e=0) ->
  (g=0 -> r=1 -> w=1 -> k<=1) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)
end ueU
lemma uDLo {a:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ}(q:ueU)(rate:q.Good j l)(hl:1<=l) {db f dt b u n D:ℤ}(d:TerminalPointRows a s)(mv:ukf db f dt a s)(fj:l+3<=j)(c:Frame j l a.lowAllowance b a.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)(t:s.secondNumerator=0 -> (a.lowAllowance=1 \/ a.threeCredit=1) -> s.finalSource=0)(o:s.secondNumerator=0 -> 2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1 -> s.determinantRoot<=1)(p:0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db f<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator a.lowAllowance
  a.threeCredit ((2:ℤ)^l*D):=by
 have ord:=c.ord;obtain ⟨hd,hp,cost⟩:=rate;rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.due,mul_zero,add_zero] using cost c t o
 .obtain ⟨k,r,w,e⟩:=raw.paid d
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans c.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz];linear_combination k-r+w
  have aa:=c.lo;have hD:0<=D:=by omega
  have v:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold ueU.due ueU.value;rw[raw.low,raw.three];have no:=raw.noG;rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  linear_combination v-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize d
 have x:0<s.secondNumerator -> s.secondDenominator=0:=by
  intro h;exact d.coprime_second.resolve_left (by omega)
 have so:=raw.so d 0 (by cases a <;>decide) (by simp)
 have cc:0<=a.lowAllowance:=by cases a <;>decide
 have y:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩ (by clear*-so raw;have:=raw.three;omega) c.gd c.zd
   d.second_numerator_nonneg d.second_denominator_nonneg x d.first_denominator_nonneg (by clear*-ord;omega) c.lo
 obtain ⟨fr,ns,sh⟩:=y (by
   intro gp cg lf;have i:=p gp cg (by clear*-lf;omega)
   unfold TerminalPointNumbers.logSecond at i;clear*-i;omega)
 have h:=cost fr ns sh;have extra:=mul_nonneg hp (show 0<=dt-dt%2 by have:=raw.pos;omega)
 rw[raw.three];unfold ueU.value at h ⊢;unfold ueU.due;linear_combination h+extra
namespace ueU
def Good72 (a:ueU)(p:ℤ)(j l:ℕ) : Prop :=
 0<=a.d /\ 0<=p /\ 4*p<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 -> (i=1 \/ v=1) -> e=0) ->
  (g=0 -> r=1 -> w=1 -> k<=1) ->
  ∀ cash:ℤ,0<=cash -> 8*k-4*w-34-31*i<=cash ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end ueU
lemma uDLp {a:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ}(q:ueU)(p:ℤ)(rate:q.Good72 p j l)(hl:1<=l) {db f dt b u n D:ℤ}(d:TerminalPointRows a s)(mv:ukf db f dt a s)
  {cash:ℤ}(pos:0<=cash)(i:8*(s.determinantRoot-2*db-f)-4*(s.secondNumerator-s.firstDirection+db)-34-31*a.lowAllowance<=cash)(fj:l+3<=j)(c:Frame j l a.lowAllowance b a.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)(x:s.secondNumerator=0 -> (a.lowAllowance=1 \/ a.threeCredit=1) -> s.finalSource=0)(t:s.secondNumerator=0 -> 2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1 -> s.determinantRoot<=1)(v:0<s.secondNumerator -> s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0 /\ n-n%2<=D /\ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ)^l*n) :
  q.due db f<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator a.lowAllowance
  a.threeCredit ((2:ℤ)^l*D)+p*cash:=by
 have ord:=c.ord;obtain ⟨hd,hp0,hp,cost⟩:=rate;rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.due,mul_zero,add_zero] using cost c x t cash pos (by simpa using i)
 .obtain ⟨k,r,w,e⟩:=raw.paid d
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans c.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz];linear_combination k-r+w
  have ac:=c.lo;have hD:0<=D:=by omega
  have y:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold ueU.due ueU.value;rw[raw.low,raw.three];have no:=raw.noG;rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  linear_combination mul_nonneg hp0 pos+y-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize d
 have ab:0<s.secondNumerator -> s.secondDenominator=0:=by
  intro h;exact d.coprime_second.resolve_left (by omega)
 have so:=raw.so d 0 (by cases a <;>decide) (by simp)
 have cc:0<=a.lowAllowance:=by cases a <;>decide
 have fs:=uAW6 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩ (by clear*-so raw;have:=raw.three;omega) c.gd c.zd
   d.second_numerator_nonneg d.second_denominator_nonneg ab d.first_denominator_nonneg (by clear*-ord;omega) c.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf;have o:=v gp cg (by clear*-lf;omega)
   unfold TerminalPointNumbers.logSecond at o;clear*-o;omega)
 have aa:0<=dt-dt%2:=by have:=raw.pos;omega
 have h:=cost fr ns sh (cash+4*(dt-dt%2)) (by omega) (by clear*-i;omega)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) aa;rw[raw.three];unfold ueU.value at h ⊢;unfold ueU.due;linear_combination h+extra
