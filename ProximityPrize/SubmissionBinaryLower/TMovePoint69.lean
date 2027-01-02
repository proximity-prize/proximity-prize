import ProximityPrize.SubmissionBinaryLower.Res53
import ProximityPrize.SubmissionBinaryLower.TFrame70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
lemma l4k{a:oY}{s:TerminalPointNumbers}{j:ℕ}{db v dt b u n D:ℤ}
  (d:aaH a s)(I:ukf db v dt a s)
  (t:9<=j)(g:Frame j 6 a.qW b a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (o:s.secondNumerator=0->(a.qW=1\/a.RO=1)->s.finalSource=0)
  (f:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (l:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=64*n):
  169*db+106*v<=53*s.determinantRoot+53*(2*s.terminalDenominator+s.finalSource)-106*s.finalSource-
    10*(s.secondNumerator-s.firstDirection)-53*s.secondNumerator+63*a.qW-
    212*a.RO+53*(64*D)+142*(if 0<s.secondNumerator then s.finalSource else 0):=by
 have gd:(2:ℤ)^9∣s.secondNumerator:=(pow_dvd_pow _ t).trans g.gd
 have zd:(2:ℤ)^9∣s.secondDenominator:=(pow_dvd_pow _ t).trans g.zd
 have ord:64*u=s.secondDenominator+s.determinantRoot-(2*s.terminalDenominator+s.finalSource)+
    (s.secondNumerator-s.firstDirection):=g.ord
 rcases I with ⟨rfl,rfl,_⟩|⟨rfl,_,c⟩|⟨rfl,rfl,B,m,c⟩
 ·have p:=hKR o f g (by omega) (by decide) t (by decide) rfl
  norm_num at p ⊢
  exact p
 ·obtain⟨k,r,w,e⟩:=c.paid d
  have G:u%2=0:=by clear*-ord k r w zd;omega
  have C:=g.lo
  rw[c.noG,e,c.three,c.low]
  clear*-G C k r w e c
  have:=c.noG
  split_ifs<;>omega
 have J:=c.normalize d
 have q:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact d.coprime_second.resolve_left (by omega)
 have so:=c.so d 0 (by cases a<;>decide) (by simp)
 have y:0<=a.qW:=by cases a<;>decide
 have E:=l4m (b:=0) (u:=u) (n:=n) J ⟨le_rfl,y⟩
   (by clear*-so c;have:=c.three;omega) gd zd
   d.second_numerator_nonneg d.second_denominator_nonneg q d.first_denominator_nonneg
   (by clear*-ord;omega) g.lo
 have h:=E (by
   intro A z H
   have x:=l A z (by clear*-H;omega)
   unfold TerminalPointNumbers.ayf at x
   clear*-x
   omega)
 rw[c.three]
 have pos:=c.pos
 clear*-h pos
 omega
lemma l4l{a:oY}{s:TerminalPointNumbers}{j:ℕ}{db x dt b u n D:ℤ}
  (g:aaH a s)(K:ukf db x dt a s)
  {cash:ℤ}(d:0<=cash)(f:up7 a s db x cash)
  (y:9<=j)(o:Frame j 6 a.qW b a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (t:s.secondNumerator=0->(a.qW=1\/a.RO=1)->s.finalSource=0)
  (l:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (q:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=64*n):
  166*db+104*x<=52*s.determinantRoot+52*(2*s.terminalDenominator+s.finalSource)-104*s.finalSource-
    10*(s.secondNumerator-s.firstDirection)-52*s.secondNumerator+92*a.qW-
    208*a.RO+52*(64*D)+320*(if 0<s.secondNumerator then s.finalSource else 0)+cash:=by
 have gd:(2:ℤ)^9∣s.secondNumerator:=(pow_dvd_pow _ y).trans o.gd
 have zd:(2:ℤ)^9∣s.secondDenominator:=(pow_dvd_pow _ y).trans o.zd
 have ord:64*u=s.secondDenominator+s.determinantRoot-(2*s.terminalDenominator+s.finalSource)+
    (s.secondNumerator-s.firstDirection):=o.ord
 rcases K with ⟨rfl,rfl,_⟩|⟨rfl,_,c⟩|⟨rfl,rfl,B,m,c⟩
 ·have p:=hKS t l o (by omega) (by decide) y (by decide) rfl d (up7.free g f).floor
  norm_num at p ⊢
  exact p
 ·obtain⟨k,r,w,e⟩:=c.paid g
  have I:u%2=0:=by clear*-ord k r w zd;omega
  have G:=o.lo
  rw[c.noG,e,c.three,c.low]
  clear*-I G k r w e c d
  have:=c.noG
  split_ifs<;>omega
 have L:=c.normalize g
 have v:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact g.coprime_second.resolve_left (by omega)
 have so:=c.so g 0 (by cases a<;>decide) (by simp)
 have A:0<=a.qW:=by cases a<;>decide
 have H:=l4n (b:=0) (u:=u) (n:=n) L ⟨le_rfl,A⟩
   (by clear*-so c;have:=c.three;omega) gd zd
   g.second_numerator_nonneg g.second_denominator_nonneg v g.first_denominator_nonneg
   (by clear*-ord;omega) o.lo
 have h:=H (by
   intro E C J
   have z:=q E C (by clear*-J;omega)
   unfold TerminalPointNumbers.ayf at z
   clear*-z
   omega) d (up7.fixed g c f).floor
 rw[c.three]
 have pos:=c.pos
 clear*-h pos
 omega
