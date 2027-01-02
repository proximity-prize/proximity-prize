import ProximityPrize.SubmissionBinaryLower.TFrame70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
structure Kc where
 k:ℤ
 r:ℤ
 e:ℤ
 w:ℤ
 g:ℤ
 i:ℤ
 v:ℤ
 d:ℤ
 m:ℤ
namespace Kc
def GO(a:Kc)(db b:ℤ):ℤ:=(2*a.k+a.r-a.w)*db+(a.k+a.r)*b
def value(a:Kc)(k r e w g i v d:ℤ):ℤ:=
 a.k*k+a.r*r+a.e*e+a.w*w+a.g*g+a.i*i+a.v*v+a.d*d+a.m*(if 0<g then e else 0)
def Tt(a:Kc)(j l:ℕ):Prop:=
 0<=a.d/\0<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0->(i=1\/v=1)->e=0) ->
  (g=0->r=1->w=1->k<=1) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)
end Kc
lemma mm9{a:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:Kc)(rate:q.Tt j l)(R:1<=l){db A dt b u n D:ℤ}
  (o:aaH a s)(N:ukf db A dt a s)
  (Q:l+3<=j)(f:Frame j l a.qW b a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (v:s.secondNumerator=0->(a.qW=1\/a.RO=1)->s.finalSource=0)
  (p:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (t:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db A<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator a.qW
  a.RO ((2:ℤ)^l*D):=by
 have ord:=f.ord
 obtain⟨hd,hp,cost⟩:=rate
 rcases N with ⟨rfl,rfl,_⟩|⟨rfl,_,c⟩|⟨rfl,rfl,B,m,c⟩
 ·simpa only[Kc.GO,mul_zero,add_zero] using cost f v p
 ·obtain⟨k,r,w,e⟩:=c.paid o
  have J:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain⟨z,hz⟩:=J.trans f.zd
  have S:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have L:=f.lo
  have K:0<=D:=by omega
  have x:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) K)
  unfold Kc.GO Kc.value
  rw[c.low,c.three]
  have O:=c.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  linear_combination x-q.k*k-q.r*r-q.w*w-q.e*e-q.g*O
 have P:=c.normalize o
 have y:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact o.coprime_second.resolve_left (by omega)
 have so:=c.so o 0 (by cases a<;>decide) (by simp)
 have E:0<=a.qW:=by cases a<;>decide
 have H:=bWx (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) P ⟨le_rfl,E⟩
   (by clear*-so c;have:=c.three;omega) f.gd f.zd
   o.second_numerator_nonneg o.second_denominator_nonneg y o.first_denominator_nonneg
   (by clear*-ord;omega) f.lo
 obtain⟨fr,ns,sh⟩:=H (by
   intro I G M
   have C:=t I G (by clear*-M;omega)
   unfold TerminalPointNumbers.ayf at C
   clear*-C
   omega)
 have h:=cost fr ns sh
 have d:=mul_nonneg hp (show 0<=dt-dt%2 by have:=c.pos;omega)
 rw[c.three]
 unfold Kc.value at h ⊢
 unfold Kc.GO
 linear_combination h+d
namespace Kc
def afT(a:Kc)(p:ℤ)(j l:ℕ):Prop:=
 0<=a.d/\0<=p/\4*p<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0->(i=1\/v=1)->e=0) ->
  (g=0->r=1->w=1->k<=1) ->
  ∀ cash:ℤ,0<=cash->8*k-4*w-34-31*i<=cash ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end Kc
lemma mna{a:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:Kc)(p:ℤ)(rate:q.afT p j l)(U:1<=l){db G dt b u n D:ℤ}
  (t:aaH a s)(Q:ukf db G dt a s)
  {cash:ℤ}(pos:0<=cash)
  (d:8*(s.determinantRoot-2*db-G)-4*(s.secondNumerator-s.firstDirection+db)-34-31*a.qW<=cash)
  (T:l+3<=j)(o:Frame j l a.qW b a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (y:s.secondNumerator=0->(a.qW=1\/a.RO=1)->s.finalSource=0)
  (v:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (x:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db G<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator a.qW
  a.RO ((2:ℤ)^l*D)+p*cash:=by
 have ord:=o.ord
 obtain⟨hd,hp0,hp,cost⟩:=rate
 rcases Q with ⟨rfl,rfl,_⟩|⟨rfl,_,c⟩|⟨rfl,rfl,B,m,c⟩
 ·simpa only[Kc.GO,mul_zero,add_zero] using cost o y v cash pos (by simpa using d)
 ·obtain⟨k,r,w,e⟩:=c.paid t
  have M:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain⟨z,hz⟩:=M.trans o.zd
  have V:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have O:=o.lo
  have N:0<=D:=by omega
  have A:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) N)
  unfold Kc.GO Kc.value
  rw[c.low,c.three]
  have R:=c.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  linear_combination mul_nonneg hp0 pos+A-q.k*k-q.r*r-q.w*w-q.e*e-q.g*R
 have S:=c.normalize t
 have E:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact t.coprime_second.resolve_left (by omega)
 have so:=c.so t 0 (by cases a<;>decide) (by simp)
 have I:0<=a.qW:=by cases a<;>decide
 have K:=bWx (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) S ⟨le_rfl,I⟩
   (by clear*-so c;have:=c.three;omega) o.gd o.zd
   t.second_numerator_nonneg t.second_denominator_nonneg E t.first_denominator_nonneg
   (by clear*-ord;omega) o.lo
 obtain⟨fr,ns,sh⟩:=K (by
   intro L J P
   have H:=x L J (by clear*-P;omega)
   unfold TerminalPointNumbers.ayf at H
   clear*-H
   omega)
 have C:0<=dt-dt%2:=by have:=c.pos;omega
 have h:=cost fr ns sh (cash+4*(dt-dt%2)) (by omega) (by clear*-d;omega)
 have f:=mul_nonneg (sub_nonneg.mpr hp) C
 rw[c.three]
 unfold Kc.value at h ⊢
 unfold Kc.GO
 linear_combination h+f
