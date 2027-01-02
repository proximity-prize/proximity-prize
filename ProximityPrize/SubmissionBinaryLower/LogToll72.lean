import ProximityPrize.SubmissionBinaryLower.LogRate72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
private lemma hV4{b:oY}{s:TerminalPointNumbers}
 (a:aaH b s)
 (f:s.secondNumerator=0)(r:2*s.terminalDenominator+s.finalSource=1)
 (k:s.determinantRoot=0)(w:s.secondNumerator-s.firstDirection=0)
 (i:b.qW=0):2<=s.middle:=by
 have g:=a.uiX
 have h:=a.first_factor
 have j:=a.second_factor
 have l:=a.first_source_simple
 have m:=a.D_eq
 have n:=a.cross_polynomial_nonneg
 have o:=a.w_eq
 have p:=a.amv
 have q:=a.polar_eq
 have t:=a.polar_triangle
 have c:=a.root_triangle
 have d:=a.shift_triangle
 have e:=a.first_numerator_nonneg
 clear*-g h j l m n o p q t c d e f r k w i
 omega
lemma l0G{a:oY}{s:TerminalPointNumbers}{db q dt b u n D h:ℤ}
  (p:aaH a s)(C:ukf db q dt a s)
  (d:Frame 5 0 a.qW b a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (o:ads a.qW a.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (E:u=0->0<n->n-n%2<=D)
  (m:0<=db)
  (kO:∀ l:ℤ,l<=s.middle ->
    l-(l-(s.secondNumerator-s.firstDirection))%2<=h /\
    (0<u->2*s.terminalDenominator+s.finalSource+a.qW<2*s.secondNumerator ->
     min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+a.qW)/2-1))
       (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)<=h)):
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=a.qW
  let v:=a.RO
  27*db+16*q-32*dt<=9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 dsimp only
 have t:=l1r d o E (h:=h) (by
   have f:=kO _ p.middle_lower
   refine⟨f.1,?_,?_⟩
   ·intro z r k w i
    have j:=(kO 2 (hV4 p z r k w i)).1
    rw[w] at j
    exact j
   ·intro H G
    have j:=f.2 H G
    clear*-j
    omega)
 rcases C with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,c⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using t
 ·obtain⟨k,r,w,e⟩:=c.paid p
  have x:=d.ord
  have zd:=d.zd
  norm_num at x zd
  have A:=d.lo
  have y:=c.noG
  have lo:=c.low
  have three:=c.three
  have an:=d.an
  have f:=c.middle
  have B:=(kO _ (le_of_eq f.symm)).1
  clear*-k r w e x zd A y lo three an f B m
  omega
 clear*-t;omega
lemma iaT{a:oY}{s:TerminalPointNumbers}
 {b u n D χ h:ℤ}(d:aaH a s)
 (B:Frame 5 0 a.qW b a.RO s.determinantRoot
   (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
   s.secondNumerator s.leading s.secondDenominator u n D)
 (t:ads a.qW a.RO s.determinantRoot
   (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
   s.secondNumerator s.leading)
 (G:(s.finalSource+u)%8<=1)
 (E:u=0->0<n->0<s.secondNumerator->n-n%2<=D/\(D+s.finalSource<=0\/8∣D+2*s.finalSource))
 (m:u=0->0<n->0<s.secondNumerator->(n+s.finalSource)%8<=1)
 (g:0<s.secondNumerator ->
   2*s.terminalDenominator+s.finalSource+a.qW<2*s.secondNumerator ->
   (s.secondNumerator-s.firstDirection)+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator ->
   u=0/\0<n/\(s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
     (2*s.terminalDenominator+s.finalSource)<=n \/
     2*s.secondNumerator-(2*s.terminalDenominator+s.finalSource)-a.qW<=2*n))
 (source:s.secondNumerator=0->s.finalSource=1->a.qW+a.RO=0)
 (p:s.secondNumerator=0->s.secondNumerator-s.firstDirection<=0\/1<=a.qW\/2<=s.leading)
 (o:0<s.secondNumerator->a.qW<=s.finalSource)
 (kO:∀ l:ℤ,l<=s.middle ->
   l-(l-(s.secondNumerator-s.firstDirection))%2<=h /\
   (0<u->2*s.terminalDenominator+s.finalSource+a.qW<2*s.secondNumerator ->
    min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+a.qW)/2-1))
      (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)<=h))
 (f:dt9 (2*s.terminalDenominator+s.finalSource) s.finalSource
   (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n D h \/
   dwo (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator
    s.middle s.firstDenominator s.crossPolynomial u n D χ h):
 0<=11*s.determinantRoot+9*(2*s.terminalDenominator+s.finalSource)-4*s.finalSource-
   3*(s.secondNumerator-s.firstDirection)-11*s.secondNumerator+23*a.qW-
   30*a.RO+11*D+3*h:=by
 have A:=d.first_factor
 have z:=d.second_factor
 have y:=d.D_eq
 have C:=d.uiX
 have c:=d.first_source_simple
 have q:2*s.crossPolynomial<=2*s.terminalDenominator+s.finalSource+a.qW:=by
  clear*-z y C
  omega
 have j:s.middle+s.leading-s.initialSource+4*s.crossPolynomial=2*(2*s.terminalDenominator+s.finalSource):=by
  clear*-A z y
  omega
 have x (gz:s.secondNumerator=0)(r:2*s.terminalDenominator+s.finalSource=1)
    (k:s.determinantRoot=0)(w:s.secondNumerator-s.firstDirection=0)(i:a.qW=0):2<=h:=by
  have b:=(kO 2 (hV4 d gz r k w i)).1
  rw[w] at b
  exact b
 have three (v:a.RO=1):s.leading=1/\2<=s.middle:=by
  have e:a=.three:=by cases a<;>simp_all [oY.RO]
  exact⟨d.three_leading e,d.three_middle e⟩
 exact ib7 B t d.middle_lower (kO _ d.middle_lower).1 (kO _ le_rfl).1
   x (kO _ le_rfl).2 G E m g source p o three d.first_denominator_nonneg
   d.cross_polynomial_nonneg q j (by clear*-c;omega) (by clear*-c;omega) f
