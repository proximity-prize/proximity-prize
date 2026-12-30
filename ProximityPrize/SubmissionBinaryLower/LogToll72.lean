import ProximityPrize.SubmissionBinaryLower.LogRate72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ

private lemma uCTv {b:TerminalSiteKind} {s:TerminalPointNumbers}(a:TerminalPointRows b s)(c:s.secondNumerator=0)(r:2*s.terminalDenominator+s.finalSource=1)(k:s.determinantRoot=0)(w:s.secondNumerator-s.firstDirection=0)(i:b.lowAllowance=0) : 2≤s.middle:=by have h0:=a.uiX;have h1:=a.first_factor;have h2:=a.second_factor;have h3:=a.first_source_simple;have h4:=a.D_eq;have h5:=a.cross_polynomial_nonneg;have h6:=a.w_eq;have h7:=a.phi_eq;have h8:=a.polar_eq;have h9:=a.polar_triangle;have h10:=a.root_triangle;have h11:=a.shift_triangle;have h12:=a.first_numerator_nonneg;clear*-h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 c r k w i;omega
lemma uCT3 {a:TerminalSiteKind} {s:TerminalPointNumbers} {db m dt b u n D h:ℤ}(j:TerminalPointRows a s)(mv:ukf db m dt a s)(c:Frame 5 0 a.lowAllowance b a.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)(q:Middle69 a.lowAllowance a.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)(nd:u=0 → 0<n → n-n%2≤D)(p:0≤db)(fee:∀ l:ℤ,l≤s.middle →
    l-(l-(s.secondNumerator-s.firstDirection))%2≤h ∧
    (0<u → 2*s.terminalDenominator+s.finalSource+a.lowAllowance<2*s.secondNumerator →
     min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+a.lowAllowance)/2-1))
       (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)≤h)) :
  let k:=s.determinantRoot;let e:=s.finalSource;let r:=2*s.terminalDenominator+e;let g:=s.secondNumerator;let w:=g-s.firstDirection;let i:=a.lowAllowance;let v:=a.threeCredit
  27*db+16*m-32*dt≤9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 dsimp only
 have o:=uCTy c q nd (h:=h) (by
   have d:=fee _ j.middle_lower;refine ⟨d.1,?_,?_⟩
   .intro x r k w i
    have f:=(fee 2 (uCTv j x r k w i)).1;rw[w] at f;exact f
   .intro up rg
    have f:=d.2 up rg;clear*-f;omega)
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 .simpa using o
 .obtain ⟨k,r,w,e⟩:=raw.paid j
  have ou:=c.ord;have zd:=c.zd;norm_num at ou zd;have y:=c.lo;have t:=raw.noG;have lo:=raw.low;have three:=raw.three;have an:=c.an;have d:=raw.middle;have z:=(fee _ (le_of_eq d.symm)).1;clear*-k r w e ou zd y t lo three an d z p;omega
 clear*-o;omega

lemma terminal_logarithmic_price {a:TerminalSiteKind} {s:TerminalPointNumbers}
 {b u n D χ h:ℤ}(c:TerminalPointRows a s)(z:Frame 5 0 a.lowAllowance b a.threeCredit s.determinantRoot
   (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
   s.secondNumerator s.leading s.secondDenominator u n D)(t:Middle69 a.lowAllowance a.threeCredit s.determinantRoot
   (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
   s.secondNumerator s.leading)(tw:(s.finalSource+u)%8≤1)(nd:u=0 → 0<n → 0<s.secondNumerator → n-n%2≤D ∧ (D+s.finalSource≤0 ∨ 8∣D+2*s.finalSource))(o:u=0 → 0<n → 0<s.secondNumerator → (n+s.finalSource)%8≤1)(j:0<s.secondNumerator →
   2*s.terminalDenominator+s.finalSource+a.lowAllowance<2*s.secondNumerator →
   (s.secondNumerator-s.firstDirection)+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator →
   u=0 ∧ 0<n ∧ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
     (2*s.terminalDenominator+s.finalSource)≤n ∨
     2*s.secondNumerator-(2*s.terminalDenominator+s.finalSource)-a.lowAllowance≤2*n))(source:s.secondNumerator=0 → s.finalSource=1 → a.lowAllowance+a.threeCredit=0)(q:s.secondNumerator=0 → s.secondNumerator-s.firstDirection≤0 ∨ 1≤a.lowAllowance ∨ 2≤s.leading)(p:0<s.secondNumerator → a.lowAllowance≤s.finalSource)(fee:∀ l:ℤ,l≤s.middle →
   l-(l-(s.secondNumerator-s.firstDirection))%2≤h ∧
   (0<u → 2*s.terminalDenominator+s.finalSource+a.lowAllowance<2*s.secondNumerator →
    min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+a.lowAllowance)/2-1))
      (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)≤h))(g:LogContactZero72 (2*s.terminalDenominator+s.finalSource) s.finalSource
   (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n D h ∨
   LogContact72 (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator
    s.middle s.firstDenominator s.crossPolynomial u n D χ h) :
 0≤7*s.determinantRoot+7*(2*s.terminalDenominator+s.finalSource)-6*s.finalSource-
   3*(s.secondNumerator-s.firstDirection)-7*s.secondNumerator+48*a.lowAllowance-
   8*b-20*a.threeCredit+7*D+3*h+35*s.secondDenominator:=by
 have y:=c.first_factor;have sp:=c.second_factor;have f:=c.D_eq;have lo:=c.uiX;have d:=c.first_source_simple
 have cut:2*s.crossPolynomial≤2*s.terminalDenominator+s.finalSource+a.lowAllowance:=by
  clear*-sp f lo;omega
 have m:s.middle+s.leading-s.initialSource+4*s.crossPolynomial=2*(2*s.terminalDenominator+s.finalSource):=by
  clear*-y sp f;omega
 have x (gz:s.secondNumerator=0) (r:2*s.terminalDenominator+s.finalSource=1)
    (k:s.determinantRoot=0) (w:s.secondNumerator-s.firstDirection=0) (i:a.lowAllowance=0) : 2≤h:=by
  have b:=(fee 2 (uCTv c gz r k w i)).1;rw[w] at b;exact b
 have three (v:a.threeCredit=1) : s.leading=1 ∧ 2≤s.middle:=by
  have e:a=.three:=by cases a <;> simp_all [TerminalSiteKind.threeCredit]
  exact ⟨c.three_leading e,c.three_middle e⟩
 exact logarithmic_price z t c.middle_lower (fee _ c.middle_lower).1 (fee _ le_rfl).1
   x (fee _ le_rfl).2 tw nd o j source q p three c.first_denominator_nonneg
   c.cross_polynomial_nonneg cut m (by clear*-d;omega) (by clear*-d;omega) g
