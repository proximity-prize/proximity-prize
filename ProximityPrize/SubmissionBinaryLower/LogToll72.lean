import ProximityPrize.SubmissionBinaryLower.LogRate72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ

private theorem uCTv {kind:TerminalSiteKind} {s:TerminalPointNumbers}
 (pr:TerminalPointRows kind s)
 (gz:s.secondNumerator=0) (r:2*s.terminalDenominator+s.finalSource=1)
 (k:s.determinantRoot=0) (w:s.secondNumerator-s.firstDirection=0)
 (i:kind.lowAllowance=0) : 2≤s.middle:=by
 have h0:=pr.uiX
 have h1:=pr.first_factor
 have h2:=pr.second_factor
 have h3:=pr.first_source_simple
 have h4:=pr.D_eq
 have h5:=pr.cross_polynomial_nonneg
 have h6:=pr.w_eq
 have h7:=pr.phi_eq
 have h8:=pr.polar_eq
 have h9:=pr.polar_triangle
 have h10:=pr.root_triangle
 have h11:=pr.shift_triangle
 have h12:=pr.first_numerator_nonneg
 clear * - h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 gz r k w i
 omega

theorem uCT3 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D h:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (nd:u=0 → 0<n → n-n%2≤D)
  (dbn:0≤db)
  (fee:∀ l:ℤ,l≤s.middle →
    l-(l-(s.secondNumerator-s.firstDirection))%2≤h ∧
    (0<u → 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator →
     min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+kind.lowAllowance)/2-1))
       (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)≤h)) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  27*db+16*dp-32*dt≤9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 dsimp only
 have ok:=uCTy ft mid nd (h:=h) (by
   have lm:=fee _ pr.middle_lower
   refine ⟨lm.1,?_,?_⟩
   ·intro gz r k w i
    have pp:=(fee 2 (uCTv pr gz r k w i)).1
    rw[w] at pp
    exact pp
   ·intro up rg
    have pp:=lm.2 up rg
    clear * - pp
    omega)
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using ok
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have an:=ft.an
  have lm:=raw.middle
  have hh:=(fee _ (le_of_eq lm.symm)).1
  clear * - k r w e ou zd hd gg lo three an lm hh dbn
  omega
 clear * - ok;omega

theorem terminal_logarithmic_price {kind:TerminalSiteKind} {s:TerminalPointNumbers}
 {b u n D χ h:ℤ} (pr:TerminalPointRows kind s)
 (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
   (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
   s.secondNumerator s.leading s.secondDenominator u n D)
 (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
   (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
   s.secondNumerator s.leading)
 (tw:(s.finalSource+u)%8≤1)
 (nd:u=0 → 0<n → 0<s.secondNumerator → n-n%2≤D ∧ (D+s.finalSource≤0 ∨ 8∣D+2*s.finalSource))
 (near:u=0 → 0<n → 0<s.secondNumerator → (n+s.finalSource)%8≤1)
 (strong:0<s.secondNumerator →
   2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator →
   (s.secondNumerator-s.firstDirection)+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator →
   u=0 ∧ 0<n ∧ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
     (2*s.terminalDenominator+s.finalSource)≤n ∨
     2*s.secondNumerator-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance≤2*n))
 (source:s.secondNumerator=0 → s.finalSource=1 → kind.lowAllowance+kind.threeCredit=0)
 (pole:s.secondNumerator=0 → s.secondNumerator-s.firstDirection≤0 ∨ 1≤kind.lowAllowance ∨ 2≤s.leading)
 (node:0<s.secondNumerator → kind.lowAllowance≤s.finalSource)
 (fee:∀ l:ℤ,l≤s.middle →
   l-(l-(s.secondNumerator-s.firstDirection))%2≤h ∧
   (0<u → 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator →
    min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+kind.lowAllowance)/2-1))
      (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)≤h))
 (contact:LogContactZero72 (2*s.terminalDenominator+s.finalSource) s.finalSource
   (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator
   s.middle s.firstDenominator s.crossPolynomial u n D h ∨
   LogContact72 (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator
    s.middle s.firstDenominator s.crossPolynomial u n D χ h) :
 0≤7*s.determinantRoot+7*(2*s.terminalDenominator+s.finalSource)-6*s.finalSource-
   3*(s.secondNumerator-s.firstDirection)-7*s.secondNumerator+48*kind.lowAllowance-
   8*b-20*kind.threeCredit+7*D+3*h+35*s.secondDenominator:=by
 have fp:=pr.first_factor
 have sp:=pr.second_factor
 have bb:=pr.D_eq
 have lo:=pr.uiX
 have initial:=pr.first_source_simple
 have cut:2*s.crossPolynomial≤2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by
  clear * - sp bb lo
  omega
 have mass:s.middle+s.leading-s.initialSource+4*s.crossPolynomial=2*(2*s.terminalDenominator+s.finalSource):=by
  clear * - fp sp bb
  omega
 have one (gz:s.secondNumerator=0) (r:2*s.terminalDenominator+s.finalSource=1)
    (k:s.determinantRoot=0) (w:s.secondNumerator-s.firstDirection=0) (i:kind.lowAllowance=0) : 2≤h:=by
  have b:=(fee 2 (uCTv pr gz r k w i)).1
  rw[w] at b
  exact b
 have three (v:kind.threeCredit=1) : s.leading=1 ∧ 2≤s.middle:=by
  have e:kind=.three:=by cases kind <;> simp_all [TerminalSiteKind.threeCredit]
  exact ⟨pr.three_leading e,pr.three_middle e⟩
 exact logarithmic_price ft mid pr.middle_lower (fee _ pr.middle_lower).1 (fee _ le_rfl).1
   one (fee _ le_rfl).2 tw nd near strong source pole node three pr.first_denominator_nonneg
   pr.cross_polynomial_nonneg cut mass (by clear * - initial;omega) (by clear * - initial;omega) contact
end ProximityPrize.SubmissionBinaryLower.T60
