import ProximityPrize.SubmissionBinaryLower.LogRate72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1400000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace

private theorem log_middle72 {kind:TerminalSiteKind} {s:TerminalPointNumbers}
 (pr:TerminalPointRows kind s)
 (gz:s.secondNumerator=0) (r:2*s.terminalDenominator+s.finalSource=1)
 (k:s.determinantRoot=0) (w:s.secondNumerator-s.firstDirection=0)
 (i:kind.lowAllowance=0) : 2≤s.middle:=by
 have h0:=pr.source_lower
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

theorem log_toll72 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D h:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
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
 have ok:=log_rate72 ft mid nd (h:=h) (by
   have lm:=fee _ pr.middle_lower
   refine ⟨lm.1,?_,?_⟩
   ·intro gz r k w i
    have pp:=(fee 2 (log_middle72 pr gz r k w i)).1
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
end ProximityPrize.SubmissionBinaryLower.T60
