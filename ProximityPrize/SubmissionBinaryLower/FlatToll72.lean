import ProximityPrize.SubmissionBinaryLower.FlatCost72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem uCEQ {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D d χ:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (bz:kind=.zero -> b=0) (dbn:0<=db)
  (tw:(s.finalSource+u)%8<=1)
  (nd:u=0 -> 0<n -> 0<s.secondNumerator -> n-n%2<=D /\ (D+s.finalSource<=0 \/ 8∣D+2*s.finalSource))
  (no:0<s.secondNumerator -> kind.lowAllowance<=s.finalSource)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (strong:∀ c:ℤ, 4*c<=s.leading -> 2*c<=s.middle+kind.lowAllowance ->
    0<s.secondNumerator -> 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator+3*c ->
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator ->
    u=0 /\ 0<n /\ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)<=n \/
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance<=2*n))
  (pay:let j:=(s.secondNumerator-s.secondDenominator)/32
       2229*(j-j%2+2*(s.secondDenominator/32))-200*((s.finalSource+u)%8)<=d)
  (near:u=0 -> 0<n -> 0<s.secondNumerator -> (n+s.finalSource)%8<=1 /\
    (let j:=(s.secondNumerator-s.secondDenominator)/32
     let t:=(n+s.finalSource)/8
     2229*(j-j%2+2*(s.secondDenominator/32))+800*(t-t%2)-200*s.finalSource<=d))
  (cuts:ush kind.lowAllowance (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator u D χ)
  (chi0:s.crossPolynomial=0 -> 0<=χ) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  1676*db+985*dp-24*dt<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 dsimp only
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=by clear * - an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+kind.lowAllowance:=by clear * - ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=by clear * - si;omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have cb:=pr.middle_lower
  have ne:=strong 0 ha (by clear * - cb;omega)
  have p:=uAu7 ft tw nd no (c:=0) (by clear * - ha;omega) (by decide)
     (by clear * - hk;omega) (by clear * - hw;omega) (by clear * - rn;omega) (.inl rfl) mid ne pay near cuts
  clear * - p
  omega
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  have zn:=ft.zn
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have bi:=ft.st.bi
  have cx:=raw.cross
  have cf:=pr.umD
  have de:=pr.D_eq
  have chi:=chi0 (by clear * - cx cf de e r;omega)
  have bound:0<=d:=by
   dsimp only at pay
   clear * - ou k r w e zd zn gg pay
   omega
  clear * - ou k r w e zd zn hd gg lo three chi bound
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource:=by
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! bad
  have ni:kind.lowAllowance=1:=by clear * - bad ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.originY kn
  have sy:=pr.originY1 kn
  have low:=pr.cross_low
  have zn:=pr.second_denominator_nonneg
  have fd:=pr.first_denominator_nonneg
  clear * - bad ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy <;> omega
 have ne:=strong dt (by clear * - ca;omega) (by clear * - cb;omega)
 have p:=uAu7 ft tw nd no (c:=dt) ca (by clear * - ch;omega)
   ck (by clear * - so;omega) cr (.inr raw.three) mid ne pay near cuts
 clear * - p
 omega
open ucl
set_option maxHeartbeats 3500000
theorem uCEQ75 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D d₁ d₂ χ:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (bz:kind=.zero -> b=0) (dbn:0<=db)
  (tw:(s.finalSource+u)%8<=1)
  (nd:u=0 -> 0<n -> 0<s.secondNumerator -> n-n%2<=D /\ (D+s.finalSource<=0 \/ 8∣D+2*s.finalSource))
  (no:0<s.secondNumerator -> kind.lowAllowance<=s.finalSource)
  (pol:s.secondNumerator=0 -> s.secondNumerator-s.firstDirection<=0 \/ 1<=kind.lowAllowance \/ 2<=s.leading)
  (src:s.secondNumerator=0 -> s.finalSource=1 -> kind.lowAllowance+kind.threeCredit=0)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (strong:∀ c:ℤ, 4*c<=s.leading -> 2*c<=s.middle+kind.lowAllowance ->
    0<s.secondNumerator -> 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator+3*c ->
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator ->
    u=0 /\ 0<n /\ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)<=n \/
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance<=2*n))
  (pay1:let j:=(s.secondNumerator-s.secondDenominator)/32
       j-j%2+2*(s.secondDenominator/32)<=d₁)
  (pay2:-2*((s.finalSource+u)%8)<=d₂)
  (near:u=0 -> 0<n -> 0<s.secondNumerator -> (n+s.finalSource)%8<=1 /\
    8*((n+s.finalSource)/8-((n+s.finalSource)/8)%2)-2*s.finalSource<=d₂)
  (cuts:ush75 kind.lowAllowance (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator u D χ s.middle)
  (chi0:s.crossPolynomial=0 -> 0<=χ) (dpar:-(u%2)<=D) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*d₁+(13)*s.secondDenominator+(6)*db+(-4)*dp+(-10)*dt+(13)*(2*r-s.middle):=by
 dsimp only
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=by clear * - an;omega
 have hk:2*(0:ℤ)<=s.determinantRoot+kind.lowAllowance:=by clear * - ki;omega
 have hw:3*(0:ℤ)<=2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=by clear * - si;omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have cb:=pr.middle_lower
  have ne:=strong 0 ha (by clear * - cb;omega)
  have p:=uAu775 ft tw nd no pol src (c:=0) (by clear * - ha;omega) (by decide)
     (by clear * - hk;omega) (by clear * - hw;omega) (by clear * - rn;omega) (.inl rfl) mid ne pay1 pay2 near cuts
  clear * - p
  omega
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  have zn:=ft.zn
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have bi:=ft.st.bi
  have cx:=raw.cross
  have cf:=pr.umD
  have de:=pr.D_eq
  have chi:=chi0 (by clear * - cx cf de e r;omega)
  have bb:=ft.st.bn
  have aux:0<=d₁/\0<=d₂/\0<=D:=by
   dsimp only at pay1
   clear * - ou k r w e zd zn gg pay1 pay2 dpar
   omega
  have mm:=raw.middle
  clear * - ou k r w e zd zn hd gg lo three chi aux dbn an bi bb mm
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt<=2*s.terminalDenominator+s.finalSource:=by
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! bad
  have ni:kind.lowAllowance=1:=by clear * - bad ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.originY kn
  have sy:=pr.originY1 kn
  have low:=pr.cross_low
  have zn:=pr.second_denominator_nonneg
  have fd:=pr.first_denominator_nonneg
  clear * - bad ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy <;> omega
 have ne:=strong dt (by clear * - ca;omega) (by clear * - cb;omega)
 have p:=uAu775 ft tw nd no pol src (c:=dt) ca (by clear * - ch;omega)
   ck (by clear * - so;omega) cr (.inr raw.three) mid ne pay1 pay2 near cuts
 clear * - p
 omega
end ProximityPrize.SubmissionBinaryLower.T60
