import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogSum6430

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem fourth_eight (i b v kd r e w a : ℤ)
    (s : AstraLog6430.Site i b v kd r e w) (an : 0 ≤ a) (three : v=1 → a=1)
    (we : w=16+a-r) (wu : w≤2*r+i-4*v) (pay : 5*w≤32+4*r-2*e+5*i+2)
    (km : (kd-r+w)%4=0) :
    44*v-40*i ≤ 20*kd+15*r-20*w-5*e := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  by_cases large : 11 ≤ r
  · linarith only [so,ii,bn,eu,pay,large,iv]
  have lo : 5 ≤ r := by omega
  have hi : r ≤ 10 := by omega
  have aHi : a ≤ 9 := by omega
  have i01 : i=0 ∨ i=1 := by omega
  have v01 : v=0 ∨ v=1 := by omega
  rcases i01 with rfl | rfl <;> rcases v01 with rfl | rfl <;>
    interval_cases r <;> omega

private theorem fourth_site {kind : TerminalSiteKind} {n : TerminalPointNumbers} {b c : ℤ}
    (pr : TerminalPointRows kind n)
    (s : AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (gdiv : n.secondNumerator % 8 = 0)
    (charge : c = n.secondNumerator-n.secondNumerator%16)
    (kdiv : (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
      (n.secondNumerator-n.firstDirection))%4=0) :
    let w := n.secondNumerator-n.firstDirection
    let r := 2*n.terminalDenominator+n.finalSource
    44*kind.threeCredit-40*kind.lowAllowance ≤
      20*n.determinantRoot+15*r-20*w-5*n.finalSource+6*c := by
  intro w r
  obtain ⟨_, _, _, _, _, _, _, _, three, _⟩ := wall1_basic pr
  have cn : 0 ≤ c := by have := pr.second_numerator_nonneg; omega
  have re : n.finalSource ≤ r := by have := s.er; have := s.rn; have := s.en; have := s.eu; omega
  have bound : w ≤ r+kind.lowAllowance → (kind.threeCredit=1 → 2≤r) →
      44*kind.threeCredit-40*kind.lowAllowance ≤
        20*n.determinantRoot+15*r-20*w-5*n.finalSource+6*c := by
    intro hw h3
    by_cases hv : kind.threeCredit=1
    · have rr := h3 hv
      linarith only [s.so, s.ii, s.bn, s.eu, hw, rr, hv, cn]
    · have v0 : kind.threeCredit=0 := by have := s.vn; have := s.iv; have := s.ii; omega
      linarith only [s.so, s.ii, s.bn, hw, re, v0, cn]
  by_cases g0 : n.secondNumerator=0
  · have out := wall1_caseA_bounds pr g0
    exact bound out.2.2.2.1 (fun hv => (out.2.2.2.2.2 hv).1)
  have g8 : 8 ≤ n.secondNumerator := by have := pr.second_numerator_nonneg; omega
  have gp : 0 < n.secondNumerator := by omega
  by_cases hw : w ≤ r
  · apply bound (by have := s.ii; omega)
    intro hv
    by_cases hc : n.crossPolynomial < n.secondNumerator
    · exact (wall1_caseB_lt pr gp hc).2.2.2.2 hv
    · have hh := (wall1_caseB_ge pr gp (by omega)).2.1
      have hi := s.iv
      omega
  obtain ⟨_, _, _, _, main | corner⟩ := wall1_caseC_dichotomy pr g8 (by omega)
  · obtain ⟨we, _, wu, _, pay, _⟩ := main
    have an := pr.leading_nonneg
    by_cases small : n.secondNumerator = 8
    · have c0 : c = 0 := by omega
      rw [c0, mul_zero, add_zero]
      exact fourth_eight _ _ _ _ _ _ _ _ s an (fun hv => (three hv).2.1) (by omega) wu (by omega) kdiv
    · have hc : 2*n.secondNumerator ≤ 3*c := by omega
      have gg : 16 ≤ n.secondNumerator := by omega
      linarith only [s.so, s.eu, s.ii, s.vn, s.bn, an, we, wu, pay, hc, gg]
  · obtain ⟨i1, v0, ww, kk, rr, _, _⟩ := corner
    exact bound (by omega) (by intro hv; omega)

theorem fourth_three_global (data : A.TerminalData B r) (input : NativeInputs A r)
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^3)) (dPow : B.den = e^(2^3))
    (f : EL) (hf : rho data = f^4) : wall1Fourth (terminalCoordinates A B r) := by
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let k := ext A.terminalK
  let d := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let sites : Finset L :=
    ((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
    (terminalSupport y ∪ alphaThreeSites D)
  have sg : terminalSupport g ⊆ sites := by intro x hx; simp [sites, hx]
  have sr : terminalSupport rv ⊆ sites := by intro x hx; simp [sites, hx]
  have sk : terminalSupport k ⊆ sites := by intro x hx; simp [sites, hx]
  have sd : terminalSupport d ⊆ sites := by intro x hx; simp [sites, hx]
  have sy : terminalSupport y ⊆ sites := by intro x hx; simp [sites, hx]
  have sv : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have fn : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf, z, zero_pow (by decide)])
  have hpoint (x : L) (_ : x ∈ sites) :
      44*alphaThreeCredit D x-40*squarePolarAllowance D x ≤
        20*ord x k+15*(2*ord x d+ord x y)-20*(ord x g-ord x rv)-5*ord x y+
          6*terminalDerivativeCharge 3 J x := by
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
    obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atSite
    obtain ⟨_, ai, av⟩ := atSite.site_values
    let n := data.pointNumbers x m
    change TerminalPointRows kind n at pr
    have hG := terminal_power_order 3 J Jn x
    have hZ := terminal_power_order 3 e en x
    dsimp only at hG hZ
    rw [← gPow] at hG
    rw [← dPow] at hZ
    have g8 : n.secondNumerator % 8 = 0 := hG.2.1
    have z8 : n.secondDenominator % 8 = 0 := hZ.2.1
    have hc : terminalDerivativeCharge 3 J x = 8*(n.secondNumerator/8-(n.secondNumerator/8)%2) :=
      hG.2.2.1
    have hr := rho_order data x m pr
    rw [hf, ord_pow x fn] at hr
    change 4*ord x f = n.secondDenominator+n.determinantRoot-
      (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at hr
    have ch : terminalDerivativeCharge 3 J x = n.secondNumerator-n.secondNumerator%16 := by
      clear * - hc g8
      omega
    have km : (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
        (n.secondNumerator-n.firstDirection))%4 = 0 := by
      clear * - hr z8
      omega
    rw [ai, av]
    change 44*kind.threeCredit-40*kind.lowAllowance ≤
      20*n.determinantRoot+15*(2*n.terminalDenominator+n.finalSource)-
        20*(n.secondNumerator-n.firstDirection)-5*n.finalSource+6*terminalDerivativeCharge 3 J x
    exact fourth_site (b := orderOneCredit D x) pr (arithmetic_site data input atSite pr) g8 ch km
  have sum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, sum_three_credit D input.cap sites sv] at sum
  have low := sum_allowance_le D sites
  have charge := second_ratio_even_root_cap_tight A B 3 J e Jn en df gPow dPow sites
  obtain ⟨hg, hk, hy, hr, hd⟩ := wall1_global_degrees data input.bn input.qn input.q2 input.width
  change spatialDegree g = _ at hg
  change 2*spatialDegree k = _ at hk
  change spatialDegree y = _ at hy
  change spatialDegree rv = _ at hr
  change 2*spatialDegree d = _ at hd
  have row :
      40*524288-40*spatialDegree R+28*(B.den.natDegree:ℤ)-20*spatialDegree (nativeDeterminantValue p q r)-
        30*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
        7*(alphaY (C A.eta) B.num B.den).natDegree-80*((D.n0+D.n1:ℕ):ℤ)+88*(D.n3:ℤ) ≤ 0 := by
    linarith only [sum, low, charge, hg, hk, hy, hr, hd]
  have qRow := Int.cast_le (R := ℚ).mpr row
  push_cast at qRow
  rw [denominator_coordinate (A := A) (B := B) (r := r),
    source_coordinate (A := A) (B := B) (r := r),
    u_coordinate (A := A) (B := B) (r := r)] at qRow
  let x := terminalCoordinates A B r
  have eq : qDegree x-524288 = (x 18-x 19)/2 := by unfold qDegree; ring
  change wall1Fourth x
  unfold wall1Fourth
  rw [eq]
  change 20971520-40*x 14+28*((x 18-x 19)/2)-20*x 10-30*uDegree x+
    7*yDegree x-80*(x 4+x 5)+88*x 6 ≤ 0 at qRow
  linarith only [qRow]


/-- For the fourth-power root, parity rules out equality in the basic charge
when the final source has odd order. -/
private theorem correction_int (i b v k r w e : ℤ)
    (ss : AstraLog6430.Site i b v k r e w)
    (wu : w ≤ 2*r+i)
    (km : (k-r+w)%4=0) :
    -(2*v)-2*i ≤ k+r-w-2*e := by
  obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩ := ss
  have a : 0 ≤ k+r-w+2*i := by omega
  by_cases z : k+r-w+2*i=0
  · have ww : w=2*r+i := by omega
    have rr : r%2=0 := by omega
    omega
  · have two : 2 ≤ k+r-w+2*i := by omega
    omega

theorem fourth_three_correction (data : A.TerminalData B r) (input : NativeInputs A r)
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^3)) (dPow : B.den = e^(2^3))
    (f : EL) (hf : rho data = f^4) : wall1Correction (terminalCoordinates A B r) := by
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let k := ext A.terminalK
  let d := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let sites : Finset L :=
    ((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
    (terminalSupport y ∪ alphaThreeSites D)
  have sg : terminalSupport g ⊆ sites := by intro x hx; simp [sites, hx]
  have sr : terminalSupport rv ⊆ sites := by intro x hx; simp [sites, hx]
  have sk : terminalSupport k ⊆ sites := by intro x hx; simp [sites, hx]
  have sd : terminalSupport d ⊆ sites := by intro x hx; simp [sites, hx]
  have sy : terminalSupport y ⊆ sites := by intro x hx; simp [sites, hx]
  have sv : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have fn : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf, z, zero_pow (by decide)])
  have hpoint (x : L) (_ : x ∈ sites) :
      -(2*alphaThreeCredit D x)-2*squarePolarAllowance D x ≤
        ord x k + (2*ord x d+ord x y) - (ord x g-ord x rv) - 2*ord x y := by
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
    obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atSite
    obtain ⟨_, ai, av⟩ := atSite.site_values
    let n := data.pointNumbers x m
    change TerminalPointRows kind n at pr
    have hG := terminal_power_order 3 J Jn x
    have hZ := terminal_power_order 3 e en x
    dsimp only at hG hZ
    rw [← gPow] at hG
    rw [← dPow] at hZ
    have g8 : n.secondNumerator % 8 = 0 := hG.2.1
    have z8 : n.secondDenominator % 8 = 0 := hZ.2.1
    have hc : terminalDerivativeCharge 3 J x = 8*(n.secondNumerator/8-(n.secondNumerator/8)%2) :=
      hG.2.2.1
    have hr := rho_order data x m pr
    rw [hf, ord_pow x fn] at hr
    change 4*ord x f = n.secondDenominator+n.determinantRoot-
      (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at hr
    have ch : terminalDerivativeCharge 3 J x = n.secondNumerator-n.secondNumerator%16 := by
      clear * - hc g8
      omega
    have km : (n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
        (n.secondNumerator-n.firstDirection))%4 = 0 := by
      clear * - hr z8
      omega
    have wu : n.secondNumerator-n.firstDirection ≤
        2*(2*n.terminalDenominator+n.finalSource)+kind.lowAllowance := by
      have s := arithmetic_site data input atSite pr
      have rn : 0 ≤ 2*n.terminalDenominator+n.finalSource := s.rn
      have ni := s.ii
      have vn := s.vn
      by_cases g0 : n.secondNumerator=0
      · have := (wall1_caseA_bounds pr g0).2.2.2.1
        omega
      by_cases le : n.secondNumerator-n.firstDirection ≤ 2*n.terminalDenominator+n.finalSource
      · omega
      have ge : 8 ≤ n.secondNumerator := by have := pr.second_numerator_nonneg; omega
      obtain ⟨_,_,_,_,main|corner⟩ := wall1_caseC_dichotomy pr ge (by omega)
      · have := main.2.2.1
        omega
      · have := corner.1
        have := corner.2.2.1
        omega
    rw [ai,av]
    change -(2*kind.threeCredit)-2*kind.lowAllowance ≤
      n.determinantRoot + (2*n.terminalDenominator+n.finalSource) -
        (n.secondNumerator-n.firstDirection) - 2*n.finalSource
    exact correction_int _ (orderOneCredit D x) _ _ _ _ _ (arithmetic_site data input atSite pr) wu km
  have sum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, sum_three_credit D input.cap sites sv] at sum
  have low := sum_allowance_le D sites
  have charge := second_ratio_even_root_cap_tight A B 3 J e Jn en df gPow dPow sites
  obtain ⟨hg, hk, hy, hr, hd⟩ := wall1_global_degrees data input.bn input.qn input.q2 input.width
  change spatialDegree g = _ at hg
  change 2*spatialDegree k = _ at hk
  change spatialDegree y = _ at hy
  change spatialDegree rv = _ at hr
  change 2*spatialDegree d = _ at hd
  have row :
      2*(524288+(B.den.natDegree:ℤ))+4*(alphaY (C A.eta) B.num B.den).natDegree ≤
        spatialDegree (nativeDeterminantValue p q r)+
        2*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)+
        2*spatialDegree R+4*(D.n3:ℤ)+4*((D.n0+D.n1:ℕ):ℤ) := by
    linarith only [sum, low, hg, hk, hy, hr, hd]
  have qRow := Int.cast_le (R := ℚ).mpr row
  push_cast at qRow
  rw [denominator_coordinate (A := A) (B := B) (r := r),
    source_coordinate (A := A) (B := B) (r := r),
    u_coordinate (A := A) (B := B) (r := r)] at qRow
  let x := terminalCoordinates A B r
  change wall1Correction x
  unfold wall1Correction qDegree
  change 2*(524288+(x 18-x 19)/2)+4*yDegree x ≤
    x 10+2*uDegree x+2*x 14+4*x 6+4*(x 4+x 5) at qRow
  linarith only [qRow]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
