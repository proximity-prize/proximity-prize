import ProximityPrize.SubmissionBinaryLower.EvenCore47
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem evenSite {kind : TerminalSiteKind} {n : TerminalPointNumbers} {b c P : ℤ}
    (pr : TerminalPointRows kind n)
    (s : AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
    (p0 : P=8 ∨ 16≤P)
    (hg : P ∣ n.secondNumerator)
    (hc : c = n.secondNumerator - P * ((n.secondNumerator/P)%2))
    (hp : P ∣ 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
      (n.secondNumerator-n.firstDirection))) :
    AstraLog6430.EvenSite47 P kind.lowAllowance b kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
      n.leading n.secondNumerator c := by
  obtain ⟨_,_,_,_,_,_,_,_,h3,_⟩ := wall1_basic pr
  have split : 0 ≤ c ∧ (n.secondNumerator = 0 ∨ n.secondNumerator = P ∨
      (2*P ≤ n.secondNumerator ∧ 2*n.secondNumerator ≤ 3*c)) := by
    rcases p0 with h|h
    · have := pr.second_numerator_nonneg
      subst P
      omega
    obtain ⟨cn,hg',hg''⟩ := charge_properties P _ c h pr.second_numerator_nonneg hg hc
    exact ⟨cn, hg'.imp_right <| Or.imp_right fun h => ⟨h,(hg'' h).1⟩⟩
  refine ⟨s,pr.leading_nonneg,fun h => (h3 h).2.1,split.1,hp,hg,?_⟩
  rcases split.2 with g0|gp
  · exact Or.inl (wall1_caseA_bounds pr g0).2.2.2.1
  have g8 : 8 ≤ n.secondNumerator := by omega
  by_cases hw : n.secondNumerator-n.firstDirection≤2*n.terminalDenominator+n.finalSource+kind.lowAllowance
  · exact Or.inl hw
  obtain ⟨_,_,_,_,main|corner⟩ := wall1_caseC_dichotomy pr g8 (by have := s.ii; omega)
  · obtain ⟨we,_,wu,_,pay,_⟩ := main
    exact Or.inr ⟨we,wu,pay,gp⟩
  obtain ⟨one,_,ww,_⟩ := corner
  omega

def EvenRow47 (A0 A1 V D0 U F W AA C0 : ℤ) (x : ℕ → ℚ) (z : ℚ) : Prop :=
  V*x 6 - A0*(x 4+x 5) + A1*x 5 ≤ D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
    F*yDegree x + AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)

def EvenRows47 (x : ℕ → ℚ) (z : ℚ) : Prop :=
  (32+4*(qDegree x-524288)≤yDegree x ∧ EvenRow47 44 12 13 15 11 4 15 3 4 x z) ∨
    (256+4*(qDegree x-524288)≤yDegree x ∧ EvenRow47 173 0 177 86 66 22 87 21 22 x z) ∨
    (1024+4*(qDegree x-524288)≤yDegree x ∧ EvenRow47 728 182 499 239 178 294 238 0 59 x z)

abbrev FourthRow47 := EvenRow47 173 0 177 86 66 22 87 21 22

theorem even_floor47 (input : NativeInputs A r) (j : ℕ) (J e : K[X])
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j)) :
    let x := terminalCoordinates A B r
    2*((2^j:ℕ):ℚ)+4*(qDegree x-524288)≤yDegree x := by
  have hj := A.locator_height_le_6422 B input.bn input.width j J e gPow dPow
  obtain ⟨low, high, ld, _, split⟩ := native_locator_exact_split j hj
  have deg := A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
  have he : 2*2^j + 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree := by
    rw [deg]
    exact le_max_left _ _
  have row := Nat.cast_le (α := ℚ) |>.mpr he
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,denominator_coordinate (A:=A) (B:=B) (r:=r),
    source_coordinate (A:=A) (B:=B) (r:=r)] at row
  dsimp only [qDegree]
  norm_num only [Nat.cast_ofNat] at row
  linarith only [row]

def EvenPowers47 (data : A.TerminalData B r) (j : ℕ) : Prop :=
  ∀ (x : L) (m : ℤ) {kind : TerminalSiteKind}, TerminalPointRows kind (data.pointNumbers x m) →
    let n := data.pointNumbers x m
    ((2 ^ j:ℕ):ℤ) ∣ 2*(n.secondDenominator+n.determinantRoot-
      (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))

theorem even_global47 (data : A.TerminalData B r) (input : NativeInputs A r)
    (j : ℕ) (level : ((2^j:ℕ):ℤ)=8 ∨ 16≤((2^j:ℕ):ℤ))
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
    (hpower : EvenPowers47 data j)
    (A0 A1 V D0 U F W AA C0 : ℤ)
    (hA : 0 ≤ A0) (hC : 0 ≤ C0)
    (pay : ∀ {i b v k t y w a G c : ℤ},
        AstraLog6430.EvenSite47 ((2^j:ℕ):ℤ) i b v k t y w a G c →
          V*v-A0*i+A1*b ≤ D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c) :
    EvenRow47 A0 A1 V D0 U F W AA C0 (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) := by
  let H := ((2^j:ℕ):ℤ)
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let k := ext A.terminalK
  let d := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let lead := planeMap (D.gj 2)
  let sites : Finset L :=
    ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
      (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪ terminalSupport (ext lead)) ∪
      ((D.gj 2).map jK).roots.toFinset
  have sg : terminalSupport g ⊆ sites := by intro x hx; simp [sites, hx]
  have sr : terminalSupport rv ⊆ sites := by intro x hx; simp [sites, hx]
  have sk : terminalSupport k ⊆ sites := by intro x hx; simp [sites, hx]
  have sd : terminalSupport d ⊆ sites := by intro x hx; simp [sites, hx]
  have sy : terminalSupport y ⊆ sites := by intro x hx; simp [sites, hx]
  have sv : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have sb : orderOneSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have sa : terminalSupport (ext lead) ⊆ sites := by intro x hx; simp [sites, hx]
  let odd (x : L) := ord x (ext lead)%2
  have osum : (∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites Finset.subset_union_right
    rw [h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [odd,lead]
    rw [extended_polynomial_order]; omega
  have asum : (∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ) := by
    rw [terminal_sum_degree (ext lead) sites sa, spatialDegree_extend jK lead (plane_ne D.g2_ne_zero)]
    exact spatialDegree_algebraMap _
  have hpoint (x : L) (_ : x ∈ sites) :
      V*alphaThreeCredit D x-A0*squarePolarAllowance D x+A1*orderOneCredit D x ≤
        D0*ord x k + U*(2*ord x d+ord x y) - W*(ord x g-ord x rv) - F*ord x y +
        AA*(ord x (ext lead)-odd x) + C0*terminalDerivativeCharge j J x := by
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
    obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atSite
    obtain ⟨_, ai, av⟩ := atSite.site_values
    let n := data.pointNumbers x m
    change TerminalPointRows kind n at pr
    have hg := terminal_power_order j J Jn x
    have hz := terminal_power_order j e en x
    dsimp only at hg hz
    rw [← gPow] at hg
    rw [← dPow] at hz
    have hGdiv : H ∣ n.secondNumerator := Int.dvd_iff_emod_eq_zero.mpr hg.2.1
    have hzdiv : H ∣ n.secondDenominator := Int.dvd_iff_emod_eq_zero.mpr hz.2.1
    have hc : terminalDerivativeCharge j J x = n.secondNumerator - H * ((n.secondNumerator/H)%2) := by
      change terminalDerivativeCharge j J x =
        ord x (ext (planeMap (A.secondG B))) - H * (ord x (ext (planeMap (A.secondG B))) / H % 2)
      have hd' : ((2^j:ℕ):ℤ) ∣ ord x (ext (planeMap (A.secondG B))) := hGdiv
      dsimp only [H]
      rw [hg.2.2.1, mul_sub, Int.mul_ediv_cancel' hd']
    have km : H ∣ 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
        (n.secondNumerator-n.firstDirection)) := by
      have h := hpower x m pr
      dsimp only at h
      rw [show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
        (n.secondNumerator-n.firstDirection)) =
        2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
        (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
      exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
    rw [ai,av]
    exact pay (evenSite pr (arithmetic_site data input atSite pr) level hGdiv hc km)
  have sum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree g sites sg, terminal_sum_degree rv sites sr, terminal_sum_degree k sites sk,
    terminal_sum_degree d sites sd, terminal_sum_degree y sites sy, sum_three_credit D input.cap sites sv,
    sum_one_credit D sites sb, osum, asum] at sum
  have low := mul_le_mul_of_nonneg_left (sum_allowance_le D sites) hA
  have charge := mul_le_mul_of_nonneg_left (second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites) hC
  obtain ⟨hg, hk, hy, hr, hd⟩ := wall1_global_degrees data input.bn input.qn input.q2 input.width
  change spatialDegree g = _ at hg
  change 2*spatialDegree k = _ at hk
  change spatialDegree y = _ at hy
  change spatialDegree rv = _ at hr
  change 2*spatialDegree d = _ at hd
  rw [hg,hy,hr] at sum
  have row :
      4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ)) ≤
      2*D0*spatialDegree (nativeDeterminantValue p q r)+
      4*U*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)-
      4*W*(524288+(B.den.natDegree:ℤ)-spatialDegree R)-
      4*F*(alphaY (C A.eta) B.num B.den).natDegree+
      4*AA*(((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))+
      C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree) := by
    linarith only [sum, low, charge, congrArg (D0*·) hk, congrArg (U*·) hd]
  have qRow := Int.cast_le (R := ℚ).mpr row
  push_cast at qRow
  rw [denominator_coordinate (A := A) (B := B) (r := r),
    source_coordinate (A := A) (B := B) (r := r),
    u_coordinate (A := A) (B := B) (r := r)] at qRow
  unfold EvenRow47 qDegree
  simp only [terminalCoordinates] at qRow ⊢
  push_cast
  linarith only [qRow]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
