import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalTransportBonuses6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSmallNative6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open AlphaTerminalLog6430 B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => algebraMap K L
local notation "ext" => (extend jK)

private theorem nz46 (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private noncomputable def supportSmall46 (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extended46 (u : E) (un : u≠0) (sites : Finset L) (h : supportSmall46 (ext u)⊆sites) :
    (∑ x∈sites,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

/-- The extra triple credit comes from summing the signed losses, including
the orders at zeroes of the shifted quotient. -/
private theorem smallTriple46 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (hv : kind.threeCredit=1)
    (c : ℤ) (hc : 0 ≤ c) (cg : n.secondNumerator-4 ≤ c) :
    2*n.shiftedLoss ≤ 2*n.determinant + n.crossOrder + n.secondCoefficient+c-10 := by
  let r := 2*n.terminalDenominator+n.finalSource
  let w := n.secondNumerator-n.firstDirection
  obtain ⟨hr, _, hk, _, _, _, _, _, hv1, _⟩ := wall1_basic pr
  obtain ⟨hi, ha, hW, _, heff⟩ := hv1 hv
  have loss : n.shiftedLoss=2*w-r := by
    have := pr.loss
    have ph := pr.phi_eq
    dsimp only [r,w]; omega
  have dr : n.crossOrder + n.secondCoefficient = r-n.finalSource := by
    have := pr.cross_formula
    have d := pr.D_eq
    dsimp only [r]; omega
  have de := pr.det_eq
  have e := pr.second_source_simple
  have rg : 2 ≤ r := by
    by_cases hz : n.secondNumerator=0
    · have h := wall1_caseA_bounds pr hz
      dsimp only [r]
      omega
    have hp : 0< n.secondNumerator := by have := pr.second_numerator_nonneg; omega
    by_cases hlt : n.crossPolynomial< n.secondNumerator
    · exact (wall1_caseB_lt pr hp hlt).2.2.2.2 hv
    · have := (wall1_caseB_ge pr hp (le_of_not_gt hlt)).2.1
      dsimp only [r]; omega
  by_cases hw : w ≤ r
  · have re : 2 ≤ r-n.finalSource := by dsimp only [r] at rg ⊢; omega
    dsimp only [w] at hw loss
    omega
  have hp : 0< n.secondNumerator := by
    by_contra h
    have hh := pr.second_numerator_nonneg
    have h₀ := wall1_caseA_bounds pr (by omega)
    dsimp only [w] at hw
    omega
  have cp : n.crossPolynomial< n.secondNumerator := by
    by_contra h
    have hh := (wall1_caseB_ge pr hp (le_of_not_gt h)).2.2
    dsimp only [w,r] at hw
    omega
  obtain ⟨hf, hθ, _, _, _⟩ := wall1_caseB_lt pr hp cp
  have hs : n.shiftedRoot=r-w := by
    have := pr.w_eq
    have ph := pr.phi_eq
    dsimp only [r,w]; omega
  have hpol : n.polarOrder=1+2*n.secondNumerator-2*w := by
    have := pr.polar_eq
    dsimp only [w]; omega
  have hmain : w = 2*n.secondNumerator+1-r := by
    have := pr.polar_triangle
    have ht := pr.shift_triangle
    omega
  have hcap : w+4≤2*r := by
    have := pr.shift_cap
    change n.wronskianOrder=r at hθ
    omega
  change w+4≤2*n.determinantRoot at hW
  omega

theorem native_alpha_small_power_place46 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (data : A.TerminalData B r) (input : NativeInputs A r)
    (J : K[X]) (Jn : J≠0) (H : ℕ) (Hcase : H=1 ∨ H=2 ∨ H=4)
    (power : A.secondG B=J^H) (x : L) :
    let nr := ord x (ext (planeMap J))
    2* (-ord x (ext (nativeShiftedQuotient s q r)))≤
      2*ord x (ext (nativeDeterminantValue p q r))+ord x (ext A.P)+ord x (ext B.next)+
        (H:ℤ)*(nr-nr%2)+10*squarePolarAllowance D x-10*alphaThreeCredit D x-
        2*orderOneCredit D x := by
  intro nr
  have h := native_alpha_small_power_place A B p0 bn qn r p2 q2 r2 Rn Tn Φzero norm width cap
    primitive J Jn H Hcase power x
  dsimp only at h
  by_cases hv : alphaThreeCredit D x = 1
  · obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
    obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atSite
    obtain ⟨_, ai, av⟩ := atSite.site_values
    let n := data.pointNumbers x m
    change TerminalPointRows kind n at pr
    have hi : squarePolarAllowance D x = 0 := by
      rw [ai]; rw [av] at hv
      exact ((wall1_basic pr).2.2.2.2.2.2.2.2.1 hv).1
    have hb : orderOneCredit D x = 0 := by
      have := one_le_allowance (D:=D) x
      have bn' : 0≤ orderOneCredit D x := by unfold orderOneCredit; split <;> decide
      clear * - this hi bn'
      omega
    have hn : n.secondNumerator=(H:ℤ)*nr := by
      change ord x (ext (planeMap (A.secondG B)))=_
      rw [power,map_pow,map_pow,ord_pow x ((_root_.map_ne_zero ext).mpr (nz46 _ Jn))]
    have hc : 0≤(H:ℤ)*(nr-nr%2) ∧ n.secondNumerator-4≤(H:ℤ)*(nr-nr%2) := by
      have np := pr.second_numerator_nonneg
      clear * - Hcase np hn
      rcases Hcase with he|he|he <;> rw [he] at hn ⊢ <;> norm_num at hn ⊢ <;> omega
    rw [hi,hb,hv]
    rw [av] at hv
    simp only [mul_zero,add_zero,sub_zero,mul_one]
    exact smallTriple46 pr hv _ hc.1 hc.2
  have hz : alphaThreeCredit D x=0 := by unfold alphaThreeCredit at hv ⊢; by_cases hv' : x ∈ alphaThreeSites D <;> simp [hv'] at hv ⊢
  rw [hz] at h ⊢
  dsimp only [nr]
  clear * - h
  omega

/-- Actual finite-pole bound in the three lower terminal power cases.
All signed contributions are summed on a common complete support. -/
theorem native_alpha_small_power_finite46 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (data : A.TerminalData B r) (input : NativeInputs A r)
    (j : ℕ) (js : j≤2) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
    (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
    8*(-spatialDegree (nativeShiftedQuotient s q r)) +
      ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) ≤
      2*(4*spatialDegree (nativeDeterminantValue p q r)+2*spatialDegree A.P+
        spatialDegree A.layer.next+20*((D.n0+D.n1:ℕ):ℤ)-4*(D.n1:ℤ)-20*(D.n3:ℤ))+4*(B.den.natDegree:ℤ) := by
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let f₂ := B.next
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  let poleSites := supportSmall46 (ext u)
  let sites := ((supportSmall46 (ext k)∪supportSmall46 (ext A.P))∪(supportSmall46 (ext f₂)∪poleSites))∪(alphaThreeSites D∪orderOneSites D)
  have zp : poleSites⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have sk : supportSmall46 (ext k)⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have sp : supportSmall46 (ext A.P)⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have sf : supportSmall46 (ext f₂)⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have st : alphaThreeSites D⊆sites := Finset.subset_union_left.trans Finset.subset_union_right
  have so : orderOneSites D⊆sites := Finset.subset_union_right.trans Finset.subset_union_right
  have kn := native_determinant_nonzero s p q r p2 q2 r2
  have pn := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 normal)
  have hc : (2:ℕ)^j=1 ∨ (2:ℕ)^j=2 ∨ (2:ℕ)^j=4 := by interval_cases j <;> decide
  have sum := Finset.sum_le_sum (s:=sites) (fun x _ =>
    native_alpha_small_power_place46 A B p0 bn qn r p2 q2 r2 Rn Tn Φzero normal width cap primitive data input a an _ hc gd x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum] at sum
  have h3sum : ∑ i ∈ sites, alphaThreeCredit D i = (D.n3 : ℤ) := by
    unfold alphaThreeCredit
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr st, alphaThreeSites_card D cap]
  rw [sum_extended46 u un sites zp,sum_extended46 k kn sites sk,sum_extended46 A.P pn sites sp,
    sum_extended46 f₂ B.next_ne sites sf,h3sum,sum_one_credit D sites so] at sum
  have ep := B6430Wall1Hasse2.second_ratio_even_root_cap_tight A B j a e an en df gd ed sites
  have em : 4*((2^j:ℕ):ℤ)*(∑ x∈sites,
      (ord x (ext (planeMap a))-ord x (ext (planeMap a))%2))≤4*(B.den.natDegree:ℤ)+
        (alphaY (C A.eta) B.num B.den).natDegree := by
    simpa only [extended_polynomial_order, terminalDerivativeCharge, ← Finset.mul_sum, mul_assoc] using ep
  rw [Finset.sum_sub_distrib] at em
  have low := sum_allowance_le D sites
  have deg := A.second_layer_degree_eq B
  change spatialDegree A.layer.next=2*spatialDegree f₂+_ at deg
  linarith only [sum,em,low,deg]

/-- The form of the terminal bound used by the rational projection. -/
theorem native_alpha_small_power_degree46 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (data : A.TerminalData B r) (input : NativeInputs A r)
    (j : ℕ) (js : j≤2) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
    (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
    8*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))-
       spatialDegree (planeMap q*nativeShiftedQuotient s q r)) +
      ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) ≤
      2*(4*spatialDegree (nativeDeterminantValue p q r)+2*spatialDegree A.P+
        spatialDegree A.layer.next+20*((D.n0+D.n1:ℕ):ℤ)-4*(D.n1:ℤ)-20*(D.n3:ℤ))+4*(B.den.natDegree:ℤ) := by
  have places := native_alpha_small_power_finite46 A B p0 bn qn r p2 q2 r2 Rn Tn Φzero normal width
    cap primitive data input j js a e an en df gd ed
  let u := nativeShiftedQuotient s q r
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have on : rationalOdd (nativeBetaCoefficient D)≠0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (nz46 _ A.layer.den_ne))
  rw [spatialDegree_mul (nz46 _ qn) un,spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width on]
  change 8*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))-
    (1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))+spatialDegree u))+((alphaY (C A.eta) B.num B.den).natDegree : ℤ)≤_
  linarith only [places]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

