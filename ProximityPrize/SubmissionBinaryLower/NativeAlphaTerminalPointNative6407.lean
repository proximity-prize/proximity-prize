import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalResultantOrders6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSourceOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalCost6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
set_option Elab.async false

-- merged module NativeAlphaTerminalPointShape6407
section Merged_NativeAlphaTerminalPointShape6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

inductive TerminalSiteKind
  | exterior | high | exception | three | one | zero

def TerminalSiteKind.isNode : TerminalSiteKind → ℤ
  | .exterior => 0
  | _ => 1

def TerminalSiteKind.lowAllowance : TerminalSiteKind → ℤ
  | .one | .zero => 1
  | _ => 0

def TerminalSiteKind.threeCredit : TerminalSiteKind → ℤ
  | .three => 1
  | _ => 0

def TerminalSiteKind.smallBonus : TerminalSiteKind → ℤ
  | .three => -208
  | .one => 144
  | .zero => 184
  | _ => 0

def TerminalSiteKind.logBonus : TerminalSiteKind → ℤ
  | .exception => 1
  | .three => 7
  | .one | .zero => -7
  | _ => 0

def TerminalSiteKind.lossBonus : TerminalSiteKind → ℤ
  | .exception => 4
  | .three => -168
  | .one => 116
  | .zero => 168
  | _ => 0

inductive TerminalSiteAt (D : KerD45Data) (x : L) : TerminalSiteKind → Prop
  | exterior (away : ¬∃ i : I, x=jK (BinaryIRSProfile.domain i)) : TerminalSiteAt D x .exterior
  | high (i : I) (atNode : x=jK (BinaryIRSProfile.domain i)) (two : D.k i=2)
      (regular : ¬terminalExceptional D i) : TerminalSiteAt D x .high
  | exception (i : I) (atNode : x=jK (BinaryIRSProfile.domain i)) (exc : terminalExceptional D i) :
      TerminalSiteAt D x .exception
  | three (i : I) (atNode : x=jK (BinaryIRSProfile.domain i)) (three : D.k i=3) : TerminalSiteAt D x .three
  | one (i : I) (atNode : x=jK (BinaryIRSProfile.domain i)) (one : D.k i=1) : TerminalSiteAt D x .one
  | zero (i : I) (atNode : x=jK (BinaryIRSProfile.domain i)) (zero : D.k i=0) : TerminalSiteAt D x .zero

theorem exists_terminalSiteAt (D : KerD45Data) (cap : ∀ j,D.k j≤3) (site : L) :
    ∃ kind, TerminalSiteAt D site kind := by
  by_cases n : ∃ j : I, site=jK (BinaryIRSProfile.domain j)
  · obtain ⟨j,jx⟩ := n
    have a := cap j
    have kinds : D.k j=0 ∨ D.k j=1 ∨ D.k j=2 ∨ D.k j=3 := by omega
    rcases kinds with k|k|k|k
    · exact ⟨.zero,.zero j jx k⟩
    · exact ⟨.one,.one j jx k⟩
    · by_cases ex : terminalExceptional D j
      · exact ⟨.exception,.exception j jx ex⟩
      · exact ⟨.high,.high j jx k ex⟩
    · exact ⟨.three,.three j jx k⟩
  · exact ⟨.exterior,.exterior n⟩

theorem terminal_allowance_at {D : KerD45Data} {j : I} {x : L}
    (jx : x=jK (BinaryIRSProfile.domain j)) :
    squarePolarAllowance D x=(if D.k j<2 then 1 else 0) := by
  unfold squarePolarAllowance
  have e : x∈squarePolarLowNodes D ↔ D.k j<2 := by
    constructor
    · intro hit
      obtain ⟨i,im,ix⟩ := Finset.mem_map.mp hit
      have ix' : jK (BinaryIRSProfile.domain i)=x := ix
      rw [jx] at ix'
      have ij := BinaryIRSProfile.domain.injective ((jK).injective ix')
      subst i
      exact (Finset.mem_filter.mp im).2
    · intro l
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩,jx.symm⟩
  simp only [e]

theorem TerminalSiteAt.site_values {D : KerD45Data} {x : L} {kind : TerminalSiteKind}
    (site : TerminalSiteAt D x kind) :
    ord x (ext (planeMap Ndom))=kind.isNode ∧
    squarePolarAllowance D x=kind.lowAllowance ∧ alphaThreeCredit D x=kind.threeCredit := by
  cases site with
  | exterior n =>
    have i0 : squarePolarAllowance D x=0 := by
      unfold squarePolarAllowance
      apply if_neg
      intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
      exact n ⟨j,hj.symm⟩
    exact ⟨square_polar_order_locator_exterior x n,i0,alphaThreeCredit_exterior D x n⟩
  | high j jx n h =>
    exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw [terminal_allowance_at jx,n]; decide,
      by rw [alphaThreeCredit_at D j x jx,n]; decide⟩
  | exception j jx h =>
    exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw [terminal_allowance_at jx,h.1]; decide,
      by rw [alphaThreeCredit_at D j x jx,h.1]; decide⟩
  | three j jx n =>
    exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw [terminal_allowance_at jx,n]; decide,
      by rw [alphaThreeCredit_at D j x jx,n]; decide⟩
  | one j jx n =>
    exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw [terminal_allowance_at jx,n]; decide,
      by rw [alphaThreeCredit_at D j x jx,n]; decide⟩
  | zero j jx n =>
    exact ⟨square_polar_order_locator x ⟨j,jx⟩,by rw [terminal_allowance_at jx,n]; decide,
      by rw [alphaThreeCredit_at D j x jx,n]; decide⟩

structure TerminalPointNumbers where
  leading : ℤ
  middle : ℤ
  firstCoefficient : ℤ
  firstNumerator : ℤ
  secondNumerator : ℤ
  initialSource : ℤ
  finalSource : ℤ
  effectivePole : ℤ
  determinant : ℤ
  crossOrder : ℤ
  shiftedLoss : ℤ
  firstDirection : ℤ
  wronskianOrder : ℤ
  secondCoefficient : ℤ
  crossPolynomial : ℤ
  secondDenominator : ℤ
  firstDenominator : ℤ
  determinantRoot : ℤ
  polarOrder : ℤ
  shiftedRoot : ℤ
  firstCompanion : ℤ
  terminalDenominator : ℤ
  terminalVOrder : ℤ
  resultantDirection : ℤ

namespace TerminalPointNumbers

def halfPole (n : TerminalPointNumbers) : ℤ := (n.effectivePole+1)/2

def middlePayment (n : TerminalPointNumbers) (allowance : ℤ) : ℤ :=
  (max 0 (n.wronskianOrder-n.halfPole-n.middle-allowance)+1)/2

def signedCost (n : TerminalPointNumbers) : ℤ := n.shiftedLoss-n.determinant

def poleV (n : TerminalPointNumbers) : ℤ := max 0 (-n.terminalVOrder)

def positiveExcess (n : TerminalPointNumbers) : ℤ := max 0 (n.secondNumerator-3*n.terminalDenominator)

def quarticLimit (n : TerminalPointNumbers) (k : TerminalSiteKind) : ℤ :=
  max (n.leading+3*k.lowAllowance) (max (4*n.effectivePole+4*k.lowAllowance-k.isNode)
    (2*n.effectivePole+n.leading+2*k.lowAllowance-n.middle))

end TerminalPointNumbers

namespace TerminalPointNumbers

def logTarget (n : TerminalPointNumbers) (k : TerminalSiteKind) : ℤ :=
  n.secondNumerator+k.logBonus-3*n.terminalDenominator-(n.determinantRoot-n.signedCost)

def logSigma (n : TerminalPointNumbers) : ℤ :=
  3*n.determinantRoot-2*n.terminalDenominator-n.resultantDirection-n.finalSource

def logFirst (n : TerminalPointNumbers) : ℤ :=
  n.secondDenominator+n.leading+n.resultantDirection+
    2*(n.secondNumerator-3*n.terminalDenominator)-2*n.terminalVOrder-n.finalSource

def logSecond (n : TerminalPointNumbers) : ℤ := n.secondNumerator+n.firstDenominator-n.crossPolynomial

def fourthFirst (n : TerminalPointNumbers) : ℤ :=
  4*n.poleV+n.secondDenominator+n.leading+
    2*(n.secondNumerator-3*n.terminalDenominator)+2*n.resultantDirection-n.terminalVOrder

def fourthSecond (n : TerminalPointNumbers) : ℤ :=
  4*n.poleV+n.secondNumerator-n.terminalDenominator+n.resultantDirection+
    n.finalSource+n.firstDenominator+n.secondCoefficient+n.terminalVOrder

end TerminalPointNumbers

structure TerminalPointRows (kind : TerminalSiteKind) (n : TerminalPointNumbers) : Prop where
  leading_nonneg : 0≤ n.leading
  middle_lower : -kind.lowAllowance≤ n.middle
  source_lower : -kind.lowAllowance≤ n.firstCoefficient
  first_numerator_nonneg : 0≤ n.firstNumerator
  second_numerator_nonneg : 0≤ n.secondNumerator
  first_denominator_nonneg : 0≤ n.firstDenominator
  second_denominator_nonneg : 0≤ n.secondDenominator
  cross_nonneg : 0≤ n.crossOrder
  cross_polynomial_nonneg : 0≤ n.crossPolynomial
  effective_pole_nonneg : 0≤ n.effectivePole
  effective_pole_cap : n.effectivePole≤2*n.wronskianOrder
  first_source_simple : n.initialSource=0 ∨ n.initialSource=1
  second_source_simple : n.finalSource=0 ∨ n.finalSource=1
  first_factor : n.leading+n.middle=2*n.firstCoefficient+n.initialSource
  second_factor : n.firstCoefficient=2*n.secondCoefficient+n.finalSource
  wronskian : n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator
  determinant_lower : 2*n.halfPole-2*kind.lowAllowance≤ n.determinant
  shift_cap : n.shiftedLoss≤ max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance
  polar_exact : n.halfPole> n.wronskianOrder-n.effectivePole →
    n.wronskianOrder-n.effectivePole-kind.lowAllowance-n.leading=2*n.firstDirection
  middle_plane : n.firstNumerator-kind.lowAllowance-n.firstDirection-
    n.middlePayment kind.lowAllowance≤ n.crossOrder
  cross_formula : n.crossOrder=n.secondCoefficient+2*n.crossPolynomial
  cross_low : min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)≤ n.crossPolynomial
  cross_upper_first : min n.crossPolynomial (n.secondNumerator+n.firstDenominator)≤ n.firstNumerator+n.secondDenominator
  cross_upper_second : min n.crossPolynomial (n.firstNumerator+n.secondDenominator)≤ n.secondNumerator+n.firstDenominator
  w_eq : n.firstCompanion=n.shiftedRoot-n.firstCoefficient-n.firstNumerator
  phi_eq : n.firstCompanion=n.crossPolynomial+(n.firstDirection-n.secondNumerator)
  det_eq : n.determinant=2*n.determinantRoot
  polar_eq : n.polarOrder=n.leading+2*n.firstDirection
  polar_triangle : min n.determinantRoot n.shiftedRoot≤ n.polarOrder
  root_triangle : min n.polarOrder n.shiftedRoot≤ n.determinantRoot
  shift_triangle : min n.determinantRoot n.polarOrder≤ n.shiftedRoot
  loss : n.shiftedLoss=-(n.firstCoefficient+2*n.firstCompanion)
  D_eq : n.terminalDenominator=n.secondCoefficient+n.crossPolynomial
  V_eq : n.terminalVOrder=n.determinantRoot-2*n.terminalDenominator
  S_eq : n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator
  coprime_second : n.secondNumerator=0 ∨ n.secondDenominator=0
  originY : kind.isNode=1 → n.initialSource=(if 0< n.firstNumerator then 1 else 0)
  originY1 : kind.isNode=1 → n.finalSource=(if 0< n.secondNumerator then 1 else 0)
  exteriorY1 : kind.isNode=0 → 0< n.secondNumerator → n.finalSource=0
  quartic_limit : -(max (n.leading+3*kind.lowAllowance)
    (max (4*n.effectivePole+4*kind.lowAllowance-kind.isNode)
      (2*n.effectivePole+n.leading+2*kind.lowAllowance-n.middle)))≤
      n.finalSource+4*(n.firstDirection-n.secondNumerator)
  quartic_first : 0< n.effectivePole →
    min (3*(kind.isNode-kind.lowAllowance))
      (min (n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.effectivePole)
        (n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)))≤
      n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.effectivePole
  R_lower_node : kind.isNode=1 →
    -(max (n.leading+3*kind.lowAllowance)
      (max (4*n.effectivePole+4*kind.lowAllowance-kind.isNode)
        (2*n.effectivePole+n.leading+2*kind.lowAllowance-n.middle)))≤4*n.firstDirection
  polar_lower : min n.halfPole (n.wronskianOrder-n.effectivePole)-kind.lowAllowance≤
    n.leading+2*n.firstDirection
  high_leading : kind=.high → n.leading=0
  exception_leading : kind=.exception → 1≤ n.leading
  three_leading : kind=.three → n.leading=1
  three_middle : kind=.three → 2≤ n.middle
  high_resultant : kind.isNode=1 →
    (kind=.high ∨ kind=.exception ∨ kind=.three) → 11≤11+n.leading+n.finalSource+4*n.resultantDirection
  zero_resultant : kind=.zero → 0≤11+n.leading+n.finalSource+4*n.resultantDirection
  three_resultant : kind=.three → 29≤11+n.leading+n.finalSource+4*n.resultantDirection
  one_resultant : kind=.one → 1≤11+n.leading+n.finalSource+4*n.resultantDirection
  three_effective_pole_cap : kind=.three → n.effectivePole+4≤2*n.wronskianOrder

noncomputable def NativeAlphaData.TerminalData.pointNumbers
    {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r) (x : L) (m : ℤ) : TerminalPointNumbers where
  leading := ord x (ext (planeMap (D.gj 2)))
  middle := ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
  firstCoefficient := ord x (ext A.layer.next)
  firstNumerator := ord x (ext (planeMap A.G))
  secondNumerator := ord x (ext (planeMap (A.secondG B)))
  initialSource := ord x (ext (planeMap A.Y))
  finalSource := ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
  effectivePole := m
  determinant := ord x (ext (nativeDeterminantValue p q r))
  crossOrder := ord x (ext A.P)
  shiftedLoss := -ord x (ext (nativeShiftedQuotient s q r))
  firstDirection := ord x (ext R)
  wronskianOrder := ord x (ext (planeMap q))
  secondCoefficient := ord x (ext B.next)
  crossPolynomial := ord x (ext (A.terminalCross B))
  secondDenominator := ord x (ext (planeMap B.den))
  firstDenominator := ord x (ext (planeMap A.layer.den))
  determinantRoot := ord x (ext A.terminalK)
  polarOrder := ord x (ext A.terminalPolar)
  shiftedRoot := ord x (ext (A.terminalK+A.terminalPolar))
  firstCompanion := ord x (ext A.phi)
  terminalDenominator := ord x (ext (A.terminalD B))
  terminalVOrder := ord x (ext (A.terminalV B))
  resultantDirection := ord x (ext data.S)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativeAlphaTerminalPointShape6407

-- merged module NativeAlphaTerminalPointNative6407
section Merged_NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (p : K[X]) (h : p≠0) : planeMap p≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

private theorem le_drop_credit (m i c k : ℤ) (c0 : 0≤ c)
    (h : 2*m-2*i+4*c≤ k) : 2*m-2*i≤ k := by omega

theorem NativeAlphaData.TerminalData.point_rows {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L)
    {kind : TerminalSiteKind} (atSite : TerminalSiteAt D x kind) :
    ∃ m, TerminalPointRows kind (data.pointNumbers x m) := by
  obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
    polar,polarLower,payer,wL,tL,nodes⟩ :=
    native_alpha_terminal_plane_orders_credit A B p0 bn qn r p2 q2 r2 data.R_ne Tn data norm width cap primitive x
  let n := data.pointNumbers x m
  obtain ⟨me',allow,three⟩ := atSite.site_values
  have en : e=kind.isNode := me.symm.trans me'
  subst e
  obtain ⟨xxEq,vEq,kEq,scEq,jEq,fwEq,fwEq',qEq,lossEq,tri,wpC,_,_⟩ := data.order_rows qn p0 q2 r2 x
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let H := ext ((D.f1.map planeMap).eval (planeValue s))
  let M := ext (planeMap Ndom)
  let Gpol := ext (planeMap (A.cross B))
  let R₀ := ext R
  let T₀ := ext T
  let W := R₀^4+M*T₀^4
  have pol (u : K[X]) : 0≤ ord x (ext (planeMap u)) := by rw [extended_polynomial_order]; positivity
  have an : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bn' : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have Rn' : R₀≠0 := (_root_.map_ne_zero ext).mpr data.R_ne
  have Tn' : T₀≠0 := (_root_.map_ne_zero ext).mpr Tn
  have MN : Ndom≠0 := fun z => by
    have h := locator_degree
    rw [z,natDegree_zero] at h
    omega
  have mn : M≠0 := (_root_.map_ne_zero ext).mpr (nz _ MN)
  have Pn : A.P≠0 := by
    intro z
    have eq := A.cross_eq B
    rw [z] at eq
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.cross_ne)) eq.symm
  have cross0 : 0≤ n.crossPolynomial := by
    change 0≤ ord x (ext (A.terminalCross B))
    unfold NativeAlphaData.terminalCross
    rw [map_mul,ord_mul x ((_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne)))
      ((_root_.map_ne_zero ext).mpr (nz _ data.cross_ne)),extended_constant_order,zero_add]
    exact pol _
  have third0 : 0≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
  have kLower : 2*n.halfPole-2*kind.lowAllowance≤ n.determinant := by
    have hh := le_drop_credit _ _ _ _ third0 kC
    rw [allow] at hh
    exact hh
  have sourceU := (data.source_orders x)
  have phiC : n.firstCompanion=n.crossPolynomial+(n.firstDirection-n.secondNumerator) := by
    change n.firstCompanion=n.crossPolynomial+n.firstDirection-n.secondNumerator at fwEq'
    linarith only [fwEq']
  have rBound := data.resultant_order p2 q2 r2 x
  have ordRes : ord x (ext (planeMap D.ResY))=11*kind.isNode+n.leading+n.finalSource+
      4*n.resultantDirection := by
    rw [me'] at rBound
    exact rBound
  obtain ⟨Hn,hSlope⟩ := data.slope_order x
  change H≠0 at Hn
  change ord x H=n.leading+3*ord x M+n.finalSource+4*(n.firstDirection-n.secondNumerator) at hSlope
  have hSlope' : ord x H=n.leading+3*kind.isNode+n.finalSource+
      4*(n.firstDirection-n.secondNumerator) := by rwa [me'] at hSlope
  have Wform : H=(a*M^3)*W := by
    have eq : H/a=M^3*R₀^4+M^4*T₀^4 := by
      simpa only [H,a,M,R₀,T₀,map_mul,map_pow,map_add,map_div₀] using congrArg ext norm
    have hh := (div_eq_iff an).mp eq
    unfold W
    rw [hh]
    ring
  have Wn : W≠0 := fun h => Hn (by rw [Wform,h,mul_zero])
  have W_eq : ord x W=n.finalSource+4*(n.firstDirection-n.secondNumerator) := by
    have wh := congrArg (ord x) Wform
    rw [ord_mul x (mul_ne_zero an (pow_ne_zero 3 mn)) Wn,ord_mul x an (pow_ne_zero 3 mn),
      ord_pow x mn,me'] at wh
    change ord x H=n.leading+3*kind.isNode+ord x W at wh
    linarith only [hSlope',wh]
  let piLimit := max (n.leading+3*kind.lowAllowance)
    (max (4*n.effectivePole+4*kind.lowAllowance-kind.isNode)
      (2*n.effectivePole+n.leading+2*kind.lowAllowance-n.middle))
  have Wlower : -piLimit≤ ord x W := by
    rw [allow] at wL
    unfold piLimit
    dsimp only [n,NativeAlphaData.TerminalData.pointNumbers]
    simpa only [me'] using wL
  have quartic (hm : 0< n.effectivePole) :
      min (3*(kind.isNode-kind.lowAllowance))
        (min (n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.effectivePole)
          (n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)))≤
        n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.effectivePole := by
    let V := ext (planeValue s+planeMap (C y))
    let c := ext (planeMap (D.f1.eval (C y)))
    obtain ⟨vn,vo⟩ := pos hm
    change V≠0 at vn
    change ord x V=ord x M-squarePolarAllowance D x-n.effectivePole at vo
    rw [me',allow] at vo
    have eq : H=a*V^4+b*V^2+c := by
      simpa only [H,a,b,V,c,map_add,map_mul,map_pow] using
        congrArg ext (native_alpha_terminal_shifted_slope_eq s y)
    rw [me',allow] at cO
    have hh := terminal_quartic_first_bound x an bn' vn Hn eq (3*(kind.isNode-kind.lowAllowance)) cO
    rw [vo,hSlope'] at hh
    have ag : ord x a+4*(kind.isNode-kind.lowAllowance-n.effectivePole)=
        n.leading+4*(kind.isNode-kind.lowAllowance)-4*n.effectivePole := by
      change n.leading+4*(kind.isNode-kind.lowAllowance-n.effectivePole)=_
      ring
    have bg : ord x b+2*(kind.isNode-kind.lowAllowance-n.effectivePole)=
        n.middle+kind.isNode+2*(kind.isNode-kind.lowAllowance)-2*n.effectivePole := by
      dsimp only [n,NativeAlphaData.TerminalData.pointNumbers]
      rw [←me']
      change ord x b+_=_ 
      ring
    rwa [ag,bg] at hh
  refine ⟨m,{
    leading_nonneg := aReg
    middle_lower := ?_
    source_lower := ?_
    first_numerator_nonneg := pol _
    second_numerator_nonneg := pol _
    first_denominator_nonneg := pol _
    second_denominator_nonneg := pol _
    cross_nonneg := A.cross_order_nonnegative bn x Pn
    cross_polynomial_nonneg := cross0
    effective_pole_nonneg := m0
    effective_pole_cap := by
      change n.effectivePole+4*alphaThreeCredit D x≤2*n.wronskianOrder at mθ
      linarith only [mθ, third0]
    first_source_simple := yB
    second_source_simple := zB
    first_factor := ?_
    second_factor := oB
    wronskian := qOrd
    determinant_lower := kLower
    shift_cap := ?_
    polar_exact := ?_
    middle_plane := ?_
    cross_formula := data.cross_order x
    cross_low := wpC.1
    cross_upper_first := ?_
    cross_upper_second := ?_
    w_eq := fwEq
    phi_eq := phiC
    det_eq := kEq
    polar_eq := jEq
    polar_triangle := tri.2.1
    root_triangle := tri.2.2
    shift_triangle := tri.1
    loss := lossEq
    D_eq := xxEq
    V_eq := vEq
    S_eq := scEq
    coprime_second := sourceU.1
    originY := fun h => (nodes (me'.trans h)).1
    originY1 := fun h => (nodes (me'.trans h)).2
    exteriorY1 := ?_
    quartic_limit := ?_
    quartic_first := quartic
    R_lower_node := ?_
    polar_lower := ?_
    high_leading := ?_
    exception_leading := ?_
    three_leading := ?_
    three_middle := ?_
    high_resultant := ?_
    zero_resultant := ?_
    three_resultant := ?_
    one_resultant := ?_
    three_effective_pole_cap := ?_
  }⟩
  · rw [allow] at bh
    simpa only [n,NativeAlphaData.TerminalData.pointNumbers,me'] using bh
  · rw [allow] at ol
    exact ol
  · simpa only [n,NativeAlphaData.TerminalData.pointNumbers,me'] using factor
  · rw [allow] at uC
    exact uC
  · rw [allow] at polar
    exact polar
  · rw [allow] at payer
    simpa only [TerminalPointNumbers.middlePayment,TerminalPointNumbers.halfPole,n,
      NativeAlphaData.TerminalData.pointNumbers,me'] using payer
  · rw [min_comm]
    exact wpC.2.2
  · rw [min_comm]
    exact wpC.2.1
  · intro e
    exact sourceU.2.2 (me'.trans e)
  · rw [←W_eq]
    exact Wlower
  · intro h
    exact terminal_node_quartic_R_bound x Rn' Tn' mn (me'.trans h) _ Wlower
  · rw [allow] at polarLower
    exact polarLower
  · intro h
    subst kind
    cases atSite with
    | high j jx two reg =>
      have h := terminal_middle_charge_at_two j two x jx
      rw [if_neg reg] at h
      exact h
  · intro h
    subst kind
    cases atSite with
    | exception j jx ex =>
      have h := terminal_middle_charge_at_two j ex.1 x jx
      rw [if_pos ex] at h
      exact h
  · intro h
    subst kind
    cases atSite with
    | three j jx th => exact terminal_leading_at_three j th (primitive j) x jx
  · intro h
    subst kind
    cases atSite with
    | three j jx th =>
      change 2≤ ord x b-ord x M
      rw [me']
      exact terminal_middle_at_three j th bn x jx
  · intro h knd
    rw [h, mul_one] at ordRes
    rw [←ordRes]
    rcases knd with hh|hh|hh <;> subst kind
    · cases atSite with
      | high j jx two reg =>
        have t := terminal_resultant_lower (D:=D) j x jx
        rwa [two] at t
    · cases atSite with
      | exception j jx ex =>
        have t := terminal_resultant_lower (D:=D) j x jx
        rwa [ex.1] at t
    · cases atSite with
      | three j jx th =>
        have t := terminal_resultant_lower (D:=D) j x jx
        rw [th] at t
        exact le_trans (by decide : (11:ℤ)≤29) t
  · intro h
    subst kind
    change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
    rw [←ordRes]
    exact pol _
  · intro h
    subst kind
    change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
    rw [←ordRes]
    cases atSite with
    | three j jx th =>
      have u := terminal_resultant_lower (D:=D) j x jx
      rwa [th] at u
  · intro h
    subst kind
    change ord x (ext (planeMap D.ResY))=11+n.leading+n.finalSource+4*n.resultantDirection at ordRes
    rw [←ordRes]
    cases atSite with
    | one j jx th =>
      have u := terminal_resultant_lower (D:=D) j x jx
      rwa [th] at u
  · intro h
    subst kind
    cases atSite with
    | three j jx th =>
      have tc : alphaThreeCredit D x=1 := by
        rw [alphaThreeCredit_at D j x jx, if_pos th]
      change n.effectivePole+4*alphaThreeCredit D x≤2*n.wronskianOrder at mθ
      rw [tc] at mθ
      linarith only [mθ]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativeAlphaTerminalPointNative6407
