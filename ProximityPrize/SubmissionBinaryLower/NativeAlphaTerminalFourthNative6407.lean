import ProximityPrize.SubmissionBinaryLower.EasyFourthSites6412
import ProximityPrize.SubmissionBinaryLower.EasyFourthSites6419
import ProximityPrize.SubmissionBinaryLower.BandTerminalFourthCommon6411
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthClearing6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthRows6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalFourth6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalGlobalSums6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalHighDegrees6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 45000
set_option Elab.async false
set_option maxRecDepth 5800
attribute [local irreducible] Ndom

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
local notation "ι" => algebraMap L[X] EL

private theorem nz (f : K[X]) (h : f≠0) : planeMap f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h


variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


private theorem degree_of_terminal_clearing {F : Type*} [Field F]
    (v f y : FractionRing F[X]) (c : F[X])
    (vn : v≠0) (fn : f≠0) (yn : y≠0) (cn : c≠0) :
    spatialDegree (v*f*y*(algebraMap F[X] (FractionRing F[X]) c)^4)=
      spatialDegree v+spatialDegree f+spatialDegree y+4*(c.natDegree:ℤ) := by
  have n : algebraMap F[X] (FractionRing F[X]) c≠0 :=
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (FractionRing F[X]))).mpr cn
  rw [spatialDegree_mul (mul_ne_zero (mul_ne_zero vn fn) yn) (pow_ne_zero 4 n),
    spatialDegree_mul (mul_ne_zero vn fn) yn,spatialDegree_mul vn fn,
    spatialDegree_pow n,spatialDegree_algebraMap] <;> rfl


private theorem terminal_cleared_degree_Q (w v s y : ℤ) (b l : ℕ)
    (eq : w=v+s+y+4*((b+l:ℕ):ℤ)) :
    (w:ℚ)≤(v:ℚ)+4*b+(s:ℚ)+(y:ℚ)+4*l := by
  have h := congrArg (fun x : ℤ => (x:ℚ)) eq
  push_cast at h
  linarith only [h]

private noncomputable def fourthSupport (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r : K[X]) : Finset L :=
  (terminalSupport (ext (A.terminalV B))∪terminalSupport (ext (A.terminalD B)))∪
    ((terminalSupport (ext (terminalCost s p q r))∪terminalSupport (ext (planeMap (A.secondG B))))∪alphaThreeSites D)

private noncomputable def fourthBlock (data : A.TerminalData B r) (z : L) : ℕ :=
  if 0<terminalExcess A B z then (terminalContactOrder data z).toNat/4 else 0

private theorem fourth_S_cast (n3 n1 n0 : ℕ) (deg : ℤ)
    (h : 4*(n3:ℤ)-2*(n1:ℤ)-3*(n0:ℤ)≤deg) :
    4*(n3:ℚ)-2*(n1:ℚ)-3*(n0:ℚ)≤(deg:ℚ) := by
  exact_mod_cast h

private theorem fourth_odd_cast (d1 odd : ℤ) (h : 2*odd+1≤d1) :
    2*(odd:ℚ)+1≤(d1:ℚ) := by exact_mod_cast h


private noncomputable def bandFourthSupport (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r : K[X]) : Finset L :=
  (fourthSupport A B r ∪ orderOneSites D) ∪ (terminalSupport (ext (A.terminalY B)) ∪ terminalSupport (ext R))


private noncomputable def adaptiveSites6412 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r : K[X]) : Finset L :=
  (bandFourthSupport A B r ∪ terminalSupport (ext (planeMap B.den))) ∪
    terminalSupport (ext (nativeDeterminantValue p q r))

private theorem native_adaptive_band_cap6412 (data : A.TerminalData B r) (cap : ∀ i,D.k i≤3)
    (row : ∀ z : L, 22*ord z (ext (planeMap (A.secondG B)))+40*max 0 (-ord z (ext (A.terminalV B)))≤
      64*ord z (ext (A.terminalD B))+6*ord z (ext (A.terminalY B))+5*ord z (ext (planeMap B.den))+
      4*ord z (ext (nativeDeterminantValue p q r))+12*ord z (ext R)+
      10*((4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)+
      (33*squarePolarAllowance D z-6*orderOneCredit D z-65*alphaThreeCredit D z)) :
    let mass : ℤ := ((∑ z∈adaptiveSites6412 A B r,4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)
    22*(spatialDegree (planeMap (A.secondG B)):ℚ)+40*((ratModel (ext (A.terminalV B))).denom.natDegree:ℚ)≤
      64*(spatialDegree (A.terminalD B):ℚ)+6*(spatialDegree (A.terminalY B):ℚ)+5*(B.den.natDegree:ℚ)+4*(spatialDegree (nativeDeterminantValue p q r):ℚ)+12*(spatialDegree R:ℚ)+
      10*(mass:ℚ)-65*D.n3+27*D.n1+33*D.n0 := by
  let v := ext (A.terminalV B)
  let u := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let g := ext (planeMap (A.secondG B))
  let rV := ext R
  let xden := ext (planeMap B.den)
  let ddet := ext (nativeDeterminantValue p q r)
  let sites := adaptiveSites6412 A B r
  have base : bandFourthSupport A B r ⊆ sites := Finset.subset_union_left.trans Finset.subset_union_left
  have sx : terminalSupport xden ⊆ sites := Finset.subset_union_right.trans Finset.subset_union_left
  have sk : terminalSupport ddet ⊆ sites := Finset.subset_union_right
  have orig : fourthSupport A B r⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans base
  have sv : terminalSupport v⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans orig
  have su : terminalSupport u⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans orig
  have sg : terminalSupport g⊆sites :=
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)).trans orig
  have st : alphaThreeSites D⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans orig
  have so : orderOneSites D⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans base
  have sy : terminalSupport y⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans base
  have sr : terminalSupport rV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans base
  have low := sum_allowance_le D sites
  have one := sum_one_credit D sites so
  have tri := sum_three_credit D cap sites st
  have each (z : L) (_ : z∈sites) : 22*ord z g+40*max 0 (-ord z v)≤
      64*ord z u+6*ord z y+5*ord z xden+4*ord z ddet+12*ord z rV+10*((4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)+
      (33*squarePolarAllowance D z-6*orderOneCredit D z-65*alphaThreeCredit D z) := row z
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,
    terminal_pole_mass v sites sv,terminal_sum_degree u sites su,terminal_sum_degree g sites sg,
    terminal_sum_degree xden sites sx,terminal_sum_degree ddet sites sk,terminal_sum_degree y sites sy,terminal_sum_degree rV sites sr,tri,one] at total
  rw [show u=ext (A.terminalD B) by rfl,spatialDegree_extend _ _ data.den_ne,
    show g=ext (planeMap (A.secondG B)) by rfl,spatialDegree_extend _ _ (nz _ data.secondG_ne),
    show y=ext (A.terminalY B) by rfl,spatialDegree_extend _ _ (A.terminalY_ne B),
    show xden=ext (planeMap B.den) by rfl,spatialDegree_extend _ _ (nz _ B.den_ne),spatialDegree_algebraMap,
    show ddet=ext (nativeDeterminantValue p q r) by rfl,spatialDegree_extend _ _ data.det_ne,
    show rV=ext R by rfl,spatialDegree_extend _ _ data.R_ne] at total
  have h : 22*spatialDegree (planeMap (A.secondG B))+40*((ratModel v).denom.natDegree:ℤ)≤
      64*spatialDegree (A.terminalD B)+6*spatialDegree (A.terminalY B)+5*(B.den.natDegree:ℤ)+4*spatialDegree (nativeDeterminantValue p q r)+12*spatialDegree R+
      10*((∑ z∈sites,4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)-65*(D.n3:ℤ)+27*(D.n1:ℤ)+33*(D.n0:ℤ) := by
    push_cast at low
    rw [←Finset.mul_sum]
    simp only [spatialDegree_algebraMap] at total ⊢
    linarith only [total,low]
  dsimp only
  exact_mod_cast h

private theorem native_adaptive_band_cap6419 (data : A.TerminalData B r) (cap : ∀ i,D.k i≤3)
    (row : ∀ z : L, 15*ord z (ext (planeMap (A.secondG B)))+44*max 0 (-ord z (ext (A.terminalV B)))≤
      52*ord z (ext (A.terminalD B))+4*ord z (ext R)+
      11*((4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)+
      (48*squarePolarAllowance D z-92*alphaThreeCredit D z)) :
    let mass : ℤ := ((∑ z∈adaptiveSites6412 A B r,4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)
    15*(spatialDegree (planeMap (A.secondG B)):ℚ)+44*((ratModel (ext (A.terminalV B))).denom.natDegree:ℚ)≤
      52*(spatialDegree (A.terminalD B):ℚ)+4*(spatialDegree R:ℚ)+11*(mass:ℚ)+48*(D.n0+D.n1:ℕ)-92*D.n3 := by
  let v := ext (A.terminalV B)
  let u := ext (A.terminalD B)
  let g := ext (planeMap (A.secondG B))
  let rV := ext R
  let sites := adaptiveSites6412 A B r
  have base : bandFourthSupport A B r ⊆ sites := Finset.subset_union_left.trans Finset.subset_union_left
  have orig : fourthSupport A B r⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans base
  have sv : terminalSupport v⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans orig
  have su : terminalSupport u⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans orig
  have sg : terminalSupport g⊆sites :=
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)).trans orig
  have st : alphaThreeSites D⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans orig
  have sr : terminalSupport rV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans base
  have low := sum_allowance_le D sites
  have tri := sum_three_credit D cap sites st
  have each (z : L) (_ : z∈sites) : 15*ord z g+44*max 0 (-ord z v)≤
      52*ord z u+4*ord z rV+11*((4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)+
      (48*squarePolarAllowance D z-92*alphaThreeCredit D z) := row z
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,
    terminal_pole_mass v sites sv,terminal_sum_degree u sites su,terminal_sum_degree g sites sg,
    terminal_sum_degree rV sites sr,tri] at total
  rw [show u=ext (A.terminalD B) by rfl,spatialDegree_extend _ _ data.den_ne,
    show g=ext (planeMap (A.secondG B)) by rfl,spatialDegree_extend _ _ (nz _ data.secondG_ne),
    show rV=ext R by rfl,spatialDegree_extend _ _ data.R_ne] at total
  have h : 15*spatialDegree (planeMap (A.secondG B))+44*((ratModel v).denom.natDegree:ℤ)≤
      52*spatialDegree (A.terminalD B)+4*spatialDegree R+
      11*((∑ z∈sites,4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)+48*((D.n0+D.n1:ℕ):ℤ)-92*(D.n3:ℤ) := by
    push_cast at low total ⊢
    rw [←Finset.mul_sum]
    linarith only [total,low]
  dsimp only
  exact_mod_cast h

private theorem native_fourth_cleared_cap (data : A.TerminalData B r) :
    (spatialDegree (terminalFourthCleared data):ℚ)≤(spatialDegree (A.terminalV B):ℚ)+
      4*(ratModel (ext (A.terminalV B))).denom.natDegree+(spatialDegree data.S:ℚ)+(spatialDegree (A.terminalY B):ℚ)+
      4*((D.n0+D.n1:ℕ):ℚ) := by
  let v := ext (A.terminalV B)
  let f := ext data.S
  let y := ext (A.terminalY B)
  let vDen := (ratModel v).denom
  have vn : v≠0 := (_root_.map_ne_zero ext).mpr data.terminalV_ne
  have fn : f≠0 := (_root_.map_ne_zero ext).mpr data.S_ne
  have yn : y≠0 := (_root_.map_ne_zero ext).mpr (A.terminalY_ne B)
  have dw : spatialDegree (terminalFourthCleared data)=spatialDegree v+spatialDegree f+spatialDegree y+
      4*((terminalFourthDenominator A B).natDegree:ℤ) :=
    degree_of_terminal_clearing (F:=L) v f y _ vn fn yn terminalFourthDenominator_ne
  rw [terminalFourthDenominator_degree] at dw
  rw [show v=ext (A.terminalV B) by rfl,spatialDegree_extend _ _ data.terminalV_ne,
    show f=ext data.S by rfl,spatialDegree_extend _ _ data.S_ne,
    show y=ext (A.terminalY B) by rfl,spatialDegree_extend _ _ (A.terminalY_ne B)] at dw
  exact terminal_cleared_degree_Q (spatialDegree (terminalFourthCleared data))
    (spatialDegree (A.terminalV B)) (spatialDegree data.S) (spatialDegree (A.terminalY B))
    vDen.natDegree (D.n0+D.n1) dw

theorem native_terminal_easy_fourth_of_adaptive6412 (data : A.TerminalData B r)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0)
    (gn : A.secondG B=J^(2^j)) (en : B.den=e^(2^j))
    (row : ∀ z : L, 22*ord z (ext (planeMap (A.secondG B)))+40*max 0 (-ord z (ext (A.terminalV B)))≤
      64*ord z (ext (A.terminalD B))+6*ord z (ext (A.terminalY B))+5*ord z (ext (planeMap B.den))+
      4*ord z (ext (nativeDeterminantValue p q r))+12*ord z (ext R)+
      10*((4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)+
      (33*squarePolarAllowance D z-6*orderOneCredit D z-65*alphaThreeCredit D z))
    (row19 : ∀ z : L, 15*ord z (ext (planeMap (A.secondG B)))+44*max 0 (-ord z (ext (A.terminalV B)))≤
      52*ord z (ext (A.terminalD B))+4*ord z (ext R)+
      11*((4*adaptiveFourthNumber (ord z (terminalFourthCleared data)) (terminalContactOrder data z):ℕ):ℤ)+
      (48*squarePolarAllowance D z-92*alphaThreeCredit D z)) :
    ∃ C₄ : EL,C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B) := by
  let v := ext (A.terminalV B)
  let w := terminalFourthCleared data
  let sites := adaptiveSites6412 A B r
  let mass : ℤ := ((∑ z∈sites,4*adaptiveFourthNumber (ord z w) (terminalContactOrder data z):ℕ):ℤ)
  have raw := NativeAlphaData.TerminalData.S_degree_lower A B data p0 bn qn p2 q2 r2 Tn norm cap primitive
  have box := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have b₁ : 2*(terminalCoordinates A B r) 18+1≤(terminalCoordinates A B r) 15 := by
    change 2*(spatialDegree (rationalOdd A.layer.next):ℚ)+1≤(spatialDegree A.layer.next:ℚ)
    exact fourth_odd_cast _ _ (rationalOdd_spatial_cap _ A.nextOdd_ne)
  have b₂ : 4*(terminalCoordinates A B r) 6-2*(terminalCoordinates A B r) 5-
      3*(terminalCoordinates A B r) 4≤(spatialDegree data.S:ℚ) := by
    change 4*(D.n3:ℚ)-2*(D.n1:ℚ)-3*(D.n0:ℚ)≤_
    exact fourth_S_cast D.n3 D.n1 D.n0 _ raw
  have hcomb := native_adaptive_band_cap6412 data cap row
  have bound19 := native_adaptive_band_cap6419 data cap row19
  have odd := congrArg spatialDegree B.odd_eq
  have ed := nz _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero 2 ed),spatialDegree_pow ed,spatialDegree_algebraMap] at odd
  have denEq : (B.den.natDegree:ℚ)=
      ((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2 := by
    change (B.den.natDegree:ℚ)=((spatialDegree (rationalOdd A.layer.next):ℚ)-(spatialDegree B.next:ℚ))/2
    have e := congrArg (fun n : ℤ => (n:ℚ)) odd
    push_cast at e
    linarith only [e]
  rw [denEq] at hcomb
  have hclr := native_fourth_cleared_cap data
  have budget : spatialDegree w≤mass := by
    apply rows.easy_fourth_degree_budget box ((ratModel v).denom.natDegree:ℤ) (spatialDegree w) mass b₁ b₂
    · change 22*(spatialDegree (planeMap (A.secondG B)):ℚ)+40*(((ratModel v).denom.natDegree:ℤ):ℚ)≤
        64*(spatialDegree (A.terminalD B):ℚ)+6*(spatialDegree (A.terminalY B):ℚ)+
        5*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+
        4*(spatialDegree (nativeDeterminantValue p q r):ℚ)+12*(spatialDegree R:ℚ)+
        10*(mass:ℚ)-65*D.n3+27*D.n1+33*D.n0
      dsimp only [mass,v,sites,w]
      simpa only [Int.cast_natCast] using hcomb
    · change 15*(spatialDegree (planeMap (A.secondG B)):ℚ)+44*(((ratModel v).denom.natDegree:ℤ):ℚ)≤
        52*(spatialDegree (A.terminalD B):ℚ)+4*(spatialDegree R:ℚ)+11*(mass:ℚ)+48*((D.n0+D.n1:ℕ):ℚ)-92*D.n3
      dsimp only [mass,v,sites,w]
      simpa only [Int.cast_natCast] using bound19
    · change ((D.n0+D.n1:ℕ):ℚ)=(D.n0:ℚ)+(D.n1:ℚ)
      exact Nat.cast_add _ _
    · change (spatialDegree w:ℚ)≤(spatialDegree (A.terminalV B):ℚ)+
        4*(((ratModel v).denom.natDegree:ℤ):ℚ)+(spatialDegree data.S:ℚ)+
        (spatialDegree (A.terminalY B):ℚ)+4*(((D.n0+D.n1:ℕ):ℤ):ℚ)
      simpa only [Int.cast_natCast] using hclr
  exact native_adaptive_fourth6412 data p0 bn qn p2 q2 r2 Tn norm cap primitive j level e en sites budget

#print axioms native_terminal_easy_fourth_of_adaptive6412
theorem native_terminal_easy_fourth (data : A.TerminalData B r)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (level : 4≤j) (J e : K[X]) (Jn : J≠0)
    (gn : A.secondG B=J^(2^j)) (en : B.den=e^(2^j))
    (localRows : TerminalFourthPlaceRows data) :
    ∃ C₄ : EL,C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B) := by
  apply native_terminal_easy_fourth_of_adaptive6412 data rows p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j level J e Jn gn en
  · intro z
    have h := native_adaptive_point_rows6412 adaptive_point_arithmetic6412 data p0 bn qn p2 q2 r2 Tn norm
      width cap primitive j level J e Jn gn en localRows z
    dsimp only at h
    linarith only [h]
  · intro z
    have h := native_adaptive_point_rows6419 adaptive_point_arithmetic6419 data p0 bn qn p2 q2 r2 Tn norm
      width cap primitive j level J e Jn gn en localRows z
    dsimp only at h
    linarith only [h]
#print axioms native_terminal_easy_fourth

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
