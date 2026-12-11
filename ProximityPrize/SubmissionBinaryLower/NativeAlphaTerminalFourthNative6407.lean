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

private theorem lz (f : L[X]) (h : f≠0) : ι f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem terminal_clear_contact (x : L) (w q errA errB clear : EL)
    (cN : clear≠0) (aN : errA≠0) (bN : errB≠0)
    (wReg : 0≤ord x w) (qReg : 0≤ord x q)
    (eq : w+q^4=clear^4*(errA+errB)) :
    let contact := 4*ord x clear+min (ord x errA) (ord x errB)
    w-q^4=0 ∨ ((4*(contact.toNat/4):ℕ):ℤ)≤ord x (w-q^4) := by
  let t := 4*ord x clear+min (ord x errA) (ord x errB)
  have id : w-q^4=w+q^4 := by rw [sub_eq_add_neg,CharTwo.neg_eq]
  by_cases h : w-q^4=0
  · exact Or.inl h
  have nn : errA+errB≠0 := fun z => h (by rw [id,eq,z,mul_zero])
  have lo := min_le_ord_add x aN bN nn
  have e : ord x (w-q^4)=4*ord x clear+ord x (errA+errB) := by
    rw [id,eq,ord_mul x (pow_ne_zero 4 cN) nn,ord_pow x cN] <;> rfl
  have m : t≤ord x (w-q^4) := by unfold t; linarith only [lo,e]
  have n : 0≤ord x (w-q^4) := by
    have qq : q^4=0 ∨ 0≤ord x (q^4) := by
      by_cases n : q=0
      · exact Or.inl (by rw [n,zero_pow (by decide)])
      · right
        rw [ord_pow x n]
        positivity
    have hn : w+q^4≠0 := fun z => h (id.trans z)
    have h := general_ord_add_lower x hn (Or.inr wReg) qq
    rw [min_self,←id] at h
    exact h
  have b := Nat.div_mul_le_self t.toNat 4
  have c : ((4*(t.toNat/4):ℕ):ℤ)≤((t.toNat:ℕ):ℤ) := by exact_mod_cast (by simpa only [mul_comm] using b)
  have d : (t.toNat:ℤ)≤ord x (w-q^4) := by omega
  exact Or.inr (c.trans d)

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

private theorem fourth_budget_scalar (w g d l lo mass : ℤ)
    (lim : (w:ℚ)≤(31/32:ℚ)*(g:ℚ)-3*d-l)
    (row : 31*g-96*d-32*lo≤32*mass) (low : lo≤l) : w≤mass := by
  apply (Int.cast_le (R:=ℚ)).mp
  have h := Int.cast_le (R:=ℚ).mpr row
  have i := Int.cast_le (R:=ℚ).mpr low
  push_cast at h
  linarith only [h,i,lim]

private theorem terminal_cleared_degree_Q (w v s y : ℤ) (b l : ℕ)
    (eq : w=v+s+y+4*((b+l:ℕ):ℤ)) :
    (w:ℚ)≤(v:ℚ)+4*b+(s:ℚ)+(y:ℚ)+4*l := by
  have h := congrArg (fun x : ℤ => (x:ℚ)) eq
  push_cast at h
  linarith only [h]

private noncomputable def fourthSupport (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r : K[X]) : Finset L :=
  (terminalSupport (ext (A.terminalV B))∪terminalSupport (ext (A.terminalD B)))∪
    ((terminalSupport (ext (terminalCost s p q r))∪terminalSupport (ext (planeMap (A.secondG B))))∪
      (alphaThreeSites D∪terminalSupport (ext (A.terminalY B))))

private noncomputable def fourthBlock (data : A.TerminalData B r) (z : L) : ℕ :=
  if 0<terminalExcess A B z then (terminalContactOrder data z).toNat/4 else 0

private theorem fourth_S_cast (n3 n1 n0 : ℕ) (deg : ℤ)
    (h : 4*(n3:ℤ)-2*(n1:ℤ)-3*(n0:ℤ)≤deg) :
    4*(n3:ℚ)-2*(n1:ℚ)-3*(n0:ℚ)≤(deg:ℚ) := by
  exact_mod_cast h

private theorem fourth_odd_cast (d1 odd : ℤ) (h : 2*odd+1≤d1) :
    2*(odd:ℚ)+1≤(d1:ℚ) := by exact_mod_cast h

private theorem native_fourth_combined_cap (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3) (localRows : TerminalFourthPlaceRows data) :
    let sites := fourthSupport A B r ∪ orderOneSites D
    let mass : ℤ := ((∑ z∈sites, 4*fourthBlock data z : ℕ) : ℤ)
    4*((ratModel (ext (A.terminalV B))).denom.natDegree:ℚ)-(mass:ℚ)≤
      7*(spatialDegree (A.terminalD B):ℚ)-(spatialDegree (planeMap (A.secondG B)):ℚ)-
      2*(spatialDegree (terminalCost s p q r):ℚ)+12*((D.n0+D.n1:ℕ):ℚ)-2*(D.n1:ℚ)-10*(D.n3:ℚ) := by
  let v := ext (A.terminalV B)
  let u := ext (A.terminalD B)
  let c := ext (terminalCost s p q r)
  let g := ext (planeMap (A.secondG B))
  let sites := fourthSupport A B r ∪ orderOneSites D
  have sv : terminalSupport v⊆sites :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have su : terminalSupport u⊆sites :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have sc : terminalSupport c⊆sites :=
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)).trans Finset.subset_union_left
  have sg : terminalSupport g⊆sites :=
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)).trans Finset.subset_union_left
  have st : alphaThreeSites D⊆sites :=
    (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)).trans Finset.subset_union_left
  have so : orderOneSites D⊆sites := Finset.subset_union_right
  let l : ℤ := (D.n0+D.n1:ℕ)
  have low := sum_allowance_le D sites
  have one := sum_one_credit D sites so
  have tri := sum_three_credit D cap sites st
  have row (z : L) (_ : z∈sites) :
      4*max 0 (-ord z v)-((4*fourthBlock data z:ℕ):ℤ)≤
        7*ord z u-ord z g-2*ord z c+12*squarePolarAllowance D z-2*orderOneCredit D z-10*alphaThreeCredit D z :=
    localRows.combined z
  have hsum := Finset.sum_le_sum row
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,
    terminal_pole_mass v sites sv,terminal_sum_degree u sites su,terminal_sum_degree g sites sg,
    terminal_sum_degree c sites sc,tri,one] at hsum
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cn : terminalCost s p q r≠0 := inv_ne_zero (mul_ne_zero un data.det_ne)
  rw [show u=ext (A.terminalD B) by rfl,spatialDegree_extend _ _ data.den_ne,
    show g=ext (planeMap (A.secondG B)) by rfl,spatialDegree_extend _ _ (nz _ data.secondG_ne),
    show c=ext (terminalCost s p q r) by rfl,spatialDegree_extend _ _ cn] at hsum
  have hint : 4*((ratModel v).denom.natDegree:ℤ)-((∑ z∈sites,4*fourthBlock data z:ℕ):ℤ)≤
      7*spatialDegree (A.terminalD B)-spatialDegree (planeMap (A.secondG B))-
      2*spatialDegree (terminalCost s p q r)+12*l-2*(D.n1:ℤ)-10*(D.n3:ℤ) := by
    rw [←Finset.mul_sum]
    dsimp only [l]
    linarith only [hsum,low]
  have hq := Int.cast_le (R:=ℚ).mpr hint
  dsimp only [l] at hq
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hq

private theorem native_fourth_combined_cap_zz (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3) (localRows : TerminalFourthPlaceRows data) :
    let sites := fourthSupport A B r ∪ orderOneSites D
    let mass : ℤ := ((∑ z∈sites, 4*fourthBlock data z : ℕ) : ℤ)
    4*((ratModel (ext (A.terminalV B))).denom.natDegree:ℚ)-(mass:ℚ)≤
      7*(spatialDegree (A.terminalD B):ℚ)-(spatialDegree (planeMap (A.secondG B)):ℚ)-
      2*(spatialDegree (terminalCost s p q r):ℚ)+3*(spatialDegree (A.terminalY B):ℚ)+
      12*((D.n0+D.n1:ℕ):ℚ)-2*(D.n1:ℚ)-13*(D.n3:ℚ) := by
  let v := ext (A.terminalV B)
  let u := ext (A.terminalD B)
  let c := ext (terminalCost s p q r)
  let g := ext (planeMap (A.secondG B))
  let y := ext (A.terminalY B)
  let sites := fourthSupport A B r ∪ orderOneSites D
  have sv : terminalSupport v⊆sites :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have su : terminalSupport u⊆sites :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have sc : terminalSupport c⊆sites :=
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)).trans Finset.subset_union_left
  have sg : terminalSupport g⊆sites :=
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)).trans Finset.subset_union_left
  have st : alphaThreeSites D⊆sites :=
    (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)).trans Finset.subset_union_left
  have sy : terminalSupport y⊆sites :=
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)).trans Finset.subset_union_left
  have so : orderOneSites D⊆sites := Finset.subset_union_right
  let l : ℤ := (D.n0+D.n1:ℕ)
  have low := sum_allowance_le D sites
  have one := sum_one_credit D sites so
  have tri := sum_three_credit D cap sites st
  have row (z : L) (_ : z∈sites) :
      4*max 0 (-ord z v)-((4*fourthBlock data z:ℕ):ℤ)≤
        7*ord z u-ord z g-2*ord z c+3*ord z y+12*squarePolarAllowance D z-2*orderOneCredit D z-13*alphaThreeCredit D z :=
    localRows.combined_zz z
  have hsum := Finset.sum_le_sum row
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,
    terminal_pole_mass v sites sv,terminal_sum_degree u sites su,terminal_sum_degree g sites sg,
    terminal_sum_degree c sites sc,terminal_sum_degree y sites sy,tri,one] at hsum
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cn : terminalCost s p q r≠0 := inv_ne_zero (mul_ne_zero un data.det_ne)
  rw [show u=ext (A.terminalD B) by rfl,spatialDegree_extend _ _ data.den_ne,
    show g=ext (planeMap (A.secondG B)) by rfl,spatialDegree_extend _ _ (nz _ data.secondG_ne),
    show c=ext (terminalCost s p q r) by rfl,spatialDegree_extend _ _ cn,
    show y=ext (A.terminalY B) by rfl,spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
  have hint : 4*((ratModel v).denom.natDegree:ℤ)-((∑ z∈sites,4*fourthBlock data z:ℕ):ℤ)≤
      7*spatialDegree (A.terminalD B)-spatialDegree (planeMap (A.secondG B))-
      2*spatialDegree (terminalCost s p q r)+3*spatialDegree (A.terminalY B)+
      12*l-2*(D.n1:ℤ)-13*(D.n3:ℤ) := by
    rw [←Finset.mul_sum]
    dsimp only [l]
    linarith only [hsum,low]
  have hq := Int.cast_le (R:=ℚ).mpr hint
  dsimp only [l] at hq
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hq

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
  let v := ext (A.terminalV B)
  let f := ext data.S
  let y := ext (A.terminalY B)
  let clear := terminalFourthDenominator A B
  let w := terminalFourthCleared data
  let approx := terminalFourthApprox A B j e
  let sites := fourthSupport A B r ∪ orderOneSites D
  let block := fourthBlock data
  let mass : ℤ := ((∑ z∈sites,4*block z:ℕ):ℤ)
  have lift (p₀ : E) (n : p₀≠0) : ext p₀≠0 := (_root_.map_ne_zero ext).mpr n
  have clearN : clear≠0 := terminalFourthDenominator_ne
  have cin : ι clear≠0 := lz _ clearN
  have eN : e≠0 := fun e0 => B.den_ne (by rw [en,e0,zero_pow (by positivity)])
  have ordClear := terminalFourthDenominator_ord (A:=A) (B:=B)
  have wReg := terminalFourthCleared_regular data p0 bn qn p2 q2 r2 Tn norm cap primitive
  have qReg := terminalFourthApprox_regular data bn j e eN
  have fieldEq := terminalFourthCleared_relation data j ((by decide : 2≤4).trans level) e en
  have raw := NativeAlphaData.TerminalData.S_degree_lower A B data p0 bn qn p2 q2 r2 Tn norm cap primitive
  have box := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have b₁ : 2*(terminalCoordinates A B r) 18+1≤(terminalCoordinates A B r) 15 := by
    change 2*(spatialDegree (rationalOdd A.layer.next):ℚ)+1≤(spatialDegree A.layer.next:ℚ)
    exact fourth_odd_cast _ _ (rationalOdd_spatial_cap _ A.nextOdd_ne)
  have b₂ : 4*(terminalCoordinates A B r) 6-2*(terminalCoordinates A B r) 5-
      3*(terminalCoordinates A B r) 4≤(spatialDegree data.S:ℚ) := by
    change 4*(D.n3:ℚ)-2*(D.n1:ℚ)-3*(D.n0:ℚ)≤_
    exact fourth_S_cast D.n3 D.n1 D.n0 _ raw
  have hcomb := native_fourth_combined_cap data p0 bn qn q2 r2 cap localRows
  have hcombZZ := native_fourth_combined_cap_zz data p0 bn qn q2 r2 cap localRows
  have hclr := native_fourth_cleared_cap data
  have budget : spatialDegree w≤mass := by
    apply rows.easy_fourth_degree_budget box ((ratModel v).denom.natDegree:ℤ) (spatialDegree w) mass b₁ b₂
    · change 4*(((ratModel v).denom.natDegree:ℤ):ℚ)-(mass:ℚ)≤
        7*(spatialDegree (A.terminalD B):ℚ)-(spatialDegree (planeMap (A.secondG B)):ℚ)-
        2*(spatialDegree (terminalCost s p q r):ℚ)+12*(((D.n0+D.n1:ℕ):ℤ):ℚ)-2*(D.n1:ℚ)-10*(D.n3:ℚ)
      dsimp only [v, mass, block, sites]
      simpa only [Int.cast_natCast] using hcomb
    · change 4*(((ratModel v).denom.natDegree:ℤ):ℚ)-(mass:ℚ)≤
        7*(spatialDegree (A.terminalD B):ℚ)-(spatialDegree (planeMap (A.secondG B)):ℚ)-
        2*(spatialDegree (terminalCost s p q r):ℚ)+3*(spatialDegree (A.terminalY B):ℚ)+
        12*(((D.n0+D.n1:ℕ):ℤ):ℚ)-2*(D.n1:ℚ)-13*(D.n3:ℚ)
      dsimp only [v, mass, block, sites]
      simpa only [Int.cast_natCast] using hcombZZ
    · change (spatialDegree w:ℚ)≤(spatialDegree (A.terminalV B):ℚ)+
        4*(((ratModel v).denom.natDegree:ℤ):ℚ)+(spatialDegree data.S:ℚ)+
        (spatialDegree (A.terminalY B):ℚ)+4*(((D.n0+D.n1:ℕ):ℤ):ℚ)
      simpa only [Int.cast_natCast] using hclr
  have agree (z : L) (_ : z∈sites) :
      let a := if 0<terminalExcess A B z then approx else 0
      w-a^4=0 ∨ ((4*block z:ℕ):ℤ)≤ord z (w-a^4) := by
    by_cases e : 0<terminalExcess A B z
    · have h := terminal_clear_contact z w approx (ext data.fourthErrA) (ext data.fourthErrB)
        (ι clear) cin (lift _ data.fourthErrA_ne) (lift _ data.fourthErrB_ne) (wReg z) (qReg z) fieldEq
      dsimp only at h ⊢
      rw [ordClear] at h
      rw [ite_eq_left e]
      change w-approx^4=0 ∨ ((4*fourthBlock data z:ℕ):ℤ)≤ord z (w-approx^4)
      rw [fourthBlock,ite_eq_left e]
      simpa only [terminalContactOrder,←mul_add] using h
    · dsimp only
      rw [ite_eq_right e,zero_pow (by decide : (4:ℕ)≠0),sub_zero]
      change w=0 ∨ ((4*fourthBlock data z:ℕ):ℤ)≤ord z w
      rw [fourthBlock,ite_eq_right e,Nat.mul_zero,Nat.cast_zero]
      exact Or.inr (wReg z)
  obtain ⟨C₄,eq⟩ := terminal_fourth_of_clearing (F:=L) (v*f*y) w approx clear clearN rfl wReg qReg
    sites (fun z => 0<terminalExcess A B z) block agree budget
  exact ⟨C₄,eq.symm⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
