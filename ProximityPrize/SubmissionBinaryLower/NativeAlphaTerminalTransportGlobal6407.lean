import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
import ProximityPrize.SubmissionBinaryLower.TerminalPowerNative6416_0
import ProximityPrize.SubmissionBinaryLower.TerminalPowerCuts6416_0
import ProximityPrize.SubmissionBinaryLower.TerminalPowerNative6416_1
import ProximityPrize.SubmissionBinaryLower.TerminalPowerCuts6416_1
import ProximityPrize.SubmissionBinaryLower.TerminalPowerNative6416_2
import ProximityPrize.SubmissionBinaryLower.TerminalPowerCuts6416_2
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open scoped Classical BigOperators
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K

local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_li (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_power_exclude0
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (df : (J*e).derivative≠0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (i : ℕ) (hi : i+5≤j) (dv : rationalDerivative root≠0)
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ i)) : False := by
  let d := ext (A.terminalD B)
  let c := rationalDerivative root / root
  let yV := ext (A.terminalY B)
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let detV := ext (nativeDeterminantValue p q r)
  let th := alphaThreeSites D
  let o := terminalMarkedSites (fun i => D.k i=1)
  let z := terminalMarkedSites (fun i => D.k i=0)
  let sup1 := (terminalSupport d∪terminalSupport c)∪(terminalSupport yV∪terminalSupport gV)
  let sup2 := (terminalSupport rV∪terminalSupport detV)∪(th∪(o∪z))
  let sites := sup1∪sup2
  have dh : terminalSupport d⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have ch : terminalSupport c⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have yh : terminalSupport yV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have gh : terminalSupport gV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have rh : terminalSupport rV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_right
  have deth : terminalSupport detV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right
  have thh : th⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have oh : o⊆sites := ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  have zh : z⊆sites := ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  let w (x : L) := terminalDerivativeCharge j J x
  have yDeg : spatialDegree yV=(alphaY (C A.eta) B.num B.den).natDegree := by
    dsimp only [yV]
    rw [spatialDegree_extend _ _ (A.terminalY_ne B)]
    exact spatialDegree_algebraMap _
  have mass : 2*(∑ x∈sites,w x)≤spatialDegree yV := by
    rw [yDeg]
    unfold w terminalDerivativeCharge
    rw [←Finset.mul_sum,←mul_assoc]
    simpa only [extended_polynomial_order] using A.second_ratio_even_root_cap B j J e Jn en df gPow dPow sites
  have row (x : L) (_ : x ∈ sites) : 10 * (ord x gV - ord x rV) ≤
      4 * ord x detV + 48 * ord x d + 8 * ord x yV + 0 * w x +
      terminalLossPowerBonus6416_0 D x + 8*(4*((2^i:ℕ):ℤ)*ord x c) - 7*ord x gV :=
    native_power_point0 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en gPow dPow C₄ root cPow i hi dv ratioPow x
  have total := Finset.sum_le_sum row
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [terminal_sum_degree gV sites gh,terminal_sum_degree rV sites rh,
    terminal_sum_degree detV sites deth,terminal_sum_degree d sites dh,
    terminal_sum_degree yV sites yh,terminalLossPowerBonus6416_0_sum D cap sites thh oh zh] at total
  rw [terminal_sum_degree c sites ch] at total
  have rn : root≠0 := by
    intro z
    apply dv
    rw [z,←map_zero (algebraMap L[X] G),rationalDerivative_algebraMap,derivative_zero,map_zero]
  have hlog : 4*((2^i:ℕ):ℤ)*spatialDegree c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) ((terminal_log_degree rn dv).trans (by decide))
  have lim : 20 * (spatialDegree gV - spatialDegree rV) ≤
      8 * spatialDegree detV + 96 * spatialDegree d + 16 * spatialDegree yV +
      (-80) * (D.n3:ℤ) + 80 * D.n1 + 100 * D.n0 - 14 * spatialDegree gV := by
    linarith only [total,mass,hlog]
  unfold gV rV detV d yV at lim
  rw [spatialDegree_extend _ _ (nz_li _ data.secondG_ne),spatialDegree_extend _ _ data.R_ne,
    spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at lim
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  let x := terminalCoordinates A B r
  have rEq : (spatialDegree R:ℚ)=x 14 := by rfl
  have detEq : (spatialDegree (nativeDeterminantValue p q r):ℚ)=x 10 := by rfl
  have three : (D.n3:ℚ)=x 6 := by rfl
  have one : (D.n1:ℚ)=x 5 := by rfl
  have zero : (D.n0:ℚ)=x 4 := by rfl
  have yn : (0:ℚ)≤(spatialDegree (planeMap (alphaY (C A.eta) B.num B.den)):ℚ) := by
    rw [spatialDegree_algebraMap]; positivity
  apply rows.excludePower0
  · unfold PowerRow0
    have h := Int.cast_le (R:=ℚ).mpr lim
    push_cast at h
    unfold NativeAlphaData.terminalY at h
    unfold x at rEq detEq three one zero
    linarith only [h,rEq,detEq,three,one,zero,links.degree_G,links.degree_D,links.degree_Y]
  · unfold PositiveY0
    linarith only [yn,links.degree_Y]

theorem native_power_exclude1
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (df : (J*e).derivative≠0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 3))) : False := by
  let d := ext (A.terminalD B)
  let c := ext (terminalCost s p q r)
  let yV := ext (A.terminalY B)
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let detV := ext (nativeDeterminantValue p q r)
  let th := alphaThreeSites D
  let o := terminalMarkedSites (fun i => D.k i=1)
  let z := terminalMarkedSites (fun i => D.k i=0)
  let sup1 := (terminalSupport d∪terminalSupport c)∪(terminalSupport yV∪terminalSupport gV)
  let sup2 := (terminalSupport rV∪terminalSupport detV)∪(th∪(o∪z))
  let sites := sup1∪sup2
  have dh : terminalSupport d⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have ch : terminalSupport c⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have yh : terminalSupport yV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have gh : terminalSupport gV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have rh : terminalSupport rV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_right
  have deth : terminalSupport detV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right
  have thh : th⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have oh : o⊆sites := ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  have zh : z⊆sites := ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  let w (x : L) := terminalDerivativeCharge j J x
  have yDeg : spatialDegree yV=(alphaY (C A.eta) B.num B.den).natDegree := by
    dsimp only [yV]
    rw [spatialDegree_extend _ _ (A.terminalY_ne B)]
    exact spatialDegree_algebraMap _
  have mass : 2*(∑ x∈sites,w x)≤spatialDegree yV := by
    rw [yDeg]
    unfold w terminalDerivativeCharge
    rw [←Finset.mul_sum,←mul_assoc]
    simpa only [extended_polynomial_order] using A.second_ratio_even_root_cap B j J e Jn en df gPow dPow sites
  have row (x : L) (_ : x ∈ sites) : 10000 * (ord x gV - ord x rV) ≤
      3134 * ord x detV + 24330 * ord x d + 7463 * ord x yV + 2090 * w x +
      terminalLossPowerBonus6416_1 D x :=
    native_power_point1 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en gPow dPow C₄ root cPow ratioPow x
  have total := Finset.sum_le_sum row
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [terminal_sum_degree gV sites gh,terminal_sum_degree rV sites rh,
    terminal_sum_degree detV sites deth,terminal_sum_degree d sites dh,
    terminal_sum_degree yV sites yh,terminalLossPowerBonus6416_1_sum D cap sites thh oh zh] at total
  have lim : 20000 * (spatialDegree gV - spatialDegree rV) ≤
      6268 * spatialDegree detV + 48660 * spatialDegree d + 17016 * spatialDegree yV +
      (-36626) * (D.n3:ℤ) + 32538 * D.n1 + 32538 * D.n0 - 0 * spatialDegree gV := by
    linarith only [total,mass]
  unfold gV rV detV d yV at lim
  rw [spatialDegree_extend _ _ (nz_li _ data.secondG_ne),spatialDegree_extend _ _ data.R_ne,
    spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at lim
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  let x := terminalCoordinates A B r
  have rEq : (spatialDegree R:ℚ)=x 14 := by rfl
  have detEq : (spatialDegree (nativeDeterminantValue p q r):ℚ)=x 10 := by rfl
  have three : (D.n3:ℚ)=x 6 := by rfl
  have one : (D.n1:ℚ)=x 5 := by rfl
  have zero : (D.n0:ℚ)=x 4 := by rfl
  have yn : (0:ℚ)≤(spatialDegree (planeMap (alphaY (C A.eta) B.num B.den)):ℚ) := by
    rw [spatialDegree_algebraMap]; positivity
  apply rows.excludePower1
  · unfold PowerRow1
    have h := Int.cast_le (R:=ℚ).mpr lim
    push_cast at h
    unfold NativeAlphaData.terminalY at h
    unfold x at rEq detEq three one zero
    linarith only [h,rEq,detEq,three,one,zero,links.degree_G,links.degree_D,links.degree_Y]
  · unfold PositiveY1
    linarith only [yn,links.degree_Y]

theorem native_power_exclude2
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (rows : TerminalComparisonRows (terminalCoordinates A B r))
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (df : (J*e).derivative≠0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (i : ℕ) (hi : i+4=j) (dv : rationalDerivative root≠0)
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ i)) : False := by
  let d := ext (A.terminalD B)
  let c := rationalDerivative root / root
  let yV := ext (A.terminalY B)
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let detV := ext (nativeDeterminantValue p q r)
  let th := alphaThreeSites D
  let o := terminalMarkedSites (fun i => D.k i=1)
  let z := terminalMarkedSites (fun i => D.k i=0)
  let sup1 := (terminalSupport d∪terminalSupport c)∪(terminalSupport yV∪terminalSupport gV)
  let sup2 := (terminalSupport rV∪terminalSupport detV)∪(th∪(o∪z))
  let sites := sup1∪sup2
  have dh : terminalSupport d⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have ch : terminalSupport c⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have yh : terminalSupport yV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have gh : terminalSupport gV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have rh : terminalSupport rV⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_right
  have deth : terminalSupport detV⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right
  have thh : th⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have oh : o⊆sites := ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  have zh : z⊆sites := ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_right
  let w (x : L) := terminalDerivativeCharge j J x
  have yDeg : spatialDegree yV=(alphaY (C A.eta) B.num B.den).natDegree := by
    dsimp only [yV]
    rw [spatialDegree_extend _ _ (A.terminalY_ne B)]
    exact spatialDegree_algebraMap _
  have mass : 2*(∑ x∈sites,w x)≤spatialDegree yV := by
    rw [yDeg]
    unfold w terminalDerivativeCharge
    rw [←Finset.mul_sum,←mul_assoc]
    simpa only [extended_polynomial_order] using A.second_ratio_even_root_cap B j J e Jn en df gPow dPow sites
  have row (x : L) (_ : x ∈ sites) : 10000 * (ord x gV - ord x rV) ≤
      2209 * ord x detV + 29561 * ord x d + 9011 * ord x yV + 1461 * w x +
      terminalLossPowerBonus6416_2 D x + 174*(4*((2^i:ℕ):ℤ)*ord x c) - 174*ord x gV :=
    native_power_point2 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j level J e Jn en gPow dPow C₄ root cPow i hi dv ratioPow x
  have total := Finset.sum_le_sum row
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [terminal_sum_degree gV sites gh,terminal_sum_degree rV sites rh,
    terminal_sum_degree detV sites deth,terminal_sum_degree d sites dh,
    terminal_sum_degree yV sites yh,terminalLossPowerBonus6416_2_sum D cap sites thh oh zh] at total
  rw [terminal_sum_degree c sites ch] at total
  have rn : root≠0 := by
    intro z
    apply dv
    rw [z,←map_zero (algebraMap L[X] G),rationalDerivative_algebraMap,derivative_zero,map_zero]
  have hlog : 4*((2^i:ℕ):ℤ)*spatialDegree c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) ((terminal_log_degree rn dv).trans (by decide))
  have lim : 20000 * (spatialDegree gV - spatialDegree rV) ≤
      4418 * spatialDegree detV + 59122 * spatialDegree d + 19483 * spatialDegree yV +
      (-41030) * (D.n3:ℤ) + 41370 * D.n1 + 94886 * D.n0 - 348 * spatialDegree gV := by
    linarith only [total,mass,hlog]
  unfold gV rV detV d yV at lim
  rw [spatialDegree_extend _ _ (nz_li _ data.secondG_ne),spatialDegree_extend _ _ data.R_ne,
    spatialDegree_extend _ _ data.det_ne,spatialDegree_extend _ _ data.den_ne,
    spatialDegree_extend _ _ (A.terminalY_ne B)] at lim
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  let x := terminalCoordinates A B r
  have rEq : (spatialDegree R:ℚ)=x 14 := by rfl
  have detEq : (spatialDegree (nativeDeterminantValue p q r):ℚ)=x 10 := by rfl
  have three : (D.n3:ℚ)=x 6 := by rfl
  have one : (D.n1:ℚ)=x 5 := by rfl
  have zero : (D.n0:ℚ)=x 4 := by rfl
  have yn : (0:ℚ)≤(spatialDegree (planeMap (alphaY (C A.eta) B.num B.den)):ℚ) := by
    rw [spatialDegree_algebraMap]; positivity
  apply rows.excludePower2
  · unfold PowerRow2
    have h := Int.cast_le (R:=ℚ).mpr lim
    push_cast at h
    unfold NativeAlphaData.terminalY at h
    unfold x at rEq detEq three one zero
    linarith only [h,rEq,detEq,three,one,zero,links.degree_G,links.degree_D,links.degree_Y]
  · unfold PositiveY2
    linarith only [yn,links.degree_Y]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
