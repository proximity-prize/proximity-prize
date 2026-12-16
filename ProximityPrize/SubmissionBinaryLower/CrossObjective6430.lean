import ProximityPrize.SubmissionBinaryLower.NativeCompanionProjection6430
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open AlphaTerminalLog6430 (NativeInputs terminal_leading_objective terminalPrices directObjective leadingObjective terminalCoordinates)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz_r32 (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private noncomputable def supp_r32 (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset

private theorem sum_ext_r32 (u : E) (un : u ≠ 0) (s : Finset L) (h : supp_r32 (ext u) ⊆ s) :
    (∑ x ∈ s, ord x (ext u)) = spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

/-- Linear objective certified by the affordable graded-shear payer `B6438Residual32Shear`
(`m0 = 6493, s = 2368, J = 18850, br = 1015, b3 = 1746, be = 1, T1 = 599000000`,
cost `4995819731208610088 * q + 2097152 * (41 * q) ≤ coreBudget6430 q`). -/
def Residual32Objective (D : KerD45Data) : Prop :=
  275967 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2504671 * (D.n0 : ℤ) +
    1252237 * (D.n1 : ℤ) - 1114964 * (D.n3 : ℤ) -
    62837 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ)

/-- Extended cross-shear objective combining the three existing 64.38 objectives with the
fourth affordable graded-shear payer `Residual32Objective`. -/
def CrossObjective6430 (D : KerD45Data) : Prop :=
  278374 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2503246 * (D.n0 : ℤ) + 1251537 * (D.n1 : ℤ) -
      1061813 * (D.n3 : ℤ) - 56084 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ) ∨
  275525 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2486891 * (D.n0 : ℤ) + 1243347 * (D.n1 : ℤ) -
      1104111 * (D.n3 : ℤ) - 63522 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ) ∨
  279152 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2562169 * (D.n0 : ℤ) + 1281003 * (D.n1 : ℤ) -
      1132148 * (D.n3 : ℤ) - 57519 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ) +
      27691 * (B6407H16Total.nativeExceptional D : ℤ) ∨
  Residual32Objective D

/-- Standalone unconditional local auxiliary inequality extracted from `AlphaCompanionOrderRows`
(the same local cut proved internally inside `Companion35.logarithm`):
`0 ≤ 6 * k - 2 * l - 4 * Z + a - a % 2 + 20 * i`. -/
theorem log_aux_row32 {o g a h y m k Q l R T θ auxG j d poleZ π₀ zd i e b : ℤ}
    (p : AlphaCompanionOrderRows o g a h y m k Q l R T θ auxG j d poleZ π₀ zd i e)
    (g0 : 0 ≤ g) (te : T + k + 3 * i ≥ 0) (par : l % 2 = j) (bi : b ≤ i) :
    0 ≤ 6 * k - 2 * l - 4 * poleZ + a - a % 2 + 20 * i - b := by
  have ha := p.leading
  have hm := p.plane
  have hs := p.site
  have hj := p.second_source
  have hn := p.middle
  have hf := p.factor
  have hy := p.source
  have mt := p.plane_upper
  have hg := p.wronskian
  have hd := p.second_factor
  have hk := p.determinant
  have hi : 0 ≤ i ∧ i ≤ 1 := by clear * - hs; omega
  have lo : a ≤ 2 * o + 1 + i := by clear * - hn hf hy; omega
  have ht : θ % 2 = j := by clear * - hg hd hj; omega
  have cap : 4 * poleZ ≤ 4 * m + 3 * i ∨ 4 * poleZ ≤ 2 * m + a + 3 * i ∨ 4 * poleZ ≤ -j - 4 * T := by
    by_cases z : 0 < poleZ
    · have hsc := (p.second_companion z).2
      have q := p.quartic
      have den := p.denominator
      clear * - hm hsc q den hn hs
      omega
    · clear * - z hm ha hi; omega
  have lk : l ≤ max 0 (2 * m - θ) + 2 * i := p.companion
  have j0 : 0 ≤ j := by clear * - hj; omega
  have m0 : m ≤ k + 2 * i := by clear * - hk; omega
  by_cases light : l ≤ m + 2 * i
  · clear * - light m0 ha hm cap te j0 hi bi
    rcases cap with c | c | c <;> omega
  have strong : l ≤ 2 * m - θ + 2 * i := by clear * - light lk hm; omega
  have me : θ < m := by clear * - light strong; omega
  have pol := p.polar (by clear * - me hm; omega)
  by_cases nr : poleZ ≤ -R
  · clear * - nr pol me mt m0 strong lo hg g0 hi
    omega
  have far0 : poleZ ≤ -auxG - T := by
    have hZ : 0 < poleZ := by clear * - nr pol me ha hi; omega
    have q := (p.second_companion hZ).1
    have den := p.denominator
    clear * - hZ q nr den
    omega
  have pay : min (m + i + j - a) (m - θ + (m + 1) / 2 + i + j) - 1 ≤ 4 * auxG := by
    have upper := p.leading_odd
    have eq := p.second_wronskian
    clear * - upper eq hd hg pol
    omega
  have bound : 0 ≤ 6 * k - 2 * l - 4 * poleZ + a - a % 2 + 20 * i + 1 := by
    clear * - far0 pay pol m0 strong mt par ht j0 hi ha te
    by_cases hleft : m + i + j - a ≤ m - θ + (m + 1) / 2 + i + j
    · rw [min_eq_left hleft] at pay
      have odd : a % 2 ≤ i + j + (2 * θ - m) := by omega
      omega
    · rw [min_eq_right (by omega)] at pay
      omega
  clear * - bound bi hi
  omega

/-- Standalone global sum of `log_aux_row32` (`rowA`), valid unconditionally without any
derivative split: `0 ≤ 6 * (k - 4 * v) - 2 * l - 4 * pole + a - z + 20 * p`. -/
theorem global_log_aux_row32 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (Φn : A.secondPhi B ≠ 0)
    (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    0 ≤ 6 * (spatialDegree (nativeDeterminantValue p q r) - 4 * (D.n3 : ℤ)) -
        2 * (-spatialDegree (nativeShiftedQuotient s q r)) -
        4 * (A.secondPhiPoleDegree B : ℤ) +
        ((D.gj 2).natDegree : ℤ) -
        ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ) +
        20 * ((D.n0 + D.n1 : ℕ) : ℤ) - (D.n1 : ℤ) := by
  let kDet := nativeDeterminantValue p q r
  let uSh := nativeShiftedQuotient s q r
  let aPoly := planeMap (D.gj 2)
  let Φ := ext (A.secondPhi B)
  let pΦ := (ratModel Φ).denom.roots.toFinset
  let lead := ((D.gj 2).map jK).roots.toFinset
  let set := (supp_r32 (ext kDet) ∪ supp_r32 (ext uSh)) ∪
    (supp_r32 (ext aPoly) ∪ (pΦ ∪ (alphaThreeSites D ∪ (lead ∪ orderOneSites D))))
  have ck : supp_r32 (ext kDet) ⊆ set :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have cu : supp_r32 (ext uSh) ⊆ set :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have ca : supp_r32 (ext aPoly) ⊆ set :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have ct : pΦ ⊆ set :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have cc : alphaThreeSites D ⊆ set :=
    Finset.subset_union_left.trans
      (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have cld : lead ⊆ set :=
    Finset.subset_union_left.trans
      (Finset.subset_union_right.trans
        (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
  have co : orderOneSites D ⊆ set :=
    Finset.subset_union_right.trans
      (Finset.subset_union_right.trans
        (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
  have kN : kDet ≠ 0 := native_determinant_nonzero s p q r p2 q2 r2
  have uShN : uSh ≠ 0 := native_shifted_quotient_nonzero s p0 q r q2 r2
  have an : aPoly ≠ 0 := nz_r32 _ D.g2_ne_zero
  have fn : A.layer.next ≠ 0 := A.layer.next_ne
  have phinE : A.phi ≠ 0 := A.phi_ne r p0 p2 q2 r2 norm
  have ue : uSh = A.layer.next * A.phi ^ 2 := A.shifted_eq r p2 q2 r2 norm
  have ks := sum_ext_r32 kDet kN set ck
  have us := sum_ext_r32 uSh uShN set cu
  have asum : (∑ x ∈ set, ord x (ext aPoly)) = ((D.gj 2).natDegree : ℤ) := by
    have h := sum_ext_r32 aPoly an set ca
    dsimp only [aPoly] at h
    rwa [spatialDegree_algebraMap] at h
  have ts := sum_neg_ord_eq_denom_degree Φ set ct
  let pole (x : L) := ((-ord x Φ).toNat : ℤ)
  have zs : (∑ x ∈ set, pole x) = ((A.secondPhiPoleDegree B) : ℤ) := by
    dsimp only [pole]
    rw [← Nat.cast_sum, ts]
    rfl
  have pn (x : L) : pole x = max 0 (-ord x Φ) := by dsimp only [pole]; omega
  have three := sum_three_credit D cap set cc
  have slots := sum_allowance_le D set
  have bs := sum_one_credit D set co
  have osum : (∑ x ∈ set, ord x (ext aPoly) % 2) =
      (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set cld
    rw [h, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [aPoly]
    rw [extended_polynomial_order]; omega
  have ne (v : E) (n : v ≠ 0) : ext v ≠ 0 := (_root_.map_ne_zero ext).mpr n
  have row (x : L) (_ : x ∈ set) :
      0 ≤ 6 * (ord x (ext kDet) - 4 * alphaThreeCredit D x) -
          2 * (-ord x (ext uSh)) - 4 * pole x +
          ord x (ext aPoly) - ord x (ext aPoly) % 2 +
          20 * squarePolarAllowance D x - orderOneCredit D x := by
    obtain ⟨_, _, _, data, _, _, _, _⟩ := native_alpha_companion_order_rows A B p0 bn qn r
      p2 q2 r2 Rn Tn Φn norm width cap primitive x
    have g0 : 0 ≤ ord x (ext (planeMap A.G)) := by
      rw [extended_polynomial_order]; positivity
    have te : ord x (ext T) + (ord x (ext kDet) - 4 * alphaThreeCredit D x) +
        3 * squarePolarAllowance D x ≥ 0 := by
      have low := native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
      change max 0 (-ord x (ext T)) + 4 * alphaThreeCredit D x ≤
        ord x (ext kDet) + 3 * squarePolarAllowance D x at low
      clear * - low; omega
    have par : (-ord x (ext uSh)) % 2 =
        ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
      have uord := congrArg (fun z => ord x (ext z)) ue
      simp only [map_mul, map_pow] at uord
      rw [ord_mul x (ne _ fn) (pow_ne_zero 2 (ne _ phinE)), ord_pow x (ne _ phinE)] at uord
      push_cast at uord
      have fact := data.second_factor
      have src := data.second_source
      clear * - fact src uord; omega
    rw [pn x]
    exact log_aux_row32 data g0 te par (one_allowance6430 D x).2
  have tot := Finset.sum_nonneg row
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ks, us, zs, asum, three, osum, bs] at tot
  dsimp only [kDet, uSh] at tot
  linarith only [tot, slots]

/-- Closes the entire `A.P ≠ 0` logarithm branch (including ALL generic `Reg10` cases,
both `∂(ext R) = 0` and `∂(ext R) ≠ 0`) against the affordable fourth-payer objective
`Residual32Objective` (`275967`) by four linear inequalities. -/
theorem nonzero_log_generic_close32
    (t p v z n₀ n₁ a k e c o r j y u d P fo b poleZ : ℤ)
    (t0 : 0 ≤ t) (z0 : 0 ≤ z) (zCap : z ≤ t)
    (n0 : 0 ≤ n₀) (n1 : 0 ≤ n₁) (nv : 0 ≤ v)
    (parts : p = n₀ + n₁) (m6 : 0 ≤ u)
    (m8 : a ≤ t) (m10 : 0 ≤ c)
    (m11 : k + c + 5 ≤ 2 * t) (m12 : 2 * o + c + 3 ≤ 2 * t) (m13 : o = j + 2 * y)
    (m14 : 2097152 - b - 4 * u ≤ 4 * poleZ) (m15 : 4 * u + 2 * d ≤ j)
    (m29 : 1048576 + o - e + 2 * poleZ + j - 2 * d ≤ 3 * k + 10 * p - 12 * v + a - z)
    (splitC : 2 * e - 2 * o - 2 * t + 7 - c ≤ 0 ∨ (e ≤ 2 * o + 2 * c - 2 ∧ e ≤ 2 * a + 4 * r))
    (fu : b - t + a - 4 * c + 4 ≤ 0)
    (ss : 4 * (a + r + fo - j - y - t) + 2 * o + c + 7 ≤ 0)
    (bb : 4 * (P + r - y - t) + 2 * o + c + 11 ≤ 0)
    (df : d ≤ fo)
    (poles : 2097152 - b - 2 * (fo - d) ≤ 4 * poleZ ∨ 524288 - r - u ≤ poleZ)
    (xphi :
      1048576 + 2 * j + 4 * y - e - fo + d ≤ 2 * poleZ ∨
      (2097152 - b + 4 * y - 2 * (P - d) ≤ 4 * poleZ ∧ 1048576 - 2 * r + 2 * y - (P - d) ≤ 2 * poleZ))
    (nzrow : 0 ≤ 14 * (k - 4 * v) - 6 * (1048576 + o - e) - 8 * poleZ + 3 * a + 4 * d - 2 * j - z + 50 * p - 4 * n₁)
    (rowA : 0 ≤ 6 * (k - 4 * v) - 2 * (1048576 + o - e) - 4 * poleZ + a - z + 20 * p - n₁) :
    275525 * 1000000 ≤ 1000000 * t + 2486891 * n₀ + 1243347 * n₁ - 1104111 * v - 63522 * z := by
  rcases splitC with cc | ⟨c2, p2⟩
  · -- Leaf 1: cc (slack +626.39)
    linarith only [t0, z0, zCap, n0, n1, nv, parts, m6, m8, m10, m11, m14, m15, m29, fu, nzrow, rowA, cc]
  · rcases xphi with xphiA | ⟨xphiB1, xphiB2⟩
    · rcases poles with poleA | poleB
      · -- Leaf 2: c2p2 + xphiA + poleA (slack +20.66)
        linarith only [t0, z0, zCap, n0, n1, nv, parts, m8, m10, m11, m12, m13, m14, m15, m29, fu, ss, df, nzrow, rowA, c2, p2, poleA, xphiA]
      · -- Leaf 3: c2p2 + xphiA + poleB (slack +626.45)
        linarith only [t0, z0, zCap, n0, n1, nv, parts, m8, m10, m11, m12, m13, m15, m29, fu, ss, df, nzrow, rowA, c2, p2, poleB, xphiA]
    · -- Leaf 4: c2p2 + xphiB (slack +626.42)
      linarith only [t0, z0, zCap, n0, n1, nv, parts, m8, m10, m11, m12, m13, m29, fu, ss, bb, df, nzrow, rowA, c2, xphiB1, xphiB2]

/-- End-to-end `A.P ≠ 0` resolution closing `product` and `flat` against the existing 64.38
companion objective (`275525`) and the entire `logarithm` branch (including both `∂(ext R) = 0`
and `∂(ext R) ≠ 0` generic residual) against `Residual32Objective` (`275967`). -/
theorem native_companion_nonzero_resolution32 {D : KerD45Data}
    (s : KerD45Syzygy D) (p0 : s.P0 ≠ 0)
    (p q r : K[X]) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0)
    (R T : E) (Tn : T ≠ 0)
    (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Φn : A.secondPhi B ≠ 0) (Pnz : A.P ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (gateI : 3 * ((D.W_F : ℤ) - 5242874) + 4 * ((D.n0 + D.n1 : ℕ) : ℤ) < 1048576)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    (275525 * 1000000 ≤ 1000000 * ((D.W_F : ℤ) - 5242874) + 2486891 * (D.n0 : ℤ) +
        1243347 * (D.n1 : ℤ) - 1104111 * (D.n3 : ℤ) -
        63522 * ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ)) ∨
    Residual32Objective D := by
  let t : ℤ := (D.W_F : ℤ) - 5242874
  let l : ℤ := (D.n0 + D.n1 : ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree : ℤ) - 2097152
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q * nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s) - wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  let d₁ := spatialDegree A.layer.next
  let dy : ℤ := A.layer.den.natDegree
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  let d₂ := spatialDegree B.next
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let b := NativeAlphaData.bound4 D s
  let pole : ℤ := A.secondPhiPoleDegree B
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  have bn : D.gj 1 ≠ 0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874 ≤ D.W_F := by
    have hw := D.hWF_lo
    change 5242875 ≤ D.W_F + 1 at hw
    omega
  have w : (wY : ℤ) = 1048575 := by decide
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have kN : Kd ≠ 0 := native_determinant_nonzero s p q r p2 q2 r2
  have EN : E₀ ≠ 0 := mul_ne_zero (nz_r32 _ qn) uN
  have phiCap : 2 * φ + ε + 3 ≤ 2 * t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2 * (q.natDegree : ℤ) + ε ≤ 2 * (D.W_F : ℤ) + 1 - 2 * (2 : ℤ) * wY - 2 * (1 : ℤ) * wY - 2 * wY at u
    change (q.natDegree : ℤ) = 1048576 + φ at qdeg
    unfold t; omega
  have kcap : k + ε + 5 ≤ 2 * t := by
    have hk := native_wronskian_quotient_cap s kN p2 q2 r2
    change k + ε + 5 ≤ 2 * ((D.W_F : ℤ) + 1 - 5242875) at hk
    unfold t; omega
  have fdeg : φ = d₁ + 2 * dy := by
    have eq := congrArg spatialDegree A.layer.odd_eq
    have dn := nz_r32 _ A.layer.den_ne
    rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
    exact eq
  have aCap : a ≤ t := by
    have ha := D.natDegree_gj_le 2
    change (D.gj 2).natDegree ≤ D.W_F + 1 - 5242875 at ha
    unfold a t; omega
  have hCap : h + 2 ≤ t := by
    have hh := D.natDegree_gj_le 1
    change (D.gj 1).natDegree ≤ D.W_F + 1 - 3145725 at hh
    unfold h t; omega
  have ⟨Rn, Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
  have Rlo' : 524288 + 4 * (D.n3 : ℤ) ≤ ρ + k + 3 * l := Rlo
  have poleLower : -spatialDegree (A.secondPhi B) ≤ pole := by
    let Φ := extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
    rw [← spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
    change -(((ratModel Φ).num.natDegree : ℤ) - (ratModel Φ).denom.natDegree) ≤
      ((ratModel Φ).denom.natDegree : ℤ)
    have hn0 : 0 ≤ ((ratModel Φ).num.natDegree : ℤ) := by positivity
    linarith only [hn0]
  have poleBudget : 2097152 - b - 4 * dz ≤ 4 * pole := by
    have hp := A.second_phi_infinity B Tn Φn norm
    change 2097152 - b - 4 * dz ≤ -4 * spatialDegree (A.secondPhi B) at hp
    linarith only [hp, poleLower]
  have degreeBudget : 4 * dz + 2 * d₂ ≤ d₁ := A.second_layer_degree_lower B
  have loss : (1048576 + φ) - e = -spatialDegree (nativeShiftedQuotient s q r) := by
    unfold e E₀
    rw [spatialDegree_mul (nz_r32 _ qn) uN, spatialDegree_algebraMap, qdeg]
    ring
  have finite := native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
    norm width cap primitive
  have polar : e ≤ k ∨ e ≤ 2 * a + 4 * ρ := by
    let b₀ := planeMap (C (Ndom.coeff 1)) * (planeMap (D.gj 2)) ^ 2 * R ^ 4
    have cn' := nz_r32 _ (C_ne_zero.mpr locator_structure.2.1)
    have an := nz_r32 _ D.g2_ne_zero
    have rel : E₀ = Kd + b₀ := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
    have bdeg : spatialDegree b₀ = 2 * a + 4 * ρ := by
      unfold b₀
      rw [spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
        spatialDegree_mul cn' (pow_ne_zero _ an), spatialDegree_pow an, spatialDegree_pow Rn,
        spatialDegree_algebraMap, spatialDegree_algebraMap, natDegree_C]
      push_cast
      simp only [a, ρ, zero_add]
    have hd := spatialDegree_add_le (rel ▸ EN)
    rw [← rel, bdeg] at hd
    exact le_max_iff.mp hd
  have comp := native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
  have extra : (1048576 + φ) - e + 2 * pole + d₁ - 2 * d₂ ≤ 3 * k + 10 * l - 12 * (D.n3 : ℤ) + a - z := by
    rw [loss]; exact finite.2.1
  have total := Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive
  have od := congrArg spatialDegree B.odd_eq
  have dn := nz_r32 _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at od
  have m10 : 0 ≤ ε := le_max_left _ _
  have splitC : 2 * e - 2 * φ - 2 * t + 7 - ε ≤ 0 ∨ (e ≤ 2 * φ + 2 * ε - 2 ∧ e ≤ 2 * a + 4 * ρ) := by
    rcases comp with h1 | h2
    · left; linarith only [h1, m10]
    rcases polar with q1 | q2'
    · left; linarith only [h2, q1, kcap]
    exact Or.inr ⟨h2, q2'⟩
  have quartic : b = max (t - a - 4) (max (4 * ε - 4) (h - a + 2 * ε - 2)) := rfl
  have splitF : b - t + a - 2 * ε + 4 ≤ 0 ∨ b ≤ 4 * ε - 4 := by
    rw [quartic]
    rcases max_choice (t - a - 4) (max (4 * ε - 4) (h - a + 2 * ε - 2)) with hw | hw <;> rw [hw]
    · left; linarith only [m10]
    rcases max_choice (4 * ε - 4) (h - a + 2 * ε - 2) with hw | hw <;> rw [hw]
    · exact Or.inr le_rfl
    · left; linarith only [hCap]
  have fu : b - t + a - 4 * ε + 4 ≤ 0 := by
    rcases splitF with f | f
    · linarith only [f, m10]
    · linarith only [f, aCap]
  have ss : 4 * (a + ρ + fo - d₁ - dy - t) + 2 * φ + ε + 7 ≤ 0 := by
    rcases A.second_plane_degree_cap bn qn Rn p2 q2 width with hw | hw
    · linarith only [hw, phiCap]
    · linarith only [hw, aCap]
  have bb : 4 * (dp + ρ - dy - t) + 2 * φ + ε + 11 ≤ 0 := by
    rcases A.first_plane_degree_cap bn qn Pnz Rn p2 q2 width On with hw | hw
    · linarith only [hw, phiCap]
    · linarith only [hw, hCap]
  have degP : 2 * dp + d₁ + 1 ≤ a + h := by
    have hb := A.first_cross_degree bn Pnz
    unfold a h dp d₁; linarith only [hb]
  have m28 : 2 * (1048576 + φ - e) + 2 * pole ≤ 4 * k + dp + d₂ + 14 * l - 16 * (D.n3 : ℤ) := by
    have f := finite.1 Pnz; linarith only [loss, f]
  have df : d₂ ≤ fo := by change fo = d₂ + 2 * (B.den.natDegree : ℤ) at od; omega
  have m30 : 0 ≤ 6 * (k - 4 * (D.n3 : ℤ)) - 4 * (1048576 + φ - e) - 2 * pole + a + 11 * d₂ -
      4 * d₁ - z + 28 * l - 6 * (D.n1 : ℤ) + 3 * dp := by
    have h30 := total.1 Pnz; linarith only [loss, h30]
  have poles : 2097152 - b - 2 * (fo - d₂) ≤ 4 * pole ∨ 524288 - ρ - dz ≤ pole := by
    have large : b - 2097152 < 4 * ρ := by
      change max (t - a - 4) (max (4 * ε - 4) (h - a + 2 * ε - 2)) - 2097152 < 4 * ρ
      have an : 0 ≤ a := by unfold a; positivity
      have ln : 0 ≤ l := by unfold l; positivity
      have v0 : 0 ≤ (D.n3 : ℤ) := by positivity
      change 3 * t + 4 * l < 1048576 at gateI
      have t0 : 0 ≤ t := by unfold t; clear * - w0; omega
      clear * - kcap Rlo' gateI an ln m10 v0 hCap t0; omega
    have hsp := A.split_infinity_6434 B Rn Tn Φn norm large
    change fo = d₂ + 2 * (B.den.natDegree : ℤ) at od
    rcases hsp with hL | hR
    · exact Or.inl (by linarith only [poleLower, od, hL])
    · exact Or.inr (by linarith only [poleLower, hR])
  have xphi :
      1048576 + 2 * d₁ + 4 * dy - e - fo + d₂ ≤ 2 * pole ∨
      (2097152 - b + 4 * dy - 2 * (dp - d₂) ≤ 4 * pole ∧
       1048576 - 2 * ρ + 2 * dy - (dp - d₂) ≤ 2 * pole) := by
    have hxp := A.cross_phi_infinity_split6438 B p0 bn qn r p2 q2 r2 Rn Tn Φn Pnz width norm
    rcases hxp with hA | ⟨hB1, hB2⟩
    · exact Or.inl (by linarith only [poleLower, hA])
    · exact Or.inr ⟨by linarith only [poleLower, hB1], by linarith only [poleLower, hB2]⟩
  have parts : l = (D.n0 : ℤ) + (D.n1 : ℤ) := by simp [l]
  have n0 : (0 : ℤ) ≤ D.n0 := by positivity
  have n1 : (0 : ℤ) ≤ D.n1 := by positivity
  have nv : (0 : ℤ) ≤ D.n3 := by positivity
  have m6 : 0 ≤ dz := by unfold dz; positivity
  obtain ⟨route, paid⟩ := Companion35.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm
    width cap primitive Pnz
  cases route with
  | product =>
    left
    change 0 ≤ 2 * (k - 4 * (D.n3 : ℤ)) - 8 * d₂ + 5 * d₁ + 8 * l + 2 * dp +
        2 * ((b - 2097152) / 2) at paid
    have lo : 2 * ((b - 2097152) / 2) ≤ b - 2097152 := by omega
    exact nonzero_product_flat6438 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      n0 n1 nv parts m6 aCap hCap m10 kcap phiCap fdeg poleBudget degreeBudget Rlo' extra
      splitC splitF fu ss bb degP m28 df m30 poles (Or.inl (by linarith only [paid, lo]))
  | flat =>
    left
    change 0 ≤ (k - 4 * (D.n3 : ℤ)) - (-spatialDegree (nativeShiftedQuotient s q r)) -
        d₂ + d₁ - z + 5 * l + dp at paid
    exact nonzero_product_flat6438 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      n0 n1 nv parts m6 aCap hCap m10 kcap phiCap fdeg poleBudget degreeBudget Rlo' extra
      splitC splitF fu ss bb degP m28 df m30 poles (Or.inr (by linarith only [paid, loss]))
  | logarithm =>
    left
    change 0 ≤ 14 * (k - 4 * (D.n3 : ℤ)) - 6 * (-spatialDegree (nativeShiftedQuotient s q r)) -
        8 * pole + 3 * a + 4 * d₂ - 2 * d₁ - z + 50 * l - 4 * (D.n1 : ℤ) + 2 * 0 at paid
    rw [mul_zero, add_zero] at paid
    have rowA := global_log_aux_row32 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive
    have zCap : z ≤ t := by
      obtain ⟨g, gn, _, fact⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
      have hdn : B6407ScaledShearPullback.denominator (D.gj 2) ≠ 0 :=
        fun h => D.g2_ne_zero (by simpa [h] using fact.symm)
      have hd := congrArg Polynomial.natDegree fact
      rw [Polynomial.natDegree_mul gn hdn] at hd
      unfold z
      unfold a at aCap
      omega
    exact nonzero_log_generic_close32 t l D.n3 z D.n0 D.n1 a k e ε φ ρ d₁ dy dz d₂ dp fo b pole
      (by unfold t; omega) (by unfold z; positivity) zCap
      n0 n1 nv parts m6 aCap m10 kcap phiCap fdeg poleBudget degreeBudget extra
      splitC fu ss bb df poles xphi (by linarith only [paid, loss])
      (by dsimp only [k, Kd, l, a, pole, z]; linarith only [rowA, loss])

/-- Full companion bound covering both `A.P = 0` and `A.P ≠ 0` against `CrossObjective6430`. -/
theorem native_companion_bound32 {D : KerD45Data}
    (s : KerD45Syzygy D) (p0 : s.P0 ≠ 0)
    (p q r : K[X]) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0)
    (R T : E) (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Φn : A.secondPhi B ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (gateI : 3 * ((D.W_F : ℤ) - 5242874) + 4 * ((D.n0 + D.n1 : ℕ) : ℤ) < 1048576)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    CrossObjective6430 D := by
  by_cases Pzero : A.P = 0
  case neg =>
    rcases native_companion_nonzero_resolution32 s p0 p q r qn p2 q2 r2 On R T Tn norm A B Φn
      Pzero width gateI cap primitive with good | res32
    · exact Or.inr (Or.inl good)
    · exact Or.inr (Or.inr (Or.inr res32))
  let t : ℤ := (D.W_F : ℤ) - 5242874
  let l : ℤ := (D.n0 + D.n1 : ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree : ℤ) - 2097152
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q * nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s) - wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  let d₁ := spatialDegree A.layer.next
  let dy : ℤ := A.layer.den.natDegree
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  let d₂ := spatialDegree B.next
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let pole : ℤ := A.secondPhiPoleDegree B
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  have bn : D.gj 1 ≠ 0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874 ≤ D.W_F := by
    have h := D.hWF_lo
    change 5242875 ≤ D.W_F + 1 at h
    omega
  have w : (wY : ℤ) = 1048575 := by decide
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have kN : Kd ≠ 0 := native_determinant_nonzero s p q r p2 q2 r2
  have EN : E₀ ≠ 0 := mul_ne_zero (nz_r32 _ qn) uN
  have phiCap : 2 * φ + ε + 3 ≤ 2 * t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2 * (q.natDegree : ℤ) + ε ≤ 2 * (D.W_F : ℤ) + 1 - 2 * (2 : ℤ) * wY - 2 * (1 : ℤ) * wY - 2 * wY at u
    change (q.natDegree : ℤ) = 1048576 + φ at qdeg
    unfold t
    omega
  have kcap : k + ε + 5 ≤ 2 * t := by
    have h := native_wronskian_quotient_cap s kN p2 q2 r2
    change k + ε + 5 ≤ 2 * ((D.W_F : ℤ) + 1 - 5242875) at h
    unfold t
    omega
  have fdeg : φ = d₁ + 2 * dy := by
    have eq := congrArg spatialDegree A.layer.odd_eq
    have dn := nz_r32 _ A.layer.den_ne
    rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
    exact eq
  have aCap : a ≤ t := by
    have e := D.natDegree_gj_le 2
    change (D.gj 2).natDegree ≤ D.W_F + 1 - 5242875 at e
    unfold a t
    omega
  have hCap : h + 2 ≤ t := by
    have e := D.natDegree_gj_le 1
    change (D.gj 1).natDegree ≤ D.W_F + 1 - 3145725 at e
    unfold h t
    omega
  have ⟨Rn, Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
  have Rlo' : 524288 + 4 * (D.n3 : ℤ) ≤ ρ + k + 3 * l := Rlo
  have poleLower : -spatialDegree (A.secondPhi B) ≤ pole := by
    let Φ := extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
    rw [← spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
    change -(((ratModel Φ).num.natDegree : ℤ) - (ratModel Φ).denom.natDegree) ≤
      ((ratModel Φ).denom.natDegree : ℤ)
    have n0 : 0 ≤ ((ratModel Φ).num.natDegree : ℤ) := by positivity
    linarith only [n0]
  have poleBudget : 2097152 - NativeAlphaData.bound4 D s - 4 * dz ≤ 4 * pole := by
    have h := A.second_phi_infinity B Tn Φn norm
    change 2097152 - NativeAlphaData.bound4 D s - 4 * dz ≤ -4 * spatialDegree (A.secondPhi B) at h
    linarith only [h, poleLower]
  have degreeBudget : 4 * dz + 2 * d₂ ≤ d₁ := A.second_layer_degree_lower B
  have loss : (1048576 + φ) - e = -spatialDegree (nativeShiftedQuotient s q r) := by
    unfold e E₀
    rw [spatialDegree_mul (nz_r32 _ qn) uN, spatialDegree_algebraMap, qdeg]
    ring
  have finite := native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
    norm width cap primitive
  have polar : e ≤ k ∨ e ≤ 2 * a + 4 * ρ := by
    let b := planeMap (C (Ndom.coeff 1)) * (planeMap (D.gj 2)) ^ 2 * R ^ 4
    have cn' := nz_r32 _ (C_ne_zero.mpr locator_structure.2.1)
    have an := nz_r32 _ D.g2_ne_zero
    have rel : E₀ = Kd + b := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
    have bdeg : spatialDegree b = 2 * a + 4 * ρ := by
      unfold b
      rw [spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
        spatialDegree_mul cn' (pow_ne_zero _ an), spatialDegree_pow an, spatialDegree_pow Rn,
        spatialDegree_algebraMap, spatialDegree_algebraMap, natDegree_C]
      push_cast
      simp only [a, ρ, zero_add]
    have hd := spatialDegree_add_le (rel ▸ EN)
    rw [← rel, bdeg] at hd
    exact le_max_iff.mp hd
  have comp := native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
  have zCap : z ≤ t := by
    obtain ⟨g, gn, _, fact⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
    have hdn : B6407ScaledShearPullback.denominator (D.gj 2) ≠ 0 :=
      fun h => D.g2_ne_zero (by simpa [h] using fact.symm)
    have hd := congrArg Polynomial.natDegree fact
    rw [Polynomial.natDegree_mul gn hdn] at hd
    unfold z
    unfold a at aCap
    omega
  have extra : (1048576 + φ) - e + 2 * pole + d₁ - 2 * d₂ ≤ 3 * k + 10 * l - 12 * (D.n3 : ℤ) + a - z := by
    rw [loss]
    exact finite.2.1
  have total := Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive
  have od := congrArg spatialDegree B.odd_eq
  have dn := nz_r32 _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at od
  have den : fo ≤ d₂ + 2 * dz := by
    change fo = d₂ + 2 * (B.den.natDegree : ℤ) at od
    have le : (B.den.natDegree : ℤ) ≤ dz := by unfold dz; exact_mod_cast le_max_right _ _
    omega
  have firstBudget : 4 * dy + 2 * d₁ ≤ a + h := by
    have fb := A.first_layer_degree_lower_6438 bn
    have md : (A.layer.den.natDegree : ℤ) ≤ (max A.layer.num.natDegree A.layer.den.natDegree : ℤ) := by
      exact_mod_cast le_max_right A.layer.num.natDegree A.layer.den.natDegree
    unfold dy a h d₁
    omega
  have eCap : 2 * e ≤ 2 * φ + a + h + NativeAlphaData.bound4 D s := by
    have ec := A.shifted_e_degree_cap_6438 p0 bn qn r p2 q2 r2 Tn norm
    change (q.natDegree : ℤ) = 1048576 + φ at qdeg
    unfold e E₀ a h
    omega
  have hzero :
      (278374 * 1000000 ≤ 1000000 * t + 2503246 * (D.n0 : ℤ) + 1251537 * (D.n1 : ℤ) -
          1061813 * (D.n3 : ℤ) - 56084 * z ∨
      275525 * 1000000 ≤ 1000000 * t + 2486891 * (D.n0 : ℤ) + 1243347 * (D.n1 : ℤ) -
          1104111 * (D.n3 : ℤ) - 63522 * z ∨
      279152 * 1000000 ≤ 1000000 * t + 2562169 * (D.n0 : ℤ) + 1281003 * (D.n1 : ℤ) -
          1132148 * (D.n3 : ℤ) - 57519 * z + 27691 * (B6407H16Total.nativeExceptional D : ℤ)) := by
    refine companion_projection6430 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
      (NativeAlphaData.bound4 D s) pole (B6407H16Total.nativeExceptional D) (by positivity) (by unfold z; positivity) zCap (by positivity) (by positivity)
      (by positivity) (by simp [l]) (by unfold dz; positivity) (by unfold dy; positivity)
      aCap hCap (le_max_left _ _)
      kcap phiCap fdeg poleBudget degreeBudget comp polar rfl
      (A.second_plane_degree_cap bn qn Rn p2 q2 width) Rlo' extra den firstBudget eCap ?_
    have inf := A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
    change -2 * spatialDegree (A.secondPhi B) = 2 * (524288 + d₁ + dy) - e at inf
    have hEq : a + h + 2 * d₂ = 3 * d₁ := by
      have eq := A.cross_zero_middle_degree_eq_6438 B bn Pzero
      unfold a h d₂ d₁
      omega
    refine ⟨(A.second_phi_cross_zero B Pzero Φn).2.2.2, by linarith only [inf, poleLower], ?_,
      (total.2 Pzero).1.1, (total.2 Pzero).1.2, hEq, ?_⟩
    · have f : -3 * spatialDegree (nativeShiftedQuotient s q r) + 18 * pole +
          max (4 * (D.n1 : ℤ)) ((D.n1 : ℤ) + 3 * z) ≤ 18 * k + 4 * a + 6 * d₂ + 60 * l - 72 * (D.n3 : ℤ) :=
        finite.2.2 Pzero
      linarith only [loss, f]
    · rw [loss]
      obtain ⟨tag, row⟩ := (total.2 Pzero).2
      cases tag with
      | even => exact Or.inl row
      | product =>
        right; left
        obtain ⟨r1, r2⟩ := row
        change 0 ≤ 234 * (k - 4 * (D.n3 : ℤ)) - 260 * pole + 72 * a + 104 * d₂ - 36 * z + 780 * l - 36 * (D.n1 : ℤ) +
          26 * ((NativeAlphaData.bound4 D s - 2097152) / 2) at r1
        change 0 ≤ 3 * (k - 4 * (D.n3 : ℤ)) - 2 * pole + a - z + 10 * l +
          ((NativeAlphaData.bound4 D s - 2097152) / 2) at r2
        have lo : 2 * ((NativeAlphaData.bound4 D s - 2097152) / 2) ≤
            NativeAlphaData.bound4 D s - 2097152 := by omega
        exact ⟨by linarith only [r1, lo], by linarith only [r2, lo]⟩
      | quotientFlat => exact Or.inr (Or.inr (Or.inl row))
      | quotientLog =>
        right; right; right; left
        obtain ⟨r1, r2, r3⟩ := row
        change 0 ≤ 14 * (k - 4 * (D.n3 : ℤ)) - 6 * (-spatialDegree (nativeShiftedQuotient s q r)) - 8 * pole +
          3 * a + 4 * d₂ - 2 * d₁ - z + 50 * l - 4 * (D.n1 : ℤ) + 2 * 0 at r3
        rw [mul_zero, add_zero] at r3
        exact ⟨r1, r2, r3⟩
      | logarithm => exact Or.inr (Or.inr (Or.inr (Or.inr row)))
  rcases hzero with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))

/-- Second-layer objective,
yielding `CrossObjective6430 D` across both `A.secondPhi B = 0` and `A.secondPhi B ≠ 0`. -/
theorem second_objective_6430 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (input : NativeInputs A r)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0)
    (gate : 3 * ((D.W_F : ℤ) - 5242874) + 4 * ((D.n0 + D.n1 : ℕ) : ℤ) < 1048576) :
    CrossObjective6430 D := by
  by_cases h : A.secondPhi B = 0
  · have obj := terminal_leading_objective input h
    unfold terminalPrices directObjective leadingObjective at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂
    · left
      apply (Int.cast_le (R := ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R := ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
  · exact native_companion_bound32 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B h input.width gate input.cap input.primitive

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
