import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.NativeCompanionNonzeroInfinity6438
import ProximityPrize.SubmissionBinaryLower.NativeCompanionNonzeroLogScalar6438
import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom

private theorem nz_log6438 (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private noncomputable def supp6438 (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset

private theorem sum_ext6438 (u : E) (un : u ≠ 0) (s : Finset L) (h : supp6438 (ext u) ⊆ s) :
    (∑ x ∈ s, ord x (ext u)) = spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

/-- Refined nonzero companion case split on `A.P ≠ 0`. Splits the `logarithm` branch
into four closed derivative subcases (`logDg1Nz`, `logDg0Zero`, `logDfaZero`, `logDwZero`)
plus the isolated generic `Reg10` obstruction (`logGenericReg10`). -/
inductive RefinedCase6438 where
  | product
  | flat
  | logDg1Nz
  | logDg0Zero
  | logDfaZero
  | logDwZero
  | logGenericReg10

def refinedScore6438 (route : RefinedCase6438)
    (k l pole₀ a d o z i b P capProd : ℤ) : Prop :=
  match route with
  | .product => 0 ≤ 2 * k - 8 * d + 5 * o + 8 * i + 2 * P + 2 * capProd
  | .flat => 0 ≤ k - l - d + o - z + 5 * i + P
  | .logDg1Nz =>
      0 ≤ 14 * k - 6 * l - 8 * pole₀ + 3 * a + 4 * d - 2 * o - z + 50 * i - 4 * b ∧
      0 ≤ k - l + a - z + 5 * i + o - 2 * d
  | .logDg0Zero =>
      0 ≤ 14 * k - 6 * l - 8 * pole₀ + 3 * a + 4 * d - 2 * o - z + 50 * i - 4 * b ∧
      0 ≤ k - 2 * l + 2 * a - 2 * d + 2 * o + 8 * i - 2 * b
  | .logDfaZero =>
      0 ≤ 14 * k - 6 * l - 8 * pole₀ + 3 * a + 4 * d - 2 * o - z + 50 * i - 4 * b ∧
      z ≤ o - 2 * d
  | .logDwZero =>
      0 ≤ 14 * k - 6 * l - 8 * pole₀ + 3 * a + 4 * d - 2 * o - z + 50 * i - 4 * b ∧
      0 ≤ 2 * k - 2 * l - 2 * d + 2 * o - 2 * z + 10 * i + 2 * P
  | .logGenericReg10 =>
      0 ≤ 14 * k - 6 * l - 8 * pole₀ + 3 * a + 4 * d - 2 * o - z + 50 * i - 4 * b

/-- Local-to-global refinement of `Companion35.total` on the `A.P ≠ 0` branch.
Resolves the four derivative subcases (`∂ g₁ ≠ 0`, `∂ g₀ = 0`, `∂(f₁/a) = 0`, `∂ w = 0`)
and isolates `GenericReg10` (`∂ g₁ = 0 ∧ ∂ g₀ ≠ 0 ∧ ∂(f₁/a) ≠ 0 ∧ ∂ w ≠ 0`). -/
theorem total_refined6438 {D : KerD45Data} {s : KerD45Syzygy D}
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
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (Pn : A.P ≠ 0) :
    let k := spatialDegree (nativeDeterminantValue p q r) - 4 * (D.n3 : ℤ)
    let l := -spatialDegree (nativeShiftedQuotient s q r)
    let pole : ℤ := A.secondPhiPoleDegree B
    let i : ℤ := (D.n0 + D.n1 : ℕ)
    let a : ℤ := (D.gj 2).natDegree
    let d := spatialDegree B.next
    let o := spatialDegree A.layer.next
    let b : ℤ := D.n1
    let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    ∃ t : RefinedCase6438,
      refinedScore6438 t k l pole a d o z i b (spatialDegree A.P)
        ((NativeAlphaData.bound4 D s - 2097152) / 2) := by
  let kDet := nativeDeterminantValue p q r
  let uSh := nativeShiftedQuotient s q r
  let aPoly := planeMap (D.gj 2)
  let f := A.layer.next
  let d₀ := planeMap A.layer.den
  let e₀ := planeMap A.G
  let c := planeMap (C A.gamma)
  let g₀ := e₀ / d₀
  let J := f * A.phi * d₀ / aPoly
  let w := (c * R) ^ 2 + g₀ * J
  let uRat := planeMap q * T / aPoly
  let yRat := f * e₀ * d₀ * R / aPoly
  have an : aPoly ≠ 0 := nz_log6438 _ D.g2_ne_zero
  have fn : f ≠ 0 := A.layer.next_ne
  have d₀n : d₀ ≠ 0 := nz_log6438 _ A.layer.den_ne
  have qe : planeMap q = f * e₀ ^ 2 := A.layer.wronskian
  have e₀n : e₀ ≠ 0 := fun z => nz_log6438 _ qn (by rw [qe, z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
  have phinE : A.phi ≠ 0 := A.phi_ne r p0 p2 q2 r2 norm
  have g₀n : g₀ ≠ 0 := div_ne_zero e₀n d₀n
  have Jn : J ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero fn phinE) d₀n) an
  have kN : kDet ≠ 0 := native_determinant_nonzero s p q r p2 q2 r2
  have uShN : uSh ≠ 0 := native_shifted_quotient_nonzero s p0 q r q2 r2
  have rel := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have he : planeMap (C (Ndom.coeff 1)) = c ^ 4 := by
    unfold c; rw [← A.gamma_eq, map_pow, map_pow]
  have ue : uSh = f * A.phi ^ 2 := A.shifted_eq r p2 q2 r2 norm
  have we : kDet = w ^ 2 * aPoly ^ 2 := by
    have rel' := rel
    change planeMap q * uSh = kDet + planeMap (C (Ndom.coeff 1)) * aPoly ^ 2 * R ^ 4 at rel'
    rw [qe, ue, he] at rel'
    have term : g₀ * J = f * A.phi * e₀ / aPoly := by unfold g₀ J; field_simp
    unfold w
    rw [term, add_pow_char _ _ 2, div_pow]
    field_simp
    linear_combination -rel' - c ^ 4 * R ^ 4 * aPoly ^ 2 * CharTwo.two_eq_zero (R := E)
  have wn : w ≠ 0 := fun z => kN (by rw [we, z, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul])
  have uu : uRat ≠ 0 := div_ne_zero (mul_ne_zero (nz_log6438 _ qn) Tn) an
  have yy : yRat ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fn e₀n) d₀n) Rn) an
  have split : w = (c * R) ^ 2 + (uRat + yRat) := by
    have ph : A.phi = d₀ * R + e₀ * T := rfl
    unfold w g₀ J uRat yRat
    rw [qe, ph]
    field_simp
    ring
  have ne (v : E) (n : v ≠ 0) : ext v ≠ 0 := (_root_.map_ne_zero ext).mpr n
  have wo (x : L) : ord x (ext kDet) = 2 * ord x (ext w) + 2 * ord x (ext aPoly) := by
    rw [we, map_mul, map_pow, map_pow,
      ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),
      ord_pow x (ne _ wn), ord_pow x (ne _ an)]
    rfl
  have ke (x : L) : (ord x (ext kDet) - 4 * alphaThreeCredit D x) % 2 = 0 := by
    have k := wo x; clear * - k; omega
  have uo (x : L) : ord x (ext uRat) =
      ord x (ext (planeMap q)) + ord x (ext T) - ord x (ext aPoly) := by
    unfold uRat
    rw [map_div₀, map_mul,
      ord_div x (mul_ne_zero (ne _ (nz_log6438 _ qn)) (ne _ Tn)) (ne _ an),
      ord_mul x (ne _ (nz_log6438 _ qn)) (ne _ Tn)]
  have yt (x : L) :
      ord x (ext (planeMap q)) + ord x (ext R) - ord x (ext aPoly) - ord x (ext e₀) ≤
      ord x (ext yRat) := by
    have dn0 : 0 ≤ ord x (ext d₀) := by unfold d₀; rw [extended_polynomial_order]; positivity
    unfold yRat
    rw [qe, map_div₀, map_mul, map_pow, map_mul, map_mul, map_mul,
      ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ e₀n)), ord_pow x (ne _ e₀n),
      ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ e₀n)) (ne _ d₀n)) (ne _ Rn)) (ne _ an),
      ord_mul x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ e₀n)) (ne _ d₀n)) (ne _ Rn),
      ord_mul x (mul_ne_zero (ne _ fn) (ne _ e₀n)) (ne _ d₀n),
      ord_mul x (ne _ fn) (ne _ e₀n)]
    clear * - dn0; omega
  -- Helper: establish the base Companion35.total result (gives product, flat, or baseline log row).
  obtain ⟨baseCase, baseRow⟩ := Companion35.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
    cap primitive Pn
  cases baseCase with
  | product =>
    exact ⟨.product, baseRow⟩
  | flat =>
    exact ⟨.flat, baseRow⟩
  | logarithm =>
    have baseLog :
        0 ≤ 14 * (spatialDegree kDet - 4 * (D.n3 : ℤ)) - 6 * (-spatialDegree uSh) -
            8 * (A.secondPhiPoleDegree B : ℤ) + 3 * (D.gj 2).natDegree +
            4 * spatialDegree B.next - 2 * spatialDegree A.layer.next -
            (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree +
            50 * ((D.n0 + D.n1 : ℕ) : ℤ) - 4 * (D.n1 : ℤ) := by
      change 0 ≤ 14 * (spatialDegree kDet - 4 * (D.n3 : ℤ)) - 6 * (-spatialDegree uSh) -
          8 * (A.secondPhiPoleDegree B : ℤ) + 3 * (D.gj 2).natDegree +
          4 * spatialDegree B.next - 2 * spatialDegree A.layer.next -
          (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree +
          50 * ((D.n0 + D.n1 : ℕ) : ℤ) - 4 * (D.n1 : ℤ) + 2 * 0 at baseRow
      rwa [mul_zero, add_zero] at baseRow
    -- Check whether ∂(R*T) = 0 and ∂(uRat) ≠ 0; if not, we immediately close via product/flat!
    -- Wait: baseCase = logarithm came from normalized35, which only happens if ∂(R*T) = 0 and ∂(uRat) ≠ 0,
    -- but since normalized35 is existential we re-check directly with by_cases (zero extra cost).
    by_cases prod : ∂ (ext R * ext T) = 0
    · have rt (x : L) : (ord x (ext R) + ord x (ext T)) % 2 = 0 := by
        rw [← ord_mul x (ne _ Rn) (ne _ Tn)]
        exact Companion32.flat_order (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod x
      by_cases flat : ∂ (ext uRat) = 0
      · -- Actually flat holds! Sum Companion35.site with Case.flat to return .flat.
        let S₁ := supp6438 (ext kDet) ∪ supp6438 (ext uSh)
        let S₂ := supp6438 (ext B.next) ∪ (supp6438 (ext A.P) ∪ supp6438 (ext aPoly))
        let lead := ((D.gj 2).map jK).roots.toFinset
        let S₃ := alphaThreeSites D ∪ (lead ∪ supp6438 (ext A.layer.next))
        let set := (S₁ ∪ S₂) ∪ S₃
        have ck : supp6438 (ext kDet) ⊆ set :=
          Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have cu : supp6438 (ext uSh) ⊆ set :=
          Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have cf : supp6438 (ext B.next) ⊆ set :=
          Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
        have cp : supp6438 (ext A.P) ⊆ set :=
          Finset.subset_union_left.trans
            (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
        have cc : alphaThreeSites D ⊆ set := Finset.subset_union_left.trans Finset.subset_union_right
        have cld : lead ⊆ set :=
          Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
        have cl : supp6438 (ext A.layer.next) ⊆ set :=
          Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
        have ks := sum_ext6438 kDet kN set ck
        have us := sum_ext6438 uSh uShN set cu
        have fs := sum_ext6438 B.next B.next_ne set cf
        have ps := sum_ext6438 A.P Pn set cp
        have ls := sum_ext6438 A.layer.next A.layer.next_ne set cl
        have three := sum_three_credit D cap set cc
        have slots := sum_allowance_le D set
        have osum : (∑ x ∈ set, ord x (ext aPoly) % 2) =
            (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree := by
          have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set cld
          rw [h, Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro x _
          dsimp only [aPoly]
          rw [extended_polynomial_order]; clear * -; omega
        have row (x : L) (_ : x ∈ set) :
            0 ≤ (ord x (ext kDet) - 4 * alphaThreeCredit D x) - (-ord x (ext uSh)) -
                ord x (ext B.next) + ord x (ext A.layer.next) - ord x (ext aPoly) % 2 +
                5 * squarePolarAllowance D x + ord x (ext A.P) := by
          have pt := site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive Pn x
            .flat 0 (ke x) ⟨rt x, by rw [← uo x]; exact Companion32.flat_order (ne _ uu) flat x⟩
          exact pt
        have tot := Finset.sum_nonneg row
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, ks, us, fs, ls, ps, three, osum] at tot
        exact ⟨.flat, by simp only [refinedScore6438]; linarith only [tot, slots]⟩
      · -- Genuine logarithm branch: ∂(ext R * ext T) = 0 and ∂(ext uRat) ≠ 0!
        have phi0_at (x : L) :
            -ord x (ext uSh) + ord x (ext f) +
              2 * min (ord x (ext R)) (ord x (ext e₀) + ord x (ext T)) ≤ 0 := by
          have uord := congrArg (fun z => ord x (ext z)) ue
          simp only [map_mul, map_pow] at uord
          rw [ord_mul x (ne _ fn) (pow_ne_zero 2 (ne _ phinE)), ord_pow x (ne _ phinE)] at uord
          push_cast at uord
          have eq : ext A.phi = ext d₀ * ext R + ext e₀ * ext T := by
            change ext (d₀ * R + e₀ * T) = _; rw [map_add, map_mul, map_mul]
          have z0 : 0 ≤ ord x (ext d₀) := by unfold d₀; rw [extended_polynomial_order]; positivity
          have h := min_le_ord_add x (mul_ne_zero (ne _ d₀n) (ne _ Rn))
            (mul_ne_zero (ne _ e₀n) (ne _ Tn)) (eq ▸ ne _ phinE)
          rw [← eq, ord_mul x (ne _ d₀n) (ne _ Rn), ord_mul x (ne _ e₀n) (ne _ Tn)] at h
          clear * - uord h z0; omega
        have te_at (x : L) :
            ord x (ext T) + (ord x (ext kDet) - 4 * alphaThreeCredit D x) +
              3 * squarePolarAllowance D x ≥ 0 := by
          have low := native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
          change max 0 (-ord x (ext T)) + 4 * alphaThreeCredit D x ≤
            ord x (ext kDet) + 3 * squarePolarAllowance D x at low
          clear * - low; omega
        -- Split 1: ∂(A.secondG B / B.den) ≠ 0, i.e., (A.secondG B * B.den).derivative ≠ 0
        by_cases dg1 : (A.secondG B * B.den).derivative ≠ 0
        · obtain ⟨G₁_ne, _⟩ := A.second_G_degree B bn width
          let lead := ((D.gj 2).map jK).roots.toFinset
          let set := (supp6438 (ext kDet) ∪ supp6438 (ext uSh)) ∪
            (supp6438 (ext aPoly) ∪ (alphaThreeSites D ∪ lead))
          have ck : supp6438 (ext kDet) ⊆ set :=
            Finset.subset_union_left.trans Finset.subset_union_left
          have cu : supp6438 (ext uSh) ⊆ set :=
            Finset.subset_union_right.trans Finset.subset_union_left
          have ca : supp6438 (ext aPoly) ⊆ set :=
            Finset.subset_union_left.trans Finset.subset_union_right
          have cc : alphaThreeSites D ⊆ set :=
            Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
          have cld : lead ⊆ set :=
            Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
          have ks := sum_ext6438 kDet kN set ck
          have us := sum_ext6438 uSh uShN set cu
          have asum : (∑ x ∈ set, ord x (ext aPoly)) = ((D.gj 2).natDegree : ℤ) := by
            have h := sum_ext6438 aPoly an set ca
            dsimp only [aPoly] at h
            rwa [spatialDegree_algebraMap] at h
          have three := sum_three_credit D cap set cc
          have slots := sum_allowance_le D set
          have osum : (∑ x ∈ set, ord x (ext aPoly) % 2) =
              (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree := by
            have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set cld
            rw [h, Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro x _
            dsimp only [aPoly]
            rw [extended_polynomial_order]; clear * -; omega
          let eG1 (x : L) : ℤ :=
            ord x (ext (planeMap (A.secondG B))) - ord x (ext (planeMap (A.secondG B))) % 2
          have g1cap :
              2 * (∑ x ∈ set, eG1 x) ≤
                spatialDegree A.layer.next - 2 * spatialDegree B.next := by
            have hcap := A.second_ratio_even_root_cap B 0 (A.secondG B) B.den G₁_ne B.den_ne dg1
              (by simp) (by simp) set
            dsimp only at hcap
            have heq := A.second_layer_degree_eq B
            have hsum :
                (∑ x ∈ set, eG1 x) =
                (∑ x ∈ set, ((((A.secondG B).map jK).rootMultiplicity x : ℤ) -
                    (((A.secondG B).map jK).rootMultiplicity x : ℤ) % 2)) := by
              apply Finset.sum_congr rfl
              intro x _
              dsimp only [eG1]
              rw [extended_polynomial_order]
            rw [hsum]
            have h1 : ((2 ^ 0 : ℕ) : ℤ) = 1 := by decide
            rw [h1, mul_one] at hcap
            linarith only [hcap, heq]
          have row (x : L) (_ : x ∈ set) :
              0 ≤ (ord x (ext kDet) - 4 * alphaThreeCredit D x) - (-ord x (ext uSh)) +
                  ord x (ext aPoly) - ord x (ext aPoly) % 2 + 5 * squarePolarAllowance D x +
                  2 * eG1 x := by
            obtain ⟨_, _, _, data, _, _, _, _⟩ := native_alpha_companion_order_rows A B p0 bn qn r
              p2 q2 r2 Rn Tn Φn norm width cap primitive x
            have g0 : 0 ≤ ord x (ext e₀) := by unfold e₀; rw [extended_polynomial_order]; positivity
            have g1 : 0 ≤ ord x (ext (planeMap (A.secondG B))) := by
              rw [extended_polynomial_order]; positivity
            have par : (-ord x (ext uSh)) % 2 =
                ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
              have uord := congrArg (fun z => ord x (ext z)) ue
              simp only [map_mul, map_pow] at uord
              rw [ord_mul x (ne _ fn) (pow_ne_zero 2 (ne _ phinE)), ord_pow x (ne _ phinE)] at uord
              push_cast at uord
              have fact := data.second_factor
              change ord x (ext f) = _ at fact
              have src := data.second_source
              clear * - fact src uord; omega
            exact dg1_nonzero_cut6438 data g0 g1 (ke x) (te_at x) par (rt x) (phi0_at x)
          have tot := Finset.sum_nonneg row
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum, ks, us, asum, three, osum] at tot
          exact ⟨.logDg1Nz, baseLog, by linarith only [tot, slots, g1cap]⟩
        -- Split 2: ∂(ext w) = 0
        · by_cases dw : ∂ (ext w) = 0
          · let v := ∂ (ext uRat) / ext uRat
            have vn : v ≠ 0 := div_ne_zero flat (ne _ uu)
            have vdeg : deg v ≤ 0 := by
              unfold v; rw [spatialDegree_div flat (ne _ uu)]
              have hc := rational_derivative_spatial_degree_le _ flat
              clear * - hc; omega
            have sx : ext w = (ext (c * R)) ^ 2 + (ext uRat + ext yRat) := by
              rw [split, map_add, map_pow, map_add]
            have duy : ∂ (ext yRat) = ∂ (ext uRat) := by
              have h : ∂ (ext w) = ∂ (ext uRat) + ∂ (ext yRat) := by
                rw [sx, rationalDerivative_add, rationalDerivative_square, zero_add,
                  rationalDerivative_add]
              rw [dw] at h
              linear_combination -h - ∂ (ext uRat) * CharTwo.two_eq_zero (R := G)
            have dyn : ∂ (ext yRat) ≠ 0 := duy ▸ flat
            let lead := ((D.gj 2).map jK).roots.toFinset
            let S₁ := supp6438 (ext kDet) ∪ supp6438 (ext uSh)
            let S₂ := supp6438 (ext B.next) ∪ (supp6438 (ext A.P) ∪ supp6438 (ext A.layer.next))
            let S₃ := (alphaThreeSites D ∪ lead) ∪ supp6438 v
            let set := (S₁ ∪ S₂) ∪ S₃
            have ck : supp6438 (ext kDet) ⊆ set :=
              Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
            have cu : supp6438 (ext uSh) ⊆ set :=
              Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
            have cf : supp6438 (ext B.next) ⊆ set :=
              Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
            have cp : supp6438 (ext A.P) ⊆ set :=
              Finset.subset_union_left.trans
                (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
            have cl : supp6438 (ext A.layer.next) ⊆ set :=
              Finset.subset_union_right.trans
                (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
            have cc : alphaThreeSites D ⊆ set :=
              Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
            have cld : lead ⊆ set :=
              Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)
            have cv : supp6438 v ⊆ set := Finset.subset_union_right.trans Finset.subset_union_right
            have ks := sum_ext6438 kDet kN set ck
            have us := sum_ext6438 uSh uShN set cu
            have fs := sum_ext6438 B.next B.next_ne set cf
            have ps := sum_ext6438 A.P Pn set cp
            have ls := sum_ext6438 A.layer.next A.layer.next_ne set cl
            have dv : (∑ x ∈ set, ord x v) = deg v :=
              sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv)
                (Finset.subset_union_right.trans cv)
            have three := sum_three_credit D cap set cc
            have slots := sum_allowance_le D set
            have osum : (∑ x ∈ set, ord x (ext aPoly) % 2) =
                (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree := by
              have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set cld
              rw [h, Nat.cast_sum]
              apply Finset.sum_congr rfl
              intro x _
              dsimp only [aPoly]
              rw [extended_polynomial_order]; clear * -; omega
            have Wn : ext (planeMap (A.cross B)) ≠ 0 := by
              intro z
              have aux := congrArg ext (A.cross_eq B)
              simp only [map_mul, map_pow, z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at aux
              exact ne _ Pn aux
            have row (x : L) (_ : x ∈ set) :
                0 ≤ 2 * (ord x (ext kDet) - 4 * alphaThreeCredit D x) - 2 * (-ord x (ext uSh)) -
                    2 * ord x (ext B.next) + 2 * ord x (ext A.layer.next) -
                    2 * (ord x (ext aPoly) % 2) + 10 * squarePolarAllowance D x +
                    2 * ord x (ext A.P) + 2 * ord x v := by
              obtain ⟨_, _, _, data, _, pay, _, _⟩ := native_alpha_companion_order_rows A B p0 bn qn r
                p2 q2 r2 Rn Tn Φn norm width cap primitive x
              have g0 : 0 ≤ ord x (ext e₀) := by unfold e₀; rw [extended_polynomial_order]; positivity
              have weven : ord x (ext w) % 2 = 0 := Companion32.flat_order (ne _ wn) dw x
              have kw : (ord x (ext kDet) - 4 * alphaThreeCredit D x - 2 * ord x (ext aPoly)) % 4 = 0 := by
                have h := wo x; clear * - h weven; omega
              have par : (-ord x (ext uSh)) % 2 =
                  ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
                have uord := congrArg (fun z => ord x (ext z)) ue
                simp only [map_mul, map_pow] at uord
                rw [ord_mul x (ne _ fn) (pow_ne_zero 2 (ne _ phinE)), ord_pow x (ne _ phinE)] at uord
                push_cast at uord
                have fact := data.second_factor
                change ord x (ext f) = _ at fact
                have src := data.second_source
                clear * - fact src uord; omega
              have orderP : ord x (ext A.P) =
                  ord x (ext B.next) + 2 * ord x (ext (planeMap (A.cross B))) := by
                have h := congrArg ext (A.cross_eq B)
                simp only [map_mul, map_pow] at h
                rw [h, ord_mul x (ne _ B.next_ne) (pow_ne_zero _ Wn), ord_pow x Wn]; rfl
              have posW : 0 ≤ ord x (ext (planeMap (A.cross B))) := by
                rw [extended_polynomial_order]; positivity
              have Pge : ord x (ext B.next) ≤ ord x (ext A.P) := by clear * - orderP posW; omega
              have Ppar : (ord x (ext A.P) - ord x (ext B.next)) % 2 = 0 := by
                clear * - orderP; omega
              have v1 : -((ord x (ext (planeMap q)) + ord x (ext T) - ord x (ext aPoly)) % 2) ≤
                  ord x v := by
                have lo := rational_derivative_lower_order x (ne _ uu) flat
                unfold v; rw [ord_div x flat (ne _ uu), uo x]
                rw [uo x] at lo; clear * - lo; omega
              have v2 : (ord x (ext (planeMap q)) + ord x (ext R) - ord x (ext aPoly) - ord x (ext e₀)) -
                  (ord x (ext (planeMap q)) + ord x (ext R) - ord x (ext aPoly) - ord x (ext e₀)) % 2 -
                  (ord x (ext (planeMap q)) + ord x (ext T) - ord x (ext aPoly)) ≤ ord x v := by
                have loy := rational_derivative_lower_order x (ne _ yy) dyn
                rw [duy] at loy
                have hy := yt x
                unfold v; rw [ord_div x flat (ne _ uu), uo x]
                clear * - loy hy; omega
              exact dw_zero_cut6438 data g0 kw (te_at x) par (rt x) (phi0_at x)
                Pge Ppar (pay Pn) v1 v2
            have tot := Finset.sum_nonneg row
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
              ← Finset.mul_sum, ks, us, fs, ls, ps, three, osum, dv] at tot
            exact ⟨.logDwZero, baseLog, by linarith only [tot, slots, vdeg]⟩
          -- Split 3: ∂(ext g₀) = 0 (with ∂(ext w) ≠ 0, so ∂(ext J) ≠ 0)
          · by_cases dg0 : ∂ (ext g₀) = 0
            · have dw_eq : ∂ (ext w) = ext g₀ * ∂ (ext J) := by
                have h : ext w = (ext (c * R)) ^ 2 + ext g₀ * ext J := by
                  unfold w; simp only [map_add, map_pow, map_mul]
                rw [h, rationalDerivative_add, rationalDerivative_square, zero_add,
                  rationalDerivative_mul, dg0, zero_mul, zero_add]
              have dJn : ∂ (ext J) ≠ 0 := fun h => dw (by rw [dw_eq, h, mul_zero])
              let vJ := ∂ (ext J) / ext J
              have vJn : vJ ≠ 0 := div_ne_zero dJn (ne _ Jn)
              have vJdeg : deg vJ ≤ 0 := by
                unfold vJ; rw [spatialDegree_div dJn (ne _ Jn)]
                have hc := rational_derivative_spatial_degree_le _ dJn
                clear * - hc; omega
              have cop0 : IsCoprime A.G A.layer.den := by
                obtain ⟨u₀, v₀, h₀⟩ := A.layer.coprime
                let inv := C A.gamma⁻¹
                have unit : inv * C A.gamma = 1 := by
                  unfold inv; rw [← C_mul, inv_mul_cancel₀ A.gamma_ne, map_one]
                refine ⟨u₀ * inv, v₀ - u₀ * inv * A.nu, ?_⟩
                unfold NativeAlphaData.G alphaG
                calc
                  _ = u₀ * (inv * C A.gamma) * A.layer.num + v₀ * A.layer.den := by ring
                  _ = _ := by rw [unit, mul_one, h₀]
              have gEven (x : L) : ord x (ext e₀) % 2 = 0 ∧ ord x (ext d₀) % 2 = 0 := by
                have ge_even : (ord x (ext e₀) - ord x (ext d₀)) % 2 = 0 := by
                  have h := Companion32.flat_order (ne _ g₀n) dg0 x
                  unfold g₀ at h
                  rw [map_div₀, ord_div x (ne _ e₀n) (ne _ d₀n)] at h
                  exact h
                have disj : ord x (ext e₀) = 0 ∨ ord x (ext d₀) = 0 := by
                  unfold e₀ d₀
                  rw [extended_polynomial_order, extended_polynomial_order]
                  by_contra h
                  push_neg at h
                  have h1 : 0 < (A.G.map jK).rootMultiplicity x := by clear * - h; omega
                  have h2 : 0 < (A.layer.den.map jK).rootMultiplicity x := by clear * - h; omega
                  have hGne : A.G ≠ 0 := fun z => e₀n (by unfold e₀; rw [z, map_zero])
                  have r1 : (A.G.map jK).eval x = 0 :=
                    (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hGne)).mp h1
                  have r2 : (A.layer.den.map jK).eval x = 0 :=
                    (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr A.layer.den_ne)).mp h2
                  obtain ⟨u₀, v₀, h₀⟩ := cop0
                  have hev := congrArg (fun p : K[X] => (p.map jK).eval x) h₀
                  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
                    eval_add, eval_mul, eval_one, r1, r2, mul_zero, add_zero] at hev
                  exact zero_ne_one hev
                rcases disj with h | h <;> (clear * - h ge_even; omega)
              let S₁ := supp6438 (ext kDet) ∪ supp6438 (ext uSh)
              let S₂ := supp6438 (ext aPoly) ∪ (supp6438 (ext B.next) ∪ supp6438 (ext A.layer.next))
              let S₃ := (alphaThreeSites D ∪ orderOneSites D) ∪ supp6438 vJ
              let set := (S₁ ∪ S₂) ∪ S₃
              have ck : supp6438 (ext kDet) ⊆ set :=
                Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
              have cu : supp6438 (ext uSh) ⊆ set :=
                Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
              have ca : supp6438 (ext aPoly) ⊆ set :=
                Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
              have cf : supp6438 (ext B.next) ⊆ set :=
                Finset.subset_union_left.trans
                  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
              have cl : supp6438 (ext A.layer.next) ⊆ set :=
                Finset.subset_union_right.trans
                  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
              have cc : alphaThreeSites D ⊆ set :=
                Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
              have co : orderOneSites D ⊆ set :=
                Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)
              have cvJ : supp6438 vJ ⊆ set := Finset.subset_union_right.trans Finset.subset_union_right
              have ks := sum_ext6438 kDet kN set ck
              have us := sum_ext6438 uSh uShN set cu
              have asum : (∑ x ∈ set, ord x (ext aPoly)) = ((D.gj 2).natDegree : ℤ) := by
                have h := sum_ext6438 aPoly an set ca
                dsimp only [aPoly] at h
                rwa [spatialDegree_algebraMap] at h
              have fs := sum_ext6438 B.next B.next_ne set cf
              have ls := sum_ext6438 A.layer.next A.layer.next_ne set cl
              have dvJ : (∑ x ∈ set, ord x vJ) = deg vJ :=
                sum_ord_eq_intDegree vJ set (Finset.subset_union_left.trans cvJ)
                  (Finset.subset_union_right.trans cvJ)
              have three := sum_three_credit D cap set cc
              have slots := sum_allowance_le D set
              have bs := sum_one_credit D set co
              have row (x : L) (_ : x ∈ set) :
                  0 ≤ (ord x (ext kDet) - 4 * alphaThreeCredit D x) - 2 * (-ord x (ext uSh)) +
                      2 * ord x (ext aPoly) - 2 * ord x (ext B.next) +
                      2 * ord x (ext A.layer.next) + 8 * squarePolarAllowance D x -
                      2 * orderOneCredit D x + 2 * ord x vJ := by
                obtain ⟨_, _, _, data, _, _, _, boost⟩ := native_alpha_companion_order_rows A B p0 bn qn r
                  p2 q2 r2 Rn Tn Φn norm width cap primitive x
                have g0 : 0 ≤ ord x (ext e₀) := by unfold e₀; rw [extended_polynomial_order]; positivity
                have uord := congrArg (fun z => ord x (ext z)) ue
                simp only [map_mul, map_pow] at uord
                rw [ord_mul x (ne _ fn) (pow_ne_zero 2 (ne _ phinE)), ord_pow x (ne _ phinE)] at uord
                push_cast at uord
                have par : (-ord x (ext uSh)) % 2 =
                    ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
                  have fact := data.second_factor
                  change ord x (ext f) = _ at fact
                  have src := data.second_source
                  clear * - fact src uord; omega
                have je : ord x (ext J) =
                    ord x (ext f) + ord x (ext A.phi) + ord x (ext d₀) - ord x (ext aPoly) := by
                  unfold J
                  simp only [map_mul, map_div₀]
                  rw [ord_div x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ phinE)) (ne _ d₀n)) (ne _ an),
                    ord_mul x (mul_ne_zero (ne _ fn) (ne _ phinE)) (ne _ d₀n),
                    ord_mul x (ne _ fn) (ne _ phinE)]
                have ge_ord : ord x (ext g₀) = ord x (ext e₀) - ord x (ext d₀) := by
                  unfold g₀; rw [map_div₀, ord_div x (ne _ e₀n) (ne _ d₀n)]
                have kj := rational_derivative_lower_order x (ne _ Jn) dJn
                have kw := rational_derivative_lower_order x (ne _ wn) dw
                rw [dw_eq, ord_mul x (ne _ g₀n) dJn] at kw
                have vJord : ord x vJ = ord x (∂ (ext J)) - ord x (ext J) := by
                  unfold vJ; exact ord_div x dJn (ne _ Jn)
                have ⟨ge0, de0⟩ := gEven x
                have v1 : -2 * (((ord x (ext f) - (-ord x (ext uSh))) / 2 - ord x (ext aPoly)) % 2) ≤
                    2 * ord x vJ := by
                  clear * - kj vJord je uord de0; omega
                have v2 : (ord x (ext kDet) - 4 * alphaThreeCredit D x) + (-ord x (ext uSh)) -
                    ord x (ext (planeMap q)) -
                    2 * (((ord x (ext kDet) - 4 * alphaThreeCredit D x) / 2 - ord x (ext aPoly)) % 2) ≤
                    2 * ord x vJ := by
                  have hwo := wo x
                  have hth := data.wronskian
                  change ord x (ext (planeMap q)) = ord x (ext f) + 2 * ord x (ext e₀) at hth
                  have ht3 : 0 ≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
                  clear * - kw vJord je uord ge_ord hwo hth ht3; grind -ring
                exact dg0_zero_cut6438 data g0 ge0 (ke x) (te_at x) (one_allowance6430 D x) boost
                  par (rt x) (phi0_at x) v1 v2
              have tot := Finset.sum_nonneg row
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
                ← Finset.mul_sum, ks, us, asum, fs, ls, three, bs, dvJ] at tot
              exact ⟨.logDg0Zero, baseLog, by linarith only [tot, slots, vJdeg]⟩
            -- Split 4: ∂(ext f / ext aPoly) = 0
            · by_cases dfa : ∂ (ext f / ext aPoly) = 0
              · let lead := ((D.gj 2).map jK).roots.toFinset
                let set := lead ∪ (supp6438 (ext f) ∪ supp6438 (ext B.next))
                have cld : lead ⊆ set := Finset.subset_union_left
                have cl : supp6438 (ext f) ⊆ set :=
                  Finset.subset_union_left.trans Finset.subset_union_right
                have cf : supp6438 (ext B.next) ⊆ set :=
                  Finset.subset_union_right.trans Finset.subset_union_right
                have ls := sum_ext6438 f fn set cl
                have fs := sum_ext6438 B.next B.next_ne set cf
                have osum : (∑ x ∈ set, ord x (ext aPoly) % 2) =
                    (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree := by
                  have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set cld
                  rw [h, Nat.cast_sum]
                  apply Finset.sum_congr rfl
                  intro x _
                  dsimp only [aPoly]
                  rw [extended_polynomial_order]; clear * -; omega
                have eqpt (x : L) (_ : x ∈ set) :
                    ord x (ext aPoly) % 2 = ord x (ext f) - 2 * ord x (ext B.next) := by
                  obtain ⟨_, _, _, data, _, _, _, _⟩ := native_alpha_companion_order_rows A B p0 bn qn r
                    p2 q2 r2 Rn Tn Φn norm width cap primitive x
                  have ev : (ord x (ext f) - ord x (ext aPoly)) % 2 = 0 := by
                    have h := Companion32.flat_order (div_ne_zero (ne _ fn) (ne _ an)) dfa x
                    rwa [ord_div x (ne _ fn) (ne _ an)] at h
                  exact dfa_zero_parity6438 _ _ _ _ ev data.second_factor (by have src := data.second_source; clear * - src; omega)
                have hsum : (∑ x ∈ set, ord x (ext aPoly) % 2) =
                    (∑ x ∈ set, (ord x (ext f) - 2 * ord x (ext B.next))) :=
                  Finset.sum_congr rfl eqpt
                rw [osum, Finset.sum_sub_distrib, ← Finset.mul_sum, ls, fs] at hsum
                exact ⟨.logDfaZero, baseLog, by linarith only [hsum]⟩
              -- Split 5: Generic Reg10 (all four derivatives nonzero)
              · exact ⟨.logGenericReg10, baseLog⟩
    · -- ∂(ext R * ext T) ≠ 0: close directly as .product via Companion35.site
      obtain ⟨td, rd⟩ := A.quartic_infinity Tn norm
      have tl : 4 * deg (ext T) ≤ NativeAlphaData.bound4 D s - 2097152 := by
        rwa [spatialDegree_extend jK _ Tn]
      have rl : ext R + ext (planeMap A.nu) * ext T = 0 ∨
          4 * deg (ext R + ext (planeMap A.nu) * ext T) ≤ NativeAlphaData.bound4 D s - 2097152 := by
        rw [← map_mul, ← map_add]
        by_cases zero : R + planeMap A.nu * T = 0
        · left; rw [zero, map_zero]
        right
        rw [spatialDegree_extend jK _ zero]
        exact rd.resolve_left zero
      have capP := Companion32.product_degree (ext R) (ext T) (ext (planeMap A.nu))
        _ (ne _ Tn) (Companion32.ext_deriv (Companion32.nu_low A)) tl rl prod
      let vP := ∂ (ext R * ext T)
      let S₁ := supp6438 (ext kDet) ∪ supp6438 (ext B.next)
      let S₂ := supp6438 (ext A.layer.next) ∪ supp6438 (ext A.P)
      let S₃ := alphaThreeSites D ∪ supp6438 vP
      let set := (S₁ ∪ S₂) ∪ S₃
      have ck : supp6438 (ext kDet) ⊆ set :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have cf : supp6438 (ext B.next) ⊆ set :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have cl : supp6438 (ext A.layer.next) ⊆ set :=
        Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
      have cp : supp6438 (ext A.P) ⊆ set :=
        Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)
      have cc : alphaThreeSites D ⊆ set := Finset.subset_union_left.trans Finset.subset_union_right
      have cv : supp6438 vP ⊆ set := Finset.subset_union_right.trans Finset.subset_union_right
      have ks := sum_ext6438 kDet kN set ck
      have fs := sum_ext6438 B.next B.next_ne set cf
      have ls := sum_ext6438 A.layer.next A.layer.next_ne set cl
      have ps := sum_ext6438 A.P Pn set cp
      have dv : (∑ x ∈ set, ord x vP) = deg vP :=
        sum_ord_eq_intDegree vP set (Finset.subset_union_left.trans cv)
          (Finset.subset_union_right.trans cv)
      have three := sum_three_credit D cap set cc
      have slots := sum_allowance_le D set
      have row (x : L) (_ : x ∈ set) :
          0 ≤ 2 * (ord x (ext kDet) - 4 * alphaThreeCredit D x) - 8 * ord x (ext B.next) +
              5 * ord x (ext A.layer.next) + 8 * squarePolarAllowance D x +
              2 * ord x (ext A.P) + 2 * ord x vP := by
        have h := rational_derivative_lower_order x (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod
        rw [ord_mul x (ne _ Rn) (ne _ Tn)] at h
        exact site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive Pn x .product (ord x vP) (ke x) h
      have tot := Finset.sum_nonneg row
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ks, fs, ls, ps, three, dv] at tot
      have vbound : deg vP ≤ (NativeAlphaData.bound4 D s - 2097152) / 2 := by unfold vP; clear * - capP; omega
      exact ⟨.product, by simp only [refinedScore6438]; linarith only [tot, slots, vbound]⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
