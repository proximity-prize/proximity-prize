import ProximityPrize.SubmissionBinaryLower.NativeAlphaSmallFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => algebraMap K L
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz_k1 (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn_k1 : Ndom ≠ 0 := fun z => by
  have h := locator_degree
  rw [z, natDegree_zero] at h
  omega

private theorem domain_inj_k1 : Function.Injective (fun i : I => jK (BinaryIRSProfile.domain i)) :=
  (jK).injective.comp BinaryIRSProfile.domain.injective

/-- Finset of image points in `L` of sites with `D.k i = 1`. -/
noncomputable def k1Sites (D : KerD45Data) : Finset L :=
  (Finset.univ.filter fun i : I => D.k i = 1).map ⟨fun i => jK (BinaryIRSProfile.domain i), domain_inj_k1⟩

/-- Indicator `1` at `D.k i = 1` sites and `0` elsewhere. -/
noncomputable def k1Credit (D : KerD45Data) (x : L) : ℤ :=
  if x ∈ k1Sites D then 1 else 0

theorem k1Sites_card (D : KerD45Data) : (k1Sites D).card = D.n1 := by
  unfold k1Sites KerD45Data.n1
  exact Finset.card_map _

theorem k1Credit_le_allowance (D : KerD45Data) (x : L) :
    k1Credit D x ≤ squarePolarAllowance D x := by
  unfold k1Credit squarePolarAllowance
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h1
    have hk : D.k i = 1 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩, rfl⟩
  · omega
  · exact le_rfl

theorem sum_k1Credit_eq (D : KerD45Data) (S : Finset L) (hsub : k1Sites D ⊆ S) :
    (∑ x ∈ S, k1Credit D x) = (D.n1 : ℤ) := by
  unfold k1Credit
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, k1Sites_card]

theorem sum_allowance_sub_orderOne_le (D : KerD45Data) (S : Finset L) (hsub : k1Sites D ⊆ S) :
    (∑ x ∈ S, squarePolarAllowance D x) ≤ (D.n0 : ℤ) + (D.n1 : ℤ) ∧
    (∑ x ∈ S, k1Credit D x) = (D.n1 : ℤ) :=
  ⟨by simpa only [Nat.cast_add] using sum_allowance_le D S, sum_k1Credit_eq D S hsub⟩

/-! ### Part 1: Pure-Algebra `k = 1` Shifted-Wronskian Contact Theorem -/

/-- At a `D.k i = 1` site, shifting by `y = C (D.y i)` gives order-1 shifted-Wronskian
contacts for BOTH `P = p + q*y` and `R = r + q*y^2`, plus `1 ≤ c.rootMultiplicity x`
for `c = D.f1.eval y`, and nonnegativity of `((D.gj 2)*V)'` and `((D.gj 1)*V)'`. -/
theorem native_order_one_shifted_contacts {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0 ≠ 0) (i : I) (hk1 : D.k i = 1) (p q r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    let y : K[X] := C (D.y i)
    let c := D.f1.eval y
    let P := p + q * y
    let R := r + q * y ^ 2
    let V := planeValue S + planeMap y
    (c = 0 ∨ 1 ≤ (c.rootMultiplicity x : ℤ)) ∧
    (rationalDerivative (planeMap (D.gj 2) * V) = 0 ∨ 0 ≤ ord x (rationalDerivative (planeMap (D.gj 2) * V))) ∧
    (rationalDerivative (planeMap (D.gj 1) * V) = 0 ∨ 0 ≤ ord x (rationalDerivative (planeMap (D.gj 1) * V))) ∧
    (V ≠ 0 → (planeMap P = 0 ∨ 1 ≤ 2 * ord x (planeMap P) + ord x V) ∧
             (planeMap R = 0 ∨ 1 ≤ 2 * ord x (planeMap R) + ord x V)) := by
  let x := BinaryIRSProfile.domain i
  let y : K[X] := C (D.y i)
  let c := D.f1.eval y
  let P := p + q * y
  let R := r + q * y ^ 2
  let V := planeValue S + planeMap y
  let δ := S.p.comp ((Polynomial.X : K[X]) ^ 2)
  let U := S.R + δ * y
  have dn : δ ≠ 0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have v : V = planeMap U / planeMap δ := by
    unfold V U
    change planeMap S.R / planeMap δ + planeMap y = _
    rw [map_add, map_mul, add_div]
    field_simp [nz_k1 _ dn]
  have jets : ((Polynomial.X : K[X]) - C x) ^ 8 ∣ y - C (D.y i) := by
    unfold y; rw [sub_self]; exact dvd_zero _
  obtain ⟨dc, db, da⟩ := B6407HighThreeProfile.native_derivative_contacts_of_flat_lift S i (by omega) y derivative_C jets
  obtain ⟨ps, rs⟩ := native_shifted_wronskians p q r y p2 q2 r2
  have cmin : c = 0 ∨ 1 ≤ (c.rootMultiplicity x : ℤ) := by
    by_cases cz : c = 0
    · exact Or.inl cz
    · right
      have h := (le_rootMultiplicity_iff cz).mpr (native_shifted_slope_contact i)
      rw [hk1] at h
      exact_mod_cast h
  obtain ⟨ad0, bd0⟩ := native_high_shifted_contacts S i (by omega)
  have ad : rationalDerivative (planeMap (D.gj 2) * V) = 0 ∨
      0 ≤ ord x (rationalDerivative (planeMap (D.gj 2) * V)) :=
    ad0.imp_right (fun h => le_trans (Nat.cast_nonneg _) h)
  have bd : rationalDerivative (planeMap (D.gj 1) * V) = 0 ∨
      0 ≤ ord x (rationalDerivative (planeMap (D.gj 1) * V)) :=
    bd0.imp_right (fun h => le_trans (Nat.cast_nonneg _) h)
  refine ⟨cmin, ad, bd, fun Vn => ?_⟩
  have un : U ≠ 0 := fun z => Vn (by change V = 0; rw [v, z, map_zero, zero_div])
  have cn_of (a u : K[X]) (un' : u ≠ 0) (u2 : u ^ 2 = (a * c).derivative) : c ≠ 0 :=
    fun z => pow_ne_zero _ un' (by rw [u2, z, mul_zero, derivative_zero])
  have pCost : planeMap P = 0 ∨ 1 ≤ 2 * ord x (planeMap P) + ord x V := by
    by_cases pn : P = 0
    · exact Or.inl (by rw [pn, map_zero])
    have m := mixed_wronskian_contact x (D.gj 2) c U δ P (2 * D.k i - 4) (2 * D.k i)
      un dn pn ps da dc
    rw [← v] at m
    have hc : 1 ≤ (c.rootMultiplicity x : ℤ) := cmin.resolve_left (cn_of (D.gj 2) P pn ps)
    right; rw [ord_algebraMap]; apply le_trans _ m; apply le_min <;> omega
  have rCost : planeMap R = 0 ∨ 1 ≤ 2 * ord x (planeMap R) + ord x V := by
    by_cases rn : R = 0
    · exact Or.inl (by rw [rn, map_zero])
    have m := mixed_wronskian_contact x (D.gj 1) c U δ R (2 * D.k i - 2) (2 * D.k i)
      un dn rn rs db dc
    rw [← v] at m
    have hc : 1 ≤ (c.rootMultiplicity x : ℤ) := cmin.resolve_left (cn_of (D.gj 1) R rn rs)
    right; rw [ord_algebraMap]; apply le_trans _ m; apply le_min <;> omega
  exact ⟨pCost, rCost⟩

/-! ### Part 2: Generalized Polar, Payer, and Quartic Local Lemmas with Arbitrary `ep` -/

private theorem half_lower_k1 (offset value : ℤ) :
    offset - (max 0 (-value) + 1) / 2 ≤ (2 * offset + value) / 2 := by
  rcases le_total 0 (-value) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem odd_scaled_quotient_k1 {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) {a p q : FractionRing F[X]} (an : a ≠ 0) (qn : q ≠ 0) {v : ℤ}
    (pad : p = 0 ∨ v ≤ ord x p) :
    rationalOdd (a * p / q) = 0 ∨ (ord x a + v - ord x q) / 2 ≤ ord x (rationalOdd (a * p / q)) := by
  apply alpha_odd_order_regular
  by_cases pz : p = 0
  · exact Or.inl (by rw [pz, mul_zero, zero_div])
  rw [ord_div x (mul_ne_zero an pz) qn, ord_mul x an pz]
  exact Or.inr (by have h := pad.resolve_left pz; omega)

private theorem odd_contact_k1 {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
    (x : F) (u : FractionRing F[X])
    (reg : rationalDerivative u = 0 ∨ 0 ≤ ord x (rationalDerivative u)) :
    rationalOdd u = 0 ∨ 0 ≤ ord x (rationalOdd u) := by
  by_cases z : rationalOdd u = 0
  · exact Or.inl z
  have dn : rationalDerivative u ≠ 0 := pow_ne_zero _ z
  have e := reg.resolve_left dn
  change 0 ≤ ord x ((rationalOdd u) ^ 2) at e
  rw [ord_pow x z] at e
  exact Or.inr (by omega)

private theorem polar_order_k1 (x : L) {a p q v M gamma R : G}
    (an : a ≠ 0) (qn : q ≠ 0) (Mn : M ≠ 0) (γn : gamma ≠ 0) (Rn : R ≠ 0)
    (γ0 : ord x gamma = 0) (line : q * v + p = M * a * (gamma * R) ^ 2)
    (m ep : ℤ) (me : ord x M = 1)
    (vO : v = 0 ∨ -m ≤ ord x v) (pO : p = 0 ∨ ep ≤ ord x p)
    (pos : 0 < m → v ≠ 0 ∧ ord x v = -m) :
    min ep (ord x q - m) - 1 ≤ ord x a + 2 * ord x R ∧
    (0 < m → ord x q - m < ep → ord x q - m - 1 - ord x a = 2 * ord x R) := by
  have rhs_ne : M * a * (gamma * R) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero Mn an) (pow_ne_zero 2 (mul_ne_zero γn Rn))
  have rhs_ord : ord x (M * a * (gamma * R) ^ 2) = 1 + ord x a + 2 * ord x R := by
    rw [ord_mul x (mul_ne_zero Mn an) (pow_ne_zero 2 (mul_ne_zero γn Rn)),
      ord_mul x Mn an, ord_pow x (mul_ne_zero γn Rn), ord_mul x γn Rn, me, γ0, zero_add]
    ring
  have qvO : q * v = 0 ∨ ord x q - m ≤ ord x (q * v) := by
    by_cases vz : v = 0
    · exact Or.inl (by rw [vz, mul_zero])
    · right; rw [ord_mul x qn vz]; have h := vO.resolve_left vz; omega
  constructor
  · have low := general_ord_add_lower x (line ▸ rhs_ne) qvO pO
    rw [line, rhs_ord] at low
    have := min_comm (ord x q - m) ep
    omega
  · intro hm hlt
    obtain ⟨vn, vo⟩ := pos hm
    have qvn : q * v ≠ 0 := mul_ne_zero qn vn
    have qvo : ord x (q * v) = ord x q - m := by rw [ord_mul x qn vn, vo]; ring
    by_cases pz : p = 0
    · rw [pz, add_zero] at line
      have ho := congrArg (ord x) line
      rw [qvo, rhs_ord] at ho; omega
    · have hp : ep ≤ ord x p := pO.resolve_left pz
      have hord := (ord_add_of_lt x qvn pz (by rw [qvo]; omega)).2
      rw [line, rhs_ord, qvo] at hord; omega

private theorem middle_payer_k1 (x : L) {b p q v M g R gamma P : G}
    (bn : b ≠ 0) (qn : q ≠ 0) (Mn : M ≠ 0) (gn : g ≠ 0) (γn : gamma ≠ 0)
    (Rn : R ≠ 0) (pn : P ≠ 0) (γ0 : ord x gamma = 0)
    (bEq : rationalOdd (b * v) = rationalOdd (b * p / q) + gamma * M * R / g * P)
    (ep : ℤ) (me : ord x M = 1) (pOrd : p = 0 ∨ ep ≤ ord x p)
    (bD : rationalDerivative (b * v) = 0 ∨ 0 ≤ ord x (rationalDerivative (b * v))) :
    ord x g - 1 - ord x R - (max 0 (ord x q - ep - (ord x b - 1) - 1) + 1) / 2 ≤ ord x P := by
  let term := gamma * M * R / g * P
  have termN : term ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
  let d := (max 0 (ord x q - ep - (ord x b - 1) - 1) + 1) / 2
  have d0 : 0 ≤ d := by unfold d; have := le_max_left (0 : ℤ) (ord x q - ep - (ord x b - 1) - 1); omega
  have left : rationalOdd (b * v) = 0 ∨ -d ≤ ord x (rationalOdd (b * v)) :=
    (odd_contact_k1 x (b * v) bD).imp_right (fun h => by linarith only [d0, h])
  have right := (odd_scaled_quotient_k1 x bn qn pOrd).imp_right (by
    have h := half_lower_k1 0 (ord x b + ep - ord x q)
    rw [show -(ord x b + ep - ord x q) = ord x q - ep - (ord x b - 1) - 1 by ring,
      show 2 * (0 : ℤ) + (ord x b + ep - ord x q) = ord x b + ep - ord x q by ring] at h
    exact (by simpa only [zero_sub] using h : -d ≤ (ord x b + ep - ord x q) / 2).trans)
  have sum : term = rationalOdd (b * v) + rationalOdd (b * p / q) := by
    rw [bEq, add_comm (rationalOdd (b * p / q)) term, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hL := general_ord_add_lower x (sum ▸ termN) left right
  rw [min_self, ← sum] at hL
  unfold term at hL
  rw [ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
    ord_div x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
    ord_mul x (mul_ne_zero γn Mn) Rn, ord_mul x γn Mn, γ0, zero_add, me] at hL
  omega

private theorem leading_payer_k1 (x : L) {a p q v g R gamma f Q : G}
    (an : a ≠ 0) (qn : q ≠ 0) (gn : g ≠ 0) (γn : gamma ≠ 0) (fn : f ≠ 0)
    (Rn : R ≠ 0) (Qn : Q ≠ 0) (γ0 : ord x gamma = 0)
    (aEq : rationalOdd (a * v) = rationalOdd (a * p / q) + gamma * a * R / (f * g) * Q)
    (ep : ℤ) (pOrd : p = 0 ∨ ep ≤ ord x p)
    (aD : rationalDerivative (a * v) = 0 ∨ 0 ≤ ord x (rationalDerivative (a * v))) :
    ord x f + ord x g - ord x a - ord x R - (max 0 (ord x q - ep - ord x a) + 1) / 2 ≤ ord x Q := by
  let term := gamma * a * R / (f * g) * Q
  have termN : term ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn)) Qn
  let d := (max 0 (ord x q - ep - ord x a) + 1) / 2
  have d0 : 0 ≤ d := by unfold d; have := le_max_left (0 : ℤ) (ord x q - ep - ord x a); omega
  have left : rationalOdd (a * v) = 0 ∨ -d ≤ ord x (rationalOdd (a * v)) :=
    (odd_contact_k1 x (a * v) aD).imp_right (fun h => by linarith only [d0, h])
  have right := (odd_scaled_quotient_k1 x an qn pOrd).imp_right (by
    have h := half_lower_k1 0 (ord x a + ep - ord x q)
    rw [show -(ord x a + ep - ord x q) = ord x q - ep - ord x a by ring,
      show 2 * (0 : ℤ) + (ord x a + ep - ord x q) = ord x a + ep - ord x q by ring] at h
    exact (by simpa only [zero_sub] using h : -d ≤ (ord x a + ep - ord x q) / 2).trans)
  have sum : term = rationalOdd (a * v) + rationalOdd (a * p / q) := by
    rw [aEq, add_comm (rationalOdd (a * p / q)) term, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hL := general_ord_add_lower x (sum ▸ termN) left right
  rw [min_self, ← sum] at hL
  unfold term at hL
  rw [ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn)) Qn,
    ord_div x (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn),
    ord_mul x (mul_ne_zero γn an) Rn, ord_mul x γn an, ord_mul x fn gn, γ0, zero_add] at hL
  omega

private theorem three_orders_k1 (x : L) {u v w : G} (n : ℤ) (hn : u + v + w ≠ 0)
    (a : u = 0 ∨ n ≤ ord x u) (b : v = 0 ∨ n ≤ ord x v) (c : w = 0 ∨ n ≤ ord x w) :
    n ≤ ord x (u + v + w) := by
  by_cases z : u + v = 0
  · rw [z, zero_add] at hn ⊢; exact c.resolve_left hn
  have h := general_ord_add_lower x z a b
  rw [min_self] at h
  simpa only [min_self] using general_ord_add_lower x hn (Or.inr h) c

private theorem quartic_orders_k1 (x : L) {a b c V H M R T : G}
    (an : a ≠ 0) (bn : b ≠ 0) (Mn : M ≠ 0) (Tn : T ≠ 0)
    (Md : rationalDerivative M ≠ 0) (Md0 : ord x (rationalDerivative M) = 0)
    (norm : H / a = M ^ 3 * R ^ 4 + M ^ 4 * T ^ 4) (line : H = a * V ^ 4 + b * V ^ 2 + c)
    (me : ord x M = 1) (cO : c = 0 ∨ 1 ≤ ord x c)
    (piBound : ℤ) (h1 : ord x a + 2 ≤ piBound)
    (haV : a * V ^ 4 = 0 ∨ ord x a + 3 - piBound ≤ ord x (a * V ^ 4))
    (hbV : b * V ^ 2 = 0 ∨ ord x a + 3 - piBound ≤ ord x (b * V ^ 2)) :
    let W := R ^ 4 + M * T ^ 4
    W ≠ 0 ∧ -piBound ≤ ord x W ∧ -(piBound + 1) ≤ 4 * ord x T := by
  let α := ord x a
  let W := R ^ 4 + M * T ^ 4
  let n := α + 3 - piBound
  obtain ⟨Hn, TH⟩ := general_quartic_T_upper_order x an Mn Tn Md Md0 norm
  rw [me] at TH
  have c' : c = 0 ∨ n ≤ ord x c := cO.imp_right (by intro hc; unfold n α; omega)
  have low := three_orders_k1 x n (line ▸ Hn) haV hbV c'
  rw [← line] at low
  have form : H / a = M ^ 3 * W := by unfold W; rw [norm]; ring
  have Wn : W ≠ 0 := fun z => div_ne_zero Hn an (by rw [form, z, mul_zero])
  have hb := congrArg (ord x) form
  rw [ord_div x Hn an, ord_mul x (pow_ne_zero _ Mn) Wn, ord_pow x Mn, me] at hb
  change ord x H - α = 3 * 1 + ord x W at hb
  refine ⟨Wn, ?_, ?_⟩
  · change -piBound ≤ ord x W; unfold n at low; linarith only [hb, low]
  · change ord x H - α ≤ 3 * 1 + 4 * ord x T + 1 at TH
    unfold n at low; linarith only [TH, low]

/-! ### Part 3: Local Arithmetic Lemmas (`low_k1_6419` for Wall B, `zero_cross_k1_6419` for CrossDirect) -/

private theorem wallB_k1_mpos_arith (a h o g g1 yd zd wp m k loss R T charge ep pb P d2 H y z : ℤ)
    (hH : H = 1 ∨ H = 2 ∨ H = 4)
    (ha : 0 ≤ a) (ho : -1 ≤ o) (hoy : 0 ≤ o + y) (hd2 : -1 ≤ d2) (hP0 : 0 ≤ P) (hq0 : 0 ≤ o + 2 * g)
    (hg : 0 ≤ g) (hg1 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hwp : 0 ≤ wp) (hchg : 0 ≤ charge)
    (hh : -1 ≤ h) (hy : y = if 0 < g then 1 else 0) (hz : z = if 0 < g1 then 1 else 0)
    (hz_zd : 0 < zd → z = 0)
    (hfac : a + h = 2 * o + y) (ho2 : o = 2 * d2 + z) (hP : P = d2 + 2 * wp)
    (hcomp : zd + R = g1 + T) (hchg2 : g1 - H ≤ charge) (hg1_H : 0 < g1 → H ≤ g1)
    (htr : min wp (g1 + yd) ≤ g + zd)
    (hm : 0 < m) (hmcap : m ≤ 2 * (o + 2 * g))
    (hep : ep = (m + 2) / 2)
    (hk : min (2 * ep) (o + 2 * g + ep) - 2 ≤ k)
    (hloss : loss ≤ max 0 (2 * m - (o + 2 * g)) + 2)
    (hpb : pb = (max 0 (o + 2 * g - ep - h - 1) + 1) / 2)
    (hpay : g - 1 - R - pb ≤ P)
    (hpol_lo : min ep (o + 2 * g - m) - 1 ≤ a + 2 * R)
    (hpol_ex : o + 2 * g - m < ep → o + 2 * g - m - 1 - a = 2 * R)
    (hminB : min 1 (min (1 + h - 2 * m) (a + 3 + z + 4 * (R - g1))) ≤ a - 4 * m) :
    2 * loss ≤ 2 * k + P + d2 + charge + 9 := by
  have hep_lo : m + 1 ≤ 2 * ep := by omega
  have hep_hi : 2 * ep ≤ m + 2 := by omega
  have hk1 : m - 1 ≤ k := by
    rcases min_le_iff.mp (show min (2 * ep) (o + 2 * g + ep) ≤ k + 2 by linarith only [hk]) with h1 | h1 <;> omega
  have hpb0 : 0 ≤ pb := by have := le_max_left (0 : ℤ) (o + 2 * g - ep - h - 1); omega
  have hpb_c : 2 * pb ≤ 1 ∨ 2 * pb ≤ o + 2 * g - ep - h := by
    rcases le_total (0 : ℤ) (o + 2 * g - ep - h - 1) with hle | hle
    · right; rw [max_eq_right hle] at hpb; omega
    · left; rw [max_eq_left hle] at hpb; omega
  have hy_c : (g = 0 ∧ y = 0) ∨ (1 ≤ g ∧ y = 1) := by
    by_cases h0 : 0 < g
    · right; rw [if_pos h0] at hy; exact ⟨by omega, hy⟩
    · left; rw [if_neg h0] at hy; exact ⟨by omega, hy⟩
  have hz_c : (g1 = 0 ∧ z = 0) ∨ (H ≤ g1 ∧ z = 1 ∧ zd = 0) := by
    by_cases h0 : 0 < g1
    · right; rw [if_pos h0] at hz
      have hzd0 : zd = 0 := by by_contra hne; have := hz_zd (by omega); omega
      exact ⟨hg1_H h0, hz, hzd0⟩
    · left; rw [if_neg h0] at hz; exact ⟨by omega, hz⟩
  by_cases hlm : 2 * m ≤ o + 2 * g
  · have hloss2 : loss ≤ 2 := by rw [max_eq_left (by omega)] at hloss; omega
    linarith only [hloss2, hk1, hm, hP0, hd2, hchg]
  have hloss' : loss ≤ 2 * m - (o + 2 * g) + 2 := by rw [max_eq_right (by omega)] at hloss; omega
  have htr_c : wp ≤ g + zd ∨ g1 + yd ≤ g + zd := min_le_iff.mp htr
  rcases min_le_iff.mp hminB with hm1 | hm23
  · clear hep hpb hy hz hz_zd hg1_H hcomp hloss htr hminB hk hpol_lo hpol_ex hpb_c htr_c hz_c hH
    rcases hy_c with ⟨rfl, rfl⟩ | ⟨hg1p, rfl⟩ <;> omega
  rcases min_le_iff.mp hm23 with hm2 | hm3
  · clear hep hpb hy hz hz_zd hg1_H hcomp hloss htr hminB hk hpol_lo hpol_ex hpb_c htr_c hz_c hH
    rcases hy_c with ⟨rfl, rfl⟩ | ⟨hg1p, rfl⟩ <;> omega
  have hHle : H ≤ 4 := by rcases hH with rfl | rfl | rfl <;> omega
  have hHge : 1 ≤ H := by rcases hH with rfl | rfl | rfl <;> omega
  clear hep hpb hy hz hz_zd hg1_H hcomp hloss htr hminB hk hH
  by_cases h1 : o + 2 * g - m < ep
  · have hR := hpol_ex h1; clear hpol_lo hpol_ex
    rcases hpb_c with hpb1 | hpb1 <;> rcases htr_c with htr1 | htr1 <;>
      rcases hy_c with ⟨rfl, rfl⟩ | ⟨hg1p, rfl⟩ <;> rcases hz_c with ⟨rfl, rfl⟩ | ⟨hg1H, rfl, rfl⟩ <;> omega
  · have hle : ep ≤ o + 2 * g - m := le_of_not_gt h1
    rw [min_eq_left hle] at hpol_lo; clear hpol_ex
    rcases hpb_c with hpb1 | hpb1 <;> rcases htr_c with htr1 | htr1 <;>
      rcases hy_c with ⟨rfl, rfl⟩ | ⟨hg1p, rfl⟩ <;> rcases hz_c with ⟨rfl, rfl⟩ | ⟨hg1H, rfl, rfl⟩ <;> omega

private theorem cross_k1_mpos_arith (a h o g zd m k loss R T zVal ep pa d2 Q piB y : ℤ)
    (ha : 0 ≤ a) (ho : -1 ≤ o) (hoy : 0 ≤ o + y) (hd2 : -1 ≤ d2) (hq0 : 0 ≤ o + 2 * g)
    (hg : 0 ≤ g) (hzd : 0 ≤ zd) (hZ0 : 0 ≤ zVal)
    (hh : -1 ≤ h) (hy : y = if 0 < g then 1 else 0)
    (hfac : a + h = 2 * o + y) (ho2 : o = 2 * d2 + y) (hQ : Q = d2 + 2 * g)
    (hm : 0 < m) (hmcap : m ≤ 2 * (o + 2 * g))
    (hep : ep = (m + 2) / 2)
    (hk : min (2 * ep) (o + 2 * g + ep) - 2 ≤ k)
    (hloss : loss ≤ max 0 (2 * m - (o + 2 * g)) + 2)
    (hpa : pa = (max 0 (o + 2 * g - ep - a) + 1) / 2)
    (hlead : o + g - a - R - pa ≤ Q)
    (hpol_lo : min ep (o + 2 * g - m) - 1 ≤ a + 2 * R)
    (hpol_ex : o + 2 * g - m < ep → o + 2 * g - m - 1 - a = 2 * R)
    (hpiB : piB = max (a + 2) (max (4 * m + 3) (2 * m + a + 2 - h)))
    (hT : -(piB + 1) ≤ 4 * T)
    (hZ : 0 < zVal → zVal ≤ max (-(zd + R)) (-(g + T)) ∧ 4 * zVal ≤ max (piB - 4 * zd) (-y - 4 * T)) :
    3 * loss + 18 * zVal ≤ 18 * k + 4 * a + 6 * d2 + 56 := by
  have hep_lo : m + 1 ≤ 2 * ep := by omega
  have hep_hi : 2 * ep ≤ m + 2 := by omega
  have hk1 : m - 1 ≤ k := by
    rcases min_le_iff.mp (show min (2 * ep) (o + 2 * g + ep) ≤ k + 2 by linarith only [hk]) with h1 | h1 <;> omega
  by_cases hZp : 0 < zVal
  · obtain ⟨hZ1, hZ2⟩ := hZ hZp; clear hZ
    have hpa0 : 0 ≤ pa := by have := le_max_left (0 : ℤ) (o + 2 * g - ep - a); omega
    have hpa_c : 2 * pa ≤ 1 ∨ 2 * pa ≤ o + 2 * g - ep - a + 1 := by
      rcases le_total (0 : ℤ) (o + 2 * g - ep - a) with hle | hle
      · right; rw [max_eq_right hle] at hpa; omega
      · left; rw [max_eq_left hle] at hpa; omega
    have hy_c : (g = 0 ∧ y = 0) ∨ (1 ≤ g ∧ y = 1) := by
      by_cases h0 : 0 < g
      · right; rw [if_pos h0] at hy; exact ⟨by omega, hy⟩
      · left; rw [if_neg h0] at hy; exact ⟨by omega, hy⟩
    have hloss_c : loss ≤ 2 ∨ loss ≤ 2 * m - (o + 2 * g) + 2 := by
      rcases le_total (0 : ℤ) (2 * m - (o + 2 * g)) with hle | hle
      · right; rw [max_eq_right hle] at hloss; omega
      · left; rw [max_eq_left hle] at hloss; omega
    have hZ1_c : zVal ≤ -(zd + R) ∨ zVal ≤ -(g + T) := le_max_iff.mp hZ1
    have hZ2_c : 4 * zVal ≤ piB - 4 * zd ∨ 4 * zVal ≤ -y - 4 * T := le_max_iff.mp hZ2
    have hpiB_c : piB = a + 2 ∨ piB = 4 * m + 3 ∨ piB = 2 * m + a + 2 - h := by
      rcases max_choice (a + 2) (max (4 * m + 3) (2 * m + a + 2 - h)) with h1 | h1
      · left; rw [hpiB, h1]
      · right; rcases max_choice (4 * m + 3) (2 * m + a + 2 - h) with h2 | h2
        · left; rw [hpiB, h1, h2]
        · right; rw [hpiB, h1, h2]
    clear hep hpa hy hloss hZ1 hZ2 hpiB hk
    by_cases h1 : o + 2 * g - m < ep
    · have hR := hpol_ex h1; clear hpol_lo hpol_ex
      rcases hpiB_c with rfl | rfl | rfl <;> rcases hZ1_c with hz1 | hz1 <;> rcases hZ2_c with hz2 | hz2 <;>
        rcases hloss_c with hl | hl <;> rcases hy_c with ⟨rfl, rfl⟩ | ⟨hg1p, rfl⟩ <;> omega
    · have hle : ep ≤ o + 2 * g - m := le_of_not_gt h1
      rw [min_eq_left hle] at hpol_lo; clear hpol_ex
      rcases hpiB_c with rfl | rfl | rfl <;> rcases hZ1_c with hz1 | hz1 <;> rcases hZ2_c with hz2 | hz2 <;>
        rcases hloss_c with hl | hl <;> rcases hy_c with ⟨rfl, rfl⟩ | ⟨hg1p, rfl⟩ <;> omega
  · have hZeq : zVal = 0 := by omega
    have hloss_hi : loss ≤ 2 * m + 2 := by
      rcases le_total (0 : ℤ) (2 * m - (o + 2 * g)) with hle | hle
      · rw [max_eq_right hle] at hloss; omega
      · rw [max_eq_left hle] at hloss; omega
    linarith only [hZeq, hloss_hi, hk1, ha, hd2, hm]

private theorem cross_k1_m0_arith (a h o g zd k loss R T zVal ep pa d2 Q piB y : ℤ)
    (ha : 0 ≤ a) (ho : -1 ≤ o) (hoy : 0 ≤ o + y) (hd2 : -1 ≤ d2) (hq0 : 0 ≤ o + 2 * g)
    (hg : 0 ≤ g) (hzd : 0 ≤ zd) (hZ0 : 0 ≤ zVal)
    (hh : -1 ≤ h) (hy : y = if 0 < g then 1 else 0)
    (hfac : a + h = 2 * o + y) (ho2 : o = 2 * d2 + y) (hQ : Q = d2 + 2 * g)
    (hloss : loss ≤ 2)
    (hpa : pa = (max 0 (o + 2 * g - ep - a) + 1) / 2)
    (hlead : o + g - a - R - pa ≤ Q)
    (hpol_lo : -1 ≤ a + 2 * R)
    (hT : -(piB + 1) ≤ 4 * T)
    (hZ : 0 < zVal → zVal ≤ max (-(zd + R)) (-(g + T)) ∧ 4 * zVal ≤ max (piB - 4 * zd) (-y - 4 * T))
    (hcase : (ep = 1 ∧ -1 ≤ k ∧ piB = max (a + 2) (max 3 (a + 2 - h))) ∨
             (ep = 0 ∧ -2 ≤ k ∧ piB = a + 2)) :
    3 * loss + 18 * zVal ≤ 18 * k + 4 * a + 6 * d2 + 56 := by
  by_cases hZp : 0 < zVal
  · obtain ⟨hZ1, hZ2⟩ := hZ hZp; clear hZ
    have hpa0 : 0 ≤ pa := by have := le_max_left (0 : ℤ) (o + 2 * g - ep - a); omega
    have hpa_c : 2 * pa ≤ 1 ∨ 2 * pa ≤ o + 2 * g - ep - a + 1 := by
      rcases le_total (0 : ℤ) (o + 2 * g - ep - a) with hle | hle
      · right; rw [max_eq_right hle] at hpa; omega
      · left; rw [max_eq_left hle] at hpa; omega
    have hy_c : (g = 0 ∧ y = 0) ∨ (1 ≤ g ∧ y = 1) := by
      by_cases h0 : 0 < g
      · right; rw [if_pos h0] at hy; exact ⟨by omega, hy⟩
      · left; rw [if_neg h0] at hy; exact ⟨by omega, hy⟩
    have hZ1_c : zVal ≤ -(zd + R) ∨ zVal ≤ -(g + T) := le_max_iff.mp hZ1
    have hZ2_c : 4 * zVal ≤ piB - 4 * zd ∨ 4 * zVal ≤ -y - 4 * T := le_max_iff.mp hZ2
    clear hpa hy hZ1 hZ2
    rcases hcase with ⟨rfl, hk, hpi⟩ | ⟨rfl, hk, rfl⟩
    · have hpiB_c : piB = a + 2 ∨ piB = 3 ∨ piB = a + 2 - h := by
        rcases max_choice (a + 2) (max 3 (a + 2 - h)) with h1 | h1
        · left; rw [hpi, h1]
        · right; rcases max_choice 3 (a + 2 - h) with h2 | h2
          · left; rw [hpi, h1, h2]
          · right; rw [hpi, h1, h2]
      clear hpi
      rcases hpiB_c with rfl | rfl | rfl <;> rcases hZ1_c with hz1 | hz1 <;> rcases hZ2_c with hz2 | hz2 <;>
        rcases hy_c with ⟨rfl, rfl⟩ | ⟨hg1p, rfl⟩ <;> omega
    · rcases hZ1_c with hz1 | hz1 <;> rcases hZ2_c with hz2 | hz2 <;>
        rcases hy_c with ⟨rfl, rfl⟩ | ⟨hg1p, rfl⟩ <;> omega
  · have hZeq : zVal = 0 := by omega
    rcases hcase with ⟨_, hk, _⟩ | ⟨_, hk, _⟩ <;> linarith only [hZeq, hloss, hk, ha, hd2]

/-! ### Part 4: Per-Place and Global `k = 1` Upgrades for Wall B and CrossDirect -/

private theorem node_source_order_k1 (x : L) (γ : K) (γn : γ ≠ 0) (d source G₀ : K[X])
    (sep : source.Separable) (Gn : G₀ ≠ 0)
    (loc : Ndom * d ^ 4 = (C γ) ^ 4 * source + G₀ ^ 4) (node : ord x (ext (planeMap Ndom)) = 1) :
    ord x (ext (planeMap source)) = (if 0 < ord x (ext (planeMap G₀)) then 1 else 0) := by
  let μ := jK γ
  let yy := (source.map jK).eval x
  let gg := (G₀.map jK).eval x
  have μn : μ ≠ 0 := (_root_.map_ne_zero jK).mpr γn
  have Mp : (Ndom.map jK).rootMultiplicity x = 1 := by
    rw [extended_polynomial_order] at node; exact_mod_cast node
  have mzero : (Ndom.map jK).eval x = 0 :=
    (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn_k1)).mp (by omega)
  have h := congrArg (fun p : K[X] => (p.map jK).eval x) loc
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    eval_mul, eval_add, eval_pow, eval_C, mzero, zero_mul] at h
  change 0 = μ ^ 4 * yy + gg ^ 4 at h
  have Yhi := rootMultiplicity_le_one_of_separable (sep.map (f := jK)) x
  have YN := (sep.map (f := jK)).ne_zero
  have Gmap := (Polynomial.map_ne_zero_iff (jK).injective).mpr Gn
  rw [extended_polynomial_order, extended_polynomial_order]
  by_cases z : gg = 0
  · have yp : yy = 0 := (mul_eq_zero.mp (by simpa only [z, zero_pow (by decide : (4 : ℕ) ≠ 0), add_zero] using h.symm)).resolve_left
      (pow_ne_zero _ μn)
    have yval := (rootMultiplicity_pos YN).mpr yp
    have gval := (rootMultiplicity_pos Gmap).mpr z
    rw [if_pos (by exact_mod_cast gval)]; omega
  · have yp : yy ≠ 0 := fun e => pow_ne_zero 4 z (by rw [e, mul_zero, zero_add] at h; exact h.symm)
    rw [rootMultiplicity_eq_zero yp, rootMultiplicity_eq_zero z, Nat.cast_zero, if_neg (by decide)]

private theorem slope_eval_shifted_k1 {D : KerD45Data} (s : KerD45Syzygy D) (y : K) :
    let v := planeValue s + planeMap (C y)
    (D.f1.map planeMap).eval (planeValue s) = planeMap (D.gj 2) * v ^ 4 +
      planeMap (D.gj 1) * v ^ 2 + planeMap (D.f1.eval (C y)) := by
  rw [(mapped_native_contact_forms s).1, native_quartic_at_scalar]
  simp only [quartic, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
  exact (quartic_translate_unchanged _ _ _ _ _).symm

private theorem coprime_orders_k1 (x : L) (p q : K[X]) (pn : p ≠ 0) (qn : q ≠ 0)
    (h : IsCoprime p q) : ord x (ext (planeMap p)) = 0 ∨ ord x (ext (planeMap q)) = 0 := by
  rw [extended_polynomial_order, extended_polynomial_order]
  by_contra! bad
  have pm := (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
  have qm := (Polynomial.map_ne_zero_iff (jK).injective).mpr qn
  have pr : (p.map jK).eval x = 0 := (rootMultiplicity_pos pm).mp (by omega)
  have qr : (q.map jK).eval x = 0 := (rootMultiplicity_pos qm).mp (by omega)
  obtain ⟨u, v, e⟩ := h
  have eq := congrArg (fun z : K[X] => (z.map jK).eval x) e
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, eval_add,
    eval_mul, eval_one, pr, qr, mul_zero, add_zero] at eq
  exact zero_ne_one eq

private theorem source_coprime_den_k1 {F : Type*} [Field F] (c n d : F[X])
    (cop : IsCoprime n d) : IsCoprime (alphaY c n d) d := by
  obtain ⟨u, v, h⟩ : IsCoprime (n ^ 4) d := cop.pow_left
  refine ⟨u, v - u * d ^ 3 * (Polynomial.X + c ^ 2 * Polynomial.X ^ 2), ?_⟩
  unfold alphaY; linear_combination h

private theorem left_of_three_terms_k1 (x : L) {a b c v : G}
    (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0)
    (eq : v = a + b + c) (n : ℤ) (vv : v = 0 ∨ n ≤ ord x v) :
    min n (min (ord x b) (ord x c)) ≤ ord x a := by
  have same : a = v + (b + c) := by
    rw [eq]; linear_combination -(b + c) * CharTwo.two_eq_zero (R := G)
  have nz : v + (b + c) ≠ 0 := fun z => an (same.trans z)
  have tot := general_ord_add_lower x nz vv
    (show b + c = 0 ∨ min (ord x b) (ord x c) ≤ ord x (b + c) from by
      by_cases h : b + c = 0
      · exact Or.inl h
      · exact Or.inr (min_le_ord_add x bn cn h))
  rwa [← same] at tot

/-- At a `D.k j = 1` site, extracts the shifted-plane orders (`y = D.y j`, `m ≥ 0`, `ep`)
with the upgraded `k = 1` determinant, `P`, and `cY` contacts. -/
private theorem k1_shifted_plane_orders {D : KerD45Data} (s : KerD45Syzygy D)
    (p0 : s.P0 ≠ 0) (p q r : K[X]) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (j : I) (hk1 : D.k j = 1) (x : L) (ix : x = jK (BinaryIRSProfile.domain j)) :
    let y := D.y j
    let V := ext (planeValue s + planeMap (C y))
    let P := ext (planeMap (p + q * C y))
    let Q := ext (planeMap q)
    let a := ext (planeMap (D.gj 2))
    let b := ext (planeMap (D.gj 1))
    let M := ext (planeMap Ndom)
    let k := ext (nativeDeterminantValue p q r)
    let U := ext (nativeShiftedQuotient s q r)
    let F := ext (planeMap (D.f1.eval (C y)))
    ∃ m : ℤ,
      ord x M = 1 ∧ 0 ≤ m ∧ m ≤ 2 * ord x Q ∧
      -ord x U ≤ max 0 (2 * m - ord x Q) + 2 ∧
      (V = 0 ∨ -m ≤ ord x V) ∧
      (0 < m → V ≠ 0 ∧ ord x V = -m) ∧
      (rationalDerivative (a * V) = 0 ∨ 0 ≤ ord x (rationalDerivative (a * V))) ∧
      (rationalDerivative (b * V) = 0 ∨ 0 ≤ ord x (rationalDerivative (b * V))) ∧
      (F = 0 ∨ 1 ≤ ord x F) ∧
      ((0 < m ∧ (P = 0 ∨ (m + 2) / 2 ≤ ord x P) ∧ min (2 * ((m + 2) / 2)) (ord x Q + (m + 2) / 2) - 2 ≤ ord x k) ∨
       (m = 0 ∧ V ≠ 0 ∧ ord x V = 0 ∧ (P = 0 ∨ 1 ≤ ord x P) ∧ -1 ≤ ord x k) ∨
       (m = 0 ∧ (V = 0 ∨ 1 ≤ ord x V) ∧ (P = 0 ∨ 0 ≤ ord x P) ∧ -2 ≤ ord x k)) := by
  let y := D.y j
  let Y₀ := ext (planeMap (C y))
  let v := ext (planeValue s)
  let V := ext (planeValue s + planeMap (C y))
  let P₀ := ext (planeMap p)
  let Q := ext (planeMap q)
  let B₀ := ext (planeMap r)
  let P := ext (planeMap (p + q * C y))
  let R := ext (planeMap (r + q * (C y) ^ 2))
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let M := ext (planeMap Ndom)
  let k := ext (nativeDeterminantValue p q r)
  let U := ext (nativeShiftedQuotient s q r)
  let F := ext (planeMap (D.f1.eval (C y)))
  have mN : M ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ Mn_k1)
  have qN : Q ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ qn)
  have kN : k ≠ 0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  have uN : U ≠ 0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
  have me : ord x M = 1 := square_polar_order_locator x ⟨j, ix⟩
  have reg (u : K[X]) : 0 ≤ ord x (ext (planeMap u)) := by rw [extended_polynomial_order]; positivity
  have det : M ^ 2 * k = P₀ ^ 2 + Q * B₀ := by
    have h : (planeMap Ndom) ^ 2 * nativeDeterminantValue p q r = (planeMap p) ^ 2 + planeMap q * planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom) ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ (nz_k1 _ Mn_k1))]
    simpa only [M, k, P₀, Q, B₀, map_mul, map_pow, map_add] using congrArg ext h
  have quo : M ^ 2 * U = B₀ + Q * v ^ 2 := by
    have h : (planeMap Ndom) ^ 2 * nativeShiftedQuotient s q r = planeMap r + planeMap q * (planeValue s) ^ 2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom) ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ (nz_k1 _ Mn_k1))]
    simpa only [M, U, B₀, Q, v, map_mul, map_pow, map_add] using congrArg ext h
  have ve : V = v + Y₀ := by simp only [V, v, Y₀, map_add]
  have pe : P = P₀ + Q * Y₀ := by simp only [P, P₀, Q, Y₀, map_add, map_mul]
  have re : R = B₀ + Q * Y₀ ^ 2 := by simp only [R, B₀, Q, Y₀, map_add, map_mul, map_pow]
  obtain ⟨_, a₂, a₃⟩ := translated_sums Q P₀ B₀ v Y₀
  have det' : M ^ 2 * k = P ^ 2 + Q * R := by rw [pe, re, a₂]; exact det
  have quo' : M ^ 2 * U = R + Q * V ^ 2 := by rw [re, ve, a₃]; exact quo
  obtain ⟨hc, had, hbd, hwr⟩ := native_order_one_shifted_contacts s p0 j hk1 p q r p2 q2 r2
  have ad' : rationalDerivative (a * V) = 0 ∨ 0 ≤ ord x (rationalDerivative (a * V)) := by
    dsimp only [a, V]; rw [← map_mul, rationalDerivative_extend, ix]
    exact extended_order_at_least _ _ 0 had
  have bd' : rationalDerivative (b * V) = 0 ∨ 0 ≤ ord x (rationalDerivative (b * V)) := by
    dsimp only [b, V]; rw [← map_mul, rationalDerivative_extend, ix]
    exact extended_order_at_least _ _ 0 hbd
  have f1 : F = 0 ∨ 1 ≤ ord x F := by
    rcases hc with cz | c1
    · exact Or.inl (by dsimp only [F]; rw [cz, map_zero, map_zero])
    · right; dsimp only [F]; rw [ix, extended_polynomial_order, ← eq_rootMultiplicity_map (jK).injective]
      exact c1
  let m : ℤ := if V = 0 then 0 else max 0 (-ord x V)
  have m0 : 0 ≤ m := by dsimp only [m]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  have vO : V = 0 ∨ -m ≤ ord x V := by
    by_cases vz : V = 0
    · exact Or.inl vz
    · right; dsimp only [m]; rw [if_neg vz]; have := le_max_right (0 : ℤ) (-ord x V); omega
  have pos : 0 < m → V ≠ 0 ∧ ord x V = -m := by
    intro hm
    have vz : V ≠ 0 := fun z => by dsimp only [m] at hm; rw [if_pos z] at hm; omega
    refine ⟨vz, ?_⟩
    dsimp only [m] at hm ⊢; rw [if_neg vz] at hm ⊢
    have hneg : 0 < -ord x V := by omega
    rw [max_eq_right hneg.le]; ring
  have mθ : m ≤ 2 * ord x Q := by
    by_cases hm : 0 < m
    · obtain ⟨vn, vo⟩ := pos hm
      have Qv : 0 ≤ ord x (Q ^ 2 * v) := polynomial_product_regular s 2 1 q q2 x
      have QY : Q ^ 2 * Y₀ = 0 ∨ 0 ≤ ord x (Q ^ 2 * Y₀) := by
        by_cases yz : Y₀ = 0
        · exact Or.inl (by rw [yz, mul_zero])
        · right; rw [ord_mul x (pow_ne_zero 2 qN) yz, ord_pow x qN]
          have hq0 : 0 ≤ ord x Q := reg q
          have hy0 : 0 ≤ ord x Y₀ := reg (C y)
          omega
      have QV_eq : Q ^ 2 * V = Q ^ 2 * v + Q ^ 2 * Y₀ := by rw [ve]; ring
      have QVn : Q ^ 2 * V ≠ 0 := mul_ne_zero (pow_ne_zero 2 qN) vn
      have QVo : 0 ≤ ord x (Q ^ 2 * V) := by
        have h := general_ord_add_lower x (QV_eq ▸ QVn) (Or.inr Qv) QY
        rwa [min_self, ← QV_eq] at h
      rw [ord_mul x (pow_ne_zero 2 qN) vn, ord_pow x qN, vo] at QVo; omega
    · have hq0 : 0 ≤ ord x Q := reg q; omega
  have uC : -ord x U ≤ max 0 (2 * m - ord x Q) + 2 := by
    have rR : R = 0 ∨ 0 ≤ ord x R := Or.inr (reg _)
    have qV : Q * V ^ 2 = 0 ∨ ord x Q - 2 * m ≤ ord x (Q * V ^ 2) := by
      by_cases vz : V = 0
      · exact Or.inl (by rw [vz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
      · right; rw [ord_mul x qN (pow_ne_zero 2 vz), ord_pow x vz]
        have hv := vO.resolve_left vz; omega
    have low := general_ord_add_lower x (quo' ▸ mul_ne_zero (pow_ne_zero 2 mN) uN) rR qV
    rw [← quo', ord_mul x (pow_ne_zero 2 mN) uN, ord_pow x mN, me] at low
    omega
  have det_of (ep : ℤ) (hP : P = 0 ∨ ep ≤ ord x P) (hR : R = 0 ∨ ep ≤ ord x R) :
      min (2 * ep) (ord x Q + ep) - 2 ≤ ord x k := by
    have p2o : P ^ 2 = 0 ∨ 2 * ep ≤ ord x (P ^ 2) := by
      rcases hP with pz | hp
      · exact Or.inl (by rw [pz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
      · by_cases pz : P = 0
        · exact Or.inl (by rw [pz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
        · right; rw [ord_pow x pz]; omega
    have qro : Q * R = 0 ∨ ord x Q + ep ≤ ord x (Q * R) := by
      rcases hR with rz | hr
      · exact Or.inl (by rw [rz, mul_zero])
      · by_cases rz : R = 0
        · exact Or.inl (by rw [rz, mul_zero])
        · right; rw [ord_mul x qN rz]; omega
    have low := general_ord_add_lower x (det' ▸ mul_ne_zero (pow_ne_zero 2 mN) kN) p2o qro
    rw [← det', ord_mul x (pow_ne_zero 2 mN) kN, ord_pow x mN, me] at low
    omega
  refine ⟨m, me, m0, mθ, uC, vO, pos, ad', bd', f1, ?_⟩
  by_cases hm : 0 < m
  · left
    obtain ⟨vn, vo⟩ := pos hm
    have vK_ne : planeValue s + planeMap (C y) ≠ 0 := fun z => vn (by dsimp only [V]; rw [z, map_zero])
    obtain ⟨pC, rC⟩ := hwr vK_ne
    have hP : P = 0 ∨ (m + 2) / 2 ≤ ord x P := by
      rcases pC with pz | hp
      · exact Or.inl (by dsimp only [P]; rw [pz, map_zero])
      · by_cases pzn : planeMap (p + q * C y) = 0
        · exact Or.inl (by dsimp only [P]; rw [pzn, map_zero])
        · right
          have hp' : 1 ≤ 2 * ord x P + ord x V := by
            dsimp only [P, V]
            rw [ix, ord_extend jK _ _ pzn, ord_extend jK _ _ vK_ne]; exact hp
          omega
    have hR : R = 0 ∨ (m + 2) / 2 ≤ ord x R := by
      rcases rC with rz | hr
      · exact Or.inl (by dsimp only [R]; rw [rz, map_zero])
      · by_cases rzn : planeMap (r + q * C y ^ 2) = 0
        · exact Or.inl (by dsimp only [R]; rw [rzn, map_zero])
        · right
          have hr' : 1 ≤ 2 * ord x R + ord x V := by
            dsimp only [R, V]
            rw [ix, ord_extend jK _ _ rzn, ord_extend jK _ _ vK_ne]; exact hr
          omega
    exact ⟨hm, hP, det_of ((m + 2) / 2) hP hR⟩
  · have hm0 : m = 0 := by omega
    by_cases hV0 : V ≠ 0 ∧ ord x V = 0
    · right; left
      have vK_ne : planeValue s + planeMap (C y) ≠ 0 := fun z => hV0.1 (by dsimp only [V]; rw [z, map_zero])
      obtain ⟨pC, rC⟩ := hwr vK_ne
      have hP : P = 0 ∨ 1 ≤ ord x P := by
        rcases pC with pz | hp
        · exact Or.inl (by dsimp only [P]; rw [pz, map_zero])
        · by_cases pzn : planeMap (p + q * C y) = 0
          · exact Or.inl (by dsimp only [P]; rw [pzn, map_zero])
          · right
            have hp' : 1 ≤ 2 * ord x P + ord x V := by
              dsimp only [P, V]
              rw [ix, ord_extend jK _ _ pzn, ord_extend jK _ _ vK_ne]; exact hp
            omega
      have hR : R = 0 ∨ 1 ≤ ord x R := by
        rcases rC with rz | hr
        · exact Or.inl (by dsimp only [R]; rw [rz, map_zero])
        · by_cases rzn : planeMap (r + q * C y ^ 2) = 0
          · exact Or.inl (by dsimp only [R]; rw [rzn, map_zero])
          · right
            have hr' : 1 ≤ 2 * ord x R + ord x V := by
              dsimp only [R, V]
              rw [ix, ord_extend jK _ _ rzn, ord_extend jK _ _ vK_ne]; exact hr
            omega
      have hk := det_of 1 hP hR
      have hq0 : 0 ≤ ord x Q := reg q
      exact ⟨hm0, hV0.1, hV0.2, hP, by change -1 ≤ ord x k; omega⟩
    · right; right
      have hVpos : V = 0 ∨ 1 ≤ ord x V := by
        rcases vO with vz | hvo
        · exact Or.inl vz
        · by_cases vz : V = 0
          · exact Or.inl vz
          · right
            have hne0 : ord x V ≠ 0 := fun h => hV0 ⟨vz, h⟩
            omega
      have hk := det_of 0 (Or.inr (reg _)) (Or.inr (reg _))
      have hq0 : 0 ≤ ord x Q := reg q
      exact ⟨hm0, hVpos, Or.inr (reg _), by change -2 ≤ ord x k; omega⟩

/-- Upgraded per-place Wall B bound: saves `2` at every `D.k j = 1` site (`+8` vs `+10`). -/
theorem native_alpha_small_power_place_6419 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (Φzero : A.secondPhi B = 0)
    (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (J : K[X]) (Jn : J ≠ 0) (H : ℕ) (Hcase : H = 1 ∨ H = 2 ∨ H = 4)
    (power : A.secondG B = J ^ H) (x : L) :
    let nr := ord x (ext (planeMap J))
    2 * max 0 (-ord x (ext (nativeShiftedQuotient s q r))) ≤
      2 * ord x (ext (nativeDeterminantValue p q r)) + ord x (ext A.P) + ord x (ext B.next) +
        (H : ℤ) * (nr - nr % 2) + 10 * squarePolarAllowance D x - 1 * k1Credit D x - 8 * alphaThreeCredit D x := by
  by_cases h1 : x ∈ k1Sites D
  · obtain ⟨j, hj, ix⟩ := Finset.mem_map.mp h1
    have hk1 : D.k j = 1 := (Finset.mem_filter.mp hj).2
    have hO1 : k1Credit D x = 1 := if_pos h1
    have hi1 : squarePolarAllowance D x = 1 := by
      have hle := k1Credit_le_allowance D x
      unfold squarePolarAllowance at hle ⊢
      split_ifs at hle ⊢ <;> omega
    have hc0 : alphaThreeCredit D x = 0 := by
      have h3 := alphaThreeCredit_at D j x ix.symm
      rw [h3, if_neg (by omega)]
    rw [hO1, hi1, hc0]
    -- Set up the exact local quantities at x = jK (domain j)
    let a := ext (planeMap (D.gj 2))
    let b := ext (planeMap (D.gj 1))
    let Q₀ := ext (planeMap q)
    let M := ext (planeMap Ndom)
    let vH := ext ((D.f1.map planeMap).eval (planeValue s))
    let g := ext (planeMap A.G)
    let G₁ := ext (planeMap (A.secondG B))
    let yf := ext (planeMap A.Y)
    let Y₁ := ext (planeMap (alphaY (C A.eta) B.num B.den))
    let f₁ := ext A.layer.next
    let f₂ := ext B.next
    let γ := ext (planeMap (C A.gamma))
    let R₀ := ext R
    let T₀ := ext T
    let W := R₀ ^ 4 + M * T₀ ^ 4
    let zd := ext (planeMap B.den)
    have aN : a ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ D.g2_ne_zero)
    have bN : b ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ bn)
    have MN : M ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ Mn_k1)
    have Q₀n : Q₀ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ qn)
    have fN : f₁ ≠ 0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
    have f₂n : f₂ ≠ 0 := (_root_.map_ne_zero ext).mpr B.next_ne
    have γN : γ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ (C_ne_zero.mpr A.gamma_ne))
    have γ0 : ord x γ = 0 := extended_constant_order x _
    have Rne : R₀ ≠ 0 := (_root_.map_ne_zero ext).mpr Rn
    have Tne : T₀ ≠ 0 := (_root_.map_ne_zero ext).mpr Tn
    have zdN : zd ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ B.den_ne)
    have g₁n := (A.second_G_degree B bn width).1
    have G₁n : G₁ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ g₁n)
    have yp : A.Y.Separable := alphaY_separable (c := C A.eta) A.layer.coprime
    have y1p : (alphaY (C A.eta) B.num B.den).Separable := alphaY_separable (c := C A.eta) B.coprime
    have yn : yf ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ yp.ne_zero)
    have y1n : Y₁ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ y1p.ne_zero)
    have qR : Q₀ = f₁ * g ^ 2 := by
      have h : planeMap q = A.layer.next * (planeMap A.G) ^ 2 := A.layer.wronskian
      simpa only [Q₀, f₁, g, map_mul, map_pow] using congrArg ext h
    have gn : g ≠ 0 := fun z => Q₀n (by rw [qR, z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
    have qOrd := congrArg (ord x) qR
    rw [ord_mul x fN (pow_ne_zero _ gn), ord_pow x gn] at qOrd
    change ord x Q₀ = ord x f₁ + 2 * ord x g at qOrd
    have f₂R : f₁ = f₂ ^ 2 * Y₁ := by
      have h := B.factor; simpa only [f₁, f₂, Y₁, map_mul, map_pow] using congrArg ext h
    have f₂Ord := congrArg (ord x) f₂R
    rw [ord_mul x (pow_ne_zero _ f₂n) y1n, ord_pow x f₂n] at f₂Ord
    change ord x f₁ = 2 * ord x f₂ + ord x Y₁ at f₂Ord
    have z0 (p : K[X]) : 0 ≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
    have Pn : A.P ≠ 0 := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 norm)
    let WP := ext (planeMap (A.cross B))
    have WPn : WP ≠ 0 := by
      have pEq : ext A.P = f₂ * WP ^ 2 := by simpa only [f₂, WP, map_mul, map_pow] using congrArg ext (A.cross_eq B)
      intro zero; exact ((_root_.map_ne_zero ext).mpr Pn) (by rw [pEq, zero, zero_pow (by decide), mul_zero])
    have wOrder : ord x (ext A.P) = ord x f₂ + 2 * ord x WP := by
      have e : ext A.P = f₂ * WP ^ 2 := by simpa only [f₂, WP, map_mul, map_pow] using congrArg ext (A.cross_eq B)
      rw [e, ord_mul x f₂n (pow_ne_zero _ WPn), ord_pow x WPn]; rfl
    have fo0 : -1 ≤ ord x f₁ := by
      have h := (A.factor_orders bn x).1; rw [hi1] at h; exact h
    have hoy : 0 ≤ ord x f₁ + ord x yf := by
      have h := (A.factor_orders bn x).2
      rw [map_mul, ord_mul x fN yn] at h; exact h
    have hP0 : 0 ≤ ord x (ext A.P) := A.cross_order_nonnegative bn x Pn
    have y1hi : ord x Y₁ = 0 ∨ ord x Y₁ = 1 := by
      rw [extended_polynomial_order]; have := rootMultiplicity_le_one_of_separable (y1p.map (f := jK)) x; omega
    have fd2 : -1 ≤ ord x f₂ := by omega
    have hwp0 : 0 ≤ ord x WP := z0 _
    have hnr0 : 0 ≤ ord x (ext (planeMap J)) := z0 _
    have hchg0 : 0 ≤ (H : ℤ) * (ord x (ext (planeMap J)) - ord x (ext (planeMap J)) % 2) := by
      have : 0 ≤ ord x (ext (planeMap J)) - ord x (ext (planeMap J)) % 2 := by omega
      exact mul_nonneg (Nat.cast_nonneg H) this
    obtain ⟨m, me, m0, mθ, uC, vO, positive, aD, bD, cO, hreg⟩ :=
      k1_shifted_plane_orders s p0 p q r qn p2 q2 r2 j hk1 x ix.symm
    have ul : max 0 (-ord x (ext (nativeShiftedQuotient s q r))) ≤ max 0 (2 * m - ord x Q₀) + 2 :=
      max_le (by have := le_max_left (0 : ℤ) (2 * m - ord x Q₀); omega) uC
    rcases hreg with ⟨hm, hP, hk⟩ | ⟨hm0, _, _, _, hk⟩ | ⟨hm0, _, _, hk⟩
    · -- m > 0: invoke wallB_k1_mpos_arith!
      have ab : a * b = M * (f₁ ^ 2 * yf) := by
        have aa : planeMap (D.gj 2) * planeMap (D.gj 1) = planeMap Ndom * nativeBetaCoefficient D := by
          unfold nativeBetaCoefficient
          rw [mul_comm (planeMap Ndom), div_mul_cancel₀ _ (nz_k1 _ Mn_k1), map_mul]
        rw [A.layer.factor] at aa
        simpa only [a, b, M, f₁, yf, NativeAlphaData.Y, planeMap, map_mul, map_pow] using congrArg ext aa
      have abO := congrArg (ord x) ab
      rw [ord_mul x aN bN, ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
        ord_mul x (pow_ne_zero _ fN) yn, ord_pow x fN] at abO
      have Hnorm : vH / a = M ^ 3 * R₀ ^ 4 + M ^ 4 * T₀ ^ 4 := by
        simpa only [vH, a, M, R₀, T₀, map_div₀, map_add, map_mul, map_pow] using congrArg ext norm
      let y := D.y j
      let V := ext (planeValue s + planeMap (C y))
      let P := ext (planeMap (p + q * C y))
      let cY := ext (planeMap (D.f1.eval (C y)))
      have Hform : vH = a * V ^ 4 + b * V ^ 2 + cY := by
        simpa only [vH, a, V, b, cY, map_add, map_mul, map_pow] using congrArg ext (slope_eval_shifted_k1 s y)
      obtain ⟨u, rU, tU, _⟩ := A.common_companion_of_secondPhi_zero B Φzero
      have un : u ≠ 0 := fun z => Tn (by rw [tU, z, mul_zero])
      let ut := ext u
      have un' : ut ≠ 0 := (_root_.map_ne_zero ext).mpr un
      have extR : R₀ = G₁ * ut := by simpa only [R₀, G₁, ut, map_mul] using congrArg ext rU
      have extT : T₀ = zd * ut := by simpa only [T₀, zd, ut, map_mul] using congrArg ext tU
      have ordR : ord x R₀ = ord x G₁ + ord x ut := by rw [extR, ord_mul x G₁n un']
      have ordT : ord x T₀ = ord x zd + ord x ut := by rw [extT, ord_mul x zdN un']
      have companion : ord x zd + ord x R₀ = ord x G₁ + ord x T₀ := by linarith only [ordR, ordT]
      obtain ⟨l₀, b₀, _⟩ := A.shifted_odd_plane_equations qn y
      have line : Q₀ * V + P = M * a * (γ * R₀) ^ 2 := by
        simpa only [Q₀, V, P, M, a, γ, R₀, map_add, map_mul, map_pow] using congrArg ext l₀
      have pol := polar_order_k1 x aN Q₀n MN γN Rne γ0 line m ((m + 2) / 2) me vO hP positive
      have bd_eq : rationalOdd (b * V) = rationalOdd (b * P / Q₀) + γ * M * R₀ / g * ext A.P := by
        have eq := congrArg ext b₀
        simp only [map_mul, map_add, map_div₀, ← rationalOdd_extend] at eq
        rw [mul_div_assoc b P Q₀]
        simpa only [b, V, P, Q₀, γ, M, R₀, g, map_add, map_mul, map_div₀] using eq
      have pay := middle_payer_k1 x bN Q₀n MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd_eq ((m + 2) / 2) me hP bD
      have loc₀ : Ndom * A.layer.den ^ 4 = (C A.gamma) ^ 4 * A.Y + A.G ^ 4 := A.layer.locator
      have loc₁ : Ndom * B.den ^ 4 = (C A.gamma) ^ 4 * alphaY (C A.eta) B.num B.den + (A.secondG B) ^ 4 := B.locator
      have hy_eq : ord x yf = if 0 < ord x g then 1 else 0 :=
        node_source_order_k1 x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
          (fun z => gn (by dsimp only [g]; rw [z, map_zero, map_zero])) loc₀ me
      have hz_eq : ord x Y₁ = if 0 < ord x G₁ then 1 else 0 :=
        node_source_order_k1 x A.gamma A.gamma_ne B.den _ _ y1p g₁n loc₁ me
      have dc := coprime_orders_k1 x (alphaY (C A.eta) B.num B.den) B.den y1p.ne_zero B.den_ne
        (source_coprime_den_k1 _ _ _ B.coprime)
      have zunit : 0 < ord x zd → ord x Y₁ = 0 := fun ht => dc.resolve_right (ne_of_gt ht)
      let yd := ext (planeMap A.layer.den)
      have ydN : yd ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ A.layer.den_ne)
      have cross : g * zd = γ * WP + G₁ * yd := by
        have h := congrArg ext (congrArg planeMap (A.cross_locator B))
        simp only [map_add, map_mul] at h
        change γ * WP = g * zd + G₁ * yd at h
        linear_combination -h - G₁ * yd * CharTwo.two_eq_zero (R := G)
      have tr : min (ord x WP) (ord x G₁ + ord x yd) ≤ ord x g + ord x zd := by
        have nz : γ * WP + G₁ * yd ≠ 0 := fun z => mul_ne_zero gn zdN (cross.trans z)
        have h := min_le_ord_add x (mul_ne_zero γN WPn) (mul_ne_zero G₁n ydN) nz
        rwa [← cross, ord_mul x γN WPn, ord_mul x G₁n ydN, ord_mul x gn zdN, γ0, zero_add] at h
      have Wform : W = γ ^ 4 * Y₁ * ut ^ 4 := by
        have hh := congrArg ext (congrArg planeMap loc₁)
        simp only [map_mul, map_pow, map_add] at hh
        change M * zd ^ 4 = γ ^ 4 * Y₁ + G₁ ^ 4 at hh
        unfold W; rw [extR, extT]
        linear_combination ut ^ 4 * hh + ut ^ 4 * G₁ ^ 4 * CharTwo.two_eq_zero (R := G)
      have Hval : vH = a * M ^ 3 * γ ^ 4 * Y₁ * ut ^ 4 := by
        have eq : vH / a = M ^ 3 * W := by unfold W; rw [Hnorm]; ring
        have e := (div_eq_iff aN).mp eq; rw [Wform] at e; linear_combination e
      have minB : min 1 (min (1 + (ord x b - 1) - 2 * m) (ord x a + 3 + ord x Y₁ + 4 * (ord x R₀ - ord x G₁))) ≤
          ord x a - 4 * m := by
        obtain ⟨vn, vo⟩ := positive hm
        let aa := a * V ^ 4; let bb := b * V ^ 2; let cc := a * M ^ 3 * γ ^ 4 * Y₁ * ut ^ 4
        have ac := mul_ne_zero aN (pow_ne_zero 4 vn)
        have bc := mul_ne_zero bN (pow_ne_zero 2 vn)
        have cn := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero aN (pow_ne_zero 3 MN)) (pow_ne_zero 4 γN)) y1n) (pow_ne_zero 4 un')
        have form : cY = aa + bb + cc := by
          unfold aa bb cc; linear_combination -Hform + Hval - (a * V ^ 4 + b * V ^ 2) * CharTwo.two_eq_zero (R := G)
        have zz := left_of_three_terms_k1 x ac bc cn form 1 cO
        have oa : ord x aa = ord x a - 4 * m := by
          unfold aa; rw [ord_mul x aN (pow_ne_zero 4 vn), ord_pow x vn, vo]; ring
        have ob : ord x bb = 1 + (ord x b - 1) - 2 * m := by
          unfold bb; rw [ord_mul x bN (pow_ne_zero 2 vn), ord_pow x vn, vo]; ring
        have oc : ord x cc = ord x a + 3 + ord x Y₁ + 4 * (ord x R₀ - ord x G₁) := by
          unfold cc
          rw [ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero aN (pow_ne_zero 3 MN)) (pow_ne_zero 4 γN)) y1n) (pow_ne_zero 4 un'),
            ord_mul x (mul_ne_zero (mul_ne_zero aN (pow_ne_zero 3 MN)) (pow_ne_zero 4 γN)) y1n,
            ord_mul x (mul_ne_zero aN (pow_ne_zero 3 MN)) (pow_ne_zero 4 γN),
            ord_mul x aN (pow_ne_zero 3 MN), ord_pow x MN, ord_pow x γN, ord_pow x un', γ0, me, ordR]
          ring
        rwa [oa, ob, oc] at zz
      have powOrd : ord x G₁ = (H : ℤ) * ord x (ext (planeMap J)) := by
        have e : G₁ = (ext (planeMap J)) ^ H := by simpa only [G₁, map_pow] using congrArg ext (congrArg planeMap power)
        rw [e, ord_pow x ((_root_.map_ne_zero ext).mpr (nz_k1 _ Jn))]
      have hH_int : (H : ℤ) = 1 ∨ (H : ℤ) = 2 ∨ (H : ℤ) = 4 := by rcases Hcase with rfl | rfl | rfl <;> decide
      have hchg2 : ord x G₁ - (H : ℤ) ≤ (H : ℤ) * (ord x (ext (planeMap J)) - ord x (ext (planeMap J)) % 2) := by
        rw [powOrd]; rcases hH_int with hH' | hH' | hH' <;> rw [hH'] <;> omega
      have hg1_H : 0 < ord x G₁ → (H : ℤ) ≤ ord x G₁ := by
        rw [powOrd]; rcases hH_int with hH' | hH' | hH' <;> rw [hH'] <;> omega
      have hfac : ord x a + (ord x b - 1) = 2 * ord x f₁ + ord x yf := by
        rw [me] at abO; push_cast at abO; linarith only [abO]
      have hres := wallB_k1_mpos_arith (ord x a) (ord x b - 1) (ord x f₁) (ord x g) (ord x G₁)
        (ord x yd) (ord x zd) (ord x WP) m (ord x (ext (nativeDeterminantValue p q r)))
        (max 0 (-ord x (ext (nativeShiftedQuotient s q r)))) (ord x R₀) (ord x T₀)
        ((H : ℤ) * (ord x (ext (planeMap J)) - ord x (ext (planeMap J)) % 2))
        ((m + 2) / 2) ((max 0 (ord x f₁ + 2 * ord x g - (m + 2) / 2 - (ord x b - 1) - 1) + 1) / 2)
        (ord x (ext A.P)) (ord x f₂) (H : ℤ) (ord x yf) (ord x Y₁)
        hH_int (z0 _) fo0 hoy fd2 hP0 (by linarith only [qOrd, z0 q]) (z0 _) (z0 _) (z0 _) (z0 _) hwp0 hchg0
        (by have hb0 : 0 ≤ ord x b := z0 (D.gj 1); omega) hy_eq hz_eq zunit hfac f₂Ord wOrder companion hchg2 hg1_H tr
        hm (by linarith only [mθ, qOrd]) rfl (by rw [show ord x (ext (planeMap q)) = ord x f₁ + 2 * ord x g from qOrd] at hk; exact hk)
        (by rw [qOrd] at ul; exact ul) rfl (by rw [qOrd] at pay; exact pay)
        (by rw [qOrd] at pol; exact pol.1) (by rw [qOrd] at pol; exact pol.2 hm) minB
      dsimp only; linarith only [hres]
    · -- m = 0, V ≠ 0, ord V = 0: loss ≤ 2, k ≥ -1, P ≥ 0, d2 ≥ -1, charge ≥ 0 => 2*loss ≤ 4 ≤ 2*k + P + d2 + charge + 9!
      have hq0 : 0 ≤ ord x Q₀ := z0 q
      have hloss2 : max 0 (-ord x (ext (nativeShiftedQuotient s q r))) ≤ 2 := by
        rw [hm0, mul_zero, zero_sub] at ul
        rw [max_eq_left (show -ord x Q₀ ≤ 0 by linarith only [hq0])] at ul
        linarith only [ul]
      dsimp only; linarith only [hloss2, hk, hP0, fd2, hchg0]
    · -- m = 0, V = 0 ∨ ord V ≥ 1: loss ≤ 2, k ≥ -2, P ≥ 0, d2 ≥ -1, charge ≥ 0 => 2*loss ≤ 4 ≤ 2*k + P + d2 + charge + 9!
      have hq0 : 0 ≤ ord x Q₀ := z0 q
      have hloss2 : max 0 (-ord x (ext (nativeShiftedQuotient s q r))) ≤ 2 := by
        rw [hm0, mul_zero, zero_sub] at ul
        rw [max_eq_left (show -ord x Q₀ ≤ 0 by linarith only [hq0])] at ul
        linarith only [ul]
      dsimp only; linarith only [hloss2, hk, hP0, fd2, hchg0]
  · have hO0 : k1Credit D x = 0 := if_neg h1
    dsimp only
    rw [hO0, mul_zero, sub_zero]
    exact native_alpha_small_power_place A B p0 bn qn r p2 q2 r2 Rn Tn Φzero norm width cap primitive J Jn H Hcase power x

/-- Upgraded global Wall B finite-pole bound (`20*n0 + 18*n1 - 16*n3`). -/
theorem native_alpha_small_power_degree_6419 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (Φzero : A.secondPhi B = 0)
    (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (js : j ≤ 2) (a e : K[X]) (an : a ≠ 0) (en : e ≠ 0) (df : (a * e).derivative ≠ 0)
    (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j)) :
    4 * (1048576 + spatialDegree (rationalOdd (nativeBetaCoefficient D)) -
       spatialDegree (planeMap q * nativeShiftedQuotient s q r)) ≤
      4 * spatialDegree (nativeDeterminantValue p q r) + 2 * spatialDegree A.P +
        spatialDegree A.layer.next + 20 * (D.n0 : ℤ) + 18 * (D.n1 : ℤ) - 16 * (D.n3 : ℤ) := by
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let f₂ := B.next
  let supp (v : G) : Finset L := (ratModel v).num.roots.toFinset ∪ (ratModel v).denom.roots.toFinset
  let poleSites := (ratModel (ext u)).denom.roots.toFinset
  let sites := (((supp (ext k) ∪ supp (ext A.P)) ∪ (supp (ext f₂) ∪ poleSites)) ∪ alphaThreeSites D) ∪ k1Sites D
  have h1sub : k1Sites D ⊆ sites := Finset.subset_union_right
  have hL : ((supp (ext k) ∪ supp (ext A.P)) ∪ (supp (ext f₂) ∪ poleSites)) ∪ alphaThreeSites D ⊆ sites := Finset.subset_union_left
  have zp : poleSites ⊆ sites := ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left).trans hL
  have sk : supp (ext k) ⊆ sites := ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans hL
  have sp : supp (ext A.P) ⊆ sites := ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans hL
  have sf : supp (ext f₂) ⊆ sites := ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left).trans hL
  have st : alphaThreeSites D ⊆ sites := Finset.subset_union_right.trans hL
  have kn := native_determinant_nonzero s p q r p2 q2 r2
  have pn := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 norm)
  have hc : (2 : ℕ) ^ j = 1 ∨ (2 : ℕ) ^ j = 2 ∨ (2 : ℕ) ^ j = 4 := by interval_cases j <;> decide
  have sum := Finset.sum_le_sum (s := sites) (fun x _ =>
    native_alpha_small_power_place_6419 A B p0 bn qn r p2 q2 r2 Rn Tn Φzero norm width cap primitive a an _ hc gd x)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  have sum_ext (v : E) (vn : v ≠ 0) (hs : supp (ext v) ⊆ sites) : (∑ x ∈ sites, ord x (ext v)) = spatialDegree v := by
    rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans hs) (Finset.subset_union_right.trans hs)]
    exact spatialDegree_extend jK v vn
  have sum_pol : (∑ x ∈ sites, max 0 (-ord x (ext u))) = ((ratModel (ext u)).denom.natDegree : ℤ) := by
    rw [← show ∑ x ∈ sites, (((-ord x (ext u)).toNat : ℕ) : ℤ) = ∑ x ∈ sites, max 0 (-ord x (ext u)) from
      Finset.sum_congr rfl (fun _ _ => by omega), ← Nat.cast_sum]
    exact_mod_cast sum_neg_ord_eq_denom_degree (ext u) sites zp
  have h3sum : ∑ i ∈ sites, alphaThreeCredit D i = (D.n3 : ℤ) := by
    unfold alphaThreeCredit
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr st, alphaThreeSites_card D cap]
  have h1sum : ∑ i ∈ sites, k1Credit D i = (D.n1 : ℤ) := sum_k1Credit_eq D sites h1sub
  rw [sum_pol, sum_ext k kn sk, sum_ext A.P pn sp, sum_ext f₂ B.next_ne sf, h3sum, h1sum] at sum
  have ep := A.second_ratio_even_root_cap B j a e an en df gd ed sites
  have em : 2 * ((2 ^ j : ℕ) : ℤ) * (∑ x ∈ sites, (ord x (ext (planeMap a)) - ord x (ext (planeMap a)) % 2)) ≤
      (alphaY (C A.eta) B.num B.den).natDegree := by
    simpa only [extended_polynomial_order] using ep
  rw [Finset.sum_sub_distrib] at em
  have low : (∑ x ∈ sites, squarePolarAllowance D x) ≤ (D.n0 : ℤ) + (D.n1 : ℤ) := by
    simpa only [Nat.cast_add] using sum_allowance_le D sites
  have deg := A.second_layer_degree_eq B
  change spatialDegree A.layer.next = 2 * spatialDegree f₂ + _ at deg
  have places : 4 * ((ratModel (ext u)).denom.natDegree : ℤ) ≤
      4 * spatialDegree k + 2 * spatialDegree A.P + spatialDegree A.layer.next +
        20 * (D.n0 : ℤ) + 18 * (D.n1 : ℤ) - 16 * (D.n3 : ℤ) := by linarith only [sum, em, low, deg]
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have on : rationalOdd (nativeBetaCoefficient D) ≠ 0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (nz_k1 _ A.layer.den_ne))
  rw [spatialDegree_mul (nz_k1 _ qn) un, spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width on]
  have lowU : -spatialDegree u ≤ ((ratModel (ext u)).denom.natDegree : ℤ) := by
    rw [← spatialDegree_extend jK u un]
    change -(((ratModel (ext u)).num.natDegree : ℤ) - (ratModel (ext u)).denom.natDegree) ≤ _
    omega
  change 4 * (1048576 + spatialDegree (rationalOdd (nativeBetaCoefficient D)) -
    (1048576 + spatialDegree (rationalOdd (nativeBetaCoefficient D)) + spatialDegree u)) ≤ _
  linarith only [places, lowU]

/-- Upgraded per-place CrossDirect (`A.P = 0`) bound: saves `4` at every `D.k j = 1` site (`+56` vs `+60`). -/
theorem native_alpha_nonzero_phi_zero_cross_place_6419 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (Φn : A.secondPhi B ≠ 0) (Pzero : A.P = 0)
    (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) (x : L) :
    -3 * ord x (ext (nativeShiftedQuotient s q r)) + 18 * max 0 (-ord x (ext (A.secondPhi B))) ≤
      18 * ord x (ext (nativeDeterminantValue p q r)) + 4 * ord x (ext (planeMap (D.gj 2))) +
        6 * ord x (ext B.next) + 60 * squarePolarAllowance D x - 4 * k1Credit D x - 72 * alphaThreeCredit D x := by
  by_cases h1 : x ∈ k1Sites D
  · obtain ⟨j, hj, ix⟩ := Finset.mem_map.mp h1
    have hk1 : D.k j = 1 := (Finset.mem_filter.mp hj).2
    have hO1 : k1Credit D x = 1 := if_pos h1
    have hi1 : squarePolarAllowance D x = 1 := by
      have hle := k1Credit_le_allowance D x
      unfold squarePolarAllowance at hle ⊢
      split_ifs at hle ⊢ <;> omega
    have hc0 : alphaThreeCredit D x = 0 := by
      have h3 := alphaThreeCredit_at D j x ix.symm
      rw [h3, if_neg (by omega)]
    rw [hO1, hi1, hc0]
    let a := ext (planeMap (D.gj 2))
    let b := ext (planeMap (D.gj 1))
    let Q₀ := ext (planeMap q)
    let M := ext (planeMap Ndom)
    let vH := ext ((D.f1.map planeMap).eval (planeValue s))
    let g := ext (planeMap A.G)
    let G₁ := ext (planeMap (A.secondG B))
    let yf := ext (planeMap A.Y)
    let Y₁ := ext (planeMap (alphaY (C A.eta) B.num B.den))
    let f₁ := ext A.layer.next
    let f₂ := ext B.next
    let γ := ext (planeMap (C A.gamma))
    let R₀ := ext R
    let T₀ := ext T
    let W := R₀ ^ 4 + M * T₀ ^ 4
    let zd := ext (planeMap B.den)
    let Φ := ext (A.secondPhi B)
    have aN : a ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ D.g2_ne_zero)
    have bN : b ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ bn)
    have MN : M ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ Mn_k1)
    have Q₀n : Q₀ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ qn)
    have fN : f₁ ≠ 0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
    have f₂n : f₂ ≠ 0 := (_root_.map_ne_zero ext).mpr B.next_ne
    have γN : γ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ (C_ne_zero.mpr A.gamma_ne))
    have γ0 : ord x γ = 0 := extended_constant_order x _
    have Rne : R₀ ≠ 0 := (_root_.map_ne_zero ext).mpr Rn
    have Tne : T₀ ≠ 0 := (_root_.map_ne_zero ext).mpr Tn
    have Φne : Φ ≠ 0 := (_root_.map_ne_zero ext).mpr Φn
    have zdN : zd ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ B.den_ne)
    have g₁n := (A.second_G_degree B bn width).1
    have G₁n : G₁ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ g₁n)
    have Qn : ext A.Q ≠ 0 := (_root_.map_ne_zero ext).mpr (A.second_Q_degree bn width).1
    have yp : A.Y.Separable := alphaY_separable A.layer.coprime
    have y1p : (alphaY (C A.eta) B.num B.den).Separable := alphaY_separable B.coprime
    have yn : yf ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ yp.ne_zero)
    have y1n : Y₁ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz_k1 _ y1p.ne_zero)
    have qR : Q₀ = f₁ * g ^ 2 := by
      have h : planeMap q = A.layer.next * (planeMap A.G) ^ 2 := A.layer.wronskian
      simpa only [Q₀, f₁, g, map_mul, map_pow] using congrArg ext h
    have gn : g ≠ 0 := fun z => Q₀n (by rw [qR, z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
    have qOrd := congrArg (ord x) qR
    rw [ord_mul x fN (pow_ne_zero _ gn), ord_pow x gn] at qOrd
    change ord x Q₀ = ord x f₁ + 2 * ord x g at qOrd
    have q₁R : ext A.Q = f₂ * G₁ ^ 2 := by
      have h : A.Q = B.next * (planeMap (A.secondG B)) ^ 2 := B.wronskian
      simpa only [f₂, G₁, map_mul, map_pow] using congrArg ext h
    have q₁Ord := congrArg (ord x) q₁R
    rw [ord_mul x f₂n (pow_ne_zero _ G₁n), ord_pow x G₁n] at q₁Ord
    change ord x (ext A.Q) = ord x f₂ + 2 * ord x G₁ at q₁Ord
    have f₂R : f₁ = f₂ ^ 2 * Y₁ := by
      have h := B.factor; simpa only [f₁, f₂, Y₁, map_mul, map_pow] using congrArg ext h
    have f₂Ord := congrArg (ord x) f₂R
    rw [ord_mul x (pow_ne_zero _ f₂n) y1n, ord_pow x f₂n] at f₂Ord
    change ord x f₁ = 2 * ord x f₂ + ord x Y₁ at f₂Ord
    have ab : a * b = M * (f₁ ^ 2 * yf) := by
      have aa : planeMap (D.gj 2) * planeMap (D.gj 1) = planeMap Ndom * nativeBetaCoefficient D := by
        unfold nativeBetaCoefficient
        rw [mul_comm (planeMap Ndom), div_mul_cancel₀ _ (nz_k1 _ Mn_k1), map_mul]
      rw [A.layer.factor] at aa
      simpa only [a, b, M, f₁, yf, NativeAlphaData.Y, planeMap, map_mul, map_pow] using congrArg ext aa
    have abO := congrArg (ord x) ab
    rw [ord_mul x aN bN, ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
      ord_mul x (pow_ne_zero _ fN) yn, ord_pow x fN] at abO
    have md : rationalDerivative M = ext (planeMap (C (Ndom.coeff 1))) := by
      dsimp only [M]; rw [rationalDerivative_extend, rationalDerivative_algebraMap, locator_structure.1]
    have Md : rationalDerivative M ≠ 0 := md.symm ▸ (_root_.map_ne_zero ext).mpr (nz_k1 _ (C_ne_zero.mpr locator_structure.2.1))
    have Md0 : ord x (rationalDerivative M) = 0 := by rw [md, extended_constant_order]
    have Hnorm : vH / a = M ^ 3 * R₀ ^ 4 + M ^ 4 * T₀ ^ 4 := by
      simpa only [vH, a, M, R₀, T₀, map_div₀, map_add, map_mul, map_pow] using congrArg ext norm
    have φlin : Φ = zd * R₀ + G₁ * T₀ := by
      simp only [Φ, zd, R₀, G₁, T₀, NativeAlphaData.secondPhi, map_add, map_mul]
    have φfour : Φ ^ 4 + γ ^ 4 * Y₁ * T₀ ^ 4 = zd ^ 4 * W := by
      have h := alpha_phi_fourth B.locator R T
      simpa only [Φ, γ, Y₁, T₀, zd, W, R₀, M, NativeAlphaData.secondPhi, NativeAlphaData.secondG, planeMap, map_add, map_mul, map_pow] using congrArg ext h
    have lam0 : ord x (γ ^ 4) = 0 := by rw [ord_pow x γN, γ0, mul_zero]
    have z0 (p : K[X]) : 0 ≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
    have fo0 : -1 ≤ ord x f₁ := by
      have h := (A.factor_orders bn x).1; rw [hi1] at h; exact h
    have hoy : 0 ≤ ord x f₁ + ord x yf := by
      have h := (A.factor_orders bn x).2
      rw [map_mul, ord_mul x fN yn] at h; exact h
    have y1hi : ord x Y₁ = 0 ∨ ord x Y₁ = 1 := by
      rw [extended_polynomial_order]; have := rootMultiplicity_le_one_of_separable (y1p.map (f := jK)) x; omega
    have fd2 : -1 ≤ ord x f₂ := by omega
    obtain ⟨u, un, _, _, Gprop, Yprop, _⟩ := A.cross_zero_proportional B Pzero
    have uN := (_root_.map_ne_zero ext).mpr (nz_k1 _ (C_ne_zero.mpr un))
    have u0 : ord x (ext (planeMap (C u))) = 0 := extended_constant_order x u
    have gEq : ord x g = ord x G₁ := by
      dsimp only [g, G₁]; rw [Gprop, map_mul, map_mul, ord_mul x uN gn, u0, zero_add]
    have yEq : ord x yf = ord x Y₁ := by
      dsimp only [yf, Y₁]; rw [Yprop, map_mul, map_mul, map_pow, map_pow, ord_mul x (pow_ne_zero _ uN) yn, ord_pow x uN, u0, mul_zero, zero_add]
    obtain ⟨m, me, m0, mθ, uC, vO, positive, aD, bD, cO, hreg⟩ :=
      k1_shifted_plane_orders s p0 p q r qn p2 q2 r2 j hk1 x ix.symm
    have hfac : ord x a + (ord x b - 1) = 2 * ord x f₁ + ord x yf := by rw [me] at abO; push_cast at abO; linarith only [abO]
    have hy_eq : ord x yf = if 0 < ord x g then 1 else 0 :=
      node_source_order_k1 x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
        (fun z => gn (by dsimp only [g]; rw [z, map_zero, map_zero])) A.layer.locator me
    let y := D.y j
    let V := ext (planeValue s + planeMap (C y))
    let P := ext (planeMap (p + q * C y))
    let cY := ext (planeMap (D.f1.eval (C y)))
    have Hform : vH = a * V ^ 4 + b * V ^ 2 + cY := by
      simpa only [vH, a, V, b, cY, map_add, map_mul, map_pow] using congrArg ext (slope_eval_shifted_k1 s y)
    obtain ⟨l₀, _, a₀⟩ := A.shifted_odd_plane_equations qn y
    have line : Q₀ * V + P = M * a * (γ * R₀) ^ 2 := by
      simpa only [Q₀, V, P, M, a, γ, R₀, map_add, map_mul, map_pow] using congrArg ext l₀
    have ad_eq : rationalOdd (a * V) = rationalOdd (a * P / Q₀) + γ * a * R₀ / (f₁ * g) * ext A.Q := by
      have e := congrArg ext a₀
      simp only [map_mul, map_add, map_div₀, ← rationalOdd_extend] at e
      rw [mul_div_assoc a P Q₀]
      simpa only [a, V, P, Q₀, γ, R₀, f₁, g, map_add, map_mul, map_div₀] using e
    have hZ0 : 0 ≤ max 0 (-ord x Φ) := le_max_left _ _
    rcases hreg with ⟨hm, hP, hk⟩ | ⟨hm0, hVn, hV0, hP, hk⟩ | ⟨hm0, hVpos, hP, hk⟩
    · -- m > 0
      let piB := max (ord x a + 2) (max (4 * m + 3) (2 * m + ord x a + 2 - (ord x b - 1)))
      have haV : a * V ^ 4 = 0 ∨ ord x a + 3 - piB ≤ ord x (a * V ^ 4) := by
        by_cases vz : V = 0
        · exact Or.inl (by rw [vz, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero])
        · right; rw [ord_mul x aN (pow_ne_zero 4 vz), ord_pow x vz]
          have hv : -m ≤ ord x V := vO.resolve_left vz
          have hp : 4 * m + 3 ≤ piB := (le_max_left _ _).trans (le_max_right _ _)
          omega
      have hbV : b * V ^ 2 = 0 ∨ ord x a + 3 - piB ≤ ord x (b * V ^ 2) := by
        by_cases vz : V = 0
        · exact Or.inl (by rw [vz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
        · right; rw [ord_mul x bN (pow_ne_zero 2 vz), ord_pow x vz]
          have hv : -m ≤ ord x V := vO.resolve_left vz
          have hp : 2 * m + ord x a + 2 - (ord x b - 1) ≤ piB := (le_max_right _ _).trans (le_max_right _ _)
          omega
      obtain ⟨Wn, Wl, To⟩ := quartic_orders_k1 x aN bN MN Tne Md Md0 Hnorm Hform me cO piB (le_max_left _ _) haV hbV
      have cb := alpha_second_companion_pole_local x Rne Tne Wn zdN G₁n y1n (pow_ne_zero 4 γN) Φne φlin φfour lam0 piB Wl
      have pol := polar_order_k1 x aN Q₀n MN γN Rne γ0 line m ((m + 2) / 2) me vO hP positive
      have lead := leading_payer_k1 x aN Q₀n gn γN fN Rne Qn γ0 ad_eq ((m + 2) / 2) hP aD
      have hres := cross_k1_mpos_arith (ord x a) (ord x b - 1) (ord x f₁) (ord x g) (ord x zd) m
        (ord x (ext (nativeDeterminantValue p q r))) (-ord x (ext (nativeShiftedQuotient s q r)))
        (ord x R₀) (ord x T₀) (max 0 (-ord x Φ)) ((m + 2) / 2)
        ((max 0 (ord x f₁ + 2 * ord x g - (m + 2) / 2 - ord x a) + 1) / 2) (ord x f₂) (ord x (ext A.Q)) piB (ord x yf)
        (z0 _) fo0 hoy fd2 (by linarith only [qOrd, z0 q]) (z0 _) (z0 _) hZ0 (by have hb0 : 0 ≤ ord x b := z0 (D.gj 1); omega) hy_eq hfac
        (by rw [yEq]; exact f₂Ord) (by rw [gEq]; exact q₁Ord) hm (by linarith only [mθ, qOrd]) rfl
        (by rw [show ord x (ext (planeMap q)) = ord x f₁ + 2 * ord x g from qOrd] at hk; exact hk)
        (by rw [show ord x (ext (planeMap q)) = ord x f₁ + 2 * ord x g from qOrd] at uC; exact uC) rfl (by rw [qOrd] at lead; exact lead)
        (by rw [qOrd] at pol; exact pol.1) (by rw [qOrd] at pol; exact pol.2 hm) rfl To
        (fun hpos => by
          have := cb hpos
          rw [gEq, yEq]
          exact ⟨this.1, by linarith only [this.2]⟩)
      linarith only [hres]
    · -- m = 0, ord V = 0: ep = 1, k ≥ -1, piB = max(a+2, max 3 (a+2-h))
      let piB := max (ord x a + 2) (max 3 (ord x a + 2 - (ord x b - 1)))
      have haV : a * V ^ 4 = 0 ∨ ord x a + 3 - piB ≤ ord x (a * V ^ 4) := by
        right; rw [ord_mul x aN (pow_ne_zero 4 hVn), ord_pow x hVn, hV0]
        have hp : 3 ≤ piB := (le_max_left _ _).trans (le_max_right _ _)
        omega
      have hbV : b * V ^ 2 = 0 ∨ ord x a + 3 - piB ≤ ord x (b * V ^ 2) := by
        right; rw [ord_mul x bN (pow_ne_zero 2 hVn), ord_pow x hVn, hV0]
        have hp : ord x a + 2 - (ord x b - 1) ≤ piB := (le_max_right _ _).trans (le_max_right _ _)
        omega
      obtain ⟨Wn, Wl, To⟩ := quartic_orders_k1 x aN bN MN Tne Md Md0 Hnorm Hform me cO piB (le_max_left _ _) haV hbV
      have cb := alpha_second_companion_pole_local x Rne Tne Wn zdN G₁n y1n (pow_ne_zero 4 γN) Φne φlin φfour lam0 piB Wl
      have pol := polar_order_k1 x aN Q₀n MN γN Rne γ0 line 0 1 me (by rw [hm0] at vO; exact vO) hP (by omega)
      have lead := leading_payer_k1 x aN Q₀n gn γN fN Rne Qn γ0 ad_eq 1 hP aD
      have hq0 : 0 ≤ ord x Q₀ := z0 q
      have hpol_lo : -1 ≤ ord x a + 2 * ord x R₀ := by have := pol.1; omega
      have hloss2 : -ord x (ext (nativeShiftedQuotient s q r)) ≤ 2 := by
        have hq0' : 0 ≤ ord x (ext (planeMap q)) := z0 q
        rw [hm0, mul_zero, zero_sub, max_eq_left (by omega)] at uC; omega
      have hres := cross_k1_m0_arith (ord x a) (ord x b - 1) (ord x f₁) (ord x g) (ord x zd)
        (ord x (ext (nativeDeterminantValue p q r))) (-ord x (ext (nativeShiftedQuotient s q r)))
        (ord x R₀) (ord x T₀) (max 0 (-ord x Φ)) 1
        ((max 0 (ord x f₁ + 2 * ord x g - 1 - ord x a) + 1) / 2) (ord x f₂) (ord x (ext A.Q)) piB (ord x yf)
        (z0 _) fo0 hoy fd2 (by linarith only [qOrd, z0 q]) (z0 _) (z0 _) hZ0 (by have hb0 : 0 ≤ ord x b := z0 (D.gj 1); omega) hy_eq hfac
        (by rw [yEq]; exact f₂Ord) (by rw [gEq]; exact q₁Ord) hloss2 rfl
        (by rw [qOrd] at lead; exact lead) hpol_lo To
        (fun hpos => by have := cb hpos; rw [gEq, yEq]; exact ⟨this.1, by linarith only [this.2]⟩)
        (Or.inl ⟨rfl, hk, rfl⟩)
      linarith only [hres]
    · -- m = 0, V = 0 ∨ ord V ≥ 1: ep = 0, k ≥ -2, piB = a + 2!
      let piB := ord x a + 2
      have haV : a * V ^ 4 = 0 ∨ ord x a + 3 - piB ≤ ord x (a * V ^ 4) := by
        rcases hVpos with vz | hv1
        · change V = 0 at vz; exact Or.inl (by rw [vz, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero])
        · by_cases vz : V = 0
          · exact Or.inl (by rw [vz, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero])
          · right; rw [ord_mul x aN (pow_ne_zero 4 vz), ord_pow x vz]
            have hv1' : 1 ≤ ord x V := hv1; have ha0 : 0 ≤ ord x a := z0 (D.gj 2); omega
      have hbV : b * V ^ 2 = 0 ∨ ord x a + 3 - piB ≤ ord x (b * V ^ 2) := by
        rcases hVpos with vz | hv1
        · change V = 0 at vz; exact Or.inl (by rw [vz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
        · by_cases vz : V = 0
          · exact Or.inl (by rw [vz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
          · right; rw [ord_mul x bN (pow_ne_zero 2 vz), ord_pow x vz]
            have hv1' : 1 ≤ ord x V := hv1; have hb0 : 0 ≤ ord x b := z0 (D.gj 1); omega
      obtain ⟨Wn, Wl, To⟩ := quartic_orders_k1 x aN bN MN Tne Md Md0 Hnorm Hform me cO piB le_rfl haV hbV
      have cb := alpha_second_companion_pole_local x Rne Tne Wn zdN G₁n y1n (pow_ne_zero 4 γN) Φne φlin φfour lam0 piB Wl
      have pol := polar_order_k1 x aN Q₀n MN γN Rne γ0 line 0 0 me (by rw [hm0] at vO; exact vO) hP (by omega)
      have lead := leading_payer_k1 x aN Q₀n gn γN fN Rne Qn γ0 ad_eq 0 hP aD
      have hq0 : 0 ≤ ord x Q₀ := z0 q
      have hpol_lo : -1 ≤ ord x a + 2 * ord x R₀ := by have := pol.1; omega
      have hloss2 : -ord x (ext (nativeShiftedQuotient s q r)) ≤ 2 := by
        have hq0' : 0 ≤ ord x (ext (planeMap q)) := z0 q
        rw [hm0, mul_zero, zero_sub, max_eq_left (by omega)] at uC; omega
      have hres := cross_k1_m0_arith (ord x a) (ord x b - 1) (ord x f₁) (ord x g) (ord x zd)
        (ord x (ext (nativeDeterminantValue p q r))) (-ord x (ext (nativeShiftedQuotient s q r)))
        (ord x R₀) (ord x T₀) (max 0 (-ord x Φ)) 0
        ((max 0 (ord x f₁ + 2 * ord x g - 0 - ord x a) + 1) / 2) (ord x f₂) (ord x (ext A.Q)) piB (ord x yf)
        (z0 _) fo0 hoy fd2 (by linarith only [qOrd, z0 q]) (z0 _) (z0 _) hZ0 (by have hb0 : 0 ≤ ord x b := z0 (D.gj 1); omega) hy_eq hfac
        (by rw [yEq]; exact f₂Ord) (by rw [gEq]; exact q₁Ord) hloss2 rfl
        (by rw [qOrd] at lead; exact lead) hpol_lo To
        (fun hpos => by have := cb hpos; rw [gEq, yEq]; exact ⟨this.1, by linarith only [this.2]⟩)
        (Or.inr ⟨rfl, hk, rfl⟩)
      linarith only [hres]
  · have hO0 : k1Credit D x = 0 := if_neg h1
    rw [hO0, mul_zero, sub_zero]
    exact (native_alpha_nonzero_phi_places A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x).2 Pzero

/-- Upgraded global CrossDirect (`A.P = 0`) bound: `60*n0 + 56*n1 - 72*n3`! -/
theorem native_alpha_nonzero_phi_zero_cross_6419 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (Φn : A.secondPhi B ≠ 0) (Pzero : A.P = 0)
    (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    -3 * spatialDegree (nativeShiftedQuotient s q r) + 18 * (A.secondPhiPoleDegree B : ℤ) ≤
      18 * spatialDegree (nativeDeterminantValue p q r) + 4 * ((D.gj 2).natDegree : ℤ) +
        6 * spatialDegree B.next + 60 * (D.n0 : ℤ) + 56 * (D.n1 : ℤ) - 72 * (D.n3 : ℤ) := by
  let k := nativeDeterminantValue p q r
  let u := nativeShiftedQuotient s q r
  let a := planeMap (D.gj 2)
  let Φ := ext (A.secondPhi B)
  let supp (v : G) : Finset L := (ratModel v).num.roots.toFinset ∪ (ratModel v).denom.roots.toFinset
  let pΦ := (ratModel Φ).denom.roots.toFinset
  let S₁ := supp (ext k) ∪ supp (ext u)
  let S₂ := supp (ext B.next) ∪ supp (ext a)
  let S₃ := pΦ ∪ alphaThreeSites D
  let set := ((S₁ ∪ S₂) ∪ S₃) ∪ k1Sites D
  have hL : (S₁ ∪ S₂) ∪ S₃ ⊆ set := Finset.subset_union_left
  have h1sub : k1Sites D ⊆ set := Finset.subset_union_right
  have ck : supp (ext k) ⊆ set := (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)).trans hL
  have cu : supp (ext u) ⊆ set := (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)).trans hL
  have cf : supp (ext B.next) ⊆ set := (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)).trans hL
  have ca : supp (ext a) ⊆ set := (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)).trans hL
  have ct : pΦ ⊆ set := (Finset.subset_union_left.trans Finset.subset_union_right).trans hL
  have cc : alphaThreeSites D ⊆ set := (Finset.subset_union_right.trans Finset.subset_union_right).trans hL
  have sum_ext (v : E) (vn : v ≠ 0) (hs : supp (ext v) ⊆ set) : (∑ x ∈ set, ord x (ext v)) = spatialDegree v := by
    rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans hs) (Finset.subset_union_right.trans hs)]
    exact spatialDegree_extend jK v vn
  have ks := sum_ext k (native_determinant_nonzero s p q r p2 q2 r2) ck
  have us := sum_ext u (native_shifted_quotient_nonzero s p0 q r q2 r2) cu
  have fs := sum_ext B.next B.next_ne cf
  have asum : (∑ x ∈ set, ord x (ext a)) = ((D.gj 2).natDegree : ℤ) := by
    have h := sum_ext a (nz_k1 _ D.g2_ne_zero) ca
    dsimp only [a] at h; rwa [spatialDegree_algebraMap] at h
  have ts := sum_neg_ord_eq_denom_degree Φ set ct
  have three := sum_three_credit D cap set cc
  have slots : (∑ x ∈ set, squarePolarAllowance D x) ≤ (D.n0 : ℤ) + (D.n1 : ℤ) := by
    simpa only [Nat.cast_add] using sum_allowance_le D set
  have h1sum := sum_k1Credit_eq D set h1sub
  have row (x : L) (_ : x ∈ set) :
      -3 * ord x (ext u) + 18 * ((-ord x Φ).toNat : ℤ) ≤
        18 * ord x (ext k) + 4 * ord x (ext a) + 6 * ord x (ext B.next) +
          60 * squarePolarAllowance D x - 4 * k1Credit D x - 72 * alphaThreeCredit D x := by
    have z : ((-ord x Φ).toNat : ℤ) = max 0 (-ord x Φ) := by omega
    rw [z]
    exact native_alpha_nonzero_phi_zero_cross_place_6419 A B p0 bn qn r p2 q2 r2 Rn Tn Φn Pzero norm width cap primitive x
  have sum := Finset.sum_le_sum row
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  rw [us, ← Nat.cast_sum, ts, ks, asum, fs, three, h1sum] at sum
  change -3 * spatialDegree u + 18 * ((ratModel Φ).denom.natDegree : ℤ) ≤ _
  linarith only [sum, slots]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
