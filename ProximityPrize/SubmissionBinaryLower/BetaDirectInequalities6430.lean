import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaTowerDegrees6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNativeFrobenius
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveThree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L

/-! ### Section 1: Strengthened `k = 3` node orders from raw `cp` / `cr` contacts -/

private theorem determinant_node_bounds_local (k : ℕ) (a H ρ τ yₙ θ γ m p : ℤ)
    (an : 0 ≤ a) (Hn : -1 ≤ H) (Hhigh : 2 ≤ k → 0 ≤ H) (τn : 0 ≤ τ)
    (yn : yₙ = (if 0 < τ then 1 else 0)) (det : γ = a + 2 * ρ)
    (p_lower : m + betaContactConstant k ≤ 2 * p)
    (w_lower : 5 * m + betaWronskianConstant k ≤ 2 * θ)
    (tri : min (θ - m) p ≤ 1 + γ)
    (unique : a + 3 + yₙ + 4 * ρ - 8 * τ < a - 4 * m →
      a + 3 + yₙ + 4 * ρ - 8 * τ < 1 + H - 2 * m →
      betaContactConstant k ≤ a + 3 + yₙ + 4 * ρ - 8 * τ) :
    (1 ≤ k → 0 ≤ γ) ∧ -1 ≤ γ ∧ (0 ≤ m → m ≤ 2 * γ + 2 - betaContactConstant k) := by
  have e : betaContactConstant k ≤ betaWronskianConstant k := by
    simp only [betaContactConstant, betaWronskianConstant]
    split_ifs <;> omega
  have nonneg_m (hm : 0 ≤ m) : m ≤ 2 * γ + 2 - betaContactConstant k := by omega
  have neg_m (hm : m < 0) : betaContactConstant k ≤ a + 3 + yₙ + 4 * ρ - 8 * τ := by
    have cA : betaContactConstant k ≤ a - 4 * m := by
      unfold betaContactConstant
      split_ifs <;> omega
    have cB : betaContactConstant k ≤ 1 + H - 2 * m := by
      unfold betaContactConstant
      split_ifs with hi pos
      · have := Hhigh hi; omega
      · omega
      · omega
    by_contra! low
    have := unique (by omega) (by omega)
    omega
  refine ⟨?_, ?_, nonneg_m⟩
  · intro hk
    by_cases hm : 0 ≤ m
    · have h := nonneg_m hm
      unfold betaContactConstant at h
      split_ifs at h <;> omega
    · have h := neg_m (by omega)
      unfold betaContactConstant at h
      split_ifs at h <;> split_ifs at yn <;> omega
  · by_cases hm : 0 ≤ m
    · have h := nonneg_m hm
      unfold betaContactConstant at h
      split_ifs at h <;> omega
    · have h := neg_m (by omega)
      unfold betaContactConstant at h
      split_ifs at h <;> split_ifs at yn <;> omega

private theorem min_half_le {m c p θ γ : ℤ} (hp : m + c ≤ 2 * p) (ht : min (θ - m) p ≤ 1 + γ) :
    min ((m + c + 1) / 2) (θ - m) ≤ 1 + γ := by
  omega

/-- Strengthened local node orders attached to genuine flat beta data.
Retains the raw `cp, cr` bounds from `native_mixed_wronskian_contacts` with the
same flat lift `liftY`, giving `2 ≤ H` and `m ≤ 2 * γ - 5` when `k = 3`, `a = 1`, `0 ≤ m`. -/
theorem native_beta_node_orders_k3 {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : Fld[X]} (B : NativeFlatBetaData S p q r) (i : I) (small : D.k i ≤ 4)
    (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    ∃ liftY : Fld[X], liftY.derivative = 0 ∧ (X - C x) ^ 8 ∣ liftY - C (D.y i) ∧
      planeValue S + planeMap liftY ≠ 0 ∧
      BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x)
        (ord x (planeMap (D.gj 1) / planeMap Ndom))
        (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x)
        (q.rootMultiplicity x) (ord x B.rootK) (-ord x (planeValue S + planeMap liftY)) ∧
      (D.k i = 3 → 2 ≤ ord x (planeMap (D.gj 1) / planeMap Ndom)) ∧
      (D.k i = 3 → ((D.gj 2).rootMultiplicity x : ℤ) = 1 →
        0 ≤ -ord x (planeValue S + planeMap liftY) →
        -ord x (planeValue S + planeMap liftY) ≤ 2 * ord x B.rootK - 5) := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let M := Ndom
  let k := D.k i
  let δ := S.p.comp (X ^ 2)
  have nz (P : Fld[X]) (hn : P ≠ 0) : planeMap P ≠ 0 :=
    fun y => hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
  have an := D.g2_ne_zero
  have md := locator_structure.1
  have lc := locator_structure.2.1
  have mder : M.derivative ≠ 0 := by rw [md]; exact C_ne_zero.mpr lc
  have mn : M ≠ 0 := fun y => mder (by rw [y, derivative_zero])
  have mOrder : M.rootMultiplicity x = 1 := by
    have h := (rootMultiplicity_pos mn).mpr (locator_root i)
    have u := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
    rw [md, rootMultiplicity_C] at u
    change 0 < M.rootMultiplicity x at h
    omega
  have ordM : ord x (planeMap M) = 1 := by rw [ord_algebraMap, mOrder, Nat.cast_one]
  let v := planeValue S
  obtain ⟨liftY, flat, jets, Ve, he, pne, rne⟩ := exists_flat_quartic_lift x (D.y i)
    (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v
    (nz _ an) (nz _ qn)
  let V := v + planeMap liftY
  change V ≠ 0 at Ve
  let U := S.R + δ * liftY
  let h := D.f1.eval liftY
  let P := p + q * liftY
  let rr := r + q * liftY ^ 2
  have hf : h = a * liftY ^ 4 + b * liftY ^ 2 + c := by
    unfold h
    rw [D.f1_eq_sum, Fin.sum_univ_three]
    simp [eval_add, eval_mul, eval_pow, eval_X, eval_C, a, b, c]
    ring
  have hn : h ≠ 0 := fun y =>
    he (by simpa only [hf, map_add, map_mul, map_pow, map_zero] using congrArg planeMap y)
  have pn : P ≠ 0 := fun y =>
    pne (by simpa only [P, map_add, map_mul, map_zero] using congrArg planeMap y)
  have rn : rr ≠ 0 := fun y =>
    rne (by simpa only [rr, map_add, map_mul, map_pow, map_zero] using congrArg planeMap y)
  have dn : δ ≠ 0 := fun y => S.hp ((comp_X_sq_eq_zero_iff _).mp y)
  have Vq : V = planeMap U / planeMap δ := by
    have := nz _ dn
    unfold V U v planeValue
    simp only [map_add, map_mul]
    change planeMap S.R / planeMap δ + planeMap liftY = _
    field_simp
  have un : U ≠ 0 := fun y => Ve (by rw [Vq, y, map_zero, zero_div])
  obtain ⟨cp, cr⟩ := native_mixed_wronskian_contacts S i small p q r liftY flat jets un p2 q2 r2 pn rn
  let m := -ord x V
  let aa := (a.rootMultiplicity x : ℤ)
  let H := ord x (planeMap b / planeMap M)
  let ρ := ord x B.R
  let τ := (B.d.rootMultiplicity x : ℤ)
  let yₙ := (B.source.rootMultiplicity x : ℤ)
  let θ := (q.rootMultiplicity x : ℤ)
  let γ := ord x B.rootK
  have Hform : H = (b.rootMultiplicity x : ℤ) - 1 := by
    unfold H
    rw [ord_fraction x bn mn, mOrder, Nat.cast_one]
  have hC := (le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i small liftY jets)
  have hB := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D := D) i)
  change 2 * k - 1 ≤ h.rootMultiplicity x at hC
  change 2 * k - 3 ≤ b.rootMultiplicity x at hB
  have Hhigh : 2 ≤ k → 0 ≤ H := by rw [Hform]; omega
  have Hthree : k = 3 → 2 ≤ H := by rw [Hform]; omega
  have c0 : betaContactConstant k ≤ (h.rootMultiplicity x : ℤ) := by
    unfold betaContactConstant
    split_ifs <;> omega
  have rform : planeMap rr = planeMap q * V ^ 2 := by
    simp only [rr, V, map_add, map_mul, map_pow, add_pow_char _ _ 2]
    rw [B.centre]
    dsimp only [v]
    ring
  have ordR := congrArg (ord x) rform
  rw [ord_algebraMap, ord_mul _ (nz _ qn) (pow_ne_zero 2 Ve), ord_pow _ Ve, ord_algebraMap] at ordR
  have ordR' : (rr.rootMultiplicity x : ℤ) = θ - 2 * m := by
    rw [ordR]
    dsimp only [θ, m]
    ring
  have cp' : min (aa + 2 * (k : ℤ)) ((h.rootMultiplicity x : ℤ) + max 0 (2 * (k : ℤ) - 4)) ≤
      2 * (P.rootMultiplicity x : ℤ) - m := by
    change min (aa + 2 * (k : ℤ)) ((h.rootMultiplicity x : ℤ) + max 0 (2 * (k : ℤ) - 4)) ≤
      2 * (P.rootMultiplicity x : ℤ) + ord x V at cp
    dsimp only [m]; omega
  have cr' : min ((b.rootMultiplicity x : ℤ) + 2 * (k : ℤ))
      ((h.rootMultiplicity x : ℤ) + max 0 (2 * (k : ℤ) - 2)) ≤ 2 * θ - 5 * m := by
    change min ((b.rootMultiplicity x : ℤ) + 2 * (k : ℤ))
      ((h.rootMultiplicity x : ℤ) + max 0 (2 * (k : ℤ) - 2)) ≤
      2 * (rr.rootMultiplicity x : ℤ) + ord x V at cr
    rw [ordR'] at cr
    dsimp only [m] at cr ⊢
    omega
  have pContact : m + betaContactConstant k ≤ 2 * (P.rootMultiplicity x : ℤ) := by
    unfold betaContactConstant
    split_ifs <;> omega
  have rContact : 5 * m + betaWronskianConstant k ≤ 2 * θ := by
    unfold betaWronskianConstant
    split_ifs <;> omega
  have shiftDet : (planeMap P) ^ 2 + planeMap q * planeMap rr = (planeMap M) ^ 2 * B.rootK ^ 2 := by
    simp only [P, rr, map_add, map_mul, map_pow, add_pow_char _ _ 2, mul_pow]
    linear_combination B.determinant +
      CharTwo.two_eq_zero (R := E) * (planeMap q) ^ 2 * (planeMap liftY) ^ 2
  have knLine : planeMap q * V + planeMap P = planeMap M * B.rootK := by
    rw [rform] at shiftDet
    have eq : (planeMap q * V + planeMap P) ^ 2 = (planeMap M * B.rootK) ^ 2 := by
      rw [add_pow_char _ _ 2, mul_pow, mul_pow]
      linear_combination shiftDet
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z => z.trans (CharTwo.neg_eq _))
  have tri := (ord_triangle_of_add x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
    (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
  rw [ord_mul _ (nz _ qn) Ve, ord_mul _ (nz _ mn) B.rootK_ne, ordM,
    ord_algebraMap, ord_algebraMap] at tri
  have tri' : min (θ - m) (P.rootMultiplicity x : ℤ) ≤ 1 + γ := by
    dsimp only [θ, m, γ]
    omega
  have k3Pole : k = 3 → aa = 1 → 0 ≤ m → m ≤ 2 * γ - 5 := by
    intro hk ha hm
    have hC5 : (5 : ℤ) ≤ (h.rootMultiplicity x : ℤ) := by omega
    have hB3 : (3 : ℤ) ≤ (b.rootMultiplicity x : ℤ) := by omega
    have hp7 : m + 7 ≤ 2 * (P.rootMultiplicity x : ℤ) := by omega
    have hr9 : 5 * m + 9 ≤ 2 * θ := by omega
    omega
  obtain ⟨gc, gc4, rootForm⟩ := B.rootK_form
  have gcne : gc ≠ 0 := fun z => lc (by rw [← gc4, z, zero_pow (by decide)])
  have gammaEq : γ = aa + 2 * ρ := by
    unfold γ
    rw [rootForm,
      ord_mul _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne)),
      ord_pow _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne),
      ord_mul _ (nz _ (C_ne_zero.mpr gcne)) B.R_ne,
      ord_algebraMap, ord_algebraMap, rootMultiplicity_C]
    simp only [aa, a, ρ, Nat.cast_zero, Nat.cast_ofNat, zero_add]
  have srcEq : yₙ = (if 0 < τ then 1 else 0) := by
    have cl := beta_source_root_classification M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
      B.source_form B.source_derivative x
    by_cases hd : B.d.eval x = 0
    · have pos := (rootMultiplicity_pos B.d_ne).mpr hd
      have vv := ((cl.1 hd).2.2 (locator_root i))
      have tpos : 0 < τ := by
        change (0 : ℤ) < (B.d.rootMultiplicity x : ℤ)
        exact_mod_cast pos
      have y₁ : yₙ = 1 := by change ((B.source.rootMultiplicity x) : ℤ) = 1; rw [vv, Nat.cast_one]
      rw [y₁, ite_eq_left tpos]
    · have ev : B.source.eval x ≠ 0 := by
        rw [B.source_form, eval_add, eval_mul, eval_pow, eval_pow, locator_root i, zero_mul, zero_add]
        exact pow_ne_zero 8 hd
      have t0 : τ = 0 := by
        change ((B.d.rootMultiplicity x) : ℤ) = 0; rw [rootMultiplicity_eq_zero hd, Nat.cast_zero]
      have y₀ : yₙ = 0 := by
        change ((B.source.rootMultiplicity x) : ℤ) = 0; rw [rootMultiplicity_eq_zero ev, Nat.cast_zero]
      rw [y₀, ite_eq_right (by omega)]
  have srcNe : B.source ≠ 0 := by
    intro z
    have d := B.source_derivative
    rw [z, derivative_zero] at d
    exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
  let f₁ := rationalOdd (nativeBetaCoefficient D) / (planeMap B.e) ^ 4
  have f₁n : f₁ ≠ 0 := div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
  have f₁ord := congrArg (ord x) B.wronskian_form
  change ord x (planeMap q) = ord x (f₁ * (planeMap B.d) ^ 4) at f₁ord
  rw [ord_mul _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)), ord_pow _ (nz _ B.d_ne),
    ord_algebraMap, ord_algebraMap] at f₁ord
  have fb : nativeBetaCoefficient D = planeMap a * (planeMap b / planeMap M) := by
    unfold nativeBetaCoefficient a b M
    rw [map_mul, mul_div_assoc]
  have ff := congrArg (ord x) B.coefficient_form
  change ord x (planeMap (C (Ndom.coeff 1)) * nativeBetaCoefficient D) =
    ord x (f₁ ^ 2 * planeMap B.source) at ff
  rw [fb, ord_mul _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
    ord_mul _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)), ord_mul _ (pow_ne_zero 2 f₁n) (nz _ srcNe),
    ord_pow _ f₁n, ord_algebraMap, rootMultiplicity_C, ord_algebraMap, ord_algebraMap] at ff
  have orderSum : 2 * θ = aa + H - yₙ + 8 * τ := by
    norm_num only [Nat.cast_ofNat] at f₁ord ff
    change θ = ord x f₁ + 4 * τ at f₁ord
    change 0 + (aa + H) = 2 * ord x f₁ + yₙ at ff
    omega
  let A₁ := planeMap a * V ^ 4
  let A₂ := planeMap b * V ^ 2
  let A₃ := planeMap a * (planeMap M) ^ 3 * planeMap B.source * B.R ^ 4 / (planeMap B.d) ^ 8
  have A₁n : A₁ ≠ 0 := mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
  have A₂n : A₂ ≠ 0 := mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
  have A₃n : A₃ ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
      (pow_ne_zero 4 B.R_ne))
    (pow_ne_zero 8 (nz _ B.d_ne))
  have sum : planeMap h = A₁ + A₂ + A₃ := by
    simp only [hf, map_add, map_mul, map_pow]
    rw [B.quartic_value]
    unfold A₁ A₂ A₃
    rw [show V ^ 4 = v ^ 4 + (planeMap liftY) ^ 4 from add_pow_char_pow v (planeMap liftY) 2 2,
      show V ^ 2 = v ^ 2 + (planeMap liftY) ^ 2 from add_pow_char v (planeMap liftY) 2]
    dsimp only [a, b, M, v]
    ring
  have aone : ord x A₁ = aa - 4 * m := by
    unfold A₁
    rw [ord_mul _ (nz _ an) (pow_ne_zero 4 Ve), ord_pow _ Ve, ord_algebraMap]
    dsimp only [aa, m]
    ring
  have atwo : ord x A₂ = 1 + H - 2 * m := by
    unfold A₂
    rw [ord_mul _ (nz _ bn) (pow_ne_zero 2 Ve), ord_pow _ Ve, ord_algebraMap, Hform]
    dsimp only [m]
    ring
  have athree : ord x A₃ = aa + 3 + yₙ + 4 * ρ - 8 * τ := by
    unfold A₃
    rw [ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
        (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne)),
      ord_mul _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
        (pow_ne_zero 4 B.R_ne),
      ord_mul _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe),
      ord_mul _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),
      ord_pow _ (nz _ mn), ord_pow _ B.R_ne, ord_pow _ (nz _ B.d_ne),
      ordM, ord_algebraMap, ord_algebraMap, ord_algebraMap]
    dsimp only [aa, yₙ, ρ, τ]
    ring
  have low (u : ℤ) (low : betaUniqueMinimum u (aa - 4 * m) (1 + H - 2 * m) (aa + 3 + yₙ + 4 * ρ - 8 * τ)) :
      ord x (planeMap h) = u := by
    rw [← aone, ← atwo, ← athree] at low
    rcases low with ⟨rfl, e₁, e₂⟩ | ⟨rfl, e₁, e₂⟩ | ⟨rfl, e₁, e₂⟩
    · rw [sum, ord_sum_three_unique_least x A₁n A₂n A₃n e₁ e₂]
    · rw [sum, add_comm A₁ A₂, ord_sum_three_unique_least x A₂n A₁n A₃n e₁ e₂]
    · rw [sum, show A₁ + A₂ + A₃ = A₃ + A₁ + A₂ by ring, ord_sum_three_unique_least x A₃n A₁n A₂n e₁ e₂]
  have deriv (P : Fld[X]) (Pn : P ≠ 0) (n : ℕ) (divides : (X - C x) ^ n * δ ∣ (P * U).derivative)
      (odd : (ord x (planeMap P * V)) % 2 = 1) : (n : ℤ) ≤ ord x (planeMap P * V) - 1 := by
    have der := rational_derivative_odd_order x (mul_ne_zero (nz _ Pn) Ve) odd
    have f : planeMap P * V = planeMap (P * U) / planeMap δ := by rw [Vq, map_mul, mul_div_assoc]
    rw [f] at der ⊢
    have cb := rational_derivative_contact_of_dvd x (P * U) δ dn (derivative_comp_square _) n divides
    exact cb.elim (fun z => (der.1 z).elim) (fun le => by rw [der.2] at le; exact le)
  obtain ⟨dc, db, da⟩ := native_derivative_contacts_of_flat_lift S i small liftY flat jets
  have unique (u : ℤ) (least : betaUniqueMinimum u (aa - 4 * m) (1 + H - 2 * m) (aa + 3 + yₙ + 4 * ρ - 8 * τ)) :
      betaContactConstant k ≤ u ∧ ((u - m) % 2 = 1 → (betaDerivativeConstant k : ℤ) ≤ u - m - 1) := by
    have mu := low u least
    refine ⟨by rw [ord_algebraMap] at mu; omega, ?_⟩
    intro odd
    have prod := ord_mul x (nz _ hn) Ve
    rw [mu] at prod
    have prod' : ord x (planeMap h * V) = u - m := by
      rw [prod]; dsimp only [m]; ring
    have nle : betaDerivativeConstant k ≤ 2 * k := by unfold betaDerivativeConstant; split_ifs <;> omega
    have cb := deriv h hn (betaDerivativeConstant k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
      (by rw [prod']; exact odd)
    rw [prod'] at cb
    exact cb
  have aVOrder : ord x (planeMap a * V) = aa - m := by
    rw [ord_mul x (nz _ an) Ve, ord_algebraMap]; dsimp only [aa, m]; ring
  have bVOrder : ord x (planeMap b * V) = 1 + H - m := by
    rw [ord_mul x (nz _ bn) Ve, ord_algebraMap, Hform]; dsimp only [m]; ring
  have ap : aa - m < 0 → (aa - m) % 2 = 0 := by
    intro lt; by_contra! contra
    have odd : (aa - m) % 2 = 1 := by omega
    have hh := deriv a an (2 * k - 4) da (by rw [aVOrder]; exact odd)
    rw [aVOrder] at hh; omega
  have bp : 1 + H - m < 0 → (1 + H - m) % 2 = 0 := by
    intro lt; by_contra! contra
    have odd : (1 + H - m) % 2 = 1 := by omega
    have hh := deriv b bn (2 * k - 2) db (by rw [bVOrder]; exact odd)
    rw [bVOrder] at hh; omega
  have bh : 2 ≤ k → (1 + H - m) % 2 = 1 → 2 ≤ H - m := by
    intro hi odd
    have hh := deriv b bn (2 * k - 2) db (by rw [bVOrder]; exact odd)
    rw [bVOrder] at hh; omega
  have aaNon : 0 ≤ aa := Int.natCast_nonneg _
  have τNon : 0 ≤ τ := Int.natCast_nonneg _
  have θNon : 0 ≤ θ := Int.natCast_nonneg _
  have hlo : -1 ≤ H := by rw [Hform]; omega
  have bounds := determinant_node_bounds_local k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
    aaNon hlo Hhigh τNon srcEq gammaEq pContact rContact tri'
    (fun h₁ h₂ => (unique _ (Or.inr (Or.inr ⟨rfl, h₁, h₂⟩))).1)
  have signed : min ((m + betaContactConstant k + 1) / 2) (θ - m) ≤ 1 + γ :=
    min_half_le pContact tri'
  have source : planeMap B.source = planeMap M * (planeMap B.e) ^ 8 + (planeMap B.d) ^ 8 := by
    simpa only [M, map_add, map_mul, map_pow] using congrArg planeMap B.source_form
  have full : planeMap h = planeMap a * V ^ 4 + planeMap b * V ^ 2 +
      planeMap a * (planeMap M) ^ 3 * (planeMap M * (planeMap B.e) ^ 8 + (planeMap B.d) ^ 8) *
        B.R ^ 4 / (planeMap B.d) ^ 8 := by
    simpa only [A₁, A₂, A₃, source] using sum
  have co : betaContactConstant k ≤ ord x (planeMap h) := by rw [ord_algebraMap]; exact c0
  have offRoot (order0 : τ = 0) (pole : ρ < 0) : 20 * (-ρ) ≤ 7 * aa + betaNodePoleAllowance k := by
    have yo : yₙ = 0 := by simp [srcEq, order0]
    have wr : 5 * (-ord x V) + betaWronskianConstant k ≤ ord x (planeMap a) + ord x (planeMap b) - 1 := by
      rw [ord_algebraMap, ord_algebraMap]
      change 5 * m + betaWronskianConstant k ≤ aa + (b.rootMultiplicity x : ℤ) - 1
      omega
    have both := beta_original_off_numerator_pole x (planeMap a) (planeMap b) (planeMap h) V
      (planeMap M) (planeMap B.d) (planeMap B.e) B.R (betaContactConstant k) (betaWronskianConstant k)
      (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
    rw [ord_algebraMap, ord_algebraMap] at both
    change 4 * (-ρ) + betaContactConstant k - 3 ≤ aa ∨
      20 * (-ρ) ≤ 7 * aa - 3 * ((b.rootMultiplicity x : ℤ) - 1) + 10 - 2 * betaWronskianConstant k at both
    rw [← Hform] at both
    unfold betaContactConstant betaWronskianConstant at both
    unfold betaNodePoleAllowance
    split_ifs at both ⊢ with high one
    · have := Hhigh high; omega
    · omega
    · omega
  exact ⟨liftY, flat, jets, Ve,
    ⟨aaNon, hlo, Hhigh, τNon, srcEq, θNon, orderSum, gammaEq,
      bounds.1, bounds.2.1, bounds.2.2, signed, rContact, ap, bp, bh, unique, offRoot⟩,
    Hthree, k3Pole⟩

/-! ### Section 2: Local integer inequalities for `L_min`, `4 ∣ H`, and `H ≤ 2` -/

def betaNodeIndicator (k : ℕ) : ℤ :=
  if k = 0 then 13 else if k = 1 then 8 else if k = 3 then -10 else 0

def betaD (a ρ τ : ℤ) : ℤ := 8 * a + 20 * ρ - 8 * τ

def betaNodeL (k : ℕ) (a ρ τ : ℤ) : ℤ := betaD a ρ τ + betaNodeIndicator k

theorem local_node_lower {k : ℕ} {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk : k ≤ 3)
    (hk3_pos : k = 3 → a = 1 ∧ 0 < ρ)
    (hk3_H : k = 3 → 2 ≤ H)
    (hk3_pole : k = 3 → a = 1 → 0 ≤ m → m ≤ 2 * γ - 5) :
    0 ≤ betaNodeL k a ρ τ ∧
    (k = 0 → 1 ≤ betaNodeL k a ρ τ) ∧
    (k = 3 → 6 ≤ betaNodeL k a ρ τ) ∧
    (τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ) := by
  have ha := B.leading_nonnegative
  have hH := B.middle_lower
  have hτ := B.numerator_order
  have hy := B.source_order
  have hθ := B.wronskian_order
  have hγ := B.determinant_order
  have hw := B.middle_wronskian_contact
  unfold betaNodeL betaD betaNodeIndicator
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hy0 : yₙ = 0 := by simpa using hy
    interval_cases k
    · by_cases hρ : ρ < 0
      · have hp := B.off_numerator_pole rfl hρ
        norm_num [betaNodePoleAllowance] at hp
        by_cases ha5 : 5 ≤ a
        · omega
        · interval_cases a <;> omega
      · omega
    · by_cases hρ : ρ < 0
      · have hp := B.off_numerator_pole rfl hρ
        norm_num [betaNodePoleAllowance] at hp
        by_cases ha5 : 5 ≤ a
        · omega
        · interval_cases a <;> omega
      · omega
    · by_cases hρ : ρ < 0
      · have hp := B.off_numerator_pole rfl hρ
        norm_num [betaNodePoleAllowance] at hp
        by_cases ha5 : 5 ≤ a
        · omega
        · interval_cases a <;> omega
      · omega
    · obtain ⟨ha1, hρp⟩ := hk3_pos rfl
      omega
  · have hτp : 0 < τ := by omega
    have hy1 : yₙ = 1 := by rw [hy, ite_eq_left hτp]
    have halt := B.third_term_alternative
    rw [hy1] at halt hθ
    interval_cases k
    · norm_num [betaContactConstant, betaWronskianConstant] at halt hw
      rcases halt with h1 | h2 | h3
      · by_cases hm : 0 ≤ m
        · have hp := B.plane_pole hm
          norm_num [betaContactConstant] at hp
          omega
        · omega
      · omega
      · omega
    · norm_num [betaContactConstant, betaWronskianConstant] at halt hw
      rcases halt with h1 | h2 | h3
      · by_cases hm : 0 ≤ m
        · have hp := B.plane_pole hm
          norm_num [betaContactConstant] at hp
          omega
        · omega
      · omega
      · omega
    · have hH0 : 0 ≤ H := B.middle_high (by omega)
      norm_num [betaContactConstant, betaWronskianConstant] at halt hw
      rcases halt with h1 | h2 | h3
      · by_cases hm : 0 ≤ m
        · have hp := B.plane_pole hm
          norm_num [betaContactConstant] at hp
          omega
        · omega
      · omega
      · omega
    · obtain ⟨ha1, hρp⟩ := hk3_pos rfl
      have hH2 : 2 ≤ H := hk3_H rfl
      norm_num [betaContactConstant, betaWronskianConstant] at halt hw
      rcases halt with h1 | h2 | h3
      · by_cases hm : 0 ≤ m
        · have hp := hk3_pole rfl ha1 hm
          omega
        · omega
      · omega
      · omega

theorem local_exterior_lower {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ τ yₙ θ γ m)
    (hpole : τ = 0 → ρ < 0 → BetaExteriorPoleClass a H ρ yₙ) :
    0 ≤ betaD a ρ τ ∧
    (τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ) ∧
    (0 < τ → betaD a ρ τ = 0 → a % 2 = 1 → ρ ≤ -2 ∧ 7 ≤ a ∧ (4 ∣ τ → 19 ≤ a)) := by
  have ha := B.leading_nonnegative
  have hH := B.middle_nonnegative
  have hτ := B.numerator_nonnegative
  have hy := B.source_order
  have hγ := B.determinant_order
  have hθ := B.wronskian_order
  have hm := B.pole_nonnegative
  have hγ0 := B.determinant_regular
  have hp := B.plane_pole
  have hw := B.middle_wronskian_contact
  have halt := B.minimum_alternative
  unfold betaD
  by_cases hτ0 : τ = 0
  · subst hτ0
    refine ⟨?_, ?_, fun h => by omega⟩
    · by_cases hρ : ρ < 0
      · rcases hpole rfl hρ with h1 | ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
      · omega
    · intro _ hodd
      by_cases hρ : ρ < 0
      · rcases hpole rfl hρ with h1 | ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
      · omega
  · have hτp : 0 < τ := by omega
    have hy0 : yₙ = 0 := B.source_unit_at_denominator_root hτp
    rw [hy0] at hθ halt
    have hD0 : 0 ≤ 8 * a + 20 * ρ - 8 * τ := by
      rcases halt with h1 | h2 | h3 <;> omega
    refine ⟨hD0, fun h => by omega, ?_⟩
    intro _ heq hodd
    have hcase1 : 2 * τ - ρ ≤ m := by
      rcases halt with h1 | h2 | h3
      · exact h1
      · omega
      · omega
    have hm_eq : m = 2 * a + 4 * ρ := by omega
    have ha_ge : m + 1 ≤ a := by
      by_contra! hlt
      have hne : a ≠ m := by omega
      have hpar := B.leading_parity (by omega)
      omega
    have hρ_le : ρ ≤ -2 := by omega
    have ha7 : 7 ≤ a := by omega
    refine ⟨hρ_le, ha7, ?_⟩
    rintro ⟨q, hq⟩
    by_cases hρ6 : ρ ≤ -6
    · omega
    · interval_cases ρ <;> omega

theorem local_node_4dvd {k : ℕ} {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk : k ≤ 3)
    (hk3_pos : k = 3 → a = 1 ∧ 0 < ρ)
    (hk3_H : k = 3 → 2 ≤ H)
    (hk3_pole : k = 3 → a = 1 → 0 ≤ m → m ≤ 2 * γ - 5) :
    19 * (a % 2) ≤ 18 * betaNodeL k a ρ τ + 18 * yₙ + a := by
  obtain ⟨hL0, _, _, hLodd⟩ := local_node_lower B hk hk3_pos hk3_H hk3_pole
  have ha := B.leading_nonnegative
  have hτ := B.numerator_order
  have hy := B.source_order
  by_cases hτ0 : τ = 0
  · by_cases hodd : a % 2 = 1
    · have := hLodd hτ0 hodd; rw [hy, ite_eq_right (by omega)]; omega
    · rw [hy, ite_eq_right (by omega)]; omega
  · rw [hy, ite_eq_left (by omega)]; omega

theorem local_exterior_4dvd {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ τ yₙ θ γ m)
    (hpole : τ = 0 → ρ < 0 → BetaExteriorPoleClass a H ρ yₙ)
    (hdvd : 4 ∣ τ) :
    19 * (a % 2) ≤ 18 * betaD a ρ τ + 18 * yₙ + a := by
  obtain ⟨hD0, hDodd, hDeq⟩ := local_exterior_lower B hpole
  have ha := B.leading_nonnegative
  have hτ := B.numerator_nonnegative
  have hy := B.source_order
  by_cases hodd : a % 2 = 1
  · by_cases hτ0 : τ = 0
    · have := hDodd hτ0 hodd; omega
    · by_cases hDe : betaD a ρ τ = 0
      · have h19 := (hDeq (by omega) hDe hodd).2.2 hdvd
        omega
      · omega
  · omega

theorem local_node_Hle2 {k : ℕ} {a H ρ τ yₙ θ γ m H0 : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk : k ≤ 3)
    (hk3_pos : k = 3 → a = 1 ∧ 0 < ρ)
    (hk3_H : k = 3 → 2 ≤ H)
    (hk3_pole : k = 3 → a = 1 → 0 ≤ m → m ≤ 2 * γ - 5)
    (hH1 : 1 ≤ H0) (hH2 : H0 ≤ 2) (hdvd : H0 ∣ τ) :
    5 * ρ - 4 * max 0 (τ - H0) ≤ 10 * betaNodeL k a ρ τ + 9 * yₙ - 9 * (a % 2) := by
  obtain ⟨hL0, hk0, hk3, hLodd⟩ := local_node_lower B hk hk3_pos hk3_H hk3_pole
  have ha := B.leading_nonnegative
  have hτ := B.numerator_order
  have hy := B.source_order
  rcases hdvd with ⟨q, hq⟩
  by_cases hρ : ρ ≤ 0
  · by_cases hτ0 : τ = 0
    · rw [hy, ite_eq_right (by omega)]
      by_cases hodd : a % 2 = 1
      · have := hLodd hτ0 hodd; omega
      · omega
    · rw [hy, ite_eq_left (by omega)]
      omega
  · by_cases hbig : 2 * H0 ≤ τ
    · have hτp : 0 < τ := by omega
      rw [hy, ite_eq_left hτp]
      by_cases hk3e : k = 3
      · obtain ⟨ha1, _⟩ := hk3_pos hk3e
        have hL6 := hk3 hk3e
        unfold betaNodeL betaD betaNodeIndicator at hL6 ⊢
        rw [hk3e] at hL6 ⊢
        norm_num at hL6 ⊢
        omega
      · have hDL : betaD a ρ τ ≤ betaNodeL k a ρ τ := by
          unfold betaNodeL betaNodeIndicator
          interval_cases k <;> omega
        unfold betaD at hDL
        omega
    · have hτle : τ = 0 ∨ τ = H0 := by
        have hq0 : 0 ≤ q := by nlinarith
        have hq1 : q ≤ 1 := by nlinarith
        interval_cases q <;> omega
      rcases hτle with hτ0 | hτH
      · rw [hy, ite_eq_right (by omega)]
        unfold betaNodeL betaD betaNodeIndicator at hL0 hk0 hk3 ⊢
        interval_cases k
        · omega
        · omega
        · omega
        · obtain ⟨ha1, _⟩ := hk3_pos rfl
          omega
      · have hτp : 0 < τ := by omega
        rw [hy, ite_eq_left hτp]
        unfold betaNodeL betaD betaNodeIndicator at hL0 hk0 hk3 ⊢
        interval_cases k
        · omega
        · omega
        · omega
        · obtain ⟨ha1, _⟩ := hk3_pos rfl
          have hL6 := hk3 rfl
          omega

theorem local_exterior_Hle2 {a H ρ τ yₙ θ γ m H0 : ℤ}
    (B : BetaExteriorOrders a H ρ τ yₙ θ γ m)
    (hpole : τ = 0 → ρ < 0 → BetaExteriorPoleClass a H ρ yₙ)
    (hH1 : 1 ≤ H0) (hH2 : H0 ≤ 2) (hdvd : H0 ∣ τ) :
    5 * ρ - 4 * max 0 (τ - H0) ≤ 10 * betaD a ρ τ + 9 * yₙ - 9 * (a % 2) := by
  obtain ⟨hD0, hDodd, hDeq⟩ := local_exterior_lower B hpole
  have ha := B.leading_nonnegative
  have hτ := B.numerator_nonnegative
  have hy := B.source_order
  rcases hdvd with ⟨q, hq⟩
  by_cases hρ : ρ ≤ 0
  · by_cases hodd : a % 2 = 1
    · by_cases hτ0 : τ = 0
      · have := hDodd hτ0 hodd; omega
      · by_cases hDe : betaD a ρ τ = 0
        · have hρ2 := (hDeq (by omega) hDe hodd).1
          omega
        · omega
    · omega
  · by_cases hbig : 2 * H0 ≤ τ
    · by_cases hodd : a % 2 = 1
      · by_cases hDe : betaD a ρ τ = 0
        · have hρ2 := (hDeq (by omega) hDe hodd).1
          omega
        · unfold betaD at hD0 hDe ⊢
          omega
      · unfold betaD at hD0 ⊢
        omega
    · have hτle : τ = 0 ∨ τ = H0 := by
        have hq0 : 0 ≤ q := by nlinarith
        have hq1 : q ≤ 1 := by nlinarith
        interval_cases q <;> omega
      rcases hτle with hτ0 | hτH
      · unfold betaD at hD0 ⊢
        omega
      · unfold betaD at hD0 ⊢
        omega

/-! ### Section 3: Exact scalar elimination (`U = 8α + 20r + Y - 8e ≤ 8t - 24`) -/

/-- Excess weight `t = W_F - 5242874` (definitionally equal to `betaWeight D`). -/
abbrev betaWeight (D : KerD45Data) : ℤ := (D.W_F : ℤ) - 5242874

private theorem signed_degree_links {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0) :
    let kd := mkKerD45KData S p0 m21
    1048576 + (betaFirstDegree data : ℚ) + 4 * data.e.natDegree =
      5 * (S.p.natDegree : ℚ) - 2 * S.D1.natDegree + kd.K1.natDegree + kd.Lam1.natDegree ∧
    ((D.gj 2).natDegree : ℚ) + 2 * (spatialDegree data.R : ℚ) =
      S.p.natDegree + kd.Lam1.natDegree + kd.M0s.natDegree - 2097152 := by
  have w := native_beta_table4B_signed_degree_links data p0 m21 G.qNonzero G.pSquare G.qSquare G.rSquare
  dsimp only at w ⊢
  rw [natDegree_comp_X_sq, show 2 * S.p.natDegree / 2 = S.p.natDegree by omega, ← S.D1_natDegree] at w
  have qI : (q.natDegree : ℤ) = 1048576 + betaFirstDegree data + 4 * data.e.natDegree := data.degree_wronskian
  have qQ := congrArg (fun x : ℤ => (x : ℚ)) qI
  have qL : (q.natDegree : ℚ) + 2 * S.D1.natDegree =
      5 * (S.p.natDegree : ℚ) + (mkKerD45KData S p0 m21).K1.natDegree +
        (mkKerD45KData S p0 m21).Lam1.natDegree := by exact_mod_cast w.1
  have rL := congrArg (fun x : ℤ => (x : ℚ)) w.2
  have rQ := congrArg (fun x : ℤ => (x : ℚ)) data.degree_rootK
  push_cast at qQ rL rQ
  exact ⟨by linarith only [qQ, qL], by linarith only [rQ, rL]⟩

theorem beta_scalar_U_bound {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0) :
    8 * ((D.gj 2).natDegree : ℤ) + 20 * spatialDegree data.R +
      (data.source.natDegree : ℤ) - 8 * (data.e.natDegree : ℤ) ≤ 8 * betaWeight D - 24 ∧
    ((D.gj 2).natDegree : ℤ) ≤ betaWeight D := by
  let kd := mkKerD45KData S p0 m21
  obtain ⟨hlink1, hlink2⟩ := signed_degree_links data G p0 m21
  have hcsInt := data.degree_coefficient_source G.middle
  have hcsQ : ((D.gj 2).natDegree : ℚ) + (D.gj 1).natDegree - 2097152 =
      2 * (betaFirstDegree data : ℚ) + data.source.natDegree := by
    have := congrArg (fun x : ℤ => (x : ℚ)) hcsInt
    push_cast at this
    exact this
  have hg1Q : ((D.gj 1).natDegree : ℚ) = 2 * (kd.K1.natDegree : ℚ) + kd.g2t.natDegree := by
    exact_mod_cast kd.natDegree_g1_eq
  have hResY_eqQ : (D.ResY.natDegree : ℚ) =
      4 * (S.D1.natDegree : ℚ) + 8 * (kd.Lam1.natDegree : ℚ) +
        10 * (kd.M0s.natDegree : ℚ) + kd.g2t.natDegree := by
    exact_mod_cast kd.natDegree_ResY_eq
  have h5 : 5 * wY ≤ D.W_F + 1 := by
    have h := D.hWF_lo
    change 5242875 ≤ D.W_F + 1 at h
    norm_num [wY]
    omega
  have h20 : 20 * wY ≤ 8 * D.W_F := by
    norm_num [wY] at h5 ⊢
    omega
  have hResY_hiZ : (D.ResY.natDegree : ℤ) ≤ 8 * (D.W_F : ℤ) - 20 * (wY : ℤ) + 4 + ((D.gj 2).natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr D.natDegree_ResY_le_col1
    simp only [Nat.cast_add, Nat.cast_sub h20, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  have hResY_hiQ : (D.ResY.natDegree : ℚ) ≤ 8 * (D.W_F : ℚ) - 20971500 + 4 + ((D.gj 2).natDegree : ℚ) := by
    have := (Int.cast_le (R := ℚ)).mpr hResY_hiZ
    push_cast [show wY = 1048575 by rfl] at this
    exact this
  have hUQ : 8 * ((D.gj 2).natDegree : ℚ) + 20 * (spatialDegree data.R : ℚ) +
      (data.source.natDegree : ℚ) - 8 * (data.e.natDegree : ℚ) ≤
      8 * ((D.W_F : ℚ) - 5242874) - 24 := by
    change 1048576 + (betaFirstDegree data : ℚ) + 4 * data.e.natDegree =
      5 * (S.p.natDegree : ℚ) - 2 * S.D1.natDegree + kd.K1.natDegree + kd.Lam1.natDegree at hlink1
    change ((D.gj 2).natDegree : ℚ) + 2 * (spatialDegree data.R : ℚ) =
      S.p.natDegree + kd.Lam1.natDegree + kd.M0s.natDegree - 2097152 at hlink2
    linarith only [hlink1, hlink2, hcsQ, hg1Q, hResY_eqQ, hResY_hiQ]
  have hU : 8 * ((D.gj 2).natDegree : ℤ) + 20 * spatialDegree data.R +
      (data.source.natDegree : ℤ) - 8 * (data.e.natDegree : ℤ) ≤ 8 * betaWeight D - 24 := by
    unfold betaWeight
    exact_mod_cast hUQ
  have hα : ((D.gj 2).natDegree : ℤ) ≤ betaWeight D := by
    have h := D.natDegree_gj_le 2
    change (D.gj 2).natDegree ≤ D.W_F + 1 - 5 * 1048575 at h
    unfold betaWeight
    have hlo : 5242875 ≤ D.W_F + 1 := D.hWF_lo
    omega
  exact ⟨hU, hα⟩

/-! ### Section 4: Global finite-set summation & main Beta inequalities -/

private noncomputable def betaPlaceSet {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) : Finset L :=
  (Finset.univ : Finset I).map nativeDomainEmbedding ∪
  betaRoots data ∪
  ((D.gj 2).map jK).roots.toFinset ∪
  (data.source.map jK).roots.toFinset ∪
  (ratModel (extend jK data.R)).num.roots.toFinset ∪
  (ratModel (extend jK data.R)).denom.roots.toFinset

private theorem betaPlaceSet_sums {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) :
    let s := betaPlaceSet data
    (∑ x ∈ s, leadingOrder D x) = ((D.gj 2).natDegree : ℤ) ∧
    (∑ x ∈ s, ROrder data x) = spatialDegree data.R ∧
    (∑ x ∈ s, tauOrder data x) = 262144 + (data.e.natDegree : ℤ) ∧
    (∑ x ∈ s, sourceOrder data x) ≤ (data.source.natDegree : ℤ) ∧
    (∑ x ∈ s, leadingOrder D x % 2) = ((denominator (D.gj 2)).natDegree : ℤ) := by
  intro s
  have hlead_sub : ((D.gj 2).map jK).roots.toFinset ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have hbeta_sub : betaRoots data ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hnum_sub : (ratModel (extend jK data.R)).num.roots.toFinset ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inr hx)
  have hden_sub : (ratModel (extend jK data.R)).denom.roots.toFinset ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inr hx
  have hsum_a : (∑ x ∈ s, leadingOrder D x) = ((D.gj 2).natDegree : ℤ) := by
    have h := sum_multiplicities_eq_degree ((D.gj 2).map jK) s hlead_sub
    rw [natDegree_map_eq_of_injective (jK).injective] at h
    simp only [leadingOrder, ← Nat.cast_sum]
    exact_mod_cast h
  have hsum_r : (∑ x ∈ s, ROrder data x) = spatialDegree data.R := by
    have h := sum_ord_eq_intDegree (extend jK data.R) s hnum_sub hden_sub
    change (∑ x ∈ s, ROrder data x) = spatialDegree (extend jK data.R) at h
    rw [spatialDegree_extend jK _ data.R_ne] at h
    exact h
  have hsum_τ : (∑ x ∈ s, tauOrder data x) = 262144 + (data.e.natDegree : ℤ) := by
    have hsub : ∑ x ∈ betaRoots data, tauOrder data x = ∑ x ∈ s, tauOrder data x := by
      apply Finset.sum_subset hbeta_sub
      intro x _ hnb
      have h0 : ¬ 0 < tauOrder data x := fun hp => hnb ((mem_betaRoots data x).mpr hp)
      have hnn : 0 ≤ tauOrder data x := by unfold tauOrder; exact Int.natCast_nonneg _
      omega
    rw [← hsub, tau_exact_degree data]
    exact_mod_cast data.degree_d
  have hsum_y : (∑ x ∈ s, sourceOrder data x) ≤ (data.source.natDegree : ℤ) := by
    have h := sum_multiplicities_le_degree (data.source.map jK) s
    rw [natDegree_map_eq_of_injective (jK).injective] at h
    simp only [sourceOrder, ← Nat.cast_sum]
    exact_mod_cast h
  have hsum_o : (∑ x ∈ s, leadingOrder D x % 2) = ((denominator (D.gj 2)).natDegree : ℤ) := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero s hlead_sub
    have hcast : ∀ x : L, leadingOrder D x % 2 = (((((D.gj 2).map jK).rootMultiplicity x % 2 : ℕ) : ℤ)) := by
      intro x
      unfold leadingOrder
      exact (Int.natCast_emod _ 2).symm
    simp_rw [hcast]
    rw [← Nat.cast_sum, ← h]
  exact ⟨hsum_a, hsum_r, hsum_τ, hsum_y, hsum_o⟩

private theorem sum_node_indicator (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) :
    (∑ i : I, betaNodeIndicator (D.k i)) = 13 * (D.n0 : ℤ) + 8 * (D.n1 : ℤ) - 10 * (D.n3 : ℤ) := by
  have hterm (i : I) : betaNodeIndicator (D.k i) =
      (if D.k i = 0 then (13 : ℤ) else 0) +
      (if D.k i = 1 then (8 : ℤ) else 0) +
      (if 3 ≤ D.k i then (-10 : ℤ) else 0) := by
    have := cap i
    unfold betaNodeIndicator
    interval_cases h : D.k i <;> decide
  have hc0 : (Finset.univ.filter fun i : I => D.k i = 0).card = D.n0 := by
    unfold KerD45Data.n0; congr 1
  have hc1 : (Finset.univ.filter fun i : I => D.k i = 1).card = D.n1 := by
    unfold KerD45Data.n1; congr 1
  have hc3 : (Finset.univ.filter fun i : I => 3 ≤ D.k i).card = D.n3 := by
    unfold KerD45Data.n3; congr 1
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, hc0, hc1, hc3]
  simp only [nsmul_eq_mul]
  ring

private theorem node_source_mapped {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (i : I) :
    sourceOrder data (nativeDomainEmbedding i) = (data.source.rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) := by
  unfold sourceOrder
  rw [show nativeDomainEmbedding i = jK (BinaryIRSProfile.domain i) from rfl,
    ← eq_rootMultiplicity_map (jK).injective]

private theorem derivative_excess_int {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) :
    8 * (∑ x ∈ betaPlaceSet data, max 0 (tauOrder data x - (F.order : ℤ))) ≤
      8 * (data.e.natDegree : ℤ) + (data.source.natDegree : ℤ) := by
  have hbeta_sub : betaRoots data ⊆ betaPlaceSet data := by
    intro x hx
    simp only [betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hsum_eq : (∑ x ∈ betaPlaceSet data, max 0 (tauOrder data x - (F.order : ℤ))) =
      ∑ x ∈ betaRoots data, (tauOrder data x - (F.order : ℤ)) := by
    rw [← Finset.sum_subset hbeta_sub]
    · apply Finset.sum_congr rfl
      intro x hx
      have hpos : 0 < tauOrder data x := (mem_betaRoots data x).mp hx
      rcases F.order_divides x with ⟨q, hq⟩
      have hHpos : (0 : ℤ) < F.order := by exact_mod_cast F.order_pos
      have hq1 : 1 ≤ q := by nlinarith
      have hge : (F.order : ℤ) ≤ tauOrder data x := by nlinarith
      exact max_eq_right (by omega)
    · intro x _ hnb
      have h0 : ¬ 0 < tauOrder data x := fun hp => hnb ((mem_betaRoots data x).mpr hp)
      have hnn : 0 ≤ tauOrder data x := by unfold tauOrder; exact Int.natCast_nonneg _
      have hHpos : (0 : ℤ) < F.order := by exact_mod_cast F.order_pos
      exact max_eq_left (by omega)
  rw [hsum_eq]
  have hbud := F.derivative_excess_budget
  have hHpos : (0 : ℚ) < (F.order : ℚ) := by exact_mod_cast F.order_pos
  have hHne : (F.order : ℚ) ≠ 0 := ne_of_gt hHpos
  have h8H : (0 : ℚ) < 8 * (F.order : ℚ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbud h8H.le
  have hlhs : 8 * (F.order : ℚ) * (∑ x ∈ betaRoots data, ((tauOrder data x : ℚ) / (F.order : ℚ) - 1)) =
      8 * (∑ x ∈ betaRoots data, ((tauOrder data x : ℚ) - (F.order : ℚ))) := by
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    field_simp [hHne]
  have hrhs : 8 * (F.order : ℚ) *
      ((data.e.natDegree : ℚ) / (F.order : ℚ) + (data.source.natDegree : ℚ) / (8 * (F.order : ℚ))) =
      8 * (data.e.natDegree : ℚ) + (data.source.natDegree : ℚ) := by
    field_simp [hHne]
  rw [hlhs, hrhs] at hmul
  have hcast : (8 * (∑ x ∈ betaRoots data, (tauOrder data x - (F.order : ℤ))) : ℚ) ≤
      (8 * (data.e.natDegree : ℤ) + (data.source.natDegree : ℤ) : ℚ) := by
    push_cast
    exact hmul
  exact_mod_cast hcast

/-- Sharp global Beta inequality for `4 ∣ H` (`H = F.order = 2^F.j`, i.e., `F.j ≥ 2`). -/
theorem beta_direct_4_dvd_H_sharp {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (cap : ∀ i, D.k i ≤ 3)
    (prim : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (F : NativeRootLevel data) (h4 : 4 ∣ F.order) :
    144 * 262144 + 19 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      145 * betaWeight D - 432 + 234 * (D.n0 : ℤ) + 144 * (D.n1 : ℤ) - 180 * (D.n3 : ℤ) := by
  let s := betaPlaceSet data
  let nodes : Finset L := (Finset.univ : Finset I).map nativeDomainEmbedding
  let ext : Finset L := s \ nodes
  have hnodes_sub : nodes ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union : nodes ∪ ext = s := Finset.union_sdiff_of_subset hnodes_sub
  have hdisj : Disjoint nodes ext := Finset.disjoint_sdiff
  have hnode_pt (i : I) :
      19 * (leadingOrder D (nativeDomainEmbedding i) % 2) ≤
        18 * betaNodeL (D.k i) (leadingOrder D (nativeDomainEmbedding i))
          (ROrder data (nativeDomainEmbedding i)) (tauOrder data (nativeDomainEmbedding i)) +
        18 * sourceOrder data (nativeDomainEmbedding i) +
        leadingOrder D (nativeDomainEmbedding i) := by
    obtain ⟨liftY, _, _, _, row, hH3, hpole3⟩ :=
      native_beta_node_orders_k3 data i ((cap i).trans (by decide))
        G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    have hk3_pos (hk : D.k i = 3) :
        ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) = 1 ∧
        0 < ord (BinaryIRSProfile.domain i) data.R :=
      native_positive_at_three data G i hk (prim i hk)
    have hloc := local_node_4dvd row (cap i) hk3_pos hH3 hpole3
    rw [node_leading_mapped, node_rOrder_mapped, node_tau_mapped, node_source_mapped]
    exact hloc
  have hext_pt (x : L) (hx : x ∈ ext) :
      19 * (leadingOrder D x % 2) ≤
        18 * betaD (leadingOrder D x) (ROrder data x) (tauOrder data x) +
        18 * sourceOrder data x + leadingOrder D x := by
    have hout : Outside x := by
      intro i hi
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨_, _, row, hpole⟩ :=
      native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x hout
    have h4Z : (4 : ℤ) ∣ (F.order : ℤ) := by exact_mod_cast h4
    have hdvd : (4 : ℤ) ∣ tauOrder data x := h4Z.trans (F.order_divides x)
    have hpole' : tauOrder data x = 0 → ROrder data x < 0 →
        BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x) := by
      intro ht hr
      have ht0 : (data.d.map jK).rootMultiplicity x = 0 := by
        unfold tauOrder at ht; exact_mod_cast ht
      exact hpole ht0 hr
    exact local_exterior_4dvd row hpole' hdvd
  have hsum_nodes := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hnode_pt i)
  have hsum_ext := Finset.sum_le_sum (s := ext) hext_pt
  have hsum_all :
      (∑ x ∈ s, 19 * (leadingOrder D x % 2)) ≤
        (∑ x ∈ s, (18 * betaD (leadingOrder D x) (ROrder data x) (tauOrder data x) +
          18 * sourceOrder data x + leadingOrder D x)) +
        18 * (∑ i : I, betaNodeIndicator (D.k i)) := by
    rw [← hs_union, Finset.sum_union hdisj, Finset.sum_union hdisj,
      Finset.sum_map, Finset.sum_map]
    simp only [betaNodeL, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_nodes hsum_ext ⊢
    linarith only [hsum_nodes, hsum_ext]
  obtain ⟨hsa, hsr, hsτ, hsy, hso⟩ := betaPlaceSet_sums data
  have hind := sum_node_indicator D cap
  obtain ⟨hU, hα⟩ := beta_scalar_U_bound data G p0 m21
  simp only [betaD, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum_all
  rw [hsa, hsr, hsτ, hso, hind] at hsum_all
  linarith only [hsum_all, hsy, hU, hα]

/-- Global Beta inequality for `4 ∣ H` (`finding-1.md` exact form). -/
theorem beta_direct_4_dvd_H {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (cap : ∀ i, D.k i ≤ 3)
    (prim : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (F : NativeRootLevel data) (h4 : 4 ∣ F.order) :
    144 * 262144 + 19 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      145 * betaWeight D + 288 + 234 * (D.n0 : ℤ) + 144 * (D.n1 : ℤ) - 180 * (D.n3 : ℤ) := by
  have h := beta_direct_4_dvd_H_sharp data G p0 m21 cap prim F h4
  omega

private theorem four_local {k : ℕ} {a ρ τ : ℤ} (hk : k ≤ 3)
    (ha : 0 ≤ a) (ht : 0 ≤ τ) (hd : 4 ∣ τ)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ) :
    17 * (a % 2) ≤ 4 * betaD a ρ τ + 2 * τ + a + 5 * betaNodeIndicator k := by
  unfold betaNodeL betaD at *
  by_cases hτ : τ = 0
  · by_cases hh : a % 2 = 1
    · have hpos := ho hτ hh
      interval_cases k <;> norm_num [betaNodeIndicator] at hL h0 h3 hpos ⊢
      · omega
      · have hge : 4 ≤ 8 * a + 20 * ρ - 8 * τ + 8 := by omega
        omega
      · have hge : 4 ≤ 8 * a + 20 * ρ - 8 * τ := by omega
        omega
      · by_cases he : a = 1 <;> omega
    · interval_cases k <;> norm_num [betaNodeIndicator] at hL h0 h3 ho ⊢ <;> omega
  by_cases hτ4 : τ = 4
  · subst τ
    interval_cases k <;> norm_num [betaNodeIndicator] at hL h0 h3 ho ⊢
    · omega
    · omega
    · by_cases hh : 9 ≤ a
      · omega
      interval_cases a <;> omega
    · omega
  interval_cases k <;> norm_num [betaNodeIndicator] at hL h0 h3 ho ⊢ <;> omega

theorem beta_four_order_mass {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (cap : ∀ i, D.k i ≤ 3)
    (prim : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (F : NativeRootLevel data) (h4 : 4 ∣ F.order) :
    30 * 262144 + 17 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      33 * betaWeight D + 65 * (D.n0 : ℤ) + 40 * (D.n1 : ℤ) - 50 * (D.n3 : ℤ) := by
  let s := betaPlaceSet data
  let nodes : Finset L := (Finset.univ : Finset I).map nativeDomainEmbedding
  let ext : Finset L := s \ nodes
  have hnodes_sub : nodes ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union : nodes ∪ ext = s := Finset.union_sdiff_of_subset hnodes_sub
  have hdisj : Disjoint nodes ext := Finset.disjoint_sdiff
  have hnode_pt (i : I) :
      17 * (leadingOrder D (nativeDomainEmbedding i) % 2) ≤
        4 * betaD (leadingOrder D (nativeDomainEmbedding i))
          (ROrder data (nativeDomainEmbedding i)) (tauOrder data (nativeDomainEmbedding i)) +
        2 * tauOrder data (nativeDomainEmbedding i) + leadingOrder D (nativeDomainEmbedding i) +
        5 * betaNodeIndicator (D.k i) := by
    obtain ⟨liftY, _, _, _, row, hH3, hpole3⟩ :=
      native_beta_node_orders_k3 data i ((cap i).trans (by decide))
        G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    have hk3_pos (hk : D.k i = 3) :
        ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) = 1 ∧
        0 < ord (BinaryIRSProfile.domain i) data.R :=
      native_positive_at_three data G i hk (prim i hk)
    obtain ⟨hL, h0, h3, ho⟩ := local_node_lower row (cap i) hk3_pos hH3 hpole3
    have h4Z : (4 : ℤ) ∣ (F.order : ℤ) := by exact_mod_cast h4
    have hd := h4Z.trans (F.order_divides (nativeDomainEmbedding i))
    rw [node_tau_mapped] at hd
    rw [node_leading_mapped, node_rOrder_mapped, node_tau_mapped]
    exact four_local (cap i) row.leading_nonnegative row.numerator_order hd hL h0 h3 ho
  have hext_pt (x : L) (hx : x ∈ ext) :
      17 * (leadingOrder D x % 2) ≤ 4 * betaD (leadingOrder D x) (ROrder data x)
        (tauOrder data x) + 2 * tauOrder data x + leadingOrder D x := by
    have hout : Outside x := by
      intro i hi
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨_, _, row, hpole⟩ :=
      native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x hout
    have h4Z : (4 : ℤ) ∣ (F.order : ℤ) := by exact_mod_cast h4
    have hdvd : (4 : ℤ) ∣ tauOrder data x := h4Z.trans (F.order_divides x)
    have hpole' : tauOrder data x = 0 → ROrder data x < 0 →
        BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x) := by
      intro ht hr
      have ht0 : (data.d.map jK).rootMultiplicity x = 0 := by
        unfold tauOrder at ht; exact_mod_cast ht
      exact hpole ht0 hr
    obtain ⟨hD, ho, _⟩ := local_exterior_lower row hpole'
    have hl := four_local (k := 2) (a := leadingOrder D x) (ρ := ROrder data x)
      (τ := tauOrder data x) (by decide) row.leading_nonnegative row.numerator_nonnegative hdvd
      (by simp [betaNodeL, betaNodeIndicator]; exact hD) (by simp) (by simp)
      (by simp [betaNodeL, betaNodeIndicator]; exact ho)
    simpa [betaNodeIndicator] using hl
  have hsum_nodes := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hnode_pt i)
  have hsum_ext := Finset.sum_le_sum (s := ext) hext_pt
  have hsum_all :
      (∑ x ∈ s, 17 * (leadingOrder D x % 2)) ≤
        (∑ x ∈ s, (4 * betaD (leadingOrder D x) (ROrder data x) (tauOrder data x) +
          2 * tauOrder data x + leadingOrder D x)) +
        5 * (∑ i : I, betaNodeIndicator (D.k i)) := by
    rw [← hs_union, Finset.sum_union hdisj, Finset.sum_union hdisj,
      Finset.sum_map, Finset.sum_map]
    simp only [betaNodeL, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_nodes hsum_ext ⊢
    linarith only [hsum_nodes, hsum_ext]
  obtain ⟨hsa, hsr, hsτ, hsy, hso⟩ := betaPlaceSet_sums data
  have hind := sum_node_indicator D cap
  obtain ⟨hU, hα⟩ := beta_scalar_U_bound data G p0 m21
  simp only [betaD, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum_all
  rw [hsa, hsr, hsτ, hso, hind] at hsum_all
  have hy := data.degree_source
  have he : 8 * (data.e.natDegree : ℤ) ≤ (data.source.natDegree : ℤ) := by omega
  linarith only [hsum_all, hU, hα, he]

/-- Charge order-four sites and odd leading multiplicity in one local inequality. -/
private def jointIndicator37 (k : ℕ) : ℤ :=
  if k = 0 then 7000 else if k = 1 then 3990 else if k = 3 then -4700 else 0

private theorem joint_node37 {k : ℕ} {a ρ τ y : ℤ} (hk : k ≤ 3)
    (ha : 0 ≤ a) (ht : 0 ≤ τ) (hd : 4 ∣ τ)
    (hy : y = if 0 < τ then 1 else 0)
    (hL : 0 ≤ betaNodeL k a ρ τ)
    (h0 : k = 0 → 1 ≤ betaNodeL k a ρ τ)
    (h3 : k = 3 → 6 ≤ betaNodeL k a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ) :
    630 * (a % 2) ≤ 496 * betaD a ρ τ + 7 * τ + 32 * a + 495 * y + jointIndicator37 k := by
  unfold betaNodeL betaD at *
  interval_cases k <;>
    norm_num [betaNodeIndicator, jointIndicator37] at hL h0 h3 ho ⊢ <;>
    split_ifs at hy <;> by_cases hp : a % 2 = 1 <;>
    first | omega | (by_cases h4 : τ = 4 <;> by_cases h8 : τ = 8 <;>
      by_cases he : 8 * a + 20 * ρ - 8 * τ = 0 <;>
      by_cases h1 : 8 * a + 20 * ρ - 8 * τ = -8 <;> first | omega | (by_cases h12 : τ = 12 <;> by_cases h16 : τ = 16 <;> omega))

private theorem joint_ext37 {a ρ τ y : ℤ} (ha : 0 ≤ a) (ht : 0 ≤ τ) (hd : 4 ∣ τ)
    (hy : 0 ≤ y) (hD : 0 ≤ betaD a ρ τ)
    (ho : τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ)
    (he : 0 < τ → betaD a ρ τ = 0 → a % 2 = 1 → ρ ≤ -2 ∧ 7 ≤ a ∧ (4 ∣ τ → 19 ≤ a)) :
    630 * (a % 2) ≤ 496 * betaD a ρ τ + 7 * τ + 32 * a + 495 * y := by
  by_cases odd : a % 2 = 1
  · by_cases te : τ = 0
    · have hpos := ho te odd
      unfold betaD at hpos ⊢
      omega
    by_cases zero : betaD a ρ τ = 0
    · have h19 := (he (by omega) zero odd).2.2 hd
      omega
    unfold betaD at hD zero ⊢
    omega
  omega

private theorem sum_joint37 (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) :
    (∑ i : I, jointIndicator37 (D.k i)) = 7000 * (D.n0 : ℤ) + 3990 * (D.n1 : ℤ) - 4700 * (D.n3 : ℤ) := by
  have hterm (i : I) : jointIndicator37 (D.k i) =
      (if D.k i = 0 then (7000 : ℤ) else 0) +
      (if D.k i = 1 then (3990 : ℤ) else 0) +
      (if 3 ≤ D.k i then (-4700 : ℤ) else 0) := by
    have := cap i
    unfold jointIndicator37
    interval_cases h : D.k i <;> decide
  have hc0 : (Finset.univ.filter fun i : I => D.k i = 0).card = D.n0 := by
    unfold KerD45Data.n0; congr 1
  have hc1 : (Finset.univ.filter fun i : I => D.k i = 1).card = D.n1 := by
    unfold KerD45Data.n1; congr 1
  have hc3 : (Finset.univ.filter fun i : I => 3 ≤ D.k i).card = D.n3 := by
    unfold KerD45Data.n3; congr 1
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, hc0, hc1, hc3]
  simp only [nsmul_eq_mul]
  ring

theorem joint_four37 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (cap : ∀ i, D.k i ≤ 3)
    (prim : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (F : NativeRootLevel data) (h4 : 4 ∣ F.order) :
    3961 * 262144 + 630 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      4000 * betaWeight D - 11904 + 7000 * (D.n0 : ℤ) + 3990 * (D.n1 : ℤ) - 4700 * (D.n3 : ℤ) := by
  let s := betaPlaceSet data
  let nodes : Finset L := (Finset.univ : Finset I).map nativeDomainEmbedding
  let ext : Finset L := s \ nodes
  have hnodes_sub : nodes ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union : nodes ∪ ext = s := Finset.union_sdiff_of_subset hnodes_sub
  have hdisj : Disjoint nodes ext := Finset.disjoint_sdiff
  have hnode_pt (i : I) :
      630 * (leadingOrder D (nativeDomainEmbedding i) % 2) ≤
        496 * betaD (leadingOrder D (nativeDomainEmbedding i))
          (ROrder data (nativeDomainEmbedding i)) (tauOrder data (nativeDomainEmbedding i)) +
        7 * tauOrder data (nativeDomainEmbedding i) + 32 * leadingOrder D (nativeDomainEmbedding i) +
        495 * sourceOrder data (nativeDomainEmbedding i) +
        jointIndicator37 (D.k i) := by
    obtain ⟨liftY, _, _, _, row, hH3, hpole3⟩ :=
      native_beta_node_orders_k3 data i ((cap i).trans (by decide))
        G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    have hk3_pos (hk : D.k i = 3) :
        ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) = 1 ∧
        0 < ord (BinaryIRSProfile.domain i) data.R :=
      native_positive_at_three data G i hk (prim i hk)
    obtain ⟨hL, h0, h3, ho⟩ := local_node_lower row (cap i) hk3_pos hH3 hpole3
    have h4Z : (4 : ℤ) ∣ (F.order : ℤ) := by exact_mod_cast h4
    have hd := h4Z.trans (F.order_divides (nativeDomainEmbedding i))
    rw [node_tau_mapped] at hd
    rw [node_leading_mapped, node_rOrder_mapped, node_tau_mapped, node_source_mapped]
    exact joint_node37 (cap i) row.leading_nonnegative row.numerator_order hd row.source_order hL h0 h3 ho
  have hext_pt (x : L) (hx : x ∈ ext) :
      630 * (leadingOrder D x % 2) ≤ 496 * betaD (leadingOrder D x) (ROrder data x)
        (tauOrder data x) + 7 * tauOrder data x + 32 * leadingOrder D x + 495 * sourceOrder data x := by
    have hout : Outside x := by
      intro i hi
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨_, _, row, hpole⟩ :=
      native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x hout
    have h4Z : (4 : ℤ) ∣ (F.order : ℤ) := by exact_mod_cast h4
    have hdvd : (4 : ℤ) ∣ tauOrder data x := h4Z.trans (F.order_divides x)
    have hpole' : tauOrder data x = 0 → ROrder data x < 0 →
        BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x) := by
      intro ht hr
      have ht0 : (data.d.map jK).rootMultiplicity x = 0 := by
        unfold tauOrder at ht; exact_mod_cast ht
      exact hpole ht0 hr
    obtain ⟨hD, ho, he⟩ := local_exterior_lower row hpole'
    exact joint_ext37 row.leading_nonnegative row.numerator_nonnegative hdvd row.source_order.1 hD ho he
  have hsum_nodes := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hnode_pt i)
  have hsum_ext := Finset.sum_le_sum (s := ext) hext_pt
  have hsum_all :
      (∑ x ∈ s, 630 * (leadingOrder D x % 2)) ≤
        (∑ x ∈ s, (496 * betaD (leadingOrder D x) (ROrder data x) (tauOrder data x) +
          7 * tauOrder data x + 32 * leadingOrder D x + 495 * sourceOrder data x)) +
        (∑ i : I, jointIndicator37 (D.k i)) := by
    rw [← hs_union, Finset.sum_union hdisj, Finset.sum_union hdisj,
      Finset.sum_map, Finset.sum_map]
    simp only [betaNodeL, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_nodes hsum_ext ⊢
    linarith only [hsum_nodes, hsum_ext]
  obtain ⟨hsa, hsr, hsτ, hsy, hso⟩ := betaPlaceSet_sums data
  have hind := sum_joint37 D cap
  obtain ⟨hU, hα⟩ := beta_scalar_U_bound data G p0 m21
  simp only [betaD, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum_all
  rw [hsa, hsr, hsτ, hso, hind] at hsum_all
  have hy := data.degree_source
  have he : 8 * (data.e.natDegree : ℤ) ≤ (data.source.natDegree : ℤ) := by omega
  linarith only [hsum_all, hsy, hU, hα, he]

/-- In characteristic two an even zero contributes its entire multiplicity. -/
private theorem first_even_mass {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (h : (F.order : ℤ) = 1) :
    8 * (∑ x ∈ betaPlaceSet data, (tauOrder data x - tauOrder data x % 2)) ≤
      8 * (data.e.natDegree : ℤ) + (data.source.natDegree : ℤ) := by
  have h1 : 2^F.j = (1 : ℕ) := by exact_mod_cast (show F.order = 1 by omega)
  have hd := F.numerator
  have he := F.denominator
  rw [h1, pow_one] at hd he
  have df := F.derivative_nonzero
  have cap := F.derivative_cap
  rw [←hd, ←he] at df cap
  rw [pow_add, h1] at cap
  let f := algebraMap Fld L
  have diff : (data.d.map f * data.e.map f).derivative = ((data.d * data.e).derivative).map f := by
    rw [← Polynomial.map_mul, derivative_map]
  have nz : (data.d.map f * data.e.map f).derivative ≠ 0 := by
    rw [diff]
    exact (Polynomial.map_ne_zero_iff f.injective).mpr df
  have b := even_root_mass_le_derivative (data.d.map f) (data.e.map f)
    ((Polynomial.map_ne_zero_iff f.injective).mpr data.d_ne)
    ((Polynomial.map_ne_zero_iff f.injective).mpr data.e_ne) nz (betaPlaceSet data)
  rw [diff, natDegree_map_eq_of_injective f.injective] at b
  unfold tauOrder
  dsimp only [f] at b
  rw [one_mul, show (2:ℕ)^3 = 8 by decide] at cap
  omega

def weightedBeta (j a ρ τ yₙ : ℤ) : ℤ :=
  if j = 1 then 2127 * a - 2170 * τ + 5255 * ρ + 250 * yₙ +
      85 * (τ - τ % 2) - 207 * (a % 2)
    else 8 * (80 * a - 80 * τ + 194 * ρ + 9 * yₙ +
      4 * max 0 (τ - j) - 12 * (a % 2))

def betaPrice (j : ℤ) : ℤ := if j = 1 then 270 else 83

theorem weighted_node {k : ℕ} {a H ρ τ yₙ θ γ m H0 : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk : k ≤ 3)
    (hk3_pos : k = 3 → a = 1 ∧ 0 < ρ)
    (hk3_H : k = 3 → 2 ≤ H)
    (hk3_pole : k = 3 → a = 1 → 0 ≤ m → m ≤ 2 * γ - 5)
    (hH1 : 1 ≤ H0) (hH2 : H0 ≤ 2) (hdvd : H0 ∣ τ) :
    0 ≤ weightedBeta H0 a ρ τ yₙ + betaPrice H0 * betaNodeIndicator k := by
  obtain ⟨hL, hk0, hk3, hLo⟩ := local_node_lower B hk hk3_pos hk3_H hk3_pole
  have hHi := local_node_Hle2 B hk hk3_pos hk3_H hk3_pole hH1 hH2 hdvd
  have ha := B.leading_nonnegative
  have hτ := B.numerator_order
  have hy := B.source_order
  unfold betaNodeL betaD at hL hk0 hk3 hLo hHi
  interval_cases H0 <;> interval_cases k <;>
    norm_num [weightedBeta, betaPrice, betaNodeIndicator] at hL hk0 hk3 hLo hHi ⊢ <;>
    split_ifs at hy <;> by_cases hr : ρ ≤ 0 <;> by_cases ho : a % 2 = 1 <;>
    first | omega | (by_cases h2 : τ = 2 <;> by_cases hρ : ρ = 0 <;>
      by_cases hd : 2 * a + 5 * ρ = 2 * τ <;> omega)

theorem weighted_exterior {a H ρ τ yₙ θ γ m H0 : ℤ}
    (B : BetaExteriorOrders a H ρ τ yₙ θ γ m)
    (hpole : τ = 0 → ρ < 0 → BetaExteriorPoleClass a H ρ yₙ)
    (hH1 : 1 ≤ H0) (hH2 : H0 ≤ 2) (hdvd : H0 ∣ τ) :
    0 ≤ weightedBeta H0 a ρ τ yₙ := by
  obtain ⟨hD, hDo, hDe⟩ := local_exterior_lower B hpole
  have hHi := local_exterior_Hle2 B hpole hH1 hH2 hdvd
  have ha := B.leading_nonnegative
  have hτ := B.numerator_nonnegative
  have hy := B.source_order.1
  unfold betaD at hD hDo hDe hHi
  interval_cases H0 <;> norm_num [weightedBeta] at hHi hdvd ⊢ <;>
    by_cases hz : τ = 0 <;> by_cases ho : a % 2 = 1 <;> by_cases hd : 8 * a + 20 * ρ - 8 * τ = 0 <;>
    by_cases hr : ρ < 0 <;> by_cases ha0 : a < 4 <;>
    first | omega | (by_cases hsmall : a ≤ 1 <;> by_cases hρ : ρ ≤ 2 <;> by_cases ha11 : a ≤ 11 <;> by_cases ht3 : τ ≤ 3 <;> first | omega | (by_cases hr2 : ρ = -2 <;> by_cases hr4 : ρ = -4 <;> omega))

theorem beta_direct_H_le_2_sharp {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (cap : ∀ i, D.k i ≤ 3)
    (prim : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (F : NativeRootLevel data) (hH2 : F.order ≤ 2) :
    (2170 * 262144 + 207 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      2127 * betaWeight D + 3510 * (D.n0 : ℤ) + 2160 * (D.n1 : ℤ) - 2700 * (D.n3 : ℤ)) ∨
    (640 * 262144 + 96 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      640 * betaWeight D + 1079 * (D.n0 : ℤ) + 664 * (D.n1 : ℤ) - 830 * (D.n3 : ℤ)) := by
  let s := betaPlaceSet data
  let nodes : Finset L := (Finset.univ : Finset I).map nativeDomainEmbedding
  let ext : Finset L := s \ nodes
  have hnodes_sub : nodes ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union : nodes ∪ ext = s := Finset.union_sdiff_of_subset hnodes_sub
  have hdisj : Disjoint nodes ext := Finset.disjoint_sdiff
  have hH1Z : (1 : ℤ) ≤ (F.order : ℤ) := by exact_mod_cast F.order_pos
  have hH2Z : (F.order : ℤ) ≤ 2 := by exact_mod_cast hH2
  have hnode_pt (i : I) :
      0 ≤ weightedBeta (F.order : ℤ) (leadingOrder D (nativeDomainEmbedding i))
        (ROrder data (nativeDomainEmbedding i)) (tauOrder data (nativeDomainEmbedding i))
        (sourceOrder data (nativeDomainEmbedding i)) + betaPrice (F.order : ℤ) * betaNodeIndicator (D.k i) := by
    obtain ⟨liftY, _, _, _, row, hH3, hpole3⟩ :=
      native_beta_node_orders_k3 data i ((cap i).trans (by decide))
        G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    have hk3_pos (hk : D.k i = 3) :
        ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) = 1 ∧
        0 < ord (BinaryIRSProfile.domain i) data.R :=
      native_positive_at_three data G i hk (prim i hk)
    have hdvd : (F.order : ℤ) ∣ (data.d.rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) := by
      have := F.order_divides (nativeDomainEmbedding i)
      rwa [node_tau_mapped] at this
    have hloc := weighted_node row (cap i) hk3_pos hH3 hpole3 hH1Z hH2Z hdvd
    rw [node_leading_mapped, node_rOrder_mapped, node_tau_mapped, node_source_mapped]
    exact hloc
  have hext_pt (x : L) (hx : x ∈ ext) :
      0 ≤ weightedBeta (F.order : ℤ) (leadingOrder D x) (ROrder data x)
        (tauOrder data x) (sourceOrder data x) := by
    have hout : Outside x := by
      intro i hi
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨_, _, row, hpole⟩ :=
      native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x hout
    have hpole' : tauOrder data x = 0 → ROrder data x < 0 →
        BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x) := by
      intro ht hr
      have ht0 : (data.d.map jK).rootMultiplicity x = 0 := by
        unfold tauOrder at ht; exact_mod_cast ht
      exact hpole ht0 hr
    exact weighted_exterior row hpole' hH1Z hH2Z (F.order_divides x)
  have hsum_nodes := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hnode_pt i)
  have hsum_ext := Finset.sum_le_sum (s := ext) hext_pt
  have hsum_all :
      0 ≤ (∑ x ∈ s, weightedBeta (F.order : ℤ) (leadingOrder D x) (ROrder data x)
        (tauOrder data x) (sourceOrder data x)) + betaPrice (F.order : ℤ) * (∑ i : I, betaNodeIndicator (D.k i)) := by
    rw [← hs_union, Finset.sum_union hdisj, Finset.sum_map]
    simp only [Finset.sum_const_zero, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_nodes hsum_ext
    linarith only [hsum_nodes, hsum_ext]
  obtain ⟨hsa, hsr, hsτ, hsy, hso⟩ := betaPlaceSet_sums data
  have hind := sum_node_indicator D cap
  obtain ⟨hU, hα⟩ := beta_scalar_U_bound data G p0 m21
  have hchi := derivative_excess_int F
  have hYe : 8 * (data.e.natDegree : ℤ) ≤ (data.source.natDegree : ℤ) := by
    have h := data.degree_source
    omega
  by_cases h : (F.order : ℤ) = 1
  · left
    simp only [weightedBeta, betaPrice, if_pos h, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_all
    rw [hsa, hsr, hsτ, hso, hind] at hsum_all
    have heven := first_even_mass F h
    rw [Finset.sum_sub_distrib, hsτ] at heven
    linarith only [hsum_all, hsy, hU, hα, heven, hYe]
  · right
    simp only [weightedBeta, betaPrice, if_neg h, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_all
    rw [hsa, hsr, hsτ, hso, hind] at hsum_all
    linarith only [hsum_all, hsy, hU, hα, hchi, hYe]

theorem beta_direct_dichotomy {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (cap : ∀ i, D.k i ≤ 3)
    (prim : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    (2170 * 262144 + 207 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      2127 * betaWeight D + 3510 * (D.n0 : ℤ) + 2160 * (D.n1 : ℤ) - 2700 * (D.n3 : ℤ)) ∨ ((640 * 262144 + 96 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      640 * betaWeight D + 1079 * (D.n0 : ℤ) + 664 * (D.n1 : ℤ) - 830 * (D.n3 : ℤ)) ∨
      ((144 * 262144 + 19 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      145 * betaWeight D + 288 + 234 * (D.n0 : ℤ) + 144 * (D.n1 : ℤ) - 180 * (D.n3 : ℤ)) ∧
       (30 * 262144 + 17 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      33 * betaWeight D + 65 * (D.n0 : ℤ) + 40 * (D.n1 : ℤ) - 50 * (D.n3 : ℤ)) ∧
       (3961 * 262144 + 630 * ((denominator (D.gj 2)).natDegree : ℤ) ≤
      4000 * betaWeight D - 11904 + 7000 * (D.n0 : ℤ) + 3990 * (D.n1 : ℤ) - 4700 * (D.n3 : ℤ)))) := by
  obtain ⟨F⟩ := native_root_level_exists data
  by_cases hj : F.j ≤ 1
  · have hH2 : F.order ≤ 2 := by
      unfold NativeRootLevel.order
      interval_cases F.j <;> decide
    exact (beta_direct_H_le_2_sharp data G p0 m21 cap prim F hH2).imp_right Or.inl
  · right
    have h4 : 4 ∣ F.order := by
      unfold NativeRootLevel.order
      exact pow_dvd_pow 2 (show 2 ≤ F.j by omega)
    exact Or.inr ⟨beta_direct_4_dvd_H data G p0 m21 cap prim F h4,
      beta_four_order_mass data G p0 m21 cap prim F h4,
      joint_four37 data G p0 m21 cap prim F h4⟩

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
