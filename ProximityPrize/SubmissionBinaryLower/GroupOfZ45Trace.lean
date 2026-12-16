import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.GroupOfZ43Test
import ProximityPrize.SubmissionBinaryLower.Z43Local
import ProximityPrize.SubmissionBinaryLower.GroupOfLocatorSpectrum6422
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalFieldSplit1044

-- Source unit Z43Sites.lean
section UnitOfZ43Sites
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]


theorem z43_local {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (cap : ∀ i, D.k i ≤ 3)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (i : I) :
    let A := ((D.gj 2).map ι).rootMultiplicity (z43_node i)
    let f := (D.ResY.map ι).rootMultiplicity (z43_node i)
    let w := ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity (z43_node i)
    (A + 11 + z43bonus D i ≤ f + (if D.k i = 0 then 12 else 0) + (if D.k i = 1 then 7 else 0)) ∧
    (D.k i = 1 → f = A + 4 → ∀ m, 2*A+10+m = 5*w+8 → z43clean A m) := by
  dsimp only
  have hmap_ne : ∀ p : K[X], p ≠ 0 → p.map ι ≠ 0 :=
    fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
  have hu := z43_normal S mid R T normal (D.y i) (z43_node i)
  dsimp only at hu
  have hM : (Ndom.map ι).rootMultiplicity (z43_node i) = 1 := rootMultiplicity_Ndom_node i
  rw [hM,mul_one] at hu
  obtain ⟨hmod,hm_ge,h1,hform⟩ := hu
  have hnode : z43_node i = ι (BinaryIRSProfile.domain i) := rfl
  have hL : (X - C (z43_node i)) ^ (2 * D.k i) ∣ ((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι := by
    rw [hnode]
    simpa only [Fin.val_zero, Nat.sub_zero] using
      pow_dvd_map_comp_X_sq (D.local_shifted_ords i 0).1
  have hB : (X - C (z43_node i)) ^ (2 * (D.k i - 2)) ∣ ((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
    pow_dvd_map_comp_X_sq (D.local_shifted_ords i 2).1
  have hord := ord_ResY_lower_bound S mid (D.y i) (z43_node i) (2 * D.k i) (2 * (D.k i - 2)) hL hB
  have hC_dvd : (X - C (z43_node i)) ^ (2 * D.k i - 1) ∣ (D.gj 0 + D.gj 2 * C ((D.y i) ^ 4)).map ι := by
    have hrec := native_receiver_power D mid i
    have heq : D.gj 2 * C (D.y i) ^ 4 + D.gj 0 = D.gj 0 + D.gj 2 * C ((D.y i) ^ 4) := by
      rw [← map_pow]; ring
    rw [heq] at hrec
    have hm := _root_.map_dvd (Polynomial.mapRingHom ι) hrec
    rw [hnode]
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hm
  have hCne : (D.gj 0 + D.gj 2 * C ((D.y i) ^ 4)).map ι ≠ 0 :=
    hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
  have hCge : 2 * D.k i - 1 ≤ ((D.gj 0 + D.gj 2 * C ((D.y i) ^ 4)).map ι).rootMultiplicity (z43_node i) :=
    (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
  have hcap := cap i
  let exc (i : I) := D.k i = 2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) = 0
  have hcases : D.k i = 0 ∨ D.k i = 1 ∨ D.k i = 2 ∨ D.k i = 3 := by omega
  rcases hcases with hk | hk | hk | hk
  · simp [z43bonus,hk]
    have ha := arith_k0 _ _ _ hm_ge
    rw [hk] at hord
    omega
  · simp [z43bonus,hk]
    rw [hk] at hord hCge
    have ha := arith_k1 _ _ _ (by omega) hm_ge hmod h1
    refine ⟨by omega,?_⟩
    intro hf m hm
    exact z43_in_num _ _ _ _ _ hmod hm_ge h1 hform (by omega) (by omega) hf (by simpa using hm)
  · simp [z43bonus,hk]
    rw [hk] at hord hCge
    by_cases he : exc i
    · rw [ite_eq_left he.2]
      have hAz : ((D.gj 2).map ι).IsRoot (z43_node i) := by
        rw [IsRoot, hnode, eval_map_apply, zero_middle_leading_eval_zero_of_exc D mid i he.2, map_zero]
      have hAge : 1 ≤ ((D.gj 2).map ι).rootMultiplicity (z43_node i) :=
        (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr hAz
      have ha := arith_k2_exc _ _ _ hAge (by omega) hm_ge hmod
      omega
    · rw [ite_eq_right (show D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 from fun z => he ⟨hk,z⟩)]
      have ha := arith_k2 _ _ _ (by omega) hm_ge hmod
      omega
  · simp [z43bonus,hk]
    rw [hk] at hord hCge
    have hAz : ((D.gj 2).map ι).IsRoot (z43_node i) := by
      rw [IsRoot, hnode, eval_map_apply, zero_middle_leading_eval_zero_of_k3 D mid i hk, map_zero]
    have hAge : 1 ≤ ((D.gj 2).map ι).rootMultiplicity (z43_node i) :=
      (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr hAz
    have ha := arith_k3 _ _ _ hAge (by omega) hm_ge hmod
    omega

end ProximityPrize.SubmissionBinaryLower.B6443Zero
end UnitOfZ43Sites

-- Source unit Z43Factor.lean
section UnitOfZ43Factor
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]


theorem z43_away_not_mem {x : L} (away : ∀ i, z43_node i ≠ x) (D : KerD45Data) (k : ℕ) :
    x ∉ z43_sites D k := by
  intro hx
  obtain ⟨i,_,e⟩ := Finset.mem_map.mp hx
  exact away i e

theorem z43_order0 (D : KerD45Data) (k : ℕ) (i : I) :
    (z43_poly (z43_sites D k)).rootMultiplicity (z43_node i) = if D.k i = k then 1 else 0 := by
  simp only [z43_poly_ord, z43_site]

noncomputable abbrev z43_lhs (D : KerD45Data) := (D.gj 2).map ι * (Ndom.map ι)^11
noncomputable abbrev z43_rhs (D : KerD45Data) := (D.ResY.map ι) *
  (z43_poly (z43_sites D 0))^12 * (z43_poly (z43_sites D 1))^7

theorem z43_an (D : KerD45Data) : (D.gj 2).map ι ≠ 0 :=
  (Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
theorem z43_mn : Ndom.map ι ≠ 0 :=
  (Polynomial.map_ne_zero_iff ι.injective).mpr Ndom_ne_zero
theorem z43_fn (D : KerD45Data) : D.ResY.map ι ≠ 0 :=
  (Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero
theorem z43_ln (D : KerD45Data) : z43_lhs D ≠ 0 :=
  mul_ne_zero (z43_an D) (pow_ne_zero _ z43_mn)
theorem z43_rn (D : KerD45Data) : z43_rhs D ≠ 0 :=
  mul_ne_zero (mul_ne_zero (z43_fn D) (pow_ne_zero _ (z43_poly_n _))) (pow_ne_zero _ (z43_poly_n _))

theorem z43_left (D : KerD45Data) (x : L) :
    (z43_lhs D).rootMultiplicity x = ((D.gj 2).map ι).rootMultiplicity x +
      11 * (Ndom.map ι).rootMultiplicity x := by
  unfold z43_lhs
  rw [rootMultiplicity_mul (z43_ln D),rootMultiplicity_pow_eq _ z43_mn]

theorem z43_right (D : KerD45Data) (x : L) :
    (z43_rhs D).rootMultiplicity x = (D.ResY.map ι).rootMultiplicity x +
      (if x ∈ z43_sites D 0 then 12 else 0) + (if x ∈ z43_sites D 1 then 7 else 0) := by
  unfold z43_rhs
  rw [rootMultiplicity_mul (z43_rn D),rootMultiplicity_mul (mul_ne_zero (z43_fn D)
    (pow_ne_zero _ (z43_poly_n _))),rootMultiplicity_pow_eq _ (z43_poly_n _),
    rootMultiplicity_pow_eq _ (z43_poly_n _),z43_poly_ord,z43_poly_ord]
  split_ifs <;> omega

theorem z43_construct {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (cap : ∀ i, D.k i ≤ 3)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    : ∃ H : L[X], H ≠ 0 ∧ z43_rhs D = z43_lhs D * H := by
  have dv : z43_lhs D ∣ z43_rhs D := by
    apply z43_dvd (z43_ln D) (z43_rn D)
    intro x
    rw [z43_left,z43_right]
    by_cases h : ∃ i, z43_node i = x
    · obtain ⟨i,rfl⟩ := h
      rw [show (Ndom.map ι).rootMultiplicity (z43_node i) = 1 from rootMultiplicity_Ndom_node i,
        mul_one]
      simp only [z43_site]
      have h := (z43_local S mid cap R T normal i).1
      omega
    · push Not at h
      rw [rootMultiplicity_Ndom_outside x h,ite_eq_right (z43_away_not_mem h D 0),
        ite_eq_right (z43_away_not_mem h D 1),mul_zero,add_zero,add_zero,add_zero]
      exact (z43_out S mid R T normal x h).1
  obtain ⟨H,eq⟩ := dv
  exact ⟨H,fun hn => z43_rn D (by rw [eq,hn,mul_zero]),eq⟩

theorem z43_factor_deg (D : KerD45Data) {H : L[X]} (hn : H ≠ 0)
    (eq : z43_rhs D = z43_lhs D * H) :
    H.natDegree + 2097176 ≤ 8*(D.W_F - 5242874) + 12*D.n0 + 7*D.n1 := by
  have hh := congrArg natDegree eq
  unfold z43_rhs z43_lhs at hh
  rw [natDegree_mul (mul_ne_zero (z43_fn D) (pow_ne_zero _ (z43_poly_n _))) (pow_ne_zero _ (z43_poly_n _)),
    natDegree_mul (z43_fn D) (pow_ne_zero _ (z43_poly_n _)),
    natDegree_mul (z43_ln D) hn,natDegree_mul (z43_an D) (pow_ne_zero _ z43_mn),
    natDegree_pow,natDegree_pow,natDegree_pow,z43_M,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,
    natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective ι.injective] at hh
  have hRes := D.natDegree_ResY_le_col1
  have hlo := D.hWF_lo
  change 5 * 1048575 ≤ D.W_F + 1 at hlo
  change D.ResY.natDegree ≤ 8 * D.W_F - 20 * 1048575 + 4 + (D.gj 2).natDegree at hRes
  omega

theorem z43_eqord (D : KerD45Data) {H : L[X]} (hn : H ≠ 0)
    (eq : z43_rhs D = z43_lhs D * H) (x : L) :
    (D.ResY.map ι).rootMultiplicity x +
      (if x ∈ z43_sites D 0 then 12 else 0) + (if x ∈ z43_sites D 1 then 7 else 0) =
    ((D.gj 2).map ι).rootMultiplicity x + 11 * (Ndom.map ι).rootMultiplicity x +
      H.rootMultiplicity x := by
  rw [←z43_right,←z43_left,eq,rootMultiplicity_mul (mul_ne_zero (z43_ln D) hn)]

theorem z43_eqnode (D : KerD45Data) {H : L[X]} (hn : H ≠ 0)
    (eq : z43_rhs D = z43_lhs D * H) (i : I) :
    (D.ResY.map ι).rootMultiplicity (z43_node i) +
      (if D.k i = 0 then 12 else 0) + (if D.k i = 1 then 7 else 0) =
    ((D.gj 2).map ι).rootMultiplicity (z43_node i) + 11 + H.rootMultiplicity (z43_node i) := by
  have h := z43_eqord D hn eq (z43_node i)
  simpa only [z43_site,show (Ndom.map ι).rootMultiplicity (z43_node i) = 1 from
     rootMultiplicity_Ndom_node i,mul_one] using h

theorem z43_charge {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (cap : ∀ i, D.k i ≤ 3)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    {H : L[X]} (hn : H ≠ 0) (eq : z43_rhs D = z43_lhs D * H) :
    D.n1 + nativeExceptional D + 16 * D.n3 ≤
      ((z43_sites D 1).filter fun x => H.rootMultiplicity x = 0).card + H.natDegree := by
  let clean := (z43_sites D 1).filter fun x => H.rootMultiplicity x = 0
  have pt : ∀ i ∈ (Finset.univ : Finset I),
      (if D.k i = 1 then 1 else 0) + z43bonus D i ≤
      (if z43_node i ∈ clean then 1 else 0) + H.rootMultiplicity (z43_node i) := by
    intro i _
    have hl := (z43_local S mid cap R T normal i).1
    have hh := z43_eqnode D hn eq i
    by_cases hk : D.k i = 1
    · have nb : z43bonus D i = 0 := by simp [z43bonus,hk]
      simp only [clean, Finset.mem_filter, z43_site, hk, true_and,nb,↓reduceIte]
      split_ifs <;> omega
    · rw [ite_eq_right hk]
      omega
  have hb : ∑ i, z43bonus D i = nativeExceptional D + 16 * D.n3 := by
    simp only [z43bonus, Finset.sum_add_distrib,Finset.sum_ite, Finset.sum_const_zero,add_zero,
      Finset.sum_const,smul_eq_mul,mul_one]
    unfold nativeExceptional KerD45Data.n3
    ring
  have h := Finset.sum_le_sum pt
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hb] at h
  have hc : ∑ i, (if z43_node i ∈ clean then (1:ℕ) else 0) ≤ clean.card := by
    have f : ∑ x ∈ Finset.univ.map z43_node, (if x ∈ clean then (1:ℕ) else 0) ≤ clean.card := by
      rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      exact Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2
    simpa only [Finset.sum_map] using f
  have d := sum_multiplicities_le_degree H (Finset.univ.map z43_node)
  rw [Finset.sum_map] at d
  have c1 : ∑ i, (if D.k i = 1 then (1:ℕ) else 0) = D.n1 := by
    unfold KerD45Data.n1
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
  change D.n1 + nativeExceptional D + 16 * D.n3 ≤ clean.card + _
  omega

noncomputable abbrev z43J (D : KerD45Data) (H : L[X]) :=
  (Ndom.map ι * (H * z43_poly (z43_sites D 1))).derivative

noncomputable abbrev z43W (D : KerD45Data) :=
  (D.gj 2 * D.gj 0).derivative.map ι

theorem z43_gradient_native {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) {H : L[X]} (fac : z43_rhs D = z43_lhs D * H) :
    (z43J D H ≠ 0) ∧ (∀ x : L,
     2*((D.gj 2).map ι).rootMultiplicity x + 10*(Ndom.map ι).rootMultiplicity x +
      (z43J D H).rootMultiplicity x =
     5*(z43W D).rootMultiplicity x + (if x ∈ z43_sites D 0 then 12 else 0) +
       (if x ∈ z43_sites D 1 then 8 else 0)) := by
  obtain ⟨_,hg,wn,_,_,fr⟩ := zero_middle_resultant_identity S mid 0
  let V := (D.gj 2 * (D.A0sh 0 0).comp (X^2) +
    (D.gj 0 + D.gj 2 * C ((0:K)^4)) * (D.A0sh 0 2).comp (X^2))
  have g : ((D.gj 2).map ι * (D.gj 0 + D.gj 2 * C ((0:K)^4)).map ι).derivative = z43W D := by
    rw [←Polynomial.map_mul,derivative_map,hg]
  have fr' : D.ResY.map ι =
      (D.gj 2).map ι * (V.map ι)^4 + (D.gj 0 + D.gj 2 * C ((0:K)^4)).map ι * (z43W D)^4 := by
    rw [fr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
       Polynomial.map_pow]
  have w : z43W D ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr wn
  have eq := z43_gradient _ _ (Ndom.map ι) _ _ _ (z43_poly (z43_sites D 0))
    (z43_poly (z43_sites D 1)) H fr' g fac
  have n := mul_ne_zero (mul_ne_zero (pow_ne_zero 5 w)
    (pow_ne_zero 12 (z43_poly_n (z43_sites D 0)))) (pow_ne_zero 8 (z43_poly_n (z43_sites D 1)))
  have jn : z43J D H ≠ 0 := by
    intro z
    apply n
    unfold z43J at z
    rw [←eq,z,mul_zero]
  refine ⟨jn,?_⟩
  intro x
  have he := congrArg (fun p : L[X] => p.rootMultiplicity x) eq
  have am := mul_ne_zero (pow_ne_zero 2 (z43_an D)) (pow_ne_zero 10 z43_mn)
  rw [rootMultiplicity_mul (mul_ne_zero am jn), rootMultiplicity_mul am,
    rootMultiplicity_pow_eq _ (z43_an D),rootMultiplicity_pow_eq _ z43_mn,
    rootMultiplicity_mul n,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 w) (pow_ne_zero 12 (z43_poly_n _))),
    rootMultiplicity_pow_eq _ w,rootMultiplicity_pow_eq _ (z43_poly_n _),
    rootMultiplicity_pow_eq _ (z43_poly_n _),z43_poly_ord,z43_poly_ord] at he
  unfold z43J
  split_ifs at he ⊢ <;> omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end UnitOfZ43Factor

-- Source unit Z43Global.lean
section UnitOfZ43Global
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]


theorem z43_t (D : KerD45Data) : ((D.gj 2).map ι).natDegree ≤ D.W_F - 5242874 := by
  rw [natDegree_map_eq_of_injective ι.injective]
  have h := D.natDegree_gj_le 2
  have hw5 : (2 * ((2 : Fin 3) : ℕ) + 1) * wY = 5242875 := by decide
  rw [hw5] at h
  have hsub : D.W_F + 1 - 5242875 = D.W_F - 5242874 := Nat.succ_sub_succ D.W_F 5242874
  exact hsub ▸ h

theorem z43_good {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (cap : ∀ i, D.k i ≤ 3)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    {H : L[X]} (hn : H ≠ 0) (eq : z43_rhs D = z43_lhs D * H)
    (x : L) (hx : x ∈ z43_sites D 1) (he : H.rootMultiplicity x = 0) :
    z43clean (((D.gj 2).map ι).rootMultiplicity x) ((z43J D H).rootMultiplicity x) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  have hk := (Finset.mem_filter.mp hi).2
  have r := z43_eqnode D hn eq i
  have g := (z43_gradient_native S mid eq).2 (z43_node i)
  have hm : (Ndom.map ι).rootMultiplicity (z43_node i) = 1 := rootMultiplicity_Ndom_node i
  simp only [z43_site,hk,one_ne_zero,↓reduceIte,hm,mul_one,add_zero] at r g
  exact (z43_local S mid cap R T normal i).2 hk (by omega) _ g

theorem z43_rest {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    {H : L[X]} (hn : H ≠ 0) (eq : z43_rhs D = z43_lhs D * H)
    (x : L) (hx : x ∉ z43_sites D 1) (he : H.rootMultiplicity x = 0) :
    z43other (((D.gj 2).map ι).rootMultiplicity x) ((z43J D H).rootMultiplicity x) := by
  by_cases hit : ∃ i, z43_node i = x
  · obtain ⟨i,rfl⟩ := hit
    have hm : (Ndom.map ι).rootMultiplicity (z43_node i) = 1 := rootMultiplicity_Ndom_node i
    have hb := mul_ne_zero hn (z43_poly_n (z43_sites D 1))
    have n := mul_ne_zero z43_mn hb
    have h1 := rootMultiplicity_derivative_eq_zero_of_one _ (z43_node i) n
      (by rw [rootMultiplicity_mul n,rootMultiplicity_mul hb,z43_poly_ord,ite_eq_right hx,hm,he])
    exact Or.inl (h1.le.trans (Nat.zero_le _))
  · push Not at hit
    have n0 := z43_away_not_mem hit D 0
    have g := (z43_gradient_native S mid eq).2 x
    have r := z43_eqord D hn eq x
    simp only [rootMultiplicity_Ndom_outside x hit,n0,hx,he,↓reduceIte,mul_zero,add_zero] at g r
    exact (z43_out S mid R T normal x hit).2 r.symm _ g

theorem z43_global {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (cap : ∀ i, D.k i ≤ 3)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (h : ℕ) (upper : 8*(D.W_F-5242874) + 12*D.n0 + 7*D.n1 ≤ h + 2097176)
    (room : 12*(D.W_F-5242874) + 58 * D.n1 + 70 * h < 4*2097152) :
    120 * (D.n1 + nativeExceptional D + 16 * D.n3) ≤
      120 * h + 2097152 + D.n1 + h := by
  obtain ⟨H,hn,eq⟩ := z43_construct S mid cap R T normal
  have deg : H.natDegree ≤ h := by
    have d := z43_factor_deg D hn eq
    omega
  have charge := z43_charge S mid cap R T normal hn eq
  have jn := (z43_gradient_native S mid eq).1
  obtain ⟨md,nn,_⟩ := B6407ExteriorNative.locator_structure
  have nn' : ι (Ndom.coeff 1) ≠ 0 := fun z => nn (ι.injective (z.trans (map_zero ι).symm))
  have md' : (Ndom.map ι).derivative = C (ι (Ndom.coeff 1)) := by
    rw [derivative_map,md,Polynomial.map_C]
  have bd := z43_bounded (Ndom.map ι) ((D.gj 2).map ι) H (ι (Ndom.coeff 1))
    (z43_sites D 1) (D.W_F-5242874) h z43_mn hn nn' z43_linear md' deg (z43_t D)
    (by rw [z43_first,z43_M]; exact room) (by rw [z43_first,z43_M]; clear * - room upper; omega) jn
    (z43_good S mid cap R T normal hn eq) (z43_rest S mid R T normal hn eq)
  rw [z43_first,z43_M] at bd
  omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end UnitOfZ43Global

-- Source unit Z45Hasse.lean
section UnitOfZ45Hasse
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6443Zero

theorem exterior_64 (A m r : ℕ) (h : z43other A m)
    (div : 64 ∣ m) (loss : m ≤ r + 64) : 2*m ≤ 16*A+5*r := by
  by_cases z : m=64
  · rcases h with ha|⟨a,q,t⟩ <;> omega
  omega

theorem local_64 (x : F) (J D : F[X]) (A e : ℕ) (p : Prop) [Decidable p]
    (jn : J≠0) (lo : ∀ i, i < 6 → hasseD (2^i) J D=0)
    (nr : hasseD 64 J D≠0)
    (good : p → z43clean A (J.rootMultiplicity x)) (clean : p → e=0)
    (other : ¬p → e=0 → z43other A (J.rootMultiplicity x))
    (unit : e=0 → 0< J.rootMultiplicity x → D.eval x≠0) :
    2*J.rootMultiplicity x+(if p then 144 else 0) ≤
      16*A+128*e+5*(hasseD 64 J D).rootMultiplicity x := by
  have loss := order43_R x J D 64 nr
  by_cases he : e=0
  · by_cases pos : 0< J.rootMultiplicity x
    · have div : 64 ∣ J.rootMultiplicity x := order43_div x J D jn (unit he pos) 6 lo
      by_cases hp : p
      · rw [ite_eq_left hp]
        have h := z43_clean_64 _ _ (good hp) div
        omega
      rw [ite_eq_right hp]
      have h := exterior_64 _ _ _ (other hp he) div loss
      omega
    by_cases hp : p
    · obtain ⟨_,w,_,_,_,_⟩ := good hp
      omega
    rw [ite_eq_right hp]
    omega
  by_cases hp : p
  · exact (he (clean hp)).elim
  rw [ite_eq_right hp]
  omega

theorem test_64 [IsAlgClosed F] (a J D H : F[X]) (s : Finset F) (b : ℕ)
    (jn : J≠0) (lo : ∀ i, i < 6 → hasseD (2^i) J D=0)
    (nr : hasseD 64 J D≠0)
    (cap : ∀ i, (hasseD i J D).natDegree ≤ D.natDegree+b)
    (good : ∀ x∈s, z43clean (a.rootMultiplicity x) (J.rootMultiplicity x) ∧ D.eval x≠0)
    (clean : ∀ x∈s, H.rootMultiplicity x=0)
    (other : ∀ x∉s, H.rootMultiplicity x=0 →
      z43other (a.rootMultiplicity x) (J.rootMultiplicity x))
    (unit : ∀ x, H.rootMultiplicity x=0 → 0< J.rootMultiplicity x → D.eval x≠0) :
    2*J.natDegree+144*s.card ≤
      16*a.natDegree+128*H.natDegree+5*(D.natDegree+b) := by
  let roots := J.roots.toFinset ∪ s
  have pt (x : F) (_ : x∈roots) :=
    local_64 x J D (a.rootMultiplicity x) (H.rootMultiplicity x) (x∈s) jn lo nr
      (fun hx => (good x hx).1) (clean x) (other x) (unit x)
  have h := Finset.sum_le_sum pt
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have card : (∑ x∈roots, if x∈s then (144:ℕ) else 0)=s.card*144 := by
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have eq : roots.filter (fun x => x∈s)=s := by ext;simp [roots]
    rw [eq]
  have hJ := sum_multiplicities_eq_degree J roots Finset.subset_union_left
  have ha := sum_multiplicities_le_degree a roots
  have hh := sum_multiplicities_le_degree H roots
  have hr := (sum_multiplicities_le_degree (hasseD 64 J D) roots).trans (cap _)
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Hasse

-- Source unit Z45ProbeOrder.lean
section UnitOfZ45ProbeOrder
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

open B6443Zero B6407NativePlace

theorem probe {F : Type} [Field F] [CharP F 2] [IsAlgClosed F]
    (a J D₀ H : F[X]) (s : Finset F) (b : ℕ) (jn : J ≠ 0)
    (ex : ℕ) (excap : (∑ x∈s,a.rootMultiplicity x)+ex≤ a.natDegree)
    (dep : D₀.natDegree ≤ b)
    (cap : ∀ i, (hasseD i J D₀).natDegree ≤ D₀.natDegree+b)
    (good : ∀ x ∈ s, z43clean (a.rootMultiplicity x) (J.rootMultiplicity x) ∧ D₀.eval x ≠ 0)
    (clean : ∀ x∈s, H.rootMultiplicity x=0)
    (other : ∀ x ∉ s, H.rootMultiplicity x = 0 →
      z43other (a.rootMultiplicity x) (J.rootMultiplicity x))
    (unit : ∀ x, H.rootMultiplicity x = 0 → 0 < J.rootMultiplicity x → D₀.eval x ≠ 0) :
    4 * J.natDegree ≤ 12 * a.natDegree + 52 * s.card + 64 * H.natDegree + 5 * (D₀.natDegree+b) ∨
    32 * s.card ≤ 2*b ∨
    (128 * s.card ≤ J.natDegree ∧ ∀ i, i < 7 → hasseD (2^i) J D₀=0) ∨
    (272 * s.card + 16 * ex ≤ 16 * a.natDegree + 6*b ∧
       2*J.natDegree+144*s.card ≤16*a.natDegree+128*H.natDegree+5*(D₀.natDegree+b)) := by
  by_cases some : ∃ k : ℕ, k < 5 ∧ hasseD (2^k) J D₀ ≠ 0
  · left
    let k := Nat.find some
    obtain ⟨hk,nr⟩ : k < 5 ∧ hasseD (2^k) J D₀ ≠ 0 := Nat.find_spec some
    have lt : ∀ i, i < k → hasseD (2^i) J D₀ = 0 := by
      intro i hi
      by_contra hn
      exact Nat.find_min some hi ⟨by omega,hn⟩
    let roots := J.roots.toFinset
    have pt (x : F) (_ : x ∈ roots) :=
      z43_loc x J D₀ k (a.rootMultiplicity x) (H.rootMultiplicity x) (x ∈ s) jn hk lt nr
        (fun hx => (good x hx).1) (other x) (unit x)
    have h := Finset.sum_le_sum pt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have hcard : (∑ x ∈ roots, if x ∈ s then (52:ℕ) else 0) ≤ s.card * 52 := by
      rw [← Finset.sum_filter, Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2)
    have hJ := sum_multiplicities_eq_degree J roots (by exact Finset.Subset.refl _)
    have ha := sum_multiplicities_le_degree a roots
    have hh := sum_multiplicities_le_degree H roots
    have hr := (sum_multiplicities_le_degree (hasseD (2^k) J D₀) roots).trans (cap _)
    omega
  · right
    have lo : ∀ i, i < 5 → hasseD (2^i) J D₀ = 0 := by
      intro i hi
      by_contra hn
      exact some ⟨i,hi,hn⟩
    by_cases hz : hasseD 32 J D₀ = 0
    · right
      have lo6 : ∀ i, i < 6 → hasseD (2^i) J D₀ = 0 := by
        intro i hi
        by_cases hi5 : i = 5
        · subst i
          exact hz
        exact lo i (by omega)
      by_cases hz64 : hasseD 64 J D₀ = 0
      · left
        have lo7 : ∀ i, i < 7 → hasseD (2^i) J D₀ = 0 := by
          intro i hi
          by_cases hi6 : i=6
          · subst i; exact hz64
          exact lo6 i (by omega)
        have pt : ∀ x ∈ s, 128 ≤ J.rootMultiplicity x := by
          intro x hx
          have div : 128 ∣ J.rootMultiplicity x := order43_div x J D₀ jn (good x hx).2 7 lo7
          have old := z43_clean_32 _ _ (good x hx).1 (by omega)
          omega
        have h := (Finset.sum_le_sum pt).trans (sum_multiplicities_le_degree J s)
        refine ⟨?_,lo7⟩
        simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using h
      · right
        refine ⟨?_,test_64 a J D₀ H s b jn lo6 hz64 cap good clean other unit⟩
        have pt : ∀ x ∈ s, 272 ≤ 16 * a.rootMultiplicity x +
            3 * (hasseD 64 J D₀).rootMultiplicity x := by
          intro x hx
          have cost := z43_clean_64 _ _ (good x hx).1
            (order43_div x J D₀ jn (good x hx).2 6 lo6)
          have loss := order43_R x J D₀ 64 hz64
          omega
        have h := Finset.sum_le_sum pt
        simp only [Finset.sum_add_distrib, Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at h
        have ha := sum_multiplicities_le_degree a s
        have hr := (sum_multiplicities_le_degree (hasseD 64 J D₀) s).trans (cap 64)
        omega
    · left
      have pt : ∀ x ∈ s, 32 ≤ (hasseD 32 J D₀).rootMultiplicity x := by
        intro x hx
        have h64 := z43_clean_32 _ _ (good x hx).1 (order43_div x J D₀ jn (good x hx).2 5 lo)
        have loss := order43_R x J D₀ 32 hz
        omega
      have h := (Finset.sum_le_sum pt).trans
        ((sum_multiplicities_le_degree _ s).trans (cap 32))
      rw [Finset.sum_const,smul_eq_mul,mul_comm] at h
      omega

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45ProbeOrder

-- Source unit Z45Ratio.lean
section UnitOfZ45Ratio
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem tail_split (p q : F[X]) (k : ℕ) (hk : 0< k)
    (lo : ∀ i, 0 < i → i < k → hasseDeriv i p=0) :
    hasseDeriv k (p*q) = p * hasseDeriv k q + hasseDeriv k p * q := by
  rw [hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
  simp only [Nat.sub_self,hasseDeriv_zero,LinearMap.id_apply]
  congr 1
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk)]
  · simp
  intro i hi h
  rw [lo i (by omega) (Finset.mem_range.mp hi),zero_mul]

omit [CharP F 2] in
theorem proper_factor {p : F[X]} (k : ℕ) (hk : 0< k)
    (dv : p ∣ hasseDeriv k p) : hasseDeriv k p=0 := by
  by_contra ne
  have sm := Polynomial.natDegree_hasseDeriv_le p k
  have ge := natDegree_le_of_dvd dv ne
  exact ne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))

omit [CharP F 2] in
theorem no_short_ratio (p q u v : F[X]) (qn : q ≠ 0)
    (cop : IsCoprime u v)
    (eq : u*p=v*q) (bound : u.natDegree≤2000) (bound' : v.natDegree≤2000)
    (large : 11000≤ q.natDegree)
    (a : ∀ i, 0 < i → i < 128 → (hasseDeriv i p).natDegree≤4000)
    (b : ∀ i, 0 < i → i < 128 → (hasseDeriv i q).natDegree≤4000) :
    ∀ k, 0< k → k<128 → hasseDeriv k u=0 ∧ hasseDeriv k v=0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hi
    have d := congrArg (hasseDeriv k) eq
    rw [tail_split _ _ k hk (fun i ip lt => (ih i lt ip (lt.trans hi)).1),
      tail_split _ _ k hk (fun i ip lt => (ih i lt ip (lt.trans hi)).2)] at d
    have rid : (v * hasseDeriv k u - u * hasseDeriv k v)*q =
        u*(v*hasseDeriv k q-u*hasseDeriv k p) := by
      linear_combination u*d - hasseDeriv k u*eq
    have low : (u*(v*hasseDeriv k q-u*hasseDeriv k p)).natDegree ≤ 8000 := by
      apply natDegree_mul_le.trans
      refine Nat.add_le_add bound (show _ ≤ 2000+4000 from ?_)
      exact (natDegree_sub_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add bound' (b k hk hi)))
        (natDegree_mul_le.trans (Nat.add_le_add bound (a k hk hi))))
    have z : v * hasseDeriv k u - u * hasseDeriv k v = 0 := by
      by_contra ne
      rw [←rid,natDegree_mul ne qn] at low
      omega
    have z' := sub_eq_zero.mp z
    exact ⟨proper_factor k hk (cop.dvd_of_dvd_mul_left ⟨_,z'⟩),
      proper_factor k hk (cop.symm.dvd_of_dvd_mul_left ⟨_,z'.symm⟩)⟩

theorem pure_mult (p : F[X]) (pn : p ≠ 0)
    (a : ∀ k, 0< k → k<128 → hasseDeriv k p=0) (x : F) :
    128 ∣ p.rootMultiplicity x := by
  refine order43_div x p 1 pn (by simp) 7 ?_
  intro j hj
  have ht : 2^j<128 := (Nat.pow_lt_pow_right (show 1<(2:ℕ) by decide) hj)
  have hp : 0<2^j := by positivity
  unfold hasseD
  rw [a _ hp ht,hasseDeriv_apply_one _ hp,mul_zero,mul_zero,add_zero]

omit [CharP F 2] in
theorem mult_pow (p : F[X]) (pn : p≠0) (x : F) (k : ℕ) :
    (p^k).rootMultiplicity x=k*p.rootMultiplicity x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]

omit [CharP F 2] in
theorem root_of_large [IsAlgClosed F] {p : F[X]} (pd : p.natDegree≠0) :
    ∃ x : F, p.IsRoot x := by
  apply IsAlgClosed.exists_root
  intro eq
  apply pd
  simp [natDegree,eq]

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Ratio

-- Source unit Z45Rank.lean
section UnitOfZ45Rank
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

private def A (i : ℕ) := atIndex high5 (i+7)
private def B (i : ℕ) := (atIndex low5 i)^(2^7)
private def D (i : ℕ) := (atIndex high5 i)^(2^7)
private theorem rank3 :
    A 1 * (B 2 * D 3 - B 3 * D 2) +
    A 2 * (B 3 * D 1 - B 1 * D 3) +
    A 3 * (B 1 * D 2 - B 2 * D 1) ≠ 0 := by decide +kernel

theorem coeff_pow_128 (p : F[X]) (k : ℕ) :
    (p^(2^7)).coeff (k*2^7)=(p.coeff k)^(2^7) := by
  have t := congrArg (eval 0) (hasseDeriv_pow_two_pow_mul 7 k p)
  rw [eval_pow,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,hasseDeriv_coeff,hasseDeriv_coeff] at t
  simpa using t

theorem coeff_small (p : F[X]) (k : ℕ) (kp : 0< k) (ks : k<128) :
    (p^(2^7)).coeff k=0 := by
  have t := congrArg (eval 0)
    (hasseDeriv_pow_two_pow_of_not_dvd 7 k (Nat.not_dvd_of_pos_of_lt kp ks) p)
  rw [←coeff_zero_eq_eval_zero,hasseDeriv_coeff,eval_zero] at t
  simpa using t

theorem no_scalar (η : BF64 →+* F) (q : F[X]) (qd : q.natDegree<256) (z : F)
    (eq : linear η high5 + q = C z*(linear η low5 + q^(2^7))) : False := by
  have rel (i : ℕ) (lo : 1 ≤ i) (hi : i≤3) :
      η (A i) = (z*z^(2^7))*η (B i) - z*η (D i) := by
    have ep : 0<2^i := by positivity
    have lo' : 256≤2^(i+7) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show 8 ≤ i+7 by omega)
    have hi' : 2^i<128 := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show i < 7 by omega)
    have r := congrArg (fun p : F[X] => p.coeff (2^i)) eq
    have t := congrArg (fun p : F[X] => p.coeff (2^(i+7))) eq
    rw [coeff_add,coeff_linear,coeff_C_mul,coeff_add,coeff_linear,coeff_small q _ ep hi',add_zero] at r
    have val := eq_sub_of_add_eq' r
    have ld : (linear η low5).natDegree ≤ 64 := linear_degree_le η low5 6 (by decide)
    rw [coeff_add,coeff_linear,coeff_eq_zero_of_natDegree_lt (qd.trans_le lo'),add_zero,
      coeff_C_mul,coeff_add,coeff_eq_zero_of_natDegree_lt (ld.trans_lt (by omega : 64<2^(i+7))),
      zero_add,pow_add,coeff_pow_128,val,sub_pow_char_pow,mul_pow] at t
    unfold A B D
    rw [map_pow,map_pow]
    rw [t]
    ring
  have neq := (map_ne_zero η).mpr rank3
  apply neq
  simp only [map_add,map_sub,map_mul]
  rw [rel 1 (by decide) (by decide),rel 2 (by decide) (by decide),rel 3 (by decide) (by decide)]
  ring

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Rank

-- Source unit Z45Low.lean
section UnitOfZ45Low
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem cop_zero {a b : F[X]} (cop : IsCoprime a b) {x : F} (hb : b.IsRoot x) :
    a.rootMultiplicity x=0 := by
  apply rootMultiplicity_eq_zero
  intro ha
  obtain ⟨u,v,h⟩ := cop
  have t := congrArg (eval x) h
  change a.eval x=0 at ha
  change b.eval x=0 at hb
  simp [eval_mul,eval_add,ha,hb] at t

omit [CharP F 2] in
theorem mult_bound (p : F[X]) (pn : p≠0) (x : F) :
    p.rootMultiplicity x ≤ p.natDegree := by
  have t := natDegree_le_of_dvd (pow_rootMultiplicity_dvd p x) pn
  rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at t

variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
abbrev Split (S : Source F) (η : BF64 →+* F) (p : F[X]) :=
  Frame S 128 16384 (linear η high5) (linear η low5) p

theorem pure_e [IsAlgClosed F] (f : Split S η p) (u v : F[X]) (un : u≠0) (vn : v≠0)
    (eq : u*(S.J*S.e^127)=v*S.U)
    (small : S.e.natDegree≤15)
    (pur : ∀ i, 0 < i → i < 128 → hasseDeriv i u=0 ∧ hasseDeriv i v=0) :
    S.e.natDegree=0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := root_of_large hn
  have a := pure_mult u un (fun i ip lt => (pur _ ip lt).1) x
  have b := pure_mult v vn (fun i ip lt => (pur _ ip lt).2) x
  have hh : (S.e^S.ℓ).IsRoot x := by
    change eval x S.e = 0 at hx
    rw [IsRoot,eval_pow,hx,f.len,zero_pow (by decide : (128:ℕ)≠0)]
  have t := congrArg (rootMultiplicity x) eq
  have uu := mul_ne_zero f.jn (pow_ne_zero 127 f.en)
  rw [rootMultiplicity_mul (mul_ne_zero un uu),rootMultiplicity_mul uu,
    rootMultiplicity_mul (mul_ne_zero vn f.un),cop_zero f.red hx,cop_zero f.redU hh,
    mult_pow _ f.en] at t
  have hi := mult_bound S.e f.en x
  have hp := (rootMultiplicity_pos f.en).mpr hx
  omega

theorem test_low (f : Split S η p) (small : S.e.natDegree≤15) (pd : p.natDegree≤160)
    (i : ℕ) (ip : 0 < i) (hi : i < 128) :
    (hasseDeriv i (S.J*S.e^127)).natDegree ≤ 4000 ∧
    (hasseDeriv i S.U).natDegree ≤ 4000 := by
  have dh := hasseDeriv_linearized_natDegree_le_zero _ (linear_shape η high5) i ip
  have dl := hasseDeriv_linearized_natDegree_le_zero _ (linear_shape η low5) i ip
  have sub (T : F[X]) : hasseDeriv i (S.e^(2^7)*T) = S.e^(2^7)*hasseDeriv i T := by
    rw [order43_frob _ _ 7 _ hi.le,ite_eq_right (show i≠2^7 from hi.ne),add_zero]
  have dp : (S.e^(2^7)).natDegree≤1920 := by rw [natDegree_pow];norm_num;omega
  constructor
  · have eq : S.J*S.e^127 = S.e^(2^7) * linear η high5 + p*S.e^127 := by
      rw [f.ej]
      change _ = S.e^(127+1) * _ + _
      rw [pow_succ];ring
    rw [eq,map_add,sub]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans ((Nat.add_le_add dp dh).trans (by decide))
    · have r := natDegree_hasseDeriv_le i (p*S.e^127)
      have t := natDegree_mul_le (p:=p) (q:=S.e^127)
      rw [natDegree_pow] at t
      omega
  · rw [f.eu,f.len,show (128:ℕ)=2^7 by decide,mul_comm (linear η low5)]
    rw [map_add,sub,hasseDeriv_pow_two_pow_of_not_dvd 7 i (Nat.not_dvd_of_pos_of_lt ip hi),add_zero]
    exact natDegree_mul_le.trans ((Nat.add_le_add dp dl).trans (by decide))

theorem ratio_low [IsAlgClosed F] (f : Split S η p) (u v : F[X]) (un : u≠0) (vn : v≠0)
    (eq : u*(S.J*S.e^127)=v*S.U) (cop : IsCoprime u v)
    (du : u.natDegree≤2000) (dv : v.natDegree≤2000) :
    S.e.natDegree=0 ∧ p.natDegree≤160 ∧
      ∀ i, 0 < i → i < 128 → hasseDeriv i u=0 ∧ hasseDeriv i v=0 := by
  have ed : S.e^127 ∣ v := by
    have cp : IsCoprime (S.e^127) S.U := by
      apply IsCoprime.pow_left
      apply IsCoprime.of_isCoprime_of_dvd_left f.redU.symm
      rw [f.len]
      exact dvd_pow_self _ (by decide)
    exact cp.dvd_of_dvd_mul_right ⟨u*S.J,by rw [←eq];ring⟩
  have small : S.e.natDegree≤15 := by
    have t := natDegree_le_of_dvd ed vn
    rw [natDegree_pow] at t
    omega
  have d := congrArg natDegree eq
  rw [natDegree_mul un (mul_ne_zero f.jn (pow_ne_zero 127 f.en)),
    natDegree_mul f.jn (pow_ne_zero 127 f.en),natDegree_pow,natDegree_mul vn f.un,f.jd] at d
  have low : 11000≤ S.U.natDegree := by omega
  have pd : p.natDegree≤160 := by have := f.top;omega
  have pur := no_short_ratio _ _ u v f.un cop eq du dv low
    (fun i ip hi => (test_low f small pd i ip hi).1)
    (fun i ip hi => (test_low f small pd i ip hi).2)
  exact ⟨pure_e f u v un vn eq small pur,pd,pur⟩

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Low

-- Source unit Z45Extract.lean
section UnitOfZ45Extract
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem extract [IsAlgClosed F] (p : F[X]) (k : ℕ) (kp : 0< k)
    (pn : p≠0) (h : ∀ x : F, k ∣ p.rootMultiplicity x) : ∃ q : F[X], p=q^k := by
  by_cases pd : p.natDegree=0
  · obtain ⟨z,hz⟩ := natDegree_eq_zero.mp pd
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq z kp
    exact ⟨C v,by rw [←map_pow,hv,hz]⟩
  obtain ⟨x,hx⟩ := root_of_large pd
  have pos := (rootMultiplicity_pos pn).mpr hx
  have le : k≤ p.rootMultiplicity x := Nat.le_of_dvd pos (h x)
  obtain ⟨r,hr⟩ := (le_rootMultiplicity_iff pn).mp le
  have rn : r≠0 := by intro z;apply pn;rw [hr,z,mul_zero]
  have xn : (Polynomial.X-C x)≠0 := X_sub_C_ne_zero _
  have red : r.natDegree< p.natDegree := by
    rw [hr,natDegree_mul (pow_ne_zero _ xn) rn,natDegree_pow,natDegree_X_sub_C]
    omega
  have rh (y : F) : k ∣ r.rootMultiplicity y := by
    have hh := h y
    rw [hr,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ xn) rn),mult_pow _ xn] at hh
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hh
  obtain ⟨s,hs⟩ := extract r k kp rn rh
  exact ⟨(Polynomial.X-C x)*s,by rw [mul_pow,←hs,hr]⟩
termination_by p.natDegree

omit [CharP F 2] in
theorem reduce_pair (a b : F[X]) (an : a≠0) :
    ∃ (g u v : F[X]), g≠0 ∧ u≠0 ∧ IsCoprime u v ∧ a=g*u ∧ b=g*v := by
  let g := gcd b a
  let u := a/g
  let v := b/g
  have ng : g ≠ 0 := ne_zero_of_dvd_ne_zero an (gcd_dvd_right _ _)
  have ea : a=g*u := (EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right b a)).symm
  have eb : b=g*v := (EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left b a)).symm
  have gn := (mul_ne_zero_iff.mp (show g*u≠0 by rwa [←ea]))
  exact ⟨g,u,v,gn.1,gn.2,(isCoprime_div_gcd_div_gcd an).symm,ea,eb⟩

omit [CharP F 2] in
theorem strip (g u v : F[X]) (gn : g≠0) (cop : IsCoprime u v)
    (n : ℕ) (h : ∀ k, 0< k → k< n →
      hasseDeriv k (g*u)*(g*v)=hasseDeriv k (g*v)*(g*u)) :
    ∀ k, 0< k → k< n → hasseDeriv k u=0 ∧ hasseDeriv k v=0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro kp ks
    have t := h k kp ks
    rw [mul_comm g u,mul_comm g v,tail_split _ _ k kp (fun i ip lt => (ih i lt ip (lt.trans ks)).1),
       tail_split _ _ k kp (fun i ip lt => (ih i lt ip (lt.trans ks)).2)] at t
    have z : v * hasseDeriv k u = u * hasseDeriv k v := by
      apply mul_left_cancel₀ (pow_ne_zero 2 gn)
      linear_combination t
    exact ⟨proper_factor k kp (cop.dvd_of_dvd_mul_left ⟨_,z⟩),
      proper_factor k kp (cop.symm.dvd_of_dvd_mul_left ⟨_,z.symm⟩)⟩

theorem pair_root [IsAlgClosed F] (a b : F[X]) (an : a≠0)
    (h : ∀ k, 0< k → k<128 → hasseDeriv k a*b=hasseDeriv k b*a) :
    ∃ (g d w : F[X]), g≠0 ∧ d≠0 ∧ IsCoprime d w ∧
      a=g*d^128 ∧ b=g*w^128 := by
  obtain ⟨g,u,v,gn,un,cop,ea,eb⟩ := reduce_pair a b an
  rw [ea,eb] at h
  have hv := strip g u v gn cop _ h
  obtain ⟨d,hd⟩ := extract u 128 (by decide) un (pure_mult _ un fun i ip il => (hv _ ip il).1)
  have ex : ∃ w : F[X], v=w^128 := by
    by_cases vn : v=0
    · exact ⟨0,by rw [vn,zero_pow (by decide : (128:ℕ)≠0)]⟩
    exact extract v _ (by decide) vn (pure_mult _ vn fun i ip il => (hv _ ip il).2)
  obtain ⟨w,hw⟩ := ex
  have dn : d≠0 := by intro eq;apply un;rw [hd,eq,zero_pow (by decide : (128:ℕ)≠0)]
  rw [hd,hw] at cop
  exact ⟨g,d,w,gn,dn,(IsCoprime.pow_iff (by decide) (by decide)).mp cop,
    by rw [ea,hd],by rw [eb,hw]⟩

def PowerPair (a b : F[X]) : Prop :=
  ∃ (g d w : F[X]), g≠0 ∧ d≠0 ∧ IsCoprime d w ∧ a=g*d^128 ∧ b=g*w^128

theorem mod_pair [IsAlgClosed F] (a b p e r : F[X]) (an : a≠0)
    (eq : b=a*p^(2^7)+r*e^(2^7))
    (large : 100≤ e.natDegree) (ad : a.natDegree≤4000) (bd : b.natDegree≤4000) :
    PowerPair a b ∧ PowerPair a r := by
  have en : e≠0 := by intro n;rw [n,natDegree_zero] at large;omega
  have hz (k : ℕ) (kp : 0< k) (ks : k<128) :
      hasseDeriv k a*b=hasseDeriv k b*a ∧ hasseDeriv k a*r=hasseDeriv k r*a := by
    have df (x y : F[X]) : hasseDeriv k (x*y^(2^7))=hasseDeriv k x*y^(2^7) := by
      rw [mul_comm,order43_frob _ _ 7 k ks.le,ite_eq_right (show k≠2^7 from ks.ne),add_zero,mul_comm]
    have t := congrArg (hasseDeriv k) eq
    rw [map_add,df,df] at t
    have dv : hasseDeriv k a*b-hasseDeriv k b*a =
        e^(2^7)*(hasseDeriv k a*r-hasseDeriv k r*a) := by
      linear_combination hasseDeriv k a*eq - a*t
    have z : hasseDeriv k a*b=hasseDeriv k b*a := by
      by_contra ne
      have de := natDegree_le_of_dvd (show e^(2^7) ∣ _ from ⟨_,dv⟩) (sub_ne_zero.mpr ne)
      have da := natDegree_hasseDeriv_le k a
      have db := natDegree_hasseDeriv_le k b
      rw [natDegree_pow] at de
      have cut := de.trans ((natDegree_sub_le _ _).trans (max_le_max
         (natDegree_mul_le.trans (Nat.add_le_add (da.trans ad) bd))
         (natDegree_mul_le.trans (Nat.add_le_add (db.trans bd) ad))))
      norm_num at cut
      omega
    rw [z,sub_self] at dv
    exact ⟨z,sub_eq_zero.mp ((mul_eq_zero.mp dv.symm).resolve_left (pow_ne_zero _ en))⟩
  exact ⟨pair_root _ _ an (fun k kp ks => (hz k kp ks).1),
    pair_root _ _ an (fun k kp ks => (hz k kp ks).2)⟩

omit [CharP F 2] in
theorem PowerPair.orders {a b : F[X]} (h : PowerPair a b) (bn : b≠0) (x : F) :
    a.rootMultiplicity x % 128 = b.rootMultiplicity x % 128 := by
  obtain ⟨g,d,w,gn,dn,_,ha,hb⟩ := h
  have wn : w≠0 := by intro z;apply bn;rw [hb,z,zero_pow (by decide : (128:ℕ)≠0),mul_zero]
  rw [ha,hb,rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ dn)),
    rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ wn)),mult_pow _ dn,mult_pow _ wn]
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Extract

-- Source unit Z45Frob.lean
section UnitOfZ45Frob
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

theorem pair_square [IsAlgClosed F] (u v : F[X]) (un : u≠0) (vn : v≠0)
    (cop : IsCoprime u v) (eq : v*u.derivative+u*v.derivative=0) :
    ∃ r s : F[X], u=r^2 ∧ v=s^2 := by
  have up : u.derivative=0 := by
    rw [←hasseDeriv_one]
    apply proper_factor _ (by decide)
    apply cop.dvd_of_dvd_mul_left
    refine ⟨-v.derivative,?_⟩
    rw [hasseDeriv_one]
    linear_combination eq
  have vp : v.derivative=0 := by
    rw [up,mul_zero,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left un
  have sq (p : F[X]) (pn : p≠0) (dp : p.derivative=0) : ∃ q, p=q^2 := by
    apply extract p _ (by decide) pn
    intro x
    refine order43_div x p 1 pn (by simp) 1 ?_
    intro i hi
    have iz : i=0 := by omega
    rw [iz,pow_zero,hasseD,hasseDeriv_one,dp,derivative_one,mul_zero,mul_zero,add_zero]
  obtain ⟨r,hr⟩ := sq u un up
  obtain ⟨s,hs⟩ := sq v vn vp
  exact ⟨r,s,hr,hs⟩

theorem pair_frob [IsAlgClosed F] (J D : F[X]) (jn : J≠0) (dn : D≠0)
    (k : ℕ) (hz : ∀ i, i < k → hasseD (2^i) J D=0) :
    ∃ g u v : F[X], g≠0 ∧ u≠0 ∧ v≠0 ∧ IsCoprime u v ∧
       J=g*u^(2^k) ∧ D=g*v^(2^k) := by
  induction k with
  | zero =>
    obtain ⟨g,u,v,gn,un,cop,hj,hd⟩ := reduce_pair J D jn
    have vn : v≠0 := by intro n;apply dn;rw [hd,n,mul_zero]
    exact ⟨g,u,v,gn,un,vn,cop,by simpa using hj,by simpa using hd⟩
  | succ k ih =>
    obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩ := ih (fun i hi => hz i (by omega))
    have top := hz k (by omega)
    rw [hasseD,hj,hd,mul_comm g (u^_),mul_comm g (v^_),order43_frob u g k _ le_rfl,
      order43_frob v g k _ le_rfl,ite_eq_left rfl,ite_eq_left rfl] at top
    have root : (v*u.derivative+u*v.derivative)^(2^k)=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 gn)
      rw [add_pow_char_pow _ _ 2,mul_pow,mul_pow]
      linear_combination top -
        u^(2^k)*v^(2^k)*g*(hasseDeriv (2^k) g)*CharTwo.two_eq_zero (R:=F[X])
    have eq := eq_zero_of_pow_eq_zero root
    obtain ⟨r,s,hr,hs⟩ := pair_square u v un vn cop eq
    have rn : r≠0 := by intro z;apply un;rw [hr,z,_root_.sq,zero_mul]
    have sn : s≠0 := by intro z;apply vn;rw [hs,z,_root_.sq,zero_mul]
    rw [hr,hs] at cop
    refine ⟨g,r,s,gn,rn,sn,(IsCoprime.pow_iff (by decide) (by decide)).mp cop,?_,?_⟩
    · rw [hj,hr,←pow_mul,pow_succ']
    · rw [hd,hs,←pow_mul,pow_succ']

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Frob

-- Source unit Z45Field.lean
section UnitOfZ45Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

def left5 : List BF64 := [elt 14420655465752952238,elt 4710471732561905925,elt 10831700162888645672,elt 12520946048692256141,elt 6499741950313146293,elt 3163616784797158899,elt 8108592117424070881]
def right5 : List BF64 := [elt 5350820038331330747,elt 8613978429838502255,elt 14261670969345297925,elt 12254737762656960975,elt 10182419844843396460,elt 17961042017278059423,elt 17727181491632236913,1]
private theorem split : high5 = plus left5 (shift 7 right5) := by decide +kernel
private theorem contrast :
    atIndex right5 5 * atIndex low5 6 - atIndex right5 6 * atIndex low5 5 ≠ 0 := by decide +kernel

theorem upper5 (η : BF64 →+* F) :
    linear η high5=linear η left5+(linear η right5)^(2^7) := by
  unfold linear
  rw [split,lplus,lshift]

theorem skewer (η : BF64 →+* F) (z : F) (zn : z≠0) (w : F[X]) (wd : w.natDegree=1) :
    let a := (w.coeff 1)^(2^7)
    let B := linear η low5 * C z + w^(2^7)
    32 ≤ (B-C a*linear η right5).natDegree ∧
      (B-C a*linear η right5).natDegree≤64 := by
  let a := (w.coeff 1)^(2^7)
  let B := linear η low5 * C z + w^(2^7)
  let T := B-C a*linear η right5
  change 32≤ T.natDegree ∧ T.natDegree≤64
  have zero (i : ℕ) (lo : 0 < i) (hi : i < 128) :
      T.coeff i=(linear η low5).coeff i*z - a*(linear η right5).coeff i := by
    unfold T B
    rw [coeff_sub,coeff_add,coeff_mul_C,coeff_small w i lo hi,add_zero,coeff_C_mul]
  have low : (linear η low5).natDegree ≤ 64 := linear_degree_le η low5 6 (by decide)
  have high : (linear η right5).natDegree ≤ 128 := linear_degree_le η right5 7 (by decide)
  constructor
  · by_contra! h
    have r := coeff_eq_zero_of_natDegree_lt (show T.natDegree<2^5 by norm_num;omega)
    have s := coeff_eq_zero_of_natDegree_lt (show T.natDegree<2^6 by norm_num;omega)
    rw [zero _ (by decide) (by decide),coeff_linear,coeff_linear] at r s
    apply (mul_ne_zero ((map_ne_zero η).mpr contrast) zn)
    rw [map_sub,map_mul,map_mul]
    linear_combination η (atIndex right5 5)*s - η (atIndex right5 6)*r
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  by_cases ht : 128< n
  · apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt _ ht
    apply (natDegree_sub_le _ _).trans
    apply max_le _ ((natDegree_C_mul_le _ _).trans high)
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le.trans (Nat.add_le_add low (natDegree_C z).le)).trans (by decide)
    · rw [natDegree_pow,wd];decide
  by_cases top : n=128
  · subst n
    unfold T B a
    rw [coeff_sub,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt (low.trans_lt (by decide : 64<128)),
      zero_mul,zero_add,coeff_C_mul,show (128:ℕ)=2^7 by decide,coeff_linear,
      show atIndex right5 7=1 by decide +kernel,map_one η,mul_one]
    rw [show (w^(2^7)).coeff (2^7)=(w.coeff 1)^(2^7) by simpa using coeff_pow_128 w 1,sub_self]
  rw [zero _ (by omega) (by omega),coeff_eq_zero_of_natDegree_lt (low.trans_lt hn)]
  have miss : (linear η right5).coeff n=0 := by
    by_contra ne
    obtain ⟨i,rfl⟩ := linear_shape η right5 n ne
    by_cases h : i≤6
    · have r : 2^i≤64 := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
      omega
    · have r : 128≤2^i := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 7 ≤ i by omega)
      omega
  rw [miss,zero_mul,mul_zero,sub_zero]

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Field

-- Source unit Z45Link.lean
section UnitOfZ45Link
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}

structure Link (S : Source F) (a b c Zp W : F[X]) : Prop where
  an : a≠0
  bn : b≠0
  cn : c≠0
  zn : Zp≠0
  wn : W≠0
  da : a.natDegree≤900
  db : b.natDegree≤900
  dc : c.natDegree≤900
  az : Zp = a*S.U+b*S.e^(2^7)
  bw : W*S.e^(2^7) = a*S.J+c*S.e
  eqZ : Zp*S.J= -(c*S.e*S.U)
  eqW : W*S.U= -(b*S.J)
  eqP : Zp*W=b*c*S.e
  large : 15104≤ S.U.natDegree

variable {a b c Zp W : F[X]}

omit [CharP F 2] in
theorem build_link (f : Split S η p) (an : a≠0) (bn : b≠0) (cn : c≠0)
    (da : a.natDegree≤900) (db : b.natDegree≤900) (dc : c.natDegree≤900)
    (large : 15104≤ S.U.natDegree)
    (eq : a*S.J*S.U+b*S.J*S.e^(2^7)+c*S.e*S.U=0) :
    ∃ Zp W, Link S a b c Zp W := by
  let Zp := a*S.U + b*S.e^(2^7)
  have cp := f.redU
  rw [f.len,show (128:ℕ)=2^7 by decide] at cp
  have dv : S.e^(2^7) ∣ a*S.J+c*S.e := by
    apply cp.symm.dvd_of_dvd_mul_right
    refine ⟨-(b*S.J),?_⟩
    linear_combination eq
  obtain ⟨W,hw⟩ := dv
  have bw := (mul_comm W _).trans hw.symm
  have eqZ : Zp*S.J= -(c*S.e*S.U) := by unfold Zp;linear_combination eq
  have eqW : W*S.U= -(b*S.J) := by
    apply mul_right_cancel₀ (pow_ne_zero (2^7) f.en)
    linear_combination eq+S.U*bw
  have zn : Zp≠0 := by
    intro z
    apply neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero cn f.en) f.un)
    rw [←eqZ,z,zero_mul]
  have wn : W≠0 := by
    intro z
    apply neg_ne_zero.mpr (mul_ne_zero bn f.jn)
    rw [←eqW,z,zero_mul]
  have eqP : Zp*W=b*c*S.e := by
    apply mul_right_cancel₀ f.jn
    linear_combination W*eqZ-c*S.e*eqW
  exact ⟨Zp,W,an,bn,cn,zn,wn,da,db,dc,rfl,bw,eqZ,eqW,eqP,large⟩

omit [CharP F 2] in
theorem sizes (f : Split S η p) (t : Link S a b c Zp W) :
    110≤ S.e.natDegree ∧ S.e.natDegree≤137 ∧ p.natDegree≤150 ∧ Zp.natDegree≤4000 := by
  have zj := congrArg natDegree t.eqZ
  rw [natDegree_mul t.zn f.jn,natDegree_neg,natDegree_mul (mul_ne_zero t.cn f.en) f.un,
    natDegree_mul t.cn f.en,f.jd] at zj
  have wu := congrArg natDegree t.eqW
  rw [natDegree_mul t.wn f.un,natDegree_neg,natDegree_mul t.bn f.jn,f.jd] at wu
  have we := congrArg natDegree t.bw
  rw [natDegree_mul t.wn (pow_ne_zero _ f.en),natDegree_pow] at we
  have wg := we.le.trans ((natDegree_add_le _ _).trans
    (max_le_max natDegree_mul_le natDegree_mul_le))
  rw [f.jd] at wg
  have au : a*S.U=Zp-b*S.e^(2^7) := by rw [t.az,add_sub_cancel_right]
  have zu := congrArg natDegree au
  rw [natDegree_mul t.an f.un] at zu
  have zg := zu.le.trans ((natDegree_sub_le _ _).trans (max_le_max le_rfl natDegree_mul_le))
  rw [natDegree_pow] at zg
  have hh := t.large
  have da := t.da
  have db := t.db
  have dc := t.dc
  have top := f.top
  norm_num at wg zg
  omega

theorem form [IsAlgClosed F] (f : Split S η p) (t : Link S a b c Zp W) :
    PowerPair a Zp ∧ PowerPair a (a*linear η low5+b) ∧
    PowerPair (a*S.e) (a*S.e*linear η left5+a*p+c*S.e) ∧ PowerPair (a*S.e) W := by
  obtain ⟨lo,hi,pd,zd⟩ := sizes f t
  have ll : 100≤ S.e.natDegree := by omega
  have z : Zp=a*p^(2^7)+(a*linear η low5+b)*S.e^(2^7) := by
    rw [t.az,f.eu,f.len,show (128:ℕ)=2^7 by decide]
    ring
  obtain ⟨m,n⟩ := mod_pair _ _ _ _ _ t.an z ll (t.da.trans (by decide)) zd
  have r : a*S.e*linear η left5+a*p+c*S.e =
      a*S.e*(linear η right5)^(2^7)+W*S.e^(2^7) := by
    rw [t.bw,f.ej,upper5]
    linear_combination -(a*S.e*(linear η right5)^(2^7))*CharTwo.two_eq_zero (R:=F[X])
  have da := t.da
  have dc := t.dc
  have small : (a*S.e).natDegree ≤ 1037 :=
    natDegree_mul_le.trans (Nat.add_le_add da hi)
  have vd : (a*S.e*linear η left5+a*p+c*S.e).natDegree ≤ 4000 := by
    have low : (linear η left5).natDegree≤64 := linear_degree_le η left5 6 (by decide)
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans ((Nat.add_le_add small low).trans (by decide)))
        (natDegree_mul_le.trans ((Nat.add_le_add da pd).trans (by decide)))))
      (natDegree_mul_le.trans ((Nat.add_le_add dc hi).trans (by decide))))
  exact ⟨m,n,mod_pair _ _ _ _ _ (mul_ne_zero t.an f.en) r ll (small.trans (by decide)) vd⟩

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Link

-- Source unit Z45Count.lean
section UnitOfZ45Count
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]

theorem power_sum (η : BF64 →+* F) (d w : F[X]) (dn : d≠0) (cop : IsCoprime d w) :
    let B := linear η low5*d^(2^7)+w^(2^7)
    B≠0 ∧ B.natDegree=max (64+128*d.natDegree) (128*w.natDegree) ∧
    ∀ x : F, B.rootMultiplicity x≤1 := by
  let Lp := linear η low5
  let B := Lp*d^(2^7)+w^(2^7)
  have ld : Lp.natDegree=64 := linear_degree η low5 6 (by decide) (by decide +kernel)
  have ln : Lp≠0 := by intro n;rw [n,natDegree_zero] at ld;omega
  have bd : B.natDegree=max (64+128*d.natDegree) (128*w.natDegree) := by
    have dt : (Lp*d^(2^7)).natDegree=64+128*d.natDegree := by
      rw [natDegree_mul ln (pow_ne_zero _ dn),ld,natDegree_pow];rfl
    have wt : (w^(2^7)).natDegree=128*w.natDegree := natDegree_pow _ _
    unfold B
    rcases lt_or_gt_of_ne (show (Lp*d^(2^7)).natDegree≠(w^(2^7)).natDegree by omega) with lt|gt
    · rw [natDegree_add_eq_right_of_natDegree_lt lt,wt,max_eq_right (by omega)]
    · rw [natDegree_add_eq_left_of_natDegree_lt gt,dt,max_eq_left (by omega)]
  have bn : B≠0 := by intro n;rw [n,natDegree_zero] at bd;omega
  refine ⟨bn,bd,?_⟩
  intro x
  change B.rootMultiplicity x≤1
  by_cases root : B.IsRoot x
  · have de : d.eval x≠0 := by
      intro hx
      have cp : w.eval x≠0 := by
        obtain ⟨r,s,e⟩ := cop
        intro z
        have h := congrArg (eval x) e
        simp [eval_mul,eval_add,hx,z] at h
      change B.eval x=0 at root
      unfold B at root
      rw [eval_add,eval_mul,eval_pow,eval_pow,hx,zero_pow (by decide : (2:ℕ)^7≠0),
         mul_zero,zero_add] at root
      exact pow_ne_zero _ cp root
    have dp (r : F[X]) : derivative (r^(2^7))=0 := by
      rw [←hasseDeriv_one]
      exact hasseDeriv_pow_two_pow_of_not_dvd 7 1 (by decide) _
    have dl : Lp.derivative=C (η (atIndex low5 0)) := by
      rw [←hasseDeriv_one,hasseDeriv_linearized_eq_C _ (linear_shape η low5) _ (by decide)]
      exact congrArg C (coeff_linear η low5 0)
    have nz : B.derivative.eval x≠0 := by
      unfold B
      rw [derivative_add,derivative_mul,dp,dp,mul_zero,add_zero,add_zero,dl,
        eval_mul,eval_C,eval_pow]
      exact mul_ne_zero ((map_ne_zero η).mpr (by decide +kernel : atIndex low5 0≠0)) (pow_ne_zero _ de)
    have zn : B.derivative≠0 := fun n => nz (by rw [n,eval_zero])
    have dz := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero B x zn
    rw [rootMultiplicity_eq_zero (show ¬B.derivative.IsRoot x from nz)] at dz
    omega
  · rw [rootMultiplicity_eq_zero root];decide

omit [CharP F 2] in
theorem tiny_add {q r s : F[X]} (qn : q≠0) (rn : r≠0) (sn : s≠0)
    (id : r=q+s) (x : F) (n : ℕ) (h1 : n≤ q.rootMultiplicity x) (h2 : n≤ r.rootMultiplicity x) :
    n≤ s.rootMultiplicity x := by
  apply (le_rootMultiplicity_iff sn).mpr
  rw [show s=r-q by rw [id,add_sub_cancel_left]]
  exact dvd_sub ((le_rootMultiplicity_iff rn).mp h2) ((le_rootMultiplicity_iff qn).mp h1)

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Count

-- Source unit Z45Trace.lean
section UnitOfZ45Trace
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

omit [CharP F 2] in
theorem on_e (f : Split S η p) (t : Link S a b c Zp W) (x : F) (hx : S.e.IsRoot x) :
    W.rootMultiplicity x=b.rootMultiplicity x := by
  have hv : (S.e^S.ℓ).IsRoot x := by
    change eval x S.e =0 at hx
    rw [IsRoot,eval_pow,hx,f.len,zero_pow (by decide : (128:ℕ)≠0)]
  have r := congrArg (rootMultiplicity x) t.eqW
  have hn : (-1:F[X]).rootMultiplicity x=0 := rootMultiplicity_eq_zero (by simp)
  rw [←neg_one_mul,rootMultiplicity_mul (mul_ne_zero t.wn f.un),
    rootMultiplicity_mul (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero t.bn f.jn)),
    rootMultiplicity_mul (mul_ne_zero t.bn f.jn),cop_zero f.redU hv,cop_zero f.red hx,hn] at r
  omega

omit [CharP F 2] in
theorem excess (f : Split S η p) (t : Link S a b c Zp W)
    (az : PowerPair a Zp) (aw : PowerPair (a*S.e) W)
    (x : F) (miss : ¬S.e.IsRoot x) (hb : b.rootMultiplicity x=a.rootMultiplicity x+1) :
    127≤ c.rootMultiplicity x := by
  have he := rootMultiplicity_eq_zero miss
  have m := az.orders t.zn x
  have n := aw.orders t.wn x
  rw [rootMultiplicity_mul (mul_ne_zero t.an f.en)] at n
  have r := congrArg (rootMultiplicity x) t.eqP
  rw [rootMultiplicity_mul (mul_ne_zero t.zn t.wn),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero t.bn t.cn) f.en),
    rootMultiplicity_mul (mul_ne_zero t.bn t.cn)] at r
  by_contra! h
  have ha : c.rootMultiplicity x+1≤ a.rootMultiplicity x := by omega
  have hw : c.rootMultiplicity x+1≤ W.rootMultiplicity x := by omega
  have aw' := mul_ne_zero t.wn (pow_ne_zero (2^7) f.en)
  have hc := tiny_add (mul_ne_zero t.an f.jn) aw' (mul_ne_zero t.cn f.en) t.bw
    x (c.rootMultiplicity x+1)
    (by rw [rootMultiplicity_mul (mul_ne_zero t.an f.jn)];omega)
    (by rw [rootMultiplicity_mul aw'];omega)
  rw [rootMultiplicity_mul (mul_ne_zero t.cn f.en)] at hc
  omega

omit [CharP F 2] in
theorem trace_bound (f : Split S η p) (t : Link S a b c Zp W)
    (az : PowerPair a Zp) (aw : PowerPair (a*S.e) W)
    (B d g : F[X]) (gn : g≠0) (dn : d≠0) (bn : B≠0)
    (ea : a=g*d^128) (eb : b=g*B)
    (small : ∀ x : F, B.rootMultiplicity x≤1) (cheap : ∀ x : F, B.IsRoot x → d.rootMultiplicity x=0)
    (x : F) : S.e.rootMultiplicity x % 128 ≤ B.rootMultiplicity x ∧
        127*B.rootMultiplicity x ≤ 127*(S.e.rootMultiplicity x%128) + c.rootMultiplicity x := by
  have ha := congrArg (rootMultiplicity x) ea
  have hb := congrArg (rootMultiplicity x) eb
  rw [rootMultiplicity_mul (mul_ne_zero gn (pow_ne_zero _ dn)),mult_pow _ dn] at ha
  rw [rootMultiplicity_mul (mul_ne_zero gn bn)] at hb
  have sb := small x
  by_cases hx : S.e.IsRoot x
  · have h := aw.orders t.wn x
    rw [rootMultiplicity_mul (mul_ne_zero t.an f.en),on_e f t x hx] at h
    omega
  have he := rootMultiplicity_eq_zero hx
  by_cases bp : 0< B.rootMultiplicity x
  · have de := cheap x ((rootMultiplicity_pos bn).mp bp)
    have hc := excess f t az aw x hx (by omega)
    omega
  omega

omit [CharP F 2] in
theorem trace_sum [IsAlgClosed F] (e B c : F[X]) (lo : 110≤ e.natDegree) (hi : e.natDegree≤137)
    (cost : c.natDegree≤900) (large : 64≤ B.natDegree)
    (h : ∀ x : F, e.rootMultiplicity x % 128 ≤ B.rootMultiplicity x ∧
        127*B.rootMultiplicity x ≤ 127*(e.rootMultiplicity x%128) + c.rootMultiplicity x) :
    110≤ B.natDegree ∧ B.natDegree≤144 ∧ ∀ x : F, e.rootMultiplicity x ≤ B.rootMultiplicity x := by
  let R := e.roots.toFinset ∪ B.roots.toFinset
  have es := sum_multiplicities_eq_degree e R Finset.subset_union_left
  have bs := sum_multiplicities_eq_degree B R Finset.subset_union_right
  have cs := sum_multiplicities_le_degree c R
  have u := Finset.sum_le_sum (s:=R) fun x _ => (h x).1
  have v := Finset.sum_le_sum (s:=R) fun x _ => (h x).2
  have z : (∑ x∈R, e.rootMultiplicity x) =
      ∑ x∈R, (e.rootMultiplicity x%128+128*(e.rootMultiplicity x/128)) :=
    Finset.sum_congr rfl fun x _ => (Nat.mod_add_div _ _).symm
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at v z
  refine ⟨by omega,by omega,?_⟩
  intro x
  by_cases hx : x∈R
  · have small : e.rootMultiplicity x/128 ≤ ∑ y∈R, e.rootMultiplicity y/128 :=
      Finset.single_le_sum (f:=fun y => e.rootMultiplicity y/128) (fun _ _ => Nat.zero_le _) hx
    have := (h x).1
    omega
  have hn : x∉e.roots.toFinset := fun t => hx (Finset.mem_union_left _ t)
  rw [←count_roots,Multiset.count_eq_zero.mpr (fun z => hn (Multiset.mem_toFinset.mpr z))]
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end UnitOfZ45Trace
