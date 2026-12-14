-- Keep memory-intensive proofs sequential on the verifier.
import ProximityPrize.SubmissionBinaryLower.GroupOfGateMiddle41
import ProximityPrize.SubmissionBinaryLower.GroupOfZ43Test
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

theorem z43_normal {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (y : K) (x : L) :
    let A := ((D.gj 2).map ι).rootMultiplicity x
    let T₀ := ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x
    let w := ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x
    let u := (Ndom.map ι).rootMultiplicity x
    w % 4 = (2 * A + 2 * u) % 4 ∧
    A + T₀ - 1 ≤ w ∧ (A + T₀ = 1 → w = 0) ∧
    (A + T₀ < w + u → T₀ % 4 = A % 4) := by
  obtain ⟨μ, d, r, hμn, hdn, hrn, hWform,hcy⟩ := zero_middle_normal_form_clear43 S mid R T normal
  have hWn : (D.gj 2 * D.gj 0).derivative ≠ 0 := (zero_middle_resultant_identity S mid 0).2.2.1
  have hmap_ne : ∀ p : K[X], p ≠ 0 → p.map ι ≠ 0 :=
    fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
  have hW_mod : ∀ x : L,
      ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
        (2 * ((D.gj 2).map ι).rootMultiplicity x + 2 * (Ndom.map ι).rootMultiplicity x) % 4 := by
    intro x
    have hM := congrArg (Polynomial.map ι) hWform
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] at hM
    have hrm := congrArg (fun p : L[X] => p.rootMultiplicity x) hM
    have hLne : (D.gj 2 * D.gj 0).derivative.map ι ≠ 0 := hmap_ne _ hWn
    have hdne : (d.map ι) ^ 4 ≠ 0 := pow_ne_zero 4 (hmap_ne d hdn)
    have hμL : ι μ ≠ 0 := fun z => hμn (ι.injective (z.trans (map_zero ι).symm))
    have hcne : C (ι μ) ≠ 0 := C_ne_zero.mpr hμL
    have hane : ((D.gj 2).map ι) ^ 2 ≠ 0 := pow_ne_zero 2 (hmap_ne _ D.g2_ne_zero)
    have hMne : (Ndom.map ι) ^ 2 ≠ 0 := pow_ne_zero 2 (hmap_ne Ndom Ndom_ne_zero)
    have hrne : (r.map ι) ^ 4 ≠ 0 := pow_ne_zero 4 (hmap_ne r hrn)
    rw [rootMultiplicity_mul (mul_ne_zero hLne hdne),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hcne hane) hMne) hrne),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hcne hane) hMne),
      rootMultiplicity_mul (mul_ne_zero hcne hane),
      rootMultiplicity_pow_eq _ (hmap_ne d hdn),
      rootMultiplicity_pow_eq _ (hmap_ne _ D.g2_ne_zero),
      rootMultiplicity_pow_eq _ (hmap_ne Ndom Ndom_ne_zero),
      rootMultiplicity_pow_eq _ (hmap_ne r hrn),
      rootMultiplicity_C_ne_zero _ hμL, zero_add] at hrm
    omega
  have hW_deriv_prop : ∀ (y : K) (x : L),
      ((D.gj 2).map ι).rootMultiplicity x +
        ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x - 1 ≤
        ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x ∧
      (((D.gj 2).map ι).rootMultiplicity x +
        ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x = 1 →
        ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x = 0) := by
    intro y x
    have hAC := (zero_middle_resultant_identity S mid y).2.1
    have hCn := (zero_middle_resultant_identity S mid y).2.2.2.1
    have hPne : (D.gj 2 * (D.gj 0 + D.gj 2 * C (y ^ 4))).map ι ≠ 0 :=
      hmap_ne _ (mul_ne_zero D.g2_ne_zero hCn)
    have hPmul : ((D.gj 2 * (D.gj 0 + D.gj 2 * C (y ^ 4))).map ι).rootMultiplicity x =
        ((D.gj 2).map ι).rootMultiplicity x + ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x := by
      rw [Polynomial.map_mul,
        rootMultiplicity_mul (mul_ne_zero (hmap_ne _ D.g2_ne_zero) (hmap_ne _ hCn))]
    have hPd : ((D.gj 2 * (D.gj 0 + D.gj 2 * C (y ^ 4))).map ι).derivative =
        (D.gj 2 * D.gj 0).derivative.map ι := by
      rw [derivative_map, hAC]
    refine ⟨?_, ?_⟩
    · rw [← hPmul, ← hPd]
      exact rootMultiplicity_derivative_ge _ x (hPd.symm ▸ hmap_ne _ hWn)
    · intro h1
      rw [← hPd]
      exact rootMultiplicity_derivative_eq_zero_of_one _ x hPne (hPmul.trans h1)
  dsimp only
  refine ⟨hW_mod x,(hW_deriv_prop y x).1,(hW_deriv_prop y x).2,?_⟩
  obtain ⟨d₀,v,dn,eq⟩ := hcy y
  have em := congrArg (Polynomial.map ι) eq
  conv_rhs at em => rw [Polynomial.map_add]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] at em
  have hnμ : ι μ ≠ 0 := fun z => hμn (ι.injective (z.trans (map_zero ι).symm))
  exact z43_fourth x _ _ _ _ _ _ _ hnμ (hmap_ne _ D.g2_ne_zero)
    (hmap_ne _ (zero_middle_resultant_identity S mid y).2.2.2.1)
    (hmap_ne _ dn) (hmap_ne _ hWn) (hmap_ne _ Ndom_ne_zero) em

noncomputable def z43_node : I ↪ L := ⟨fun i => ι (BinaryIRSProfile.domain i),
    fun _ _ e => BinaryIRSProfile.domain.injective (ι.injective e)⟩

noncomputable def z43_sites (D : KerD45Data) (k : ℕ) : Finset L :=
  (Finset.univ.filter fun i => D.k i = k).map z43_node

theorem z43_site (D : KerD45Data) (k : ℕ) (i : I) :
    z43_node i ∈ z43_sites D k ↔ D.k i = k := by
  simp only [z43_sites,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
    z43_node.injective.eq_iff,exists_eq_right]

theorem z43_zero (D : KerD45Data) : (z43_sites D 0).card = D.n0 := by
  unfold z43_sites KerD45Data.n0
  rw [Finset.card_map]
theorem z43_first (D : KerD45Data) : (z43_sites D 1).card = D.n1 := by
  unfold z43_sites KerD45Data.n1
  rw [Finset.card_map]

theorem z43_M : (Ndom.map ι).natDegree = 2097152 := by
  rw [natDegree_map_eq_of_injective ι.injective]
  unfold Ndom
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    BinaryIRSProfile.card_index]
 
theorem z43_linear : ∀ i, (Ndom.map ι).coeff i ≠ 0 → ∃ k : ℕ, i = 2^k := by
  intro i hi
  have ⟨h, _⟩ := B6401Params.subDomPoly_linearized_and_coeff1 21 le_rfl
  rw [B6401Params.subDomPoly_21] at h
  apply h
  intro z
  exact hi (by rw [coeff_map,z,map_zero])

theorem z43_out_num (A c w f : ℕ) (hmod : w % 4 = (2*A) % 4)
    (hlo : A+c-1 ≤ w) (h1 : A+c = 1 → w = 0)
    (hc : A+c < w → c % 4 = A % 4)
    (hl : min (5*A) (min (A+4*c) (c+4*w)) ≤ f) :
    A ≤ f ∧ (A = f → ∀ m, 2*A + m = 5*w → z43other A m) := by
  refine ⟨(arith_outside _ _ _ hlo hmod h1).trans hl,?_⟩
  intro hf m hm
  by_cases le : w ≤ A
  · exact Or.inl (by omega)
  right
  have ha : 4 ∣ A := by
    by_cases hz : A = 0
    · omega
    have cz : c = 0 := by omega
    have hh := hc (by omega)
    omega
  exact ⟨ha,(w-A)/4,by omega⟩

theorem z43_out {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (x : L) (away : ∀ i, z43_node i ≠ x) :
    let A := ((D.gj 2).map ι).rootMultiplicity x
    let f := (D.ResY.map ι).rootMultiplicity x
    let w := ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x
    A ≤ f ∧ (A = f → ∀ m, 2*A + m = 5*w → z43other A m) := by
  have u := z43_normal S mid R T normal 0 x
  dsimp only at u
  rw [rootMultiplicity_Ndom_outside x away, mul_zero,add_zero,add_zero] at u
  have l := ord_ResY_lower_bound S mid 0 x 0 0 (by simp) (by simp)
  simp only [mul_zero,add_zero] at l
  exact z43_out_num _ _ _ _ u.1 u.2.1 u.2.2.1 u.2.2.2 l

theorem z43_in_num (A c w f m : ℕ) (hmod : w % 4 = (2*A+2) % 4)
    (hlo : A+c-1 ≤ w) (h1 : A+c = 1 → w = 0)
    (hc : A+c < w+1 → c % 4 = A % 4) (hC : 1 ≤ c)
    (hl : min (5*A+8) (min (A+4*c) (c+4*w)) ≤ f) (hf : f = A+4)
    (hm : 2*A+10+m = 5*w+8) : z43clean A m := by
  have ha : 0 < A := by omega
  have cs : c = 1 := by omega
  refine ⟨ha,w,by omega,by omega,hmod,?_⟩
  intro hgt
  have hu := hc (by omega)
  omega

noncomputable def z43bonus (D : KerD45Data) (i : I) : ℕ :=
  (if D.k i = 2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) = 0 then 1 else 0) +
  (if 3 ≤ D.k i then 16 else 0)

