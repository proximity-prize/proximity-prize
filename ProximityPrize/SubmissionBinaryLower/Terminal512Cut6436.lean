import ProximityPrize.SubmissionBinaryLower.TerminalLocator6422
import ProximityPrize.SubmissionBinaryLower.TerminalSeparable6422

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

private theorem frobenius_coeff (h : K[X]) (i j : ℕ) :
    (h^(2^j)).coeff (i * 2^j) = (h.coeff i)^(2^j) := by
  have eq : h = ∑ n ∈ h.support, monomial n (h.coeff n) := h.sum_monomial_eq.symm
  conv_lhs => rw [eq, sum_pow_char_pow, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [monomial_pow, coeff_monomial, Finsupp.single_eq_same]
  · intro n _ ni
    have ne : i * 2^j ≠ n * 2^j := fun z =>
      ni (Nat.eq_of_mul_eq_mul_right (by positivity) z.symm)
    rw [monomial_pow, coeff_monomial, Finsupp.single_eq_of_ne ne]
  · intro out
    rw [notMem_support_iff.mp out, monomial_zero_right, zero_pow (by positivity), coeff_zero]

private theorem gap512 (Z₁ J e M : K[X]) (γ : K)
    (lin : IsLinearized M) (locator_degree : M.natDegree = 2097152) (gn : γ ≠ 0)
    (de : e.natDegree = 0) (dy : Z₁.natDegree = 1024)
    (src : M * e^2048 = C γ * Z₁ + J^2048) :
    ∃ c : K, (J - C c * Z₁).natDegree ≤ 512 := by
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp de
  rw [← hb, ← map_pow, show (2048:ℕ)=2^11 from rfl] at src
  have gap (i j : ℕ) (lo : 2^j < i) (hi : i < 2^(j+1)) : M.coeff i = 0 := by
    by_contra nz
    obtain ⟨n,hn⟩ := lin i nz
    rw [hn] at lo hi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp lo
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hi
    omega
  have yn : Z₁.coeff 1024 ≠ 0 := by
    rw [← dy]
    exact leadingCoeff_ne_zero.mpr (fun z => by rw [z, natDegree_zero] at dy; contradiction)
  refine ⟨J.coeff 1024 / Z₁.coeff 1024, ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub, coeff_C_mul]
  by_cases eq : i = 1024
  · rw [eq, div_mul_cancel₀ _ yn, sub_self]
  have y0 : Z₁.coeff i = 0 := by
    rcases lt_or_gt_of_ne eq with h | h
    · have cp := congrArg (fun f : K[X] => f.coeff i) src
      rw [coeff_mul_C, gap i 9 (by omega) (by omega), zero_mul, coeff_add, coeff_C_mul,
        vanishing_between_powers J 11 i (by omega) (by omega), add_zero] at cp
      exact (mul_eq_zero.mp cp.symm).resolve_left gn
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hN : M.coeff (i * 2^11) = 0 := by
    rcases lt_or_gt_of_ne eq with h | h
    · exact gap _ 20 (by omega) (by omega)
    · exact coeff_eq_zero_of_natDegree_lt (by rw [locator_degree]; omega)
  have cp := congrArg (fun f : K[X] => f.coeff (i * 2^11)) src
  rw [coeff_mul_C, hN, zero_mul, coeff_add, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (show Z₁.natDegree < i * 2^11 by omega),
    mul_zero, zero_add, frobenius_coeff] at cp
  rw [y0, mul_zero, sub_zero]
  by_contra nz
  exact pow_ne_zero _ nz cp.symm

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem terminal_locator_512_cut (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e : K[X]) (gd : A.secondG B = J ^ (2 ^ 9)) (ed : B.den = e ^ (2 ^ 9))
    (lt : (alphaY (C A.eta) B.num B.den).natDegree < 2048) :
    let Y₂ := alphaY (C A.eta) B.num B.den
    e.natDegree = 0 ∧ Y₂.natDegree = 1024 ∧
      (∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512) := by
  intro Y₂
  obtain ⟨low,high,ld,_,split⟩ := native_locator_exact_split 9 (by decide)
  have deg := A.locator_degree_exact_6422 B 9 J e gd ed low high ld split
  have dend : B.den.natDegree = 512 * e.natDegree := by
    rw [ed,natDegree_pow,show (2:ℕ)^9 = 512 by decide]
  rw [dend, show (2:ℕ)^(9+2) = 2048 by decide, show 2 * (2:ℕ)^9 = 1024 by decide] at deg
  have r := le_trans (le_max_right _ _) (le_of_eq deg.symm)
  have l := le_trans (le_max_left _ _) (le_of_eq deg.symm)
  have de : e.natDegree = 0 := by omega
  have dy : Y₂.natDegree = 1024 := by unfold Y₂; omega
  have en : e ≠ 0 := fun z => B.den_ne (by rw [ed,z,zero_pow (by positivity)])
  have gn := pow_ne_zero 4 A.gamma_ne
  have src : Ndom * e^2048 = C (A.gamma^4) * Y₂ + J^2048 := by
    have loc : Ndom * B.den ^ 4 = (C A.gamma)^4 * Y₂ + (A.secondG B)^4 := B.locator
    rw [gd,ed,← pow_mul,← pow_mul] at loc
    rw [map_pow]
    exact loc
  have lin : IsLinearized Ndom := Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1
  obtain ⟨c,dc⟩ := gap512 Y₂ J e Ndom _ lin locator_degree gn de dy src
  refine ⟨de,dy,c,?_,dc⟩
  intro z
  apply terminal_separable512_6422 J e Y₂ _ en gn de dy src
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp de
  rw [sub_eq_zero.mp z, ← hb, show C c * Y₂ * C b * Y₂ = C (c*b) * Y₂^2 by rw [map_mul]; ring]
  have ds : (Y₂^2).derivative = 0 := by
    rw [sq, derivative_mul, mul_comm Y₂.derivative Y₂, ← two_mul, CharTwo.two_eq_zero, zero_mul]
  rw [derivative_mul,derivative_C,ds,zero_mul,mul_zero,add_zero]

end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
