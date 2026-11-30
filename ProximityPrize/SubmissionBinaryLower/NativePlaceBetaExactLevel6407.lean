import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaZeroLevel6407
import Mathlib.Data.Nat.Find
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field

/-- Maximal Frobenius level of the actual reduced beta ratio, together with
its sharper derivative-degree and geometric excess-root budgets. -/
theorem native_beta_exact_level_data {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) :
    let f := algebraMap K (AlgebraicClosure K)
    ∃ j : ℕ, ∃ d₀ e₀ : K[X], j≤18 ∧ d₀≠0 ∧ e₀≠0 ∧ IsCoprime d₀ e₀ ∧
      data.d=d₀^(2^j) ∧ data.e=e₀^(2^j) ∧ (d₀*e₀).derivative≠0 ∧
      (d₀*e₀).derivative.natDegree≤e₀.natDegree+data.source.natDegree/(2^(j+3)) ∧
      d₀.natDegree≤(data.d.map f).roots.toFinset.card+(d₀*e₀).derivative.natDegree ∧
      ∀ x : AlgebraicClosure K, ((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x) := by
  dsimp only
  let Level (j : ℕ) : Prop := ∃ d e : K[X], data.d=d^(2^j) ∧ data.e=e^(2^j)
  have hasLevel : Level 0 := ⟨data.d,data.e,by simp⟩
  have bound (j : ℕ) (h : Level j) : j≤18 := by
    obtain ⟨d,e,df,ef⟩ := h
    have eq := data.degree_d
    rw [df,ef,natDegree_pow,natDegree_pow] at eq
    have e₁ : 2^j∣(2^j)*d.natDegree := dvd_mul_right _ _
    have e₂ : 2^j∣(2^j)*e.natDegree := dvd_mul_right _ _
    have out := Nat.dvd_sub e₁ e₂
    rw [show (2:ℕ)^j*d.natDegree-(2:ℕ)^j*e.natDegree=262144 by omega] at out
    have le : (2:ℕ)^j≤2^18 := Nat.le_of_dvd (by decide : 0<262144) out
    by_contra! late
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) late)) le
  let j := Nat.findGreatest Level 18
  have jh : j≤18 := Nat.findGreatest_le _
  obtain ⟨d₀,e₀,df,ef⟩ : Level j := Nat.findGreatest_spec (by decide : 0≤18) hasLevel
  have pos : 0<(2:ℕ)^j := by positivity
  have dn : d₀≠0 := fun z => data.d_ne (by rw [df,z,zero_pow (Nat.ne_of_gt pos)])
  have en : e₀≠0 := fun z => data.e_ne (by rw [ef,z,zero_pow (Nat.ne_of_gt pos)])
  have dD : d₀∣data.d := by rw [df]; simpa only [pow_one] using (pow_dvd_pow d₀ pos)
  have eD : e₀∣data.e := by rw [ef]; simpa only [pow_one] using (pow_dvd_pow e₀ pos)
  have cop := (data.coprime.of_isCoprime_of_dvd_left dD).of_isCoprime_of_dvd_right eD
  have diff : (d₀*e₀).derivative≠0 := by
    intro z
    obtain ⟨da,ea⟩ := (derivative_mul_zero_iff_coprime cop).mp z
    obtain ⟨d₁,dR⟩ := (derivative_eq_zero_iff_sq _).mp da
    obtain ⟨e₁,eR⟩ := (derivative_eq_zero_iff_sq _).mp ea
    have next : Level (j+1) := by
      refine ⟨d₁,e₁,?_,?_⟩
      · rw [df,dR,←pow_mul,pow_succ,Nat.mul_comm 2]
      · rw [ef,eR,←pow_mul,pow_succ,Nat.mul_comm 2]
    have impossible : j+1≤j := Nat.le_findGreatest (bound _ next) next
    omega
  have source : data.source=Ndom*e₀^(2^(j+3))+d₀^(2^(j+3)) := by
    rw [data.source_form,df,ef,←pow_mul,←pow_mul,pow_add] <;> rfl
  obtain ⟨low,high,lo,hi,linear,split⟩ := native_locator_power_split (j+3) (by omega)
  have cap := beta_level_derivative_cap (j+3) Ndom low high d₀ e₀ data.source ⟨lo,hi⟩ en linear split source
  let f := algebraMap K (AlgebraicClosure K)
  have nz (p : K[X]) (pn : p≠0) : p.map f≠0 := (Polynomial.map_ne_zero_iff f.injective).mpr pn
  have mapDiff : ((d₀.map f)*(e₀.map f)).derivative=((d₀*e₀).derivative).map f := by
    rw [←Polynomial.map_mul,derivative_map]
  have roots : (d₀.map f).roots.toFinset=(data.d.map f).roots.toFinset := by
    ext x
    rw [Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots (nz _ dn),mem_roots (nz _ data.d_ne)]
    change (d₀.map f).eval x=0 ↔ (data.d.map f).eval x=0
    rw [df,Polynomial.map_pow,eval_pow]
    constructor
    · intro z
      rw [z,zero_pow (Nat.ne_of_gt pos)]
    · intro z
      by_contra h
      exact pow_ne_zero _ h z
  have budget := beta_level_zero_excess_root_budget (d₀.map f) (e₀.map f) (nz _ dn) (nz _ en)
    (by rw [mapDiff]; exact nz _ diff)
  rw [mapDiff,roots,natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective] at budget
  refine ⟨j,d₀,e₀,jh,dn,en,cop,df,ef,diff,cap,budget,?_⟩
  intro x
  change ((data.d.map f).rootMultiplicity x)=2^j*((d₀.map f).rootMultiplicity x)
  rw [df,Polynomial.map_pow]
  generalize 2^j=n
  induction n with
  | zero => rw [pow_zero,←map_one (C : AlgebraicClosure K→+*(AlgebraicClosure K)[X]),rootMultiplicity_C,zero_mul]
  | succ i ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i (nz _ dn)) (nz _ dn)),ih,Nat.succ_mul]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
