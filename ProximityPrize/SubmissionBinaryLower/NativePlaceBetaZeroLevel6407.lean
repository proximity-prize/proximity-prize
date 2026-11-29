import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceSquareBranch6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407ExteriorHasse
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

variable {F : Type*} [Field F] [CharP F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

theorem beta_quotient_flat_iff_polynomial {d e : F[X]} (en : e≠0) [PerfectRing F 2] :
    rationalDerivative (ι d/ι e)=0 ↔ (d*e).derivative=0 := by
  have m (p : F[X]) (pn : p≠0) : ι p≠0 := fun z => pn
    ((IsFractionRing.injective F[X] E) (by simpa using z))
  rw [rationalDerivative_fraction _ _ (m _ en)]
  constructor
  · intro h
    by_contra! z
    exact div_ne_zero (m _ z) (pow_ne_zero 2 (m _ en)) h
  · intro z
    rw [z,map_zero,zero_div]

/-- A reduced quotient has a flat derivative exactly when both of its raw
polynomials have zero derivative. -/
theorem derivative_mul_zero_iff_coprime {d e : F[X]} (cop : IsCoprime d e) :
    (d*e).derivative=0 ↔ d.derivative=0 ∧ e.derivative=0 := by
  constructor
  · intro h
    have side (f g : F[X]) (c : IsCoprime f g) (z : (f*g).derivative=0) : f.derivative=0 := by
      rw [derivative_mul] at z
      have dv : f ∣ f.derivative*g := by
        refine ⟨-g.derivative,?_⟩
        linear_combination z
      have d := c.dvd_of_dvd_mul_right dv
      by_cases fd : f.natDegree=0
      · exact derivative_of_natDegree_zero fd
      · by_contra! non
        exact (not_le_of_gt (natDegree_derivative_lt fd)) (natDegree_le_of_dvd d non)
    exact ⟨side _ _ cop h,side _ _ cop.symm (by rwa [mul_comm])⟩
  · rintro ⟨hd,he⟩
    simp [derivative_mul,hd,he]

/-- At level zero the polynomial `(d e)'` accounts for all multiplicities
beyond the first among the distinct numerator roots. -/
theorem beta_level_zero_excess_root_budget [IsAlgClosed F] (d e : F[X])
    (dn : d≠0) (en : e≠0) (diff : (d*e).derivative≠0) :
    d.natDegree ≤ d.roots.toFinset.card + (d*e).derivative.natDegree := by
  let roots := d.roots.toFinset
  have localOrder (x : F) (_ : x∈roots) : d.rootMultiplicity x≤(d*e).derivative.rootMultiplicity x+1 := by
    have lo := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (d*e) x diff
    rw [rootMultiplicity_mul (mul_ne_zero dn en)] at lo
    omega
  have s := Finset.sum_le_sum (s := roots) localOrder
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,
    sum_multiplicities_eq_degree d roots Finset.Subset.rfl] at s
  have b := sum_multiplicities_le_degree (d*e).derivative roots
  change d.natDegree≤roots.card+_
  omega

/-- Removing the locator's large Frobenius power bounds the derivative
of the reduced ratio at the corresponding beta level. -/
theorem beta_level_derivative_cap (j : ℕ) (M low high d e Mn : F[X])
    (small : 0<low.natDegree ∧ low.natDegree<2^j) (en : e≠0)
    (linear : high.derivative.natDegree≤0) (split : M=low+high^(2^j))
    (source : Mn=M*e^(2^j)+d^(2^j)) :
    (d*e).derivative.natDegree≤e.natDegree+Mn.natDegree/(2^j) := by
  let P := d+high*e
  have pos : 0<(2:ℕ)^j := by positivity
  have lo : low≠0 := fun z => (Nat.ne_of_gt small.1) (by rw [z,natDegree_zero])
  have lowDegree : (low*e^(2^j)).natDegree=low.natDegree+2^j*e.natDegree := by
    rw [natDegree_mul lo (pow_ne_zero _ en),natDegree_pow]
  have re : Mn=low*e^(2^j)+P^(2^j) := by
    rw [source,split]
    unfold P
    rw [add_pow_char_pow _ _ 2 j,mul_pow]
    ring
  have pd : 2^j*P.natDegree≤Mn.natDegree ∧ 2^j*e.natDegree≤Mn.natDegree := by
    have pd := natDegree_pow P (2^j)
    have ne : (low*e^(2^j)).natDegree≠(P^(2^j)).natDegree := by
      intro eq
      have rem := congrArg (fun n : ℕ => n%(2^j)) eq
      rw [lowDegree,pd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small.2,Nat.mul_mod_right] at rem
      exact (Nat.ne_of_gt small.1) rem
    rw [re,← pd]
    by_cases order : (P^(2^j)).natDegree<(low*e^(2^j)).natDegree
    · rw [natDegree_add_eq_left_of_natDegree_lt order]
      omega
    · have lt : (low*e^(2^j)).natDegree<(P^(2^j)).natDegree := by omega
      rw [natDegree_add_eq_right_of_natDegree_lt lt]
      omega
  have pCap : P.natDegree≤Mn.natDegree/(2^j) := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.1)
  have eCap : e.natDegree≤Mn.natDegree/(2^j) := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [mul_comm] using pd.2)
  have eq : (d*e).derivative=high.derivative*e^2+(P*e).derivative := by
    have exp : P*e=d*e+high*e^2 := by unfold P; ring
    rw [exp,derivative_add,derivative_mul (f:=high),derivative_square,mul_zero,add_zero]
    linear_combination -CharTwo.two_eq_zero (R := F[X])*high.derivative*e^2
  have h : (high.derivative*e^2).natDegree≤2*e.natDegree := by
    exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have t : (P*e).derivative.natDegree≤P.natDegree+e.natDegree :=
    (natDegree_derivative_le (P*e)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have sum := natDegree_add_le (high.derivative*e^2) (P*e).derivative
  rw [←eq] at sum
  omega

theorem beta_level_zero_derivative_cap (M low high d e Mn : F[X])
    (small : 0<low.natDegree ∧ low.natDegree<8) (en : e≠0)
    (linear : high.derivative.natDegree≤0) (split : M=low+high^8)
    (source : Mn=M*e^8+d^8) :
    (d*e).derivative.natDegree≤e.natDegree+Mn.natDegree/8 :=
  beta_level_derivative_cap 3 M low high d e Mn small en linear split source

section Native

open B6407Table4Common B6407ExteriorNative B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation "K" => BinaryIRSProfile.Field

/-- Split the actual additive locator at exponent eight. The low summand
contains its nonzero linear term, and the high root is still linearized. -/
theorem linearized_power_split [PerfectRing F 2] (j : ℕ) (jp : 0<j) (M : F[X])
    (linearized : ∀ n : ℕ, M.coeff n≠0 → ∃ j : ℕ, n=2^j) (lc : M.coeff 1≠0) :
    ∃ low high : F[X], 0<low.natDegree ∧ low.natDegree<2^j ∧ high.derivative.natDegree≤0 ∧
      M=low+high^(2^j) := by
  have jp' : 0 < (2:ℕ)^j := by positivity
  have jt : 1 < (2:ℕ)^j := Nat.one_lt_pow (Nat.ne_of_gt jp) (by decide)
  let small := M.support.filter (fun n => n<2^j)
  let large := M.support.filter (fun n => 2^j≤n)
  let co (n : ℕ) := ((frobeniusEquiv F 2).symm^[j]) (M.coeff n)
  let low := ∑ n∈small, monomial n (M.coeff n)
  let high := ∑ n∈large, monomial (n/(2^j)) (co n)
  have power (n : ℕ) (hn : n∈large) : ∃ k : ℕ, n=2^j*2^k := by
    change n∈M.support.filter (fun n => 2^j≤n) at hn
    obtain ⟨hn,ge⟩ := Finset.mem_filter.mp hn
    obtain ⟨k,nform⟩ := linearized n (mem_support_iff.mp hn)
    have kge : j≤k := by
      by_contra! small
      rw [nform] at ge
      exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) small)) ge
    exact ⟨k-j,by rw [nform,← pow_add,show j+(k-j)=k by omega]⟩
  have lowCap : low.natDegree≤2^j-1 := by
    unfold low
    apply natDegree_sum_le_of_forall_le
    intro n hn
    change n∈M.support.filter (fun n => n<2^j) at hn
    have lt := (Finset.mem_filter.mp hn).2
    exact (natDegree_monomial_le _).trans (by omega)
  have hasLow : 1∈small := by
    change 1∈M.support.filter (fun n => n<2^j)
    exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr lc, jt⟩
  have oneCoeff : low.coeff 1=M.coeff 1 := by
    unfold low
    rw [finsetSum_coeff,Finset.sum_eq_single 1]
    · rw [coeff_monomial,Finsupp.single_eq_same]
    · intro n _ hn
      rw [coeff_monomial,Finsupp.single_eq_of_ne hn.symm]
    · exact fun h => (h hasLow).elim
  have lowPos : 0<low.natDegree := by
    by_contra! ld
    have e := natDegree_le_iff_coeff_eq_zero.mp ld 1 (by decide)
    exact lc (oneCoeff.symm.trans e)
  have highDer : high.derivative.natDegree≤0 := by
    unfold high
    rw [map_sum]
    apply natDegree_sum_le_of_forall_le
    intro n hn
    obtain ⟨k,rfl⟩ := power n hn
    rw [Nat.mul_div_cancel_left _ jp',derivative_monomial]
    by_cases h : k=0
    · subst k
      exact natDegree_monomial_le _
    · have even : 2∣2^k := by
        simpa only [pow_one] using (pow_dvd_pow (2:ℕ) (Nat.pos_of_ne_zero h))
      have z : ((2^k:ℕ):F)=0 := (CharP.cast_eq_zero_iff F 2 _).mpr even
      simp [z]
  have hPow : high^(2^j)=∑ n∈large,monomial n (M.coeff n) := by
    unfold high
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨k,hk⟩ := power n hn
    have coeffPow : (co n)^2^j=M.coeff n :=
      iterate_frobeniusEquiv_symm_pow_p_pow F 2 (M.coeff n) j
    have ex : n/(2^j)*2^j=n := by
      rw [hk,Nat.mul_div_cancel_left _ jp']
      ring
    rw [monomial_pow,ex,coeffPow]
  have apart : Disjoint small large := Finset.disjoint_left.mpr (fun n a b => by
    change n∈M.support.filter (fun n => n<2^j) at a
    change n∈M.support.filter (fun n => 2^j≤n) at b
    have lo := (Finset.mem_filter.mp a).2
    have hi := (Finset.mem_filter.mp b).2
    omega)
  have coverage : small∪large=M.support := by
    ext n
    simp only [small,large,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      by_cases lo : n<2^j
      · exact Or.inl ⟨h,lo⟩
      · exact Or.inr ⟨h,by omega⟩
  refine ⟨low,high,lowPos,by omega,highDer,?_⟩
  rw [hPow]
  unfold low
  rw [← Finset.sum_union apart,coverage]
  exact M.sum_monomial_eq.symm

theorem native_locator_eighth_split : ∃ low high : K[X],
    0<low.natDegree ∧ low.natDegree<8 ∧ high.derivative.natDegree≤0 ∧ Ndom=low+high^8 := by
  obtain ⟨linearized,lc⟩ := subDomPoly_linearized_and_coeff1 21 le_rfl
  rw [subDomPoly_21] at linearized lc
  exact linearized_power_split 3 (by decide) Ndom linearized lc

theorem native_locator_power_split (j : ℕ) (jp : 0<j) : ∃ low high : K[X],
    0<low.natDegree ∧ low.natDegree<2^j ∧ high.derivative.natDegree≤0 ∧ Ndom=low+high^(2^j) := by
  obtain ⟨linearized,lc⟩ := subDomPoly_linearized_and_coeff1 21 le_rfl
  rw [subDomPoly_21] at linearized lc
  exact linearized_power_split j jp Ndom linearized lc

theorem native_beta_level_zero_derivative_cap (d e Mn : K[X]) (en : e≠0)
    (source : Mn=Ndom*e^8+d^8) :
    (d*e).derivative.natDegree≤e.natDegree+Mn.natDegree/8 := by
  obtain ⟨low,high,lo,hi,hd,m⟩ := native_locator_eighth_split
  exact beta_level_zero_derivative_cap Ndom low high d e Mn ⟨lo,hi⟩ en hd m source



end Native


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
