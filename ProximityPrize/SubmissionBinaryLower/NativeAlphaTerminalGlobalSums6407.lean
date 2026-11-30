import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
set_option Elab.async false

-- merged module NativeAlphaTerminalLogDerivative6407
section Merged_NativeAlphaTerminalLogDerivative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)

private theorem nz (p : F[X]) (pn : p≠0) : ι p≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] E)).mpr pn

theorem terminal_power_or_derivative (A : E) (j : ℕ) :
    (∃ B : E, A=B^(2^j)) ∨
      ∃ i<j, ∃ B : E, rationalDerivative B≠0 ∧ A=B^(2^i) := by
  induction j generalizing A with
  | zero => exact Or.inl ⟨A,by simp⟩
  | succ j ih =>
    by_cases h : rationalDerivative A=0
    · obtain ⟨B,e⟩ := (rational_derivative_eq_zero_iff_square A).mp h
      rcases ih B with ⟨C,hC⟩|⟨i,hi,C,hC,eC⟩
      · left
        exact ⟨C,by rw [e,hC,←pow_mul,Nat.pow_succ]⟩
      · right
        exact ⟨i+1,by omega,C,hC,by rw [e,eC,←pow_mul,Nat.pow_succ]⟩
    · right
      exact ⟨0,Nat.zero_lt_succ _,A,h,by simp⟩

theorem terminal_log_degree {B : E} (Bn : B≠0) (dB : rationalDerivative B≠0) :
    spatialDegree (rationalDerivative B/B)≤ -1 := by
  obtain ⟨p,q,qn,repr⟩ := IsFractionRing.div_surjective F[X] B
  have qne := nonZeroDivisors.ne_zero qn
  have pne : p≠0 := fun z => Bn (by rw [←repr,z,map_zero,zero_div])
  have pd : (p*q).derivative≠0 := fun z => dB
    (by rw [←repr,rationalDerivative_fraction _ _ (nz _ qne),z,map_zero,zero_div])
  have eq : rationalDerivative B/B=ι ((p*q).derivative)/ι (p*q) := by
    rw [←repr,rationalDerivative_fraction _ _ (nz _ qne),map_mul ι p q]
    field_simp [nz _ pne,nz _ qne] <;> ring
  have hl := natDegree_derivative_lt (fun z => pd (derivative_of_natDegree_zero z))
  rw [eq,spatialDegree_div (nz _ pd) (nz _ (mul_ne_zero pne qne)),spatialDegree_algebraMap,
    spatialDegree_algebraMap]
  omega

theorem terminal_log_lower (x : F) {B : E} (Bn : B≠0) (dB : rationalDerivative B≠0) :
    -(ord x B%2)≤ord x (rationalDerivative B/B) := by
  rw [ord_div x dB Bn]
  have h := rational_derivative_lower_order x Bn dB
  omega

theorem terminal_log_near (x : F) {B : E} (Bn : B≠0) (dB : rationalDerivative B≠0)
    (ne : B+1≠0) (h : 0<ord x (B+1)) :
    ord x (B+1)-1≤ord x (rationalDerivative B/B) := by
  have unit : ord x B=0 := by
    have e : 1+(B+1)=B := by rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have a := ord_add_of_lt x (one_ne_zero : (1:E)≠0) ne (by simpa only [ord_one] using h)
    rw [e,ord_one] at a
    exact a.2
  have d : rationalDerivative (B+1)=rationalDerivative B := by
    rw [rationalDerivative_add,←map_one ι,rationalDerivative_algebraMap,derivative_one,map_zero,add_zero]
  rw [ord_div x dB Bn,unit,sub_zero,←d]
  have lo := rational_derivative_lower_order x ne (d.symm ▸ dB)
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativeAlphaTerminalLogDerivative6407

-- merged module NativeAlphaTerminalGlobalLog6407
section Merged_NativeAlphaTerminalGlobalLog6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

/-- A pointwise logarithmic estimate from the stronger signed terminal row.
The term sigma is the part of four times the order of the normalized
companion left after the denominator contribution. -/
theorem terminal_log_site (x : F) {U v : E} (vn : v≠0)
    (dv : rationalDerivative v≠0) (j : ℕ) (eq : U=v^(2^j))
    (g target denOrder sigma : ℤ)
    (gn : 0≤g) (denDiv : 8*((2^j:ℕ):ℤ)∣denOrder)
    (order : 4*ord x U=denOrder+sigma)
    (near : 0<g → 0<target → target≤4*ord x (U+1))
    (away : g=0 → target+|sigma|≤0) :
    target-(if 0<g then 4*((2^j:ℕ):ℤ) else 0)≤
      4*((2^j:ℕ):ℤ)*ord x (rationalDerivative v/v) := by
  let I : ℤ := (2^j:ℕ)
  let m := ord x (rationalDerivative v/v)
  have ip : 0<I := by dsimp only [I]; positivity
  have vl : -(ord x v%2)≤m := terminal_log_lower x vn dv
  have min : -1≤m := by omega
  have mn := mul_le_mul_of_nonneg_left min (show 0≤4*I by omega)
  have n : v+1≠0 := by
    intro z
    apply dv
    have t := (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
    rw [t,←map_one ι,rationalDerivative_algebraMap,derivative_one,map_zero]
  have uz : U+1=(v+1)^(2^j) := by rw [eq,add_pow_char_pow _ _ 2 j,one_pow]
  have od : ord x U=I*ord x v := by rw [eq,ord_pow x vn] <;> rfl
  have ou : ord x (U+1)=I*ord x (v+1) := by rw [uz,ord_pow x n] <;> rfl
  by_cases gp : 0<g
  · rw [ite_eq_left gp]
    change target-4*I≤4*I*m
    by_cases tp : 0<target
    · have a := near gp tp
      rw [ou] at a
      have vpos : 0<ord x (v+1) := by
        by_contra! lo
        have cp := mul_nonpos_of_nonneg_of_nonpos ip.le lo
        linarith only [cp,a,tp]
      have b := terminal_log_near x vn dv n vpos
      have b' := mul_le_mul_of_nonneg_left b (show 0≤4*I by omega)
      change 4*I*(ord x (v+1)-1)≤4*I*m at b'
      nlinarith only [a,b']
    · nlinarith only [tp,mn]
  · have gz : g=0 := by omega
    rw [ite_eq_right gp,sub_zero]
    have a := away gz
    change target≤4*I*m
    by_cases mz : 0≤m
    · have abs := abs_nonneg sigma
      have b := mul_nonneg (show 0≤4*I by omega) mz
      linarith only [a,abs,b]
    have me : m=-1 := by omega
    have odd : ord x v%2=1 := by omega
    obtain ⟨z,dz⟩ := denDiv
    change denOrder=8*I*z at dz
    have s : sigma=(4*I)*(ord x v-2*z) := by
      rw [od,dz] at order
      nlinarith only [order]
    have non : ord x v-2*z≠0 := by omega
    have w : 1≤|ord x v-2*z| := by
      rcases le_total 0 (ord x v-2*z) with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have h := mul_le_mul_of_nonneg_left w (show 0≤4*I by omega)
    rw [s,abs_mul,abs_of_nonneg (show 0≤4*I by omega)] at a
    rw [me]
    nlinarith only [a,h]

noncomputable def terminalSupport (v : E) : Finset F :=
  (ratModel v).num.roots.toFinset ∪ (ratModel v).denom.roots.toFinset

omit [CharP F 2] [PerfectRing F 2] in

theorem terminal_sum_degree [IsAlgClosed F] (v : E) (S : Finset F)
    (cover : terminalSupport v⊆S) :
    (∑ x∈S,ord x v)=spatialDegree v :=
  sum_ord_eq_intDegree v S (Finset.subset_union_left.trans cover) (Finset.subset_union_right.trans cover)

/-- The summed stronger logarithmic row forces the required power. It uses
the actual finite signed degrees and the root multiplicity floor H. -/
theorem terminal_power_of_log_budget [IsAlgClosed F] (U : E)
    (j : ℕ) (hi : 5≤j) (G D K C : E) (bonus denOrder sigma : F→ℤ)
    (gn : ∀ x,0≤ord x G)
    (gdiv : ∀ x, ((2^j:ℕ):ℤ)∣ord x G)
    (ddiv : ∀ x, ((2^j:ℕ):ℤ)∣denOrder x)
    (order : ∀ x,4*ord x U=denOrder x+sigma x)
    (near : ∀ x, let target := ord x G+bonus x-3*ord x D-(ord x K-ord x C);
      0<ord x G → 0<target → target≤4*ord x (U+1))
    (away : ∀ x, ord x G=0 → bonus x-3*ord x D-(ord x K-ord x C)+|sigma x|≤0)
    (markers : Finset F) (bonus_zero : ∀ x∉markers,bonus x=0)
    (lower : ℤ)
    (total : lower≤∑ x∈markers,bonus x)
    (positive : 0<7*spatialDegree G-24*spatialDegree D-8*spatialDegree K+
       8*spatialDegree C+8*lower) :
    ∃ V : E,U=V^(2^(j-4)) := by
  rcases terminal_power_or_derivative U (j-4) with h|⟨i,ih,v,dv,eq⟩
  · exact h
  have vn : v≠0 := fun z => dv (by
    rw [z,←map_zero ι,rationalDerivative_algebraMap,derivative_zero,map_zero])
  let I : ℤ := (2^i:ℕ)
  let H : ℤ := (2^j:ℕ)
  let log := rationalDerivative v/v
  let sites := (terminalSupport G ∪ terminalSupport D)∪
    ((terminalSupport K ∪ terminalSupport C)∪(terminalSupport log∪markers))
  have gs : terminalSupport G⊆sites := Finset.subset_union_left.trans Finset.subset_union_left
  have ds : terminalSupport D⊆sites := Finset.subset_union_right.trans Finset.subset_union_left
  have ks : terminalSupport K⊆sites :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have cs : terminalSupport C⊆sites :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  have ls : terminalSupport log⊆sites :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ms : markers⊆sites :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ip : 0<I := by dsimp only [I]; positivity
  have hpos : 0<H := by dsimp only [H]; positivity
  have jd : i+5≤j := by omega
  have h32 : 32*I≤H := by
    calc
      32*I=((2^(i+5):ℕ):ℤ) := by unfold I; rw [pow_add,Nat.cast_mul]; ring
      _≤H := by unfold H; exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) jd)
  have hdvd : 8*I∣H := by
    have eq₁ : 8*I=((2^(i+3):ℕ):ℤ) := by unfold I; rw [pow_add,Nat.cast_mul]; ring
    rw [eq₁]
    unfold H
    exact_mod_cast pow_dvd_pow 2 (show i+3≤j by omega)
  have hnear (x : F) (g : 0<ord x G)
      (t : 0<ord x G+bonus x-3*ord x D-(ord x K-ord x C)) :
      ord x G+bonus x-3*ord x D-(ord x K-ord x C)≤4*ord x (U+1) :=
    near x g t
  have haway (x : F) (zero : ord x G=0) :
      ord x G+bonus x-3*ord x D-(ord x K-ord x C)+|sigma x|≤0 := by
    rw [zero,zero_add]
    exact away x zero
  have localProof (x : F) (_ : x∈sites) :
      ord x G+bonus x-3*ord x D-(ord x K-ord x C)-
        (if 0<ord x G then 4*I else 0)≤4*I*ord x log :=
    terminal_log_site x vn dv i eq _ _ _ _ (gn x) (hdvd.trans (ddiv x))
      (order x) (hnear x) (haway x)
  have allowance (x : F) (_ : x∈sites) : 8*(if 0<ord x G then 4*I else 0)≤ord x G := by
    by_cases gp : 0<ord x G
    · rw [ite_eq_left gp]
      have dv : H∣ord x G := gdiv x
      have h := Int.le_of_dvd gp dv
      linarith only [h,h32]
    · rw [ite_eq_right gp,mul_zero]
      exact gn x
  have lsum := Finset.sum_le_sum localProof
  have asum := Finset.sum_le_sum allowance
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    terminal_sum_degree _ _ gs,terminal_sum_degree _ _ ds,terminal_sum_degree _ _ ks,
    terminal_sum_degree _ _ cs,terminal_sum_degree _ _ ls] at lsum asum
  have b : (∑ x∈sites,bonus x)=∑ x∈markers,bonus x :=
    (Finset.sum_subset ms (fun x _ h => bonus_zero x h)).symm
  rw [b] at lsum
  have deg := terminal_log_degree vn dv
  have dl : spatialDegree log≤-1 := deg
  have neg := mul_le_mul_of_nonneg_left dl (show 0≤4*I by omega)
  nlinarith only [lsum,asum,total,positive,neg,ip]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativeAlphaTerminalGlobalLog6407

-- merged module NativeAlphaTerminalGlobalSums6407
section Merged_NativeAlphaTerminalGlobalSums6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {F : Type*} [Field F] [IsAlgClosed F]
local notation "E" => FractionRing F[X]

theorem terminal_pole_mass (v : E) (sites : Finset F)
    (cover : terminalSupport v⊆sites) :
    (∑ x∈sites,max 0 (-ord x v))=((ratModel v).denom.natDegree:ℤ) := by
  have eq : (∑ x∈sites,(((-ord x v).toNat:ℕ):ℤ))=∑ x∈sites,max 0 (-ord x v) := by
    apply Finset.sum_congr rfl
    intro x _
    omega
  rw [←eq,←Nat.cast_sum]
  exact_mod_cast sum_neg_ord_eq_denom_degree v sites (Finset.subset_union_right.trans cover)

/-- A signed local pole estimate bounds the true reduced denominator. -/
theorem terminal_den_degree_bound (V D cost : E) (sites : Finset F)
    (hv : terminalSupport V⊆sites) (hd : terminalSupport D⊆sites)
    (hc : terminalSupport cost⊆sites) (bonus : F→ℤ)
    (upper : ℤ) (credits : (∑ x∈sites,bonus x)≤upper)
    (row : ∀ x∈sites,2*max 0 (-ord x V)-2*ord x D+ord x cost≤bonus x) :
    2*((ratModel V).denom.natDegree:ℤ)≤2*spatialDegree D-spatialDegree cost+upper := by
  have sum := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    terminal_pole_mass V sites hv,terminal_sum_degree D sites hd,
    terminal_sum_degree cost sites hc] at sum
  linarith only [sum,credits]

/-- The terminal loss and the even-rounded numerator root mass are
summed without dropping negative orders of the rational functions. -/
theorem terminal_loss_degree_bound (D cost : E) (sites : Finset F)
    (hd : terminalSupport D⊆sites) (hc : terminalSupport cost⊆sites)
    (weight bonus : F→ℤ) (y upper : ℤ)
    (credits : (∑ x∈sites,bonus x)≤upper)
    (rootMass : 2*(∑ x∈sites,weight x)≤y)
    (row : ∀ x∈sites,28*ord x cost≤48*ord x D+7*weight x+bonus x) :
    56*spatialDegree cost≤96*spatialDegree D+7*y+2*upper := by
  have sum := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,
    terminal_sum_degree D sites hd,terminal_sum_degree cost sites hc] at sum
  linarith only [sum,credits,rootMass]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativeAlphaTerminalGlobalSums6407
