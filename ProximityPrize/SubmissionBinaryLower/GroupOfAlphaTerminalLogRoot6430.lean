import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407

-- Source unit NativeAlphaTerminalGlobalSums6407.lean
section UnitOfNativeAlphaTerminalGlobalSums6407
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
      ∃ i< j, ∃ B : E, rationalDerivative B≠0 ∧ A=B^(2^i) := by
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
    -(ord x B%2)≤ ord x (rationalDerivative B/B) := by
  rw [ord_div x dB Bn]
  have h := rational_derivative_lower_order x Bn dB
  omega

theorem terminal_log_near (x : F) {B : E} (Bn : B≠0) (dB : rationalDerivative B≠0)
    (ne : B+1≠0) (h : 0< ord x (B+1)) :
    ord x (B+1)-1≤ ord x (rationalDerivative B/B) := by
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
    (gn : 0≤ g) (denDiv : 8*((2^j:ℕ):ℤ)∣denOrder)
    (order : 4*ord x U=denOrder+sigma)
    (near : 0< g → 0< target → target≤4*ord x (U+1))
    (away : g=0 → target+|sigma|≤0) :
    target-(if 0< g then 4*((2^j:ℕ):ℤ) else 0)≤
      4*((2^j:ℕ):ℤ)*ord x (rationalDerivative v/v) := by
  let I : ℤ := (2^j:ℕ)
  let m := ord x (rationalDerivative v/v)
  have ip : 0< I := by dsimp only [I]; positivity
  have vl : -(ord x v%2)≤ m := terminal_log_lower x vn dv
  have min : -1≤ m := by omega
  have mn := mul_le_mul_of_nonneg_left min (show 0≤4*I by omega)
  have n : v+1≠0 := by
    intro z
    apply dv
    have t := (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
    rw [t,←map_one ι,rationalDerivative_algebraMap,derivative_one,map_zero]
  have uz : U+1=(v+1)^(2^j) := by rw [eq,add_pow_char_pow _ _ 2 j,one_pow]
  have od : ord x U=I*ord x v := by rw [eq,ord_pow x vn] <;> rfl
  have ou : ord x (U+1)=I*ord x (v+1) := by rw [uz,ord_pow x n] <;> rfl
  by_cases gp : 0< g
  · rw [ite_eq_left gp]
    change target-4*I≤4*I*m
    by_cases tp : 0< target
    · have a := near gp tp
      rw [ou] at a
      have vpos : 0< ord x (v+1) := by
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
    by_cases mz : 0≤ m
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
    (j : ℕ) (hi : 5≤ j) (G D K C : E) (bonus denOrder sigma : F→ℤ)
    (gn : ∀ x,0≤ ord x G)
    (gdiv : ∀ x, ((2^j:ℕ):ℤ)∣ord x G)
    (ddiv : ∀ x, ((2^j:ℕ):ℤ)∣denOrder x)
    (order : ∀ x,4*ord x U=denOrder x+sigma x)
    (near : ∀ x, let target := ord x G+bonus x-3*ord x D-(ord x K-ord x C);
      0< ord x G → 0< target → target≤4*ord x (U+1))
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
  have ip : 0< I := by dsimp only [I]; positivity
  have hpos : 0< H := by dsimp only [H]; positivity
  have jd : i+5≤ j := by omega
  have h32 : 32*I≤ H := by
    calc
      32*I=((2^(i+5):ℕ):ℤ) := by unfold I; rw [pow_add,Nat.cast_mul]; ring
      _≤ H := by unfold H; exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) jd)
  have hdvd : 8*I∣H := by
    have eq₁ : 8*I=((2^(i+3):ℕ):ℤ) := by unfold I; rw [pow_add,Nat.cast_mul]; ring
    rw [eq₁]
    unfold H
    exact_mod_cast pow_dvd_pow 2 (show i+3≤ j by omega)
  have hnear (x : F) (g : 0< ord x G)
      (t : 0< ord x G+bonus x-3*ord x D-(ord x K-ord x C)) :
      ord x G+bonus x-3*ord x D-(ord x K-ord x C)≤4*ord x (U+1) :=
    near x g t
  have haway (x : F) (zero : ord x G=0) :
      ord x G+bonus x-3*ord x D-(ord x K-ord x C)+|sigma x|≤0 := by
    rw [zero,zero_add]
    exact away x zero
  have localProof (x : F) (_ : x∈sites) :
      ord x G+bonus x-3*ord x D-(ord x K-ord x C)-
        (if 0< ord x G then 4*I else 0)≤4*I*ord x log :=
    terminal_log_site x vn dv i eq _ _ _ _ (gn x) (hdvd.trans (ddiv x))
      (order x) (hnear x) (haway x)
  have allowance (x : F) (_ : x∈sites) : 8*(if 0< ord x G then 4*I else 0)≤ ord x G := by
    by_cases gp : 0< ord x G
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
    (upper : ℤ) (credits : (∑ x∈sites,bonus x)≤ upper)
    (row : ∀ x∈sites,2*max 0 (-ord x V)-2*ord x D+ord x cost≤ bonus x) :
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
    (credits : (∑ x∈sites,bonus x)≤ upper)
    (rootMass : 2*(∑ x∈sites,weight x)≤ y)
    (row : ∀ x∈sites,28*ord x cost≤48*ord x D+7*weight x+bonus x) :
    56*spatialDegree cost≤96*spatialDegree D+7*y+2*upper := by
  have sum := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,
    terminal_sum_degree D sites hd,terminal_sum_degree cost sites hc] at sum
  linarith only [sum,credits,rootMass]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativeAlphaTerminalGlobalSums6407
end UnitOfNativeAlphaTerminalGlobalSums6407

-- Source unit AlphaTerminalLogRoot6430.lean
section UnitOfAlphaTerminalLogRoot6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 650000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem extend_ne {u : E} (hn : u ≠ 0) : ext u ≠ 0 :=
  (_root_.map_ne_zero ext).mpr hn

theorem plane_ne {f : K[X]} (hn : f ≠ 0) : planeMap f ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr hn

noncomputable def rhoErrorA (data : A.TerminalData B r) : E :=
  planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2))*
    (A.terminalZ B)^2*data.S/((A.terminalV B)^2*A.terminalY B)

noncomputable def rhoErrorB (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  planeMap (A.secondG B)*planeMap A.layer.den/(A.terminalCross B)

noncomputable def rho (data : A.TerminalData B r) : EL :=
  ext (planeMap B.den) * (ext (A.terminalD B) * ext (A.terminalV B))^4 /
    (ext (A.terminalV B) * ext data.S * ext (A.terminalY B))

theorem rho_ne (data : A.TerminalData B r) : rho data ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (extend_ne (plane_ne B.den_ne))
      (pow_ne_zero _ (mul_ne_zero (extend_ne data.den_ne) (extend_ne data.terminalV_ne))))
    (mul_ne_zero (mul_ne_zero (extend_ne data.terminalV_ne) (extend_ne data.S_ne))
      (extend_ne (A.terminalY_ne B)))

theorem rho_add_one (data : A.TerminalData B r) :
    rho data + 1 = ext (rhoErrorA data) + ext (rhoErrorB A B) := by
  let v := ext (A.terminalV B)
  let f := ext data.S
  let y := ext (A.terminalY B)
  have vn : v ≠ 0 := extend_ne data.terminalV_ne
  have sn : f ≠ 0 := extend_ne data.S_ne
  have yn : y ≠ 0 := extend_ne (A.terminalY_ne B)
  have nn := mul_ne_zero (mul_ne_zero vn sn) yn
  have a : rhoErrorA data = data.fourthErrA / (A.terminalV B * data.S * A.terminalY B) := by
    unfold rhoErrorA NativeAlphaData.TerminalData.fourthErrA
    field_simp [data.terminalV_ne, data.S_ne, A.terminalY_ne B]
  have b : rhoErrorB A B = data.fourthErrB / (A.terminalV B * data.S * A.terminalY B) := by
    unfold rhoErrorB NativeAlphaData.TerminalData.fourthErrB NativeAlphaData.terminalD
    field_simp [B.next_ne, data.terminalCross_ne, data.terminalV_ne, data.S_ne, A.terminalY_ne B]
  have core := congrArg ext data.fourth_error_identity
  simp only [map_add, map_mul, map_pow] at core
  calc
    rho data+1 =
        (v*f*y+ext (planeMap B.den)*(ext (A.terminalD B)*v)^4)/(v*f*y) := by
      unfold rho
      change _/(v*f*y)+1=_
      rw [add_div, div_self nn, add_comm]
    _ = (ext data.fourthErrA+ext data.fourthErrB)/(v*f*y) := by
      rw [show v*f*y+ext (planeMap B.den)*(ext (A.terminalD B)*v)^4 = _ from core]
    _ = _ := by simp only [a, b, map_div₀, map_mul, add_div, v, f, y]

theorem rho_error_orders (data : A.TerminalData B r) (z : L) :
    let d := ord z (ext (A.terminalD B))
    let g := ord z (ext (planeMap (A.secondG B)))
    let v := ord z (ext (A.terminalV B))
    let sc := ord z (ext data.S)
    let a := ord z (ext (planeMap (D.gj 2)))
    let zd := ord z (ext (planeMap B.den))
    let yd := ord z (ext (planeMap A.layer.den))
    let y := ord z (ext (A.terminalY B))
    let wp := ord z (ext (A.terminalCross B))
    ord z (ext (rhoErrorA data))=zd+a+2*(g-3*d)+sc-2*v-y ∧
      ord z (ext (rhoErrorB A B))=g+yd-wp := by
  have vn := data.terminalV_ne
  have sn := data.S_ne
  have yn := A.terminalY_ne B
  have lift (u : E) (un : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr un
  have eq : rhoErrorA data=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B) := by
    unfold rhoErrorA NativeAlphaData.TerminalData.fourthErrA
    field_simp
  constructor
  · have row := (data.fourth_error_orders z).1
    rw [eq,map_div₀,map_mul,map_mul,
      ord_div z (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn)),
      ord_mul z (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn),ord_mul z (lift _ vn) (lift _ sn)]
    linarith only [row]
  · unfold rhoErrorB
    rw [map_div₀,map_mul,ord_div z
      (mul_ne_zero (lift _ (plane_ne data.secondG_ne)) (lift _ (plane_ne A.layer.den_ne)))
      (lift _ data.terminalCross_ne),ord_mul z (lift _ (plane_ne data.secondG_ne)) (lift _ (plane_ne A.layer.den_ne))]

theorem rho_order (data : A.TerminalData B r) (x : L) (m : ℤ)
    {kind : TerminalSiteKind} (pr : TerminalPointRows kind (data.pointNumbers x m)) :
    let n := data.pointNumbers x m
    ord x (rho data) = n.secondDenominator + n.determinantRoot -
      (2*n.terminalDenominator+n.finalSource) + (n.secondNumerator-n.firstDirection) := by
  let n := data.pointNumbers x m
  change ord x (rho data) = n.secondDenominator + n.determinantRoot -
    (2*n.terminalDenominator+n.finalSource) + (n.secondNumerator-n.firstDirection)
  have dn := extend_ne data.den_ne
  have vn := extend_ne data.terminalV_ne
  have sn := extend_ne data.S_ne
  have yn := extend_ne (A.terminalY_ne B)
  have bn := extend_ne (plane_ne B.den_ne)
  rw [rho, ord_div x (mul_ne_zero bn (pow_ne_zero 4 (mul_ne_zero dn vn))) (mul_ne_zero (mul_ne_zero vn sn) yn),
    ord_mul x bn (pow_ne_zero 4 (mul_ne_zero dn vn)), ord_pow x (mul_ne_zero dn vn),
    ord_mul x dn vn, ord_mul x (mul_ne_zero vn sn) yn, ord_mul x vn sn]
  change n.secondDenominator + (4:ℤ)*(n.terminalDenominator+n.terminalVOrder) -
    (n.terminalVOrder+n.resultantDirection+n.finalSource) = _
  linarith only [pr.V_eq, pr.S_eq, pr.det_eq]

theorem rho_power_split (data : A.TerminalData B r) (j : ℕ) (j3 : 3 ≤ j) :
    (j = 3 ∧ ∃ f : EL, rho data = f^4) ∨
    (4 ≤ j ∧ ∃ f : EL, rho data = f^(2^(j-2))) ∨
    ∃ l : ℕ, (l+3 ≤ j ∨ (j=3 ∧ l=1)) ∧
      ∃ f : EL, rationalDerivative f ≠ 0 ∧ rho data = f^(2^l) := by
  by_cases h : j=3
  · subst j
    rcases terminal_power_or_derivative (rho data) 2 with ⟨f, he⟩ | ⟨l, hl, f, df, he⟩
    · exact Or.inl ⟨rfl, f, he⟩
    · exact Or.inr (Or.inr ⟨l, by omega, f, df, he⟩)
  · rcases terminal_power_or_derivative (rho data) (j-2) with ⟨f, he⟩ | ⟨l, hl, f, df, he⟩
    · exact Or.inr (Or.inl ⟨by omega, f, he⟩)
    · exact Or.inr (Or.inr ⟨l, Or.inl (by omega), f, df, he⟩)

theorem rho_power_normalized (data : A.TerminalData B r) (j : ℕ) (j4 : 4 ≤ j)
    (e : K[X]) (dPow : B.den = e^(2^j)) (f : EL) (he : rho data = f^(2^(j-2))) :
    ∃ C₄ : EL, C₄^4 = ext (A.terminalV B)*ext data.S*ext (A.terminalY B) ∧
      (ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))/C₄ = f^(2^(j-4)) := by
  let t := (ext (planeMap e))^(2^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))
  let root := f^(2^(j-4))
  let den := ext (A.terminalV B)*ext data.S*ext (A.terminalY B)
  have fn : f ≠ 0 := by
    intro hf
    exact rho_ne data (by rw [he, hf, zero_pow (by positivity)])
  have rn : root ≠ 0 := pow_ne_zero _ fn
  have dn : den ≠ 0 := mul_ne_zero (mul_ne_zero (extend_ne data.terminalV_ne) (extend_ne data.S_ne))
    (extend_ne (A.terminalY_ne B))
  have pw : (2 : ℕ)^(j-2)*4=2^j := by
    rw [← show (2:ℕ)^2=4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have pw' : (2 : ℕ)^(j-4)*4=2^(j-2) := by
    rw [← show (2:ℕ)^2=4 by decide, ← pow_add]
    congr 1
    omega
  have t4 : t^4 = rho data * den := by
    rw [rho]
    change t^4 = (_ / den) * den
    rw [div_mul_cancel₀ _ dn]
    unfold t
    rw [mul_pow, ← pow_mul, pw, dPow, map_pow, map_pow]
  have r4 : root^4 = rho data := by
    unfold root
    rw [← pow_mul, pw', ← he]
  have tn : t ≠ 0 := by
    intro z
    exact mul_ne_zero (rho_ne data) dn (by rw [← t4, z, zero_pow (by decide)])
  refine ⟨t/root, ?_, ?_⟩
  · rw [div_pow, t4, r4]
    change rho data*den/rho data=den
    field_simp [rho_ne data]
  · change t / (t/root) = root
    field_simp

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfAlphaTerminalLogRoot6430
