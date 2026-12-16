import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaZeroLevel6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5200

private theorem locator_source_degree {F : Type*} [Field F] [CharP F 2]
    (j : ℕ) (M low high d e source : F[X]) (en : e≠0)
    (small : 0<low.natDegree ∧ low.natDegree<2^j) (split : M=low+high^(2^j))
    (eq : source=M*e^(2^j)+d^(2^j)) :
    2^j*e.natDegree≤source.natDegree := by
  let A := low*e^(2^j)
  let B := (d+high*e)^(2^j)
  have an : low≠0 := fun z => (Nat.ne_of_gt small.1) (by rw [z,natDegree_zero])
  have da : A.natDegree=low.natDegree+2^j*e.natDegree := by
    unfold A
    rw [natDegree_mul an (pow_ne_zero _ en),natDegree_pow]
  have db : B.natDegree=2^j*(d+high*e).natDegree := natDegree_pow _ _
  have form : source=A+B := by
    rw [eq,split]
    unfold A B
    rw [add_pow_char_pow _ _ 2 j,mul_pow]
    ring
  have diff : A.natDegree≠B.natDegree := by
    intro h
    have e := congrArg (fun n : ℕ => n%(2^j)) h
    rw [da,db,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small.2,Nat.mul_mod_right] at e
    exact (Nat.ne_of_gt small.1) e
  rw [form]
  rcases lt_or_gt_of_ne diff with h|h
  · rw [natDegree_add_eq_right_of_natDegree_lt h]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt h]
    omega

/-- Sum the largest even integer at most each true numerator multiplicity. -/
theorem even_root_mass_le_derivative {F : Type*} [Field F] [CharP F 2]
    (a b : F[X]) (an : a≠0) (bn : b≠0) (dn : (a*b).derivative≠0) (S : Finset F) :
    (∑ x∈S,((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2))≤(a*b).derivative.natDegree := by
  have point (x : F) (_ : x∈S) :
      ((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2)≤
        ((a*b).derivative.rootMultiplicity x:ℤ) := by
    have d := (derivative_order_at_place x (a*b) (mul_ne_zero an bn) dn).1
    rw [rootMultiplicity_mul (mul_ne_zero an bn)] at d
    push_cast at d
    omega
  have d := sum_multiplicities_le_degree (a*b).derivative S
  have e : (∑ x∈S,((a*b).derivative.rootMultiplicity x:ℤ))≤(a*b).derivative.natDegree := by exact_mod_cast d
  exact (Finset.sum_le_sum point).trans e

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_ratio_derivative_cap (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
    2*((2^j)*(a*e).derivative.natDegree)≤(alphaY (C A.eta) B.num B.den).natDegree := by
  let H := (2:ℕ)^j
  let Y₁ := alphaY (C A.eta) B.num B.den
  let source := (C A.gamma)^4*Y₁
  have en : e≠0 := fun z => B.den_ne (by rw [ed,z,zero_pow (by positivity)])
  have Y_ne : Y₁≠0 := (alphaY_separable (c:=C A.eta) B.coprime).ne_zero
  have sd : source.natDegree=Y₁.natDegree := by
    unfold source
    rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
    omega
  have powEq : (2:ℕ)^(j+2)=H*4 := by
    unfold H
    rw [pow_add]
    rfl
  have eq : source=Ndom*e^(2^(j+2))+a^(2^(j+2)) := by
    have loc : Ndom*B.den^4=source+(A.secondG B)^4 := B.locator
    rw [gd,ed,←pow_mul,←pow_mul,←powEq] at loc
    linear_combination -loc-((a^(2^(j+2))))*CharTwo.two_eq_zero (R:=K[X])
  obtain ⟨low,high,lo,hi,lin,split⟩ := native_locator_power_split (j+2) (by omega)
  have cap := beta_level_derivative_cap (j+2) Ndom low high a e source ⟨lo,hi⟩ en lin split eq
  have ecap := locator_source_degree (j+2) Ndom low high a e source en ⟨lo,hi⟩ split eq
  let k := source.natDegree/(2^(j+2))
  have scale : (2:ℕ)^(j+2)=4*H := powEq.trans (mul_comm _ _)
  have a₁ : 4*(H*e.natDegree)≤source.natDegree := by
    calc
      _ = (2^(j+2))*e.natDegree := by rw [scale,Nat.mul_assoc]
      _ ≤ _ := ecap
  have a₂ : 4*(H*k)≤source.natDegree := by
    calc
      _ = (2^(j+2))*k := by rw [scale,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_div_le _ _
  have a₃ : H*(a*e).derivative.natDegree≤H*e.natDegree+H*k := by
    have b := Nat.mul_le_mul_left H cap
    rw [Nat.mul_add] at b
    simpa only [k] using b
  change 2*(H*(a*e).derivative.natDegree)≤Y₁.natDegree
  omega

/-- On actual algebraic-closure places, the even-rounded root mass of the
reduced numerator is bounded by the second source degree. -/
theorem second_ratio_even_root_cap (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
    (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j))
    (sites : Finset (AlgebraicClosure K)) :
    let f := algebraMap K (AlgebraicClosure K)
    2*((2^j:ℕ):ℤ)*(∑ x∈sites,(((a.map f).rootMultiplicity x:ℤ)-
      ((a.map f).rootMultiplicity x:ℤ)%2))≤(alphaY (C A.eta) B.num B.den).natDegree := by
  dsimp only
  let f := algebraMap K (AlgebraicClosure K)
  have a₀ := (Polynomial.map_ne_zero_iff f.injective).mpr an
  have e₀ := (Polynomial.map_ne_zero_iff f.injective).mpr en
  have diff : (a.map f*e.map f).derivative=((a*e).derivative).map f := by
    rw [←Polynomial.map_mul,derivative_map]
  have nz : (a.map f*e.map f).derivative≠0 := by
    rw [diff]
    exact (Polynomial.map_ne_zero_iff f.injective).mpr df
  have h := even_root_mass_le_derivative (a.map f) (e.map f) a₀ e₀ nz sites
  rw [diff,natDegree_map_eq_of_injective f.injective] at h
  have w := A.second_ratio_derivative_cap B j a e gd ed
  have q :
      2*((2^j:ℕ):ℤ)*((a*e).derivative.natDegree:ℤ)≤(alphaY (C A.eta) B.num B.den).natDegree := by
    exact_mod_cast (show 2*(2^j)*(a*e).derivative.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree by
      rwa [Nat.mul_assoc])
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans q

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
