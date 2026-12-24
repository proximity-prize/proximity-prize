-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary007

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- SoundingsBranch71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace Koala73.Soundings71
open Differential
open scoped Differential Classical
structure Branch (R F : Type*) [CommRing R] [IsDomain R] [Field F] [Differential F] where
  ρ : R →+* F
  inj : Function.Injective ρ
  frac : ∀ z : F, ∃ c d : R, d ≠ 0 ∧ z = ρ c / ρ d
  π : R
  prime : Prime π
  ints : ∀ k : ℤ, (k : F) ≠ 0 → ¬π ∣ (k:R)
  A : R
  ne : A ≠ 0
  factor : π ∣ A
  regular : ∀ f, ∃ p, ρ p = ρ A * (ρ f)′
  moving : ∃ p, ¬π ∣ p ∧ ρ p = ρ A * (ρ A)′
variable {F R : Type*} [CommRing R] [IsDomain R] [Field F] [Differential F]
namespace Branch
variable (B : Branch R F) {x y : F} {c d : R}
def unit (x : F) : Prop := ∃ c d, ¬B.π ∣ c ∧ ¬B.π ∣ d ∧ x = B.ρ c / B.ρ d
theorem nonzero (h : ¬B.π ∣ c) : B.ρ c ≠ 0 :=
  (map_ne_zero_iff _ B.inj).mpr (fun hz => h (hz.symm ▸ dvd_zero _))
theorem safe (hc : ¬B.π ∣ c) (hd : ¬B.π ∣ d) : ¬B.π ∣ c*d :=
  fun he => (B.prime.dvd_or_dvd he).elim hc hd
theorem regular_unit (hc : ¬B.π ∣ c) : B.unit (B.ρ c) :=
  ⟨c,1,hc,B.prime.not_dvd_one,by rw [map_one,div_one]⟩
theorem one : B.unit 1 := by simpa only [map_one] using B.regular_unit B.prime.not_dvd_one
theorem inv (hx : B.unit x) : B.unit x⁻¹ := by
  obtain ⟨c,d,hc,hd,rfl⟩ := hx
  exact ⟨d,c,hd,hc,inv_div _ _⟩
theorem mul (hx : B.unit x) (hy : B.unit y) : B.unit (x*y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,rfl⟩ := hy
  exact ⟨a*c,b*d,B.safe ha hc,B.safe hb hd,by rw [map_mul,map_mul,div_mul_div_comm]⟩
theorem pow (hx : B.unit x) (n : ℕ) : B.unit (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact B.one
  | succ n ih => rw [pow_succ];exact B.mul ih hx
theorem ne_zero (hx : B.unit x) : x ≠ 0 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact div_ne_zero (B.nonzero ha) (B.nonzero hb)
theorem parameter (n : ℕ) (hn : B.unit (B.ρ B.A ^ n)) : n = 0 := by
  by_contra he
  obtain ⟨a,b,ha,hb,h⟩ := hn
  have hh : B.A^n*b = a := B.inj (by rw [map_mul,map_pow]; exact (eq_div_iff (B.nonzero hb)).mp h)
  apply ha
  rw [←hh]
  exact dvd_mul_of_dvd_left (B.factor.trans (dvd_pow_self _ he)) _
theorem power (k : ℤ) (hk : B.unit (B.ρ B.A ^ k)) : k = 0 := by
  rcases le_total 0 k with h|h
  · lift k to ℕ using h
    rw [zpow_natCast] at hk
    rw [B.parameter _ hk,Int.ofNat_zero]
  have h' := B.inv hk
  rw [←zpow_neg,←Int.toNat_of_nonneg (neg_nonneg.mpr h),zpow_natCast] at h'
  have he := B.parameter _ h'
  omega
theorem simple : ∃ u, B.A = B.π*u ∧ ¬ B.π ∣ u := by
  obtain ⟨u,hu⟩ := B.factor
  refine ⟨u,hu,?_⟩
  obtain ⟨p,hp,hp'⟩ := B.moving
  obtain ⟨a,ha⟩ := B.regular B.π
  obtain ⟨b,hb⟩ := B.regular u
  have he : p = B.π*b+u*a := by
    apply B.inj
    rw [hp',map_add,map_mul,map_mul,ha,hb]
    conv => lhs;rhs;rw [hu,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  intro hd
  apply hp
  rw [he]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)
end Branch
end Koala73.Soundings71
end
end

/- SoundingsLocal71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section
namespace Koala73.Soundings71
open Differential
open scoped Differential Classical
variable {F R : Type*} [CommRing R] [IsDomain R] [Field F] [Differential F]
namespace Branch
variable (B : Branch R F)
theorem shift (k : ℤ) (hk : (k : F) ≠ 0) (u : F) (hu : B.unit u) :
    B.unit ((k:F)*B.ρ B.A*(B.ρ B.A)′*u + B.ρ B.A^2*u′) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hu
  obtain ⟨p,hp,hp'⟩ := B.moving
  obtain ⟨c,hc⟩ := B.regular a
  obtain ⟨d,hd⟩ := B.regular b
  refine ⟨(k:R)*p*a*b+B.A*(b*c-a*d),b*b,?_,B.safe hb hb,?_⟩
  · intro he
    exact B.safe (B.safe (B.safe (B.ints k hk) hp) ha) hb
      ((dvd_add_left (dvd_mul_of_dvd_left B.factor _)).mp he)
  simp only [map_add,map_mul,map_sub,map_intCast,hp',hc,hd]
  rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have hn := B.nonzero hb
  field_simp
variable [WfDvdMonoid R]
theorem split {a : R} (ha : a ≠ 0) : ∃ n : ℕ, ∃ u, B.unit u ∧ B.ρ a = B.ρ B.A ^ n * u := by
  obtain ⟨b,hb,hb'⟩ := B.simple
  obtain ⟨c,hc,hc'⟩ := (FiniteMultiplicity.of_prime_left B.prime ha).exists_eq_pow_mul_and_not_dvd
  let n := multiplicity B.π a
  have hn := B.nonzero hb'
  refine ⟨n,_,B.mul (B.regular_unit hc') (B.inv (B.pow (B.regular_unit hb') n)),?_⟩
  conv => lhs;rw [hc,map_mul,map_pow]
  rw [hb,map_mul,mul_pow]
  change B.ρ B.π ^ n * B.ρ c = _
  have := pow_ne_zero n hn
  field_simp
theorem cover (z : F) (hz : z ≠ 0) : ∃ k : ℤ, ∃ u, B.unit u ∧ z = B.ρ B.A ^ k * u := by
  obtain ⟨c,d,hd,rfl⟩ := B.frac z
  have hc : c ≠ 0 := by intro he;rw [he,map_zero,zero_div] at hz;exact hz rfl
  obtain ⟨i,a,ha,he⟩ := B.split hc
  obtain ⟨j,b,hb,hf⟩ := B.split hd
  have hn := (map_ne_zero_iff _ B.inj).mpr B.ne
  refine ⟨(i:ℤ)-j,_,B.mul ha (B.inv hb),?_⟩
  rw [he,hf,zpow_sub₀ hn,zpow_natCast,zpow_natCast,←div_eq_mul_inv a b,div_mul_div_comm]
def chart : Chart F where
  A := B.ρ B.A
  ne := (map_ne_zero_iff _ B.inj).mpr B.ne
  unit := B.unit
  one := B.one
  nonzero := B.ne_zero
  mul := B.mul
  inv := B.inv
  power := B.power
  cover := B.cover
  shift := B.shift
theorem obstruction {x g : F} {n : ℕ} (hx : x′ = 1)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ 16*n → (i:F) ≠ 0)
    (h : B.unit (B.ρ B.A * ((g′)′)′)) (hf : Nonempty (Fraction x g n)) : False := by
  obtain ⟨hn,ho⟩ := B.chart.simple (x:=((g′)′)′) h
  exact B.chart.pole.third hx hchar hn ho hf
end Branch
end Koala73.Soundings71
end
end

/- SoundingsTaylor71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala73.Soundings71
open Differential Finset
open scoped Differential Classical
variable {F ι : Type*} [Field F] {h : ℕ → F} {n : ℕ}
def term (h : ℕ → F) (v r : F) (i : ℕ) :=
  v⁻¹ ^ (i+1) * ((∑ l ∈ range (i+1), v^l * h l) - r)
theorem term_zero (v r : F) : term h v r 0 = v⁻¹*(h 0-r) := by simp [term]
theorem term_succ {v : F} (hv : v ≠ 0) (r : F) (i : ℕ) :
    term h v r (i+1) = v⁻¹*(term h v r i+h (i+1)) := by
  unfold term
  rw [sum_range_succ _ (i+1),pow_succ _ (i+1),inv_pow]
  have hn := pow_ne_zero (i+1) hv
  field_simp
  ring
variable [Differential F]
theorem term_step {v r : F} (hv : v ≠ 0) (hv' : v′ = -1) (hr : r′ = 0)
    (hj : ∀ i, i+1 < n → (h i)′ = (i+1:F)*h (i+1)) (i : ℕ) (hi : i+1 < n) :
    (term h v r i)′ = (i+1:F)*term h v r (i+1) := by
  induction i with
  | zero =>
    rw [term_succ hv,term_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      Derivation.leibniz_inv,smul_eq_mul,map_sub,hr,hj 0 hi,hv']
    ring
  | succ i ih =>
    rw [term_succ hv _ (i+1)]
    conv => lhs; rw [term_succ hv _ i]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul,
      hv',map_add,ih (by omega),hj _ hi,term_succ hv _ i]
    push_cast
    ring
def test (v r c : ι → F) (h : ℕ → F) (i : ℕ) (t : ι) :=
  c t * term h (v t) (r t) i
variable {v r c : ι → F} {T : Finset ι} [DecidableEq ι] {x : F}
variable {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
end Koala73.Soundings71
end
end

/- SoundingsMatrix71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Soundings71
open Finset Window MvPolynomial
open scoped Classical
variable {F ι σ k : Type*} [Field k] [Field F] {h : ℕ → F} {n d : ℕ}
variable {v r : ι → k} {T : Finset ι} {ρ : k →+* F}
variable {φ : MvPolynomial σ k →+* F} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
theorem read (ρ : k →+* F) (v r : ι → k) (T : Finset ι) (h : ℕ → F) (i j : Fin n) :
    rows n T (test (ρ ∘ v) (ρ ∘ r) (ρ ∘ dual T v) h) (ρ ∘ v) i j =
      (∑ l ∈ range (i.val+1), ρ (moment T v i.val (j.val+l))*h l) -
        ρ (target T v r i.val j.val) := by
  simp only [rows,test,term,Matrix.of_apply,Function.comp_apply,mul_sub,sub_mul,sum_sub_distrib,mul_sum,sum_mul]
  rw [sum_comm]
  congr 1
  · apply sum_congr rfl
    intro l _
    simp only [moment,map_sum,sum_mul,map_mul,map_pow,map_inv₀,pow_add]
    apply sum_congr rfl
    intro x _
    ring
  simp only [target,map_sum,map_mul,map_inv₀,map_pow]
  apply sum_congr rfl
  intro x _
  ring
theorem match_raw (hφ : ∀ a, φ (C a) = ρ a)
    (hg : ∀ l < n, φ (G l) = φ B ^ l * h l) (hv : Function.Injective v)
    (hn : ∀ x ∈ T, v x ≠ 0) (hd : n ≤ d+1) (ht : n+d ≤ T.card) :
    φ.mapMatrix (raw n T v (tests d v r B G)) =
      (φ B ^ d) • rows n T (test (ρ ∘ v) (ρ ∘ r) (ρ ∘ dual T v) h) (ρ ∘ v) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  rw [read,raw_tests,map_sub,map_mul,hφ,map_pow,mul_sub]
  congr 1
  · rw [← sum_subset (range_mono (show i.val+1 ≤ d+1 by omega)) (by
      intro l hl hl'
      have hx := mem_range.mp hl
      have hy := mt mem_range.mpr hl'
      rw [moment_zero hv hn _ _ (by omega) (by omega),map_zero,zero_mul])]
    rw [map_sum,mul_sum]
    apply sum_congr rfl
    intro l hl
    have hh := mem_range.mp hl
    rw [map_mul,hφ,map_mul,map_pow,hg l (by omega)]
    rw [←mul_assoc (φ B ^ (d-l)) _ _,←pow_add,Nat.sub_add_cancel (by omega)]
    ring
  ring
end Koala73.Soundings71
end
end

/- SoundingsRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter Window Soundings71
open scoped Classical _root_.Differential
variable {σ k ι L F R : Type*} [Field k] [Field F] [_root_.Differential F]
    [CommRing R] [IsDomain R] [WfDvdMonoid R]
variable {c : Finset L} {P : Ideal (MvPolynomial σ k)} {j : L → σ → k}
    {w : σ → ℕ} {S : Finset ι} {A : L → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ} {ρ : k →+* F} {φ : MvPolynomial σ k →+* F}
    {h : ℕ → F} {x : F}
theorem dual_fixed {T : Finset ι} (hv : ∀ i ∈ T, (ρ (v i))′ = -1)
    (i : ι) (hi : i ∈ T) : (ρ (dual T v i))′ = 0 := by
  have hp (s : Finset ι) (hs : s ⊆ T) : (∏ y ∈ s, (ρ (v i)-ρ (v y)))′ = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s hy ih =>
      rw [prod_insert hy,Derivation.leibniz,map_sub,hv i hi,hv y (hs (mem_insert_self ..)),
        ih ((subset_insert _ _).trans hs),sub_self,smul_zero,smul_zero,zero_add]
  simp only [dual,map_inv₀,map_prod,map_sub]
  rw [Derivation.leibniz_inv]
  apply smul_eq_zero.mpr
  right
  apply hp
  exact erase_subset _ _
variable [DecidableEq ι]
end Koala73.Geometry
end
end

/- InletRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace Koala73.Soundings71.Inlet
open Polynomial Finset Module Matrix
open scoped Classical
variable {F ι : Type*} [Field F]
variable {v : ι → F} {T : Finset ι} {p : Polynomial F} {k m n r : ℕ}
variable {M L : ℕ → ι → F}
def probe (T : Finset ι) (M : ℕ → ι → F) (v : ι → F) (k : ℕ) :
    Polynomial F →ₗ[F] (Fin k → F) where
  toFun p i := ∑ x ∈ T, M i x * eval (v x) p
  map_add' p q := by ext i; simp [mul_add,sum_add_distrib]
  map_smul' c p := by
    ext i
    simp only [eval_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
def space (T : Finset ι) (M : ℕ → ι → F) (v : ι → F) (k r : ℕ) :=
  degreeLT F r ⊓ LinearMap.ker (probe T M v k)
theorem member (hp : p ≠ 0) :
    p ∈ space T M v k r ↔ p.natDegree < r ∧ annihilates T M v p k := by
  rw [space,Submodule.mem_inf,mem_degreeLT,←natDegree_lt_iff_degree_lt hp,LinearMap.mem_ker]
  exact and_congr_right fun _ => ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.isLt⟩
theorem probe_onto (hk : k ≤ m) (hr : m ≤ r)
    (hd : (rows m T L v).det ≠ 0)
    (he : ∀ i < k, ∀ j < m, ∑ x ∈ T, M i x * v x ^ j = ∑ x ∈ T, L i x * v x ^ j) :
    Function.Surjective ((probe T M v k).domRestrict (degreeLT F r)) := by
  intro y
  let b (i : Fin m) := if h : i.val < k then y ⟨i,h⟩ else 0
  obtain ⟨a,ha⟩ := (mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hd))) b
  let p := ∑ i : Fin m, monomial i.val (a i)
  have hp : p ∈ degreeLT F r := by
    apply mem_degreeLT.mpr
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    simp only [p,finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
    exact sum_eq_zero fun i _ => ite_eq_right (by omega)
  refine ⟨⟨p,hp⟩,?_⟩
  ext i
  have h := congrFun ha ⟨i.val,i.isLt.trans_le hk⟩
  simp only [mulVec,dotProduct,rows,of_apply,b,dite_eq_left i.isLt] at h
  change ∑ x ∈ T, M i x * eval (v x) p = y i
  rw [←h]
  simp only [p,eval_finsetSum,eval_monomial,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←he _ i.isLt _ j.isLt,sum_mul]
  exact sum_congr rfl fun _ _ => by ring
theorem cost (hk : k ≤ m) (hr : m ≤ r)
    (hd : (rows m T L v).det ≠ 0)
    (he : ∀ i < k, ∀ j < m, ∑ x ∈ T, M i x * v x ^ j = ∑ x ∈ T, L i x * v x ^ j) :
    k + finrank F (space T M v k r) = r := by
  have ht := ((probe T M v k).domRestrict (degreeLT F r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (probe_onto hk hr hd he),finrank_top,finrank_fin_fun,
    (degreeLTEquiv F r).finrank_eq,finrank_fin_fun,←Submodule.finrank_map_subtype_eq,
    LinearMap.ker_domRestrict,Submodule.map_comap_subtype] at ht
  exact ht
end Koala73.Soundings71.Inlet
end
end

/- InletDescent71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Soundings71.Inlet
open Polynomial Finset Module _root_.Differential
open scoped Classical _root_.Differential
variable {F ι : Type*} [Field F] [_root_.Differential F]
variable {v : ι → F} {T : Finset ι} {p : Polynomial F} {k m n r : ℕ}
variable {M : ℕ → ι → F}
theorem down (hv : ∀ x ∈ T, (v x)′ = -1)
    (hM : ∀ i, i+1 < n → ∃ a : F, ∀ x ∈ T, (M i x)′ = a*M (i+1) x)
    (hm : m+1 ≤ n) (h : annihilates T M v p (m+1)) :
    annihilates T M v (drop p) m := by
  intro i hi
  obtain ⟨a,ha⟩ := hM i (by omega)
  have hh := congrArg (fun a : F => a′) (h i (by omega))
  change _root_.Differential.deriv _ = _root_.Differential.deriv (0:F) at hh
  rw [map_sum,map_zero] at hh
  have he : (∑ x ∈ T, _root_.Differential.deriv (M i x * eval (v x) p)) =
      (∑ x ∈ T, M i x * eval (v x) (drop p)) +
      a * (∑ x ∈ T, M (i+1) x * eval (v x) p) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,drop_eval (hv x hx),ha x hx]
    ring
  rw [he,h (i+1) (by omega),mul_zero,add_zero] at hh
  exact hh
instance finite : FiniteDimensional F (space T M v k r) :=
  Submodule.finiteDimensional_of_le (show space T M v k r ≤ degreeLT F r from inf_le_left)
theorem descend (hv : ∀ x ∈ T, (v x)′ = -1)
    (hM : ∀ i, i+1 < n → ∃ a : F, ∀ x ∈ T, (M i x)′ = a*M (i+1) x)
    (hm : k+m ≤ n) (h : annihilates T M v p (k+m))
    (hp : p ≠ 0) (hd : p.natDegree < r)
    (ht : finrank F (space T M v k r) ≤ m) :
    ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree < r ∧ (∀ x ∈ T, (eval (v x) q)′ = 0) ∧
      ∑ x ∈ T, M k x * eval (v x) q = 0 := by
  have hmemb : p ∈ space T M v k r :=
    (member hp).mpr ⟨hd,fun i hi => h i (by omega)⟩
  induction m generalizing p r with
  | zero =>
    have he : space T M v k r = ⊥ := by
      by_contra hn
      have := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
      omega
    rw [he,Submodule.mem_bot] at hmemb
    exact (hp hmemb).elim
  | succ m ih =>
    let q := p * C p.leadingCoeff⁻¹
    have hq : q.Monic := monic_mul_leadingCoeff_inv hp
    have hq' : q.natDegree = p.natDegree := by
      unfold q
      rw [mul_comm,natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))]
    by_cases hn : drop q = 0
    · refine ⟨q,hq.ne_zero,by omega,?_,normalize h k (by omega)⟩
      intro x hx
      rw [drop_eval (hv x hx),hn,eval_zero]
    have he : space T M v k p.natDegree < space T M v k r := by
      refine lt_of_le_not_ge (inf_le_inf_right _ (degreeLT_mono hd.le)) ?_
      intro hx
      exact (lt_irrefl _) ((member hp).mp (hx hmemb)).1
    have hl := Submodule.finrank_lt_finrank_of_lt he
    have ha : annihilates T M v (drop q) (k+m) := down hv hM (by omega) (normalize h)
    obtain ⟨q',hu,hq',hc,hz⟩ := ih (p:=drop q) (r:=p.natDegree) (by omega) ha hn
      (by have := drop_smaller hq hn;omega) (by omega)
      ((member hn).mpr ⟨by have := drop_smaller hq hn;omega,fun i hi => ha i (by omega)⟩)
    exact ⟨q',hu,hq'.trans hd,hc,hz⟩
end Koala73.Soundings71.Inlet
end
end

/- InletKernel71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala73.Soundings71.Inlet
open Polynomial Finset Module
open scoped Classical _root_.Differential
variable {F ι : Type*} [Field F] [_root_.Differential F] [DecidableEq ι]
variable {v c r : ι → F} {T : Finset ι} {x g : F} {k m n : ℕ}
variable {M L : ℕ → ι → F}
variable {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
theorem nonsingular (B : Branch R F) (hx : x′ = 1) (hv : ∀ i ∈ T, (v i)′ = -1)
    (hi : Function.Injective v) (hn : ∀ i ∈ T, v i ≠ 0)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ 16*T.card → (i:F) ≠ 0)
    (hr : ∀ i ∈ T, (r i)′ = 0) (hc : ∀ i ∈ T, (c i)′ = 0)
    (hc' : ∀ i ∈ T, c i ≠ 0)
    (hM : ∀ i, i+1 < n → ∃ a : F, ∀ t ∈ T, (M i t)′ = a*M (i+1) t)
    (h₀ : ∀ t ∈ T, M k t = c t * (v t)⁻¹ * (g - r t))
    (hu : B.unit (B.ρ B.A * (((g)′)′)′))
    (hk : k ≤ m) (hm : m ≤ n) (hj : k < n) (ht : n ≤ T.card)
    (hd : (rows m T L v).det ≠ 0)
    (he : ∀ i < k, ∀ j < m, ∑ t ∈ T, M i t * v t ^ j = ∑ t ∈ T, L i t * v t ^ j) :
    (rows n T M v).det ≠ 0 := by
  intro hh
  obtain ⟨p,hp,hp',ha⟩ := singular (by omega) hh
  have hu' := cost hk hm hd he
  have heq : k+(n-k) = n := by omega
  obtain ⟨q,hq,hq',hf,hz⟩ := descend (k:=k) (m:=n-k) hv hM heq.le
    (by rwa [heq]) hp hp' (by omega)
  apply B.obstruction hx hchar hu
  apply quotient (u:=fun t => c t * eval (v t) q) hx hv hi hn
    (fun i hi' ht' => hchar i hi' (by omega)) _ _ hr
  · rw [←hz]
    apply sum_congr rfl
    intro t ht'
    rw [h₀ t ht']
    ring
  · intro t ht'
    rw [Derivation.leibniz,hc t ht',hf t ht',smul_zero,smul_zero,zero_add]
  by_contra! he'
  apply hq
  apply q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun i : T => v i)
    (hi.comp Subtype.val_injective) (fun i => (mul_eq_zero.mp (he' _ i.property)).resolve_left (hc' _ i.property))
  rw [Fintype.card_coe]
  omega
end Koala73.Soundings71.Inlet
end
end

/- InletShort71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Inlet71
open MvPolynomial Finset Matrix Geometry Window
open scoped Classical
variable {K σ ι : Type*} [Field K] {e d k n m : ℕ} {T : Finset ι} {v c : ι → K}
variable {a : σ → K} {p : ι → MvPolynomial σ K}
variable {B : MvPolynomial σ K} {G : ℕ → MvPolynomial σ K} {w : σ → ℕ}
def twist (k : ℕ) (v : ι → K) (p : ι → MvPolynomial σ K) := fun x => C (v x ^ k) * p x
theorem shifted (i j : Fin e) :
    raw e T v (twist k v p) i j =
    raw (e+k) T v p ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩ := by
  simp only [raw,of_apply,twist,pow_add,map_mul,mul_assoc]
def lo (e k i : ℕ) := row (e-k) (i-k)
def hi (e k j : ℕ) := col (e-k) j
def mat (d e k : ℕ) (T : Finset ι) (v c : ι → K) (B : MvPolynomial σ K)
    (G : ℕ → MvPolynomial σ K) :=
  Matrix.of fun i j : Fin e => entry d T v c B G i.val (j.val+k) (lo e k i.val + hi e k j.val)
theorem span (hk : k ≤ e) :
    (∑ i : Fin e, lo e k i.val) + ∑ j : Fin e, hi e k j.val = spanCost (e-k) := by
  unfold spanCost
  rw [Fin.sum_univ_eq_sum_range (lo e k), Fin.sum_univ_eq_sum_range (hi e k),
    Fin.sum_univ_eq_sum_range (row (e-k)),Fin.sum_univ_eq_sum_range (col (e-k))]
  congr 1
  · conv_lhs => arg 1; rw [show e=k+(e-k) by omega]
    rw [sum_range_add,sum_eq_zero (fun i hi => by have := mem_range.mp hi;unfold lo Window.row;omega),zero_add]
    exact sum_congr rfl fun i _ => by simp [lo]
  conv_lhs => arg 1; rw [show e=e-k+k by omega]
  rw [sum_range_add,sum_eq_zero (s:=range k) (fun j _ => by unfold hi Window.col;omega),add_zero]
  rfl
theorem scale (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (hk : k ≤ e) (ht : e+k+d ≤ T.card) :
    (B^d)^e * (mat d e k T v c B G).det =
      B^(spanCost (e-k)) * (raw e T v (twist k v (tests d v c B G))).det := by
  let L := raw e T v (twist k v (tests d v c B G))
  let M := Matrix.of fun i j : Fin e => B^(lo e k i.val) * L i j
  have hy : (B^d) • mat d e k T v c B G =
      Matrix.of fun i j : Fin e => B^(hi e k j.val) * M i j := by
    ext i j
    simp only [mat,M,L,Matrix.smul_apply,smul_eq_mul,of_apply,shifted]
    rw [entry_scale (e:=e+k) hv hn ht ⟨i.val,by omega⟩ ⟨j.val+k,by omega⟩ _
      (by dsimp [lo,hi,Window.row,Window.col];omega),pow_add]
    ring
  apply_fun Matrix.det at hy
  rw [←span hk,pow_add]
  simp only [M,L,prod_pow_eq_pow_sum,Matrix.det_smul,Fintype.card_fin,
    Matrix.det_mul_row, Matrix.det_mul_column, ←mul_assoc] at hy
  rw [mul_comm (B ^ ∑ i : Fin e, lo e k i.val)]
  exact hy
theorem local_order (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (hk : k ≤ e) (ht : e+k+d ≤ T.card) (hb : eval a B ≠ 0)
    (he : (T.filter (fun x => eval a (tests d v c B G x) ≠ 0)).card + m ≤ e) :
    (mat d e k T v c B G).det ∈ thick a m := by
  have hh : eval a ((B^d)^e) ≠ 0 := by
    rw [map_pow,map_pow]
    exact pow_ne_zero _ (pow_ne_zero _ hb)
  apply Window.cancel hh
  rw [scale hv hn hk ht]
  apply Ideal.mul_mem_left
  apply raw_order
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) he
  intro x hx
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,fun hz => hx (by rw [twist,map_mul,hz,mul_zero])⟩
end Koala73.Inlet71
end
end

/- InletPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Inlet71
open MvPolynomial Finset Matrix Geometry Window
open scoped Classical
variable {K σ ι : Type*} [Field K] {e d k n m : ℕ} {T : Finset ι} {v c : ι → K}
variable {a : σ → K} {p : ι → MvPolynomial σ K}
variable {B : MvPolynomial σ K} {G : ℕ → MvPolynomial σ K} {w : σ → ℕ}
theorem price (hk : k ≤ e) (hB : WeightCap w n B)
    (hG : ∀ l ≤ d, WeightCap w (m+l*n) (G l)) :
    WeightCap w (e*m+spanCost (e-k)*n) (mat d e k T v c B G).det := by
  rw [det_apply']
  refine WeightCap.sum fun π _ ↦ ?_
  rw [← map_intCast (MvPolynomial.C (σ := σ) (R := K))]
  refine WeightCap.scal ?_ _
  let r : Fin e → ℕ := fun j ↦ lo e k (π j).val
  let u : Fin e → ℕ := fun j ↦ hi e k j.val
  have he : ∑ j : Fin e, (m+(r j+u j)*n) = e*m + spanCost (e-k) * n := by
    rw [←span hk];unfold r u
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← sum_mul,
      sum_add_distrib,Equiv.sum_comp π (fun j : Fin e ↦ lo e k j.val)]
  rw [←he]
  exact WeightCap.prod fun i _ ↦ entry_cost hB hG _ _ _
end Koala73.Inlet71
end
end

/- LoughTest71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Lough
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Window Inlet71
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem missing_test {T : Finset ι} {x : σ → k} {e : ℕ}
    (hv : Function.Injective v) (hn : ∀ i ∈ T, v i ≠ 0)
    (ht : e+5020+d ≤ T.card) (hb : eval x B ≠ 0)
    (H : Finset ι) (he : ∀ i ∈ T, eval x (tests d v r B G i) = 0 ↔ i ∈ H) :
    (mat d e (min e 5020) T v r B G).det ∈ thick x (e - (T \ H).card) ∧
    ((T \ H).card = e → eval x (mat d e (min e 5020) T v r B G).det ≠ 0) := by
  have he' : T.filter (fun i => eval x (tests d v r B G i) ≠ 0) = T \ H := by
    ext i
    rw [mem_filter,Finset.mem_sdiff]
    exact and_congr_right fun hi => not_congr (he i hi)
  constructor
  · by_cases heq : (T \ H).card ≤ e
    · apply local_order hv hn (min_le_left ..) (by omega) hb
      rw [he']
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact in_thick.mpr fun _ h => by omega
  · intro heq
    have hs := congrArg (eval x)
      (Inlet71.scale (e:=e) (k:=min e 5020) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
    rw [map_mul,map_mul,map_pow (eval x) B (spanCost _)] at hs
    intro h
    rw [h,mul_zero] at hs
    refine mul_ne_zero (pow_ne_zero _ hb) (raw_exact hv hn ?_) hs.symm
    rw [←heq,←he']
    congr 1
    exact filter_congr fun i hi => by simp [twist,pow_ne_zero _ (hn i hi)]
theorem test_weight (v r : ι → k) (hv : Function.Injective v)
    (hn : ∀ i ∈ S, v i ≠ 0) (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests d v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ d, WeightCap w (m+l*n) (G l))
    {T : Finset ι} (ht : T ⊆ S)
    {e : ℕ} (hsize : e+5020+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
    ∃ g : R, g ∉ P ∧ WeightCap w (e*m+spanCost (e-min e 5020)*n) g ∧
      ∀ y ∈ c, g ∈ thick (j y) (e - (T \ A y).card) := by
  have hi (y : «Z») (hy : y ∈ c) :=
    missing_test hv (fun i h => hn i (ht h)) hsize (hb y hy)
      (A y) (v := v) (r := r) (G := G) (fun i h => he y hy i (ht h))
  exact ⟨_,fun hh => (hi z hz).2 hmiss (hon _ hh z hz),Inlet71.price (min_le_left ..) hc hg,fun y hy => (hi y hy).1⟩
end Koala73.Geometry.Lough
end
end

/- QuoinMix71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def credit (p : ℚ) :=
  if p ≤ μ then ρ*(p-μ) else if p ≤ Λ then ρ*(p-μ)/(1-p) else p-μ
def debit (p : ℚ) := η₀ * max (p - Λ) 0
def loss (p : ℚ) := max (μ-p) 0
theorem average {p : ℚ} (hl : 0 ≤ p) (hp : p ≤ 1) :
    ρ*(p-μ) ≤ (1-p)*credit p + p*debit p := by
  unfold credit debit
  split_ifs with h h'
  · rw [max_eq_right (by linarith : p-Λ ≤ 0)]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
  · rw [max_eq_right (by linarith : p-Λ ≤ 0),mul_div_cancel₀ _ (by linarith : 1-p ≠ 0)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ p-Λ)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-Λ) (by linarith : 0 ≤ η₀*p-(p-μ))]
theorem credit_low {p : ℚ} (h : p ≤ μ) : credit p = -ρ * loss p := by
  rw [credit,ite_eq_left h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
  ring
theorem credit_bound (p : ℚ) : credit p ≤ p-μ+Λ*loss p := by
  by_cases h : p ≤ μ
  · rw [credit_low h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
    linarith
  rw [loss,max_eq_right (by linarith : μ-p ≤ 0),mul_zero,add_zero,credit,ite_eq_right h]
  split_ifs with h'
  · rw [div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-μ) (by linarith : 0 ≤ Λ-p)]
  · exact le_rfl
theorem credit_l {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : p ≤ t) :
    (1-t)*credit p ≤ ρ*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have hn := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-t)
      (by linarith : ρ*(p-μ) ≤ 0)
    linarith
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    linarith
  · linarith
theorem credit_r {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : t ≤ p) :
    (1-t)*credit p ≤ α₀*(p-μ)-(Λ-μ)*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have : p = μ := by linarith
    have : t = μ := by linarith
    subst p t
    norm_num
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Λ-p) (by linarith : 0 ≤ p-t)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ t-μ) (by linarith : 0 ≤ p-Λ)]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {x r y l u a c v t : ℚ}
theorem test_bound (hx : 0 ≤ x) (hx' : x ≤ 80/1000)
    (hl : 0 ≤ l) (hl' : l ≤ 15/100)
    (h : μ-x-l - (μ-y - ((γ₀+x)*μ+r) - (Λ*l+u)) ≤ κ₀*(μ-x-l-5020/N₀)^2+ε₀) :
    r+u < 424/1000*x - y + 2*κ₀*l*x := by
  linarith only [h, hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 15/100)
    (hv : (141300/262144)*v ≤ (γ₀+x)*(a-v)) (hc : c ≤ r+v-ρ*a) :
    c ≤ r+213/1000*x := by
  have hp : 0 < α₀+x := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
    mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r < 424/1000*x-y) (ht : (γ₀+x)*(t-μ) ≤ r) : t ≤ Λ := by
  by_contra! hn
  linarith only [hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
    (by linarith : 0 ≤ γ₀+x)]
theorem extra_high (hx : 0 ≤ x) (hx' : x ≤ 80/1000) (hy : 0 ≤ y)
    (hr : r < 424/1000*x-y) (hm : μ ≤ t) (ht : (γ₀+x)*(t-μ) ≤ r)
    (hc : (1-t)*c ≤ α₀*r + ((141300/262144)*ρ - (Λ-μ)*(γ₀+x))*(t-μ)) :
    c ≤ r+213/1000*x := by
  have h : t ≤ Λ := threshold_small hx hy hr ht
  have hs : 0 < γ₀+x := by linarith
  have h0 : 0 ≤ r := le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
  have h1 : 0 ≤ (141300/262144)*ρ - (Λ-μ)*(γ₀+x) := by linarith
  have h2 : (γ₀+x)*(1-t)*c ≤ ρ*(α₀+x)*r := by
    linarith only [mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
  have h3 : ρ*(α₀+x) ≤ 3/2*((γ₀+x)*(1-t)) := by linarith only [hx,hy,hr,ht]
  have h4 : c ≤ 3/2*r := by
    apply (mul_le_mul_iff_right₀ (mul_pos hs (by linarith : 0 < 1-t))).mp
    linarith only [h2,mul_le_mul_of_nonneg_right h3 h0]
  linarith
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def frac (s : Finset ι) : ℚ := s.card / N₀
def part (s : Finset ι) (f : ι → ℚ) : ℚ := (∑ i ∈ s, f i) / N₀
theorem frac_nonneg (s : Finset ι) : 0 ≤ frac s := by unfold frac; positivity
theorem frac_sdiff (h : s ⊆ b) : frac (b \ s) = frac b - frac s := by
  unfold frac
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem part_sdiff (h : s ⊆ b) (f : ι → ℚ) : part (b \ s) f = part b f - part s f := by
  unfold part
  rw [sum_sdiff_eq_sub h,sub_div]
theorem part_const (s : Finset ι) (q : ℚ) : part s (fun _ => q) = frac s * q := by
  unfold part frac
  rw [sum_const,nsmul_eq_mul]
  ring
theorem part_add (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i + g i) = part s f + part s g := by
  unfold part
  rw [sum_add_distrib,add_div]
theorem part_sub (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i - g i) = part s f - part s g := by
  unfold part
  rw [sum_sub_distrib,sub_div]
theorem part_mul (s : Finset ι) (q : ℚ) (f : ι → ℚ) :
    part s (fun i => q * f i) = q * part s f := by
  unfold part
  rw [← mul_sum,mul_div_assoc]
theorem part_mono (h : ∀ i ∈ s, f i ≤ g i) : part s f ≤ part s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset (h : s ⊆ b) (hf : ∀ i ∈ b, 0 ≤ f i) : part s f ≤ part b f :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _ => hf i hi) (by norm_num)
theorem part_pos (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ part s f :=
  div_nonneg (sum_nonneg h) (by norm_num)
theorem part_congr (h : ∀ i ∈ s, f i = g i) : part s f = part s g := by
  unfold part
  rw [sum_congr rfl h]
theorem pick_bottom (p : ι → ℚ) {k : ℕ} (hk : 0 < k) (h : k ≤ b.card) :
    ∃ s ⊆ b, s.card = k ∧ ∃ t : ℚ, (∀ i ∈ s, p i ≤ t) ∧ (∀ i ∈ b \ s, t ≤ p i) := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image (b.powersetCard k) (fun r => ∑ i ∈ r, p i)
    (powersetCard_nonempty.mpr h)
  obtain ⟨hs,hk'⟩ := mem_powersetCard.mp hs
  obtain ⟨j,hj,hmax⟩ := exists_max_image s p (card_pos.mp (by omega))
  refine ⟨s,hs,hk',p j,hmax,fun i hi => ?_⟩
  obtain ⟨hib,his⟩ := mem_sdiff.mp hi
  have hi' : i ∉ s.erase j := fun ht => his (mem_of_mem_erase ht)
  have ht : insert i (s.erase j) ∈ b.powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hib ((erase_subset j s).trans hs),?_⟩
    rw [card_insert_of_notMem hi',card_erase_of_mem hj]
    omega
  specialize hmin _ ht
  rw [sum_insert hi'] at hmin
  linarith [sum_erase_add s p hj]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem pick_top (h : frac b ≤ 22/100) (hf : ∀ i ∈ b, 0 ≤ f i) :
    ∃ s ⊆ b, frac s ≤ 15/100 ∧ η₀ * part b f ≤ part s f := by
  by_cases hb : b.card = 0
  · rw [card_eq_zero.mp hb] at *
    exact ⟨∅,Subset.rfl,by norm_num [frac],by simp [part]⟩
  let k := (681*b.card + 999)/1000
  have hk : 0 < k := by unfold k; omega
  obtain ⟨s,hs,hc,t,hs',ho'⟩ := pick_bottom (fun i => -f i) hk (b := b) (by unfold k; omega)
  have hs1 : 681*b.card ≤ 1000*s.card := by unfold k at hc; omega
  have hs2 : 1000*s.card ≤ 681*b.card + 999 := by unfold k at hc; omega
  have hs3 : 681*(b.card : ℚ) ≤ 1000*s.card := by exact_mod_cast hs1
  have hs4 : 1000*(s.card : ℚ) ≤ 681*b.card + 999 := by exact_mod_cast hs2
  have hq : η₀ * frac b ≤ frac s := by unfold frac; linarith
  refine ⟨s,hs,by unfold frac at *; linarith,?_⟩
  let r := max (-t) 0
  have h1 : part s (fun _ => r) ≤ part s f := part_mono fun i hi =>
    max_le (by linarith [hs' i hi]) (hf i (hs hi))
  have h2 : part (b \ s) f ≤ part (b \ s) (fun _ => r) := part_mono fun i hi =>
    le_max_of_le_left (by linarith [ho' i hi])
  rw [part_const] at h1
  rw [part_const,part_sdiff hs,frac_sdiff hs] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _ : 0 ≤ r)]
def hot (p : ι → ℚ) (b : Finset ι) := b.filter fun i => Λ < p i
theorem remove_hot (h : frac (hot p b) ≤ 22/100) :
    ∃ s ⊆ b, frac s ≤ 15/100 ∧ Λ*frac s+part b (fun i => debit (p i)) ≤ part s p := by
  let f (i : ι) := p i - Λ
  have hh : ∀ i ∈ hot p b, 0 ≤ f i :=
    fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2.le
  obtain ⟨s,hs,hs',hf⟩ := pick_top h hh
  refine ⟨s,hs.trans (filter_subset _ _),hs',?_⟩
  have he : part (hot p b) f = part b (fun i => max (p i-Λ) 0) := by
    unfold part hot f
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    split_ifs with h'
    · exact (max_eq_left (by linarith : 0 ≤ p i - Λ)).symm
    · exact (max_eq_right (by linarith : p i - Λ ≤ 0)).symm
  rw [he] at hf
  unfold f at hf
  rw [part_sub,part_const] at hf
  unfold debit
  rw [part_mul]
  linarith
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
variable {x r y t : ℚ}
  (hs : s ⊆ b) (hc : frac s = (141300/262144)) (ho : frac (b \ s) = γ₀+x)
  (hr : part (b \ s) (fun i => p i-μ) = r)
  (hl : ∀ i ∈ s, p i ≤ t) (hh : ∀ i ∈ b \ s, t ≤ p i)
  (hx : 0 ≤ x) (hx' : x ≤ 80/1000) (hy : 0 ≤ y) (hr' : r < 424/1000*x-y)
include hs hc ho hr hl hh hx
theorem low_hit (ht : t ≤ μ) (ha : part b (fun i => loss (p i)) ≤ 15/100) :
    part b (fun i => credit (p i)) ≤ r+213/1000*x := by
  let L i := loss (p i)
  let C i := credit (p i)
  have h1 : part s (fun _ => μ-t) ≤ part s L :=
    part_mono fun i hi => le_max_of_le_left (by linarith [hl i hi])
  have h2 : part (b \ s) L ≤ part (b \ s) (fun _ => μ-t) :=
    part_mono fun i hi => max_le (by linarith [hh i hi]) (by linarith)
  rw [part_const,hc] at h1
  rw [part_const,ho] at h2
  have he : part s C = part s (fun i => -ρ * L i) :=
    part_congr fun i hi => credit_low ((hl i hi).trans ht)
  rw [part_mul] at he
  have hg : part (b \ s) C ≤ part (b \ s) (fun i => p i-μ+Λ*L i) :=
    part_mono fun i _ => credit_bound _
  rw [part_add,hr,part_mul,part_sdiff hs C] at hg
  apply extra_low (a := part b L) (v := part (b \ s) L) hx
    (part_pos fun _ _ => le_max_right _ _) ha
  · linarith only [part_sdiff hs L, h2,mul_le_mul_of_nonneg_left h1
      (by linarith : 0 ≤ γ₀+x),congrArg (fun q => (γ₀+x)*q) (part_sdiff hs L)]
  · change part b C ≤ _
    linarith only [he,hg,part_sdiff hs L]
include hx' hy hr' in
theorem high_hit (ht : μ ≤ t) :
    part b (fun i => credit (p i)) ≤ r+213/1000*x := by
  have hm : part (b \ s) (fun _ => t-μ) ≤ part (b \ s) (fun i => p i-μ) :=
    part_mono fun i hi => sub_le_sub (hh i hi) le_rfl
  rw [part_const,ho,hr] at hm
  have h := threshold_small hx hy hr' hm
  have h1 : part s (fun i => (1-t)*credit (p i)) ≤ part s (fun _ => ρ*(t-μ)) :=
    part_mono fun i hi => credit_l ht h (hl i hi)
  have h2 : part (b \ s) (fun i => (1-t)*credit (p i)) ≤
      part (b \ s) (fun i => α₀*(p i-μ)-(Λ-μ)*(t-μ)) :=
    part_mono fun i hi => credit_r ht h (hh i hi)
  rw [part_mul,part_const,hc] at h1
  rw [part_mul,part_sub,part_mul,hr,part_const,ho,part_sdiff hs] at h2
  apply extra_high hx hx' hy hr' ht hm
  linarith only [h1,h2]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def Pass (w b : Finset ι) (p : ι → ℚ) : Prop :=
  ∀ s ⊆ b, s.card = 141300 → ∀ m ⊆ w \ b,
    frac m - (part s p + part m p) ≤ κ₀ * (frac m-5020/N₀)^2 + ε₀
def score (w b : Finset ι) (p : ι → ℚ) :=
  part b (fun i => credit (p i)) + part (w \ b) (fun i => debit (p i))
theorem label_bound (hw : w.card = 262144) (hb : b ⊆ w)
    (hmin : 178469 ≤ b.card) (hmax : b.card ≤ 199212)
    (ha : part w (fun i => loss (p i)) ≤ 15/100)
    (hh : frac (hot p w) ≤ 22/100)
    (hy : part w p ≤ μ) (htest : Pass w b p) :
    score w b p < Λ*(μ-frac (w \ b))-(μ-part w p) := by
  obtain ⟨s,hs,hs',t,hl,hh'⟩ := pick_bottom p (b := b)
    (by norm_num : 0 < 141300) (by omega)
  let x := μ-frac (w \ b)
  let y := μ-part w p
  let r := part (b \ s) (fun i => p i-μ)
  have hw' : frac w = 1 := by norm_num [frac,hw]
  have hc : frac s = (141300/262144) := by norm_num [frac,hs']
  have hx : 0 ≤ x := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (178469 : ℚ) ≤ b.card by exact_mod_cast hmin]
  have hx' : x ≤ 80/1000 := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (b.card : ℚ) ≤ 199212 by exact_mod_cast hmax]
  have ho : frac (b \ s) = γ₀+x := by
    unfold x
    rw [frac_sdiff hb,hw',frac_sdiff hs,hc]
    ring
  have hr : part (b \ s) p = (γ₀+x)*μ+r := by
    unfold r
    rw [part_sub,part_const,ho]
    ring
  have he (d : Finset ι) (hd : d ⊆ w \ b) (hd' : frac d ≤ 15/100)
      (u : ℚ) (hu : Λ*frac d+u ≤ part d p) :
      r+u < 424/1000*x-y+2*κ₀*frac d*x := by
    have hm := htest s hs hs' _ (sdiff_subset (t := d))
    rw [frac_sdiff hd,part_sdiff hd,part_sdiff hb] at hm
    rw [part_sdiff hs] at hr
    apply test_bound hx hx' (frac_nonneg _) hd'
    rw [show μ-x = frac (w \ b) by unfold x; ring, show μ-y = part w p by unfold y; ring]
    linarith only [hm,hr,hu]
  have hr' : r < 424/1000*x-y := by
    have hr0 := he ∅ (empty_subset _) (by norm_num [frac]) 0 (by simp [part,frac])
    simpa [frac] using hr0
  have hc' : part b (fun i => credit (p i)) ≤ r+213/1000*x := by
    rcases le_total t μ with ht|ht
    · exact low_hit hs hc ho (r := r) rfl hl hh' hx ht
        ((part_subset hb (fun _ _ => le_max_right _ _)).trans ha)
    · exact high_hit hs hc ho (r := r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
  have hhot : frac (hot p (w \ b)) ≤ 22/100 := by
    apply le_trans _ hh
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
  obtain ⟨d,hd,hd',hu⟩ := remove_hot hhot
  have hr2 := he d hd hd' _ hu
  change part b _ + part (w \ b) _ < Λ*x-y
  linarith only [hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem second (hw : w.card = 262144)
    (h2 : 4796/10000 ≤ part w (fun i => 2*p i - (p i)^2))
    (a : ℚ) :
    part w (fun i => (p i - a)^2) ≤ (2-2*a)*part w p + a^2-4796/10000 := by
  have h := part_congr (s := w) (f := fun i => (p i-a)^2)
    (g := fun i => (2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _ => by ring)
  rw [h,part_sub,part_add,part_mul,part_const,show frac w = 1 by norm_num [frac,hw]]
  linarith
theorem moments (hw : w.card = 262144) (hy : part w p ≤ μ)
    (h2 : 4796/10000 ≤ part w (fun i => 2*p i - (p i)^2)) :
    part w (fun i => loss (p i)) ≤ 15/100 ∧ frac (hot p w) ≤ 22/100 := by
  constructor
  · have h : part w (fun i => (8/10)*loss (p i)) ≤ part w (fun i => (p i-(μ+1/5))^2) := by
      apply part_mono
      intro i _
      unfold loss
      rcases le_total 0 (μ-p i) with hi|hi
      · rw [max_eq_left hi]
        linarith only [sq_nonneg (p i - μ + 1/5)]
      · rw [max_eq_right hi,mul_zero]
        exact sq_nonneg _
    rw [part_mul] at h
    linarith only [hy,h,second hw h2 (μ+1/5)]
  · have h : part (hot p w) (fun _ => (Λ-21/100)^2) ≤ part w (fun i => (p i-21/100)^2) := by
      apply le_trans _ (part_subset (filter_subset (fun i => Λ < p i) w) (fun _ _ => sq_nonneg _))
      apply part_mono
      intro i hi
      exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
    rw [part_const] at h
    linarith only [hy,h,second hw h2 (21/100)]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
  wt : «Z» → ℚ
  nonneg : ∀ z ∈ c, 0 ≤ wt z
  atom : ∀ z ∈ c, wt z ≤ 1/1000
  mass : ∑ z ∈ c, wt z = 1
namespace Law
variable (d : Law c) {f g : «Z» → ℚ}
def expect (f : «Z» → ℚ) := ∑ z ∈ c, d.wt z * f z
theorem const (a : ℚ) : d.expect (fun _ => a) = a := by
  rw [expect,← sum_mul,d.mass,one_mul]
theorem add (f g : «Z» → ℚ) : d.expect (fun z => f z+g z) = d.expect f+d.expect g := by
  simp only [expect,mul_add,sum_add_distrib]
theorem sub (f g : «Z» → ℚ) : d.expect (fun z => f z-g z) = d.expect f-d.expect g := by
  simp only [expect,mul_sub,sum_sub_distrib]
theorem mul (a : ℚ) (f : «Z» → ℚ) : d.expect (fun z => a*f z) = a*d.expect f := by
  rw [expect,expect,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem mono (h : ∀ z ∈ c, f z ≤ g z) : d.expect f ≤ d.expect g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (d.nonneg z hz)
theorem strict (h : ∀ z ∈ c, f z < g z) : d.expect f < d.expect g := by
  have he : ∃ z ∈ c, 0 < d.wt z := by
    by_contra! hn
    have : (∑ z ∈ c, d.wt z) ≤ 0 := sum_nonpos hn
    linarith [d.mass]
  obtain ⟨z,hz,hp⟩ := he
  exact sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (d.nonneg i hi))
    ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hp⟩
theorem exchange {ι : Type*} (s : Finset ι) (F : «Z» → ι → ℚ) :
    d.expect (fun z => part s (F z)) = part s (fun i => d.expect (fun z => F z i)) := by
  unfold part expect
  simp only [div_eq_mul_inv,←mul_assoc,mul_sum]
  rw [←sum_mul,sum_comm]
variable {ι : Type*} [DecidableEq ι] (b : «Z» → Finset ι)
def miss (i : ι) := d.expect (fun z => if i ∈ b z then 0 else 1)
theorem domain (i : ι) : 0 ≤ d.miss b i ∧ d.miss b i ≤ 1 := by
  unfold miss
  constructor
  · conv_lhs => rw [← d.const 0]
    apply d.mono
    intro z _
    split <;> simp
  · conv_rhs => rw [← d.const 1]
    apply d.mono
    intro z _
    split <;> simp
theorem missing (s : Finset ι) (f : ι → ℚ) :
    d.expect (fun z => part (s \ b z) f) = part s (fun i => d.miss b i * f i) := by
  let F (z : «Z») (i : ι) := f i * (if i ∈ b z then 0 else 1)
  have he (z : «Z») : part (s \ b z) f = part s (F z) := by
    have he' : s \ b z = s.filter (fun i => i ∉ b z) := by ext; simp
    unfold part F
    rw [he',sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ b z <;> simp [h]
  simp_rw [he]
  rw [d.exchange]
  apply part_congr
  intro i _
  unfold F miss
  rw [d.mul,mul_comm]
theorem count (s : Finset ι) :
    d.expect (fun z => frac (s \ b z)) = part s (d.miss b) := by
  simpa only [part_const,mul_one] using d.missing b s (fun _ => 1)
theorem hitting (s : Finset ι) (h : ∀ z ∈ c, b z ⊆ s) (f : ι → ℚ) :
    d.expect (fun z => part (b z) f) = part s (fun i => (1-d.miss b i)*f i) := by
  have he : d.expect (fun z => part (b z) f) =
      d.expect (fun z => part s f-part (s \ b z) f) := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [part_sdiff (h i hi)]
    ring
  rw [he,d.sub,d.const,d.missing,←part_sub]
  apply part_congr
  intro i _
  ring
end Law
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
  size : w.card = 262144
  contained : ∀ z ∈ c, b z ⊆ w
  many : ∀ z ∈ c, 178469 ≤ (b z).card
  few : ∀ z ∈ c, (b z).card ≤ 199212
  pair : ∀ z ∈ c, ∀ y ∈ c, y ≠ z → (b z ∩ b y).card ≤ 136280
namespace Codes
variable (h : Codes c w b) (d : Law c)
include h
theorem mean : part w (d.miss b) ≤ μ := by
  rw [← d.count,← d.const μ]
  apply d.mono
  intro z hz
  unfold frac
  rw [card_sdiff_of_subset (h.contained z hz),h.size]
  have hc : (262144 - (b z).card : ℕ) ≤ 83675 := by have := h.many z hz; omega
  linarith [show (((262144 - (b z).card : ℕ) : ℚ)) ≤ 83675 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
    4796/10000 ≤ frac (w \ b z) + part (b z) (d.miss b) := by
  classical
  have h0 : d.expect (fun y => (125864/262144)-(if y = z then (125864/262144) else 0)) ≤
      d.expect (fun y => frac (w \ b z) + frac (b z \ b y)) := by
    apply d.mono
    intro y hy
    split_ifs with e
    · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
    · have hm := card_sdiff_add_card_inter (b z) (b y)
      have hi := h.pair z hz y hy e
      have ht := h.contained z hz
      have he : 125864 ≤ (w \ b z).card + (b z \ b y).card := by
        rw [card_sdiff_of_subset ht,h.size]
        omega
      have he' : (125864 : ℚ) ≤ ((w \ b z).card : ℚ) + (b z \ b y).card := by exact_mod_cast he
      unfold frac
      linarith
  have he : d.expect (fun y => if y = z then (125864/262144) else 0) = d.wt z * ((125864/262144)) := by
    simp [Law.expect,mul_ite,hz]
  rw [d.sub,d.const,he,d.add,d.const,d.count] at h0
  linarith [d.atom z hz]
theorem union_bound : 4796/10000 ≤ part w (fun i => 2*d.miss b i - (d.miss b i)^2) := by
  have he : d.expect (fun _ => 4796/10000) ≤
      d.expect (fun z => frac (w \ b z)+part (b z) (d.miss b)) :=
    d.mono fun _ hz => h.row d hz
  rw [d.const,d.add,d.count,d.hitting b w h.contained,← part_add] at he
  apply he.trans
  apply part_mono
  intro i _
  exact le_of_eq (by ring)
end Codes
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible (h : Codes c w b) (d : Law c) (test : ∀ z ∈ c, Pass w (b z) (d.miss b)) : False := by
  obtain ⟨ha,hh⟩ := moments h.size (h.mean d) (h.union_bound d)
  have he : d.expect (fun z => score w (b z) (d.miss b)) <
      d.expect (fun z => Λ*(μ-frac (w \ b z))-(μ-part w (d.miss b))) :=
    d.strict fun z hz => label_bound h.size (h.contained z hz) (h.many z hz)
      (h.few z hz) ha hh (h.mean d) (test z hz)
  unfold score at he
  rw [d.add,d.hitting b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
    d.count,←part_add] at he
  have hl : part w (fun i => ρ*(d.miss b i-μ)) ≤
      part w (fun i => (1-d.miss b i)*credit (d.miss b i) + d.miss b i*debit (d.miss b i)) :=
    part_mono fun i _ => average (d.domain b i).1 (d.domain b i).2
  rw [part_mul,part_sub,part_const,show frac w = 1 by norm_num [frac,h.size]] at hl
  linarith only [he,hl]
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
open Finset
open scoped Classical
local notation "μ" => (83675 / 262144 : ℚ)
local notation "ρ" => (211 / 1000 : ℚ)
local notation "Λ" => (789 / 1000 : ℚ)
local notation "α₀" => (178469 / 262144 : ℚ)
local notation "γ₀" => (178469 / 262144 - 141300 / 262144 : ℚ)
local notation "κ₀" => (5020 / 10000 : ℚ)
local notation "η₀" => (178469 / 262144 : ℚ)
local notation "ε₀" => (5 / 100000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force (h : Codes c w b) (d : Law c)
    (he : ∀ z ∈ c, ∀ T ⊆ w, ∀ e : ℕ, e + 141300 ≤ T.card → (T \ b z).card = e →
      d.expect (fun y => ((e - (T \ b y).card : ℕ) : ℚ))/N₀ ≤ κ₀ * ((e : ℚ)/N₀-5020/N₀)^2 + ε₀) :
    False := by
  apply impossible h d
  intro z hz s hs hc m hm
  have hd : Disjoint s m := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hm hj)).2 (hs hi)
  have ht : s ∪ m ⊆ w := union_subset (hs.trans (h.contained z hz)) (hm.trans sdiff_subset)
  have hm' : (s ∪ m) \ b z = m := by
    ext i
    rw [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hi|hi,hh⟩
      · exact (hh (hs hi)).elim
      · exact hi
    · intro hi
      exact ⟨Or.inr hi,(mem_sdiff.mp (hm hi)).2⟩
  refine le_trans ?_ (he z hz (s ∪ m) ht m.card (by rw [card_union_of_disjoint hd,hc];omega)
    (by rw [hm']))
  have hu := d.mono (f := fun y => (m.card : ℚ) - ((s ∪ m) \ b y).card)
    (g := fun y => ((m.card - ((s ∪ m) \ b y).card : ℕ) : ℚ)) (by
      intro y _
      by_cases hi : ((s ∪ m) \ b y).card ≤ m.card
      · rw [Nat.cast_sub hi]
      · exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hi))).trans (by positivity))
  rw [d.sub,d.const] at hu
  apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
  have he' := d.count b (s ∪ m)
  unfold frac at he'
  simp only [div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
  have hpart : part (s ∪ m) (d.miss b) = part s (d.miss b) + part m (d.miss b) := by
    unfold part
    rw [sum_union hd,add_div]
  rw [sub_div,←hpart,←he']
  unfold frac
  exact le_of_eq (by ring)
end Koala73.Quoin71
end
end

/- QuoinForce71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Quoin71
namespace Weights
variable (W : Weights c j w P L)
def law_quoin71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 1000 * W.m z ≤ W.total) : Law c where
  wt z := W.m z / W.total
  nonneg z hz := div_nonneg (W.pos z hz) hp.le
  atom z hz := (div_le_iff₀ hp).mpr (by linarith [ha z hz])
  mass := by
    simp only [div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ hp.ne'
theorem expect_cut_quoin71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 1000 * W.m z ≤ W.total)
    {g : R} {n : ℕ} (hg : g ∉ P) (hc : WeightCap w n g)
    (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
    (W.law_quoin71 hp ha).expect (fun z => (t z : ℚ)) * W.total ≤ n+1 := by
  rw [Law.expect,sum_mul]
  refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
  apply sum_congr rfl
  intro z _
  change W.m z / W.total * (t z : ℚ) * W.total = _
  field_simp
theorem fit_quoin71 {a m n q : ℕ} {u M : ℚ} (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (hq : q ≤ 262144) (ht : 261120*(a : ℚ) ≤ M) (hu : 0 ≤ u)
    (he : u*M ≤ ↑(q*m + Window.spanCost (q-min q 5020)*n)+1) :
    u/262144 ≤ 5020/10000 * ((q : ℚ)/262144-5020/262144)^2 + 5/100000 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hh : 4*(q*m + Window.spanCost (q-min q 5020)*n) ≤ 4*(262144*(10*a))+ (q-min q 5020)*(q-min q 5020)*(2*a) := by
    rw [mul_add,← mul_assoc 4 (Window.spanCost (q-min q 5020)),mul_comm 4 (Window.spanCost (q-min q 5020))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
      (Nat.mul_le_mul (Window.span_le (q-min q 5020)) hn)
  have hh' : 4*((q : ℚ)*m + Window.spanCost (q-min q 5020)*(n : ℚ)) ≤
      4*(262144*(10*(a : ℚ)))+ ((q-min q 5020 : ℕ) : ℚ)*↑(q-min q 5020 : ℕ)*(2*a) := by exact_mod_cast hh
  have lower : ((q-min q 5020 : ℕ) : ℚ)*↑(q-min q 5020 : ℕ) ≤ ((q:ℚ)-5020)^2 := by
    rcases le_total q 5020 with h|h
    · rw [min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
      exact sq_nonneg _
    · rw [min_eq_right h,Nat.cast_sub h,pow_two]
      norm_num
  have lm := mul_le_mul_of_nonneg_right lower (by positivity : (0:ℚ) ≤ 2*a)
  push_cast at he
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℚ) by positivity)).mp
  linarith only [ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) a) (sq_nonneg ((q : ℚ)-5020))]
end Weights
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Quoin71 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem Weights.contradiction_quoin71 (W : Weights c j w P 262144) (h : Codes c S A)
    (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (htot : 261120*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 1000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 136280 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 136280, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_quoin71 hp ha'
  apply Quoin71.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := Lough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  have hq : e ≤ 262144 := by have := (card_le_card ht).trans_eq h.size; omega
  let t (y : «Z») := e - (T \ A y).card
  have hd : 0 ≤ D.expect (fun y => (t y : ℚ)) :=
    sum_nonneg fun i hi => mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
  exact fit_quoin71 ha hm hn hq htot hd (W.expect_cut_quoin71 hp ha' hg' hc' t
    (fun y _ => (Nat.sub_le _ _).trans hq) ho)
end Koala73.Geometry
end
end

/- QuoinScreen71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem pair_bound71 (hg : Packet r g t a) (hd : a ≤ 136280)
    {y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : y ≠ z) :
    (marks r (g z) ∩ marks r (g y)).card ≤ 136280 := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71 (hg : Packet r g t a) (hd : a ≤ 136280) :
    ∃ y : K, ∀ z ∈ t, z ≠ y → (marks r (g z)).card ≤ 199212 := by
  by_cases h : ∃ y ∈ t, 199212 < (marks r (g y)).card
  · obtain ⟨y,hy,hμ⟩ := h
    refine ⟨y,fun z hz hne => ?_⟩
    have hp := pair_bound71 hg hd hy hz hne
    have hs := card_le_univ (marks r (g y) ∪ marks r (g z))
    rw [IRSProfile.card_index] at hs
    have ht := card_union_add_card_inter (marks r (g y)) (marks r (g z))
    omega
  push Not at h
  exact ⟨0,fun z hz _ => h z hz⟩
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
abbrev Slots71 := Option (Fin (136280+1))
def width71 (m n : ℕ) : Slots71 → ℕ
  | none => n
  | some l => m + l.val*n
def slot71 (l : ℕ) : Slots71 := some ⟨min l 136280,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem price_slot71 (m n : ℕ) (l : ℕ) : width71 m n (slot71 l) ≤ m + l*n := by
  simp only [slot71,width71]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
end Koala73.Slices.Orbit.QuoinScreen71
end
end

/- HalyardPack71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Halyard71
open MvPolynomial Finset Filter
open scoped Classical
abbrev J := Fin 4
abbrev Vec := J →₀ ℕ
variable {n a b c d : ℕ}
def vec (a b c d : ℕ) : Vec := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
end Koala73.Geometry.Halyard71
end
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Halyard71
open MvPolynomial Finset
open scoped Classical
variable {a b c d n : ℕ}
theorem portion (h : b+2*c+3*d ≤ 6*(n+1)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6 ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*n := by
  by_cases h₀ : b+2*c+3*d ≤ 6
  · exact ⟨b,c,d,by omega⟩
  by_cases h₁ : 2 ≤ d
  · exact ⟨0,0,2,by omega⟩
  by_cases h₂ : 3 ≤ c
  · exact ⟨0,3,0,by omega⟩
  by_cases h₃ : 6 ≤ b
  · exact ⟨6,0,0,by omega⟩
  by_cases h₄ : 1 ≤ d ∧ 3 ≤ b
  · exact ⟨3,0,1,by omega⟩
  by_cases h₅ : 2 ≤ c ∧ 2 ≤ b
  · exact ⟨2,2,0,by omega⟩
  by_cases h₆ : 1 ≤ c ∧ 4 ≤ b
  · exact ⟨4,1,0,by omega⟩
  exact ⟨0,0,1,by omega⟩
end Koala73.Geometry.Halyard71
end
end

/- GoalRestrict71 -/
section
namespace GoalPacket71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K}
  {F : Decoders} {a : ℕ} {w : K}
theorem restrict {n : ℕ} (h : Chord r g t B V F a w)
    (hn : 132973481616967378 ≤ n) (ht : n ≤ t.card) :
    ∃ s ⊆ t, n = s.card ∧ Chord r g s B V F a w := by
  have hu : n - 1 ≤ (t.erase w).card := by
    rw [Finset.card_erase_of_mem h.anchor]
    omega
  obtain ⟨u, hus, he⟩ := Finset.exists_subset_card_eq hu
  have hw : w ∉ u := fun m => (Finset.mem_erase.mp (hus m)).1 rfl
  have hsub : insert w u ⊆ t :=
    Finset.insert_subset h.anchor (Finset.Subset.trans hus (Finset.erase_subset w t))
  have heq : n = (insert w u).card := by
    rw [Finset.card_insert_of_notMem hw, he]
    omega
  refine ⟨_, hsub, heq, ?_⟩
  exact {
    inj := fun _ hx _ hy => h.inj (hsub hx) (hsub hy)
    degree := fun z hz => h.degree z (hsub hz)
    mass := fun z hz => h.mass z (hsub hz)
    large := heq ▸ hn
    prime := h.prime
    fixed := fun z hz => h.fixed z (hsub hz)
    anchor := Finset.mem_insert_self _ _
    zero := h.zero
    nonzero := h.nonzero
    sites := h.sites
    sep := h.sep
    width := h.width
    cap := h.cap
    price := h.price
    slope := h.slope
    affine := h.affine
    safe := fun z hz => h.safe z (hsub hz)
    height := fun z hz => h.height z (hsub hz)
    clean := fun z hz => h.clean z (hsub hz)
    apart := fun z hz y hy => h.apart z (hsub hz) y (hsub hy)
    residue := fun z hz => h.residue z (hsub hz)
  }
theorem exclude_large {l u : ℕ} (proof : Exclude l u)
    (h : Chord r g t B V F a w) (ht : 186150617816332670 ≤ t.card)
    (mass : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (lo : a + l ≤ B.natDegree) (hi : B.natDegree ≤ a + u) : False := by
  obtain ⟨s, hs, eq, small⟩ := restrict h (by decide) ht
  exact proof small eq (fun z hz => mass z (hs hz)) lo hi
end GoalPacket71
end
