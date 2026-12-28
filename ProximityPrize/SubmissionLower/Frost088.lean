import ProximityPrize.SubmissionLower.Frost084
import ProximityPrize.SubmissionLower.Arc005
import ProximityPrize.SubmissionLower.Sky022

set_option linter.all false
set_option Elab.async false

section UnitFrost088
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewTransverse71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
variable {D : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
  {n p : ℕ}
theorem coeff_mono (hi : I ≤ P) (hd : dim I ≤ d) :
    coeff B P d ≤ coeff B I d := by
  have h : B.pull I ≤ B.pull P := Ideal.comap_mono hi
  have h₁ := (B.dimension I).trans_le hd
  exact Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
    ((natDegree_affineHilbertPolynomial_le_of_le h).trans h₁) h₁
      (eventually_eval_affineHilbertPolynomial_le_of_le h)
theorem Still.coefficient (hp : P.IsPrime) (hg : g ∈ P) (ht : D g ∉ P)
    (hc : ∀ i : ℕ, i < n → (i+1:MvPolynomial σ E) ∉ P)
    (hd : dim I ≤ d) (h : I ≤ Still.ideal D P n) :
    n*coeff B P d ≤ coeff B I d := by
  induction n generalizing I with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact coeff_nonneg hd
  | succ n ih =>
    have h₁ : I ⊔ Ideal.span {g} ≤ P :=
      sup_le (fun f hf => Still.now (mem_ideal.mp (h hf))) ((Ideal.span_singleton_le_iff_mem _).mpr hg)
    have h₂ : I.colon {g} ≤ Still.ideal D P n := by
      intro f hf
      have hfg := Submodule.mem_colon_singleton.mp hf
      rw [smul_eq_mul] at hfg
      exact Still.cancel hp hg ht (fun i hi => hc i (by omega)) (mem_ideal.mp (h hfg))
    have h₃ := ih (fun i hi => hc i (by omega))
      ((natDegree_affineHilbertPolynomial_le_of_le (I:=I) (show I ≤ I.colon {g} from Ideal.le_colon)).trans hd) h₂
    have h₄ := coeff_mono (B:=B) h₁ ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hd)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add h₄ h₃).trans (coeff_step hd g)
omit [Finite σ] in
theorem excludes_cast [CharP E p] (hp : P.IsPrime) (hn : n < p) :
    ∀ i : ℕ, i < n → (i+1:MvPolynomial σ E) ∉ P := by
  intro i hi ht
  have hc : (↑(i+1:ℕ) : E) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff E p _).mp h)
  have he := Ideal.mul_mem_left P (C ((↑(i+1:ℕ) : E)⁻¹)) ht
  rw [←Nat.cast_add_one,←map_natCast (MvPolynomial.C (σ:=σ) (R:=E)),←map_mul,
    inv_mul_cancel₀ hc,map_one] at he
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr he)
theorem Tangent.of_budget [CharP E p] (hp : P.IsPrime)
    (hn : n < p) (hd : dim I ≤ d) (h : I ≤ Still.ideal D P n)
    (hc : coeff B I d < n*coeff B P d) : Tangent D P := by
  intro g hg
  by_contra ht
  exact hc.not_ge (Still.coefficient hp hg ht (excludes_cast hp hn) hd h)
end Dew71
end
end

/- AtlasDewPreserve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Tangent
section
variable {R : Type} [CommRing R] {δ : Derivation ℤ R R} {I J : Ideal R}
theorem multiply (h : Tangent δ I) (h' : Tangent δ J) : Tangent δ (I*J) := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
    exact (I*J).add_mem (Ideal.mul_mem_mul ha (h' _ hb)) (Ideal.mul_mem_mul (h _ ha) hb)
  rw [map_add]
  exact (I*J).add_mem ha hb
theorem power (h : Tangent δ I) (n : ℕ) : Tangent δ (I^n) := by
  induction n with
  | zero => intro _ _;simp
  | succ n ih => rw [pow_succ];exact ih.multiply h
theorem principal {Q : R} (h : δ Q ∈ Ideal.span {Q}) : Tangent δ (Ideal.span {Q}) := by
  intro f hf
  obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q))
    (Ideal.mul_mem_left _ _ h)
theorem inside (h : Tangent δ I) (hI : I ≤ J) {f : R} (hf : f ∈ I) (n : ℕ) :
    Still δ J n f := fun i hi => hI (h.still hf n i hi)
end
theorem thickened {σ : Type} [Fintype σ] {d : Derivation ℤ E E}
    {x : σ → E} {V : σ → MvPolynomial σ E} {A : MvPolynomial σ E}
    (hv : ∀ i, eval x (V i) = eval x A * d (x i)) (n : ℕ) :
    Tangent (dr d A V) (thick x n) := by
  rw [thick_eq_pow]
  apply Tangent.power
  intro Q hQ
  rw [thick_one,aeval_eq_eval] at hQ ⊢
  rw [dr_eval _ _ _ _ hv,hQ,map_zero,mul_zero]
end Tangent
end Dew71
end
end

/- AtlasDewDriven71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord}  {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}
variable {M : Motion E Coord} {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}
def Motion.differential (M : Motion E Coord) (d : Derivation ℤ E E) := dr d M.D M.v
theorem Motion.Small.growth {W : Coord → ℕ} {k : ℕ} (h : M.Small W s)
    (hQ : WeightCap W (k*s) Q) :
    WeightCap W ((k+1)*s) (M.differential d Q) := by
  rw [Nat.succ_mul]
  exact dr_cap _ _ _ h.denom h.velocity hQ
theorem freeze_full (x : Coord → E) : freeze 2 x = x := by
  funext k
  rw [freeze,ite_eq_left (by omega)]
def scalarMotion (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :=
  Implicit.motion d (after 2) Q 2 0
theorem scalar_fixed (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :
    (scalarMotion d Q).differential d Q = 0 := by
  have h := Implicit.delta_Q d (after 2) Q 2
  rw [Implicit.delta,dr_apply] at h
  unfold scalarMotion Motion.differential
  rw [dr_apply]
  simp only [Implicit.motion,mul_assoc]
  rw [←mul_sum,←mul_add,h,mul_zero]
theorem Aligned.full_regular (ha : Aligned d x 2)
    (hQ : eval x Q = 0) (hA : eval x (pderiv 2 Q) ≠ 0) :
    (scalarMotion d Q).Regular d x :=
  by simpa only [freeze_full,scalarMotion] using ha.regular (fun _ _ => by omega) hQ hA
end Dew71
end
end

/- AtlasDewCheck71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord}  {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}
variable {M : Motion E Coord} {c : ℚ}
def Motion.check (M : Motion E Coord) (d : Derivation ℤ E E)
    {f : Family} (basis : f.Basis) (ι : K →+* E) (u : E) (n y : ℕ) :=
  (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
    (y+basis.d) (y-basis.d)).det
theorem Motion.Small.check {W : Coord → ℕ} (h : M.Small W s) (d : Derivation ℤ E E)
    (basis : f.Basis) (ι : K →+* E) (u : E) {y : ℕ}
    (hy : basis.d ≤ y) (hn : 2*y ≤ n) :
    WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.check d basis ι u n y) := by
  have hh := (basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
    (fun _ _ => h.flow d _)).square hy hn
  have he : y*y + 2*y - basis.d*basis.d = y*y - basis.d*basis.d + 2*y := by
    have := Nat.mul_le_mul hy hy
    omega
  rw [he,add_mul]
  exact hh
theorem JetData.check (h : JetData f ι u d j T i n)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (h₀ : M.value = 0)
    (basis : f.Basis) {y δ : ℕ} (hδ : f.gap=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    ∀ z ∈ T, M.check d basis ι u n y ∈ thick (j z) (y-δ) := by
  intro z hz
  have hc : ∀ a ∈ T, j a M.value = (translate ι u (f.g a)).coeff 0 :=
    by rw [h₀];exact h.init
  have hh := M.sample_stream hm hc h.constant h.unit h.char z hz
  exact (basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
end Dew71
end
end

/- AtlasDewOrbit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a b k x : ℕ} {u : E} {ι : K →+* E}
structure Orbit (φ : MvPolynomial (Fin 3) E →+* F) (M : Motion E (Fin 3))
    (d : Derivation ℤ E E) (δ : Derivation ℤ F F) : Prop where
  coeff : ∀ P, φ (M.differential d P) = φ M.D * δ (φ P)
  denom : φ M.D ≠ 0
  rate : φ M.R = δ (φ M.D)
namespace Orbit
theorem exists_orbit (h : Fractions φ) (ht : Tangent (M.differential d) (RingHom.ker φ))
    (hu : φ M.D ≠ 0) (hr : φ (M.differential d M.D) = φ M.D * φ M.R) :
    ∃ δ, Orbit φ M d δ := by
  obtain ⟨D,hD⟩ := h.extend ht
  let δ : Derivation ℤ F F := (φ M.D)⁻¹ • D
  have he (P : MvPolynomial (Fin 3) E) : φ (M.differential d P) = φ M.D * δ (φ P) := by
    change _ = φ M.D * ((φ M.D)⁻¹ * D (φ P))
    rw [←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
  exact ⟨δ,he,hu,mul_left_cancel₀ hu (hr.symm.trans (he _))⟩
theorem base (h : Orbit φ M d δ) (c : E) :
    δ (φ (C c)) = φ (C (d c)) := by
  apply mul_left_cancel₀ h.denom
  rw [←h.coeff,Motion.differential,dr_C,map_mul]
theorem recurrence_aux (δ : Derivation ℤ F F) (a z y : F) (i : ℕ)
    (ha : a ≠ 0)
    (h : a^(i+1)*y = (i+1:F)⁻¹ * (a*δ (a^i*z) - (i:F)*(δ a*(a^i*z))))
    (hi : (i+1:F) ≠ 0) :
    δ z = (i+1:F)*y := by
  have h₀ := advance δ a z (δ z/(i+1:F)) i hi (by rw [mul_div_cancel₀ _ hi])
  rw [mul_assoc (i:F)] at h₀
  have he := mul_left_cancel₀ (pow_ne_zero (i+1) ha) (h.trans h₀)
  rw [he,mul_div_cancel₀ _ hi]
theorem horizontal (h : Orbit φ M d δ) (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) :
    Horizontal δ (n-1) (unwind φ M.D (M.flow d) n) := by
  rw [Horizontal.recurrence]
  intro i hi
  have hi' : i+1 < n := by omega
  have hi₀ : (i+1:F) ≠ 0 := by
    have he := (map_ne_zero_iff (φ.comp MvPolynomial.C)
      (RingHom.injective _)).mpr (hc i hi')
    simpa using he
  apply recurrence_aux _ (φ M.D) _ _ _ h.denom _ hi₀
  have hh := unwind_coeff h.denom (M.flow d) _ hi'
  rw [Motion.flow,Motion.step,←Motion.differential,map_mul,map_sub,map_mul,map_mul,h.coeff,
    h.rate,unwind_coeff h.denom _ i (by omega : i<n)] at hh
  have he : φ (C (i+1:E)⁻¹) = (i+1:F)⁻¹ := by
    change (φ.comp C) _ = _
    rw [map_inv₀,map_add,map_natCast,map_one]
  rw [he] at hh
  simpa only [map_natCast,map_add,map_one] using hh.symm
end Orbit
end Dew71
end
end

/- AtlasDewContinuation71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}
theorem continuation
    (hc : ∀ i < n, (i+1:E) ≠ 0)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W)
    (h₁ : Horizontal d n V) (h₂ : Horizontal d n W)
    (hx : k < x) (hn : 2*x ≤ n+1)
    (hs : (square V W (x+k) (x-k)).det = 0) :
    ∃ y, k ≤ y ∧ y < x ∧ ∃ q : Primitive V W k y (n+1),
      sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  obtain ⟨A,B,ha⟩ := approx_of_singular hx hs
  obtain ⟨y,hy,hxy,⟨p⟩⟩ := square_primitive ha hv hw
  have hd : 2*y+1 ≤ n := by omega
  obtain ⟨q,hA,hB⟩ := p.normalized hv (h₁.mono hd) (h₂.mono hd)
  have H := (h₁.mul (Horizontal.of_zero hA)).add (h₂.mul (Horizontal.of_zero hB))
  have hcontact := H.extend_order (X_pow_dvd_iff.mp q.contact 0 (by omega)) hc
  exact ⟨y,hy,hxy,⟨q.A,q.B,q.nonzeroA,q.nonzeroB,q.gcd,
    q.capA,q.capB,q.full,hcontact⟩,hA,hB⟩
theorem continue_n (hn : 2*x ≤ n) (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W)
    (h₁ : Horizontal d (n-1) V) (h₂ : Horizontal d (n-1) W)
    (hx : k < x) (hs : (square V W (x+k) (x-k)).det = 0) :
    ∃ y, k ≤ y ∧ y < x ∧ ∃ q : Primitive V W k y n,
      sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  have hh := continuation (n:=n-1) (fun i hi => hc i (by omega)) hv hw h₁ h₂ hx (by omega) hs
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
end Dew71
end
end

/- AtlasDewPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a b k x : ℕ} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
def baseMap (φ : MvPolynomial (Fin 3) E →+* F) : E →+* F :=
  φ.comp MvPolynomial.C
def row (φ : MvPolynomial (Fin 3) E →+* F) (ι : K →+* E) (u : E)
    (G : Polynomial F) (P Q : Polynomial K) :=
  (translate ι u P).map (baseMap φ) - (translate ι u Q).map (baseMap φ)*G
abbrev ProjectivePair (φ : MvPolynomial (Fin 3) E →+* F) (b : f.Basis)
    (ι : K →+* E) (u : E) (G : Polynomial F) (x n : ℕ) :=
  Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable (h : Orbit φ M d δ)
include h
theorem translate_fixed (hc : ∀ a, d (ι a) = 0) (hu : d u = 1) (P : Polynomial K) :
    sweep δ ((translate ι u P).map (baseMap φ)) = 0 := by
  have hρ (a : E) : δ (baseMap φ a) = baseMap φ (d a) := h.base a
  ext i
  rw [sweep_coeff,coeff_map,coeff_map,hρ,translated_derivative hc hu,
    map_mul,map_add,map_natCast,map_one,sub_self,coeff_zero]
theorem horizontal_row (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0) (P Q : Polynomial K) :
    Horizontal δ (n-1) (row φ ι u (unwind φ M.D (M.flow d) n) P Q) :=
  (Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu P)).sub
    ((Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu Q)).mul (h.horizontal hchar))
theorem pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : ProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv
end Orbit
end Dew71
end
end

/- AtlasDewRecon71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord}  {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}
variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}
theorem scalar_rate (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :
    (scalarMotion d Q).differential d (scalarMotion d Q).D =
      (scalarMotion d Q).D * (scalarMotion d Q).R := by
  have he (P : MvPolynomial Coord E) :
      (scalarMotion d Q).differential d P =
        pderiv 2 Q * (Implicit.delta d (after 2) Q 2 P) := by
    unfold scalarMotion Motion.differential Implicit.delta
    rw [dr_apply,dr_apply]
    simp only [Implicit.motion,mul_add,mul_sum,mul_assoc]
  rw [he]
  simp only [scalarMotion,Implicit.motion,Derivation.leibniz,smul_eq_mul]
  ring
structure Reconstruction (φ : MvPolynomial Coord E →+* F) (basis : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (n x : ℕ) where
  deriv : Derivation ℤ F F
  orbit : Orbit φ M d deriv
  moving : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a
  clear : Fractions φ
  size : ℕ
  lower : basis.d ≤ size
  upper : size < x
  pair : ProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
  left : sweep deriv pair.A = 0
  right : sweep deriv pair.B = 0
end Dew71
end
namespace Dew71
structure Rate where
  x : ℕ
def Rate.wt (r : Rate) (d : ℕ) := r.x*r.x + 2*r.x - d*d
structure Rate.Valid (r : Rate) (d : ℕ) : Prop where
  degree : d ≤ 21001
  upper : r.x ≤ 42002
  charges : (r.x+d+2)*1000000 + r.wt d ≤ 65000000000
end Dew71
end

/- AtlasDewBack71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
def back (ρ : E →+* F) (u : E) (z : F) (A : Polynomial F) :=
  C z * taylor (-(ρ u)) A
theorem back_eval (u y : E) (z : F) :
    eval (ρ y) (back ρ u z A) = z * eval (ρ (y-u)) A := by
  rw [back,eval_mul,eval_C,taylor_eval,map_sub,sub_eq_add_neg]
theorem back_degree (ρ : E →+* F) (u : E) {z : F} (hz : z ≠ 0) (A : Polynomial F) :
    (back ρ u z A).natDegree = A.natDegree := by
  rw [back,natDegree_C_mul hz,natDegree_taylor]
theorem back_fixed {δ : Derivation ℤ F F} {u : E}
    (hu : δ (ρ u) = 1) (hA : sweep δ A = 0) {z : F} (hz : δ z = 0) :
    coeffDer δ (back ρ u z A) = 0 := by
  rw [back,Derivation.leibniz,sweep_back hu hA,coeffDer_C,hz,map_zero,smul_zero,smul_zero,zero_add]
theorem back_unit (ρ : E →+* F) (u : E) (hA : A ≠ 0) :
    (back ρ u A.leadingCoeff⁻¹ A).coeff A.natDegree = 1 := by
  rw [back,coeff_C_mul,coeff_taylor_natDegree,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA)]
theorem back_scale_fixed {δ : Derivation ℤ F F} {v : F}
    (hv : δ v = 1) (hA : sweep δ A = 0) : δ A.leadingCoeff⁻¹ = 0 := by
  have h := congrArg (fun p : Polynomial F => p.coeff A.natDegree) (sweep_back hv hA)
  rw [coeffDer_coeff,coeff_taylor_natDegree,coeff_zero] at h
  rw [Derivation.leibniz_inv,h]
  simp
theorem Common.back [Infinite E] (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (u : E) {z : F} (hz : z ≠ 0) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (tariff d x k (x+d)*c+m*s)
        (v * ∏ i,(if y i then Dew71.back ρ u z A else Dew71.back ρ u z B).coeff (l i)) := by
  let g := ((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
      (pow_ne_zero _ H.unit)) H.ne
  refine ⟨g * (z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l => ?_⟩
  refine Fits.prod_coeff H.coeff
    (fun i => if y i then Dew71.back ρ u z A else Dew71.back ρ u z B) _ ?_ l
  intro p hp
  have he (i : Fin k) :
      eval (ρ (p i)) (if y i then Dew71.back ρ u z A else Dew71.back ρ u z B) =
      z * eval (ρ (p i-u)) (if y i then A else B) := by
    cases hy : y i <;> exact back_eval _ _ _
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
    inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
  exact H.evals h hD ha hb hm hd hn (fun i => p i-u)
    (fun _ _ h => hp (sub_left_inj.mp h)) y
end Dew71
end
end

/- AtlasDewBlockBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
theorem Rate.Valid.block (h : r.Valid a) (hk : k = 1000000)
    (hd : a ≤ x) (hx : x < r.x) (s : ℕ) :
    tariff a x k (x+a)*s+(2*x+k)*s ≤ k*(65000*s) := by
  rw [←add_mul,←mul_assoc]
  apply Nat.mul_le_mul_right
  have hh := h.charges
  have h1 := Nat.mul_le_mul hd hd
  have h2 := Nat.mul_le_mul hx.le hx.le
  unfold Rate.wt at hh
  unfold tariff
  rw [←hk] at hh
  have he : k*65000 = 65000000000 := by rw [hk]
  rw [he]
  have h3 := Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
  rw [mul_comm k (x+a)]
  rw [show r.x+a+2 = (r.x+a)+2 from rfl,add_mul] at hh
  omega
namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)
def A := back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B := back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center (hu : d u = 1) : h.deriv (baseMap φ u) = 1 := by
  have he : h.deriv (baseMap φ u) = baseMap φ (d u) := h.orbit.base _
  rw [he,hu,map_one]
include h in
theorem fixed (hu : d u = 1) : coeffDer h.deriv h.A = 0 ∧ coeffDer h.deriv h.B = 0 :=
  let hf := back_scale_fixed (h.center hu) h.left
  ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩
include h in
theorem normalized : h.A.coeff h.pair.A.natDegree = 1 :=
  back_unit _ _ h.pair.nonzeroA
theorem block_aux [Infinite E] (g : Reconstruction φ b ι u M d n r.x)
    (hr : r.Valid b.d) (hk : k = 1000000)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 2*r.x+k ≤ n) (hs : M.Small w s) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (k*(65000*s)) (v * ∏ i,(if y i then g.A else g.B).coeff (l i)) := by
  have hd := g.lower
  have hx := g.upper
  have hk' : 0 < k := by omega
  have hm : 2*g.size+k ≤ n := by omega
  let e : (Fin (2*g.size+k) ⊕ Fin k) ≃ Col (g.size+b.d+k) (g.size-b.d+k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) g.orbit.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let H := Classical.choice (g.pair.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := H.back hc hs.denom rfl (by omega) rfl hd hm u
    (inv_ne_zero (leadingCoeff_ne_zero.mpr g.pair.nonzeroA))
  refine ⟨v,hv,fun y l => ?_⟩
  obtain ⟨p,hp,he'⟩ := he y l
  exact ⟨p,hp.mono (hr.block hk hd hx _),he'⟩
end Reconstruction
end Dew71
end
end

/- AtlasDewOrigin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}
theorem shifted_value (ρ : E →+* F) (ι : K →+* E) (u : E) (P : Polynomial K) :
    eval 0 ((translate ι u P).map ρ) = eval (ρ u) (P.map (ρ.comp ι)) := by
  rw [translate,map_taylor,taylor_eval,zero_add,Polynomial.map_map]
theorem back_value (ρ : E →+* F) (u : E) (z : F) (P : Polynomial F) :
    eval (ρ u) (back ρ u z P) = z*eval 0 P := by
  rw [back_eval,sub_self,map_zero]
theorem back_coprime (h : IsCoprime P Q) (ρ : E →+* F) (u : E) (hz : z ≠ 0) :
    IsCoprime (back ρ u z P) (back ρ u z Q) := by
  obtain ⟨x,y,he⟩ := h.map (taylorAlgHom (-(ρ u))).toRingHom
  change x*taylor _ P + y*taylor _ Q = 1 at he
  refine ⟨C z⁻¹*x,C z⁻¹*y,?_⟩
  rw [back,back,mul_mul_mul_comm,mul_mul_mul_comm (C z⁻¹) y,
    ←map_mul,inv_mul_cancel₀ hz,map_one,one_mul,one_mul,he]
theorem back_ne (ρ : E →+* F) (u : E) (hz : z ≠ 0) (hp : P ≠ 0) :
    back ρ u z P ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hz)
    ((map_ne_zero_iff (taylorAlgHom (-(ρ u))) (taylorEquiv (-(ρ u))).injective).mpr hp)
theorem mix_unit (b : f.Basis) (h : IsCoprime A B)
    (hf : ∀ i, χ (P1.node i) ≠ v)
    (hv : eval v (b.mixP χ A B) = z*eval v (b.mixQ χ A B)) :
    eval v (b.mixQ χ A B) ≠ 0 := by
  have hh : eval v (b.P.map χ) * eval v (b.S.map χ) -
      eval v (b.Q.map χ) * eval v (b.R.map χ) ≠ 0 := by
    rw [←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
      ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by
      rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (hf i).symm
  intro hq
  rw [hq,mul_zero] at hv
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
  have ha : eval v A = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.S.map χ) * hv - eval v (b.R.map χ) * hq
  have hb : eval v B = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.P.map χ) * hq - eval v (b.Q.map χ) * hv
  obtain ⟨x,y,he⟩ := h
  have he' := congrArg (eval v) he
  rw [eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
  exact zero_ne_one he'
end Dew71
end
end

/- AtlasDewOriginValue71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}
namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)
def num := b.mixP ((baseMap φ).comp ι) h.A h.B
def den := b.mixQ ((baseMap φ).comp ι) h.A h.B
theorem normalizer : h.pair.A.leadingCoeff⁻¹ ≠ 0 :=
  inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.nonzeroA)
theorem coprime : IsCoprime h.A h.B :=
  back_coprime h.pair.gcd _ _ h.normalizer
theorem neA : h.A ≠ 0 := back_ne _ _ h.normalizer h.pair.nonzeroA
theorem neB : h.B ≠ 0 := back_ne _ _ h.normalizer h.pair.nonzeroB
theorem value (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.num = φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den := by
  have hh := b.source_generic ι u hf (φ:=φ)
    (ρ:=baseMap φ) (G:=M.flow d) (fun _ => rfl) h.orbit.denom
    (by rw [Motion.flow];exact h.moving) hn
  obtain ⟨G,hG⟩ := h.pair.contact
  have hc := congrArg (eval (0:F)) hG
  unfold row at hc
  rw [eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
    hh.left,hh.right] at hc
  change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ))) * eval 0 h.pair.A +
    (eval 0 ((translate ι u b.R).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ))) * eval 0 h.pair.B = 0 at hc
  simp only [shifted_value] at hc
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
  linear_combination h.pair.A.leadingCoeff⁻¹ * hc
theorem unit (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.den ≠ 0 := by
  apply mix_unit _ h.coprime _ (h.value hf hn)
  intro i he
  apply hf i
  exact sub_eq_zero.mpr ((baseMap φ).injective he)
theorem constMap (hc : ∀ a,d (ι a) = 0) :
    ∀ a,h.deriv (((baseMap φ).comp ι) a) = 0 := by
  intro a
  have he : h.deriv (baseMap φ (ι a)) = baseMap φ (d (ι a)) := h.orbit.base _
  rw [RingHom.comp_apply,he,hc,map_zero]
theorem constants (hc : ∀ a,d (ι a) = 0) (hu : d u = 1) :
    coeffDer h.deriv h.num = 0 ∧ coeffDer h.deriv h.den = 0 := by
  obtain ⟨ha,hb⟩ := h.fixed hu
  constructor <;> simp only [num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
    coeffDer_map _ (h.constMap hc),smul_zero,zero_add]
end Reconstruction
end Dew71
end
end

/- AtlasDewPhysical71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}
structure Physical (δ : Derivation ℤ F F) (v z : F) (P Q : Polynomial F) : Prop where
  deriv : δ v = 1
  left : coeffDer δ P = 0
  right : coeffDer δ Q = 0
  live : eval v Q ≠ 0
  value : eval v P = z * eval v Q
  num : P.natDegree ≤ 242912
  den : Q.natDegree ≤ 106531
namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)
theorem pair_deg :
    h.A.natDegree = h.pair.A.natDegree ∧ h.B.natDegree = h.pair.B.natDegree :=
  ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩
theorem fit (hx : x ≤ 2*f.gap) : Fit (94544+2*f.gap) (178344+f.gap+2*f.gap) h.num h.den := by
  let g := b.lift ((baseMap φ).comp ι)
  apply g.fitL.combine g.fitR h.A h.B
  · change b.a + h.A.natDegree ≤ _
    rw [h.pair_deg.1]
    have := b.leftSize
    have := h.pair.capA
    have := h.upper
    omega
  · change b.b + h.B.natDegree ≤ _
    rw [h.pair_deg.2]
    have := b.rightSize
    have := h.pair.capB
    have := h.upper
    omega
theorem physical (hc : ∀ a,d (ι a) = 0) (hu : d u = 1)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) (hx : x ≤ 2*f.gap) :
    Physical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den := by
  obtain ⟨ha,hb⟩ := h.constants hc hu
  have hq := h.unit hf hn
  have hz : h.den ≠ 0 := fun he => hq (by rw [he,eval_zero])
  have hh := (h.fit hx).den.resolve_left hz
  have := f.low
  have := f.high
  have hh' := (h.fit hx).num
  exact ⟨h.center hu,ha,hb,hq,h.value hf hn,by omega,by omega⟩
end Reconstruction
end Dew71
end
end

/- AtlasDewRawJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}
variable {i j : ℕ}
def rawJet (P Q : Polynomial F) : ℕ → Polynomial F
  | 0 => P
  | i+1 => Q * derivative (rawJet P Q i) - C (i+1:F) * derivative Q * rawJet P Q i
theorem const_derivative (h : coeffDer δ P = 0) :
    coeffDer δ (derivative P) = 0 := by
  ext i
  have h' : δ (P.coeff (i+1)) = 0 := by rw [←coeffDer_coeff,h,coeff_zero]
  rw [coeffDer_coeff,coeff_derivative,Derivation.leibniz,h']
  simp
theorem const_eval (hv : δ v = 1) (h : coeffDer δ P = 0) :
    δ (eval v P) = eval v (derivative P) := by
  have hh := congrArg (fun q : Polynomial F => q.coeff 0) (translate_sweep hv P)
  rw [sweep_coeff,taylor_coeff_zero,Nat.cast_zero,zero_add,one_mul,
    taylor_coeff_one,h] at hh
  simpa using sub_eq_zero.mp (show δ (eval v P) - eval v (derivative P) = 0 by simpa using hh)
theorem rawJet_fixed (hP : coeffDer δ P = 0) (hQ : coeffDer δ Q = 0) (i : ℕ) :
    coeffDer δ (rawJet P Q i) = 0 := by
  induction i with
  | zero => exact hP
  | succ i ih =>
    rw [rawJet,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
      hQ,const_derivative ih,ih,const_derivative hQ,coeffDer_C]
    simp
theorem rawJet_degree (hp : P.natDegree ≤ 242912) (hq : Q.natDegree ≤ 106531)
    (i : ℕ) : (rawJet P Q i).natDegree ≤ 136544 + (i+1)*106531 := by
  induction i with
  | zero => exact hp.trans (by decide)
  | succ i ih =>
    rw [rawJet,Nat.succ_mul]
    apply (natDegree_sub_le ..).trans
    have hd := natDegree_derivative_le (rawJet P Q i)
    have he := natDegree_derivative_le Q
    apply max_le
    · exact (natDegree_mul_le ..).trans (by omega)
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
        (by omega))
theorem rawJet_value (h : Physical δ v z P Q) (i : ℕ) :
    eval v (rawJet P Q i) = (δ^[i] z) * (eval v Q)^(i+1) := by
  induction i with
  | zero => rw [rawJet,pow_one,Function.iterate_zero_apply,h.value]
  | succ i ih =>
    have he := congrArg δ ih
    rw [const_eval h.deriv (rawJet_fixed h.left h.right i),Derivation.leibniz,
      Derivation.leibniz_pow,const_eval h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
      smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
    rw [rawJet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
    push_cast
    ring
end Dew71
end
end

/- AtlasDewFreshJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
def newJet (H : Type) [Field H] [Algebra (Polynomial F) H]
    (P Q : Polynomial F) (i : ℕ) :=
  algebraMap (Polynomial F) H (rawJet P Q i) / algebraMap (Polynomial F) H Q ^ (i+1)
theorem rawJet_map (ρ : F →+* H) (P Q : Polynomial F) (i : ℕ) :
    (rawJet P Q i).map ρ = rawJet (P.map ρ) (Q.map ρ) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rawJet,rawJet,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul,map_C,map_add,map_one,map_natCast,←derivative_map,←derivative_map,ih]
theorem fresh_eval (P : Polynomial F) :
    eval (κ Polynomial.X) (P.map (lifted H)) = κ P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,eval_add,hp,hq,map_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
      map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_pow]
    rfl
theorem Physical.new_live (h : Physical δ₀ v x P Q) : κ Q ≠ 0 :=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he =>
    h.live (by rw [he,eval_zero])
theorem Physical.fresh_trajectory (h : Physical δ₀ v x P Q) (hd : NaturalDeriv F δ) :
    Physical δ (κ Polynomial.X) (κ P / κ Q) (P.map (lifted H)) (Q.map (lifted H)) := by
  refine ⟨hd.var,coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _,
    ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
  · rw [fresh_eval]
    exact h.new_live
  · rw [fresh_eval,fresh_eval,div_mul_cancel₀ _ h.new_live]
theorem Physical.new_value (h : Physical δ₀ v x P Q) (hd : NaturalDeriv F δ) (i : ℕ) :
    newJet H P Q i = δ^[i] (κ P / κ Q) := by
  have hh := rawJet_value (h.fresh_trajectory hd) i
  rw [←rawJet_map,fresh_eval,fresh_eval] at hh
  exact (div_eq_iff (pow_ne_zero _ h.new_live)).mpr hh
theorem Physical.same_jet (h : Physical δ₀ v x P Q) (i : ℕ) :
    Same v (δ₀^[i] x) (newJet H P Q i) := by
  refine ⟨rawJet P Q i,Q^(i+1),?_,?_,?_⟩
  · rw [eval_pow]
    exact pow_ne_zero _ h.live
  · rw [eval_pow]
    exact rawJet_value h i
  · rw [newJet,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)]
end Dew71
end
end

/- AtlasDewClearing71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
variable {l t : ℕ}
def Cleared (δ₀ : Derivation ℤ F F) (v : F) (Q : Polynomial F) (n g : ℕ)
    (x : F) (a : H) :=
  ∃ R : Polynomial F, coeffDer δ₀ R = 0 ∧ R.natDegree ≤ g+n*106531 ∧
    eval v R = x*(eval v Q)^n ∧ κ R = a*(κ Q)^n
namespace Cleared
theorem mono (h : Cleared δ₀ v Q n i x a) (hi : i ≤ j) :
    Cleared δ₀ v Q n j x a := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  exact ⟨R,hR,by omega,hx,ha⟩
theorem one : Cleared δ₀ v Q 0 0 1 (1:H) := ⟨1,by simp,by simp,by simp,by simp⟩
theorem zero : Cleared δ₀ v Q n i 0 (0:H) := ⟨0,by simp,by simp,by simp,by simp⟩
theorem mul (h : Cleared δ₀ v Q n i x a) (g : Cleared δ₀ v Q m j y b) :
    Cleared δ₀ v Q (n+m) (i+j) (x*y) (a*b) := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  obtain ⟨S,hS,hs,hy,hb⟩ := g
  refine ⟨R*S,by rw [Derivation.leibniz,hR,hS,smul_zero,smul_zero,zero_add],
    (natDegree_mul_le ..).trans (by rw [add_mul];omega),?_,?_⟩
  · rw [eval_mul,hx,hy,pow_add,mul_mul_mul_comm]
  · rw [map_mul,ha,hb,pow_add,mul_mul_mul_comm]
theorem add (h : Cleared δ₀ v Q n i x a) (g : Cleared δ₀ v Q n i y b) :
    Cleared δ₀ v Q n i (x+y) (a+b) := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  obtain ⟨S,hS,hs,hy,hb⟩ := g
  refine ⟨R+S,by rw [map_add,hR,hS,zero_add],natDegree_add_le_of_degree_le hg hs,?_,?_⟩
  · rw [eval_add,hx,hy,add_mul]
  · rw [map_add,ha,hb,add_mul]
theorem pad (h : Cleared δ₀ v Q n i x a) (hn : n ≤ m)
    (hQ : coeffDer δ₀ Q = 0) (hd : Q.natDegree ≤ 106531) :
    Cleared δ₀ v Q m i x a := by
  have hu : Cleared δ₀ v Q 1 0 1 (1:H) := ⟨Q,hQ,by omega,by simp,by simp⟩
  induction hn with
  | refl => exact h
  | step _ ih => simpa using ih.mul hu
theorem pow (h : Cleared δ₀ v Q n i x a) (l : ℕ) :
    Cleared δ₀ v Q (l*n) (l*i) (x^l) (a^l) := by
  induction l with
  | zero => rw [zero_mul,zero_mul,pow_zero,pow_zero];exact one
  | succ l ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h
theorem prod {s : Finset σ} {X₀ : σ → F} {X₁ : σ → H} {r g : σ → ℕ}
    (h : ∀ i ∈ s,Cleared δ₀ v Q (r i) (g i) (X₀ i) (X₁ i)) :
    Cleared δ₀ v Q (∑ i ∈ s,r i) (∑ i ∈ s,g i) (∏ i ∈ s,X₀ i) (∏ i ∈ s,X₁ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (δ₀:=δ₀) (v:=v) (Q:=Q) (H:=H))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
theorem sum {s : Finset σ} {X₀ : σ → F} {X₁ : σ → H}
    (h : ∀ i ∈ s,Cleared δ₀ v Q n j (X₀ i) (X₁ i)) :
    Cleared δ₀ v Q n j (∑ i ∈ s,X₀ i) (∑ i ∈ s,X₁ i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
end Cleared
end Dew71
end
end

/- AtlasDewClearTerms71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
variable {r : σ → ℕ} {N g : ℕ}
theorem Physical.jet_cleared (h : Physical δ₀ v x P Q) (i : ℕ) :
    Cleared δ₀ v Q (i+1) 136544 (δ₀^[i] x) (newJet H P Q i) :=
  ⟨rawJet P Q i,rawJet_fixed h.left h.right _,rawJet_degree h.num h.den _,
    rawJet_value h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)).symm⟩
theorem Cleared.continue_value (h : Cleared δ₀ v Q N g x a)
    (hv : δ₀ v = 1) (hq : Q ≠ 0) (hn : ∀ i < g+N*106531,(i+1:F) ≠ 0)
    (hx : x = 0) : a = 0 := by
  obtain ⟨R,hR,hd,he,ha⟩ := h
  rw [hx,zero_mul] at he
  rw [const_zero hv hR (fun i hi => hn i (hi.trans_le hd)) he,map_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_right
    (pow_ne_zero _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hq))
theorem clear_product [Fintype σ]
    (hc : ∀ j,Cleared δ₀ v Q (r j+1) 136544
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j))) (a : σ →₀ ℕ) :
    Cleared δ₀ v Q (a.degree+Finsupp.weight r a) (136544*a.degree)
      (φ (∏ j,MvPolynomial.X j ^ a j)) (ψ (∏ j,MvPolynomial.X j ^ a j)) := by
  rw [map_prod,map_prod]
  simp_rw [map_pow]
  have h := Cleared.prod (s:=univ) (fun j _ => (hc j).pow (a j))
  have he : a.degree = ∑ j,a j := by
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
    simp
  rw [Finsupp.weight_eq_sum,he]
  simp only [mul_add,mul_one,sum_add_distrib,←sum_mul] at h
  rw [add_comm,mul_comm 136544]
  exact h
def Height (t g : ℕ) (R : MvPolynomial σ (Polynomial k)) :=
  ∀ a ∈ R.support, (R.coeff a).natDegree+t*a.degree ≤ g
def Sheet (r : σ → ℕ) (N g : ℕ) (R : MvPolynomial σ (Polynomial k)) :=
  Height 136544 g R ∧ ∀ a ∈ R.support, a.degree+Finsupp.weight r a ≤ N
theorem clear_terms [Fintype σ] {R : MvPolynomial σ (Polynomial k)}
    (hc : ∀ p : Polynomial k,Cleared δ₀ v Q 0 p.natDegree
      (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
    (hv : ∀ j,Cleared δ₀ v Q (r j+1) 136544
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
    (hQ : coeffDer δ₀ Q = 0) (hd : Q.natDegree ≤ 106531)
    (h : Sheet r N g R) :
    Cleared δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)) := by
  rw [MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
  refine Cleared.sum fun a ha => ?_
  rw [MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_mul,map_mul]
  have he := (hc (R.coeff a)).mul (clear_product hv a)
  rw [zero_add] at he
  exact (he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd
end Dew71
end
end

/- AtlasDewNewPoint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}
def newPoint (E H : Type) [Field E] [Field H] [Algebra (Polynomial F) H] [Algebra E H]
    (P Q : Polynomial F) : MvPolynomial Coord E →ₐ[E] H :=
  MvPolynomial.aeval (fun i : Coord => newJet H P Q i)
structure OldPoint (k : Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
    (φ : MvPolynomial Coord E →+* F) (δ₀ : Derivation ℤ F F) (P Q : Polynomial F) : Prop where
  old : Physical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
    (φ (MvPolynomial.X 0)) P Q
  scale : ∀ a : k, baseMap φ (lifted E a) = algebraMap k F a
  fixed : ∀ a : k, δ₀ (algebraMap k F a) = 0
  jets : ∀ i : Coord, φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0))
variable [Algebra E H] [Algebra k F]
variable (h : OldPoint k φ δ₀ P Q) (hf : Fresh k F E H)
theorem newPoint_var (P Q : Polynomial F) (i : Coord) :
    newPoint E H P Q (MvPolynomial.X i) = newJet H P Q i := by
  rw [newPoint,MvPolynomial.aeval_X]
include h hf in
theorem OldPoint.specialize :
    RingHom.ker (newPoint E H P Q).toRingHom ≤ RingHom.ker φ := by
  refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a => ?_) (fun i => ?_)
  · change Same _ _ (newPoint E H P Q (MvPolynomial.C a))
    rw [show newPoint E H P Q (MvPolynomial.C a) = algebraMap E H a from
      (newPoint E H P Q).commutes _]
    exact hf.same (baseMap φ) h.scale a
  · change Same _ _ (newPoint E H P Q (MvPolynomial.X i))
    rw [h.jets i,newPoint_var]
    exact h.old.same_jet i
include h hf in
theorem OldPoint.lift (R : MvPolynomial Coord (Polynomial k))
    (hR : Sheet Fin.val N g R) (hs : φ (MvPolynomial.map ν R) = 0)
    (hn : ∀ i < g+N*106531,(i+1:F) ≠ 0) :
    newPoint E H P Q (MvPolynomial.map ν R) = 0 := by
  have hq : Q ≠ 0 := fun hh => h.old.live (by rw [hh,eval_zero])
  refine Cleared.continue_value (clear_terms (φ:=φ)
    (ψ:=(newPoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
    h.old.deriv hq hn hs
  · intro p
    refine ⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
    · exact (natDegree_map_le ..).trans (by omega)
    · rw [pow_zero,mul_one,same_map (baseMap φ) h.scale]
      rfl
    · rw [pow_zero,mul_one,←hf]
      exact ((newPoint E H P Q).commutes _).symm
  · intro j
    change Cleared _ _ _ _ _ _ (newPoint E H P Q (MvPolynomial.X j))
    rw [h.jets j,newPoint_var]
    exact h.old.jet_cleared _
end Dew71
end
end

/- AtlasDewJetOrbit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}
variable {R : MvPolynomial Coord E}
theorem scalar_next (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (i : Coord) (hi : i < 2) :
    (scalarMotion d R).v i = (scalarMotion d R).D * MvPolynomial.X ⟨i.val+1,by omega⟩ := by
  simp only [scalarMotion,Implicit.motion,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
    dite_eq_left hi,mul_assoc]
theorem Orbit.lower (h : Orbit φ (scalarMotion d R) d δ₀) :
    ∀ i : Coord,φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0)) := by
  have he (i : Coord) (hi : i < 2) :
      φ (MvPolynomial.X ⟨i.val+1,by omega⟩) = δ₀ (φ (MvPolynomial.X i)) := by
    have hh := h.coeff (MvPolynomial.X i)
    rw [Motion.differential,dr_X,scalar_next _ _ i hi,map_mul] at hh
    exact mul_left_cancel₀ h.denom hh
  intro i
  fin_cases i
  · rfl
  · exact he 0 (by decide)
  · exact (he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
theorem last_velocity (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hv : ∀ i : Coord, i < 2 → ψ (M.v i) = ψ M.D * δ (ψ (MvPolynomial.X i)))
    (R : MvPolynomial Coord E) :
    ψ (M.differential d R) - ψ M.D*δ (ψ R) =
      (ψ (M.v 2) - ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R) := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [Motion.differential,dr_C,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
  | add p q hp hq =>
    simp only [map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    have hi : ψ (M.differential d (MvPolynomial.X i)) - ψ M.D*δ (ψ (MvPolynomial.X i)) =
        (ψ (M.v 2) - ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)) := by
      rw [Motion.differential,dr_X]
      by_cases he : i=2
      · subst i; rw [pderiv_X_self,map_one,mul_one]
      rw [pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    linear_combination ψ p * hi + ψ (MvPolynomial.X i) * hp
theorem orbit_last (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hv : ∀ i : Coord, i < 2 → ψ (M.v i) = ψ M.D * δ (ψ (MvPolynomial.X i)))
    (hq : ψ R = 0) (hp : ψ (pderiv 2 R) ≠ 0) (hM : M.differential d R = 0)
    (hD : ψ M.D ≠ 0) (hr : M.differential d M.D = M.D*M.R) : Orbit ψ M d δ := by
  have hh := last_velocity hd hv R
  rw [hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
  have he := (mul_eq_zero.mp hh.symm).resolve_right hp
  have h (p : MvPolynomial Coord E) := last_velocity hd hv p
  have ha (p : MvPolynomial Coord E) : ψ (M.differential d p) = ψ M.D * δ (ψ p) := by
    apply sub_eq_zero.mp
    rw [h,he,zero_mul]
  refine ⟨ha,hD,mul_left_cancel₀ hD ?_⟩
  rw [←ha,hr,map_mul]
end Dew71
end
end

/- AtlasDewNewOrbit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}
variable {R : MvPolynomial Coord E}
variable [Algebra k F] [Algebra E H]
theorem OldPoint.orbit (h : OldPoint k φ δ₀ P Q)
    (hf : Fresh k F E H) (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hR : newPoint E H P Q R = 0) (hs : φ (pderiv 2 R) ≠ 0) :
    Orbit (newPoint E H P Q).toRingHom (scalarMotion d R) d δ := by
  let g := newPoint E H P Q
  have hp : g (pderiv 2 R) ≠ 0 := fun h' => hs (h.specialize hf h')
  have hD : g (scalarMotion d R).D ≠ 0 := by
    change g (pderiv 2 R*pderiv 2 R) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hp
  refine orbit_last ?_ ?_ hR hp (scalar_fixed ..) hD (scalar_rate ..)
  · intro c
    change δ (g (C c)) = g (C (d c))
    have hc (a : E) : g (C a) = algebraMap E H a := g.commutes a
    rw [hc,hc,hf.deriv he hd]
  · intro i hi
    change g ((scalarMotion d R).v i) = g (scalarMotion d R).D*δ (g (MvPolynomial.X i))
    rw [scalar_next _ _ i hi,map_mul]
    congr 1
    unfold g
    rw [newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
    exact Function.iterate_succ_apply' _ _ _
theorem Reconstruction.old (h : Reconstruction φ b ι (ν Polynomial.X)
    (scalarMotion d R) d n s) (he : NaturalDeriv k d)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hc' : ∀ a,d (ι a) = 0) (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hn : 0 < n) (hs : s ≤ 2*f.gap) :
    OldPoint k φ h.deriv h.num h.den := by
  refine ⟨h.physical hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
  intro c
  have hd : h.deriv (baseMap φ (lifted E c)) =
      baseMap φ (d (lifted E c)) := h.orbit.base _
  rw [←hc,hd,he.constant,map_zero]
end Dew71
end
end
end UnitFrost088

section UnitFrost089
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewStaticPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
structure FixedPair (δ : Derivation ℤ H H) (b : f.Basis) (A B : Polynomial H) (y : ℕ) : Prop where
  neA : A ≠ 0
  neB : B ≠ 0
  coprime : IsCoprime A B
  capA : A.natDegree ≤ y+b.d
  capB : B.natDegree+b.d ≤ y
  full : A.natDegree = y+b.d ∨ B.natDegree+b.d = y
  left : coeffDer δ A = 0
  right : coeffDer δ B = 0
theorem Reconstruction.mapped_pair (h : Reconstruction φ b ι u M d n s)
    (hd : NaturalDeriv F δ) :
    FixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size := by
  let ρ : Polynomial F →+* Polynomial H := mapRingHom (lifted H)
  have ha : (h.A.map (lifted H)).natDegree = h.pair.A.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
  have hb : (h.B.map (lifted H)).natDegree = h.pair.B.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
  exact ⟨(Polynomial.map_ne_zero h.neA), (Polynomial.map_ne_zero h.neB),
    h.coprime.map ρ,ha.trans_le h.pair.capA,by rw [hb];exact h.pair.capB,
    by rw [ha,hb];exact h.pair.full,
    coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩
theorem FixedPair.candidate (h : FixedPair δ b A B y)
    (r : Orbit ψ M d δ)
    (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i,nodeAt ι u i ≠ 0)
    (hm : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a)
    (hn : 0 < n)
    (he : eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
      ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)) :
    ∃ p : ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B := by
  let T := taylorAlgHom (baseMap ψ u)
  have hd : δ (baseMap ψ u) = 1 := by
    have h' : δ (baseMap ψ u) = baseMap ψ (d u) := r.base _
    rw [h',hu,map_one]
  have hi : Function.Injective T := (taylorEquiv _).injective
  have hT (P : Polynomial H) : (T P).natDegree = P.natDegree := natDegree_taylor ..
  refine ⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
    h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
    by rw [hT];exact h.capB,by rw [hT,hT];exact h.full,?_⟩,rfl,rfl⟩
  have horizontal (P : Polynomial H) (hP : coeffDer δ P = 0) :
      Horizontal δ (n-1) (T P) := by
    apply Horizontal.of_zero
    change sweep δ (taylor _ P) = 0
    rw [translate_sweep hd,hP,map_zero]
  have hh := ((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
    ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
  have hl : ∀ i < n-1,(i+1:H) ≠ 0 := by
    intro i hi
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
  have h₀ := b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) r.denom (by rw [Motion.flow];exact hm) hn
  have hc' := hh.extend_order
  rw [Nat.sub_add_cancel hn] at hc'
  refine hc' ?_ hl
  unfold row
  rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
  have ht (P : Polynomial H) : eval 0 (T P) = eval (baseMap ψ u) P := by
    change eval _ (taylor _ _) = _
    rw [taylor_eval,zero_add]
  have hP : eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.P
  have hQ : eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.Q
  have hR : eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.R
  have hS : eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.S
  simp only [ht,Motion.flow,hP,hQ,hR,hS]
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
  linear_combination he
end Dew71
end
end

/- AtlasDewContinued71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
structure Continued (ψ : MvPolynomial Coord E →+* H) (b : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (A B : Polynomial H) (y n : ℕ) : Prop where
  denom : ψ M.D ≠ 0
  moving : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a
  fresh : ∀ i,nodeAt ι u i ≠ 0
  pair : ∃ p : ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B
theorem Continued.block [Infinite E] (g : Continued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(65000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end Dew71
end
end

/- AtlasDewContinueCheck71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
theorem Primitive.singular {V W : Polynomial H} (p : Primitive V W t y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    (square V W (s+t) (s-t)).det = 0 := by
  have hb := p.capB
  let v := Sum.elim (toFn (s+t) p.A) (toFn (s-t) p.B)
  have ha : leftPoly v = p.A :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (p.capA.trans_lt (Nat.add_lt_add_right hy _))
  have hh : rightPoly v = p.B :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega : p.B.natDegree < s-t)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
  · intro hv
    rw [hv] at ha
    exact p.nonzeroA (by simpa [leftPoly] using ha.symm)
  rw [square_kernel,ha,hh]
  exact dvd_trans (pow_dvd_pow _ (by omega)) p.contact
theorem Continued.singular (g : Continued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end Dew71
end
end

/- AtlasDewTransport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
theorem base_is (θ : MvPolynomial Coord E →ₐ[E] H) :
    baseMap θ.toRingHom = algebraMap E H := RingHom.ext fun x => θ.commutes x
theorem Fresh.const_map (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) :
    (algebraMap E H).comp ι = (lifted H).comp ((baseMap φ).comp ι) := by
  subst ι
  ext a
  change algebraMap E H (ν (C (κ₀ a))) = lifted H (baseMap φ (lifted E (κ₀ a)))
  rw [hc,h,map_C];rfl
theorem Fresh.mix (h : Fresh k F E H) (ρ : E →+* F)
    (hi : (algebraMap E H).comp ι = (lifted H).comp (ρ.comp ι))
    (R S : Polynomial K) (A B : Polynomial F) :
    eval (algebraMap E H (ν Polynomial.X))
      (R.map ((algebraMap E H).comp ι) * A.map (lifted H) +
       S.map ((algebraMap E H).comp ι) * B.map (lifted H)) =
      κ (R.map (ρ.comp ι)*A + S.map (ρ.comp ι)*B) := by
  rw [h,map_X,hi]
  conv_rhs => rw [←fresh_eval]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map]
theorem Reconstruction.fresh_value
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
    θ.toRingHom (MvPolynomial.X M.value) *
      eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) := by
  rw [base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
  exact (div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem Reconstruction.continued
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0) (hn : 0 < n)
    (hchar : ∀ i,i+1 < n → (i+1:E) ≠ 0)
    (hor : Orbit θ.toRingHom M d δ)
    (hker : RingHom.ker θ.toRingHom ≤ RingHom.ker φ)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n := by
  have hm (a : E) : θ.toRingHom (MvPolynomial.X M.value) ≠ baseMap θ.toRingHom a := by
    intro hh
    apply g.moving a
    have hr : MvPolynomial.X M.value-MvPolynomial.C a ∈ RingHom.ker θ.toRingHom := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr hh
    have hh' := RingHom.mem_ker.mp (hker hr)
    rw [map_sub] at hh'
    exact sub_eq_zero.mp hh'
  have hQ : κ g.den ≠ 0 :=
    (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hn (by rw [h',eval_zero])
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,he.constant]
  exact ⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
    (g.fresh_value h hc hi hQ hθ)⟩
end Dew71
end
end

/- AtlasDewStretch71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
include h in
theorem scalar (a : E) : lifted H (algebraMap E F a) = λ₀ (ν (C a)) := by
  rw [h,map_C]
  rfl
include h in
theorem span (s : Set F) :
    stretch L H (Submodule.span E s) = Submodule.span L (lifted H '' s) := by
  apply le_antisymm
  · rw [stretch,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ Submodule.span E s at hx
    change lifted H x ∈ Submodule.span L (lifted H '' s)
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y,hy,rfl⟩
    | zero => rw [map_zero];exact zero_mem _
    | add _ _ _ _ hu hv => rw [map_add];exact add_mem hu hv
    | smul r y _ hy =>
      rw [Algebra.smul_def,map_mul,h.scalar,←Algebra.smul_def]
      exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Set.image_mono (Submodule.subset_span (R:=E)))
include h in
theorem power (s : Set F) (n : ℕ) :
    stretch L H ((Submodule.span E s)^n) = (Submodule.span L (lifted H '' s))^n := by
  rw [Submodule.span_pow,Submodule.span_pow,h.span,Set.image_pow]
theorem basis [FiniteDimensional E V] :
    ∃ v : Fin (finrank E V) → F, LinearIndependent E v ∧
      Submodule.span E (Set.range v) = V := by
  let b := Module.finBasis E V
  refine ⟨V.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective),?_⟩
  rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
include h in
theorem rank [FiniteDimensional E V] :
    finrank L (stretch L H V) = finrank E V := by
  obtain ⟨v,hv,he⟩ := basis (V:=V)
  conv_lhs => rw [←he,h.span,←Set.range_comp,finrank_span_eq_card (h.independent hv),Fintype.card_fin]
include h in
theorem finite [FiniteDimensional E V] : FiniteDimensional L (stretch L H V) := by
  obtain ⟨v,hv,he⟩ := basis (V:=V)
  rw [←he,h.span]
  exact FiniteDimensional.span_of_finite L ((Set.finite_range v).image _)
end Fresh
end Dew71
end
end

/- AtlasDewFreshClear71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
include h in
theorem clear [Finite I] [FiniteDimensional E V] {v : I → H}
    (hv : ∀ i,v i ∈ stretch L H V) :
    ∃ d : L, d ≠ 0 ∧ ∃ p : I → Polynomial F,
      (∀ i l,(p i).coeff l ∈ V) ∧ (∀ i,κ (p i) = λ₀ d * v i) := by
  obtain ⟨w,hw,he⟩ := basis (V:=V)
  have h' (i : I) := (Submodule.mem_span_range_iff_exists_fun L).mp
    (show v i ∈ Submodule.span L (Set.range (lifted H ∘ w)) by
      rw [Set.range_comp,←h.span,he];exact hv i)
  choose c hc using h'
  obtain ⟨d,hd,p,hp⟩ := clear_scalar (E:=E) (Function.uncurry c)
  refine ⟨ν d,hd,fun i => ∑ j, (p (i,j)).map (algebraMap E F)*C (w j),
    fun i l => ?_,fun i => ?_⟩
  · rw [finsetSum_coeff]
    refine V.sum_mem fun j _ => ?_
    rw [coeff_mul_C,coeff_map,←Algebra.smul_def]
    exact V.smul_mem _ (by rw [←he];exact Submodule.subset_span ⟨_,rfl⟩)
  · rw [map_sum,←hc i,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,←h,hp,map_mul,mul_assoc,Algebra.smul_def]
    rfl
include h in
theorem polynomial_mem {p : Polynomial F} (hp : ∀ i,p.coeff i ∈ V) :
    κ p ∈ stretch L H V := by
  have hX : κ Polynomial.X = λ₀ (ν Polynomial.X) := by rw [h,map_X]
  rw [p.as_sum_range,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,hX,←map_pow,mul_comm,←Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hp i,rfl⟩)
end Fresh
end Dew71
end
end

/- AtlasDewFiberBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u : H}
theorem table_finite (E : Type) [Field E] [Algebra E F]
    (A B : Polynomial F) (n : ℕ) : FiniteDimensional E ↥((tableSpace E A B)^n : Submodule E F) := by
  rw [tableSpace,Submodule.span_pow]
  refine FiniteDimensional.span_of_finite E ?_
  induction n with
  | zero => rw [pow_zero];exact Set.finite_singleton _
  | succ n ih => rw [pow_succ];exact ih.mul (finite_entries A B)
include h in
theorem leading (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B) (hb : B ≠ 0)
    (hu : κ B*u = κ A) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ m : ℕ, ∀ v : ℕ → H,
      (∀ i ≤ m,v i ∈ stretch L H ((tableSpace E A B)^(n+1))) →
      (∑ i ∈ range (m+1),v i*u^i) = 0 →
      ∃ z ∈ stretch L H ((tableSpace E A B)^n), v m = κ B * z := by
  obtain ⟨l,hl⟩ := fiber_divide h1
  refine ⟨l,fun n hn m v hv he => ?_⟩
  letI := table_finite E A B (n+1)
  obtain ⟨d,hd,p,hp,hp'⟩ := h.clear (v:=fun i : Fin (m+1) => v i)
    (fun i => hv i (Nat.lt_succ_iff.mp i.isLt))
  let P := ofFn (m+1) p
  have hm : P.natDegree < m+1 := ofFn_natDegree_lt (by omega) _
  have hv' : P.eval₂ κ u = 0 := by
    rw [eval₂_eq_sum_range' _ hm]
    have hs := congrArg (fun x => λ₀ d * x) he
    simp only [mul_sum,mul_zero] at hs
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hs
    rw [show P.coeff i = p ⟨i,mem_range.mp hi⟩ from ofFn_coeff_eq_val_of_lt p _,
      hp',mul_assoc]
  have hc (i j : ℕ) : (P.coeff i).coeff j ∈ (tableSpace E A B)^(n+1) := by
    by_cases hi : i < m+1
    · rw [show P.coeff i = p ⟨i,hi⟩ from ofFn_coeff_eq_val_of_lt p _]
      exact hp _ _
    rw [coeff_eq_zero_of_natDegree_lt (hm.trans_le (not_lt.mp hi)),coeff_zero]
    exact zero_mem _
  obtain ⟨Q,hQ⟩ := line_factor hab hb hu hv'
  rw [hQ] at hc hm
  obtain ⟨R,hR,hr⟩ := line_lead hb (Nat.lt_succ_iff.mp hm) (hl _ hn _ hc)
  rw [←hQ,show P.coeff m = p ⟨m,Nat.lt_succ_self m⟩ from ofFn_coeff_eq_val_of_lt p _] at hr
  have hs : κ (p ⟨m,Nat.lt_succ_self m⟩) = λ₀ d*v m := hp' _
  rw [hr,map_mul] at hs
  refine ⟨d⁻¹ • κ R,Submodule.smul_mem _ _ (h.polynomial_mem hR),?_⟩
  rw [Algebra.smul_def,map_inv₀,mul_left_comm,hs,
    inv_mul_cancel_left₀ ((map_ne_zero_iff λ₀ λ₀.injective).mpr hd)]
end Fresh
end Dew71
end
end

/- AtlasDewRun71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
def boost (x : F) (V : Submodule E F) : Submodule E F :=
  V.map (LinearMap.mul E F x)
theorem boost_iff : y ∈ boost x V ↔ ∃ z ∈ V, x*z = y := Iff.rfl
theorem boost_mem (x : F) (hy : y ∈ V) : x*y ∈ boost x V := boost_iff.mpr ⟨y,hy,rfl⟩
instance boost_finite [FiniteDimensional E V] : FiniteDimensional E (boost x V) := by
  unfold boost
  infer_instance
theorem boost_rank (hx : x ≠ 0) (V : Submodule E F) :
    finrank E (boost x V) = finrank E V := by
  exact (Submodule.equivMapOfInjective (LinearMap.mul E F x) (fun _ _ h => mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem boost_le [FiniteDimensional E V] (x : F) :
    finrank E (boost x V) ≤ finrank E V := by
  by_cases hx : x = 0
  · have hb : boost x V = ⊥ := by simp [boost,hx]
    rw [hb,finrank_bot]
    exact Nat.zero_le _
  exact le_of_eq (boost_rank hx V)
def runSpace (u : F) (V : Submodule E F) : ℕ → Submodule E F
  | 0 => ⊥
  | n+1 => runSpace u V n ⊔ boost (u^n) V
instance runSpace_finite [FiniteDimensional E V] : FiniteDimensional E (runSpace u V n) := by
  induction n with
  | zero => rw [runSpace];infer_instance
  | succ n ih => rw [runSpace];infer_instance
theorem runSpace_mono (u : F) (V : Submodule E F) : Monotone (runSpace u V) :=
  monotone_nat_of_le_succ fun i => by rw [runSpace];exact le_sup_left
theorem runSpace_term (hy : y ∈ V) (hi : i < n) : u^i*y ∈ runSpace u V n :=
  runSpace_mono u V hi (show u^i*y ∈ runSpace u V (i+1) by
    rw [runSpace];exact Submodule.mem_sup_right (boost_mem _ hy))
theorem runSpace_base (u : F) (hy : y ∈ V) (hn : 0 < n) : y ∈ runSpace u V n := by
  simpa using runSpace_term (u:=u) hy hn
theorem runSpace_sum (hx : x ∈ runSpace u V n) :
    ∃ v : ℕ → F, (∀ i,v i ∈ V) ∧ ∑ i ∈ range n,v i*u^i = x := by
  induction n generalizing x with
  | zero =>
    rw [runSpace,Submodule.mem_bot] at hx
    exact ⟨fun _ => 0,fun _ => zero_mem _,by simp [hx]⟩
  | succ n ih =>
    rw [runSpace] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc,rfl⟩ := boost_iff.mp hb
    obtain ⟨v,hv,he⟩ := ih ha
    refine ⟨fun i => if i=n then c else v i, fun i => by dsimp only;split_ifs;exact hc;exact hv _,?_⟩
    dsimp only
    rw [sum_range_succ,ite_eq_left rfl,mul_comm c,←he]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne]
end Dew71
end
end

/- AtlasDewRamp71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
variable {b : F}
def Leading (u b : F) (V W : Submodule E F) :=
  ∀ m : ℕ, ∀ v : ℕ → F, (∀ i ≤ m,v i ∈ V) →
    (∑ i ∈ range (m+1),v i*u^i) = 0 → ∃ z ∈ W,v m = b * z
theorem Leading.inter (h : Leading u b V W) (n : ℕ) :
    runSpace u V n ⊓ boost (u^n) V ≤ boost (u^n*b) W := by
  intro x hx
  obtain ⟨v,hv,he⟩ := runSpace_sum hx.1
  obtain ⟨y,hy,rfl⟩ := boost_iff.mp hx.2
  have hzero : (∑ i ∈ range (n+1),(if i=n then y else -v i)*u^i) = 0 := by
    rw [sum_range_succ,ite_eq_left rfl,mul_comm y]
    have hh : (∑ i ∈ range n,(if i=n then y else -v i)*u^i) =
        -∑ i ∈ range n,v i*u^i := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne,neg_mul]
    rw [hh,he,neg_add_cancel]
  obtain ⟨z,hz,hz'⟩ := h n (fun i => if i=n then y else -v i) (fun i _ => by split_ifs;exact hy;exact neg_mem (hv _)) hzero
  rw [ite_eq_left rfl] at hz'
  exact boost_iff.mpr ⟨z,hz,by rw [hz',mul_assoc]⟩
theorem Leading.rank [FiniteDimensional E V] [FiniteDimensional E W]
    (h : Leading u b V W) (hu : u ≠ 0) (n : ℕ) :
    n*finrank E V ≤ finrank E (runSpace u V n) + n*finrank E W := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V n) (boost (u^n) V)
    have hi := (Submodule.finrank_mono (h.inter n)).trans (boost_le _)
    rw [boost_rank (pow_ne_zero _ hu)] at hr
    rw [runSpace,Nat.succ_mul,Nat.succ_mul]
    omega
end Dew71
end
end

/- AtlasDewRunUpper71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
theorem runSpace_le (h : ∀ i < n, ∀ x ∈ V,u^i*x ∈ W) :
    runSpace u V n ≤ W := by
  induction n with
  | zero => rw [runSpace];exact bot_le
  | succ n ih =>
    rw [runSpace]
    refine sup_le (ih (fun i hi => h i (by omega))) ?_
    intro a ha
    obtain ⟨x,hx,rfl⟩ := boost_iff.mp ha
    exact h n (by omega) x hx
theorem runSpace_add (u : F) (V : Submodule E F) (m n : ℕ) :
    runSpace u V (m+n) ≤ runSpace u V m ⊔ boost (u^m) (runSpace u V n) := by
  apply runSpace_le
  intro i hi z hz
  by_cases h : i < m
  · exact Submodule.mem_sup_left (runSpace_term hz h)
  rw [←Nat.add_sub_of_le (not_lt.mp h), pow_add, mul_assoc]
  exact Submodule.mem_sup_right (boost_mem _ (runSpace_term hz (by omega)))
theorem runSpace_bound (u : F) (V : Submodule E F)
    [FiniteDimensional E V] (m n : ℕ) :
    finrank E (runSpace u V (m+n)) ≤ finrank E (runSpace u V m) + finrank E (runSpace u V n) := by
  have h := Submodule.finrank_mono (runSpace_add u V m n)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V m)
    (boost (u^m) (runSpace u V n))
  have hi := boost_le (V:=runSpace u V n) (u^m)
  omega
theorem runSpace_mult (u : F) (V : Submodule E F) [FiniteDimensional E V] (m n : ℕ) :
    finrank E (runSpace u V (m*n)) ≤ m*finrank E (runSpace u V n) := by
  induction m with
  | zero => rw [zero_mul,runSpace,finrank_bot,zero_mul]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (runSpace_bound u V _ _).trans (Nat.add_le_add_right ih _)
theorem runSpace_next (hx : x ∈ runSpace u V n) : u*x ∈ runSpace u V (n+1) := by
  obtain ⟨v,hv,rfl⟩ := runSpace_sum hx
  rw [mul_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mul_comm (v i),←mul_assoc,←pow_succ']
  exact runSpace_term (hv _) (Nat.succ_lt_succ (mem_range.mp hi))
def Aff (E : Type) [Field E] [Algebra E F] (u a : F) :=
  ∃ c d : E, a = algebraMap E F c + algebraMap E F d * u
theorem Aff.step {a : F} (h : Aff E u a) (hx : x ∈ runSpace u V n) :
    a*x ∈ runSpace u V (n+1) := by
  obtain ⟨c,d,rfl⟩ := h
  rw [add_mul,mul_assoc,←Algebra.smul_def,←Algebra.smul_def]
  exact add_mem (Submodule.smul_mem _ _ (runSpace_mono u V (Nat.le_succ _) hx))
    (Submodule.smul_mem _ _ (runSpace_next hx))
theorem Aff.pow_step {a : F} (h : Aff E u a) (hx : x ∈ runSpace u V n) (m : ℕ) :
    a^m*x ∈ runSpace u V (n+m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact h.step ih
end Dew71
end
end

/- AtlasDewRunCompare71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
variable {a b z : F} {D : Submodule E F}
theorem runSpace_boost (h : Aff E y a) (h' : Aff E y b) (hu : b*u = a)
    (hv : ∀ w ∈ V,z*w ∈ runSpace y W m) (n : ℕ) :
    boost (b^n*z) (runSpace u V n) ≤ runSpace y W (m+n) := by
  let P := (runSpace y W (m+n)).comap (LinearMap.mul E F (b^n*z))
  suffices hle : runSpace u V n ≤ P from Submodule.map_le_iff_le_comap.mpr hle
  apply runSpace_le
  intro i hi w hw
  change b^n*z*(u^i*w) ∈ runSpace y W (m+n)
  have h1 := h'.pow_step (h.pow_step (hv w hw) i) (n-i)
  rw [show m+i+(n-i) = m+n by omega,←hu,mul_pow] at h1
  rw [show b^n*z*(u^i*w) = b^(n-i)*(b^i*u^i*(z*w)) by
    rw [←mul_assoc _ _ (z*w),←mul_assoc _ _ (u^i),←pow_add,Nat.sub_add_cancel hi.le]
    ring]
  exact h1
theorem natural_scale {d a b c : ℕ} (h : (c+1)*a ≤ c + (c+1)*b+(c+1)*d) :
    a ≤ b+d := by
  by_contra! ha
  have hi := Nat.mul_le_mul_left (c+1) ha
  rw [Nat.mul_succ,mul_add] at hi
  omega
theorem Leading.compare [FiniteDimensional E V] [FiniteDimensional E W]
    [FiniteDimensional E D] {g : F} (hp : Leading u g V D) (hu : u ≠ 0)
    (h : Aff E y a) (h' : Aff E y b) (hbu : b*u = a) (hb : b ≠ 0)
    (hz : z ≠ 0) (hv : ∀ w ∈ V,z*w ∈ runSpace y W m) (q : ℕ) :
    q*finrank E V ≤ finrank E (runSpace y W q) + q*finrank E D := by
  let c := finrank E (runSpace y W m)
  let n := (c+1)*q
  have hl := hp.rank hu n
  have hi := Submodule.finrank_mono (runSpace_boost h h' hbu hv n)
  rw [boost_rank (mul_ne_zero (pow_ne_zero _ hb) hz)] at hi
  have hh := (runSpace_bound y W m n).trans (Nat.add_le_add_left (runSpace_mult y W (c+1) q) c)
  apply natural_scale (c:=c)
  rw [←mul_assoc,←mul_assoc (c+1) q]
  exact hl.trans (Nat.add_le_add_right (hi.trans hh) _)
end Dew71
end
end

/- AtlasDewFree71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u a b y : H}
include h in
theorem compare (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : κ B*u = κ A)
    (h₁ : Aff L y a) (h₂ : Aff L y b) (he : b*u = a) (hb' : b ≠ 0) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ W : Submodule L H, [FiniteDimensional L W] →
      ∀ (m q : ℕ) (z : H), z ≠ 0 →
      (∀ w ∈ (Submodule.span L (lifted H '' entries A B))^(n+1), z*w ∈ runSpace y W m) →
      q*finrank E ↥((tableSpace E A B)^(n+1) : Submodule E F) ≤ finrank L (runSpace y W q) +
      q*finrank E ↥((tableSpace E A B)^n : Submodule E F) := by
  obtain ⟨l,hl⟩ := h.leading h1 hab hb hu
  refine ⟨l,?_⟩
  intro n hn W _ m q z hz hv
  have hu' : u ≠ 0 := by
    intro h'
    rw [h',mul_zero] at hu
    exact (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr ha hu.symm
  letI := table_finite E A B n
  letI := table_finite E A B (n+1)
  letI := h.finite (V:=((tableSpace E A B)^n : Submodule E F))
  letI := h.finite (V:=((tableSpace E A B)^(n+1) : Submodule E F))
  have hp : Leading u (κ B) (stretch L H ((tableSpace E A B)^(n+1)))
      (stretch L H ((tableSpace E A B)^n)) := hl n hn
  rw [←h.power] at hv
  have hh := hp.compare hu' h₁ h₂ he hb' hz hv q
  rw [h.rank,h.rank] at hh
  exact hh
end Fresh
end Dew71
end
end

/- AtlasDewImageSpace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem total_of_cap {b : ℕ} {σ : Type} {H : MvPolynomial σ E}
    (h : WeightCap (fun _ => 1) b H) : H.totalDegree ≤ b := by
  apply Finset.sup_le
  intro a ha
  change Finsupp.degree a ≤ _
  rw [Finsupp.degree_eq_weight_one]
  exact h a ha
def imageSpace (φ : MvPolynomial σ E →ₐ[E] F) (w : σ → ℕ) (m : ℕ) : Submodule E F where
  carrier := {x | Fits φ.toRingHom w m x}
  zero_mem' := Fits.zero
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨_,hp.add hq,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨p,hp,rfl⟩
    exact ⟨MvPolynomial.C c * p,hp.scal c,by
      rw [map_mul,Algebra.smul_def];exact congrArg (· * φ p) (φ.commutes c)⟩
theorem imageSpace_iff : x ∈ imageSpace φ w n ↔ Fits φ.toRingHom w n x := Iff.rfl
theorem imageSpace_mul (hx : x ∈ imageSpace φ w m) (hy : y ∈ imageSpace φ w n) :
    x*y ∈ imageSpace φ w (m+n) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  exact ⟨_,hp.mul hq,map_mul _ _ _⟩
theorem imageSpace_mono (φ : MvPolynomial σ E →ₐ[E] F) (w : σ → ℕ) :
    Monotone (imageSpace φ w) := by
  rintro m n h _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.mono h,rfl⟩
def ordinaryMap (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    quotientDegreeLE (RingHom.ker φ.toRingHom) m →ₗ[E] F :=
  (Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ h => h)).toLinearMap.domRestrict _
theorem ordinary_range (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    imageSpace φ (fun _ => 1) m = LinearMap.range (ordinaryMap φ m) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨Ideal.Quotient.mk _ p,mk_mem_quotientDegreeLE (total_of_cap hp)⟩,rfl⟩
  · rintro ⟨⟨v,hv⟩,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hv
    exact ⟨p,WeightCap.of_total hp,rfl⟩
instance ordinary_finite [Finite σ] :
    FiniteDimensional E (imageSpace φ (fun _ => 1) m) := by
  rw [ordinary_range]
  infer_instance
theorem ordinary_rank [Finite σ] (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    finrank E (imageSpace φ (fun _ => 1) m) ≤
      affineHilbertFunction (RingHom.ker φ.toRingHom) m := by
  rw [ordinary_range]
  exact LinearMap.finrank_range_le _
end Dew71
end
end

/- AtlasDewMultiply71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem product_tuple {s : Set F} (hx : x ∈ s^k) :
    ∃ y : Fin k → F, (∀ i,y i ∈ s) ∧ ∏ i,y i = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact ⟨fun _ => 1,fun i => Fin.elim0 i,by simpa using (show x=1 from hx).symm⟩
  | succ k ih =>
    rw [pow_succ'] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := ih hb
    refine ⟨Fin.cons a v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using hv i
    · rw [Fin.prod_univ_succ]
      simp
theorem block_span {s : Set F} {z : F}
    (h : ∀ y : Fin k → F, (∀ i,y i ∈ s) → z * ∏ i,y i ∈ imageSpace φ w q) :
    ∀ x ∈ (Submodule.span E s)^k,z*x ∈ imageSpace φ w q := by
  rw [Submodule.span_pow]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := product_tuple hx
    exact h _ hv
  | zero => rw [mul_zero];exact zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add];exact add_mem ha hb
  | smul c _ _ ha =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ ha
theorem block_iterate {V : Submodule E F} {z : F}
    (h : ∀ x ∈ V, z*x ∈ imageSpace φ w q) (n : ℕ) :
    ∀ x ∈ V^n,z^n*x ∈ imageSpace φ w (n*q) := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,one_mul,zero_mul]
    rw [pow_zero] at hx
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hx
    exact ⟨_,WeightCap.const c,φ.commutes c⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on
      (C:=fun x => z^(n+1)*x ∈ imageSpace φ w ((n+1)*q)) hx ?_ ?_
    · intro a ha b hb
      rw [Nat.succ_mul,pow_succ,mul_mul_mul_comm]
      exact imageSpace_mul (ih _ ha) (h _ hb)
    · intro a b ha hb;rw [mul_add];exact add_mem ha hb
theorem block_pad {V : Submodule E F} {z : F} (h1 : 1 ∈ V) (hk : 0 < k)
    (h : ∀ x ∈ V^k, z*x ∈ imageSpace φ w (k*q)) (hz : z ≠ 0) (n : ℕ) :
    ∃ v : F,v ≠ 0 ∧ ∀ x ∈ V^n,v*x ∈ imageSpace φ w ((n+k)*q) := by
  let j := n/k+1
  have hlo : n ≤ k*j := by
    have h' := Nat.mod_add_div n k
    have hm := Nat.mod_lt n hk
    rw [show j=n/k+1 from rfl,Nat.mul_succ]
    omega
  have hhi : j*k ≤ n+k := by
    unfold j
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨z^j,pow_ne_zero _ hz,fun x hx => ?_⟩
  have hb := block_iterate h j
  rw [←pow_mul,←mul_assoc] at hb
  exact imageSpace_mono _ _ (Nat.mul_le_mul_right _ hhi) (hb _ (power_mono h1 hlo hx))
end Dew71
end
end

/- AtlasDewJetRun71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem reduced_degree [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j) (a : σ →₀ ℕ) :
    (a.erase i).degree ≤ Finsupp.weight w a := by
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j=i
  · simp [h]
  rw [Finsupp.erase_ne h]
  exact Nat.mul_le_mul_left _ (hw _ h)
theorem run_monomial [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    (a : σ →₀ ℕ) (c : E) (ha : Finsupp.weight w a ≤ q) (hi : a i < m) :
    φ (monomial a c) ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  have h : φ (monomial (a.erase i) c) ∈ imageSpace φ (fun _ => 1) q := by
    exact ⟨_,WeightCap.of_total ((totalDegree_monomial_le _ _).trans
      ((reduced_degree hw a).trans ha)),rfl⟩
  have hs := runSpace_term (u:=φ (MvPolynomial.X i)) h hi
  rwa [←map_pow,←map_mul,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
    Finsupp.single_add_erase] at hs
theorem run_weighted [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    (hx : x ∈ imageSpace φ w q) :
    ∃ m, x ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  obtain ⟨p,hp,rfl⟩ := hx
  refine ⟨(p.support.sup (fun a => a i))+1,?_⟩
  change φ p ∈ _
  conv_rhs => rw [as_sum p,map_sum]
  refine Submodule.sum_mem _ fun a ha => run_monomial hw a _ (hp a ha) ?_
  exact Nat.lt_succ_of_le (le_sup (f:=fun a => a i) ha)
theorem runSpace_common {V W : Submodule E F} [FiniteDimensional E V] {u : F}
    (h : ∀ y ∈ V, ∃ m,y ∈ runSpace u W m) :
    ∃ m, V ≤ runSpace u W m := by
  obtain ⟨v,hv,he⟩ := Fresh.basis (V:=V)
  choose m hm using fun j => h (v j) (by rw [←he];exact Submodule.subset_span ⟨j,rfl⟩)
  refine ⟨univ.sup m,?_⟩
  conv_lhs => rw [←he]
  rw [Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact runSpace_mono _ _ (le_sup (f:=m) (mem_univ j)) (hm j)
theorem run_weighted_uniform [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    {V : Submodule E F} [FiniteDimensional E V]
    (h : ∀ y ∈ V,x*y ∈ imageSpace φ w q) :
    ∃ m, ∀ y ∈ V,x*y ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  have hc (z : F) (hz : z ∈ boost x V) :
      ∃ m, z ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
    obtain ⟨y,hy,rfl⟩ := boost_iff.mp hz
    exact run_weighted hw (h _ hy)
  obtain ⟨m,hm⟩ := runSpace_common hc
  exact ⟨m,fun _ hy => hm (boost_mem _ hy)⟩
theorem ordinary_run [Finite σ] (φ : MvPolynomial σ E →ₐ[E] F) (i : σ) (q m : ℕ) :
    finrank E (runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m) ≤
      affineHilbertFunction (RingHom.ker φ.toRingHom) (m+q) := by
  refine (Submodule.finrank_mono ?_).trans (ordinary_rank φ _)
  refine runSpace_le fun j hj x hx => ?_
  have hx' : φ (MvPolynomial.X i)^j ∈ imageSpace φ (fun _ => 1) j := by
    rw [←map_pow]
    exact ⟨_,((WeightCap.var _).pow j).mono (by simp),rfl⟩
  exact imageSpace_mono _ _ (Nat.add_le_add_right hj.le _) (imageSpace_mul hx' hx)
end Dew71
end
end

/- AtlasDewFreeRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u a b : H}
  {σ : Type} [Fintype σ] {i : σ} {w : σ → ℕ}
  {φ : MvPolynomial σ L →ₐ[L] H} {k D : ℕ}
include h in
theorem upper (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : κ B*u = κ A)
    (h₁ : Aff L (φ (MvPolynomial.X i)) a) (h₂ : Aff L (φ (MvPolynomial.X i)) b)
    (he : b*u = a) (hb' : b ≠ 0)
    (hw : ∀ j,j ≠ i → 1 ≤ w j) (hk : 0 < k)
    (hblock : ∃ z : H, z ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ.toRingHom w (k*D)
        (z * ∏ i,(if y i then A.map (lifted H) else B.map (lifted H)).coeff (l i))) :
    ∃ l : ℕ, ∀ n ≥ l,
      let q := (n+1+k)*D
      q*finrank E ↥((tableSpace E A B)^(n+1) : Submodule E F) ≤
      MvPolynomial.affineHilbertFunction (RingHom.ker φ.toRingHom) (q+q) +
      q*finrank E ↥((tableSpace E A B)^n : Submodule E F) := by
  obtain ⟨l,hl⟩ := h.compare h1 hab ha hb hu h₁ h₂ he hb'
  let V := Submodule.span L (lifted H '' entries A B)
  have heV : V = stretch L H (tableSpace E A B) := (h.span _).symm
  have h1' : 1 ∈ V := by
    rw [heV]
    exact Submodule.subset_span ⟨1,h1,map_one _⟩
  obtain ⟨z,hz,hz'⟩ := hblock
  have hh : ∀ x ∈ V^k,z*x ∈ imageSpace φ w (k*D) := by
    apply block_span
    intro y hy
    have hi (i : Fin k) : ∃ t : Bool, ∃ j : ℕ,
        y i = (if t then A.map (lifted H) else B.map (lifted H)).coeff j := by
      obtain ⟨x,hx,he⟩ := hy i
      rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact ⟨true,j,he.symm.trans (coeff_map _ _).symm⟩
      · exact ⟨false,j,he.symm.trans (coeff_map _ _).symm⟩
    choose t j hej using hi
    simp_rw [hej]
    exact hz' t j
  refine ⟨l,fun n hn => ?_⟩
  let q := (n+1+k)*D
  have hfin := table_finite E A B (n+1)
  have hfin' : FiniteDimensional L ↥(V^(n+1) : Submodule L H) := by
    unfold V
    rw [←h.power]
    exact h.finite (V:=((tableSpace E A B)^(n+1):Submodule E F))
  obtain ⟨r,hr,hr'⟩ := block_pad h1' hk hh hz (n+1)
  obtain ⟨m,hm⟩ := run_weighted_uniform hw hr'
  exact (hl n hn _ m q r hr hm).trans (Nat.add_le_add_right (ordinary_run _ _ _ _) _)
end Fresh
end Dew71
end
end

/- AtlasDewIncrement71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Filter Koala73.Geometry
open scoped Classical
variable {d t : ℕ} {V F : ℕ → ℕ} {q c : ℚ}
variable {k D : ℕ} {b e : ℚ}
theorem cap_shift_monomial (d k : ℕ) (b : ℚ) :
    ∃ P : ℚ[X], P.natDegree ≤ d ∧ P.coeff d ≤ b ∧
      ∀ n : ℕ,P.eval (n:ℚ) = b*((n:ℚ)+(k:ℚ))^d := by
  let P := taylor (k:ℚ) (monomial d b)
  refine ⟨P,?_,?_,fun n => ?_⟩
  · unfold P
    rw [natDegree_taylor,natDegree_monomial]
    split <;> omega
  · by_cases hb : b=0
    · simp [P,hb]
    have he := coeff_taylor_natDegree (k:ℚ) (monomial d b)
    rw [natDegree_monomial_eq _ hb,leadingCoeff_monomial] at he
    exact he.le
  · unfold P
    rw [taylor_eval,eval_monomial]
theorem cap_from_increment (hD : 0 < D)
    (h : ∃ l : ℕ,∀ n ≥ l, let m := (n+1+k)*D
        m*V (n+1) ≤ F (m+m)+m*V n)
    (hf : Cap F (d+1) c) (he : c < e)
    (hb : e*2^(d+1)*(D:ℚ)^d ≤ ((d+1:ℕ):ℚ)*b) :
    Cap V (d+1) b := by
  let U := fun n => V n - V (n-1)
  refine Dew71.accumulate (F:=U) (t:=1) (c:=e*2^(d+1)*(D:ℚ)^d)
    (fun n => by unfold U;rw [Nat.add_sub_cancel];omega) ?_ (by decide) (by omega) (by simpa using hb)
  obtain ⟨P,hP,hP',hp⟩ := cap_shift_monomial d k (e*2^(d+1)*(D:ℚ)^d)
  refine ⟨P,hP,hP',?_⟩
  obtain ⟨l,hl⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hf.strict he)
  filter_upwards [eventually_ge_atTop (l+1+a)] with n hn
  let m := (n+k)*D
  have hm : n ≤ m := (show n ≤ n+k by omega).trans (Nat.le_mul_of_pos_right _ hD)
  have hm' : 0 < m := by omega
  have hc : m*U n ≤ F (m+m) := by
    have hh := hl (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    change m*V n ≤ F (m+m)+m*V (n-1) at hh
    rw [show U n = V n - V (n-1) from rfl,Nat.mul_sub]
    omega
  rw [hp]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < m from by positivity)
  apply le_trans (show (m:ℚ)*U n ≤ F (m+m) from by exact_mod_cast hc)
  refine (ha _ (by omega : a ≤ m+m)).le.trans (le_of_eq ?_)
  unfold m
  push_cast
  rw [show (n+k : ℚ)*D+(n+k)*D = 2*((n+k)*D) by ring,pow_succ,mul_pow,mul_pow,pow_succ]
  ring
end Dew71
end
end

/- AtlasDewRatio71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
local notation "β₀" => algebraMap E H
theorem Fresh.lift_entry (h : Fresh k F E H) (ρ : E →+* F)
    (hi : (algebraMap E H).comp ι = (lifted H).comp (ρ.comp ι))
    (R : Polynomial K) :
    κ (R.map (ρ.comp ι)) = β₀ (eval 0 (translate ι (ν Polynomial.X) R)) := by
  have he := shifted_value β₀ ι (ν Polynomial.X) R
  rw [h,map_X,hi,←Polynomial.map_map,fresh_eval] at he
  rw [←he]
  simpa only [map_zero] using eval_map_apply (p:=translate ι (ν Polynomial.X) R) β₀ 0
theorem aff_ratio (p q r t : E) (a b z : H)
    (hm : ∀ c, z ≠ β₀ c) (hp : p*q-r*t ≠ 0) (hb : b ≠ 0)
    (he : β₀ p*a + β₀ t*b = z*(β₀ r*a + β₀ q*b)) :
    ∃ x y : H,Aff E z x ∧ Aff E z y ∧ y*(a/b)=x ∧ y ≠ 0 := by
  refine ⟨z*β₀ q-β₀ t,β₀ p-z*β₀ r,⟨-t,q,?_⟩,⟨p,-r,?_⟩,?_,?_⟩
  · rw [map_neg];ring
  · rw [map_neg];ring
  · rw [←mul_div_assoc,div_eq_iff hb]
    linear_combination he
  · intro hy
    by_cases hr : r=0
    · rw [hr,map_zero,mul_zero,sub_zero] at hy
      have h := (map_eq_zero_iff β₀ (algebraMap E H).injective).mp hy
      exact hp (by rw [h,hr,zero_mul,zero_mul,sub_zero])
    apply hm (p/r)
    rw [map_div₀,eq_div_iff ((map_ne_zero_iff β₀ (algebraMap E H).injective).mpr hr)]
    exact (sub_eq_zero.mp hy).symm
theorem Reconstruction.ratio (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n) :
    ∃ x y : H,Aff E (θ (MvPolynomial.X M.value)) x ∧ Aff E (θ (MvPolynomial.X M.value)) y ∧
      y*(κ g.A/κ g.B) = x ∧ y ≠ 0 := by
  have hh : κ g.num = θ (MvPolynomial.X M.value)*κ g.den := by
    rw [hθ,div_mul_cancel₀ _ hQ]
  have hm := hg.moving
  rw [base_is] at hm
  unfold num den Duo.mixP Duo.mixQ at hh
  simp only [map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
  exact aff_ratio _ _ _ _ _ _ _ hm
    ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
    ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end Dew71
end
end

/- AtlasDewCoeffRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
def coeffRank (k : Type) [Field k] [Algebra k F] (A B : Polynomial F) (n : ℕ) :=
  Module.finrank k ↥((tableSpace k A B)^n : Submodule k F)
variable {e a : ℚ}
theorem Reconstruction.rank [Infinite E] (g : Reconstruction φ b ι (ν Polynomial.X) M d n r.x)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
    (hr : r.Valid b.d) (hk : l = 1000000) (hn : 2*r.x+l ≤ n)
    (hW : M.Small W s) (hw : ∀ j,j ≠ M.value → 1 ≤ W j) (hs : 0 < s)
    (hp : RingHom.ker θ.toRingHom = RingHom.ker φ)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((65000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  obtain ⟨x,y,hx,hy,hxy,hy'⟩ := g.ratio h hc hi hQ hθ hg
  have hu : κ g.B*(κ g.A / κ g.B) = κ g.A :=
    mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
  have h1 : 1 ∈ tableSpace k g.A g.B :=
    Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
  have hi' := h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
    (show 0 < l by omega) (hg.block hr hk g.upper hn hW)
  rw [hp] at hi'
  have hh : Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
      (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff := by
    rw [←hm]
    exact ⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
      fun _ h => h.ge⟩
  exact cap_from_increment (k:=l) (D:=65000*s) (by positivity) hi' hh he ha
end Dew71
end
end

/- AtlasDewFreshPrime71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
open MvPolynomial
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
theorem prime_antichain (hg : G.IsPrime) (hp : G ≤ D) (hd : 0 < dim D)
    (h : dim G ≤ dim D) : G = D := by
  refine le_antisymm hp ?_
  intro a ha
  by_contra hn
  have h' : G ⊔ Ideal.span {a} ≤ D :=
    sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hd' : dim D ≤ dim G - 1 :=
    (natDegree_affineHilbertPolynomial_le_of_le h').trans (cut_drop hg hn)
  omega
theorem prime_first (hg : G.IsPrime) (hr : R ≠ 0) (hR : R ∈ G) : dim G ≤ 2 := by
  have he : dim (⊥ : Ideal (MvPolynomial Coord E)) = 3 := by
    rw [dim,natDegree_affineHilbertPolynomial_bot];simp
  have hp : (⊥ : Ideal (MvPolynomial Coord E)).IsPrime := Ideal.isPrime_bot
  have hh : (⊥ : Ideal (MvPolynomial Coord E)) ⊔ Ideal.span {R} ≤ G :=
    sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  have hd : dim G ≤ dim (⊥ : Ideal (MvPolynomial Coord E))-1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hr)
  omega
theorem prime_second (hr : Prime R) (hR : R ∈ G)
    (hs : S ∉ Ideal.span {R}) (hS : S ∈ G) : dim G ≤ 1 := by
  have hp := Ideal.isPrime_span_singleton_of_prime hr
  have hh : Ideal.span {R} ⊔ Ideal.span {S} ≤ G :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
      ((Ideal.span_singleton_le_iff_mem _).mpr hS)
  have hd : dim G ≤ dim (Ideal.span {R})-1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hs)
  have he := prime_first hp hr.ne_zero (Ideal.mem_span_singleton_self R)
  omega
end Dew71
end
end
end UnitFrost089

section UnitFrost090
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewShort71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
def ShortEq (k : Type) [Field k] [Algebra (Polynomial k) E]
    (R : MvPolynomial Coord E) : Prop :=
  ∃ (S : MvPolynomial Coord (Polynomial k)) (N g : ℕ),
    Sheet Fin.val N g S ∧ g + N*106531 < 2130706433 ∧
    R = MvPolynomial.map (algebraMap (Polynomial k) E) S
def ChartBound (k : Type) [Field k] [Algebra (Polynomial k) E]
    (D : Ideal (MvPolynomial Coord E)) (R : MvPolynomial Coord E) (m : ℕ) : Prop :=
  ∀ G : Ideal (MvPolynomial Coord E), G.IsPrime → G ≤ D →
    (∀ S ∈ D, ShortEq k S → S ∈ G) → R ∈ G → dim G ≤ m+1
theorem chart_three (h : R ∈ D) (hR : ShortEq k R) (hr : R ≠ 0) :
    ChartBound k D S 1 := fun _ hg _ h' _ => prime_first hg hr (h' _ h hR)
theorem chart_two {T : MvPolynomial Coord E} (h : R ∈ D)
    (hR : ShortEq k R) (hr : Prime R) (hs : S ∉ Ideal.span {R}) (hS : S ∈ D)
    (h' : ShortEq k S ∨ S = T) :
    ChartBound k D T 0 := by
  intro G _ _ hh ht
  refine prime_second hr (hh _ h hR) hs ?_
  rcases h' with h'|rfl
  · exact hh _ hS h'
  · exact ht
variable [Algebra k F] [Algebra E H]
theorem OldPoint.extend (h : OldPoint k φ δ₀ P Q) (hf : Fresh k F E H)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hR : R ∈ RingHom.ker φ) (hr : ShortEq k R) :
    R ∈ RingHom.ker (newPoint E H P Q).toRingHom := by
  obtain ⟨S,N',g',hs,hn,rfl⟩ := hr
  refine h.lift hf S hs hR ?_
  intro i hi
  have hh := (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
    (hchar i (by omega))
  rwa [map_add,map_natCast,map_one] at hh
end Dew71
end
end

/- AtlasDewScalarRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable [Algebra k F] [Infinite E]
theorem Reconstruction.scalar_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hgap : r.x ≤ 2*f.gap) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (scalarMotion d R).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : ChartBound k (RingHom.ker φ)
      ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((65000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ := newPoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.old hd hc hι hf hp hgap
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ,ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hsep : φ (MvPolynomial.pderiv 2 R) ≠ 0 := by
    have h0 : φ (MvPolynomial.pderiv 2 R * MvPolynomial.pderiv 2 R) ≠ 0 := g.orbit.denom
    rw [map_mul] at h0
    exact left_ne_zero_of_mul h0
  have hor := ho.orbit h hd hδ (hgen _ hR hR') hsep
  have hθ : θ (MvPolynomial.X (scalarMotion d R).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (MvPolynomial.X 0) = _
    rw [newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end Dew71
end
end

/- AtlasDewLength71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def slot (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I ⊔ thick x (n+1))).toLinearMap
def jetLength (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  Module.finrank E (slot I J x n)
theorem slot_mem (g : MvPolynomial σ E) (hg : g ∈ J) :
    Ideal.Quotient.mk (I ⊔ thick x (n+1)) g ∈ slot I J x n :=
  Submodule.mem_map.mpr ⟨g,hg,rfl⟩
theorem split_jet (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize I x n = localSize (I ⊔ J) x n + jetLength I J x n := by
  let h : I ⊔ thick x (n+1) ≤ I ⊔ J ⊔ thick x (n+1) :=
    sup_le_sup_right le_sup_left _
  let f := (Ideal.Quotient.factorₐ E h).toLinearMap
  have he : LinearMap.ker f = slot I J x n := by
    ext y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (I ⊔ J ⊔ thick x (n+1)) p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
      exact slot_mem _ hb
    · intro hp
      obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hp
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ p at he
      have hh := Ideal.Quotient.eq.mp he.symm
      exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
  exact hr.symm
theorem jet_le (h : I ≤ A) (hh : A ≤ I ⊔ J) :
    localSize I x n = localSize A x n + jetLength I J x n - jetLength A J x n := by
  have hi : A ⊔ J = I ⊔ J :=
    le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
  have h1 := split_jet I J x n
  have h2 := split_jet A J x n
  rw [hi] at h2
  omega
end Dew71
end
end

/- AtlasDewSlot71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
theorem jet_mul (I J : Ideal (MvPolynomial σ E)) (hg : g ∈ thick x q) (n : ℕ) :
    jetLength I (Ideal.span {g} * J) x (n+q) ≤ jetLength I J x n := by
  let L := I ⊔ thick x (n+q+1)
  let B := I ⊔ thick x (n+1)
  let f : (MvPolynomial σ E ⧸ B) →ₗ[MvPolynomial σ E] (MvPolynomial σ E ⧸ L) :=
    Submodule.liftQ B
      ((Ideal.Quotient.mkₐ (MvPolynomial σ E) L).toLinearMap.comp
        (LinearMap.mulLeft (MvPolynomial σ E) g))
      (by
        intro p hp
        rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
          AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
        rw [mul_add]
        refine Ideal.add_mem L (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))
          (Ideal.mem_sup_right ?_)
        rw [show n+q+1=q+(n+1) by omega]
        exact thick_mul hg hb)
  let v := (f.restrictScalars E).domRestrict (slot I J x n)
  have he : slot I (Ideal.span {g} * J) x (n+q) ≤ LinearMap.range v := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
    exact ⟨⟨_,slot_mem _ ha⟩,rfl⟩
  exact (Submodule.finrank_mono he).trans v.finrank_range_le
theorem jet_step (I J : Ideal (MvPolynomial σ E)) (hg : g ∈ thick x q) (n : ℕ) :
    jetLength I J x (n+q) ≤
    jetLength (I ⊔ Ideal.span {g} * J) J x (n+q) + jetLength I J x n := by
  have he : I ⊔ Ideal.span {g} * J ⊔ J = I ⊔ J := by
    rw [sup_assoc,sup_eq_right.mpr (show Ideal.span {g} * J ≤ J from Ideal.mul_le_right)]
  have h1 := split_jet I J x (n+q)
  have h2 := split_jet I (Ideal.span {g} * J) x (n+q)
  have h3 := split_jet (I ⊔ Ideal.span {g} * J) J x (n+q)
  rw [he] at h3
  have h4 := jet_mul I J hg n
  omega
end Dew71
end
end

/- AtlasDewParameters71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def cutList : List (MvPolynomial σ E) → Ideal (MvPolynomial σ E)
  | [] => ⊥
  | g::L => Ideal.span {g} ⊔ cutList L
theorem jet_parameters (hq : 0 < q) (L : List (MvPolynomial σ E))
    (hg : ∀ g ∈ L,g ∈ thick x q)
    (h : Cap (jetLength (I ⊔ cutList L * J) J x) 0 a) :
    Cap (jetLength I J x) L.length
      (a / (q^L.length * (Nat.factorial L.length:ℚ))) := by
  induction L generalizing I with
  | nil =>
    simpa [cutList] using h
  | cons g L ih =>
    rw [cutList,Ideal.sup_mul,←sup_assoc] at h
    have hh := ih (fun f hf => hg f (List.mem_cons_of_mem _ hf)) h
    rw [List.length_cons]
    apply accumulate (jet_step I J (hg g (by simp))) _ hq (Nat.succ_pos _)
      (c := a / (q^L.length * (Nat.factorial L.length:ℚ)))
    · rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
      have hp : (q:ℚ) ≠ 0 := by positivity
      have hL : (L.length+1:ℕ) ≠ 0 := Nat.succ_ne_zero _
      have hL' : ((L.length+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast hL
      have hv : (Nat.factorial L.length:ℚ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp
    · exact hh
theorem jet_parameters_full (hp : P.IsPrime) (hd : dim P = d) (hJ : ¬ J ≤ P) (hd' : 0 < d)
    (hq : 0 < q) (L : List (MvPolynomial σ E)) (hl : L.length = d)
    (hg : ∀ g ∈ L,g ∈ thick x q)
    (h : Cap (jetLength (P ⊔ cutList L * J) J x) 0 a) :
    Cap (localSize P x) d (a / (q^d * (Nat.factorial d:ℚ))) := by
  obtain ⟨g,hgJ,hgP⟩ := Set.not_subset.mp hJ
  have h' : dim (P ⊔ J) < d := by
    have ht : P ⊔ Ideal.span {g} ≤ P ⊔ J :=
      sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hgJ) P
    have hc : dim (P ⊔ J) ≤ dim P - 1 :=
      (natDegree_affineHilbertPolynomial_le_of_le ht).trans (cut_drop hp hgP)
    omega
  have hi := jet_parameters hq L hg h
  rw [hl] at hi
  refine Cap.plus (c:=0) (F:=localSize (P ⊔ J) x) (G:=jetLength P J x)
    (fun n => (split_jet P J x n).le) ?_ hi (by simp)
  refine cap_raise (c := (affineHilbertPolynomial (P ⊔ J)).leadingCoeff) ?_ h' (le_refl 0)
  refine ⟨affineHilbertPolynomial (P ⊔ J),le_rfl,le_rfl,?_⟩
  filter_upwards [eventually_eval_affineHilbertPolynomial (P ⊔ J)] with n hn
  rw [hn]
  exact_mod_cast local_hilbert (P ⊔ J) x n
end Dew71
end
end

/- AtlasDewSpot71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
def lands (P J : Ideal (MvPolynomial σ E)) (x : σ → E) (t : ℕ) :=
  P ⊔ thick x t * J
def spot (P J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (x : σ → E) (t : ℕ) :=
  (Ideal.Quotient.mkₐ E (lands P J x t)).toLinearMap.domRestrict V
def spotRank (P J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (x : σ → E) (t : ℕ) :=
  Module.finrank E (LinearMap.range (spot P J V x t))
structure Separates (P J : Ideal (MvPolynomial σ E))
    (V : Submodule E (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E) (t : ℕ) : Prop where
  included : V ≤ J.restrictScalars E
  split : ∀ z ∈ T,∀ p ∈ J,∃ v ∈ V,p-v ∈ lands P J (u z) t ∧
    ∀ y ∈ T,y ≠ z → v ∈ lands P J (u y) t
variable [FiniteDimensional E V]
theorem Separates.total (h : Separates P J V T u t) :
    (∑ z ∈ T, spotRank P J V (u z) t) ≤ Module.finrank E V := by
  let f (z : T) := spot P J V (u z) t
  let F := LinearMap.pi fun z => (f z).rangeRestrict
  have hs : Function.Surjective F := by
    intro a
    have he (z : T) : ∃ v : V, (f z).rangeRestrict v = a z ∧
        ∀ y : T,y ≠ z → (f y).rangeRestrict v = 0 := by
      obtain ⟨p,hp'⟩ := (a z).property
      have hp : (f z).rangeRestrict p = a z := Subtype.ext hp'
      obtain ⟨v,hv,hz,hy⟩ := h.split z z.property p (h.included p.property)
      refine ⟨⟨v,hv⟩,?_,?_⟩
      · rw [←hp]
        exact Subtype.ext (Ideal.Quotient.eq.mpr hz).symm
      · intro y hn
        exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
          (hy y y.property (fun hh => hn (Subtype.ext hh))))
    choose v hv hw using he
    refine ⟨∑ z : T,v z,?_⟩
    funext z
    change (f z).rangeRestrict _ = _
    rw [map_sum,sum_eq_single z]
    · exact hv _
    · exact fun y _ hn => hw _ _ (Ne.symm hn)
    · simp
  let _ : ∀ z : T, Module.Free E (LinearMap.range (f z)) := fun z => inferInstance
  let _ : ∀ z : T, Module.Finite E (LinearMap.range (f z)) := fun z => inferInstance
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype] at hh
  rw [←sum_coe_sort]
  exact hh
theorem Separates.one (h : Separates P J V T u t) {z : ι} (hz : z ∈ T)
    (hi : lands P J (u z) t ≤ I ⊔ thick (u z) (n+1)) :
    jetLength I J (u z) n ≤ spotRank P J V (u z) t := by
  let A := spot P J V (u z) t
  let B := (Ideal.Quotient.factorₐ E hi).toLinearMap.domRestrict (LinearMap.range A)
  have he : slot I J (u z) n ≤ LinearMap.range B := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨v,hv,he,_⟩ := h.split z hz p hp
    exact ⟨A.rangeRestrict ⟨v,hv⟩,(Ideal.Quotient.eq.mpr (hi he)).symm⟩
  exact (Submodule.finrank_mono he).trans B.finrank_range_le
end Dew71
end
end

/- AtlasDewSpotCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
def Sourced (P : Ideal (MvPolynomial σ E)) (x : σ → E) (d q t : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ E), L.length = d ∧
    (∀ g ∈ L,g ∈ thick x q) ∧ ∀ n, thick x t ≤ P ⊔ cutList L ⊔ thick x (n+1)
theorem cap_load {a : ι → ℚ} (h : ∀ z ∈ T,Cap (localSize P (u z)) d (a z)) :
    Cap (load P T u (fun _ => 1)) d (∑ z ∈ T,a z) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,by simp,?_⟩
    simp [load]
  | @insert z T hz ih =>
    rw [sum_insert hz]
    exact Cap.plus (fun n => by simp [load,hz]) (h z (mem_insert_self ..))
      (ih fun y hy => h y (mem_insert_of_mem hy)) le_rfl
variable [FiniteDimensional E V]
theorem Separates.cost (h : Separates P J V T u t)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d) (hJ : ¬ J ≤ P) (hq : 0 < q)
    (hs : ∀ z ∈ T,Sourced P (u z) d q t) :
    Cap (load P T u (fun _ => 1)) d
      (Module.finrank E V / ((q:ℚ)^d * (Nat.factorial d:ℚ))) := by
  let c (z : ι) := (spotRank P J V (u z) t:ℚ) / (q^d * (Nat.factorial d:ℚ))
  have hb : (∑ z ∈ T,c z) ≤
      Module.finrank E V / ((q:ℚ)^d * (Nat.factorial d:ℚ)) := by
    unfold c
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h.total
  refine cap_mono (cap_load ?_) (fun _ => le_rfl) hb
  intro z hz
  obtain ⟨L,hl,hg,he⟩ := hs z hz
  apply jet_parameters_full hp hd hJ hd' hq L hl hg
  refine ⟨Polynomial.C (spotRank P J V (u z) t:ℚ),by simp,by simp,?_⟩
  filter_upwards with n
  rw [Polynomial.eval_C]
  apply Nat.cast_le.mpr
  apply h.one hz
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  have hh := Ideal.mul_mono (he n) (le_refl J)
  rw [Ideal.sup_mul,Ideal.sup_mul] at hh
  exact hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) Ideal.mul_le_left)
end Dew71
end
end

/- AtlasDewReduced71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
theorem cutList_power {L : List (MvPolynomial σ E)} (h : 0 < L.length) (q : ℕ) :
    cutList L ^ (L.length*q) ≤ cutList (L.map (fun g => g^q)) := by
  induction L with
  | nil => simp at h
  | cons g L ih =>
    rw [List.map_cons,List.length_cons,Nat.succ_mul,add_comm,cutList,cutList]
    by_cases h' : L.length = 0
    · have hL := List.length_eq_zero_iff.mp h'
      subst L
      simp [cutList,Ideal.span_singleton_pow]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih (by omega)))
    rw [Ideal.span_singleton_pow]
theorem reduced_once (hA : A ≤ D) (h : D^(t+1) ≤ P ⊔ A*D^t ⊔ D^(t+2)) (i : ℕ) :
    D^(t+i) ≤ P ⊔ A^i ⊔ D^(t+i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : D^(t+i.succ) = D^(t+1) * D^i := by rw [←pow_add];congr 1;omega
    rw [he]
    have hh := Ideal.mul_mono h (le_refl (D^i))
    rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_add D t i,←pow_add D (t+2) i] at hh
    refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
      (le_sup_left.trans le_sup_left)) ?_) ?_)
    · have hu := Ideal.mul_mono (le_refl A) ih
      rw [Ideal.mul_sup,Ideal.mul_sup,←pow_succ'] at hu
      refine hu.trans (sup_le (sup_le (Ideal.mul_le_right.trans
        (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)) ?_)
      exact (Ideal.mul_mono hA (le_refl (D^(t+i+1)))).trans (by
        rw [←pow_succ',show t+i+1+1=t+i.succ+1 by omega];exact le_sup_right)
    · rw [show t+2+i=t+i.succ+1 by omega];exact le_sup_right
theorem thicken_lift (h : D^t ≤ A ⊔ D^(t+1)) (i : ℕ) : D^t ≤ A ⊔ D^i := by
  by_cases hi : i ≤ t
  · exact (Ideal.pow_le_pow_right hi).trans le_sup_right
  suffices ∀ j, D^t ≤ A ⊔ D^(t+j) from by simpa [Nat.add_sub_cancel' ((lt_of_not_ge hi).le)] using this (i-t)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := Ideal.mul_mono h (le_refl (D^j))
    rw [Ideal.sup_mul,←pow_add,←pow_add] at hh
    refine ih.trans (sup_le le_sup_left (hh.trans ?_))
    rw [show t+1+j=t+j.succ by omega]
    exact sup_le_sup Ideal.mul_le_left le_rfl
end Dew71
end
end

/- AtlasDewReducedBy71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def ReducedBy (P : Ideal (MvPolynomial σ E)) (x : σ → E) (d t : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ E),L.length = d ∧ cutList L ≤ thick x 1 ∧
    (thick x 1)^(t+1) ≤ P ⊔ cutList L * (thick x 1)^t ⊔ (thick x 1)^(t+2)
theorem cutList_sub {L : List (MvPolynomial σ E)} (h : cutList L ≤ A)
    {g : MvPolynomial σ E} (hg : g ∈ L) : g ∈ A := by
  induction L with
  | nil => simp at hg
  | cons g' L ih =>
    rw [cutList,sup_le_iff] at h
    rcases List.mem_cons.mp hg with he|hh
    · subst g'
      exact h.1 (Ideal.mem_span_singleton_self _)
    · exact ih h.2 hh
theorem ReducedBy.sourced (h : ReducedBy P x d t) (hd : 0 < d)
    (q : ℕ) {m : ℕ} (hm : t+d*q ≤ m) : Sourced P x d q m := by
  obtain ⟨L,rfl,hl,hred⟩ := h
  refine ⟨L.map (fun g => g^q),List.length_map _,?_,?_⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact thick_pow x q (Ideal.pow_mem_pow (cutList_sub hl hf) _)
  intro n
  have hh := reduced_once hl hred (L.length*q)
  rw [thick_eq_pow x m,thick_eq_pow x (n+1)]
  exact (Ideal.pow_le_pow_right hm).trans ((thicken_lift hh (n+1)).trans
    (sup_le_sup (sup_le_sup le_rfl (cutList_power hd q)) le_rfl))
end Dew71
end
end

/- AtlasDewSmaller71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {F : Type} [AddCommGroup F] [Module E F] {U : Submodule E F}
  [FiniteDimensional E U] {π : MvPolynomial σ E →ₗ[E] F}
theorem Separates.smaller (h : Separates P J V T u t)
    (hπ : LinearMap.ker π ≤ P.restrictScalars E)
    (hv : ∀ p ∈ V,π p ∈ U) :
    ∃ W : Submodule E (MvPolynomial σ E), FiniteDimensional E W ∧
      Module.finrank E W ≤ Module.finrank E U ∧ Separates P J W T u t := by
  let f := π.domRestrict V
  let hU : LinearMap.range f ≤ U := by
    rintro _ ⟨p,rfl⟩
    exact hv p p.property
  let _ := Submodule.finiteDimensional_of_le hU
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let w := V.subtype.comp g
  refine ⟨LinearMap.range w,inferInstance,w.finrank_range_le.trans
    (Submodule.finrank_mono hU),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact h.included (g p).property
  intro z hz p hp
  obtain ⟨v,hv,hz',hy⟩ := h.split z hz p hp
  let y := f.rangeRestrict ⟨v,hv⟩
  have hw : v-w y ∈ P := by
    apply hπ
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    have he : f.rangeRestrict (g y) = y := DFunLike.congr_fun hg y
    exact congrArg Subtype.val he.symm
  refine ⟨w y,LinearMap.mem_range_self _ _,?_,?_⟩
  · have hh := Ideal.add_mem (lands P J (u z) t) hz' (Ideal.mem_sup_left hw)
    rwa [sub_add_sub_cancel] at hh
  · intro z' hz' hn
    have hh := Ideal.sub_mem (lands P J (u z') t) (hy _ hz' hn) (Ideal.mem_sup_left hw)
    rwa [sub_sub_cancel] at hh
end Dew71
end
end

/- AtlasDewDensity71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
def Covered (P : Ideal (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E)
    (F : ℕ → ℕ) : Prop :=
  ∃ l : ℕ,∀ t n : ℕ,10*t+l ≤ n →
    ∃ (J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E)),
      ¬ J ≤ P ∧ FiniteDimensional E V ∧ Module.finrank E V ≤ F n ∧ Separates P J V T u t
theorem Covered.mass {F : ℕ → ℕ} (h : Covered P T u F)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d)
    (hs : ∀ z ∈ T,∃ t,ReducedBy P (u z) d t)
    (hF : Cap F d a) (hb : a*((10*d+1:ℕ):ℚ)^d < b*(d.factorial:ℚ)) :
    Cap (load P T u (fun _ => 1)) d b := by
  obtain ⟨l,hl⟩ := h
  let r := 10*d+1
  let c : ℚ := b*(d.factorial:ℚ)/(r:ℚ)^d
  have hr : 0 < r := Nat.succ_pos _
  have hc : a < c := (lt_div_iff₀ (by positivity : 0 < (r:ℚ)^d)).mpr hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hF.strict hc)
  choose! m hm using hs
  let L := T.sup m
  let q := 10*L+l+N+1
  have hq : 0 < q := Nat.succ_pos _
  have hq' : N ≤ r*q := (show N ≤ q by unfold q;omega).trans (Nat.le_mul_of_pos_left _ hr)
  have hq'' : 10*(L+d*q)+l ≤ r*q := by
    unfold r
    rw [add_mul,one_mul,mul_add,mul_assoc]
    unfold q
    omega
  obtain ⟨J,V,hJ,hV,hw,hsep⟩ := hl _ _ hq''
  have hrank := (hsep.cost hp hd hd' hJ hq (fun z hz =>
    (hm z hz).sourced hd' q (Nat.add_le_add_right (le_sup hz) _)))
  refine cap_mono hrank (fun _ => le_rfl) ?_
  rw [div_le_iff₀ (by positivity : 0 < (q:ℚ)^d * d.factorial)]
  refine (show (Module.finrank E V:ℚ) ≤ F (r*q) by exact_mod_cast hw).trans
    ((hN _ hq').le.trans (le_of_eq ?_))
  rw [Nat.cast_mul,mul_pow]
  unfold c
  have hR : (r:ℚ)^d ≠ 0 := by positivity
  field_simp
end Dew71
end
end

/- AtlasDewCoordinates71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def offset (x : σ → E) (i : σ) := MvPolynomial.X i - C (x i)
theorem offset_mem (x : σ → E) (i : σ) : offset x i ∈ thick x 1 := by
  rw [thick_one]
  simp [offset]
theorem point_le (h : ∀ i,offset x i ∈ A) : thick x 1 ≤ A := by
  have he (p : MvPolynomial σ E) : p - C (eval x p) ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul,eval_X,map_mul,show p*MvPolynomial.X i-C (eval x p)*C (x i) =
        (p-C (eval x p))*MvPolynomial.X i + C (eval x p)*offset x i by unfold offset;ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h i))
  intro p hp
  rw [thick_one,aeval_eq_eval] at hp
  simpa [hp] using he p
theorem linear_point (j : σ) (h : ∀ i,i ≠ j → offset x i ∈ A)
    (h₂ : (thick x 1)^2 ≤ A) (p : MvPolynomial σ E) :
    p-C (eval x p)-C (eval x (pderiv j p))*offset x j ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
      add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hx : offset x j * offset x i ∈ A := by
      apply h₂
      rw [sq]
      exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
    have h' : (p-C (eval x p))*MvPolynomial.X i -
        C (eval x (pderiv j p))*C (x i)*offset x j ∈ A := by
      have hh := Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X i) _ hp)
        (Ideal.mul_mem_left _ (C (eval x (pderiv j p))) hx)
      convert hh using 1
      unfold offset
      ring
    rw [map_mul,eval_X,map_mul,pderiv_mul]
    by_cases hi : i = j
    · subst i
      simpa only [pderiv_X_self,mul_one,map_add,map_mul,eval_X,
        add_mul,sub_mul] using (show
        p*MvPolynomial.X j-C (eval x p)*C (x j)-
          (C (eval x (pderiv j p))*C (x j)+C (eval x p))*offset x j ∈ A by
          convert h' using 1;unfold offset;ring)
    · rw [pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
      convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x p)) (h i hi)) using 1
      unfold offset
      ring
end Dew71
end
end

/- AtlasDewForms71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
def forms (V : Submodule E (MvPolynomial σ E)) := Ideal.span (↑V : Set (MvPolynomial σ E))
theorem forms_mem (h : g ∈ V) : g ∈ forms V := Ideal.subset_span h
theorem forms_le : forms V ≤ J ↔ V ≤ J.restrictScalars E :=
  Ideal.span_le
theorem forms_mono (h : V ≤ W) : forms V ≤ forms W :=
  forms_le.mpr fun _ hv => forms_mem (h hv)
theorem forms_mul (V W : Submodule E (MvPolynomial σ E)) :
    forms (V*W) = forms V * forms W := by
  refine le_antisymm (forms_le.mpr ?_) ?_
  · intro p hp
    change p ∈ forms V * forms W
    exact Submodule.mul_induction_on hp
      (fun a ha b hb => Ideal.mul_mem_mul (forms_mem ha) (forms_mem hb))
      (fun a b ha hb => Ideal.add_mem _ ha hb)
  · change Submodule.span (MvPolynomial σ E) (↑V : Set (MvPolynomial σ E)) *
      Submodule.span (MvPolynomial σ E) (↑W : Set (MvPolynomial σ E)) ≤ _
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact forms_mem (Submodule.mul_mem_mul ha hb)
theorem forms_pow (V : Submodule E (MvPolynomial σ E)) (n : ℕ) :
    forms (V^n) = forms V ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top]
    exact (Ideal.eq_top_iff_one _).mpr (forms_mem (Submodule.one_le.mp le_rfl))
  | succ n ih => rw [pow_succ,pow_succ,forms_mul,ih]
theorem forms_lift (x : σ → E) (h : g ∈ forms V) :
    ∃ v ∈ V,g-v ∈ thick x 1 * forms V := by
  induction h using Submodule.span_induction with
  | mem p hp => exact ⟨p,hp,by simp⟩
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨a,ha,hpa⟩ := hp
    obtain ⟨b,hb,hqb⟩ := hq
    exact ⟨a+b,add_mem ha hb,by rw [add_sub_add_comm];exact add_mem hpa hqb⟩
  | smul r p hp ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨eval x r • a,V.smul_mem _ ha,?_⟩
    have hr : r-C (eval x r) ∈ thick x 1 := by rw [thick_one,aeval_eq_eval];simp
    rw [smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq,
      show r*p-C (eval x r)*a=(r-C (eval x r))*p+C (eval x r)*(p-a) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hr hp) (Ideal.mul_mem_left _ _ he)
end Dew71
end
end

/- AtlasDewApprox71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {A' B' C' : Ideal (MvPolynomial σ E)}
structure LocalGen (P D A J : Ideal (MvPolynomial σ E)) : Prop where
  first : A ≤ P ⊔ J ⊔ D*A
  sub : J ≤ P ⊔ A
theorem below_mul (h : J ≤ P ⊔ A) (D : Ideal (MvPolynomial σ E)) :
    D*J ≤ P ⊔ D*A := by
  have hh := Ideal.mul_mono (le_refl D) h
  rw [Ideal.mul_sup] at hh
  exact hh.trans (sup_le_sup Ideal.mul_le_right le_rfl)
theorem LocalGen.refl (P D A : Ideal (MvPolynomial σ E)) : LocalGen P D A A :=
  ⟨le_sup_right.trans le_sup_left,le_sup_right⟩
theorem LocalGen.trans (h : LocalGen P D A' B') (g : LocalGen P D B' C') :
    LocalGen P D A' C' := by
  refine ⟨h.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
    (g.first.trans (sup_le le_sup_left ?_))) le_sup_right),
    g.sub.trans (sup_le le_sup_left h.sub)⟩
  exact (below_mul h.sub D).trans (sup_le_sup le_sup_left le_rfl)
theorem LocalGen.left (h : LocalGen P D A' B') (I : Ideal (MvPolynomial σ E)) :
    LocalGen P D (I*A') (I*B') := by
  have hh := Ideal.mul_mono (le_refl I) h.first
  rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm I D] at hh
  exact ⟨hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right le_rfl) le_rfl),
    below_mul h.sub I⟩
theorem LocalGen.right (h : LocalGen P D A' B') (I : Ideal (MvPolynomial σ E)) :
    LocalGen P D (A'*I) (B'*I) := by
  rw [mul_comm _ I,mul_comm _ I]
  exact h.left I
theorem LocalGen.mul (h : LocalGen P D A' B') (g : LocalGen P D I J) :
    LocalGen P D (A'*I) (B'*J) :=
  (h.right _).trans (g.left _)
theorem LocalGen.pow (h : LocalGen P D A' B') (r : ℕ) :
    LocalGen P D (A'^r) (B'^r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact LocalGen.refl ..
  | succ r ih => rw [pow_succ,pow_succ];exact ih.mul h
theorem LocalGen.layer (h : LocalGen P D (D*J^(l+1)) (A*J^l))
    (hn : l ≤ n) (r : ℕ) :
    LocalGen P D (D^r * J^(n+r)) (A^r * J^n) := by
  induction r with
  | zero => simp;exact LocalGen.refl ..
  | succ r ih =>
    have hr := h.right (D^r*J^(n+r-l))
    have e₁ : D*J^(l+1)*(D^r*J^(n+r-l)) = D^(r+1)*J^(n+r.succ) := by
      rw [mul_mul_mul_comm,←pow_succ',←pow_add,show l+1+(n+r-l)=n+r.succ by omega]
    have e₂ : A*J^l*(D^r*J^(n+r-l)) = A*(D^r*J^(n+r)) := by
      rw [mul_mul_mul_comm,←pow_add,show l+(n+r-l)=n+r by omega,mul_assoc]
    rw [e₁,e₂] at hr
    rw [pow_succ' A,mul_assoc A]
    exact hr.trans (ih.left A)
theorem LocalGen.lift (h : LocalGen P (thick x 1) A (forms W)) (hg : g ∈ A) :
    ∃ v ∈ W, g-v ∈ P ⊔ thick x 1 * A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (h.first hg)
  obtain ⟨p,hp,u,hu,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,hv,he⟩ := forms_lift x hu
  refine ⟨v,hv,?_⟩
  rw [show p+u+b-v=p+(u-v)+b by ring]
  exact add_mem (add_mem (Ideal.mem_sup_left hp) (below_mul h.sub _ he))
    (Ideal.mem_sup_right hb)
end Dew71
end
end

/- AtlasDewLayer71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
theorem below_product (h : I ≤ P ⊔ A') (h' : J ≤ P ⊔ B') :
    I * J ≤ P ⊔ A'*B' := by
  refine (below_mul h' _).trans (sup_le le_sup_left ?_)
  rw [mul_comm I,mul_comm A']
  exact below_mul h _
theorem below_power (h : I ≤ P ⊔ A') (r : ℕ) : I^r ≤ P ⊔ A'^r := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact le_sup_right
  | succ r ih => rw [pow_succ,pow_succ];exact below_product ih h
structure Layered (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset ι) (u : ι → σ → E) (z : ι) (l : ℕ)
    (U B : Submodule E (MvPolynomial σ E)) : Prop where
  small : U ≤ V
  large : B ≤ V^155610
  point : LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
  block : LocalGen P (thick (u z) 1) (forms V^155610) (forms B)
  rest : ∀ y ∈ T,y ≠ z → forms B ≤ lands P (forms V^155610) (u y) 17290
variable (h : Layered P V T u z l U B)
include h
theorem Layered.approx (hn : l + i + 155610*k ≤ n) :
    LocalGen P (thick (u z) 1) (thick (u z) 1 ^ i * forms V^n)
      (forms (U^i * V^(n-i-155610*k) * B^k)) := by
  have hh := (h.point.layer (n:=n-i-155610*k) (by omega) i).mul (h.block.pow k)
  rw [←pow_mul,mul_assoc,←pow_add,show n-i-155610*k+i+155610*k=n by omega] at hh
  rw [forms_mul,forms_mul,forms_pow,forms_pow,forms_pow]
  exact hh
theorem Layered.sub (hn : l + i + 155610*k ≤ n) :
    U^i * V^(n-i-155610*k) * B^k ≤ V^n := by
  have hh := mul_le_mul' (mul_le_mul' (pow_le_pow_left' h.small i)
    (le_refl (V^(n-i-155610*k)))) (pow_le_pow_left' h.large k)
  rwa [←pow_mul,←pow_add,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
theorem Layered.other (hn : l + i + 155610*k ≤ n) (ht : t ≤ 17290*k)
    (y : ι) (hy : y ∈ T) (h' : y ≠ z) :
    forms (U^i * V^(n-i-155610*k) * B^k) ≤ lands P (forms V^n) (u y) t := by
  have hb := below_power (h.rest y hy h') k
  rw [mul_pow,←pow_mul,thick_eq_pow (u y),←pow_mul,←thick_eq_pow] at hb
  have hs := forms_mono (mul_le_mul' (pow_le_pow_left' h.small i)
    (le_refl (V^(n-i-155610*k))))
  rw [←pow_add,forms_pow] at hs
  rw [forms_mul,forms_pow B]
  have hh := below_product (hs.trans (le_sup_right (a:=P))) hb
  rw [mul_left_comm,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
  exact hh.trans (sup_le_sup le_rfl (Ideal.mul_mono (thick_anti _ ht) le_rfl))
end Dew71
end
end

/- AtlasDewSeparation71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
theorem Layered.lift (h : Layered P V T u z l U B)
    (hn : l + t + 155610*k ≤ n) (ht : t ≤ 17290*k)
    (j : ℕ) (hi : i+j=t)
    (hg : g ∈ thick (u z) 1 ^ i * forms V^n) :
    ∃ p ∈ V^n,g-p ∈ lands P (forms V^n) (u z) t ∧
      ∀ y ∈ T,y ≠ z → p ∈ lands P (forms V^n) (u y) t := by
  induction j generalizing i g with
  | zero =>
    have he : i = t := by omega
    rw [he,←thick_eq_pow] at hg
    exact ⟨0,zero_mem _,by rw [sub_zero];exact Ideal.mem_sup_right hg,
      fun _ _ _ => zero_mem _⟩
  | succ j ih =>
    have hl : l+i+155610*k ≤ n := by omega
    obtain ⟨p,hp,he⟩ := (h.approx hl).lift hg
    rw [←mul_assoc,←pow_succ'] at he
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp he
    obtain ⟨w,hw,he',hy⟩ := ih (i:=i+1) (by omega) hb
    refine ⟨p+w,add_mem (h.sub hl hp) hw,?_,?_⟩
    · rw [←sub_sub,←hab,add_sub_assoc]
      exact add_mem (Ideal.mem_sup_left ha) he'
    · intro y hyt hyz
      exact add_mem (h.other hl ht y hyt hyz (forms_mem hp)) (hy y hyt hyz)
theorem Layered.separate (h : ∀ z ∈ T,∃ l U B,Layered P V T u z l U B) :
    ∃ L : ℕ,∀ t n : ℕ,10*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  choose! l U B h' using h
  let a := T.sup l
  refine ⟨a+155610,fun t n hn => ⟨forms_le.mp (forms_pow V n).le,?_⟩⟩
  intro z hz p hp
  let k := t/17290+1
  have ht : t ≤ 17290*k := by unfold k;omega
  have hl : l z ≤ a := le_sup hz
  have hk : l z+t+155610*k ≤ n := by
    have hv : 155610*k ≤ 9*t+155610 := by
      unfold k
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right ((show 155610*(t/17290) = 9*(17290*(t/17290))
        by rw [←mul_assoc,show 9*17290=155610 by decide]).trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))) _
    generalize (155610*k) = b at hv ⊢
    generalize (155610:ℕ) = c at hv hn
    omega
  have hh : p ∈ thick (u z) 1 ^ 0 * forms V ^ n := by simpa using hp
  exact (h' z hz).lift hk ht t (zero_add _) hh
end Dew71
end
end

/- AtlasDewPicks71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
theorem forms_span (f : Set (MvPolynomial σ E)) :
    forms (Submodule.span E f) = Ideal.span f := by
  exact le_antisymm (forms_le.mpr (Submodule.span_le.mpr Ideal.subset_span))
    (Ideal.span_le.mpr fun _ hp => forms_mem (Submodule.subset_span hp))
def picked (F : κ → MvPolynomial σ E) (s : Finset κ) (n : ℕ) :=
  {p | ∃ b ⊆ s,b.card=n ∧ (∏ i ∈ b,F i)=p}
def picks (F : κ → MvPolynomial σ E) (s : Finset κ) (n : ℕ) :=
  Submodule.span E (picked F s n)
theorem picks_sub (hF : ∀ i,F i ∈ V) (s : Finset κ) (n : ℕ) :
    picks F s n ≤ V^n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl,rfl⟩
  clear hb
  induction b using Finset.induction_on with
  | empty => simp [Submodule.one_le.mp (le_refl (1 : Submodule E (MvPolynomial σ E)))]
  | @insert i b hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Submodule.mul_mem_mul (hF _) ih
theorem picks_insert (he : e ∈ s) (n : ℕ) :
    Ideal.span {F e} * forms (picks F (s.erase e) n) ≤ forms (picks F s (n+1)) := by
  rw [picks,forms_span,picks,forms_span]
  change Submodule.span (MvPolynomial σ E) {F e} *
    Submodule.span (MvPolynomial σ E) _ ≤ _
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,p,⟨b,hb,rfl,rfl⟩,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp ha
  have hn : e ∉ b := fun h => notMem_erase _ _ (hb h)
  exact Ideal.subset_span ⟨insert e b,insert_subset he (hb.trans (erase_subset ..)),
    card_insert_of_notMem hn,prod_insert hn⟩
theorem pick_unit (F : κ → MvPolynomial σ E) (s : Finset κ) :
    forms (picks F s 0) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  exact forms_mem (Submodule.subset_span ⟨∅,empty_subset _,card_empty,prod_empty⟩)
end Dew71
end
end

/- AtlasDewPickGen71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
def siteIdeal (F : κ → MvPolynomial σ E) (s : Finset κ) := Ideal.span (F '' (s : Set κ))
theorem siteIdeal_mul (h : ∀ e ∈ s,Ideal.span {F e} * J ≤ A) :
    siteIdeal F s * J ≤ A := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    exact h i hi (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul];exact add_mem hp hq
  | smul r p _ hp => rw [smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hp
theorem picks_generate (hF : ∀ i,F i ∈ V)
    (h : ∀ c ⊆ s,s.card < c.card+n → forms V ≤ P ⊔ siteIdeal F c ⊔ D*forms V) :
    LocalGen P D (forms V ^ n) (forms (picks F s n)) := by
  refine ⟨?_,((forms_mono (picks_sub hF _ _)).trans (forms_pow V n).le).trans le_sup_right⟩
  induction n generalizing s with
  | zero => rw [pick_unit];simp
  | succ n ih =>
    have hh := Ideal.mul_mono (h s (Subset.refl _) (by omega)) (le_refl (forms V^n))
    rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_succ'] at hh
    refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
      (le_sup_left.trans le_sup_left)) ?_) le_sup_right)
    apply siteIdeal_mul
    intro i hi
    have hs : ∀ c ⊆ s.erase i,(s.erase i).card < c.card+n →
        forms V ≤ P ⊔ siteIdeal F c ⊔ D*forms V := by
      intro c hc hn
      rw [card_erase_of_mem hi] at hn
      exact h c (hc.trans (erase_subset ..)) (by omega)
    have hm := Ideal.mul_mono (le_refl (Ideal.span {F i})) (ih hs)
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm _ D] at hm
    refine hm.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right (picks_insert hi n)) ?_)
    rw [pow_succ']
    exact Ideal.mul_mono le_rfl (Ideal.mul_mono
      ((Ideal.span_singleton_le_iff_mem _).mpr (forms_mem (hF i))) le_rfl)
end Dew71
end
end

/- AtlasDewPickVanish71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
theorem product_vanish (hF : ∀ i,F i ∈ V) (h : ∀ i ∈ c,F i ∈ P ⊔ D * forms V)
    (b : Finset κ) :
    Ideal.span {∏ i ∈ b,F i} ≤ P ⊔ D^(b ∩ c).card * forms V^b.card := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert i b hi ih =>
    rw [prod_insert hi,←Ideal.span_singleton_mul_span_singleton,card_insert_of_notMem hi]
    by_cases hic : i ∈ c
    · have hn : i ∉ b ∩ c := fun h => hi (mem_inter.mp h).1
      rw [insert_inter_of_mem hic,card_insert_of_notMem hn,pow_succ',pow_succ' (forms V),
        mul_mul_mul_comm]
      exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr (h i hic)) ih
    · rw [insert_inter_of_notMem hic,pow_succ',mul_left_comm]
      exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_sup_right (forms_mem (hF _)))) ih
theorem picks_vanish (hF : ∀ i,F i ∈ V) (h : ∀ i ∈ c,F i ∈ P ⊔ D * forms V)
    (hb : ∀ b ⊆ s,b.card=n → t ≤ (b ∩ c).card) :
    forms (picks F s n) ≤ P ⊔ D^t * forms V^n := by
  rw [picks,forms_span,Ideal.span_le]
  rintro _ ⟨b,hs,rfl,rfl⟩
  apply (Ideal.span_singleton_le_iff_mem _).mp
  exact (product_vanish hF h b).trans (sup_le_sup le_rfl
    (Ideal.mul_mono (Ideal.pow_le_pow_right (hb b hs rfl)) le_rfl))
theorem siteIdeal_union (F : κ → MvPolynomial σ E) (s c : Finset κ) :
    siteIdeal F (s ∪ c) = siteIdeal F s ⊔ siteIdeal F c := by
  rw [siteIdeal,siteIdeal,siteIdeal,coe_union,Set.image_union,Ideal.span_union]
theorem omit_sites (h : forms V ≤ P ⊔ siteIdeal F (s ∪ c) ⊔ D*forms V)
    (hc : ∀ i ∈ c,F i ∈ P ⊔ D*forms V) :
    forms V ≤ P ⊔ siteIdeal F s ⊔ D*forms V := by
  have hh : siteIdeal F c ≤ P ⊔ D*forms V := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hc _ hi
  rw [siteIdeal_union,←sup_assoc] at h
  exact h.trans (sup_le (sup_le le_sup_left (hh.trans (sup_le_sup le_sup_left le_rfl)))
    le_sup_right)
end Dew71
end
end

/- AtlasDewSites71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
structure Sites (f : Family) (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset K) (u : K → σ → E) (F : I → MvPolynomial σ E) : Prop where
  labels : T ⊆ f.labels
  entry : ∀ i,F i ∈ V
  generate : ∀ z ∈ T,∀ c : Finset I,106532 ≤ c.card →
    forms V ≤ P ⊔ siteIdeal F c ⊔ thick (u z) 1*forms V
  dead : ∀ z ∈ T,∀ i ∈ f.misses z,F i ∈ P ⊔ thick (u z) 1*forms V
  point : ∀ z ∈ T,∃ l U,U ≤ V ∧
    LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
theorem Family.many_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hn : y ≠ z)
    (b : Finset I) (hb : b ⊆ f.hits z) (he : b.card=155610) :
    17290 ≤ (b ∩ f.misses y).card := by
  have hu : b ∩ f.hits y ⊆ f.hits z ∩ f.hits y := inter_subset_inter hb (Subset.refl _)
  have hh := (card_le_card hu).trans (f.pair_hits hz hy hn.symm)
  have ha := card_inter_add_card_sdiff b (f.hits y)
  rw [Family.misses,←sdiff_eq_inter_compl]
  omega
theorem Family.large_set (f : Family) (z : K) (c : Finset I) (hc : c ⊆ f.hits z)
    (hs : (f.hits z).card < c.card+155610) : 106532 ≤ (c ∪ f.misses z).card := by
  have hd : Disjoint c (f.hits z)ᶜ := Finset.disjoint_left.mpr fun _ hi hi' =>
    mem_compl.mp hi' (hc hi)
  rw [Family.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
  omega
theorem Sites.separate (h : Sites f P V T u F) :
    ∃ L : ℕ,∀ t n : ℕ,10*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  apply Layered.separate
  intro z hz
  obtain ⟨l,U,hu,hg⟩ := h.point z hz
  obtain ⟨n,hn⟩ : ∃ n : ℕ,n=155610 := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℕ,t=17290 := ⟨_,rfl⟩
  refine ⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
  · rw [←hn]
    exact picks_sub h.entry (f.hits z) n
  · rw [←hn]
    exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs =>
      omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa [←hn]))) (h.dead z hz)
  · intro y hy h'
    rw [←hn,←ht,lands,thick_eq_pow]
    exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
      (fun b hb he => by
        rw [ht]
        exact Family.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))
end Dew71
end
end

/- AtlasDewKnock71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
def Kills (J C A «Z» : Ideal R) : Prop := ∃ r : ℕ,A^(r+1)*«Z» ≤ C*J^r
theorem Kills.mono (h : Kills J C A «Z») (hF : F ≤ «Z») : Kills J C A F := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩
theorem knock (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
    (hF : A^(n+1)*F ≤ C*J^n) (m : ℕ) :
    A^(n+1+m)*«Z» ≤ C*J^(n+m) ⊔ B^m*(A^(n+1)*«Z») := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : A^(n+1+m.succ)*«Z» = (A^(n+1+m))*(A*«Z») := by
      rw [show n+1+m.succ=n+1+m+1 by omega,←mul_assoc,←pow_succ]
    rw [hv]
    have hh := Ideal.mul_mono (le_refl (A^(n+1+m))) hZ
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_comm _ C,mul_left_comm _ B,mul_left_comm _ J] at hh
    have h1 : A^(n+1+m) ≤ J^(n+m.succ) := by
      rw [show n+1+m=n+m.succ by omega]
      exact Ideal.pow_right_mono hA _
    refine hh.trans (sup_le (sup_le ((Ideal.mul_mono le_rfl h1).trans le_sup_left)
      ?_) ?_)
    · have h' := Ideal.mul_mono (le_refl B) ih
      rw [Ideal.mul_sup,mul_left_comm B C,←mul_assoc B (B^m),←pow_succ'] at h'
      rw [show n+m.succ=n+m+1 by omega,pow_succ' J]
      exact h'.trans (sup_le_sup (Ideal.mul_mono le_rfl (Ideal.mul_mono hB le_rfl)) le_rfl)
    · rw [pow_add A (n+1) m,mul_comm (A^(n+1)),mul_assoc (A^m)]
      have ht := Ideal.mul_mono (Ideal.pow_right_mono hA m) hF
      rw [mul_left_comm (J^m) C,mul_comm (J^m) (J^n),←pow_add] at ht
      have hu := Ideal.mul_mono (le_refl J) ht
      rw [mul_left_comm J C,←pow_succ'] at hu
      exact hu.trans le_sup_left
theorem Kills.add (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
    (hF : Kills J C A F) (hb : Kills J C B «Z») : Kills J C A «Z» := by
  obtain ⟨n,hn⟩ := hF
  obtain ⟨m,hm⟩ := hb
  refine ⟨n+(m+1),?_⟩
  rw [show n+(m+1)+1=n+1+(m+1) by omega]
  refine (knock hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
  have hh := Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
  rw [mul_assoc,mul_comm «Z»,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
  exact hh
end Dew71
end
end

/- AtlasDewFoldKills71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
theorem Kills.zero (J C A : Ideal R) : Kills J C A ⊥ :=
  ⟨0,by simp⟩
theorem Kills.bot (J C «Z» : Ideal R) : Kills J C ⊥ «Z» :=
  ⟨0,by simp⟩
theorem Kills.row (hA : A ≤ J) (h : A*«Z» ≤ C ⊔ J*F) (hF : Kills J C A F) :
    Kills J C A «Z» :=
  Kills.add hA (bot_le : (⊥ : Ideal R) ≤ J) (by simpa using h) hF (Kills.bot ..)
theorem Kills.of_linear (hA : A ≤ J) (hB : B ≤ J)
    (h : A*«Z» ≤ C ⊔ B*«Z») (hb : Kills J C B «Z») : Kills J C A «Z» :=
  Kills.add hA hB (by simpa using h) (Kills.zero ..) hb
theorem Kills.fold (hA : A ≤ J) (hB : B ≤ J)
    (h : Kills J (C ⊔ B*«Z») A «Z») (hb : Kills J C B «Z») : Kills J C A «Z» := by
  obtain ⟨r,hr⟩ := h
  have hA' : A^(r+1) ≤ J^(r+1) := Ideal.pow_right_mono hA _
  have hB' : B*J^r ≤ J^(r+1) := by rw [pow_succ'];exact Ideal.mul_mono hB le_rfl
  have hb' : Kills (J^(r+1)) (C*J^r) (B*J^r) «Z» := by
    obtain ⟨n,hn⟩ := hb
    refine ⟨n,?_⟩
    rw [mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
    have hh := Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
    rw [mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
      simp [mul_add,add_mul,add_comm,add_left_comm]] at hh
    exact hh
  rw [Ideal.sup_mul,mul_right_comm B] at hr
  obtain ⟨n,hn⟩ := Kills.of_linear hA' hB' hr hb'
  rw [←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
  refine ⟨r+(r+1)*n,?_⟩
  rw [show r+(r+1)*n+1=(r+1)*(n+1) by rw [mul_add,mul_one];omega]
  exact hn
end Dew71
end
end
end UnitFrost090

section UnitFrost091
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewConvolution71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
def rows (q : ℕ → R) (n : ℕ) := Ideal.span (q '' (Set.Iio n))
theorem row_mem (q : ℕ → R) (hi : i < n) : q i ∈ rows q n :=
  Ideal.subset_span ⟨i,hi,rfl⟩
theorem rows_le (hh : ∀ i,h i ∈ D) (n : ℕ) : rows h n ≤ D := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact hh i
theorem rows_zero (q : ℕ → R) : rows q 0 = ⊥ := by
  simp [rows]
def convolution (q h : ℕ → R) (n : ℕ) := ∑ i ∈ range (n+1),q i*h (n-i)
theorem edge (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hc : convolution q h (i+j) ∈ C) :
    q i*h j ∈ C ⊔ rows q i * D ⊔ J * rows h j := by
  let A := C ⊔ rows q i * D ⊔ J * rows h j
  have hs : ∑ a ∈ (range (i+j+1)).erase i,q a*h (i+j-a) ∈ A := by
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have hm := mem_range.mp ha
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_mul
        (row_mem q hl) (hh _)))
    · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
  have hu : convolution q h (i+j) ∈ A := Ideal.mem_sup_left (Ideal.mem_sup_left hc)
  rw [convolution,←sum_erase_add _ _ (show i ∈ range (i+j+1) from mem_range.mpr (by omega)),
    Nat.add_sub_cancel_left] at hu
  exact (add_mem_cancel_left hs).mp hu
theorem row_product (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hc : convolution q h (i+j) ∈ C) :
    rows q (i+1)*rows h (j+1) ≤ C ⊔ rows q i * D ⊔ J * rows h j := by
  change Submodule.span R (q '' (Set.Iio _)) * Submodule.span R (h '' (Set.Iio _)) ≤ _
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change a < i+1 at ha
  change b < j+1 at hb
  by_cases h1 : a = i
  · subst a
    by_cases h2 : b = j
    · subst b
      exact edge hq hh hc
    · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right
      (Ideal.mul_mem_mul (row_mem q (by omega)) (hh _)))
end Dew71
end
end

/- AtlasDewRowKill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
theorem Kills.extend (hA : A ≤ J) (hD : D ≤ «Z» ⊔ F) (hF : J*F ≤ C)
    (h : Kills J C A «Z») : Kills J C A D := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,(Ideal.mul_mono le_rfl hD).trans ?_⟩
  rw [Ideal.mul_sup]
  refine sup_le hr ?_
  have hh := Ideal.mul_mono (Ideal.pow_right_mono hA (r+1)) (le_refl F)
  rw [pow_succ' J,mul_right_comm J] at hh
  exact hh.trans (Ideal.mul_mono hF le_rfl)
theorem rows_kill (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hd : D ≤ rows h m ⊔ F) (hf : J*F ≤ C)
    (hc : ∀ i<n,∀ j<m,convolution q h (i+j) ∈ C) :
    Kills J C (rows q n) D := by
  induction n with
  | zero => rw [rows_zero];exact Kills.bot ..
  | succ n ih =>
    have hN := ih (fun i hi => hc i (by omega))
    apply Kills.fold (rows_le hq _) (rows_le hq _) _ hN
    apply Kills.extend (rows_le hq _) hd (hf.trans le_sup_left)
    suffices ∀ j ≤ m,Kills J (C ⊔ rows q n*D) (rows q (n+1)) (rows h j)
        from this m le_rfl
    intro j hj
    induction j with
    | zero => rw [rows_zero];exact Kills.zero ..
    | succ j ih =>
      exact Kills.row (rows_le hq _) (row_product hq hh (hc _ (by omega) _ hj))
        (ih (by omega))
end Dew71
end
end

/- AtlasDewContactPoint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {Q H : ℕ → MvPolynomial σ E}
theorem contact_point (hq : ∀ i,Q i ∈ J) (hh : ∀ i,H i ∈ D)
    (hd : D ≤ rows H 4 ⊔ (P ⊔ D^2)) (hj : J ≤ P ⊔ rows Q n ⊔ D*J)
    (hi : I ≤ P ⊔ D*J)
    (hc : ∀ i<n,∀ j<4,convolution Q H (i+j) ∈ P ⊔ I ⊔ D^2*J) :
    ∃ l : ℕ, LocalGen P D (D*J^(l+1)) (I*J^l) := by
  have hf : J*(P ⊔ D^2) ≤ P ⊔ I ⊔ D^2*J := by
    rw [Ideal.mul_sup,mul_comm J (D^2)]
    exact sup_le_sup (Ideal.mul_le_right.trans le_sup_left) le_rfl
  obtain ⟨l,hl⟩ := rows_kill hq hh hd hf hc
  have hgen : LocalGen P D J (rows Q n) :=
    ⟨hj,(rows_le hq _).trans le_sup_right⟩
  have he := (hgen.pow (l+1)).left D
  rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc (D^2),←pow_succ',sq D,
    mul_assoc D,mul_comm _ D] at hl
  refine ⟨l,?_,?_⟩
  · refine he.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
    exact hl.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) le_rfl)
  · have hv := below_mul hi (J^l)
    rw [mul_comm _ I,mul_left_comm _ D,←pow_succ] at hv
    exact hv
end Dew71
end
end

/- AtlasDewEvalCoeff71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}
theorem eval_in_space (h : ∀ i,p.coeff i ∈ V) (c : E) :
    eval (MvPolynomial.C c) p ∈ V := by
  rw [eval_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  rw [←map_pow,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
  exact V.smul_mem _ (h _)
theorem eval_in_ideal (h : ∀ i,p.coeff i ∈ J) (c : E) :
    eval (MvPolynomial.C c) p ∈ J := by
  rw [eval_eq_sum_range]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (h _)
theorem eval_generates {κ : Type} {a : κ → E} {s : Finset κ}
    (ha : Function.Injective a) (hs : p.natDegree < s.card) (i : ℕ) :
    p.coeff i ∈ siteIdeal (fun j => eval (MvPolynomial.C (a j)) p) s := by
  let W := (siteIdeal (fun j => eval (MvPolynomial.C (a j)) p) s).restrictScalars E
  change p.coeff i ∈ W
  by_contra hi
  obtain ⟨L,hL,hL'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  let Q := ofFn s.card (fun j => L (p.coeff j))
  have hQ : Q.natDegree < s.card := ofFn_natDegree_lt (by omega) _
  have hco (j : ℕ) (hj : j < s.card) : Q.coeff j = L (p.coeff j) :=
    ofFn_coeff_eq_val_of_lt _ hj
  have hv (j : κ) (hj : j ∈ s) : eval (a j) Q = 0 := by
    have hx : eval (MvPolynomial.C (a j)) p ∈ W := Ideal.subset_span ⟨j,hj,rfl⟩
    have he : L (eval (MvPolynomial.C (a j)) p) = 0 := by
      rw [←Submodule.mem_bot (R:=E),←hL']
      exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
    rw [eval_eq_sum_range' hs,map_sum] at he
    rw [eval_eq_sum_range' hQ,←he]
    apply sum_congr rfl
    intro l hl
    rw [hco l (mem_range.mp hl),←map_pow,mul_comm (p.coeff _),
      ←MvPolynomial.algebraMap_eq,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have hne : Q ≠ 0 := by
    intro he
    apply hL
    have hi' : i < s.card := by
      by_contra! h
      exact hL (by rw [coeff_eq_zero_of_natDegree_lt (hs.trans_le h),map_zero])
    rw [←hco i hi',he,coeff_zero]
  exact hQ.not_ge (card_le_natDegree_of_injOn_of_eval_eq_zero hne ha.injOn hv)
theorem convolution_coeff {R : Type} [CommRing R] (P Q : Polynomial R) (i : ℕ) :
    (P*Q).coeff i = convolution P.coeff Q.coeff i := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl
end Dew71
end
end

/- AtlasDewPalette71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}
def pool (p q : Polynomial (MvPolynomial σ E)) :=
  Submodule.span E (Set.range p.coeff ∪ Set.range q.coeff)
def wrong (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :=
  p-q*w.map MvPolynomial.C
def palette (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :=
  Submodule.span E (Set.range (wrong p q w).coeff)
theorem pool_left (p q : Polynomial (MvPolynomial σ E)) (i : ℕ) :
    p.coeff i ∈ pool p q := Submodule.subset_span (Or.inl ⟨i,rfl⟩)
theorem pool_right (p q : Polynomial (MvPolynomial σ E)) (i : ℕ) :
    q.coeff i ∈ pool p q := Submodule.subset_span (Or.inr ⟨i,rfl⟩)
theorem wrong_mem (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) (i : ℕ) :
    (wrong p q w).coeff i ∈ pool p q := by
  rw [wrong,coeff_sub,coeff_mul]
  apply sub_mem (pool_left _ _ _)
  apply Submodule.sum_mem
  intro a _
  rw [coeff_map,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
  exact (pool p q).smul_mem _ (pool_right _ _ _)
theorem wrong_sub (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :
    palette p q w ≤ pool p q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact wrong_mem p q w i
theorem palette_le {w : Polynomial E} :
    forms (palette p q w) ≤ J ↔ ∀ i,(wrong p q w).coeff i ∈ J := by
  rw [palette,forms_span,Ideal.span_le,Set.range_subset_iff]
  rfl
theorem pool_generate (hp : ∀ i,(wrong p q w).coeff i ∈ J)
    (hq : ∀ i,q.coeff i ∈ A) : forms (pool p q) ≤ J ⊔ A := by
  rw [pool,forms_span,Ideal.span_le,Set.union_subset_iff,Set.range_subset_iff,Set.range_subset_iff]
  refine ⟨fun i => ?_,fun i => Ideal.mem_sup_right (hq i)⟩
  refine Submodule.mem_sup.mpr ⟨_,hp i, (q*w.map MvPolynomial.C).coeff i,?_,?_⟩
  · rw [coeff_mul]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hq _)
  · rw [wrong,coeff_sub,sub_add_cancel]
theorem pool_residue (hp : ∀ i,(wrong p q w).coeff i ∈ P ⊔ D*forms (pool p q))
    (hq : ∀ i,q.coeff i ∈ A) : forms (pool p q) ≤ P ⊔ A ⊔ D*forms (pool p q) := by
  rw [sup_right_comm]
  exact pool_generate hp hq
end Dew71
end
end

/- AtlasDewLocalData71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}
variable {L : MvPolynomial σ E} {H : ℕ → MvPolynomial σ E}
structure LocalData (P : Ideal (MvPolynomial σ E)) (x : σ → E)
    (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E)
    (L : MvPolynomial σ E) (H : ℕ → MvPolynomial σ E) (n : ℕ) : Prop where
  small : q.natDegree ≤ 106531
  bound : (wrong p q w).natDegree < n
  long : 106535 ≤ n
  live : MvPolynomial.eval x L ≠ 0
  vanish : ∀ i,H i ∈ thick x 1
  cover : thick x 1 ≤ rows H 4 ⊔ (P ⊔ (thick x 1)^2)
  clear : ∀ i<n,L*(wrong p q w).coeff i - convolution q.coeff H i ∈ P
theorem cancel_at (hL : MvPolynomial.eval x L ≠ 0)
    (hg : g ∈ J) (he : L*g ∈ P ⊔ thick x 1 * J) :
    g ∈ P ⊔ thick x 1 * J := by
  let c : MvPolynomial σ E := MvPolynomial.C ((MvPolynomial.eval x L)⁻¹)
  have hc : 1-c*L ∈ thick x 1 := by
    rw [thick_one,MvPolynomial.aeval_eq_eval]
    simp [c,hL]
  have hh := add_mem (Ideal.mul_mem_left _ c he)
    (Ideal.mem_sup_right (Ideal.mul_mem_mul hc hg))
  rwa [sub_mul,one_mul,mul_assoc,add_comm,sub_add_cancel] at hh
section
variable (h : LocalData P x p q w L H n)
include h
theorem LocalData.inside (i : ℕ) :
    (wrong p q w).coeff i ∈ P ⊔ thick x 1 * forms (pool p q) := by
  by_cases hi : i<n
  · apply cancel_at h.live (forms_mem (wrong_mem p q w i))
    have hc : convolution q.coeff H i ∈ thick x 1 * forms (pool p q) := by
      rw [mul_comm]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul
        (forms_mem (pool_right p q j)) (h.vanish _)
    exact Submodule.mem_sup.mpr ⟨_,h.clear i hi,_,hc,sub_add_cancel _ _⟩
  rw [coeff_eq_zero_of_natDegree_lt (h.bound.trans_le (le_of_not_gt hi))]
  exact zero_mem _
theorem LocalData.point :
    ∃ l U,U ≤ pool p q ∧ LocalGen P (thick x 1)
      (thick x 1*forms (pool p q)^(l+1)) (forms U*forms (pool p q)^l) := by
  have hr (i : ℕ) : q.coeff i ∈ rows q.coeff 106532 := by
    by_cases hi : i < 106532
    · exact row_mem _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by have := h.small;omega)]
    exact zero_mem _
  have hh := pool_residue h.inside hr
  obtain ⟨l,hl⟩ := contact_point (fun i => forms_mem (pool_right p q i))
    h.vanish h.cover hh (palette_le.mpr h.inside)
    (fun i hi j hj => by
      have ht : i+j<n := by have := h.long;omega
      apply Ideal.mem_sup_left
      have hm : (wrong p q w).coeff (i+j) ∈ forms (palette p q w) :=
        forms_mem (Submodule.subset_span ⟨_,rfl⟩)
      have he : L*(wrong p q w).coeff (i+j) - (L*(wrong p q w).coeff (i+j)-convolution q.coeff H (i+j)) ∈ P ⊔ forms (palette p q w) := sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ L hm))
        (Ideal.mem_sup_left (h.clear _ ht))
      rwa [sub_sub_cancel] at he)
  exact ⟨l,_,wrong_sub p q w,hl⟩
end
variable {ρ : K →+* E} {v : E}
def gridValue (ρ : K →+* E) (v : E) (q : Polynomial (MvPolynomial σ E)) (i : I) :=
  eval (MvPolynomial.C (nodeAt ρ v i)) q
theorem local_dead
    (h : LocalData P x p q (translate ρ v (f.g z)) L H n)
    (i : I) (hi : i ∈ f.misses z)
    (hc : gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    gridValue ρ v q i ∈ P ⊔ thick x 1*forms (pool p q) := by
  let a := ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
  have ha : a ≠ 0 := sub_ne_zero.mpr fun h' =>
    f.mem_misses.mp hi (ρ.injective h'.symm)
  have he := eval_in_ideal h.inside (nodeAt ρ v i)
  rw [wrong,eval_sub,eval_mul,eval_map_apply,nodeAt,translate_eval] at he
  have hh : gridValue ρ v q i * MvPolynomial.C a ∈ P ⊔ thick x 1*forms (pool p q) := by
    have ht := sub_mem he (Ideal.mem_sup_left hc)
    simp only [gridValue,nodeAt] at ht ⊢
    unfold a
    rw [map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
    rwa [sub_sub_sub_cancel_left] at ht
  have hu := Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
  rwa [mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu
theorem local_sites (ht : T ⊆ f.labels)
    (hh : ∀ z ∈ T,∃ L H,LocalData P (u z) p q (translate ρ v (f.g z)) L H n)
    (hc : ∀ i,gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    Sites f P (pool p q) T u (gridValue ρ v q) := by
  refine ⟨ht,fun i => eval_in_space (pool_right p q) _,?_,?_,?_⟩
  · intro z hz c hc
    obtain ⟨L,H,h⟩ := hh z hz
    have hd : q.natDegree < c.card := lt_of_le_of_lt h.small hc
    exact pool_residue h.inside (eval_generates (nodeAt_inj ρ v) hd)
  · intro z hz i hi
    obtain ⟨L,H,h⟩ := hh z hz
    exact local_dead h i hi (hc i)
  · intro z hz
    obtain ⟨L,H,h⟩ := hh z hz
    exact h.point
variable [Fintype σ] {G : Type} [Field G] {π : MvPolynomial σ E →+* G}
  {M : Motion E σ} {d : Derivation ℤ E E}
def rawError (M : Motion E σ) (d : Derivation ℤ E E) (w : Polynomial E)
    (n i : ℕ) : MvPolynomial σ E :=
  if i < n then M.D^(n-i) * M.flow d i - M.D^n * MvPolynomial.C (w.coeff i) else 0
theorem rawError_zero (hw : ∀ i<n,
    MvPolynomial.eval x (M.flow d i) = (MvPolynomial.eval x M.D)^i * w.coeff i)
    (i : ℕ) : rawError M d w n i ∈ thick x 1 := by
  unfold rawError
  split_ifs with hi
  · rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,map_mul,map_mul,map_pow,map_pow,
      MvPolynomial.eval_C,hw i hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,sub_self]
  · exact zero_mem _
theorem rawError_image (hd : π M.D ≠ 0) (w : Polynomial E)
    (i : ℕ) (hi : i < n) :
    π (rawError M d w n i) = (π M.D)^n *
      ((unwind π M.D (M.flow d) n).coeff i - π (MvPolynomial.C (w.coeff i))) := by
  rw [rawError,ite_eq_left hi,map_sub,map_mul,map_pow,map_mul,map_pow,
    unwind_coeff hd (M.flow d) _ hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,mul_sub]
theorem cleared_convolution (hd : π M.D ≠ 0) (w : Polynomial E) (i : ℕ) (hi : i < n)
    (h : π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i) :
    M.D^n * (wrong p q w).coeff i -
      convolution q.coeff (rawError M d w n) i ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,sub_eq_zero,map_mul,map_pow,wrong,coeff_sub,map_sub,h,
    convolution_coeff,convolution_coeff,convolution,convolution,convolution,map_sum,map_sum,
    ←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_mul,map_mul,rawError_image hd w _ (by omega : i-j<n),coeff_map,coeff_map]
  ring
structure CoveredRows (P : Ideal (MvPolynomial σ E)) (x : σ → E)
    (M : Motion E σ) (d : Derivation ℤ E E) (w : Polynomial E) (n : ℕ) : Prop where
  enough : thick x 1 ≤ rows (rawError M d w n) 4 ⊔ (P ⊔ (thick x 1)^2)
theorem at_regular (hM : M.Regular d x) (hd : π M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i * w.coeff i)
    (hc : CoveredRows (RingHom.ker π) x M d w n)
    (h : ∀ i<n,π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i)
    (hp : p.natDegree ≤ 242912) (hq : q.natDegree ≤ 106531) (hw' : w.natDegree ≤ 136544)
    (hn : 243075 < n) :
    LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n := by
  refine ⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi =>
    cleared_convolution hd w i hi (h i hi)⟩
  · have h' : (w.map (MvPolynomial.C (σ:=σ))).natDegree ≤ 136544 := (natDegree_map_le ..).trans hw'
    exact (natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
      ((natDegree_mul_le ..).trans_lt (by omega)))
  · rw [map_pow]
    exact pow_ne_zero _ hM.unit
end Dew71
end
end

/- AtlasDewObserve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}
variable {δ : Derivation ℤ G G} {a₀ : Fin 3}
theorem Orbit.recovers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (i : ℕ) (hi : i<n) :
    δ^[i] (π (MvPolynomial.X M.value)) =
      (i.factorial:G)*(unwind π M.D (M.flow d) n).coeff i := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply,coeff_zero_eq_eval_zero,unwind_value _ _ _ hi,
      Motion.flow,Nat.factorial_zero,Nat.cast_one,one_mul]
  | succ i ih =>
    have hh := Horizontal.recurrence.mp (h.horizontal hc) i (by omega)
    rw [Function.iterate_succ_apply',ih (by omega),Derivation.leibniz,
      Derivation.map_natCast,hh,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
    ring
theorem Orbit.observed (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hi : a₀.val < n)
    (ho : π (MvPolynomial.X a₀) = δ^[a₀.val] (π (MvPolynomial.X M.value)))
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i) :
    offset x a₀ ∈ rows (rawError M d w n) 4 ⊔ (RingHom.ker π ⊔ (thick x 1)^2) := by
  let c := MvPolynomial.C (σ:=Fin 3) (a₀.val.factorial:E)
  let p := M.D^n * MvPolynomial.X a₀ - c*(M.D^(n-a₀.val)*M.flow d a₀.val)
  have hp : p ∈ RingHom.ker π := by
    have he : π c = (a₀.val.factorial:G) := by
      unfold c
      rw [map_natCast,map_natCast]
    rw [RingHom.mem_ker]
    unfold p
    rw [map_sub,map_mul,map_pow,map_mul,he,map_mul,map_pow,
      unwind_coeff h.denom (M.flow d) _ hi,←mul_assoc ((π M.D)^(n-a₀.val)),
      ←pow_add,Nat.sub_add_cancel hi.le,ho,h.recovers hc _ hi,sub_eq_zero]
    ring
  have hv : MvPolynomial.eval x p = 0 := by
    rw [←MvPolynomial.aeval_eq_eval];exact hx p hp
  have he : x a₀ = (a₀.val.factorial:E)*w.coeff a₀.val := by
    unfold p c at hv
    rw [map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,MvPolynomial.eval_X,
      MvPolynomial.eval_C,hw _ hi,←mul_assoc ((MvPolynomial.eval x M.D)^(n-a₀.val)),
      ←pow_add,Nat.sub_add_cancel hi.le,mul_left_comm (a₀.val.factorial:E),sub_eq_zero] at hv
    exact mul_left_cancel₀ (pow_ne_zero _ hu) hv
  rw [←sup_assoc,sq]
  apply cancel_at (L:=M.D^n) (by rw [map_pow];exact pow_ne_zero _ hu) (offset_mem _ _)
  apply Ideal.mem_sup_left
  rw [show M.D^n * offset x a₀ = c*rawError M d w n a₀.val+p by
    unfold offset p c; rw [rawError,ite_eq_left hi,he,map_mul];ring]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (row_mem _ (lt_trans a₀.isLt (by decide : 3<4)))))
    (Ideal.mem_sup_right hp)
def Sees (π : MvPolynomial (Fin 3) E →+* G) (M : Motion E (Fin 3))
    (δ : Derivation ℤ G G) (x : Fin 3 → E) : Prop :=
  ∀ A : Ideal (MvPolynomial (Fin 3) E), RingHom.ker π ≤ A → (thick x 1)^2 ≤ A →
    (∀ i : Fin 3,π (MvPolynomial.X i) = δ^[i.val] (π (MvPolynomial.X M.value)) →
      offset x i ∈ A) → thick x 1 ≤ A
theorem Orbit.covers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hn : 4 ≤ n)
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i)
    (hs : Sees π M δ x) : CoveredRows (RingHom.ker π) x M d w n :=
  ⟨hs _ (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
    (fun i hi => h.observed hc (i.isLt.trans_le (by omega)) hi hx hu hw)⟩
end Dew71
end
end

/- AtlasDewLiftPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}
variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}
theorem Fractions.finite_set (h : Fractions π) (s : Finset G) :
    ∃ c : G,c ≠ 0 ∧ ∀ a ∈ s,∃ p,π p=c*a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,hs⟩ := ih
    obtain ⟨p,q,hq,hp⟩ := h a
    obtain ⟨e,b,hb,he⟩ := h c
    refine ⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨e*p,by rw [map_mul,he,hp];ring⟩
    obtain ⟨r,hr⟩ := hs x hx
    exact ⟨b*r*q,by rw [map_mul,map_mul,hr];ring⟩
theorem lift_poly (h : ∀ a ∈ A₀.support.image A₀.coeff, ∃ p, π p = c₀*a) :
    ∃ p : Polynomial (MvPolynomial (Fin 3) E), p.natDegree ≤ A₀.natDegree ∧
      p.map π = C c₀*A₀ := by
  choose! q hq using h
  let p := ∑ i ∈ A₀.support, monomial i (q (A₀.coeff i))
  refine ⟨p,?_,?_⟩
  · unfold p
    apply natDegree_sum_le_of_forall_le
    exact fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
  ext i
  rw [coeff_map,coeff_C_mul]
  unfold p
  rw [finsetSum_coeff]
  by_cases hi : i ∈ A₀.support
  · rw [sum_eq_single_of_mem i hi]
    · rw [coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
    · exact fun j _ hj => by rw [coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
  · rw [sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
    intro j hj
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he : j = i => hi (he ▸ hj))]
structure LiftsPair (π : MvPolynomial (Fin 3) E →+* G)
    (p q : Polynomial (MvPolynomial (Fin 3) E)) (A B : Polynomial G) (c : G) : Prop where
  unit : c ≠ 0
  left : p.map π = C c * A
  right : q.map π = C c * B
  psize : p.natDegree ≤ A.natDegree
  qsize : q.natDegree ≤ B.natDegree
theorem Fractions.lifts_pair (h : Fractions π) (A B : Polynomial G) :
    ∃ p q c,LiftsPair π p q A B c := by
  obtain ⟨c,hc,he⟩ := h.finite_set (A.support.image A.coeff ∪ B.support.image B.coeff)
  obtain ⟨p,hp,hp'⟩ := lift_poly (A₀:=A) (fun _ hx => he _ (mem_union_left _ hx))
  obtain ⟨q,hq,hq'⟩ := lift_poly (A₀:=B) (fun _ hx => he _ (mem_union_right _ hx))
  exact ⟨p,q,c,hc,hp',hq',hp,hq⟩
namespace Reconstruction
variable (r : Reconstruction π b ρ v M d n s)
def tp := taylor (baseMap π v) r.num
def tq := taylor (baseMap π v) r.den
theorem shifted_contact :
    Polynomial.X^n ∣ r.tp - r.tq * unwind π M.D (M.flow d) n := by
  let U := unwind π M.D (M.flow d) n
  have hh : r.tp - r.tq * U = C r.pair.A.leadingCoeff⁻¹ *
      (row π ρ v U b.P b.Q*r.pair.A + row π ρ v U b.R b.S*r.pair.B) := by
    simp only [tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
      map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
      Polynomial.map_map]
    ring
  exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.contact _
theorem shifted_grid (i : I) :
    eval (baseMap π (nodeAt ρ v i)) r.tp =
      eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) := by
  simp only [tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
  change eval (((baseMap π).comp ρ) (P1.node i)) _ =
    eval (((baseMap π).comp ρ) (P1.node i)) _ * ((baseMap π).comp ρ) (f.r i)
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
    b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
  ring
theorem lifted_contact (h : LiftsPair π p q r.tp r.tq c₀) (i : ℕ) (hi : i < n) :
    π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i := by
  have he := Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
  rw [coeff_sub,sub_eq_zero] at he
  rw [←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem lifted_grid (h : LiftsPair π p q r.tp r.tq c₀) (i : I) :
    gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
    h.left,h.right,eval_mul,eval_mul,eval_C]
  change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
    c₀*eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) = 0
  rw [r.shifted_grid,mul_assoc,sub_self]
theorem sites {a₀ : Fin 3} (h : LiftsPair π p q r.tp r.tq c₀)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 2*f.gap) (hn : 243075 < n) :
    Sites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q) := by
  have hphy := r.physical hjet.constant hjet.unit hjet.fresh (by omega : 0<n) hs
  have hp : p.natDegree ≤ 242912 := h.psize.trans (by rw [tp,natDegree_taylor];exact hphy.num)
  have hq : q.natDegree ≤ 106531 := h.qsize.trans (by rw [tq,natDegree_taylor];exact hphy.den)
  apply local_sites (n:=n) hjet.inside _ (r.lifted_grid h)
  intro z hz
  have hw := (hreg z hz).run (fun i => (translate ρ v (f.g z)).coeff i)
    (by rw [hval];exact hjet.init _ hz)
    (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
  have ho := r.orbit.covers hjet.char (by omega : 4 ≤ n) (hx _ hz)
    (hreg z hz).unit hw (hsee _ hz)
  have hw' : (translate ρ v (f.g z)).natDegree ≤ 136544 := by
    rw [translate,natDegree_taylor]
    exact (natDegree_map_le ..).trans (f.tight (hjet.inside hz))
  exact ⟨_,_,at_regular (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩
end Reconstruction
end Dew71
end
end

/- AtlasDewWidth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}
variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {W : Submodule E G}
theorem coeff_rank_tower (k E : Type) [Field k] [Field E] [Algebra k E]
    [Algebra k G] [Algebra E G] [IsScalarTower k E G] (A B : Polynomial G) (n : ℕ) :
    Module.finrank E ↥(tableSpace E A B ^ n : Submodule E G) ≤ coeffRank k A B n := by
  rw [coeffRank,tableSpace,tableSpace,Submodule.span_pow,Submodule.span_pow]
  apply Submodule.finrank_span_le_finrank_span
  induction n with
  | zero => rw [pow_zero];exact Set.finite_singleton _
  | succ n ih => rw [pow_succ];exact ih.mul (finite_entries A B)
theorem powered_image
    (θ : MvPolynomial (Fin 3) E →ₐ[E] G) (c : G)
    (h : ∀ p ∈ V,c*θ p ∈ W) (n : ℕ) :
    ∀ p ∈ V^n,c^n*θ p ∈ W^n := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero] at hp
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hp
    rw [pow_zero,pow_zero,one_mul,θ.commutes]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [pow_succ,pow_succ,map_mul,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (ih _ ha) (h _ hb)
    · rw [map_add,mul_add];exact add_mem ha hb
theorem holds_mix (h : ∀ i,A₀.coeff i ∈ W)
    (v : Polynomial E) (i : ℕ) :
    ((v.map (algebraMap E G))*A₀).coeff i ∈ W := by
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro j _
  rw [coeff_map,←Algebra.smul_def]
  exact W.smul_mem _ (h _)
theorem holds_taylor (h : ∀ i,A₀.coeff i ∈ W) (v : E) (i : ℕ) :
    (taylor (algebraMap E G v) A₀).coeff i ∈ W := by
  rw [taylor_coeff,eval_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  rw [hasseDeriv_coeff,←map_pow,mul_comm,←Algebra.smul_def]
  apply W.smul_mem
  rw [←map_natCast (algebraMap E G),←Algebra.smul_def]
  exact W.smul_mem _ (h _)
theorem mix_in_table (A B : Polynomial G) (p q : Polynomial K)
    (ρ : K →+* E) (v : E) (i : ℕ) :
    (taylor (algebraMap E G v)
      (p.map ((algebraMap E G).comp ρ)*A + q.map ((algebraMap E G).comp ρ)*B)).coeff i ∈
      tableSpace E A B := by
  apply holds_taylor
  intro j
  rw [coeff_add,←Polynomial.map_map,←Polynomial.map_map]
  exact add_mem (holds_mix (fun l => Submodule.subset_span (Or.inl ⟨l,rfl⟩)) _ _)
    (holds_mix (fun l => Submodule.subset_span (Or.inr ⟨l,rfl⟩)) _ _)
end Dew71
end
end

/- AtlasDewCover71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}
variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}
section
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {θ : MvPolynomial (Fin 3) E →ₐ[E] G}
  {a₀ : Fin 3}
theorem Sites.cover (h : Sites f (RingHom.ker θ.toRingHom) V T u F)
    (h0 : ∃ p ∈ V,θ p ≠ 0)
    (hc : c₀ ≠ 0) (hw : ∀ p ∈ V,c₀*θ p ∈ tableSpace E A₀ B₀) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k A₀ B₀) := by
  obtain ⟨l,hl⟩ := h.separate
  refine ⟨l,fun t n hn => ?_⟩
  let L := (LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
  have hk : LinearMap.ker L ≤ (RingHom.ker θ.toRingHom).restrictScalars E := by
    intro p hp
    change c₀^n * θ p = 0 at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
  have hr : FiniteDimensional E ↥(tableSpace E A₀ B₀ ^ n : Submodule E G) :=
    Fresh.table_finite _ _ _ _
  obtain ⟨W,hW,hb,hh⟩ := (hl t n hn).smaller hk (powered_image θ c₀ hw n)
  refine ⟨_,W,?_,hW,hb.trans (coeff_rank_tower k E _ _ n),hh⟩
  obtain ⟨p,hp,he⟩ := h0
  intro h'
  exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
    (h' (Ideal.pow_mem_pow (forms_mem hp) _)))
namespace Reconstruction
variable (r : Reconstruction θ.toRingHom b ρ v M d n s)
theorem lifted_span (h : LiftsPair θ.toRingHom p q r.tp r.tq c₀) :
    ∀ g ∈ pool p q,c₀⁻¹*θ g ∈ tableSpace E r.A r.B := by
  let L := (LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
  change pool p q ≤ (tableSpace E r.A r.B).comap L
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · change c₀⁻¹*θ.toRingHom (p.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tp,num,Duo.mixP,base_is]
    exact mix_in_table _ _ _ _ _ _ _
  · change c₀⁻¹*θ.toRingHom (q.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tq,den,Duo.mixQ,base_is]
    exact mix_in_table _ _ _ _ _ _ _
theorem cover_theta (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees θ.toRingHom M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
    (hs : s ≤ 2*f.gap) (hn : 243075 < n) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B) := by
  obtain ⟨p,q,c,h⟩ := r.clear.lifts_pair r.tp r.tq
  apply (r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
  refine ⟨q.coeff 0,pool_right p q 0,?_⟩
  change θ.toRingHom (q.coeff 0) ≠ 0
  rw [←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
  exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))
end Reconstruction
end
section
variable {a₀ : Fin 3}
variable {k₀ : Type} [Field k₀] [Algebra k₀ G]
theorem Reconstruction.covered (r : Reconstruction π b ρ v M d n s)
    (κ : k₀ →+* E)
    (hκ : ∀ c : k₀,baseMap π (κ c) = algebraMap k₀ G c)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 2*f.gap) (hn : 243075 < n) :
    Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B) := by
  letI := κ.toAlgebra
  letI := (baseMap π).toAlgebra
  letI : IsScalarTower k₀ E G := IsScalarTower.of_algebraMap_eq fun a => (hκ a).symm
  let θ₀ : MvPolynomial (Fin 3) E →ₐ[E] G := {π with commutes' := fun _ => rfl}
  exact Reconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end Dew71
end
end

/- AtlasDewHeavy71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ J : Type} [Field E] [Fintype σ] {s v l k n p t : ℕ}
  {P : Ideal (MvPolynomial σ E)} {H F g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {B : Box σ} {c : ℚ} {r : ℕ}
  {D : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
structure Tariff (B : Box σ) (s v : ℕ) (g : MvPolynomial σ E) (k : ℕ) : Prop where
  first : WeightCap B.S (k*s) g
  second : WeightCap B.T (k*v) g
omit [Fintype σ] in
theorem Tariff.mono (h : Tariff B s v g k) (hn : k ≤ n) : Tariff B s v g n :=
  ⟨h.first.mono (Nat.mul_le_mul_right _ hn),h.second.mono (Nat.mul_le_mul_right _ hn)⟩
theorem Tariff.allowed (h : Tariff B s v g k) (hl : 0 < l)
    (ha : l*s ≤ B.a) (hb : l*v ≤ B.b) :
    Allowed (B.chart E) g ((k:ℚ)/l) :=
  ⟨l,k,hl,B.power h.first h.second ha hb,by rw [mul_div_cancel₀ _ (by positivity)]⟩
theorem weight_ordinary {W : σ → ℕ} (hw : ∀ i, W i ≤ k) (g : MvPolynomial σ E) :
    WeightCap W (g.totalDegree*k) g := by
  have he := (WeightCap.of_total (le_refl g.totalDegree)).scale k
  rw [mul_comm]
  exact he.decrease W (by simpa using hw)
structure Heavy (B : Box σ) (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (s v l : ℕ) (c : ℚ) (r : ℕ) : Prop where
  prime : P.IsPrime
  dim_eq : dim P = 2
  sites : ∀ z ∈ T, u z ∈ zeroLocus E P
  scale : 0 < l
  left : l*s ≤ B.a
  right : l*v ≤ B.b
  pos : 0 ≤ c
  curves : RateCap (B.chart E) P T u (fun _ => 1) 1 c
  excess : ¬ Cap (load P T u (fun _ => 1)) 2
    (c*((r:ℚ)/l)*coeff (B.chart E) P 2)
namespace Heavy
variable (h : Heavy B P T u s v l c r)
include h
theorem contains (hg : Tariff B s v g k)
    (ht : 0 < t) (hk : k ≤ t*r) (hv : ∀ z ∈ T, g ∈ thick (u z) t) :
    g ∈ P := by
  by_contra hm
  apply h.excess
  refine h.curves.uniform (d:=2) h.pos (by decide) le_rfl h.prime h.dim_eq hm
    (hg.allowed h.scale h.left h.right) (fun z hz => Ideal.mem_sup_right (hv z hz)) ht ?_
  rw [mul_left_comm (t:ℚ) c,←mul_div_assoc (t:ℚ),←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
    (by positivity)) h.pos
theorem still (hg : Tariff B s v g k)
    (ht : 0 < t) (hk : k+n ≤ t*r) (hv : ∀ z ∈ T, g ∈ thick (u z) t)
    (hd : ∀ z ∈ T, Tangent D (thick (u z) t))
    (hstep : ∀ {a f}, Tariff B s v f a → Tariff B s v (D f) (a+1)) :
    Still D P n g := by
  intro i hi
  have hi' : Tariff B s v (D^[i] g) (k+i) := by
    clear hi
    induction i with
    | zero => exact hg
    | succ i ih => rw [Function.iterate_succ_apply'];exact hstep ih
  exact h.contains hi' ht (by omega) (fun z hz => (hd z hz).still (hv z hz) n i hi)
end Heavy
end Dew71
end
end

/- AtlasDewGrow71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Fintype σ] [Nonempty σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {B : Box σ}
theorem Box.grow_rank (hq : ∀ i,q*B.S i ≤ B.a) (hv : ∀ i,q*B.T i ≤ B.b)
    (n : ℕ) (P : Ideal (MvPolynomial σ E)) :
    affineHilbertFunction P (n*q) ≤ affineHilbertFunction ((B.chart E).pull P) n := by
  let L := ((B.chart E).factor P).toLinearMap.domRestrict
    (quotientDegreeLE ((B.chart E).pull P) n)
  have he : quotientDegreeLE P (n*q) ≤ LinearMap.range L := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hp
    have hw (W : σ → ℕ) (c : ℕ) (h : ∀ i,q*W i ≤ c) :
        WeightCap W (c*n) g := by
      let m := univ.sup W
      apply (weight_ordinary (k:=m) (fun i => le_sup (f:=W) (mem_univ i)) g).mono
      have hm : q*m ≤ c := by
        obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup univ univ_nonempty W
        unfold m
        rw [hj]
        exact h j
      exact (Nat.mul_le_mul_right m hg).trans (by
        rw [mul_assoc,mul_comm n];exact Nat.mul_le_mul_right _ hm)
    obtain ⟨Q,hQ,hh⟩ := B.lift (hw _ _ hq) (hw _ _ hv)
    exact ⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,by
      change Ideal.Quotient.mk P ((B.chart E).tile Q) = _
      rw [hh]⟩
  exact (Submodule.finrank_mono he).trans L.finrank_range_le
theorem Box.grow_coeff (hp : 0 < q) (hq : ∀ i,q*B.S i ≤ B.a) (hv : ∀ i,q*B.T i ≤ B.b)
    (hd : dim P = d) :
    (affineHilbertPolynomial P).leadingCoeff * (q:ℚ)^d ≤ coeff (B.chart E) P d := by
  by_contra! ht
  obtain ⟨c,hc,hc'⟩ := exists_between ht
  have hl : c/(q:ℚ)^d < (affineHilbertPolynomial P).coeff d := by
    rw [div_lt_iff₀ (by positivity)]
    rwa [Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = d from hd] at hc'
  let U := (B.chart E).pull P
  have hh : Cap (affineHilbertFunction U) d (coeff (B.chart E) P d) :=
    ⟨_,((B.chart E).dimension P).trans_le hd.le,le_rfl,
      (eventually_eval_affineHilbertPolynomial U).mono fun _ h => h.ge⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower_eventual hd hl)
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (hh.strict hc)).exists
  have h' := hN (n*q) (hn.trans (Nat.le_mul_of_pos_right n hp))
  rw [Nat.cast_mul,mul_pow,←mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)] at h'
  have hs : (affineHilbertFunction P (n*q):ℚ) ≤ affineHilbertFunction U n := by
    exact_mod_cast Box.grow_rank hq hv n P
  exact h'.not_ge (hs.trans he.le)
end Dew71
end
end

/- AtlasDewRegular71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
theorem regular_point (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) (hp : P ≤ A) (h₂ : (thick x 1)^2 ≤ A)
    (ha : ∀ i : Fin 2,offset x i.castSucc ∈ A) : thick x 1 ≤ A := by
  have hv : eval x H = 0 := by rw [←aeval_eq_eval];exact hx H hH
  have he (i : Fin 3) (hi : i ≠ 2) : offset x i ∈ A := by
    have hi' : i.val < 2 := by omega
    exact ha ⟨i.val,hi'⟩
  apply point_le
  intro i
  by_cases hi : i = 2
  · subst i
    have hl := linear_point 2 he h₂ H
    rw [hv,map_zero,sub_zero] at hl
    have hh := Ideal.sub_mem _ (hp hH) hl
    rw [sub_sub_cancel] at hh
    have hd := Ideal.mul_mem_left _ (C ((eval x (pderiv 2 H))⁻¹)) hh
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
  · exact he i hi
theorem regular_surface (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) : ReducedBy P x 2 0 := by
  let L := [offset x 0,offset x 1]
  have hg : ∀ i : Fin 2,offset x i.castSucc ∈ cutList L := by
    intro i
    apply cutList_sub le_rfl
    fin_cases i <;> simp [L,Fin.castSucc]
  refine ⟨L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨offset_mem _ _,offset_mem _ _,bot_le⟩
  rw [pow_zero,mul_one,pow_one]
  exact regular_point hx hH hs (le_sup_left.trans le_sup_left) le_sup_right
    (fun i => Ideal.mem_sup_left (Ideal.mem_sup_right (hg i)))
def lowShift (x : Fin 3 → E) : MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 3) E :=
  aeval (fun i : Fin 2 => offset x i.castSucc)
theorem lowShift_X (x : Fin 3 → E) (i : Fin 2) :
    lowShift x (MvPolynomial.X i) = offset x i.castSucc := by simp [lowShift]
theorem low_nonzero (hp : P.IsPrime) (hd : dim P = 1) (hx : x ∈ zeroLocus E P) :
    ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ p.coeff 0 = 0 ∧ lowShift x p ∈ P := by
  have he := Atlas71.Multi.dim_pullback (lowShift x) hp
  have hn : ¬ P.comap (lowShift x) ≤ ⊥ := by
    intro h
    rw [bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
    simp [hd] at he
  have hb : ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ lowShift x p ∈ P := by
    by_contra! h
    apply hn
    intro p hm
    rw [Ideal.mem_bot]
    exact by_contra fun hn' => h p hn' hm
  obtain ⟨p,hp',hm⟩ := hb
  refine ⟨p,hp',?_,hm⟩
  have hh : (aeval x).comp (lowShift x) = aeval (0 : Fin 2 → E) := by
    ext i
    simp [lowShift,offset]
  rw [←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
  exact hx _ hm
end Dew71
end
end

/- AtlasDewCurve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
theorem regular_curve [Infinite E] (hp : P.IsPrime) (hd : dim P = 1)
    (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) : ∃ e,ReducedBy P x 1 e := by
  obtain ⟨p,hp',h0,hm⟩ := low_nonzero hp hd hx
  obtain ⟨e,v,hv,hv',hl,hr⟩ := Aster71.initial_form hp' h0 1
  let D := thick x 1
  let z := offset x 1 * C ((v 1)⁻¹)
  have hz : z ∈ D := Ideal.mul_mem_right _ _ (offset_mem _ _)
  let w (i : Fin 2) := offset x i.castSucc - z*C (v i)
  let L := [w 0]
  let B := cutList L
  have hw (i : Fin 2) : w i ∈ B := by
    fin_cases i
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · have hh : w 1 = 0 := by
        change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1) = 0
        rw [mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
      change w 1 ∈ B
      rw [hh];exact Ideal.zero_mem _
  have hd' (i : Fin 2) : w i ∈ D := Ideal.sub_mem _ (offset_mem _ _)
    (Ideal.mul_mem_right _ _ hz)
  refine ⟨e,L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hd' _,bot_le⟩
  refine Aster71.remove_direction hz ?_ (Aster71.direction_force (fun i => by
    rw [lowShift_X];exact offset_mem _ _) hm hz (fun i => by
    rw [lowShift_X];exact hw i) hv' hl hr)
  apply regular_point hx hH hs (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
  intro i
  have hu : offset x i.castSucc ∈ B ⊔ Ideal.span {z} := by
    exact Submodule.mem_sup.mpr ⟨_,hw i,_,
      Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
  exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right : B ≤ P ⊔ B) le_rfl) hu)
theorem regular_component [Infinite E] (hp : P.IsPrime) (hd : dim P = m+1) (hm : m ≤ 1)
    (hx : x ∈ zeroLocus E P) (hH : H ∈ P) (hs : eval x (pderiv 2 H) ≠ 0) :
    ∃ e, ReducedBy P x (m+1) e := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · exact regular_curve hp hd hx hH hs
  exact ⟨0,regular_surface hx hH hs⟩
end Dew71
end
end

/- AtlasDewActive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
structure Active (P : Ideal (MvPolynomial (Fin 3) E)) (T : Finset K)
    (j : K → Fin 3 → E) (m : ℕ) : Prop where
  prime : P.IsPrime
  dimension : dim P = m+1
  range : m ≤ 1
  data : ∀ z ∈ T, j z ∈ zeroLocus E P
  two : 1 < T.card
theorem Active.moving (h : Active (RingHom.ker φ) T j m)
    (hi : Set.InjOn (fun z => j z 0) (T : Set K)) :
    ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
  intro a ha
  have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr ha
  have he (z : K) (hz : z ∈ T) : j z 0 = a := by
    have h' := h.data z hz _ hx
    rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  exact h.two.not_ge (card_le_one.mpr fun z hz y hy => hi hz hy
    ((he z hz).trans (he y hy).symm))
theorem Active.reconstruct (h : Active P T j m)
    (hj : JetData f ι u d j T 2 n)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j z))
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hs : (scalarMotion d R).check d basis ι u n r.x ∈ P)
    (hx : basis.d < r.x) (hn : 2*r.x ≤ n) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial (Fin 3) E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d R) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h.two)
    intro he
    apply (hreg z hz).unit
    rw [←aeval_eq_eval]
    exact h.data z hz _ (RingHom.mem_ker.mpr he)
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh ht hD (by rw [scalar_rate,map_mul])
  have hm := h.moving hj.values
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) hj.constant hj.unit
    hj.char hj.fresh hm hx hn (RingHom.mem_ker.mp hs)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Dew71
end
end

/- AtlasDewThinRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
def closedScale (m v : ℕ) : ℚ := if m = 0 then 45 else 120000000*(v:ℚ)
theorem Active.closed (h : Active P T j m)
    (hj : JetData f ι (ν Polynomial.X) d j T 2 n)
    (hreg : ∀ z ∈ T,(scalarMotion d R).Regular d (j z))
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hs : (scalarMotion d R).check d basis ι (ν Polynomial.X) n r.x ∈ P)
    (hx : basis.d < r.x)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid basis.d) (hgap : r.x ≤ 2*f.gap) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v) (hW : (scalarMotion d R).Small Fin.val (2*v))
    (hR : R ∈ P) (hR' : ShortEq k R)
    (hcut : ChartBound k P ((scalarMotion d R).check d basis ι (ν Polynomial.X) n r.x) m) :
    Cap (load P T j (fun _ => 1)) (m+1)
      (closedScale m v * (MvPolynomial.affineHilbertPolynomial P).leadingCoeff) := by
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hj hreg ht hs hx (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hsee : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hj rfl hreg hsee h.data hgap (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) (m+1) (4*L*(130000*v:ℚ)^m) := by
    refine g.scalar_rank hbase hι hd hj.fresh hchar hr hgap hn hn' hW
      (fun i hi' => by omega) (by omega) hR hR' hcut h.dimension
      (e:=2*L) (by change L<2*L;linarith) ?_
    rcases (show m = 0 ∨ m = 1 by have := h.range;omega) with rfl|rfl <;>
      push_cast <;> apply le_of_eq <;> ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j z) (m+1) t := by
    apply regular_component h.prime h.dimension h.range (h.data z hz) hR
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j z) (MvPolynomial.pderiv 2 R * MvPolynomial.pderiv 2 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  refine hg.mass h.prime h.dimension (by omega) he hu ?_
  change _ < closedScale m v * L * _
  rcases (show m = 0 ∨ m = 1 by have := h.range;omega) with rfl|rfl
  · norm_num [closedScale,Nat.factorial]; linarith only [hp]
  norm_num [closedScale,Nat.factorial]
  linarith only [show 0 < (v:ℚ)*L by positivity]
end Dew71
end
end
end UnitFrost091
