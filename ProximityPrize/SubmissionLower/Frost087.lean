-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Frost086
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPower71 -/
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
omit [Finite σ] in
theorem colon_span_power (hp : P.IsPrime) (hg : g ∉ P) (n : ℕ) :
    (P ⊔ Ideal.span {g^(n+1)}).colon {g} = P ⊔ Ideal.span {g^n} := by
  ext f
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
    have h : (f-g^n*a)*g ∈ P := by
      rw [sub_mul,←he,pow_succ,mul_right_comm (g^n) g a,add_sub_cancel_right]
      exact hu
    exact Submodule.mem_sup.mpr ⟨_,(hp.mem_or_mem h).resolve_right hg,
      _,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [add_mul]
  exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hu)
    (Ideal.mem_span_singleton.mpr ⟨a,by rw [pow_succ,mul_right_comm]⟩)
omit [Finite σ] in
theorem span_sup_power (P : Ideal (MvPolynomial σ E)) (g : MvPolynomial σ E) (n : ℕ) :
    P ⊔ Ideal.span {g^(n+1)} ⊔ Ideal.span {g} = P ⊔ Ideal.span {g} := by
  rw [sup_assoc,sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_span_singleton.mpr (dvd_pow_self g (by omega)))))]
theorem coeff_power (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P) (n : ℕ) :
    n*coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ coeff B (P ⊔ Ideal.span {g^n}) (d-1) := by
  have he (m : ℕ) : dim (P ⊔ Ideal.span {g^m}) ≤ d-1 :=
    (cut_drop hp (fun h => hg (hp.mem_of_pow_mem _ h))).trans_eq (by rw [hd])
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact coeff_nonneg (he _)
  | succ n ih =>
    have h := coeff_step (B:=B) (he (n+1)) g
    rw [colon_span_power hp hg,span_sup_power] at h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add_right ih _).trans h
def Allowed (B : Embedding E σ τ) (g : MvPolynomial σ E) (c : ℚ) :=
  ∃ n l : ℕ, 0 < n ∧ B.lifts (g^n) l ∧ (l:ℚ) ≤ n*c
theorem coeff_allowed (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : Allowed B g c) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ c*d*coeff B P d := by
  obtain ⟨n,l,hn,hl,h⟩ := h
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℚ) by positivity)
  have hk := coeff_principal hp hd (g:=g^n) (fun h => hg (hp.mem_of_pow_mem _ h)) hl
  rw [←mul_assoc,←mul_assoc]
  exact (coeff_power hp hd hg n).trans (hk.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (coeff_nonneg hd.le)))
theorem RateCap.cut (h : RateCap B I T u w (d-1) b) (hb : 0 ≤ b) (hd : 1 < d)
    (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) (hl : Allowed B g c)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) :
    Cap (load P T u (fun z => w z * v z)) d (b*c*coeff B P d) := by
  refine load_cut hv (by omega) (h.bound hb (by omega)
    (hP.trans le_sup_left) ((cut_drop hp hg).trans_eq (by rw [he])) le_rfl) ?_
  exact (mul_le_mul_of_nonneg_left (coeff_allowed hp he hg hl) hb).trans_eq (by ring)
end Dew71
end
end

/- AtlasDewIncident71 -/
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
def incident (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E) :=
  T.filter fun z => u z ∈ zeroLocus E P
omit [Finite σ] in
theorem mem_incident {z : J} :
    z ∈ incident P T u ↔ z ∈ T ∧ u z ∈ zeroLocus E P := mem_filter
omit [Finite σ] in
theorem incident_sub : incident P T u ⊆ T := filter_subset _ _
omit [Finite σ] in
theorem incident_eval {z : J} (h : z ∈ incident P T u) (hg : g ∈ P) :
    eval (u z) g = 0 := by
  rw [←aeval_eq_eval]
  exact (mem_incident.mp h).2 g hg
omit [Finite σ] in
theorem load_incident (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    load P (incident P T u) u w = load P T u w := by
  funext n
  apply sum_subset incident_sub
  intro z hz h
  rw [localSize_off _ _ n (fun h' => h (mem_incident.mpr ⟨hz,h'⟩)),mul_zero]
omit [Finite σ] in
theorem load_sub (S : Finset J) (h : S ⊆ T) :
    ∀ n, load P S u w n ≤ load P T u w n := fun _ => sum_le_sum_of_subset h
theorem RateCap.sub (h : RateCap B I T u w d b) {S : Finset J} (hs : S ⊆ T) :
    RateCap B I S u w d b := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (load_sub S hs) le_rfl
theorem RateCap.mono (h : RateCap B I T u w d b) (hb : b ≤ c) :
    RateCap B I T u w d c := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
theorem load_upper (hd : dim P = d) (hb : (∑ z ∈ T, w z:ℕ) ≤ b) :
    Cap (load P T u w) d (b*coeff B P d) := by
  have h := load_hilbert (B.pull P) T (B.image ∘ u) w
  have h' : (affineHilbertPolynomial (B.pull P)).natDegree = d :=
    (B.dimension P).trans hd
  rw [B.dimension P,hd,Polynomial.leadingCoeff,h'] at h
  refine cap_mono h (fun n => ?_) (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
  rw [load,load]
  simp only [Function.comp_apply,B.local_eq,le_refl]
theorem load_unit (hd : dim P = d) (hb : (T.card:ℚ) ≤ b) :
    Cap (load P T u (fun _ => 1)) d (b*coeff B P d) :=
  load_upper hd (by simpa using hb)
omit [Finite σ] in
theorem prime_map (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial σ E →+* F), P = RingHom.ker φ := by
  let _ := hp
  let R := MvPolynomial σ E ⧸ P
  let F := FractionRing R
  let ρ := algebraMap R F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_⟩
  ext g
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective R F),
    Ideal.Quotient.eq_zero_iff_mem]
end Dew71
end
end

/- AtlasDewRich71 -/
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
theorem interpolate_thick (N n : ℕ)
    (h : load P T u (fun _ => 1) n < affineHilbertFunction (B.pull P) N) :
    ∃ g, g ∉ P ∧ B.lifts g N ∧ ∀ z ∈ T, g ∈ P ⊔ thick (u z) (n+1) := by
  let R := MvPolynomial σ E
  let A := quotientDegreeLE (B.pull P) N
  let U (z : T) := P ⊔ thick (u z.val) (n+1)
  have hu (z : T) : P ≤ U z := le_sup_left
  let F : A →ₗ[E] ((z : T) → R ⧸ U z) :=
    LinearMap.pi fun z => ((Ideal.Quotient.factorₐ E (hu z)).toLinearMap.comp
      (B.factor P).toLinearMap).domRestrict A
  let _ : ∀ z : T, Module.Finite E (R ⧸ U z) := fun z => thick_finite P (u z.val) n
  have hn : ¬ Function.Injective F := by
    intro hF
    have hb := LinearMap.finrank_le_finrank_of_injective hF
    rw [Module.finrank_pi_fintype] at hb
    rw [load,←sum_coe_sort] at h
    simp only [one_mul] at h
    exact h.not_ge hb
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he,hne⟩ := hn
  obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hx
  refine ⟨B.tile p,?_,⟨p,hp,rfl⟩,?_⟩
  · intro hm
    exact hne (Subtype.ext ((Ideal.Quotient.eq_zero_iff_mem).mpr hm))
  intro z hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he ⟨z,hz⟩)
omit [Finite σ] in
theorem lower_eventual {Q : Ideal (MvPolynomial τ E)} (hd : dim Q = d)
    (hc : c < (affineHilbertPolynomial Q).coeff d) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℚ)^d < affineHilbertFunction Q n := by
  have hl : (Polynomial.monomial d c).natDegree ≤ d := Polynomial.natDegree_monomial_le c
  have hh : (Polynomial.monomial d c).coeff d < (affineHilbertPolynomial Q).coeff d := by
    simpa using hc
  filter_upwards [cap_lower hl hd.le hh,eventually_eval_affineHilbertPolynomial Q] with n hn he
  rwa [Polynomial.eval_monomial,he] at hn
theorem rich (h : Cap (load P T u (fun _ => 1)) d c)
    (hd : dim P = d) {a : ℕ} (ha : 0 < a) (hl : 0 < l)
    (hc : c*(l:ℚ)^d < coeff B P d*(a:ℚ)^d) :
    ∃ n : ℕ, 0 < n ∧ ∃ g, g ∉ P ∧ B.lifts g (a*n) ∧
      ∀ z ∈ T, g ∈ P ⊔ thick (u z) (l*n) := by
  have ha' : 0 < (a:ℚ)^d := by positivity
  have hl' : 0 < (l:ℚ)^d := by positivity
  obtain ⟨x,hx,hx'⟩ := exists_between hc
  have hv := h.strict ((lt_div_iff₀ hl').mpr hx)
  have hh := lower_eventual ((B.dimension P).trans hd) ((div_lt_iff₀ ha').mpr hx')
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  let n := N+M+1
  have hn : 0 < n := by unfold n;omega
  have h₁ := hN (l*n) ((show N ≤ n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ hl))
  have h₂ := hM (a*n) ((show M ≤ n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ ha))
  rw [Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ hl'.ne'] at h₁
  rw [Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ ha'.ne'] at h₂
  have h₃ : load P T u (fun _ => 1) (l*n) < affineHilbertFunction (B.pull P) (a*n) :=
    by exact_mod_cast h₁.trans h₂
  obtain ⟨g,hg,hg',hv⟩ := interpolate_thick _ _ h₃
  exact ⟨n,hn,g,hg,hg',fun z hz => (sup_le_sup_left (thick_anti _ (Nat.le_succ _)) _) (hv z hz)⟩
end Dew71
end
end

/- AtlasDewSurface71 -/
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
theorem RateCap.uniform (h : RateCap B I T u (fun _ => 1) (d-1) b) (hb : 0 ≤ b)
    (hd : 1 < d) (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) {a : ℚ} (ha : Allowed B g a)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) l) (hl : 0 < l)
    (hc : b*a ≤ l*c) :
    Cap (load P T u (fun _ => 1)) d (c*coeff B P d) := by
  have H := h.cut hb hd hP hp he hg ha (v:=fun _ => l) hv
  have hw : (fun _ : J => 1 * l) = fun _ => l * 1 := by simp
  rw [hw,load_scale (w:=fun _ => 1)] at H
  refine cap_cancel H hl ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (coeff_nonneg he.le)
omit [Finite σ] [Finite τ] in
theorem lift_allowed {n : ℕ} (h : B.lifts g n) : Allowed B g n :=
  ⟨1,n,by decide,by simpa using h,by simp⟩
theorem reduce_step {a m : ℕ} (ha : a < m) (hl : 0 < l) :
    ((a:ℚ)/l * ((m+1:ℚ)/l))*l^2 < (m:ℚ)^2 := by
  have hx : (a:ℚ)+1 ≤ (m:ℚ) := by exact_mod_cast ha
  have h := mul_le_mul_of_nonneg_right hx (show 0 ≤ (m:ℚ)+1 by positivity)
  have h' : (a:ℚ)*(m+1) < (m:ℚ)^2 := by linarith
  convert h' using 1
  field_simp
theorem RateCap.reduce {a m : ℕ}
    (h : RateCap B I T u (fun _ => 1) 1 ((a:ℚ)/l))
    (hP : I ≤ P) (hp : P.IsPrime) (hd : dim P = 2)
    (ha : a < m) (hl : 0 < l)
    (hcap : Cap (load P T u (fun _ => 1)) 2
      ((a:ℚ)/l*((m+1:ℚ)/l)*coeff B P 2)) :
    Cap (load P T u (fun _ => 1)) 2 ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2) := by
  have hc := mul_lt_mul_of_pos_left (reduce_step ha hl) (coeff_pos (B:=B) hp.ne_top hd)
  rw [←mul_assoc,mul_comm (coeff B P 2)] at hc
  obtain ⟨n,hn,g,hg,hg',hv⟩ := rich hcap hd (Nat.zero_lt_of_lt ha) hl hc
  refine h.uniform (d:=2) (by positivity) (by decide) hP hp hd hg (lift_allowed hg') hv
    (by positivity) ?_
  rw [Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by field_simp)
theorem RateCap.surface {a : ℕ} (h : RateCap B I T u (fun _ => 1) 1 ((a:ℚ)/l))
    (ha : 0 < a) (hl : 0 < l) :
    RateCap B I T u (fun _ => 1) 2 ((a:ℚ)/l*((a+1:ℚ)/l)) := by
  intro P hP hp hd
  let H (m : ℕ) := Cap (load P T u (fun _ => 1)) 2
    ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2)
  have hex : ∃ m, a < m ∧ H m := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((T.card:ℚ)*l/((a:ℚ)/l))
    refine ⟨n+a+1,by omega,load_unit hd ?_⟩
    rw [div_lt_iff₀ (by positivity),mul_comm (n:ℚ)] at hn
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact hn.le.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega)) (by positivity))
  obtain ⟨m,hm,hm'⟩ := hex
  have aux (n : ℕ) (hn : a < n) (hn' : H n) : H (a+1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases he : n = a+1
      · rwa [←he]
      cases n with
      | zero => omega
      | succ n =>
        have hc : H n := h.reduce hP hp hd (by omega) hl (by simpa [H] using hn')
        exact ih n (by omega) (by omega) hc
  simpa [H] using aux m hm hm'
end Dew71
end
end

/- AtlasDewJets71 -/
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
structure JetData (f : Family) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (i : Coord) (n : ℕ) : Prop where
  constant : ∀ c, d (ι c) = 0
  unit : d u = 1
  char : ∀ m, m+1 < n → (m+1:E) ≠ 0
  fresh : ∀ a, nodeAt ι u a ≠ 0
  inside : T ⊆ f.labels
  values : Set.InjOn (fun z => j z 0) (T : Set K)
  init : ∀ z ∈ T, j z 0 = (translate ι u (f.g z)).coeff 0
  aligned : ∀ z ∈ T, Aligned d (j z) i
theorem JetData.inj (h : JetData f ι u d j T i n) : Set.InjOn j (T : Set K) :=
  fun _ hz _ hy h' => h.values hz hy (congrFun h' 0)
theorem JetData.sub {a : Coord} (h : JetData f ι u d j T i n)
    (hs : S ⊆ T) (ha : a ≤ i) : JetData f ι u d j S a n :=
  ⟨h.constant,h.unit,h.char,h.fresh,Subset.trans hs h.inside,h.values.mono hs,
    fun z hz => h.init z (hs hz),fun z hz => (h.aligned z (hs hz)).sub ha⟩
structure Speeds (B : Box Coord) (l s v : ℕ) : Prop where
  first : B.S = fun _ => 1
  second : B.T = Fin.val
  pos : 0 < l
  ordinary : 0 < s
  index : 0 < v
  horizontal : l*s ≤ B.a
  vertical : l*v ≤ B.b
theorem after_one (i j : Coord) :
    WeightCap (fun _ => 1) (1+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · exact WeightCap.var _
  exact WeightCap.zero
theorem after_index (i j : Coord) :
    WeightCap Fin.val (j.val+1) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · exact WeightCap.var _
  exact WeightCap.zero
structure Law (Q : MvPolynomial Coord E) (i : Coord) (b w : ℕ) : Prop where
  ordinary : Q.totalDegree ≤ b
  index : WeightCap Fin.val w Q
  upper : active Q i
theorem Law.first (h : Law Q i b w) (hs : 0 < s) (hb : 2*(b-1) ≤ s) :
    (Implicit.motion d (after i) Q i 0).Small (fun _ => 1) s :=
  Implicit.small _ _ _ _ _ (after_one i) (WeightCap.of_total h.ordinary) hs hb
theorem Law.second (h : Law Q i b w) (hw : 2*(w-i.val)+1 ≤ v) :
    (Implicit.motion d (after i) Q i 0).Small Fin.val v :=
  Implicit.small _ _ _ _ _ (after_index i) h.index (Nat.zero_le _) hw
theorem Law.allowed (h : Law Q i b w) (hc : Speeds B l s v) (hb : 2*(b-1) ≤ s)
    (hw : 2*(w-i.val)+1 ≤ v) :
    Allowed (B.chart E) (pderiv i Q) (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact ((WeightCap.of_total h.ordinary).pd i).mono (by omega)
  · rw [hc.second,one_mul]
    exact (h.index.pd i).mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]
end Dew71
end
end

/- AtlasDewStill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {R : Type} [CommRing R] {P : Ideal R} {D : Derivation ℤ R R}
  {f g : R} {m n : ℕ}
def Still (D : Derivation ℤ R R) (P : Ideal R) (n : ℕ) (f : R) :=
  ∀ i < n, D^[i] f ∈ P
def Tangent (D : Derivation ℤ R R) (P : Ideal R) := ∀ f ∈ P, D f ∈ P
theorem Tangent.still (h : Tangent D P) (hf : f ∈ P) (n : ℕ) : Still D P n f := by
  intro i hi
  clear hi
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih
theorem iter_add (D : Derivation ℤ R R) (n : ℕ) (f g : R) :
    D^[n] (f+g) = D^[n] f + D^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_add,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
theorem iter_product (D : Derivation ℤ R R) (n : ℕ) (f g : R) :
    D^[n+1] (f*g) = D^[n] (D f*g) + D^[n] (f*D g) := by
  rw [Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm g,
    iter_add]
namespace Still
theorem mono (h : Still D P n f) (hm : m ≤ n) : Still D P m f :=
  fun i hi => h i (hi.trans_le hm)
theorem now (h : Still D P (n+1) f) : f ∈ P := h 0 (by omega)
theorem step (h : Still D P (n+1) f) : Still D P n (D f) :=
  fun i hi => h (i+1) (by omega)
theorem mul (h : Still D P n f) (g : R) : Still D P n (f*g) := by
  induction n generalizing f g with
  | zero => intro _ hi; omega
  | succ n ih =>
    rintro (_|i) hi
    · exact Ideal.mul_mem_right _ _ h.now
    rw [iter_product]
    exact P.add_mem (ih h.step _ i (by omega)) (ih (h.mono (Nat.le_succ _)) _ i (by omega))
theorem leading (h : Still D P n f) (g : R) :
    D^[n] (f*g) - D^[n] f*g ∈ P := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iter_product,Function.iterate_succ_apply,add_sub_right_comm]
    exact P.add_mem (ih h.step) (h.mul (D g) n (Nat.lt_succ_self _))
theorem next (h : Still D P n f) (g : R) :
    D^[n+1] (f*g) - D^[n+1] f*g - (n+1:R)*D^[n] f*D g ∈ P := by
  induction n generalizing f with
  | zero =>
    rw [iter_product]
    simp
  | succ n ih =>
    have h₁ := ih h.step
    have h₂ := h.leading (D g)
    convert P.add_mem h₁ h₂ using 1
    rw [iter_product,Function.iterate_succ_apply (n:=n+1),
      Function.iterate_succ_apply (n:=n) D f,Nat.cast_add_one]
    ring
def ideal (D : Derivation ℤ R R) (P : Ideal R) (n : ℕ) : Ideal R where
  carrier := {f | Still D P n f}
  zero_mem' := by
    intro i hi
    clear hi
    have he : D^[i] 0 = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih,map_zero]
    rw [he]
    exact P.zero_mem
  add_mem' := by
    intro f g hf hg i hi
    rw [iter_add]
    exact P.add_mem (hf i hi) (hg i hi)
  smul_mem' := by
    intro r f hf
    rw [smul_eq_mul,mul_comm]
    exact Still.mul hf r
theorem mem_ideal : f ∈ ideal D P n ↔ Still D P n f := Iff.rfl
theorem cancel (hp : P.IsPrime) (hg : g ∈ P) (ht : D g ∉ P)
    (hc : ∀ i : ℕ, i < n → (i+1:R) ∉ P) (h : Still D P (n+1) (f*g)) :
    Still D P n f := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hh : Still D P i f := fun j hj => ih j hj (hj.trans hi)
    have h₁ := P.sub_mem (h (i+1) (by omega)) (Ideal.mul_mem_left P (D^[i+1] f) hg)
    have h₂ := P.sub_mem h₁ (hh.next g)
    rw [sub_sub_cancel] at h₂
    exact (hp.mem_or_mem ((hp.mem_or_mem h₂).resolve_right ht)).resolve_left (hc i hi)
end Still
end Dew71
end
end

/- AtlasDewFraction71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open scoped Classical
variable {R E F : Type} [CommRing R] [Field E] [Field F]
  {φ : R →+* F} {D : Derivation ℤ R R}
def Fractions (φ : R →+* F) : Prop :=
  ∀ x, ∃ a b, φ b ≠ 0 ∧ φ a = x * φ b
def DifferentialAt (φ : R →+* F) (D : Derivation ℤ R R) (x y : F) :=
  ∃ a b, φ b ≠ 0 ∧ φ a = x * φ b ∧ φ (D a) = y*φ b + x*φ (D b)
namespace DifferentialAt
variable {x y z w : F}
theorem mapped (φ : R →+* F) (D : Derivation ℤ R R) (a : R) :
    DifferentialAt φ D (φ a) (φ (D a)) :=
  ⟨a,1,by simp,by simp,by simp⟩
theorem exists_value (h : Fractions φ) (D : Derivation ℤ R R) (x : F) :
    ∃ y, DifferentialAt φ D x y := by
  obtain ⟨a,b,hb,he⟩ := h x
  refine ⟨(φ (D a) - x*φ (D b))/φ b,a,b,hb,he,?_⟩
  rw [div_mul_cancel₀ _ hb,sub_add_cancel]
theorem unique (ht : Tangent D (RingHom.ker φ))
    (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D x z) : y = z := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  have h₀ : a*d-c*b ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_mul,ha,hc]
    ring
  have he := RingHom.mem_ker.mp (ht _ h₀)
  rw [map_sub,Derivation.leibniz,Derivation.leibniz] at he
  simp only [smul_eq_mul,map_sub,map_add,map_mul,ha,hc,h₁,h₂] at he
  apply mul_left_cancel₀ hb
  apply mul_left_cancel₀ hd
  linear_combination he
theorem add (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D z w) :
    DifferentialAt φ D (x+z) (y+w) := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
  ring
theorem mul (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D z w) :
    DifferentialAt φ D (x*z) (x*w+z*y) := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,ha,hc];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
  ring
end DifferentialAt
theorem Fractions.extend (h : Fractions φ) (ht : Tangent D (RingHom.ker φ)) :
    ∃ d : Derivation ℤ F F, ∀ a, d (φ a) = φ (D a) := by
  choose g hg using DifferentialAt.exists_value h D
  let f : F →+ F :=
    { toFun := g
      map_zero' := (hg 0).unique ht (by simpa using DifferentialAt.mapped φ D 0)
      map_add' := fun x y => (hg _).unique ht ((hg x).add (hg y)) }
  let d : Derivation ℤ F F := Derivation.mk' f.toIntLinearMap (fun x y =>
    (hg _).unique ht ((hg x).mul (hg y)))
  exact ⟨d,fun a => (hg _).unique ht (DifferentialAt.mapped φ D a)⟩
theorem fraction_point (P : Ideal R) (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : R →+* F), P = RingHom.ker φ ∧ Fractions φ := by
  let _ := hp
  let A := R ⧸ P
  let F := FractionRing A
  let ρ := algebraMap A F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_,?_⟩
  · ext a
    rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective A F),
      Ideal.Quotient.eq_zero_iff_mem]
  intro x
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=A) x
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hv : ρ (Ideal.Quotient.mk P v) ≠ 0 :=
    (map_ne_zero_iff ρ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨u,v,hv,(div_eq_iff hv).mp he⟩
end Dew71
end
end

/- AtlasDewSweep71 -/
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
def sweep (d : Derivation ℤ E E) : Derivation ℤ (Polynomial E) (Polynomial E) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs - derivative'.restrictScalars ℤ
theorem sweep_coeff (d : Derivation ℤ E E) (P : Polynomial E) (i : ℕ) :
    (sweep d P).coeff i = d (P.coeff i) - (i+1:E)*P.coeff (i+1) := by
  change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P) - derivative P).coeff i = _
  rw [coeff_sub,coeff_derivative,mul_comm]
  rfl
theorem sweep_C (d : Derivation ℤ E E) (a : E) : sweep d (C a) = C (d a) := by
  ext i
  rw [sweep_coeff,coeff_C,coeff_C,coeff_C]
  split_ifs <;> simp_all
theorem sweep_X (d : Derivation ℤ E E) : sweep d Polynomial.X = -1 := by
  ext i
  rw [sweep_coeff]
  cases i <;> simp [coeff_X,coeff_one]
  split <;> simp
theorem sweep_degree (d : Derivation ℤ E E) (A : Polynomial E) :
    (sweep d A).natDegree ≤ A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [sweep_coeff,coeff_eq_zero_of_natDegree_lt hi,
    coeff_eq_zero_of_natDegree_lt (show A.natDegree < i+1 by omega),map_zero,mul_zero,sub_zero]
theorem sweep_last (d : Derivation ℤ E E) (A : Polynomial E) :
    (sweep d A).coeff A.natDegree = d A.leadingCoeff := by
  rw [sweep_coeff,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
  rfl
def Horizontal (d : Derivation ℤ E E) (n : ℕ) (A : Polynomial E) :=
  Polynomial.X^n ∣ sweep d A
namespace Horizontal
theorem of_zero (h : sweep d A = 0) : Horizontal d n A := by rw [Horizontal,h];exact dvd_zero _
theorem mono (h : Horizontal d n A) (hm : m ≤ n) : Horizontal d m A :=
  (pow_dvd_pow _ hm).trans h
theorem add (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A+B) := by
  rw [Horizontal,map_add];exact dvd_add h h'
theorem sub (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A-B) := by
  rw [Horizontal,map_sub];exact dvd_sub h h'
theorem mul (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A*B) := by
  rw [Horizontal,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)
theorem drop (h : Polynomial.X^(n+1) ∣ A) : Horizontal d n A := by
  rw [Horizontal,Polynomial.X_pow_dvd_iff]
  rw [Polynomial.X_pow_dvd_iff] at h
  intro i hi
  rw [sweep_coeff,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]
theorem recurrence : Horizontal d n A ↔
    ∀ i < n, d (A.coeff i) = (i+1:E)*A.coeff (i+1) := by
  simp only [Horizontal,Polynomial.X_pow_dvd_iff,sweep_coeff,sub_eq_zero]
theorem extend_order (h : Horizontal d n A) (h₀ : A.coeff 0 = 0)
    (hc : ∀ i < n, (i+1:E) ≠ 0) : Polynomial.X^(n+1) ∣ A := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih =>
    exact (mul_eq_zero.mp (((recurrence.mp h _ (by omega)).symm).trans
      (by rw [ih (by omega),map_zero]))).resolve_left (hc i (by omega))
end Horizontal
end Dew71
end
end

/- AtlasDewHorizontal71 -/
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
theorem square_primitive (h : Approx V W k b A B)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W) :
    ∃ x, k ≤ x ∧ x < b ∧ Nonempty (Primitive V W k x (2*x+2)) := by
  obtain ⟨hl,hm⟩ := h.nonzero hv hw
  obtain ⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩ := coprime_pair hl hm
  obtain ⟨_,ha,hb,hc⟩ := h
  rw [natDegree_mul hL hP] at ha
  rw [natDegree_mul hL hQ] at hb
  let x := max (P.natDegree-k) (Q.natDegree+k)
  have hx : x = max (P.natDegree-k) (Q.natDegree+k) := rfl
  refine ⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
  apply order_cancel_degree hL (by omega : L.natDegree+(2*x+2) ≤ 2*b)
  rwa [show L*(V*P+W*Q) = V*(L*P)+W*(L*Q) by ring]
namespace Primitive
variable (p : Primitive V W k x (2*x+2))
theorem scalar_sweep (hv : ¬ Polynomial.X ∣ V)
    (h₁ : Horizontal d (2*x+1) V) (h₂ : Horizontal d (2*x+1) W) :
    ∃ z : E, sweep d p.A = C z*p.A ∧ sweep d p.B = C z*p.B := by
  obtain ⟨L,hL,hA,hB⟩ := (p.kernel (L:=sweep d p.A) (M:=sweep d p.B) (k:=1)
    hv (by omega) (by decide)).mp (by
      refine ⟨(sweep_degree _ _).trans_lt (Nat.lt_succ_of_le p.capA),
        (Nat.add_le_add_right (sweep_degree _ _) _).trans_lt (Nat.lt_succ_of_le p.capB),?_⟩
      have hh := Horizontal.drop (d:=d) (n:=2*x+1) p.contact
      have hh' := dvd_add (dvd_mul_of_dvd_right h₁ p.A) (dvd_mul_of_dvd_right h₂ p.B)
      have ht := dvd_sub hh hh'
      rw [map_add,Derivation.leibniz,Derivation.leibniz] at ht
      simp only [smul_eq_mul] at ht
      convert ht using 1
      ring)
  have he := eq_C_of_natDegree_eq_zero (show L.natDegree = 0 by omega)
  exact ⟨L.coeff 0,by rw [←he,hA],by rw [←he,hB]⟩
include p in
theorem normalized (hv : ¬ Polynomial.X ∣ V)
    (h₁ : Horizontal d (2*x+1) V) (h₂ : Horizontal d (2*x+1) W) :
    ∃ q : Primitive V W k x (2*x+2), sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  obtain ⟨z,hA,hB⟩ := p.scalar_sweep hv h₁ h₂
  let a := p.A.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr p.nonzeroA
  have h₀ : d a = z*a := by
    rw [show a=p.A.leadingCoeff from rfl,←sweep_last,hA,coeff_C_mul]
    rfl
  have hi : d a⁻¹ + a⁻¹*z = 0 := by
    have ht := d.leibniz a a⁻¹
    rw [mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    linear_combination -ht
  have norm {T : Polynomial E} (hT : sweep d T = C z*T) :
      sweep d (C a⁻¹*T) = 0 := by
    rw [Derivation.leibniz,hT,sweep_C,smul_eq_mul,smul_eq_mul]
    calc
      _ = C (d a⁻¹ + a⁻¹*z)*T := by rw [map_add,map_mul];ring
      _ = 0 := by rw [hi,map_zero,zero_mul]
  have he : C a⁻¹ * C a = 1 := by rw [←map_mul,inv_mul_cancel₀ ha,map_one]
  have hu : C a⁻¹ ≠ (0:Polynomial E) := left_ne_zero_of_mul_eq_one he
  have hcop : IsCoprime (C a⁻¹*p.A) (C a⁻¹*p.B) := by
    obtain ⟨L,M,h⟩ := p.gcd
    refine ⟨C a*L,C a*M,?_⟩
    calc
      _ = (C a⁻¹*C a)*(L*p.A+M*p.B) := by ring
      _ = 1 := by rw [he,h,one_mul]
  have hd (T : Polynomial E) : (C a⁻¹*T).natDegree = T.natDegree :=
    natDegree_C_mul (inv_ne_zero ha)
  refine ⟨⟨_,_,mul_ne_zero hu p.nonzeroA,mul_ne_zero hu p.nonzeroB,hcop,
    (hd _).trans_le p.capA,by rw [hd];exact p.capB,by rw [hd,hd];exact p.full,?_⟩,
    norm hA,norm hB⟩
  rw [show V*(C a⁻¹*p.A) + W*(C a⁻¹*p.B) = C a⁻¹*(V*p.A+W*p.B) by ring]
  exact dvd_mul_of_dvd_right p.contact _
end Primitive
end Dew71
end
end

/- AtlasDewCenter71 -/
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
variable {u : E}
def coeffDer (d : Derivation ℤ E E) : Derivation ℤ (Polynomial E) (Polynomial E) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem coeffDer_coeff (d : Derivation ℤ E E) (P : Polynomial E) (i : ℕ) :
    (coeffDer d P).coeff i = d (P.coeff i) := rfl
theorem coeffDer_C (d : Derivation ℤ E E) (a : E) :
    coeffDer d (C a) = C (d a) := by
  ext i;rw [coeffDer_coeff,coeff_C,coeff_C];split <;> simp
theorem translate_sweep (hu : d u = 1) (P : Polynomial E) :
    sweep d (taylor u P) = taylor u (coeffDer d P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add _ p q,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    induction n with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,sweep_C,coeffDer_C,taylor_C]
    | succ n ih =>
      have hX : coeffDer d Polynomial.X = 0 := by
        ext i;rw [coeffDer_coeff,coeff_X];split <;> simp
      rw [mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
        taylor_X,map_add _ Polynomial.X,sweep_X,sweep_C,hu,map_one,neg_add_cancel,
        mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]
theorem sweep_back (hu : d u = 1) (hp : sweep d P = 0) :
    coeffDer d (taylor (-u) P) = 0 := by
  have hh := translate_sweep hu (taylor (-u) P)
  rw [taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
  have he := congrArg (taylor (-u)) hh.symm
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem const_zero (hu : d u = 1) (hp : coeffDer d P = 0)
    (hc : ∀ i < P.natDegree, (i+1:E) ≠ 0) (he : eval u P = 0) : P = 0 := by
  have hh : Horizontal d P.natDegree (taylor u P) :=
    Horizontal.of_zero (by rw [translate_sweep hu,hp,map_zero])
  have h0 : (taylor u P).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
  have hs : (taylor u P).natDegree < P.natDegree+1 := by rw [natDegree_taylor];omega
  have h := small_power hs (hh.extend_order h0 hc)
  have he := congrArg (taylor (-u)) h
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem coeffDer_map (φ : F →+* E) (hd : ∀ x, d (φ x) = 0) (p : Polynomial F) :
    coeffDer d (p.map φ) = 0 := by
  ext i;rw [coeffDer_coeff,coeff_map,hd,coeff_zero]
end Dew71
end
end

/- AtlasDewFreshBase71 -/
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
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def NaturalDeriv (k : Type) [Field k] [Algebra (Polynomial k) E]
    (d : Derivation ℤ E E) :=
  ∀ p : Polynomial k, d (algebraMap (Polynomial k) E p) = algebraMap (Polynomial k) E (derivative p)
theorem fractions_field (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : Fractions (algebraMap (Polynomial k) E) := by
  intro z
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective (Polynomial k) z
  have hn : algebraMap (Polynomial k) E q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
  exact ⟨p,q,hn,(div_eq_iff hn).mp h⟩
theorem natural_exists (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : ∃ d : Derivation ℤ E E,NaturalDeriv k d := by
  let D : Derivation ℤ (Polynomial k) (Polynomial k) := derivative'.restrictScalars ℤ
  apply (fractions_field k E).extend (D:=D)
  intro f hf
  have h0 := IsFractionRing.injective (Polynomial k) E
    ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
  rw [h0,map_zero]
  exact zero_mem _
theorem NaturalDeriv.var (h : NaturalDeriv k d) : d (ν Polynomial.X) = 1 := by
  rw [h,derivative_X,map_one]
theorem NaturalDeriv.constant (h : NaturalDeriv k d) (a : k) :
    d (lifted E a) = 0 := by
  change d (ν (C a)) = 0
  rw [h,derivative_C,map_zero]
variable [Algebra k F]
def freshMap (k E F H : Type) [Field k] [Field E] [Field F] [Field H]
    [Algebra k F] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [Algebra (Polynomial F) H] [IsFractionRing (Polynomial F) H] : E →+* H :=
  IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
    ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))
theorem freshMap_apply (p : Polynomial k) :
    freshMap k E F H (ν p) = κ (p.map (algebraMap k F)) :=
  IsFractionRing.lift_algebraMap _ p
variable [Algebra E H]
theorem Fresh.deriv (h : Fresh k F E H)
    (he : NaturalDeriv k d) (hf : NaturalDeriv F δ) (a : E) :
    δ (algebraMap E H a) = algebraMap E H (d a) := by
  let f := algebraMap E H
  have hp (p : Polynomial k) : δ (f (ν p)) = f (d (ν p)) := by
    unfold f
    rw [he,h,h,hf,derivative_map]
  obtain ⟨p,q,hq,h'⟩ := fractions_field k E a
  apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
  have hh := hp p
  rw [h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
  exact add_left_cancel hh
end Dew71
end
end

/- AtlasDewSpecial71 -/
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
def Same (v x : F) (a : H) :=
  ∃ p q : Polynomial F, eval v q ≠ 0 ∧ eval v p = x*eval v q ∧ κ p = a*κ q
theorem Same.add (h : Same v x a) (g : Same v y b) : Same v (x+y) (a+b) := by
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  obtain ⟨r,s,hs,hr,hr'⟩ := g
  refine ⟨p*s+q*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
  · rw [map_add,map_mul,map_mul,map_mul,hp',hr'];ring
theorem Same.mul (h : Same v x a) (g : Same v y b) : Same v (x*y) (a*b) := by
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  obtain ⟨r,s,hs,hr,hr'⟩ := g
  refine ⟨p*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
  · rw [eval_mul,eval_mul,hp,hr];ring
  · rw [map_mul,map_mul,hp',hr'];ring
theorem Same.zero (h : Same v x a) (ha : a = 0) : x = 0 := by
  subst a
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  rw [zero_mul] at hp'
  have he := (map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
  rw [he,eval_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_right hq
theorem same_map (ρ : E →+* F) [Algebra k F]
    (hc : ∀ a : k, ρ (lifted E a) = algebraMap k F a)
    (p : Polynomial k) :
    eval (ρ (ν Polynomial.X)) (p.map (algebraMap k F)) = ρ (ν p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
      map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_mul,map_pow,map_pow,←hc]
    rfl
variable [Algebra k F] [Algebra E H]
theorem Fresh.same (h : Fresh k F E H) (ρ : E →+* F)
    (hc : ∀ a : k, ρ (lifted E a) = algebraMap k F a) (w : E) :
    Same (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w) := by
  obtain ⟨p,q,hq,he⟩ := fractions_field k E w
  refine ⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
  · rw [same_map ρ hc]
    exact (map_ne_zero_iff _ ρ.injective).mpr hq
  · rw [same_map ρ hc,same_map ρ hc,he,map_mul]
  · rw [←h,←h,he,map_mul]
theorem same_polynomial (hc : ∀ a, Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
    (hv : ∀ i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) (p : MvPolynomial σ E) :
    Same v (φ p) (ψ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hc a
  | add _ _ h g => rw [map_add,map_add];exact h.add g
  | mul_X _ i h => rw [map_mul,map_mul];exact h.mul (hv i)
theorem same_prime (hc : ∀ a, Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
    (hv : ∀ i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) :
    RingHom.ker ψ ≤ RingHom.ker φ :=
  fun p hp => (same_polynomial hc hv p).zero hp
end Dew71
end
end

/- AtlasDewMinor71 -/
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
theorem price_pad {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I (MvPolynomial σ E)} {l q : ℕ}
    (u v h : I → ℕ)
    (hh : ∀ i j, Priced w c (h i) (u i) (v j) (M i j))
    (hu : l + (∑ i,u i) ≤ r + ∑ i,v i) (ht : (∑ i,h i) ≤ q)
    (hD : WeightCap w c D) :
    WeightCap w (r*c+q) (D^l * M.det) := by
  rw [det_apply',mul_sum]
  refine WeightCap.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
  refine WeightCap.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he,mul_zero]
    exact WeightCap.zero
  have hc (i : I) := hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  apply ((hD.pow l).mul (WeightCap.prod (fun i _ => (hc i).2))).mono
  rw [sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
  have hu' : l + ((∑ i,(u (π i)-v i))+(∑ i,v i)) ≤ r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  omega
def chooseRows (E : Type) [CommRing E] (f : Fin k → Col a b) :=
  (1 : Matrix (Col a b) (Col a b) E).submatrix f id
theorem chooseRows_map {R S : Type} [CommRing R] [CommRing S]
    (η : R →+* S) (f : Fin k → Col a b) :
    (chooseRows R f).map η = chooseRows S f := by
  ext i j : 1
  simp [chooseRows,Matrix.one_apply]
theorem chooseRows_mul {R : Type} [CommRing R]
    (f : Fin k → Col a b) (M : Matrix (Col a b) (Fin k) R) :
    (chooseRows R f) * M = M.submatrix f id := by
  ext i j : 1
  change ((1 : Matrix (Col a b) (Col a b) R) * M) (f i) j = M (f i) j
  exact congrArg (fun N : Matrix (Col a b) (Fin k) R => N (f i) j) (Matrix.one_mul M)
theorem chooseRows_scale {R : Type} [CommRing R] (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q : Polynomial R) (f : Fin k → Col a b) :
    D^baseWeight a b * stackDet e (tableau P Q a b m) (chooseRows R f) =
    D^(∑ i, index (f i)) * stackDet e (panel D P Q a b m) (chooseRows R f) := by
  let g : Fin m ⊕ Fin k → R := Sum.elim (fun _ => 1) (fun i => D^index (f i))
  let h : Fin m ⊕ Fin k → R := fun i => D^index (e i)
  have hg : D^(∑ i, index (f i)) = ∏ i, g i := by
    simp [g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
  have hh : D^baseWeight a b = ∏ i,h i := by
    unfold h baseWeight
    rw [prod_pow_eq_pow_sum,Equiv.sum_comp e index]
  rw [hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i =>
    change D^index (e j)*shiftRow P Q i (e j) = 1*(D^index (e j)*shiftRow P Q i (e j))
    rw [one_mul]
  | inr i =>
    change D^index (e j)*chooseRows R f i (e j) = D^index (f i)*chooseRows R f i (e j)
    simp only [chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
    split_ifs with he
    · rw [he]
    · rw [mul_zero,mul_zero]
theorem Budget.minor (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (f : Fin k → Col a b)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (hf : (∑ i,index (f i)) ≤ tailWeight t k) :
    WeightCap w (tariff d x k t*c+m*s)
      (D^(tailWeight t k - ∑ i,index (f i)) *
       stackDet e (tableau P Q a b m) (chooseRows _ f)) := by
  let L : Fin m ⊕ Fin k → ℕ := Sum.elim Fin.val (fun i => index (f i))
  let J : Fin m ⊕ Fin k → ℕ := Sum.elim (fun _ => s) (fun _ => 0)
  refine price_pad L (fun i => index (e i)) J ?_ ?_ ?_ hD
  · rintro (i|i) j
    · exact h.row (i.isLt.trans_le hn) (e j)
    · change Priced w c 0 (index (f i)) (index (e j)) (chooseRows _ f i (e j))
      simp only [chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
      split_ifs with he
      · rw [he]
        exact fun _ => ⟨le_rfl,WeightCap.one.mono (Nat.zero_le _)⟩
      · exact fun h => (h rfl).elim
  · rw [Equiv.sum_comp e index,Fintype.sum_sum_type]
    change _ + (ladder m + (∑ i,index (f i))) ≤ _ + baseWeight a b
    have := price_identity ha hb hm hd t
    omega
  · simp [J,Fintype.sum_sum_type]
end Dew71
end
end

/- AtlasDewPlate71 -/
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
theorem shift_limit (ha : A.natDegree ≤ t) (hb : B.natDegree ≤ t)
    {f : Fin k → Col a b} (hf : tailWeight t k < (∑ i,index (f i))) :
    (chooseRows F f * shifts A B a b k).det = 0 := by
  rw [chooseRows_mul,det_apply']
  refine sum_eq_zero fun π _ => ?_
  suffices H : ∏ i, (shifts A B a b k) (f (π i)) i = 0 from (mul_eq_zero_of_right _ H)
  by_contra he
  have hi (i : Fin k) : index (f (π i)) ≤ t+i.val := by
    have hn := prod_ne_zero_iff.mp he i (mem_univ i)
    by_contra! h
    apply hn
    cases hj : f (π i) with
    | inl j =>
      rw [hj] at h
      change (A * Polynomial.X^i.val).coeff j = 0
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X_pow]; exact (Nat.add_le_add_right ha _).trans_lt h))
    | inr j =>
      rw [hj] at h
      change (B * Polynomial.X^i.val).coeff j = 0
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X_pow]; exact (Nat.add_le_add_right hb _).trans_lt h))
  apply hf.not_ge
  have h := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [Equiv.sum_comp π (fun i => index (f i)),sum_add_distrib] at h
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,tailWeight,ladder] using h
def Fits (φ : MvPolynomial σ E →+* F) (w : σ → ℕ) (m : ℕ) (v : F) :=
  ∃ g, WeightCap w m g ∧ φ g = v
theorem Fits.zero : Fits φ w m 0 := ⟨0,WeightCap.zero,map_zero _⟩
theorem Fits.sum {ι : Type} {S : Finset ι} {v : ι → F}
    (h : ∀ i ∈ S, Fits φ w m (v i)) : Fits φ w m (∑ i ∈ S,v i) := by
  choose! g hc he using h
  exact ⟨_,WeightCap.sum hc,by rw [map_sum]; exact sum_congr rfl he⟩
theorem Fits.scal {v : F} (h : Fits φ w m v) (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (z : E) : Fits φ w m (ρ z * v) := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_,hg.scal z,by rw [map_mul,hc]⟩
namespace Common
variable (H : Common φ ρ e D P Q A B)
include H
theorem minor (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (f : Fin k → Col a b) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      (((φ D)^baseWeight a b)⁻¹ * ((φ D)^tailWeight (x+d) k *
        φ (stackDet e (panel D P Q a b m) (chooseRows _ f)))) := by
  rcases le_or_gt (∑ i,index (f i)) (tailWeight (x+d) k) with hf|hf
  · refine ⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (baseWeight a b) H.unit)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
    rw [←map_pow,←map_mul,←map_pow,←map_mul]
    apply congrArg φ
    rw [mul_left_comm,chooseRows_scale,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
  have hc := H.mul (chooseRows E f)
  rw [chooseRows_map,chooseRows_map,shift_limit (A:=A) (B:=B)
    (by have := H.capA; omega) (by have := H.capB;omega) hf,mul_zero] at hc
  rw [hc,mul_zero,mul_zero]
  exact Fits.zero
theorem all (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (N : Matrix (Fin k) (Col a b) E) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      ((((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c) *
        (N.map ρ * shifts A B a b k).det) := by
  rw [mul_assoc,mul_assoc,←H.mul,← Matrix.mul_one (N.map MvPolynomial.C),
    stack_sum,map_sum,mul_sum,mul_sum]
  refine Fits.sum fun f _ => ?_
  have hh := (H.minor h hD ha hb hm hd hn f).scal H.coeff (∏ i,N i (f i))
  rw [map_mul,map_prod]
  simp_rw [Matrix.map_apply,H.coeff]
  rw [map_prod] at hh
  rw [mul_left_comm ((φ D)^tailWeight (x+d) k),mul_left_comm (((φ D)^baseWeight a b)⁻¹)]
  exact hh
end Common
end Dew71
end
end

/- AtlasDewVander71 -/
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
def readRow (u : Fin k → E) (y : Fin k → Bool) (a b : ℕ) : Matrix (Fin k) (Col a b) E :=
  Matrix.of fun i j => eval (u i) (pairColumns (if y i then 1 else 0) (if y i then 0 else 1) j)
theorem readRow_mul (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (u : Fin k → E) (y : Fin k → Bool) (ρ : E →+* F) (i j : Fin k) :
    ((readRow u y a b).map ρ * shifts A B a b k) i j =
      eval (ρ (u i)) (if y i then A else B) * ρ (u i ^ j.val) := by
  let U : Polynomial F := if y i then 1 else 0
  let V : Polynomial F := if y i then 0 else 1
  let L := fun i : Fin k => leval (ρ (u i))
  have hrow (l : Col a b) :
      (readRow u y a b).map ρ i l = completion U V L a b i l := by
    change ρ (eval (u i) (pairColumns _ _ l)) = eval (ρ (u i)) (pairColumns U V l)
    cases l <;> cases hy : y i <;> simp [pairColumns,U,V,hy]
  rw [Matrix.mul_apply]
  simp_rw [hrow]
  rw [←Matrix.mul_apply,completion_mul A B U V L ha hb i j]
  change eval _ _ = _
  cases hy : y i <;> simp [U,V,hy]
theorem readRow_det (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (u : Fin k → E) (y : Fin k → Bool) (ρ : E →+* F) :
    ((readRow u y a b).map ρ * shifts A B a b k).det =
      (∏ i,eval (ρ (u i)) (if y i then A else B)) * ρ (vandermonde u).det := by
  rw [RingHom.map_det,←det_mul_column]
  congr 1
  ext i j
  exact readRow_mul ha hb u y ρ i j
theorem Common.evals (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (u : Fin k → E) (hu : Function.Injective u) (y : Fin k → Bool) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      ((((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c) *
        ∏ i,eval (ρ (u i)) (if y i then A else B)) := by
  have hh := (H.all h hD ha hb hm hd hn (readRow u y a b)).scal H.coeff
    (vandermonde u).det⁻¹
  rw [readRow_det H.capA H.capB,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
    mul_left_comm,inv_mul_cancel₀
      ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
  exact hh
end Dew71
end
end

/- AtlasDewInterpolate71 -/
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
theorem vander_eval (ρ : E →+* F) (u : Fin k → E) (h : A.natDegree < k) :
    (vandermonde u).map ρ *ᵥ toFn k A = fun i => eval (ρ (u i)) A := by
  funext i
  have he := functional_sum (leval (ρ (u i))) 1 (toFn k A)
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
  refine Eq.trans ?_ he
  unfold mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  change ρ (u i ^ j.val) * _ = eval _ _ * _
  rw [one_mul,eval_X_pow,map_pow]
theorem Fits.coeff_of_eval [Infinite E] (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (S : Set E) (hS : S.Finite) (v : F) (w : σ → ℕ) (m : ℕ)
    (h : ∀ z ∉ S, Fits φ w m (v * eval (ρ z) A)) (l : ℕ) :
    Fits φ w m (v * A.coeff l) := by
  let k := A.natDegree+1
  let e := hS.infinite_compl.natEmbedding _
  let u := fun i : Fin k => (e i.val).val
  have hu : Function.Injective u :=
    fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have hv := nonsing_inv_mul (vandermonde u)
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
  have hI := congrArg (fun M : Matrix (Fin k) (Fin k) E => M.map ρ) hv
  rw [Matrix.map_mul,Matrix.map_one] at hI <;> try simp
  have he : ((vandermonde u)⁻¹).map ρ *ᵥ (fun i => eval (ρ (u i)) A) = toFn k A := by
    rw [←vander_eval ρ u (show A.natDegree < k from Nat.lt_succ_self _),
      mulVec_mulVec,hI,one_mulVec]
  by_cases hl : l < k
  · change Fits φ w m (v * toFn k A ⟨l,hl⟩)
    rw [←he,mulVec,dotProduct,mul_sum]
    refine Fits.sum fun i _ => ?_
    rw [Matrix.map_apply,mul_left_comm]
    exact (h (u i) (e i.val).property).scal hc _
  rw [coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
  exact Fits.zero
end Dew71
end
end

/- AtlasDewBlock71 -/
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
theorem Fits.prod_coeff [Infinite E] (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (p : Fin k → Polynomial F) (v : F)
    (h : ∀ u : Fin k → E, Function.Injective u →
      Fits φ w m (v * ∏ i,eval (ρ (u i)) (p i))) (l : Fin k → ℕ) :
    Fits φ w m (v * ∏ i,(p i).coeff (l i)) := by
  let g := fun (s : Finset (Fin k)) (u : Fin k → E) (i : Fin k) =>
    if i ∈ s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
  have hS (s : Finset (Fin k)) (u : Fin k → E) (hu : ∀ i ∉ s, ∀ j ∉ s, u i = u j → i=j) :
      Fits φ w m (v * ∏ i,g s u i) := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      simpa [g] using h u (fun i j hh => hu i (by simp) j (by simp) hh)
    | @insert i s hi ih =>
      rw [←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i = _ from
        if_pos (mem_insert_self i s)]
      refine Fits.coeff_of_eval hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
      intro z hz
      let u' := Function.update u i z
      have hu' : ∀ a ∉ s, ∀ b ∉ s, u' a = u' b → a=b := by
        intro a ha b hb he
        by_cases ha' : a=i
        · subst a
          by_contra hb'
          simp only [u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
          exact hz ⟨b,he.symm⟩
        by_cases hb' : b=i
        · subst b
          simp only [u',Function.update_self,Function.update_of_ne ha'] at he
          exact (hz ⟨a,he⟩).elim
        apply hu a (by simp [ha,ha']) b (by simp [hb,hb'])
        simpa [u',ha',hb'] using he
      have hv := ih u' hu'
      have he : (∏ j ∈ univ.erase i, g s u' j) =
          ∏ j ∈ univ.erase i, g (insert i s) u j := by
        apply prod_congr rfl
        intro j hj
        simp [g,u',(mem_erase.mp hj).1]
      rw [←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
      simpa only [g,u',if_neg hi,Function.update_self] using hv
  simpa [g] using hS univ (fun _ => 0) (by simp)
theorem Common.block [Infinite E] (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (tariff d x k (x+d)*c+m*s)
        (v * ∏ i,(if y i then A else B).coeff (l i)) := by
  refine ⟨(((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c),
    mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
      (pow_ne_zero _ H.unit)) H.ne,fun y l => ?_⟩
  exact Fits.prod_coeff H.coeff (fun i => if y i then A else B) _
    (fun u hu => H.evals h hD ha hb hm hd hn u hu y) l
end Dew71
end
end
