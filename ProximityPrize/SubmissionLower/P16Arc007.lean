import ProximityPrize.SubmissionLower.P16Arc004
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum

section PackP16Arc005
set_option linter.all false
set_option Elab.async false

section UnitArc005
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterRich71 -/
section
/-! Imposing simultaneous orders with respect to the local rings of a
prime. Only a single chosen affine embedding is used. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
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

end Pine71
end
end

/- AsterSurface71 -/
section
/-! Passing from a uniform curve tariff to the square tariff for surfaces.
The descent parameter is integral. This avoids a limiting argument
at the price of one unit of the denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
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

end Pine71
end
end

/- AsterSampled71 -/
section
/-! The curve price at arbitrary primes, including primes with at most one
sample. Values in the ground field are automatically accounted for. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Fintype σ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ}

open Koala73.Protocol

variable {f : Family} {basis : f.Basis} {ι : K →+* E} {X₀ : E}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E} {n : ℕ} {r : Rate}
  {U S : Finset K} {j : K → σ → E} {B : Box σ}

omit [Fintype σ] in
theorem OnCurve.sub (h : OnCurve f ι X₀ j U B l n D G) (hs : S ⊆ U) :
    OnCurve f ι X₀ j S B l n D G :=
  ⟨h.scale,h.fresh,Subset.trans hs h.inside,h.inj.mono hs,
    fun z hz => h.unit z (hs hz),fun z hz => h.motion z (hs hz),h.first,h.second⟩

attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.onPrime (h : OnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K))
    (hp : P.IsPrime) (hd : dim P = 1) (hs : ∀ z ∈ U, j z ∈ zeroLocus E P) :
    Cap (load P U j (fun _ => 1)) 1 (((r.c:ℚ)/l)*coeff (B.chart E) P 1) := by
  by_cases hu : U.card ≤ 1
  · refine load_unit hd ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.scale)]
    exact_mod_cast (Nat.mul_le_mul_right l hu).trans (by simpa using hl)
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hu)
  obtain ⟨F,inst,φ,rfl⟩ := prime_map hp
  let ρ : E →+* F := φ.comp MvPolynomial.C
  have he {p : MvPolynomial σ E} (a : K) (ha : a ∈ U) (h₀ : φ p = 0) :
      eval (j a) p = 0 := by
    rw [←aeval_eq_eval]
    exact hs a ha p h₀
  have hD : φ D ≠ 0 := fun h₀ => h.unit z hz (he z hz h₀)
  have hm (c : E) : φ (G 0) ≠ ρ c := by
    intro h₀
    have h₁ : φ (G 0 - MvPolynomial.C c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr h₀
    have h₂ (a : K) (ha : a ∈ U) : eval (j a) (G 0) = c := by
      have h₃ := he a ha h₁
      rwa [eval_sub,eval_C,sub_eq_zero] at h₃
    exact hne (hv hz hz' ((h₂ z hz).trans (h₂ z' hz').symm))
  have hh := h.cap hr hn (ρ:=ρ) (fun _ => rfl) hD hm hd
  have hq : leading B (RingHom.ker φ) = coeff (B.chart E) (RingHom.ker φ) 1 := by
    rw [leading,Polynomial.leadingCoeff,coeff]
    exact congrArg _ (((B.chart E).dimension _).trans hd)
  rw [load_one h.inj,div_mul_eq_mul_div,←hq]
  exact hh

theorem OnCurve.all (h : OnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K)) :
    RateCap (B.chart E) I U j (fun _ => 1) 1 ((r.c:ℚ)/l) := by
  intro P _ hp hd
  rw [←load_incident]
  exact (h.sub incident_sub).onPrime hr hn hl (hv.mono incident_sub) hp hd
    (fun _ hz => (mem_incident.mp hz).2)

end Pine71
end
end

/- AsterDiscard71 -/
section
/-! Discarding the samples on a proper closed subset. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

theorem points_bound (hu : Set.InjOn u (T : Set J)) (hd : dim P = 0) :
    Cap (load P T u (fun _ => 1)) 0 (coeff B P 0) := by
  refine ⟨Polynomial.C (coeff B P 0),by simp,by simp,?_⟩
  filter_upwards with n
  rw [Polynomial.eval_C,load_one hu]
  have h := volume_dim_zero (B.pull P) ((B.dimension P).trans hd)
    ((T.image u).image B.image) n
  rw [B.volume_eq] at h
  exact h

theorem curve_cut (hu : Set.InjOn u (T : Set J)) (hp : P.IsPrime)
    (hd : dim P = 1) (hg : g ∉ P) (hc : Allowed B g c)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) :
    Cap (load P T u v) 1 (c*coeff B P 1) := by
  have h₁ := cut_drop hp hg
  rw [hd] at h₁
  have h₂ := points_bound (B:=B) hu (Nat.eq_zero_of_le_zero h₁)
  have h₃ := coeff_allowed hp hd hg hc
  have h₄ : coeff B (P ⊔ Ideal.span {g}) (1-1) ≤ (1:ℕ)*(c*coeff B P 1) := by
    simpa using h₃
  simpa using load_cut hv (d:=1) (by decide) h₂ h₄

omit [Finite σ] in
theorem split_load {J : Type} (p : J → Prop) [DecidablePred p] {T : Finset J}
    {u : J → σ → E} {w : J → ℕ} {a : ℚ}
    (ha : Cap (load P (T.filter p) u w) d a)
    (hb : Cap (load P (T.filter (fun z => ¬p z)) u w) d b)
    (hc : a+b ≤ c) : Cap (load P T u w) d c := by
  exact Cap.plus (fun n => (sum_filter_add_sum_filter_not T p
    (fun z => w z * localSize P (u z) n)).ge) ha hb hc

omit [Finite σ] in
theorem vanish_filter (g : MvPolynomial σ E) (P : Ideal (MvPolynomial σ E))
    (T : Finset J) (u : J → σ → E) :
    ∀ z ∈ T.filter (fun z => eval (u z) g = 0), g ∈ P ⊔ thick (u z) 1 := by
  intro z hz
  apply Ideal.mem_sup_right
  rw [thick_one,aeval_eq_eval]
  exact (mem_filter.mp hz).2

theorem discard_one (hu : Set.InjOn u (T : Set J)) (hp : P.IsPrime)
    (hd : dim P = 1) (hg : g ∉ P) (hc : Allowed B g c)
    (h : Cap (load P (T.filter (fun z => eval (u z) g ≠ 0)) u (fun _ => 1))
      1 (b*coeff B P 1)) :
    Cap (load P T u (fun _ => 1)) 1 ((b+c)*coeff B P 1) :=
  split_load (fun z => eval (u z) g = 0)
    (curve_cut (hu.mono (filter_subset _ _)) hp hd hg hc (vanish_filter g P T u)) h
    (by exact le_of_eq (by ring))

theorem RateCap.discard (h : RateCap B I T u (fun _ => 1) (d-1) b) (hb : 0 ≤ b)
    (hd : 1 < d) (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) (hc : Allowed B g c) {a : ℚ}
    (ha : Cap (load P (T.filter (fun z => eval (u z) g ≠ 0)) u (fun _ => 1))
      d (a*coeff B P d)) :
    Cap (load P T u (fun _ => 1)) d ((a+b*c)*coeff B P d) :=
  split_load (fun z => eval (u z) g = 0)
    ((h.sub (filter_subset _ _)).uniform hb hd hP hp he hg hc (vanish_filter g P T u)
      (by decide) (c:=b*c) (by simp)) ha (by exact le_of_eq (by ring))

end Pine71
end
end

/- AsterValue71 -/
section
/-! A law involving only the value coordinate bounds the number of
distinct samples by its ordinary degree. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] {w : σ → ℕ} {n t c : ℕ}
  {Q : MvPolynomial σ E} {x : σ → E} {i : σ}

def diagonal : MvPolynomial σ E →ₐ[E] Polynomial E :=
  aeval fun _ => Polynomial.X

theorem diagonal_degree (Q : MvPolynomial σ E) : (diagonal Q).natDegree ≤ Q.totalDegree := by
  conv_lhs => rw [as_sum Q,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  rw [diagonal,aeval_monomial,Finsupp.prod,Finset.prod_pow_eq_pow_sum,Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact le_totalDegree ha

theorem diagonal_only (h : ∀ j ∈ Q.vars, j = i) :
    Polynomial.aeval (R:=E) (MvPolynomial.X (R:=E) i) (diagonal Q) = Q := by
  let φ := (Polynomial.aeval (R:=E) (MvPolynomial.X (R:=E) i)).comp
    (diagonal : MvPolynomial σ E →ₐ[E] Polynomial E)
  change φ.toRingHom Q = (RingHom.id _ ) Q
  apply hom_congr_vars _ _ rfl
  · ext c
    simp [φ,diagonal]
  intro j hj _
  simp [φ,diagonal,h j hj]

theorem diagonal_zero (h : ∀ j ∈ Q.vars, j = i) (hx : eval x Q = 0) :
    Polynomial.eval (x i) (diagonal Q) = 0 := by
  let φ := (aeval (R:=E) x).comp (Polynomial.aeval (R:=E) (MvPolynomial.X (R:=E) i))
  have hh : φ = Polynomial.aeval (x i) := by
    ext
    simp [φ]
  rw [←Polynomial.coe_aeval_eq_eval,←hh]
  rw [show φ (diagonal Q) = aeval x (Polynomial.aeval (R:=E) (MvPolynomial.X (R:=E) i) (diagonal Q)) from rfl,
    diagonal_only h,aeval_eq_eval,hx]

theorem value_bound {J : Type} {T : Finset J} {u : J → σ → E}
    (h : ∀ j ∈ Q.vars, j = i) (hQ : Q ≠ 0)
    (hi : Set.InjOn (fun z => u z i) (T : Set J))
    (hx : ∀ z ∈ T, eval (u z) Q = 0) : T.card ≤ Q.totalDegree := by
  have hD : diagonal Q ≠ 0 := by
    intro he
    exact hQ ((diagonal_only h).symm.trans (by rw [he,map_zero]))
  rw [←card_image_of_injOn hi]
  refine (Polynomial.card_le_degree_of_subset_roots (p:=diagonal Q) ?_).trans (diagonal_degree Q)
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact (Polynomial.mem_roots hD).mpr (diagonal_zero h (hx z hz))

end Pine71
end
end

/- AsterJets71 -/
section
/-! A family of jets and compatible affine weights. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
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

theorem JetData.onCurve (h : JetData f ι u d j T i n)
    (hQ : Law Q i b w) (hc : Speeds B l s v) (hb : 2*(b-1) ≤ s)
    (hw : 2*(w-i.val)+1 ≤ v) (hv : ∀ z ∈ T, eval (j z) Q = 0)
    (ha : ∀ z ∈ T, eval (j z) (pderiv i Q) ≠ 0) :
    let m := Implicit.motion d (after i) Q i 0
    OnCurve f ι u j T B l n m.D (m.flow d) := by
  intro m
  have hs : m.Small B.S s := hc.first.symm ▸ hQ.first hc.ordinary hb
  have ht : m.Small B.T v := hc.second.symm ▸ hQ.second hw
  refine ⟨hc.pos,h.fresh,h.inside,h.inj,fun z hz => ?_,?_,
    ⟨s,hc.horizontal,hs.denom,fun _ _ => hs.flow _ _⟩,
    ⟨v,hc.vertical,ht.denom,fun _ _ => ht.flow _ _⟩⟩
  · simpa only [m,Implicit.motion,eval_mul] using mul_ne_zero (ha z hz) (ha z hz)
  intro z hz a hₐ
  have hr := (h.aligned z hz).regular hQ.upper (hv z hz) (ha z hz)
  have he : freeze i (j z) 0 = (translate ι u (f.g z)).coeff 0 := by
    simpa [freeze] using h.init z hz
  have hh := hr.run (fun t => (translate ι u (f.g z)).coeff t) he
    (translated_derivative h.constant h.unit (f.g z)) h.char a hₐ
  rw [flow_value hQ.upper,kept_value (small_mask (d:=d) hQ.upper).denom] at hh
  exact hh

end Pine71
end
end

/- AsterDescend71 -/
section
/-! Any prime over a scalar equation admits a first nonzero partial.
One can descend past the last jet without changing the two speed caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

theorem total_of_cap {σ : Type} {H : MvPolynomial σ E}
    (h : WeightCap (fun _ => 1) b H) : H.totalDegree ≤ b := by
  apply Finset.sup_le
  intro a ha
  change Finsupp.degree a ≤ _
  rw [Finsupp.degree_eq_weight_one]
  exact h a ha

theorem ordinary_partial (Q : MvPolynomial Coord E) (i : Coord) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree-1 :=
  total_of_cap ((WeightCap.of_total le_rfl).pd i)

theorem has_variable (hP : P ≠ ⊤) (h : Q ∈ P) (hne : Q ≠ 0) : Q.vars.Nonempty := by
  by_contra hn
  have he := vars_eq_empty_iff_eq_C.mp (not_nonempty_iff_eq_empty.mp hn)
  have h₀ : Q.coeff 0 ≠ 0 := fun h => hne (he.trans (by rw [h,map_zero]))
  apply hP
  rw [Ideal.eq_top_iff_one]
  rw [he] at h
  have h' := Ideal.mul_mem_left P (C (Q.coeff 0)⁻¹) h
  rwa [←map_mul,inv_mul_cancel₀ h₀,map_one] at h'

theorem Law.descend [CharP E p] (h : Law Q i b w) (hi : i ∈ Q.vars)
    (hp : b < p) (hP : P ≠ ⊤) (hq : Q ∈ P) :
    ∃ F k a, Law F k b a ∧ k ≤ i ∧ a-k.val ≤ w-i.val ∧ F ∈ P ∧ pderiv k F ∉ P := by
  induction b using Nat.strong_induction_on generalizing Q i w with
  | ind b ih =>
    by_cases hd : pderiv i Q ∈ P
    · have hz := active_partial (h.ordinary.trans_lt hp) hi
      have hv := has_variable hP hd hz
      let k := (pderiv i Q).vars.max' hv
      have hk : k ∈ (pderiv i Q).vars := max'_mem _ _
      have hl : Law (pderiv i Q) k (b-1) (w-i.val) :=
        ⟨total_of_cap ((WeightCap.of_total h.ordinary).pd i),h.index.pd i,
          fun _ ha => le_max' _ _ ha⟩
      have hb : 0 < b := by
        have hi' : Q.degreeOf i ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hi
        exact (Nat.pos_of_ne_zero hi').trans_le ((degreeOf_le_totalDegree Q _).trans h.ordinary)
      obtain ⟨F,m,t,hf,hm,ht,h₁,h₂⟩ := ih (b-1) (by omega) hl hk (by omega) hd
      exact ⟨F,m,t,⟨hf.ordinary.trans (by omega),hf.index,hf.upper⟩,
        hm.trans (active_pd h.upper _ hk),ht.trans (Nat.sub_le _ _),h₁,h₂⟩
    exact ⟨Q,i,w,h,le_rfl,le_rfl,hq,hd⟩

end Pine71
end
end

/- AsterScalar71 -/
section
/-! Unconditional affine curve and surface tariffs on a scalar equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

theorem JetData.onPrime (h : JetData f ι u d j T i n)
    (hQ : Law Q i b w) (hc : Speeds B l s v) (hb : 2*(b-1) ≤ s)
    (hw : 2*(w-i.val)+1 ≤ v) (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hp : P.IsPrime) (hd : dim P = 1)
    (hs : ∀ z ∈ T, j z ∈ zeroLocus E P) (hq : Q ∈ P) (ha : pderiv i Q ∉ P) :
    Cap (load P T j (fun _ => 1)) 1 (((r.c+1:ℚ)/l)*coeff (B.chart E) P 1) := by
  rw [add_div]
  apply discard_one h.inj hp hd ha (hQ.allowed hc hb hw)
  let S := T.filter fun z => eval (j z) (pderiv i Q) ≠ 0
  have hs' : S ⊆ T := filter_subset _ _
  have H := h.sub hs' (le_refl i)
  have hv (z : K) (hz : z ∈ S) : eval (j z) Q = 0 := by
    rw [←aeval_eq_eval]
    exact hs _ (hs' hz) Q hq
  have hon := H.onCurve hQ hc hb hw hv (fun z hz => (mem_filter.mp hz).2)
  refine hon.onPrime hr hn hl ?_ hp hd (fun z hz => hs z (hs' hz))
  simpa only [Motion.flow,eval_X,Implicit.motion] using H.values

theorem JetData.curve [CharP E p] (h : JetData f ι u d j T i n)
    (hQ : Law Q i b w) (hi : i ∈ Q.vars) (hchar : b < p)
    (hc : Speeds B l s v) (hb : 2*(b-1) ≤ s) (hw : 2*(w-i.val)+1 ≤ v)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) (Ideal.span {Q}) T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P hP hp hd
  obtain ⟨F,k,a,H,hk,ha,h₁,h₂⟩ := hQ.descend hi hchar hp.ne_top
    (hP (Ideal.mem_span_singleton_self Q))
  rw [←load_incident]
  exact (h.sub incident_sub hk).onPrime H hc hb (by omega) hr hn hl hp hd
    (fun _ hz => (mem_incident.mp hz).2) h₁ h₂

theorem JetData.surface [CharP E p] (h : JetData f ι u d j T i n)
    (hQ : Law Q i b w) (hi : i ∈ Q.vars) (hchar : b < p)
    (hc : Speeds B l s v) (hb : 2*(b-1) ≤ s) (hw : 2*(w-i.val)+1 ≤ v)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) (Ideal.span {Q}) T j (fun _ => 1) 2 (((117790:ℚ)/l)^2) := by
  have h₁ : RateCap (B.chart E) (Ideal.span {Q}) T j (fun _ => 1) 1 (↑(r.c+1:ℕ)/(l:ℚ)) :=
    by simpa using h.curve hQ hi hchar hc hb hw hr hn hl
  refine (h₁.surface (by omega) hc.pos).mono ?_
  have h₂ := hr.bounds
  have h₃ : (r.c:ℚ) + 1 ≤ 117790 := by exact_mod_cast h₂.2.2.2.2.1
  rw [Nat.cast_add,Nat.cast_one,pow_two,div_mul_div_comm,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₄ : (r.c:ℚ)+2 ≤ 117790 := by
    exact_mod_cast hr.tight
  exact mul_le_mul h₃ (by linarith) (by positivity) (by positivity)

end Pine71
end
end

/- AsterStill71 -/
section
/-! Vanishing to high order for a derivation at a prime. A transverse
element must lower the order by exactly one below the characteristic. -/
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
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
end Pine71
end
end

/- AsterTransverse71 -/
section
/-! A non-tangent derivation compresses repeated vanishing into a degree
comparison. Iterating ideal quotients by one transverse element avoids
smoothness or local uniformizer hypotheses. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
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

end Pine71
end
end

/- AsterVary71 -/
section
/-! Projection to the first three coordinates. Adjoining one free
coordinate defines a cylinder, with an explicit interpolation proof
for its Hilbert bound in the next file. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Projection
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E F : Type} [Field E] [Field F] {n : ℕ}
  {P : Ideal (MvPolynomial (Fin 4) E)} {H : MvPolynomial (Fin 4) E}
  {φ : MvPolynomial (Fin 4) E →+* F}

def lower (E : Type) [Field E] : MvPolynomial (Fin 3) E →ₐ[E] MvPolynomial (Fin 4) E :=
  rename Fin.castSucc

def base (P : Ideal (MvPolynomial (Fin 4) E)) := P.comap (lower E)

def sectionAt (c : E) : MvPolynomial (Fin 4) E →ₐ[E] MvPolynomial (Fin 3) E :=
  aeval ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,C c]

theorem section_degree (c : E) (H : MvPolynomial (Fin 4) E) :
    (sectionAt c H).totalDegree ≤ H.totalDegree := by
  apply mapped_price _ (WeightCap.of_total le_rfl)
  intro i
  fin_cases i <;> simp

variable (φ)
def line (i : Fin 4) : Polynomial F :=
  if i=3 then Polynomial.X else Polynomial.C (φ (MvPolynomial.X i))

def vary : MvPolynomial (Fin 4) E →+* Polynomial F :=
  eval₂Hom (Polynomial.C.comp (φ.comp MvPolynomial.C)) (line φ)

theorem vary_C (c : E) : vary φ (C c) = Polynomial.C (φ (C c)) := eval₂Hom_C ..

theorem vary_X (i : Fin 4) : vary φ (MvPolynomial.X i) = line φ i :=
  eval₂Hom_X' ..

theorem vary_degree (H : MvPolynomial (Fin 4) E) :
    (vary φ H).natDegree ≤ H.totalDegree := by
  conv_lhs => rw [as_sum H,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  rw [vary,eval₂Hom_monomial,RingHom.comp_apply,Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le ..).trans
    ((Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ (le_totalDegree ha)))
  change _ ≤ ∑ j ∈ a.support, a j
  refine sum_le_sum fun j _ => ?_
  have hj : (line φ j).natDegree ≤ 1 := by unfold line;split <;> simp
  simpa using Polynomial.natDegree_pow_le_of_le (a j) hj

theorem recover (H : MvPolynomial (Fin 4) E) :
    Polynomial.eval (φ (MvPolynomial.X 3)) (vary φ H) = φ H := by
  induction H using MvPolynomial.induction_on with
  | C r => rw [vary_C,Polynomial.eval_C]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,vary_X,line]
    split
    · subst i; rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]

theorem slice (c : E) (H : MvPolynomial (Fin 4) E) :
    Polynomial.eval (φ (C c)) (vary φ H) = φ (lower E (sectionAt c H)) := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [sectionAt,lower,vary_C]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,map_mul,map_mul,vary_X]
    congr 1
    fin_cases i <;> simp [line,sectionAt,lower,Fin.castSucc]

theorem diff (H : MvPolynomial (Fin 4) E) :
    Polynomial.derivative (vary φ H) = vary φ (pderiv 3 H) := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [vary_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.derivative_mul,hp,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul]
    rw [vary_X,pderiv_X,Pi.single_apply]
    by_cases e : i=3
    · subst i;simp [line];ring
    simp [line,e,Ne.symm e,mul_comm]

theorem cylinder_le : RingHom.ker (vary φ) ≤ RingHom.ker φ := by
  intro p hp
  rw [RingHom.mem_ker,←recover φ p,(RingHom.mem_ker.mp hp),Polynomial.eval_zero]

theorem proper (h : pderiv 3 H ∉ RingHom.ker φ) : H ∉ RingHom.ker (vary φ) := by
  intro he
  apply h
  apply cylinder_le
  rw [RingHom.mem_ker,←diff,RingHom.mem_ker.mp he,map_zero]

end Pine71.Projection
end
end

/- AsterCylinder71 -/
section
/-! Bounding the Hilbert function of a cylinder by evaluating the last
variable at N+1 distinct points. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Projection
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E F : Type} [Field E] [Field F] {n : ℕ}
  {P : Ideal (MvPolynomial (Fin 4) E)} {H : MvPolynomial (Fin 4) E}
  {φ : MvPolynomial (Fin 4) E →+* F}

variable (φ)

theorem section_le (c : E) :
    RingHom.ker (vary φ) ≤ (base (RingHom.ker φ)).comap (sectionAt c) := by
  intro p h
  change φ (lower E (sectionAt c p)) = 0
  rw [←slice,RingHom.mem_ker.mp h,Polynomial.eval_zero]

def projected (c : E) :
    (MvPolynomial (Fin 4) E ⧸ RingHom.ker (vary φ)) →ₐ[E]
      (MvPolynomial (Fin 3) E ⧸ base (RingHom.ker φ)) :=
  Ideal.quotientMapₐ _ (sectionAt c) (section_le φ c)

theorem projected_mk (c : E) (H : MvPolynomial (Fin 4) E) :
    projected φ c (Ideal.Quotient.mk _ H) = Ideal.Quotient.mk _ (sectionAt c H) := rfl

def sectionLinear (c : E) (n : ℕ) : quotientDegreeLE (RingHom.ker (vary φ)) n →ₗ[E]
    quotientDegreeLE (base (RingHom.ker φ)) n :=
  ((projected φ c).toLinearMap.domRestrict _).codRestrict _ (by
    rintro ⟨x,hx⟩
    obtain ⟨H,hH,rfl⟩ := mem_quotientDegreeLE.mp hx
    exact mk_mem_quotientDegreeLE ((section_degree c H).trans hH))

theorem cylinder_bound [Infinite E] (n : ℕ) :
    affineHilbertFunction (RingHom.ker (vary φ)) n ≤
      (n+1)*affineHilbertFunction (base (RingHom.ker φ)) n := by
  obtain ⟨T,hT⟩ := Infinite.exists_subset_card_eq E (n+1)
  let L := LinearMap.pi (fun c : T => sectionLinear φ c.val n)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨x,hx⟩ h
    obtain ⟨H,hH,rfl⟩ := mem_quotientDegreeLE.mp hx
    apply Subtype.ext
    change Ideal.Quotient.mk _ H = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,RingHom.mem_ker]
    by_contra hn
    let ρ := φ.comp MvPolynomial.C
    have hh : (T.image ρ).card ≤ (vary φ H).natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro a ha
      obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
      apply (Polynomial.mem_roots hn).mpr
      change Polynomial.eval (φ (C c)) (vary φ H) = 0
      rw [slice]
      have hz := congrArg Subtype.val (congrFun h ⟨c,hc⟩)
      change Ideal.Quotient.mk (base (RingHom.ker φ)) (sectionAt c H) = 0 at hz
      exact Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [card_image_of_injective _ ρ.injective,hT] at hh
    exact (Nat.lt_irrefl n) (hh.trans ((vary_degree φ H).trans hH))
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_pi_fintype,hT,affineHilbertFunction] using hb

theorem cylinder_dim [Infinite E] :
    dim (RingHom.ker (vary φ)) ≤ 1 + dim (base (RingHom.ker φ)) := by
  let L := RingHom.ker (vary φ)
  let U := base (RingHom.ker φ)
  let M := (Polynomial.X + 1) * affineHilbertPolynomial U
  have he : ∀ᶠ n : ℕ in atTop, (affineHilbertPolynomial L).eval (n:ℚ) ≤ M.eval (n:ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial L,
      eventually_eval_affineHilbertPolynomial U] with n hl hu
    unfold M
    rw [hl,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,hu]
    exact_mod_cast cylinder_bound φ n
  have h := (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg L) he).1
  exact h.trans ((Polynomial.natDegree_mul_le ..).trans
    (Nat.add_le_add_right (by simp) _))

theorem base_lower [Infinite E] (h : H ∈ RingHom.ker φ) (h' : pderiv 3 H ∉ RingHom.ker φ)
    (hd : dim (RingHom.ker φ) = 2) : 2 ≤ dim (base (RingHom.ker φ)) := by
  have hv := cylinder_dim φ
  have hp : (RingHom.ker (vary φ)).IsPrime := RingHom.ker_isPrime _
  have hi : RingHom.ker (vary φ) ⊔ Ideal.span {H} ≤ RingHom.ker φ :=
    sup_le (cylinder_le φ) ((Ideal.span_singleton_le_iff_mem _).mpr h)
  have h₁ : dim (RingHom.ker φ) ≤ dim (RingHom.ker (vary φ)) - 1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hi).trans (cut_drop hp (proper φ h'))
  omega

end Pine71.Projection
end
end

/- AsterProjection71 -/
section
/-! A two-dimensional prime in four variables at which the last partial
of H is nonzero has a second equation of degree at most its affine degree.
The equation is independent of the last variable. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Projection
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E F : Type} [Field E] [Field F] {n : ℕ}
  {P : Ideal (MvPolynomial (Fin 4) E)} {H : MvPolynomial (Fin 4) E}
  {φ : MvPolynomial (Fin 4) E →+* F}

def inclusion (P : Ideal (MvPolynomial (Fin 4) E)) :
    (MvPolynomial (Fin 3) E ⧸ base P) →ₐ[E] (MvPolynomial (Fin 4) E ⧸ P) :=
  Ideal.quotientMapₐ _ (lower E) le_rfl

theorem inclusion_inj (P : Ideal (MvPolynomial (Fin 4) E)) :
    Function.Injective (inclusion P) := by
  intro x y h
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk P (lower E a) = Ideal.Quotient.mk P (lower E b) at h
  rw [Ideal.Quotient.eq,←map_sub] at h
  exact Ideal.Quotient.eq.mpr h

theorem base_bound (P : Ideal (MvPolynomial (Fin 4) E)) (n : ℕ) :
    affineHilbertFunction (base P) n ≤ affineHilbertFunction P n := by
  have h (i : Fin 3) : inclusion P (Ideal.Quotient.mk (base P) (MvPolynomial.X i)) ∈
      quotientDegreeLE P 1 := by
    change Ideal.Quotient.mk P (lower E (MvPolynomial.X i)) ∈ _
    exact mk_mem_quotientDegreeLE (by simp [lower])
  simpa using affineHilbertFunction_le_of_injective _ (inclusion_inj P) h n

theorem base_dim [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (h : H ∈ P) (h' : pderiv 3 H ∉ P) :
    dim (base P) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [←hd]
    exact natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj P)
  obtain ⟨F,inst,φ,rfl⟩ := prime_map hp
  exact base_lower φ h h' hd

theorem base_degree (hd : dim P = 2) (he : dim (base P) = 2) :
    affineDegree (base P) ≤ affineDegree P := by
  have h := affineDegree_le_of_eventually_affineHilbertFunction_le he hd.le
    (by
      filter_upwards [eventually_eval_affineHilbertPolynomial P] with n hn
      rw [hn]
      exact_mod_cast base_bound P n)
  conv_rhs => rw [affineDegree,Polynomial.leadingCoeff,
    show (affineHilbertPolynomial P).natDegree = 2 from hd]
  exact h

theorem prime_surface {I : Ideal (MvPolynomial (Fin 3) E)} (hp : I.IsPrime)
    (hd : dim I = 2) : ∃ f, Prime f ∧ I = Ideal.span {f} := by
  have hn : I ≠ ⊥ := by
    rintro rfl
    rw [dim,natDegree_affineHilbertPolynomial_bot] at hd
    simp at hd
  obtain ⟨g,hg,he⟩ := hp.exists_mem_prime_of_ne_bot hn
  have hi : Ideal.span {g} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hg
  have hp' := Ideal.isPrime_span_singleton_of_prime he
  have h₂ := natDegree_affineHilbertPolynomial_span_singleton_add_one he.ne_zero hp'.ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h₂
  refine ⟨g,he,le_antisymm ?_ hi⟩
  intro a ha
  by_contra hf
  have h₃ : Ideal.span {g} ⊔ Ideal.span {a} ≤ I :=
    sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hl : dim I ≤ dim (Ideal.span {g}) - 1 :=
    (natDegree_affineHilbertPolynomial_le_of_le h₃).trans (cut_drop hp' hf)
  unfold dim at hl hd
  omega

theorem lower_degree3 (f : MvPolynomial (Fin 3) E) :
    (lower E f).degreeOf 3 = 0 := by
  by_contra hn
  have hv := mem_vars_iff_degreeOf_ne_zero.mpr hn
  obtain ⟨i,_,hi⟩ := mem_vars_rename Fin.castSucc f hv
  fin_cases i <;> simp [Fin.castSucc] at hi

theorem projected_equation [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (h : H ∈ P) (h' : pderiv 3 H ∉ P) :
    ∃ F ∈ P, F ≠ 0 ∧ F.degreeOf 3 = 0 ∧ (F.totalDegree:ℚ) ≤ affineDegree P := by
  have he := base_dim hp hd h h'
  have hb : (base P).IsPrime := Ideal.comap_isPrime _ _
  have ha := base_degree hd he
  obtain ⟨f,hf,heq⟩ := prime_surface hb he
  rw [heq,affineDegree_span_singleton hf.ne_zero] at ha
  have hmem : f ∈ base P := heq.symm ▸ Ideal.mem_span_singleton_self f
  refine ⟨lower E f,hmem,?_,lower_degree3 _,?_⟩
  · exact (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hf.ne_zero
  exact (Nat.cast_le.mpr (totalDegree_rename_le _ _)).trans ha

theorem independent {F : MvPolynomial (Fin 4) E} (hf : F ≠ 0) (hd : F.degreeOf 3 = 0)
    (h : pderiv 3 H ≠ 0) : F ∉ Ideal.span {H} := by
  intro hm
  obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hf
  have hh : H.degreeOf 3 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp
    (by by_contra e;exact h (pderiv_eq_zero_of_notMem_vars e))
  rw [degreeOf_mul_eq h₁ h₂] at hd
  omega

end Pine71.Projection
end
end

/- AsterCoordinates71 -/
section
/-! A separant eliminates one generator of the point ideal in
degree one, uniformly over singular lower-dimensional components. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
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

end Pine71
end
end

/- AsterSmooth71 -/
section
/-! Three lower coordinates serve as parameters on a smooth hypersurface. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {H : MvPolynomial (Fin 4) E}

theorem regular_point (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 3 H) ≠ 0) (hp : P ≤ A) (h₂ : (thick x 1)^2 ≤ A)
    (ha : ∀ i : Fin 3,offset x i.castSucc ∈ A) : thick x 1 ≤ A := by
  have hv : eval x H = 0 := by rw [←aeval_eq_eval];exact hx H hH
  have he (i : Fin 4) (hi : i ≠ 3) : offset x i ∈ A := by
    have hi' : i.val < 3 := by omega
    exact ha ⟨i.val,hi'⟩
  apply point_le
  intro i
  by_cases hi : i = 3
  · subst i
    have hl := linear_point 3 he h₂ H
    rw [hv,map_zero,sub_zero] at hl
    have hh := Ideal.sub_mem _ (hp hH) hl
    rw [sub_sub_cancel] at hh
    have hd := Ideal.mul_mem_left _ (C ((eval x (pderiv 3 H))⁻¹)) hh
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
  · exact he i hi

theorem regular_three (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 3 H) ≠ 0) : ReducedBy P x 3 0 := by
  let L := [offset x 0,offset x 1,offset x 2]
  have hg : ∀ i : Fin 3,offset x i.castSucc ∈ cutList L := by
    intro i
    apply cutList_sub le_rfl
    fin_cases i <;> simp [L,Fin.castSucc]
  refine ⟨L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨offset_mem _ _,offset_mem _ _,offset_mem _ _,bot_le⟩
  rw [pow_zero,mul_one,pow_one]
  exact regular_point hx hH hs (le_sup_left.trans le_sup_left) le_sup_right
    (fun i => Ideal.mem_sup_left (Ideal.mem_sup_right (hg i)))

end Pine71
end
end

/- AsterInitial71 -/
section
/-! The first nonzero homogeneous component detects an admissible
direction avoiding any specified coordinate hyperplane. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {p : MvPolynomial σ E} {τ : Type}

theorem initial_form [Infinite E] (hp : p ≠ 0) (h0 : p.coeff 0 = 0) (i : σ) :
    ∃ (e : ℕ) (v : σ → E),v i ≠ 0 ∧
      eval v (homogeneousComponent (e+1) p) ≠ 0 ∧
      p ∈ idealOfVars σ E ^ (e+1) ∧
      p-homogeneousComponent (e+1) p ∈ idealOfVars σ E ^ (e+2) := by
  obtain ⟨a,ha,he⟩ := Finset.exists_min_image p.support Finsupp.degree (support_nonempty.mpr hp)
  have h : a.degree ≠ 0 := fun hh =>
    (mem_support_iff.mp ha) (by rwa [(Finsupp.degree_eq_zero_iff a).mp hh])
  obtain ⟨e,he'⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hn : homogeneousComponent (e+1) p ≠ 0 := by
    intro h'
    have hh := coeff_homogeneousComponent (e+1) p a
    simp only [h',if_pos he'] at hh
    exact mem_support_iff.mp ha hh.symm
  obtain ⟨v,hv⟩ : ∃ v : σ → E, eval v (MvPolynomial.X i * homogeneousComponent (e+1) p) ≠ 0 := by
    by_contra! h'
    apply mul_ne_zero (X_ne_zero i) hn
    exact MvPolynomial.funext fun v => (h' v).trans (map_zero _).symm
  rw [map_mul,eval_X] at hv
  refine ⟨e,v,left_ne_zero_of_mul hv,right_ne_zero_of_mul hv,?_,?_⟩
  · rw [mem_pow_idealOfVars_iff]
    exact fun x hx => he'.symm.trans_le (he x hx)
  rw [mem_pow_idealOfVars_iff']
  intro b hb
  rw [coeff_sub,coeff_homogeneousComponent]
  split_ifs with h'
  · simp
  · have hh : p.coeff b = 0 := by
      by_contra hn'
      have hl := he b (mem_support_iff.mpr hn')
      omega
    rw [hh,sub_zero]

theorem component_line (n : ℕ) (p : MvPolynomial σ E) (v : σ → E)
    (z : MvPolynomial τ E) :
    aeval (fun i => z*C (v i)) (homogeneousComponent n p) =
      z^n*C (eval v (homogeneousComponent n p)) := by
  let _ := Fintype.ofFinite σ
  rw [homogeneousComponent_apply,map_sum,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hh : a.degree = n := (mem_filter.mp ha).2
  rw [aeval_monomial,eval_monomial,Finsupp.prod_pow,Finsupp.prod_pow,
    ←hh,Finsupp.degree_eq_sum,map_mul,map_prod]
  simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,map_pow,MvPolynomial.algebraMap_eq]
  ring

end Pine71
end
end

/- AsterDifference71 -/
section
/-! Divided differences of products at nearby points. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {τ : Type} {F G : MvPolynomial τ E →ₐ[E] MvPolynomial σ E}

theorem map_origin {p : MvPolynomial τ E}
    (hF : ∀ i,F (MvPolynomial.X i) ∈ D) (hp : p ∈ idealOfVars τ E ^ n) :
    F p ∈ D^n := by
  have he : (idealOfVars τ E).map F ≤ D := by
    rw [Ideal.map_le_iff_le_comap,idealOfVars,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hF i
  have hh := Ideal.pow_right_mono (n:=n) he
  rw [←Ideal.map_pow] at hh
  exact hh (Ideal.mem_map_of_mem _ hp)

theorem map_difference (h : ∀ i,F (MvPolynomial.X i)-G (MvPolynomial.X i) ∈ A)
    (p : MvPolynomial τ E) : F p-G p ∈ A := by
  have he : (Ideal.Quotient.mkₐ E A).comp F = (Ideal.Quotient.mkₐ E A).comp G := by
    ext i
    exact Ideal.Quotient.eq.mpr (h i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he p)

theorem power_difference (h : ∀ i,F (MvPolynomial.X i)-G (MvPolynomial.X i) ∈ A)
    (hF : ∀ i,F (MvPolynomial.X i) ∈ D) (hG : ∀ i,G (MvPolynomial.X i) ∈ D)
    {p : MvPolynomial τ E} (hp : p ∈ idealOfVars τ E ^ (n+1)) :
    F p-G p ∈ A * D^n := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero,mul_one]
    exact map_difference h p
  | succ n ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun u hu v hv => ?_) (fun u v hu hv => ?_)
    · rw [map_mul,map_mul,show F u * F v-G u * G v =
        (F u-G u)*G v + (F v-G v)*F u by ring]
      apply Ideal.add_mem
      · have hv' : G v ∈ D := by
          simpa using map_origin (n:=1) hG (show v ∈ idealOfVars τ E ^ 1 by simpa using hv)
        rw [pow_succ,←mul_assoc]
        exact Ideal.mul_mem_mul (ih hu) hv'
      · exact Ideal.mul_mem_mul (map_difference h v) (map_origin hF hu)
    · rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ hu hv

end Pine71
end
end

/- AsterForce71 -/
section
/-! Compare a homogeneous component on a line with its value along
the actual lower coordinates. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {τ : Type} [Finite τ] {F : MvPolynomial τ E →ₐ[E] MvPolynomial σ E}
  {p : MvPolynomial τ E} {v : τ → E} {z : MvPolynomial σ E}

theorem direction_force (hF : ∀ i,F (MvPolynomial.X i) ∈ D) (hp : F p ∈ P)
    (hz : z ∈ D) (ha : ∀ i,F (MvPolynomial.X i)-z*C (v i) ∈ A)
    (h : eval v (homogeneousComponent (n+1) p) ≠ 0)
    (hp' : p ∈ idealOfVars τ E ^ (n+1))
    (hr : p-homogeneousComponent (n+1) p ∈ idealOfVars τ E ^ (n+2)) :
    z^(n+1) ∈ P ⊔ A*D^n ⊔ D^(n+2) := by
  let G : MvPolynomial τ E →ₐ[E] MvPolynomial σ E := aeval (fun i => z*C (v i))
  let H := homogeneousComponent (n+1) p
  let L := P ⊔ A*D^n ⊔ D^(n+2)
  have hG (i : τ) : G (MvPolynomial.X i) ∈ D := by
    rw [show G (MvPolynomial.X i) = z*C (v i) by simp [G]]
    exact Ideal.mul_mem_right _ _ hz
  have hm : F p-G p ∈ L := Ideal.mem_sup_left (Ideal.mem_sup_right
    (power_difference (fun i => by simpa [G] using ha i) hF hG hp'))
  have hk : G (p-H) ∈ L := Ideal.mem_sup_right (map_origin hG hr)
  rw [map_sub] at hk
  have hh := Ideal.sub_mem L (Ideal.mem_sup_left (Ideal.mem_sup_left hp))
    (Ideal.add_mem L hm hk)
  rw [sub_add_sub_cancel,sub_sub_cancel] at hh
  have he : G H = z^(n+1)*C (eval v H) := component_line ..
  rw [he] at hh
  have hv := Ideal.mul_mem_right (C ((eval v H)⁻¹)) L hh
  rwa [mul_assoc,←map_mul,mul_inv_cancel₀ h,map_one,mul_one] at hv

end Pine71
end
end

/- AsterLastPower71 -/
section
/-! A single remaining direction satisfies an initial-form equation.
This yields the reduction of powers required by the length argument. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

theorem one_direction (hZ : I ≤ D) (h : D ≤ P ⊔ A ⊔ I ⊔ D^2) (n : ℕ) :
    D^(n+1) ≤ P ⊔ A*D^n ⊔ I^(n+1) ⊔ D^(n+2) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h1 := Ideal.mul_mono ih (le_refl D)
    rw [Ideal.sup_mul,Ideal.sup_mul,Ideal.sup_mul,mul_assoc,
      ←pow_succ D,←pow_succ D,←pow_succ D] at h1
    refine h1.trans (sup_le (sup_le (sup_le
      (Ideal.mul_le_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
      (le_sup_right.trans (le_sup_left.trans le_sup_left))) ?_) le_sup_right)
    have h2 := Ideal.mul_mono (le_refl (I^(n+1))) h
    rw [Ideal.mul_sup,Ideal.mul_sup,Ideal.mul_sup,←pow_succ,mul_comm _ A] at h2
    have hu : I^(n+1) ≤ D^(n+1) := Ideal.pow_right_mono hZ _
    refine h2.trans (sup_le_sup (sup_le_sup (sup_le_sup Ideal.mul_le_right
      (Ideal.mul_mono le_rfl hu)) le_rfl) ?_)
    rw [show n.succ+2=n+1+2 by omega,pow_add D (n+1) 2]
    exact Ideal.mul_mono hu le_rfl

theorem remove_direction (hZ : g ∈ D) (h : D ≤ P ⊔ A ⊔ Ideal.span {g} ⊔ D^2)
    (h' : g^(n+1) ∈ P ⊔ A*D^n ⊔ D^(n+2)) :
    D^(n+1) ≤ P ⊔ A*D^n ⊔ D^(n+2) := by
  refine (one_direction ((Ideal.span_singleton_le_iff_mem _).mpr hZ) h n).trans
    (sup_le (sup_le le_sup_left ?_) le_sup_right)
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem]
  exact h'

end Pine71
end
end

end
end UnitArc005

section UnitArc006
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterCardOrder71 -/
section
/-! Local order charges are read out by lifting once to the full affine
space. This also works with varying orders and weights. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}

theorem cap_total (hd : Nat.card σ = d)
    (h : Cap (load (⊥ : Ideal (MvPolynomial σ E)) T u w) d c) :
    (↑(∑ z ∈ T,w z):ℚ) ≤ c*d.factorial := by
  let H := affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ E))
  have hh : H.natDegree = d := natDegree_affineHilbertPolynomial_bot.trans hd
  let M := Polynomial.C (↑(∑ z ∈ T,w z):ℚ)*H
  have hm : M.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans_eq hh
  obtain ⟨Q,hq,hc,he⟩ := h
  have hl : M.coeff d ≤ c := by
    apply le_trans _ hc
    apply Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm hq
    filter_upwards [he,eventually_eval_affineHilbertPolynomial (⊥ : Ideal (MvPolynomial σ E))]
      with n hn hn'
    unfold M H
    rw [Polynomial.eval_mul,Polynomial.eval_C,hn',←Nat.cast_mul,sum_mul]
    apply le_trans _ hn
    apply Nat.cast_le.mpr
    apply sum_le_sum
    intro z _
    have hs : localSize ⊥ (u z) n = affineHilbertFunction (⊥ : Ideal (MvPolynomial σ E)) n := by
      simpa only [volume,sum_singleton,card_singleton,one_mul] using volume_bot {u z} n
    rw [hs]
  have h₀ : (d.factorial:ℚ)*H.coeff d = 1 := by
    have h₁ : affineDegree (⊥ : Ideal (MvPolynomial σ E)) = 1 := by rw [affineDegree_bot]
    change (↑(H.natDegree.factorial):ℚ)*H.coeff H.natDegree = 1 at h₁
    rwa [hh] at h₁
  unfold M at hl
  rw [Polynomial.coeff_C_mul] at hl
  have h' := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℚ) ≤ d.factorial)
  rwa [mul_assoc,mul_comm (H.coeff d),h₀,mul_one] at h'

theorem cap_order (hd : Nat.card σ = d+1)
    (hv : ∀ z ∈ T,g ∈ thick (u z) (v z))
    (h : Cap (load (Ideal.span {g}) T u w) d c) :
    (↑(∑ z ∈ T,w z * v z):ℚ) ≤ c*d.factorial := by
  have hh : Cap (load (⊥ : Ideal (MvPolynomial σ E)) T u (fun z => w z * v z)) (d+1)
      (c/↑(d+1:ℕ)) := by
    apply load_cut (g:=g) (c:=c) (fun z hz => Ideal.mem_sup_right (hv _ hz)) (by omega)
    · simpa using h
    rw [mul_div_cancel₀ _ (by positivity)]
  have h' := cap_total hd hh
  rwa [Nat.factorial_succ,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ (by positivity)] at h'

theorem cap_points (hd : Nat.card σ = d+1)
    (hv : ∀ z ∈ T,u z ∈ zeroLocus E (Ideal.span {g}))
    (h : Cap (load (Ideal.span {g}) T u (fun _ => 1)) d c) :
    (T.card:ℚ) ≤ c*d.factorial := by
  simpa using cap_order hd (v:=fun _ => 1)
    (fun z hz => thick_one.mpr (hv z hz _ (Ideal.mem_span_singleton_self g))) h

end Pine71
end
end

end
end UnitArc006
end PackP16Arc005

section PackP16Arc007
set_option linter.all false
set_option Elab.async false

section UnitArc007
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBiv71 -/
section
/-! Two formal variables for width and local precision. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

abbrev Series := PowerSeries (PowerSeries ℤ)
def pick (i j : ℕ) : Series →+ ℤ :=
  (PowerSeries.coeff (R:=ℤ) j).toAddMonoidHom.comp
    (PowerSeries.coeff (R:=PowerSeries ℤ) i).toAddMonoidHom

theorem separate {A B : Series} (h : ∀ i j,pick i j A = pick i j B) : A=B :=
  PowerSeries.ext fun i => PowerSeries.ext fun j => h i j

def build (f : ℕ → ℕ → ℤ) : Series := PowerSeries.mk fun i => PowerSeries.mk (f i)

theorem pick_build (i j : ℕ) (f : ℕ → ℕ → ℤ) : pick i j (build f) = f i j := by
  simp [build,pick]

theorem pick_one (i j : ℕ) : pick i j 1 = if i=0 ∧ j=0 then 1 else 0 := by
  simp only [pick,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
    PowerSeries.coeff_one]
  split_ifs <;> simp_all [PowerSeries.coeff_one]

def rune (i j : ℕ) : Series :=
  (PowerSeries.X:Series)^i * PowerSeries.C ((PowerSeries.X:PowerSeries ℤ)^j)

@[simp] theorem rune_zero : rune 0 0 = 1 := by simp [rune]

theorem rune_mul (i j n m : ℕ) :
    rune i j*rune n m = rune (i+n) (j+m) := by
  simp only [rune,pow_add,map_mul]
  ring

theorem rune_pow (i j n : ℕ) : rune i j ^ n = rune (i*n) (j*n) := by
  simp only [rune,mul_pow,map_pow,pow_mul]

theorem pick_mul (i j n m : ℕ) (A : Series) :
    pick n m (rune i j * A) = if i≤n ∧ j≤m then pick (n-i) (m-j) A else 0 := by
  change PowerSeries.coeff m (PowerSeries.coeff n (rune i j*A)) = _
  rw [rune,mul_assoc,PowerSeries.coeff_X_pow_mul']
  split
  · rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
    split_ifs <;> first | rfl | omega
  rw [map_zero,if_neg (by omega)]

theorem pick_rune (i j n m : ℕ) :
    pick n m (rune i j) = if i=n ∧ j=m then 1 else 0 := by
  rw [←mul_one (rune i j),pick_mul,pick_one]
  split_ifs <;> first | rfl | omega

theorem pick_int (i j : ℕ) (x : ℤ) (A : Series) :
    pick i j (x*A) = x*pick i j A := by
  change PowerSeries.coeff j (PowerSeries.coeff i ((x:Series)*A)) = _
  rw [PowerSeries.coeff_intCast_mul,PowerSeries.coeff_intCast_mul]
  rfl

end Pine71.Biv
end
end

/- AsterDigits71 -/
section
/-! Vanishing at a base larger than the coefficient mass implies every linear interpretation vanishes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {ι : Type}

theorem digit_zero (S : Finset ι) (f : ι → ℕ) (v : ι → ℤ) (V : ℕ → Series)
    (hh : ∀ x ∈ S,f x < n)
    (hw : ∑ x ∈ S,(v x).natAbs < b)
    (hz : ∑ x ∈ S,v x * (b:ℤ)^f x = 0) :
    ∑ x ∈ S,(v x:Series)*V (f x)=0 := by
  induction n generalizing S f V with
  | zero =>
    exact sum_eq_zero fun x hx => (Nat.not_lt_zero _ (hh x hx)).elim
  | succ n ih =>
    let A := S.filter fun x => f x=0
    let B := S.filter fun x => ¬f x=0
    have hs {G : Type} [AddCommMonoid G] (g : ι → G) :
        ∑ x ∈ S,g x = (∑ x ∈ A,g x) + ∑ x ∈ B,g x :=
      (sum_filter_add_sum_filter_not _ (fun x => f x=0) _).symm
    have hw' := hw
    rw [hs] at hw'
    have he : ∑ x ∈ A,v x*(b:ℤ)^f x = ∑ x ∈ A,v x := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2,pow_zero,mul_one]
    have hn : ∑ x ∈ B,v x*(b:ℤ)^f x =
        (∑ x ∈ B,v x*(b:ℤ)^(f x-1)) * b := by
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)]
    rw [hs,he,hn] at hz
    have ha : ∑ x ∈ A,v x = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(b:ℤ))
      · rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      exact lt_of_le_of_lt (Int.natAbs_sum_le A v) (show ∑ x ∈ A,(v x).natAbs < b by omega)
    rw [ha,zero_add,mul_eq_zero] at hz
    have hb := hz.resolve_right (by omega)
    have ha' : ∑ x ∈ A,(v x:Series)*V (f x) = 0 := by
      calc
        _ = ((∑ x ∈ A,v x:ℤ):Series)*V 0 := by
          rw [Int.cast_sum,sum_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [(mem_filter.mp hx).2]
        _ = 0 := by rw [ha,Int.cast_zero,zero_mul]
    rw [hs,ha',zero_add]
    have hb' := ih B (fun x => f x-1) (fun t => V (t+1))
      (fun x hx => by
        obtain ⟨hs,hf⟩ := mem_filter.mp hx
        have := hh x hs
        omega) (by omega) hb
    apply Eq.trans _ hb'
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)]

end Pine71.Biv
end
end

/- AsterSeal71 -/
section
/-! Pack two-variable polynomials into integers with explicit width and mass bounds. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Seal where
  p : ℕ
  q : ℕ
  deg : ℕ
  weight : ℕ

def radix : ℕ := 2^48
def mark (i j : ℕ) := i+80*j
def Seal.code (s : Seal) : ℤ := (s.p:ℤ)-s.q
def Seal.atom (i j p q : ℕ) : Seal :=
  ⟨p*radix^mark i j,q*radix^mark i j,i,p+q⟩
def Seal.add (s t : Seal) : Seal :=
  ⟨s.p+t.p,s.q+t.q,max s.deg t.deg,s.weight+t.weight⟩
def Seal.mul (s t : Seal) : Seal :=
  ⟨s.p*t.p+s.q*t.q,s.p*t.q+s.q*t.p,s.deg+t.deg,s.weight*t.weight⟩
def Seal.neg (s : Seal) : Seal := ⟨s.q,s.p,s.deg,s.weight⟩
def Seal.good (s : Seal) : Bool := s.p==s.q && s.deg<80 && s.weight<radix

def Models (s : Seal) (A : Series) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℤ) (f g : ι → ℕ),
    (∀ x,f x ≤ s.deg) ∧ (∑ x,(v x).natAbs ≤ s.weight) ∧
    (∑ x,v x*(radix:ℤ)^mark (f x) (g x) = s.code) ∧
    (∑ x,(v x:Series)*rune (f x) (g x) = A)

theorem Models.sound {s : Seal} {A : Series} (h : Models s A) (hs : s.good=true) : A=0 := by
  obtain ⟨ι,I,v,f,g,hd,hw,hv,ha⟩ := h
  let : Fintype ι := I
  simp only [Seal.good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
  obtain ⟨⟨hp,hd'⟩,hw'⟩ := hs
  rw [Seal.code,hp,sub_self] at hv
  let e (x : ι) := mark (f x) (g x)
  let V (n : ℕ) := rune (n%80) (n/80)
  have hh (x : ι) (_ : x ∈ univ) : e x < univ.sup e + 1 :=
    Nat.lt_succ_of_le (le_sup (f:=e) (mem_univ x))
  have ht := digit_zero univ e v V hh (hw.trans_lt hw') hv
  rw [←ha]
  apply Eq.trans _ ht
  refine sum_congr rfl fun x _ => ?_
  have := hd x
  simp only [V,e,mark,show (f x+80*g x)%80=f x by omega,show (f x+80*g x)/80=g x by omega]

theorem Models.atom (i j p q : ℕ) :
    Models (Seal.atom i j p q) (((p:Series)-q)*rune i j) := by
  refine ⟨Unit,inferInstance,fun _ => (p:ℤ)-q,fun _ => i,fun _ => j,fun _ => le_rfl,?_,?_,?_⟩
  · simp only [Fintype.sum_unique,Seal.atom];omega
  · simp only [Fintype.sum_unique,Seal.atom,Seal.code,Nat.cast_mul,Nat.cast_pow]
    ring
  simp

end Pine71.Biv
end
end

/- AsterSealOps71 -/
section
/-! Addition, negation and multiplication preserve the numerical certificate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {x y : Seal} {A B : Series}

theorem Models.add (h : Models x A) (k : Models y B) : Models (x.add y) (A+B) := by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩ := h
  obtain ⟨J,_,b,p,q,hb,wb,cb,eb⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim f p,Sum.elim g q,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact le_max_of_le_left (ha i)
    | inr i => exact le_max_of_le_right (hb i)
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add wa wb
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ca,cb,Seal.code,Seal.add,
      Nat.cast_add]
    ring
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ea,eb]

theorem Models.neg (h : Models x A) : Models x.neg (-A) := by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩ := h
  refine ⟨I,inferInstance,fun i => -a i,f,g,ha,?_,?_,?_⟩
  · simpa only [Int.natAbs_neg,Seal.neg] using wa
  · simp only [neg_mul,sum_neg_distrib,ca,Seal.code,Seal.neg]
    ring
  simp only [Int.cast_neg,neg_mul,sum_neg_distrib,ea]

theorem Models.mul (h : Models x A) (k : Models y B) : Models (x.mul y) (A*B) := by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩ := h
  obtain ⟨J,_,b,p,q,hb,wb,cb,eb⟩ := k
  refine ⟨I × J,inferInstance,fun z => a z.1*b z.2,fun z => f z.1+p z.2,fun z => g z.1+q z.2,
    fun _ => Nat.add_le_add (ha _) (hb _),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,Int.natAbs_mul,←mul_sum,←sum_mul]
    exact Nat.mul_le_mul wa wb
  · have hp : (x.mul y).code=x.code*y.code := by
      simp only [Seal.mul,Seal.code,Nat.cast_add,Nat.cast_mul]
      ring
    rw [hp,←ca,←cb,sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show mark (f i+p j) (g i+q j)=mark (f i) (g i)+mark (p j) (q j) by unfold mark;omega,
      pow_add]
    ring
  rw [←ea,←eb,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul,←rune_mul]
  ring

end Pine71.Biv
end
end

/- AsterStamp71 -/
section
/-! Polynomial arithmetic whose evaluated certificate is sound in the power series ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Stamp where
  sigil : Seal
  val : Series
  checked : Models sigil val

namespace Stamp
def raw (i j p q : ℕ) : Stamp := ⟨_,_,Models.atom i j p q⟩
def lone (i j : ℕ) : Stamp :=
  ⟨Seal.atom i j 1 0,rune i j,by simpa using Models.atom i j 1 0⟩
def zero : Stamp :=
  ⟨Seal.atom 0 0 0 0,0,by simpa using Models.atom 0 0 0 0⟩
def one : Stamp :=
  ⟨Seal.atom 0 0 1 0,1,by simpa using Models.atom 0 0 1 0⟩
def add (x y : Stamp) : Stamp := ⟨_,_,x.checked.add y.checked⟩
def mul (x y : Stamp) : Stamp := ⟨_,_,x.checked.mul y.checked⟩
def neg (x : Stamp) : Stamp := ⟨_,_,x.checked.neg⟩
def sub (x y : Stamp) : Stamp := x.add y.neg
def pow (x : Stamp) : ℕ → Stamp
  | 0 => one
  | n+1 => (x.pow n).mul x

@[simp] theorem val_raw (i j p q : ℕ) :
    (raw i j p q).val=((p:Series)-q)*rune i j := rfl
@[simp] theorem val_lone (i j : ℕ) : (lone i j).val=rune i j := rfl
@[simp] theorem val_zero : zero.val=0 := rfl
@[simp] theorem val_one : one.val=1 := rfl
@[simp] theorem val_add (x y : Stamp) : (x.add y).val=x.val+y.val := rfl
@[simp] theorem val_mul (x y : Stamp) : (x.mul y).val=x.val*y.val := rfl
@[simp] theorem val_neg (x : Stamp) : x.neg.val= -x.val := rfl
@[simp] theorem val_sub (x y : Stamp) : (x.sub y).val=x.val-y.val := by
  rw [sub,val_add,val_neg,sub_eq_add_neg]

@[simp] theorem val_pow (x : Stamp) (n : ℕ) : (x.pow n).val=x.val^n := by
  induction n with
  | zero => rw [pow,val_one,pow_zero]
  | succ n ih => rw [pow,val_mul,ih,pow_succ]

theorem eq {x y : Stamp} (h : (x.sub y).sigil.good=true) : x.val=y.val :=
  sub_eq_zero.mp ((val_sub x y).symm.trans ((x.sub y).checked.sound h))

def total {ι : Type} (f : ι → Stamp) : List ι → Stamp
  | [] => zero
  | i::is => (f i).add (total f is)

def group {ι : Type} (f : ι → Stamp) : List ι → Stamp
  | [] => one
  | i::is => (f i).mul (group f is)

def diff (i j : ℕ) : Stamp := one.sub (lone i j)
@[simp] theorem val_diff (i j : ℕ) : (diff i j).val=1-rune i j := val_sub _ _

end Stamp
end Pine71.Biv
end
end

/- AsterStrand71 -/
section
/-! Finite sections of geometric series suffice for coefficient extraction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def strand (i j : ℕ) (v : ℕ → ℤ) : Series :=
  build fun n m => ∑ t ∈ range (n+m+1),v t * pick n m (rune (i*t) (j*t))

def Past (i j n m T : ℕ) : Prop := n < i*T ∨ m < j*T

theorem Past.bound (h : Past i j n m t) (hu : t ≤ u) : Past i j n m u :=
  h.imp (fun h => lt_of_lt_of_le h (Nat.mul_le_mul_left i hu))
    (fun h => lt_of_lt_of_le h (Nat.mul_le_mul_left j hu))

theorem Past.smaller (h : Past i j n m t) (ha : a ≤ n) (hb : b ≤ m) : Past i j a b t :=
  h.imp (fun h => lt_of_le_of_lt ha h) (fun h => lt_of_le_of_lt hb h)

theorem Past.edge (h : 0 < i+j) (n m : ℕ) : Past i j n m (n+m+1) := by
  rcases (show 1 ≤ i ∨ 1 ≤ j by omega) with hi|hj
  · exact Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hi))
  exact Or.inr (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hj))

theorem picked (hp : Past i j n m t) (v : ℕ → ℤ) :
    pick n m (strand i j v) =
      ∑ u ∈ range t,v u * pick n m (rune (i*u) (j*u)) := by
  rw [strand,pick_build]
  have he (a b : ℕ) (ha : Past i j n m a) (hab : a ≤ b) :
      ∑ u ∈ range a,v u * pick n m (rune (i*u) (j*u)) =
        ∑ u ∈ range b,v u * pick n m (rune (i*u) (j*u)) := by
    refine sum_subset (range_mono hab) fun u _ hu => ?_
    rw [mem_range] at hu
    have hz := ha.bound (le_of_not_gt hu)
    rw [pick_rune,ite_eq_right (by unfold Past at hz;omega),mul_zero]
  rcases le_total (n+m+1) t with hh|hh
  · apply he _ _ _ hh
    refine Past.edge ?_ _ _
    by_contra! hu
    obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
    simp [Past] at hp
  exact (he _ _ hp hh).symm

theorem pick_prod (n m : ℕ) (A B : Series) :
    pick n m (A*B) = ∑ p ∈ antidiagonal n,∑ q ∈ antidiagonal m,
      pick p.1 q.1 A * pick p.2 q.2 B := by
  simp only [pick, AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,PowerSeries.coeff_mul,map_sum]

theorem pick_agree {A B : Series} (h : ∀ a ≤ n,∀ b ≤ m,pick a b A=pick a b B) (C : Series) :
    pick n m (A*C) = pick n m (B*C) := by
  rw [pick_prod,pick_prod]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rw [h _ (Nat.le.intro (mem_antidiagonal.mp hp)) _ (Nat.le.intro (mem_antidiagonal.mp hq))]

theorem pick_strand (hp : Past i j n m t) (v : ℕ → ℤ) (A : Series) :
    pick n m (strand i j v * A) =
      ∑ u ∈ range t,v u * pick n m (rune (i*u) (j*u)*A) := by
  let B := ∑ u ∈ range t,(v u:Series)*rune (i*u) (j*u)
  have he : ∀ a ≤ n,∀ b ≤ m,pick a b (strand i j v)=pick a b B := by
    intro a ha b hb
    rw [picked (hp.smaller ha hb)]
    simp only [B,map_sum,pick_int]
  rw [pick_agree he]
  simp only [B,sum_mul,map_sum,mul_assoc,pick_int]

end Pine71.Biv
end
end

/- AsterGeom71 -/
section
/-! Geometric denominators along rays, with exact finite extraction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def geo (i j : ℕ) : Series := strand i j (fun _ => 1)

theorem strand_step (h : 0< i+j) (v : ℕ → ℤ) :
    strand i j v = (v 0:Series)+strand i j (fun t => v (t+1))*rune i j := by
  apply separate
  intro n m
  have hp := Past.edge h n m
  rw [picked (hp.bound (Nat.le_succ _)),map_add,pick_strand hp,sum_range_succ',add_comm]
  simp only [Nat.mul_add,mul_one,mul_zero,rune_zero,rune_mul]
  rw [←mul_one (v 0:Series),pick_int]

theorem strand_plus (i j : ℕ) (v w : ℕ → ℤ) :
    strand i j (fun t => v t+w t) = strand i j v + strand i j w := by
  apply separate
  intro n m
  simp only [map_add,strand,pick_build,add_mul,sum_add_distrib]

theorem strand_scale (i j : ℕ) (v : ℕ → ℤ) (x : ℤ) :
    strand i j (fun t => x*v t) = (x:Series)*strand i j v := by
  apply separate
  intro n m
  simp only [pick_int,strand,pick_build,mul_assoc,mul_sum]

theorem geo_inv (h : 0< i+j) : geo i j * (1-rune i j) = 1 := by
  have he := strand_step h (fun _ => 1)
  rw [Int.cast_one] at he
  rw [mul_sub,mul_one]
  exact sub_eq_iff_eq_add.mpr he

theorem geo_cut (h : 0< i+j) (n : ℕ) :
    geo i j = (∑ t ∈ range n,rune (i*t) (j*t)) + rune (i*n) (j*n)*geo i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := geo_inv h
    have hh : geo i j = 1+geo i j*rune i j := by
      rw [mul_sub,mul_one] at he
      exact sub_eq_iff_eq_add.mp he
    rw [sum_range_succ, Nat.mul_succ,Nat.mul_succ,←rune_mul]
    nth_rw 1 [ih]
    nth_rw 1 [hh]
    ring

theorem pick_geo (h : Past i j n m t) (A : Series) :
    pick n m (geo i j*A) = ∑ u ∈ range t,pick n m (rune (i*u) (j*u)*A) := by
  simp only [geo,pick_strand h,one_mul]

theorem pick_geo_width (hi : 0< i) (j n m : ℕ) (A : Series) :
    pick n m (geo i j*A) = ∑ u ∈ range (n+1),pick n m (rune (i*u) (j*u)*A) :=
  pick_geo (Or.inl (lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le_mul_of_pos_left (n+1) hi))) _

theorem pick_geo_order (hj : 0<j) (i n m : ℕ) (A : Series) :
    pick n m (geo i j*A) = ∑ u ∈ range (m+1),pick n m (rune (i*u) (j*u)*A) :=
  pick_geo (Or.inr (lt_of_lt_of_le (Nat.lt_succ_self m)
    (Nat.le_mul_of_pos_left (m+1) hj))) _

end Pine71.Biv
end
end

/- AsterRayCover71 -/
section
/-! Clear a list of geometric factors from an explicitly supplied common denominator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

abbrev Ray := ℕ × ℕ
def denominator (D : List Ray) := Stamp.group (fun p => Stamp.diff p.1 p.2) D

def basket : List Ray → Series
  | [] => 1
  | t :: ts => geo t.1 t.2 * basket ts

def cover (D : List Ray) : List Ray → Bool
  | [] => true
  | t::ts => 0<t.1+t.2 && decide (t ∈ D) && cover (D.erase t) ts

def leftover (D : List Ray) : List Ray → List Ray
  | [] => D
  | t::ts => leftover (D.erase t) ts

theorem den_cons (p : Ray) (D : List Ray) :
    (denominator (p::D)).val = (1-rune p.1 p.2) * (denominator D).val := by
  simp [denominator,Stamp.group]

theorem den_erase {D : List Ray} {p : Ray} (h : p ∈ D) :
    (denominator D).val = (1-rune p.1 p.2) * (denominator (D.erase p)).val := by
  induction D with
  | nil => contradiction
  | cons q D ih =>
    by_cases hp : p=q
    · subst q
      rw [List.erase_cons_head,den_cons]
    rw [List.erase_cons_tail (by simpa using Ne.symm hp),den_cons,den_cons q,
      ih ((List.mem_cons.mp h).resolve_left hp)]
    ring

theorem cover_eq {D T : List Ray} (h : cover D T=true) :
    basket T * (denominator D).val = (denominator (leftover D T)).val := by
  induction T generalizing D with
  | nil => rw [basket,one_mul,leftover]
  | cons p T ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [basket,leftover,den_erase h.1.2,←ih h.2]
    calc
      _ = geo p.1 p.2 * (1-rune p.1 p.2) *
          (basket T*(denominator (D.erase p)).val) := by ring
      _ = _ := by rw [geo_inv h.1.1,one_mul]

theorem basket_inv {D : List Ray} (h : D.all (fun p => decide (0<p.1+p.2))=true) :
    basket D * (denominator D).val = 1 := by
  induction D with
  | nil => rw [basket,denominator,Stamp.group,Stamp.val_one,one_mul]
  | cons p D ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [basket,den_cons,mul_mul_mul_comm,geo_inv h.1,ih h.2,mul_one]

end Pine71.Biv
end
end

/- AsterRise71 -/
section
/-! Pascal recurrence for powers of the geometric series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def rise (p n : ℕ) : ℤ := (n+p).choose p

theorem rise_start (p : ℕ) : rise p 0=1 := by simp [rise]

theorem rise_step (p n : ℕ) : rise (p+1) (n+1) = rise (p+1) n + rise p (n+1) := by
  unfold rise
  rw [←Nat.add_assoc,Nat.choose_succ_succ',show n+(p+1)=n+1+p by omega,Nat.cast_add]
  ring

theorem strand_pascal (h : 0< i+j) (p : ℕ) :
    strand i j (rise (p+1)) * (1-rune i j) = strand i j (rise p) := by
  have ha := strand_step h (rise (p+1))
  have hb := strand_step h (rise p)
  rw [rise_start,Int.cast_one] at ha hb
  simp only [rise_step,strand_plus] at ha
  rw [mul_sub,mul_one,hb]
  rw [sub_eq_iff_eq_add]
  exact ha.trans (by ring)

theorem geo_pow (h : 0< i+j) (p : ℕ) :
    geo i j ^ (p+1) = strand i j (rise p) := by
  induction p with
  | zero =>
    rw [pow_one,geo]
    simp [show rise 0 = fun _ => (1:ℤ) by ext n;simp [rise]]
  | succ p ih =>
    rw [pow_succ,ih,←strand_pascal h p,mul_assoc,mul_comm (1-rune i j),geo_inv h,mul_one]

theorem pick_pure (hp : 0 < p) (n m d : ℕ) :
    pick n m (geo 0 p ^ (d+1)) =
      if n=0 ∧ m%p=0 then rise d (m/p) else 0 := by
  have ht : Past 0 p n m (m+1) := Or.inr
    (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
  rw [geo_pow (by omega),picked ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [pick_rune,zero_mul]
    have he : p*(m/p)=m ↔ m%p=0 := by
      have hm := Nat.mod_add_div m p
      omega
    simp only [he,show 0=n ↔ n=0 from eq_comm]
    split <;> simp
  intro u _ hu
  rw [pick_rune,ite_eq_right,mul_zero]
  rintro ⟨_,rfl⟩
  exact hu (Nat.mul_div_cancel_left _ hp).symm

end Pine71.Biv
end
end

/- AsterRayBox71 -/
section
/-! Rectangular truncation on rays whose first coordinate is positive. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def Agree (w : ℕ) (A B : Series) := ∀ n ≤ w,∀ m,pick n m A=pick n m B

theorem Agree.mul {A B C D : Series} (h : Agree w A B) (g : Agree w C D) :
    Agree w (A*C) (B*D) := by
  intro n hn m
  rw [pick_agree (fun a ha b _ => h a (ha.trans hn) b),mul_comm B,mul_comm B D]
  exact pick_agree (fun a ha b _ => g a (ha.trans hn) b) B

theorem Agree.self (w : ℕ) (A : Series) : Agree w A A := by
  intro _ _ _
  rfl

def partialGeo (w i j : ℕ) := ∑ u ∈ range (w+1),rune (i*u) (j*u)

theorem agree_geo (hi : 0 < i) (w j : ℕ) : Agree w (geo i j) (partialGeo w i j) := by
  intro n hn m
  have hp : Past i j n m (w+1) :=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [geo,picked hp,one_mul,partialGeo,map_sum]

abbrev Cell := ℕ × ℕ × ℕ × ℕ
def high (x : Cell) (i j k l : ℕ) := i*x.1+j*x.2.1+k*x.2.2.1+l*x.2.2.2

def cube (w : ℕ) : Finset Cell :=
  let A := range (w+1)
  A ×ˢ A ×ˢ A ×ˢ A

def face (w a i j k l : ℕ) := (cube w).filter fun x => a+high x i j k l=w

variable {k : ℕ}

theorem mem_face (hi : 0< i) (hj : 0<j) (hk : 0<k) (hl : 0<l) {x : Cell} :
    x ∈ face w a i j k l ↔ a+high x i j k l=w := by
  simp only [face,mem_filter,cube,mem_product,mem_range,high]
  have h₁ := Nat.le_mul_of_pos_left x.1 hi
  have h₂ := Nat.le_mul_of_pos_left x.2.1 hj
  have h₃ := Nat.le_mul_of_pos_left x.2.2.1 hk
  have h₄ := Nat.le_mul_of_pos_left x.2.2.2 hl
  omega

def beam (i j k l a r s t u b : ℕ) (A : Series) :=
  geo i r * geo j s * geo k t * geo l u * rune a b * A

theorem pick_beam (hi : 0< i) (hj : 0<j) (hk : 0<k) (hl : 0<l)
    (w m a b r s t u : ℕ) (A : Series) :
    pick w m (beam i j k l a r s t u b A) =
      ∑ x ∈ cube w,pick w m (rune (high x i j k l+a) (high x r s t u+b)*A) := by
  have hh := (((((agree_geo hi w r).mul (agree_geo hj w s)).mul
    (agree_geo hk w t)).mul (agree_geo hl w u)).mul (Agree.self w (rune a b))).mul
      (Agree.self w A)
  rw [beam,hh w le_rfl]
  have rev (a b c d : Series) : a*b*c*d=d*c*b*a := by ring
  rw [rev (partialGeo w i r) (partialGeo w j s) (partialGeo w k t) (partialGeo w l u)]
  simp only [partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,rune_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  apply congrArg (pick w m)
  apply congrArg (· * A)
  apply congrArg₂ rune <;> ac_rfl

end Pine71.Biv
end
end

/- AsterRayFace71 -/
section
/-! Coefficient extraction along a bounded face at the specified width. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def Thin (A : Series) := ∀ n m,n ≠ 0 → pick n m A = 0

theorem Thin.rune0 (j : ℕ) : Thin (rune 0 j) := by
  intro n m hn
  rw [pick_rune,ite_eq_right (by omega)]

theorem Thin.geo0 (j : ℕ) : Thin (geo 0 j) := by
  intro n m hn
  rw [geo,strand,pick_build]
  refine sum_eq_zero fun t _ => ?_
  rw [Nat.zero_mul,rune0 _ n m hn,mul_zero]

theorem Thin.mul {A B : Series} (h : Thin A) (g : Thin B) : Thin (A*B) := by
  intro n m hn
  rw [pick_prod]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q _ => ?_
  by_cases he : p.1 = 0
  · have hh := mem_antidiagonal.mp hp
    rw [g _ _ (by omega),mul_zero]
  rw [h _ _ he,zero_mul]

theorem Thin.pow {A : Series} (h : Thin A) (t : ℕ) : Thin (A^t) := by
  induction t with
  | zero => rw [pow_zero,←rune_zero]; exact rune0 _
  | succ t ih => rw [pow_succ]; exact ih.mul h

def grab (m : ℕ) (A : Series) (u : ℕ) := pick 0 m (rune 0 u * A)

theorem Thin.read {A : Series} (h : Thin A) (w m i j : ℕ) :
    pick w m (rune i j * A) = if i=w then grab m A j else 0 := by
  rw [grab,pick_mul,pick_mul]
  split_ifs <;> first | rfl | omega | rw [h _ _ (by omega)] | simp_all

variable {k : ℕ}

theorem pick_face (hi : 0< i) (hj : 0<j) (hk : 0<k) (hl : 0<l)
    (w m a b r s t u : ℕ) {A : Series} (h : Thin A) :
    pick w m (beam i j k l a r s t u b A) =
      ∑ x ∈ face w a i j k l,grab m A (b+high x r s t u) := by
  rw [pick_beam hi hj hk hl,face,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [h.read,add_comm (high x i j k l),add_comm (high x r s t u)]

end Pine71.Biv
end
end

/- AsterTent71 -/
section
/-! Represent a descending arithmetic sum by two translates. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def unitFee := rune 0 1*geo 0 1^2
def tent (s : ℕ) := geo 0 s * unitFee

theorem thin_tent (s : ℕ) : Thin (tent s) :=
  (Thin.geo0 _).mul ((Thin.rune0 _).mul ((Thin.geo0 _).pow _))

theorem unit_fee (m : ℕ) : pick 0 m unitFee = (m:ℤ) := by
  rw [unitFee,pick_mul]
  split
  · rw [pick_pure (d:=1) (by decide)]
    simp only [Nat.sub_self,Nat.mod_one,and_self,ite_true,Nat.div_one,rise,Nat.choose_one_right]
    omega
  omega

theorem grab_unit (m u : ℕ) : grab m unitFee u = ((m-u:ℕ):ℤ) := by
  rw [grab,pick_mul]
  split
  · exact unit_fee _
  omega

theorem grab_tent (m u s : ℕ) : grab m (tent s) u = pick 0 (m-u) (tent s) := by
  rw [grab,pick_mul]
  split
  · rfl
  rw [show m-u=0 by omega]
  unfold tent unitFee
  rw [mul_left_comm,pick_mul,ite_eq_right (by decide)]

theorem tent_step (hs : 0<s) (m u : ℕ) :
    grab m (tent s) u = ((m-u:ℕ):ℤ) + grab m (tent s) (u+s) := by
  have he : rune 0 u * tent s = rune 0 u * unitFee + rune 0 (u+s)*tent s := by
    rw [show rune 0 (u+s)=rune 0 u*rune 0 s by rw [rune_mul],tent]
    have h := geo_inv (show 0<0+s by omega)
    calc
      _ = rune 0 u * (geo 0 s * (1-rune 0 s))*unitFee+
          rune 0 u*rune 0 s*(geo 0 s*unitFee) := by ring
      _ = _ := by rw [h,mul_one]
  rw [←grab_unit,grab,grab,grab,he,map_add]

theorem tent_sum (hs : 0<s) (m u n : ℕ) :
    ∑ a ∈ range n,((m-(u+s*a):ℕ):ℤ) =
      grab m (tent s) u - grab m (tent s) (u+s*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,←Nat.add_assoc,tent_step hs m (u+s*n)]
    ring

end Pine71.Biv
end
end

/- AsterWedges71 -/
section
/-! Split the width plane into three disjoint regions indexed by the active minimum. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def sheets (w : ℕ) := face w 0 1 2 3 1

theorem sheet_mem : (b,c,d,s) ∈ sheets w ↔ b+2*c+3*d+s=w := by
  rw [sheets,mem_face (by decide) (by decide) (by decide) (by decide)]
  simp [high]

def discount (x : Cell) :=
  let b := x.1
  let c := x.2.1
  let s := x.2.2.2
  min (3*s) (min (s+b+c) ((6*s+3*b)/4))

def lag (x : Cell) := x.2.1+2*x.2.2.1+x.2.2.2+discount x

def wedgeA (w : ℕ) := (sheets w).filter fun x => 2*x.2.2.2 ≤ x.1
def wedgeB (w : ℕ) := (sheets w).filter fun x => x.1+4*x.2.1 < 2*x.2.2.2
def wedgeC (w : ℕ) := (sheets w).filter fun x => x.1 < 2*x.2.2.2 ∧ 2*x.2.2.2 ≤ x.1+4*x.2.1

def tagB (x : Cell) := (2*x.2.2.2-x.1-4*x.2.1-1)/2%3
def tagC (x : Cell) := (2*x.2.2.2-x.1-1)%4
def edgeB (w t r : ℕ) := ((wedgeB w).filter fun x => x.1%2=t).filter fun x => tagB x=r
def edgeC (w t : ℕ) := (wedgeC w).filter fun x => tagC x=t

theorem tag_split (A : Finset Cell) (f : Cell → ℤ) (tag : Cell → ℕ)
    (h : ∀ x,tag x < n) :
    ∑ x ∈ A,f x = ∑ i ∈ range n,∑ x ∈ A.filter (fun x => tag x=i),f x := by
  simp only [sum_filter]
  rw [sum_comm (s:=range n)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (h x))]

theorem split_sheet (w : ℕ) (F : Cell → ℤ) :
    ∑ x ∈ sheets w,F x = (∑ x ∈ wedgeA w,F x) +
      (∑ t ∈ range 2,∑ r ∈ range 3,∑ x ∈ edgeB w t r,F x) +
      ∑ t ∈ range 4,∑ x ∈ edgeC w t,F x := by
  have hb : ∑ x ∈ wedgeB w,F x =
      ∑ t ∈ range 2,∑ r ∈ range 3,∑ x ∈ edgeB w t r,F x := by
    rw [tag_split (wedgeB w) F (fun x => x.1%2) (show ∀ x : Cell,x.1%2<2 by intros;omega)]
    refine sum_congr rfl fun t _ => ?_
    exact tag_split _ _ tagB (show ∀ x,tagB x<3 by intro x;unfold tagB;omega)
  have hc : ∑ x ∈ wedgeC w,F x = ∑ t ∈ range 4,∑ x ∈ edgeC w t,F x :=
    tag_split _ _ tagC (show ∀ x,tagC x<4 by intro x;unfold tagC;omega)
  rw [←hb,←hc,wedgeA,wedgeB,wedgeC,sum_filter,sum_filter,sum_filter,←sum_add_distrib,
    ←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> first | omega | simp

end Pine71.Biv
end
end

/- AsterFirstWedges71 -/
section
/-! Explicit coordinates on the first two regions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def outA (x : Cell) : Cell := (x.1+2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)
def inA (x : Cell) : Cell := (x.1-2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)

theorem sum_A (w : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ wedgeA w,F (discount x) (lag x) =
      ∑ x ∈ face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4) := by
  symm
  refine sum_nbij' outA inA ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outA,inA,wedgeA,lag,discount,mem_filter,sheet_mem,
      mem_face (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 3),
      high,Prod.mk.injEq,and_true,true_and] at *
    first | omega | apply congrArg₂ F <;> omega

def outB (t r : ℕ) (x : Cell) : Cell :=
  (2*x.2.2.2+t,x.2.1,x.2.2.1,2*x.2.1+3*x.1+r+1+x.2.2.2)
def inB (x : Cell) : Cell :=
  ((2*x.2.2.2-x.1-4*x.2.1-1)/2/3,x.2.1,x.2.2.1,x.1/2)

theorem sum_B (ht : t < 2) (hr : r < 3) (w : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ edgeB w t r,F (discount x) (lag x) =
      ∑ x ∈ face w (1+t+r) 3 4 3 3,
        F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4) := by
  symm
  refine sum_nbij' (outB t r) inB ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outB,inB,edgeB,wedgeB,tagB,lag,discount,mem_filter,sheet_mem,
      mem_face (by decide : 0 < 3) (by decide : 0 < 4) (by decide : 0 < 3) (by decide : 0 < 3),
      high,Prod.mk.injEq,and_true,true_and] at *
    first | omega | apply congrArg₂ F <;> omega

end Pine71.Biv
end
end

/- AsterLastWedge71 -/
section
/-! Coordinates on the middle region including its upper boundary. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def zeroC (t : ℕ) := (t+1)%2
def slackC (t : ℕ) := t/2+1
def widthC (t : ℕ) := zeroC t+2+slackC t
def cutC (t : ℕ) := (6*slackC t+3*zeroC t)/4
def offC (t : ℕ) := 1+slackC t+cutC t

def outC (t : ℕ) (x : Cell) : Cell :=
  (2*x.2.2.2+zeroC t,x.2.1+1+x.1,x.2.2.1,2*x.2.1+slackC t+x.2.2.2)
def inC (x : Cell) : Cell :=
  let j := (2*x.2.2.2-x.1-1)/4
  (x.2.1-j-1,j,x.2.2.1,x.1/2)

theorem sum_C (ht : t < 4) (w : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ edgeC w t,F (discount x) (lag x) =
      ∑ x ∈ face w (widthC t) 2 4 3 3,
        F (cutC t+high x 0 3 0 3) (offC t+high x 1 6 2 4) := by
  symm
  refine sum_nbij' (outC t) inC ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outC,inC,edgeC,wedgeC,tagC,offC,cutC,widthC,slackC,zeroC,lag,discount,
      mem_filter,sheet_mem,
      mem_face (by decide : 0 < 2) (by decide : 0 < 4) (by decide : 0 < 3) (by decide : 0 < 3),
      high,Prod.mk.injEq,true_and] at *
    first | omega | apply congrArg₂ F <;> omega

theorem sum_sheet (w : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ sheets w,F (discount x) (lag x) =
      (∑ x ∈ face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4)) +
      (∑ t ∈ range 2,∑ r ∈ range 3,∑ x ∈ face w (1+t+r) 3 4 3 3,
        F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4)) +
      ∑ t ∈ range 4,∑ x ∈ face w (widthC t) 2 4 3 3,
        F (cutC t+high x 0 3 0 3) (offC t+high x 1 6 2 4) := by
  rw [split_sheet,sum_A]
  refine congrArg₂ Int.add (congrArg₂ Int.add rfl ?_) ?_
  · refine sum_congr rfl fun t ht => sum_congr rfl fun r hr => ?_
    exact sum_B (mem_range.mp ht) (mem_range.mp hr) _ _
  exact sum_congr rfl fun _ ht => sum_C (mem_range.mp ht) _ _

end Pine71.Biv
end
end

/- AsterDiscount71 -/
section
/-! Separate the local fee into an infinite first part and a tail independent of the active slope. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def third (l : ℕ) := (l+2)/3
def bonus (m l : ℕ) :=
  grab m (tent 1) (l+third l) - grab m (tent 4) (4*third l)

theorem fee_row (hl : third l ≤ n) (m : ℕ) :
    ∑ a ∈ range n,((m-(a+min (3*a) l):ℕ):ℤ) =
      grab m (tent 4) 0 + bonus m l - grab m (tent 1) (l+n) := by
  have hs (f : ℕ → ℤ) : ∑ a ∈ range n,f a =
      (∑ a ∈ range (third l),f a) + ∑ a ∈ range (n-third l),f (third l+a) := by
    rw [←sum_range_add,Nat.add_sub_of_le hl]
  rw [hs]
  have ha : ∑ a ∈ range (third l),((m-(a+min (3*a) l):ℕ):ℤ) =
      grab m (tent 4) 0 - grab m (tent 4) (4*third l) := by
    simpa only [zero_add] using
      (show ∑ a ∈ range (third l),((m-(a+min (3*a) l):ℕ):ℤ) =
        grab m (tent 4) 0 - grab m (tent 4) (0+4*third l) by
          rw [←tent_sum (by decide)]
          refine sum_congr rfl fun a h => ?_
          rw [mem_range,third] at h
          omega)
  have hb : ∑ a ∈ range (n-third l),
      ((m-(third l+a+min (3*(third l+a)) l):ℕ):ℤ) =
      grab m (tent 1) (l+third l) - grab m (tent 1) (l+n) := by
    rw [show l+n=l+third l+1*(n-third l) by omega,←tent_sum (by decide)]
    refine sum_congr rfl fun a _ => ?_
    unfold third
    omega
  rw [ha,hb,bonus]
  ring

def charge (m a : ℕ) (x : Cell) :=
  ∑ i ∈ range (a+1-(x.1+x.2.1+x.2.2.1)),((m-(i+min (3*i) (discount x)):ℕ):ℤ)

theorem charge_eq (ha : w ≤ a) {x : Cell} (hx : x ∈ sheets w) (m : ℕ) :
    charge m a x = grab m (tent 4) 0+bonus m (discount x)-
      grab (w+m-a) (tent 1) (1+lag x) := by
  rcases x with ⟨b,c,d,s⟩
  rw [sheet_mem] at hx
  rw [charge,fee_row,grab_tent (u:=1+lag _),grab_tent (s:=1)]
  · simp only [lag]
    rw [show m-(discount (b,c,d,s)+(a+1-(b+c+d))) =
      w+m-a-(1+(c+2*d+s+discount (b,c,d,s))) by omega]
  simp only [third,discount]
  omega

end Pine71.Biv
end
end

/- AsterMainSeries71 -/
section
/-! The first part of the local rank has this fixed rational generating series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def packet (i j a r s b : ℕ) :=
  beam i j 3 3 a (4*r) (4*s) 0 4 (b+third b) (tent 1) -
    beam i j 3 3 a (4*r) (4*s) 0 4 (4*third b) (tent 4)

def mainCap :=
  beam 1 2 3 1 0 0 0 0 0 0 (tent 4) + packet 1 2 0 0 0 0 +
    (∑ t ∈ range 2,∑ r ∈ range 3,packet 3 4 (1+t+r) 1 1 (1+t+r)) +
    ∑ t ∈ range 4,packet 2 4 (widthC t) 0 1 (cutC t)

theorem pick_base (w m : ℕ) :
    pick w m (beam 1 2 3 1 0 0 0 0 0 0 (tent 4)) =
      ∑ _ ∈ sheets w,grab m (tent 4) 0 := by
  rw [pick_face (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _ (thin_tent _)]
  simp [sheets,high]

theorem pick_packet (hi : 0< i) (hj : 0<j) (w m a r s b : ℕ) :
    pick w m (packet i j a r s b) =
      ∑ x ∈ face w a i j 3 3,bonus m (b+high x (3*r) (3*s) 0 3) := by
  rw [packet,map_sub,pick_face hi hj (by decide) (by decide) _ _ _ _ _ _ _ _ (thin_tent _),
    pick_face hi hj (by decide) (by decide) _ _ _ _ _ _ _ _ (thin_tent _),←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold bonus
  refine congrArg₂ Int.sub (congrArg _ ?_) (congrArg _ ?_)
  all_goals simp only [third,high,Nat.mul_assoc];omega

theorem pick_main (w m : ℕ) :
    pick w m mainCap = ∑ x ∈ sheets w,(grab m (tent 4) 0+bonus m (discount x)) := by
  rw [mainCap,map_add,map_add,map_add,pick_base,sum_add_distrib,
    sum_sheet w (fun l _ => bonus m l)]
  simp only [map_sum,pick_packet (by decide : 0<1) (by decide : 0<2),
    pick_packet (by decide : 0<3) (by decide : 0<4),pick_packet (by decide : 0<2) (by decide : 0<4),
    Nat.mul_zero,Nat.mul_one,zero_add,add_assoc]

end Pine71.Biv
end
end

/- AsterTailSeries71 -/
section
/-! The complementary tail and the final two-coefficient formula. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def tailCap :=
  beam 1 2 3 3 0 0 1 2 4 1 (tent 1) +
    (∑ t ∈ range 2,∑ r ∈ range 3,beam 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (tent 1)) +
    ∑ t ∈ range 4,beam 2 4 3 3 (widthC t) 1 6 2 4 (1+offC t) (tent 1)

theorem pick_tail (w m : ℕ) :
    pick w m tailCap = ∑ x ∈ sheets w,grab m (tent 1) (1+lag x) := by
  rw [tailCap,map_add,map_add,sum_sheet w (fun _ l => grab m (tent 1) (1+l))]
  have h (i j : ℕ) (hi : 0< i) (hj : 0<j) (a r s b : ℕ) :=
    pick_face hi hj (by decide : 0<3) (by decide : 0<3) w m a b r s 2 4 (thin_tent 1)
  simp only [map_sum,h 1 2 (by decide) (by decide),h 3 4 (by decide) (by decide),
    h 2 4 (by decide) (by decide),add_assoc]

theorem fee_eq (ha : w ≤ a) (m : ℕ) :
    ∑ x ∈ sheets w,charge m a x = pick w m mainCap - pick w (w+m-a) tailCap := by
  rw [pick_main,pick_tail,←sum_sub_distrib]
  exact sum_congr rfl fun x hx => charge_eq ha hx m

end Pine71.Biv
end
end

/- AsterLot71 -/
section
/-! Numerators certified relative to a common denominator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Lot (D : List Ray) (A : Series) where
  num : Stamp
  valid : num.val=A*(denominator D).val

namespace Lot
variable {D : List Ray} {A B : Series}

def add (x : Lot D A) (y : Lot D B) : Lot D (A+B) :=
  ⟨x.num.add y.num,by rw [Stamp.val_add,x.valid,y.valid,add_mul]⟩
def sub (x : Lot D A) (y : Lot D B) : Lot D (A-B) :=
  ⟨x.num.sub y.num,by rw [Stamp.val_sub,x.valid,y.valid,sub_mul]⟩

def collate {f : ℕ → Series} (F : ∀ i,Lot D (f i)) (n : ℕ) : Lot D (∑ i ∈ range n,f i) :=
  match n with
  | 0 => ⟨Stamp.zero,by rw [Stamp.val_zero,sum_range_zero,zero_mul]⟩
  | n+1 =>
    let G := (collate F n).add (F n)
    ⟨G.num,by rw [sum_range_succ];exact G.valid⟩

def beams {i j k l r s t u v : ℕ} (a b : ℕ)
    (h : cover D [(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]=true) :
    Lot D (beam i j k l a r s t u b (tent v)) := by
  let T : List Ray := [(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]
  refine ⟨(Stamp.lone a (b+1)).mul (denominator (leftover D T)),?_⟩
  rw [Stamp.val_mul,Stamp.val_lone,←cover_eq (T:=T) h,
    show rune a (b+1)=rune a b*rune 0 1 by simp only [rune_mul,Nat.add_zero]]
  simp only [T,basket,beam,tent,unitFee]
  ring

end Lot
end Pine71.Biv
end
end

/- AsterCapLots71 -/
section
/-! Certified numerators of the two parts of the rank. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def dMain : List Ray :=
  [(1,0),(1,0),(2,0),(3,0),(0,4),(0,1),(0,1),(0,1),(3,4),(3,4),(4,4)]

def dTail : List Ray :=
  [(3,2),(3,4),(0,1),(0,1),(0,1),(2,1),(1,0),(4,6),(3,6)]

def lotMain : Lot dMain mainCap :=
  let a : Lot dMain (beam 1 2 3 1 0 0 0 0 0 0 (tent 4)) := Lot.beams _ _ (by decide)
  let b : Lot dMain (packet 1 2 0 0 0 0) :=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  let c (t r : ℕ) : Lot dMain (packet 3 4 (1+t+r) 1 1 (1+t+r)) :=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  let d (t : ℕ) : Lot dMain (packet 2 4 (widthC t) 0 1 (cutC t)) :=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  ((a.add b).add (Lot.collate (fun t => Lot.collate (c t) 3) 2)).add (Lot.collate d 4)

def lotTail : Lot dTail tailCap :=
  let a : Lot dTail (beam 1 2 3 3 0 0 1 2 4 1 (tent 1)) := Lot.beams _ _ (by decide)
  let b (t r : ℕ) : Lot dTail (beam 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (tent 1)) :=
    Lot.beams _ _ (by decide)
  let c (t : ℕ) : Lot dTail (beam 2 4 3 3 (widthC t) 1 6 2 4 (1+offC t) (tent 1)) :=
    Lot.beams _ _ (by decide)
  (a.add (Lot.collate (fun t => Lot.collate (b t) 3) 2)).add (Lot.collate c 4)

end Pine71.Biv
end
end

/- AsterRayDirection71 -/
section
/-! Choose which coordinate is evaluated before extracting a residue class. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable (δ : Bool)
def pt (i j : ℕ) : Ray := if δ then (j,i) else (i,j)
def fetch (n m : ℕ) := pick (pt δ n m).1 (pt δ n m).2
def move (i j : ℕ) := rune (pt δ i j).1 (pt δ i j).2
def arc (i j : ℕ) := geo (pt δ i j).1 (pt δ i j).2
def token (i j : ℕ) := Stamp.lone (pt δ i j).1 (pt δ i j).2

@[simp] theorem token_val (i j : ℕ) : (token δ i j).val=move δ i j := rfl

theorem fetch_move (n m i j : ℕ) (A : Series) :
    fetch δ n m (move δ i j * A) =
      if i ≤ n ∧ j ≤ m then fetch δ (n-i) (m-j) A else 0 := by
  cases δ <;> simp only [fetch,pt,move,Bool.false_eq_true,ite_false,ite_true,pick_mul,and_comm]

theorem arc_inv (h : 0< i+j) : arc δ i j * (1-move δ i j)=1 :=
  geo_inv (by cases δ <;> simp [pt] <;> omega)

theorem pick_left (hp : 0 < p) (n m d : ℕ) :
    pick m n (geo p 0 ^ (d+1)) =
      if n=0 ∧ m%p=0 then rise d (m/p) else 0 := by
  have ht : Past p 0 m n (m+1) := Or.inl
    (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
  rw [geo_pow (by omega),picked ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [pick_rune,zero_mul]
    have he : p*(m/p)=m ↔ m%p=0 := by
      have hm := Nat.mod_add_div m p
      omega
    simp only [he,show 0=n ↔ n=0 from eq_comm,and_comm]
    split <;> simp
  intro u _ hu
  rw [pick_rune,ite_eq_right,mul_zero]
  rintro ⟨rfl,_⟩
  exact hu (Nat.mul_div_cancel_left _ hp).symm

theorem fetch_arc (hp : 0<p) (n m d : ℕ) :
    fetch δ n m (arc δ 0 p^(d+1)) =
      if n=0 ∧ m%p=0 then rise d (m/p) else 0 := by
  cases δ
  · exact pick_pure hp _ _ _
  exact pick_left hp _ _ _

theorem fetch_int (n m : ℕ) (c : ℤ) (A : Series) :
    fetch δ n m (c*A) = c*fetch δ n m A := pick_int _ _ _ _

theorem arc_extract (hi : 0< i) (j d n m : ℕ) (A : Series) :
    fetch δ n m (arc δ i j ^ (d+1)*A) =
      ∑ u ∈ range (n+1),rise d u * fetch δ n m (move δ (i*u) (j*u) * A) := by
  have hh := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left (n+1) hi)
  cases δ
  · change pick n m (geo i j ^ (d+1)*A)=_
    rw [geo_pow (by omega)]
    exact pick_strand (Or.inl hh) _ _
  change pick m n (geo j i ^ (d+1)*A)=_
  rw [geo_pow (by omega)]
  exact pick_strand (Or.inr hh) _ _

end Pine71.Biv
end
end

/- AsterRayNote71 -/
section
/-! Integer coefficients as pairs of naturals and a short convolution kernel. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

abbrev Note := ℕ × ℕ
def tone (c : Note) : ℤ := (c.1:ℤ)-c.2
def quiet : Note := (0,0)
def blend (a b : Note) : Note := (a.1+b.1,a.2+b.2)
def invert (a : Note) : Note := (a.2,a.1)
def amplify (n : ℕ) (a : Note) : Note := (n*a.1,n*a.2)

@[simp] theorem tone_zero : tone quiet=0 := rfl
@[simp] theorem tone_blend (a b : Note) : tone (blend a b)=tone a+tone b := by
  simp only [tone,blend,Nat.cast_add]
  ring
@[simp] theorem tone_invert (a : Note) : tone (invert a)= -tone a := by
  simp only [tone,invert]
  ring
@[simp] theorem tone_amplify (n : ℕ) (a : Note) : tone (amplify n a)=n*tone a := by
  simp only [tone,amplify,Nat.cast_mul]
  ring

/- These six orders recur throughout the finite volume tests. -/
def chooseFast (d n : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | 1 => n+1
  | 2 => (n+1)*(n+2)/2
  | 3 => (n+1)*(n+2)*(n+3)/6
  | 4 => (n+1)*(n+2)*(n+3)*(n+4)/24
  | 5 => (n+1)*(n+2)*(n+3)*(n+4)*(n+5)/120
  | _ => (n+1).ascFactorial d/d.factorial

theorem chooseFast_eq (d n : ℕ) :
    chooseFast d n = (n+1).ascFactorial d/d.factorial := by
  by_cases h : d ≤ 5
  · interval_cases d <;> norm_num [chooseFast, Nat.ascFactorial, Nat.factorial] <;> ring_nf
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 6≤d by omega)
    rfl

theorem rise_fast (d n : ℕ) : (chooseFast d n:ℤ) = rise d n := by
  rw [chooseFast_eq]
  exact congrArg Nat.cast (Nat.choose_eq_asc_factorial_div_factorial n d).symm

def linePoly (δ : Bool) (p : ℕ) : List Note → Stamp
  | [] => Stamp.zero
  | x::xs => (Stamp.raw 0 0 x.1 x.2).add ((token δ 0 p).mul (linePoly δ p xs))

def tune (d : ℕ) : List Note → ℕ → Note
  | [],_ => quiet
  | x::xs,n => blend (amplify (chooseFast d n) x) (if n=0 then quiet else tune d xs (n-1))

theorem line_cons (δ : Bool) (p : ℕ) (x : Note) (xs : List Note) :
    (linePoly δ p (x::xs)).val = (tone x:Series) + move δ 0 p*(linePoly δ p xs).val := by
  simp [linePoly,tone]

end Pine71.Biv
end
end

/- AsterTune71 -/
section
/-! Extract a coefficient from one residue class of a power of a geometric series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem fetch_line (δ : Bool) (hp : 0<p) (d n m : ℕ) (xs : List Note) :
    fetch δ n m ((linePoly δ p xs).val * arc δ 0 p ^ (d+1)) =
      if n=0 ∧ m%p=0 then tone (tune d xs (m/p)) else 0 := by
  induction xs generalizing m with
  | nil =>
    simp only [linePoly,Stamp.val_zero,zero_mul,map_zero,tune,tone_zero,ite_self]
  | cons x xs ih =>
    rw [line_cons,add_mul,mul_assoc,map_add,fetch_int,fetch_arc _ hp,fetch_move]
    by_cases hm : p ≤ m
    · rw [ite_eq_left (show 0 ≤ n ∧ p ≤ m from ⟨Nat.zero_le _,hm⟩),Nat.sub_zero,ih]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_sub_cancel_left,Nat.add_mod_left,Nat.add_div_left _ hp]
      split
      · rw [tune,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,tone_blend,tone_amplify,rise_fast]
        ring
      ring
    rw [ite_eq_right (show ¬(0≤n ∧ p≤m) by omega),Nat.div_eq_of_lt (by omega)]
    split
    · rw [tune,ite_eq_left rfl,tone_blend,tone_zero,tone_amplify,rise_fast]
      ring
    ring

def ridge (δ : Bool) (p : ℕ) : List (List Note) → Stamp
  | [] => Stamp.zero
  | x::xs => (linePoly δ p x).add ((token δ 0 1).mul (ridge δ p xs))

/- On the frequent row lengths, read both coordinates at once.
   Writing n as q plus the row length guarantees that every recursive
   call on a nonempty row has positive index. All other inputs follow
   the original recursion, including the truncation at index zero. -/
def shortTune (k : ℕ) (xs : List Note) (n : ℕ) : Note :=
  match k, xs, n with
  | 3, [a,b,c], q+3 =>
      (((q+4)*(q+5)*(q+6)/6) * a.1 + (((q+3)*(q+4)*(q+5)/6) * b.1 + (((q+2)*(q+3)*(q+4)/6) * c.1 + (0))),
       ((q+4)*(q+5)*(q+6)/6) * a.2 + (((q+3)*(q+4)*(q+5)/6) * b.2 + (((q+2)*(q+3)*(q+4)/6) * c.2 + (0))))
  | 4, [a,b,c,d], q+4 =>
      (((q+5)*(q+6)*(q+7)*(q+8)/24) * a.1 + (((q+4)*(q+5)*(q+6)*(q+7)/24) * b.1 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * c.1 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * d.1 + (0)))),
       ((q+5)*(q+6)*(q+7)*(q+8)/24) * a.2 + (((q+4)*(q+5)*(q+6)*(q+7)/24) * b.2 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * c.2 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * d.2 + (0)))))
  | 5, [a,b,c,d], q+4 =>
      (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * a.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * b.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * c.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * d.1 + (0)))),
       ((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * a.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * b.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * c.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * d.2 + (0)))))
  | 5, [a,b,c,d,e], q+5 =>
      (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * a.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * b.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * c.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * d.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * e.1 + (0))))),
       ((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * a.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * b.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * c.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * d.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * e.2 + (0))))))
  | 5, [a,b,c,d,e,f], q+6 =>
      (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * a.1 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * b.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * c.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * d.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * e.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * f.1 + (0)))))),
       ((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * a.2 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * b.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * c.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * d.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * e.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * f.2 + (0)))))))
  | 5, [a,b,c,d,e,f,g], q+7 =>
      (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * a.1 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * b.1 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * c.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * d.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * e.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * f.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * g.1 + (0))))))),
       ((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * a.2 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * b.2 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * c.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * d.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * e.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * f.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * g.2 + (0))))))))
  | 4, [a,b,c], q+3 =>
      (((q+4)*(q+5)*(q+6)*(q+7)/24) * a.1 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * b.1 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * c.1 + (0))),
       ((q+4)*(q+5)*(q+6)*(q+7)/24) * a.2 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * b.2 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * c.2 + (0))))
  | 4, [a,b,c,d,e], q+5 =>
      (((q+6)*(q+7)*(q+8)*(q+9)/24) * a.1 + (((q+5)*(q+6)*(q+7)*(q+8)/24) * b.1 + (((q+4)*(q+5)*(q+6)*(q+7)/24) * c.1 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * d.1 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * e.1 + (0))))),
       ((q+6)*(q+7)*(q+8)*(q+9)/24) * a.2 + (((q+5)*(q+6)*(q+7)*(q+8)/24) * b.2 + (((q+4)*(q+5)*(q+6)*(q+7)/24) * c.2 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * d.2 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * e.2 + (0))))))
  | 5, [a,b,c,d,e,f,g,h], q+8 =>
      (((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120) * a.1 + (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * b.1 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * c.1 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * d.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * e.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * f.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * g.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * h.1 + (0)))))))),
       ((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120) * a.2 + (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * b.2 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * c.2 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * d.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * e.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * f.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * g.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * h.2 + (0)))))))))
  | 5, [a,b,c,d,e,f,g,h,i], q+9 =>
      (((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120) * a.1 + (((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120) * b.1 + (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * c.1 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * d.1 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * e.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * f.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * g.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * h.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * i.1 + (0))))))))),
       ((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120) * a.2 + (((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120) * b.2 + (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * c.2 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * d.2 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * e.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * f.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * g.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * h.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * i.2 + (0))))))))))
  | _, _, _ => tune k xs n

set_option maxHeartbeats 10000000 in
theorem shortTune_eq (d n : ℕ) (xs : List Note) :
    shortTune d xs n = tune d xs n := by
  unfold shortTune
  split <;> rfl

def toneAt (d n : ℕ) : List (List Note) → ℕ → Note
  | [],_ => quiet
  | x::_,0 => shortTune d x n
  | _::xs,t+1 => toneAt d n xs t

theorem toneAt_end (d n : ℕ) {xs : List (List Note)} (h : xs.length ≤ t) :
    toneAt d n xs t=quiet := by
  induction xs generalizing t with
  | nil => rw [toneAt]
  | cons x xs ih =>
    rw [List.length_cons] at h
    cases t with
    | zero => omega
    | succ t => rw [toneAt,ih (by omega)]

end Pine71.Biv
end
end

/- AsterRayRidge71 -/
section
/-! Select one residue bucket before evaluating the convolution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {k : ℕ}

theorem fetch_ridge_aux (δ : Bool) (hp : 0<p) (d n : ℕ) {xs : List (List Note)}
    (hx : xs.length ≤ p) (k : ℕ) (hr : r<p) :
    fetch δ n (r+p*k) ((ridge δ p xs).val * arc δ 0 p ^ (d+1)) =
      if n=0 then tone (toneAt d k xs r) else 0 := by
  induction xs generalizing r k with
  | nil =>
    simp only [ridge,Stamp.val_zero,zero_mul,map_zero,toneAt,tone_zero,ite_self]
  | cons x xs ih =>
    rw [List.length_cons] at hx
    rw [ridge,Stamp.val_add,Stamp.val_mul,token_val,add_mul,mul_assoc,map_add,fetch_line δ hp,
      fetch_move,Nat.sub_zero,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    have hl : xs.length ≤ p := by omega
    cases r with
    | zero =>
      rw [toneAt,shortTune_eq]
      simp only [and_true,zero_add]
      cases k with
      | zero =>
        simp
      | succ k =>
        have hh : 1 ≤ p*(k+1) := by rw [Nat.mul_succ];omega
        rw [ite_eq_left (show 0≤n ∧ 1≤p*(k+1) from ⟨Nat.zero_le _,hh⟩),
          show p*(k+1)-1=p-1+p*k by rw [Nat.mul_succ];omega,
          ih hl k (show p-1<p by omega),toneAt_end _ _ (show xs.length≤p-1 by omega),
          tone_zero,ite_self,add_zero]
    | succ r =>
      rw [ite_eq_right (show ¬(n=0 ∧ r+1=0) by omega),zero_add,
        ite_eq_left (show 0≤n ∧ 1≤r+1+p*k by omega),
        show r+1+p*k-1=r+p*k by omega,ih hl k (by omega),toneAt]

theorem fetch_ridge (δ : Bool) (hp : 0<p) (d n m : ℕ) {xs : List (List Note)}
    (hx : xs.length ≤ p) :
    fetch δ n m ((ridge δ p xs).val * arc δ 0 p ^ (d+1)) =
      if n=0 then tone (toneAt d (m/p) xs (m%p)) else 0 := by
  have hh := fetch_ridge_aux δ hp d n hx (m/p) (Nat.mod_lt m hp)
  rw [Nat.mod_add_div] at hh
  exact hh

end Pine71.Biv
end
end

end
end UnitArc007

section UnitArc008
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterRayPhase71 -/
section
/-! Extract along the remaining ray and a fixed origin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {k : ℕ}

theorem fetch_both (δ : Bool) (hl : 0<l) (hp : 0<p) (d k n m c : ℕ)
    {xs : List (List Note)} (hx : xs.length ≤ p) :
    fetch δ n m (arc δ l c ^ (d+1) * ((ridge δ p xs).val * arc δ 0 p ^ (k+1))) =
      if n%l=0 ∧ c*(n/l)≤m then
        tone (amplify (chooseFast d (n/l))
          (toneAt k ((m-c*(n/l))/p) xs ((m-c*(n/l))%p))) else 0 := by
  rw [arc_extract δ hl,sum_eq_single_of_mem (n/l)
    (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [fetch_move,fetch_ridge δ hp _ _ _ hx,tone_amplify,rise_fast]
    have hh := Nat.mod_add_div n l
    split_ifs <;> first | omega | rfl | rw [mul_zero]
  intro u _ hu
  have he : l*u≠n := by
    rintro rfl
    exact hu (Nat.mul_div_cancel_left _ hl).symm
  rw [fetch_move,fetch_ridge δ hp _ _ _ hx]
  split_ifs <;> first | omega | rw [mul_zero]

structure Channel where
  slope : ℕ
  order : ℕ
  period : ℕ
  power : ℕ
  table : List (List Note)

namespace Channel
def valid (x : Channel) := 0<x.period ∧ x.table.length ≤ x.period

def value (δ : Bool) (l : ℕ) (x : Channel) :=
  arc δ l x.slope^(x.order+1) *
    ((ridge δ x.period x.table).val * arc δ 0 x.period^(x.power+1))

def calcAt (n m : ℕ) (x : Channel) :=
  let s := x.slope*n
  let b := m-s
  if s≤m then amplify (chooseFast x.order n)
    (toneAt x.power (b/x.period) x.table (b%x.period)) else quiet

theorem tap (δ : Bool) (hl : 0<l) (n m : ℕ) {x : Channel} (hx : x.valid) :
    fetch δ n m (value δ l x) =
      if n%l=0 then tone (calcAt (n/l) m x) else 0 := by
  rw [value,fetch_both δ hl hx.1 _ _ _ _ _ hx.2]
  unfold calcAt
  dsimp only
  split_ifs <;> first | rfl | omega

end Channel
end Pine71.Biv
end
end

/- AsterRayCollection71 -/
section
/-! Group the rational summands by the residue of the first argument. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def openChannels (δ : Bool) (l : ℕ) : List Channel → Series
  | [] => 0
  | x::xs => x.value δ l+openChannels δ l xs

def applyChannels (n m : ℕ) : List Channel → Note
  | [] => quiet
  | x::xs => blend (x.calcAt n m) (applyChannels n m xs)

def clean (xs : List Channel) : Bool :=
  xs.all fun x => decide (0<x.period) && decide (x.table.length≤x.period)

theorem fetch_channels (δ : Bool) (hl : 0<l) (n m : ℕ) {xs : List Channel}
    (h : clean xs=true) :
    fetch δ n m (openChannels δ l xs) =
      if n%l=0 then tone (applyChannels (n/l) m xs) else 0 := by
  induction xs with
  | nil => simp only [openChannels,map_zero,applyChannels,tone_zero,ite_self]
  | cons x xs ih =>
    simp only [clean,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [openChannels,map_add,Channel.tap δ hl _ _ h.1,ih h.2,applyChannels,tone_blend]
    split <;> simp

theorem fetch_shift (δ : Bool) (hl : 0<l) (hr : r<l) (n m : ℕ) {xs : List Channel}
    (h : clean xs=true) :
    fetch δ n m (move δ r 0 * openChannels δ l xs) =
      if n%l=r then tone (applyChannels (n/l) m xs) else 0 := by
  rw [fetch_move,Nat.sub_zero,fetch_channels δ hl _ _ h]
  by_cases he : n%l=r
  · subst r
    have hz : n-n%l=l*(n/l) := by have := Nat.mod_add_div n l;omega
    rw [ite_eq_left (And.intro (Nat.mod_le n l) (Nat.zero_le m)),hz,Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ hl,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right he]
  split
  · rename_i hh
    apply ite_eq_right
    intro hh'
    have heq : r+l*((n-r)/l)=n := by have := Nat.mod_add_div (n-r) l;omega
    apply he
    conv_lhs => rw [←heq]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  rfl

abbrev Network := ℕ → List Channel

def flow (δ : Bool) (l : ℕ) (T : Network) :=
  ∑ r ∈ range l,move δ r 0 * openChannels δ l (T r)

def report (l : ℕ) (T : Network) (n m : ℕ) :=
  applyChannels (n/l) m (T (n%l))

theorem fetch_flow (δ : Bool) (hl : 0<l) (n m : ℕ) {T : Network}
    (h : ∀ r<l,clean (T r)=true) :
    fetch δ n m (flow δ l T) = tone (report l T n m) := by
  rw [flow,map_sum,report,sum_eq_single_of_mem (n%l) (mem_range.mpr (Nat.mod_lt n hl))]
  · rw [fetch_shift δ hl (Nat.mod_lt n hl) _ _ (h _ (Nat.mod_lt n hl)),ite_eq_left rfl]
  intro r hr he
  rw [fetch_shift δ hl (mem_range.mp hr) _ _ (h _ (mem_range.mp hr)),ite_eq_right (Ne.symm he)]

end Pine71.Biv
end
end

/- AsterRayRatio71 -/
section
/-! Raise a geometric factor to a common period before clearing denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ : Bool}

def axis (δ : Bool) (i j : ℕ) := Stamp.one.sub (token δ i j)

theorem axis_val (δ : Bool) (i j : ℕ) : (axis δ i j).val=1-move δ i j := by
  rw [axis,Stamp.val_sub,Stamp.val_one,token_val]

theorem move_pow (δ : Bool) (i j n : ℕ) :
    move δ i j ^ n = move δ (i*n) (j*n) := by
  cases δ <;> exact rune_pow _ _ _

def ratio (δ : Bool) (p : ℕ) : ℕ → Stamp
  | 0 => Stamp.one
  | n+1 => Stamp.one.add ((token δ 0 p).mul (ratio δ p n))

theorem ratio_eq (δ : Bool) (p n : ℕ) :
    (ratio δ p n).val * (1-move δ 0 p) = 1-move δ 0 p^(n+1) := by
  induction n with
  | zero => rw [ratio,Stamp.val_one,one_mul,pow_one]
  | succ n ih =>
    rw [ratio,Stamp.val_add,Stamp.val_one,Stamp.val_mul,token_val,add_mul,
      mul_assoc,ih,pow_succ _ (n+1)]
    ring

theorem grow (δ : Bool) (hp : 0<p) (hq : p*(n+1)=q) :
    arc δ 0 p * (axis δ 0 q).val = (ratio δ p n).val := by
  have hh := ratio_eq δ p n
  rw [move_pow,Nat.zero_mul,hq] at hh
  rw [axis_val,←hh,mul_left_comm,arc_inv δ (by omega),mul_one]

def promote (δ : Bool) (q p j : ℕ) :=
  ((ratio δ p (q/p-1)).pow (j+1)).mul ((axis δ 0 q).pow (5-j))

theorem grow_pow (δ : Bool) (hp : 0<p) (hq : p*(q/p-1+1)=q) (hj : j≤5) :
    arc δ 0 p ^ (j+1) * (axis δ 0 q).val^6 = (promote δ q p j).val := by
  rw [promote,Stamp.val_mul,Stamp.val_pow,Stamp.val_pow,←grow δ hp hq,mul_pow,
    mul_assoc,←pow_add,show j+1+(5-j)=6 by omega]

def repeatPoint (δ : Bool) (l c n : ℕ) := List.replicate n (pt δ l c)

theorem basket_rep (δ : Bool) (l c n : ℕ) :
    basket (repeatPoint δ l c n) = arc δ l c ^ n := by
  induction n with
  | zero => rw [repeatPoint,List.replicate_zero,basket,pow_zero]
  | succ n ih =>
    rw [pow_succ',←ih,repeatPoint,List.replicate_succ,basket]
    rfl

end Pine71.Biv
end
end

/- AsterRayFrame71 -/
section
/-! A common denominator for all partial fractions in the given table. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Frame where
  rev : Bool
  period : ℕ
  base : ℕ
  rays : List Ray

namespace Frame

def divisor (F : Frame) :=
  ((axis F.rev 0 F.base).pow 6).mul (denominator F.rays)

def points (F : Frame) (x : Channel) :=
  repeatPoint F.rev F.period x.slope (x.order+1)

def numerator (F : Frame) (x : Channel) :=
  ((ridge F.rev x.period x.table).mul (promote F.rev F.base x.period x.power)).mul
    (denominator (leftover F.rays (F.points x)))

def okay (F : Frame) (x : Channel) : Bool :=
  (0<x.period && x.table.length≤x.period) &&
    (x.period*(F.base/x.period-1+1)==F.base && x.power≤5) && cover F.rays (F.points x)

theorem cleared (F : Frame) {x : Channel} (h : F.okay x=true) :
    (F.numerator x).val=x.value F.rev F.period * F.divisor.val := by
  simp only [okay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [numerator,Stamp.val_mul,Stamp.val_mul,←cover_eq h.2,points,basket_rep,divisor,
    Stamp.val_mul,Stamp.val_pow,←grow_pow F.rev h.1.1.1 h.1.2.1 h.1.2.2,Channel.value]
  ring

theorem all_clean (F : Frame) {xs : List Channel} (h : xs.all F.okay=true) : clean xs=true := by
  simp only [clean,List.all_eq_true] at *
  intro x hx
  have hh := h x hx
  simp only [okay,Bool.and_eq_true] at hh ⊢
  exact hh.1.1

theorem all_cleared (F : Frame) {xs : List Channel} (h : xs.all F.okay=true) :
    (Stamp.total F.numerator xs).val=openChannels F.rev F.period xs * F.divisor.val := by
  induction xs with
  | nil => rw [Stamp.total,Stamp.val_zero,openChannels,zero_mul]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [Stamp.total,Stamp.val_add,F.cleared h.1,ih h.2,openChannels,add_mul]

def expand (F : Frame) (T : Network) : ℕ → Stamp
  | 0 => Stamp.zero
  | n+1 => (expand F T n).add ((token F.rev n 0).mul (Stamp.total F.numerator (T n)))

theorem expand_eq (F : Frame) {T : Network} (h : ∀ r<n,(T r).all F.okay=true) :
    (F.expand T n).val =
      (∑ r ∈ range n,move F.rev r 0 * openChannels F.rev F.period (T r))*F.divisor.val := by
  induction n with
  | zero => rw [expand,Stamp.val_zero,sum_range_zero,zero_mul]
  | succ n ih =>
    rw [expand,Stamp.val_add,Stamp.val_mul,token_val,F.all_cleared (h n (by omega)),
      ih (fun r hr => h r (by omega)),sum_range_succ,add_mul,mul_assoc]

end Frame
end Pine71.Biv
end
end

/- AsterRayVerify71 -/
section
/-! Turn two small closed numerical checks into a uniform evaluation theorem. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

namespace Frame

variable {F : Frame} {A : Series} {D : List Ray}

def valid (F : Frame) (T : Network) (D : List Ray) : Bool :=
  (0<F.period && 0<F.base) &&
    (D.all (fun p => decide (0<p.1+p.2)) && F.rays.all (fun p => decide (0<p.1+p.2))) &&
    (List.range F.period).all (fun r => (T r).all F.okay)

def passes (F : Frame) (T : Network) (L : Lot D A) : Bool :=
  (((F.expand T F.period).mul (denominator D)).sub (L.num.mul F.divisor)).sigil.good

theorem divisor_inv (hq : 0<F.base) (hd : F.rays.all (fun p => decide (0<p.1+p.2))=true) :
    (arc F.rev 0 F.base^6 * basket F.rays) * F.divisor.val=1 := by
  rw [divisor,Stamp.val_mul,Stamp.val_pow,axis_val,mul_mul_mul_comm,basket_inv hd,mul_one,
    ←mul_pow,arc_inv _ (by omega),one_pow]

theorem cancel_aux {X₀ Y₀ P Q : Series} (h : P*Q=1) (he : X₀*Q=Y₀*Q) : X₀=Y₀ := by
  calc
    _ = X₀*(P*Q) := by rw [h,mul_one]
    _ = Y₀*(P*Q) := by rw [mul_left_comm,he,mul_left_comm]
    _ = _ := by rw [h,mul_one]

theorem read {T : Network} {L : Lot D A} (h : F.valid T D=true) (he : F.passes T L=true)
    (n m : ℕ) :
    fetch F.rev n m A=tone (report F.period T n m) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hq⟩,hd,hf⟩,ha⟩ := h
  have hv : ∀ r<F.period,(T r).all F.okay=true :=
    fun _ hr => List.all_eq_true.mp ha _ (List.mem_range.mpr hr)
  have hp := Stamp.eq (x:=(F.expand T F.period).mul (denominator D))
    (y:=L.num.mul F.divisor) he
  rw [Stamp.val_mul,F.expand_eq hv,Stamp.val_mul,L.valid,mul_right_comm A] at hp
  have hh : flow F.rev F.period T=A :=
    cancel_aux (divisor_inv hq hf) (cancel_aux (basket_inv hd) hp)
  rw [←hh,fetch_flow F.rev hl n m (fun _ hr => F.all_clean (hv _ hr))]

end Frame

def mainGrid : Frame := ⟨true,4,6,[(0,4),(0,4),(0,4),(3,4),(3,4),(4,4)]⟩
def tailGrid : Frame := ⟨false,6,20,[(6,0),(6,3),(6,4),(6,8),(6,9),(6,12)]⟩

end Pine71.Biv
end
end

/- AsterRayWeighted71 -/
section
/-! A separable weighted sum on all width sheets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def partialStrand (w i : ℕ) (v : ℕ → ℤ) :=
  ∑ t ∈ range (w+1),(v t:Series)*rune (i*t) 0

theorem agree_strand (hi : 0< i) (w : ℕ) (v : ℕ → ℤ) :
    Agree w (strand i 0 v) (partialStrand w i v) := by
  intro n hn m
  have hp : Past i 0 n m (w+1) :=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [picked hp,partialStrand,map_sum,pick_int,Nat.zero_mul]

def weighted (f g h : ℕ → ℤ) :=
  geo 1 0 * strand 3 0 h * strand 2 0 g * strand 1 0 f

theorem pick_weighted (w : ℕ) (f g h : ℕ → ℤ) :
    pick w 0 (weighted f g h) =
      ∑ x ∈ sheets w,f x.1*g x.2.1*h x.2.2.1 := by
  have he := (((agree_geo (by decide : 0<1) w 0).mul
    (agree_strand (by decide : 0<3) w h)).mul (agree_strand (by decide : 0<2) w g)).mul
      (agree_strand (by decide : 0<1) w f)
  rw [weighted,he w le_rfl,sheets,face,sum_filter]
  simp only [partialStrand,partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,zero_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun s _ => ?_
  have hh (a b c d : Series) (e f g : ℤ) :
      d*((g:Series)*c)*((f:Series)*b)*((e:Series)*a)=((e*f*g:ℤ):Series)*(a*b*c*d) := by
    rw [Int.cast_mul,Int.cast_mul]
    ring
  rw [hh,pick_int,rune_mul,rune_mul,rune_mul,pick_rune]
  simp

def weight (a : ℕ) (v : ℕ) := (v:ℤ)^a
def mixed (a b c : ℕ) := weighted (weight a) (weight b) (weight c)

theorem pick_mixed (w a b c : ℕ) :
    pick w 0 (mixed a b c) =
      ∑ x ∈ sheets w,(x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c := pick_weighted _ _ _ _

end Pine71.Biv
end
end

/- AsterEulerRec71 -/
section
/-! First differences give denominator recurrences for the first three moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def orderSum (i d : ℕ) := strand i 0 (weight d)

theorem order_zero (i : ℕ) : orderSum i 0=geo i 0 := by
  rw [orderSum,geo,show weight 0=fun _ => 1 by ext;simp [weight]]

theorem increment (hi : 0< i) (v w : ℕ → ℤ) (h : ∀ t,v (t+1)=v t+w t) :
    strand i 0 v * (1-rune i 0) = (v 0:Series)+rune i 0 * strand i 0 w := by
  have hv := strand_step (show 0< i+0 by omega) v
  simp only [h,strand_plus] at hv
  rw [mul_sub,mul_one,sub_eq_iff_eq_add]
  exact hv.trans (by ring)

theorem order_one (hi : 0< i) :
    orderSum i 1 * (1-rune i 0) = rune i 0 * orderSum i 0 := by
  rw [orderSum,increment hi _ (weight 0) (by intro t;simp [weight]),orderSum]
  simp [weight]

theorem order_two (hi : 0< i) :
    orderSum i 2 * (1-rune i 0) = rune i 0 * (2 * orderSum i 1+orderSum i 0) := by
  have he (t : ℕ) : weight 2 (t+1)=weight 2 t+(2*weight 1 t+weight 0 t) := by
    simp [weight]
    ring
  rw [orderSum,increment hi _ _ he,strand_plus,strand_scale,orderSum,orderSum]
  simp [weight]

theorem order_three (hi : 0< i) :
    orderSum i 3 * (1-rune i 0) =
      rune i 0 * (3 * orderSum i 2+3*orderSum i 1+orderSum i 0) := by
  have he (t : ℕ) :
      weight 3 (t+1)=weight 3 t+(3*weight 2 t+3*weight 1 t+weight 0 t) := by
    simp [weight]
    ring
  rw [orderSum,increment hi _ _ he,strand_plus,strand_plus,strand_scale,strand_scale,
    orderSum,orderSum,orderSum]
  simp [weight]

end Pine71.Biv
end
end

/- AsterEulerNum71 -/
section
/-! Explicit polynomial numerators for one-variable power sums. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def euler (i : ℕ) : ℕ → Stamp
  | 0 => Stamp.one
  | 1 => Stamp.lone i 0
  | 2 => (Stamp.lone i 0).add ((Stamp.lone i 0).pow 2)
  | _ =>
    let x := Stamp.lone i 0
    (x.add ((Stamp.raw 0 0 4 0).mul (x.pow 2))).add (x.pow 3)

theorem euler_zero (hi : 0< i) : orderSum i 0 * (1-rune i 0)=1 := by
  rw [order_zero,geo_inv (by omega)]

theorem euler_one (hi : 0< i) :
    orderSum i 1 * (1-rune i 0)^2 = rune i 0 := by
  rw [sq,←mul_assoc,order_one hi,mul_assoc,euler_zero hi,mul_one]

theorem euler_two (hi : 0< i) :
    orderSum i 2 * (1-rune i 0)^3 = rune i 0 + rune i 0^2 := by
  rw [pow_succ',←mul_assoc,order_two hi,mul_assoc,add_mul,mul_assoc (2:Series),
    euler_one hi,show orderSum i 0*(1-rune i 0)^2 = 1-rune i 0 by
      rw [sq,←mul_assoc,euler_zero hi,one_mul]]
  ring

theorem euler_three (hi : 0< i) :
    orderSum i 3 * (1-rune i 0)^4 = rune i 0 + 4*rune i 0^2 + rune i 0^3 := by
  rw [pow_succ',←mul_assoc,order_three hi,mul_assoc,add_mul,add_mul,
    mul_assoc (3:Series),euler_two hi,mul_assoc (3:Series),
    show orderSum i 1*(1-rune i 0)^3=rune i 0*(1-rune i 0) by
      rw [pow_succ,←mul_assoc,euler_one hi],
    show orderSum i 0*(1-rune i 0)^3=(1-rune i 0)^2 by
      rw [pow_succ',←mul_assoc,euler_zero hi,one_mul]]
  ring

theorem euler_eq (hi : 0< i) (ha : a≤3) :
    orderSum i a * (1-rune i 0)^(a+1)=(euler i a).val := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl
  · rw [pow_one,euler_zero hi,euler,Stamp.val_one]
  · exact euler_one hi
  · rw [euler,Stamp.val_add,Stamp.val_lone,Stamp.val_pow,Stamp.val_lone];exact euler_two hi
  simp only [euler,Stamp.val_add,Stamp.val_mul,Stamp.val_raw,Stamp.val_lone,Stamp.val_pow,
    Nat.cast_ofNat,Nat.cast_zero,sub_zero,rune_zero,mul_one]
  exact euler_three hi

end Pine71.Biv
end
end

/- AsterEulerMix71 -/
section
/-! Uniform normalization for all mixed moments through degree three. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def kernelM (d : ℕ) :=
  (((Stamp.diff 1 0).pow (d+1)).mul ((Stamp.diff 2 0).pow (d+1))).mul
    (((Stamp.diff 3 0).pow (d+1)).mul (Stamp.diff 1 0))

def inverseM (d : ℕ) :=
  (geo 1 0^(d+1)*geo 2 0^(d+1)) * (geo 3 0^(d+1)*geo 1 0)

theorem inverseM_eq (d : ℕ) : inverseM d * (kernelM d).val = 1 := by
  have he (i : ℕ) (h : 0< i) : geo i 0^(d+1)*(1-rune i 0)^(d+1)=1 := by
    rw [←mul_pow,geo_inv (by omega),one_pow]
  simp only [inverseM,kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (geo 1 0^_),mul_mul_mul_comm (geo 3 0^_),
    he 1 (by decide),he 2 (by decide),he 3 (by decide),geo_inv (by decide),mul_one,mul_one]

def chunk (i a d : ℕ) := (euler i a).mul ((Stamp.diff i 0).pow (d-a))

theorem chunk_eq (hi : 0< i) (ha : a≤d) (hd : d≤3) :
    (chunk i a d).val=orderSum i a*(1-rune i 0)^(d+1) := by
  rw [chunk,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff,←euler_eq hi (ha.trans hd),
    mul_assoc,←pow_add,show a+1+(d-a)=d+1 by omega]

def mixNum (d a b c : ℕ) :=
  ((chunk 1 a d).mul (chunk 2 b d)).mul (chunk 3 c d)

theorem mix_num (hd : d≤3) (ha : a≤d) (hb : b≤d) (hc : c≤d) :
    (mixNum d a b c).val=mixed a b c*(kernelM d).val := by
  rw [mixNum,Stamp.val_mul,Stamp.val_mul,chunk_eq (by decide) ha hd,chunk_eq (by decide) hb hd,
    chunk_eq (by decide) hc hd]
  change _ = geo 1 0 * orderSum 3 c * orderSum 2 b * orderSum 1 a * _
  simp only [kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
  have hh : geo 1 0*(1-rune 1 0)=1 := geo_inv (by decide)
  calc
    _ = (geo 1 0*(1-rune 1 0))*((orderSum 1 a*(1-rune 1 0)^(d+1))*
          (orderSum 2 b*(1-rune 2 0)^(d+1))*(orderSum 3 c*(1-rune 3 0)^(d+1))) := by
            rw [hh,one_mul]
    _ = _ := by ring

end Pine71.Biv
end
end

/- AsterPowerBundle71 -/
section
/-! Integral multinomial expansions for the first three moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Moment (d : ℕ) where
  val : Series
  num : Stamp
  valid : num.val=val*(kernelM d).val

def Moment.add (x y : Moment d) : Moment d :=
  ⟨x.val+y.val,x.num.add y.num,by rw [Stamp.val_add,x.valid,y.valid,add_mul]⟩

theorem pick_add_mom (x y : Moment d) (w : ℕ) :
    pick w 0 (x.add y).val = pick w 0 x.val + pick w 0 y.val := map_add _ _ _

def dot (d a b c n : ℕ) (h : d≤3 ∧ a≤d ∧ b≤d ∧ c≤d) : Moment d :=
  ⟨(n:Series)*mixed a b c,(Stamp.raw 0 0 n 0).mul (mixNum d a b c),by
    rw [Stamp.val_mul,Stamp.val_raw,mix_num h.1 h.2.1 h.2.2.1 h.2.2.2,
      Nat.cast_zero,sub_zero,rune_zero,mul_one,mul_assoc]⟩

theorem pick_dot (w d a b c n : ℕ) (h : d≤3 ∧ a≤d ∧ b≤d ∧ c≤d) :
    pick w 0 (dot d a b c n h).val =
      ∑ x ∈ sheets w,(n:ℤ)*((x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c) := by
  have hh := pick_int w 0 (n:ℤ) (mixed a b c)
  rw [Int.cast_natCast,pick_mixed,mul_sum] at hh
  exact hh

def moment : (d : ℕ) → Moment d
  | 0 => (dot 0 0 0 0 1 (by decide))
  | 1 => (((dot 1 1 0 0 1 (by decide)).add
      (dot 1 0 1 0 1 (by decide))).add
      (dot 1 0 0 1 1 (by decide)))
  | 2 => ((((((dot 2 2 0 0 1 (by decide)).add
      (dot 2 1 1 0 2 (by decide))).add
      (dot 2 1 0 1 2 (by decide))).add
      (dot 2 0 2 0 1 (by decide))).add
      (dot 2 0 1 1 2 (by decide))).add
      (dot 2 0 0 2 1 (by decide)))
  | 3 => ((((((((((dot 3 3 0 0 1 (by decide)).add
      (dot 3 2 1 0 3 (by decide))).add
      (dot 3 2 0 1 3 (by decide))).add
      (dot 3 1 2 0 3 (by decide))).add
      (dot 3 1 1 1 6 (by decide))).add
      (dot 3 1 0 2 3 (by decide))).add
      (dot 3 0 3 0 1 (by decide))).add
      (dot 3 0 2 1 3 (by decide))).add
      (dot 3 0 1 2 3 (by decide))).add
      (dot 3 0 0 3 1 (by decide)))
  | _ => ⟨0,Stamp.zero,by rw [Stamp.val_zero,zero_mul]⟩

def prefixDegree (x : Cell) := x.1+x.2.1+x.2.2.1

theorem pick_moment (hd : d≤3) (w : ℕ) :
    pick w 0 (moment d).val = ∑ x ∈ sheets w,(prefixDegree x:ℤ)^d := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  all_goals
    simp only [moment,pick_add_mom,pick_dot,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [prefixDegree,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

end Pine71.Biv
end
end

/- AsterPowerTable71 -/
section
/-! The four width moments via constant-size residue calculations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def powerTable : ℕ → List (List Note)
  | 0 => [
      [(1,0),(19,0),(16,0)],
      [(2,0),(23,0),(11,0)],
      [(4,0),(25,0),(7,0)],
      [(7,0),(25,0),(4,0)],
      [(11,0),(23,0),(2,0)],
      [(16,0),(19,0),(1,0)]]
  | 1 => [
      [(0,0),(65,0),(245,0),(86,0)],
      [(1,0),(97,0),(244,0),(54,0)],
      [(4,0),(134,0),(227,0),(31,0)],
      [(10,0),(173,0),(197,0),(16,0)],
      [(21,0),(208,0),(160,0),(7,0)],
      [(38,0),(236,0),(119,0),(3,0)]]
  | 2 => [
      [(0,0),(231,0),(2408,0),(2993,0),(488,0)],
      [(1,0),(410,0),(2857,0),(2574,0),(278,0)],
      [(6,0),(672,0),(3203,0),(2096,0),(143,0)],
      [(20,0),(1019,0),(3410,0),(1605,0),(66,0)],
      [(53,0),(1443,0),(3442,0),(1157,0),(25,0)],
      [(116,0),(1922,0),(3299,0),(774,0),(9,0)]]
  | 3 => [
      [(0,0),(935,0),(21805,0),(63501,0),(35053,0),(2906,0)],
      [(1,0),(1919,0),(29469,0),(64505,0),(26812,0),(1494,0)],
      [(10,0),(3612,0),(37805,0),(62609,0),(19479,0),(685,0)],
      [(46,0),(6249,0),(46193,0),(58073,0),(13359,0),(280,0)],
      [(153,0),(10090,0),(53777,0),(51465,0),(8624,0),(91,0)],
      [(404,0),(15262,0),(59829,0),(43477,0),(5201,0),(27,0)]]
  | _ => []

def rightM (d : ℕ) := ridge true 6 (powerTable d)
def passesM (d : ℕ) :=
  (((rightM d).mul (kernelM d)).sub
    ((moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1)))).sigil.good

theorem checkedM (hd : d≤3) : passesM d=true ∧ (powerTable d).length ≤ 6 := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

theorem moment_formula (hd : d≤3) :
    (rightM d).val * geo 6 0^(d+3+1) = (moment d).val := by
  have he := Stamp.eq (x:=(rightM d).mul (kernelM d))
    (y:=(moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1))) (checkedM hd).1
  rw [Stamp.val_mul,Stamp.val_mul,(moment d).valid,Stamp.val_pow,Stamp.val_diff,
    mul_right_comm (moment d).val] at he
  have hh := Frame.cancel_aux (inverseM_eq d) he
  rw [hh,mul_assoc,←mul_pow,mul_comm (1-rune 6 0),geo_inv (by decide),one_pow,mul_one]

def unsigned (x : Note) := x.1-x.2

theorem unsigned_eq {x : Note} (h : tone x=(n:ℤ)) : unsigned x=n := by
  unfold unsigned
  unfold tone at h
  omega

def momentN (d w : ℕ) := unsigned (toneAt (d+3) (w/6) (powerTable d) (w%6))

theorem moment_eq (hd : d≤3) (w : ℕ) :
    (∑ x ∈ sheets w,prefixDegree x ^ d) = momentN d w := by
  symm
  apply unsigned_eq
  have hg := fetch_ridge true (by decide : 0<6) (d+3) 0 w (checkedM hd).2
  rw [ite_eq_left rfl] at hg
  change pick w 0 ((rightM d).val*geo 6 0^(d+3+1))=_ at hg
  rw [moment_formula hd,pick_moment hd] at hg
  rw [←hg,Nat.cast_sum]
  simp only [Nat.cast_pow]

end Pine71.Biv
end
end

/- AsterRayMainNet71 -/
section
/-! Partial fraction certificate for the main series. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def mainLane0 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,22),(0,656),(0,914),(8,0)],
    [(0,48),(0,850),(0,712),(26,0)],
    [(0,104),(0,998),(0,512),(30,0)],
    [(0,194),(0,1088),(0,326),(24,0)],
    [(0,326),(0,1096),(0,178),(16,0)],
    [(0,504),(0,1010),(0,80),(10,0)]]⟩,
  ⟨0,0,6,5,[
    [(6,0),(567,0),(2558,0),(1589,0),(104,0)],
    [(17,0),(855,0),(2698,0),(1205,0),(49,0)],
    [(46,0),(1198,0),(2699,0),(862,0),(19,0)],
    [(101,0),(1580,0),(2561,0),(576,0),(6,0)],
    [(199,0),(1959,0),(2308,0),(357,0),(1,0)],
    [(352,0),(2303,0),(1964,0),(205,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,20),(0,44),(0,8)],
    [(0,2),(0,34),(0,34),(0,2)],
    [(0,8),(0,44),(0,20)]]⟩,
  ⟨3,0,3,5,[
    [(0,0),(4,0),(0,37),(0,52),(0,5)],
    [(1,0),(0,1),(0,56),(0,33),(0,1)],
    [(3,0),(0,16),(0,61),(0,16)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,1),(0,4),(0,3)],
    [(0,0),(0,3),(0,4),(0,1)]]⟩]

def mainLane1 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,18),(0,584),(0,926),(0,56)],
    [(0,40),(0,766),(0,760),(0,18)],
    [(0,88),(0,914),(0,584),(2,0)],
    [(0,166),(0,1016),(0,410),(8,0)],
    [(0,282),(0,1048),(0,262),(8,0)],
    [(0,440),(0,998),(0,152),(6,0)]]⟩,
  ⟨0,0,6,5,[
    [(3,0),(451,0),(2441,0),(1787,0),(142,0)],
    [(10,0),(702,0),(2650,0),(1392,0),(70,0)],
    [(30,0),(1017,0),(2723,0),(1025,0),(29,0)],
    [(70,0),(1384,0),(2654,0),(706,0),(10,0)],
    [(145,0),(1769,0),(2455,0),(453,0),(2,0)],
    [(266,0),(2144,0),(2144,0),(270,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,8),(0,50),(0,14)],
    [(0,0),(0,22),(0,46),(0,4)],
    [(0,2),(0,38),(0,32)]]⟩,
  ⟨3,0,6,5,[
    [(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],
    [(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],
    [(0,0),(0,128),(0,1208),(0,1352),(0,192)],
    [(0,1),(0,225),(0,1403),(0,1147),(0,104)],
    [(0,4),(0,360),(0,1552),(0,912),(0,52)],
    [(0,12),(0,537),(0,1625),(0,683),(0,23)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,0),(0,2),(0,6)],
    [(0,0),(0,0),(0,6),(0,2)]]⟩]

def mainLane2 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,14),(0,512),(0,938),(0,120)],
    [(0,32),(0,682),(0,808),(0,62)],
    [(0,72),(0,830),(0,656),(0,26)],
    [(0,138),(0,944),(0,494),(0,8)],
    [(0,238),(0,1000),(0,346)],
    [(0,376),(0,986),(0,224),(2,0)]]⟩,
  ⟨0,0,6,5,[
    [(1,0),(352,0),(2303,0),(1972,0),(196,0)],
    [(5,0),(568,0),(2569,0),(1580,0),(102,0)],
    [(18,0),(853,0),(2708,0),(1199,0),(46,0)],
    [(46,0),(1199,0),(2708,0),(853,0),(18,0)],
    [(102,0),(1580,0),(2569,0),(568,0),(5,0)],
    [(196,0),(1972,0),(2303,0),(352,0),(1,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,2),(0,44),(0,26)],
    [(0,0),(0,10),(0,52),(0,10)],
    [(0,0),(0,26),(0,44),(0,2)]]⟩,
  ⟨3,0,3,5,[
    [(0,0),(0,1),(0,25),(0,52),(0,12)],
    [(0,0),(0,4),(0,41),(0,41),(0,4)],
    [(0,0),(0,12),(0,52),(0,25),(0,1)]]⟩,
  ⟨4,0,6,5,[
    [(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],
    [(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],
    [(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],
    [(0,0),(0,72),(0,801),(0,936),(0,135)],
    [(0,0),(0,135),(0,936),(0,801),(0,72)],
    [(0,1),(0,221),(0,1050),(0,635),(0,37)]]⟩]

def mainLane3 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,10),(0,440),(0,950),(0,184)],
    [(0,24),(0,598),(0,856),(0,106)],
    [(0,56),(0,746),(0,728),(0,54)],
    [(0,110),(0,872),(0,578),(0,24)],
    [(0,194),(0,952),(0,430),(0,8)],
    [(0,312),(0,974),(0,296),(0,2)]]⟩,
  ⟨0,0,6,5,[
    [(0,0),(270,0),(2144,0),(2144,0),(266,0)],
    [(2,0),(453,0),(2455,0),(1769,0),(145,0)],
    [(10,0),(706,0),(2654,0),(1384,0),(70,0)],
    [(29,0),(1025,0),(2723,0),(1017,0),(30,0)],
    [(70,0),(1392,0),(2650,0),(702,0),(10,0)],
    [(142,0),(1787,0),(2441,0),(451,0),(3,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,0),(0,32),(0,38),(0,2)],
    [(0,0),(0,4),(0,46),(0,22)],
    [(0,0),(0,14),(0,50),(0,8)]]⟩,
  ⟨3,0,6,5,[
    [(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],
    [(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],
    [(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],
    [(0,0),(0,192),(0,1352),(0,1208),(0,128)],
    [(0,2),(0,315),(0,1519),(0,977),(0,67)],
    [(0,8),(0,480),(0,1616),(0,744),(0,32)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,0),(0,0),(0,2),(0,6)],
    [(0,0),(0,0),(0,0),(0,6),(0,2)]]⟩]

def mainNet : Network
  | 0 => mainLane0
  | 1 => mainLane1
  | 2 => mainLane2
  | 3 => mainLane3
  | _ => []

theorem main_valid : mainGrid.valid mainNet dMain=true := by decide +kernel
theorem main_passed : mainGrid.passes mainNet lotMain=true := by decide +kernel

end Pine71.Biv
end
end

/- AsterRayTailNet71 -/
section
/-! Partial fraction certificate for the tail series. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def tailLane0 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
    [(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
    [(0,338),(0,9023),(0,22203),(0,8173),(0,263)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
    [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
    [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
    [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
    [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
    [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
    [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
    [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
    [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
    [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
    [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
    [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
    [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
    [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
    [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
    [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
    [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
    [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],
    [(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
    [(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
    [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
    [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
    [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
    [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
    [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
    [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
    [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
    [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
    [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
    [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
    [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
    [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
    [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
    [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
    [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],
    [(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
    [(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
    [(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
    [(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
    [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
    [(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane1 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
    [(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
    [(0,263),(0,8173),(0,22203),(0,9023),(0,338)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
    [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
    [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
    [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
    [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
    [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
    [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
    [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
    [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
    [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
    [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
    [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
    [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
    [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
    [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
    [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
    [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
    [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],
    [(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
    [(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
    [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
    [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
    [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
    [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
    [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
    [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
    [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
    [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
    [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
    [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
    [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
    [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
    [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
    [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
    [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],
    [(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
    [(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
    [(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
    [(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
    [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
    [(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailLane2 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
    [(0,197),(0,7372),(0,22102),(0,9892),(0,437)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
    [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
    [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
    [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
    [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
    [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
    [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
    [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
    [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
    [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
    [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
    [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
    [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
    [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
    [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
    [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
    [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
    [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],
    [(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
    [(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
    [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
    [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
    [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
    [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
    [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
    [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
    [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
    [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
    [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
    [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
    [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
    [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
    [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
    [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
    [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],
    [(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
    [(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
    [(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
    [(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
    [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane3 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
    [(0,149),(0,6604),(0,21894),(0,10804),(0,549)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
    [(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],
    [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
    [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
    [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
    [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
    [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
    [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
    [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
    [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
    [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
    [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
    [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
    [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
    [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
    [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
    [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
    [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
    [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
    [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
    [(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
    [(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
    [(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],
    [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
    [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
    [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
    [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
    [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
    [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
    [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
    [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
    [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
    [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
    [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
    [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
    [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
    [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
    [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
    [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
    [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailLane4 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
    [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
    [(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],
    [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
    [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
    [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
    [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
    [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
    [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
    [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
    [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
    [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
    [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
    [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
    [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
    [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
    [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
    [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
    [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
    [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
    [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
    [(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
    [(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
    [(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],
    [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
    [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
    [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
    [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
    [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
    [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
    [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
    [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
    [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
    [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
    [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
    [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
    [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
    [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
    [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
    [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
    [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane5 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
    [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
    [(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],
    [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
    [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
    [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
    [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
    [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
    [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
    [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
    [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
    [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
    [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
    [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
    [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
    [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
    [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
    [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
    [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
    [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
    [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
    [(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
    [(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
    [(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],
    [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
    [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
    [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
    [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
    [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
    [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
    [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
    [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
    [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
    [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
    [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
    [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
    [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
    [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
    [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
    [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
    [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailNet : Network
  | 0 => tailLane0
  | 1 => tailLane1
  | 2 => tailLane2
  | 3 => tailLane3
  | 4 => tailLane4
  | 5 => tailLane5
  | _ => []

theorem tail_valid : tailGrid.valid tailNet dTail=true := by decide +kernel
theorem tail_passed : tailGrid.passes tailNet lotTail=true := by decide +kernel

end Pine71.Biv
end
end

/- AsterSlots71 -/
section
/-! Allocate the available third-derivative factors among the seven elementary identities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tickets
open Koala73.PinePivot16 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

structure Fits (a b c s e k : ℕ) : Prop where
  gain : k ≤ 3*a
  third : k ≤ 2*a+e
  slack : k ≤ 3*s
  pair : k ≤ 2*s+e
  space : k ≤ s+b+c
  stock : k ≤ s+b+e
  light : 4*k ≤ 6*s+3*b
  tight : 3*k ≤ 4*s+2*b+e

structure Reserve (a b c s k j n l u : ℕ) : Prop where
  value : k = 3*j+2*n+l
  used : j+n+l ≤ a
  need : u ≤ k
  saving : k ≤ s+u
  singles : u ≤ 2*j+n
  plain : u ≤ b+c
  doubles : u ≤ b+j
  joint : 2*u ≤ 2*j+b+n

theorem slots (h : Fits a b c s e k) :
    ∃ j n l u, j ≤ e ∧ Reserve a b c s k j n l u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  let j := max (max (k-2*a) (k-2*s)) (max (k-s-b) (3*k-4*s-2*b))
  have hj : j ≤ e := by unfold j;omega
  have hg : 3*j ≤ k := by unfold j;omega
  have ha : k ≤ 2*a+j := by unfold j;omega
  have hs : k ≤ 2*s+j := by unfold j;omega
  have hb : k ≤ s+b+j := by unfold j;omega
  have hc : 3*k ≤ 4*s+2*b+j := by unfold j;omega
  let n := (k-3*j)/2
  let l := k-3*j-2*n
  let u := k-s
  refine ⟨j,n,l,u,hj,?_⟩
  constructor <;> simp only [u,l,n] <;> omega

theorem distribute (h : Reserve a b c s k j n l u) :
    ∃ r x y h z,r ≤ n ∧ x+y+h+z=j ∧ r+2*x+y ≤ b ∧ h ≤ c ∧ r+2*x+y+h=u := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄⟩ := h
  let r := min (min n b) u
  let v := u-r
  have hr : r ≤ n ∧ r ≤ b ∧ r ≤ u := by unfold r;omega
  have hv : v ≤ 2*j := by unfold v r;omega
  have hs : v ≤ b-r+c := by unfold v;omega
  let x := v-j
  have hx : 2*x ≤ b-r := by unfold x v r;omega
  let d := min c (v-2*x)
  let y := v-2*x-d
  let z := j-x-d-y
  refine ⟨r,x,y,d,z,hr.1,?_⟩
  have he : r+v=u := by unfold v;omega
  simp only [z,y,d]
  have hx' : x = v-j := rfl
  omega

end Pine71.Tickets
end
end

end
end UnitArc008
end PackP16Arc007
