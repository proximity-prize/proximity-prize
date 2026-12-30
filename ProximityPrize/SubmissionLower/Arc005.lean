import ProximityPrize.SubmissionLower.Arc004
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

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
namespace Aster71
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

end Aster71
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
namespace Aster71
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

end Aster71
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
namespace Aster71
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

end Aster71
end
end

/- AsterDiscard71 -/
section
/-! Discarding the samples on a proper closed subset. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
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
namespace Aster71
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

end Aster71
end
end

/- AsterJets71 -/
section
/-! A family of jets and compatible affine weights. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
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
namespace Aster71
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

end Aster71
end
end

/- AsterScalar71 -/
section
/-! Unconditional affine curve and surface tariffs on a scalar equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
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
namespace Aster71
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
end Aster71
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
namespace Aster71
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

end Aster71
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
namespace Aster71.Projection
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

end Aster71.Projection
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
namespace Aster71.Projection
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

end Aster71.Projection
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
namespace Aster71.Projection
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

end Aster71.Projection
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
namespace Aster71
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

end Aster71
end
end

/- AsterSmooth71 -/
section
/-! Three lower coordinates serve as parameters on a smooth hypersurface. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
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
namespace Aster71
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

end Aster71
end
end

/- AsterDifference71 -/
section
/-! Divided differences of products at nearby points. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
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
namespace Aster71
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

end Aster71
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
namespace Aster71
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

end Aster71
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
namespace Aster71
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

end Aster71
end
end

end
end UnitArc006
