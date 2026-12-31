import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots
import ProximityPrize.SubmissionLower.QuadFinePack
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
open Polynomial
open MvPolynomial (degreeOf)
variable {S T k K : Type*} [CommRing S] [CommRing T] [Field k] [Field K]
set_option maxHeartbeats 650000
section
/-- The numerator of the next Taylor quotient after removing its constant term.
Multiplying by the denominator's constant term keeps all coefficients integral. -/
private def dropTerm (F G : Polynomial S) : Polynomial S :=
  (C (F.coeff 0)*G - C (G.coeff 0)*F).divX

private def shiftNumerator (F G : Polynomial S) : ℕ → Polynomial S
  | 0 => G
  | n+1 => shiftNumerator F (dropTerm F G) n

/-- The n-th Taylor coefficient of G/F at v scaled by (F(v))^(n+1),
computed without division in the coefficient ring. -/
def r (F G : Polynomial S) (v : S) (n : ℕ) : S :=
  (shiftNumerator (taylor v F) (taylor v G) n).coeff 0

private theorem drop_map (φ : S →+* T) (F G : Polynomial S) :
    (dropTerm F G).map φ = dropTerm (F.map φ) (G.map φ) := by
  ext i
  simp only [dropTerm, coeff_map, coeff_divX, coeff_sub, coeff_C_mul, map_sub, map_mul]

private theorem shift_map (φ : S →+* T) (F G : Polynomial S) (n : ℕ) :
    (shiftNumerator F G n).map φ = shiftNumerator (F.map φ) (G.map φ) n := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih => rw [shiftNumerator, shiftNumerator, ih, drop_map]

theorem r_map (φ : S →+* T) (F G : Polynomial S) (v : S) (n : ℕ) :
    φ (r F G v n) = r (F.map φ) (G.map φ) (φ v) n := by
  unfold r
  rw [← coeff_map, shift_map, map_taylor, map_taylor]

variable {τ : Type*}
local notation "A" => MvPolynomial τ k


private theorem shift_bound {F G : Polynomial A} {f g : ℕ} (i : τ)
    (hf : ∀ j, degreeOf i (F.coeff j) ≤ f) (hg : ∀ j, degreeOf i (G.coeff j) ≤ g)
    (n : ℕ) : degreeOf i ((shiftNumerator F G n).coeff 0) ≤ n*f+g := by
  induction n generalizing G g with
  | zero => simpa only [shiftNumerator, Nat.zero_mul, Nat.zero_add] using hg 0
  | succ n ih =>
    rw [shiftNumerator, Nat.succ_mul, Nat.add_assoc]
    apply ih
    intro j
    rw [dropTerm, coeff_divX, coeff_sub, coeff_C_mul, coeff_C_mul]
    refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hf 0) (hg _))
    · rw [Nat.add_comm f g]
      exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hg 0) (hf _))



private theorem drop_scale (F G : Polynomial S) (a b : S) :
    dropTerm (C a * F) (C b * G) = C (a*b) * dropTerm F G := by
  ext i
  simp only [dropTerm, coeff_C_mul, coeff_divX, coeff_sub]
  ring

private theorem shift_scale (F G : Polynomial S) (a b : S) (n : ℕ) :
    shiftNumerator (C a*F) (C b*G) n = C (a^n*b) * shiftNumerator F G n := by
  induction n generalizing b G with
  | zero => simp only [shiftNumerator, pow_zero, one_mul]
  | succ n ih =>
    rw [shiftNumerator, drop_scale, ih, pow_succ, mul_assoc (a^n) a b, shiftNumerator]



private theorem drop_mul_X (F G : Polynomial S) :
    dropTerm F G * X = C (F.coeff 0)*G - C (G.coeff 0)*F := by
  unfold dropTerm
  have h := divX_mul_X_add (C (F.coeff 0)*G - C (G.coeff 0)*F)
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, mul_comm (F.coeff 0), sub_self, C_0, add_zero] at h
  exact h

private theorem drop_ne {F G : Polynomial K} {a : K} (hf : F.coeff 0 ≠ 0)
    (ha : F.eval a = 0) (hg : G.eval a ≠ 0) : (dropTerm F G).eval a ≠ 0 := by
  intro hz
  have h := congrArg (eval a) (drop_mul_X F G)
  rw [eval_mul, eval_X, hz, zero_mul, eval_sub, eval_mul, eval_mul, eval_C, ha, mul_zero,
    sub_zero] at h
  exact mul_ne_zero hf hg h.symm

private theorem constant_identity {F G H : Polynomial K} {a : K}
    (h : (X-C a)*G = F*H) :
    -a * G.coeff 0 = F.coeff 0 * H.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero]
  simpa only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] using congrArg (eval 0) h

private theorem drop_relation {F G H : Polynomial K} {a : K} (h : (X-C a)*G = F*H) :
    (X-C a)*dropTerm F G = F*(C (F.coeff 0)*H.divX - C (G.coeff 0)) := by
  have hc : -(C a) * C (G.coeff 0) = C (F.coeff 0)*C (H.coeff 0) := by
    simpa only [map_mul, map_neg] using congrArg (C : K →+* Polynomial K) (constant_identity h)
  apply mul_right_cancel₀ (X_ne_zero (R:=K))
  rw [mul_assoc (X-C a), drop_mul_X]
  calc
    _ = C (F.coeff 0) * ((X-C a)*G) - C (G.coeff 0)*(X-C a)*F := by ring
    _ = F*(C (F.coeff 0)*H - C (F.coeff 0)*C (H.coeff 0) - C (G.coeff 0)*X) := by
      rw [h, ← hc]
      ring
    _ = _ := by
      rw [← mul_sub, ← eq_sub_of_add_eq (divX_mul_X_add H)]
      ring

private theorem quotient_ratio {F G H : Polynomial K} {a : K} {n : ℕ}
    (hf : F.coeff 0 ≠ 0) (ha : F.eval a = 0) (hg : G.eval a ≠ 0)
    (h : (X-C a)*G = F*H) (hn : H.natDegree ≤ n) :
    (shiftNumerator F G (n+1)).coeff 0 ≠ 0 ∧
      a*(shiftNumerator F G (n+1)).coeff 0 = F.coeff 0*(shiftNumerator F G n).coeff 0 := by
  induction n generalizing G H with
  | zero =>
    have h₁ := drop_relation h
    rw [divX_eq_zero_iff.mpr (eq_C_of_natDegree_le_zero hn), mul_zero, zero_sub] at h₁
    have h₂ : a*(dropTerm F G).coeff 0 = F.coeff 0*G.coeff 0 := by
      simpa only [coeff_neg, coeff_C_zero, neg_mul, mul_neg, neg_inj] using constant_identity h₁
    refine ⟨?_, h₂⟩
    change (dropTerm F G).coeff 0 ≠ 0
    intro hz
    have hg₀ : G.coeff 0 = 0 :=
      (mul_eq_zero.mp (h₂.symm.trans (by rw [hz, mul_zero]))).resolve_left hf
    rw [hg₀, C_0, neg_zero, mul_zero] at h₁
    have h₃ := (mul_eq_zero.mp h₁).resolve_left (X_sub_C_ne_zero _)
    exact drop_ne hf ha hg (by rw [h₃, eval_zero])
  | succ n ih =>
    apply ih (drop_ne hf ha hg) (drop_relation h)
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_divX_eq_natDegree_tsub_one]
      exact Nat.sub_le_iff_le_add.mpr hn
    · rw [natDegree_C]
      exact Nat.zero_le _

/-- After the polynomial part is exhausted, consecutive normalized
coefficients recover the simple pole, in every characteristic. -/
theorem r_ratio {F G : Polynomial K} {x v : K} {N : ℕ}
    (hv : F.eval v ≠ 0) (hx : F.eval x = 0) (hd : F ∣ (X-C x)*G)
    (hg : G.eval x ≠ 0) (hn : G.natDegree ≤ N) :
    r F G v (N+1) ≠ 0 ∧ (x-v)*r F G v (N+1) = F.eval v*r F G v N := by
  obtain ⟨H,h⟩ := hd
  have hF : F ≠ 0 := fun he => hv (by rw [he, eval_zero])
  have hG : G ≠ 0 := fun he => hg (by rw [he, eval_zero])
  have hH : H ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact mul_ne_zero (X_sub_C_ne_zero x) hG h
  have hdeg : H.natDegree ≤ N := by
    have hpos : 0 < F.natDegree := by
      by_contra! hz
      have hF' := eq_C_of_natDegree_le_zero hz
      rw [hF', eval_C] at hx hv
      exact hv hx
    have hc := congrArg natDegree h
    rw [natDegree_mul (X_sub_C_ne_zero x) hG, natDegree_X_sub_C, natDegree_mul hF hH] at hc
    omega
  have hshift : (X-C (x-v))*taylor v G = taylor v F*taylor v H := by
    have h₁ : taylor v (X-C x) = X-C (x-v) := by
      rw [map_sub, taylor_X, taylor_C, map_sub]
      ring
    rw [← h₁, ← taylor_mul, h, taylor_mul]
  have hf : (taylor v F).coeff 0 ≠ 0 := by rwa [taylor_coeff_zero]
  have ha : (taylor v F).eval (x-v) = 0 := by rwa [taylor_eval, sub_add_cancel]
  have hb : (taylor v G).eval (x-v) ≠ 0 := by rwa [taylor_eval, sub_add_cancel]
  have he := quotient_ratio hf ha hb hshift ((natDegree_taylor H v).le.trans hdeg)
  rw [taylor_coeff_zero] at he
  exact he



private theorem drop_product (D F G : K[X]) :
    dropTerm (D*F) (D*G) = D*(C (D.coeff 0)*dropTerm F G) := by
  apply mul_right_cancel₀ (X_ne_zero (R:=K))
  rw [drop_mul_X,mul_assoc D,mul_assoc,drop_mul_X]
  simp only [mul_coeff_zero,map_mul]
  ring

private theorem shift_product (D F G : K[X]) (n : ℕ) :
    shiftNumerator (D*F) (D*G) n = D*(C (D.coeff 0)^n*shiftNumerator F G n) := by
  induction n generalizing G with
  | zero => rw [shiftNumerator,shiftNumerator,pow_zero,one_mul]
  | succ n ih =>
    rw [shiftNumerator,drop_product,ih,shiftNumerator]
    have h := shift_scale F (dropTerm F G) 1 (D.coeff 0) n
    rw [map_one,one_mul,one_pow,one_mul] at h
    rw [h,pow_succ,mul_assoc (C (D.coeff 0)^n)]

private theorem drop_line (a : K) (G : K[X]) :
    dropTerm (X-C a) G = - (C a * G.divX + C (G.coeff 0)) := by
  apply mul_right_cancel₀ (X_ne_zero (R:=K))
  rw [drop_mul_X,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,map_neg]
  calc
    _ = -C a*(G.divX*X+C (G.coeff 0)) - C (G.coeff 0)*(X-C a) := by rw [divX_mul_X_add]
    _ = _ := by ring

private theorem shift_line (a : K) (G : K[X]) (n : ℕ) (hn : G.natDegree≤n) :
    (shiftNumerator (X-C a) G n).coeff 0 = (-1)^n*G.eval a := by
  induction n generalizing G with
  | zero =>
    rw [shiftNumerator,pow_zero,one_mul,eq_C_of_natDegree_le_zero hn,coeff_C_zero,eval_C]
  | succ n ih =>
    rw [shiftNumerator,drop_line,ih]
    · have h := congrArg (eval a) (divX_mul_X_add G)
      simp only [eval_add,eval_mul,eval_C,eval_X] at h
      rw [eval_neg,eval_add,eval_mul,eval_C,eval_C,mul_comm a,h,pow_succ]
      ring
    rw [natDegree_neg]
    apply (natDegree_add_le ..).trans
    apply max_le
    · apply (natDegree_C_mul_le ..).trans
      rw [natDegree_divX_eq_natDegree_tsub_one]
      exact Nat.sub_le_iff_le_add.mpr hn
    rw [natDegree_C]
    exact Nat.zero_le _

theorem r_factored (D G : K[X]) (x v : K) (n : ℕ) (hg : G.natDegree≤n) :
    r (D*(X-C x)) (D*G) v n=(-1)^n*D.eval v^(n+1)*G.eval x := by
  have he : taylor v (X-C x)=X-C (x-v) := by
    rw [map_sub,taylor_X,taylor_C,map_sub]
    ring
  unfold r
  rw [taylor_mul,taylor_mul,he,shift_product,mul_coeff_zero,mul_coeff_zero,←map_pow,
    coeff_C_zero,taylor_coeff_zero,shift_line _ _ _ ((natDegree_taylor G v).le.trans hg),
    taylor_eval,sub_add_cancel]
  ring

end
section
/-- The two sides of the linear equation for the pole, in numerator,
denominator order. The coefficients are polynomial in the input data. -/
def rPair (F G : Polynomial S) (v : S) : S × S :=
  (v*r F G v 7 + F.eval v*r F G v 6, r F G v 7)

theorem rPair_apply (ψ : S →+* T) (F G : Polynomial S) (v : S) :
    ψ (rPair F G v).1 = (rPair (F.map ψ) (G.map ψ) (ψ v)).1 ∧
    ψ (rPair F G v).2 = (rPair (F.map ψ) (G.map ψ) (ψ v)).2 := by
  simp only [rPair, map_add, map_mul, r_map, eval_map_apply, and_self]


variable {τ ι : Type*}
local notation "A" => MvPolynomial τ k


/-- One base-field evaluation works for the entire finite family. -/
theorem rPair_extract [Infinite k] (Λ : Finset ι) (j : k →+* K)
    (φ : ι → A →+* K) (x : ι → K) (F G : Polynomial A)
    (hφ : ∀ z ∈ Λ, ∀ b, φ z (MvPolynomial.C b) = j b)
    (hr : ∀ z ∈ Λ, F.map (φ z) ≠ 0 ∧ (F.map (φ z)).eval (x z) = 0 ∧
       F.map (φ z) ∣ (X - C (x z))*G.map (φ z) ∧ (G.map (φ z)).eval (x z) ≠ 0 ∧
       (G.map (φ z)).natDegree ≤ 6) :
    ∃ v : k, ∀ z ∈ Λ, φ z (rPair F G (MvPolynomial.C v)).2 ≠ 0 ∧
       x z * φ z (rPair F G (MvPolynomial.C v)).2 = φ z (rPair F G (MvPolynomial.C v)).1 := by
  let P := ∏ z ∈ Λ, F.map (φ z)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z hz => (hr z hz).1
  obtain ⟨v,hv⟩ : ∃ v, P.eval (j v) ≠ 0 := by
    by_contra! hs
    apply hP
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective j.injective).mono
    rintro _ ⟨a,rfl⟩
    exact hs a
  refine ⟨v,fun z hz => ?_⟩
  obtain ⟨_,hx,hd,hg,hn⟩ := hr z hz
  have h₀ : (F.map (φ z)).eval (j v) ≠ 0 := by
    unfold P at hv
    rw [eval_prod] at hv
    exact Finset.prod_ne_zero_iff.mp hv z hz
  obtain ⟨h₁,h₂⟩ := rPair_apply (φ z) F G (MvPolynomial.C v)
  rw [h₁,h₂,hφ z hz]
  obtain ⟨ha,hb⟩ := r_ratio h₀ hx hd hg hn
  refine ⟨ha,?_⟩
  simp only [rPair]
  rw [← hb]
  ring

end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
set_option maxHeartbeats 620000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


abbrev Special (P Q : Form k) (H : Frm) (σ : k →+* k) (z : k) (g : k[X]) :=
  Contest ι Ξ (ιp g) (ι z) (ιp g.derivative) σ (Label.contact σ) P Q H

variable {S T : Form k} {a b : k}

theorem contest_sample [Infinite k] [CharP k 2130706433] {g : k[X]} {z v : k}
    (h : Setup P Q H) (hop : Exposed P Q H S a b T)
    (ht : eval₂Hom ι ![Ξ,ιp g,ι v,ι z] T≠0)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : g.map σ=g)
    (he : sample z g Q * g.derivative.derivative = sample z g P)
    (hn : MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
      (pderiv 3 H) ≠ 0)
    (hneq : ¬Label.Same P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q) z (σ z)) :
    ∃ c : Special P Q H σ z g, eval₂Hom ι ![Ξ,ιp g,c.v,ι z] S≠0 := by
  letI : Infinite F₀ := Infinite.of_injective ι (ι).injective
  letI : CharP F₀ 2130706433 := charP_of_injective_ringHom (ι).injective _
  obtain ⟨α,p⟩ := ticket_of_open h hop ht
  let τ := Label.contact σ
  have hτ : ∀ a, τ (ι a)=ι (σ a) := Label.contact_C σ
  have hξ : τ Ξ=Ξ := Label.contact_X σ
  have hg : τ (ιp g)=ιp g := by rw [Label.contact_polynomial,hfix]
  have hx : τ (ιp g.derivative)=ιp g.derivative :=
    by rw [Label.contact_polynomial,←derivative_map,hfix]
  have q := p.mapped σ τ hτ hξ hg (p.flow.conjugate σ hσ ha)
  obtain ⟨hV,hW⟩ := chart_at 0 he
  rw [sub_zero] at hV hW
  obtain ⟨hv,hw⟩ := p.values _ _ _ hV hW
  obtain ⟨hm,hj⟩ := p.mapped_point σ τ hτ hξ hg q
  have hv' : p.point.V.eval (ιp g.derivative)=q.point.V.eval (ιp g.derivative) := by
    rw [←hm,←hx,eval_map_apply,hx,hv]
    rw [Label.contact_polynomial,←derivative_map,←derivative_map,hfix]
  have hw' : p.point.W.eval (ιp g.derivative)=q.point.W.eval (ιp g.derivative) := by
    rw [←hj,←hx,eval_map_apply,hx,hw]
    rw [Label.contact_polynomial,←derivative_map,←derivative_map,←derivative_map,hfix]
  have hnn := (map_ne_zero_iff ιp (RatFunc.algebraMap_injective k)).mpr
      (Line.coeff_ne p.weight g z hn)
  simp only [map_add,map_mul,map_pow,map_ofNat] at hnn
  have ha₀ (A : Form k) : (curve ι Ξ (ιp g) 0 (ι z) A).eval (ιp g.derivative)=ιp (sample z g A) := by
    simpa only [sub_zero] using at_sample g 0 z A
  have hyx := p.at_point hv hw (by simp only [ha₀];exact hnn) (by
    have hne := (hop.2.2.2 _ ht).2.1
    intro herr
    have hm := curve_eval ι Ξ (ιp g) 0 (ι z) (ι v) (part H 2 1)
    rw [herr,eval_zero,add_zero] at hm
    exact hne hm.symm)
  refine contest_of_ticket h hop ht p q hτ hξ hg ha hv' (Point.meeting _ hv' hw').2 hyx ?_
  intro heq
  apply hneq
  have hQ : sample z g Q≠0 := by
    intro hq
    have hh := ha₀ Q
    rw [p.chart,eval_C,hq,map_zero] at hh
    exact p.nq hh
  have hQ' : sample (σ z) g (MvPolynomial.map σ Q)≠0 := by
    have hmap := sample_map σ z g Q
    rw [hfix] at hmap
    rw [hmap]
    exact (map_ne_zero_iff (Polynomial.mapRingHom σ) (Polynomial.map_injective σ σ.injective)).mpr hQ
  have hd : ∀ A ∈ ({P,Q,MvPolynomial.map σ P,MvPolynomial.map σ Q} : Set (Form k)),
      degreeOf 1 A ≤ 85 := by
    intro A hA
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hA
    rcases hA with rfl|rfl|rfl|rfl <;> first | exact h.py | exact h.qy | rw [mapped_width];first | exact h.py | exact h.qy
  apply line_identity p.flow q.flow p.weight hd g z (σ z) he hQ hQ' hn
  intro w
  apply RatFunc.algebraMap_injective k
  have hcross := p.cross q heq
  rw [hτ] at hcross
  have heval := congrArg (eval (ιp w - 0)) hcross
  simp only [eval_mul,curve_at] at heval
  simp only [map_mul]
  exact heval

end Fine
end Aster71.Plane.QuadTaylor.Singular
end
