import ProximityPrize.SubmissionLower.PolarW90
import ProximityPrize.SubmissionLower.PolarBound90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (Shape FX Jet)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active sectionDegree RowCaps)
open K1_14_3_2 (ProperPair)
open MvPolynomial
variable {I : Ideal Ambient}
lemma w_bracket {P Q:Ambient} (i k:Fin 4) {b j u x y:ℕ} (hp:W b j u P ≤ x)
    (hq:W b j u Q ≤ y) : W b j u (bracket i k P Q) ≤ x+y :=
  w_sub (w_mul (w_pd _ hp) (w_pd _ hq)) (w_mul (w_pd _ hp) (w_pd _ hq))

lemma w_rho {P Q:Ambient} {b j u x y:ℕ} (hp:W b j u P ≤ x) (hq:W b j u Q ≤ y)
    (w:List Bool) : W b j u (rho P w Q) ≤ w.length*x+y := by
  induction w generalizing Q y with
  | nil => simpa [rho] using hq
  | cons i w ih =>
    have e:=ih (w_bracket (if i then 1 else 0) 3 hp hq)
    rw [List.length_cons, Nat.succ_mul, Nat.add_assoc]
    exact e

lemma get_chart {P Q:Jet} {s t:Shape} {n:ℕ} (a : Active I)
    (pair:ProperPair P Q) (pc:RowCaps P s) (qc:RowCaps Q t)
    (p:toJet P∈I) (q:toJet Q∈I)
    (small:n<K1.p) {X0:Ambient} (e0:pderiv 0 X0=0) (e1:pderiv 1 X0=0)
    (hx:X0∈I) (h3:pderiv 3 X0∉I) (h:pderiv 0 (toJet P)∉I∨pderiv 1 (toJet P)∉I)
    (big:s.U*t.J+t.U*s.J<n*sectionDegree I 1) :
    ∃R:Ambient,∃i:Fin 4,i≠2 ∧ i≠3 ∧ R∈I ∧ bracket i 3 (toJet P) R∉I ∧
      ∀b j u:ℕ, W b j u (toJet P)+W b j u R≤n*amount b j u s+amount b j u t:=by
  by_contra fail
  apply Nat.not_le_of_lt big
  apply polar_bound a pair pc qc p _ small e0 e1 hx h3 h
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ => q
  | append_singleton w z ih =>
    intro hw
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    have cap (b j u:ℕ) := (w_caps _ _).mp pc b j u
    by_contra miss
    apply fail
    refine ⟨rho (toJet P) w (toJet Q),if z then 1 else 0,by cases z <;> decide,
      by cases z <;> decide,ih (by omega),?_,?_⟩
    · simpa only [rho,List.foldl_append,List.foldl_cons,List.foldl_nil] using miss
    intro b j u
    have he := w_rho (cap b j u) ((w_caps _ _).mp qc b j u) w
    have m:=Nat.mul_le_mul_right (amount b j u s) (Nat.le_of_lt hw)
    rw [Nat.succ_mul] at m
    have v := cap b j u
    omega

end Band78A1.Chart90
end

