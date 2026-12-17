import ProximityPrize.SubmissionLower.NarrowPile126
import ProximityPrize.SubmissionLower.NarrowMeter126

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace Layer89.Ax.Narrow126

open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (orderOn)
open Koala6978.ShaveS2Core (axisLength)
open scoped Classical
variable {P f G H : Jet} {S : Finset (Ideal Ambient)} {t T : Shape} {k : Fin 2} {q r : ℕ}

def Good (S : Finset (Ideal Ambient)) (P : Jet) (t : Shape) (k : Fin 2) (x : Row) : Prop :=
  0 < x.q ∧ x.q ≤ t.J ∧
  ∀ G, G ∣ P → Pile S P t k x.q G →
    G.natDegree < x.caps.length ∧ fee t k G ≤ x.caps.getD G.natDegree 0

theorem drive {D c : ℕ} {xs : List Row} (nz : P ≠ 0) (st : Stage S P t)
    (test : meter D r c xs = true)
    (good : ∀ x∈xs, Good S P t k x)
    (dv : G ∣ P) (y : Pile S P t k r G) :
    ∃ ys : List Rate,
      bill mult D c ys ≤ fuel D G.natDegree (fee t k G) c xs ∧
      ∀ a∈ys, unitScale ≤ a.2.1*a.1 ∧ Bound S P t k a.1 a.2.2 := by
  induction xs generalizing G c r with
  | nil => exact ⟨[],le_rfl,by simp⟩
  | cons x xs ih =>
    have ok := test
    simp only [meter,Bool.and_eq_true,Nat.ble_eq] at ok
    obtain ⟨pq,sq,cap⟩ := good x (by simp)
    obtain ⟨H,hd,hy,step,all⟩ := grow st nz pq sq dv (y.mono ok.1.1.1)
    obtain ⟨ys,bill0,more⟩ := ih ok.2 (fun z hz => good z (List.mem_cons_of_mem _ hz)) hd hy
    refine ⟨(x.q,x.c,fee t k H)::ys,?_,?_⟩
    · rw [bill]
      refine (Nat.add_le_add_left bill0 _).trans (fuel_bound test ?_ (cap H hd hy).1 (cap H hd hy).2)
      rcases step with rfl|e
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr e
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact ⟨ok.1.1.2,H,hd,le_rfl,all⟩
      · exact more a h

theorem limit {s : Shape} (nz : P ≠ 0) (st : Stage S P t)
    (sx : wid P k ≤ s.U) (sj : P.natDegree ≤ s.J) (on : ∀ I∈S, orderOn I P mult)
    (N c : ℕ) (xs : List Row)
    (first : ∀ I∈S, AllPaid S t k P I r)
    (good : ∀ x∈xs, Good S P t k x)
    (test : meter (s.U*t.J+t.U*s.J) r c xs = true)
    (le : unitScale ≤ c*r)
    (cheap : fuel (s.U*t.J+t.U*s.J) 0 0 c xs < mult*unitScale*(N+1)) :
    (∑ I∈S, axisLength k I) ≤ N := by
  obtain ⟨ys,low,sub⟩:=drive nz st test good (one_dvd _) .one
  have sm : mult < K1.p := by decide
  refine priced (s:=s) st.live nz sx sj mult r N (unitScale,c,ys) sm on first sub ⟨le,?_⟩
  simpa only [natDegree_one,fee,wid,map_one,MvPolynomial.degreeOf_one,Nat.zero_mul,
    Nat.mul_zero,Nat.add_zero] using low.trans_lt (by simpa [fee,wid] using cheap)

end Layer89.Ax.Narrow126
end
