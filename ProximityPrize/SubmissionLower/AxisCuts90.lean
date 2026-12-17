import ProximityPrize.SubmissionLower.AxisAny90
import ProximityPrize.SubmissionLower.Z6969Pack0640
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (seedDegree)
open Ray90


open Research6969.OrdinaryBounds (Cap)

def ray90 (g t n:ℕ) : Option ℕ :=
  if g=5 ∧ 55≤t ∧ 138≤n then some 0 else
  if g=5 ∧ 75≤t ∧ 76≤n then some 0 else
  if g=6 ∧ 95≤t ∧ 63≤n then some 0 else
  if g=6 ∧ 83≤t ∧ 68≤n then some 93 else
  if g=5 ∧ 89≤t ∧ 58≤n then some 174 else
  if g=6 ∧ 85≤t ∧ 63≤n then some 245 else
  if g=6 ∧ 77≤t ∧ 63≤n then some 429 else
  if g=3 ∧ 75≤t ∧ 51≤n then some 442 else
  if g=5 ∧ 76≤t ∧ 60≤n then some 451 else
  if g=6 ∧ 73≤t ∧ 63≤n then some 509 else
  if g=6 ∧ 67≤t ∧ 68≤n then some 552 else
  if g=4 ∧ 71≤t ∧ 57≤n then some 589 else
  if g=5 ∧ 64≤t ∧ 72≤n then some 599 else
  if g=6 ∧ 59≤t ∧ 79≤n then some 626 else
  if g=4 ∧ 64≤t ∧ 69≤n then some 666 else
  if g=5 ∧ 70≤t ∧ 58≤n then some 700 else
  if g=6 ∧ 68≤t ∧ 61≤n then some 701 else
  if g=5 ∧ 56≤t ∧ 95≤n then some 727 else
  if g=6 ∧ 64≤t ∧ 63≤n then some 769 else
  if g=6 ∧ 60≤t ∧ 68≤n then some 791 else
  if g=5 ∧ 59≤t ∧ 77≤n then some 867 else
  if g=6 ∧ 52≤t ∧ 79≤n then some 894 else
  if g=5 ∧ 65≤t ∧ 59≤n then some 907 else
  if g=6 ∧ 59≤t ∧ 62≤n then some 932 else
  if g=6 ∧ 55≤t ∧ 68≤n then some 956 else
  if g=6 ∧ 50≤t ∧ 79≤n then some 968 else
  if g=5 ∧ 56≤t ∧ 85≤n then some 1022 else
  if g=5 ∧ 62≤t ∧ 58≤n then some 1063 else
  if g=6 ∧ 54≤t ∧ 62≤n then some 1077 else
  if g=4 ∧ 64≤t ∧ 54≤n then some 1131 else
  if g=5 ∧ 57≤t ∧ 72≤n then some 1171 else
  if g=2 ∧ 67≤t ∧ 38≤n then some 1206 else
  if g=5 ∧ 60≤t ∧ 58≤n then some 1218 else
  if g=6 ∧ 50≤t ∧ 60≤n then some 1220 else
  if g=5 ∧ 58≤t ∧ 58≤n then some 1302 else
  if g=5 ∧ 56≤t ∧ 70≤n then some 1328 else
  if g=5 ∧ 56≤t ∧ 67≤n then some 1375 else
  if g=5 ∧ 56≤t ∧ 65≤n then some 1406 else
  if g=5 ∧ 57≤t ∧ 55≤n then some 1440 else
  if g=5 ∧ 56≤t ∧ 60≤n then some 1482 else
  if g=5 ∧ 56≤t ∧ 57≤n then some 1523 else
  none

private theorem ray90_spec {g t n d e y:ℕ} (a : ray90 g t n=some e)
    (b:n≤d) (c:e≤y) : Region90 g t d y := by
  unfold ray90 at a
  by_cases h : g=5 ∧ 55≤t ∧ 138≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 75≤t ∧ 76≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 95≤t ∧ 63≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 83≤t ∧ 68≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 89≤t ∧ 58≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 85≤t ∧ 63≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 77≤t ∧ 63≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=3 ∧ 75≤t ∧ 51≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 76≤t ∧ 60≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 73≤t ∧ 63≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 67≤t ∧ 68≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 71≤t ∧ 57≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 64≤t ∧ 72≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 59≤t ∧ 79≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 64≤t ∧ 69≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 70≤t ∧ 58≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 68≤t ∧ 61≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 56≤t ∧ 95≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 64≤t ∧ 63≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 60≤t ∧ 68≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 59≤t ∧ 77≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 52≤t ∧ 79≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 65≤t ∧ 59≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 59≤t ∧ 62≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 55≤t ∧ 68≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 50≤t ∧ 79≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 56≤t ∧ 85≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 62≤t ∧ 58≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 54≤t ∧ 62≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 64≤t ∧ 54≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 57≤t ∧ 72≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=2 ∧ 67≤t ∧ 38≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 60≤t ∧ 58≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 50≤t ∧ 60≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inl ⟨hc,ht,hn.trans b,c⟩)
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 58≤t ∧ 58≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 56≤t ∧ 70≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 56≤t ∧ 67≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 56≤t ∧ 65≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 57≤t ∧ 55≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 56≤t ∧ 60≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 56≤t ∧ 57≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))))))))))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  cases a

def limit90 (env:Shape) (l h g t n:ℕ) (u:Cap) : Cap :=
  if 2401 ≤ l ∧ h ≤ 2703 ∧ 4145 ≤ env.B ∧ 900 ≤ env.J ∧ 491000 ≤ env.U then
    match ray90 g t n with
    | none => u
    | some e => ⟨if e=0 then 0 else u.grade,min u.seed (e-1)⟩
  else u

private theorem seed_axis90 (H:Equation) :
    K1_14_4.seedDegree H ≤ axisDegree H 0 + axisDegree H 1 := by
  unfold K1_14_4.seedDegree axisDegree MvPolynomial.totalDegree
  refine Finset.sup_le fun e he => ?_
  have h0 : e 0 ≤ (K1_14_4.seedView H).degreeOf 0 :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) e he
  have h1 : e 1 ≤ (K1_14_4.seedView H).degreeOf 1 :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) e he
  have hsum : (e.sum fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

theorem limit90_ok {env:Shape} {l h r g n t:ℕ} (a:l≤r) (b:r≤h)
    {D:PoleData r} (Crt:CRTLift D) (word:K1.I→L)
    (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179497 env q)
    (gp:G.primitive) (N:Native G) (wh:NativeWitnessBank.witnessed N parents H)
    (gg:G.graphDegree=g) (nt:t≤seedDegree N.poly) (degree:n≤H.natDegree)
    (u:Cap) (dc:H.natDegree≤u.grade) (sc:K1_14_4.seedDegree H≤u.seed) :
    H.natDegree ≤ (limit90 env l h g t n u).grade ∧
    K1_14_4.seedDegree H ≤ (limit90 env l h g t n u).seed := by
  unfold limit90
  split
  · rename_i fit
    obtain ⟨hl,hh,hB,hJ,hU⟩:=fit
    have pay : ∀ q∈parents,TerminalBanks.Pass Crt word 179497 envelope q := by
      intro q hq s hs Q mem
      exact pass q hq s ⟨hs.1,hs.2.1.trans hB,hs.2.2.1.trans hJ,hs.2.2.2.trans hU⟩ Q mem
    cases hx:ray90 g t n with
    | none => exact ⟨dc,sc⟩
    | some e =>
      have bound : K1_14_4.seedDegree H < e := by
        by_contra! h
        have cost:=ray90_spec hx degree h
        rw [← gg] at cost
        exact (Nat.not_lt_of_le nt) (seedAny90 (hl.trans a) (b.trans hh) Crt word geo pay gp N wh t cost)
      have ep:e≠0:=by omega
      exact ⟨by simpa only [ite_eq_right ep] using dc,le_min sc (by omega)⟩
  · exact ⟨dc,sc⟩

def limit91 (env:Shape) (l h g t n:ℕ) (u:Cap) (hi:Option ℕ) : Cap :=
  limit90 env l h g t n u

theorem limit91_ok {env:Shape} {l h r g n t:ℕ} (a:l≤r) (b:r≤h)
    {D:PoleData r} (Crt:CRTLift D) (word:K1.I→L)
    (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179497 env q)
    (gp:G.primitive) (N:Native G) (wh:NativeWitnessBank.witnessed N parents H)
    (gg:G.graphDegree=g) (nt:t≤seedDegree N.poly) (degree:n≤H.natDegree)
    (u:Cap) (hi:Option ℕ) (sm:∀ v,hi=some v→seedDegree N.poly≤v)
    (dc:H.natDegree≤u.grade) (sc:K1_14_4.seedDegree H≤u.seed) :
    H.natDegree ≤ (limit91 env l h g t n u hi).grade ∧
    K1_14_4.seedDegree H ≤ (limit91 env l h g t n u hi).seed := by
  exact limit90_ok a b Crt word geo pass gp N wh gg nt degree u dc sc

end Research6966.AxisWitness89
end
