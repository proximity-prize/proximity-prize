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
  if g=5 ∧ 48≤t ∧ 99≤n then some 0 else
  if g=4 ∧ 55≤t ∧ 84≤n then some 0 else
  if g=4 ∧ 55≤t ∧ 80≤n then some 125 else
  if g=4 ∧ 55≤t ∧ 75≤n then some 240 else
  if g=4 ∧ 55≤t ∧ 70≤n then some 325 else
  if g=5 ∧ 57≤t ∧ 70≤n then some 334 else
  if g=4 ∧ 55≤t ∧ 64≤n then some 465 else
  if g=5 ∧ 50≤t ∧ 75≤n then some 519 else
  if g=5 ∧ 57≤t ∧ 64≤n then some 520 else
  if g=5 ∧ 48≤t ∧ 80≤n then some 580 else
  if g=6 ∧ 45≤t ∧ 39≤n then some 750 else
  if g=5 ∧ 57≤t ∧ 57≤n then some 760 else
  if g=4 ∧ 55≤t ∧ 43≤n then some 790 else
  if g=5 ∧ 50≤t ∧ 70≤n then some 840 else
  if g=5 ∧ 48≤t ∧ 43≤n then some 900 else
  none


private theorem ray90_spec {g t n d e y:ℕ} (a : ray90 g t n=some e)
    (b:n≤d) (c:e≤y) : Region90 g t d y := by
  unfold ray90 at a
  by_cases h : g=5 ∧ 48≤t ∧ 99≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 55≤t ∧ 84≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 55≤t ∧ 80≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 55≤t ∧ 75≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 55≤t ∧ 70≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 57≤t ∧ 70≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 55≤t ∧ 64≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 50≤t ∧ 75≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 57≤t ∧ 64≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 48≤t ∧ 80≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 45≤t ∧ 39≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc,ht,hn.trans b,c⟩))))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 57≤t ∧ 57≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 55≤t ∧ 43≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 50≤t ∧ 70≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 48≤t ∧ 43≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inl ⟨hc,ht,hn.trans b,c⟩)
  rw [ite_eq_right h] at a
  clear h
  cases a

def limit90 (env:Shape) (l h g t n:ℕ) (u:Cap) : Cap :=
  if 2402 ≤ l ∧ h ≤ 2619 ∧ 4145 ≤ env.B ∧ 900 ≤ env.J ∧ 491000 ≤ env.U then
    match ray90 g t n with
    | none => u
    | some e => ⟨if e=0 then 0 else u.grade,min u.seed (2*e-2)⟩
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
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179536 env q)
    (gp:G.primitive) (N:Native G) (wh:NativeWitnessBank.witnessed N parents H)
    (gg:G.graphDegree=g) (nt:t≤seedDegree N.poly) (degree:n≤H.natDegree)
    (u:Cap) (dc:H.natDegree≤u.grade) (sc:K1_14_4.seedDegree H≤u.seed) :
    H.natDegree ≤ (limit90 env l h g t n u).grade ∧
    K1_14_4.seedDegree H ≤ (limit90 env l h g t n u).seed := by
  unfold limit90
  split
  · rename_i fit
    obtain ⟨hl,hh,hB,hJ,hU⟩:=fit
    have pay : ∀ q∈parents,TerminalBanks.Pass Crt word 179536 envelope q := by
      intro q hq s hs Q mem
      exact pass q hq s ⟨hs.1,hs.2.1.trans hB,hs.2.2.1.trans hJ,hs.2.2.2.trans hU⟩ Q mem
    cases hx:ray90 g t n with
    | none => exact ⟨dc,sc⟩
    | some e =>
      have bound (z:Fin 2) : axisDegree H z < e := by
        by_contra! h
        have cost:=ray90_spec hx degree h
        rw [← gg] at cost
        exact (Nat.not_lt_of_le nt) (seedAny90 (hl.trans a) (b.trans hh) Crt word geo pay gp N wh z t cost)
      have s:=seed_axis90 H
      have u₀:=bound 0
      have u₁:=bound 1
      have ep:e≠0:=by omega
      exact ⟨by simpa only [ite_eq_right ep] using dc,le_min sc (by omega)⟩
  · exact ⟨dc,sc⟩

end Research6966.AxisWitness89
end
