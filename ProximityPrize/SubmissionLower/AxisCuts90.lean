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
  if g=2 ∧ 84≤t ∧ 34≤n then some 403 else
  if g=4 ∧ 65≤t ∧ 55≤n then some 426 else
  if g=4 ∧ 51≤t ∧ 91≤n then some 444 else
  if g=5 ∧ 56≤t ∧ 59≤n then some 684 else
  if g=5 ∧ 44≤t ∧ 109≤n then some 828 else
  if g=6 ∧ 38≤t ∧ 53≤n then some 1023 else
  if g=3 ∧ 61≤t ∧ 42≤n then some 1042 else
  if g=6 ∧ 42≤t ∧ 45≤n then some 1067 else
  if g=5 ∧ 51≤t ∧ 44≤n then some 1264 else
  if g=4 ∧ 52≤t ∧ 45≤n then some 1325 else
  if g=5 ∧ 46≤t ∧ 57≤n then some 1439 else
  if g=5 ∧ 43≤t ∧ 51≤n then some 1807 else
  if g=3 ∧ 57≤t ∧ 28≤n then some 1888 else
  if g=4 ∧ 50≤t ∧ 28≤n then some 1953 else
  none

private theorem ray90_spec {g t n d e y:ℕ} (a : ray90 g t n=some e)
    (b:n≤d) (c:e≤y) : Region90 g t d y := by
  unfold ray90 at a
  by_cases h : g=2 ∧ 84≤t ∧ 34≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 65≤t ∧ 55≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 51≤t ∧ 91≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 56≤t ∧ 59≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc,ht,hn.trans b,c⟩)))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 44≤t ∧ 109≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inl ⟨hc,ht,hn.trans b,c⟩)
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 38≤t ∧ 53≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=3 ∧ 61≤t ∧ 42≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=6 ∧ 42≤t ∧ 45≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 51≤t ∧ 44≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 52≤t ∧ 45≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 46≤t ∧ 57≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=5 ∧ 43≤t ∧ 51≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=3 ∧ 57≤t ∧ 28≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩))))))
  rw [ite_eq_right h] at a
  clear h
  by_cases h : g=4 ∧ 50≤t ∧ 28≤n
  · rw [ite_eq_left h] at a
    obtain ⟨hc,ht,hn⟩:=h
    have hEq := Option.some.inj a
    subst e
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,ht,hn.trans b,c⟩)))))))))
  rw [ite_eq_right h] at a
  clear h
  cases a

def limit90 (env:Shape) (l h g t n:ℕ) (u:Cap) : Cap :=
  if 2415 ≤ l ∧ h ≤ 2659 ∧ 4145 ≤ env.B ∧ 900 ≤ env.J ∧ 491000 ≤ env.U then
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
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179516 env q)
    (gp:G.primitive) (N:Native G) (wh:NativeWitnessBank.witnessed N parents H)
    (gg:G.graphDegree=g) (nt:t≤seedDegree N.poly) (degree:n≤H.natDegree)
    (u:Cap) (dc:H.natDegree≤u.grade) (sc:K1_14_4.seedDegree H≤u.seed) :
    H.natDegree ≤ (limit90 env l h g t n u).grade ∧
    K1_14_4.seedDegree H ≤ (limit90 env l h g t n u).seed := by
  unfold limit90
  split
  · rename_i fit
    obtain ⟨hl,hh,hB,hJ,hU⟩:=fit
    have pay : ∀ q∈parents,TerminalBanks.Pass Crt word 179516 envelope q := by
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
  let v:=limit90 env l h g t n u
  if 2415 ≤ l ∧ h ≤ 2659 ∧ 4145 ≤ env.B ∧ 900 ≤ env.J ∧ 491000 ≤ env.U ∧
       g=5 ∧ 26≤n ∧ 42≤t ∧ hi.getD 1000 ≤ 80 then
    ⟨v.grade,min v.seed 2246⟩
  else v

theorem limit91_ok {env:Shape} {l h r g n t:ℕ} (a:l≤r) (b:r≤h)
    {D:PoleData r} (Crt:CRTLift D) (word:K1.I→L)
    (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179516 env q)
    (gp:G.primitive) (N:Native G) (wh:NativeWitnessBank.witnessed N parents H)
    (gg:G.graphDegree=g) (nt:t≤seedDegree N.poly) (degree:n≤H.natDegree)
    (u:Cap) (hi:Option ℕ) (sm:∀ v,hi=some v→seedDegree N.poly≤v)
    (dc:H.natDegree≤u.grade) (sc:K1_14_4.seedDegree H≤u.seed) :
    H.natDegree ≤ (limit91 env l h g t n u hi).grade ∧
    K1_14_4.seedDegree H ≤ (limit91 env l h g t n u hi).seed := by
  obtain ⟨dc',sc'⟩ := limit90_ok a b Crt word geo pass gp N wh gg nt degree u dc sc
  unfold limit91
  dsimp only
  split
  · rename_i fit
    obtain ⟨hl,hh,hB,hJ,hU,hg,hn,ht,hu⟩:=fit
    have pay : ∀ q∈parents,TerminalBanks.Pass Crt word 179516 envelope q := by
      intro q hq s hs Q mem
      exact pass q hq s ⟨hs.1,hs.2.1.trans hB,hs.2.2.1.trans hJ,hs.2.2.2.trans hU⟩ Q mem
    have hu' : seedDegree N.poly ≤ 80 := by
      cases hi with
      | none => exact (absurd hu (by decide))
      | some v => exact (sm v rfl).trans hu
    have bound : K1_14_4.seedDegree H < 2247 := by
      by_contra! h
      exact (Nat.not_lt_of_le nt) (seedAny91 (hl.trans a) (b.trans hh) Crt word geo pay gp N wh t
        (gg.trans hg) (hn.trans degree) h ht hu')
    exact ⟨dc',le_min sc' (by omega)⟩
  · exact ⟨dc',sc'⟩

end Research6966.AxisWitness89
end
