import ProximityPrize.SubmissionLower.AxisHigh89
import ProximityPrize.SubmissionLower.AxisRoot89
import ProximityPrize.SubmissionLower.AxisMultiple89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

theorem single {h : ℕ} (lo : 2407 ≤ h) (hi : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q : Surface} (geo : Parent q)
    (pass : TerminalBanks.Pass Crt word 179526 envelope q)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible H) (de : 34 ≤ H.natDegree)
    (hz : 2500 ≤ KoalaRect.axisDegree H 1) (hm : KoalaRect.axisDegree H 1 ≤ 12000)
    {G : Pade.Row SeedField} (gp : G.primitive) (N : Native G)
    (owner : N.poly ∈ q.asIdeal) :
    ∃ G' : Pade.Row SeedField, G'.primitive ∧ G'.graphDegree ≤ 5 ∧
      ∃ N' : Native G', N'.poly ∈ q.asIdeal := by
  obtain ⟨G',pp,N',own,dd⟩:=compressed geo prod N gp owner (le_trans (by decide : 2100 ≤ 2500) hz)
  by_cases small:G'.graphDegree≤5
  · exact ⟨G',pp,small,N',own⟩
  exfalso
  obtain ⟨F,witness⟩:=NativeWitnessBank.exists_witnessed N' pp
    (Finset.singleton_nonempty q) (by simpa using geo) (by simpa using own)
  have assoc : Associated F H := by
    have d : H ∣ F := cut_ground prod (witness.1.vanishes q (mem_singleton_self _))
    have r : F ∣ H := cut_ground witness.1 (prod.vanishes q (mem_singleton_self _))
    exact associated_of_dvd_dvd r d
  have wh:NativeWitnessBank.witnessed N' {q} H := by
    refine ⟨prod,?_⟩
    intro P j k cap ord
    exact assoc.symm.pow_pow.dvd.trans (witness.2 P j k cap ord)
  by_cases flat:axis N'.poly 1≤160
  · obtain ⟨r,l,tiny,minD,pay⟩:=lowMenu (axis N'.poly 1) flat
    refine charged lo hi Crt word geo pass prod de 1 (low 6 r 0 l) ?_ ?_
    · intro W win _
      rw [one_mul]
      exact small_cut N' pp wh hz tiny (Nat.zero_le _) minD (by omega) _
        (fun P p=>source Crt word p) (fun P p=>retained (by omega) Crt word geo pass win p)
    · rw [one_mul]
      exact lowBound 6 r 0 l pay
  · let d:=axis N'.poly 1
    have level:e0 d≤axisDegree H 1:=by
      rcases (e0_cap d).2.2 with a|a
      · rwa [a]
      · rw [a];exact dd
    have low:160≤d:=by unfold d;omega
    refine charged lo hi Crt word geo pass prod de (4146*431001) (high d (e0 d)) ?_ ?_
    · intro W win _
      exact high_cut N' pp rfl wh level low _ (fun P p=>source Crt word p)
        (fun P p=>retained (by omega) Crt word geo pass win p)
    · exact (Nat.mul_le_mul_left _ (highBound d 1022 low (by unfold d;omega))).trans (by decide)

end Research6966.AxisWitness89
end

