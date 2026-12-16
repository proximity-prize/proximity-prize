import ProximityPrize.SubmissionLower.AxisTile
import ProximityPrize.SubmissionLower.AxisLow2394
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

theorem single {h : ℕ} (lo : 2394 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q : Surface} (geo : Parent q)
    (pass : TerminalBanks.Pass Crt word 179516 envelope q)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible H) (de : 33 ≤ H.natDegree)
    (hz : 2100 ≤ KoalaRect.axisDegree H 1) (hm : KoalaRect.axisDegree H 1 ≤ 12000)
    {G : Pade.Row SeedField} (gp : G.primitive) (N : Native G)
    (owner : N.poly ∈ q.asIdeal) :
    ∃ G' : Pade.Row SeedField, G'.primitive ∧ G'.graphDegree ≤ 6 ∧
      ∃ N' : Native G', N'.poly ∈ q.asIdeal ∧
        (G'.graphDegree = 6 → axis N'.poly 0 ≤ 99 ∧ axis N'.poly 1 ≤ 60) := by
  obtain ⟨G',pp,N',own,dd⟩:=compressed geo prod N gp owner hz
  by_cases small:G'.graphDegree≤5
  · exact ⟨G',pp,by omega,N',own,by omega⟩
  by_cases use : G'.graphDegree = 6 ∧ axis N'.poly 0 ≤ 99 ∧ axis N'.poly 1 ≤ 60
  · exact ⟨G',pp,by omega,N',own,fun _ => use.2⟩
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
  · have rule (b z r l : ℕ) (gb : b≤G'.graphDegree) (az : z≤axis N'.poly 0)
        (tiny : 60000+900*axis N'.poly 1 < (r+1)*2100)
        (minD : l≤axis N'.poly 1)
        (pay : HelperWindowGrouping.sumCount (lowFast b r z l) 1026 ≤ area*budget) : False := by
      refine charged lo hi Crt word geo pass prod de 1 (low b r z l) ?_ ?_
      · intro W win _
        rw [one_mul]
        exact small_cut N' pp wh hz tiny az minD gb _
          (fun P p=>source Crt word p) (fun P p=>retained (by omega) Crt word geo pass win p)
      · rw [one_mul]
        exact lowBound b r z l pay
    by_cases gg : 7≤G'.graphDegree
    · obtain ⟨r,l,tiny,minD,pay⟩:=lowMenu7 (axis N'.poly 1) flat
      exact rule 7 0 r l gg (Nat.zero_le _) tiny minD pay
    by_cases large : 100 ≤ axis N'.poly 0
    · obtain ⟨r,l,tiny,minD,pay⟩:=lowMenu6 (axis N'.poly 1) flat
      exact rule 6 100 r l (by omega) large tiny minD pay
    obtain ⟨r,l,tiny,minD,pay⟩:=lowMenu6d (axis N'.poly 1) flat (by omega)
    exact rule 6 0 r l (by omega) (Nat.zero_le _) tiny minD pay
  · let d:=axis N'.poly 1
    have level:e0 d≤axisDegree H 1:=by
      rcases (e0_cap d).2.2 with a|a
      · rwa [a]
      · rw [a];exact dd
    have low:160≤d:=by unfold d;omega
    refine charged lo hi Crt word geo pass prod de 431001 (cutCost d (e0 d)) ?_ ?_
    · intro W win _
      exact high_overlap N' pp rfl wh level hz low _ (fun P p=>source Crt word p)
        (fun P p=>retained (by omega) Crt word geo pass win p)
    · exact cut_paid d low (by unfold d;omega)
#print axioms single
end Research6966.AxisWitness89
end
