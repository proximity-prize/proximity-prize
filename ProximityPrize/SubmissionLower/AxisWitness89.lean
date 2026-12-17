import ProximityPrize.SubmissionLower.AxisFence93
import ProximityPrize.SubmissionLower.AxisGrade93c1
import ProximityPrize.SubmissionLower.AxisGrade93c2
import ProximityPrize.SubmissionLower.AxisGrade93c3
import ProximityPrize.SubmissionLower.AxisGrade93c4
import ProximityPrize.SubmissionLower.AxisGrade93c5
import ProximityPrize.SubmissionLower.AxisGrade93c6
import ProximityPrize.SubmissionLower.AxisHighCost89
import ProximityPrize.SubmissionLower.AxisHigh89
import ProximityPrize.SubmissionLower.AxisPressure94
import ProximityPrize.SubmissionLower.AxisRoot89
import ProximityPrize.SubmissionLower.AxisMultiple89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1450000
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

theorem single {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q : Surface} (geo : Parent q)
    (pass : TerminalBanks.Pass Crt word 179497 envelope q)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible H) (de : 31 ≤ H.natDegree)
    (hz : 1370 ≤ KoalaRect.axisDegree H 1) (hm : KoalaRect.axisDegree H 1 ≤ 12250)
    {G : Pade.Row SeedField} (gp : G.primitive) (N : Native G)
    (owner : N.poly ∈ q.asIdeal) :
    ∃ G' : Pade.Row SeedField, G'.primitive ∧ G'.graphDegree ≤ 6 ∧
      ∃ N' : Native G', N'.poly ∈ q.asIdeal ∧
        K1_14_2_2_2_1.seedDegree N'.poly < seedStop93 G'.graphDegree := by
  obtain ⟨G',pp,N',own,dd⟩:=compressed geo prod N gp owner hz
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
  by_cases flat:axis N'.poly 1≤78
  · have cp : 0 < G'.graphDegree := by
      unfold Pade.Row.graphDegree
      exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
    by_cases sm : G'.graphDegree≤6
    · by_cases fx : 1082 ≤ axis N'.poly 0
      · exfalso
        refine charged lo hi Crt word geo pass prod (by omega) 1 (low 1 77 1082 0) ?_ ?_
        · intro W win _
          rw [one_mul]
          exact small_cut N' pp wh hz (by omega) fx (Nat.zero_le _) cp _
            (fun P p=>source Crt word p) (fun P p=>retained (by omega) Crt word geo pass win p)
        · rw [one_mul]
          exact lowBound 1 77 1082 0 (by decide +kernel)
      have bound:K1_14_2_2_2_1.seedDegree N'.poly < seedStop93 G'.graphDegree := by
        by_contra ht
        have test:seedStop93 G'.graphDegree≤axis N'.poly 0+axis N'.poly 1:=
          (Nat.le_of_not_gt ht).trans (Axis88.seedDegree_le_axis_sum N'.poly)
        have ob {c:ℕ} (a:G'.graphDegree=c)
            (cover:Ray90.Covered c 31 1370 (axis N'.poly 0) (axis N'.poly 1)) : False :=
          Ray90.spend lo hi Crt word (by simpa using geo : ∀u∈({q}:Finset Surface),Parent u)
            (by simpa using pass) pp wh de hz a (by omega) (by decide) (by omega) cover
        have xcap : axis N'.poly 0 < 1082 := by omega
        have choices:G'.graphDegree=1 ∨ G'.graphDegree=2 ∨ G'.graphDegree=3 ∨
            G'.graphDegree=4 ∨ G'.graphDegree=5 ∨ G'.graphDegree=6 := by omega
        rcases choices with h|h|h|h|h|h <;> rw [h] at test
        · exact ob h (Ray90.cover93c1 _ _ xcap flat test)
        · exact ob h (Ray90.cover93c2 _ _ xcap flat test)
        · exact ob h (Ray90.cover93c3 _ _ xcap flat test)
        · exact ob h (Ray90.cover93c4 _ _ xcap flat test)
        · exact ob h (Ray90.cover93c5 _ _ xcap flat test)
        · exact ob h (Ray90.cover93c6 _ _ xcap flat test)
      exact ⟨G',pp,sm,N',own,bound⟩
    exfalso
    obtain ⟨r,l,tiny,minD,pay⟩:=lowMenu (axis N'.poly 1) flat
    refine charged lo hi Crt word geo pass prod (by omega) 1 (low 7 r 0 l) ?_ ?_
    · intro W win _
      rw [one_mul]
      exact small_cut N' pp wh hz tiny (Nat.zero_le _) minD (by omega) _
        (fun P p=>source Crt word p) (fun P p=>retained (by omega) Crt word geo pass win p)
    · rw [one_mul]
      exact lowBound 7 r 0 l pay
  · exfalso
    let d:=axis N'.poly 1
    have level:e0 d≤axisDegree H 1:=by
      rcases (e0_cap d).2.2 with a|a
      · rwa [a]
      · rw [a];exact dd
    have low:78≤d:=by unfold d;omega
    by_cases big:515≤d
    · refine charged lo hi Crt word geo pass prod (by omega) area twin ?_
        (Nat.mul_le_mul_left _ twinBound)
      intro W win _
      let k := rectPower 179497 h plan W
      let V := rectEvaluated Crt word plan W box
      have shape (P:Jet) (m:P∈V) := source Crt word m
      refine grade_bound V shape 901 le_rfl (fun i=>if k ≤ i / 2 +35 then 4146-i else 0) ?_
      intro P pv i cap nz
      have pn:P≠0:=by intro he;rw [he,coeff_zero] at nz; contradiction
      have pay:2*k*d ≤ axis P 1+P.natDegree*d :=
        weighted94 N' pp wh dd pn (retained (by omega) Crt word geo pass win pv)
      have fold:axis P 1≤36500 := (shape P pv).snd
      have he : k ≤ i / 2 + 35 := by
        by_contra hn
        have key:=Nat.mul_le_mul_right d (show P.natDegree+71≤2*k by omega)
        rw [Nat.add_mul, Nat.mul_comm 71] at key
        omega
      rw [if_pos he]
      have c:=(shape P pv).cap i nz
      omega
    refine charged lo hi Crt word geo pass prod (by omega) (4146*454501) (high d (e0 d)) ?_ ?_
    · intro W win _
      exact high_cut N' pp rfl wh level low _ (fun P p=>source Crt word p)
        (fun P p=>retained (by omega) Crt word geo pass win p)
    · exact (Nat.mul_le_mul_left _ (highBound d 1049 low (by omega))).trans (by decide)
end Research6966.AxisWitness89
end
