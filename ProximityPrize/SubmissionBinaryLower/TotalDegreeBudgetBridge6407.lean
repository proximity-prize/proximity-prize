import ProximityPrize.SubmissionBinaryLower.TotalDegreeInterpolation6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeCount6407
import ProximityPrize.SubmissionBinaryLower.LocalMoments
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402PrimarySystem
open B6402MixedDegree B6402LocalMoments B6402RegularSystem B6402FilteredJets
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

theorem seeds_exact (m s q T : ℕ) (room : q*(s+2*m)≤T+1) :
    Fintype.card (Seeds m s q T)+q*localMoment m s=rankKerD m s*(T+1) := by
  have card : Fintype.card (Seeds m s q T)=
      ∑ e : LocalBasisIdx m s,(T+1-q*localWeight e.val) := by
    simp only [Seeds,Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro e _
    exact Fintype.card_fin _
  rw [←local_moment,card]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  calc
    _ = ∑ _e : LocalBasisIdx m s,(T+1) := by
      apply Finset.sum_congr rfl
      intro e _
      exact Nat.sub_add_cancel ((Nat.mul_le_mul_left q (B6402Moments.local_grade_le m s e)).trans room)
    _ = _ := by simp [nsmul_eq_mul,card_localBasisIdx,card_localBasisFinset,Nat.cast_id]

theorem slots_mono (w W W' s q T J : ℕ) (hw : 0<w) (le : W≤W') :
    Fintype.card (TotalSlots w W s q T J)≤Fintype.card (TotalSlots w W' s q T J) := by
  let lift (e : KerDIdx w W s) : KerDIdx w W' s := ⟨e.val,by
    rcases e with ⟨⟨k,r,b,a⟩,mem⟩
    obtain ⟨r0,s0,cap⟩ := (mem_kerDIdxFinset_iff _ _ _ hw _ _ _ _).mp mem
    exact (mem_kerDIdxFinset_iff _ _ _ hw _ _ _ _).mpr ⟨r0,s0,cap.trans le⟩⟩
  let f (i : TotalSlots w W s q T J) : TotalSlots w W' s q T J :=
    ⟨⟨lift i.val.1,i.val.2⟩,i.property⟩
  apply Fintype.card_le_of_injective f
  intro i j eq
  obtain ⟨⟨p,x⟩,hp⟩ := i
  obtain ⟨⟨r,z⟩,hr⟩ := j
  have eu := congrArg (fun a : TotalSlots w W' s q T J => a.val.1.val) eq
  have hpr : p=r := Subtype.ext eu
  subst r
  have el := congrArg (fun a : TotalSlots w W' s q T J => a.val.2.val) eq
  have hz : x=z := Fin.ext el
  subst z
  rfl

def feeRows (m s b J : ℕ) : ℕ := b*(J+s-2*m+1)+b*(b-1)

def Arithmetic (n w W WF m s b J q T H : ℕ) : Prop :=
  n*(rankKerD m s*(T+1)+feeRows m s b J*(T+s*H+1))+
    (T-H+1)*volume w (W-WF) (s-1) (J-5)+q*moment w W s J+
      n*(q*localMoment (m-2) (s-1)) <
  (T+1)*volume w W s J+n*(rankKerD (m-2) (s-1)*(T-H+1))+
    q*moment w (W-WF) (s-1) (J-5)+n*(q*localMoment m s)

theorem budget_of_arithmetic {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
    (F : ContactPoly (Polynomial K)) (w W WF m s b J q T H : ℕ)
    (hw : 0<w) (size : 2*m≤J+s) (bm : b≤m)
    (slope : F.natDegree=1) (td : totalDegree F=5) (wt : WF≤wdeg w F) (hz : mixed q F=H)
    (roomS : q*J≤T+1) (roomC : q*(J-5)≤T-H+1)
    (roomP : q*(s+2*m)≤T+1) (roomA : q*((s-1)+2*(m-2))≤T-H+1)
    (budget : Arithmetic (Fintype.card I) w W WF m s b J q T H) :
    TotalSurplus (I:=I) F w W s q T H m b J := by
  unfold TotalSurplus
  rw [td,hz,card_tests m s b J _ size bm]
  let n := Fintype.card I
  let V := Fintype.card (TotalSlots w W s q T J)
  let C := Fintype.card (TotalSlots w (W-WF) (s-1) q (T-H) (J-5))
  have hC : Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-H) (J-5))≤C :=
    slots_mono w _ _ _ _ _ _ hw (Nat.sub_le_sub_left wt _)
  have hV := totalSlots_card w W s q T J hw roomS
  have hG := totalSlots_card w (W-WF) (s-1) q (T-H) (J-5) hw roomC
  have hP0 := seeds_exact m s q T roomP
  have hA0 := seeds_exact (m-2) (s-1) q (T-H) roomA
  have hP := congrArg (n*·) hP0
  have hA := congrArg (n*·) hA0
  rw [Nat.mul_add] at hP hA
  unfold Arithmetic at budget
  have b0 : n*(Fintype.card (Seeds m s q T)+feeRows m s b J*(T+s*H+1))+C <
      V+n*Fintype.card (Seeds (m-2) (s-1) q (T-H)) := by
    rw [Nat.mul_add]
    rw [Nat.mul_add] at budget
    change V+q*moment w W s J=(T+1)*volume w W s J at hV
    change C+q*moment w (W-WF) (s-1) (J-5)=(T-H+1)*volume w (W-WF) (s-1) (J-5) at hG
    have bn : n=Fintype.card I := rfl
    simp only [←bn] at budget
    omega
  exact (Nat.add_le_add_left hC _).trans_lt b0

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
