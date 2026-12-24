import ProximityPrize.SubmissionLower.UltraPhysicalSoundSemi
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000
namespace Koala7054.Rect.Ladder

def nextWalk (ss tt n : ℕ) : ℕ → ℕ
  | 0 => nextCandidate ss tt n 0
  | k+1 => min (nextWalk ss tt n k) (nextCandidate ss tt n (k+1))

lemma nextWalk_le (ss tt n : ℕ) {a k : ℕ} (ha : a≤k) :
    nextWalk ss tt n k ≤ nextCandidate ss tt n a := by
  induction k with
  | zero => have hz : a=0 := by omega
            subst a; exact le_rfl
  | succ k ih =>
    by_cases hh : a≤k
    · exact (min_le_left _ _).trans (ih hh)
    · have hh' : a=k+1 := by omega
      subst a; exact min_le_right _ _

lemma nextWalk_attains (ss tt n k : ℕ) :
    ∃ a≤k, nextWalk ss tt n k=nextCandidate ss tt n a := by
  induction k with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih
    by_cases hk : nextWalk ss tt n k ≤ nextCandidate ss tt n (k+1)
    · exact ⟨a,ha.trans (Nat.le_succ _),(min_eq_left hk).trans he⟩
    · exact ⟨k+1,le_rfl,min_eq_right (Nat.le_of_not_ge hk)⟩

def nextCostFast (ss tt n : ℕ) : ℕ :=
  nextWalk ss tt n (min (max tt 1) (tt*n/ss+2)-1)

theorem nextCostFast_eq (ss tt n : ℕ) : nextCostFast ss tt n = nextCost ss tt n := by
  let b := min (max tt 1) (tt*n/ss+2)
  have hb : 0<b := lt_min ((show 0<1 by decide).trans_le (le_max_right _ _)) (Nat.zero_lt_succ _)
  have h : nextCostFast ss tt n=nextWalk ss tt n (b-1) := rfl
  rw [h]
  apply le_antisymm
  · have hm := Finset.min'_mem (nextCandidates ss tt n) (nextCandidates_nonempty ss tt n)
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
    have ha' : a<b := Finset.mem_range.mp ha
    have hle : a≤b-1 := by omega
    change nextCandidate ss tt n a=nextCost ss tt n at he
    rw [←he]
    exact nextWalk_le ss tt n hle
  · obtain ⟨a,ha,he⟩ := nextWalk_attains ss tt n (b-1)
    rw [he]
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr (show a<b by omega),rfl⟩

namespace Route
open Koala7000.IsolatedJet22J (p7000)
def volume3SemiFast (s : Suite) (ss tt n : ℕ) :=
  nextCostFast ss tt n * nextCostFast ss tt (n-s.p.i) * nextCostFast ss tt (n-s.p.j)
def volume4SemiFast (s : Suite) (ss tt : ℕ) :=
  volume3SemiFast s ss tt s.p.m * nextCostFast ss tt (s.p.m-s.n)

lemma volume3SemiFast_eq (s : Suite) (ss tt n : ℕ) :
    volume3SemiFast s ss tt n = volume3Semi s ss tt n := by
  simp only [volume3SemiFast,volume3Semi,nextCostFast_eq]
lemma volume4SemiFast_eq (s : Suite) (ss tt : ℕ) :
    volume4SemiFast s ss tt = volume4Semi s ss tt := by
  simp only [volume4SemiFast,volume4Semi,volume3SemiFast_eq,nextCostFast_eq]
def RateListSemi.runFast (s : Suite) (ss tt : ℕ) : Bool :=
  (decide (0 < ss) && decide (0 < tt)) &&
  ((((decide (10001*ss^2*tt*s.mu ≤ 10000*volume3SemiFast s ss tt s.start) &&
    decide (s.p.tri 0 index < s.mu*(p7000*(2*index)))) &&
    (decide (0 < s.w₂) &&
    decide (10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))))) &&
    ((decide (s.p.slice index ≤ s.w₂*(2*index*140)) &&
    decide (s.p.horizon < s.w₂*p7000)) &&
    (decide (10001*ss^2*tt*s.col ≤ 10000*volume3SemiFast s ss tt s.n) &&
    decide (s.p.tri 0 0 < s.col*p7000)))) &&
    (((decide (10001*ss*tt^2*s.w₃ ≤ 10000*volume3SemiFast s ss tt s.n) &&
    decide (0 < s.tail)) &&
    (decide (10001*ss^3*tt*s.tail ≤ 10000*volume4SemiFast s ss tt) &&
    decide (0 < s.thin))) &&
    ((decide (10001*ss^4*s.thin ≤ 10000*volume4SemiFast s ss tt) &&
    decide (10001*ss^2*tt^2*s.eta ≤ 10000*volume4SemiFast s ss tt)) &&
    (decide (0 < s.eta) &&
    decide (s.eta ≤ s.w₃*(s.extra+1))))))

lemma RateListSemi.runFast_eq (s : Suite) (ss tt : ℕ) :
    RateListSemi.runFast s ss tt = RateListSemi.run s ss tt := by
  simp only [RateListSemi.runFast,RateListSemi.run,volume3SemiFast_eq,volume4SemiFast_eq]
def SoundFracSemi.runFast (s : Suite) (hi ss tt : ℕ) : Bool :=
  ((((BaseOKFrac.run s ss tt &&
    RateListSemi.runFast s ss tt) &&
    (IsoOK.run s.p hi s.w₃ s.marks s.surface &&
    (IsoOK.run s.p hi s.col s.marksCol s.pillar &&
    decide (s.dmax = 0 ∨ (s.dmax < p7000 ∧ 1000 * s.windLam hi < 129 * p7000))))) &&
    ((decide (s.W ≤ s.D) &&
    decide (s.p.D ≤ s.D)) &&
    (decide (s.p.w ≤ s.W) &&
    (decide (s.W = 2*(s.W/2)) &&
    decide (s.num hi*s.surface.D ≤ s.den*s.D))))) &&
    (((decide (s.num hi*s.surface.W ≤ s.den*s.W) &&
    decide (s.num hi ≤ s.den*s.p.a)) &&
    (decide (0 < s.df) &&
    decide (s.df < p7000))) &&
    ((decide (0 < s.dt) &&
    decide (s.dt < p7000)) &&
    (decide (542000*s.dt ≤ p7000) &&
    (decide (6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)) &&
    decide (6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))))))))

lemma SoundFracSemi.ok_fast (s : Suite) (hi ss tt : ℕ)
    (h : SoundFracSemi.runFast s hi ss tt = true) : SoundFracSemi s hi ss tt := by
  apply SoundFracSemi.ok
  simpa only [SoundFracSemi.runFast,SoundFracSemi.run,RateListSemi.runFast_eq] using h

end Route
end Koala7054.Rect.Ladder
